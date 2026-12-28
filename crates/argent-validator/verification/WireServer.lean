import WireServerSpec
import WireDecode
import WireEncode
import SilHead
import SpanRun

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Schema Serve ServeBody ANSWER)
open WireValue (Codec)
open Statements (View Bytes)
open ControlRun (Run Model right)
open FrameRun (State)

namespace WireServer

variable {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E}
    {a : A} {d : View S E Ty} {m : Model S E Ty V T}
    {c : Codec V} {bus : Bytes} {result : Schema} {ops : Operations V}
    {s : S} {st out : State Bytes V} {body : Slice S}

local notation "Exec" => Run d m.entry (right d m)

private theorem valid {exit} (run : Exec (.statement s) st exit) : m.valid s st := by
  cases run with
  | bind _ hit _ | write hit _ | finish hit | child _ hit _ _ | «repeat» _ hit _ => exact hit.1

private theorem blockRun (read : d.command s = .ok (.Block body))
    (run : Exec (.statement s) st (.next out)) :
    ∃ names final, Lifetime.Ending d m.entry body.val names ∧
      Exec (.sequence body.val) st (.next final) ∧ out = FrameRun.leave names st final := by
  have effect : ∀ {eff}, ControlRun.Machine.action (right d m) s st eff → eff = .block := by
    rintro eff ⟨_, _, _, _, cmd, _, _, act⟩
    cases Result.ok_injective (read.symm.trans cmd)
    change ActionRun.Act _ _ .Block _ _ at act
    cases act with
    | plain prim => cases prim
    | block => rfl
  cases run with
  | bind _ hit _ | write hit _ | «repeat» _ hit _ => cases effect hit
  | child cmd hit choose nested =>
    cases Result.ok_injective (read.symm.trans cmd)
    cases effect hit
    cases choose
    change Exec (.block body.val) st (.next out) at nested
    generalize eq : ControlRun.Exit.next out = exit at nested
    cases nested with
    | @block _ _ _ final ending seq =>
      cases final <;> cases eq
      exact ⟨_, _, ending, seq, rfl⟩

private theorem tailAt {xs : List S} {i : Nat} (read : xs[i]? = some s) :
    xs.drop i = s :: xs.drop (i + 1) := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact List.drop_eq_getElem_cons bound

private theorem declaration {label kind e} {rest : List S}
    (entry : m.entry = true) (laws : Laws api a d m c bus result)
    (read : api.«local» a s = .ok (some (label, kind, 0#usize, e)))
    (run : Exec (.sequence (s :: rest)) st (.next out)) :
    ∃ v, m.valid s st ∧ m.dst s st e v ∧ Exec (.sequence rest) (put st label v) (.next out) := by
  obtain ⟨_, cmd, op, binder, atBinder, same⟩ := laws.declaration read
  cases run with
  | step hit more =>
    obtain ⟨v, value, eq⟩ := SilHead.declared entry cmd op atBinder hit
    rw [same] at eq
    cases eq
    exact ⟨_, valid hit, value, more⟩

private theorem guard {e} {rest : List S}
    (laws : Laws api a d m c bus result)
    (read : (Wire.sil api).stmt a s = .ok (.Require e))
    (run : Exec (.sequence (s :: rest)) st (.next out)) :
    (machine api a m ops st).passed s ∧ Exec (.sequence rest) st (.next out) := by
  obtain ⟨cmd, op⟩ := laws.require read
  cases run with
  | step hit more =>
    obtain ⟨value, same⟩ := SilHead.required cmd op hit
    cases same
    exact ⟨⟨e, read, valid hit, value⟩, more⟩

private theorem locals {binders params xs first last}
    (entry : m.entry = true) (laws : Laws api a d m c bus result)
    (checked : Wire.DecodedArguments api a bus binders params xs first last)
    (run : Exec (.sequence xs) st (.next out)) :
    ∃ bound, WireDecode.Locals api a (eval m) put binders.length xs st bound (install st bound) ∧
      Exec (.sequence (xs.drop binders.length)) (install st bound) (.next out) := by
  induction checked generalizing st with
  | nil => exact ⟨[], .nil, run⟩
  | cons read _ _ _ _ _ ih =>
    obtain ⟨v, ready, value, more⟩ := declaration entry laws read run
    obtain ⟨bound, captures, tail⟩ := ih more
    exact ⟨(_, v) :: bound, .cons read ⟨_, ready, value⟩ captures, tail⟩

private theorem putOther {label : Bytes} {v : V} (ne : label ≠ bus) :
    (put st label v).frame.globals bus = st.frame.globals bus := by
  simp [put, Store.put, ne]

private theorem zipped (pairs : List (Bytes × V)) :
    (pairs.map Prod.fst).zip (pairs.map Prod.snd) = pairs := by
  induction pairs with
  | nil => rfl
  | cons pair tail ih => simp [ih]

private theorem preserve {xs : List S} (laws : Laws api a d m c bus result)
    (safe : ∀ s ∈ xs, check.codec.preserves_bus_and_answer (Wire.sil api) a s bus = .ok true)
    (run : Exec (.sequence xs) st (.next out)) :
    out.frame.globals bus = st.frame.globals bus := by
  induction xs generalizing st with
  | nil => cases run; rfl
  | cons s xs ih =>
    cases run with
    | step head rest =>
      exact (ih (fun t mem => safe t (.tail _ mem)) rest).trans
        (laws.keep (safe s List.mem_cons_self) head)

/-- Executing the generated width checks keeps the answer state fixed.
Each entry in the interval is an actual successful require at that state. -/
private theorem widths {first last : Usize} {path}
    (laws : Laws api a d m c bus result)
    (checked : Wire.GuardedWidth (Wire.sil api) a body ANSWER path result first last)
    (run : Exec (.sequence (body.val.drop first.val)) st (.next out)) :
    WireEncode.Passed (machine api a m ops st) body first last ∧
      Exec (.sequence (body.val.drop last.val)) st (.next out) := by
  let part := fun i j : Usize =>
    Exec (.sequence (body.val.drop i.val)) st (.next out) →
    WireEncode.Passed (machine api a m ops st) body i j ∧
      Exec (.sequence (body.val.drop j.val)) st (.next out)
  have empty : ∀ {i}, part i i := fun h => ⟨fun _ _ lo hi => by omega, h⟩
  have one : ∀ {i j : Usize} {s path n}, body.val[i.val]? = some s →
      Wire.WidthAssertion (Wire.sil api) a s ANSWER path n → j.val = i.val + 1 → part i j := by
    intro i j stmt _ _ pos test inc exec
    obtain ⟨_, _, _, _, _, _, read, _⟩ := test
    rw [tailAt pos] at exec
    obtain ⟨passed, rest⟩ := guard (ops := ops) laws read exec
    refine ⟨?_, by rwa [inc]⟩
    intro k t lo hi found
    obtain rfl : k = i.val := by omega
    obtain rfl := Option.some.inj (pos.symm.trans found)
    exact passed
  have append : ∀ {i j k}, part i j → part j k → part i k := by
    intro i j k firstPart secondPart exec
    obtain ⟨head, more⟩ := firstPart exec
    obtain ⟨tail, done⟩ := secondPart more
    refine ⟨?_, done⟩
    intro p t lo hi found
    by_cases earlier : p < j.val
    · exact head p t lo earlier found
    · exact tail p t (by omega) hi found
  revert run
  refine Wire.GuardedWidth.rec (motive_1 := fun _ _ i j _ => part i j)
    (motive_2 := fun _ _ i j _ => part i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked
  · intros; exact empty
  · intros; exact empty
  · intros; apply one <;> assumption
  · intros; apply one <;> assumption
  · intros; assumption
  · intros; exact empty
  · intros; apply append <;> assumption

private theorem prefixRun {n : Nat} {answerAt : Usize} {stmts : Slice S}
    (laws : Laws api a d m c bus result) (lo : n ≤ answerAt.val)
    (region : stmts.val = (body.val.drop n).take (answerAt.val - n))
    (safe : ∀ i s, n ≤ i → i < answerAt.val → body.val[i]? = some s →
      check.codec.preserves_bus_and_answer (Wire.sil api) a s bus = .ok true)
    (run : Exec (.sequence (body.val.drop n)) st (.next out)) :
    ∃ post, Exec (.sequence stmts.val) st (.next post) ∧
      post.frame.globals bus = st.frame.globals bus ∧
      Exec (.sequence (body.val.drop answerAt.val)) post (.next out) := by
  have code : body.val.drop n = stmts.val ++ body.val.drop answerAt.val := by
    have split := List.take_append_drop (answerAt.val - n) (body.val.drop n)
    rw [List.drop_drop, Nat.add_sub_of_le lo, ← region] at split
    exact split.symm
  rw [code] at run
  rcases SpanRun.split run with ⟨post, head, tail⟩ | ⟨_, impossible, _⟩
  · refine ⟨post, head, preserve laws ?_ head, tail⟩
    intro stmt member
    obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp member
    have bound := (List.getElem?_eq_some_iff.mp atI).choose
    rw [region, List.length_take] at bound
    rw [region, List.getElem?_take_of_lt (by omega), List.getElem?_drop] at atI
    exact safe (n + i) stmt (by omega) (by omega) atI
  · cases impossible

private theorem assertion {assertion : S} {offset first last stop : Usize} {provided : V}
    {packed suffix : E} {data : List U8}
    (laws : Laws api a d m c bus result)
    (typed : WireEncode.Typed c (machine api a m ops st) result provided)
    (encode : WireEncode.Laws (Wire.sil api) a c (machine api a m ops st))
    (equal : Wire.ByteEquality (Wire.sil api) a assertion packed suffix →
      (machine api a m ops st).passed assertion →
      ∃ bytes, (machine api a m ops st).packed packed bytes ∧
        (machine api a m ops st).packed suffix bytes)
    (answer : st.frame.globals ANSWER = some provided)
    (buffer : st.frame.globals bus = some (c.domain.bytes data))
    (guards : Wire.GuardedWidth (Wire.sil api) a body ANSWER [] result first last)
    (size : body.val.length = last.val + 1)
    (atEnd : body.val[last.val]? = some assertion)
    (test : Wire.ByteEquality (Wire.sil api) a assertion packed suffix)
    (shape : Wire.Encoded (Wire.sil api) a ANSWER [] packed result)
    (slice : Wire.ByteSlice (Wire.sil api) a suffix bus offset stop)
    (run : Exec (.sequence (body.val.drop first.val)) st (.next out)) :
    WireValue.Encode c result provided (data.slice offset.val stop.val) ∧ out = st := by
  obtain ⟨passed, more⟩ := widths (ops := ops) laws guards run
  rw [tailAt atEnd, ← size, List.drop_length] at more
  obtain ⟨_, _, _, read, _⟩ := id test
  obtain ⟨hit, done⟩ := guard (ops := ops) laws read more
  obtain ⟨bytes, lhs, v, eval, raw⟩ := equal test hit
  have same := (laws.decode buffer).slice slice eval
  rw [same.2] at raw
  obtain rfl := encode.fixed _ _ raw
  cases done
  exact ⟨WireEncode.value encode typed answer guards passed shape lhs, rfl⟩

/-- A normally completed service statement executes the generated
declarations, the checked authored prefix, and the final script assertion.
An early return in the prefix would skip that assertion. -/
theorem observe {serve : Serve} {region : ServeBody S E} {block : S}
    {data : List U8}
    (entry : m.entry = true)
    (laws : Laws api a d m c bus serve.method.result)
    (initial : st.frame.globals bus = some (c.domain.bytes data))
    (checked : Wire.ServeBoundary api a block serve bus region)
    (run : Exec (.statement block) st (.next out)) :
    ∃ received provided, Observed c serve.method data received provided ∧
      Region api a d m serve region block st out received provided := by
  obtain ⟨body, offset, answerAt, guardEnd, kind, stmt, test, packed, suffix, blockRead,
    _, distinct, boundary, args, lo, part, safe, position, ⟨_, _, answer⟩, ⟨label, read⟩,
    typeCheck, ⟨first, next, guards⟩, size, last, equal, shape, slice⟩ := checked
  obtain ⟨names, final, ending, execution, rfl⟩ := blockRun (laws.block blockRead) run
  obtain ⟨bound, installed, rest⟩ := locals entry laws args execution
  have pre : WireDecode.Prelude api a (eval m) put c bus data
      (fun r => r.frame.globals bus = some (c.domain.bytes data)) :=
    ⟨fun _ ready => laws.decode ready, fun _ _ _ ready ne => (putOther ne).trans ready⟩
  obtain ⟨ready, labels, decoded⟩ := WireDecode.arguments pre initial args installed
  obtain ⟨post, prefixExec, kept, endingExec⟩ := prefixRun laws lo part safe rest
  rw [tailAt position, ← next] at endingExec
  obtain ⟨_, declared⟩ := (laws.declaration read).1
  cases Result.ok_injective (answer.symm.trans declared)
  obtain ⟨provided, validAt, value, tail⟩ := declaration entry laws read endingExec
  obtain ⟨ops, encode, compare, typed⟩ := laws.packing
  have answerValue : (put post ANSWER provided).frame.globals ANSWER = some provided := by
    simp [put, Store.put]
  have buffer : (put post ANSWER provided).frame.globals bus = some (c.domain.bytes data) :=
    (putOther distinct.symm).trans (kept.trans ready)
  obtain ⟨encoded, same⟩ := assertion laws (typed read typeCheck validAt value)
    (encode _) compare answerValue buffer guards size last equal shape slice tail
  refine ⟨bound.map Prod.snd, provided, ⟨offset, boundary, decoded, encoded⟩,
    body, names, install st bound, post, stmt, kind, blockRead, ending, ?_, prefixExec,
    ?_, read, typeCheck, validAt, value, by rw [same]⟩
  · rw [← labels, zipped]
  · have inside := (List.getElem?_eq_some_iff.mp position).choose
    rw [part, List.length_take, List.length_drop, Nat.min_eq_left (by omega),
      Nat.add_sub_of_le lo]
    exact position

end WireServer
