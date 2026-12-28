import WireEncodeSpec

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Schema Method)
open WireValue (Codec Encode EncodeList)

namespace WireEncode

variable {A S E V : Type} {view : ast.Sil A S E} {a : A} {c : Codec V}
    {m : Machine S E V} {body : Slice S} {first last : Usize}
    {root : Slice U8} {path : List U8} {schema : Schema} {e : E} {v : V} {data : List U8}

/-- Split a checked NUL-terminated path into successive projections. -/
private def splitPath : List U8 → List (List U8)
  | [] => []
  | b :: rest =>
    if b = 0#u8 then [] :: splitPath rest
    else match splitPath rest with
      | [] => []
      | label :: more => (b :: label) :: more

private theorem splitField {label : List U8} (clean : 0#u8 ∉ label) (rest : List U8) :
    splitPath (label ++ 0#u8 :: rest) = label :: splitPath rest := by
  induction label with
  | nil => simp [splitPath]
  | cons b tail ih =>
    have ne : b ≠ 0#u8 := by intro eq; exact clean (by simp [eq])
    rw [List.cons_append, splitPath, ite_eq_right ne, ih (fun h => clean (.tail _ h))]

/-- Following the path yields v, even when more fields are appended. -/
private def At (m : Machine S E V) (root : Slice U8) (path : List U8) (v : V) : Prop :=
  ∀ rest, (splitPath (path ++ rest)).foldl
    (fun x label => x.map (fun y => m.project y label)) (m.lookup root) =
    (splitPath rest).foldl (fun x label => x.map (fun y => m.project y label)) (some v)

private theorem At.base (lookup : m.lookup root = some v) : At m root [] v := by
  intro rest
  rw [List.nil_append, lookup]

private theorem At.field {label : List U8} (here : At m root path v) (clean : 0#u8 ∉ label) :
    At m root (path ++ label ++ [0#u8]) (m.project v label) := by
  intro rest
  rw [List.append_assoc, List.append_assoc, List.singleton_append, here, splitField clean]
  rfl

private theorem access (laws : Laws view a c m) (checked : Wire.Accesses view a root path e)
    (run : m.eval e v) : At m root path v := by
  induction checked generalizing v with
  | root read => exact .base (laws.ident read run)
  | field _ read clean ih =>
    obtain ⟨_, parentRun, rfl⟩ := laws.field read run
    exact (ih parentRun).field clean

private theorem At.unique {x : V} (p : At m root path x) (q : At m root path v) : x = v :=
  Option.some.inj ((p []).symm.trans (q []))

private theorem width (laws : Laws view a c m) (here : At m root path v)
    (raw : m.raw v = some data) {stmt : S} {size : Usize}
    (assertion : Wire.WidthAssertion view a stmt root path size) (passed : m.passed stmt) :
    data.length = size.val := by
  obtain ⟨_, _, _, _, _, _, test, equal, len, cast, field, number, count⟩ := assertion
  obtain ⟨_, packed, eq⟩ := laws.length test equal len number passed
  obtain ⟨_, run, actual⟩ := laws.raw cast packed
  rw [(access laws field run).unique here] at actual
  cases Option.some.inj (actual.symm.trans raw)
  omega

private theorem guardOrder
    (checked : Wire.GuardedWidth view a body root path schema first last) : first.val ≤ last.val := by
  refine Wire.GuardedWidth.rec (motive_1 := fun _ _ i j _ => i.val ≤ j.val)
    (motive_2 := fun _ _ i j _ => i.val ≤ j.val) ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked
  · intros; exact le_rfl
  · intros; exact le_rfl
  · intros; omega
  · intros; omega
  · intros; assumption
  · intros; exact le_rfl
  · intros; omega

private theorem fieldsOrder {fields}
    (checked : Wire.GuardedFields view a body root path fields first last) : first.val ≤ last.val := by
  induction fields generalizing first with
  | nil => cases checked; exact le_rfl
  | cons _ _ ih =>
    cases checked with
    | cons head tail => exact le_trans (guardOrder head) (ih tail)

private theorem argsOrder {i schemas}
    (checked : Wire.GuardedArguments view a body i schemas first last) : first.val ≤ last.val := by
  induction checked with
  | nil => exact le_rfl
  | cons _ _ head _ ih => exact le_trans (guardOrder head) ih

private def Guard (view : ast.Sil A S E) (a : A) (m : Machine S E V)
    (body : Slice S) (root : Slice U8) (path : List U8) (schema : Schema) : Prop :=
  ∃ i j, Wire.GuardedWidth view a body root path schema i j ∧ Passed m body i j

private theorem fieldGuard {fields f} (member : f ∈ fields)
    (checked : Wire.GuardedFields view a body root path fields first last)
    (ran : Passed m body first last) :
    Guard view a m body root (path ++ f.name.val ++ [0#u8]) f.schema := by
  induction fields generalizing first with
  | nil => cases member
  | cons _ _ ih =>
    cases checked with
    | cons head tail =>
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, _, head, fun i s lo hi => ran i s lo (lt_of_lt_of_le hi (fieldsOrder tail))⟩
      · exact ih later tail (fun i s lo hi => ran i s (le_trans (guardOrder head) lo) hi)

private theorem argGuard {schemas start} {i : Usize} {label}
    (checked : Wire.GuardedArguments view a body start schemas first last)
    (ran : Passed m body first last) (bound : start ≤ i.val)
    (member : schemas[i.val - start]? = some schema) (spelling : check.codec.arg i = .ok label) :
    Guard view a m body label.deref [] schema := by
  induction checked with
  | nil => simp at member
  | cons j observed head tail ih =>
    by_cases same : i = j
    · subst j
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at member
      cases member
      cases Result.ok_injective (observed.symm.trans spelling)
      exact ⟨_, _, head, fun k s lo hi => ran k s lo (lt_of_lt_of_le hi (argsOrder tail))⟩
    · have ne : i.val ≠ j.val := fun eq => same (UScalar.eq_of_val_eq eq)
      refine ih (fun k s lo hi => ran k s (le_trans (guardOrder head) lo) hi) (by omega) ?_
      rw [show i.val - j.val = i.val - (j.val + 1) + 1 by omega, List.getElem?_cons_succ] at member
      exact member

private theorem snoc {schemas values packed}
    (head : EncodeList c schemas values packed) (lastItem : Encode c schema v data) :
    EncodeList c (schemas ++ [schema]) (values ++ [v]) (packed ++ data) := by
  induction schemas generalizing values packed with
  | nil =>
    cases head
    simpa using (EncodeList.cons lastItem .nil)
  | cons _ _ ih =>
    cases head with
    | cons one rest =>
      rw [List.append_assoc]
      exact .cons one (ih rest)

private theorem takeNext {α : Type} {i : Nat} {xs : List α} {x : α}
    (atIndex : xs[i]? = some x) : xs.take (i + 1) = xs.take i ++ [x] := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atIndex
  rw [List.take_succ_eq_append_getElem inside, eq]

/-- For each primitive the checked access and the width guard refer to the
same field. For records the left-associated additions append one field at
a time, exactly in declaration order. -/
private theorem encode (laws : Laws view a c m)
    (checked : Wire.Encoded view a root path e schema)
    (here : At m root path v) (typed : Typed c m schema v)
    (safe : Guard view a m body root path schema)
    (run : m.packed e data) : Encode c schema v data := by
  refine Wire.Encoded.rec
    (motive_1 := fun path expr kind _ => ∀ {v data},
      At m root path v → Typed c m kind v → Guard view a m body root path kind →
      m.packed expr data → Encode c kind v data)
    (motive_2 := fun path fields i expr _ => ∀ {v data},
      (∀ f ∈ fields,
        At m root (path ++ f.name.val ++ [0#u8]) (m.project v f.name.val) ∧
        Typed c m f.schema (m.project v f.name.val) ∧
        Guard view a m body root (path ++ f.name.val ++ [0#u8]) f.schema) →
      m.packed expr data →
      EncodeList c ((fields.take i).map check.codec.Field.schema)
        ((fields.take i).map fun f => m.project v f.name.val) data)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked here typed safe run
  · intro _ _ _ call read _ _ atPath ty _ packed
    cases ty with
    | int n =>
      obtain ⟨_, operand, cast⟩ := laws.integer call packed
      have encoded := cast n ((access laws read operand).unique atPath)
      exact .int encoded.1 encoded.2
  · intro _ _ _ _ call convert read _ _ atPath ty _ packed
    cases ty with
    | bool b =>
      obtain ⟨_, operand, cast⟩ := laws.boolean call convert packed
      rw [cast b ((access laws read operand).unique atPath)]
      exact .bool b
  · intro _ _ _ call read _ _ atPath ty guarded packed
    cases ty with
    | byte b =>
      obtain ⟨_, operand, raw⟩ := laws.raw call packed
      rw [(access laws read operand).unique atPath] at raw
      obtain ⟨_, _, checks, passed⟩ := guarded
      cases checks with
      | byte stmt guard step =>
        have size := width laws atPath raw guard (passed _ _ le_rfl (by omega) stmt)
        rw [laws.byte b _ raw size]
        exact .byte b
  · intro _ _ _ n call read _ _ atPath ty guarded packed
    cases ty with
    | fixed _ bytes =>
      obtain ⟨_, operand, raw⟩ := laws.raw call packed
      rw [(access laws read operand).unique atPath] at raw
      obtain ⟨_, _, checks, passed⟩ := guarded
      cases checks with
      | fixed stmt guard step =>
        have size := width laws atPath raw guard (passed _ _ le_rfl (by omega) stmt)
        rw [laws.fixed bytes _ raw] at size ⊢
        exact .fixed n bytes size
  · intro _ _ label fields _ ih x _ atPath ty guarded packed
    cases ty with
    | «structure» _ _ _ repr clean types =>
      obtain ⟨_, _, checks, passed⟩ := guarded
      cases checks with
      | «structure» members =>
        have all := ih (v := x) (fun f mem =>
          ⟨atPath.field (clean f mem), types f mem, fieldGuard mem members passed⟩) packed
        rw [List.take_length] at all
        rw [repr]
        exact .structure label fields all
  · intro fields field _ _ firstRead _ ih _ _ valid packed
    obtain ⟨atPath, ty, guard⟩ := valid field (List.mem_of_getElem? firstRead)
    have one := ih atPath ty guard packed
    rw [show fields.take 1 = [field] from takeNext firstRead]
    simpa using (EncodeList.cons one .nil)
  · intro _ _ field _ _ _ _ member _ op _ prior ih _ _ valid packed
    obtain ⟨atPath, ty, guard⟩ := valid field (List.mem_of_getElem? member)
    obtain ⟨_, _, left, right, rfl⟩ := laws.append op packed
    rw [takeNext member, List.map_append, List.map_append]
    exact snoc (prior valid left) (ih atPath ty guard right)

theorem value (laws : Laws view a c m) (typed : Typed c m schema v)
    (lookup : m.lookup root = some v)
    (guard : Wire.GuardedWidth view a body root [] schema first last)
    (passed : Passed m body first last) (checked : Wire.Encoded view a root [] e schema)
    (run : m.packed e data) : Encode c schema v data :=
  encode laws checked (.base lookup) typed ⟨_, _, guard, passed⟩ run

private theorem pack {method : Method} {args : List V} {i : Nat} {packed : List U8}
    (laws : Laws view a c m) (actual : Arguments c m method args)
    (guards : Wire.GuardedArguments view a body 0 method.params.val first last)
    (passed : Passed m body first last)
    (checked : Wire.PackedPrefix view a method i e) (run : m.packed e packed) :
    ∃ data, packed = method.push_header.val ++ method.method_id.val ++ data ∧
      EncodeList c (method.params.val.take i) (args.take i) data := by
  induction checked generalizing packed with
  | header literal =>
    exact ⟨[], by rw [laws.literal literal run, List.append_nil], .nil⟩
  | arg i _ op member spelling expr ih =>
    obtain ⟨_, bytes, left, right, rfl⟩ := laws.append op run
    obtain ⟨prior, rfl, many⟩ := ih left
    obtain ⟨x, index, lookup, ty⟩ := actual.2 i _ _ member spelling
    have guarded := argGuard guards passed (Nat.zero_le _) member spelling
    have one := encode laws expr (.base lookup) ty guarded right
    refine ⟨prior ++ bytes, List.append_assoc _ _ _, ?_⟩
    rw [takeNext member, takeNext index]
    exact snoc many one

/-- The prefix is the exact method header and ID followed by the canonical
encoding of the complete argument list. -/
theorem arguments {method : Method} {args : List V} {packed : List U8}
    (laws : Laws view a c m) (actual : Arguments c m method args)
    (guards : Wire.GuardedArguments view a body 0 method.params.val first last)
    (passed : Passed m body first last)
    (checked : Wire.PackedPrefix view a method method.params.val.length e)
    (run : m.packed e packed) :
    ∃ data, packed = method.push_header.val ++ method.method_id.val ++ data ∧
      EncodeList c method.params.val args data := by
  obtain ⟨data, header, encoded⟩ := pack laws actual guards passed checked run
  rw [List.take_length, ← actual.1, List.take_length] at encoded
  exact ⟨data, header, encoded⟩

theorem sound : Sound where
  value := value
  arguments := arguments

end WireEncode
