import BindRunSpec
import ReaderBind
import Statements
import Store

open Aeneas Aeneas.Std Validator
open FrameRun (State Related)
open ControlRun (Reader)
open Statements (View Bytes)
open TermRun (Domain Eval Preserves)
open ReaderBind

namespace BindRun

variable {B S E V TypeId : Type}
variable {api : check.bind.Syntax B S E} {a : B} {d : View S E TypeId}
variable {domain : Domain V} {scripts : Scripts V}
variable {src : Reader S Usize E V} {dst : Reader S Bytes E V}
variable {node : S} {target : Slice S} {cursor next : Usize}
variable {l : State Usize V} {r out : State Bytes V}
variable {label : Bytes} {i : Nat}

private theorem required {s : S} {pos : Nat} {op : expression.Op} {x y : E}
    (atPos : target.val[pos]? = some s)
    (shape : BinaryRequire api.astSilInst a s op x y)
    (run : Require api a domain dst target pos out) :
    ∃ e, api.astSilInst.expr a e = .ok (.Binary op x y) ∧ dst s out e (domain.flag true) := by
  obtain ⟨e, read, head⟩ := shape
  obtain ⟨t, f, atT, other, eval⟩ := run
  obtain rfl := Option.some.inj (atT.symm.trans atPos)
  cases Result.ok_injective (other.symm.trans read)
  exact ⟨_, head, eval⟩

/-- The length opcode is also the evidence of an in-range, nonnegative
index. The guard reads the actual value just installed by the retained let. -/
private theorem lengthGuard {s : S} {pos : Nat} {value : V}
    (sem : Evaluation api a domain scripts out (dst s out))
    (atPos : target.val[pos]? = some s)
    (shape : ChecksLength api.astSilInst a s label)
    (run : Require api a domain dst target pos out)
    (bound : out.frame.globals label = some value) :
    ∃ i bytes, value = domain.num (i : Nat) ∧ scripts.inputs[i]? = some bytes ∧
      bytes.length = 37 := by
  obtain ⟨op, width, index, test, opcode, ident, int⟩ := shape
  obtain ⟨_, eq, ok⟩ := required atPos test run
  obtain ⟨_, lhs, rhs⟩ := sem.equal eq ok
  obtain ⟨i, bytes, arg, lookup, len⟩ := sem.length opcode lhs
  have n := domain.num_inj (len.symm.trans (sem.integer int rhs))
  change (bytes.length : Int) = 37 at n
  exact ⟨i, bytes, (sem.ident ident arg bound).symm, lookup, by omega⟩

private theorem excludeGuard {s : S} {pos : Nat}
    (sem : Evaluation api a domain scripts out (dst s out))
    (atPos : target.val[pos]? = some s)
    (shape : ExcludesActive api.astSilInst a s label)
    (run : Require api a domain dst target pos out)
    (bound : out.frame.globals label = some (domain.num i)) :
    i ≠ scripts.active := by
  obtain ⟨index, active, test, ident, current⟩ := shape
  obtain ⟨_, ne, ok⟩ := required atPos test run
  obtain ⟨_, _, lhs, rhs, different⟩ := sem.unequal ne ok
  intro eq
  apply different
  rw [sem.ident ident lhs bound, sem.active current rhs, eq]

private theorem scriptGuard {s : S} {pos : Nat} {expected : E} {bytes : List U8}
    (sem : Evaluation api a domain scripts out (dst s out))
    (injective : Function.Injective domain.bytes)
    (atPos : target.val[pos]? = some s)
    (shape : ChecksScript api.astSilInst a s label expected)
    (run : Require api a domain dst target pos out)
    (bound : out.frame.globals label = some (domain.num i))
    (input : scripts.inputs[i]? = some bytes) :
    ∃ raw, dst s out expected raw ∧ ∀ bs, raw = domain.bytes bs → bytes = bs := by
  obtain ⟨left, right, spk, index, test, castL, castR, indexed, ident⟩ := shape
  obtain ⟨_, eq, ok⟩ := required atPos test run
  obtain ⟨_, lhs, rhs⟩ := sem.equal eq ok
  obtain ⟨_, read, asBytes⟩ := sem.cast castL lhs
  obtain ⟨j, bs, arg, lookup, val⟩ := sem.script indexed read
  obtain rfl : j = i := Int.ofNat_inj.mp (domain.num_inj (sem.ident ident arg bound))
  obtain rfl := Option.some.inj (input.symm.trans lookup)
  obtain ⟨raw, expectedValue, toBytes⟩ := sem.cast castR rhs
  exact ⟨raw, expectedValue, fun xs h => injective ((asBytes _ val).symm.trans (toBytes xs h))⟩

/-- Tie the guarded script to either the checked dynamic operand or the
fixed identity's prelude binding. The dynamic operand is evaluated at the
third require, then transported back to the incoming state. -/
private theorem expectedScript {checked : check.bind.Checked E} {retained s : S}
    {identity index expected : E} {bytes : List U8}
    (laws : Laws api a d domain scripts dst node target cursor r out)
    (call : Call api a node label identity index)
    (accepted : check.bind.check api a node target cursor = .ok (some checked))
    (first : target.val[cursor.val]? = some retained)
    (atPos : target.val[cursor.val + 3]? = some s)
    (identityCheck : ChecksIdentity a api identity expected checked.hash)
    (operand : ∀ x y, checked.hash = some (x, y) →
      Preserves (src node l) (dst retained r) x y)
    (guarded : ∃ raw, dst s out expected raw ∧ ∀ bs, raw = domain.bytes bs → bytes = bs) :
    Expected api a scripts (src node l) identity bytes := by
  have sem := laws.guard (k := 3) (by decide) le_rfl atPos
  obtain ⟨_, eval, compare⟩ := guarded
  rcases identityCheck with ⟨dynamic, callee, args, y, ctor, opcode, arg, count, pair⟩ |
    ⟨fixed, resolve, ident, _⟩
  · obtain ⟨hash, bs, run, constructed, value⟩ := sem.construct ctor opcode arg count eval
    have old := laws.stable accepted pair first atPos hash run
    exact Or.inl ⟨dynamic, hash, operand _ _ pair hash old, compare bs value ▸ constructed⟩
  · obtain ⟨bs, script, installed⟩ := laws.fixed call resolve
    have same := compare bs (sem.ident ident eval installed)
    exact Or.inr ⟨fixed, resolve, same ▸ script⟩

private theorem guarded {checked : check.bind.Checked E} {retained : S}
    {identity expected : E}
    (laws : Laws api a d domain scripts dst node target cursor r out)
    (call : Call api a node label identity checked.index.1)
    (accepted : check.bind.check api a node target cursor = .ok (some checked))
    (first : target.val[cursor.val]? = some retained)
    (guards : GuardsAt api.astSilInst a target cursor.val label checked.index.2 expected)
    (identityCheck : ChecksIdentity a api identity expected checked.hash)
    (operand : ∀ x y, checked.hash = some (x, y) →
      Preserves (src node l) (dst retained r) x y)
    (run : Target api a domain dst target cursor next r out) :
    ∃ i bytes, dst retained r checked.index.2 (domain.num (i : Nat)) ∧
      out = { r with frame := Store.put r.frame (domain.num i) (.symbol label) } ∧
      i ≠ scripts.active ∧ scripts.inputs[i]? = some bytes ∧ bytes.length = 37 ∧
      Expected api a scripts (src node l) identity bytes := by
  obtain ⟨s, exclude, len, script, atS, pos1, pos2, pos3, decl, ne, size, spk⟩ := guards
  obtain ⟨t, key, init, value, atT, read, eval, update, g1, g2, g3, _⟩ := run
  obtain rfl := Option.some.inj (atS.symm.trans first)
  obtain rfl := Option.some.inj (atT.symm.trans first)
  cases Result.ok_injective (decl.symm.trans read)
  have bound : out.frame.globals label = some value := by simp [update, Store.put]
  obtain ⟨i, bytes, rfl, lookup, length⟩ := lengthGuard
    (laws.guard (k := 2) (by decide) (by decide) pos2) pos2 size g2 bound
  have neActive := excludeGuard (laws.guard (k := 1) le_rfl (by decide) pos1) pos1 ne g1 bound
  have compare := scriptGuard (laws.guard (k := 3) (by decide) le_rfl pos3)
    laws.bytes pos3 spk g3 bound lookup
  exact ⟨i, bytes, eval, update, neActive, lookup, length,
    expectedScript laws call accepted first pos3 identityCheck operand compare⟩

/-- The p2sh_input source type and retained int type differ, so this
specialized declaration consumes the checked binder-name result directly.
The ordinary entry store operation supplies the frame invariant. -/
private theorem install {before after : check.values.Scope} {left right : check.values.Binder}
    {binding : check.values.Binding} {value : V}
    (wf : DeclareRun.Frontend d node true 0 1 before)
    (related : Related before l r)
    (source : d.binder node 0#usize = .ok (some left))
    (spelling : left.name = label)
    (resolved : d.binding left.site .Binder = .ok binding)
    (introduced : Statements.Introduces d binding left.name right.name before after)
    (update : out = { r with frame := Store.put r.frame value (.symbol label) }) :
    d.binding left.site .Binder = .ok (.Entry label) ∧
      ∃ result, FrameRun.SourceInstall d node 1 [(left.field, value)] l result ∧
        result.frame.globals label = some value ∧ Related after result out := by
  obtain ⟨entry, mode, fresh, empty⟩ :=
    wf.atBinder (i := 0#usize) (binding := binding) le_rfl (by simp) ⟨left, source, resolved⟩
  obtain ⟨symbol, rfl⟩ := mode.mp rfl
  have paired := Store.introduction related.stores (entry ▸ mode) fresh empty introduced value
  obtain ⟨same, rightName, rfl⟩ := introduced
  obtain rfl : symbol = label := same.symm.trans spelling
  obtain ⟨_, frame, _, _, write, _, _, frames⟩ := paired
  simp only [Store.targetDeclare, entry, ite_true, rightName] at frames
  refine ⟨resolved, ⟨l.keys, frame⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact .next 0#usize rfl ⟨left, .Entry _, source, resolved, rfl⟩ .done
  · exact .next 0#usize rfl ⟨left, .Entry _, source, rfl, resolved, write⟩ .done
  · simp only [Store.sourceDeclare, Option.some.injEq] at write
    simp [← write, Store.put, spelling]
  · subst out
    exact ⟨related.ids, related.labels, frames⟩

section

variable {A R T C Q M F VF Ty Field Contract Entry Input Output Auth Route
  CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
  Authored SourceRoute Key : Type}
variable {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
  {values : check.values.Values R VF TypeId S E}
  {transitions : check.transition.Syntax T Ty S E}
  {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E}
  {namesApi : check.values.Names M Key} {sourceApi : check.body.Source Q S E Authored SourceRoute}
  {readers : check.body.Readers A R T B C Q} {names : M} {key : Key}
  {before after : check.values.Scope}

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key

/-- A checked four-statement binding that succeeds in Sil installs a valid
non-active input index with exactly the script required by the source. -/
theorem step
    (wf : DeclareRun.Frontend view node true 0 1 before)
    (sem : Laws api readers.bindings view domain scripts dst node target cursor r out)
    (operands : Operands api readers.bindings src dst (fun x y =>
      check.body.Readers.term transitions api codec functionsApi values sourceApi namesApi
        readers names key before x y = .ok true) node target cursor l r)
    (checked : BodySpec.BindingCoverage functionsApi values transitions api codec namesApi sourceApi
      readers names key target node before cursor after next)
    (related : Related before l r)
    (run : Target api readers.bindings domain dst target cursor next r out) :
    ∃ result i, Source api readers.bindings view domain scripts src node l result i ∧
      Related after result out := by
  obtain ⟨matched, retained, left, right, binding, accepted, _, first, _, _, index, hash,
    lhs, _, resolved, binderName⟩ := checked
  obtain ⟨_, label, ty, init, custom, callee, args, identity, expected, customRead,
    typeName, decl, invocation, functionName, arity, identityArg, indexArg, guards, identityCheck⟩ :=
    ReaderBind.accepted readers.bindings api node target cursor matched accepted
  have call : Call api readers.bindings node label identity matched.index.1 :=
    ⟨custom, ty, init, callee, args, customRead, typeName, decl, invocation, functionName, arity,
      identityArg, indexArg⟩
  have transfer : ∀ x y, matched.hash = some (x, y) →
      Preserves (src node l) (dst retained r) x y := by
    intro x y pair
    apply operands.hash accepted first pair
    simpa only [pair] using hash
  obtain ⟨i, bytes, eval, update, inactive, input, length, script⟩ :=
    guarded sem call accepted first guards identityCheck transfer run
  have introduced : Statements.Introduces view binding left.name right.name before after :=
    Statements.binderNameSound values namesApi readers.values names key (functionsApi.command readers.syntax)
      (Preservation.Term values namesApi readers.values names key)
      (Preservation.Declared values namesApi readers.values names key) binderName
  have spelling := sem.binder decl lhs
  obtain ⟨entry, result, installed, read, frames⟩ :=
    install wf related lhs spelling resolved introduced update
  exact ⟨result, i, ⟨label, identity, matched.index.1, bytes, left, call,
    operands.index accepted first index _ eval, inactive, input, length, script, lhs,
    spelling, entry, installed, read⟩, frames⟩

end

end BindRun
