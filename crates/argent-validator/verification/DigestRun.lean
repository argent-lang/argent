import DigestRunSpec
import DigestUse
import Digest
import StateRun

open Aeneas Aeneas.Std Validator TermRun
open DigestSpec DigestSpec.Execution
open check.values (Terms)

namespace DigestRun

/-- Closure under the packing constructors, read backwards. This
interpretation can hold for several values if the node never executes. -/
private def Returns (dst : Eval E V) (e : E) (v : V) : Prop :=
  ∀ actual, dst e actual → actual = v

variable {B Ty S E V : Type} {terms : Terms B Ty S E} {b : B}
    {ops : Primitives V} {dst : Eval E V}

private theorem closure (sem : Target terms b dst ops) :
    Evaluation terms.accessSyntaxInst.termsTreeInst b ops (Returns dst) where
  field read known _ run := by
    obtain ⟨x, actual, rfl⟩ := sem.field read run
    rw [known x actual]
  empty empty _ run := sem.empty empty run
  concat read left right _ run := by
    obtain ⟨xs, ys, l, r, rfl⟩ := sem.concat read run
    rw [sem.array_inj (left _ l), sem.array_inj (right _ r)]
  encode read known _ run := by
    obtain ⟨x, actual, rfl⟩ := sem.encode read run
    rw [known x actual]
  hash read known _ run := by
    obtain ⟨xs, actual, rfl⟩ := sem.hash read run
    rw [sem.array_inj (known _ actual)]

private theorem projection {t : check.terms.Tree B Ty S E} {env input slot e}
    (read : Projection t b env input slot e) : FieldReadSpec.Projection t b env input slot e := by
  unfold Projection at read
  unfold FieldReadSpec.Projection
  cases access : slot.access <;> rw [access] at read
  case Unavailable => exact read
  case Opened => exact read
  case Physical =>
    cases origin : input.origin <;> rw [origin] at read
    case Active => exact read
    case External =>
      obtain ⟨enabled, receiver, ⟨field, arg⟩, named⟩ := read
      exact ⟨enabled, field, receiver, arg, named⟩

theorem digest {B Ty S E V : Type} {terms : Terms B Ty S E} {b : B}
    {env : check.access.Environment} {src dst : Eval E V} {x y h operand hit}
    {domain : Domain V} (sem : Laws terms b env src dst domain)
    (head : terms.accessSyntaxInst.termsTreeInst.head b x = .ok h)
    (kind : h.kind = .Call) (arity : h.arity = 1#usize)
    (label : AccessSpec.bytes h.name = AccessSpec.spelling "digest")
    (_operand : AccessSpec.Child terms.accessSyntaxInst.termsTreeInst b x 0#usize operand)
    (lowered : Lowering terms.accessSyntaxInst b env x y hit)
    (children : Values.AccessChildren terms b (Preserves src dst) x y hit) :
    Preserves src dst x y := by
  intro answer evaluated
  obtain ⟨ops, slots, bindings, pre, records, source, readable, target, aligned, states, ids, fields, calls⟩ := sem
  have root : Named terms.accessSyntaxInst.termsTreeInst b x .Call 1#usize (spelling "digest") :=
    ⟨h, head, kind, arity, label⟩
  cases lowered with
  | @input arg handle payload input decl _ atArg state resolved authored single selected hash parts _ =>
    obtain ⟨_, id, _, _, row⟩ := resolved.2
    have member := List.mem_iff_getElem?.mpr ⟨id.val, row⟩
    have facts : InputBindings terms.accessSyntaxInst.termsTreeInst b env input decl.fields.val
        (Returns dst) (slots input) := by
      constructor
      · intro field slot e belongs found direct read current run
        rw [aligned.direct member single authored selected belongs found direct]
        obtain ⟨i, entry, _⟩ := found
        exact StateRun.projection states ids fields member single (List.mem_iff_getElem?.mpr ⟨i, entry⟩)
          (projection read) run
      · intro field slot nested id components e belongs found expanded opened named current run
        exact Option.some.inj ((ids.ident named run).symm.trans
          (aligned.expanded member single authored selected belongs found expanded opened))
    obtain ⟨data, physical, computed⟩ := Digest.singleton_executes
      (state := decl) (closure target) facts hash parts
    rw [computed answer evaluated]
    exact source.input ⟨root, atArg⟩ state resolved authored single selected physical
  | @inline arg base id _ atArg selected inline fromRoot obligations =>
    obtain ⟨record, read, unique⟩ := readable ⟨root, atArg⟩ selected inline
    have compared : ∀ e, base = some e → Returns dst e record := by
      intro e selectedRoot actual run
      have pair := obligations.1
      rw [selectedRoot] at pair
      exact unique actual (children.1 arg e pair actual run)
    obtain ⟨data, physical, computed⟩ := Digest.inline_executes (closure target)
      (fun first next valid _ run => valid _ (target.ident next first run)) compared fromRoot
    rw [computed answer evaluated]
    exact source.record ⟨root, atArg⟩ (.inl selected) read physical
  | @helper arg retained id decl lhs atArg selected row schema unary obligations =>
    obtain ⟨A, Obs, Observed, Spawn, Out, F, C, Entry, Input, Output, Auth, Route, D, H,
      inv, a, contract, layout, d, catalog, agree, site⟩ := calls
    obtain ⟨visible, semantics⟩ := site row unary evaluated
    obtain ⟨original, actual, record, data, pair, value, physical, eq⟩ :=
      DigestUse.sound inv a contract terms.accessSyntaxInst b layout d env ops dst catalog
        (.helper lhs atArg selected row schema unary obligations)
        obligations.2.2.2 visible agree semantics evaluated
    cases Option.some.inj (pair.symm.trans obligations.1)
    rw [eq]
    exact source.record ⟨root, atArg⟩ selected (children.1 _ _ pair _ value) physical

end DigestRun
