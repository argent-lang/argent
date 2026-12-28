import AccessRunSpec
import IndexRun
import FieldRun
import LocalRun
import DigestRun
import CtorRun

open Aeneas Aeneas.Std Validator TermRun
open check.values (Terms)
open check.access (Environment Matched Range)

namespace AccessRun

variable {A Ty S E V : Type} {terms : Terms A Ty S E} {a : A}
    {env : Environment} {domain : Domain V} {src dst : Eval E V}
    {P : E → Prop} {world : FieldRun.World V} {pre : SlotRun.Prelude V}

local notation "api" => terms.accessSyntaxInst
local notation "tree" => terms.accessSyntaxInst.termsTreeInst

private theorem bounded (sem : Context terms a env domain src dst P world pre)
    {r : Range} (minimum : r.minimum.val ≤ world.inputs.count r)
    (lookup : pre.lookup (AccessSpec.bytes r.count.slice) = some (domain.num (world.inputs.count r))) :
    IndexRun.Bounded tree a domain src dst r (world.inputs.count r) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, source, entries, contract, checked, calls⟩ := sem.ranges
  apply IndexRun.bounded checked minimum
  exact ⟨sem.targetSlot.literal, fun named read =>
    domain.num_inj (Option.some.inj ((sem.targetSlot.ident named read).symm.trans lookup)), calls⟩

private theorem bounds (sem : Context terms a env domain src dst P world pre) :
    SlotRun.Bounds tree a env domain src dst world.inputs :=
  fun member ranged => bounded sem (sem.inputMinimum member ranged)
    (sem.inputs.ranged member ranged).2.2

/-- Eliminate the access premise in the expression induction, including
the separate receiver matcher used for a dispatch on a consumed input. -/
theorem access {mode : Values.AccessMode} {x y : E} {hit : Matched E}
    (sem : Laws terms a env domain src dst P) (live : mode = .expression → P x)
    (checked : ValuesSpec.Access api a mode env x y hit)
    (children : Values.AccessChildren terms a (Preserves src dst) x y hit) :
    Preserves src dst x y := by
  obtain ⟨world, pre, ctx⟩ := sem
  cases mode with
  | consumedReceiver =>
    exact SlotRun.consumed (domain := domain)
      ⟨world.inputs, pre, ctx.inputs, ctx.sourceSlot, ctx.targetSlot, bounds ctx⟩ checked children
  | expression =>
    have localReads : LocalRun.Laws terms a env domain src dst :=
      ⟨_, _, _, ctx.locals, ctx.inputs, ctx.states, ctx.sourceLocal, ctx.targetSlot, ctx.targetState⟩
    change ValuesSpec.ExpressionAccess api a env x y hit at checked
    cases checked with
    | state head kind label read =>
      exact StateRun.state (domain := domain)
        ⟨_, _, _, ctx.states, ctx.sourceSlot, ctx.targetSlot, bounds ctx, ctx.sourceState, ctx.targetState⟩
        head kind label read children
    | digest head kind arity label arg lowering =>
      obtain ⟨ops, slots, source, readable, target, aligned, calls⟩ := ctx.digest
      exact DigestRun.digest (domain := domain)
        ⟨ops, slots, _, _, _, source, readable x (live rfl), target, aligned, ctx.states, ctx.targetSlot,
          ctx.targetState, calls⟩ head kind arity label arg lowering children
    | constructor _ _ id checked => exact CtorRun.constructor ctx.construction id checked children
    | activeField head kind active => exact LocalRun.activeField localReads head kind active
    | count read => exact LocalRun.count localReads read
    | field read =>
      have fields : FieldRun.Laws terms a env domain src dst :=
        ⟨world, pre, ctx.fields, ctx.inputs, ctx.states, ctx.targetSlot, ctx.targetState, bounds ctx,
          fun member range => bounded ctx (ctx.outputMinimum member range) (by
            simpa [AccessSpec.bytes, alloc.vec.Vec.deref, alloc.vec.Vec.val] using
              ctx.locals.output member range),
          ctx.sourceField, ctx.targetField⟩
      exact FieldRun.field fields read children

end AccessRun
