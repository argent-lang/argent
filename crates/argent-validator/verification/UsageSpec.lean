import ValuesSpec

open Aeneas Aeneas.Std Validator
open Validator.check.values (Terms Scope)

namespace Usage

/-- Closure under the source operands and the extra pair returned by
the access reader in this scope. No target expression has to satisfy P. -/
structure Closed {A Ty S E : Type} (terms : Terms A Ty S E) (a : A)
    (scope : Scope) (P : E → Prop) : Prop where
  child : ∀ {e i x}, P e → Values.Operand terms a e i x → P x
  pair : ∀ {e f env mode hit x y}, P e → scope.environment = some env →
    ValuesSpec.Access terms.accessSyntaxInst a mode env e f hit →
    hit.pair = some (x, y) → P x

/-- Source expressions reached from one statement in its lexical scope.
The access reader may select a nested comparison at either access mode. -/
inductive InStatement {A Ty S E : Type} (terms : Terms A Ty S E) (a : A)
    (scope : Scope) (s : S) : E → Prop where
  | operand : terms.accessSyntaxInst.termsTreeInst.operand a s i = .ok (some x) →
      InStatement terms a scope s x
  | child : InStatement terms a scope s e → Values.Operand terms a e i x →
      InStatement terms a scope s x
  | pair : InStatement terms a scope s e → scope.environment = some env →
      ValuesSpec.Access terms.accessSyntaxInst a mode env e f hit →
      hit.pair = some (x, y) → InStatement terms a scope s x

end Usage
