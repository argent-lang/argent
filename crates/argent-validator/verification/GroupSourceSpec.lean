import Semantics

open Aeneas Aeneas.Std Validator

namespace GroupSource

/-- The source facts enforced for a successful ordinary group. The fixed size
uses the source input slice, and delegate membership uses the actor's entries. -/
def Permits {A B Decl Input Output Auth Route S E : Type}
    (api : ast.Source A Decl Input Output Auth Route S E) (boundsApi : ast.Bounds B)
    (a : A) (entry : Decl) (bounds : B) (entries : Slice Decl) (isLeader : Bool)
    (position size : Nat) : Prop :=
  (∀ {consumes}, api.inputs a entry = .ok consumes → consumes.val ≠ [] →
    position = 0 ∧ (check.groups.has_range api a consumes = .ok false →
      size = consumes.val.length + 1)) ∧
  (∀ {consumes}, api.inputs a entry = .ok consumes → isLeader = true →
    consumes.val = [] → size = 1) ∧
  (∀ {emits}, (∃ other ∈ entries.val, api.kind a other = .ok .Delegate) →
    check.outputs.declared api boundsApi a entry bounds = .ok (some emits) →
    Outputs.allowed 0 emits → position = 0) ∧
  (∃ consumes, api.inputs a entry = .ok consumes)

def Sound : Prop :=
  ∀ {A B Decl Input Output Auth Route S E : Type}
    {api : ast.Source A Decl Input Output Auth Route S E} {boundsApi : ast.Bounds B}
    {a : A} {entry : Decl} {bounds : B} {entries : Slice Decl} {isLeader : Bool}
    {position size : Nat} {source : groups.Inputs},
    check.groups.required api boundsApi a entry bounds entries isLeader = .ok (some source) →
    Groups.allowed position size source → position < size →
    Permits api boundsApi a entry bounds entries isLeader position size

end GroupSource
