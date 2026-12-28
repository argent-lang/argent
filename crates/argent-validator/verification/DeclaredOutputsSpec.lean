import OutputReadySpec

open Aeneas Aeneas.Std Validator
open check.current (Handle)

namespace DeclaredOutputs

/-- The frontend's source and current readers enumerate the same named
outputs in source order. A source range has resolved bounds in the
modeled handle, while a singleton has none. -/
structure Aligned {A Entry Input Output Auth Route S E : Type}
    (api : ast.Source A Entry Input Output Auth Route S E) (a : A)
    (handles : Slice Output) (decls : List Handle) : Prop where
  names : OutputScans.Names api a handles decls
  cardinality (i : Nat) (decl : Handle) (node : Output) (stem : Slice U8)
      (kind : ast.Cardinality) :
    decls[i]? = some decl → handles.val[i]? = some node →
    api.output a node = .ok (stem, kind) → (kind = .Range ↔ decl.range.isSome = true)

/-- The length is the sentinel for a declaration containing only singletons. -/
def rangeIndex (decls : List Handle) : Nat :=
  decls.findIdx fun decl => decl.range.isSome

/-- For a leader with an explicit output list, the source check supplies
the declaration count and branch. The current check establishes the
unique modeled range and validates its bounds. Alignment only relates
the two frontend readers at corresponding positions. -/
def Sound : Prop :=
  ∀ {A B Decl Input Output Auth Route S E : Type}
    {api : ast.Source A Decl Input Output Auth Route S E} {boundsApi : ast.Bounds B}
    {a entry bounds cur body start stop handles},
    api.emits a entry = .ok (.Outputs handles) →
    Aligned api a handles cur.outputs.val →
    api.kind a entry = .ok .Leader →
    check.outputs.check_body api boundsApi a entry bounds body = .ok true →
    check.current.check_outputs api.SilInst a cur body start = .ok (some stop) →
    OutputReady.Source api boundsApi a entry bounds cur.outputs.val ∧
      Current.RangeLayout cur.outputs.val id (rangeIndex cur.outputs.val)

end DeclaredOutputs
