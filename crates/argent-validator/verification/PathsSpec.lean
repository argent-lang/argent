import Validator

/-! Authored typed routes, as seen through the source and route readers. -/

open Aeneas Aeneas.Std Validator
open Validator.check.transport (Route RouteReader)

namespace Paths

inductive Visit (Node : Type*) where
  | statement : Node → Visit Node
  | block : List Node → Visit Node

/-- The ordered list of typed current-covenant routes in an authored body.
Each `Become` contributes one projection per route occurrence. Blocks preserve
statement order, and a conditional contributes its then arm before its else arm.
Repeated route occurrences are preserved.
Embedded Sil, serve, foreign routes and unsafe handoffs contribute no typed routes. -/
inductive Coverage (read : Node → Result (ast.Authored Node S RawRoute))
    (project : RawRoute → Result (core.result.Result Route Err)) :
    Visit Node → List Route → Prop where
  | empty : Coverage read project (.block []) []
  | cons : Coverage read project (.statement stmt) firstRoutes →
      Coverage read project (.block tail) tailRoutes →
      Coverage read project (.block (stmt :: tail)) (firstRoutes ++ tailRoutes)
  | block : read stmt = .ok (.Block body) →
      Coverage read project (.block body.val) routes →
      Coverage read project (.statement stmt) routes
  | ifThen : read stmt = .ok (.If yes none) →
      Coverage read project (.statement yes) routes →
      Coverage read project (.statement stmt) routes
  | ifElse : read stmt = .ok (.If yes (some no)) →
      Coverage read project (.statement yes) thenRoutes →
      Coverage read project (.statement no) elseRoutes →
      Coverage read project (.statement stmt) (thenRoutes ++ elseRoutes)
  | become : read stmt = .ok (.Become authored) →
      List.Forall₂ (fun raw route => project raw = .ok (.Ok route)) authored.val routes →
      Coverage read project (.statement stmt) routes
  | sil : read stmt = .ok (.Sil sil) → Coverage read project (.statement stmt) []
  | serve : read stmt = .ok .Serve → Coverage read project (.statement stmt) []
  | foreignBecome : read stmt = .ok .ForeignBecome → Coverage read project (.statement stmt) []
  | unsafeBecome : read stmt = .ok .UnsafeBecome → Coverage read project (.statement stmt) []

/-- Successful enumeration covers the entire authored body, with its result
vector giving exactly the list in the structural derivation. -/
def Sound : Prop :=
  ∀ {A R Entry Input Output Node RawRoute S E Err : Type}
    (sourceApi : ast.Source A Entry Input Output Node RawRoute S E)
    (routeApi : RouteReader R RawRoute Err) (source : A) (reader : R)
    {body : Slice Node} {routes : alloc.vec.Vec Route},
    check.transport.authored_routes sourceApi routeApi source reader body = .ok (.Ok routes) →
    Coverage (sourceApi.authored source) (routeApi.route reader) (.block body.val) routes.val

end Paths
