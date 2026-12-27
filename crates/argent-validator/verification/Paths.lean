import PathsSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open Validator.check.transport (Route RouteReader)
open Aeneas.Std.alloc.vec (Vec)

namespace Paths

private theorem increment {i j : Usize} (added : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [added] at arithmetic
  simpa using arithmetic.2.1

private theorem dropStep {s : Slice α} {i j : Usize} {x : α}
    (read : s.index_usize i = .ok x) (added : (i + 1#usize : Result Usize) = .ok j) :
    s.val.drop i.val = x :: s.val.drop j.val := by
  obtain ⟨live, indexed⟩ := List.getElem?_eq_some_iff.mp (sliceIndex read)
  rw [List.drop_eq_getElem_cons live, indexed, increment added]

private theorem dropEnd {s : Slice α} {i : Usize} (done : ¬ i < s.len) :
    s.val.drop i.val = [] := by
  apply List.drop_eq_nil_of_le
  have ended : s.len.val ≤ i.val := Nat.le_of_not_gt done
  simpa using ended

private theorem pushContents {before after : Vec Route} {route : Route}
    (pushed : before.push route = .ok after) : after.val = before.val ++ [route] := by
  unfold Vec.push at pushed
  dsimp only at pushed
  split at pushed
  · have eq := Result.ok_injective pushed
    rw [← eq, Vec.from_val, List.concat_eq_append]
  · simp at pushed

section
variable {R RawRoute Err : Type*} (routeApi : RouteReader R RawRoute Err) (reader : R)

local notation "projected" =>
  List.Forall₂ (fun raw route => routeApi.route reader raw = Result.ok (core.result.Result.Ok route))

/-- The loop appends the projections of exactly the remaining route slice. -/
private theorem routesFromSound (authored : Slice RawRoute) (i : Usize) (before after : Vec Route)
    (accepted : check.transport.read_routes_loop routeApi reader authored before i = .ok (.Ok (), after)) :
    ∃ emitted, projected (authored.val.drop i.val) emitted ∧ after.val = before.val ++ emitted := by
  rw [check.transport.read_routes_loop.eq_1] at accepted
  split at accepted
  · obtain ⟨raw, indexed, h⟩ := bindOk accepted
    obtain ⟨result, resolved, h⟩ := bindOk h
    cases result with
    | Err error => simp at h
    | Ok route =>
      obtain ⟨mid, pushed, h⟩ := bindOk h
      obtain ⟨j, added, h⟩ := bindOk h
      obtain ⟨tail, projectedTail, contents⟩ := routesFromSound authored j mid after h
      rw [dropStep indexed added]
      exact ⟨route :: tail, .cons resolved projectedTail, by
        rw [contents, pushContents pushed, List.append_assoc]
        rfl⟩
  · rename_i done
    simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at accepted
    rw [dropEnd done]
    exact ⟨[], .nil, by simp [accepted]⟩
termination_by authored.val.length - i.val
decreasing_by
  rw [increment added]
  have bound := (List.getElem?_eq_some_iff.mp (sliceIndex indexed)).choose
  omega

end

open Lean.Order Aeneas.Data.Coinductive in
unseal Result in
/-- A successful result of a fixpoint chain already appears in some
approximation. This gives induction even for opaque source node types. -/
private theorem returnedMember {approximations : Result α → Prop} {value : α}
    {ordered : chain approximations} (returned : CCPO.csup ordered = .ok value) :
    approximations (.ok value) :=
  ITree.csup_ret_mem ordered returned

section
variable {A R Entry Input Output Node RawRoute S E Err : Type*}
variable (sourceApi : ast.Source A Entry Input Output Node RawRoute S E)
  (routeApi : RouteReader R RawRoute Err) (source : A) (reader : R)

local notation "covered" => Coverage (sourceApi.authored source) (routeApi.route reader)
local notation "readBlock" => check.transport.read_block sourceApi routeApi source reader

/-- Every successful traversal appends one structural route list to the
initial accumulator. The block-loop invariant starts at its current cursor. -/
private theorem blockSound :
    ∀ body before after, readBlock body before = .ok (.Ok (), after) →
      ∃ emitted, covered (.block body.val) emitted ∧ after.val = before.val ++ emitted := by
  apply check.transport.read_block.fixpoint_induct sourceApi routeApi source reader
    (motive_1 := fun f => ∀ body before i after, f body before i = .ok (.Ok (), after) →
      ∃ emitted, covered (.block (body.val.drop i.val)) emitted ∧ after.val = before.val ++ emitted)
    (motive_2 := fun f => ∀ stmt before after, f stmt before = .ok (.Ok (), after) →
      ∃ emitted, covered (.statement stmt) emitted ∧ after.val = before.val ++ emitted)
    (motive_3 := fun f => ∀ body before after, f body before = .ok (.Ok (), after) →
      ∃ emitted, covered (.block body.val) emitted ∧ after.val = before.val ++ emitted)
  case adm_1 =>
    -- Evaluate the chain at the call arguments, then recover the original
    -- approximation that returned the successful value.
    intro approximations ordered all body before i after h
    simp only [← Lean.Order.fun_csup_eq, Lean.Order.fun_csup] at h
    obtain ⟨_, member, call⟩ := returnedMember h
    obtain ⟨_, member, rfl⟩ := member
    obtain ⟨f, member, rfl⟩ := member
    exact all f member body before i after call
  case adm_2 | adm_3 =>
    intro approximations ordered all node before after h
    simp only [← Lean.Order.fun_csup_eq, Lean.Order.fun_csup] at h
    obtain ⟨_, member, call⟩ := returnedMember h
    obtain ⟨f, member, rfl⟩ := member
    exact all f member node before after call
  case h_1 =>
    intro loop statement loopIH statementIH body before i after h
    dsimp only at h
    split at h
    · obtain ⟨stmt, indexed, h⟩ := bindOk h
      obtain ⟨⟨result, mid⟩, checked, h⟩ := bindOk h
      cases result with
      | Err error => simp at h
      | Ok value =>
        cases value
        obtain ⟨j, added, h⟩ := bindOk h
        obtain ⟨head, coveredHead, first⟩ := statementIH stmt before mid checked
        obtain ⟨tail, coveredTail, rest⟩ := loopIH body mid j after h
        rw [dropStep indexed added]
        exact ⟨head ++ tail, .cons coveredHead coveredTail, by rw [rest, first, List.append_assoc]⟩
    · rename_i done
      simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
      rw [dropEnd done]
      exact ⟨[], .empty, by simp [h]⟩
  case h_2 =>
    intro statement block statementIH blockIH stmt before after h
    obtain ⟨shape, read, h⟩ := bindOk h
    cases shape with
    | Become authored =>
      obtain ⟨emitted, projected, appended⟩ :=
        routesFromSound routeApi reader authored 0#usize before after h
      exact ⟨emitted, .become read (by simpa using projected), appended⟩
    | Block body =>
      obtain ⟨emitted, bodyCovered, appended⟩ := blockIH body before after h
      exact ⟨emitted, .block read bodyCovered, appended⟩
    | If yes no =>
      obtain ⟨⟨result, mid⟩, checked, h⟩ := bindOk h
      cases result with
      | Err error => simp at h
      | Ok value =>
        cases value
        obtain ⟨thenRoutes, thenCovered, thenAppended⟩ := statementIH yes before mid checked
        cases no with
        | none =>
          dsimp only at h
          simp at h
          exact ⟨thenRoutes, .ifThen read thenCovered, by rw [← h, thenAppended]⟩
        | some no =>
          obtain ⟨elseRoutes, elseCovered, elseAppended⟩ := statementIH no mid after h
          exact ⟨thenRoutes ++ elseRoutes, .ifElse read thenCovered elseCovered, by
            rw [elseAppended, thenAppended, List.append_assoc]⟩
    | Sil _ => exact ⟨[], .sil read, by simp_all⟩
    | Serve => exact ⟨[], .serve read, by simp_all⟩
    | ForeignBecome => exact ⟨[], .foreignBecome read, by simp_all⟩
    | UnsafeBecome => exact ⟨[], .unsafeBecome read, by simp_all⟩
  case h_3 =>
    intro loop loopIH body before after h
    simpa using loopIH body before 0#usize after h

end

/-- The returned vector contains every typed route in the authored body,
in source order, including both arms of each conditional. -/
theorem sound : Sound := by
  intro A R Entry Input Output Node RawRoute S E Err sourceApi routeApi source reader body routes h
  unfold check.transport.authored_routes at h
  obtain ⟨⟨result, after⟩, checked, h⟩ := bindOk h
  cases result with
  | Err error => simp at h
  | Ok value =>
    cases value
    simp at h
    subst after
    obtain ⟨emitted, coveredBody, appended⟩ :=
      blockSound sourceApi routeApi source reader body _ routes checked
    have contents : routes.val = emitted := by simpa using appended
    exact contents ▸ coveredBody

/-- A nonempty suffix gives a valid array access and a safe advance. -/
private theorem readStep {s : Slice α} {i : Usize} {x : α} {xs : List α}
    (remaining : s.val.drop i.val = x :: xs) :
    i < s.len ∧ s.index_usize i = .ok x ∧
      ∃ j, (i + 1#usize : Result Usize) = .ok j ∧ s.val.drop j.val = xs := by
  have live : i.val < s.val.length := by
    by_cases live : i.val < s.val.length
    · exact live
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt live)] at remaining
      exact (List.cons_ne_nil _ _ remaining.symm).elim
  obtain ⟨seen, indexed, _⟩ := specReturn (Slice.index_usize_spec s i live)
  have lengthBound := s.length_ineq
  have canAdvance : i.val + (1#usize : Usize).val ≤ Usize.max := by
    simp
    omega
  obtain ⟨j, added, _⟩ := specReturn (Usize.add_spec canAdvance)
  obtain ⟨rfl, tail⟩ := List.cons.inj (remaining.symm.trans (dropStep indexed added))
  exact ⟨by simpa using live, indexed, j, added, tail.symm⟩

private theorem endOfSlice {s : Slice α} {i : Usize} (empty : s.val.drop i.val = []) :
    ¬ i < s.len := by
  intro live
  have bound : i.val < s.val.length := by simpa using live
  rw [List.drop_eq_getElem_cons bound] at empty
  exact List.cons_ne_nil _ _ empty

section
variable {R RawRoute Err : Type*} (routeApi : RouteReader R RawRoute Err) (reader : R)

/-- Replay the pairwise route projections from the current position. -/
private theorem routesFromComplete (authored : Slice RawRoute) {suffix : List RawRoute}
    {emitted : List Route}
    (projections : List.Forall₂ (fun raw route => routeApi.route reader raw = .ok (.Ok route))
      suffix emitted) :
    ∀ (i : Usize) (before : Vec Route), authored.val.drop i.val = suffix →
      before.val.length + emitted.length ≤ Usize.max →
      ∃ after, check.transport.read_routes_loop routeApi reader authored before i = .ok (.Ok (), after) ∧
        after.val = before.val ++ emitted := by
  induction projections with
  | nil =>
    intro i before empty _
    exact ⟨before, by rw [check.transport.read_routes_loop.eq_1, ite_eq_right (endOfSlice empty)], by simp⟩
  | @cons raw route tail rest read _ ih =>
    intro i before remaining room
    obtain ⟨live, indexed, j, added, next⟩ := readStep remaining
    have pushRoom : before.val.length < Usize.max := by
      simp only [List.length_cons] at room
      omega
    obtain ⟨mid, pushed, midContents⟩ := specReturn (Vec.push_spec before route pushRoom)
    have restRoom : mid.val.length + rest.length ≤ Usize.max := by
      simp only [midContents, List.length_append, List.length_singleton]
      simp only [List.length_cons] at room
      omega
    obtain ⟨after, readTail, appended⟩ := ih j mid next restRoom
    refine ⟨after, ?_, ?_⟩
    · rw [check.transport.read_routes_loop.eq_1, ite_eq_left live]
      simp only [indexed, read, pushed, added, bind_ok, readTail]
    · rw [appended, midContents, List.append_assoc]
      rfl

end

section
variable {A R Entry Input Output Node RawRoute S E Err : Type*}
variable (sourceApi : ast.Source A Entry Input Output Node RawRoute S E)
  (routeApi : RouteReader R RawRoute Err) (source : A) (reader : R)

local notation "covered" => Coverage (sourceApi.authored source) (routeApi.route reader)
local notation "readStatement" => check.transport.read_statement sourceApi routeApi source reader
local notation "readBlockLoop" => check.transport.read_block_loop sourceApi routeApi source reader

/-- Execute a finite structural derivation. A block derivation can be replayed
at any cursor whose remaining statements agree with that derivation. -/
private theorem walkComplete {visit : Visit Node} {emitted : List Route}
    (derivation : covered visit emitted) :
    match visit with
    | .statement stmt => ∀ (before : Vec Route), before.val.length + emitted.length ≤ Usize.max →
        ∃ after, readStatement stmt before = .ok (.Ok (), after) ∧
          after.val = before.val ++ emitted
    | .block nodes => ∀ (body : Slice Node) (i : Usize) (before : Vec Route),
        body.val.drop i.val = nodes → before.val.length + emitted.length ≤ Usize.max →
        ∃ after, readBlockLoop body before i = .ok (.Ok (), after) ∧
          after.val = before.val ++ emitted := by
  induction derivation with
  | empty =>
    intro body i before remaining _
    exact ⟨before, by rw [check.transport.read_block_loop.eq_1, ite_eq_right (endOfSlice remaining)], by simp⟩
  | cons _ _ stmtIH tailIH =>
    intro body i before remaining room
    obtain ⟨live, indexed, j, added, next⟩ := readStep remaining
    simp only [List.length_append] at room
    obtain ⟨mid, readHead, headContents⟩ := stmtIH before (by omega)
    obtain ⟨after, readTail, appended⟩ :=
      tailIH body j mid next (by simpa [headContents, Nat.add_assoc] using room)
    refine ⟨after, ?_, by rw [appended, headContents, List.append_assoc]⟩
    rw [check.transport.read_block_loop.eq_1, ite_eq_left live]
    simp only [indexed, readHead, added, bind_ok]
    exact readTail
  | @block stmt body routes read _ ih =>
    intro before room
    obtain ⟨after, checked, appended⟩ := ih body 0#usize before (by simp) room
    refine ⟨after, ?_, appended⟩
    rw [check.transport.read_statement.eq_1]
    simp only [read, bind_ok, check.transport.read_block.eq_1, checked]
  | ifThen read _ ih =>
    intro before room
    obtain ⟨after, checked, appended⟩ := ih before room
    refine ⟨after, ?_, appended⟩
    rw [check.transport.read_statement.eq_1]
    simp only [read, bind_ok, checked]
    rfl
  | ifElse read _ _ yesIH noIH =>
    intro before room
    simp only [List.length_append] at room
    obtain ⟨mid, checkedYes, yesContents⟩ := yesIH before (by omega)
    obtain ⟨after, checkedNo, appended⟩ :=
      noIH mid (by simpa [yesContents, Nat.add_assoc] using room)
    refine ⟨after, ?_, by rw [appended, yesContents, List.append_assoc]⟩
    rw [check.transport.read_statement.eq_1]
    simp only [read, bind_ok, checkedYes]
    exact checkedNo
  | @become stmt authored routes read projections =>
    intro before room
    obtain ⟨after, checked, appended⟩ := routesFromComplete routeApi reader authored projections
      0#usize before (by simp) room
    refine ⟨after, ?_, appended⟩
    rw [check.transport.read_statement.eq_1]
    simp only [read, bind_ok, check.transport.read_routes, checked]
  | sil read | serve read | foreignBecome read | unsafeBecome read =>
    intro before _
    refine ⟨before, ?_, by simp⟩
    rw [check.transport.read_statement.eq_1]
    simp only [read, bind_ok]

/-- A structural route list represented by a vector is returned by the
enumerator. The vector supplies the length bound for all intermediate pushes. -/
theorem complete {body : Slice Node} {routes : Vec Route}
    (derivation : covered (.block body.val) routes.val) :
    check.transport.authored_routes sourceApi routeApi source reader body = .ok (.Ok routes) := by
  let empty := Vec.new Route
  have room : empty.val.length + routes.val.length ≤ Usize.max := by
    simp [empty]
  obtain ⟨after, checked, appended⟩ := walkComplete sourceApi routeApi source reader derivation
    body 0#usize empty (by simp) room
  have same : after = routes := Vec.ext _ _ (by simpa [empty] using appended)
  subst after
  dsimp only [empty] at checked
  simp only [check.transport.authored_routes, check.transport.read_block.eq_1, checked, bind_ok]
  rfl

/-- The structural traversal characterizes enumeration exactly. -/
theorem authoredRoutesIff {body : Slice Node} {routes : Vec Route} :
    check.transport.authored_routes sourceApi routeApi source reader body = .ok (.Ok routes) ↔
      covered (.block body.val) routes.val :=
  ⟨sound sourceApi routeApi source reader, complete sourceApi routeApi source reader⟩

end

end Paths
