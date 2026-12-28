import CheckedTransactionSpec
import CheckedSpend

open Lineage (Hashes Plan Presented)
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)

namespace CheckedTransaction

/-- For each spent outpoint use the very input record already used
by the group proof. Empty outputs need no separate execution branch. -/
private theorem typed {b : Build} {h : Hashes} {p : Plan} {seen : Presented}
    {tx : Transaction} {live} {runs : Nat → Option (Input b)}
    (ledger : LedgerProjection.Valid tx live) (matched : CheckedSpend.All h p seen tx runs)
    (localStep : ¬ Boundary h p seen tx runs) :
    Lineage.TypedStep h p seen live (LedgerProjection.project tx) := by
  refine ⟨(LedgerProjection.sound ledger).1, ?_⟩
  intro input spent
  obtain ⟨i, coin, atIndex, same⟩ := LedgerProjection.spend (t := tx) spent
  obtain ⟨e, entries, resolved, k, record⟩ := matched atIndex
  refine ⟨coin, ledger.member atIndex, same, e.t.actor.val, e.d.env, record.active, ?_⟩
  rcases record.exit with handoff | ⟨routed, _⟩
  · exact False.elim (localStep ⟨i, coin, e, entries, resolved, k, atIndex, record, handoff⟩)
  · unfold ExitReplay.Routed at routed
    rwa [record.input, same] at routed

theorem sound : Sound := by
  intro b x r vm z layouts h p seen accepted fixed laws
  refine ⟨CheckedPaths.sound laws.selection accepted.selection laws.names, ?_⟩
  intro authority genesis initial live tx runs before ledger events projected next
  have matched : CheckedSpend.All h p seen (vm.ledger tx) runs :=
    CheckedSpend.sound accepted fixed laws (Lineage.sound before) ledger events
  refine ⟨matched, ?_⟩
  by_cases boundary : Boundary h p seen (vm.ledger tx) runs
  · exact .inl boundary
  have step := typed ledger matched boundary
  have artifact := (BackendRoot.sound laws.selection accepted.selection laws.backend
    accepted.products).1
  have compat := (RootFrames.sound artifact.count artifact.lookup artifact.localRoot artifact.frames).2
  have after := Lineage.Reachable.typed before laws.binding compat step
  exact .inr ⟨step, after, Lineage.sound after⟩

end CheckedTransaction
