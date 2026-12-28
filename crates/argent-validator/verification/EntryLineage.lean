import EntryLineageSpec
import EntryOutputs
import RouteStep

namespace EntryLineage

/-- Install the groups recovered by the output checker. Changing this
bookkeeping field leaves the source semantics, route operands and every
execution object unchanged. -/
theorem replay {h p seen entries bindings live tx input} {a : RouteStep.Invocation}
    {c : EntryRun.Site a} {o : EntryOutputs.Plan a}
    (spend : Spend h p seen entries bindings live tx input c o) :
    EntryWindow.Replay a c.final ∧ ∃ groups,
      RouteStep.Evidence h p seen entries bindings live tx input { a with groups := groups } := by
  obtain ⟨groups, partition, size, indices, _, replay⟩ :=
    EntryOutputs.sound spend.start spend.checked spend.body
  refine ⟨replay, groups, ?_⟩
  refine ⟨spend.entryAt, spend.member, spend.spent, spend.active, spend.checked.ledger,
    spend.primitive, ?_, indices, ?_, spend.readers, spend.inventory, spend.operands⟩
  · rw [← spend.spent]
    exact partition
  · exact size.symm ▸ spend.terminal

theorem sound : Sound := by
  intro h p seen entries bindings live tx coverage substrate spends
  apply RouteStep.sound coverage substrate
  intro input member
  rcases spends input member with empty | ⟨a, c, o, spend⟩
  · exact .inl empty
  obtain ⟨replayed, groups, evidence⟩ := replay spend
  exact .inr ⟨{ a with groups := groups }, evidence, replayed.ran⟩

end EntryLineage
