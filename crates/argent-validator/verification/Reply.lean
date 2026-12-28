import ReplySpec
import WirePair
import WireAlias
import ServeRun

open Aeneas Aeneas.Std Validator

namespace Reply

theorem unique {V : Type} {c : WireValue.Codec V} {active mode receiver i j}
    (first : InputSelect.Selected c active mode receiver i)
    (second : InputSelect.Selected c active mode receiver j) : i = j := by
  cases mode with
  | Covenant =>
    obtain ⟨⟨_, a⟩, _⟩ := first
    obtain ⟨⟨_, b⟩, _⟩ := second
    exact (List.cons.inj (Option.some.inj (a.symm.trans b))).1
  | P2sh =>
    change receiver = c.domain.num i at first
    change receiver = c.domain.num j at second
    exact Int.ofNat_inj.mp (c.domain.num_inj (first.symm.trans second))

theorem sound : Sound := by
  intro A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D DM Id Err EntryModel
    functionsApi values transitions bindings codec namesApi sourceApi readers names key
    call scripts eval tx method mode receiver args result scan dm owner body
    entry position node stmts answer before after block serve bus script data l r exit d
    caller selected input prelude schema domain site param checked laws context frames busRead executed
  obtain ⟨j, _, slot, atSlot, read⟩ := caller
  have eq := unique slot selected
  subst j
  cases Option.some.inj (input.symm.trans atSlot)
  obtain ⟨out, received, provided, done, observed, post, framesAfter, source⟩ :=
    ServeRun.sound functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eval tx.codec
      domain site param checked laws context frames busRead executed
  have aligned := WireAlias.observed schema observed
  obtain ⟨rfl, rfl⟩ :=
    WirePair.sound functionsApi.astProgramInst readers.syntax entry scan dm owner body
      script data position (tx.schema method) tx.codec prelude read aligned
  exact ⟨out, post, done, framesAfter, source⟩

end Reply
