import LedgerProjectionSpec

open Lineage (Coin Continuation Tx)

namespace LedgerProjection

variable {t : Transaction} {live : List Coin}

theorem spend {input} (atInput : input ∈ (project t).spends) :
    ∃ i coin, spentAt t i = some coin ∧ coin.outpoint = input := by
  obtain ⟨o, member, found⟩ := List.mem_filterMap.mp atInput
  obtain ⟨i, pos⟩ := List.mem_iff_getElem?.mp member
  cases o with
  | none => cases found
  | some c => exact ⟨i, c, by simp [spentAt, pos], Option.some.inj found⟩

theorem substrate (ok : Valid t live) : Lineage.Substrate live (project t) := by
  constructor
  · intro input h
    obtain ⟨_, coin, read, same⟩ := spend (t := t) h
    exact ⟨coin, ok.member read, same⟩
  · intro out h
    obtain ⟨payment, _, selected⟩ := List.mem_filterMap.mp h
    unfold continuation at selected
    cases byInput : payment.authorizer with
    | none => simp [byInput] at selected
    | some i =>
      cases pos : t.inputs[i]? with
      | none => simp [byInput, spentAt, pos] at selected
      | some slot =>
        cases slot with
        | none => simp [byInput, spentAt, pos] at selected
        | some coin =>
          simp [byInput, spentAt, pos] at selected
          subst out
          exact List.mem_filterMap.mpr ⟨_, List.mem_iff_getElem?.mpr ⟨i, pos⟩, rfl⟩

private def coins (t : Transaction) (input : Nat) (outs : List Payment) : List Coin :=
  ((outs.filterMap (continuation t)).filter (fun o => o.owner == input)).map Continuation.coin

private theorem either {a : Coin} {i : Nat} (ok : Valid t live) (atI : spentAt t i = some a)
    (out : Payment) (tail : List Payment) :
    coins t a.outpoint (out :: tail) =
      if out.authorizer = some i then out.coin :: coins t a.outpoint tail
      else coins t a.outpoint tail := by
  by_cases own : out.authorizer = some i
  · simp [coins, continuation, own, atI]
  cases auth : out.authorizer with
  | none => simp [coins, continuation, auth]
  | some j =>
    have diff : j ≠ i := fun eq => own (auth.trans (congrArg some eq))
    cases pos : spentAt t j with
    | none => simp [coins, continuation, pos, diff, auth]
    | some other =>
      have different : other.outpoint ≠ a.outpoint :=
        fun eq => own (auth.trans (congrArg some (ok.unique pos atI eq)))
      simp [coins, continuation, pos, diff, auth, different]

private theorem indices {a : Coin} {i : Nat} (ok : Valid t live) (atI : spentAt t i = some a)
    (outs : List Payment) :
    (coins t a.outpoint outs).length = (positions i outs).length ∧
    ∀ {k : Nat} {coin : Coin}, (coins t a.outpoint outs)[k]? = some coin →
      ∃ j : Nat, (positions i outs)[k]? = some j ∧ (outs.map Payment.coin)[j]? = some coin := by
  induction outs with
  | nil => simp [coins, positions]
  | cons out tail ih =>
    rw [either ok atI, positions, List.map_cons]
    obtain ⟨size, lookup⟩ := ih
    have later : ∀ {k : Nat} {coin : Coin}, (coins t a.outpoint tail)[k]? = some coin →
        ∃ j : Nat, ((positions i tail).map Nat.succ)[k]? = some j ∧
          (out.coin :: tail.map Payment.coin)[j]? = some coin := by
      intro k coin found
      obtain ⟨j, index, value⟩ := lookup found
      exact ⟨j+1, by simp [index], value⟩
    by_cases own : out.authorizer = some i
    · simp only [ite_eq_left own]
      refine ⟨by simp [size], ?_⟩
      intro k coin found
      cases k with
      | zero => exact ⟨0, rfl, found⟩
      | succ k => exact later found
    · simp only [ite_eq_right own]
      exact ⟨by simp [size], later⟩

theorem sound : Sound := by
  intro t live valid
  refine ⟨substrate valid, ?_⟩
  intro V w read
  obtain ⟨size, lookup⟩ := indices valid read.active t.outputs
  refine ⟨size, ?_⟩
  intro k coin found
  obtain ⟨i, pos, selected⟩ := lookup found
  exact ⟨i, (read.lookup k).trans pos, by rw [read.outputs]; exact selected⟩

end LedgerProjection
