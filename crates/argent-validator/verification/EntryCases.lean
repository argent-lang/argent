import EntryCasesSpec
import Body

open Aeneas Aeneas.Std Aeneas.Std.WP Validator BodySpec ReaderProof

namespace EntryCases

private theorem different {l r : Slice U8}
    (run : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 l r = .ok false) :
    l.val ≠ r.val := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 l r
    (fun _ _ => by simp [spec_ok])
  rw [run, spec_ok] at spec
  intro same
  exact Bool.false_ne_true (spec.mpr (Slice.ext _ _ same))

variable {A V T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
  CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
  S E Authored SourceRoute Key : Type}
variable {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
  {values : check.values.Values V VF TypeId S E}
  {transitions : check.transition.Syntax T Ty S E}
  {bindings : check.bind.Syntax B S E}
  {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E}
  {namesApi : check.values.Names M Key} {sourceApi : check.body.Source Q S E Authored SourceRoute}
  {readers : check.body.Readers A V T B C Q} {names : M} {key : Key}

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax
  readers.values names key
local notation "unrestricted" => check.body.Readers.unrestricted transitions bindings codec
  functionsApi values sourceApi readers

private theorem marker {node : S} (run : unrestricted node = .ok true) :
    Marker view node := by
  unfold check.body.Readers.unrestricted at run
  obtain ⟨cmd, read, same⟩ := bindOk run
  cases cmd <;> try (solve | simp at same)
  refine ⟨_, _, read, ?_⟩
  simp only [lift, bind_ok] at same
  rw [byteEq _ _ same]
  decide

private theorem notMarker {node : S} (run : unrestricted node = .ok false) :
    ¬ Marker view node := by
  rintro ⟨label, count, read, spelling⟩
  change functionsApi.command readers.syntax node = .ok (.Call label count) at read
  unfold check.body.Readers.unrestricted at run
  simp only [read, lift, bind_ok] at run
  exact different run (spelling.trans (by decide))

private theorem notBinding {a : B} {node : S}
    (run : check.bind.is_binding bindings a node = .ok false) : ¬ Binding bindings a node := by
  rintro ⟨ty, read, spelling⟩
  unfold check.bind.is_binding at run
  simp only [read, lift, bind_ok] at run
  exact different run (spelling.trans (by decide))

private theorem ordinary {node : S}
    (run : check.body.Readers.control transitions bindings codec functionsApi values sourceApi
      readers node = .ok false) :
    ∀ cmd, functionsApi.command readers.syntax node = .ok cmd → Statements.bodies cmd = [] := by
  intro cmd read
  unfold check.body.Readers.control at run
  rw [read] at run
  cases cmd <;> first | rfl | simp at run

/-- The single-statement case has passed both source exclusions. Its ordinary
path contains no child blocks, while the control path exposes their coverage. -/
theorem step {target : Slice S} {node : S} {position cursor next : Usize} {before after : Scope}
    (h : SilStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target node position before cursor after next) :
    (Marker view node ∧ after = before ∧ next = cursor) ∨
    BindingCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target node before cursor after next ∨
    (¬ Marker view node ∧ ¬ Binding bindings readers.bindings node ∧
      ∃ retained, target.val[cursor.val]? = some retained ∧ next.val = cursor.val + 1 ∧
        ((Statements.Walk view (.statement node retained) before after ∧
          ∀ cmd, (view).command node = .ok cmd → Statements.bodies cmd = []) ∨
          SilControlCoverage functionsApi values transitions bindings codec namesApi sourceApi
            readers names key node retained before after)) := by
  unfold SilStep at h
  rw [check.body.Readers.sil_at.eq_def] at h
  obtain ⟨isMarker, readMarker, h⟩ := bindOk h
  cases isMarker
  case true =>
    obtain ⟨eq, restored⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨marker readMarker, restored.symm, (Option.some.inj eq).symm⟩
  obtain ⟨isBinding, readBinding, h⟩ := bindOk h
  cases isBinding
  case true => exact .inr (.inl (Body.bindingAtSound h))
  obtain ⟨_ | actual, readActual, h⟩ := bindOk h
  · simp at h
  obtain ⟨isControl, readControl, h⟩ := bindOk h
  obtain ⟨⟨inner, valid⟩, checked, h⟩ := bindOk h
  cases valid
  · simp at h
  obtain ⟨j, added, result⟩ := bindOk h
  obtain ⟨eq, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
  cases Option.some.inj eq
  refine .inr (.inr ⟨notMarker readMarker, notBinding readBinding, actual,
    Result.ok_injective readActual, by simpa using BodyRange.addValue added, ?_⟩)
  cases isControl
  · obtain ⟨⟨ok, returned⟩, compared, result⟩ := bindOk checked
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    have proof := Preservation.sound functionsApi values namesApi readers.syntax readers.values names key
    exact .inl ⟨proof.statement compared, ordinary readControl⟩
  · obtain ⟨⟨ok, returned⟩, compared, result⟩ := bindOk checked
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    exact .inr (Body.silControlSound compared)

end EntryCases
