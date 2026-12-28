import AuthLifetimeSpec
import EntryLifetime

open Aeneas Aeneas.Std Validator
open Validator.check.functions (Command)
open Statements (Bytes View)
open SpanRun (part)

namespace AuthLifetime

private theorem separate {S E Ty : Type} {d : View S E Ty} {xs ys : List S} {labels : List Bytes}
    (block : Lifetime.Block d (xs ++ ys) labels) :
    ∃ left right, labels = left ++ right ∧ Lifetime.Block d xs left ∧ Lifetime.Block d ys right := by
  induction xs generalizing labels with
  | nil => exact ⟨[], labels, rfl, .empty, block⟩
  | cons _ _ ih =>
    cases block with
    | next read names tail =>
      obtain ⟨lhs, rhs, eq, first, last⟩ := ih tail
      exact ⟨_, _, by rw [eq, ← List.append_assoc], .next read names first, last⟩

private theorem noNames {S E Ty : Type} {d : View S E Ty} {s : S} {cmd : Command S}
    {labels : List Bytes} (read : d.command s = .ok cmd) (zero : Lifetime.blockCount cmd = 0)
    (block : Lifetime.Block d [s] labels) : labels = [] := by
  cases block with
  | next found names rest =>
    cases rest
    have len := names.1
    rw [Result.ok_injective (found.symm.trans read), zero] at len
    simpa only [List.append_nil] using List.eq_nil_of_length_eq_zero len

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
  {scratch : Bytes → Prop} {xs : Slice Authored} {ys : Slice S}
  {before after : BodySpec.BodyState} {cursor next i j : Usize} {labels : List Bytes}

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key
local notation "step" => BodySpec.AuthoredStep functionsApi values transitions bindings codec namesApi
  sourceApi readers names key ys none
local notation "ctx" => Context functionsApi values transitions bindings codec namesApi
  sourceApi readers names key scratch xs ys

private theorem statement {node : Authored} (context : ctx) (member : node ∈ xs.val)
    (checked : step node i before cursor after next)
    (block : Lifetime.Block view (part ys.val cursor next) labels) :
    ∃ kind, sourceApi.authored readers.source node = .ok kind ∧ Names view scratch kind labels := by
  obtain ⟨kind, observed, accepted⟩ := Body.authoredStepSound checked
  refine ⟨kind, observed, ?_⟩
  cases kind with
  | Sil stmt =>
    exact EntryLifetime.statement (context.mode member observed) context.views
      (context.one member observed) accepted.2 block
  | Block body =>
    obtain ⟨_, _, read, advance, command, _⟩ := accepted
    rw [SpanRun.one read advance] at block
    exact noNames command rfl block
  | If condition yes no =>
    obtain ⟨_, read, advance, _, _, _, _, _, command, _⟩ := accepted
    rw [SpanRun.one read advance] at block
    exact noNames command rfl block
  | Become routes | ForeignBecome routes =>
    exact context.routes accepted.2 block
  | Serve authoredPrefix answer =>
    obtain ⟨_, _, impossible, _⟩ := accepted
    cases impossible
  | Unchecked output =>
    rw [accepted.2.2] at block
    simp only [part, Nat.sub_self, List.take_zero] at block
    cases block
    rfl

private theorem partition (context : ctx)
    (walk : BodySpec.Partition xs.val ys.val.length step i before cursor j after next) :
    i.val ≤ j.val ∧ cursor.val ≤ next.val ∧
      ∀ labels, Lifetime.Block view (part ys.val cursor next) labels →
        Block sourceApi readers.source view scratch (part xs.val i j) labels := by
  induction walk with
  | done =>
    refine ⟨le_rfl, le_rfl, ?_⟩
    simp only [part, Nat.sub_self, List.take_zero]
    intro labels ending
    cases ending
    exact .empty
  | visit read advance accepted _ ih =>
    obtain ⟨sourceLe, retainedLe, rest⟩ := ih
    have one := (Nat.le_succ _).trans (le_of_eq advance.symm)
    have start := accepted.2.1
    refine ⟨one.trans sourceLe, start.trans retainedLe, ?_⟩
    intro labels ending
    rw [SpanRun.join start retainedLe] at ending
    rw [SpanRun.join one sourceLe, SpanRun.one read advance, List.singleton_append]
    obtain ⟨here, remaining, rfl, head, tail⟩ := separate ending
    obtain ⟨_, observed, names⟩ :=
      statement context (List.mem_of_getElem? read) accepted.1 head
    exact .next observed names (rest remaining tail)

theorem ending (context : ctx)
    (checked : BodySpec.AuthoredCoverage functionsApi values transitions bindings codec namesApi
      sourceApi readers names key xs ys none before after)
    (ending : Lifetime.Block view ys.val labels) :
    Block sourceApi readers.source view scratch xs.val labels := by
  have transfer := (partition context (Body.authoredPartition checked)).2.2 labels
  rw [SpanRun.full, SpanRun.full] at transfer
  exact transfer ending

end AuthLifetime
