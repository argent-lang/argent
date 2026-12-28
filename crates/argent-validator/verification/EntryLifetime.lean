import EntryLifetimeSpec
import SpanRun
import Body
import ReaderBind
import Lifetime

open Aeneas Aeneas.Std Validator
open Validator.check.functions (Command)
open Validator.check.values (Scope)
open Statements (Bytes View)
open Lifetime (Block Names Mode Ending blockCount)
open SpanRun (part)

namespace EntryLifetime

variable {S E TypeId : Type} {d : View S E TypeId} {s : S} {xs ys : List S}
    {labels more : List Bytes} {cmd : Command S}

private theorem append (left : Block d xs labels) (right : Block d ys more) :
    Block d (xs ++ ys) (labels ++ more) := by
  induction left with
  | empty => exact right
  | next read names _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .next read names ih

private theorem separate (block : Block d (xs ++ ys) labels) :
    ∃ left right, labels = left ++ right ∧ Block d xs left ∧ Block d ys right := by
  induction xs generalizing labels with
  | nil => exact ⟨[], labels, rfl, .empty, block⟩
  | cons s xs ih =>
    cases block with
    | next read names tail =>
      obtain ⟨lhs, rhs, eq, first, last⟩ := ih tail
      exact ⟨_, _, by rw [eq, ← List.append_assoc], .next read names first, last⟩

private theorem noNames (read : d.command s = .ok cmd) (count : blockCount cmd = 0) :
    Block d [s] [] := by
  have none : Names d s (blockCount cmd) [] := by
    rw [count]
    exact ⟨rfl, fun i h => (Nat.not_lt_zero i.val h).elim⟩
  exact .next read none .empty

private theorem skip (read : d.command s = .ok cmd) (count : blockCount cmd = 0)
    (block : Block d (s :: xs) labels) : Block d xs labels := by
  cases block with
  | next command names tail =>
    obtain rfl := Result.ok_injective (command.symm.trans read)
    rw [List.eq_nil_of_length_eq_zero (names.1.trans count)]
    exact tail

private theorem guard {B : Type} {api : ast.Sil B S E} {a : B} {op x y}
    (views : BindSlice.Readers api a d)
    (checked : ReaderBind.BinaryRequire api a s op x y)
    (block : Block d (s :: xs) labels) : Block d xs labels := by
  obtain ⟨_, stmt, _⟩ := checked
  exact skip (views.guard stmt).1 rfl block

private theorem dropAt {n : Nat} (read : xs[n]? = some s) :
    xs.drop n = s :: xs.drop (n + 1) := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact List.drop_eq_getElem_cons bound

variable {A V T B C Q M F VF Ty Field Contract Entry Input Output Auth Route
  CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
  Authored SourceRoute Key : Type}
variable {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
  {values : check.values.Values V VF TypeId S E}
  {transitions : check.transition.Syntax T Ty S E}
  {bindings : check.bind.Syntax B S E}
  {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E}
  {namesApi : check.values.Names M Key} {sourceApi : check.body.Source Q S E Authored SourceRoute}
  {readers : check.body.Readers A V T B C Q} {names : M} {key : Key}
  {before after : Scope} {source target : Slice S} {i j cursor next : Usize}

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key
local notation "step" => BodySpec.SilStep functionsApi values transitions bindings codec namesApi
  sourceApi readers names key target

private theorem marker
    (checked : check.body.Readers.unrestricted transitions bindings codec functionsApi values
      sourceApi readers s = .ok true) :
    ∃ cmd, functionsApi.command readers.syntax s = .ok cmd ∧ blockCount cmd = 0 := by
  unfold check.body.Readers.unrestricted at checked
  obtain ⟨cmd, read, ok⟩ := ReaderProof.bindOk checked
  refine ⟨cmd, read, ?_⟩
  cases cmd <;> first | rfl | simp at ok

private theorem binding
    (wf : Mode view true [s])
    (views : BindSlice.Readers bindings.astSilInst readers.bindings view)
    (one : One bindings readers.bindings view [s])
    (checked : BodySpec.BindingCoverage functionsApi values transitions bindings codec namesApi
      sourceApi readers names key target s before cursor after next)
    (block : Block view (part target.val cursor next) labels) :
    Block view [s] labels := by
  obtain ⟨matched, retained, left, right, resolved, accepted, rfl, atRetained, _, _, _, _,
    lhs, rhs, resolution, nameCheck⟩ := checked
  obtain ⟨size, _, _, _, _, _, _, _, _, custom, typeName, decl, _, _, _, _, _, guards, _⟩ :=
    ReaderBind.accepted readers.bindings bindings s target cursor matched accepted
  obtain ⟨t, u, v, w, atT, atU, atV, atW, retainedDecl, ⟨_, _, ne, _⟩,
    ⟨_, _, _, len, _⟩, ⟨_, _, _, _, spk, _⟩⟩ := guards
  obtain rfl := Option.some.inj (atRetained.symm.trans atT)
  have code : part target.val cursor matched.next = [retained, u, v, w] := by
    rw [part, size, Nat.add_sub_cancel_left, dropAt atT, dropAt atU, dropAt atV, dropAt atW]
    rfl
  rw [code] at block
  obtain ⟨cmd, read, count⟩ := one List.mem_cons_self custom typeName decl
  obtain ⟨_, rfl⟩ := wf s List.mem_cons_self cmd read rfl
    (i := 0#usize) (by rw [count]; simp) lhs resolution
  have matchedNames : Statements.Introduces view _ left.name right.name before after :=
    Statements.binderNameSound values namesApi readers.values names key (functionsApi.command readers.syntax)
      (Preservation.Term values namesApi readers.values names key)
      (Preservation.Declared values namesApi readers.values names key) nameCheck
  obtain ⟨sourceName, targetName, _⟩ := matchedNames
  cases block with
  | next actual here tail =>
    have rest := guard views spk (guard views len (guard views ne tail))
    cases rest
    obtain rfl := Result.ok_injective (actual.symm.trans (views.declaration retainedDecl).1)
    refine .next read ?_ .empty
    rw [count]
    refine ⟨here.1, ?_⟩
    intro i hi
    obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by simp; omega)
    obtain ⟨_, binder, nameAt⟩ := here.2 0#usize (by change (0 : Nat) < 1; decide)
    obtain rfl := Option.some.inj (Result.ok_injective (binder.symm.trans rhs))
    exact ⟨left, lhs, by rwa [sourceName, ← targetName]⟩

/-- Control statements introduce no names at the enclosing level. In
particular the loop binder ends at the iteration boundary instead. -/
private theorem control {t : S}
    (checked : BodySpec.SilControlCoverage functionsApi values transitions bindings codec namesApi
      sourceApi readers names key s t before after)
    (block : Block view [t] labels) :
    Block view [s] labels := by
  obtain ⟨_, _, _, _, ⟨l, r, lhs, rhs, children⟩, _⟩ := checked
  have zero : blockCount l = 0 ∧ blockCount r = 0 := by
    split at children <;> first | contradiction | exact ⟨rfl, rfl⟩
  have tail := skip (d := view) rhs zero.2 block
  cases tail
  exact noNames lhs zero.1

private theorem statement
    (wf : Mode view true [s])
    (views : BindSlice.Readers bindings.astSilInst readers.bindings view)
    (one : One bindings readers.bindings view [s])
    (checked : step s i before cursor after next)
    (block : Block view (part target.val cursor next) labels) :
    Block view [s] labels := by
  rcases Body.silStepSound checked with ⟨erased, _, rfl⟩ | ⟨bind, _⟩ |
    ⟨_, read, inc, ordinary⟩
  · obtain ⟨_, cmd, count⟩ := marker erased
    simp only [part, Nat.sub_self, List.take_zero] at block
    cases block
    exact noNames cmd count
  · exact binding wf views one bind block
  · rw [SpanRun.one read inc] at block
    rcases ordinary with ⟨_, walk⟩ | nested
    · exact Lifetime.ending wf (.sequence walk .empty) block
    · exact control nested block

private theorem partition
    (wf : Mode view true xs)
    (views : BindSlice.Readers bindings.astSilInst readers.bindings view)
    (one : One bindings readers.bindings view xs)
    (walk : BodySpec.Partition xs target.val.length step i before cursor j after next) :
    i.val ≤ j.val ∧ cursor.val ≤ next.val ∧
      ∀ names, Block view (part target.val cursor next) names → Block view (part xs i j) names := by
  induction walk with
  | done =>
    refine ⟨le_rfl, le_rfl, ?_⟩
    simp only [part, Nat.sub_self, List.take_zero]
    exact fun _ h => h
  | visit read inc checked _ ih =>
    obtain ⟨lo, hi, tail⟩ := ih
    have advance := (Nat.le_succ _).trans (le_of_eq inc.symm)
    have start := checked.2.1
    refine ⟨advance.trans lo, start.trans hi, ?_⟩
    intro labels block
    rw [SpanRun.join start hi] at block
    rw [SpanRun.join advance lo, SpanRun.one read inc]
    obtain ⟨first, rest, rfl, head, remaining⟩ := separate block
    have member := List.mem_iff_getElem?.mpr ⟨_, read⟩
    refine append (statement ?_ views ?_ checked.1 head) (tail rest remaining)
    · intro node m
      obtain rfl := List.mem_singleton.mp m
      exact wf _ member
    · intro node _ _ _ _ m
      obtain rfl := List.mem_singleton.mp m
      exact one member

/-- Direct declarations have the same spellings in lexical order at an
entry block boundary. Control bodies restore their own declarations. -/
theorem ending
    (wf : Mode view true source.val)
    (views : BindSlice.Readers bindings.astSilInst readers.bindings view)
    (one : One bindings readers.bindings view source.val)
    (checked : BodySpec.SilCoverage functionsApi values transitions bindings codec namesApi
      sourceApi readers names key source target before after)
    (ending : Ending view true target.val labels) :
    Ending view true source.val labels := by
  have transfer := (partition wf views one (Body.silPartition checked)).2.2 labels
  rw [SpanRun.full, SpanRun.full] at transfer
  exact transfer ending

end EntryLifetime
