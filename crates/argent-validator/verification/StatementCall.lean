import StatementCallSpec
import MatchedFocus
import Body
import Statements
import FirstNode
import SilHead
import EntryValue
import LiveCall
import CodecProgram
import CheckedSpend
import ServiceBus

open Aeneas Aeneas.Std Validator ControlRun Statements
open Selection (Build)
open RouteStep (Invocation)
open EntryRun (Site)
open check.functions (Command)

namespace StatementCall

private theorem sameCommand {S : Type} {kind : Kind} {cmd : Command S}
    (same : shape (Kind.command (S := S) kind) = shape cmd) : cmd = Kind.command kind := by
  cases kind <;> cases cmd <;> simp_all [Kind.command, shape]

private theorem declaredBinder {S E Ty : Type} {d : View S E Ty} {stmt target : S}
    {lo hi before after} (decls : Declarations d stmt target lo hi before after)
    (zero : lo = 0) (one : hi = 1) :
    ∃ binder, d.binder target 0#usize = .ok (some binder) := by
  cases decls with
  | done => omega
  | next i decl _ =>
    have ix : i = 0#usize := UScalar.eq_of_val_eq zero
    subst i
    obtain ⟨_, binder, _, _, read, _⟩ := decl
    exact ⟨binder, read⟩

private theorem operands {S E Ty : Type} {d : View S E Ty} {stmt target : S}
    {kind : Kind} {before after} (walk : Walk d (.statement stmt target) before after)
    (cmd : d.command stmt = .ok (Kind.command kind)) :
    d.command target = .ok (Kind.command kind) ∧
    Operands d before stmt target 1#usize ∧
    (kind = .initialized → ∃ binder, d.binder target 0#usize = .ok (some binder)) := by
  cases walk with
  | statement source kept head _ =>
    have command := Result.ok_injective (source.symm.trans cmd)
    cases head with
    | ordinary same _ _ _ _ args decls =>
      rw [command] at same args decls
      have paired := sameCommand same
      refine ⟨kept.trans (congrArg Result.ok paired), ?_, ?_⟩
      · cases kind <;> exact args
      · rintro rfl
        exact declaredBinder decls rfl rfl
    | nominal _ =>
      cases kind <;> simp [Kind.command] at command

variable {a : Invocation} {c : Site a}

private abbrev compared (c : Site a) :=
  Statements.view (c.functions.command c.readers.syntax) c.values c.namesApi
    c.readers.values c.names c.key
    (fun sc x y => check.values.term.equivalent c.values.TermsInst c.namesApi c.readers.values
      c.names c.key sc x y = .ok true)
    (fun ty site actual =>
      check.values.types.equivalent c.values.TermsInst c.namesApi c.readers.values
        c.names c.key ty site actual = .ok true)

private theorem checkedOperands {stmt : a.S} {target : Slice a.S} {kind : Kind}
    {i lo hi before after}
    (step : BodySpec.SilStep c.functions c.values c.transitions c.bindings c.codec
      c.namesApi a.api c.readers c.names c.key target stmt i before lo after hi)
    (cmd : c.view.command stmt = .ok (Kind.command kind))
    (plain : check.bind.is_binding c.bindings c.readers.bindings stmt = .ok false) :
    ∃ s, target.val[lo.val]? = some s ∧ hi.val = lo.val + 1 ∧
      c.view.command s = .ok (Kind.command kind) ∧ Operands (compared c) before stmt s 1#usize ∧
      (kind = .initialized → ∃ binder, c.view.binder s 0#usize = .ok (some binder)) := by
  change c.functions.command c.readers.syntax stmt = .ok (Kind.command kind) at cmd
  rcases Body.silStepSound step with ⟨marked, _⟩ | ⟨bound, _⟩ | ⟨s, index, width, hit⟩
  · unfold check.body.Readers.unrestricted at marked
    cases kind <;> simp [Kind.command, cmd, lift, bind_ok] at marked
  · obtain ⟨_, _, _, _, _, bound, _⟩ := bound
    simp [check.bind.check, plain, lift, bind_ok] at bound
  · rcases hit with ⟨checked, _⟩ | control
    · have walk : Walk (compared c) (.statement stmt s) before after :=
        Statements.statementSound c.functions c.values c.namesApi c.readers.syntax c.readers.values
          c.names c.key _ _ (fun _ _ _ h => h) (fun _ _ _ h => h) checked
      exact ⟨s, index, width, operands walk cmd⟩
    · obtain ⟨_, _, _, _, children, _⟩ := control
      obtain ⟨_, _, read, _, children⟩ := children
      cases Result.ok_injective (cmd.symm.trans read)
      cases kind <;> simp [Kind.command] at children

private theorem result {kind : Kind} {s : a.S} {y : a.E} {mid post}
    (entry : c.call.runtime.entry = true)
    (cmd : c.view.command s = .ok (Kind.command kind))
    (op : c.view.operand s 0#usize = .ok (some y))
    (binder : kind = .initialized → ∃ binder, c.view.binder s 0#usize = .ok (some binder))
    (run : Run c.view c.call.runtime.entry (right c.view c.call.runtime)
      (.statement s) mid (.next post)) :
    ∃ value, c.call.runtime.dst s mid y value ∧ Effect c kind s mid post value := by
  cases kind with
  | require =>
    obtain ⟨value, unchanged⟩ := SilHead.required cmd op run
    exact ⟨_, value, rfl, (ControlRun.Exit.next.inj unchanged)⟩
  | initialized =>
    obtain ⟨decl, read⟩ := binder rfl
    obtain ⟨value, evaluated, installed⟩ := SilHead.declared entry cmd op read run
    exact ⟨value, evaluated, decl, read, ControlRun.Exit.next.inj installed⟩

/-- Recover the first operand from a checked statement's own retained span
and evaluate it in the stores at the head of the remaining run. -/
theorem evaluateStep {ys : Slice a.S} {ep node i before lo after hi l mid final stmt kind x}
    {nested : Slice a.X → Slice a.S → BodySpec.BodyState → Prop}
    (entry : c.call.runtime.entry = true)
    (calls : OrdinaryRun.Refines c.call.sourceOps c.call.targetOps)
    (step : BodySpec.AuthoredStep c.functions c.values c.transitions c.bindings c.codec
      c.namesApi a.api c.readers c.names c.key ys ep node i before lo after hi)
    (laws : AuthRun.Node c.functions c.values c.transitions c.bindings c.codec c.namesApi
      a.api c.readers c.names c.key c.call c.scripts a.effects nested
      ys ep node i before lo after hi)
    (aligned : FrameRun.Related before.1 l mid)
    (remaining : Run c.view c.call.runtime.entry (right c.view c.call.runtime)
      (.sequence (ys.val.drop lo.val)) mid (.next final))
    (authored : a.api.authored c.readers.source node = .ok (.Sil stmt))
    (cmd : c.view.command stmt = .ok (Kind.command kind))
    (plain : check.bind.is_binding c.bindings c.readers.bindings stmt = .ok false)
    (sourceRead : c.view.operand stmt 0#usize = .ok (some x)) :
    ∃ s y post value, ys.val[lo.val]? = some s ∧
      c.view.operand s 0#usize = .ok (some y) ∧
      check.values.term.equivalent c.values.TermsInst c.namesApi c.readers.values
        c.names c.key before.1 x y = .ok true ∧
      EntryValue.Point c.values.TermsInst c.namesApi c.readers.values
        c.names c.key before.1 c.call.domain (c.call.runtime.src stmt l)
        (c.call.runtime.dst s mid) x ∧
      Run c.view c.call.runtime.entry (right c.view c.call.runtime)
        (.statement s) mid (.next post) ∧
      c.call.runtime.dst s mid y value ∧ Effect c kind s mid post value := by
  obtain ⟨_, read, coverage⟩ := Body.authoredStepSound step
  cases Result.ok_injective (authored.symm.trans read)
  obtain ⟨s, index, width, command, args, binder⟩ := checkedOperands (c := c) coverage.2 cmd plain
  obtain ⟨x', y, readSource, readTarget, compared⟩ := args.2.2 0#usize (by decide)
  cases Option.some.inj (Result.ok_injective (sourceRead.symm.trans readSource))
  let target := { c with final := final }
  obtain ⟨post, executed⟩ := FirstNode.head (c := target) (s := s) remaining (by simpa using index)
  have valid := SilHead.live executed
  obtain ⟨_, localLaws⟩ := laws.embed authored
  have point := EntryValue.ofStatement ((localLaws.ordinary index width).eval aligned valid)
    aligned calls (Usage.InStatement.operand readSource)
  obtain ⟨value, eval, effect⟩ := result entry command readTarget binder executed
  exact ⟨s, y, post, value, index, readTarget, compared, point, executed, eval, effect⟩

/-- Recover the matched operand and its evaluation at a top-level position. -/
theorem evaluate {n node stmt kind x}
    (reached : EntryFocus.Reached c n node)
    (entry : c.call.runtime.entry = true)
    (calls : OrdinaryRun.Refines c.call.sourceOps c.call.targetOps)
    (authored : a.api.authored c.readers.source node = .ok (.Sil stmt))
    (cmd : c.view.command stmt = .ok (Kind.command kind))
    (plain : check.bind.is_binding c.bindings c.readers.bindings stmt = .ok false)
    (sourceRead : c.view.operand stmt 0#usize = .ok (some x)) :
    ∃ hit : Reached c n stmt kind x,
      check.values.term.equivalent c.values.TermsInst c.namesApi c.readers.values
        c.names c.key hit.scope x hit.operand = .ok true ∧
      EntryValue.Point c.values.TermsInst c.namesApi c.readers.values
        c.names c.key hit.scope c.call.domain (c.call.runtime.src stmt hit.source)
        (c.call.runtime.dst hit.target hit.mid) x := by
  obtain ⟨ys, i, before, lo, after, hi, depth, l, mid, suffix, _, step, laws, aligned, trace⟩ :=
    reached
  have copy := trace
  obtain ⟨_, _, _, _, _, _, _, remaining, _⟩ := copy
  rw [← suffix] at remaining
  obtain ⟨s, y, post, value, index, readTarget, compared, point, executed, eval, effect⟩ :=
    evaluateStep entry calls step laws aligned remaining authored cmd plain sourceRead
  have pos : (EntryWindow.rest c)[lo.val]? = some s := by rw [← suffix]; exact index
  exact ⟨⟨lo, before.1, l, mid, s, y, value, post, trace, pos, aligned, sourceRead,
    readTarget, executed, eval, effect⟩, compared, point⟩

theorem sound : Sound := by
  intro b x r t vm z layouts h p seen live tx runs accepted fixed checked laws initialized
    ledger events i coin spent
  obtain ⟨e, entries, resolved, k, matched⟩ :=
    CheckedSpend.sound accepted fixed laws initialized ledger events spent
  refine ⟨e, entries, resolved, k, matched, ?_⟩
  intro n node stmt kind operand method read authored command plain arg root localLaws
  obtain ⟨_, atInput, exec⟩ := events spent
  cases Option.some.inj (matched.selected.symm.trans atInput)
  have spend := exec.inputs.valid.spend
  have bus : ServiceBus.Ready k (vm.ledger tx) i e :=
    ServiceBus.sound laws.selection spend matched.origin matched.run
    (exec.service matched.origin)
  have setup := (exec.body matched.origin bus).setup
  obtain ⟨_, _, _, app, bound, actor, lookup, _⟩ := spend.event.selected
  obtain ⟨⟨helpers, inventory, codec, _⟩, _⟩ := CodecProgram.selected checked app bound actor lookup
  rw [← localLaws.reader] at codec
  have reached := MatchedFocus.sound accepted fixed laws ledger exec matched read
  obtain ⟨hit, compared, point⟩ :=
    evaluate reached spend.ops.entry setup.calls.expressions authored command plain arg
  have ctx : LiveCall.Context k (vm.ledger tx) e.d.effects.wire i (t.schema e.t.owner)
      (e.d.call.runtime.src stmt hit.source) (e.d.call.runtime.dst hit.target hit.mid)
      e.t.contract (alloc.vec.Vec.deref helpers) :=
    ⟨codec, localLaws.catalog inventory, localLaws.source hit.trace,
      localLaws.target hit.trace hit.index hit.related (SilHead.live hit.ran)⟩
  refine ⟨hit, LiveCall.sound ctx compared root ?_ hit.evaluated⟩
  rw [localLaws.domain]
  exact point

end StatementCall
