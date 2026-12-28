import CheckedSpendSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)
open Lineage (Hashes Plan)
open check.codec (Serve)

namespace ServedTrace

variable {b : Build} (h : Hashes) (p : Plan) (tx : Transaction) (i : Nat)
    (e : Input b) (k : EntryPath.Cut b)

/-- The same interpreter as the matched replay, including the output
policy of the declared exit. Only typed exits have local route demands. -/
noncomputable def step : SpanRun.Action b.Auth e.d.V :=
  let d := ServiceBus.context k tx i e.d
  let a := PathRun.actions k d d.effects
  let effects := match ExitReplay.listed k with
    | none => d.effects
    | some _ => PathRun.slots k (DirectDemand.context h p k d) (LedgerProjection.project tx)
  AuthRun.Step a.api a.q a.view a.sil a.flag effects a.serve

/-- The prefix supplies the captured state. The suffix resumes in the
state left by this invocation and reaches the matched final store. -/
def Ran (position : Usize) (service : Serve) (stmts : Slice b.Stmt) (answer : b.Expr)
    (args : List e.d.V) (result : e.d.V) : Prop :=
  ∃ before after final,
    SpanRun.Sequence (step h p tx i e k) (k.xs.val.take position.val)
      e.d.source (.next before) ∧
    ServeRun.Source b.functions b.values b.bindings b.names k.bodyFacts.readers
      b.model k.bodyFacts.key (PathRun.call k e.d) e.d.scripts e.d.effects.eval
      service stmts answer before args result after ∧
    SpanRun.Sequence (step h p tx i e k) (k.xs.val.drop (position.val + 1))
      after (.next final) ∧
    ∀ label, final.frame.globals label = e.d.final.frame.globals label

/-- Extract the arguments and result of the source service from a
matched spend. No separate service execution or caller is required. -/
def Sound : Prop :=
  ∀ {b : Build} {h p seen tx runs i coin} {e : Input b} {entries resolved k}
    {position : Usize} {node stmts answer service},
    CheckedSpend.Matched h p seen tx runs i coin e entries resolved k →
    k.xs.val[position.val]? = some node →
    b.source.authored k.bodyFacts.readers.source node = .ok (.Serve stmts answer) →
    b.source.serve k.bodyFacts.readers.source position node = .ok (some service) →
    ReaderBus.Serves b.reader b.api.SourceInst k.xs position →
    ∃ script data received provided,
      tx.sigScripts[i]? = some script ∧ WirePair.Frame service.method script data ∧
      WireServer.Observed e.d.effects.wire service.method data received provided ∧
      Ran h p tx i e k position service stmts answer received provided

end ServedTrace
