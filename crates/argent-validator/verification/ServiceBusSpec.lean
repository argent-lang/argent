import BusInputSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)
open check.codec (Serve)

namespace ServiceBus

variable {b : Build} (k : EntryPath.Cut b)

/-- The resolved serve statement at its actual source position. -/
def Site (position : Usize) (node : b.Auth) (service : Serve) : Prop :=
  k.xs.val[position.val]? = some node ∧
  (∃ stmts answer,
    b.source.authored k.bodyFacts.readers.source node = .ok (.Serve stmts answer)) ∧
  b.source.serve k.bodyFacts.readers.source position node = .ok (some service)

/-- The source bus comes from the first push at this absolute input.
Its layout is that of the unique declared service. This definition is
independent of the retained store, the caller and the lambda result. -/
def Payload (t : Transaction) (i : Nat) (node : b.Auth) (service : Serve) (data : List U8) : Prop :=
  ∃ position script, Site k position node service ∧
    (∀ j, ReaderBus.Serves b.reader b.api.SourceInst k.xs j ↔ j = position) ∧
    t.sigScripts[i]? = some script ∧ WirePair.Frame service.method script data

/-- Replace the abstract service interpretation before replay. -/
def context (t : Transaction) (i : Nat) (d : PathRun.Context b) : PathRun.Context b :=
  { d with effects := { d.effects with payload := Payload k t i } }

/-- Only a source serve needs these reader and primitive laws.
The two parameter views must denote the same entry argument. -/
def Laws (vm : ScriptRun.VM b) (tx : vm.Transaction) (i : Nat)
    (e : Input b) (resolved : b.Resolved) : Prop :=
  ∀ {position node service}, Site k position node service →
    b.dispatch.ModelInst.has_bus b.model = .ok true ∧
    ReaderBus.Serves b.reader b.api.SourceInst k.xs position ∧
    b.dispatch.method_at b.model resolved position = .ok (some (WirePair.header service.method)) ∧
    (∀ key, b.codec.codec_param k.bodyFacts.readers.codec e.t.fn 0#usize = .ok (some (key, .Bytes)) →
      b.api.param b.reader e.t.fn 0#usize = .ok (some (key, .Bytes))) ∧
    ∃ script, Nonempty (BusInput.Reads vm tx i e k script)

/-- The precise payload obligation used at the start of a serve block.
Every reached suffix store reads the very data in the transaction. -/
def Ready (t : Transaction) (i : Nat) (e : Input b) : Prop :=
  ∀ {position node service key}, Site k position node service →
    b.codec.codec_param k.bodyFacts.readers.codec e.t.fn 0#usize = .ok (some (key, .Bytes)) →
    ∃ data, Payload k t i node service data ∧ BusInput.Visible e k key data

def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts h seen tx i} {e : Input b} {entries resolved k},
    Selection.Readers b →
    GroupRules.Spend x vm layouts h seen tx i e.t e.d e.script e.covenant →
    Invoked.Origin e.t entries resolved k → PathRun.Runs k e.d →
    Laws k vm tx i e resolved → Ready k (vm.ledger tx) i e

end ServiceBus
