import EntryRunSpec

open Aeneas Aeneas.Std Validator ControlRun
open RouteStep (Invocation)
open EntryRun (Site)
open Statements (Bytes)

namespace EntryLet

/-- The source declaration binds a named entry local. The binding
reader distinguishes this ordinary value from a script input handle. -/
structure Declares {a : Invocation} (c : Site a) (s : a.S) (x : a.E) (label : Bytes) : Prop where
  command : c.view.command s = .ok (.Let true)
  operand : c.view.operand s 0#usize = .ok (some x)
  binder : ∃ b, c.view.binder s 0#usize = .ok (some b) ∧ b.name = label ∧
    c.view.binding b.site .Binder = .ok (.Entry label)
  ordinary : ¬ EntryCases.Binding c.bindings c.readers.bindings s

/-- Recover the value installed by a successful let. A preceding
unrestricted marker preserves the whole source store. -/
structure Sound : Prop where
  marker {a : Invocation} {c : Site a} {s l post} :
    EntryRun.Linked c → EntryCases.Marker c.view s →
    ¬ EntryCases.Binding c.bindings c.readers.bindings s →
    Run a.view true a.sil (.statement s) l (.next post) → post = l
  installed {a : Invocation} {c : Site a} {s x label l post} :
    EntryRun.Linked c → Declares c s x label →
    Run a.view true a.sil (.statement s) l (.next post) →
    ∃ value, c.call.runtime.src s l x value ∧ post.frame.globals label = some value

end EntryLet
