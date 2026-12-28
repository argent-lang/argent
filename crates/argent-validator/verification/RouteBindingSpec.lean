import EntryRunSpec

open Aeneas Aeneas.Std Validator
open RouteStep (Invocation)
open EntryRun (Site)

namespace RouteBinding

variable {a : Invocation} (c : Site a)

/-- An index obligation may be replaced if it yields the required fact
at every live route head. The checker, operands and control flow stay fixed. -/
def Supplies (p q : AuthRun.Binding a.R a.V) : Prop :=
  ∀ {s r}, c.call.runtime.valid s r →
    ∀ {external x l loc}, p external x l r loc → q external x l r loc

abbrev Walk := AuthRun.ReadyWith c.functions c.values c.transitions c.bindings
  c.codec c.namesApi a.api c.readers c.names c.key c.call c.scripts a.effects

/-- Replacing the source of index evidence preserves the other obligations
through the complete authored walk, including nested branches. -/
def Sound : Prop :=
  ∀ {a : Invocation} {c : Site a} {p q : AuthRun.Binding a.R a.V},
    Supplies c p q → ∀ {depth xs ys ep start},
      Walk c p depth xs ys ep start → Walk c q depth xs ys ep start

end RouteBinding
