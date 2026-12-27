import Validator

/-!
# Route coverage in an authored body

The transition checker owns the layout of an individual route. Here the
contract is that the body checker passes it the route read from the source
node, the retained block and its current cursor. The next route starts at
the cursor returned by that match.
-/

open Aeneas Aeneas.Std Validator
open Validator.check.body (Selectors)
open Validator.check.values (Scope)

namespace BodyRoute

/-- Entries beyond the active prefix are storage left over from inner scopes. -/
def visibleIds (selectors : Selectors) : List Usize :=
  selectors.ids.val.take selectors.used.val

def selectorVisible (selectors : Selectors) (selector : Option Usize) : Prop :=
  ∃ id, selector = some id ∧ id ∈ visibleIds selectors

/-- Introduce a selector only on its first use in the current environment. -/
def SelectorsAdvance (before after : Selectors) (selector : Option Usize) : Prop :=
  match selector with
  | none => after = before
  | some id =>
    if id ∈ visibleIds before then after = before
    else visibleIds after = visibleIds before ++ [id]

/-- A transition may omit its operand, e.g. when only an array's length
matters. Every operand returned by the transition checker must come from
the authored state and pass the term checker in the current scope. -/
def StateMatches (term : E → E → Result Bool) (state actual : Option E) : Prop :=
  ∀ retained, actual = some retained →
    ∃ authored, state = some authored ∧ term authored retained = .ok true

/-- Contract for a single route at the caller's exact retained cursor. -/
def RouteAt (read : R → Result (Option (check.body.Route E)))
    (transition : check.transition.Route → Slice S → Usize → Bool →
      Result (Option (check.transition.Matched E)))
    (term : E → E → Result Bool)
    (source : R) (target : Slice S) (start next : Usize) (before after : Selectors) : Prop :=
  ∃ route matched visible,
    read source = .ok (some route) ∧
    (visible = true ↔ selectorVisible before route.selector) ∧
    transition route.facts target start visible = .ok (some matched) ∧
    matched.next = next ∧
    StateMatches term route.state matched.source ∧
    SelectorsAdvance before after route.selector

/-- Each authored route is consumed in source order, threading both the
retained cursor and the selector environment from one match to the next. -/
inductive Routes (step : R → Usize → Usize → Selectors → Selectors → Prop) :
    List R → Usize → Usize → Selectors → Selectors → Prop
  | done : Routes step [] cursor cursor selectors selectors
  | more : step route start middle before current →
      Routes step rest middle next current after →
      Routes step (route :: rest) start next before after

/-- The part of the authored traversal whose routes are covered. Cursors
are relative to the retained slice of the current block. -/
inductive Visit (Node S E : Type*) where
  | sequence (source : List Node) (target : Slice S) (start next : Usize)
  | statement (source : Node) (target : Slice S) (start next : Usize)
  | scoped (source : Slice Node) (target : Slice S)
  | conditional (condition : E) (yes : Node) (no : Option Node) (target : S)
  | elseArm (source : Node) (target : Slice S)

abbrev Environment := Scope × Selectors

/-- A successful body traversal accounts for every route-bearing source
shape. Ordinary Sil and service nodes have no authored routes. Nested
blocks and both conditional arms carry coverage over their own slices.
The ordinary Sil checker supplies the cursors between authored route nodes. -/
inductive Coverage
    (read : Node → Result (check.body.Authored S E Node R))
    (command : S → Result (check.functions.Command S))
    (operand : S → Result (Option E))
    (term : Scope → E → E → Result Bool)
    (silAt : Scope → S → Slice S → Usize → Result (Option Usize × Scope))
    (route : Scope → Slice S → R → Usize → Usize → Selectors → Selectors → Prop) :
    Visit Node S E → Environment → Environment → Prop
  | empty {target : Slice S} :
      Coverage read command operand term silAt route (.sequence [] target cursor cursor) env env
  | sequence {target : Slice S} :
      Coverage read command operand term silAt route (.statement node target start middle) before current →
      Coverage read command operand term silAt route (.sequence rest target middle next) current after →
      Coverage read command operand term silAt route (.sequence (node :: rest) target start next) before after
  | sil {target : Slice S} : read node = .ok (.Sil statement) →
      silAt scope statement target start = .ok (some next, scope') →
      Coverage read command operand term silAt route (.statement node target start next)
        (scope, selectors) (scope', selectors)
  | serve {target : Slice S} : read node = .ok (.Serve statements answer) →
      target.val[start.val]? = some stmt →
      next.val = start.val + 1 →
      Coverage read command operand term silAt route (.statement node target start next)
        (scope, selectors) (scope', selectors)
  | unchecked {target : Slice S} : read node = .ok (.Unchecked output) →
      Coverage read command operand term silAt route (.statement node target cursor cursor) env env
  | become {target : Slice S} : read node = .ok (.Become routes) →
      Routes (route scope target) routes.val start next before after →
      Coverage read command operand term silAt route (.statement node target start next)
        (scope, before) (scope, after)
  | foreignBecome {target : Slice S} : read node = .ok (.ForeignBecome routes) →
      Routes (route scope target) routes.val start next before after →
      Coverage read command operand term silAt route (.statement node target start next)
        (scope, before) (scope, after)
  | block {target : Slice S} : read node = .ok (.Block body) →
      target.val[start.val]? = some stmt →
      command stmt = .ok (.Block retained) →
      next.val = start.val + 1 →
      Coverage read command operand term silAt route (.scoped body retained) before after →
      Coverage read command operand term silAt route (.statement node target start next) before after
  | ifStmt {target : Slice S} : read node = .ok (.If condition yes no) →
      target.val[start.val]? = some stmt →
      next.val = start.val + 1 →
      Coverage read command operand term silAt route (.conditional condition yes no stmt) before after →
      Coverage read command operand term silAt route (.statement node target start next) before after
  | scopedBlock {source : Slice Node} {target : Slice S} :
      Coverage read command operand term silAt route (.sequence source.val target 0#usize target.len)
        (scope, selectors) (innerScope, innerSelectors) →
      Coverage read command operand term silAt route (.scoped source target)
        (scope, selectors) ({ innerScope with used := scope.used }, { innerSelectors with used := selectors.used })
  | ifThen : command stmt = .ok (.If retained none) →
      read yes = .ok (.Block body) →
      operand stmt = .ok (some test) →
      term before.1 condition test = .ok true →
      Coverage read command operand term silAt route (.scoped body retained) before after →
      Coverage read command operand term silAt route (.conditional condition yes none stmt) before after
  | ifElse : command stmt = .ok (.If retainedYes (some retainedNo)) →
      read yes = .ok (.Block body) →
      operand stmt = .ok (some test) →
      term before.1 condition test = .ok true →
      Coverage read command operand term silAt route (.scoped body retainedYes) before current →
      Coverage read command operand term silAt route (.elseArm no retainedNo) current after →
      Coverage read command operand term silAt route (.conditional condition yes (some no) stmt) before after
  | elseBlock {target : Slice S} : read node = .ok (.Block body) →
      Coverage read command operand term silAt route (.scoped body target) before after →
      Coverage read command operand term silAt route (.elseArm node target) before after
  | elseIf {target : Slice S} : read node = .ok (.If condition yes no) →
      target.val = [stmt] →
      Coverage read command operand term silAt route (.conditional condition yes no stmt) before after →
      Coverage read command operand term silAt route (.elseArm node target) before after

/-- At entry, the covered slice is the actual retained body after the
supplied prelude boundary. The authored cursor starts at zero and the
retained cursor ends at the end of that suffix. -/
def CoversEntry (readBody : F → Result (Slice S))
    (coverage : Visit Node S E → Environment → Environment → Prop)
    (source : Slice Node) (target : F) (start : Usize) (scope finalScope : Scope) : Prop :=
  ∃ body suffix before scopeAfter selectorsAfter,
    readBody target = .ok body ∧
    start.val ≤ body.val.length ∧
    suffix.val = body.val.drop start.val ∧
    visibleIds before = [] ∧
    finalScope = { scopeAfter with used := scope.used } ∧
    coverage (.sequence source.val suffix 0#usize suffix.len) (scope, before)
      (scopeAfter, selectorsAfter)

section
variable {A V T B C Q M Ty Field F Contract Entry Input Output Auth SilRoute
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute VF VT S E Node R Key :
    Type*}
variable (transitionApi : check.transition.Syntax T Ty S E)
  (bindApi : check.bind.Syntax B S E)
  (codecApi : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E)
  (syntaxApi : check.functions.Syntax A F Contract Entry Input Output Auth SilRoute S E)
  (valuesApi : check.values.Values V VF VT S E)
  (sourceApi : check.body.Source Q S E Node R)
  (namesApi : check.values.Names M Key)
  (readers : check.body.Readers A V T B C Q) (names : M) (key : Key)

local notation "termCheck" =>
  check.values.term.equivalent valuesApi.TermsInst namesApi readers.values names key

local notation "routeContract[" scope ", " target "]" =>
  fun source start next before after =>
    RouteAt (sourceApi.route readers.source)
      (check.transition.check transitionApi readers.transitions)
      (termCheck scope) source target start next before after

local notation "covered" =>
  Coverage (sourceApi.authored readers.source) (syntaxApi.command readers.syntax)
    (fun stmt => valuesApi.TermsInst.accessSyntaxInst.termsTreeInst.operand readers.values stmt 0#usize)
    termCheck
    (check.body.Readers.sil_at transitionApi bindApi codecApi syntaxApi valuesApi sourceApi
      namesApi readers names key)
    (fun scope target => routeContract[scope, target])

/-- The checker accepts only if the following relation covers
the original body and the exact retained suffix. -/
def Check {scope finalScope : Scope} {source : Slice Node} {target : F} {start : Usize} : Prop :=
  check.body.check syntaxApi valuesApi transitionApi bindApi codecApi namesApi
      sourceApi readers names key scope source target start = .ok (true, finalScope) →
    CoversEntry (syntaxApi.astProgramInst.body readers.syntax) covered source target start
      scope finalScope

end

/-- Quantify the entry check over all reader implementations and bodies. -/
def Sound : Prop :=
  ∀ {A V T B C Q M Ty Field F Contract Entry Input Output Auth SilRoute
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute VF VT S E Node R Key :
    Type}
  (transitionApi : check.transition.Syntax T Ty S E)
  (bindApi : check.bind.Syntax B S E)
  (codecApi : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E)
  (syntaxApi : check.functions.Syntax A F Contract Entry Input Output Auth SilRoute S E)
  (valuesApi : check.values.Values V VF VT S E)
  (sourceApi : check.body.Source Q S E Node R)
  (namesApi : check.values.Names M Key)
  (readers : check.body.Readers A V T B C Q) (names : M) (key : Key)
    {scope finalScope : Scope} {source : Slice Node} {target : F} {start : Usize},
    Check transitionApi bindApi codecApi syntaxApi valuesApi sourceApi namesApi readers names key
      (scope := scope) (finalScope := finalScope) (source := source) (target := target) (start := start)

end BodyRoute
