import PreservationSpec

open Aeneas Aeneas.Std Validator

namespace BodySpec

/-- A source walk visits consecutive indices. Each step uses the statement
read at that index and passes its resulting state and cursor to the next
step. The final index and cursor are part of the relation. -/
inductive Walk {Node State : Type*} (source : List Node)
    (Step : Node → Usize → State → Usize → State → Usize → Prop) :
    Usize → State → Usize → Usize → State → Usize → Prop
  | done (i : Usize) (state : State) (cursor : Usize) :
      Walk source Step i state cursor i state cursor
  | visit {i j stop : Usize} {state nextState finalState : State}
      {cursor nextCursor finalCursor : Usize} {node : Node}
      (read : source[i.val]? = some node)
      (increment : j.val = i.val + 1)
      (checked : Step node i state cursor nextState nextCursor)
      (rest : Walk source Step j nextState nextCursor stop finalState finalCursor) :
      Walk source Step i state cursor stop finalState finalCursor

/-- A step owns the half-open retained range from its incoming cursor
to its outgoing cursor. Markers may own an empty range. -/
def Span (length : Nat) (start stop : Usize) : Prop :=
  start.val ≤ stop.val ∧ stop.val ≤ length

/-- Adjacent, in-bounds spans partition the retained interval between
the endpoints of the walk. -/
abbrev Partition {Node State : Type*} (source : List Node) (length : Nat)
    (Step : Node → Usize → State → Usize → State → Usize → Prop) :=
  Walk source (fun node i before cursor after next =>
    Step node i before cursor after next ∧ Span length cursor next)

abbrev Scope := check.values.Scope
abbrev Selectors := check.body.Selectors
abbrev BodyState := Scope × Selectors

variable {A V T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
  CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
  S E Authored SourceRoute Key : Type}
variable (functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E)
  (values : check.values.Values V VF TypeId S E)
  (transitions : check.transition.Syntax T Ty S E)
  (bindings : check.bind.Syntax B S E)
  (codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E)
  (namesApi : check.values.Names M Key) (sourceApi : check.body.Source Q S E Authored SourceRoute)
  (readers : check.body.Readers A V T B C Q) (names : M) (key : Key)

/-- The invocation at a single authored position. The surrounding walk
requires success for every actual source node and threads the returned
scope, visible selectors, and retained cursor. -/
def AuthoredStep (target : Slice S) (entrypoint : Option F)
    (node : Authored) (position : Usize) (before : BodyState) (cursor : Usize)
    (after : BodyState) (next : Usize) : Prop :=
  check.body.Readers.authored_at transitions bindings codec functionsApi values sourceApi namesApi
    readers names key before.1 before.2 node position target cursor entrypoint =
    .ok (some next, after.1, after.2)

abbrev AuthoredWalk (source : Slice Authored) (target : Slice S) (entrypoint : Option F) :=
  Walk source.val (AuthoredStep functionsApi values transitions bindings codec namesApi sourceApi
    readers names key target entrypoint)

/-- Complete coverage of an authored block. Both cursors start at zero;
the source walk ends at the source length and the retained cursor ends
at the retained length. -/
def AuthoredCoverage (source : Slice Authored) (target : Slice S) (entrypoint : Option F)
    (before after : BodyState) : Prop :=
  AuthoredWalk functionsApi values transitions bindings codec namesApi sourceApi readers names key
    source target entrypoint 0#usize before 0#usize source.len after target.len

/-- Sil blocks and serve prefixes use the same ordered walk over their
own retained slices, with only the name scope threaded between statements. -/
def SilStep (target : Slice S)
    (node : S) (_position : Usize) (before : Scope) (cursor : Usize)
    (after : Scope) (next : Usize) : Prop :=
  check.body.Readers.sil_at transitions bindings codec functionsApi values sourceApi namesApi
    readers names key before node target cursor = .ok (some next, after)

abbrev SilWalk (source target : Slice S) :=
  Walk source.val (SilStep functionsApi values transitions bindings codec namesApi sourceApi
    readers names key target)

def SilCoverage (source target : Slice S) (before after : Scope) : Prop :=
  SilWalk functionsApi values transitions bindings codec namesApi sourceApi readers names key
    source target 0#usize before 0#usize source.len after target.len

/-- Each route in a become statement runs at the cursor left by the
previous route. Selectors are threaded across this walk in source order. -/
def RouteStep (scope : Scope) (target : Slice S)
    (node : SourceRoute) (_position : Usize) (before : Selectors) (cursor : Usize)
    (after : Selectors) (next : Usize) : Prop :=
  check.body.Readers.route_at transitions bindings codec functionsApi values sourceApi namesApi
    readers names key scope before node target cursor = .ok (some next, after)

abbrev RouteWalk (scope : Scope) (source : Slice SourceRoute) (target : Slice S) :=
  Walk source.val (RouteStep functionsApi values transitions bindings codec namesApi sourceApi
    readers names key scope target)

def RouteCoverage (scope : Scope) (source : Slice SourceRoute) (target : Slice S)
    (before : Selectors) (start : Usize) (after : Selectors) (stop : Usize) : Prop :=
  RouteWalk functionsApi values transitions bindings codec namesApi sourceApi readers names key
    scope source target 0#usize before start source.len after stop

/-- Blocks release the bindings and selectors introduced inside them,
while carrying the updated backing storage into the next check. -/
def ScopedAuthored (source : Slice Authored) (target : Slice S) (before after : BodyState) : Prop :=
  ∃ inner,
    AuthoredCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      source target none before inner ∧
    after = ({ inner.1 with used := before.1.used }, { before.2 with ids := inner.2.ids })

def ScopedSil (source target : Slice S) (before after : Scope) : Prop :=
  ∃ inner,
    SilCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      source target before inner ∧
    after = { inner with used := before.used }

/-- The two possible shapes of an authored else arm. An else-if lives in a
retained else arm containing exactly one statement. -/
def ElseCoverage (source : Authored) (target : Slice S) (before after : BodyState) : Prop :=
  (∃ body, sourceApi.authored readers.source source = .ok (.Block body) ∧
    ScopedAuthored functionsApi values transitions bindings codec namesApi sourceApi readers names key
      body target before after) ∨
  (∃ condition yes no retained,
    sourceApi.authored readers.source source = .ok (.If condition yes no) ∧
    target.val = [retained] ∧
    check.body.Readers.authored_if transitions bindings codec functionsApi values sourceApi namesApi
      readers names key before.1 before.2 condition yes no retained = .ok (true, after.1, after.2))

/-- An authored if compares the condition, covers the entire then arm,
and agrees on the presence of an else arm. The else arm receives the
scope and selector state after the then arm has restored its depths. -/
def IfCoverage (condition : E) (yes : Authored) (no : Option Authored)
    (target : S) (before after : BodyState) : Prop :=
  ∃ retainedYes retainedNo authoredYes test middle,
    functionsApi.command readers.syntax target = .ok (.If retainedYes retainedNo) ∧
    sourceApi.authored readers.source yes = .ok (.Block authoredYes) ∧
    values.TermsInst.accessSyntaxInst.termsTreeInst.operand readers.values target 0#usize =
      .ok (some test) ∧
    check.body.Readers.term transitions bindings codec functionsApi values sourceApi namesApi
      readers names key before.1 condition test = .ok true ∧
    ScopedAuthored functionsApi values transitions bindings codec namesApi sourceApi readers names key
      authoredYes retainedYes before middle ∧
    (match no, retainedNo with
      | none, none => after = middle
      | some left, some right =>
        ElseCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
          left right middle after
      | _, _ => False)

/-- A serve block covers the full retained statement prefix located by the
codec check. The answer is checked in the resulting scope before its
depth is restored. -/
def ServeCoverage (entrypoint : F) (position : Usize) (node : Authored)
    (authoredPrefix : Slice S) (answer : E) (target : S) (before after : Scope) : Prop :=
  ∃ method bus retained inner,
    sourceApi.serve readers.source position node = .ok (some method) ∧
    codec.codec_param readers.codec entrypoint 0#usize = .ok (some (bus, .Bytes)) ∧
    codec.block_site readers.codec target = .ok (some method.site) ∧
    check.codec.serve_block codec readers.codec target method bus = .ok (some retained) ∧
    SilCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      authoredPrefix retained.statements before inner ∧
    check.values.dispatch.argument values.TermsInst namesApi readers.values names key inner
      answer retained.answer (match method.method.result with | .FixedBytes n => some n | _ => none) =
        .ok true ∧
    after = { inner with used := before.used }

/-- Invert one authored step using the shape returned by the source reader.
The block, if, and serve cases each consume one retained statement at the
incoming cursor and expose the checked slices inside it. -/
def AuthoredCase (target : Slice S) (entrypoint : Option F) (node : Authored) (position : Usize)
    (before : BodyState) (cursor : Usize) (after : BodyState) (next : Usize)
    (view : check.body.Authored S E Authored SourceRoute) : Prop :=
  match view with
  | .Sil stmt =>
    after.2 = before.2 ∧
    SilStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target stmt position before.1 cursor after.1 next
  | .Block body =>
    ∃ stmt actual, target.val[cursor.val]? = some stmt ∧ next.val = cursor.val + 1 ∧
      functionsApi.command readers.syntax stmt = .ok (.Block actual) ∧
      ScopedAuthored functionsApi values transitions bindings codec namesApi sourceApi readers names key
        body actual before after
  | .If condition yes no =>
    ∃ stmt, target.val[cursor.val]? = some stmt ∧ next.val = cursor.val + 1 ∧
      IfCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
        condition yes no stmt before after
  | .Become routes | .ForeignBecome routes =>
    after.1 = before.1 ∧
    RouteCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      before.1 routes target before.2 cursor after.2 next
  | .Serve authoredPrefix answer =>
    ∃ entry stmt, entrypoint = some entry ∧ target.val[cursor.val]? = some stmt ∧
      next.val = cursor.val + 1 ∧ after.2 = before.2 ∧
      ServeCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
        entry position node authoredPrefix answer stmt before.1 after.1
  | .Unchecked output =>
    sourceApi.unchecked readers.source = .ok (some output) ∧ after = before ∧ next = cursor

/-- The immediate children of a retained control statement are covered
in their entirety. Both sides must agree on the presence of an else arm. -/
def SilChildrenCoverage (source target : S) (before after : Scope) : Prop :=
  ∃ left right,
    functionsApi.command readers.syntax source = .ok left ∧
    functionsApi.command readers.syntax target = .ok right ∧
    (match left, right with
      | .For source, .For target | .Block source, .Block target =>
        ScopedSil functionsApi values transitions bindings codec namesApi sourceApi readers names key
          source target before after
      | .If source sourceElse, .If target targetElse =>
        ∃ middle,
          ScopedSil functionsApi values transitions bindings codec namesApi sourceApi readers names key
            source target before middle ∧
          (match sourceElse, targetElse with
            | none, none => after = middle
            | some l, some r =>
              ScopedSil functionsApi values transitions bindings codec namesApi sourceApi readers names key
                l r middle after
            | _, _ => False)
      | _, _ => False)

/-- The control head checks before entering the body. The head's bindings
are visible inside the body, and the enclosing depth is restored on exit. -/
def SilControlCoverage (source target : S) (before after : Scope) : Prop :=
  ∃ headScope inner,
    check.values.statements.statement_head functionsApi values namesApi readers.syntax readers.values
      names key before source target = .ok (true, headScope) ∧
    (∃ l r, functionsApi.command readers.syntax source = .ok l ∧
      functionsApi.command readers.syntax target = .ok r ∧
      Statements.Head (Preservation.view functionsApi values namesApi readers.syntax readers.values
        names key) source target l r before headScope) ∧
    SilChildrenCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      source target headScope inner ∧
    after = { inner with used := before.used }

/-- The route's matched span is the one accepted by the transition checker.
A returned retained state operand must match the authored state operand.
The selector state carried by the next route reflects any insertion here. -/
def RouteChecked (scope : Scope) (target : Slice S) (node : SourceRoute)
    (before : Selectors) (cursor : Usize) (after : Selectors) (next : Usize) : Prop :=
  ∃ plan visible matched,
    sourceApi.route readers.source node = .ok (some plan) ∧
    (match plan.selector with
      | none => visible = false
      | some id => check.body.Selectors.contains before id = .ok visible) ∧
    check.transition.check transitions readers.transitions plan.facts target cursor visible =
      .ok (some matched) ∧
    next = matched.next ∧
    (match matched.source with
      | none => True
      | some actual => ∃ state, plan.state = some state ∧
        check.body.Readers.term transitions bindings codec functionsApi values sourceApi namesApi
          readers names key scope state actual = .ok true) ∧
    (match plan.selector with
      | none => after = before
      | some id => if visible then after = before else check.body.Selectors.insert before id = .ok after)

/-- A checked binding compares its index and any retained hash operand
before checking and installing the binder in the name scope. -/
def BindingCoverage (target : Slice S) (node : S) (before : Scope) (cursor : Usize)
    (after : Scope) (next : Usize) : Prop :=
  ∃ checked retained left right binding,
    check.bind.check bindings readers.bindings node target cursor = .ok (some checked) ∧
    next = checked.next ∧
    target.val[cursor.val]? = some retained ∧
    values.modifier readers.values node 0#usize = .ok none ∧
    values.modifier readers.values retained 0#usize = .ok none ∧
    check.body.Readers.term transitions bindings codec functionsApi values sourceApi namesApi
      readers names key before checked.index.1 checked.index.2 = .ok true ∧
    (match checked.hash with
      | none => True
      | some (source, actual) =>
        check.body.Readers.term transitions bindings codec functionsApi values sourceApi namesApi
          readers names key before source actual = .ok true) ∧
    values.binder readers.values node 0#usize = .ok (some left) ∧
    values.binder readers.values retained 0#usize = .ok (some right) ∧
    namesApi.binding names key left.site .Binder = .ok binding ∧
    check.values.statements.binder_name namesApi names key before binding
      left.name right.name = .ok (true, after)

/-- Sil statements either leave the cursor on a marker, consume the four
statements of a checked binding, or compare one retained statement. -/
def SilCase (target : Slice S) (node : S) (before : Scope) (cursor : Usize)
    (after : Scope) (next : Usize) : Prop :=
  (check.body.Readers.unrestricted transitions bindings codec functionsApi values sourceApi
    readers node = .ok true ∧ after = before ∧ next = cursor) ∨
  (BindingCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
    target node before cursor after next ∧ next.val = cursor.val + 4 ∧ next.val ≤ target.val.length) ∨
  (∃ retained, target.val[cursor.val]? = some retained ∧ next.val = cursor.val + 1 ∧
    ((check.values.statements.statement functionsApi values namesApi readers.syntax readers.values
      names key before node retained = .ok (true, after) ∧
      Statements.Walk (Preservation.view functionsApi values namesApi readers.syntax readers.values
        names key) (.statement node retained) before after) ∨
      SilControlCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
        node retained before after))

/-- The slice checked by an entry starts precisely at the prelude boundary.
On return, the lexical scope depth is restored. -/
def EntryCoverage (source : Slice Authored) (entrypoint : F) (start : Usize)
    (before after : Scope) : Prop :=
  ∃ body suffix initialSelectors finalState,
    functionsApi.astProgramInst.body readers.syntax entrypoint = .ok body ∧
    start.val ≤ body.val.length ∧
    suffix.val = body.val.drop start.val ∧
    check.body.Selectors.new = .ok initialSelectors ∧
    Partition source.val suffix.val.length
      (AuthoredStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
        suffix (some entrypoint)) 0#usize (before, initialSelectors) 0#usize
        source.len finalState suffix.len ∧
    after = { finalState.1 with used := before.used }

/-- The accepted suffix has no unchecked gaps or leftover statements. -/
def Sound : Prop :=
  ∀ {A V T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
  CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
  S E Authored SourceRoute Key : Type}
  {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
  {values : check.values.Values V VF TypeId S E}
  {transitions : check.transition.Syntax T Ty S E}
  {bindings : check.bind.Syntax B S E}
  {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E}
  {namesApi : check.values.Names M Key} {sourceApi : check.body.Source Q S E Authored SourceRoute}
  {readers : check.body.Readers A V T B C Q} {names : M} {key : Key}
    {source : Slice Authored} {entrypoint : F} {start : Usize} {before after : Scope},
    check.body.check functionsApi values transitions bindings codec namesApi sourceApi
      readers names key before source entrypoint start = .ok (true, after) →
    EntryCoverage functionsApi values transitions bindings codec namesApi sourceApi
      readers names key source entrypoint start before after

end BodySpec
