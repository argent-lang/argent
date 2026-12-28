import AuthLifetimeSpec
import EntryTreeSpec
import EntryValueSpec
import ServeRunSpec
import RouteCoverSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open check.values (Scope)
open FrameRun (State Related)
open BodySpec (BodyState Selectors)
open SpanRun (part)

namespace AuthRun

/-- Source interpretations for the parts of an entry that interact
with a transaction. A route and a service must both fall through.
The route flag distinguishes a foreign continuation from a local one.
Only private scratch names can end at a route's enclosing boundary. -/
structure Effects (S E Authored SourceRoute V : Type) where
  eval : State Usize V → TermRun.Eval E V
  world : RouteSlot.World V
  validation : RouteCall.Builtins V
  size : V → Option Nat
  demand : Bool → SourceRoute → State Usize V → RouteDemand.Demand V
  wire : WireValue.Codec V
  payload : Authored → check.codec.Serve → List U8 → Prop
  scratch : Bytes → Prop

/-- Source output semantics. The source chooses the exact indices and
the checks to apply at each position. Only private temporaries may
change during validation. -/
def Effects.route {S E X R V : Type} (eff : Effects S E X R V)
    (external : Bool) (x : R) (l post : State Usize V) : Prop :=
  RouteDemand.Holds eff.world eff.validation (eff.demand external x l) ∧
  post.keys = l.keys ∧ post.frame.slots = l.frame.slots ∧
  ∀ label, ¬ eff.scratch label → post.frame.globals label = l.frame.globals label

def advance {X V : Type} (action : X → State Usize V → State Usize V → Prop) :
    SpanRun.Action X V :=
  fun x st result => ∃ post, result = .next post ∧ action x st post

/-- One Argent statement. A condition evaluates in the incoming source
store and chooses exactly one arm. A block restores its own declarations
while keeping assignments to outer variables. The rules have no retained
statements or checker cursors as inputs. -/
inductive Step {S E Authored SourceRoute Q Ty V : Type}
    (api : check.body.Source Q S E Authored SourceRoute) (q : Q)
    (d : View S E Ty) (sil : Machine S Usize V) (flag : Bool → V)
    (eff : Effects S E Authored SourceRoute V)
    (serviceAt : Authored → Slice S → E → State Usize V → State Usize V → Prop) :
    SpanRun.Action Authored V where
  | embed : api.authored q x = .ok (.Sil stmt) →
      Run d true sil (.statement stmt) st result → Step api q d sil flag eff serviceAt x st result
  | block : api.authored q x = .ok (.Block body) →
      AuthLifetime.Block api q d eff.scratch body.val labels →
      SpanRun.Sequence (Step api q d sil flag eff serviceAt) body.val st result →
      Step api q d sil flag eff serviceAt x st (close labels st result)
  | yes : api.authored q x = .ok (.If testExpr arm other) → eff.eval st testExpr (flag true) →
      Step api q d sil flag eff serviceAt arm st result → Step api q d sil flag eff serviceAt x st result
  | no : api.authored q x = .ok (.If testExpr arm (some other)) → eff.eval st testExpr (flag false) →
      Step api q d sil flag eff serviceAt other st result → Step api q d sil flag eff serviceAt x st result
  | skip : api.authored q x = .ok (.If testExpr arm none) → eff.eval st testExpr (flag false) →
      Step api q d sil flag eff serviceAt x st (.next st)
  | become : api.authored q x = .ok (.Become routes) →
      SpanRun.Sequence (advance (eff.route false)) routes.val st (.next post) →
      Step api q d sil flag eff serviceAt x st (.next post)
  | foreign : api.authored q x = .ok (.ForeignBecome routes) →
      SpanRun.Sequence (advance (eff.route true)) routes.val st (.next post) →
      Step api q d sil flag eff serviceAt x st (.next post)
  | service : api.authored q x = .ok (.Serve stmts answer) →
      serviceAt x stmts answer st post → Step api q d sil flag eff serviceAt x st (.next post)
  | unchecked : api.authored q x = .ok (.Unchecked output) → api.unchecked q = .ok (some output) →
      Step api q d sil flag eff serviceAt x st (.next st)

section
variable {A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D : Type}
    (functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E)
    (values : check.values.Values R VF TypeId S E)
    (transitions : check.transition.Syntax T Ty S E)
    (bindings : check.bind.Syntax B S E)
    (codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
      CodecAuth CodecRoute S E)
    (namesApi : check.values.Names M Key) (sourceApi : check.body.Source Q S E Authored SourceRoute)
    (readers : check.body.Readers A R T B C Q) (names : M) (key : Key)
    (call : CheckedRun.Invocation S E TypeId V D) (scripts : BindRun.Scripts V)
    (eff : Effects S E Authored SourceRoute V)

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key
local notation "rhs" => right view call.runtime
local notation "lhs" => EntryTree.machine functionsApi values bindings namesApi readers names key call scripts
local notation "checkedStep" => BodySpec.AuthoredStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
local notation "checkedRoute" => BodySpec.RouteStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
local notation "scoped" => BodySpec.ScopedAuthored functionsApi values transitions bindings codec namesApi sourceApi readers names key

/-- A service uses the payload at its own input. The lambda executes
over its captured state and its answer must match the encoded reply.
A later source statement starts with the resulting store. -/
def Service (x : Authored) (stmts : Slice S) (answer : E) (l post : State Usize V) : Prop :=
  ∃ method data received provided, eff.payload x method data ∧
    WireServer.Observed eff.wire method.method data received provided ∧
    ServeRun.Source functionsApi values bindings namesApi readers names key call scripts eff.eval
      method stmts answer l received provided post

/-- A route policy takes the checked recipe and the per-item obligation.
Execution requires both the index bindings and the item checks. Other
policies may derive them from declarations and checked prelude values. -/
abbrev Binding (R V : Type) :=
  Bool → R → State Usize V → State Bytes V → check.transition.Route → Prop → Prop

def positions (external : Bool) (x : SourceRoute) (l : State Usize V)
    (r : State Bytes V) (route : check.transition.Route) (items : Prop) : Prop :=
  RouteDemand.Positions call.domain eff.world eff.scratch r.frame.globals
    (eff.demand external x l).indices route.location ∧ items

/-- A retained state expression is paired with the authored operand
of this route in the same lexical scope. -/
def StateOperand (scope : Scope) (authored retained : Option E) : Prop :=
  match retained with
  | none => True
  | some actual => ∃ x, authored = some x ∧
      Values.Fidelity values.TermsInst namesApi readers.values names key scope
        (ValuesSpec.Access values.TermsInst.accessSyntaxInst readers.values) x actual

/-- Interpret the prelude bindings and the physical data sent to a
validation primitive at a reached route site. The source operand pair
is supplied by the checker. These laws do not assume that a validation
call succeeds or that even one output satisfies the source check. -/
def RoutesWith (binding : Binding SourceRoute V) (external : Bool) (routes : Slice SourceRoute) (ys : Slice S)
    (before : BodyState) (cursor : Usize) : Prop :=
  RouteBody.Context transitions readers.transitions view call.runtime call.domain eff.world eff.validation ∧
  RouteLoop.Schedule call.domain call.runtime ∧
  ∀ {x i ids a plan visible result},
    SpanRun.At routes.val ys.val.length (checkedRoute before.1 ys)
      0#usize before.2 cursor i ids a →
    routes.val[i.val]? = some x →
    sourceApi.route readers.source x = .ok (some plan) →
    (match plan.selector with
     | none => visible = false
     | some id => check.body.Selectors.contains ids id = .ok visible) →
    check.transition.check transitions readers.transitions plan.facts ys a visible = .ok (some result) →
    StateOperand values namesApi readers names key before.1 plan.state result.source →
    ∀ {l r s}, ys.val[a.val]? = some s → Related before.1 l r → call.runtime.valid s r →
      RouteCount.Length transitions readers.transitions call.runtime call.domain r eff.size ∧
      RouteStore.Scratch eff.scratch plan.facts ∧
      binding external x l r plan.facts
        (RouteCover.Items transitions readers.transitions call.runtime call.domain eff.world
          eff.scratch plan.facts r visible (eff.demand external x l) ys a.val result)

abbrev Routes := RoutesWith functionsApi values transitions bindings codec namesApi sourceApi readers names key call eff
  (positions call eff)

/-- Local semantics for an if and its else-if chain. The then arm
restores the incoming scope before the checker visits the else arm. -/
def Branch (nested : Slice Authored → Slice S → BodyState → Prop) :
    Nat → E → Authored → Option Authored → S → BodyState → Prop
  | 0, _, _, _, _, _ => False
  | n+1, testExpr, yes, no, t, before =>
    (∀ {l r}, Related before.1 l r → call.runtime.valid t r →
      EntryValue.Point values.TermsInst namesApi readers.values names key before.1 call.domain
        (eff.eval l) (call.runtime.dst t r) testExpr) ∧
    ∀ {ts fs body mid}, (view).command t = .ok (.If ts fs) →
      sourceApi.authored readers.source yes = .ok (.Block body) →
      scoped body ts before mid →
      nested body ts before ∧
      ∀ {other arm}, no = some other → fs = some arm →
        (∀ {rest}, sourceApi.authored readers.source other = .ok (.Block rest) →
          nested rest arm mid) ∧
        (∀ {c y z u}, sourceApi.authored readers.source other = .ok (.If c y z) →
          arm.val = [u] → Branch nested n c y z u mid)

/-- Obligations at a visited source position. Only the matching source
constructor and the retained statements in its own span are relevant. -/
structure NodeWith (binding : Binding SourceRoute V)
    (nested : Slice Authored → Slice S → BodyState → Prop)
    (ys : Slice S) (ep : Option F) (x : Authored) (i : Usize)
    (before : BodyState) (a : Usize) (after : BodyState) (b : Usize) : Prop where
  embed : ∀ {s}, sourceApi.authored readers.source x = .ok (.Sil s) →
    ∃ depth, EntryTree.AtNode functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts
      (EntryTree.Ready functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts depth)
      s ys before.1 a after.1 b
  block : ∀ {body t actual}, sourceApi.authored readers.source x = .ok (.Block body) →
    ys.val[a.val]? = some t → (view).command t = .ok (.Block actual) →
    nested body actual before
  branch : ∀ {c y z t}, sourceApi.authored readers.source x = .ok (.If c y z) →
    ys.val[a.val]? = some t → ∃ depth, Branch functionsApi values transitions bindings codec namesApi sourceApi readers names key call eff nested depth c y z t before
  routes : ∀ {external : Bool} {routes}, sourceApi.authored readers.source x =
    .ok (if external then .ForeignBecome routes else .Become routes) →
    RoutesWith functionsApi values transitions bindings codec namesApi sourceApi readers names key call eff binding external routes ys before a
  serve : ∀ {stmts answer f t},
    sourceApi.authored readers.source x = .ok (.Serve stmts answer) →
    ep = some f → ys.val[a.val]? = some t →
    BodySpec.ServeCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      f i x stmts answer t before.1 after.1 →
    ∃ method bus,
      sourceApi.serve readers.source i x = .ok (some method) ∧
      codec.codec_param readers.codec f 0#usize = .ok (some (bus, .Bytes)) ∧
      eff.wire.domain = call.domain ∧
      WireServer.Laws codec readers.codec view call.runtime eff.wire bus method.method.result ∧
      (∀ {region inner}, check.codec.serve_block codec readers.codec t method bus = .ok (some region) →
        BodySpec.SilCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
          stmts region.statements before.1 inner →
        ServeRun.Context functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eff.eval
          method region stmts answer before.1 inner) ∧
      ∀ {r}, call.runtime.valid t r →
        ∃ data, eff.payload x method data ∧ r.frame.globals bus = some (call.domain.bytes data)

abbrev Node := NodeWith functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eff
  (positions call eff)

/-- The depth bounds source nesting only. No bound is placed on the
size of a retained span or on the number of loop iterations. -/
def ReadyWith (binding : Binding SourceRoute V) : Nat → Slice Authored → Slice S → Option F → BodyState → Prop
  | 0, _, _, _, _ => False
  | n+1, xs, ys, ep, initial =>
    AuthLifetime.Context functionsApi values transitions bindings codec namesApi sourceApi readers names key eff.scratch xs ys ∧
    ∀ {x i before a after b},
      SpanRun.At xs.val ys.val.length (checkedStep ys ep) 0#usize initial 0#usize i before a →
      xs.val[i.val]? = some x → checkedStep ys ep x i before a after b →
      NodeWith functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eff
        binding (fun ls rs start => ReadyWith binding n ls rs none start) ys ep x i before a after b

abbrev Ready := ReadyWith functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eff
  (positions call eff)

end

/-- For the exact checked suffix, every successful run replays in the
authored program. Service execution uses the payload at the live input.
Each reached output declaration uses its own indices and expected
data, supplied by the prelude and the interpretation of route operands. -/
def Sound : Prop :=
  ∀ {A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D : Type}
    (functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E)
    (values : check.values.Values R VF TypeId S E)
    (transitions : check.transition.Syntax T Ty S E)
    (bindings : check.bind.Syntax B S E)
    (codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
      CodecAuth CodecRoute S E)
    (namesApi : check.values.Names M Key) (sourceApi : check.body.Source Q S E Authored SourceRoute)
    (readers : check.body.Readers A R T B C Q) (names : M) (key : Key)
    (call : CheckedRun.Invocation S E TypeId V D) (scripts : BindRun.Scripts V)
    (eff : Effects S E Authored SourceRoute V)
    {xs : Slice Authored} {entry : F} {start : Usize} {before after : Scope},
    check.body.check functionsApi values transitions bindings codec namesApi sourceApi readers names key
      before xs entry start = .ok (true, after) →
    call.runtime.entry = true →
    CheckedRun.Calls call →
    ∀ {body : Slice S} {ys : Slice S} {ids depth}, functionsApi.astProgramInst.body readers.syntax entry = .ok body →
      ys.val = body.val.drop start.val →
      check.body.Selectors.new = .ok ids →
      Ready functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eff depth xs ys (some entry) (before, ids) →
      let d := Preservation.view functionsApi values namesApi readers.syntax readers.values names key
      let sil := EntryTree.machine functionsApi values bindings namesApi readers names key call scripts
      let action := Step sourceApi readers.source d sil call.runtime.ops.flag eff
        (Service functionsApi values bindings namesApi readers names key call scripts eff)
      ∀ {l r out}, Related before l r →
        Run d call.runtime.entry (Plain d call.runtime) (.sequence ys.val) r out →
        Live d call.runtime (.sequence ys.val) r out →
        ∃ result, SpanRun.Sequence action xs.val l result ∧
          (∀ vs, out = .returned vs → result = .returned vs) ∧
          (∀ post, out = .next post → ∃ ls, result = .next ls ∧
            ∀ label, ls.frame.globals label = post.frame.globals label)

end AuthRun
