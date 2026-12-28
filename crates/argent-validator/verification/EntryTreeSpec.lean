import EntryScopeSpec
import EntryLifetimeSpec
import BindReplaySpec
import EntryCasesSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open check.values (Scope)
open check.functions (Command)
open FrameRun (Related State)

namespace EntryTree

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

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key

/-- Entries share the source machine for ordinary statements, branches
and loops. A marker has no effect. A binding can return its index only
after checking the selected script. Neither can use a normal call. -/
inductive Action (node : S) (st : State Usize V) : ActionRun.Effect V → Prop where
  | marker : EntryCases.Marker view node → Action node st (.bind [])
  | binding : BindRun.Source bindings readers.bindings view call.domain scripts
      call.runtime.src node st result i →
    (view).binder node 0#usize = .ok (some binder) →
    Action node st (.bind [(binder.field, call.domain.num i)])
  | normal : ¬ EntryCases.Marker view node →
    ¬ EntryCases.Binding bindings readers.bindings node →
    (left view call.runtime).action node st eff → Action node st eff

abbrev machine := withAction view (Action functionsApi values bindings namesApi readers names key call scripts)

/-- The local interpretation at a non-special head. This includes
expression laws only for stores in which the statement executes. -/
structure Local (s t : S) (before : Scope) : Prop where
  lexical : ∀ {l}, (view).command s = .ok l → Lexical view call.runtime s l before
  types : ∀ {x site y}, (view).type x site y → call.runtime.lt site x = call.runtime.rt y
  casts : ∀ {rt}, call.runtime.valid t rt → Arguments.Laws view (call.runtime.dst t rt) call.runtime.ops.cast
  eval : ∀ {st rt}, Related before st rt → call.runtime.valid t rt →
    CheckedRun.AtPoint values.TermsInst namesApi readers.values names key call s t before st rt

/-- Only nodes reached by the static walk require reader and primitive
laws. A nested control head passes the local obligations down to the
body pair at that child index, using its actual lexical starting scope. -/
structure AtNode (nested : Slice S → Slice S → Scope → Prop)
    (s : S) (target : Slice S) (before : Scope) (cursor : Usize) (after : Scope) (next : Usize) : Prop where
  binding : BodySpec.BindingCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target s before cursor after next →
    BindReplay.Context functionsApi values bindings namesApi readers names key call scripts s target before cursor
  ordinary : ∀ {t}, target.val[cursor.val]? = some t → next.val = cursor.val + 1 →
    Local functionsApi values namesApi readers names key call s t before
  children : ∀ {t l r mid inner} {i : Nat} {ls rs : Slice S} {start stop},
    target.val[cursor.val]? = some t → next.val = cursor.val + 1 →
    (view).command s = .ok l → (view).command t = .ok r → Head view s t l r before mid →
    BodySpec.SilChildrenCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      s t mid inner →
    (bodies l)[i]? = some ls.val → (bodies r)[i]? = some rs.val →
    EntryScope.Restored mid start →
    BodySpec.ScopedSil functionsApi values transitions bindings codec namesApi sourceApi readers names key
      ls rs start stop → nested ls rs start

/-- The bound counts nesting of source blocks only. It imposes no limit
on the number of iterations or on the number of statements in a block. -/
def Ready : Nat → Slice S → Slice S → Scope → Prop
  | 0, _, _, _ => False
  | n+1, xs, ys, initial =>
    Lifetime.Mode view true xs.val ∧
    EntryLifetime.One bindings readers.bindings view xs.val ∧
    ∀ {i s before cursor after next},
      SpanRun.At xs.val ys.val.length
        (BodySpec.SilStep functionsApi values transitions bindings codec namesApi sourceApi readers names key ys)
        0#usize initial 0#usize i before cursor → xs.val[i.val]? = some s →
      BodySpec.SilStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
        ys s i before cursor after next →
      AtNode functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts
        (Ready n) s ys before cursor after next

/-- A successful target sequence on a checked statement list replays
in the entry interpreter. At a normal exit the frames remain related.
An early return carries precisely the same list of values. -/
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
    {xs ys : Slice S} {before after : Scope} {depth : Nat},
    check.body.Readers.sil_sequence transitions bindings codec functionsApi values sourceApi namesApi
      readers names key before xs ys = .ok (true, after) →
    let d := Preservation.view functionsApi values namesApi readers.syntax readers.values names key
    call.runtime.entry = true →
    BindSlice.Readers bindings.astSilInst readers.bindings d →
    CheckedRun.Calls call →
    Ready functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts
      depth xs ys before →
    ∀ {st rt out}, Related before st rt →
      Run d call.runtime.entry (Plain d call.runtime) (.sequence ys.val) rt out →
      Live d call.runtime (.sequence ys.val) rt out →
      ∃ result, Run d call.runtime.entry
        (machine functionsApi values bindings namesApi readers names key call scripts) (.sequence xs.val) st result ∧
        Same after result out

end EntryTree
