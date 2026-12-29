import ReaderCallSpec
import RetainedCall
import ReaderStore
import ReaderNames
import ReaderInput

open Aeneas Aeneas.Std Validator TermRun ControlRun
open FrameRun (State)
open Statements (Bytes)
open check.values (Terms Names)

namespace ReaderCall

variable {A Field F C Entry Input Output Auth Route S E B Ty M Key V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {world : DispatchLink.World V} {view : Statements.View S E Ty}
    {runtime : ControlRun.Model S E Ty V T} {globals : Bytes → Option V}

/-- Build the wire interface from the selected function's actual run.
The observed result and parameter values come from that invocation. -/
theorem inputSelect {fn helper body initial receiver sent result}
    (names : ParameterNames api a) (readers : ReaderBody.Readers api a view)
    (semantics : Interprets api a world view runtime globals)
    (checked : Wire.ReaderBoundary api a fn helper)
    (exec : RetainedCall.Execution api.astProgramInst a view runtime globals fn
      (receiver :: sent) [result] body initial) :
    InputSelect.Run api a world.codec fn helper.method world.active world.scripts receiver sent result := by
  obtain ⟨points, trace⟩ := ReaderBody.sound readers checked exec.bodyRead exec.returned
  obtain ⟨count, readCount, numArgs, keys, atPosition, frame⟩ := exec.parameters
  have aligned : initial.keys.length = initial.frame.slots.length := by
    rw [frame]
    exact keys.trans numArgs.symm
  obtain ⟨_, final, last, stable, preserved⟩ := ReaderStore.sound readers checked exec.bodyRead aligned trace
  obtain ⟨project, raw, packed, substring, tests, prim⟩ := semantics checked exec trace last
  let wire := ReaderBody.machine runtime points (ReaderStore.lookup final) project raw packed
  have input : ReaderInput.InputLookup api a wire := fun read ev => prim.encode.ident read ev
  obtain ⟨script, obs⟩ := ReaderInput.sound (world := world) (lookup := ReaderStore.lookup final)
    (project := project) (raw := raw) (packed := packed) readers checked exec.bodyRead trace
    input prim.integer substring
  have control : ReaderBody.Control api a body wire result :=
    ReaderBody.control readers trace stable
  have safe := ReaderNames.sound names checked.1 exec.parameters
  have readParam {i label ty} (read : api.codec_param a fn i = .ok (some (label, ty))) :
      wire.lookup label = (receiver :: sent)[i.val]? := by
    obtain ⟨inside, _, fromProgram⟩ := names readCount read
    obtain ⟨_, _, fromFrame, installed⟩ := atPosition i inside
    cases Option.some.inj (Result.ok_injective (fromFrame.symm.trans fromProgram))
    change ReaderStore.lookup final label = _
    simpa only [frame] using ReaderStore.parameter readers checked exec.bodyRead preserved
      safe.nodup safe.frame safe.answer safe.input (i := i) installed
  refine ⟨body, wire, script, exec.bodyRead, {
    arity := ?_
    param := ?_
    typed := prim.typed
    executed := control.executed
    localValue := control.localValue
    finish := control.finish
    frame := obs.frame
    equal := by
      rintro s l r ⟨test, lhs, rhs, read, eq, left, right⟩ ok
      obtain ⟨_, _, atPoint, value⟩ := ReaderBody.guard readers trace read ok
      exact tests.equal atPoint eq left right value
    slice := prim.slice
    bytes := prim.bytes
    encode := ⟨prim.encode, by
      intro s test l r cast n read eq len number ok
      obtain ⟨_, _, atPoint, value⟩ := ReaderBody.guard readers trace read ok
      exact tests.length atPoint eq len number value⟩
    decode := prim.decode
    paramZero := ?_
    integer := prim.integer
    activeIndex := prim.activeIndex
    covIndex := prim.covIndex
    requireNe := by
      intro s test left right read ne ok
      exact ReaderBody.requireNe readers trace
        (fun atPoint value => tests.different atPoint ne value) read ok
    frameInput := obs.frameInput }⟩
  · intro n found
    cases Result.ok_injective (readCount.symm.trans found)
    exact numArgs.symm
  · intro i label ty positive read
    have actual := readParam read
    have drop : (receiver :: sent)[i.val]? = sent[i.val - 1]? := by
      cases atI : i.val with
      | zero => omega
      | succ n => simp
    exact actual.trans drop
  · intro label ty read
    exact readParam read

variable {contract : C} {helpers : Slice check.codec.Helper}
    {terms : Terms B Ty S E} {b : B} {names : Names M Key} {model : M} {key : Key}
    {stmt : S} {caller : State Bytes V} {named : Bytes → Prop} {primitive : OrdinaryRun.Action T V}

local notation "dst" => runtime.dst stmt caller
local notation "invocation" => RetainedCall.Invocation api.astProgramInst a view runtime globals contract

/-- The ordinary runtime call rule and the primitive interpretation of
its actual reader trace supply the dispatch target rule at this point. -/
theorem target
    (invert : RetainedCall.Inverts terms b dst runtime.rt (CallForms.expr named primitive invocation))
    (generated : ∀ {label : Bytes}, label.val.take check.codec.READER_PREFIX.val.length =
      check.codec.READER_PREFIX.val → named label)
    (checked : check.codec.check api a contract helpers = .ok true)
    (catalog : DispatchLink.Catalog helpers names model key world)
    (paramNames : ParameterNames api a) (readers : ReaderBody.Readers api a view)
    (semantics : Interprets api a world view runtime globals)
    (literal : ∀ {e width bytes value}, Values.FixedBytes terms b e width bytes →
      dst e value → value = world.codec.domain.bytes bytes) :
    DispatchLink.Target api a contract terms names b model key world dst where
  literal := literal
  invoke resolved head call spelling arity operand evaluated := by
    obtain ⟨actual, args, fs, fn, i, helper, body, initial, receiver, count, ordered, functions,
      atFn, namedFn, _, methodEq, _, boundary, exec⟩ :=
      RetainedCall.reader invert generated checked catalog resolved head call spelling arity operand evaluated
    have wireRun := inputSelect paramNames readers semantics boundary exec
    rw [methodEq] at wireRun
    exact ⟨actual, args, fs, fn, i, receiver, count, ordered, functions, atFn, namedFn, wireRun⟩

theorem sound : Sound := @target

end ReaderCall
