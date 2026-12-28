import RouteChoiceSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Ordinal TEMPLATE_CAST)
open Statements (Bytes View)
open FrameRun (State)
open TermRun (Domain)
open RouteSlot (World)

namespace RouteChoice

variable {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V}
    {ops : RouteCall.Builtins V} {ys : Slice S} {k : Nat}
    {st post : State Bytes V}

local notation "Context" => RouteBody.Context api a d m dom w ops

private theorem installed {label : Bytes} {kind} {expected actual : E}
    (shape : Local api a ys k label kind expected)
    (run : RoutePart.Declared api a m ys k label actual st post) :
    ∃ s value, m.valid s st ∧ m.dst s st expected value ∧
      post = { st with frame := Store.put st.frame value (.symbol label) } := by
  obtain ⟨_, _, atExpected, expectedRead, _⟩ := shape
  obtain ⟨s, _, value, atActual, actualRead, valid, eval, stored⟩ := run
  cases Option.some.inj (atExpected.symm.trans atActual)
  cases Result.ok_injective (expectedRead.symm.trans actualRead)
  exact ⟨_, value, valid, eval, stored⟩

private theorem compared {label : Bytes} {op : expression.Op} {limit : I64} {actual : E}
    (ctx : Context) (laws : Laws api a m dom) (kind : op = .Ge ∨ op = .Lt)
    (shape : Bound api a ys k label op limit) (run : RoutePart.Required api a m ys k actual st) :
    ∃ j : Int, st.frame.globals label = some (dom.num j) ∧ OrderHolds op j limit.val := by
  obtain ⟨_, left, right, ⟨_, atExpected, expectedRead⟩, test, ident, literal⟩ := shape
  obtain ⟨s, atActual, actualRead, valid, passed⟩ := run
  cases Option.some.inj (atExpected.symm.trans atActual)
  cases Result.ok_injective (expectedRead.symm.trans actualRead)
  obtain ⟨j, bound, leftEval, rightEval, order⟩ := laws.comparison valid kind test passed
  have slot := (ctx.live valid).slot
  have limitEq := dom.num_inj (slot.int literal rightEval)
  exact ⟨j, slot.ident ident leftEval, limitEq ▸ order⟩

private theorem stride {s : S} {e : E} {label : Bytes} {j n : Int}
    (ctx : Context) (laws : Laws api a m dom) (valid : m.valid s st)
    (readForm : Offset api a e label) (stored : st.frame.globals label = some (dom.num j))
    (evaluated : m.dst s st e (dom.num n)) : n = j * 32 := by
  obtain ⟨_, _, multiplied, ident, literal⟩ := readForm
  obtain ⟨l, r, left, right, value⟩ := laws.mul valid multiplied evaluated
  have slot := (ctx.live valid).slot
  have leftEq := dom.num_inj (Option.some.inj ((slot.ident ident left).symm.trans stored))
  have rightEq : r = 32 := by simpa using dom.num_inj (slot.int literal right)
  exact (dom.num_inj value).trans (by rw [leftEq, rightEq])

private theorem picked {selector : check.transition.Selector} {s : S} {e : E} {value : V} {j : Int}
    (ctx : Context) (laws : Laws api a m dom) (valid : m.valid s st)
    (shape : TemplateSlot api a selector e) (ordinal : st.frame.globals (bytes selector.index) =
      some (dom.num j)) (evaluated : m.dst s st e value) :
    ∃ (table chosen : List U8), st.frame.globals (bytes selector.table) = some (dom.bytes table) ∧
      (j * 32 + 32).toNat ≤ table.length ∧ chosen = (table.drop (j * 32).toNat).take 32 ∧
      value = dom.bytes chosen := by
  obtain ⟨_, _, _, _, _, _, _, cast, unary, arg, sliced, tableName, start, plus, offset, width⟩ := shape
  obtain ⟨raw, rawEval, castValue⟩ := laws.cast valid cast unary arg evaluated
  obtain ⟨table, lo, hi, tableEval, startEval, stopEval, nonnegative, _, within, rawValue⟩ :=
    laws.slice valid sliced rawEval
  have slot := (ctx.live valid).slot
  have loEq := stride ctx laws valid start ordinal startEval
  obtain ⟨delta, span, offsetEval, widthEval, stopValue⟩ := slot.add plus stopEval
  have deltaEq := stride ctx laws valid offset ordinal offsetEval
  have widthEq : span = 32 := by simpa using dom.num_inj (slot.int width widthEval)
  have hiEq : hi = j * 32 + 32 := by rw [dom.num_inj stopValue, deltaEq, widthEq]
  have count : hi.toNat - lo.toNat = 32 := by omega
  refine ⟨table, (table.drop (j * 32).toNat).take 32, slot.ident tableName tableEval,
    hiEq ▸ within, rfl, castValue _ ?_⟩
  rwa [count, loEq] at rawValue

/-- The executed comparison guards admit the original ordinal, and the
template declaration installs exactly that table slot. -/
theorem sound : Sound := by
  intro A Ty S E K V T api a d m dom w ops selector ys k st post ctx laws distinct execution
  obtain ⟨checked, ordinal, mid, lo, hi, template, saved, passedLo, passedHi, stored⟩ := execution
  obtain ⟨⟨_, indexDecl, ordinalShape⟩, loGuard, hiGuard, _, templateDecl, templateShape⟩ := checked
  obtain ⟨j, atIndex, lower⟩ := compared ctx laws (Or.inl rfl) loGuard passedLo
  obtain ⟨j', atIndex', upper⟩ := compared ctx laws (Or.inr rfl) hiGuard passedHi
  have eq : j' = j := dom.num_inj (Option.some.inj (atIndex'.symm.trans atIndex))
  subst j'
  obtain ⟨first, initialValue, initialReady, initialEval, midEq⟩ := installed indexDecl saved
  have indexValue : mid.frame.globals (bytes selector.index) = some initialValue := by
    simp [midEq, Store.put]
  have sameOrdinal := Option.some.inj (indexValue.symm.trans atIndex)
  have original : Origin dom st selector.value j := by
    have slot := (ctx.live initialReady).slot
    cases readForm : selector.value with
    | Fixed n =>
      have read := show expr api a _ = .ok (.Int n) by
        simpa only [OrdinalValue, readForm] using ordinalShape
      exact dom.num_inj ((slot.int read initialEval).symm.trans sameOrdinal)
    | Binding ident =>
      have read := show expr api a _ = .ok (.Ident (bytes ident)) by
        simpa only [OrdinalValue, readForm] using ordinalShape
      exact (slot.ident read initialEval).trans (congrArg some sameOrdinal)
  obtain ⟨last, value, ready, evaluated, postEq⟩ := installed templateDecl stored
  obtain ⟨table, chosen, lookup, within, selected, castValue⟩ :=
    picked ctx laws ready templateShape atIndex evaluated
  have tableEq : mid.frame.globals (bytes selector.table) = st.frame.globals (bytes selector.table) := by
    simp [midEq, Store.put, distinct.symm]
  refine ⟨j, table, chosen, original, tableEq.symm.trans lookup,
    ⟨by simpa [OrderHolds] using lower, upper, within, selected⟩, ?_⟩
  simp [postEq, Store.put, castValue]

end RouteChoice
