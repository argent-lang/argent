import ReaderProof
import ReaderSpec
import Delegate
import Binding

open ReaderProof
open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace ReaderDelegate

open ReaderRule5 (opcode Unary)

private theorem appendBytes (vec : alloc.vec.Vec U8) (bytes : Slice U8)
    (out : alloc.vec.Vec U8)
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 vec bytes = .ok out) :
    out.val = vec.val ++ bytes.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨copy, read, h⟩ := bindOk h
    obtain ⟨_, cloned, vals, _⟩ := specReturn
      (List.clone_spec (clone := core.clone.CloneU8.clone) (l := bytes.val) (fun _ _ => rfl))
    have same : copy.val = bytes.val :=
      (congrArg Subtype.val (Result.ok_injective (read.symm.trans cloned))).trans vals
    obtain rfl := Result.ok_injective h
    simpa [alloc.vec.Vec.from_val] using
      congrArg (fun xs => vec.val ++ xs) same
  · simp at h

private theorem generatedShape (stem tail : Slice U8) (suffix : String) (out : alloc.vec.Vec U8)
    (ascii : tail.val = opcode suffix) (h : ast.generated stem tail = .ok out) :
    Generated stem suffix (alloc.vec.Vec.deref out) := by
  unfold ast.generated at h
  simp only [lift, bind_ok] at h
  obtain ⟨prefixBytes, created, h⟩ := bindOk h
  obtain ⟨_, returned, same⟩ := specReturn (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ (fun _ _ => rfl))
  have prefixVal : prefixBytes.val = opcode "gen__" := by
    rw [Result.ok_injective (created.symm.trans returned)]
    exact congrArg Slice.val same.symm
  obtain ⟨base, appended, h⟩ := bindOk h
  have bytes : out.val = opcode "gen__" ++ stem.val ++ opcode suffix := by
    rw [appendBytes base tail out h, appendBytes prefixBytes stem base appended, prefixVal, ascii]
  simpa [Generated, alloc.vec.Vec.deref, Slice.from_val] using bytes

private theorem byteCompare (left right : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right =
      .ok (decide (left = right)) := by
  obtain ⟨b, returned, eq⟩ := specReturn
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
      (fun _ _ => by simp [spec_ok]))
  cases b <;> simp_all

private theorem byteNe (left right : Slice U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      left right = .ok (decide (left ≠ right)) := by
  by_cases same : left = right <;>
    simp [core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.default, byteCompare, same]

private theorem indexShape (args : Slice E) (i : Usize) (arg : E)
    (hi : i.val < args.val.length) (h : Slice.index_usize args i = .ok arg) :
    arg = args.val[i.val] := by
  obtain ⟨_, indexed, elem⟩ := specReturn (Slice.index_usize_spec args i hi)
  exact (Result.ok_injective (h.symm.trans indexed)).trans elem

variable {A S E : Type} (sil : ast.Sil A S E) (a : A)

private theorem unaryShape (e arg : E) (bytes : Slice U8)
    (h : ast.unary sil a e bytes = .ok (some arg)) :
    Unary a sil e bytes.val arg := by
  unfold ast.unary at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try (solve | simp at h)
  case Call fnBytes args =>
    obtain ⟨same, compared, h⟩ := bindOk h
    split at h
    · rename_i yes
      rw [yes] at compared
      have sameBytes := byteEq fnBytes bytes compared
      dsimp only at h
      split at h
      · rename_i one
        have len : args.val.length = 1 := by scalar_tac
        obtain ⟨actualArg, returned, h⟩ := bindOk h
        obtain rfl := Option.some.inj (Result.ok_injective h)
        have argAt := indexShape args 0#usize actualArg (by simp [len]) returned
        exact ⟨fnBytes, args, read, congrArg Slice.val sameBytes,
          (List.eq_getElem_of_length_eq_one args.val len).trans (by rw [argAt]; rfl)⟩
      · simp at h
    · simp at h

private theorem namedShape (e : E) (bytes : Slice U8)
    (h : ast.named sil a e bytes = .ok true) :
    sil.expr a e = .ok (.Ident bytes) := by
  unfold ast.named at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> simp only [Result.ok.injEq, Bool.false_eq_true] at h
  case Ident actual =>
    obtain ⟨b, compared, h⟩ := bindOk h
    have yes : b = true := by cases b <;> simp_all
    rw [yes] at compared
    rw [byteEq actual bytes compared] at read
    exact read

private theorem activeShape (e : E) (h : ast.active sil a e = .ok true) :
    sil.expr a e = .ok .ActiveInputIndex := by
  unfold ast.active at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> simp_all

private theorem activeCallShape (e : E) (bytes : Slice U8) (op : String)
    (ascii : bytes.val = opcode op)
    (h : check.delegate.active_call sil a e bytes = .ok true) : ActiveCall sil a e op := by
  unfold check.delegate.active_call at h
  obtain ⟨arg, read, h⟩ := bindOk h
  cases arg with
  | none => simp at h
  | some input =>
    exact ⟨input, ascii ▸ unaryShape sil a e input bytes read, activeShape sil a input h⟩

private theorem slotShape (e : E) (n : I64)
    (h : check.delegate.slot sil a e = .ok (some n)) : SlotCall sil a e n := by
  unfold check.delegate.slot at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  case Call fn args =>
    simp only [lift, bind_ok, byteNe, decide_eq_true_eq] at h
    split at h
    · simp at h
    · rename_i neq
      have fnEq : fn.val = opcode "OpCovInputIdx" := by
        simp at neq
        rw [neq]
        rfl
      split at h
      · simp at h
      · rename_i size
        have len : args.val.length = 2 := by scalar_tac
        obtain ⟨cov, covIndex, h⟩ := bindOk h
        obtain ⟨b, named, h⟩ := bindOk h
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, reduceCtorEq,
          Result.ok.injEq] at h
        obtain ⟨slot, slotIndex, h⟩ := bindOk h
        obtain ⟨value, slotRead, h⟩ := bindOk h
        cases value <;> try solve | simp at h
        case Int m =>
          have mn : m = n := Option.some.inj (Result.ok_injective h)
          have covVal := indexShape args 0#usize cov (by simp [len]) covIndex
          have slotVal := indexShape args 1#usize slot (by simp [len]) slotIndex
          refine ⟨fn, args, cov, slot, read, fnEq, ?_, namedShape sil a cov ast.COV named, mn ▸ slotRead⟩
          exact (List.eq_getElem_of_length_eq_two args.val len).trans
            (by rw [covVal, slotVal]; rfl)

private theorem requirementShape (s : S) (e : E) (index state : Slice U8)
    (actor : check.identity.Identity) (g : delegate.Guard)
    (stmt : sil.stmt a s = .ok (.Require e))
    (h : check.delegate.requirement sil a e = .ok g) : GuardShape sil a index state actor s g := by
  have unrelated (eq : Result.ok delegate.Guard.Unrelated = .ok g) :
      GuardShape sil a index state actor s g := by
    obtain rfl := Result.ok_injective eq
    exact Or.inl ⟨e, stmt⟩
  unfold check.delegate.requirement at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try exact unrelated h
  case Binary op l r =>
    obtain ⟨right, readRight, h⟩ := bindOk h
    cases op <;> try exact unrelated h
    case Eq =>
      cases right <;> try exact unrelated h
      case Int n =>
        simp only [lift, bind_ok] at h
        obtain ⟨b, auth, h⟩ := bindOk h
        cases b
        · exact unrelated h
        · obtain rfl := Result.ok_injective h
          exact ⟨e, stmt, l, r, read, activeCallShape sil a l _ "OpAuthOutputCount" rfl auth, readRight⟩
    case Ne =>
      obtain ⟨b, active, h⟩ := bindOk h
      cases b
      · exact unrelated h
      · obtain ⟨slot, readSlot, h⟩ := bindOk h
        cases slot with
        | none => exact unrelated h
        | some n =>
          obtain rfl := Result.ok_injective h
          exact ⟨e, stmt, l, r, read, slotShape sil a l n readSlot, activeShape sil a r active⟩
    case Ge =>
      cases right <;> try exact unrelated h
      case Int n =>
        simp only [lift, bind_ok] at h
        obtain ⟨arg, call, h⟩ := bindOk h
        cases arg with
        | none => exact unrelated h
        | some cov =>
          obtain ⟨b, named, h⟩ := bindOk h
          cases b
          · exact unrelated h
          · obtain rfl := Result.ok_injective h
            exact ⟨e, stmt, l, r, read, ⟨cov, unaryShape sil a l cov _ call,
              namedShape sil a cov ast.COV named⟩, readRight⟩

private theorem spkShape (e arg : E) (h : check.identity.spk sil a e = .ok (some arg)) :
    sil.expr a e = .ok (.Indexed .InputScriptPubKey arg) := by
  unfold check.identity.spk at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  case Indexed readType operand =>
    cases readType <;> try solve | simp at h
    exact (Option.some.inj (Result.ok_injective h)) ▸ read

private def templateSuffix : Slice U8 := Slice.from (opcode "_template") (by
  have size : "_template".utf8ByteSize = 9 := by decide
  simp [opcode, size]
  scalar_tac)

private def prefixSuffix : Slice U8 := Slice.from (opcode "_prefix") (by
  have size : "_prefix".utf8ByteSize = 7 := by decide
  simp [opcode, size]
  scalar_tac)

private def suffixSuffix : Slice U8 := Slice.from (opcode "_suffix") (by
  have size : "_suffix".utf8ByteSize = 7 := by decide
  simp [opcode, size]
  scalar_tac)

private theorem lengthShape (e : E) (stem : alloc.vec.Vec U8) (suffix : String)
    (tail : Slice U8) (localName : alloc.vec.Vec U8) (spelling : tail.val = opcode suffix)
    (generated : ast.generated stem.deref tail = .ok localName)
    (h : check.identity.length_of sil a e localName.deref = .ok true) :
    GeneratedLength sil a e stem suffix := by
  unfold check.identity.length_of at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> try solve | simp at h
  case Length source =>
    obtain ⟨isLength, named, h⟩ := bindOk h
    cases isLength with
    | false => simp at h
    | true =>
      exact ⟨source, read, _, generatedShape _ _ _ _ spelling generated,
        namedShape sil a source _ named⟩

/-- The extracted branches share the index and tag reads after computing
whether the accepted length form was found. -/
private def templateTail (args : Slice E) (stem : alloc.vec.Vec U8) (index : Slice U8)
    (lengths : Result Bool) : Result Bool := do
  let operand ← Slice.index_usize args 0#usize
  let peer ← ast.named sil a operand index
  if peer then
    let tag ← Slice.index_usize args 3#usize
    let tagName ← ast.generated stem.deref templateSuffix
    let tagMatches ← ast.named sil a tag tagName.deref
    if tagMatches then lengths else .ok false
  else .ok false

private theorem templateTailShape (args : Slice E) (stem : alloc.vec.Vec U8) (index : Slice U8)
    (lengths : Result Bool)
    (h : templateTail sil a args stem index lengths = .ok true) :
    ∃ operand tag, Slice.index_usize args 0#usize = .ok operand ∧
      Slice.index_usize args 3#usize = .ok tag ∧ sil.expr a operand = .ok (.Ident index) ∧
      GeneratedIdent sil a tag stem "_template" ∧ lengths = .ok true := by
  unfold templateTail at h
  obtain ⟨operand, operandRead, h⟩ := bindOk h
  obtain ⟨peer, peerRead, h⟩ := bindOk h
  cases peer with
  | false => simp at h
  | true =>
    simp only [ite_true] at h
    obtain ⟨tag, tagRead, h⟩ := bindOk h
    obtain ⟨tagName, tagGenerated, h⟩ := bindOk h
    obtain ⟨tagMatches, tagNamed, h⟩ := bindOk h
    cases tagMatches with
    | false => simp at h
    | true =>
      exact ⟨operand, tag, operandRead, tagRead, namedShape sil a operand index peerRead,
        ⟨_, generatedShape _ _ "_template" _ rfl tagGenerated, namedShape sil a tag _ tagNamed⟩, h⟩

private def optionalLengths (args : Slice E) (stem : alloc.vec.Vec U8)
    (index : Slice U8) (pre post : E) (named : Bool) : Result Bool := do
  let preName ← ast.generated stem.deref prefixSuffix
  let directPre ← check.identity.length_of sil a pre preName.deref
  if directPre then
    let postName ← ast.generated stem.deref suffixSuffix
    let directPost ← check.identity.length_of sil a post postName.deref
    templateTail sil a args stem index (if named then .ok true else .ok directPost)
  else
    templateTail sil a args stem index (if named then .ok true else .ok false)

private theorem optionalLengthShape (args : Slice E) (stem : alloc.vec.Vec U8)
    (index : Slice U8) (pre post : E) (named : Bool)
    (h : optionalLengths sil a args stem index pre post named = .ok true) :
    ∃ operand tag, Slice.index_usize args 0#usize = .ok operand ∧
      Slice.index_usize args 3#usize = .ok tag ∧ sil.expr a operand = .ok (.Ident index) ∧
      GeneratedIdent sil a tag stem "_template" ∧
      (named = true ∨
        GeneratedLength sil a pre stem "_prefix" ∧ GeneratedLength sil a post stem "_suffix") := by
  unfold optionalLengths at h
  obtain ⟨preName, preGenerated, h⟩ := bindOk h
  obtain ⟨directPre, preLength, h⟩ := bindOk h
  cases directPre with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨operand, tag, atOperand, atTag, peer, template, accepted⟩ :=
      templateTailShape sil a args stem index _ h
    exact ⟨operand, tag, atOperand, atTag, peer, template,
      .inl (by cases named <;> simp_all)⟩
  | true =>
    simp only [ite_true] at h
    obtain ⟨postName, postGenerated, h⟩ := bindOk h
    obtain ⟨directPost, postLength, h⟩ := bindOk h
    obtain ⟨operand, tag, atOperand, atTag, peer, template, accepted⟩ :=
      templateTailShape sil a args stem index _ h
    have form : named = true ∨ directPost = true := by
      cases named <;> cases directPost <;> simp_all
    refine ⟨operand, tag, atOperand, atTag, peer, template, form.imp_right (fun eq => ?_)⟩
    exact ⟨lengthShape sil a pre stem "_prefix" _ _ rfl preGenerated preLength,
      lengthShape sil a post stem "_suffix" _ _ rfl postGenerated (eq ▸ postLength)⟩

theorem inputShape (actor : check.identity.Identity) (s : S) (index state : Slice U8)
    (optional : Bool)
    (h : check.identity.Identity.matches sil actor a s index state optional = .ok true) :
    InputUse sil a index state s optional actor := by
  unfold check.identity.Identity.matches at h
  obtain ⟨stmt, read, h⟩ := bindOk h
  cases stmt <;> try solve | simp at h
  case Require e =>
    obtain ⟨expr, value, h⟩ := bindOk h
    cases expr <;> try solve | simp at h
    case Binary op l r =>
      cases op <;> try solve | simp at h
      case Eq =>
        obtain ⟨input, spk, h⟩ := bindOk h
        cases input with
        | none => simp at h
        | some input =>
          obtain ⟨b, named, h⟩ := bindOk h
          cases b
          · simp at h
          · have left : ScriptAt sil a l (fun i => sil.expr a i = .ok (.Ident index)) :=
              ⟨input, spkShape sil a l input spk, namedShape sil a input index named⟩
            cases actor <;> try solve | simp at h
            case FixedSelf =>
              obtain ⟨arg, right, h⟩ := bindOk h
              cases arg with
              | none => simp at h
              | some arg =>
                exact ⟨e, read, l, r, value, left, arg, spkShape sil a r arg right, activeShape sil a arg h⟩
            case Fixed =>
              simp only [lift, bind_ok] at h
              obtain ⟨arg, right, h⟩ := bindOk h
              cases arg with
              | none => simp at h
              | some arg =>
                exact ⟨e, read, l, r, value, left, arg, unaryShape sil a r arg _ right,
                  namedShape sil a arg _ h⟩
  case Let id ty value =>
    cases value with
    | none => simp at h
    | some init =>
      obtain ⟨b, stateName, h⟩ := bindOk h
      cases b
      · simp at h
      · have stateLet : sil.stmt a s = .ok (.Let state ty (some init)) := byteEq id state stateName ▸ read
        obtain ⟨expr, exprRead, h⟩ := bindOk h
        cases expr <;> try solve | simp at h
        case Call fn args =>
          cases actor <;> try solve | simp at h
          case Singleton =>
            simp only [lift, bind_ok] at h
            obtain ⟨b, op, h⟩ := bindOk h
            cases b
            · simp at h
            · simp only [ite_true] at h
              split at h
              · rename_i size
                have len : args.val.length = 1 := by scalar_tac
                obtain ⟨arg, indexed, h⟩ := bindOk h
                have argAt := indexShape args 0#usize arg (by simp [len]) indexed
                refine ⟨ty, init, arg, stateLet, ⟨fn, args, exprRead, ?_, ?_⟩, namedShape sil a arg index h⟩
                · rw [byteEq _ _ op]
                  rfl
                · exact (List.eq_getElem_of_length_eq_one args.val len).trans (by rw [argAt]; rfl)
              · simp at h
          case Template =>
            rename_i stem _ _ _
            simp only [lift, bind_ok] at h
            obtain ⟨b, op, h⟩ := bindOk h
            cases b
            · simp at h
            · simp only [ite_true] at h
              split at h
              · rename_i size
                have len : args.val.length = 4 := by scalar_tac
                obtain ⟨prefixArg, prefixAt, h⟩ := bindOk h
                obtain ⟨suffixArg, suffixAt, h⟩ := bindOk h
                obtain ⟨prefixName, prefixGenerated, h⟩ := bindOk h
                obtain ⟨prefixNamed, prefixRead, h⟩ := bindOk h
                have assemble (arg template : E) (atArg : args.index_usize 0#usize = .ok arg)
                    (atTemplate : args.index_usize 3#usize = .ok template)
                    (peer : sil.expr a arg = .ok (.Ident index))
                    (operands : TemplateOperands sil a optional stem prefixArg suffixArg template) :
                    InputUse sil a index state s optional (.Template stem) := by
                  have i0 := indexShape args 0#usize arg (by simp [len]) atArg
                  have i1 := indexShape args 1#usize prefixArg (by simp [len]) prefixAt
                  have i2 := indexShape args 2#usize suffixArg (by simp [len]) suffixAt
                  have i3 := indexShape args 3#usize template (by simp [len]) atTemplate
                  refine ⟨ty, init, fn, args, arg, prefixArg, suffixArg, template, stateLet, exprRead,
                    ?_, ?_, peer, operands⟩
                  · rw [byteEq _ _ op]
                    rfl
                  · exact (List.eq_getElem_of_length_eq_four args.val len).trans (by rw [i0, i1, i2, i3]; rfl)
                cases prefixNamed with
                | false =>
                  simp only [Bool.false_eq_true, ite_false] at h
                  cases optional with
                  | false =>
                    simp only [Bool.false_eq_true, ite_false] at h
                    obtain ⟨_, _, _, _, _, _, impossible⟩ :=
                      templateTailShape sil a args stem index (.ok false) h
                    simp at impossible
                  | true =>
                    simp only [ite_true] at h
                    obtain ⟨arg, template, atArg, atTemplate, peer, tag, form⟩ :=
                      optionalLengthShape sil a args stem index prefixArg suffixArg false h
                    exact assemble arg template atArg atTemplate peer
                      ⟨.inr (form.resolve_left (by decide)), tag⟩
                | true =>
                  simp only [ite_true] at h
                  obtain ⟨suffixName, suffixGenerated, h⟩ := bindOk h
                  obtain ⟨suffixNamed, suffixRead, h⟩ := bindOk h
                  have pre : GeneratedIdent sil a prefixArg stem "_prefix_len" :=
                    ⟨_, generatedShape _ _ "_prefix_len" _ rfl prefixGenerated,
                      namedShape sil a prefixArg _ prefixRead⟩
                  have post (yes : suffixNamed = true) : GeneratedIdent sil a suffixArg stem "_suffix_len" :=
                    ⟨_, generatedShape _ _ "_suffix_len" _ rfl suffixGenerated,
                      namedShape sil a suffixArg _ (yes ▸ suffixRead)⟩
                  cases optional with
                  | false =>
                    simp only [Bool.false_eq_true, ite_false] at h
                    obtain ⟨arg, template, atArg, atTemplate, peer, tag, accepted⟩ :=
                      templateTailShape sil a args stem index (if suffixNamed then .ok true else .ok false) h
                    have yes : suffixNamed = true := by
                      cases suffixNamed
                      · simp at accepted
                      · rfl
                    exact assemble arg template atArg atTemplate peer ⟨pre, post yes, tag⟩
                  | true =>
                    simp only [ite_true] at h
                    obtain ⟨arg, template, atArg, atTemplate, peer, tag, form⟩ :=
                      optionalLengthShape sil a args stem index prefixArg suffixArg suffixNamed h
                    exact assemble arg template atArg atTemplate peer
                      ⟨form.imp_left (fun yes => ⟨pre, post yes⟩), tag⟩
              · simp at h

theorem identityShape (actor : check.identity.Identity) (s : S) (index state : Slice U8)
    (h : check.identity.Identity.matches sil actor a s index state false = .ok true) :
    LeaderUse sil a index state s actor :=
  inputShape sil a actor s index state false h

theorem projectShape (s : S) (index state : Slice U8) (actor : check.identity.Identity)
    (g : delegate.Guard) (h : check.delegate.project sil a s index state actor = .ok g) :
    GuardShape sil a index state actor s g := by
  have unsupported (h : Result.ok delegate.Guard.Unsupported = .ok g) :
      GuardShape sil a index state actor s g := by
    obtain rfl := Result.ok_injective h
    trivial
  have preserves (h : (do
      let cov ← ast.preserves sil a s ast.COV
      if cov then
        let i ← ast.preserves sil a s index
        if i then
          let st ← ast.preserves sil a s state
          if st then .ok delegate.Guard.Unrelated else .ok delegate.Guard.Unsupported
        else .ok delegate.Guard.Unsupported
      else .ok delegate.Guard.Unsupported : Result delegate.Guard) = .ok g) :
      GuardShape sil a index state actor s g := by
    obtain ⟨b, cov, h⟩ := bindOk h
    cases b
    · exact unsupported h
    · obtain ⟨b, idx, h⟩ := bindOk h
      cases b
      · exact unsupported h
      · obtain ⟨b, st, h⟩ := bindOk h
        cases b
        · exact unsupported h
        · obtain rfl := Result.ok_injective h
          exact Or.inr ⟨cov, idx, st⟩
  unfold check.delegate.project at h
  obtain ⟨matched, identity, h⟩ := bindOk h
  cases matched
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨stmt, read, h⟩ := bindOk h
    cases stmt <;> try exact preserves h
    case Require e => exact requirementShape sil a s e index state actor g read h
    case Let id ty value =>
      cases value with
      | none => exact preserves h
      | some init =>
        obtain ⟨b, nameCov, h⟩ := bindOk h
        cases b
        · cases ty <;> try exact preserves h
          case Int =>
            obtain ⟨b, nameIdx, h⟩ := bindOk h
            cases b
            · exact preserves h
            · obtain ⟨slot, readSlot, h⟩ := bindOk h
              cases slot with
              | none => exact unsupported h
              | some n =>
                obtain rfl := Result.ok_injective h
                exact ⟨init, byteEq id index nameIdx ▸ read, slotShape sil a init n readSlot⟩
        · cases ty <;> try exact unsupported h
          case FixedBytes =>
            simp only [ite_true] at h
            split at h
            · rename_i size
              simp only [lift, bind_ok] at h
              obtain ⟨b, call, h⟩ := bindOk h
              cases b
              · exact unsupported h
              · obtain rfl := Result.ok_injective h
                exact ⟨_, init, byteEq id ast.COV nameCov ▸ read, size,
                  activeCallShape sil a init _ "OpInputCovenantId" rfl call⟩
            · exact unsupported h
  · obtain rfl := Result.ok_injective h
    exact identityShape sil a actor s index state identity

private theorem projectLoop (body : Slice S) (index state : Slice U8)
    (actor : check.identity.Identity) (xs : List S) (i : Usize)
    (acc out : alloc.vec.Vec delegate.Guard)
    (suffix : body.val.drop i.val = xs) (size : acc.val.length = i.val)
    (returned : check.delegate.prelude_loop sil a body index state actor acc i = .ok out) :
    ∃ obs, List.Forall₂ (GuardShape sil a index state actor) xs obs ∧ out.val = acc.val ++ obs := by
  induction xs generalizing i acc with
  | nil =>
    have done : ¬ i < body.len := by
      change ¬ i.val < body.val.length
      simp at suffix
      omega
    rw [check.delegate.prelude_loop.eq_1, ite_eq_right done] at returned
    obtain rfl := Result.ok_injective returned
    exact ⟨[], .nil, by simp⟩
  | cons stmt rest ih =>
    have hi : i.val < body.val.length := by
      by_contra past
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt past)] at suffix
      contradiction
    rw [List.drop_eq_getElem_cons hi] at suffix
    obtain ⟨head, tail⟩ := List.cons.inj suffix
    rw [check.delegate.prelude_loop.eq_1, ite_eq_left (show i < body.len from hi)] at returned
    obtain ⟨s, read, restLoop⟩ := bindOk returned
    obtain ⟨_, indexed, elem⟩ := specReturn (Slice.index_usize_spec body i hi)
    have : s = stmt := (Result.ok_injective (read.symm.trans indexed)).trans (elem.trans head)
    subst s
    obtain ⟨o, projected, restLoop⟩ := bindOk restLoop
    obtain ⟨next, pushed, restLoop⟩ := bindOk restLoop
    obtain ⟨j, added, restLoop⟩ := bindOk restLoop
    have max : body.val.length ≤ Usize.max := body.property
    obtain ⟨_, push, vals⟩ := specReturn (alloc.vec.Vec.push_spec acc o (by omega))
    have nextVals : next.val = acc.val ++ [o] :=
      (congrArg (fun (v : alloc.vec.Vec delegate.Guard) => v.val)
        (Result.ok_injective (pushed.symm.trans push))).trans vals
    have room : i.val + (1#usize).val ≤ Usize.max := by simp; omega
    obtain ⟨_, add, indexVal⟩ := specReturn (Usize.add_spec room)
    have jVal : j.val = i.val + 1 := by
      simpa using
        (congrArg UScalar.val (Result.ok_injective (added.symm.trans add))).trans indexVal
    obtain ⟨obs, relation, result⟩ := ih j next (by simpa [jVal] using tail)
      (by simp [nextVals, size, jVal]) restLoop
    exact ⟨o :: obs, .cons (projectShape sil a stmt index state actor o projected) relation,
      by simpa [nextVals] using result⟩

/-- Acceptance on a delegate supplies the retained body, its checked leader
binding, and a syntax-supported observation for every top-level statement.
The production guard scan accepts those observations in their original order. -/
theorem acceptedProjection {Func Contract Entry Input Output Auth Route M Id Err ModelEntry EntryModel : Type}
    (api : ast.Program A Func Contract Entry Input Output Auth Route S E)
    (view : check.Model M Id Err ModelEntry EntryModel)
    (model : M) (source : Entry) (entry : EntryModel) (target : Func)
    (kind : api.SourceInst.kind a source = .ok .Delegate)
    (accepted : check.delegate.check api view a model source entry target = .ok true) :
    ∃ (body : Slice S) (index state : Slice U8) (actor : check.identity.Identity) (obs : Slice delegate.Guard),
      Context api view a model source entry target body index state actor ∧
      List.Forall₂ (GuardShape api.SourceInst.SilInst a index state actor) body.val obs.val ∧
      delegate.validate obs = .ok true := by
  have isDelegate : core.cmp.PartialEq.ne.trait_default ast.Kind.Insts.CoreCmpPartialEqKind
      ast.Kind.Delegate ast.Kind.Delegate = .ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      ast.Kind.Insts.CoreCmpPartialEqKind.eq]
  unfold check.delegate.check at accepted
  simp only [kind, bind_ok, isDelegate, Bool.false_eq_true, ite_false] at accepted
  obtain ⟨inputs, readInputs, h⟩ := bindOk accepted
  split at h
  · simp at h
  · rename_i size
    have one : inputs.val.length = 1 := by scalar_tac
    obtain ⟨identity, expected, h⟩ := bindOk h
    cases identity with
    | none => simp at h
    | some actor =>
      obtain ⟨input, indexed, h⟩ := bindOk h
      have inputAt := indexShape inputs 0#usize input (by simp [one]) indexed
      have singleInput : inputs.val = [input] :=
        (List.eq_getElem_of_length_eq_one inputs.val one).trans (by rw [inputAt]; rfl)
      obtain ⟨pair, readInput, h⟩ := bindOk h
      obtain ⟨handle, info⟩ := pair
      simp only [lift, bind_ok] at h
      obtain ⟨index, namedIndex, h⟩ := bindOk h
      obtain ⟨state, namedState, h⟩ := bindOk h
      obtain ⟨body, readBody, h⟩ := bindOk h
      obtain ⟨binding, checkedBinding, h⟩ := bindOk h
      cases binding with
      | none => simp [core.option.Option.is_none] at h
      | some bind =>
        obtain ⟨position, init⟩ := bind
        have matched := Binding.sound api.SourceInst.SilInst a body (alloc.vec.Vec.deref index)
          .Int position init checkedBinding
        simp only [core.option.Option.is_none, check.delegate.prelude] at h
        obtain ⟨out, scanned, valid⟩ := bindOk h
        obtain ⟨obs, shapes, vals⟩ := projectLoop api.SourceInst.SilInst a body
          (alloc.vec.Vec.deref index) (alloc.vec.Vec.deref state) actor body.val 0#usize _ out
          (by simp) (by simp) scanned
        refine ⟨body, alloc.vec.Vec.deref index, alloc.vec.Vec.deref state, actor,
          alloc.vec.Vec.deref out, ⟨readBody, expected, ?_, position, init, matched⟩, ?_, valid⟩
        · exact ⟨inputs, input, handle, info, readInputs, singleInput, readInput,
            generatedShape handle _ "_input_idx" index rfl namedIndex,
            generatedShape handle _ "_state" state rfl namedState⟩
        · simpa [alloc.vec.Vec.deref, vals] using shapes

theorem verified : Sound := by
  intro A Func Contract Entry Input Output Auth Route S E M Id Err ModelEntry EntryModel
    api view a model source entry target tx kind accepted execution
  obtain ⟨body, index, state, actor, obs, context, shapes, valid⟩ :=
    acceptedProjection a api view model source entry target kind accepted
  have safe := Delegate.sound tx obs
  rw [valid, spec_ok] at safe
  exact safe rfl (execution body index state actor obs.val context shapes)

end ReaderDelegate
