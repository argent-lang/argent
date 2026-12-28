import Validator

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace ReaderBind

variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

def BinaryRequire (stmt : S) (op : expression.Op) (left right : E) : Prop :=
  ∃ expr, sil.stmt a stmt = .ok (.Require expr) ∧
    sil.expr a expr = .ok (.Binary op left right)

def opcode (text : String) : List U8 :=
  text.toUTF8.data.toList.map fun b => U8.ofNat b.toNat (Nat.le_of_lt_succ (UInt8.toNat_lt b))

def UnaryCall (expr : E) (callee : String) (arg : E) : Prop :=
  ∃ bytes args, sil.expr a expr = .ok (.Call bytes args) ∧
    bytes.val = opcode callee ∧ args.val = [arg]

def ExcludesActive (stmt : S) (id : Slice U8) : Prop :=
  ∃ index active, BinaryRequire sil a stmt .Ne index active ∧
    sil.expr a index = .ok (.Ident id) ∧ sil.expr a active = .ok .ActiveInputIndex

def ChecksLength (stmt : S) (id : Slice U8) : Prop :=
  ∃ op width index, BinaryRequire sil a stmt .Eq op width ∧
    UnaryCall sil a op "OpTxInputSpkLen" index ∧
    sil.expr a index = .ok (.Ident id) ∧ sil.expr a width = .ok (.Int 37#i64)

def ChecksScript (stmt : S) (id : Slice U8) (expected : E) : Prop :=
  ∃ left right spk index, BinaryRequire sil a stmt .Eq left right ∧
    UnaryCall sil a left "byte[]" spk ∧ UnaryCall sil a right "byte[]" expected ∧
    sil.expr a spk = .ok (.Indexed .InputScriptPubKey index) ∧
    sil.expr a index = .ok (.Ident id)

def GuardsAt (target : Slice S) (offset : Nat) (id : Slice U8) (index expected : E) : Prop :=
  ∃ binding exclusion length script,
    target.val[offset]? = some binding ∧
    target.val[offset + 1]? = some exclusion ∧
    target.val[offset + 2]? = some length ∧
    target.val[offset + 3]? = some script ∧
    sil.stmt a binding = .ok (.Let id .Int (some index)) ∧
    ExcludesActive sil a exclusion id ∧ ChecksLength sil a length id ∧
    ChecksScript sil a script id expected

def ChecksIdentity (api : check.bind.Syntax A S E) (authored expected : E) (hash : Option (E × E)) : Prop :=
  (api.identity a authored = .ok (some .Dynamic) ∧
    ∃ callee args operand, api.constructor a expected = .ok (some (callee, args)) ∧
      callee.val = opcode "ScriptPubKeyP2SH" ∧ args.val[0]? = some operand ∧ args.val.length = 1 ∧
      hash = some (authored, operand)) ∨
  (∃ fixed, api.identity a authored = .ok (some (.Fixed fixed)) ∧
    api.astSilInst.expr a expected = .ok (.Ident (alloc.vec.Vec.deref fixed)) ∧ hash = none)

def Accepted (api : check.bind.Syntax A S E) (source : S) (target : Slice S)
    (offset : Usize) (checked : check.bind.Checked E) : Prop :=
    checked.next.val = offset.val + 4 ∧
      ∃ id ty init custom callee args authored expected,
        api.custom_type a source = .ok (some custom) ∧ custom.val = opcode "p2sh_input" ∧
        api.astSilInst.stmt a source = .ok (.Let id ty (some init)) ∧
        api.astSilInst.expr a init = .ok (.Call callee args) ∧ callee.val = opcode "bind_input" ∧
        args.val.length = 2 ∧ args.val[0]? = some authored ∧ args.val[1]? = some checked.index.1 ∧
        GuardsAt api.astSilInst a target offset.val id checked.index.2 expected ∧
        ChecksIdentity a api authored expected checked.hash

end ReaderBind
