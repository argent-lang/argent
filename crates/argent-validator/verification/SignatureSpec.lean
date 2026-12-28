import Validator

open Aeneas Aeneas.Std Validator.check.signature

/-!
The signature describes the ABI of one resolved Argent entry. The source
reader supplies names, source types, and the ordered roles of hidden witnesses.
The target readers supply the complete parameter lists and entry headers.
-/
namespace SignatureSpec

def oneDimension (base : Base) (shape : Shape) : Validator.check.signature.Type :=
  ⟨base, shape, .Scalar⟩

/-- The Sil storage type for an owned state with both required identities. -/
def stateName : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from [83#u8, 116#u8, 97#u8, 116#u8, 101#u8] (by scalar_tac)

/-- Handles and identifiers are 32-byte values. An array of those values
adds an outer dimension and preserves the inner width. -/
def authoredType (base : AuthoredBase) (shape : Shape) : Validator.check.signature.Type :=
  match base with
  | .Scalar scalar => oneDimension scalar shape
  | .ActorEnum => oneDimension .Int shape
  | .ActorHandle | .CovenantId | .P2sh => ⟨.Byte, .Fixed 32#usize, shape⟩
  | .State state owned storage physical =>
    oneDimension (.Named (if owned && storage && physical then stateName else state)) shape

def witnessType : WitnessKind → Validator.check.signature.Type
  | .Template true | .ActorType true | .ObservedInputLength | .SpawnIndex false =>
    oneDimension .Int .Scalar
  | .Template false | .ActorType false | .Selector | .ObservedOutputBytes =>
    oneDimension .Byte .Dynamic
  | .RouteFamily width | .StateExpansion width => oneDimension .Byte (.Fixed width)
  | .ObservedTemplateHash | .ObservedOutputField => oneDimension .Byte (.Fixed 32#usize)
  | .SpawnIndex true => oneDimension .Int .Dynamic

def busSlot (bus : alloc.vec.Vec U8) : Param := ⟨bus, oneDimension .Byte .Dynamic⟩

def authoredSlot (source : AuthoredParam) : Param :=
  ⟨source.name, authoredType source.base source.shape⟩

def witnessSlot (source : Witness) : Param := ⟨source.name, witnessType source.kind⟩

def witnessSlots (source : Signature) : List Param := source.witnesses.val.map witnessSlot

/-- The optional bus comes first, followed by authored slots in declaration
order and exactly one slot for each resolved witness role, in that order. -/
def slots (source : Signature) : List Param :=
  source.bus.toList.map busSlot ++ source.authored.val.map authoredSlot ++ witnessSlots source

structure ParametersVerified (source : Signature) (params : Slice Param) : Prop where
  exactSlots : params.val = slots source
  uniqueNames : (params.val.map Param.name).Nodup

structure RetainedVerified (source : Signature) (header : Header) (params : Slice Param) : Prop where
  entryName : header.name = source.name.slice
  entrypoint : header.entrypoint = true
  noAttributes : header.attributes = 0#usize
  noReturns : header.returns = 0#usize
  noTupleReturn : header.returns_tuple = false
  parameters : ParametersVerified source params

/-- The artifact carries an independent copy of the witness suffix. Its
reader supplies the structural dispatch comparison as a Boolean. -/
structure ArtifactVerified (source : Signature) (contract : Slice U8)
    (header : ArtifactHeader) (params witnesses : Slice Param) : Prop where
  contractName : header.contract = contract
  entryName : header.entry = source.name.slice
  dispatch : header.dispatch_matches = true
  parameters : ParametersVerified source params
  exactWitnesses : witnesses.val = witnessSlots source

end SignatureSpec
