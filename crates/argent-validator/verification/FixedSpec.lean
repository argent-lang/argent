import ReaderSpec

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

/-!
The fixed-script gate covers the actor, constant, entry, and consume ranges
reported by the readers. The declarations below describe coverage in terms
of those readers and the script and binding properties from ReaderSpec.

The proof follows the extracted loops. In particular, the slot table is
shared across owners. Its owner tags and its per-owner declaration
provenance are needed to justify that a consume uses a constant from its
own retained contract.
-/
namespace FixedProgram

open Validator.check.fixed (Actor Verified)

/-! ## Reader-facing coverage -/

variable {A Func Contract Entry Input Output Auth Route S E M Id Err EntryModel Compiled P : Type*}
variable (reader : ast.Program A Func Contract Entry Input Output Auth Route S E)
  (api : check.Model M Id Err Entry EntryModel)
  (contracts : check.Contracts Compiled Contract Id Err)
  (productsAPI : check.fixed.Products P)
  (a : A) (model : M) (compiled : Compiled) (products : P)

/-- The target names come from the source actor at this exact ordinal. -/
def ActorNames (i : Usize) (actor : Actor Id) : Prop :=
  ∃ label spelling stem,
    api.actor model i = .ok (some (actor.id, label)) ∧
    productsAPI.name_bytes products label = .ok spelling ∧
    check.fixed_stem api model spelling = .ok stem ∧
    ast.generated stem.deref ReaderSuccessor.fixedKeySuffix = .ok actor.constant ∧
    ast.generated stem.deref ReaderSuccessor.fixedLocalSuffix = .ok actor.local

/-- No in-app target has this generated constant name. -/
def NoName (targets : Slice (Actor Id)) (key : Slice U8) : Prop :=
  ∀ (j : Usize) actor, targets.val[j.val]? = some actor → actor.constant.deref ≠ key

/-- Retained names select the last matching actor ordinal. -/
def LastNamed (targets : Slice (Actor Id)) (key : Slice U8) (i : Usize) (actor : Actor Id) : Prop :=
  targets.val[i.val]? = some actor ∧ actor.constant.deref = key ∧
  ∀ (j : Usize) other, i < j → targets.val[j.val]? = some other → other.constant.deref ≠ key

/-- IDs select the first matching slot according to the trusted ID comparison. -/
def FirstId (eq : core.cmp.Eq Id) (targets : Slice (Actor Id)) (id : Id) (slot : Usize) : Prop :=
  (∃ actor, targets.val[slot.val]? = some actor ∧
    eq.partialEqInst.eq actor.id id = .ok true) ∧
  ∀ (j : Usize) other, j < slot → targets.val[j.val]? = some other →
    eq.partialEqInst.eq other.id id = .ok false

/-- This declaration supplies the exact script for the actor selected by
its generated name, and uses that actor's first ID slot. -/
def ConstantAt (targets : Slice (Actor Id)) (contract : Contract)
    (ordinal slot target : Usize) (ty : ast.Ty) : Prop :=
  ∃ key value actor label,
    reader.constant a contract ordinal = .ok (some (key, ty, value)) ∧
    LastNamed targets key target actor ∧
    FirstId api.corecmpOrdInst.eqInst targets actor.id slot ∧
    api.actor model target = .ok (some (actor.id, label)) ∧
    Fixed.ConstantScript reader productsAPI a products label ty value

/-- The constant ordinal yields a declaration and any in-app match is validated. -/
def ConstantRead (targets : Slice (Actor Id)) (contract : Contract) (ordinal : Usize) : Prop :=
  ∃ key ty value, reader.constant a contract ordinal = .ok (some (key, ty, value)) ∧
    (NoName targets key ∨
      ∃ slot target, ConstantAt reader api productsAPI a model products targets contract
        ordinal slot target ty)

/-- Every constant ordinal can be read. Each name that resolves in this app
supplies the selected artifact's exact script. A slot has at most one
such declaration within this contract. -/
def Constants (targets : Slice (Actor Id)) (contract : Contract) : Prop :=
  ∃ count, reader.constants_len a contract = .ok count ∧
    (∀ ordinal : Usize, ordinal < count →
      ConstantRead reader api productsAPI a model products targets contract ordinal) ∧
    ∀ (i j slot target₁ target₂ : Usize) ty₁ ty₂, i < count → j < count →
      ConstantAt reader api productsAPI a model products targets contract i slot target₁ ty₁ →
      ConstantAt reader api productsAPI a model products targets contract j slot target₂ ty₂ →
      i = j

/-- A fixed consume uses a live local initialized from the unique constant
declaration in this contract, selected through the resolved peer's ID slot. -/
def FixedUse (targets : Slice (Actor Id)) (contract : Contract) (entry : Slice U8) (peer : Id) : Prop :=
  ∃ (slot target : Usize) (actor : Actor Id), ∃ label ty value,
    FirstId api.corecmpOrdInst.eqInst targets peer slot ∧
    FirstId api.corecmpOrdInst.eqInst targets actor.id slot ∧
    LastNamed targets actor.constant.deref target actor ∧
    api.actor model target = .ok (some (actor.id, label)) ∧
    Fixed.DeclaredConstant reader a contract actor.constant.deref ty value ∧
    Fixed.ConstantScript reader productsAPI a products label ty value ∧
    Fixed.LiveBinding reader a contract entry actor.local.deref actor.constant.deref ty

/-- Each consume resolves a peer. A non-self peer with zero physical fields
requires the live binding and validated artifact described by FixedUse. -/
def Consume (targets : Slice (Actor Id)) (contract : Contract)
    (owner : Id) (entryName : Slice U8) (entryIndex ordinal : Usize) : Prop :=
  ∃ peer, api.consume_target model owner entryIndex ordinal = .ok (some peer) ∧
    (api.corecmpOrdInst.eqInst.partialEqInst.eq peer owner = .ok true ∨
     api.corecmpOrdInst.eqInst.partialEqInst.eq peer owner = .ok false ∧
       ∃ fields, api.physical_fields model peer = .ok (.Ok fields) ∧
         (fields = 0#usize → FixedUse reader api productsAPI a model products targets
           contract entryName peer))

/-- Each source entry and each input ordinal in its declared slice is covered. -/
def Entries (targets : Slice (Actor Id)) (contract : Contract) (owner : Id) : Prop :=
  ∃ entries, api.entries model owner = .ok (.Ok entries) ∧
    ∀ j : Usize, j < entries.len → ∃ entry entryName inputs,
      entries.val[j.val]? = some entry ∧ reader.SourceInst.entry_name a entry = .ok entryName ∧
      reader.SourceInst.inputs a entry = .ok inputs ∧
      ∀ ordinal : Usize, ordinal < inputs.len →
        Consume reader api productsAPI a model products targets contract owner entryName j ordinal

/-- Every source actor ordinal has its generated names, retained contract,
covered constants, and covered source entries. -/
def Covers : Prop :=
  ∃ (app : check.App) (targets : Slice (Actor Id)),
    api.app model = .ok app ∧ targets.len = app.actor_count ∧
    ∀ i : Usize, i < app.actor_count → ∃ actor contract,
      targets.val[i.val]? = some actor ∧ ActorNames api productsAPI model products i actor ∧
      contracts.contract compiled actor.id = .ok (.Ok contract) ∧
      Constants reader api productsAPI a model products targets contract ∧
      Entries reader api productsAPI a model products targets contract actor.id

end FixedProgram
