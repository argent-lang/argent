import Validator

/-! The dispatch wire boundary as observed through the one-node readers.
The transaction script prefix includes the push header. The server bus begins
at the method ID, so its offsets exclude that header. -/

open Aeneas Aeneas.Std Validator
open Validator.check.codec

namespace Wire

variable {A Field F C Entry Input Output Auth Route S E : Type*}

def sil (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) :=
  api.astProgramInst.SourceInst.SilInst

/-- Half-open byte slice with literal endpoints on the given buffer. -/
def ByteSlice (view : ast.Sil A S E) (a : A) (expr : E) (buffer : Slice U8)
    (first last : Usize) : Prop :=
  ∃ source lo hi l h, view.expr a expr = .ok (.Slice source lo hi) ∧
    view.expr a source = .ok (.Ident buffer) ∧
    view.expr a lo = .ok (.Int l) ∧ view.expr a hi = .ok (.Int h) ∧
    l.val = first.val ∧ h.val = last.val

def bytesCast : Slice U8 :=
  Array.to_slice (Array.make 6#usize [98#u8, 121#u8, 116#u8, 101#u8, 91#u8, 93#u8])

/-- An explicit byte equality assertion, with both operands converted to bytes. -/
def ByteEquality (view : ast.Sil A S E) (a : A) (stmt : S) (left right : E) : Prop :=
  ∃ test lhs rhs,
    view.stmt a stmt = .ok (.Require test) ∧
    view.expr a test = .ok (.Binary .Eq lhs rhs) ∧
    ast.unary view a lhs bytesCast =
      .ok (some left) ∧
    ast.unary view a rhs bytesCast =
      .ok (some right)

/-- Read exactly the frame prefixExpr of the selected transaction input. -/
def FrameRead (view : ast.Sil A S E) (a : A) (expr : E) (stop : Usize) : Prop :=
  ∃ op args input lo hi l h,
    view.expr a expr = .ok (.Call op args) ∧
    op.val = [79#u8, 112#u8, 84#u8, 120#u8, 73#u8, 110#u8, 112#u8, 117#u8,
      116#u8, 83#u8, 99#u8, 114#u8, 105#u8, 112#u8, 116#u8, 83#u8, 105#u8,
      103#u8, 83#u8, 117#u8, 98#u8, 115#u8, 116#u8, 114#u8] ∧
    args.val = [input, lo, hi] ∧ view.expr a input = .ok (.Ident INPUT) ∧
    view.expr a lo = .ok (.Int l) ∧ view.expr a hi = .ok (.Int h) ∧
    l.val = 0 ∧ h.val = stop.val

/-- A fixed byte array whose element nodes give the listed bytes in order. -/
def LiteralBytes (view : ast.Sil A S E) (a : A) (expr : E) (bytes : List U8) : Prop :=
  ∃ size values, view.expr a expr = .ok (.Array (.FixedBytes size) values) ∧
    size.val = bytes.length ∧
    List.Forall₂ (fun value byte => view.expr a value = .ok (.Byte byte)) values.val bytes

/-- The NUL-separated path identifies an identifier and zero or more field
projections. A field identifier cannot contain the separator. -/
inductive Accesses (view : ast.Sil A S E) (a : A) (root : Slice U8) : List U8 → E → Prop where
  | root : view.expr a expr = .ok (.Ident root) → Accesses view a root [] expr
  | field : Accesses view a root parents parent →
      view.expr a expr = .ok (.Field parent label) → 0#u8 ∉ label.val →
      Accesses view a root (parents ++ label.val ++ [0#u8]) expr

def intCast : Slice U8 :=
  Array.to_slice (Array.make 13#usize
    [95#u8, 95#u8, 97#u8, 115#u8, 95#u8, 99#u8, 97#u8, 115#u8, 116#u8, 95#u8, 105#u8, 110#u8, 116#u8])

def fixedCast (digit : U8) : Slice U8 :=
  Array.to_slice (Array.make 17#usize
    [95#u8, 95#u8, 97#u8, 115#u8, 95#u8, 99#u8, 97#u8, 115#u8, 116#u8,
      95#u8, 98#u8, 121#u8, 116#u8, 101#u8, 91#u8, digit, 93#u8])

mutual
  /-- The value selects the declared path and uses the primitive cast
  for its schema. Records concatenate their fields in declaration order. -/
  inductive Encoded (view : ast.Sil A S E) (a : A) (root : Slice U8) : List U8 → E → Schema → Prop where
    | int : ast.unary view a expr (fixedCast 56#u8) = .ok (some operand) →
        Accesses view a root path operand → Encoded view a root path expr .Int
    | bool : ast.unary view a expr (fixedCast 49#u8) = .ok (some castExpr) →
        ast.unary view a castExpr intCast = .ok (some operand) →
        Accesses view a root path operand → Encoded view a root path expr .Bool
    | byte : ast.unary view a expr bytesCast = .ok (some operand) →
        Accesses view a root path operand → Encoded view a root path expr .Byte
    | fixed : ast.unary view a expr bytesCast = .ok (some operand) →
        Accesses view a root path operand → Encoded view a root path expr (.FixedBytes n)
    | structure : EncodedFields view a root path fields.val fields.val.length expr →
        Encoded view a root path expr (.Struct label fields)

  inductive EncodedFields (view : ast.Sil A S E) (a : A) (root : Slice U8) :
      List U8 → List check.codec.Field → Nat → E → Prop where
    | first : fields[0]? = some field →
        Encoded view a root (path ++ field.name.val ++ [0#u8]) expr field.schema →
        EncodedFields view a root path fields 1 expr
    | next : fields[i]? = some field →
        EncodedFields view a root path fields i left →
        view.expr a expr = .ok (.Binary .Add left right) →
        Encoded view a root (path ++ field.name.val ++ [0#u8]) right field.schema →
        EncodedFields view a root path fields (i + 1) expr
end

/-- A guard checks the byte length of the selected value against the literal
width. The named path is the same path used by the encoder. -/
def WidthAssertion (view : ast.Sil A S E) (a : A) (stmt : S) (root : Slice U8)
    (path : List U8) (width : Usize) : Prop :=
  ∃ test lhs rhs castExpr operand n, view.stmt a stmt = .ok (.Require test) ∧
    view.expr a test = .ok (.Binary .Eq lhs rhs) ∧ view.expr a lhs = .ok (.Length castExpr) ∧
    ast.unary view a castExpr bytesCast = .ok (some operand) ∧
    Accesses view a root path operand ∧ view.expr a rhs = .ok (.Int n) ∧ n.val = width.val

mutual
  inductive GuardedWidth (view : ast.Sil A S E) (a : A) (body : Slice S) (root : Slice U8) :
      List U8 → Schema → Usize → Usize → Prop where
    | int : GuardedWidth view a body root path .Int pos pos
    | bool : GuardedWidth view a body root path .Bool pos pos
    | byte : body.val[first.val]? = some stmt →
        WidthAssertion view a stmt root path 1#usize → last.val = first.val + 1 →
        GuardedWidth view a body root path .Byte first last
    | fixed : body.val[first.val]? = some stmt →
        WidthAssertion view a stmt root path size → last.val = first.val + 1 →
        GuardedWidth view a body root path (.FixedBytes size) first last
    | structure : GuardedFields view a body root path fields.val first last →
        GuardedWidth view a body root path (.Struct label fields) first last

  inductive GuardedFields (view : ast.Sil A S E) (a : A) (body : Slice S) (root : Slice U8) :
      List U8 → List check.codec.Field → Usize → Usize → Prop where
    | nil : GuardedFields view a body root path [] pos pos
    | cons : GuardedWidth view a body root (path ++ field.name.val ++ [0#u8]) field.schema first mid →
        GuardedFields view a body root path fields mid last →
        GuardedFields view a body root path (field :: fields) first last
end

/-- A contiguous sequence of width guards, grouped by the declared argument. -/
inductive GuardedArguments (view : ast.Sil A S E) (a : A) (body : Slice S) :
    Nat → List Schema → Usize → Usize → Prop where
  | nil : GuardedArguments view a body i [] pos pos
  | cons (i : Usize) : check.codec.arg i = .ok root →
      GuardedWidth view a body root.deref [] schema first mid →
      GuardedArguments view a body (i.val + 1) schemas mid last →
      GuardedArguments view a body i.val (schema :: schemas) first last

/-- The compared prefix begins with the exact header and method ID, followed
by one encoded operand per argument in declaration order. -/
inductive PackedPrefix (view : ast.Sil A S E) (a : A) (method : Method) : Nat → E → Prop where
  | header : LiteralBytes view a expr (method.push_header.val ++ method.method_id.val) →
      PackedPrefix view a method 0 expr
  | arg (i : Usize) :
      PackedPrefix view a method i.val base →
      view.expr a expr = .ok (.Binary .Add base operand) →
      method.params.val[i.val]? = some schema →
      check.codec.arg i = .ok root →
      Encoded view a root.deref [] operand schema →
      PackedPrefix view a method (i.val + 1) expr

mutual
  /-- The byte width of a schema, independent of the reader and its limit. -/
  inductive SchemaWidth : Schema → Nat → Prop where
    | bool : SchemaWidth .Bool 1
    | int : SchemaWidth .Int 8
    | byte : SchemaWidth .Byte 1
    | fixed (n : Usize) : SchemaWidth (.FixedBytes n) n.val
    | structure (fields : alloc.vec.Vec check.codec.Field) (label : alloc.vec.Vec U8) :
        SchemaWidths (fields.val.map check.codec.Field.schema) n →
        SchemaWidth (.Struct label fields) n

  /-- A sequence of fields or parameters uses adjacent byte regions. -/
  inductive SchemaWidths : List Schema → Nat → Prop where
    | nil : SchemaWidths [] 0
    | cons : SchemaWidth schema first → SchemaWidths rest later →
        SchemaWidths (schema :: rest) (first + later)
end

/-- The payload is a method ID, the arguments and one nonempty result. -/
def PayloadBoundary (method : Method) (resultStart : Usize) : Prop :=
  METHOD_ID_WIDTH.val ≤ resultStart.val ∧ resultStart.val < method.statement_len.val ∧
  method.push_header.val.length ≤ 5 ∧
  method.push_header.val.length + method.statement_len.val ≤ U32.max ∧
  ∃ argBytes resultBytes,
    SchemaWidths method.params.val argBytes ∧ SchemaWidth method.result resultBytes ∧
    resultStart.val = METHOD_ID_WIDTH.val + argBytes ∧
    method.statement_len.val = resultStart.val + resultBytes

/-- Byte observations for the same dispatch frame in a successful reader
and server execution. The bus prelude supplies the frame prefix and width.
The codec supplies the prefix comparison and the result assertion. -/
def FrameObservations (method : Method) (resultAt : Usize)
    (script bus arguments answer : List U8) : Prop :=
  bus.length = method.statement_len.val ∧
  (∃ rest, script = method.push_header.val ++ bus ++ rest) ∧
  script.take (method.push_header.val.length + resultAt.val) =
    method.push_header.val ++ (method.method_id.val ++ arguments) ∧
  bus.slice resultAt.val method.statement_len.val = answer

/-- The reader and server use the same method ID, argument bytes and result
bytes. The reader's header-inclusive suffix selects the server's answer. -/
def FrameAgreement (method : Method) (resultAt : Usize)
    (script bus arguments answer : List U8) : Prop :=
  bus = method.method_id.val ++ arguments ++ answer ∧
  SchemaWidths method.params.val arguments.length ∧
  SchemaWidth method.result answer.length ∧
  script.slice (method.push_header.val.length + resultAt.val)
    (method.push_header.val.length + method.statement_len.val) = answer

variable (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)

/-- Read one byte at a literal offset in the designated buffer. -/
def IndexedByte (value : E) (buffer : Slice U8) (pos : Usize) : Prop :=
  ∃ bufferExpr index n, api.index a value = .ok (some (bufferExpr, index)) ∧
    (sil api).expr a bufferExpr = .ok (.Ident buffer) ∧
    (sil api).expr a index = .ok (.Int n) ∧ n.val = pos.val

mutual
  /-- A returned value is decoded by the appropriate primitive, or from
  adjacent slices and indices in declaration order for a record. -/
  inductive Decoded (buffer : Slice U8) : E → Schema → Usize → Usize → Prop where
    | byte : IndexedByte api a expr buffer first → last.val = first.val + 1 →
        Decoded buffer expr .Byte first last
    | bool :
        ast.unary (sil api) a expr (Array.to_slice (Array.make 4#usize [98#u8, 111#u8, 111#u8, 108#u8])) =
          .ok (some operand) →
        IndexedByte api a operand buffer first → last.val = first.val + 1 →
        Decoded buffer expr .Bool first last
    | int :
        ast.unary (sil api) a expr (Array.to_slice (Array.make 9#usize
          [79#u8, 112#u8, 66#u8, 105#u8, 110#u8, 50#u8, 78#u8, 117#u8, 109#u8])) =
          .ok (some operand) →
        ByteSlice (sil api) a operand buffer first last → last.val = first.val + 8 →
        Decoded buffer expr .Int first last
    | fixed :
        decimal_name (Array.to_slice (Array.make 5#usize [98#u8, 121#u8, 116#u8, 101#u8, 91#u8]))
          size (Array.to_slice (Array.make 1#usize [93#u8])) = .ok castName →
        ast.unary (sil api) a expr castName.deref = .ok (some operand) →
        ByteSlice (sil api) a operand buffer first last → last.val = first.val + size.val →
        Decoded buffer expr (.FixedBytes size) first last
    | structure (values : Slice Field) :
        api.structure a expr = .ok (some (label.deref, values)) →
        DecodedFields buffer fields.val values.val first last →
        Decoded buffer expr (.Struct label fields) first last

  inductive DecodedFields (buffer : Slice U8) :
      List check.codec.Field → List Field → Usize → Usize → Prop where
    | nil : DecodedFields buffer [] [] off off
    | cons :
        api.field_value a node = .ok (field.name.deref, expr) →
        Decoded buffer expr field.schema first middle →
        DecodedFields buffer fields values middle last →
        DecodedFields buffer (field :: fields) (node :: values) first last
end

/-- Each binder consumes the next argument span in the bus. After the last
binder, the cursor is exactly at the result, before any authored code. -/
inductive DecodedArguments (bus : Slice U8) :
    List (alloc.vec.Vec U8) → List Schema → List S → Usize → Usize → Prop where
  | nil : DecodedArguments bus [] [] rest off off
  | cons :
      api.«local» a stmt = .ok (some (binder.deref, kind, 0#usize, expr)) →
      binder.deref ≠ bus → binder.deref ≠ ANSWER →
      matches_type kind schema = .ok true →
      Decoded api a bus expr schema first middle →
      DecodedArguments bus binders params rest middle last →
      DecodedArguments bus (binder :: binders) (schema :: params) (stmt :: rest) first last

/-- The generated helper has the target selector, declared argument types
and one result. Each argument is read at its position after the selector. -/
def ReaderSignature (fn : F) (helper : Helper) : Prop :=
  ∃ (ty : check.codec.Type) (count : Usize),
    api.signature a fn = .ok (0#usize, false, 1#usize, some ty) ∧
    api.astProgramInst.entrypoint a fn = .ok false ∧
    matches_type ty helper.method.result = .ok true ∧
    api.astProgramInst.params_len a fn = .ok count ∧ count.val = helper.method.params.val.length + 1 ∧
    (match helper.target with
      | .Covenant => api.codec_param a fn 0#usize = .ok (some (PEER, .FixedBytes 32#usize))
      | .P2sh => api.codec_param a fn 0#usize = .ok (some (INPUT, .Int))) ∧
    ∀ (i : Usize) schema, helper.method.params.val[i.val]? = some schema →
      ∃ (slot : Usize) (root : alloc.vec.Vec U8) (paramTy : check.codec.Type),
        slot.val = i.val + 1 ∧ check.codec.arg i = .ok root ∧
        api.codec_param a fn slot = .ok (some (root.deref, paramTy)) ∧
        matches_type paramTy schema = .ok true

/-- The covenant selector reads ordinal zero for the declared peer and
rejects equality with the active input. -/
def CovenantSetup (init guard : S) : Prop :=
  ∃ lookup op args peer zero n test selected active,
    api.«local» a init = .ok (some (INPUT, .Int, 0#usize, lookup)) ∧
    (sil api).expr a lookup = .ok (.Call op args) ∧
    op.val = [79#u8, 112#u8, 67#u8, 111#u8, 118#u8, 73#u8, 110#u8, 112#u8,
      117#u8, 116#u8, 73#u8, 100#u8, 120#u8] ∧
    args.val = [peer, zero] ∧ (sil api).expr a peer = .ok (.Ident PEER) ∧
    (sil api).expr a zero = .ok (.Int n) ∧ n.val = 0 ∧
    (sil api).stmt a guard = .ok (.Require test) ∧
    (sil api).expr a test = .ok (.Binary .Ne selected active) ∧
    (sil api).expr a selected = .ok (.Ident INPUT) ∧
    (sil api).expr a active = .ok .ActiveInputIndex

/-- The covenant reader selects a different input through the covenant ID.
The P2SH reader takes the selected input index directly as a parameter. -/
def InputSetup (body : Slice S) (target : Target) (startAt : Usize) : Prop :=
  match target with
  | .Covenant => startAt.val = 2 ∧ ∃ init guard, body.val[0]? = some init ∧
      body.val[1]? = some guard ∧ CovenantSetup api a init guard
  | .P2sh => startAt.val = 0

/-- The helper reads the full frame, checks the method and arguments as one
prefix, then decodes and returns exactly the trailing result. -/
def ReaderBoundary (fn : F) (helper : Helper) : Prop :=
  ReaderSignature api a fn helper ∧
  ∃ (body : Slice S) (start guardsEnd resultOffset resultStart frameEnd : Usize)
    (frameStmt prefixStmt answerStmt retStmt : S) (read prefixExpr packed answer ret : E) (ty : check.codec.Type),
    api.astProgramInst.body a fn = .ok body ∧
    InputSetup api a body helper.target start ∧
    PayloadBoundary helper.method resultOffset ∧
    resultStart.val = helper.method.push_header.val.length + resultOffset.val ∧
    frameEnd.val = helper.method.push_header.val.length + helper.method.statement_len.val ∧
    body.val[start.val]? = some frameStmt ∧
    api.«local» a frameStmt = .ok (some (FRAME, .Bytes, 0#usize, read)) ∧
    FrameRead (sil api) a read frameEnd ∧
    (∃ next, next.val = start.val + 1 ∧
      GuardedArguments (sil api) a body 0 helper.method.params.val next guardsEnd) ∧
    body.val.length = guardsEnd.val + 3 ∧
    body.val[guardsEnd.val]? = some prefixStmt ∧
    ByteEquality (sil api) a prefixStmt prefixExpr packed ∧
    ByteSlice (sil api) a prefixExpr FRAME 0#usize resultStart ∧
    PackedPrefix (sil api) a helper.method helper.method.params.val.length packed ∧
    body.val[guardsEnd.val + 1]? = some answerStmt ∧
    api.«local» a answerStmt = .ok (some (ANSWER, ty, 0#usize, answer)) ∧
    matches_type ty helper.method.result = .ok true ∧
    Decoded api a FRAME answer helper.method.result resultStart frameEnd ∧
    body.val[guardsEnd.val + 2]? = some retStmt ∧
    (∃ values, api.return_values a retStmt = .ok (some values) ∧ values.val = [ret]) ∧
    (sil api).expr a ret = .ok (.Ident ANSWER)

/-- A position in the retained generated reader namespace. -/
def ReaderAt (funcs : Slice F) (i : Nat) (fn : F) (label : Slice U8) : Prop :=
  funcs.val[i]? = some fn ∧ api.astProgramInst.func_name a fn = .ok label ∧
    label.val.take READER_PREFIX.val.length = READER_PREFIX.val

/-- A bijection between retained reader positions and declared helper
positions. Positions keep repeated declarations and functions observable. -/
def ReaderCoverage (contract : C) (helpers : Slice Helper) : Prop :=
  ∃ funcs, api.astProgramInst.funcs a contract = .ok funcs ∧
  ∃ pairs : List (Nat × Nat),
    (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup ∧
    (∀ i fn label, ReaderAt api a funcs i fn label → i ∈ pairs.map Prod.fst) ∧
    (∀ j, j < helpers.val.length → j ∈ pairs.map Prod.snd) ∧
    ∀ i j, (i, j) ∈ pairs → ∃ fn label helper,
      ReaderAt api a funcs i fn label ∧ helpers.val[j]? = some helper ∧
      label.val = helper.name.val ∧ ReaderBoundary api a fn helper

/-- The server binds the argument region, exposes the authored statements
and answer expression, then checks that answer against the result suffix. -/
def ServeBoundary (block : S) (serve : Serve) (bus : Slice U8) (region : ServeBody S E) : Prop :=
  ∃ (body : Slice S) (resultStart answerAt guardEnd : Usize) (kind : check.codec.Type)
    (answerStmt assertion : S) (packed suffix : E),
    (sil api).stmt a block = .ok (.Block body) ∧
    serve.binders.val.length = serve.method.params.val.length ∧
    bus ≠ ANSWER ∧
    PayloadBoundary serve.method resultStart ∧
    DecodedArguments api a bus serve.binders.val serve.method.params.val body.val
      METHOD_ID_WIDTH resultStart ∧
    serve.binders.val.length ≤ answerAt.val ∧
    region.statements.val = (body.val.drop serve.binders.val.length).take
      (answerAt.val - serve.binders.val.length) ∧
    (∀ i stmt, serve.binders.val.length ≤ i → i < answerAt.val →
      body.val[i]? = some stmt → preserves_bus_and_answer (sil api) a stmt bus = .ok true) ∧
    body.val[answerAt.val]? = some answerStmt ∧
    (∃ ty init, (sil api).stmt a answerStmt = .ok (.Let ANSWER ty init)) ∧
    (∃ localName, api.«local» a answerStmt = .ok (some (localName, kind, 0#usize, region.answer))) ∧
    matches_type kind serve.method.result = .ok true ∧
    (∃ next, next.val = answerAt.val + 1 ∧
      GuardedWidth (sil api) a body ANSWER [] serve.method.result next guardEnd) ∧
    body.val.length = guardEnd.val + 1 ∧
    body.val[guardEnd.val]? = some assertion ∧
    ByteEquality (sil api) a assertion packed suffix ∧
    Encoded (sil api) a ANSWER [] packed serve.method.result ∧
    ByteSlice (sil api) a suffix bus resultStart serve.method.statement_len

/-- Coverage concerns the authored entry's unconditional statement list.
In the serve case it identifies the unique named retained entry and the unique
top-level block at the resolved source site. -/
def ServeCoverage {M SE SI SO SA SR SS SX Id Err EM : Type*}
    (src : ast.Source A SE SI SO SA SR SS SX)
    (modelApi : ServeSource M SA Id Err SE EM)
    (model : M) (source : SE) (resolved : EM) (authored : Slice SA) (contract : C) : Prop :=
  let authoredAt := fun i => ∃ stmt, authored.val[i]? = some stmt ∧
    src.authored a stmt = .ok .Serve
  (∀ i, ¬ authoredAt i) ∨
    ∃ (sourceAt : Usize) (sourceStmt : SA) (serve : Serve) (label : Slice U8)
      (funcs : Slice F) (entryAt : Usize) (entry : F) (body : Slice S) (blockAt : Usize)
      (block : S) (bus : Slice U8) (region : ServeBody S E),
      authored.val[sourceAt.val]? = some sourceStmt ∧
      (∀ i, authoredAt i ↔ i = sourceAt.val) ∧
      modelApi.serve_at model resolved sourceAt sourceStmt = .ok (some serve) ∧
      src.entry_name a source = .ok label ∧
      api.astProgramInst.funcs a contract = .ok funcs ∧
      funcs.val[entryAt.val]? = some entry ∧
      (∀ i, (∃ fn, funcs.val[i]? = some fn ∧ api.astProgramInst.entrypoint a fn = .ok true ∧
        api.astProgramInst.func_name a fn = .ok label) ↔ i = entryAt.val) ∧
      api.codec_param a entry 0#usize = .ok (some (bus, .Bytes)) ∧
      api.astProgramInst.body a entry = .ok body ∧
      body.val[blockAt.val]? = some block ∧
      (∀ i stmt, body.val[i]? = some stmt →
        if i = blockAt.val then api.block_site a stmt = .ok (some serve.site)
        else (∃ site, api.block_site a stmt = .ok site ∧ site ≠ some serve.site) ∧
          preserves_bus_and_answer (sil api) a stmt bus = .ok true) ∧
      ServeBoundary api a block serve bus region

end Wire
