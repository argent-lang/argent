'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const {
  BUILTINS,
  KEYWORD_DOCUMENTATION,
  PRIMITIVE_DOCUMENTATION,
  PRIMITIVE_TYPES,
  builtinCall,
  buildModuleExports,
  resolveSymbolPath,
  scanDocument,
  standardModuleRelativePath,
  tokenize,
} = require('./language-service');

test('explains script values and explicit input binding', () => {
  for (const type of ['p2sh', 'p2sh_input']) {
    assert.ok(PRIMITIVE_TYPES.includes(type));
    assert.ok(PRIMITIVE_DOCUMENTATION[type]);
  }
  const tokens = tokenize('p2sh_input v = bind_input(Verifier, i);');
  const call = builtinCall(tokens, tokens.findIndex((token) => token.value === 'bind_input'));
  assert.deepEqual(call.params, ['expected', 'index']);
  assert.match(call.signature, /p2sh_input$/);
});

test('includes temporal among Argent primitive types', () => {
  assert.ok(PRIMITIVE_TYPES.includes('temporal'));
});

test('documents exact self successor syntax without restoring self.state', () => {
  assert.match(KEYWORD_DOCUMENTATION.become, /output <- self/);
  assert.match(KEYWORD_DOCUMENTATION.self, /Bare `self`/);
  assert.match(KEYWORD_DOCUMENTATION.self, /`self\.state` is not a value/);
  assert.match(KEYWORD_DOCUMENTATION.self, /`state\(self\)`/);
});

test('offers explicit authored input-state reconstruction', () => {
  const state = BUILTINS.find((builtin) => builtin.name === 'state');
  assert.ok(state);
  assert.equal(state.signature, 'state(input_reference) -> AuthoredState');
  assert.deepEqual(state.params, ['input_reference']);
  assert.match(state.documentation, /consumed input handle/);
  assert.match(state.documentation, /observed input reference/);
});

test('offers authored state digests and classifies state only when called', () => {
  const digest = BUILTINS.find((builtin) => builtin.name === 'digest');
  assert.ok(digest);
  assert.equal(digest.signature, 'digest(authored_state) -> byte[32]');
  assert.deepEqual(digest.params, ['authored_state']);
  assert.match(digest.documentation, /`digest\(state\(peer\)\)`/);
  assert.match(digest.documentation, /route fields are excluded/);

  const tokens = tokenize('state AccountState {} state /* reconstruct */ (self); digest (state(peer));');
  const calls = tokens.map((token, index) => builtinCall(tokens, index)?.name).filter(Boolean);
  assert.deepEqual(calls, ['state', 'digest', 'state']);
});

test('highlights state and digest calls as Argent functions', () => {
  const grammar = JSON.parse(fs.readFileSync(path.join(__dirname, 'syntaxes/argent.tmLanguage.json'), 'utf8'));
  assert.equal(grammar.patterns[0].include, '#argent-builtins');

  const operationPattern = grammar.repository['argent-builtins'].patterns[0];
  assert.equal(operationPattern.name, 'support.function.argent');
  assert.match('state(self)', new RegExp(operationPattern.match));
  assert.match('digest (state(peer))', new RegExp(operationPattern.match));
  assert.doesNotMatch('state AccountState', new RegExp(operationPattern.match));
});

test('resolves compiler-standard modules for import navigation and symbol indexing', () => {
  const relativePath = standardModuleRelativePath('std::core');
  assert.equal(relativePath, '../../std/core.ag');
  assert.equal(standardModuleRelativePath('std::missing'), undefined);
  assert.equal(standardModuleRelativePath('toString'), undefined);

  const scan = scanDocument(fs.readFileSync(path.join(__dirname, relativePath), 'utf8'));
  const invocationUid = scan.declarations.find((declaration) => declaration.name === 'invocation_uid');
  assert.ok(invocationUid);
  assert.equal(invocationUid.kind, 'function');
  assert.equal(invocationUid.signature, 'fn invocation_uid(byte[] domain) -> byte[32]');
  assert.match(invocationUid.documentation, /current actor invocation/);
});

test('scans imports and top-level Argent declarations from incomplete bodies', () => {
  const source = `
import "./types.ag";
import "./player.ag" as player;

const byte[32] ZERO = 0x00;
state PlayerState {
  int score;
}
actor enum PlayerKind { Player; }
actor League owns PlayerState {
  entry join(pubkey owner) emits result: League {
    // The body is intentionally unfinished.
  }
}
fn player_ref(byte[32] owner, int id) -> byte[32] {
  return blake2b(owner
app Stones {
  actor League;
}
`;

  const scan = scanDocument(source);
  assert.deepEqual(
    scan.imports.map(({ kind, alias, path }) => ({ kind, alias, path })),
    [
      { kind: 'module', alias: undefined, path: './types.ag' },
      { kind: 'module', alias: 'player', path: './player.ag' },
    ],
  );
  assert.equal(source.slice(scan.imports[0].pathStart, scan.imports[0].pathEnd), './types.ag');
  assert.equal(source.slice(scan.imports[1].pathStart, scan.imports[1].pathEnd), './player.ag');
  assert.equal(source.slice(scan.imports[1].aliasStart, scan.imports[1].aliasEnd), 'player');
  assert.deepEqual(
    scan.declarations.map(({ kind, name }) => ({ kind, name })),
    [
      { kind: 'constant', name: 'ZERO' },
      { kind: 'state', name: 'PlayerState' },
      { kind: 'actorEnum', name: 'PlayerKind' },
      { kind: 'actor', name: 'League' },
      { kind: 'function', name: 'player_ref' },
    ],
  );
  assert.deepEqual(scan.declarations.at(-1).params, ['owner', 'id']);
  assert.deepEqual(
    scan.declarations.at(-1).parameters.map(({ name, type }) => ({ name, type })),
    [
      { name: 'owner', type: 'byte[32]' },
      { name: 'id', type: 'int' },
    ],
  );
  assert.equal(scan.declarations.at(-1).parameters[0].signature, 'byte[32] owner');
  assert.ok(scan.declarations.at(-1).bodyStart < source.lastIndexOf('owner'));
  assert.equal(scan.declarations.at(-1).bodyEnd, source.length);
});

test('scans qualified types, owned state, and app actors', () => {
  const scan = scanDocument(`
import "./assets.ag" as assets;
state Wrapper expands assets::Base { slot: assets::Stored; }
actor Owner owns assets::Stored {
  fn read(assets::Stored value) -> int { return 1; }
}
app Main { actor assets::AssetApp::Asset; actor Owner; }
`);
  assert.equal(scan.declarations[0].baseState, 'assets::Base');
  assert.equal(scan.declarations[0].fields[0].type, 'assets::Stored');
  assert.equal(scan.declarations[1].ownedState, 'assets::Stored');
  assert.equal(scan.declarations[1].members[0].parameters[0].type, 'assets::Stored');
  assert.deepEqual(scan.declarations[2].actors, ['assets::AssetApp::Asset', 'Owner']);
});

test('resolves module aliases, open reexports, and app members without guessing collisions', () => {
  const declaration = (kind, name, moduleKey, extra = {}) => ({ kind, name, moduleKey, ...extra });
  const leaf = { key: 'leaf', declarations: [declaration('state', 'Stored', 'leaf')], imports: [] };
  const middle = { key: 'middle', declarations: [], imports: [{ alias: 'shared', targetKey: 'leaf' }] };
  const child = {
    key: 'child',
    declarations: [declaration('actor', 'Asset', 'child'), declaration('app', 'AssetApp', 'child', { actors: ['Asset'] })],
    imports: [],
  };
  const root = {
    key: 'root',
    declarations: [declaration('state', 'Stored', 'root')],
    imports: [{ alias: 'assets', targetKey: 'middle' }, { alias: 'child', targetKey: 'child' }],
  };
  const exports = buildModuleExports([root, middle, leaf, child]);
  assert.equal(resolveSymbolPath(exports, 'root', ['Stored']), root.declarations[0]);
  assert.equal(resolveSymbolPath(exports, 'root', ['assets', 'shared', 'Stored']), leaf.declarations[0]);
  assert.equal(resolveSymbolPath(exports, 'root', ['child', 'AssetApp', 'Asset']), child.declarations[0]);
  assert.equal(resolveSymbolPath(exports, 'root', ['Asset']), undefined);

  const open = { key: 'open', declarations: [], imports: [{ targetKey: 'leaf' }] };
  assert.equal(resolveSymbolPath(buildModuleExports([open, leaf]), 'open', ['Stored']), leaf.declarations[0]);
  root.imports.push({ targetKey: 'leaf' });
  assert.equal(resolveSymbolPath(buildModuleExports([root, middle, leaf, child]), 'root', ['Stored']), undefined);
});

test('ignores declaration-shaped text in comments and strings', () => {
  const source = `
// state CommentState {}
/* actor CommentActor owns Fake {} */
const string MESSAGE = "fn string_fn() -> int";
fn real() -> int {
  return 1;
}
`;

  const scan = scanDocument(source);
  assert.deepEqual(
    scan.declarations.map(({ kind, name }) => ({ kind, name })),
    [
      { kind: 'constant', name: 'MESSAGE' },
      { kind: 'function', name: 'real' },
    ],
  );
  assert.equal(tokenize(source).some((token) => token.value === 'CommentState'), false);
  assert.equal(tokenize(source).some((token) => token.value === 'string_fn'), false);
});

test('offers the Silverscript hash builtins exposed to Argent bodies', () => {
  const names = new Set(BUILTINS.map((builtin) => builtin.name));
  const documented = ['blake2b', 'blake2bWithKey', 'blake3', 'blake3WithKey', 'templateHash'];
  for (const expected of documented) {
    assert.equal(names.has(expected), true, `missing ${expected}`);
    assert.match(
      BUILTINS.find((builtin) => builtin.name === expected).documentation,
      /^silverscript builtin: /,
      `missing ${expected} help text`,
    );
  }

  const templateHash = BUILTINS.find((builtin) => builtin.name === 'templateHash');
  assert.deepEqual(templateHash.params, ['templatePrefix', 'templateSuffix']);
  assert.match(templateHash.signature, /byte\[32\]/);
  assert.match(templateHash.documentation, /exact lengths/);
  assert.match(BUILTINS.find((builtin) => builtin.name === 'blake2bWithKey').documentation, /at most 64 bytes/);
  assert.match(BUILTINS.find((builtin) => builtin.name === 'blake3WithKey').documentation, /32-byte Blake3 key/);
  assert.equal(names.has('unique'), false, 'legacy unique helper must not be offered');
});

test('offers TN14 call snippets, typed hovers and function highlighting', () => {
  const grammar = JSON.parse(fs.readFileSync(path.join(__dirname, 'syntaxes/argent.tmLanguage.json'), 'utf8'));
  const functions = grammar.repository['argent-builtins'].patterns
    .filter((pattern) => pattern.name === 'support.function.argent')
    .map((pattern) => new RegExp(pattern.match));
  const verify = 'signature: byte[], digest: byte[32], publicKey: byte[], tag: int';
  const operands = 'a: byte[], b: byte[]';
  for (const [name, args, result] of [
    ['blake2s', 'data: byte[]', 'byte[32]'],
    ['OpSigHash', 'flag: byte', 'byte[32]'],
    ['OpSphincs', verify, 'bool'],
    ['OpWotsC', verify, 'bool'],
    ['OpMerkleFold', 'prefix: byte[], x: byte[], data: byte[], index: int, steps: int, tag: int', 'byte[]'],
    ['OpFieldDefine', 'p: byte[], levels: byte[]', ''],
    ['OpFieldAdd', operands, 'byte[]'],
    ['OpFieldSub', operands, 'byte[]'],
    ['OpFieldMul', operands, 'byte[]'],
  ]) {
    const builtin = builtinCall(tokenize(`${name}(`), 0);
    assert.ok(builtin, name);
    assert.deepEqual(builtin.params, args.split(', ').map((arg) => arg.split(':')[0]), name);
    assert.equal(builtin.signature, `${name}(${args})${result ? ' -> ' + result : ''}`);
    assert.ok(builtin.documentation, name);
    assert.ok(functions.some((pattern) => pattern.test(`${name}(`)), name);
  }
  const define = BUILTINS.find((builtin) => builtin.name === 'OpFieldDefine');
  assert.match(define.documentation, /top-level statement in an entry or delegate/);
});

test('offers the unrestricted output-value declaration', () => {
  const unrestricted = BUILTINS.find((builtin) => builtin.name === 'unrestricted');
  assert.ok(unrestricted);
  assert.equal(unrestricted.signature, 'unrestricted(output.value)');
  assert.deepEqual(unrestricted.params, ['output.value']);
});

test('offers the Silverscript query builtins except automated state-template helpers', () => {
  const names = new Set(BUILTINS.map((builtin) => builtin.name));
  const expected = [
    'OpSha256',
    'sha256',
    'OpTxSubnetId',
    'OpTxGas',
    'OpTxPayloadLen',
    'OpTxPayloadSubstr',
    'OpOutpointTxId',
    'OpOutpointIndex',
    'OpTxInputScriptSigLen',
    'OpTxInputScriptSigSubstr',
    'OpTxInputSeq',
    'OpTxInputIsCoinbase',
    'OpTxInputSpkLen',
    'OpTxInputSpkSubstr',
    'OpTxOutputSpkLen',
    'OpTxOutputSpkSubstr',
    'OpAuthOutputCount',
    'OpAuthOutputIdx',
    'OpInputCovenantId',
    'OpOutputCovenantId',
    'OpCovInputCount',
    'OpCovInputIdx',
    'OpCovOutputCount',
    'OpCovOutputIdx',
    'OpNum2Bin',
    'OpBin2Num',
    'OpChainblockSeqCommit',
    'checkSig',
    'checkSigEcdsa',
    'checkMsgSig',
    'checkMsgSigEcdsa',
    'blake2b',
    'templateHash',
  ];
  const excluded = [
    'readInputState',
    'readInputStateWithTemplate',
    'validateOutputState',
    'validateOutputStateWithTemplate',
    'verifyOutputState',
    'verifyOutputStates',
  ];

  for (const name of expected) {
    assert.equal(names.has(name), true, `missing ${name}`);
  }
  for (const name of excluded) {
    assert.equal(names.has(name), false, `Argent automates ${name}`);
  }
  assert.equal(BUILTINS.length, names.size, 'builtin names must be unique');
});

test('does not offer unsupported legacy signature builtins', () => {
  const names = new Set(BUILTINS.map((builtin) => builtin.name));
  for (const name of ['checkSigFromStack', 'checkSigFromStackECDSA', 'checkDataSig', 'checkMultiSig']) {
    assert.equal(names.has(name), false, `unsupported builtin ${name} must not be offered`);
  }
});

test('attaches adjacent line and block documentation to declarations', () => {
  const source = `
/// Persistent player data.
///
/// Used by **Player** actors.
state PlayerState {
  int score;
}

/**
 * Produces a stable player identifier.
 *
 * The result is always 32 bytes.
 */
fn playerId(pubkey owner) -> byte[32] {
  return blake2b(owner);
}

// Ordinary comments are not declaration documentation.
actor Player owns PlayerState {}
`;

  const scan = scanDocument(source);
  const state = scan.declarations.find((item) => item.name === 'PlayerState');
  const fn = scan.declarations.find((item) => item.name === 'playerId');
  const actor = scan.declarations.find((item) => item.name === 'Player');

  assert.equal(state.documentation, 'Persistent player data.\n\nUsed by **Player** actors.');
  assert.equal(fn.documentation, 'Produces a stable player identifier.\n\nThe result is always 32 bytes.');
  assert.equal(actor.documentation, undefined);
});

test('indexes owned-state fields and actor source ranges for self-member resolution', () => {
  const source = `
state PairCapsule {
  /// Covenant id of the quote asset.
  cov_id quote_id;
  actor_type<AssetCapsule> quote_type;
}

state PairState expands PairCapsule {
  reserve: ReserveState;
}

actor Pair owns PairState {
  entry swap() emits none {
    require(self.quote_id.co_spent());
  }
}
`;

  const scan = scanDocument(source);
  const capsule = scan.declarations.find((item) => item.name === 'PairCapsule');
  const state = scan.declarations.find((item) => item.name === 'PairState');
  const actor = scan.declarations.find((item) => item.name === 'Pair');
  const quoteId = capsule.fields.find((field) => field.name === 'quote_id');

  assert.equal(quoteId.type, 'cov_id');
  assert.equal(quoteId.documentation, 'Covenant id of the quote asset.');
  assert.equal(capsule.fields.find((field) => field.name === 'quote_type').type, 'actor_type<AssetCapsule>');
  assert.equal(state.baseState, 'PairCapsule');
  assert.equal(state.fields.find((field) => field.name === 'reserve').type, 'ReserveState');
  assert.equal(actor.ownedState, 'PairState');
  assert.ok(actor.bodyStart < source.indexOf('self.quote_id'));
  assert.ok(actor.bodyEnd > source.indexOf('self.quote_id'));
});

test('indexes actor functions, entries, and delegates with their lexical owners', () => {
  const source = `
state PairState {
  int reserve;
}

actor Pair owns PairState {
  /// Returns the adjusted reserve.
  fn adjusted(int delta) -> int {
    return reserve + delta;
  }

  /// Exchanges one side of the pair.
  entry swap(int amount, cov_id asset_id)
  observes asset by asset_id {
    inputs {
      payment: Pair,
    }
  }
  emits none {
    require(amount > 0);
  }

  delegate authorize(sig owner_sig) consumes {
    controller: Pair,
  } {
    require(checkSig(owner_sig, controller.owner));
  }
}
`;

  const scan = scanDocument(source);
  const actor = scan.declarations.find((item) => item.name === 'Pair');
  assert.deepEqual(
    actor.members.map(({ kind, name, params }) => ({ kind, name, params })),
    [
      { kind: 'function', name: 'adjusted', params: ['delta'] },
      { kind: 'entry', name: 'swap', params: ['amount', 'asset_id'] },
      { kind: 'delegate', name: 'authorize', params: ['owner_sig'] },
    ],
  );

  const adjusted = actor.members[0];
  assert.equal(adjusted.signature, 'fn adjusted(int delta) -> int');
  assert.equal(adjusted.documentation, 'Returns the adjusted reserve.');
  assert.deepEqual(
    adjusted.parameters.map(({ name, type }) => ({ name, type })),
    [{ name: 'delta', type: 'int' }],
  );
  assert.ok(adjusted.bodyStart < source.indexOf('return reserve'));
  assert.ok(adjusted.bodyEnd > source.indexOf('return reserve'));

  const swap = actor.members[1];
  assert.equal(swap.documentation, 'Exchanges one side of the pair.');
  assert.deepEqual(
    swap.parameters.map(({ name, type }) => ({ name, type })),
    [
      { name: 'amount', type: 'int' },
      { name: 'asset_id', type: 'cov_id' },
    ],
  );
  assert.ok(swap.bodyStart < source.indexOf('require(amount'));
  assert.ok(swap.bodyEnd > source.indexOf('require(amount'));
  assert.ok(swap.bodyStart > source.indexOf('inputs {'));

  const authorize = actor.members[2];
  assert.deepEqual(
    authorize.parameters.map(({ name, type }) => ({ name, type })),
    [{ name: 'owner_sig', type: 'sig' }],
  );
  assert.ok(authorize.bodyStart < source.indexOf('checkSig(owner_sig'));
  assert.ok(authorize.bodyEnd > source.indexOf('checkSig(owner_sig'));
});

test('keeps same-named actor functions attached to their respective actors', () => {
  const source = `
actor Left owns LeftState {
  fn current() -> int {
    return value;
  }
}

actor Right owns RightState {
  fn current() -> int {
    return value;
  }
}
`;

  const actors = scanDocument(source).declarations.filter((item) => item.kind === 'actor');
  assert.deepEqual(
    actors.map((actor) => ({ actor: actor.name, functions: actor.members.map((member) => member.name) })),
    [
      { actor: 'Left', functions: ['current'] },
      { actor: 'Right', functions: ['current'] },
    ],
  );
});

test('indexes variables introduced by all callable clause forms', () => {
  const source = `
actor Event owns EventState {
  entry publish()
  observes flow by asset_id {
    inputs {
      payment: actor_type<AssetState> as asset_impl,
    }
    outputs {
      reserve: asset_impl,
    }
  }
  spawns batch by batch_id {
    outputs {
      child: Child,
    }
  }
  consumes {
    peer: Peer,
  }
  emits {
    event: Event,
    ticket: Ticket,
  } {
    require(event.value > 0);
  }

  entry keep() emits result: Event {
    require(result.value > 0);
  }

  delegate audit() consumes {
    leader: Event,
  } {
    require(leader.value > 0);
  }

  delegate approve() consumes leader: Event {
    require(leader.value > 0);
  }

  entry pair() consumes peer: Peer emits {
    next: Event,
  } {
    require(next.value > 0);
  }
}
`;

  const actor = scanDocument(source).declarations.find((item) => item.name === 'Event');
  const publish = actor.members.find((item) => item.name === 'publish');
  const keep = actor.members.find((item) => item.name === 'keep');
  const audit = actor.members.find((item) => item.name === 'audit');
  const approve = actor.members.find((item) => item.name === 'approve');
  const pair = actor.members.find((item) => item.name === 'pair');

  assert.deepEqual(
    publish.clauseVariables.map(({ clause, name }) => ({ clause, name })),
    [
      { clause: 'observe', name: 'flow' },
      { clause: 'observed actor', name: 'asset_impl' },
      { clause: 'spawn', name: 'batch' },
      { clause: 'consume', name: 'peer' },
      { clause: 'emit', name: 'event' },
      { clause: 'emit', name: 'ticket' },
    ],
  );
  assert.deepEqual(keep.clauseVariables.map(({ clause, name }) => ({ clause, name })), [
    { clause: 'emit', name: 'result' },
  ]);
  assert.deepEqual(audit.clauseVariables.map(({ clause, name }) => ({ clause, name })), [
    { clause: 'consume', name: 'leader' },
  ]);
  assert.deepEqual(approve.clauseVariables.map(({ clause, name }) => ({ clause, name })), [
    { clause: 'consume', name: 'leader' },
  ]);
  assert.deepEqual(pair.clauseVariables.map(({ clause, name }) => ({ clause, name })), [
    { clause: 'consume', name: 'peer' },
    { clause: 'emit', name: 'next' },
  ]);
});

test('documents Argent-specific identity and actor-handle types', () => {
  assert.match(PRIMITIVE_DOCUMENTATION.cov_id, /^A 32-byte handle identifying a covenant instance/);
  assert.match(PRIMITIVE_DOCUMENTATION.cov_id, /target of an `observes` clause/);
  assert.match(PRIMITIVE_DOCUMENTATION.cov_id, /co_spent/);
  assert.match(PRIMITIVE_DOCUMENTATION.actor_type, /runtime-selected actor implementation/);
  assert.match(PRIMITIVE_DOCUMENTATION.actor_type, /not an actor instance/);
});
