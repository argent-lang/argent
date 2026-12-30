'use strict';

const KEYWORDS = Object.freeze([
  'actor',
  'app',
  'as',
  'become',
  'by',
  'consumes',
  'const',
  'delegate',
  'else',
  'emits',
  'entry',
  'enum',
  'expands',
  'false',
  'fn',
  'from',
  'if',
  'import',
  'inputs',
  'leader',
  'none',
  'observes',
  'outputs',
  'owns',
  'return',
  'self',
  'spawns',
  'state',
  'true',
  'virtual',
]);

const KEYWORD_DOCUMENTATION = Object.freeze({
  become:
    'Declares a terminal successor transition. Use `output <- self` to preserve the current script and complete physical state exactly.',
  self:
    'The active input reference. Bare `self` is not an ordinary value. Use `self.value`, `self.cov_id`, or `self.<field>` to read it, `state(self)` to reconstruct authored state, and `output <- self` for exact continuation. `self.state` is not a value.',
});

const PRIMITIVE_TYPES = Object.freeze([
  'actor_type',
  'bool',
  'byte',
  'bytes',
  'cov_id',
  'datasig',
  'int',
  'p2sh',
  'p2sh_input',
  'pubkey',
  'sig',
  'string',
  'temporal',
]);

const PRIMITIVE_DOCUMENTATION = Object.freeze({
  p2sh:
    'A 32-byte hash of a complete P2SH redeem script. Use an explicit cast through byte[32] to convert it.',
  p2sh_input:
    'An entry-local input handle authenticated by bind_input. Pass it as the first argument of an interface call to read that input’s statement.',
  cov_id:
    'A 32-byte handle identifying a covenant instance; use it as the target of an `observes` clause or call `.co_spent()` to require that covenant as a valid input in the current transaction.',
  actor_type:
    'A first-class handle to a runtime-selected actor implementation compatible with `State`; it identifies the implementation/template, not an actor instance.',
});

const STANDARD_MODULE_PATHS = Object.freeze({
  'std::core': '../../std/core.ag',
});

function standardModuleRelativePath(moduleName) {
  return Object.prototype.hasOwnProperty.call(STANDARD_MODULE_PATHS, moduleName)
    ? STANDARD_MODULE_PATHS[moduleName]
    : undefined;
}

const BUILTINS = Object.freeze([
  {
    name: 'bind_input',
    signature: 'bind_input(expected: p2sh | fixed actor, index: int) -> p2sh_input',
    params: ['expected', 'index'],
    documentation:
      'Authenticate a different input by its complete locking script at an absolute transaction input index. Use a trusted p2sh value or a fixed actor name.',
  },
  {
    name: 'state',
    signature: 'state(input_reference) -> AuthoredState',
    params: ['input_reference'],
    documentation:
      'Argent entry builtin: Reconstruct complete authored state from `self`, a consumed input handle, or an observed input reference.',
  },
  {
    name: 'digest',
    signature: 'digest(authored_state) -> byte[32]',
    params: ['authored_state'],
    documentation:
      'Argent entry builtin: Compute the Blake3 digest of an authored state storage payload. Reconstruct input references explicitly, for example `digest(state(peer))`; compiler-owned route fields are excluded.',
  },
  {
    name: 'blake2b',
    signature: 'blake2b(data: byte[]) -> byte[32]',
    params: ['data'],
    documentation: 'silverscript builtin: Hash `data` with Blake2b and return 32 bytes.',
  },
  {
    name: 'blake2bWithKey',
    signature: 'blake2bWithKey(data: byte[], key: byte[]) -> byte[32]',
    params: ['data', 'key'],
    documentation:
      'silverscript builtin: Hash `data` with the supplied Blake2b key and return 32 bytes. The key may contain at most 64 bytes.',
  },
  {
    name: 'blake2s',
    signature: 'blake2s(data: byte[]) -> byte[32]',
    params: ['data'],
    documentation: 'Hash `data` with BLAKE2s and return 32 bytes.',
  },
  {
    name: 'blake3',
    signature: 'blake3(data: byte[]) -> byte[32]',
    params: ['data'],
    documentation: 'silverscript builtin: Hash `data` with Blake3 and return 32 bytes.',
  },
  {
    name: 'blake3WithKey',
    signature: 'blake3WithKey(data: byte[], key: byte[32]) -> byte[32]',
    params: ['data', 'key'],
    documentation: 'silverscript builtin: Hash `data` with the supplied 32-byte Blake3 key and return 32 bytes.',
  },
  { name: 'sha256', signature: 'sha256(data: byte[]) -> byte[32]', params: ['data'] },
  {
    name: 'checkSig',
    signature: 'checkSig(signature: sig, public_key: pubkey) -> bool',
    params: ['signature', 'public_key'],
  },
  {
    name: 'checkSigEcdsa',
    signature: 'checkSigEcdsa(signature: sig, public_key: byte[33]) -> bool',
    params: ['signature', 'public_key'],
  },
  {
    name: 'checkMsgSig',
    signature: 'checkMsgSig(signature: datasig, digest: byte[32], public_key: pubkey) -> bool',
    params: ['signature', 'digest', 'public_key'],
  },
  {
    name: 'checkMsgSigEcdsa',
    signature: 'checkMsgSigEcdsa(signature: datasig, digest: byte[32], public_key: byte[33]) -> bool',
    params: ['signature', 'digest', 'public_key'],
  },
  { name: 'co_spent', signature: 'value.co_spent() -> bool', params: [] },
  { name: 'require', signature: 'require(condition: bool)', params: ['condition'] },
  { name: 'unrestricted', signature: 'unrestricted(output.value)', params: ['output.value'] },
  {
    name: 'templateHash',
    signature: 'templateHash(templatePrefix: byte[], templateSuffix: byte[]) -> byte[32]',
    params: ['templatePrefix', 'templateSuffix'],
    documentation:
      "silverscript builtin: Hash a redeem script's non-state prefix and suffix while committing to their exact lengths.",
  },
  { name: 'OpSha256', signature: 'OpSha256(data)', params: ['data'] },
  { name: 'OpTxSubnetId', signature: 'OpTxSubnetId()', params: [] },
  { name: 'OpTxGas', signature: 'OpTxGas()', params: [] },
  { name: 'OpTxPayloadLen', signature: 'OpTxPayloadLen()', params: [] },
  { name: 'OpTxPayloadSubstr', signature: 'OpTxPayloadSubstr(start, length)', params: ['start', 'length'] },
  { name: 'OpOutpointTxId', signature: 'OpOutpointTxId(inputIndex)', params: ['inputIndex'] },
  { name: 'OpOutpointIndex', signature: 'OpOutpointIndex(inputIndex)', params: ['inputIndex'] },
  {
    name: 'OpTxInputScriptSigLen',
    signature: 'OpTxInputScriptSigLen(inputIndex)',
    params: ['inputIndex'],
  },
  {
    name: 'OpTxInputScriptSigSubstr',
    signature: 'OpTxInputScriptSigSubstr(inputIndex, start, length)',
    params: ['inputIndex', 'start', 'length'],
  },
  { name: 'OpTxInputSeq', signature: 'OpTxInputSeq(inputIndex)', params: ['inputIndex'] },
  { name: 'OpTxInputIsCoinbase', signature: 'OpTxInputIsCoinbase(inputIndex)', params: ['inputIndex'] },
  { name: 'OpTxInputSpkLen', signature: 'OpTxInputSpkLen(inputIndex)', params: ['inputIndex'] },
  {
    name: 'OpTxInputSpkSubstr',
    signature: 'OpTxInputSpkSubstr(inputIndex, start, length)',
    params: ['inputIndex', 'start', 'length'],
  },
  { name: 'OpTxOutputSpkLen', signature: 'OpTxOutputSpkLen(outputIndex)', params: ['outputIndex'] },
  {
    name: 'OpTxOutputSpkSubstr',
    signature: 'OpTxOutputSpkSubstr(outputIndex, start, length)',
    params: ['outputIndex', 'start', 'length'],
  },
  { name: 'OpAuthOutputCount', signature: 'OpAuthOutputCount(inputIndex)', params: ['inputIndex'] },
  {
    name: 'OpAuthOutputIdx',
    signature: 'OpAuthOutputIdx(inputIndex, outputOrdinal)',
    params: ['inputIndex', 'outputOrdinal'],
  },
  { name: 'OpInputCovenantId', signature: 'OpInputCovenantId(inputIndex)', params: ['inputIndex'] },
  { name: 'OpOutputCovenantId', signature: 'OpOutputCovenantId(outputIndex)', params: ['outputIndex'] },
  { name: 'OpCovInputCount', signature: 'OpCovInputCount(covenantId)', params: ['covenantId'] },
  {
    name: 'OpCovInputIdx',
    signature: 'OpCovInputIdx(covenantId, inputOrdinal)',
    params: ['covenantId', 'inputOrdinal'],
  },
  { name: 'OpCovOutputCount', signature: 'OpCovOutputCount(covenantId)', params: ['covenantId'] },
  {
    name: 'OpCovOutputIdx',
    signature: 'OpCovOutputIdx(covenantId, outputOrdinal)',
    params: ['covenantId', 'outputOrdinal'],
  },
  { name: 'OpNum2Bin', signature: 'OpNum2Bin(value, size)', params: ['value', 'size'] },
  { name: 'OpBin2Num', signature: 'OpBin2Num(data)', params: ['data'] },
  {
    name: 'OpChainblockSeqCommit',
    signature: 'OpChainblockSeqCommit(blockHash)',
    params: ['blockHash'],
  },
  {
    name: 'OpSigHash',
    signature: 'OpSigHash(flag: byte) -> byte[32]',
    params: ['flag'],
    documentation: 'Compute the signature digest for the current input. Pass a single flag byte, e.g. `0x01` for `SIGHASH_ALL`.',
  },
  {
    name: 'OpSphincs',
    signature: 'OpSphincs(signature: byte[], digest: byte[32], publicKey: byte[], tag: int) -> bool',
    params: ['signature', 'digest', 'publicKey', 'tag'],
    documentation: 'Verify a SPHINCS+ signature over `digest`. Tags 0 through 11 select the parameter set.',
  },
  {
    name: 'OpWotsC',
    signature: 'OpWotsC(signature: byte[], digest: byte[32], publicKey: byte[], tag: int) -> bool',
    params: ['signature', 'digest', 'publicKey', 'tag'],
    documentation: 'Verify a WOTS+C signature over `digest`. TN14 supports tag 0 with a 1,728-byte signature and a 32-byte public key.',
  },
  {
    name: 'OpMerkleFold',
    signature: 'OpMerkleFold(prefix: byte[], x: byte[], data: byte[], index: int, steps: int, tag: int) -> byte[]',
    params: ['prefix', 'x', 'data', 'index', 'steps', 'tag'],
    documentation:
      'Fold `x` with concatenated siblings in `data`, or pass empty `data` for a hash chain. ' +
      'Tags 0–3 select BLAKE2b, BLAKE2s, BLAKE3 and SHA-256 respectively. ' +
      'For a nonempty `prefix`, reserve the last 8 bytes for Merkle path addresses or 4 bytes for chain indices.',
  },
  {
    name: 'OpFieldDefine',
    signature: 'OpFieldDefine(p: byte[], levels: byte[])',
    params: ['p', 'levels'],
    documentation:
      'Set the active field before arithmetic. Use `byte[]{}` for `levels` to compute modulo `p`. ' +
      'Call only as a top-level statement in an entry or delegate. Helpers use the active field.',
  },
  {
    name: 'OpFieldAdd',
    signature: 'OpFieldAdd(a: byte[], b: byte[]) -> byte[]',
    params: ['a', 'b'],
    documentation: 'Add `a` and `b` in the field set by `OpFieldDefine`.',
  },
  {
    name: 'OpFieldSub',
    signature: 'OpFieldSub(a: byte[], b: byte[]) -> byte[]',
    params: ['a', 'b'],
    documentation: 'Subtract `b` from `a` in the field set by `OpFieldDefine`.',
  },
  {
    name: 'OpFieldMul',
    signature: 'OpFieldMul(a: byte[], b: byte[]) -> byte[]',
    params: ['a', 'b'],
    documentation: 'Multiply `a` and `b` in the field set by `OpFieldDefine`.',
  },
]);

function isIdentStart(char) {
  return /[A-Za-z_]/.test(char);
}

function isIdentContinue(char) {
  return /[A-Za-z0-9_]/.test(char);
}

/**
 * A deliberately tolerant tokenizer for editor use. It skips comments, keeps
 * string literals as one token, and accepts unfinished input.
 */
function tokenize(source) {
  const tokens = [];
  let pos = 0;

  while (pos < source.length) {
    const char = source[pos];

    if (/\s/.test(char)) {
      pos += 1;
      continue;
    }

    if (char === '/' && source[pos + 1] === '/') {
      pos += 2;
      while (pos < source.length && source[pos] !== '\n') {
        pos += 1;
      }
      continue;
    }

    if (char === '/' && source[pos + 1] === '*') {
      pos += 2;
      while (pos < source.length && !(source[pos] === '*' && source[pos + 1] === '/')) {
        pos += 1;
      }
      pos = Math.min(pos + 2, source.length);
      continue;
    }

    if (char === '"' || char === "'") {
      const quote = char;
      const start = pos;
      pos += 1;
      let value = '';
      while (pos < source.length && source[pos] !== quote) {
        if (source[pos] === '\\' && pos + 1 < source.length) {
          value += source[pos + 1];
          pos += 2;
        } else {
          value += source[pos];
          pos += 1;
        }
      }
      if (pos < source.length) {
        pos += 1;
      }
      tokens.push({ kind: 'string', value, start, end: pos });
      continue;
    }

    if (isIdentStart(char)) {
      const start = pos;
      pos += 1;
      while (pos < source.length && isIdentContinue(source[pos])) {
        pos += 1;
      }
      tokens.push({ kind: 'ident', value: source.slice(start, pos), start, end: pos });
      continue;
    }

    if (/[0-9]/.test(char)) {
      const start = pos;
      pos += 1;
      while (pos < source.length && /[A-Za-z0-9_]/.test(source[pos])) {
        pos += 1;
      }
      tokens.push({ kind: 'number', value: source.slice(start, pos), start, end: pos });
      continue;
    }

    const pair = source.slice(pos, pos + 2);
    if (pair === '->' || pair === '<-' || pair === '==' || pair === '!=' || pair === '<=' || pair === '>=') {
      tokens.push({ kind: 'symbol', value: pair, start: pos, end: pos + 2 });
      pos += 2;
      continue;
    }

    tokens.push({ kind: 'symbol', value: char, start: pos, end: pos + 1 });
    pos += 1;
  }

  return tokens;
}

function ident(token, value) {
  return token && token.kind === 'ident' && (value === undefined || token.value === value);
}

function symbol(token, value) {
  return token && token.kind === 'symbol' && token.value === value;
}

function builtinCall(tokens, index) {
  const token = tokens[index];
  if (!ident(token) || !symbol(tokens[index + 1], '(')) {
    return undefined;
  }
  return BUILTINS.find((builtin) => builtin.name === token.value);
}

function normalizedSlice(source, start, end) {
  return source.slice(start, end).replace(/\s+/g, ' ').trim();
}

function cleanBlockDocumentation(value) {
  return value
    .split(/\r\n|\r|\n/)
    .map((line) => line.replace(/^\s*\* ?/, '').replace(/[ \t]+$/, ''))
    .join('\n')
    .replace(/^\s*\n/, '')
    .replace(/\n\s*$/, '')
    .trim();
}

function leadingDocumentation(source, declarationStart) {
  const prefix = source.slice(0, declarationStart);
  const lineStart = Math.max(prefix.lastIndexOf('\n'), prefix.lastIndexOf('\r')) + 1;
  if (prefix.slice(lineStart).trim() !== '') {
    return undefined;
  }

  const lines = prefix.slice(0, lineStart).replace(/\r\n$|\r$|\n$/, '').split(/\r\n|\r|\n/);
  const lineDocumentation = [];
  while (lines.length > 0) {
    const match = lines.at(-1).match(/^\s*\/\/\/(?: ?)(.*)$/);
    if (!match) {
      break;
    }
    lineDocumentation.unshift(match[1].replace(/[ \t]+$/, ''));
    lines.pop();
  }
  if (lineDocumentation.length > 0) {
    return lineDocumentation.join('\n').trim();
  }

  const preceding = prefix.slice(0, lineStart).replace(/\r\n$|\r$|\n$/, '');
  const close = preceding.lastIndexOf('*/');
  if (close < 0 || preceding.slice(close + 2).trim() !== '') {
    return undefined;
  }
  const open = preceding.lastIndexOf('/**', close);
  if (open < 0) {
    return undefined;
  }
  return cleanBlockDocumentation(preceding.slice(open + 3, close)) || undefined;
}

function findHeaderEnd(tokens, start, terminators) {
  for (let index = start; index < tokens.length; index += 1) {
    if (tokens[index].kind === 'symbol' && terminators.has(tokens[index].value)) {
      return tokens[index].start;
    }
  }
  return tokens.length > 0 ? tokens[tokens.length - 1].end : 0;
}

function findSymbolIndex(tokens, start, value) {
  for (let index = start; index < tokens.length; index += 1) {
    if (symbol(tokens[index], value)) {
      return index;
    }
  }
  return -1;
}

function matchingSymbolIndex(tokens, openIndex, open, close) {
  if (openIndex < 0 || !symbol(tokens[openIndex], open)) {
    return -1;
  }
  let depth = 0;
  for (let index = openIndex; index < tokens.length; index += 1) {
    if (symbol(tokens[index], open)) {
      depth += 1;
    } else if (symbol(tokens[index], close)) {
      depth -= 1;
      if (depth === 0) {
        return index;
      }
    }
  }
  return -1;
}

function matchingBraceIndex(tokens, openIndex) {
  return matchingSymbolIndex(tokens, openIndex, '{', '}');
}

function typeEnd(tokens, start) {
  if (!ident(tokens[start])) {
    return start;
  }

  let index = start + 1;
  while (symbol(tokens[index], ':') && symbol(tokens[index + 1], ':') && ident(tokens[index + 2])) {
    index += 3;
  }
  for (const [open, close] of [
    ['<', '>'],
    ['[', ']'],
  ]) {
    if (!symbol(tokens[index], open)) {
      continue;
    }
    let depth = 0;
    while (index < tokens.length) {
      if (symbol(tokens[index], open)) {
        depth += 1;
      } else if (symbol(tokens[index], close)) {
        depth -= 1;
        if (depth === 0) {
          index += 1;
          break;
        }
      }
      index += 1;
    }
  }
  return index;
}

function qualifiedName(tokens, start) {
  if (!ident(tokens[start])) {
    return undefined;
  }
  let end = start + 1;
  while (symbol(tokens[end], ':') && symbol(tokens[end + 1], ':') && ident(tokens[end + 2])) {
    end += 3;
  }
  return { name: tokens.slice(start, end).filter((token) => token.kind === 'ident').map((token) => token.value).join('::'), end };
}

function functionParameters(source, tokens, nameIndex) {
  const openIndex = nameIndex + 1;
  if (!symbol(tokens[openIndex], '(')) {
    return [];
  }
  const closeIndex = matchingSymbolIndex(tokens, openIndex, '(', ')');
  const end = closeIndex >= 0 ? closeIndex : tokens.length;

  const params = [];
  let depth = 0;
  for (let index = openIndex; index < end; index += 1) {
    if (symbol(tokens[index], '(')) {
      depth += 1;
      continue;
    }
    if (symbol(tokens[index], ')')) {
      depth -= 1;
      if (depth === 0) {
        break;
      }
      continue;
    }
    if (depth === 1 && ident(tokens[index])) {
      const nameIndex = typeEnd(tokens, index);
      if (ident(tokens[nameIndex])) {
        const type = normalizedSlice(source, tokens[index].start, tokens[Math.max(index, nameIndex - 1)].end);
        params.push({
          kind: 'parameter',
          name: tokens[nameIndex].value,
          type,
          signature: `${type} ${tokens[nameIndex].value}`,
          start: tokens[nameIndex].start,
          end: tokens[nameIndex].end,
        });
      }
    }
  }
  return params;
}

function callableBody(source, tokens, start, segmentEnd) {
  let index = start;
  let lastOpen = -1;
  let lastClose = -1;
  while (index < segmentEnd) {
    if (symbol(tokens[index], '{')) {
      const close = matchingBraceIndex(tokens, index);
      lastOpen = index;
      lastClose = close >= 0 && close < segmentEnd ? close : -1;
      index = close >= 0 ? close + 1 : segmentEnd;
    } else {
      index += 1;
    }
  }
  return {
    openIndex: lastOpen,
    bodyStart: lastOpen >= 0 ? tokens[lastOpen].end : tokens[start].end,
    bodyEnd: lastClose >= 0 ? tokens[lastClose].start : source.length,
  };
}

function callableClauseVariables(tokens, start, end) {
  const variables = [];
  const seen = new Set();
  const add = (clause, nameToken) => {
    if (!ident(nameToken) || seen.has(nameToken.value)) {
      return;
    }
    seen.add(nameToken.value);
    variables.push({
      kind: 'clauseVariable',
      clause,
      name: nameToken.value,
      signature: `${clause} ${nameToken.value}`,
      start: nameToken.start,
      end: nameToken.end,
    });
  };
  const addNamedBlock = (clause, openIndex, closeIndex) => {
    const blockEnd = closeIndex >= 0 && closeIndex < end ? closeIndex : end;
    let depth = 1;
    for (let index = openIndex + 1; index < blockEnd; index += 1) {
      if (depth === 1 && ident(tokens[index]) && symbol(tokens[index + 1], ':')) {
        add(clause, tokens[index]);
      }
      if (symbol(tokens[index], '{')) {
        depth += 1;
      } else if (symbol(tokens[index], '}')) {
        depth -= 1;
      }
    }
  };

  let index = start;
  while (index < end) {
    if (ident(tokens[index], 'consumes')) {
      if (symbol(tokens[index + 1], '{')) {
        const openIndex = index + 1;
        const closeIndex = matchingBraceIndex(tokens, openIndex);
        addNamedBlock('consume', openIndex, closeIndex);
        index = closeIndex >= 0 ? closeIndex + 1 : end;
        continue;
      } else if (ident(tokens[index + 1]) && symbol(tokens[index + 2], ':')) {
        add('consume', tokens[index + 1]);
      }
    } else if (ident(tokens[index], 'emits')) {
      if (symbol(tokens[index + 1], '{')) {
        const openIndex = index + 1;
        const closeIndex = matchingBraceIndex(tokens, openIndex);
        addNamedBlock('emit', openIndex, closeIndex);
        index = closeIndex >= 0 ? closeIndex + 1 : end;
        continue;
      } else if (ident(tokens[index + 1]) && symbol(tokens[index + 2], ':')) {
        add('emit', tokens[index + 1]);
      }
    } else if (ident(tokens[index], 'observes') && ident(tokens[index + 1])) {
      add('observe', tokens[index + 1]);
      const openIndex = findSymbolIndex(tokens, index + 2, '{');
      if (openIndex >= 0 && openIndex < end) {
        const closeIndex = matchingBraceIndex(tokens, openIndex);
        const blockEnd = closeIndex >= 0 && closeIndex < end ? closeIndex : end;
        for (let bindingIndex = openIndex + 1; bindingIndex < blockEnd; bindingIndex += 1) {
          if (ident(tokens[bindingIndex], 'as')) {
            add('observed actor', tokens[bindingIndex + 1]);
          }
        }
        index = closeIndex >= 0 ? closeIndex + 1 : end;
        continue;
      }
    } else if (ident(tokens[index], 'spawns') && ident(tokens[index + 1])) {
      add('spawn', tokens[index + 1]);
      const openIndex = findSymbolIndex(tokens, index + 2, '{');
      if (openIndex >= 0 && openIndex < end) {
        const closeIndex = matchingBraceIndex(tokens, openIndex);
        index = closeIndex >= 0 ? closeIndex + 1 : end;
        continue;
      }
    }
    index += 1;
  }
  return variables;
}

function actorMembers(source, tokens, openIndex, closeIndex) {
  if (openIndex < 0) {
    return [];
  }

  const end = closeIndex >= 0 ? closeIndex : tokens.length;
  const starts = [];
  let depth = 1;
  for (let index = openIndex + 1; index < end; index += 1) {
    if (
      depth === 1 &&
      (ident(tokens[index], 'fn') || ident(tokens[index], 'entry') || ident(tokens[index], 'delegate')) &&
      ident(tokens[index + 1])
    ) {
      starts.push(index);
    }
    if (symbol(tokens[index], '{')) {
      depth += 1;
    } else if (symbol(tokens[index], '}')) {
      depth -= 1;
    }
  }

  return starts.map((start, memberIndex) => {
    const keyword = tokens[start].value;
    const kind = keyword === 'fn' ? 'function' : keyword;
    const nameToken = tokens[start + 1];
    const segmentEnd = starts[memberIndex + 1] ?? end;
    const parameters = functionParameters(source, tokens, start + 1);
    const paramsOpen = start + 2;
    const paramsClose = matchingSymbolIndex(tokens, paramsOpen, '(', ')');
    const { openIndex: bodyOpenIndex, ...bodyRange } = callableBody(
      source,
      tokens,
      paramsClose >= 0 ? paramsClose + 1 : start + 2,
      segmentEnd,
    );
    let signatureEnd = paramsClose >= 0 ? tokens[paramsClose].end : nameToken.end;
    if (keyword === 'fn' && bodyOpenIndex >= 0) {
      signatureEnd = tokens[bodyOpenIndex].start;
    }
    return declaration(
      kind,
      nameToken,
      normalizedSlice(source, tokens[start].start, signatureEnd),
      leadingDocumentation(source, tokens[start].start),
      parameters.map((parameter) => parameter.name),
      {
        parameters,
        clauseVariables: callableClauseVariables(
          tokens,
          paramsClose >= 0 ? paramsClose + 1 : start + 2,
          bodyOpenIndex >= 0 ? bodyOpenIndex : segmentEnd,
        ),
        ...bodyRange,
      },
    );
  });
}

function stateFields(source, tokens, openIndex, closeIndex) {
  if (openIndex < 0) {
    return [];
  }

  const fields = [];
  const end = closeIndex >= 0 ? closeIndex : tokens.length;
  let index = openIndex + 1;
  while (index < end) {
    if (symbol(tokens[index], ';')) {
      index += 1;
      continue;
    }

    let nameToken;
    let type;
    let signature;
    if (ident(tokens[index], 'virtual') && ident(tokens[index + 1])) {
      nameToken = tokens[index + 1];
      type = 'byte[32]';
      signature = `virtual ${nameToken.value}`;
    } else if (ident(tokens[index]) && symbol(tokens[index + 1], ':') && ident(tokens[index + 2])) {
      nameToken = tokens[index];
      const endIndex = typeEnd(tokens, index + 2);
      type = normalizedSlice(source, tokens[index + 2].start, tokens[Math.max(index + 2, endIndex - 1)].end);
      signature = `${type} ${nameToken.value}`;
    } else if (ident(tokens[index])) {
      const nameIndex = typeEnd(tokens, index);
      if (ident(tokens[nameIndex])) {
        nameToken = tokens[nameIndex];
        type = normalizedSlice(source, tokens[index].start, nameToken.start);
        signature = `${type} ${nameToken.value}`;
      }
    }

    if (nameToken) {
      fields.push({
        kind: 'field',
        name: nameToken.value,
        type,
        signature,
        documentation: leadingDocumentation(source, tokens[index].start),
        start: nameToken.start,
        end: nameToken.end,
      });
    }

    while (index < end && !symbol(tokens[index], ';')) {
      index += 1;
    }
    index += 1;
  }
  return fields;
}

function declaration(kind, nameToken, signature, documentation, params = [], extra = {}) {
  return {
    kind,
    name: nameToken.value,
    start: nameToken.start,
    end: nameToken.end,
    signature,
    documentation,
    params,
    ...extra,
  };
}

/**
 * Extracts stable declarations, actor callables, and callable parameters
 * without parsing expressions. This keeps half-written bodies indexable.
 */
function scanDocument(source) {
  const tokens = tokenize(source);
  const imports = [];
  const declarations = [];
  let braceDepth = 0;

  for (let index = 0; index < tokens.length; index += 1) {
    const token = tokens[index];

    if (braceDepth === 0 && ident(token, 'import')) {
      if (tokens[index + 1]?.kind === 'string') {
        const aliasToken = ident(tokens[index + 2], 'as') && ident(tokens[index + 3]) ? tokens[index + 3] : undefined;
        imports.push({
          kind: 'module',
          path: tokens[index + 1].value,
          alias: aliasToken?.value,
          aliasStart: aliasToken?.start,
          aliasEnd: aliasToken?.end,
          start: tokens[index + 1].start,
          end: tokens[index + 1].end,
          pathStart: tokens[index + 1].start + 1,
          pathEnd: tokens[index + 1].end - 1,
        });
        index += aliasToken ? 3 : 1;
      }
    } else if (braceDepth === 0 && ident(token, 'state') && ident(tokens[index + 1])) {
      const name = tokens[index + 1];
      const openIndex = findSymbolIndex(tokens, index + 2, '{');
      const closeIndex = matchingBraceIndex(tokens, openIndex);
      const end = openIndex >= 0 ? tokens[openIndex].start : findHeaderEnd(tokens, index, new Set(['{']));
      const baseState = ident(tokens[index + 2], 'expands') ? qualifiedName(tokens, index + 3)?.name : undefined;
      declarations.push(
        declaration(
          'state',
          name,
          normalizedSlice(source, token.start, end),
          leadingDocumentation(source, token.start),
          [],
          {
            baseState,
            fields: stateFields(source, tokens, openIndex, closeIndex),
          },
        ),
      );
    } else if (braceDepth === 0 && ident(token, 'actor')) {
      if (ident(tokens[index + 1], 'enum') && ident(tokens[index + 2])) {
        const name = tokens[index + 2];
        const end = findHeaderEnd(tokens, index, new Set(['{']));
        declarations.push(
          declaration('actorEnum', name, normalizedSlice(source, token.start, end), leadingDocumentation(source, token.start)),
        );
      } else if (ident(tokens[index + 1])) {
        const name = tokens[index + 1];
        const openIndex = findSymbolIndex(tokens, index + 2, '{');
        const closeIndex = matchingBraceIndex(tokens, openIndex);
        const end = openIndex >= 0 ? tokens[openIndex].start : findHeaderEnd(tokens, index, new Set(['{']));
        const ownedState = ident(tokens[index + 2], 'owns') ? qualifiedName(tokens, index + 3)?.name : undefined;
        declarations.push(
          declaration(
            'actor',
            name,
            normalizedSlice(source, token.start, end),
            leadingDocumentation(source, token.start),
            [],
            {
              ownedState,
              bodyStart: openIndex >= 0 ? tokens[openIndex].end : name.end,
              bodyEnd: closeIndex >= 0 ? tokens[closeIndex].start : source.length,
              members: actorMembers(source, tokens, openIndex, closeIndex),
            },
          ),
        );
      }
    } else if (braceDepth === 0 && ident(token, 'fn') && ident(tokens[index + 1])) {
      const name = tokens[index + 1];
      const parameters = functionParameters(source, tokens, index + 1);
      const openIndex = findSymbolIndex(tokens, index + 2, '{');
      const closeIndex = matchingBraceIndex(tokens, openIndex);
      const end = openIndex >= 0 ? tokens[openIndex].start : findHeaderEnd(tokens, index, new Set(['{', ';']));
      declarations.push(
        declaration(
          'function',
          name,
          normalizedSlice(source, token.start, end),
          leadingDocumentation(source, token.start),
          parameters.map((parameter) => parameter.name),
          {
            parameters,
            bodyStart: openIndex >= 0 ? tokens[openIndex].end : name.end,
            bodyEnd: closeIndex >= 0 ? tokens[closeIndex].start : source.length,
          },
        ),
      );
    } else if (braceDepth === 0 && ident(token, 'const')) {
      const nameIndex = typeEnd(tokens, index + 1);
      if (ident(tokens[nameIndex])) {
        const name = tokens[nameIndex];
        const end = findHeaderEnd(tokens, index, new Set(['=', ';']));
        declarations.push(
          declaration('constant', name, normalizedSlice(source, token.start, end), leadingDocumentation(source, token.start)),
        );
      }
    } else if (braceDepth === 0 && ident(token, 'app') && ident(tokens[index + 1])) {
      const name = tokens[index + 1];
      const openIndex = findSymbolIndex(tokens, index + 2, '{');
      const closeIndex = matchingBraceIndex(tokens, openIndex);
      const end = findHeaderEnd(tokens, index, new Set(['{']));
      const actors = [];
      for (let member = openIndex + 1; openIndex >= 0 && member < (closeIndex >= 0 ? closeIndex : tokens.length); member += 1) {
        if (ident(tokens[member], 'actor')) {
          const actor = qualifiedName(tokens, member + 1);
          if (actor) {
            actors.push(actor.name);
            member = actor.end - 1;
          }
        }
      }
      declarations.push(
        declaration('app', name, normalizedSlice(source, token.start, end), leadingDocumentation(source, token.start), [], { actors }),
      );
    }

    if (symbol(token, '{')) {
      braceDepth += 1;
    } else if (symbol(token, '}')) {
      braceDepth = Math.max(0, braceDepth - 1);
    }
  }

  return { source, tokens, imports, declarations };
}

function buildModuleExports(modules) {
  const exports = new Map(modules.map((module) => [module.key, new Map()]));
  const add = (names, name, target) => {
    const targets = names.get(name) ?? new Set();
    const size = targets.size;
    targets.add(target);
    names.set(name, targets);
    return targets.size !== size;
  };

  for (const module of modules) {
    const names = exports.get(module.key);
    for (const declaration of module.declarations) {
      add(names, declaration.name, declaration);
    }
    for (const imported of module.imports) {
      if (imported.alias && exports.has(imported.targetKey)) {
        add(names, imported.alias, { kind: 'module', name: imported.alias, moduleKey: imported.targetKey });
      }
    }
  }

  let changed;
  do {
    changed = false;
    for (const module of modules) {
      const names = exports.get(module.key);
      for (const imported of module.imports) {
        if (!imported.alias) {
          for (const [name, targets] of exports.get(imported.targetKey) ?? []) {
            for (const target of targets) {
              changed = add(names, name, target) || changed;
            }
          }
        }
      }
    }
  } while (changed);
  return exports;
}

function resolveSymbolPath(exports, moduleKey, segments, seen = new Set()) {
  const path = `${moduleKey}:${segments.join('::')}`;
  if (seen.has(path)) {
    return undefined;
  }
  seen.add(path);
  let names = exports.get(moduleKey);
  for (let index = 0; index < segments.length; index += 1) {
    const targets = names?.get(segments[index]);
    if (!targets || targets.size !== 1) {
      return undefined;
    }
    const [target] = targets;
    if (index === segments.length - 1) {
      return target;
    }
    if (target.kind === 'module') {
      names = exports.get(target.moduleKey);
    } else if (target.kind === 'app' && index === segments.length - 2) {
      const actorName = segments[index + 1];
      const actors = (target.actors ?? []).filter((actor) => actor.split('::').at(-1) === actorName);
      if (actors.length !== 1) {
        return undefined;
      }
      const actor = resolveSymbolPath(exports, target.moduleKey, actors[0].split('::'), seen);
      return actor?.kind === 'actor' ? actor : undefined;
    } else {
      return undefined;
    }
  }
  return undefined;
}

module.exports = {
  BUILTINS,
  KEYWORD_DOCUMENTATION,
  KEYWORDS,
  PRIMITIVE_DOCUMENTATION,
  PRIMITIVE_TYPES,
  builtinCall,
  buildModuleExports,
  resolveSymbolPath,
  scanDocument,
  standardModuleRelativePath,
  tokenize,
};
