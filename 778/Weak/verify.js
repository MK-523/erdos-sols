'use strict';

// Standalone verifier. Reads only the plain-text policy, with no imports
// from the search code. Every listed position must pass its local check.
function verify(lines) {
  function check(ok, reason) {
    if (!ok) throw Error('Rejected: ' + reason);
  }
  function pop(x) {
    let count = 0;
    while (x) {
      x &= x - 1n;
      ++count;
    }
    return count;
  }
  const full = (1n << 36n) - 1n;
  const bit = Array.from({length: 36}, (_, i) => 1n << BigInt(i));
  function edge(i, j) {
    const t = Math.max(i, j);
    return bit[t * (t - 1) / 2 + Math.min(i, j)];
  }
  const targets = [];
  for (let set = 0; set < 512; ++set) if (pop(BigInt(set)) === 4) {
    let mask = 0n;
    for (let i = 0; i < 9; ++i) for (let j = 0; j < i; ++j)
      if ((set >> i) & (set >> j) & 1) mask |= edge(i, j);
    check(pop(mask) === 6, 'clique edge count');
    targets.push(mask);
  }
  check(new Set(targets).size === 126, 'clique count');

  const red = new BigUint64Array(lines.length);
  const blue = new BigUint64Array(lines.length);
  check(lines.length > 0, 'empty file');
  for (let i = 0; i < lines.length; ++i) {
    const row = lines[i].split(' ');
    check(row.length >= 3 && row.every(s => /^(0|[1-9][0-9]{0,10})$/.test(s)),
          'decimal syntax');
    const a = BigInt(row[0]), b = BigInt(row[1]);
    check(a <= full && b <= full && !(a & b) && pop(a) === pop(b), 'position');
    red[i] = a;
    blue[i] = b;
  }
  check(red[0] === 0n && blue[0] === 0n, 'opening');

  function image(mask, perm) {
    let result = 0n;
    for (let i = 0; i < 9; ++i) for (let j = 0; j < i; ++j)
      if (mask & edge(i, j)) result |= edge(perm[i], perm[j]);
    return result;
  }

  let leaves = 0, transitions = 0;
  for (let i = 0; i < lines.length; ++i) {
    const row = lines[i].split(' ').map(Number);
    const a = red[i], b = blue[i];
    if (row[2] === 0) {
      let used = a | b;
      check((row.length - 3) % 2 === 0, 'unpaired edge');
      const pairs = [];
      for (let j = 3; j < row.length; j += 2) {
        check(row[j] < 36 && row[j+1] < 36, 'pair edge index');
        const p = bit[row[j]] | bit[row[j+1]];
        check(pop(p) === 2 && !(used & p), 'invalid or overlapping pair');
        used |= p;
        pairs.push(p);
      }
      for (const t of targets)
        check((t & b) || pairs.some(p => (t & p) === p), 'unprotected clique');
      ++leaves;
    } else {
      check(row[2] === 1 && (a | b) !== full, 'invalid internal row');
      let offset = 3;
      for (let x = 0; x < 36; ++x) if (!((a | b) & bit[x])) {
        check(row[offset] === x, 'missing or unordered red choice');
        const p = row.slice(offset + 1, offset + 10);
        check(p.length === 9 && new Set(p).size === 9 && p.every(v => v < 9),
              'permutation');
        const y = row[offset + 10], child = row[offset + 11];
        check(y < 36 && child > i && child < lines.length, 'move or child index');
        const r = image(a | bit[x], p), s = image(b, p);
        check(!((r | s) & bit[y]), 'illegal blue choice');
        check(red[child] === r && blue[child] === (s | bit[y]), 'wrong child');
        offset += 12;
        ++transitions;
      }
      check(row.length === offset, 'extra data');
    }
  }
  return {rows: lines.length, internal: lines.length - leaves, leaves, transitions};
}

if (require.main === module) {
  const input = require('node:fs').readFileSync(0, 'utf8').trimEnd();
  console.log('ACCEPT', verify(input.split(/\r?\n/)));
}
