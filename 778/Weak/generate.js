'use strict';

// Generate a checkable second-player policy in the weak K4 game on K9.
// Run with Node.js. Redirect standard output to a file for verify.js.
// No correctness of the search heuristics is assumed by the checker.
function generate(writeLine) {
  const all = (1n << 36n) - 1n;
  const bit = Array.from({length: 36}, (_, i) => 1n << BigInt(i));
  const edge = Array.from({length: 9}, () => Array(9));
  const inc = Array(9).fill(0n);
  const X = [], Y = [], cliques = [];
  for (let j = 0; j < 9; ++j) for (let i = 0; i < j; ++i) {
    const e = bit[X.length];
    X.push(i);
    Y.push(j);
    edge[i][j] = edge[j][i] = e;
    inc[i] |= e;
    inc[j] |= e;
  }
  for (let i = 0; i < 9; ++i) for (let j = 0; j < i; ++j)
    for (let k = 0; k < j; ++k) for (let l = 0; l < k; ++l)
      cliques.push(edge[i][j] | edge[i][k] | edge[i][l] |
                   edge[j][k] | edge[j][l] | edge[k][l]);

  function pop(x) {
    let k = 0;
    for (; x; x &= x - 1n) ++k;
    return k;
  }
  function first(x) {
    let y = Number(x & 0xffffffffn);
    if (y) return 31 - Math.clz32(y & -y);
    y = Number(x >> 32n);
    return 63 - Math.clz32(y & -y);
  }

  // Sorting by degrees and then by sums of neighbors' degrees finds
  // many, but not necessarily all, isomorphic positions.
  const p = Array(9), rank = Array(9), d = Array(9), deg = Array(9);
  function permute(a) {
    let w = 0n;
    for (let t = a; t; t &= t - 1n) {
      const i = first(t);
      w |= edge[rank[X[i]]][rank[Y[i]]];
    }
    return w;
  }
  function normalize(a, b) {
    for (let i = 0; i < 9; ++i)
      deg[i] = 10 * pop(a & inc[i]) + pop(b & inc[i]);
    for (let i = 0; i < 9; ++i) {
      let r = deg[i] << 20;
      for (let z = a & inc[i]; z; z &= z - 1n) {
        const j = first(z);
        r += deg[i ^ X[j] ^ Y[j]] << 10;
      }
      for (let z = b & inc[i]; z; z &= z - 1n) {
        const j = first(z);
        r += deg[i ^ X[j] ^ Y[j]];
      }
      d[i] = r;
      let j = i;
      for (; j && d[p[j-1]] < r; --j) p[j] = p[j-1];
      p[j] = i;
    }
    for (let i = 0; i < 9; ++i) rank[p[i]] = i;
    return [permute(a), permute(b)];
  }

  // Exact keys. Probing resolves collisions, and no Bob node has a = 0.
  const M = 1 << 21, A = new BigUint64Array(M), B = new BigUint64Array(M);
  const reply = new Uint8Array(M), lost = 127, paired = 64;
  let entries = 0;
  function slot(a, b) {
    let h = (Math.imul(Number(a & 0xffffffffn), 13091233) +
             Math.imul(Number(b & 0xffffffffn), 13256171) +
             Math.imul(Number(a >> 32n), 186077) +
             Math.imul(Number(b >> 32n), 305741)) | 0;
    h = Math.imul(h ^ (h >>> 16), 0x7feb352d);
    h = Math.imul(h ^ (h >>> 15), 0x846ca68b);
    let j = (h ^ (h >>> 16)) & (M - 1);
    while (A[j] && (A[j] !== a || B[j] !== b)) j = (j + 1) & (M - 1);
    return j;
  }
  function put(a, b, k) {
    const j = slot(a, b);
    A[j] = a;
    B[j] = b;
    reply[j] = k;
    if (++entries > 1750000) throw Error('Table exhausted');
    return k !== lost;
  }

  // Try to find disjoint pairs of available edges, one complete pair
  // inside each live target. A timeout just means we keep searching the
  // game tree. Ordering the targets and edge pairs changes only the cost.
  const budget = 32;
  let steps;
  function cover(targets, free, path) {
    if (!targets.length) return true;
    if (++steps > budget) return false;
    let mask = 0n, least = 7;
    for (const t of targets) {
      const c = t & free, m = pop(c);
      if (m < 2) return false;
      if (m < least) {
        least = m;
        mask = c;
        if (m === 2) break;
      }
    }
    const options = [];
    for (let u = mask; u; u &= u - 1n)
      for (let y = u & (u - 1n); y; y &= y - 1n) {
        const pair = (u & -u) | (y & -y);
        const rest = targets.filter(t => (pair & t) !== pair);
        options.push([pair, rest]);
      }
    options.sort((x, y) => x[1].length - y[1].length);
    for (const [pair, rest] of options) {
      if (steps > budget) break;
      if (cover(rest, free ^ pair, path)) {
        if (path) path.push(first(pair), first(pair & (pair - 1n)));
        return true;
      }
    }
    return false;
  }

  function choose(free, gain) {
    let k = first(free);
    for (let w = free; w; w &= w - 1n) {
      const i = first(w);
      if (gain[i] > gain[k]) k = i;
    }
    return k;
  }
  function bob(a, b) {
    [a, b] = normalize(a, b);
    const h = slot(a, b);
    if (A[h]) return reply[h] !== lost;
    const gain = new Int32Array(36), targets = [];
    let forced = 0n;
    for (const c of cliques) if (!(c & b)) {
      const m = c & ~a, n = pop(m);
      if (!m) return put(a, b, lost);
      if (n === 1) {
        forced |= m;
        if (forced & (forced - 1n)) return put(a, b, lost);
      }
      targets.push(m);
      for (let x = m; x; x &= x - 1n) gain[first(x)] += 64 >> n;
    }
    const free = all ^ (a | b);
    let options = forced || free;
    while (options) {
      const i = choose(options, gain), x = bit[i];
      const live = targets.filter(m => !(m & x));
      let f = free ^ x;
      options ^= x;
      steps = 0;
      // Each pair of distinct edges occurs in at most six K4s.
      if (live.length <= pop(f) / 2 * 6 && cover(live, f, null))
        return put(a, b, i + paired);

      const redGain = new Int32Array(36);
      for (const m of live) {
        const n = pop(m);
        for (let y = m; y; y &= y - 1n) redGain[first(y)] += 64 >> n;
      }
      let ok = true;
      while (f) {
        const k = choose(f, redGain);
        if (!bob(a | bit[k], b | x)) {
          ok = false;
          break;
        }
        f ^= bit[k];
      }
      if (ok) return put(a, b, i);
    }
    return put(a, b, lost);
  }

  if (!bob(1n, 0n)) throw Error('No policy found');

  // Emit the reachable Alice-turn positions in breadth-first order.
  // Each index points forward. The empty board is row zero. Both colors
  // and the edge of Alice's choice are relabeled before Bob replies.
  const queue = [0n], index = new Map([[0n, 0]]);
  for (let i = 0; i < queue.length; ++i) {
    const code = queue[i], red = code >> 37n, blue = (code >> 1n) & all;
    const leaf = (code & 1n) !== 0n;
    const out = [red.toString(), blue.toString(), leaf ? 0 : 1];
    const free = all ^ (red | blue);
    if (leaf) {
      const live = cliques.filter(m => !(m & blue)).map(m => m & ~red);
      steps = 0;
      if (!cover(live, free, out)) throw Error('Lost pairing');
    } else {
      if (!free) throw Error('Expected terminal position');
      for (let t = free; t; t &= t - 1n) {
        const x = first(t);
        const [r, b] = normalize(red | bit[x], blue);
        const j = slot(r, b);
        if (!A[j] || reply[j] === lost) throw Error('Unproved position');
        const y = reply[j] & 63;
        const child = (r << 37n) | ((b | bit[y]) << 1n) |
                      ((reply[j] & paired) ? 1n : 0n);
        let k = index.get(child);
        if (k === undefined) {
          k = queue.length;
          queue.push(child);
          index.set(child, k);
        }
        // rank[v] is the new number of the original vertex v.
        out.push(x, ...rank, y, k);
      }
    }
    writeLine(out.join(' '));
  }
}

if (require.main === module) {
  let chunk = '';
  generate(line => {
    chunk += line + '\n';
    if (chunk.length >= 65536) {
      process.stdout.write(chunk);
      chunk = '';
    }
  });
  if (chunk.length) process.stdout.write(chunk);
}
