// A local strategy generator for a position on eleven vertices.
// Bit i in a local mask names edges[i] on the original board.
'use strict';
function search(n, make, stop) {
  const all = (1 << n) - 1, memo = new Map();
  function choose(a, b, bob) {
    const key = (a * (all + 1) + b) * 2 + Number(bob);
    if (memo.has(key)) return memo.get(key);
    const free = all ^ a ^ b;
    if (stop.some(m => (m & a) === m)) return -1;
    if (!make.some(m => !(m & a))) return -1;
    if (stop.every(m => m & b) && make.some(m => (m & b) === m)) return 0;
    const moves = [];
    for (let x = free; x; x &= x - 1) {
      const e = x & -x;
      if (stop.some(m => (m & (a | e)) === m)) {
        if (!bob) return -1;
        moves.length = 0;
        moves.push([1e9, e]);
        break;
      }
      let s = 0;
      for (const m of stop) if ((m & e) && !(m & b)) {
        let v = 4096;
        for (let u = m & free; u; u &= u - 1) v >>= 1;
        s += v;
      }
      for (const m of make) if ((m & e) && !(m & a)) {
        let v = 8192;
        for (let u = m & free; u; u &= u - 1) v >>= 2;
        s += v;
      }
      moves.push([s, e]);
    }
    moves.sort((x, y) => y[0] - x[0]);
    for (const [, e] of moves) {
      if (bob ? choose(a, b | e, false) >= 0 : choose(a | e, b, true) < 0) {
        const r = bob ? e : -1;
        memo.set(key, r);
        return r;
      }
    }
    const r = bob ? -1 : 0;
    memo.set(key, r);
    return r;
  }
  return choose;
}

const edge = (i, j) => i < j ? j * (j - 1) / 2 + i : edge(j, i);
const allBits = es => es.reduce((a, e) => a | (1n << BigInt(e)), 0n);
const pairs = vs => vs.flatMap((x, i) => vs.slice(i + 1).map(y => [x, y]));
const clique = vs => pairs(vs).map(([i, j]) => edge(i, j));
const Y = [0, 1, 2, 3, 4, 5, 6], C = [7, 8, 9], W = [0, 1, 4, 5, 6];
const subsets = (v, n) => n === 0 ? [[]] : v.flatMap((x, i) =>
  subsets(v.slice(i + 1), n - 1).map(t => [x, ...t]));
const red = new Set([...clique([0, 1, 2, 3]), edge(0, 8), edge(7, 10)]);
const fresh = es => es.filter(e => !red.has(e)).sort((a, b) => a - b);
const attack = {
  edges: fresh(clique(Y)),
  make: subsets(Y, 3).map(clique).filter(es => es.every(e => !red.has(e))),
  stop: subsets(Y, 4).filter(s => !s.includes(2) || !s.includes(3)).map(s => fresh(clique(s))),
  first: true
};
const outside = {
  edges: fresh([...clique(C), ...C.flatMap(x => W.map(w => edge(x, w)))]),
  make: [[]],
  stop: [clique(C), ...pairs(C).flatMap(([x, y]) => pairs(W).map(([u, v]) =>
    fresh([edge(x, y), edge(x, u), edge(x, v), edge(y, u), edge(y, v)])))],
  first: false
};
const mates = {
  edges: C.flatMap(x => [edge(2, x), edge(3, x)]),
  make: [[]],
  stop: C.map(x => [edge(2, x), edge(3, x)]),
  first: false
};

function build({edges, make, stop, first}) {
  const local = es => es.reduce((a, e) => {
    if (!edges.includes(e)) throw Error('nonlocal edge');
    return a | (1 << edges.indexOf(e));
  }, 0);
  const full = (1 << edges.length) - 1;
  const global = m => allBits(edges.filter((_, i) => (m >> i) & 1));
  const id = x => edges[31 - Math.clz32(x)];
  const makeMasks = make.map(local), stopMasks = stop.map(local);
  const choose = search(edges.length, makeMasks, stopMasks);
  const start = first ? choose(0, 0, true) : 0;
  if (start < 0 || (first && start === 0)) throw Error('no start');
  const rows = [], memo = new Map();
  let links = 0;
  function visit(a, b) {
    const key = a * (full + 1) + b;
    if (memo.has(key)) return memo.get(key);
    const index = rows.length;
    rows.push('');
    memo.set(key, index);
    const won = makeMasks.some(t => (t & b) === t);
    const live = stopMasks.filter(t => !(t & b));
    const done = won && !live.length;
    const active = live.concat(won ? [] : makeMasks.filter(t => !(t & a)));
    const free = (full ^ a ^ b) & active.reduce((s, t) => s | t, 0);
    const row = [global(b), global(free), done ? 0 : 1];
    if (!done && !free) throw Error('no moves');
    for (let z = free; z; z &= z - 1) {
      const x = z & -z;
      // Ignore irrelevant edges by granting them to Alice in this simulation.
      const aa = (full ^ b ^ free) | x;
      const y = choose(aa, b, true);
      if (y <= 0 || (y & (aa | b))) throw Error('no reply');
      row.push(id(x), id(y), visit(aa, b | y));
      ++links;
    }
    rows[index] = row.join(' ');
    return index;
  }
  visit(0, start);
  return {board: String(allBits(edges)), firstEdge: first ? id(start) : -1,
    make: make.map(es => String(allBits(es))), stop: stop.map(es => String(allBits(es))),
    links, count: rows.length, table: rows.join('\n') + '\n'};
}

module.exports = {build, edge, allBits, pairs, clique, subsets};
const fs = require('fs');
if (require.main === module) for (const [name, part] of Object.entries({attack, outside, mates})) {
  const {table, ...stats} = build(part);
  fs.writeFileSync(__dirname + '/' + name + '.txt', table);
  console.log(name, JSON.stringify(stats));
}
