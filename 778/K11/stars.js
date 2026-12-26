// The two six-vertex strategies and the outside four-vertex blocker.
'use strict';
const {build, edge, allBits, pairs, clique, subsets} = require('./factor.js');
const fs = require('fs');

const U = [1, 2, 3, 4, 5, 6], X = [7, 8, 9], D = [0, ...X];
const match = [[1, 2], [3, 4], [5, 6]];
const pivot = edge(1, 2);
const triples = subsets(U, 3);
const triangles = triples.map(clique);
const fours = subsets(U, 4).map(clique);
const misses = triples.filter(t => match.every(p => p.some(x => t.includes(x))));
const blocks = [...fours, ...misses.map(clique)];

// For a first attack at 12, play on the remaining fourteen internal
// cells, building a triangle and hitting every forbidden set.
const onPair = build({
  edges: clique(U).filter(e => e !== pivot),
  make: triangles.filter(t => !t.includes(pivot)),
  stop: blocks.map(t => t.filter(e => e !== pivot)),
  first: true
});
// After the attack at 17, play 12 and verify the remaining strategy
// with the same objectives. Restore the initial blue edge in every row.
const onSpoke = build({
  edges: clique(U).filter(e => e !== pivot),
  make: triangles.map(t => t.filter(e => e !== pivot)),
  stop: blocks.filter(t => !t.includes(pivot)),
  first: false
});
onSpoke.table = onSpoke.table.replace(/^\d+/gm, m => String(BigInt(m) | allBits([pivot])));
const tetra = build({
  edges: clique(D), make: [[]], stop: subsets(D, 3).map(clique), first: false
});

function codes(es) { return es.map(t => String(allBits(t))); }
const total = [...clique(U), ...X.flatMap(x => U.map(i => edge(i, x)))];
const lift = [...fours, ...X.flatMap(x => triples.map(t => clique([...t, x])))];
const policy = X.flatMap(x => match.flatMap(p => p.map(i => edge(i, x))));
const moves = [];
function send(i, j) {
  const p = Array.from({length: 11}, (_, k) => k);
  function swap(a, b) { [p[a], p[b]] = [p[b], p[a]]; }
  swap(i, 1);
  const target = j < 7 ? 2 : 7;
  swap(j, p.indexOf(target));
  moves.push(edge(i, j), ...p, edge(1, target), 0);
}
for (const [i, j] of pairs(U)) send(i, j);
for (const x of X) for (const i of U) send(i, x);
const meta = {board: String(allBits(total)), make: codes(triangles), stop: codes(lift),
  block: codes(blocks), moves, policy, pivot, onX: edge(1, 7)};
console.log(JSON.stringify(meta));
for (const [key, task] of Object.entries({onPair, onSpoke, tetra})) {
  const {table, ...stats} = task;
  fs.writeFileSync(__dirname + '/' + key + '.txt', table);
  console.log(key, JSON.stringify(stats));
}
fs.writeFileSync(__dirname + '/reductions.txt', moves.join(' '));
