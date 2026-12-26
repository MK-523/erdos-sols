// Run with node check-k14-obstruction.js. No dependencies.
"use strict";
const check = condition => { if (!condition) throw Error("check failed"); };
const vertices = "0123456789ABCD";
const swap = "2301674598BADC";
const red = [
  "03 08 09 0A 0C 18 19 1A 1C 24 25 26 27 2A 2C",
  "34 35 36 37 3A 3C 47 48 49 4C 4D 58 5C 5D",
  "6A 6B 78 7A 7B 8A 8C 9A 9C AD BD"
].join(" ").split(" ");
const free = "01 23 45 67 89 02 13 46 57 AB CD".split(" ");
const image = e => [...e].map(v => swap[vertices.indexOf(v)]).sort().join("");
const blue = red.map(image);
const edges = [...red, ...blue, ...free];
check(red.length === 40 && free.length === 11);
check(new Set(edges).size === 91 && edges.length === 91);
check(edges.every(([u,v]) => vertices.includes(u) && vertices.includes(v) && u < v));
check(edges.every(e => image(image(e)) === e));

// Select the least vertex of each clique, then recurse on its later neighbors.
function omega(list) {
  const adj = new Int32Array(14);
  for (const [u,v] of list) adj[vertices.indexOf(u)] |= 1 << vertices.indexOf(v);
  function search(S) {
    let best = 0;
    while (S) {
      const i = 31 - Math.clz32(S & -S);
      S &= S - 1;
      best = Math.max(best, 1 + search(S & adj[i]));
    }
    return best;
  }
  return search((1 << 14) - 1);
}

const N = 1 << free.length, all = N - 1;
const payoff = new Int8Array(N);
const hasPair = (mask, pairs) => pairs.some(p => (mask & p) === p);
for (let r = 0; r < N; ++r) {
  const b = all ^ r;
  const a = omega(red.concat(free.filter((_,i) => r & (1 << i))));
  const z = omega(blue.concat(free.filter((_,i) => b & (1 << i))));
  payoff[r] = Math.sign(a - z);
  // Independently check the three winning pairs in each color.
  check(a <= 5 && z <= 5);
  check((a === 5) === hasPair(r, [6, 10, 17]));
  check((z === 5) === hasPair(b, [5, 9, 18]));
  check(payoff[r] === Number(a === 5) - Number(z === 5));
}

// Minimax uses only the actual clique scores, including the six extra moves.
// side is +1 for Red and -1 for Blue. Return the sign from Red's perspective.
const memo = new Map();
function value(r, b, side) {
  let moves = all ^ r ^ b;
  if (!moves) return payoff[r];
  const key = (r * N + b) * 2 + Number(side > 0);
  if (memo.has(key)) return memo.get(key);
  let best = -1;
  while (moves) {
    const e = moves & -moves;
    moves ^= e;
    const next = side > 0 ? value(r | e, b, -1) : value(r, b | e, 1);
    best = Math.max(best, side * next);
  }
  memo.set(key, side * best);
  return side * best;
}

function winners(r, b, side) {
  return free.filter((_, i) => {
    const e = 1 << i;
    if ((r | b) & e) return false;
    return (side > 0 ? value(r | e, b, -1) : value(r, b | e, 1)) === side;
  }).join(" ");
}
check(winners(0, 0, 1) === "01" && winners(0, 0, -1) === "23");
check(winners(1, 2, 1) === "89" && winners(1, 2, -1) === "89");
console.log("Verified all", N, "completions and the four unique winning moves.");
