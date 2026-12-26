"use strict";
// For any m >= 3 and T a subset of [1,m-1] omitting 2.
const back = W => [...W].reverse().map(x => -x);
function build(m, T) {
  const R = new Set(T);
  const zig = () => [...R].sort((a,b) => b-a).map((x,i) => i%2 ? -x : x);
  if (!R.delete(m-1)) {
    const W = zig();
    return [0, [2, ...W, -m-1, ...back(W), m]];
  }
  if (!R.delete(1)) {
    const W = zig(), p = W.length % 2;
    const J = p ? [m-1, 2] : [2, m-1];
    return [1+p, [m, -m-1, 1-m, ...W, ...J, ...back(W)]];
  }
  if (!R.delete(m-2)) {
    const W = zig().map(x => -x);
    return [3, [2, m-1, -1, ...W, -m-1, ...back(W), 1-m, 1, m]];
  }
  const W = zig(), p = W.length % 2;
  const J = p ? [m-2, 1-m, m, 1] : [1, m, 1-m, m-2];
  return [4+p, [m-1, 2, -1, -m-1, 2-m, ...W, ...J, ...back(W)]];
}
function check(m, T, stats) {
  const expected = new Set([2,m,-m-1,...T,...T.map(x => -x)]);
  const [i, steps] = build(m, T);
  let y = 0;
  const visited = new Set([0]);
  for (const x of steps) {
    y += x;
    if (!expected.delete(x) || visited.has(y) || y < -m || y > m+1)
      throw Error(JSON.stringify({m,T,steps,x,y}));
    visited.add(y);
  }
  if (expected.size || y !== 1) throw Error("incomplete walk");
  stats[i]++;
}
const stats = Array(6).fill(0);
for (let m=3; m<=20; m++) {
  const allowed = Array.from({length:m-1}, (_,i) => i+1).filter(x => x!==2);
  for (let mask=0; mask<2**allowed.length; mask++) {
    check(m, allowed.filter((x,i) => mask & (1<<i)), stats);
  }
}
console.log({stats, total:stats.reduce((a,b)=>a+b)});
