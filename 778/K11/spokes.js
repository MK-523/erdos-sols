'use strict';

// Only the 18 spokes are represented in a search state. Vertices x=9
// and y=10 are joined by a blue edge. The red opening is x0.
const core = 23460268834n;
const full = (1 << 18) - 1;
const red = [], blue = [];
const key = (r,b) => r * (1 << 18) + b;

function popcount(i) {
  let n = 0;
  for (; i; i &= i-1) n++;
  return n;
}

for (let m=0; m<512; m++) {
  const n = popcount(m);
  let e = 0;
  for (let j=1; j<9; j++) if (m >> j & 1)
    for (let i=0; i<j; i++) if (m >> i & 1)
      e += Number(core >> BigInt(j*(j-1)/2+i) & 1n);
  if (n === 4 && (e === 0 || e === 6)) throw Error('monochromatic core K4');
  // One extra vertex needs a triangle, two need a blue core edge.
  if (n === 3 && e === 3) red.push(m, m<<9);
  if (n === 3 && e === 0) blue.push(m, m<<9);
  if (n === 2 && e === 0) blue.push(m | (m<<9));
}

// Win even if all other spokes go to Bob.
const win = new Uint8Array(1<<18);
for (let m=0; m<=full; m++)
  win[m] = red.some(t => (m&t) === t) && blue.every(t => (m&t) !== 0);

const decision = new Map();
function solve(r,b) {
  if (win[r]) return true;
  if (!win[full ^ b]) return false;
  const f = full ^ r ^ b, k = key(r,b);
  if (decision.has(k)) return decision.get(k) >= 0;
  const order = [];
  for (let i=0; i<18; i++) if (f >> i & 1) {
    let w = 0;
    for (const u of blue) if (!(u&r) && (u>>i&1)) w += 16 >> popcount(u&f);
    for (const u of red) if (!(u&b) && (u>>i&1)) w += 6 >> popcount(u&f);
    order.push([i,w]);
  }
  order.sort((a,b) => b[1]-a[1]);
  for (const [i] of order) {
    const x = r | 1<<i;
    if (order.every(([j]) => i === j || solve(x,b | 1<<j))) {
      decision.set(k,i);
      return true;
    }
  }
  decision.set(k,-1);
  return false;
}

const rows = [], ids = new Map();
let moves=0, leaves=0;
function emit(r,b) {
  const k = key(r,b);
  if (ids.has(k)) return ids.get(k);
  const index = rows.length, i = decision.get(k);
  if (!(i >= 0)) throw Error('missing move');
  rows.push(null);
  ids.set(k,index);
  const x = r | 1<<i;
  const R = core | BigInt(r)<<36n;
  const B = ((1n<<36n)-1n ^ core) | (BigInt(b)<<36n) | (1n<<54n);
  if (win[x]) {
    leaves++;
    const t = red.find(t => (x&t) === t);
    const U = t < 512 ? t | 512 : (t>>9) | 1024;
    rows[index] = [R,B,0,i+36,U];
  } else {
    const row = [R,B,1,i+36];
    for (let j=0; j<18; j++) if (!((x|b)>>j&1)) {
      moves++;
      row.push(j+36,emit(x,b | 1<<j));
    }
    rows[index] = row;
  }
  return index;
}

if (!solve(1,0)) throw Error('no strategy found');
emit(1,0);
console.error({rows:rows.length, moves, leaves});
for (const row of rows) console.log(row.join(' '));
