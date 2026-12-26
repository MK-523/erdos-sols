"use strict";
// Run with Node.js. No dependencies. Aligned-cutoff directional construction.
// Entries can be sparse. Their magnitudes must be below 2^47.
function check(points, depth, sign) {
  function requireThat(ok, details) {
    if (!ok) throw Error(JSON.stringify(details));
  }
  const abs = Math.abs;
  const mod = (x,q) => x - q * Math.floor(x/q);
  const bit = (x,q) => mod(Math.floor(x/q),2);
  function low(x) {
    let p = 1;
    while (x % 2 === 0) { x /= 2; p *= 2; }
    return p;
  }
  const N = points.reduce((m,x) => Math.max(m,abs(x)),1);
  requireThat(N < 2**47 && points.every(Number.isSafeInteger), "range");
  requireThat(Number.isInteger(depth) && depth >= 0 && depth <= 46, "depth");
  requireThat(new Set(points).size === points.length, "duplicates");
  // Each bound is a power of two. A value of 2^50 can stand in for
  // any larger power, since it dominates the box and is zero modulo
  // every 2q used to compare distinct entries.
  const M = [2], Q = [], cap = 2**50;
  for (let i=0; ; ++i) {
    const q = Math.max(2**depth, 4*M[i]);
    Q.push(q);
    if (M[i] > 2*N) {
      Q.push(q);
      M.push(M[i]);
      break;
    }
    M.push(Math.min(cap,4*M[i]*16**Math.min(q,13)));
  }
  const memo = new Map(), radii = new Map();
  const outward = (i,q,r) => sign(q,r) === (i%2 ? -1 : 1);
  function included(i,x) {
    if (Number(x<0) !== i%2) return false;
    return abs(x) <= 5*M[i] || abs(x) <= cutoff(i,mod(x,Q[i]));
  }
  function old(i,q,r) {
    const z = 2*r < q ? r : r-q;
    if (abs(z) <= M[i]) {
      for (let j=0; j<i; ++j) if (included(j,z)) return z;
    }
    return null;
  }
  function cutoff(i,r) {
    const key = i + "/" + r;
    if (radii.has(key)) return radii.get(key);
    // Complement of rank in the binary ordering of the Q leaves.
    let e = 0;
    for (let q=1; q<Q[i] && e<13; q*=2) {
      e = 2*e + Number(bit(r,q) === pref(i,q,mod(r,q)));
    }
    const P = Math.min(cap,M[i]*16**Math.min(13,e+1));
    const z = old(i,Q[i],r) ?? 0;
    const H = P + (i%2 ? -z : z);
    radii.set(key,H);
    return H;
  }
  function pref(i,q,r) {
    const key = i + "/" + q + "/" + r;
    if (memo.has(key)) return memo.get(key);
    let p;
    if (q < Q[i]) {
      const j = Q.findIndex(v => q < v);
      p = j === 0 ? i%2 :
          pref(j-1,q,r) ^ ((i-j)%2) ^ Number(outward(j-1,q,r));
    } else if (outward(i,q,r)) {
      const H = cutoff(i,mod(r,Q[i]));
      const far = i%2 ? -H+mod(r+H,q) : H-mod(H-r,q);
      p = bit(far,q);
    } else {
      const z = old(i,q,r);
      p = z === null ? i%2 : bit(z,q);
    }
    memo.set(key,p);
    return p;
  }
  const times = new Map(points.map(x => [x,Q.findIndex((_,i) => included(i,x))]));
  const order = points.slice().sort((x,y) => {
    const i = times.get(x), j = times.get(y);
    if (i !== j) return i-j;
    if (x === y) return 0;
    const q = low(x-y);
    return bit(x,q) === pref(i,q,mod(x,q)) ? -1 : 1;
  });
  const rank = new Map(order.map((x,i) => [x,i]));
  let total = 0, positive = 0, negative = 0;
  for (const a of points) for (const b of points) {
    if (a === b) continue;
    const h=b-a, c=b+h, d=c+h, e=d+h;
    if (!rank.has(c) || !rank.has(d)) continue;
    if (a<b) ++total;
    if (!(rank.get(a)<rank.get(b) && rank.get(b)<rank.get(c) &&
          rank.get(c)<rank.get(d))) continue;
    const q=low(h), r=mod(a,q), i=times.get(b);
    requireThat(q>=Q[i] && q<Q[i+1] && q!==abs(h), ["gap",a,b,c,d]);
    requireThat(sign(q,r)===Math.sign(h), ["direction",a,b,c,d]);
    requireThat(times.get(c)>i, ["overlap",a,b,c,d]);
    requireThat(!rank.has(e) || rank.get(e)<rank.get(d), ["five",a,b,c,d,e]);
    if (a<b) ++positive; else ++negative;
  }
  return {size:points.length,total,positive,negative};
}

function tests(report) {
  const dense = Array.from({length:2049},(_,i)=>i-1024);
  // First negative stage has Q = 2^37. Probe residues near its last
  // ranks as well as the origin, so the test sees the second activation.
  const sparse = [];
  for (const r of [0,-8,-8-2**36,-8-2**35,-8-2**34]) {
    for (let i=-120; i<=120; ++i) sparse.push(i*2**37+r);
  }
  const signs = [()=>-1, ()=>1, (q,r)=>(Math.log2(q)+r)%2 ? 1 : -1];
  for (const f of signs) {
    report(check(dense,0,f));
    report(check(sparse,0,f));
  }
}

tests(x => console.log(x));
