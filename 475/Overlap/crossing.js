// Tests for the last corollary of Crossing.md. No dependencies.
"use strict";
const sum = xs => xs.reduce((a,b)=>a+b,0);
const counts = {oneLarge:0, bothLarge:0, extraNegative:0, negativeMark:0};
function check(P, m, s, D, d, e) {
  const U = P.concat(-D,-d,e?[-e]:[]);
  const both = d>m;
  const fail = () => { throw Error(JSON.stringify({U,m,s})); };
  function order(xs, z, F) {
    if (!xs.length) return [];
    for (const a of xs) {
      if (F.has(z+a)) continue;
      const tail = order(xs.filter(t=>t!==a),z+a,F);
      if (tail) return [a,...tail];
    }
    return null;
  }
  function heights(w) {
    const v=[0];
    for(const x of w) v.push(v[v.length-1]+x);
    return v;
  }
  const rest=P.slice();
  function take(B,bans) {
    const A=[];
    while (sum(A)<B-m || bans.has(sum(A))) {
      if(!rest.length)fail();
      A.push(rest.shift());
    }
    if (A.length===2 && A.every(x=>bans.has(x))) A.push(rest.shift());
    return order(A,0,bans) || fail();
  }
  const C=both ? take(d,new Set([s])) : [];
  const beta=d-sum(C);
  const Q=heights(C).map(x=>s-x);
  const A=take(D,new Set([...Q,s+beta]));
  const alpha=D-sum(A);
  const F=new Set([...heights(A),...Q]);
  if(F.has(-alpha)||F.has(s+beta)||alpha<=0||alpha>m||beta<=0||beta>m) fail();
  const prefix=[];
  let z=-alpha;
  if(e) {
    while(z-e < -m) {
      const i=rest.findIndex(x=>!F.has(z+x));
      if(i===-1)fail();
      const [x]=rest.splice(i,1);
      prefix.push(x);
      z+=x;
    }
    prefix.push(-e);
    z-=e;
  }
  const mid=order(rest,z,F);
  if(!mid)fail();
  const w=A.concat(-D,prefix,mid,-d,C.reverse()), V=heights(w);
  if(sum(w)!==s || V.some(v=>v< -m||v>m+s) ||
      new Set(V).size!==V.length || w.slice().sort().join()!==U.sort().join())fail();
  counts[both?'bothLarge':'oneLarge']++;
  if(e)counts.extraNegative++;
  if(Math.min(...F)<0)counts.negativeMark++;
}

// All p positives are multiples of 4. An additional negative of odd
// magnitude leaves the core free. Choose both guard magnitudes so the
// full set has the requested total.
for(let p=8;p<=28;p++) {
  const P=Array.from({length:p},(_,i)=>4*(p-i));
  const m=12*p;
  for(const e of [0,1,m-1,m+1,2*m+1])
    for(let s=1;s<=sum(P);s++) {
      if(e>m+s)continue;
      const N=sum(P)-e-s;
      for(const D of new Set([m+1,m+s,Math.floor(N/2),N-1,N-m,N-s])) {
        const d=N-D;
        if(D<=m || D>m+s || d<=0 || d>m+s || D===d || D===e || d===e)continue;
        check(P,m,s,D,d,e);
      }
    }
}
console.log(counts);
