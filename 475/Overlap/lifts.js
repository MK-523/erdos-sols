"use strict";
function zigzag(U,s) {
  if(!U.includes(s) || !U.every(x=>x===s || U.includes(-x)))return null;
  const T=U.filter(x=>x>0 && x!==s).sort((a,b)=>b-a);
  if(T.length===0)return [s];
  const W=T.map((x,i)=>i%2?-x:x);
  const minus=W.map(x=>-x),tail=W.slice(1).reverse(),M=T[0];
  const v=[0];
  for(const x of W)v.push(v[v.length-1]+x);
  const d=sum(W);
  if(!v.includes(d-s))return minus.concat(s,M,tail);
  if(T.length>1 && !v.includes(d+s))return minus.concat(M,s,tail);
  return null;
}
// No external dependencies. Enumerate nonempty zero-total sets up to scaling.
// Count the sets reached by the listed sufficient conditions alone.
const sum = a => a.reduce((x,y)=>x+y, 0);

function minima(A) {
  const n=1<<A.length, z=[];
  const sums=new Int32Array(n), has=new Uint8Array(n);
  for(let v=1;v<n;v++) {
    const i=31-Math.clz32(v&-v);
    sums[v]=sums[v&(v-1)]+A[i];
    for(let b=v; b && !has[v]; b&=b-1) has[v]=has[v^(b&-b)];
    if(sums[v]===0 && !has[v]) {
      z.push(v);
      has[v]=1;
    }
  }
  return z;
}

function check(U,m,s) {
  const pos=U.filter(x=>x>0), neg=U.length-pos.length;
  if(!s || sum(U)!==s || U.some(x=>!x || x< -m-s || x>m)) throw Error('bad lift');
  const w=zigzag(U,s);
  if(w) {
    let v=[0];
    for(const x of w)v.push(v[v.length-1]+x);
    if(new Set(v).size!==U.length+1||v.some(x=>x< -m||x>m+s)||
        [...w].sort((a,b)=>a-b).join()!==U.join())throw Error("bad zigzag");
    return 'zigzag';
  }
  if(U.every(x=>x>0 || U.includes(-x))) {
    const E=U.filter(x=>x>0 && !U.includes(-x));
    const T=U.filter(x=>x>0 && U.includes(-x));
    if(T.length && (s>Math.max(...T) || [T[0],T[1]-T[0]].some((d,j)=>
       d<Math.max(...E) && T.slice(j+2).every((x,i)=>x-T[j+i]>=d))))return 'extras';
  }
  const Z=minima(U);
  if(!Z.length) return 'free';
  if(Z.reduce((x,y)=>x&y)) return 'common';
  const col=U.map((_,i)=>Z.map(v=>(v>>i)&1).join(''));
  let covered=0;
  for(let i=0;i<U.length;i++)for(let j=i+1;j<U.length;j++)
    if(col[i]===col[j]) covered|=(1<<i)|(1<<j);
  if(Z.every(v=>v&covered)) return 'linked';
  for(let i=0;i<U.length;i++)for(let j=i+1;j<U.length;j++) {
    if(!Z.every(v=>v&((1<<i)|(1<<j)))) continue;
    const a=Math.min(U[i],U[j]),b=Math.max(U[i],U[j]);
    if(a===s || b===s) return 'total';
    if(a < -m) continue;
    if(b<0) return 'twoNegative';
    if(a<0 && pos.length>=5 && neg>=4) return 'mixed';
    if(a>0 && pos.length>=10 && neg>=6) return 'twoPositive';
  }
  return null;
}

function lifts(A,p) {
  const out=[];
  if(A.every(x=>A.includes(p-x))) return out;
  // Negating a scaling only negates the lift and exchanges the two extremes.
  for(let g=1;2*g<p;g++) {
    const V=A.map(x=>g*x%p).sort((a,b)=>a-b);
    const r=sum(V)/p;
    let L=V.map((x,i)=>i<V.length-r ? x : x-p);
    if(Math.max(...L)===-Math.min(...L))continue;
    const flip=Math.max(...L)>-Math.min(...L);
    if(flip) L=L.map(x=>-x);
    const c=Math.max(...L), d=-Math.min(...L);
    if(!Number.isInteger(r)||sum(L)||c+d>=p||c<2) throw Error('bad cut');
    const U=L.filter(x=>x!==c && x!==-d).sort((a,b)=>a-b);
    out.push({U,m:c-1,s:d-c,g:flip?p-g:g});
  }
  if(!out.length) throw Error('missing nonsymmetric lift');
  return out;
}

function census(p) {
  const counts={}, left=[];
  // Enumerate sets with 1 and mark all their scalar images.
  const seen=new Set();
  for(let v=1;v<1<<(p-1);v+=2) {
    if(seen.has(v))continue;
    let A=[];
    for(let b=v;b;b&=b-1) A.push(32-Math.clz32(b&-b));
    if(sum(A)%p) continue;
    for(let g=1;g<p;g++) seen.add(sum(A.map(x=>1<<(g*x%p-1))));
    const options=lifts(A,p);
    verify(A,p,options[0]);
    let name=options.length?null:'symmetric';
    for(const {U,m,s} of options) {
      name=check(U,m,s);
      if(name)break;
    }
    if(!name)left.push(A);
    counts[name||'unclassified']=(counts[name||'unclassified']||0)+1;
  }
  return {p,sets:seen.size,orbits:sum(Object.values(counts)),counts,first:left[0]};
}
// Independently look for a witness on the first nonsymmetric lift.
// No deletion of equivalent branches. Each extension is checked in the band.
function witness({U,m,s}) {
  const V=new Set([0]), w=[];
  function dfs(z) {
    if(w.length===U.length)return z===s;
    for(const a of U) {
      const y=z+a;
      if(w.includes(a)||y< -m||y>m+s||V.has(y)||
        (y===s && w.length+1<U.length))continue;
      w.push(a);V.add(y);
      if(dfs(y))return true;
      w.pop();V.delete(y);
    }
    return false;
  }
  if(!dfs(0)) throw Error('failed lift '+JSON.stringify({U,m,s}));
  return w;
}
function verify(A,p,lift) {
  let w;
  if(lift) {
    const {m,s,g}=lift;
    w=[m+1,...witness(lift),-m-1-s];
    const expected=A.map(a=>a*g%p).sort((x,y)=>x-y);
    const residues=w.map(a=>(a+p)%p).sort((x,y)=>x-y);
    if(expected.join()!==residues.join())throw Error('multiplier mismatch');
  } else {
    const T=A.filter(x=>2*x<p).reverse();
    const M=T.shift(), W=T.map((x,i)=>i%2?-x:x);
    w=[...W,-M,...W.reverse().map(x=>-x),M];
    if(w.map(a=>(a+p)%p).sort((x,y)=>x-y).join()!==A.join())
      throw Error('symmetric mismatch');
  }
  let v=0;
  const seen=new Set();
  for(const a of w) {
    v=(v+a+p)%p;
    if(seen.has(v))throw Error('repeated residue');
    seen.add(v);
  }
  if(v!==0||seen.size!==A.length)throw Error('not a simple cycle');
}

for(const p of [3,5,7,11,13,17,19,23])console.log(census(p));
