// Node.js, no external packages. Check the constructive proof of Total.md.
"use strict";
const counts = {};
function assert(test, state) {
  if (!test) throw Error(JSON.stringify(state));
}
const total = A => A.reduce((a,b) => a+b, 0);
function proof(W, m, s) {
  const P = W.filter(x=>x>0).sort((a,b)=>b-a);
  const N = W.filter(x=>x<0).map(x=>-x).sort((a,b)=>b-a);
  const [x] = P, [B,d] = N, H=x+s;
  const p=P.length, q=N.length, Q=total(N);
  const state={W,m,s}, order=[];
  let label, mark, h=0;
  function step(a) {
    order.push(a);
    h+=a;
    if(order.length===1) mark=a;
    assert(h!==0 && (order.length===1 || h!==mark) && h>=-m && h<=m+s,
           {state,order,h});
    const A=a>0?P:N;
    if(a!==s) {
      const i=A.indexOf(Math.abs(a));
      assert(i>=0,{state,order,A});
      A.splice(i,1);
    }
  }
  function begin(a,name) { label=name; step(a); step(s); }
  function pos() {
    step(P.find(a=>h+a!==0 && h+a!==mark));
  }
  function finish(beta=0) {
    // Whenever a negative remains, use it directly if possible,
    // otherwise take positives until that negative fits.
    while(N.length>(beta?1:0)) {
      const b=N.find(z=>z!==beta);
      assert(h<0,{state,h,b,order});
      while(h<b-m) pos();
      step(-b);
    }
    while(P.length) pos();
    if(beta) step(-beta);
  }

  function mono(A) {
    let t=h;
    function find(path,rest) {
      if(!rest.length) return path;
      for(const a of rest) {
        if(t+a===0 || t+a===mark) continue;
        t+=a;
        const z=find([...path,a],rest.filter(v=>v!==a));
        if(z) return z;
        t-=a;
      }
    }
    const w=find([],A);
    assert(w,{state,order,A,h});
    return w;
  }
  function ascent() { for(const a of mono(P)) step(a); }
  function run() {
    if(N.filter(b=>b>m).length>=2) {
      begin(x,'two large');
      step(-N.find(b=>b>m && b!==H));
      if(h>0) {
        const c=N.find(b=>b>m);
        while(h<c-m) pos();
        step(-c);
      }
      return finish();
    }
    if(q>=3) {
      begin(x,B>m?'one large':'all ordinary');
      if(B>m) {
        if(B===H) step(-N.find(b=>b!==B && b!==s));
        step(-B);
        if(h<0) return finish();
      }
      const end=h-total(N);
      const beta=(end===0 || end===x)
        ? N.find(b=>s+b!==x && end+b!==x) : 0;
      assert(beta!==undefined,{state,h,order});
      const w=mono(N.filter(b=>b!==beta).map(b=>-b));
      for(const a of w) {step(a); if(h<0) break;}
      return finish(beta);
    }
    if(q===2) {
      if(B<=m) {
        begin(-N.find(b=>b!==s),'two ordinary');
        ascent(); step(-N[0]); return;
      }
      if(H-B===d && s+d===x) {
        begin(P[1],'equal join'); step(-B); ascent(); step(-d); return;
      }

      if(B===H && d===s) {
        if(p===2 || (p===3 && x===2*s)) {
          begin(P[1],'both negatives early'); step(-B); step(-s); ascent();
        } else {
          begin(P.find(v=>v!==x && v!==2*s),'changed first'); step(-B);
          ascent(); step(-s);
        }
        return;
      }
      begin(x,'two mixed');
      if(B===H) step(-d);
      step(-B);
      if(h<0) return finish();
      if(h===d) return finish(d);
      step(-d); return finish();
    }
    if(B===s) {
      begin(x,'sole negative equals total'); step(P[0]); step(-B);
    } else if(B===H) {
      begin(P[1],'sole negative equals H'); step(-B); ascent(); return;
    } else {
      begin(x,'sole negative'); step(-B);
    }
    finish();
  }
  run();
  let z=0;
  const v=[0,...order.map(a=>z+=a)];
  assert(!P.length && !N.length && z===s && new Set(v).size===W.length+2,
         {state,order,v});
  counts[label]=(counts[label]||0)+1;
}
function test(M) {
  const U=Array.from({length:2*M},(_,i)=>i<M?i+1:M-i-1);
  const n=1<<U.length, sums=new Int16Array(n), hasZero=new Uint8Array(n);
  for(let a=1;a<n;++a) {
    const i=31-Math.clz32(a&-a);
    sums[a]=sums[a&(a-1)]+U[i];
    let b=a;
    while(b && !hasZero[a]) {
      hasZero[a]=hasZero[a^(b&-b)];
      b&=b-1;
    }
    if(sums[a]!==0 || hasZero[a]) continue;
    hasZero[a]=1;
    const W=U.filter((x,j)=>a&(1<<j));
    for(let s=1;s<=M;++s) {
      if(W.includes(s)) continue;
      for(let m=Math.max(s, ...W, -Math.min(...W)-s);m<=M;++m) proof(W,m,s);
    }
  }
}
test(11);
console.log(counts, total(Object.values(counts)));
