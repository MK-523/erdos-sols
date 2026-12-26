// Finite checks of the regular incidence construction in Interval.md.
// Run with Node.js (no packages). Polynomial-basis arithmetic over GF(2).
function checkIntervals() {
  const assert = (ok, msg) => { if (!ok) throw Error(msg); };
  function field(q) {
    for (let modulus = q + 1; modulus < 2*q; modulus += 2) {
      function mul(a,b) {
        let v = 0;
        while (b) {
          if (b & 1) v ^= a;
          b >>= 1;
          a <<= 1;
          if (a >= q) a ^= modulus;
        }
        return v;
      }
      const inv = new Int32Array(q);
      for (let a = 1; a < q; a++)
        for (let b = 1; b < q; b++)
          if (mul(a,b) === 1) inv[a] = b;
      if (inv.slice(1).every(Boolean)) return {mul, inv, modulus};
    }
    throw Error("no field");
  }
  function pairs(values, partner) {
    return values.filter(b => b < partner(b)).map(b => [b,partner(b)]);
  }
  const results = [];
  for (const q of [8,16,32,64]) {
    const {mul,inv,modulus} = field(q);
    const nonzero = Array.from({length:q-1},(_,i)=>i+1);
    const V = b => mul(b,inv[b^1]);
    const vb = pairs(nonzero.slice(1),V);
    const tb = pairs(nonzero,t=>inv[t]).flat();
    let graphs=0, starSquares=0, maxOrder=0;
    const degrees = q<=32 ? Array.from({length:q/2-2},(_,i)=>4+2*i) : [4,32,62];
    for (const d of degrees) {
      const r=q-d, base=(q-1)*(d+1), blocks=vb.slice(0,d/2);
      const A=blocks.flat(), pi=[];
      blocks.forEach(([a],i)=>{
        const b=blocks[(i+1)%blocks.length][1];
        pi[a]=b; pi[b]=a;
      });
      for (const b of A) assert(pi[pi[b]]===b && pi[b]!==V(b) && pi[b]!==b,"partner");
      const index = new Int32Array(q);
      A.forEach((b,i)=>{index[b]=i});
      const id=(u,b)=>(q-1)*index[b]+u-1;
      const ideal=u=>(q-1)*d+u-1;
      const samples = q<=32 ? Array.from({length:q+d},(_,i)=>i) :
        [...new Set([0,1,q-1,q,q+d-1,(q-r/2)**2-base,(q-r/2)**2+d-base].filter(i=>i>=0 && i<q+d))];
      for (const offset of samples) {
        const m=offset<q ? 0 : d, j=offset-m;
        const T=tb.slice(0,j-(j%2));
        if (j%2) T.push(1);
        const N=base+offset;
        const g=Array.from({length:N},()=>new Set());
        function add(x,y) {
          assert(x!==y && !g[x].has(y) && !g[y].has(x),"repeat edge");
          g[x].add(y); g[y].add(x);
        }
        function remove(x,y) { assert(g[x].delete(y) && g[y].delete(x),"invalid deletion"); }
        for (const b of A) for (const u of nonzero) {
          const x=id(u,b);
          add(x,ideal(u));
          for (const h of A) if(h!==b) {
            const y=id(mul(b^h,inv[u]),h);
            if (x<y) add(x,y);
          }
        }
        if (m) for (const b of A) if (b<pi[b]) {
          const h=pi[b];
          for (const u of nonzero) {
            const v=mul(b^h,inv[u]);
            if (u<=d) {
              remove(id(u,b),id(v,h));
              add(base+j+index[b],id(u,b));
              add(base+j+index[h],id(v,h));
            }
          }
        }
        for (const [i,t] of T.entries()) for (const b of A) {
          const x=id(mul(b,inv[t]),b), y=id(mul(V(b),t),V(b));
          add(base+i,x);
          if(x<y) remove(x,y);
        }
        const seen=new Int32Array(N);
        for (let x=0;x<N;++x) {
          assert(g[x].size===d,"degree");
          for (const y of g[x]) {
            assert(x!==y && g[y].has(x),"simple undirected");
            for (const z of g[y]) if (z!==x) {
              assert(seen[z]!==x+1,"four-cycle");
              seen[z]=x+1;
            }
          }
        }
        ++graphs;
        if (N-d===(q-r/2)**2) ++starSquares;
        maxOrder=Math.max(maxOrder,N);
      }
    }
    results.push({q,modulus,graphs,starSquares,maxOrder});
  }
  return results;
}

console.log(JSON.stringify(checkIntervals(), null, 2));
