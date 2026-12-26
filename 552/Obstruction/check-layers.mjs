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
  function factor(blocks,h) {
    // Cyclic factorization, with the V-pairs forming round zero.
    const n=2*blocks.length-1;
    const labels=[blocks[0][1]], inf=blocks[0][0], pi=[];
    for (let i=1;i<blocks.length;i++) {
      labels[i]=blocks[i][0]; labels[n-i]=blocks[i][1];
    }
    function pair(x,y) { pi[x]=y; pi[y]=x; }
    pair(inf,labels[h]);
    for (let i=1;i<blocks.length;i++) pair(labels[(h+i)%n], labels[(n+h-i)%n]);
    return pi;
  }
  const results = [];
  for (const q of [8,16,32,64]) {
    const {mul,inv,modulus} = field(q);
    const nonzero = Array.from({length:q-1},(_,i)=>i+1);
    const V = b => mul(b,inv[b^1]);
    const vb = pairs(nonzero.slice(1),V);
    const tb = pairs(nonzero,t=>inv[t]).flat();
    let graphs=0, starSquares=0, maxOrder=0,extended=0;
    const degrees = q<=32 ? Array.from({length:q/2-2},(_,i)=>4+2*i) : [4,32,62];
    for (const d of degrees) {
      const r=q-d, base=(q-1)*(d+1), blocks=vb.slice(0,d/2);
      const A=blocks.flat(), outside=nonzero.filter(a=>!A.includes(a));
      const L=Math.min(r,d-1), last=L*(q-1), high=last+(r<=d-2 ? d : 0);
      const rounds=Array.from({length:d-1},(_,h)=>factor(blocks,h));
      for (const b of A) {
        assert(rounds[0][b]===V(b),"special round");
        assert(new Set(rounds.map(p=>p[b])).size===d-1,"reused pair");
      }
      const pi=rounds[d-2];
      const index = new Int32Array(q);
      A.forEach((b,i)=>{index[b]=i});
      const id=(u,b)=>(q-1)*index[b]+u-1;
      const ideal=u=>(q-1)*d+u-1;
      const samples = q<=16 ? Array.from({length:high+1},(_,i)=>i) :
        [...new Set([0,1,q-1,q,q+d-1,(q-r/2)**2-base,(q-r/2)**2+d-base,
          ...Array.from({length:L},(_,h)=>h*(q-1)+1),last-1,last,last+1,high]
          .filter(i=>i>=0 && i<=high))];
      for (const offset of samples) {
        const m=offset>last ? d : 0;
        const h=Math.min(L-1,Math.floor((offset-m)/(q-1)));
        const j=offset-m-h*(q-1);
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
        for (let l=0;l<h;l++) {
          const a=outside[l], partner=rounds[l+1], start=base+j+m+l*(q-1);
          for (const b of A) for (const t of nonzero) {
            add(start+t-1,id(mul(a^b,inv[t]),b));
            if (b<partner[b]) remove(id(t,b),id(mul(b^partner[b],inv[t]),partner[b]));
          }
        }
        if (offset>=q+d) ++extended;
        const seen=new Int32Array(N);
        const row=g.map(e=>Array.from(e));
        for (let x=0;x<N;++x) {
          assert(g[x].size===d,"degree");
          for (const y of g[x]) {
            assert(x!==y && g[y].has(x),"simple undirected");
            for (let i=0;i<d;i++) {
              const z=row[y][i];
              if (z===x) continue;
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
    results.push({q,modulus,graphs,starSquares,maxOrder,extended});
  }
  return results;
}

console.log(JSON.stringify(checkIntervals(), null, 2));
