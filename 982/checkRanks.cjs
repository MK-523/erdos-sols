"use strict";
function choose2(n) { return (n*(n-1))/2; }
function ties(b,a) { const q=Math.floor(b/a); return q*b-a*choose2(q+1); }
function rev(b,a,c) { return Math.max(0,b+1-a-c); }

// Occupied rank pairs of two consecutive rows. Row labels and column
// labels are in increasing distance order. Each pair can occur only once.
function matrices(b,a,c,extra) {
  const ta=ties(b,a),tc=ties(b,c), inv0=rev(b,a,c);
  const cols=Array(c).fill(0), rows=[], out=[];
  const choices=Array.from({length:c+1},()=>[]);
  for(let m=1;m<(1<<c);m++){
    let q=[];
    for(let i=0;i<c;i++) if((m>>i)&1) q.push(i);
    choices[q.length].push(q);
  }
  function visit(m,left,rc,cc,inv,missing){
    if(left<m || left<missing || left>m*c) return;
    const lowerR=rc+(m?ties(left,m):0);
    const cross=Array(c).fill(0);
    let later=0,forced=0;
    for(let j=c-1;j>=0;j--){
      cross[j]=later;
      if(!cols[j]) forced+=later;
      later+=cols[j];
    }
    if(lowerR-ta+Math.max(0,cc-tc)+Math.max(0,inv+forced-inv0)>extra) return;
    if(m===0){
      if(left!==0 || missing!==0) return;
      const degree=rows.map(l=>l.length);
      const R=rc-ta, C=cc-tc, E=inv-inv0;
      if(Math.min(R,C,E)<0) throw Error("charge");
      out.push({rows:rows.slice(),deg:degree,cols:cols.slice(),R,C,E});
      return;
    }
    const max=Math.min(c,left-m+1);
    for(let k=1;k<=max;k++){
      if(rc+choose2(k)+(m>1?ties(left-k,m-1):0)>ta+extra) continue;
      for(const list of choices[k]){
        let ni=inv,nc=cc,absent=missing;
        for(const j of list){ni+=cross[j];nc+=cols[j];if(!cols[j]) absent--;}
        if(ni>inv0+extra||nc>tc+extra||absent>left-k) continue;
        for(const j of list) cols[j]++;
        rows.push(list);
        visit(m-1,left-k,rc+choose2(k),nc,ni,absent);
        rows.pop();
        for(const j of list) cols[j]--;
      }
    }
  }
  visit(a,b,0,0,0,c);
  return out;
}

function compatible(A) {
  const b=A[0].length, pred=Array(b).fill(0);
  for(let i=0;i<b;i++) for(let j=i+1;j<b;j++){
    let dir=0, last=Math.sign(A[0][i]-A[0][j]), changes=0;
    for(let t=1;t<A.length;t++){
      const cur=Math.sign(A[t][i]-A[t][j]);
      if(!cur&&!last) return false;
      if(last!==cur){
        const sign=Math.sign(last-cur);
        if(dir && dir!==sign) return false;
        dir=sign;
        changes++;
        if(changes>2) return false;
      }
      last=cur;
    }
    // If i goes from farther to closer than j, i precedes j.
    if(dir>0) pred[j]|=1<<i;
    if(dir<0) pred[i]|=1<<j;
  }
  let active=(1<<b)-1;
  while(active) {
    let old=active;
    for(let i=0;i<b;i++) if(!(pred[i]&active)) active&=~(1<<i);
    if(old===active) return false;
  }
  return true;
}

function begin(b,a,c,extra) {
  return matrices(b,a,c,extra).map(M=>{
    const X=[], Y=[];
    M.rows.forEach((cols,i)=>cols.forEach(j=>{X.push(i);Y.push(j);}));
    return {A:[X,Y],cost:M.R+M.C+M.E,vertex:[M.R,M.C],edge:[M.E]};
  });
}

function extend(states,b,a,c,cap,extra,front=false){
  const byDegree=new Map();
  for(const M of matrices(b,a,c,extra)) {
    const key=M.deg.join(",");
    if(!byDegree.has(key)) byDegree.set(key,[]);
    byDegree.get(key).push(M);
  }
  const out=[];
  for(const st of states){
    const A=front?st.A.slice().reverse():st.A;
    const X=A[A.length-2], Y=A[A.length-1];
    const groups=Array.from({length:a},()=>[]);
    for(let i=0;i<b;i++) groups[Y[i]].push(i);
    for(const group of groups) group.sort((i,j)=>X[j]-X[i]);
    const key=groups.map(g=>g.length).join(",");
    for(const M of byDegree.get(key)||[]){
      const cost=st.cost+M.C+M.E;
      if(cost>cap) continue;
      const Z=Array(b);
      groups.forEach((g,i)=>g.forEach((u,k)=>Z[u]=M.rows[i][k]));
      const result=front?[Z,...st.A]:[...st.A,Z];
      if(!compatible(result)) continue;
      out.push({A:result,cost,
        vertex:front?[M.C,...st.vertex]:[...st.vertex,M.C],
        edge:front?[M.E,...st.edge]:[...st.edge,M.E]});
    }
  }
  return out;
}

function check(test) { if(!test) throw Error("Unexpected rank certificate"); }

let A=begin(13,5,6,1);
A=extend(A,13,6,7,1,1);
A=extend(A,13,7,8,1,1);
check(A.length===28 && A.every(t=>t.cost-t.vertex[0]>=1));

check(begin(15,5,6,1).length===0);

let B=begin(14,5,6,3);
B=extend(B,14,6,7,3,3);
B=extend(B,14,7,8,3,3);
check(B.length===20);
B=extend(B,14,5,7,3,3,true);
check(B.length===6);
B=extend(B,14,7,8,3,3,true);
check(B.length===2);
check(B.every(t=>t.cost===3 &&
                 t.edge.every(e=>e===0) &&
                 t.vertex.join(",")==="0,1,0,1,1,0"));
// At the center the least rank cannot occur at either outside endpoint.
// If the comparison with j decreases, i must precede j, and conversely.
for (const {A} of B) {
  for (let i=0; i<14; i++) if (A[2][i]===0) {
    let before=false, after=false;
    for (let j=0; j<14; j++) for (let t=1; t<A.length; t++) {
      const old=Math.sign(A[t-1][i]-A[t-1][j]);
      const next=Math.sign(A[t][i]-A[t][j]);
      if (old>next) after=true;
      if (old<next) before=true;
    }
    check(before && after);
  }
}
console.log("Rank chains and endpoint exclusions verified",A.length,0,B.length);
