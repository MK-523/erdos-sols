"use strict";
// B is a signed list using each base magnitude once. X and E are increasing.
const rev = A => [...A].reverse();
function sum(A) { return A.reduce((a,b)=>a+b,0); }
function split(n,t) {
  const L=2*t-1;
  if(n<=L) return [n];
  const q=Math.floor((n-2*t)/L);
  for(let k=L; k>=t; k-=2) {
    const p=n-q*L-k;
    if(p>=t-1 && p<=L) return [p,...Array(q).fill(L),k];
  }
  throw Error("block sizes");
}
function build(B,X,E,t) {
  const [p,...blocks]=split(X.length,t);
  const W=rev(X.slice(0,p)).map((x,i)=>i%2 ? -x : x);
  let P=[...W,...(p%2 ? rev(B) : B),...rev(W).map(x=>-x)], Q=B;
  let used=p;
  for(const k of blocks) {
    const Y=X.slice(used,used+k);
    const l=(k-1)/2;
    const sigma=[];
    for(let i=0;i<l;i++) sigma.push(i,i+l+1);
    sigma.push(l);
    const A=[Y[0],...rev(Q),-Y[l]];
    for(let i=1;i<k;i++) A.push(Y[sigma[i]],-Y[sigma[i-1]]);
    [P,Q]=[A,P];
    used+=k;
  }
  return [...rev(P),...E,...rev(Q).map(x=>-x)];
}
const stats={progression:0, irregular:0, base:0};
function test(B,X,E,t,kind) {
  const T=[...B.map(Math.abs),...X];
  const m=Math.max(...T,...E), s=sum(E);
  const target=new Set([...T,...T.map(x=>-x),...E]);
  const word=build(B,X,E,t);
  let z=0;
  const V=new Set([0]);
  for(const x of word) {
    z+=x;
    if(!target.delete(x)||z< -m||z>m+s||V.has(z))
      throw Error(JSON.stringify({B,X,E,t,x,z,word}));
    V.add(z);
  }
  if(z!==s||target.size) throw Error("wrong labels");
  stats[kind]++;
}
for(let d=1; d<=30; d++) for(let c=1; c<=12; c++) {
  const t=Math.ceil(d/c);
  for(let n=0; n<=8*t+3; n++) for(let gap of [1,2,c+2,2*c+3]) {
    const X=Array.from({length:n},(_,i)=>d+gap+c*i);
    let s=d+1;
    while(X.includes(s))s++;
    test([d],X,[s],t,"progression");
    const B=[d+6,-1,-2,-3];
    if(d>=3) {
      const Y=X.map(x=>x+6);
      test(B,Y,[4,5,d+5],t,"base");
    }
  }
}
// All binary patterns of 12 successive gaps. Here (t-1)b < d <= ta.
for(let t=2;t<=9;t++) {
  const a=t+1,b=t+2,d=t*a;
  for(let mask=0;mask<4096;mask++) {
    let X=[d+a];
    for(let i=0;i<12;i++) X.push(X[X.length-1]+((mask>>i)&1 ? a : b));
    test([d],X,[d+1],t,"irregular");
  }
}
console.log(stats);
