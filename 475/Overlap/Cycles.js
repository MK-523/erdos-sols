"use strict";
// A word is an array of signed steps. All indexing is by occurrence.
const rev=A=>[...A].reverse();
const neg=A=>A.map(x=>-x);
const sum=A=>A.reduce((x,y)=>x+y,0);
function heights(W) {
  const V=[0];
  for(const x of W)V.push(V.at(-1)+x);
  return V;
}
function demand(c,msg) { if(!c)throw Error(msg); }
function labels(A,B) {
  const key=W=>[...W].sort((a,b)=>a-b).join();
  demand(key(A)===key(B)&&new Set(A).size===A.length,"wrong labels");
}
function inspect(C) {
  const V=heights(C);
  demand(V.pop()===0 && Math.min(...V)===0 && new Set(V).size===V.length,"bad cycle");
  const d=Math.min(...V.slice(1)), h=Math.max(...V);
  return {d,h,i:V.indexOf(d)};
}
// Z is minimal zero-sum. Give a chosen unit step positive orientation.
function base(Z) {
  const R=Z.includes(1)?[...Z]:neg(Z);
  demand(R.includes(1),"unit required");
  const N=-Math.min(...R), h=Math.max(...R)+N-1;
  R.splice(R.indexOf(1),1);
  const C=[1];
  let z=1;
  while(R.length) {
    let i=R.findIndex(x=>z<N ? x>0 : x<0);
    if(i<0)i=0;
    const [x]=R.splice(i,1);
    C.push(x);z+=x;
  }
  const result=Z.includes(1)?C:neg(rev(C));
  const data=inspect(result);
  demand(data.h<=h&&data.d===1,"base");
  labels(Z,result);
  return result;
}
// T is increasing, E is increasing, m=max(T).
function extend(C,T,E) {
  const {h,d,i}=inspect(C);
  const m=T.at(-1),s=sum(E),c=m+1;
  demand(T.length>0 && T[0]>h && T.slice(1).every((x,j)=>x-T[j]>=d),"spacing");
  demand(E.at(-1)<=m&&E.at(-1)>d,"extras");
  let P=C.slice(0,i),Q=neg(rev(C.slice(i)));
  if(T.length%2) [P,Q]=[Q,P];
  for(const x of T)[P,Q]=[[x,...rev(Q),-x],P];
  const W=[...rev(P),...E,...neg(rev(Q))];
  labels(W,[...C,...T,...neg(T),...E]);
  const V=heights(W);
  demand(new Set(V).size===V.length&&Math.min(...V)===-m&&
         Math.max(...V)<=m+s&&V.at(-1)===s,"integer order");
  const A=[c,...W,-c-s];
  const out=inspect(A);
  demand(out.d===1 && out.h<=2*m+s+1,"new cycle");
  return A;
}
function checkMod(C,p) {
  const red=x=>(x%p+p)%p;
  const R=C.map(red), V=heights(C).slice(1).map(red);
  demand(!R.includes(0)&&new Set(R).size===R.length&&new Set(V).size===V.length,
         "modular cycle");
}
function nextPrime(y) {
  for(let a=y;;a++) {
    let prime=true;
    for(let b=2;b*b<=a;b++)if(a%b===0){prime=false;break;}
    if(prime)return a;
  }
}
function minimal(Z) {
  const S=new Set([0]);
  for(const x of Z.slice(1)) {
    for(const y of [...S]) {
      if(x+y===0)return false;
      S.add(x+y);
    }
  }
  return true; // Called only on zero-total sets.
}
let bases=0,cycles=0,stages=0;
function run(C) {
  const {h,d}=inspect(C);
  const E=[h+1,h+3];
  for(let mask=1;mask<64;mask++) {
    const T=Array.from({length:6},(_,j)=>h+4+j*d).filter((x,j)=>mask&(1<<j));
    let A=extend(C,T,E);cycles++;
    for(let q=0;q<3;q++) {
      const u=inspect(A).h;
      A=extend(A,[u+2,u+3,u+5],[u+1,u+4]);
      stages++;
    }
    const p=nextPrime(Math.max(inspect(A).h,Math.max(...A)-Math.min(...A))+1);
    checkMod(A,p);
  }
}
const L=Array.from({length:16},(_,i)=>i<8?i-8:i-7);
for(let mask=1;mask<2**16;mask++) {
  const Z=L.filter((x,i)=>mask&(1<<i));
  if(sum(Z)!==0||!Z.some(x=>Math.abs(x)===1)||!minimal(Z))continue;
  bases++;run(base(Z));
}
// Also start from cycles whose bottom gap is larger than one.
for(let i=2;i<=24;i++) run([i,i+1,-(2*i+1)]);
console.log({bases,cycles,stages});
