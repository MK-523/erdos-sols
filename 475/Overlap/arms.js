"use strict";
// Run with node arms.js. The JSON contains witnesses, so no search is required.
const seeds = {...require("./seed-arms.json"), ...require("./more-arms.json")};
// [a, k, r, first m, alternating low and high offset entries of Z]
const rows = [
  [3,8,3,8,[3,10,9,12,6,17,7,16,8,13,-3,11,12,14,2,15]],
  [4,4,1,7,[4,9,5,8,6,7,-1,6]],
  [5,5,1,9,[5,10,7,11,3,9,-1,8,6,7]],
  [6,6,2,11,[6,9,5,12,7,13,2,11,9,10,-2,8]],
  [7,7,2,13,[7,11,6,13,10,12,-2,10,2,15,4,14,8,9]],
  [8,8,2,15,[8,11,2,16,5,17,4,12,7,14,-2,13,11,15,9,10]],
  [9,9,5,17,[9,12,2,19,5,18,3,15,7,14,10,16,15,17,8,13,-5,11]],
  [10,10,4,19,[10,13,2,15,-4,16,7,21,3,20,4,19,15,17,9,14,8,18,11,12]]
];
const short = [
  [-5,1,2,-1,5,3,-6,4,-2],
  [-6,1,2,-1,3,6,-7,4,5,-4,-2],
  [-7,1,2,-1,3,4,5,-2,-8,6,-4,7,-5]
];
const range = (l,h) => Array.from({length:h-l+1},(_,i)=>i+l);
const diff = V => V.slice(1).map((x,i)=>x-V[i]);
const rev = V => [...V].reverse();
function assert(c, msg) { if (!c) throw Error(msg); }
function same(A,B) {
  const key = a => [...a].sort((x,y)=>x-y).join();
  assert(key(A)===key(B), JSON.stringify([A,B]));
}
function template([a,k,r,m0,Z]) {
  const t = 2*k+2-a, e = k+2-2*a;
  assert(a>=3 && m0>=2*a-1 && m0>=r+1 && r>=1 &&
    r+1<=k+1 && k-r>=2 && k-r!==r+1, "parameters");
  assert(Z.length===2*k && Z[0]===a && Z[2*k-1]===t, "endpoints");
  const L=Z.filter((_,i)=>i%2===0), H=Z.filter((_,i)=>i%2===1);
  same(L,[-r,k+r+1,...range(2,k+1).filter(x=>x!==r+1 && x!==k-r)]);
  same(H,range(k+2,2*k+1));
  const offsets=diff(Z).map((x,i)=>i%2===0 ? x : -x);
  same([...offsets,e],[2-a,...range(1,2*k).filter(x=>x!==t)]);
}
function labels(a,m) {
  const b=m+2-a;
  return range(1,m).flatMap(x=>x===a||x===b ? [x] : [x,-x]).concat(-m-1);
}
function word(a,m,W) {
  same(W,labels(a,m));
  let v=0;
  const V=new Set([0]);
  for(const x of W) {
    v+=x;
    assert(v>=-m && v<=m+1 && !V.has(v), "vertex");
    V.add(v);
  }
  assert(v===1,"endpoint");
}
function arms([a,k,r],m,[A,B]) {
  const b=m+2-a;
  assert(A[0]===a && B[0]===b,"first");
  for(const V of [A,B]) {
    assert(new Set(V).size===V.length,"duplicate");
    for(const v of V) assert(v===-r || (2<=v && v<=m+1 && v!==r+1),"range");
  }
  assert(A.at(-1)+B.at(-1)===m+2,"bridge");
  word(a,m,[a,...diff(A),-m-1,...rev(diff(B)),b]);
}
function extend([a,k,r,m0,Z],m,[A,B]) {
  const P=Z.map((x,i)=>i%2 ? m+x : x);
  return [P.concat(A.map(x=>x+k)),rev(P).concat(B.map(x=>x+k))];
}
function uniform(a) {
  if(a<9) return rows.find(row=>row[0]===a);
  const t=Math.floor(a/2);
  let L,r;
  if(a%2===0) {
    r=t-1;
    L=[a,a+1,...range(2,t-1),3*t,1-t,...range(t+2,a-1)];
  } else {
    const J=Math.floor(t/2);
    r=2*J-1;
    L=[a,3,a-2];
    for(let i=2;i<=J;i++) L.push(2*i===t?3*t+1:2*i+1,2*i-2);
    L.push(-r);
    if(t%2===0) {
      for(let j=0;j<J;j++) {
        L.push(t+4+2*j);
        if(j<J-1) L.push(t+1+2*j);
      }
    } else if(t===5) L.push(12,15,6,7,10);
    else if(t===7) L.push(14,21,8,9,16,11,12);
    else {
      const delta=[3,2*t-3,-3,-1];
      const tail=t%4===1?[3,-1,3,-7,-3]:[1,1,3,-7,3,-5,-3];
      while(delta.length<t-tail.length) delta.push(1,1,1,-7);
      L.push(...delta.concat(tail).map((x,j)=>t+2+j+x));
    }
  }
  const H=range(a+2,2*a+1).reverse();
  if(a%2===1) [H[0],H[1]]=[H[1],H[0]];
  return [a,a,r,2*a-1,L.flatMap((x,i)=>[x,H[i]])];
}
for(let a=9;a<=1000;a++) template(uniform(a));
for(let a=11;a<=20;a++) rows.push(uniform(a));
let count=0, extended=0;
short.forEach((W,i)=>word(3,i+5,W));
for(const row of rows) {
  template(row);
  const [a,k,r,m0]=row;
  for(let m=m0;m<m0+2*k;m++) {
    let AB=seeds[[a,m].join()];
    arms(row,m,AB); count++;
    for(let j=0;j<8;j++) {
      AB=extend(row,m+2*k*j,AB);
      arms(row,m+2*k*(j+1),AB); extended++;
    }
  }
}
assert(count===Object.keys(seeds).length,"seed count");
console.log({count,extended,short:short.length});
