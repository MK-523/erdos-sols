'use strict';
// Alice stops Bob making a K4 through vertex 10 on K11.
// Number the ten spokes 45..54 and the remaining cells 0..44.
const rows = [];
const range = n => Array.from({length:n},(_,i)=>i);
const edge = (i,j) => i<j ? j*(j-1)/2+i : i*(i-1)/2+j;
const bit = i => 1n << BigInt(i);
const pairs = n => range(n).flatMap(j => range(j).map(i=>[i,j]));
const encode = xs => xs.reduce((m,x)=>m|bit(x),0n);
const identity = range(11);
const targets = [];
for(let k=2;k<6;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++)
  targets.push((1<<edge(i,j)) | (1<<edge(i,k)) | (1<<edge(j,k)) |
    ((1<<i|1<<j|1<<k)<<15));
function cells(m) {
  const ans=[];
  for(;m;m&=m-1)ans.push(31-Math.clz32(m&-m));
  return ans;
}

const memo=new Map();
function key(r,b){return r*2097152+b}
let visited=0;
function block(r,b){
  const id=key(r,b);
  if(memo.has(id))return memo.get(id);
  visited++;
  let m=0, g=new Int32Array(21);
  for(const t of targets)if(!(t&r)){
    const z=t&~b,free=cells(z);
    if(free.length<=1){memo.set(id,false);return false}
    m|=z;
    for(const i of free)g[i]+=1<<(6-free.length);
  }
  const replies=[];
  const order=cells(m).sort((a,b)=>g[b]-g[a]);
  for(const i of order) {
    const blue=b|1<<i;
    let y=-1;
    for(const j of order)if(i!==j&&block(r|1<<j,blue)){y=j;break}
    if(y<0){memo.set(id,false);return false}
    replies.push([i,y]);
  }
  memo.set(id,replies);
  return replies;
}
const translate = i => i<15 ? i : i+30;
const pushed=new Map();
function finish(r,b){
  const id=key(r,b);
  if(pushed.has(id))return pushed.get(id);
  const p=block(r,b);
  if(!p)throw Error('uncertified reduction');
  const j=rows.length;rows.push(null);pushed.set(id,j);
  const data=[encode([51,52,53,54,...cells(r).map(translate)]),
    encode(p.map(([x])=>translate(x))),p.length?1:0];
  for(const [x,y] of p)
    data.push(translate(x),...identity,translate(y),finish(r|1<<y,b|1<<x));
  rows[j]=data;
  return j;
}
const early=new Map();
function open(n,s,h){
  // Active leaves are 0,...,n-1. Bob owns the first s spokes and
  // possibly one edge between two such leaves.
  if(n===6)return finish(0,(((1<<s)-1)<<15)|h);
  const id=[n,s,h].join(',');
  if(early.has(id))return early.get(id);
  const j=rows.length;rows.push(null);early.set(id,j);
  const xs=pairs(n).filter(([a,b])=>!(h&&a===0&&b===1));
  const active=xs.map(([a,b])=>edge(a,b)).concat(range(n-s).map(i=>45+i+s));
  const data=[encode(range(10-n).map(i=>45+n+i)),encode(active),1];
  for(const [a,b] of xs.concat(range(n-s).map(i=>[i+s,10]))){
    const isSpoke=b===10;
    const next=s+Number(isSpoke);
    const inner=!isSpoke&&b<s;
    if(inner&&(h||s!==2))throw Error('unexpected interior');
    const y=isSpoke ? range(n).find(i=>i>=s&&i!==a) :
      (b>=s?b:s);
    const order=range(s);
    if(isSpoke)order.push(a);
    for(let i=0;i<n;i++)if(i!==y&&!order.includes(i))order.push(i);
    order.push(y,...identity.slice(n));
    const perm=identity.map(i=>order.indexOf(i));
    data.push(edge(a,b),...perm,45+y,open(n-1,next,h||Number(inner)));
  }
  rows[j]=data;
  return j;
}
open(9,0,0);
console.error({visited,rows:rows.length,links:rows.reduce((m,r)=>m+(r.length-3)/14,0)});
for(const r of rows)console.log(r.join(' '));
