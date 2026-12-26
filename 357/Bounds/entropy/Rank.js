"use strict";
// Exact transfer check. All stored coefficients have scale 10^6.
// The arguments of the exponential use scale 6*10^6.
const fs = require("fs");
const D=10n**15n, U=6000000n;
function ok(t,...msg) { if(!t) throw Error(msg.join(" ")); }
const cache = new Map();
let fact=1n;
for(let i=1n;i<=41n;i++) fact*=i;
ok(2n*D*5n**41n<fact);
function expFloor(x) {
  ok(Number.isSafeInteger(x) && Math.abs(x)<=5*Number(U), "argument",x);
  if(!cache.has(x)){
    let num=1n,den=1n;
    for(let j=40n;j>0n;j--) {
      den*=j*U;
      num=den+BigInt(x)*num;
    }
    cache.set(x,D*num/den);
  }
  return cache.get(x);
}
const lo=x=>expFloor(x)-2n, hi=x=>expFloor(x)+2n;

// Index the outer menus in ascending order and the middle one in reverse.
// A row stores the bound on b0-E from the rank argument. -999 denotes zero weight.
const memo=new Map();
function patterns(a,b,c){
  const key=100*a+10*b+c;
  if(memo.has(key))return memo.get(key);
  const N=a*b*c,v=[],out=[];
  function insert(row){
    // Discard a row only when another bounds it entry by entry.
    for(let j=0;j<out.length;j++) {
      let t=0;
      while(t<N && out[j][t]>=row[t])t++;
      if(t===N)return;
      t=0;while(t<N && row[t]>=out[j][t])t++;
      if(t===N){out[j]=out[out.length-1];out.pop();j--;}
    }
    out.push(row);
  }
  function visit(l) {
    if(l<N){
      const i=l%a,j=Math.floor(l/a)%b,k=Math.floor(l/(a*b));
      let t=Math.min(i?v[l-1]:99,j?v[l-a]:99,k?v[l-a*b]:99);
      if(t===99){v[l]=99;visit(l+1);t=i+2*j+k;}
      v[l]=t;visit(l+1);return;
    }
    let h=0;
    for(let l=0;l<N;l++)if(v[l]===99)
      h=Math.max(h,1+l%a+2*(Math.floor(l/a)%b)+Math.floor(l/(a*b)));
    for(let H of [h,h+1]){
      let e=y=>Math.max(0,H-v[y]);
      insert(v.map((p,l)=>{
        if(p===99)return -999;
        const i=l%a,j=Math.floor(l/a)%b,k=Math.floor(l/(a*b));
        return Math.min(p,v[i+j*a]-e(k*a*b),v[i+k*a*b]-e(j*a),
                        v[j*a+k*a*b]-e(i),H-e(i)-e(j*a)-e(k*a*b));
      }));
    }
  }
  visit(0);
  memo.set(key,out);
  return out;
}
function check([mu,alpha,...C]){
  ok(C.length===15 && [mu,alpha,...C].every(Number.isSafeInteger));
  ok(mu>=0 && alpha>=0);
  const delta=Math.max(0,111572-alpha);
  const tau=Math.max(0,143842-alpha+delta);
  ok(3n*lo(12*(alpha+tau-delta))>=4n*D);
  ok(4n*lo(12*(alpha+delta))>=5n*D);
  ok(5n*lo(12*alpha)>=6n*D);
  const id=(a,i)=>a*(a-1)/2+i;
  function skew(x,y){
    ok(x>=0&&x<6&&y>=0&&y<6);
    if(x===y)return 0;
    if(x>y)return -skew(y,x);
    return C[y*(y-1)/2+x];
  }
  function corr(a,i,b,j){
    const x=id(a,i);
    if(b<=3)return 6*skew(x,id(b,j));
    ok(b===4);
    return (j<3?2*(3-j)*skew(x,id(3,j)):0)
          +(j>0?2*j*skew(x,id(3,j-1)):0)+mu*(2*j-3);
  }
  const built=new Map();
  function shapes(a,b,c){
    const key=100*a+10*b+c;
    if(built.has(key))return built.get(key);
    const records=patterns(a,b,c).map(row=>{
      let f=[],W=Array(b*c).fill(0n);
      for(let k=0;k<c;k++)for(let j=0;j<b;j++)for(let i=0;i<a;i++){
        const p=row[i+a*(b-1-j+b*k)];
        const z=p===-999?0n:hi(3*mu*(2*p-a-c-2*b+2)+corr(a,i,b,j));
        f.push(z); W[j+b*k]+=z*z;
      }
      return {f,W};
    });
    built.set(key,records);
    return records;
  }
  let pairs=0,extra=0,depth=0,quads=0;
  for(let a=1;a<=3;a++)for(let d=1;d<=3;d++)
  for(let b=1;b<=4;b++)for(let c=1;c<=4;c++){
    if(b===4 && c===4)continue;
    if(a>d || a===d && b>c)continue;
    quads++;
    const X=shapes(a,b,c),Y=shapes(d,c,b);
    const charge=b===4||c===4 ? (b===3||c===3?3:1) : 0;
    const bound=lo(12*(alpha*(a+b+c+d-2)-charge*tau-(charge?delta:0)))*D**3n;
    for(const x of X)for(const y of Y){
      pairs++;
      let hs=0n;
      for(let j=0;j<b;j++)for(let k=0;k<c;k++)hs+=x.W[j+b*k]*y.W[k+c*j];
      if(hs<=bound)continue;
      extra++;
      let M=[];
      for(let j=0;j<b;j++)for(let i=0;i<a;i++){
        const row=[];
        for(let k=0;k<c;k++)for(let l=0;l<d;l++)
          row.push(x.f[i+a*(j+b*k)]*y.f[l+d*(k+c*j)]);
        M.push(row);
      }
      let w=Array(c*d).fill(1n),steps=0;
      for(;;){
        ok(++steps<=50, "transfer",mu,alpha,a,b,c,d,pairs);
        let v=M.map(row=>row.reduce((s,z,i)=>s+z*w[i],0n));
        const next=w.map((_,i)=>v.reduce((s,z,j)=>s+z*M[j][i],0n));
        if(next.every((z,i)=>z<=bound*w[i]))break;
        w=next.map(z=>z||1n);
      }
      depth=Math.max(depth,steps);
    }
  }
  ok(quads===72);
  console.log("Verified node",mu,alpha,"quadruples",quads,"pairs",pairs,"matrix tests",extra,"max iterations",depth);
}
const table=JSON.parse(fs.readFileSync(__dirname+"/nodes.json","utf8"));
for(const row of table)check(row);
