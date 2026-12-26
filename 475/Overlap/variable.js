"use strict";
// Success returns an ordering. Null means the sufficient test did not apply.
const reverse = A=>[...A].reverse();
const neg = A=>A.map(x=>-x);
function variable(T,E) {
  let d=T[0], h=d, B=[d], H=h;
  for(let i=1;;i+=2) {
    if(d<E.at(-1) && (i===T.length ? H<=h :
        T[i]>H && T.slice(i+1).every((x,j)=>x-T[i+j]>=d))) {
      let P=B, Q=B;
      for(const x of T.slice(i)) [P,Q]=[[x,...reverse(Q),-x],P];
      return [...reverse(P),...E,...neg(reverse(Q))];
    }
    if(i+1>=T.length)return null;
    const a=T[i], b=T[i+1], e=b-a;
    if(e===d)return null;
    if(e<d) {
      B=[...B,a,-b];
      d-=e;
      H=b+d;
    }else{
      B=[b,...neg(B),-a];
      d=e-d;
      H=b;
    }
    h=b;
  }
}
function check(T,E,W) {
  const T0=new Set([...T,...neg(T),...E]);
  const m=Math.max(...T,...E), s=E.reduce((a,b)=>a+b,0);
  const V=new Set([0]);
  let z=0;
  for(const x of W) {
    z+=x;
    if(!T0.delete(x)||z< -m||z>m+s||V.has(z))throw Error(JSON.stringify({T,E,W,z}));
    V.add(z);
  }
  if(z!==s||T0.size)throw Error("incomplete");
}
let hit=0, total=0, changed=0;
for(let mask=1;mask<2**15;mask++) {
  let T=Array.from({length:15},(_,i)=>i+1).filter(x=>mask&(1<<(x-1)));
  for(let s=1;s<=15;s++)if(!T.includes(s)) {
    total++;
    const W=variable(T,[s]);
    if(!W)continue;
    hit++;
    if(T[0]>=s||T.slice(2).some((x,i)=>x-T[i+1]<T[0]))changed++;
    check(T,[s],W);
  }
}
console.log({hit,total,changed});

function narrow(n,K) {
  const L=2*K-1, B=K+(K%2?2:1);
  if(n<=L) return [n];
  const t=Math.floor((n-1)/L), j=n-t*L;
  if(j<=B-K) {
    if(t===1)return [n-B,B];
    return [L+j+2-B,...Array(t-2).fill(L),L-2,B];
  }
  for(let k=B;k<=L;k+=2) {
    let p=L+j-k;
    if(p>=K&&p<=L) return [p,...Array(t-1).fill(L),k];
  }
  throw Error("sizes");
}
function assemble(B,X,E,t) {
  const [p,...blocks]=narrow(X.length,t);
  const W=reverse(X.slice(0,p)).map((x,i)=>i%2 ? -x : x);
  let P=[...W,...(p%2 ? reverse(B) : B),...reverse(W).map(x=>-x)], Q=B;
  let used=p;
  for(const k of blocks) {
    const Y=X.slice(used,used+k);
    const l=(k-1)/2;
    const sigma=[];
    for(let i=0;i<l;i++) sigma.push(i,i+l+1);
    sigma.push(l);
    const A=[Y[0],...reverse(Q),-Y[l]];
    for(let i=1;i<k;i++) A.push(Y[sigma[i]],-Y[sigma[i-1]]);
    [P,Q]=[A,P];
    used+=k;
  }
  return [...reverse(P),...E,...reverse(Q).map(x=>-x)];
}

let unequal=0;
for(let K=6;K<=27;K++) {
  const L=2*K-1, u=3*K, v=u+2, d=K*u+K;
  if((K-1)*v+d>=2*K*u) throw Error("parameters");
  for(let n=1;n<=8*L;n++)for(let seed=0;seed<7;seed++){
    const X=[d+1];
    for(let i=1;i<n;i++) {
      const g=seed===0?u:seed===1?v:seed===2?(i%2?u:v):
          ((seed*11+i*i+3*i)%13<6?u:v);
      X.push(X.at(-1)+g);
    }
    check([d,...X],[d+2],assemble([d],X,[d+2],K));
    unequal++;
  }
}
console.log({unequal});
