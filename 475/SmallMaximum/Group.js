// Run using node Group.js. All groups below are cyclic, with modulus m.
"use strict"
function check(ok) { if (!ok) throw Error("check failed") }
function sum(w) { return w.reduce((x,y)=>x+y,0) }
function path(w,m) {
  const v=[0]
  for(const x of w) v.push((v[v.length-1]+x)%m)
  return v
}
const stats={subsets:0,zeroFree:0,one:0,multiple:0,atBound:0,extra:0}
function solve(m,U,cycles,key) {
  const C=cycles.slice().sort((a,b)=>b.length-a.length)
  const H=sum(C.map(c=>c.length))
  const T=U.filter(x=>!C.some(c=>c.includes(x)))
  const bound=3*H-C[0].length-(C[1]?.length||0)+1
  if(U.length<bound)return
  if(C.length>1)C.push(C.splice(1,1)[0])
  const B=C.map(c=>{
    const x=T.pop(),u=c.find(t=>(t+x)%m)
    const L=c.filter(t=>t!==u),P=[]
    while(L.length) {
      const z=sum(L)
      const i=L.findIndex(t=>(z-t-x)%m!==0 && (z-t-x+u)%m!==0)
      check(i!==-1)
      P.unshift(L.splice(i,1)[0])
    }
    P.push(x,u)
    check(new Set(path(P,m)).size===P.length+1)
    return P
  })
  function grow(B) {
    const q=B.length-1,v=path(B,m)
    let z=v[v.length-1]
    const part=[]
    for(let d=1;d<q;d++) {
      const ban=v.slice(d+1,q+1)
      check(ban.length===q-d && T.length>ban.length)
      const k=T.findIndex(x=>!ban.includes((z+x)%m))
      check(k>=0)
      const x=T.splice(k,1)[0]
      z=(z+x)%m
      part.push(x)
    }
    return part
  }
  const W=B[0].slice()
  if(B.length===1) W.push(...grow(B[0]),...T)
  else {
    const gaps=[]
    for(let i=1;i<B.length;i++)
      gaps.push([grow(B[i-1]),grow(B[i].slice().reverse()).reverse()])
    for(let i=0;i<gaps.length;i++) {
      const [l,r]=gaps[i]
      W.push(...l,...T.splice(0,i?1:T.length-gaps.length+1),...r,...B[i+1])
    }
  }
  const compare=a=>a.slice().sort((x,y)=>x-y).join(",")
  check(compare(W)===compare(U))
  check(new Set(path(W,m)).size===W.length+1)
  if(key)stats.extra++
  else {
    if(B.length===1)stats.one++
    else stats.multiple++
    if(U.length===bound)stats.atBound++
  }
}

// Compute a maximum zero set by subset DP and decompose greedily.
for(let m=2;m<=17;m++) {
  const N=1<<(m-1)
  const size=new Uint8Array(N),z=new Uint8Array(N)
  const best=new Uint32Array(N)
  function labels(mask) {
    const a=[]
    for(;mask;mask&=mask-1) a.push(32-Math.clz32(mask&-mask))
    return a
  }
  for(let A=1;A<N;A++) {
    stats.subsets++
    const tail=A&(A-1)
    size[A]=size[tail]+1
    z[A]=(z[tail]+32-Math.clz32(A&-A))%m
    if(!z[A]) best[A]=A
    else for(let B=A;B;B&=B-1) {
      const c=best[A^(B&-B)]
      if(size[c]>size[best[A]])best[A]=c
    }
    const U=labels(A)
    if(!best[A]) {
      check(new Set(path(U,m)).size===U.length+1)
      stats.zeroFree++
      continue
    }
    let C=best[A]
    if(A===C)continue
    const cycles=[]
    while(C){
      let b=0
      do { b=(b-C)&C } while(z[b])
      cycles.push(labels(b))
      C^=b
    }
    solve(m,U,cycles,false)
  }
}
// Every cycle label is divisible by d, all other labels are 1 modulo d.
// Their number is d-1, so the union of the cycles is a maximum zero set.
for(let r=1;r<=12;r++)for(let slack=0;slack<10;slack++){
  const d=4*r-2+slack+(r===1?2:0),m=d*(5*r+1)
  const cycles=Array.from({length:r},(_,i)=>[(i+1)*d,m-(i+1)*d])
  const T=Array.from({length:d-1},(_,i)=>1+d*i)
  solve(m,T.concat(cycles.flat()),cycles,true)
}
check(stats.extra===120)
console.log(JSON.stringify(stats))
