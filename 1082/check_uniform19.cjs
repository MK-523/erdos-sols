"use strict";
// Corner, order and coverage checks for Uniform19.md.
// The polynomial replay checks each record on its full geometric domain.
const S=100000000n, C=35185000n
function check(input, replay, paired) {
  const ensure=(ok,reason)=>{ if (!ok) throw Error(reason) }
  const max=(a,b)=>a>b?a:b
  const orders=[]
  ensure((35300000n-C)*3n*310n>S,"large orders")
  for (let n=4n;n<=310n;n++) {
    const old=max((13n*n-1n)/37n,(3n*35300000n*n-S)/(3n*S))
    if (n===37n) ensure(old===12n && C*n/S===13n,"order 37")
    if (C*n/S>old && n!==37n) {
      ensure(C*n/S===old+1n,"rounding")
      orders.push(n)
    }
    const next=max(C*n/S,old)+1n
    ensure(54n*next>=19n*n,"rational bound")
  }
  ensure(3n*(54n*35300000n-19n*S)*310n>54n*S,"large rational bound")
  ensure(orders.join()==="74,91,111,128,145,148,165,182,185,199,202,219,236,253","orders")
  const rows=input.trim().split(/\r?\n/).map(line=>{
    ensure(/^\(-?\d+(, -?\d+)*\)$/.test(line),"syntax")
    const row=line.slice(1,-1).split(", ").map(BigInt)
    ensure(row.length===19 && row[0]===row[1] && orders.includes(row[0]),"row order")
    return row
  })
  let minimum=S**3n
  for (const n of orders) {
    const k=C*n/S
    const low=n===74n?300000n:n<=148n?800000n:1500000n
    const E=n===74n?68n:n<=148n?66n:61n
    ensure((3n*k+1n-n)*1000n<=E*n && (3n*k+1n-n)*23n>n,"epsilon")
    let p=0n,q=1n
    for (let j=1n;j<n;j++) {
      const a=C*j/S*(n-j),b=n*j
      if (a*q>p*b) { p=a; q=b }
    }
    if (n>=219n) {
      ensure(100n*p<=33n*q,"tail")
      paired(n,k)
      continue
    }
    const group=rows.filter(row=>row[0]===n).sort((a,b)=>Number(a[7]-b[7]))
    const levels=new Set([0n,S])
    for (const row of group) {
      const [,,l,s,theta,d,A,r,T,Z,h,a,b,c,e,f,G,g,eta]=row
      ensure(r>0n && r<T && l>=0n && l<s && s<=S && d>=0n && theta>=0n &&
             theta<S && A>=0n && G>S && 9n*G>=h && g>=0n && eta>=0n,"parameters")
      ensure(!A || 4n*A*(G-A)>S*S,"penalty")
      levels.add(l); levels.add(s)
      const [P,Q]=p*S*S<=q*C*s?[p,q]:[C*s,S*S]
      for (const y of [r,T]) {
        const chi=c>=0n?2n:4n
        const pieces=[
          [h*k+a*(n-1n)+2n*b+c*(chi*n-4n)-(n-3n)*S, n*S],
          [(2n*c+f)*y,S*S],
          [-G*y*(9n*k-3n*n+3n),S*r*n],
          [-16n*g*y*P,S*S*Q],
          [-eta*(y*y*S+2n*d*d*(2n*S+y)),S**4n],
          A?[-(2n*S+y)*y*S*r,8n*A*(4n*A*(G*y-A*r)-S*S*r)]
           :[-y*r,4n*(G*y-S*r)]
        ]
        let N=0n,D=1n
        for (const [v,w] of pieces) {
          ensure(w>0n,"denominator")
          N=N*w+D*v; D*=w
        }
        ensure(N>0n,"corner")
        const scaled=N*10n**12n/D
        if (scaled<minimum) minimum=scaled
      }
    }
    const cuts=[...levels].sort((a,b)=>Number(a-b))
    for (let i=1;i<cuts.length;i++) {
      let end=low
      for (const row of group)
        if (row[2]<=cuts[i-1] && cuts[i]<=row[3] && row[7]<=end) end=max(end,row[8])
      ensure(end>=32n*S,"coverage")
    }
  }
  return {orders:orders.length,marginTimes1e12:String(minimum),...replay(input)}
}

// Use the Paired.md polynomial checks. Re-evaluate (8) at both
// endpoints for these specific orders, with tail coefficient 33/100.
function finiteCorners(records,n,k) {
  let end=0n,low=S
  for (const line of records.trim().split(/\r?\n/)) {
    const row=line.trim().split(/\s+/).map(BigInt)
    const [t,T,G,w,g,j,unused,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau]=row
    if (t>end || row.length!==79 || G<=S) throw Error("Paired input")
    if (T>end) end=T
    for (const y of [t,T]) {
      const penalty=y*(S-2n*j)**2n*S+2n*w*w*y*y
      const z=(h-9n*G)*k*S*S+b0*(n-1n)*S*S+b2*(n-1n)*y*S
        +2n*b3*S*S+b4*n*y*S+b5*((2n*n-4n)*S+2n*n*y)*S
        -(B+2n*s)*y*S-(n-3n)*(S*S+w*y)*S+3n*G*(n-1n)*S*S
        -sig*(n-1n)*y*S-n*tau*y*y-16n*n*g*33000000n*y
      const num=4n*(G-S)*z-n*penalty
      if (num<=0n) throw Error("Paired corner")
      const scaled=num/(4n*n*S*S*(G-S))
      if (scaled<low) low=scaled
    }
  }
  if (end<745000000n) throw Error("Paired coverage")
  return String(low)
}
if (require.main===module) {
  const read=name=>require("node:fs").readFileSync(require("node:path").join(__dirname,name),"utf8")
  const records=read("paired.txt")
  console.log(check(read("uniform19.txt"),require("./replay_positive.cjs"),(n,k)=>{
    console.log("Paired order",String(n),"margin times 10^8",finiteCorners(records,n,k))
  }))
}
