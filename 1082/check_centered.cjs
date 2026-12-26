"use strict";
// Corner, order and coverage checks for CenteredTail.md.
// The polynomial replay checks each record on its full geometric domain.
const S=100000000n, C=35135000n
function check(input, replay) {
  const ensure=(ok,reason)=>{ if (!ok) throw Error(reason) }
  const max=(a,b)=>a>b?a:b
  const orders=[]
  ensure((35250000n-C)*3n*300n>S,"large orders")
  for (let n=4n;n<=300n;n++) {
    const old=max(35100000n*n/S,(3n*35250000n*n-S)/(3n*S))
    if (C*n/S>old) {
      ensure(C*n/S===old+1n,"rounding")
      orders.push(n)
    }
    const next=max(C*n/S,old)+1n
    ensure(37n*next>=13n*n,"rational bound")
  }
  ensure(3n*(37n*35250000n-13n*S)*300n>37n*S,"large rational bound")
  ensure(orders.join()==="94,131,168,188,205,225,242","orders")
  const rows=input.trim().split(/\r?\n/).map(line=>{
    ensure(/^\(-?\d+(, -?\d+)*\)$/.test(line),"syntax")
    const row=line.slice(1,-1).split(", ").map(BigInt)
    ensure(row.length===19 && row[0]===row[1] && orders.includes(row[0]),"row order")
    return row
  })
  let minimum=S**3n
  for (const n of orders) {
    const k=C*n/S
    const low=n<=134n?800000n:1500000n
    const E=n<=134n?65n:60n
    ensure((3n*k+1n-n)*1000n<=E*n && (3n*k+1n-n)*23n>n,"epsilon")
    let p=0n,q=1n
    for (let j=1n;j<n;j++) {
      const a=C*j/S*(n-j),b=n*j
      if (a*q>p*b) { p=a; q=b }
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
if (require.main===module) {
  const file=require("node:path").join(__dirname,"centered.txt")
  console.log(check(require("node:fs").readFileSync(file,"utf8"),require("./replay_positive.cjs")))
}
