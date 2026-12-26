"use strict";
// Each local inequality has already been verified by check_affine354.cjs
// or check_196.cjs. Only variance, diameter and finite averaging change.
const S=100000000n, end=8n*S
const min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b
function ensure(ok,why) { if (!ok) throw Error(why) }
function rootBound(x,L,H) {
  // Greatest integer in [L,H] satisfying a monotone decreasing test.
  if (!x(L)) return L-1n
  while (L<H) {
    const m=(L+H+1n)/2n
    if (x(m)) L=m
    else H=m-1n
  }
  return L
}
function tail(n,k) {
  let beta=0n
  for (let i=1n;i<n;i++) {
    const p=((k*i-1n)/n)*(n-i), q=n*i
    beta=max(beta,(p*S+q-1n)/q)
  }
  return beta
}
// Return a lower bound for the corner margin times 10^8, rounded down
// when positive. A=0 uses the original bound, otherwise A/S is the shift.
function value(row,y,n,k,beta,A) {
  const [t,T,G,w,g,j,unused,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau]=row
  const z=(h-9n*G)*k*S*S+b0*(n-1n)*S*S+b2*(n-1n)*y*S
    +2n*b3*S*S+b4*n*y*S+b5*((2n*n-4n)*S+2n*n*y)*S
    -(B+2n*s)*y*S-(n-3n)*(S*S+w*y)*S+3n*G*(n-1n)*S*S
    -sig*(n-1n)*y*S-n*tau*y*y-16n*n*g*beta*y
  if (A===0n) {
    const p=y*(S-2n*j)**2n*S+2n*w*w*y*y
    return (4n*(G-S)*z-n*p)/(4n*n*S*S*(G-S))
  }
  const D=4n*A*(G-A)-S*S
  ensure(D>0n,"Penalty denominator")
  const p=2n*A*(2n*y*S*(A-j)**2n+y*y*(w-A)**2n)
  return (D*z-n*p)/(n*S*S*D)
}

function interval(r,n,k,beta) {
  let row=r,low=0n,cap=null,hi=min(end,r[1]||r.T),bonus=0n
  if (r.p) {
    const [G,w,g,j,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau,hD,pD,qD,A]=r.p
    row=[r.t,r.T,G,w,g,j,A,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau]
    const lo=BigInt(r.nlo), X=BigInt(r.xk.at(-1))
    hi=min(hi,S*(X*X-256n)**2n/((n-1n)*256n**2n))
    low=BigInt(r.dk[r.nd])
    cap=BigInt(r.cap)
    const gain=n*(564n*lo+800n)-400n*lo*(4n*k+2n)
    // Subtract one unit before signed division to cover truncation.
    const z=hD-1n+gain*(2n*pD+qD)/(800n*lo*n)
    bonus=z/n-(z%n<0n?1n:0n)
  }
  const A=row[6]
  const score=y=>value(row,y,n,k,beta,A)+bonus
  // BigInt division truncates toward zero. Require at least two units
  // to cover rounding even when the uncorrected value is negative.
  if (score(hi)<2n) return []
  const t=rootBound(y=>score(y)<2n,0n,hi)+1n
  ensure(t<=hi && score(t)>=2n,"Endpoint")
  return [{t,T:hi,low,cap}]
}
function checkOrder(rows,n,k) {
  const beta=tail(n,k),d=3n*n-4n*k-2n
  const H=(9n*k-3n*n+3n)*n*n-d*d
  // t>=8 is impossible by the paired truncation.
  const a=8n*k*(16n**4n+9n**4n)*9n*n+16n*k*16n**4n
  const b=n*n*16n**4n*9n
  ensure(d>0n && 55n**2n*n**3n*b>72n**2n*H*a,"Variance "+n)
  const parts=rows.flatMap(r=>interval(r,n,k,beta))
  parts.sort((p,q)=>Number(p.low-q.low))
  const times=[...new Set([0n,end,...parts.flatMap(p=>[p.t,p.T])])].sort((x,y)=>Number(x-y))
  const gaps=[]
  for (let i=1;i<times.length;i++) {
    const t=times[i-1], T=times[i]
    let cover=0n
    for (const p of parts) {
      if (t<p.t || T>p.T) continue
      if (p.low>cover && p.low*p.low*S>256n*(3n*S+t)) continue
      if (p.cap===null) {cover=null;break}
      cover=max(cover,p.cap)
    }
    if (cover!==null && (cover<32n ||
        6n*S*(cover*cover-1024n)**2n<(n-6n)*T*1024n**2n))
      gaps.push([Number(t),Number(T),Number(cover)])
  }
  return gaps
}
function readRecords(aff,diam) {
  const rows=aff.trim().split(/\r?\n/).map(x=>x.trim().split(/\s+/).map(BigInt))
  for (const line of diam.trim().split(/\r?\n/)) {
    const r=JSON.parse(line)
    r.p=r.p.map(BigInt)
    r.T=BigInt(r.T)
    r.t=BigInt(r.t)
    rows.push(r)
  }
  return rows
}

function check(aff,diam) {
  const rows=readRecords(aff,diam)
  const small=[],orders=[]
  // Use Through100, with the indicated small-order upgrades.
  const special=new Map([[17,7],[34,13],[37,14],[51,19],[54,20],[68,25]])
  const cutoff=381n
  ensure(3n*(177n*320n-113n*500n)*cutoff>=500n*320n,"Cutoff")
  for (let n=4n;n<cutoff;n++) {
    const k=(113n*n-1n)/320n
    let old=(1062n*n-1000n)/3000n
    if (n<=100n) old=max(old,7n*n/20n)
    if (k<=old) continue
    if (special.has(Number(n))) {
      ensure(k<BigInt(special.get(Number(n))),"Small-order input")
      small.push(Number(n))
      continue
    }
    ensure(n>=55n && k===old+1n && 2n*k<n,"Candidate")
    const gaps=checkOrder(rows,n,k)
    ensure(!gaps.length,"Gap at n="+n+" "+JSON.stringify(gaps))
    orders.push(Number(n))
  }
  return {small,orders,count:orders.length}
}
if (require.main===module) {
  const read=name=>require("node:fs").readFileSync(require("node:path").join(__dirname,name),"utf8")
  console.log(check(read("affine354.txt"),read("orders196.txt")))
}
