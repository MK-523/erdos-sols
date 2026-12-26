"use strict";
// Uniform six-seventeenths bound. See SixSeventeenths.md.
const S=100000000n
function ensure(ok,message) { if(!ok) throw Error(message) }
const max=(a,b)=>a>b?a:b
function tail(n) {
  let beta=0n
  for (let i=1n;i<n;i++) {
    const p=((6n*i-1n)/17n)*(n-i), q=n*i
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
  if (D<=0n) return -1n
  const p=2n*A*(2n*y*S*(A-j)**2n+y*y*(w-A)**2n)
  return (D*z-n*p)/(n*S*S*D)
}
function corners(row,n,k,beta) {
  let best=0n
  for (let A=0n;A<=S;A+=S/200n) {
    const l=value(row,row[0],n,k,beta,A)
    if (l<=best) continue
    const h=value(row,row[1],n,k,beta,A)
    best=max(best,l<h?l:h)
  }
  ensure(best>0n,"No shift at n="+n+", t0*S="+row[0])
  return best
}

function check(records,extra,verify) {
  const parse=line=>line.trim().split(/\s+/).map(BigInt)
  const rows=records.trim().split(/\r?\n/).map(parse)
  const first=parse(extra)
  ensure(rows[2][1]===first[0] && first[0]<first[1] && first[1]<rows[4][1],"Bridge")
  rows[3]=first
  rows[4][0]=first[1]
  let end=0n
  for (const row of rows) {
    const [t,T,G,w,g,j,unused,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau]=row
    ensure(row.length===79 && t===end && T>t && G>S && h<=9n*G &&
      [w,g,b5,s,sig,tau].every(v=>v>=0n),"Range or sign")
    end=T
  }
  ensure(end>=8n*S,"Variance coverage")
  let minimum=S
  const small=[],large=[]
  ensure(3n*(177n*17n-6n*500n)*315n>=500n*17n,"Large orders")
  for (let n=4n;n<315n;n++) {
    const k=(6n*n-1n)/17n
    let old=max((19n*n-1n)/54n,(1062n*n-1000n)/3000n)
    if (n===54n) old=max(old,19n)
    if (k<=old) continue
    ensure(k===old+1n,"Multiple candidates")
    if (n<=196n) {small.push(Number(n)); continue}
    large.push(Number(n))
    const d=3n*n-4n*k-2n
    ensure(d>0n && 1000n*((9n*k-3n*n+3n)*n*n-d*d)<177n*n**3n,"H")
    const beta=tail(n)
    for (const row of rows) {
      const m=corners(row,n,k,beta)
      if (m<minimum) minimum=m
    }
  }
  ensure(small.join()==="71,88,105,108,122,125,139,142,156,159,173,176,190,193","Small orders")
  ensure(large.join()==="207,224,241,258","Large orders")
  return {small,large,intervals:rows.length,minimumTimes1e8:String(minimum),
          extra:verify(first.slice(2),first[1])}
}
if (require.main===module) {
  const read=name=>require("node:fs").readFileSync(require("node:path").join(__dirname,name),"utf8")
  console.log(check(read("affine354.txt"),read("bridge.txt"),require("./check_coupled.cjs").verify))
}
