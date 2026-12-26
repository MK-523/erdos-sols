"use strict";
// Finite coverage for the uniform bound 141 n/400, together with
// Order54.md, Uniform19.md, Orders196.md and Paired.md.
const S=100000000n
function ensure(ok,message) { if(!ok) throw Error(message) }
const max=(a,b)=>a>b?a:b
function tail(n) {
  let beta=0n
  for (let i=1n;i<n;i++) {
    const p=(141n*i/400n)*(n-i), q=n*i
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
  const start=parse(extra)
  // Paired.md checks all original local inequalities. Replacing the
  // first lower endpoint leaves the corresponding upper endpoint fixed.
  ensure(start[0]===0n && start[1]>0n && start[1]<rows[0][1],"New endpoints")
  rows[0][0]=start[1]
  rows.unshift(start)
  let end=0n
  for (const row of rows) {
    const [t,T,G,w,g,j,unused,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau]=row
    ensure(row.length===79 && t<=end && T>t && t>=0n && G>S && h<=9n*G &&
      [w,g,b5,s,sig,tau].every(v=>v>=0n),"Range or sign")
    end=max(end,T)
  }
  ensure(end>=745000000n,"Variance gap")
  let minimum=S, orders=0
  const small=[]
  ensure(3n*(2n*353n-5n*141n)*667n>2000n,"Large orders")
  for (let n=4n;n<=666n;n++) {
    const k=141n*n/400n
    let old=max((19n*n-1n)/54n,(1059n*n-1000n)/3000n)
    if (n===54n) old=max(old,19n)
    if (k<=old) continue
    ensure(k===old+1n,"Multiple candidates")
    if (n<=196n) {small.push(Number(n)); continue}
    ensure(n>=210n,"Lower threshold")
    const d=3n*n-4n*k-2n
    ensure(d>0n && 1000n*((9n*k-3n*n+3n)*n*n-d*d)<175n*n**3n,"H")
    const beta=tail(n)
    for (const row of rows) {
      const m=corners(row,n,k,beta)
      if (m<minimum) minimum=m
    }
    orders++
  }
  ensure(small.join()==="71,88,105,108,122,125,142,159,162,176,179,193,196","Small orders")
  return {small,orders,intervals:rows.length,minimumTimes1e8:String(minimum),
          extra:verify(start.slice(2),start[1])}
}
if (require.main===module) {
  const read=name=>require("node:fs").readFileSync(require("node:path").join(__dirname,name),"utf8")
  console.log(check(read("paired.txt"),read("origin.txt"),require("./check_coupled.cjs").verify))
}
