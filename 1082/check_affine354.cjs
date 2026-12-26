"use strict";
// Proof of D(P) > 177 n/500 - 1/3. Coefficients in units of 10^-8.
const S=100000000n,C=35400000n
function ensure(ok,msg){ if (!ok) throw Error(msg) }
function corner(row,y,p,q) {
  // u=p/q and alpha = C/S - p/(3q). Use 3 q S^3 as common scale.
  const [t,T,G,w,g,j,A,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau]=row
  const z=(h-9n*G)*(3n*q*C-p*S)*S
        +3n*b0*(q-p)*S*S+3n*b2*(q-p)*y*S
        +6n*b3*p*S*S+3n*b4*q*y*S
        +3n*b5*((2n*q-4n*p)*S+2n*q*y)*S
        -3n*(B+2n*s)*p*y*S
        -3n*(q-3n*p)*(S*S+w*y)*S+9n*G*(q-p)*S*S
        -3n*sig*(q-p)*y*S-3n*q*tau*y*y-48n*q*g*C*y
  let d,f
  if (A===0n) {
    d=4n*(G-S)
    f=y*(S-2n*j)**2n*S+2n*w*w*y*y
  } else {
    d=4n*A*(G-A)-S*S
    f=2n*A*(2n*y*S*(A-j)**2n+y*y*(w-A)**2n)
  }
  ensure(d>0n,"Penalty denominator")
  const m=d*z-3n*q*f
  ensure(m>0n,"Margin")
  return m/(3n*q*S*S*d)
}

function check(records,verify) {
  ensure((3n*C-S)*16n<S,"Order")
  // At t=8 the square of (8-9/8)/9 exceeds the row upper bound.
  const a=8n*C*(16n**4n+9n**4n),b=S*16n**4n
  const d=16n*(3n*C-S),e=3n*S*17n*9n
  ensure(55n**2n*S*b*e>72n**2n*(9n*C-3n*S)*(a*e+b*d),"Upper variance")
  let end=0n,minimum=S,boxes=0,depth=0
  const lines=records.trim().split(/\r?\n/)
  for (const line of lines) {
    const row=line.trim().split(/\s+/).map(BigInt)
    const [t,T,G,w,g,j,A,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau]=row
    ensure(row.length===79 && t===end && T>t && G>S && h<=9n*G &&
      [w,g,A,b5,s,sig,tau].every(v=>v>=0n),"Parameters")
    for (const y of [t,T]) for (const [p,q] of [[0n,1n],[1n,17n]]) {
      const m=corner(row,y,p,q)
      if(m<minimum) minimum=m
    }
    const result=verify(row.slice(2),T)
    boxes+=result.total
    depth=Math.max(depth,result.depth)
    end=T
  }
  ensure(end>=8n*S,"Variance coverage")
  return {records:lines.length,boxes,depth,minimumTimes1e8:String(minimum)}
}
if (require.main===module) {
  const file=require("node:path").join(__dirname,"affine354.txt")
  console.log(check(require("node:fs").readFileSync(file,"utf8"),require("./check_coupled.cjs").verify))
}
