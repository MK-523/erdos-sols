"use strict";
// Strict 0.353 n - 1/3 bound. See Paired.md and Coupled.md.
function paired(records,check) {
  const S=100000000n, C=35300000n, nMin=17n, T=745000000n
  if (16n*(3n*C-S)>=S) throw Error("Minimum order")
  // At t=T/S compare ((t-9/8)/(1+t))^2 with
  // (9c-3) (8c(1+(9/16)^4) + 16(c-1/3)/(17(1+t))).
  const lhs=(8n*T-9n*S)**2n
  const den=64n*(T+S)**2n
  const h=9n*C-3n*S
  const a=8n*C*(16n**4n+9n**4n), b=S*16n**4n
  const d=16n*(3n*C-S), e=3n*nMin*(S+T)
  if (8n*T<=9n*S || lhs*S*b*e<=h*den*(a*e+b*d))
    throw Error("Variance cutoff")
  return check(records,C,nMin,T)
}
if (require.main===module) {
  const file=require("node:path").join(__dirname,"paired.txt")
  const {check}=require("./check_coupled.cjs")
  console.log(paired(require("node:fs").readFileSync(file,"utf8"),check))
}
