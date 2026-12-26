// Replay the integer polynomial inequalities in Positive.md, UniformSplit.md and CenteredTail.md.
// Only the proposal of weights uses floating point. All acceptance tests are exact.
// This module takes the numerical records as text, without additional dependencies.
function replay(input, first = 0, last = Infinity) {
  const S = 100000000n, J = 1000000n
  const pairs = [[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]]
  const add = (p,q) => [p[0]+q[0],p[1]+q[1],p[2]+q[2]]
  const min = (a,b) => a<b ? a : b, max = (a,b) => a>b ? a : b
  const gcd = (a,b) => b===0n ? a : gcd(b,a%b)
  function sqrt(n) {
    let a = n, b = (a+1n)/2n
    while (b<a) { a=b; b=(a+n/a)/2n }
    return a
  }
  const ensure = value => { if (!value) throw Error('Invalid certificate') }
  // Build the fifteen groups of quartic coefficients by direct multiplication.
  const terms = {}
  for (let i=0; i<6; i++) for (let j=0; j<6; j++) {
    const id = pairs[i].concat(pairs[j]).sort().join('')
    ;(terms[id] ||= []).push([i,j])
  }
  const groups = Object.values(terms).sort((a,b)=>a.length-b.length)
  ensure(groups.length===15)
  function good(forms, bound) {
    if (forms.some(v=>v[2]<0n)) return false
    if (bound>0n && forms.every(([a,b,d]) =>
      2n*bound*d>=30n*b && bound*(bound*d-30n*b)+900n*a>=0n)) return true
    for (const group of groups) {
      let sum = 0n
      for (const [i,j] of group)
        sum += 4n*forms[i][0]*forms[j][2]-forms[i][1]*forms[j][1]
      if (sum<0n) return false
    }
    return true
  }
  // Find a likely subgradient of the maximum at its minimum.
  function suggest([x,y,r], row) {
    const [l,,th,sig,,t,,,h,a,b,c,e,f,G,k,eta] = row.map(v=>Number(v)/1e8)
    const p = Number(x+y-r)/Number(r), q = Number(y-x)/Number(r)
    const lam = Number(4n*x-2n*r)/Number(r)
    const psi = Math.max(0,q*q-1-2*p+sig*lam)
    const A = q*q/G, B = (a+b*lam+c*lam*lam+e*p+f*p*lam-eta*psi**2)/G
    const U = 1+p*p/t, V = (1-th)/(1-l*th)*Math.max(0,p)**2/t
    const F = [[U,-6,9],[0,-1,3],[0,1,-3],[V,-th,3*th]]
    function active(m) {
      let idx=0, best=-Infinity
      for (let j=0;j<4;j++) {
        const [a,b,c]=F[j], y=(a*m+b)*m+c
        if (y>best) { best=y; idx=j }
      }
      return [idx,2*(F[idx][0]+A)*m+F[idx][1]-B]
    }
    let left=0, right=Math.max(12,(B+6)/(2*(U+A))+5)
    for (let i=0;i<46;i++) {
      const m=(left+right)/2
      if (active(m)[1]>0) right=m
      else left=m
    }
    const [i,dl]=active(left), [j,dr]=active(right)
    const w=[0n,0n,0n,0n]
    if (dl<0 && dr>0 && i!==j) {
      w[i]=BigInt(Math.round(1e8*dr/(dr-dl)))
      w[j]=S-w[i]
    } else w[j]=S
    return w
  }
  const pure = [S,0n,0n,0n]
  let leaves=0, depth=0, checked=0
  const rows=input.trim().split(/\r?\n/).slice(first,last)
  for (const line of rows) {
    ensure(/^\(-?\d+(, -?\d+)*\)$/.test(line))
    const fields=line.slice(1,-1).split(', ').map(BigInt)
    const finite=fields.length===19
    const [lo,hi]=finite ? fields.splice(0,2) : [0n,0n]
    ensure(fields.length===17 && (!finite || (37n<=lo && lo<=hi && hi<=755n)))
    const [l,s,th,sig,,t,T,Z,h,a,b,c,e,f,G,k,eta]=fields
    ensure(l>=0n && l<s && s<=S && th>=0n && th<S && sig>=0n)
    ensure(G>0n && t>0n && T>t && Z>=S && k>=0n && eta>=0n)
    const den=S*S-l*th, K=S**3n*t*den*J*J, unit=K/S
    const quad = v=>v*v
    // Recover the ordinary monomial coefficients by evaluating each form on sums of rays.
    function accept(tri,high,bound) {
      const center=add(add(tri[0],tri[1]),tri[2])
      const [x,y,r]=center
      const psi=(quad(y-x)-quad(r)-2n*(x+y-r)*r)*S+sig*(4n*x-2n*r)*r
      const j=max(0n,min(100000n*J,(J*psi+S*r*r/2n)/(S*r*r)))
      const whole=tri.every(([x,y,r])=>x+y>=r)
      function test(w,j) {
        ensure(w.length===4 && w.every(z=>z>=0n) && w.reduce((a,b)=>a+b)===S && j>=0n)
        const G0 = G*w[0]*(K/(S*S))
        const lin = G*(S*(w[1]-w[2])+th*w[3])*(K/(S*S*S))
        const pp = G0*S/t + (whole ? G*w[3]*(S-th)*(K/(den*t)) : 0n)
        const t1 = eta*2n*j*(unit/(S*J)), t2=eta*j*j*(unit/(J*J))
        function evaluate([x,y,r]) {
          const p=x+y-r, q=y-x, lam=4n*x-2n*r
          const A=K*q*q+G0*r*r+pp*p*p
          const B=unit*(a*r*r+b*r*lam+c*lam*lam+e*r*p+f*p*lam)
                   +(6n*G0+lin+t2)*r*r-t1*(S*(q*q-r*r-2n*p*r)+sig*lam*r)
          const D=(9n*G0+3n*lin-h*unit)*r*r+(high?16n*k*unit*quad(x-r):0n)
          return [A,B,D]
        }
        const vals=tri.map(evaluate)
        if (vals.some(v=>v[2]<0n)) return false
        const forms=pairs.map(([i,k])=>{
          const u=vals[i],v=vals[k]
          const f=i===k ? u.slice() : evaluate(add(tri[i],tri[k])).map((t,j)=>t-u[j]-v[j])
          f[1]=max(0n,f[1])
          return f
        })
        return good(forms,bound)
      }
      if (test(pure,j)) return true
      const w=suggest(center,fields)
      return test(w,j) || (j>0n && (test(pure,0n)||test(w,0n)))
    }
    function visit(tri,high,bound=0n,d=0) {
      depth=Math.max(depth,d)
      if (accept(tri,high,bound)) { leaves++; return }
      if (d>=26) throw Error("Unresolved row "+(first+checked+1))
      const [a,b,c]=tri
      const x=add(b,c), y=add(a,c), z=add(a,b)
      for (const p of [[x,y,z],[add(a,a),y,z],[add(b,b),x,z],[add(c,c),x,y]])
        visit(p,high,bound,d+1)
    }
    for (let left=0n; left<Z;) {
      const right=min(Z,max(S,2n*left))
      const g=gcd(S,gcd(left,right))
      visit([[left/g,0n,S/g],[right/g,0n,S/g],[0n,right/g,0n]],left>=S)
      left=right
    }
    if (!finite) visit([[Z,0n,S],[Z,0n,0n],[0n,Z,0n]],true)
    else if (6n*quad(Z-S)<T*min(hi*s,(hi-6n)*S)) {
      ensure((Z>=5n*S && 8n*quad(Z-S)>=hi*T*S) ||
             (Z>=2n*S && 7n*quad(Z-S)>=hi*T*S))
      const end=S+sqrt((hi-6n)*T*S/6n)+1n
      ensure(6n*quad(end-S)>=(hi-6n)*T*S)
      visit([[Z,0n,S],[end,0n,S],[0n,end,0n]],true,lo)
    }
    checked++
  }
  return {checked,leaves,depth}
}

if (require.main===module) {
  const fs = require("node:fs")
  const path = require("node:path")
  for (const name of ["positive.txt","positive4.txt","uniform_split.txt"]) {
    const src = fs.readFileSync(path.join(__dirname,name),"utf8")
    console.log(name,replay(src))
  }
}
module.exports = replay
