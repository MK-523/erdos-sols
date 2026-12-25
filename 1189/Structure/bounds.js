// Use Envelope.lower_area and Short.total_upper before rounding constants in Scale.lean.
// The separate integer evaluation below is a check, outside Lean.
// Standard JavaScript BigInt. Run with node bounds.js.
const scale=1n<<120n
function ceiling(a,b) {return (a+b-1n)/b}
function twiceAtanh(a,b) {
  // Compute log((b+a)/(b-a)) for 0 ≤ 3a ≤ b.
  if (3n*a>b || a<0n) throw Error("outside series")
  if (!a) return [0n,0n]
  let v=2n*a*scale, d=b, lo=0n, i=1n
  while (v>=i*d) {
    lo+=v/(i*d)
    v*=a*a
    d*=b*b
    i+=2n
  }
  return [lo,lo+(i-1n)/2n+2n]
}
const ln2=twiceAtanh(1n,3n)
function ln(n) {
  const h=BigInt(n.toString(2).length-1),p=1n<<h
  const [a,b]=twiceAtanh(n-p,n+p)
  return [h*ln2[0]+a,h*ln2[1]+b]
}
function sieve(bound) {
  const flags=new Uint8Array(bound+1),ps=[]
  for(let p=2;p<=bound;p++) if (!flags[p]) {
    ps.push(p)
    for(let m=p*p;m<=bound;m+=p) flags[m]=1
  }
  return ps
}
function item(p,j) {
  let [lo,hi]=twiceAtanh(1n,2n*j+1n)
  return {p,j,c:BigInt(p-1),lo,hi}
}
function better(x,y) {
  if(x.lo*y.c>y.hi*x.c) return true
  if(y.lo*x.c>x.hi*y.c) return false
  throw Error("ambiguous ordering")
}
function compute(targets,bound) {
  const H=sieve(bound).map(p=>item(p,1n))
  let t=0n, lo=0n, hi=0n, a=0n,b=0n, completed=0
  for (const n of targets) {
    if(n<t || n<10n) throw Error("budget")
    for(;;){
      const x=H[0]
      if(x.lo*BigInt(bound)<=ln2[1]*x.c) throw Error("extend sieve")
      let u=n-t
      if(u>x.c) u=x.c
      const al=a+u*lo+x.lo*u*(u+1n)/(2n*x.c)
      const ah=b+u*hi+ceiling(x.hi*u*(u+1n),2n*x.c)
      if(t+u===n) {
        let [ll,lh]=ln(n+2n),g=BigInt(n.toString(2).length-1)
        let lower=al-n*(12n*lh+4n*scale)
        let upper=ah+n*(scale+(6n+3n*g)*lh)
        if(lower<=0n) lower=0n
        let [dl,dh]=ln(10n)
        let digitsLo=lower/dh+1n,digitsHi=upper/dl+1n
        console.log([n, al/scale,ceiling(ah,scale),lower/scale,
          ceiling(upper,scale),digitsLo,digitsHi,completed, x.p,x.j].join(" "))
        break
      }
      a=al; b=ah; t+=x.c; lo+=x.lo; hi+=x.hi; completed++
      const y=item(x.p,x.j+1n)
      let i=0
      while(i*2+1<H.length) {
        let q=i*2+1
        if(q+1<H.length && better(H[q+1],H[q])) q++
        if(!better(H[q],y)) break
        H[i]=H[q]
        i=q
      }
      H[i]=y
    }
  }
}
compute([10n,100n,10000n,10n**6n,10n**8n,10n**9n,10n**10n,10n**11n,10n**12n],4500000)
