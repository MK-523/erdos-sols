"use strict";

// Exact checker for Order37.md. Uses only the Node.js standard library.
// Inputs and polynomial coefficients are BigInts. Small integer indices
// (including the knots in sixteenths) use ordinary JS numbers.
const S = 100000000n;

// Sparse integer polynomials. Pack exponents (i,j,k) as 1024*i+32*j+k.
const xx = {1024:1n}, dd = {32:1n}, zz = {1:1n};
const obj = a => typeof a === "object" ? a : {0:BigInt(a)};

function plus(...terms) {
    const p = {};
    for (const term of terms) {
        const q = obj(term);
        for (const k in q) p[k] = (p[k] || 0n) + q[k];
    }
    return p;
}

function prod(...terms) {
    let p = {0:1n};
    for (const term of terms) {
        const q = obj(term), r = {};
        for (const k in p) for (const l in q) {
            if ((k&31)+(l&31) >= 32 || ((k>>5)&31)+((l>>5)&31) >= 32 ||
                (k>>10)+(l>>10) >= 32) throw Error("Exponent overflow");
            const e = (+k) + (+l);
            r[e] = (r[e] || 0n) + p[k]*q[l];
        }
        p = r;
    }
    return p;
}

const sub = (a,b) => plus(a,prod(-1,b));
const sq = a => prod(a,a);


function bin(n,k) {
    if (k < 0 || k > n) return 0n;
    let ans = 1n;
    for (let i=1; i<=k; i++) ans = ans*BigInt(n+1-i)/BigInt(i);
    return ans;
}

const matrices = {};
function mat(n,l,h) {
    const key = [n,l,h].join(",");
    if (matrices[key]) return matrices[key];
    let fact = 1n;
    for (let j=2; j<=n; j++) fact *= BigInt(j);
    // Entry i,j is the degree-n Bernstein coefficient at i of
    // the monomial of degree j, times n!*16^n. For h=null
    // a common positive denominator is cleared first.
    const out = [];
    for (let i=0; i<=n; i++) {
        const row = [];
        for (let j=0; j<=n; j++) {
            let a = 0n;
            if (h === null) a = bin(j,i)*BigInt(l)**BigInt(j);
            else for (let k=0; k<=j; k++) {
                a += bin(j,k)*bin(n-j,i-k)*BigInt(l)**BigInt(j-k)*BigInt(h)**BigInt(k);
            }
            row.push(a*16n**BigInt(n-j)*(fact/bin(n,i)));
        }
        out.push(row);
    }
    return matrices[key] = out;
}

function tensor(polys,xlim,dlim) {
    let nx=0, nd=0, nz=0;
    const w = polys.length;
    for (const p of polys) for (const k in p) {
        nx = Math.max(nx,k>>10);
        nd = Math.max(nd,(k>>5)&31);
        nz = Math.max(nz,k&31);
    }
    const sizes=[nx+1,nd+1,nz+1], len=(nx+1)*(nd+1)*(nz+1)*w;
    let a = Array(len).fill(0n);
    for (let i=0; i<w; i++) for (const k in polys[i]) {
        const x=k>>10, d=(k>>5)&31, z=k&31;
        a[((x*(nd+1)+d)*(nz+1)+z)*w+i] = polys[i][k];
    }
    const incs = [(nd+1)*(nz+1)*w,(nz+1)*w,w];
    for (let axis=0; axis<3; axis++) {
        const n=sizes[axis], inc=incs[axis], b=Array(len).fill(0n);
        const [l,h]=[xlim,dlim,[0,16]][axis], M=mat(n-1,l,h);
        for (let x=0; x<len; x+=inc*n) for (let i=0; i<n; i++) for (let j=0; j<n; j++) {
            const v=M[i][j];
            if (v===0n) continue;
            const o=x+i*inc, p=x+j*inc;
            for (let k=0; k<inc; k++) if (a[p+k]!==0n) b[o+k] += v*a[p+k];
        }
        a=b;
    }
    return {a,sizes,len,incs,w};
}



// All knot coordinates are given in sixteenths.
function forms(row, i, j, diameter) {
    const {T,cap,dk,xk,p,vx,ux,zi,H0,H1,H2} = row;
    const [G,w,k,j0,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau,hD,pD,qD] = p;
    const X=xx, D=dd;
    const K=BigInt(dk[i+1]-dk[i]), L=BigInt(xk[j+1]-xk[j]);
    function col(field) {
        return plus(K*field[i],prod(field[i+1]-field[i],sub(prod(16,D),dk[i])));
    }
    function line(field) {
        return plus(L*field[j],prod(field[j+1]-field[j],sub(prod(16,X),xk[j])));
    }
    const r=sub(sq(X),1), l=sub(sq(D),2), weight=dk[i]>=32 ? l:2;
    const V=prod(sq(weight),col(vx)), U=prod(sq(weight),col(ux)), Z=prod(weight,col(zi));
    const b=plus(sub(X,D),prod(2,D,zz)), y=plus(sub(sq(sub(X,D)),1),prod(4,X,D,zz));
    const P=plus(b0,prod(b1,r),prod(b2,sq(r)),prod(b3,l),prod(b4,r,l),prod(b5,sq(l)));
    const M=plus(Z,prod(K*B,r),prod(-K*s,r,l),6n*j0*K);
    const m=prod(K,plus(sig,prod(tau,sq(r))));
    const A=plus(G,prod(S,sq(b)),prod(w,sq(y)),prod(2n*j0,y));
    const linear=plus(prod(-K,plus(6n*G,P)),prod(Z,r),prod(-1,M,y),prod(m,sq(y)));
    const constant=plus(prod(K*S,plus(9n*G-h,prod(k,sq(sub(weight,2))))),
                         prod(-S,V,r),prod(-1,U,sub(prod(S,sq(r)),T)));
    const a0=line(H0), a1=line(H1), a2=line(H2);
    // Common scale R*S, where R contains both interpolation widths.
    const R=1024n*13n*37n*K*L*S;
    const AA=prod(R,A);
    const BB=plus(prod(R/K,linear),prod(-R/L,plus(a0,prod(l,a1),prod(y,a2))),diameter?R*pD:0n);
    const CC=plus(prod(R/(K*S),constant),
                  prod(R/(13n*L),plus(prod(36,a0),prod(plus(prod(37,r),2),a1),prod(-1,r,a2))),
                  diameter ? -R/37n*(37n*hD+54n*pD-10n*qD):0n);
    const E=prod(4n*R*S,sq(D),zz,sub(1,zz));
    const correction=diameter ? prod(R*S/4n,sq(D)) : R*S/1024n*BigInt(cap)**2n;
    const alt=plus(AA,E,prod(-1,correction));
    const guard=diameter ? obj(1) : sub(prod(768,sq(D)),BigInt(cap)**2n);
    const empty=plus(CC,diameter ? -R*qD:0n);
    return [AA,BB,CC,E,empty,alt,guard];
}


// Test the quadratic for every integer argument at least two.
function positive(A,B,C) {
    if (A<0n) return false;
    if (B+4n*A>=0n) return 2n*(2n*A+B)+C>=0n;
    if (A===0n) return false;
    if (4n*A*C>=B*B) return true;
    const q=(A-B)/(2n*A);
    return (A*q+B)*q+C>=0n;
}

function verifyBox(t) {
    const {a,sizes,len,incs,w}=t, tmp=Array(32), path=[];
    let total=0, depth=0;
    // Select a single lower bound for all Bernstein coefficients on the box.
    function good(p) {
        let normal=true, angular=true;
        for (let i=0;i<len;i+=w) {
            const A=p[i], B=p[i+1], C=p[i+2];
            if (p[i+4]<0n || A+B+C+p[i+3]<0n) return false;
            if (normal && !positive(A,B,C)) normal=false;
            if (angular && (p[i+6]<=0n || !positive(p[i+5],B,C))) angular=false;
            if (!normal && !angular) return false;
        }
        return true;
    }
    function rec(a,lev) {
        total++;
        depth=Math.max(depth,lev);
        if (good(a)) return;
        if (total>=120000 || lev>=54) throw Error("Uncertified box "+path.join(""));
        // Midpoint subdivision, clearing the common power of two.
        const axis=lev%3, inc=incs[axis], n=sizes[axis];
        const l=Array(len), r=Array(len);
        for (let off=0; off<len; off+=inc*n) for (let i=off; i<off+inc; i++) {
            for (let j=0; j<n; j++) tmp[j]=a[i+inc*j];
            for (let j=0; j<n; j++) {
                const z=n-1-j, sh=BigInt(z);
                l[i+inc*j]=tmp[0]<<sh;
                r[i+inc*z]=tmp[z]<<sh;
                for (let m=0; m<z; m++) tmp[m]+=tmp[m+1];
            }
        }
        path.push(0); rec(l,lev+1); path.pop();
        path.push(1); rec(r,lev+1); path.pop();
    }
    rec(a,0);
    return {total,depth};
}


function verify(row) {
    const {dk,xk,nd}=row;
    let total=0,depth=0;
    for (let i=0; i<dk.length-1; i++) {
        if (i===nd-1) continue;
        for (let j=0;j<xk.length-1;j++) {
            const polys=forms(row,i,j,i>=nd);
            try {
                const q=verifyBox(tensor(polys,xk.slice(j,j+2),dk.slice(i,i+2)));
                total+=q.total;
                depth=Math.max(depth,q.depth);
            } catch(err) {
                throw Error("Cell "+i+", "+j+" ("+dk[i]+","+xk[j]+") "+err.message);
            }
        }
    }
    return {total,depth};
}


function parse(line) {
    const r=JSON.parse(line);
    const integer=x=>{
        if (!Number.isSafeInteger(x)) throw Error("Not a safe integer");
        return BigInt(x);
    };
    r.t=integer(r.t);
    r.T=integer(r.T);
    for (const key of ["p","vx","ux","zi","H0","H1","H2"]) r[key]=r[key].map(integer);
    const {t,T,p,vx,ux,zi,H0,H1,H2,dk,xk,nd,cap}=r;
    if (p.length!==18 || t<0n || T<=t || ux.some(z=>z>0n)) throw Error("Fields");
    if ([vx,ux,zi].some(z=>z.length!==dk.length) ||
        [H0,H1,H2].some(z=>z.length!==xk.length)) throw Error("Field widths");
    if (!Number.isInteger(nd) || nd<2 || nd>dk.length-2) throw Error("Split");
    const norm=dk.slice(0,nd), diam=dk.slice(nd);
    for (const list of [xk,norm,diam]) {
        if (list.length<2 || list.some((x,i)=>!Number.isSafeInteger(x) || x<0 ||
                x>4096 || (i>0 && x<=list[i-1]))) throw Error("Knots");
    }
    if (xk[0]!==0 || norm[0]!==0 || norm[norm.length-1]!==cap ||
        diam[diam.length-1]!==cap || !norm.includes(32) ||
        !diam.includes(32)) throw Error("Intervals");
    const X=BigInt(xk[xk.length-1]), D=BigInt(cap), d0=BigInt(diam[0]);
    if (X<16n || S*(X*X-256n)**2n<36n*T*256n**2n) throw Error("Radius cap");
    if (D<32n || 6n*S*(D*D-1024n)**2n<31n*T*1024n**2n ||
        d0*d0*S>256n*(3n*S+t)) throw Error("Length cap");
    return r;
}

// Clear the denominator 444*S^3*(G-S) in the averaged inequality.
function margin(row) {
    const [G,w,k,j,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau,hD,pD,qD]=row.p;
    if (G<=S || [w,k,b5,s,sig,tau,pD,qD].some(v=>v<0n)) throw Error("Sign check");
    let floor=100n*S;
    for (const y of [row.t,row.T]) {
        const penalty=y*(S-2n*j)**2n*S+2n*w*w*y*y;
        const scaled=3n*S*S*(13n*h-9n*G+hD+36n*b0+2n*b3+70n*b5-34n*S)
            +3n*S*y*(36n*b2+37n*b4+74n*b5-B-2n*s-34n*w-36n*sig)
            -111n*tau*y*y-544n*k*y*S;
        const num=4n*(G-S)*scaled-111n*penalty;
        if (num<=0n) throw Error("Nonpositive margin");
        const a=num/(444n*S*S*(G-S));
        if (a<floor) floor=a;
    }
    return floor;
}

function check(records) {
    for (let j=1; j<37; j++) {
        if (111*(37-j)*Math.floor(13*j/37)>34*37*j) throw Error("Deletion constant");
    }
    for (let n=4; n<37; n++) {
        if (Math.floor(7*n/20)<Math.floor(13*n/37)) throw Error("Induction base");
    }
    let covered=0n, boxes=0, depth=0, low=100n*S;
    const lines=records.trim().split(/\r?\n/);
    for (const line of lines) {
        const row=parse(line);
        if (row.t>covered) throw Error("Variance gap");
        const val=margin(row);
        if (val<low) low=val;
        const result=verify(row);
        boxes+=result.total;
        depth=Math.max(depth,result.depth);
        if (row.T>covered) covered=row.T;
    }
    if (covered<11n*S) throw Error("Incomplete variance coverage");
    return {records:lines.length,boxes,depth,marginTimes1e8:low.toString()};
}

if (require.main===module) {
    const file=require("node:path").join(__dirname,"order37.txt");
    console.log(check(require("node:fs").readFileSync(file,"utf8")));
}
