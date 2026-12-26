"use strict";

// Exact checker for Coupled.md. Uses only the Node.js standard library.
// Inputs and polynomial coefficients are BigInts. Small integer indices
// (including the knots in sixteenths) use ordinary JS numbers.
const S = 100000000n;
const knots = [0,10,16,20,22,24,26,28,30,31,32,33,34,36,40,48,64,96,160,320];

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

function forms(v,T,i,high=false,X=xx,D=dd) {
    const [G,w,k,j,unused,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau] = v;
    // Piecewise linear interpolation, with the knot interval width
    // K in sixteenths absorbed in the common denominator.
    const K = i === 19 ? 1n : BigInt(knots[i+1]-knots[i]);
    function field(offset) {
        const a = v[17+offset*20+i];
        const b = i === 19 ? a : v[18+offset*20+i];
        return plus(K*a,prod(b-a,sub(prod(16,D),knots[i])));
    }
    const r = sub(sq(X),1), l = sub(sq(D),2), p = i >= 10 ? l : 2;
    const V = prod(sq(p),field(0)), U = prod(sq(p),field(1)), Z = prod(p,field(2));
    const b = plus(sub(X,D),prod(2,D,zz));
    let y = sub(sq(sub(X,D)),1);
    if (!high) y = plus(y,prod(4,X,D,zz));

    const P = plus(b0,prod(b1,r),prod(b2,sq(r)),prod(b3,l),prod(b4,r,l),prod(b5,sq(l)));
    const M = plus(Z,prod(K*B,r),prod(-K*s,r,l),6n*j*K);
    const m = prod(K,plus(sig,prod(tau,sq(r))));
    // BB = K*S times the coefficient linear in a.
    // CC = K*S^2 times the constant.
    const BB = plus(prod(-K,plus(6n*G,P)),prod(Z,r),prod(-1,M,y),prod(m,sq(y)));
    const CC = plus(prod(K*S,plus(9n*G-h,prod(k,sq(sub(p,2))))),
                    prod(-S,V,r),prod(-1,U,sub(prod(S,sq(r)),T)));
    if (!high) {
        const A = plus(G,prod(S,sq(b)),prod(w,sq(y)),prod(2n*j,y));
        return [prod(K*S,A),prod(S,BB),CC,prod(4n*K*S*S,sq(D),zz,sub(1,zz))];
    }

    // Large X and D. Substitute a=H*a' and y=y0+rho. Returned
    // coefficients are scaled by K*S^2*Q. Their order matches joint().
    const H = prod(sq(X),sq(D)), Q = prod(4,sq(X)), W = plus(r,prod(-1,l),y);
    const A0 = prod(K*S,sq(H),
        plus(prod(Q,plus(G,prod(w,sq(y)),prod(2n*j,y))),prod(S,sq(W))));
    const A1 = prod(K*S,sq(H),plus(prod(Q,plus(2n*j,prod(2n*w,y))),prod(2n*S,W)));
    const A2 = prod(K*S,sq(H),plus(prod(w,Q),S));
    return [A0,prod(Q,CC),prod(S,Q,H,BB),prod(S,Q,H,sub(prod(2,m,y),M)),
            prod(S,Q,H,m),A1,A2];
}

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

// Nonnegative polynomials on the nonnegative ray.
function quad(a,b,c) {
    return a>=0n && c>=0n && (b>=0n || 4n*a*c>=b*b);
}
function cubic(a,b,c,d) {
    if (a===0n) return quad(b,c,d);
    if (a<0n || d<0n) return false;
    if (b>=0n && c>=0n) return true;
    const u=b*b-3n*a*c;
    if (u<=0n) return true;
    const m=2n*b*b*b-9n*a*b*c+27n*a*a*d;
    return m>=0n && m*m>=4n*u*u*u;
}

// Coefficient of a Bernstein basis element on a large-coordinate box:
// A*x^2+B*x+D+x*(L*x+E)*rho+x*(Q*x+F)*rho^2 for x,rho >= 0.
function joint(A,D,B,E,F,L,Q) {
    if (!quad(A,B,D) || F<0n || Q<0n) return false;
    if (L>=0n && E>=0n) return true;
    if (F===0n && Q===0n) return false;
    let a=4n*Q*A-L*L, b=4n*(Q*B+F*A)-2n*L*E;
    let c=4n*(Q*D+F*B)-E*E, d=4n*F*D;
    if (cubic(a,b,c,d)) return true;
    // Restrict to the interval on which L*x+E is negative.
    if (L>0n && E<0n) {
        const k=-E;
        a*=k*k*k; b*=k*k*L; c*=k*L*L; d*=L*L*L;
        return cubic(a+b+c+d,b+2n*c+3n*d,c+3n*d,d);
    }
    if (L<0n && E>0n) {
        const k=-L;
        b*=k; c*=k*k; d*=k*k*k;
        return cubic(a,b+3n*E*a,c+2n*E*b+3n*E*E*a,d+E*(c+E*(b+E*a)));
    }
    return false;
}

function verifyBox(t) {
    const {a,sizes,len,incs,w}=t, high=w===7, tmp=Array(32);
    if (high && sizes[2]!==1) throw Error("Unexpected angular variable");
    let total=0, depth=0;
    function good(a,i) {
        const A=a[i], B=a[i+1], C=a[i+2], E=a[i+3];
        if (A<0n) return false;
        if (high) return joint(A,B,C,E,a[i+4],a[i+5],a[i+6]);
        // A*x^2+B*x+C+E*[x=1], x a nonnegative integer.
        if (C<0n || A+B+C+E<0n) return false;
        if (B>=0n) return true;
        if (B+4n*A>=0n) return 2n*(2n*A+B)+C>=0n;
        if (A===0n) return false;
        if (4n*A*C>=B*B) return true;
        const q=(A-B)/(2n*A);
        return (A*q+B)*q+C>=0n;
    }
    function rec(a,lev) {
        total++;
        depth=Math.max(depth,lev);
        let k=0;
        while (k<len && good(a,k)) k+=w;
        if (k===len) return;
        if (total>=120000 || lev>=54) throw Error("Uncertified box");
        // Midpoint subdivision, clearing the common power of two.
        const axis=lev%(high?2:3), inc=incs[axis], n=sizes[axis];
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
        rec(l,lev+1);
        rec(r,lev+1);
    }
    rec(a,0);
    return {total,depth};
}

function verify(v,T) {
    let total=0, depth=0;
    if (v.length!==77 || v.slice(37,57).some(x=>x>0n)) throw Error("U must be nonpositive");
    function test(polys,xlim,dlim) {
        const result=verifyBox(tensor(polys,xlim,dlim));
        depth=Math.max(depth,result.depth);
        total+=result.total;
    }
    for (let i=19; i>=0; i--) {
        const dl=[knots[i],knots[i+1] || null];
        const norm=forms(v,T,i), hi=dl[0]>=64 ? forms(v,T,i,true) : null;
        const cuts=[0,32,80,160,320];
        if (i<19) cuts.push(null);
        for (let j=0; j+1<cuts.length; j++) {
            const xl=cuts.slice(j,j+2);
            const useHigh=xl[0]>=80 && hi && v[1]*v[0]>v[3]*v[3];
            test(useHigh ? hi : norm,xl,dl);
        }
        if (i===19) {
            // (X,D) in [20,infinity)^2. Split along X=D.
            for (const [X,D] of [[plus(xx,dd,-1),xx],[xx,plus(xx,dd,-1)]]) {
                test(forms(v,T,i,true,X,D),[320,null],[16,null]);
            }
        }
    }
    return {total,depth};
}

// Global lower bound. Every numeric input is an integer in units of 1/S.
// We clear denominators by multiplying by 12*q*S^3*(G-S).
function margin(row,C=35250000n,nMin=18n) {
    if (row.length !== 79) throw Error("Record length");
    const [t,T,G,w,k,j,unused,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau] = row;
    if (t < 0n || T <= t || G <= S || 9n*G < h ||
        [w,k,b5,s,sig,tau].some(x => x < 0n)) throw Error("Sign or range");
    let floorMargin = S;
    for (const y of [t,T]) {
        const penalty = y*(S-2n*j)**2n*S + 2n*w*w*y*y;
        for (const [p,q] of [[0n,1n],[1n,nMin]]) {
            const scaled =
                (h-9n*G)*(3n*q*C-p*S)*S
                + 3n*b0*(q-p)*S*S + 3n*b2*(q-p)*y*S
                + 6n*b3*p*S*S + 3n*b4*q*y*S
                + 3n*b5*((2n*q-4n*p)*S+2n*q*y)*S
                - 3n*(B+2n*s)*p*y*S
                - 3n*(q-3n*p)*(S*S+w*y)*S + 9n*G*(q-p)*S*S
                - 3n*sig*(q-p)*y*S - 3n*q*tau*y*y - 48n*q*k*C*y;
            const num = 4n*(G-S)*scaled - 3n*q*penalty;
            if (num <= 0n) throw Error("Nonpositive corner");
            const floor = num / (12n*q*S*S*(G-S));
            if (floor < floorMargin) floorMargin = floor;
        }
    }
    return floorMargin;
}

function check(records,C=35250000n,nMin=18n,upper=950000000n) {
    let covered=0n, boxes=0, depth=0, low=S;
    const lines=records.trim().split(/\r?\n/);
    for (const line of lines) {
        const row=line.trim().split(/\s+/).map(BigInt);
        const [t,T,...v]=row;
        if (t>covered) throw Error("Variance gap");
        const value=margin(row,C,nMin);
        if (value<low) low=value;
        const result=verify(v,T);
        boxes+=result.total;
        depth=Math.max(depth,result.depth);
        if (T>covered) covered=T;
    }
    if (covered<upper) throw Error("Incomplete variance coverage");
    return {records:lines.length,boxes,depth,marginTimes1e8:low.toString()};
}

if (require.main===module) {
    const file=require("node:path").join(__dirname,"coupled.txt");
    console.log(check(require("node:fs").readFileSync(file,"utf8")));
}

module.exports={check,verify,margin};
