"use strict";

// Floating-point coefficient search for Orders68.md. Never used by the proof checker.
// Run node search_68.cjs > candidate68.txt to write the candidate JSON lines,
// or node search_68.cjs 2 to print only the zero-based job 2. Use check_68.cjs
// on the resulting candidate records before drawing any conclusions.
// With another JS runtime, small numerical differences may change the output.
//
// Rows a*x <= b are stored sparsely. The initial basis contains the upper
// variable bounds. Dual simplex starts with the objective on coordinate id
// plus a small deterministic perturbation. d is the inverse basis, stored
// densely. Each pivot puts a violated constraint into the basis, maintaining dual
// feasibility by the usual ratio test. New cuts reuse the current basis.
const S=100000000n;


function makeSimplex(bounds,id) {
    const n=bounds.length;
    let x=new Float64Array(n), d=new Float64Array(n*n), lam=new Float64Array(n),g=new Float64Array(n),pool=[],basic=new Int32Array(n);
    let rnd=3;
    function random() {
        return ((rnd=(Math.imul(rnd,1664525)+1013904223)>>>0)+.5)/4294967296
    }
    function add(a,b) {
        let den=1;
        for(let t=0;t<a.length;t++)den=Math.max(den,Math.abs(a[t]||0));
        let list=[];
        for(let t=0;t<a.length;t++)if(a[t])list.push(t,a[t]/den);
        pool.push({a:list,b:b/den,bas:false})
    }
    for(let i=0;i<n;i++) {
        let [l,h]=bounds[i],a=[];
        a[i]=1;
        add(a,h);
        a[i]=-1;
        add(a,-l);
        x[i]=h;
        d[n*i+i]=1;
        basic[i]=2*i;
        pool[2*i].bas=true;
        lam[i]=(i===id?1:1e-8*random())
    }
    let tot=0;
    function solve(maxiter=5000,tol=1e-7) {
        for(let it=0;it<maxiter;it++) {
            let pick=-1, worst=-tol;
            let stride=1+Math.floor(pool.length/320);
            for(let phase=0;phase<stride&&pick<0;phase++)for(let i=(phase+it)%stride;i<pool.length;i+=stride) {
                let row=pool[i];
                if(row.bas)continue;
                let a=row.a,b=row.b;
                for(let r=0;r<a.length;r+=2)b-=a[r+1]*x[a[r]];
                if(b<worst) {
                    pick=i;
                    worst=b
                }
            }
            if(pick<0)return [true,tot,it,x[id]];
            let a=pool[pick].a;
            g.fill(0);
            for(let r=0;r<a.length;r+=2) {
                let offset=a[r]*n,f=a[r+1];
                for(let i=0;i<n;i++)g[i]+=d[offset+i]*f
            }
            let out=-1,best=Infinity;
            for(let i=0;i<n;i++) {
                if(g[i]>1e-11) {
                    let b=lam[i]/g[i];
                    if(b<best) {
                        best=b;
                        out=i
                    }
                }
            }
            if(out<0)return [false,tot,it,x[id],worst];
            let inv=1/g[out];
            for(let i=0;i<n;i++) {
                let u=i*n, f=d[u+out]*inv;
                if(f===0)continue;
                x[i]+=f*worst;
                for(let j=0;j<n;j++)d[u+j]-=f*g[j];
                d[u+out]=f
            }
            for(let i=0;i<n;i++)lam[i]=Math.max(0,lam[i]-best*g[i]);
            lam[out]=best;
            pool[basic[out]].bas=false;
            basic[out]=pick;
            pool[pick].bas=true;
            tot++;
        }
        return [false,tot,maxiter,x[id],'iters'];
    }
    return {x,d,solve,add,pool};
}

const defaultKnots=[0,.625,1,1.25,1.375,1.5,1.625,1.75,1.875,1.9375,2,2.0625,2.125,2.25,2.375,2.5,2.75,3,3.5,4,5,6,10,20];
function fit(t,T,steps,nx,Dmax,nmin,nmax,debug=false,Dmin=1.6875)  {
    let c=6/17,J=0,knots=defaultKnots.slice();
    function Cbeta(n) {
        let b=0;
        for(let j=1;j<n;j++) b=Math.max(b,Math.floor(6*j/17)*(n-j)/(n*j));
        return b;
    }
    let Xmax=Math.ceil(16*Math.sqrt(1+Math.sqrt((nmax-1)*T)))/16;
    let AD=4*c-2/nmax,BD=1-2*c+1/nmax;
    let diam0=Dmin,dlist=[diam0,...[2,2.25,2.5,3,4,6,10,20].filter(q=>q>diam0&&q<Dmax)];
    dlist.push(Dmax);
    knots=knots.filter(z=>z<Dmax);
    knots.push(Dmax);
    let nd=knots.length;
    knots.push(...dlist);
    // Variables 0..16 are the energy and scalar coefficients, the penalty slot
    // (zero here), and a common margin. Then come the three blocks of spline
    // values. The final block carries h_D, p_D, q_D and two unused variables
    // inherited from the variable-tangent version of this search.
    let n=knots.length,bounds=[[1.001,100],[.005,10],[.00001,10],[-15,15],[0,100],...Array(5).fill([-80,80]),[0,10],[-10,10],[0,5],[-200,200],[0,10],[.00005,5],[-100,10],...Array(n).fill([-80,80]),...Array(n).fill([-80,-.00001]),...Array(n).fill([-80,80])];
    bounds.push([0,400],[0,200],[0,200],[.005,.5],[.001,100]);
    let p0=17+3*n;
    let {x:v,add,pool,solve}=makeSimplex(bounds,16);
    // Endpoint inequalities for the mean energy.
    for(let u of [1/nmin,1/nmax])for(let tt of [t,T]) {
        let cc=c-J*u;
        add([9*cc-3+3*u,(1-3*u)*tt,16*Cbeta(Math.round(1/u))*tt,0,1,-1+u,0,-(1-u)*tt,-2*u,-tt,-2-2*tt+4*u,u*tt,2*u*tt,-cc,(1-u)*tt,tt*tt,1,...Array(3*n).fill(0),-u],-1+3*u)
    }
    add([-9,...Array(12).fill(0),1],0)
    let A=Math.ceil(16*Math.sqrt(2*(nmax-2)*T))/16;
    // Enforce G-w+(j-w)z >= 1/(4w) by adding linear tangent cuts.
    function pcut(q) {
        for(let z of [-2,A])add([-1,1+z-q*q,0,-z],-q-.005)
    }
    for(let q of [.1,.25,.5,1,2,3,5,10,20])pcut(q);
    for(let y of [-1,0,1,2,4,8,12])add([-1,-y*y,0,-2*y],-.02);
    // Each violating sample supplies one linear inequality at a fixed cell.
    function local(i,f,d,x,a,y,N) {
        let r=x*x-1,l=d*d-2,q=a*y,ex=Math.max(l,2);
        let line=[-(a-3)*(a-3),-q*q,-(Math.max(l-2,0)**2),-2*(a-3)*q,0,a,a*r,a*r*r,a*l,a*r*l,a*l*l,q*r,-q*r*l,1,-a*y*y,-a*y*y*r*r];
        let j=17+i;
        for(let h of [r*ex*ex,(r*r-T)*ex*ex,(q-r*a)*ex]) {
            line[j]=h*(1-f);
            if(f>0)line[j+1]=h*f;
            j+=n
        }
        if(i>=nd) {
            line[p0]=1;
            line[p0+1]=AD-a;
            line[p0+2]=(a===0?1:0)-BD
        }
        add(line,N);
    }
    for(let i=0;i<n;i++) {
        let d=knots[i];
        for(let x of [0,1,2,Math.min(Xmax,d)])for(let a of [0,3,5])local(i,0,d,x,a,(x-d)**2-1,a*a*(x-d)**2)
    }
    // Re-solve after separating the previous candidate against the sample grid.
    // At each d and X minimize over y, trying several integer degrees and local
    // quadratic minimizers. Include the limiting point just below 3d^2=K^2.
    for(let it=0;it<50;it++) {
        let res=solve(6500,1e-7);
        if(!res[0])return ['failure',res];
        let [G,w,k,j,pi,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau,mar]=v;
        let W=G-j*j/w,a0=v[p0+3],D0=v[p0+4],pc=Math.max(-2*(w-j),A*(w-j))+w+.25/w-G;
        if(W<.02)add([-1,-((j/w)**2),0,2*j/w],-.02);
        pcut(.5/w);
        let worst=0;
        for(let i=0;i<n;i++) {
            let bad=[];
            for(let z0=0;z0<((i===n-1||i===nd-1)?1:steps+1);z0++) {
                let f=(i===n-1||i===nd-1)?0:z0/steps,d=(i===n-1||i===nd-1)?knots[i]*1:(1-f)*knots[i]+f*knots[i+1];
                if(z0===steps) {
                    if(i>=nd||knots[i]*Math.sqrt(3)>Dmax||knots[i+1]*Math.sqrt(3)<Dmax)continue;
                    d=Dmax/Math.sqrt(3)-1e-10;
                    f=(d-knots[i])/(knots[i+1]-knots[i])
                }
                let l=d*d-2,ex=Math.max(2,l),mix=offset=>{let j=17+offset*n+i;
                return v[j]*(1-f)+(f?v[j+1]*f:0)};
                let V=mix(0)*ex*ex,U=mix(1)*ex*ex,Z=mix(2)*ex;
                for(let ix=0;ix<=nx+Math.floor(nx/2)+1;ix++) {
                    let x=ix<=nx?ix*Math.min(3,Xmax)/nx:3+(Xmax-3)*(ix-nx)/Math.floor(nx/2);
                    if(ix===nx+Math.floor(nx/2)+1)x=Math.min(Xmax,Math.sqrt(Math.max(0,1-V/(2*U))));
                    let r=x*x-1, inv=.25/Math.max(1.e-18,x*x),L=(x-d)**2-1,H=(x+d)**2-1,va=r-l;
                    let c0=9*G+k*(ex-2)**2-h-V*r-U*(r*r-T),c1=Z*r-(b0+b1*r+b2*r*r+b3*l+b4*r*l+b5*l*l)-6*G,c2=Z+B*r-s*r*l+6*j;
                    let wt=sig+tau*r*r,den=1+Math.abs(U)*r*r+(ex-2)**2;
                    let cost=(c0-(i>=nd?v[p0]+AD*v[p0+1]+(1-BD)*v[p0+2]:0))/den,av=0,yv=0,Nv=0;
                    let a=1;
                    for(let ix0=0;ix0<13;ix0++) {
                        if(ix0<5)a=ix0+1;
                        else if(ix0===5)a=7;
                        else if(ix0===6)a=12;
                        else if(ix0===11)a=Math.max(5,Math.round(.2*l*l));
                        else if(ix0===12)a=100000;
                        let y=a===1?(c2-1-2*j)/(2*(wt+w)):(c2-2*a*(va*inv+j))/(2*(wt+a*(w+inv)));
                        y=Math.max(L,Math.min(H,y));
                        let delta=i>=nd?d*d/4:(3*d*d>Dmax*Dmax?Dmax*Dmax/4:d*d);
                        if(a>=2&&d*d>delta&&x>0) {
                            let mid=x*x+d*d-1, rad=2*x*Math.sqrt(d*d-delta);
                            if(y>mid-rad&&y<mid+rad)y=Math.max(mid-rad,Math.min(mid+rad,(c2-a-2*a*j)/(2*(wt+a*w))));
                        }
                        let N=a===1?1+y:Math.max(a*a*inv*(va+y)**2,a*a*(1+y-delta));
                        let A=G+2*j*y+w*y*y,D=c1-y*c2+y*y*wt,sc=(c0+a*D+a*a*A+N-(i>=nd?v[p0]+(AD-a)*v[p0+1]-BD*v[p0+2]:0))/(den+a*a);
                        if(sc<cost) {
                            cost=sc;
                            av=a;
                            yv=y;
                            Nv=N
                        }
                        a=Math.max(5,Math.round(-.5*D/Math.max(A+inv*(va+y)**2,.01)));
                    }
                    if(cost<-2e-5)bad.push([cost,f,d,x,av,yv,Nv]);
                    worst=Math.min(worst,cost)
                }
            }
            bad.sort((a,b)=>a[0]-b[0]);
            for(let j=0;j<Math.min(4,bad.length);j++)local(i,...bad[j].slice(1));
        }
        if(debug&&it%4===0)console.error([it,res,pc,worst]);
        if(it>5&&pc<2e-5&&worst>=-2e-5&&W>0||it===49)return [mar,worst,pc,res[1],Array.from(v),knots,nd]
    }
}


function margin(row,lo=row.t) {
    const [G,w,k,j,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau,hD,pD,qD]=row.p;
    if (G<=S || w<=0n || [k,b5,s,sig,tau,pD,qD].some(v=>v<0n)) throw Error("Sign check");
    const Q=4n*w*(G-w)-S*S, Z=4n*w*(w-j);
    if (Q+2n*Z<0n || (Z>0n && (Q<0n || Q*Q*S<2n*BigInt(row.nhi-2)*row.T*Z*Z))) {
        return -2n;
    }
    let floor=100n*S;
    for (const N of [BigInt(row.nlo),BigInt(row.nhi)]) for (const y of [lo,row.T]) {
        const K=6n*N/17n;
        const c0=K*h-(9n*K-3n*N+3n)*G+hD+(N-1n)*b0+2n*b3+(2n*N-4n)*b5-(N-3n)*S;
        const c1=(N-1n)*b2+N*b4+2n*N*b5-B-2n*s-(N-3n)*w-(N-1n)*sig;
        const num=3n*S*S*c0+S*y*(3n*c1-16n*(N-3n)*k)-3n*N*tau*y*y;
        if (num<=0n) return -1n;
        const q=num/(3n*N*S*S);
        if (q<floor) floor=q;
    }
    return floor;
}


// Spend a fraction of the fitted margin on local polynomial slack.

function packRow(input,eta=.8){
 let [[m,err,pc,iter,v,knots,nd,xk],lo,hi,cap,nlo,nhi]=input;
 let n=knots.length,j=17+3*n;
 let p=[...v.slice(0,4),...v.slice(5,16),...v.slice(j,j+3)];
 let vx=v.slice(17,17+n),ux=v.slice(17+n,17+2*n),zi=v.slice(17+2*n,j);
 if(!xk)xk=[0,Math.ceil(16*Math.sqrt(1+Math.sqrt((nhi-1)*hi)))/16];
 let g=m*eta;
 let b=g*.03/hi/(1+hi);
 ux=ux.map(x=>x-b);
 p[12]-=g+8*b*hi;p[0]+=g*.47;p[1]+=g*.04/hi;p[2]+=2.3*b*hi;p[14]+=g*.035/(hi*hi);
 let exact=x=>BigInt(Math.round(x*1e8));
 return {nlo,nhi,t:exact(lo),T:exact(hi),cap:Math.round(cap*16),nd,dk:knots.map(x=>Math.round(16*x)),xk:xk.map(x=>Math.round(16*x)),
        p:p.map(exact),vx:vx.map(exact),ux:ux.map(exact),zi:zi.map(exact)}
}
function serialize(row){return JSON.stringify(row,(k,v)=>typeof v==='bigint'?Number(v):v)}



function candidate(input,lo=input[1],eta=.95,padding=[.42,.34,.11]) {
    const fit=input[0];
    if (fit[0]==="failure") throw Error("Simplex failure "+JSON.stringify(fit[1]));
    const adjusted=[fit.slice(),lo,...input.slice(2)];
    const raw=packRow(adjusted,0);
    const unpadded=Number(margin(raw))/1e8;
    if (unpadded<=0) throw Error("Fitted constants do not pass the endpoint test");
    adjusted[0][0]=unpadded;
    const row=packRow(adjusted,eta), m=Number(margin(row));
    if (m<=0) throw Error("No margin after first padding");
    row.p[12]-=BigInt(Math.floor(m*padding[0]*17/6));
    row.p[2]+=BigInt(Math.floor(m*padding[1]*1e8/(16/3*Number(row.T))));
    row.p[15]-=BigInt(Math.floor(m*padding[2]*row.nlo));
    if (margin(row)<=0n) throw Error("No margin after second padding");
    return row;
}


// Each job gives the lower and upper variance endpoints followed by
// the number of samples per knot interval, the radius resolution, and
// optionally the first padding fraction eta.
const jobs = [
    [0,.15,7,103],
    [.15,.20,7,103],
    [.20,.236,8,114],
    [.236,.265,8,114],
    [.265,.34,7,103],
    [.34,.435,7,103],
    [.435,.55,7,103],
    [.55,.72,7,110,.10],
    [.72,.95,7,110],
    [.95,1.3,7,110],
    [1.3,1.85,7,110],
    [1.85,2.65,7,110],
    [2.65,3.8,7,110],
    [3.8,5.4,7,110],
    [5.4,7.4,7,110],
    [7.4,9,7,110]
];

function search(job, nlo=51, nhi=68, debug=false) {
    const [lo,hi,steps,nx,eta=.95]=job;
    const Dmax=Math.ceil(16*Math.sqrt(4+4*Math.sqrt((nhi-6)*hi/6)))/16;
    const solution=fit(lo,hi,steps,nx,Dmax,nlo,nhi,debug);
    return candidate([solution,lo,hi,Dmax,nlo,nhi],lo,eta);
}

module.exports={makeSimplex,fit,candidate,serialize,jobs,search};

if (require.main===module) {
    const indexes=process.argv.length>2 ? process.argv.slice(2).map(Number) : jobs.map((_,i)=>i);
    for (const i of indexes) {
        if (!Number.isInteger(i) || !jobs[i]) throw Error("Invalid job index");
        const row=search(jobs[i]);
        console.log(serialize(row));
    }
}
