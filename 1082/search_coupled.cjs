"use strict";
// Exploratory floating-point cutting-plane search. No certificate is accepted by this script.
// Call node search_coupled.cjs 0.22 0.26 0.3522
// Verify all generated rows separately and adjust the constants and coverage in the checker.
// fit() mutates no global fields for this affine variant. The preliminary margin only uses
// a grid. All the exact checks in check_coupled.cjs are still needed.
// Use a smaller interval if the returned margin is negative.
function makeSimplex(bounds,id){
const n=bounds.length;
let x=new Float64Array(n), d=new Float64Array(n*n), lam=new Float64Array(n),g=new Float64Array(n),pool=[],basic=new Int32Array(n);
let rnd=3;function random(){return ((rnd=(Math.imul(rnd,1664525)+1013904223)>>>0)+.5)/4294967296}
function add(a,b){let den=1;for(let t=0;t<a.length;t++)den=Math.max(den,Math.abs(a[t]||0));let list=[];for(let t=0;t<a.length;t++)if(a[t])list.push(t,a[t]/den);pool.push({a:list,b:b/den,bas:false})}
for(let i=0;i<n;i++){
 let [l,h]=bounds[i],a=[];a[i]=1;add(a,h);a[i]=-1;add(a,-l);x[i]=h;d[n*i+i]=1;basic[i]=2*i;pool[2*i].bas=true;lam[i]=(i===id?1:1e-8*random())
}
let tot=0;
function solve(maxiter=5000,tol=1e-7){
for(let it=0;it<maxiter;it++){
 let pick=-1, worst=-tol;
 for(let i=0;i<pool.length;i++){let row=pool[i];if(row.bas)continue;let a=row.a,b=row.b;for(let r=0;r<a.length;r+=2)b-=a[r+1]*x[a[r]];
 if(b<worst){pick=i;worst=b}}
 if(pick<0)return [true,tot,it,x[id]];
 let a=pool[pick].a;
 g.fill(0);
 for(let r=0;r<a.length;r+=2){let offset=a[r]*n,f=a[r+1];for(let i=0;i<n;i++)g[i]+=d[offset+i]*f}
 let out=-1,best=Infinity;
 for(let i=0;i<n;i++){if(g[i]>1e-11){let b=lam[i]/g[i];if(b<best){best=b;out=i}}}
 if(out<0)return [false,tot,it,x[id],worst];
 let inv=1/g[out];
 for(let i=0;i<n;i++){let u=i*n, f=d[u+out]*inv;if(f===0)continue;x[i]+=f*worst;for(let j=0;j<n;j++)d[u+j]-=f*g[j];d[u+out]=f}
 for(let i=0;i<n;i++)lam[i]=Math.max(0,lam[i]-best*g[i]);lam[out]=best;
 pool[basic[out]].bas=false;basic[out]=pick;pool[pick].bas=true;
 tot++;
}
return [false,tot,maxiter,x[id],'iters'];
}
return {x,d,solve,add,pool}
}
let knots=[0,.625,1,1.25,1.375,1.5,1.625,1.75,1.875,1.9375,2,2.0625,2.125,2.25,2.5,3,4,6,10,20];
function fit(t,T,c=.3522,J=.37,umax=1/160,steps=6,nx=75,debug=false){
let n=knots.length,bounds=[[1.001,100],[.005,10],[.00001,10],[-15,15],[0,100],...Array(5).fill([-80,80]),[0,10],[-10,10],[0,5],[-200,200],[0,10],[.00005,5],[-100,10],...Array(n).fill([-200,200]),...Array(n).fill([-200,-.00001]),...Array(n).fill([-200,200])];
let {x:v,add,pool,solve}=makeSimplex(bounds,16);
for(let u of [0,umax])for(let tt of [t,T]){let cc=c-J*u;add([9*cc-3+3*u,(1-3*u)*tt,16*c*tt,0,1,-1+u,0,-(1-u)*tt,-2*u,-tt,-2-2*tt+4*u,u*tt,2*u*tt,-cc,(1-u)*tt,tt*tt,1],-1+3*u)}
add([-9,...Array(12).fill(0),1],0)
function pcut(q,s){let q2=q*q*T+s*s*T*T/2;add([-q2,s*T*T,0,-2*q*T,-1],-q2-q*T)}
for(let q of [-1,0,1])for(let s of [0,1])pcut(q,s);
for(let y of [-1,0,1,2,4,8,12])add([-1,-y*y,0,-2*y],-.02);
function local(i,f,d,x,a,y,N){
 let r=x*x-1,l=d*d-2,q=a*y,ex=Math.max(l,2);
 let line=[-(a-3)*(a-3),-q*q,-(Math.max(l-2,0)**2),-2*(a-3)*q,0,a,a*r,a*r*r,a*l,a*r*l,a*l*l,q*r,-q*r*l,1,-a*y*y,-a*y*y*r*r];
 let j=17+i;for(let h of [r*ex*ex,(r*r-T)*ex*ex,(q-r*a)*ex]){line[j]=h*(1-f);if(f>0)line[j+1]=h*f;j+=n}
 add(line,N);
}
for(let i=0;i<n;i++){let d=knots[i];for(let x of [0,1,2,d])for(let a of [0,3,5])local(i,0,d,x,a,(x-d)**2-1,a*a*(x-d)**2)}
for(let it=0;it<50;it++){
 let res=solve(4000,1e-7);if(!res[0])return ['failure',res];
 let [G,w,k,j,pi,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau,mar]=v;
 let W=G-j*j/w,pc=(G-1)*(((.5-j)/(G-1))**2*T+(w/(G-1))**2*T*T/2)-pi;
 if(W<.02)add([-1,-((j/w)**2),0,2*j/w],-.02);
 pcut((.5-j)/(G-1),w/(G-1));
 let worst=0;
 for(let i=0;i<n;i++){
  let bad=[];
  for(let z0=0;z0<(i===n-1?5:steps);z0++){
   let f=i===n-1?0:z0/steps,d=i===n-1?knots[i]*[1,1.5,3,6,12][z0]:(1-f)*knots[i]+f*knots[i+1];
   let l=d*d-2,ex=Math.max(2,l),mix=offset=>{let j=17+offset*n+i;return v[j]*(1-f)+(f?v[j+1]*f:0)};
   let V=mix(0)*ex*ex,U=mix(1)*ex*ex,Z=mix(2)*ex;
   for(let ix=0;ix<=nx+Math.floor(nx/3)+Math.floor(nx/4)+110;ix++){
    let x=ix<=nx?ix*2/nx:ix<=nx+Math.floor(nx/3)?Math.abs(d-1.2+(ix-nx)*2.4/Math.floor(nx/3)):2*Math.pow(50,(ix-nx-Math.floor(nx/3))/Math.floor(nx/4));
    let exi=ix-nx-Math.floor(nx/3)-Math.floor(nx/4);
    if(exi>0&&exi<110)x=2+exi*.06;
    if(exi===110)x=Math.sqrt(Math.max(0,1-V/(2*U)));
    let r=x*x-1, inv=.25/Math.max(1.e-18,x*x),L=(x-d)**2-1,H=(x+d)**2-1,va=r-l;
    let c0=9*G+k*(ex-2)**2-h-V*r-U*(r*r-T),c1=Z*r-(b0+b1*r+b2*r*r+b3*l+b4*r*l+b5*l*l)-6*G,c2=Z+B*r-s*r*l+6*j;
    let wt=sig+tau*r*r,den=1+Math.abs(U)*r*r+(ex-2)**2;
    let cost=c0/den,av=0,yv=0,Nv=0;
    let a=1;
    for(let ix0=0;ix0<13;ix0++){
     if(ix0<5)a=ix0+1;else if(ix0===5)a=7;else if(ix0===6)a=12;else if(ix0===11)a=Math.max(5,Math.round(.2*l*l));else if(ix0===12)a=100000;
     let y=a===1?(c2-1-2*j)/(2*(wt+w)):(c2-2*a*(va*inv+j))/(2*(wt+a*(w+inv)));
     y=Math.max(L,Math.min(H,y));
     let N=a===1?1+y:a*a*inv*(va+y)**2;
     let A=G+2*j*y+w*y*y,D=c1-y*c2+y*y*wt,sc=(c0+a*D+a*a*A+N)/(den+a*a);
     if(sc<cost){cost=sc;av=a;yv=y;Nv=N}
     a=Math.max(5,Math.round(-.5*D/Math.max(A+inv*(va+y)**2,.01)));
    }
    if(cost<-1e-5)bad.push([cost,f,d,x,av,yv,Nv]);
    worst=Math.min(worst,cost)
   }
  }
  bad.sort((a,b)=>a[0]-b[0]);for(let j=0;j<Math.min(5,bad.length);j++)local(i,...bad[j].slice(1));
 }
 if(debug&&it%4===0)console.log([it,res,pc,worst]);
 if(it>5&&pc<1e-5&&worst>=-1e-5&&W>0||it===49)return [mar,worst,pc,res[1],Array.from(v)]
}
}

function score(v,t,c=.3522,J=.37,N=160){
 let [lo,T,G,w,k,j,pi,b0,b1,b2,b3,b4,b5,B,s,h,sig,tau,mar]=v;
 return Math.min(...[0,1/N].map(u=>{
 let Pi=(t*(.5-j)**2+w*w*t*t/2)/(G-1);
 return (h-9*G)*(c-J*u)+b0*(1-u)+b2*(1-u)*t+2*b3*u+b4*t+b5*(2+2*t-4*u)-B*u*t-2*s*u*t-(1-3*u)*(1+w*t)+3*G*(1-u)-Pi-sig*(1-u)*t-tau*t*t-16*k*c*t
 }))
}
// Spend some slack to allow for interpolation and rounding. The optional fraction
// argument interpolates between the raw solution (0) and the padded solution (1).
function adjust(v,t,T,c=.3522,J=.37,N=160,p=.03){
 let x=[t,T,...v],m=Math.min(score(x,t,c,J,N),score(x,T,c,J,N));
 let q=m*p/(T*(1+T));
 for(let i=39;i<59;i++)x[i]-=q;
 x[15]-=m*.90+8*q*T;
 x[4]+=2.4*q*T;
 x[2]+=m/3;x[3]+=m*.025/T;x[17]+=m*.025/(T*T);
 return x.map(y=>Math.round(y*1e8))
}

function candidate(t,T,c=.3522,steps=8,nx=90,fraction=.65,J=1/3,N=18) {
 const answer=fit(t,T,c,J,1/N,steps,nx,false)
 if(answer[0]==='failure'||answer[0]<=0)throw Error('No sampled margin '+JSON.stringify(answer.slice(0,4)))
 let v=answer[4],r=adjust(v,t,T,c,J,N),s=[t,T,...v]
 const row=r.map((z,i)=>Math.round(z*fraction+s[i]*1e8*(1-fraction)))
 row[6]=row[18]=0
 return row
}
if(require.main===module){
 let args=process.argv.slice(2).map(Number)
 if(args.length<2)throw Error("Supply t and T")
 console.log(candidate(...args).join(" "))
}
module.exports={fit,adjust,candidate}
