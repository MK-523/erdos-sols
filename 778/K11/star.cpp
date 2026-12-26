// Exploratory strategy search for the eleven-vertex clique game.
// Vertex 10 is the center. All masks for core edges have 45 bits.
// Any failed branch (including a budget hit) is inconclusive.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>
#include <array>
#include <ctime>
#include <tuple>
using namespace std;
using U=uint64_t;
constexpr int N=10,E=45,M=1023;
constexpr U F=(U(1)<<E)-1;
int I[N][N],v[E],w[E],sm[E];
U edgeMask[1024],tri[120],five[252];
int pc(U a){return __builtin_popcountll(a);}
int ix(U a){return __builtin_ctzll(a);}
U bit(int x){return U(1)<<x;}
void init(){
 int e=0;
 for(int i=1;i<N;i++)for(int j=0;j<i;j++){
   v[e]=j;w[e]=i;sm[e]=(1<<i)|(1<<j);I[i][j]=I[j][i]=e++;
 }
 int a=0,b=0;
 for(int m=0;m<1024;m++){
   U t=0;for(int i=0;i<E;i++)if((sm[i]&m)==sm[i])t|=bit(i);
   edgeMask[m]=t;if(pc(m)==3)tri[a++]=t;if(pc(m)==5)five[b++]=t;
 }
}
struct Safety{
 int p=0,g[E]={},h=0,high=0;
 U threat=0;
 bool bad=false;
 void add(U t,U a,U b){
   if(t&b)return;
   U z=t&~a;
   int n=pc(z);if(!n){bad=true;return;}
   if(n==1)threat|=z;
   int k=1024>>n;p+=k;
   for(;z;z&=z-1)g[ix(z)]+=k;
 }
 Safety(U a,U b,const vector<U>&extra){
   for(U t:five)add(t,a,b);
   for(U t:extra)add(t,a,b);
   for(int i=0;i<E;i++)if(g[i]>h)h=g[i],high=i;
   if(pc(threat)>1)bad=true;
 }
};
struct Moves{
 int key[E]={};
 U opt=0;
 int take(){int i=ix(opt);for(U z=opt;z;z&=z-1)if(key[ix(z)]>key[i])i=ix(z);opt^=bit(i);return i;}
};
struct Attack{
 bool won=false;U now=0,fork=0,stops=F,nb[E]={};int base[E]={};
 Attack(U r,U b,const vector<U>&goals){
   for(U t:goals){
     if(t&r)continue;
     U z=t&~b;
     if(!z){won=true;return;}
     if(pc(z)==1)now|=z;
     else if(pc(z)==2){int i=ix(z),j=ix(z&(z-1));nb[i]|=bit(j);nb[j]|=bit(i);}
     else for(;z;z&=z-1)base[ix(z)]++;
   }
   if(now)stops=pc(now)>1?0:now;
   for(int i=0;i<E;i++)if(pc(nb[i])>=2){
     fork|=bit(i);stops&=bit(i)|(pc(nb[i])==2?nb[i]:0);
   }
 }
};
struct Solver{
 vector<U> goals,extra;
 U possible=0;
 int calls=0,budget,width=45,guards=0,success=0;
 int stopDepth=16,guardLimit=1200,current=0;
 int first=0;
 // Necessary before commencing an attack with four moves left.
 bool canFinish(U r,U b,int moves){
   Attack h(r,b,goals);
   if(h.won||h.now)return true;
   if(moves<=1)return false;
   if(h.fork)return true;
   if(moves==2)return false;
   for(U z=possible&~(r|b);z;z&=z-1){
     U x=z&-z;
     Attack v(r,b|x,goals);
     if(!v.stops)return true;
     if(moves==3)continue;
     bool ok=true;
     for(U m=v.stops&possible&~(r|b|x);m;m&=m-1)
       if(!canFinish(r|(m&-m),b|x,3)){ok=false;break;}
     if(ok)return true;
   }
   return false;
 }
 Solver(int Y,int S,int limit):budget(limit){
   int X=M^Y;possible=edgeMask[Y];
   for(U t:tri)if((t&possible)==t)goals.push_back(t);
   // Pair free spokes, leaving at most one singleton. Include each
   // four-set that Alice could still connect to the center.
   int A=X^S,p=0,q=0;
   if(pc(A)>=2){p=A&-A;A^=p;p|=A&-A;A=A&(A-1);}
   if(pc(A)>=2){q=A&-A;A^=q;q|=A&-A;}
   for(int m=X;m;m=(m-1)&X)if(pc(m)==4&&(!p||(m&p)!=p)&&(!q||(m&q)!=q))
      extra.push_back(edgeMask[m]);
 }
 // Alice moves next. Check every dangerous edge, with an explicit blue response.
 bool guard(U r,U b,int d){
   if(++calls>budget||++current>guardLimit)return false;
   guards++;
   Safety h(r,b,extra);
   if(h.bad||h.threat)return false;
   if(h.p+h.h<1024)return true;
   if(!d)return false;
   Moves red;red.opt=F&~(r|b);
   for(int i=0;i<E;i++)red.key[i]=h.g[i];
   while(red.opt){
     int i=red.take();
     if(h.p+h.g[i]<1024)break;
     U a=r|bit(i);
     Safety k(a,b,extra);
     if(k.bad||!k.h)return false;
     U x=k.threat?k.threat:bit(k.high);
     if(!guard(a,b|x,d-1))return false;
   }
   return true;
 }
 bool bob(U r,U b,int d){
   if(++calls>budget)return false;
   Attack f(r,b,goals);
   if(d>=4&&pc(b)==1 && !(possible&b) && !canFinish(r,b,4) && d==4)return false;
   if(!d||(!f.now&&(d==1||(d==2&&!f.fork))))return false;
   Safety h(r,b,extra);
   if(h.bad)return false;
   if(f.now&&h.p+h.h<1024)return true;
   if(d>=2&&f.fork&&h.p+3*h.h<1024)return true;
   Moves blue;
   blue.opt=h.threat?h.threat:(((d<=4&&(!f.now && !f.fork))?possible:F)&~(r|b));
   if(d==1)blue.opt&=f.now;
   if(d==2&&!f.now)blue.opt&=f.fork;
   for(int i=0;i<E;i++){
     U x=bit(i);
     blue.key[i]=h.g[i]+((f.now&x)?100000:(f.fork&x)?5000:f.nb[i]?1000:0)+(first==0?10:first==1?0:35)*f.base[i];
     if(d>4 && !b && h.p>=875 && h.g[i]>=h.h*9/10)blue.key[i]+=1500;
   }
   int tried=0;
   while(blue.opt&&calls<budget){
     int i=blue.take();U x=bit(i),c=b|x;
     if(f.now&x){
       if(h.p-h.g[i]+h.h<1024)return true;
       current=0;if(guard(r,c,stopDepth))return true;
       continue;
     }
     Attack g(r,c,goals);
     if((d==3&&g.stops)||(d==2&&pc(g.now)<2))continue;
     if(d==5 && !b && !(possible&x) && !canFinish(r,c,4))continue;
     if(d==4 && g.stops){
       bool winnable=true;
       for(U z=g.stops&possible&~(r|c);z;z&=z-1)
         if(!canFinish(r|(z&-z),c,3)){winnable=false;break;}
       if(!winnable)continue;
     }
     if(++tried>width)break;
     if(d>4&&!b&&tried>10)break;
     Moves red;red.opt=F&~(r|c);
     for(int j=0;j<E;j++)red.key[j]=h.g[j]+((g.now&bit(j))?5000:0)+((g.stops&bit(j))?2000:0);
     bool ok=true;
     while(red.opt){
       int j=red.take();U y=bit(j);
       if((g.now&~y)&&h.p-h.g[i]+h.g[j]+2*h.h<1024)continue;
       if(!bob(r|y,c,d-1)){ok=false;break;}
     }
     if(ok)return true;
   }
   return false;
 }
};

namespace Whole {

using U=uint64_t;
constexpr int N=10,E=55,M=1023;
constexpr U F=(U(1)<<E)-1;
int I[N][N],v[E],w[E],sm[E];
U edgeMask[1024],tri[120],five[252];
int pc(U a){return __builtin_popcountll(a);}
int ix(U a){return __builtin_ctzll(a);}
U bit(int x){return U(1)<<x;}
void init(){
 int e=0;
 for(int i=1;i<N;i++)for(int j=0;j<i;j++){
   v[e]=j;w[e]=i;sm[e]=(1<<i)|(1<<j);I[i][j]=I[j][i]=e++;
 }
 int a=0,b=0;
 for(int m=0;m<1024;m++){
   U t=0;for(int i=0;i<45;i++)if((sm[i]&m)==sm[i])t|=bit(i);
   edgeMask[m]=t;if(pc(m)==3)tri[a++]=t;if(pc(m)==5)five[b++]=t;
 }
}
struct Safety{
 int p=0,g[E]={},h=0,high=0;
 U threat=0;
 bool bad=false;
 void add(U t,U a,U b){
   if(t&b)return;
   U z=t&~a;
   int n=pc(z);if(!n){bad=true;return;}
   if(n==1)threat|=z;
   int k=1024>>n;p+=k;
   for(;z;z&=z-1)g[ix(z)]+=k;
 }
 Safety(U a,U b,const vector<U>&extra){
   for(U t:five)add(t,a,b);
   for(U t:extra)add(t,a,b);
   for(int i=0;i<E;i++)if(g[i]>h)h=g[i],high=i;
   if(pc(threat)>1)bad=true;
 }
};
struct Moves{
 int key[E]={};
 U opt=0;
 int take(){int i=ix(opt);for(U z=opt;z;z&=z-1)if(key[ix(z)]>key[i])i=ix(z);opt^=bit(i);return i;}
};
struct Attack{
 bool won=false;U now=0,fork=0,stops=F,nb[E]={};int base[E]={};
 Attack(U r,U b,const vector<U>&goals){
   for(U t:goals){
     if(t&r)continue;
     U z=t&~b;
     if(!z){won=true;return;}
     if(pc(z)==1)now|=z;
     else if(pc(z)==2){int i=ix(z),j=ix(z&(z-1));nb[i]|=bit(j);nb[j]|=bit(i);}
     else if(pc(z)==3)for(;z;z&=z-1)base[ix(z)]++;
   }
   if(now)stops=pc(now)>1?0:now;
   for(int i=0;i<E;i++)if(pc(nb[i])>=2){
     fork|=bit(i);stops&=bit(i)|(pc(nb[i])==2?nb[i]:0);
   }
 }
};
struct Solver{
 vector<U> goals,extra;
 U possible=0;
 int calls=0,budget,width=45,guards=0,success=0;
 int stopDepth=16,guardLimit=1200,current=0;
 int first=0;
 // Necessary before commencing an attack with four moves left.
 bool canFinish(U r,U b,int moves){
   Attack h(r,b,goals);
   if(h.won||h.now)return true;
   if(moves<=1)return false;
   if(h.fork)return true;
   if(moves==2)return false;
   for(U z=possible&~(r|b);z;z&=z-1){
     U x=z&-z;
     Attack v(r,b|x,goals);
     if(!v.stops)return true;
     if(moves==3)continue;
     bool ok=true;
     for(U m=v.stops&possible&~(r|b|x);m;m&=m-1)
       if(!canFinish(r|(m&-m),b|x,3)){ok=false;break;}
     if(ok)return true;
   }
   return false;
 }
 Solver(int Y,int S,int limit):budget(limit){
   int X=M^Y,V=M^S;
   for(int m=V;m;m=(m-1)&V)if(pc(m)==3){
      U t=edgeMask[m]|(U(m&X)<<45);
      goals.push_back(t);possible|=t;
   }
   for(int m=X;m;m=(m-1)&X)if(pc(m)==4)extra.push_back(edgeMask[m]|(U(m&V)<<45));
   allowed=(bit(45)-1)|(U(V&X)<<45);
 }
 U allowed;
 // Alice moves next. Check every dangerous edge, with an explicit blue response.
 bool guard(U r,U b,int d){
   if(++calls>budget||++current>guardLimit)return false;
   guards++;
   Safety h(r,b,extra);
   if(h.bad||h.threat)return false;
   if(h.p+h.h<1024)return true;
   if(!d)return false;
   Moves red;red.opt=allowed&~(r|b);
   for(int i=0;i<E;i++)red.key[i]=h.g[i];
   while(red.opt){
     int i=red.take();
     if(h.p+h.g[i]<1024)break;
     U a=r|bit(i);
     Safety k(a,b,extra);
     if(k.bad||!k.h)return false;
     U x=k.threat?k.threat:bit(k.high);
     if(!guard(a,b|x,d-1))return false;
   }
   return true;
 }
 bool bob(U r,U b,int d){
   if(++calls>budget)return false;
   Attack f(r,b,goals);
   
   if(!d||(!f.now&&(d==1||(d==2&&!f.fork))))return false;
   Safety h(r,b,extra);
   if(h.bad)return false;
   if(f.now&&h.p+h.h<1024)return true;
   if(d>=2&&f.fork&&h.p+3*h.h<1024)return true;
   Moves blue;
   blue.opt=h.threat?h.threat:(((d<=4&&(!f.now && !f.fork))?possible:allowed)&~(r|b));
   if(d==1)blue.opt&=f.now;
   if(d==2&&!f.now)blue.opt&=f.fork;
   for(int i=0;i<E;i++){
     U x=bit(i);
     blue.key[i]=h.g[i]+((f.now&x)?100000:(f.fork&x)?5000:f.nb[i]?1000:0)+(first==0?10:first==1?0:35)*f.base[i];
     if(d>4 && !b && h.p>=875 && h.g[i]>=h.h*9/10)blue.key[i]+=1500;
   }
   int tried=0;
   while(blue.opt&&calls<budget){
     int i=blue.take();U x=bit(i),c=b|x;
     if(f.now&x){
       if(h.p-h.g[i]+h.h<1024)return true;
       current=0;if(guard(r,c,stopDepth))return true;
       continue;
     }
     Attack g(r,c,goals);
     if((d==3&&g.stops)||(d==2&&pc(g.now)<2))continue;
     
     if(d==4 && g.stops){
       bool winnable=true;
       for(U z=g.stops&possible&~(r|c);z;z&=z-1)
         if(!canFinish(r|(z&-z),c,3)){winnable=false;break;}
       if(!winnable)continue;
     }
     if(++tried>width)break;
     if(d>4&&!b&&tried>30)break;
     Moves red;red.opt=allowed&~(r|c);
     for(int j=0;j<E;j++)red.key[j]=h.g[j]+((g.now&bit(j))?5000:0)+((g.stops&bit(j))?2000:0);
     bool ok=true;
     while(red.opt){
       int j=red.take();U y=bit(j);
       if((g.now&~y)&&h.p-h.g[i]+h.g[j]+2*h.h<1024)continue;
       if(!bob(r|y,c,d-1)){ok=false;break;}
     }
     if(ok)return true;
   }
   return false;
 }
};

}

using State=tuple<U,int,int>;
// Degree refinement. Sorting can miss isomorphisms but compares full graphs.
State normal(U r,int Y,int S){
 int a[10]={},b[10]={},q[10],p[10]={};
 for(U m=r;m;m&=m-1){int e=ix(m);a[v[e]]|=1<<w[e];a[w[e]]|=1<<v[e];}
 for(int i=0;i<N;i++){
    q[i]=i;b[i]=((Y>>i&1)*2+(S>>i&1))*1000+100*pc(a[i]&Y)+10*pc(a[i]&S)+pc(a[i]);
 }
 for(int i=0;i<N;i++){
   p[i]=100000*b[i];for(int m=a[i];m;m&=m-1)p[i]+=b[ix(m)];
 }
 stable_sort(q,q+N,[&](int i,int j){return p[i]>p[j];});
 U z=0;int W=0,D=0;
 for(int i=0;i<N;i++){
   if(Y>>q[i]&1)W|=1<<i;
   if(S>>q[i]&1)D|=1<<i;
   for(int j=0;j<i;j++)if(a[q[i]]>>q[j]&1)z|=bit(I[i][j]);
 }
 return {z,W,D};
}
int cutoff=40000,phaseLimit=7;
long long total=0,hard=0,gs=0;
struct Stats{int tried=0,ok=0,tmo=0,dead=0;long long used=0;};
Stats stats[11][12];
void report(){
 printf("seconds %.2f calls %lld guards %lld skipped %lld\n",double(clock())/CLOCKS_PER_SEC,total,gs,hard);
 for(int t=0;t<=10;t++)for(int j=0;j<=11;j++){
    Stats s=stats[t][j];if(s.tried)printf("Y%d red%d cases %d ok %d budget %d unresolved %d calls %lld\n",t,j,s.tried,s.ok,s.tmo,s.dead,s.used);
 }
 fflush(stdout);
}

map<State,bool> memo;
int mode=0,shift=0;
long long limit=105000000;
bool solve(State key){
 auto [r,Y,S]=key;
 int t=pc(Y);
 if(total>limit)return false;
 auto it=memo.find(key);if(it!=memo.end())return it->second;
 auto out=[&](bool ok){
    if(!ok&&total<=limit&&hard++<300)
       printf("fail Y=%d S=%d R=%llu calls=%lld\n",Y,S,(unsigned long long)r,total);
    memo[key]=ok;
    return ok;
 };
 Stats&s=stats[t][pc(r)];s.tried++;
 if(t==1&&pc(S)==2&&shift)return out(solve(normal(3,1,0)));
 auto test=[&](int d,int budget,int variety,int guards){
    Solver a(Y,S,budget);a.first=variety;a.guardLimit=guards;
    bool ok=a.bob(r,0,d);
    if(a.calls>a.budget)s.tmo++;
    s.used+=a.calls;total+=a.calls;gs+=a.guards;
    if(ok)s.ok++;
    return ok;
 };
 if(t>=5){
   if(test(4,cutoff,0,2400))return out(true);
   if(test(5,t==5?cutoff:2*cutoff,1,400))return out(true);
 }
 vector<pair<int,int>> opts;
 for(int i=0;i<10;i++)if(!((Y|S)>>i&1)){
   int cost=0;
   for(int k=0;k<10;k++)if(i!=k&&(r>>I[i][k]&1))
     cost+=((mode&&t<5)?10:-10)+100*(Y>>k&1)+(S>>k&1);
   opts.emplace_back(cost,i);
 }
 sort(opts.begin(),opts.end());
 if(t>=6 && (opts.empty()||t>=phaseLimit)){
   if(test(4,4*cutoff,0,4*cutoff)||test(5,4*cutoff,0,3*cutoff)||test(6,5*cutoff,1,2*cutoff))return out(true);
 }
 if(t>=6){
    for(int d=5;d<=6;d++){
      Whole::Solver a(Y,S,30000);
      a.guardLimit=2300;
      bool ok=a.bob(r,0,d);
      total+=a.calls;gs+=a.guards;s.used+=a.calls;
      if(ok){s.ok++;return out(true);}
    }
 }
 if(t<phaseLimit){
  for(auto [cost,i]:opts){
    int B=Y|(1<<i);
    vector<pair<int,State>> children;
    for(int k=0;k<10;k++)if(!((B|S)>>k&1))children.emplace_back(-1,normal(r,B,S|(1<<k)));
    for(U z=F^r;z;z&=z-1){
      int j=ix(z);
      int priority=10*pc(B&sm[j]);
      for(U h=r;h;h&=h-1)priority+=pc(sm[ix(h)]&sm[j]);
      children.emplace_back(priority,normal(r|(z&-z),B,S));
    }
    sort(children.rbegin(),children.rend());
    children.erase(unique(children.begin(),children.end()),children.end());
    bool ok=true;
    for(auto &k:children)if(!solve(k.second)){ok=false;break;}
    if(ok)return out(true);
    if(total>limit)return false;
  }
 }
 if(t>=5 && !opts.empty() && t<phaseLimit){
   if(test(4,6*cutoff,0,6*cutoff)||test(5,6*cutoff,1,6*cutoff))return out(true);
 }
 s.dead++;
 out(false);return memo[key]=true;
}
int main(int argc,char**argv){
 init();Whole::init();
 if(argc>1)cutoff=atoi(argv[1]);
 if(argc>2)phaseLimit=atoi(argv[2]);
 if(argc>3)shift=atoi(argv[3]);
 if(argc>4)mode=atoi(argv[4]);
 bool won=solve({0,0,1});
 printf("SURVEY %d elapsed %.2f states %zu\n",won,double(clock())/CLOCKS_PER_SEC,memo.size());
 report();
}
