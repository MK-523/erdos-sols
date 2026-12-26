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
// Temporary pair reservations. Ignore all targets containing both members,
// grant single appearances to Alice, and apply the potential to the rest.
struct Slim {
 U a[480]; int n=0;
 Slim(U r,U b,const vector<U>& extra){
   for(U t:five)if(!(t&b))a[n++]=t&~r;
   for(U t:extra)if(!(t&b))a[n++]=t&~r;
 }
 bool trim(){
   for(int i=0;i<n;i++)if(!a[i])return false;
   for(int i=0;i<n;i++)if(a[i]&&pc(a[i])<=4)
     for(int j=0;j<n;j++)if(j!=i&&(a[j]&a[i])==a[i])a[j]=0;
   int k=0; for(int j=0;j<n;j++)if(a[j])a[k++]=a[j]; n=k;return true;
 }
 bool test(bool alice,int *bound=nullptr,int *reply=nullptr){
   U frozen=0;
   if(reply)*reply=-1;
   for(int pass=0;pass<=10;pass++){
     if(!trim())return false;
     int p=0,g[E]={},s[E][E]={}; U threat=0;
     for(int k=0;k<n;k++){
       U t=a[k]; int w=1024>>pc(t);p+=w;
       if(!(t&(t-1)))threat|=t;
       for(U z=t;z;z&=z-1){int i=ix(z);g[i]+=w;
         for(U v=z&(z-1);v;v&=v-1)s[i][ix(v)]+=w;
       }
     }
     if(pc(threat)>1 || (alice&&threat))return false;
     int high=int(max_element(g,g+E)-g);
     if(!pass&&reply)*reply=threat?ix(threat):high;
     if(p+(alice?g[high]:0)<1024)return true;
     if(bound)for(int i=0;i<E;i++)if(!(frozen&bit(i)))bound[i]=min(bound[i],p+g[i]);
     int gain=0;U pair=0;
     for(int i=0;i<E;i++)if(g[i])for(int j=i+1;j<E;j++){
       int d=3*s[i][j]-g[i]-g[j];if(d>gain)gain=d,pair=bit(i)|bit(j);
     }
     if(!gain)return false;
     frozen|=pair;int m=0;
     for(int k=0;k<n;k++)if((a[k]&pair)!=pair)a[m++]=a[k]&~pair;
     n=m;
   }
   return false;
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
   int lb[E]; fill(lb,lb+E,1000000);
   if(Slim(r,b,extra).test(true,lb))return true;
   if(!d)return false;
   Moves red;red.opt=F&~(r|b);
   for(int i=0;i<E;i++)red.key[i]=h.g[i];
   while(red.opt){
     int i=red.take();
     if(h.p+h.g[i]<1024)break;
     if(lb[i]<1024)continue;
     U a=r|bit(i); int j;
     if(Slim(a,b,extra).test(false,nullptr,&j))continue;
     if(j<0||((a|b)&bit(j))||!guard(a,b|bit(j),d-1))return false;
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
     bool ok=red.opt!=0;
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
// Temporary pair reservations. Ignore all targets containing both members,
// grant single appearances to Alice, and apply the potential to the rest.
struct Slim {
 U a[480]; int n=0;
 Slim(U r,U b,const vector<U>& extra){
   for(U t:five)if(!(t&b))a[n++]=t&~r;
   for(U t:extra)if(!(t&b))a[n++]=t&~r;
 }
 bool trim(){
   for(int i=0;i<n;i++)if(!a[i])return false;
   for(int i=0;i<n;i++)if(a[i]&&pc(a[i])<=4)
     for(int j=0;j<n;j++)if(j!=i&&(a[j]&a[i])==a[i])a[j]=0;
   int k=0; for(int j=0;j<n;j++)if(a[j])a[k++]=a[j]; n=k;return true;
 }
 bool test(bool alice,int *bound=nullptr,int *reply=nullptr){
   U frozen=0;
   if(reply)*reply=-1;
   for(int pass=0;pass<=10;pass++){
     if(!trim())return false;
     int p=0,g[E]={},s[E][E]={}; U threat=0;
     for(int k=0;k<n;k++){
       U t=a[k]; int w=1024>>pc(t);p+=w;
       if(!(t&(t-1)))threat|=t;
       for(U z=t;z;z&=z-1){int i=ix(z);g[i]+=w;
         for(U v=z&(z-1);v;v&=v-1)s[i][ix(v)]+=w;
       }
     }
     if(pc(threat)>1 || (alice&&threat))return false;
     int high=int(max_element(g,g+E)-g);
     if(!pass&&reply)*reply=threat?ix(threat):high;
     if(p+(alice?g[high]:0)<1024)return true;
     if(bound)for(int i=0;i<E;i++)if(!(frozen&bit(i)))bound[i]=min(bound[i],p+g[i]);
     int gain=0;U pair=0;
     for(int i=0;i<E;i++)if(g[i])for(int j=i+1;j<E;j++){
       int d=3*s[i][j]-g[i]-g[j];if(d>gain)gain=d,pair=bit(i)|bit(j);
     }
     if(!gain)return false;
     frozen|=pair;int m=0;
     for(int k=0;k<n;k++)if((a[k]&pair)!=pair)a[m++]=a[k]&~pair;
     n=m;
   }
   return false;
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
   int lb[E]; fill(lb,lb+E,1000000);
   if(Slim(r,b,extra).test(true,lb))return true;
   if(!d)return false;
   Moves red;red.opt=allowed&~(r|b);
   for(int i=0;i<E;i++)red.key[i]=h.g[i];
   while(red.opt){
     int i=red.take();
     if(h.p+h.g[i]<1024)break;
     if(lb[i]<1024)continue;
     U a=r|bit(i); int j;
     if(Slim(a,b,extra).test(false,nullptr,&j))continue;
     if(j<0||((a|b)&bit(j))||!guard(a,b|bit(j),d-1))return false;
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
     bool ok=red.opt!=0;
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

// Positions selected to exercise several different types of dense red play.
int main(){
 init();Whole::init();
 const U examples[]={268435519ULL,268469323ULL,268436559ULL,268502091ULL,
 68987913291ULL,270533707ULL,805307467ULL,137707390027ULL,17448305739ULL,
 272630859ULL,4398314947659ULL,402654283ULL,17592454480971ULL,34628174923ULL,
 8796361458763ULL,268435551ULL,268437583ULL,268436047ULL,268443727ULL,
 269484111ULL,68987912271ULL};
 int total=0;
 for(U r:examples){
   bool ok=false;int calls=0,guards=0,depth=4;
   for(int d=4;d<=6;d++){
     Solver s(127,128,360000);
     s.guardLimit=30000;
     ok=s.bob(r,0,d);calls+=s.calls;guards+=s.guards;depth=d;
     if(ok)break;
   }
   total+=ok;
   printf("case %llu success %d depth %d calls %d guards %d time %.1f\n",
     (unsigned long long)r,ok,depth,calls,guards,double(clock())/CLOCKS_PER_SEC);
   fflush(stdout);
 }
 printf("positions solved %d of %zu\n",total,sizeof(examples)/sizeof(*examples));
}
