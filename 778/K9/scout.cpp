// Exploratory solver for the unbiased K9 clique game.
// Returns 0 for red, 1 for blue, -1 if the search budget is exhausted.
// No external libraries. Build with c++ -O3 -std=c++17 scout.cpp -o scout.
// The optional environment variable SCOUT_CPU_PCT limits use of one core.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <chrono>
#include <thread>
#include <algorithm>
#include <ctime>

#include <cstring>
using namespace std;
using u=uint64_t;
int edge[9][9],ea[36],eb[36];
int pc(int x){return __builtin_popcount(x);}
int ctz(u x){return __builtin_ctzll(x);}
u mask[10][160];
int cnt[10];
void init(){
 int id=0;
 for(int i=0;i<9;i++)for(int j=0;j<i;j++){edge[i][j]=edge[j][i]=id;ea[id]=j;eb[id]=i;id++;}
 for(int s=1;s<512;s++){
  u m=0;for(int i=0;i<36;i++) if((s>>ea[i])&(s>>eb[i])&1) m|=1ULL<<i;
  mask[pc(s)][cnt[pc(s)]++]=m;
 }
}
const int N=9;
const int E=N*(N-1)/2;
int pcm(u m){return __builtin_popcountll(m);}
const u FULL=(1ULL<<E)-1;
u inc[9];
struct row{u a:40,b:40; int8_t v,m;};
// Exact keys are compared on lookup. A hash collision can evict but cannot merge a state.
const int NB=1<<22;
row tt[NB];
inline int indexof(u a,u b){ u h=a*0x2127599bf4325c37ULL + b*0x9e3779b97f4a7c15ULL; h^=h>>21;h*=0x2127599bf4325c37ULL;return h>>(64-21);}
struct state{u a,b;};
// Relabeling by degree and neighborhood statistics. Ties remain in vertex order.
// This misses some isomorphisms, which only costs time.
const state canon(u a,u b){
 int dc[9],p[9],r[9]; 
 for(int i=0;i<N;i++){dc[i]=pcm(a&inc[i])*10+pcm(b&inc[i]);p[i]=i;}
 if(pcm(a)<=7){
   int orig[9];for(int i=0;i<N;i++)orig[i]=dc[i];
   for(int i=0;i<N;i++){
     int rr=0,bb=0;
     for(u x=inc[i]&a;x;x&=x-1){int t=ctz(x);rr+=orig[i^ea[t]^eb[t]];}
     for(u x=inc[i]&b;x;x&=x-1){int t=ctz(x);bb+=orig[i^ea[t]^eb[t]];}
     dc[i]=(dc[i]<<20)+(rr<<10)+bb;
   }
 }
 for(int i=0;i<N;i++){
  int j=i;
  while(j&&dc[p[j-1]]<dc[i]){p[j]=p[j-1];j--;}p[j]=i;
 }
 for(int i=0;i<N;i++)r[p[i]]=i;
 u aa=0,bb=0;
 for(u m=a;m;m&=m-1){int j=ctz(m);aa|=1ULL<<edge[r[ea[j]]][r[eb[j]]];}
 for(u m=b;m;m&=m-1){int j=ctz(m);bb|=1ULL<<edge[r[ea[j]]][r[eb[j]]];}
 return{aa,bb};
}
long long calls[40],hit[40],c,inner[40],ok[40],expanded[40];
int path[40],limit=100000000;

void progress(int depth){
 printf("Time %.2lf calls %lld, current ",(double)clock()/CLOCKS_PER_SEC,c);
 for(int i=0;i<depth;i++)printf("%d%d ",ea[path[i]],eb[path[i]]);
 puts("");for(int i=0;i<=36;i++)if(calls[i])printf("%d: %lld/%lld/%lld/%lld/%lld ",i,calls[i],hit[i],inner[i],ok[i],expanded[i]);puts("");fflush(stdout);
}
int cw[40][36];
u q[2][10][128];
using Wide=unsigned __int128;
Wide allow[7][3][4096],all[7];
// Compile masks of all cliques still possible against an opponent edge set.
// A 36-bit board splits into three 12-bit lookups for k = 4,5,6.
void setup(){
 for(int k=4;k<=6;k++){
  all[k]=(Wide(1)<<cnt[k])-1;
  for(int chunk=0;chunk<3;chunk++){
    auto *row=allow[k][chunk];
    row[0]=all[k];
    for(int j=0;j<12;j++){
      int t=1<<j,shift=12*chunk+j;
      Wide live=0;for(int z=0;z<cnt[k];z++)if(!(mask[k][z]>>shift&1))live|=Wide(1)<<z;
      for(int l=0;l<t;l++)row[l+t]=row[l]&live;
    }
  }
 }
}
inline Wide liveSet(int k,u b){
 return allow[k][0][b&4095]&allow[k][1][(b>>12)&4095]&allow[k][2][b>>24];
}
inline int next(Wide x){return (u)x?ctz((u)x):64+ctz((u)(x>>64));}
// Erdős–Selfridge defense after an optional first move by Maker.
// Potential is accumulated as an exact integer in units of 2^-16.
bool defends(int nc, u *arr, bool maker, int limit=65536){
 int w[36]={},sum=0;
 for(int i=0;i<nc;i++){
    u x=arr[i]; int t=1<<(16-pcm(x));if((sum+=t)>=limit)return false;
    for(;x;x&=x-1)w[ctz(x)]+=t;
 }
 if(!maker)return true;
 return sum+*max_element(w,w+36)<limit;
}
// For K4 only, discard supersets of other live requirements before
// applying the criterion. Blocking a subset also blocks its supersets.
bool blocked(int nc,u *arr,bool maker){
 u f[128];int z=0;
 for(int s=1;s<=6;s++)for(int i=0;i<nc;i++)if(pcm(arr[i])==s){
   u x=arr[i];bool dup=false;for(int j=0;j<z;j++)if((x&f[j])==f[j]){dup=true;break;}
   if(!dup)f[z++]=x;
 }
 return defends(z,f,maker);
}
int ct[2][10];
struct board{u m;int s;} ord[40][36];
int bc,ac;
// Test whether Bob can spend m moves attacking, then use potential defense.
// Each new red move contributes at most its initial gain times 2^i after i
// previous red moves. The largest weighted sum uses descending initial gains.
bool threshold(u a,u b,int k,int m,int turn){
 int p=0, gains[36]={}; int z=k*(k-1)/2; for(Wide live=liveSet(k,b);live;live&=live-1){u x=mask[k][next(live)]; x&=~a; int w=1<<(z-pcm(x)); if((p+=w)>=(1<<z))return false;for(;x;x&=x-1)gains[ctz(x)]+=w; }
 for(int j=m+1-turn;j>0;j--){int t=max_element(gains,gains+36)-gains;p+=(1<<(j-1))*gains[t];gains[t]=0;if(p>=(1<<z))return false;} return true;}
// Optional CPU budget. The timer measures actual CPU time rather than
// assuming that the operating system schedules the worker continuously.
int capPct=0;
const auto started=std::chrono::steady_clock::now();
void pace(){
 if(!capPct)return;
 auto deadline=started+std::chrono::duration<double>(
    (double)clock()/CLOCKS_PER_SEC*100.0/capPct);
 std::this_thread::sleep_until(deadline);
}
int solve(u a,u b,int d){
 if((c&32767)==0)pace();
 if(!(++c%1000000))progress(d);
 if(c>limit)return -1;
 calls[d]++;
 int turn=d&1,other=turn^1;
 state p={a,b};
 if(d<=16)p=canon(a,b);
 int h=indexof(p.a,p.b)+(d<=12?1<<21:0);
 if(tt[h].v&&tt[h].a==p.a&&tt[h].b==p.b){hit[d]++;return tt[h].v-1;}
 auto out=[&](int r,int m=-1){if(r!=-1)tt[h]={p.a,p.b,(int8_t)(r+1),(int8_t)m};return r;};
 u rem=FULL&~(a|b);int moves=pcm(rem);
 u cl[2]={a,b};
 // Each final color has 18 edges, hence a vertex of degree at least four.
 // A triangle-free color forces a K4 in its complement. Replacing both
 // clique numbers by max(3,omega) leaves the final winner unchanged.
 int low[2]={3,3},high[2]={3,3};
 int st[2]={}, gains[2][36]={};
 for(int j=0;j<2;j++){
  for(int k=4;k<=6;k++){
   int nc=0;bool full=false;
   for(Wide live=liveSet(k,cl[j^1]);live;live&=live-1){
    u x=mask[k][next(live)];
    u left=x&rem;
    if(!left){full=true;break;}
    if(pcm(left)>(moves+(j==turn))/2)continue;
    q[j][k][nc++]=left;
   }
   ct[j][k]=nc;
   if(!nc&&!full)break;
   high[j]=k;if(full)low[j]=k;
  }
 }
 if(low[0]>high[1])return out(0);
 if(low[1]>=high[0])return out(1);
 // Alice needs a strict lead. Bob needs only a tie.
 int target[2]={max(low[0],low[1])+1,max(low[1]+1,low[0])};
 int *weight=cw[d];memset(weight,0,36*sizeof(int));
 u active=0,threat[2]={};
 
 for(int j=0;j<2;j++){
  int k=target[j];
  if(k>high[j] || k<=low[j])continue;
  for(int i=0;i<ct[j][k];i++){
   u x=q[j][k][i];int s=pcm(x);
   if(s==1)threat[j]|=x;
   int w=1<<(16-s);
   st[j]+=w;active|=x;
   int wt=(j==turn?(turn?bc:ac):10)*w; if(j==turn&&s<=2)wt*=3;
   for(;x;x&=x-1){weight[ctz(x)]+=wt;gains[j][ctz(x)]+=w;}
  }
 }
 if(low[0]<=low[1]&&st[0]<(1<<(15+turn)))return out(1);
 if(low[0]>low[1]&&st[1]<(1<<(16-turn)))return out(0);
 int lag=low[0]<=low[1]?0:1;
 if(lag==turn&&st[lag]+*max_element(gains[lag],gains[lag]+36)<65536)return out(lag^1);
 if(target[lag]==4&&st[lag]<131072&&blocked(ct[lag][4],q[lag][4],lag==turn))return out(lag^1);
 if(!active)active=rem;
 // A single remaining edge can complete a blue target. Two requirements
 // of size two sharing exactly one edge give a two-move fork.
 if(target[1]<6&&threat[1]&&threshold(a,b,target[1]+1,1,turn)){
  if(turn||pcm(threat[1])>=2)return out(1);
  active=threat[1];
 }else if(target[1]<6&&target[1]<=high[1]){
  u once=0,twice=0,fix=FULL;
  for(int i=0;i<ct[1][target[1]];i++){
    u x=q[1][target[1]][i]; if(pcm(x)!=2)continue;
    if(x&once)twice|=x&once;
    once|=x;
  }
  if(twice&&threshold(a,b,target[1]+1,2,turn)){
    for(;twice;twice&=twice-1){
      u t=twice&-twice,p=0;
      for(int i=0;i<ct[1][target[1]];i++){
        u x=q[1][target[1]][i]; if((x&t)&&pcm(x)==2)p|=x;
      }
      if(pcm(p)<3)continue; if(turn)return out(1);
      fix&=pcm(p)==3?p:t;
    }
    active&=fix;
    if(!active)return out(1);
  }
 }
 auto &v=ord[d];int count=0;
 for(u x=active;x;x&=x-1){
  int i=ctz(x);int s=weight[i];int pos=count++;
  for(;pos&&v[pos-1].s<s;pos--)v[pos]=v[pos-1];
  v[pos]={1ULL<<i,s};
 }
 inner[d]++;
 for(int i=0;i<count;i++){
  u z=v[i].m;path[d]=ctz(z);expanded[d]++;
  int value=solve(a|(turn?0:z),b|(turn?z:0),d+1);
  if(value<0)return -1;
  if(value==turn){ok[d]++;return out(turn,path[d]);}
 }
 return out(other);
}
int main(int argc,char**argv){
 if(argc<4||argc>40){
   fprintf(stderr,"usage: scout node_limit blue_weight red_weight [01 23 ...]\n");
   return 2;
 }
 if(const char* env=getenv("SCOUT_CPU_PCT"))capPct=std::clamp(atoi(env),0,100);
 init();setup();
 for(int i=0;i<E;i++){inc[ea[i]]|=1ULL<<i;inc[eb[i]]|=1ULL<<i;}
 int d=0;u a=0,b=0;limit=atoi(argv[1]);bc=atoi(argv[2]);ac=atoi(argv[3]);
 if(limit<=0||bc<0||bc>100||ac<0||ac>100)return 2;
 for(int i=4;i<argc;i++){
   if(strlen(argv[i])!=2)return 2;
   int x=argv[i][0]-'0',y=argv[i][1]-'0';
   if(x<0||x>=N||y<0||y>=N||x==y)return 2;
   int e=edge[x][y];
   if((a|b)&(1ULL<<e))return 2;
   path[d]=e;(d&1?b:a)|=1ULL<<e;d++;
 }
 int val=solve(a,b,d);progress(d);printf("winner %d\n",val);
}
