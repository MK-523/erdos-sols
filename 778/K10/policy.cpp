// Search for a second-player strategy on K10. This generator is untrusted.
// Each run emits replies for a single opening class, including positions
// explored during the search but not necessarily reached in the final policy.
#include <cstdio>
#include <unordered_map>
#include <cstdlib>
#include <cstdint>
#include <chrono>
#include <thread>
#include <algorithm>
#include <ctime>

#include <cstring>
using namespace std;
using u=uint64_t;
int edge[10][10],ea[45],eb[45];
int pc(int x){return __builtin_popcount(x);}
int ctz(u x){return __builtin_ctzll(x);}
u mask[11][260];
int cnt[11];
void init(){
 int id=0;
 for(int i=0;i<10;i++)for(int j=0;j<i;j++){edge[i][j]=edge[j][i]=id;ea[id]=j;eb[id]=i;id++;}
 for(int s=1;s<1024;s++){
  u m=0;for(int i=0;i<45;i++) if((s>>ea[i])&(s>>eb[i])&1) m|=1ULL<<i;
  mask[pc(s)][cnt[pc(s)]++]=m;
 }
}
const int N=10;
const int E=N*(N-1)/2;
int pcm(u m){return __builtin_popcountll(m);}
const u FULL=(1ULL<<E)-1;
u inc[10];
struct row{u a:48,b:48; int8_t v,m;};
// Exact keys are compared on lookup. A hash collision can evict but cannot merge a state.
const int NB=1<<22;
row tt[NB];
inline int indexof(u a,u b){ u h=a*0x2127599bf4325c37ULL + b*0x9e3779b97f4a7c15ULL; h^=h>>21;h*=0x2127599bf4325c37ULL;return h>>(64-21);}
struct state{u a,b;};
// Relabeling by degree and neighborhood statistics. Ties remain in vertex order.
// This misses some isomorphisms, which only costs time.
const state canon(u a,u b,int *r){
 int dc[10],p[10]; 
 for(int i=0;i<N;i++){dc[i]=pcm(a&inc[i])*10+pcm(b&inc[i]);p[i]=i;}
 if(pcm(a)<=12){
   int orig[10];for(int i=0;i<N;i++)orig[i]=dc[i];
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
long long calls[48],hit[48],c,inner[48],ok[48],expanded[48];
int path[48],limit=100000000;

struct Four {
 u win=0, forks=0, pair=0;
 int score[45]={};
 bool done=false;
 Four(u a,u b){
   for(int i=0;i<cnt[4];i++){
    u m=mask[4][i];if(m&a)continue;
    u z=m&~b;int sz=pcm(z);
    if(!sz){done=true;return;}
    if(sz==1)win|=z;
    if(sz==2){forks|=pair&z;pair|=z;}
    int w=(sz==1?1000000:sz==2?10000:sz==3?300:sz==4?40:sz==5?6:1);
    for(u x=z;x;x&=x-1)score[ctz(x)]+=w;
   }
 }
};
struct Five{
 int s=0,g[45]={};
 u threat=0;
 bool lost=false;
 Five(u a,u b){
   for(int i=0;i<cnt[5];i++){
    u m=mask[5][i];if(m&b)continue;
    u z=m&~a;int sz=pcm(z);
    if(!sz){lost=true;return;}
    if(sz==1){threat|=z;if(pcm(threat)>1){lost=true;return;}}
    int w=1024>>sz;s+=w;
    for(u x=z;x;x&=x-1)g[ctz(x)]+=w;
   }
 }
};

// Red moves next. Bob defends one live target of size five at a time.
// If red's move leaves total potential below 1, the ES strategy applies.
bool stop5(u a,u b,int d){
 if(++c>limit)return false;
 Five t(a,b);
 if(t.lost||t.threat)return false;
 if(t.s+*max_element(t.g,t.g+45)<1024)return true;
 u rem=FULL&~(a|b);
 for(u r=rem;r;r&=r-1){
  int j=ctz(r);
  if(t.s+t.g[j]<1024) continue;
  u y=1ULL<<j;
  Five v(a|y,b);if(v.lost)return false;
  int z=max_element(v.g,v.g+45)-v.g;
  if(v.g[z]==0) return false;
  if(!stop5(a|y,b|(1ULL<<z),d+1))return false;
 }
 return true;
}
using Key=unsigned __int128;
struct Hash{size_t operator()(Key k)const{return (u)(k>>64)*0x3811315ff5739a37ULL+(u)k;}};
unordered_map<Key,int,Hash> actions;
const int maxb=12, maxbranch=9;
bool solve(u a,u b){
 int k=pcm(a),d=2*k-1;
 ++c;
 if(c>limit)return false;
 calls[d]++;
 int pr[10]; state p=canon(a,b,pr);
 int h=indexof(p.a,p.b)+(d<=13?1<<21:0);
 if(tt[h].v&&tt[h].a==p.a&&tt[h].b==p.b){hit[d]++;return tt[h].v==2;}
 auto out=[&](bool r,int m=-1){tt[h]={p.a,p.b,(int8_t)(r+1),(int8_t)m};
   if(r&&m>=0)actions.emplace((Key(p.a)<<64)|p.b,edge[pr[ea[m]]][pr[eb[m]]]);return r;};
 u rem=FULL&~(a|b);
 Four f(a,b);
 if(!f.done&&!f.win&&k>=maxb)return out(false);
 Five t(a,b);
 if(t.lost)return out(false);
 if(f.done&&t.s<1024)return out(true);
 if(!rem)return out(false);
 u opt=t.threat?t.threat:rem;
 if(!f.done&&k==maxb)opt&=f.win;
 int maxGain=*max_element(t.g,t.g+45); if(!f.done&&f.win&&t.s + maxGain <1024)return out(true);

 if(!f.done&&f.forks&&k<maxb&&t.s+3*maxGain<1024) return out(true);
 if(!f.done&&!f.win&&!f.forks&&k>=maxb-1)return out(false);
 int best=0,center=0;
 for(int i=0;i<N;i++) {
   int val=pcm(b&inc[i])*10-pcm(a&inc[i]);
   if(val>best)best=val,center=i;
 }
 int deg=pcm(b&inc[center]);
 int sc[45]={},rv[45]={};
 for(u x=opt;x;x&=x-1){
  int i=ctz(x);u e=1ULL<<i;
  sc[i]=f.done?t.g[i]:f.score[i]+(f.forks&e?500000:0)+(t.g[i]*2);
  if(!f.done&&deg==k-1&&(inc[center]&e)&&k<=7){
    int w=center^ea[i]^eb[i];sc[i]+=((deg<5)?200000:8000)-1000*pcm(a&inc[w]);
  }
 }

 for(u x=rem;x;x&=x-1){
  int i=ctz(x);u e=1ULL<<i;
  rv[i]=t.g[i]+(f.done?0:f.score[i]);
 }
 auto bestmove=[](u x,const int *s){
  int j=ctz(x);for(;x;x&=x-1)if(s[ctz(x)]>s[j])j=ctz(x);return j;
 };
 inner[d]++;
 int left=k<6?1:(f.done?1:maxbranch);
 for(;opt&&left-->0;){
   int i=bestmove(opt,sc);path[d]=i;u x=1ULL<<i;opt^=x;
   if((f.done||(f.win&x))&&t.s-t.g[i]+maxGain<1024)return out(true,i);
   if(f.done||(x&f.win)){
     if(stop5(a,b|x,0))return out(true,i);
     continue;
   }
   bool ok=true;
   for(u r=rem^x;r;){
      int j=bestmove(r,rv);path[d+1]=j;u y=1ULL<<j;r^=y;
      expanded[d]++;
      if(!solve(a|y,b|x)){ok=false;break;}
   }
   if(ok)return out(true,i);
 }
 
 return out(false);
}
int main(int argc,char**argv){
 if(argc!=2||strlen(argv[1])!=2)return 2;
 int x=argv[1][0]-'0',y=argv[1][1]-'0';
 if(!((x==0&&(y==2||y==4))||(x==2&&y==4)||(x==4&&y==5)))return 2;
 init();
 for(int i=0;i<E;i++){inc[ea[i]]|=1ULL<<i;inc[eb[i]]|=1ULL<<i;}
 u a=(1ULL<<edge[0][1])|(1ULL<<edge[x][y]);
 u b=1ULL<<edge[2][3];
 if(!solve(a,b))return 1;
 fprintf(stderr,"case %s calls %lld policy %zu\n",argv[1],c,actions.size());
 for(auto &kv:actions)printf("%llu %llu %d\n",(unsigned long long)(kv.first>>64),
      (unsigned long long)kv.first,kv.second);
}
