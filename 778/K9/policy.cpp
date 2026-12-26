// Search for a winning policy on K9. A successful run produces a
// sequence of Bob moves accepted or rejected separately by verify.cpp.
// A failed run is inconclusive.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_map>
#include <utility>
#include <cassert>
using namespace std;
using Mask = uint64_t;
using Wide = unsigned __int128;
constexpr Mask all = (Mask(1)<<36)-1;
int pc(Mask a) { return __builtin_popcountll(a); }
int first(Mask a) { return __builtin_ctzll(a); }
int E[9][9], X[36], Y[36];
Mask inc[9];
using Key = pair<Mask,Mask>;
struct Hash {
  size_t operator()(Key p) const {
    Mask h = p.first * 0x2127599bf4325c37ULL + p.second * 0x9e3779b97f4a7c15ULL;
    h ^= h >> 23; h *= 0x2127599bf4325c37ULL;
    return h ^ (h >> 32);
  }
};
Key normalize(Mask a, Mask b) {
  int rank[9], deg[9], d[9], p[9];
  for(int i=0;i<9;i++){deg[i]=10*pc(a&inc[i])+pc(b&inc[i]);p[i]=i;}
  for(int i=0;i<9;i++){
    d[i]=deg[i]<<20;
    for(int j=0;j<9;j++)if(i!=j){
      Mask t=Mask(1)<<E[i][j];
      if(a&t)d[i]+=deg[j]<<10;
      if(b&t)d[i]+=deg[j];
    }
  }
  sort(p,p+9,[&](int i,int j){return d[i]!=d[j]?d[i]>d[j]:i<j;});
  for(int j=0;j<9;j++)rank[p[j]]=j;
  auto f=[&](Mask s){
    Mask m=0;
    for(;s;s&=s-1){int i=first(s);m|=Mask(1)<<E[rank[X[i]]][rank[Y[i]]];}
    return m;
  };
  return {f(a),f(b)};
}
vector<Mask> targets[7];
Wide good[7][3][4096];
void init(){
 int d=0;
 for(int j=1;j<9;j++)for(int i=0;i<j;i++,d++){
   X[d]=i;Y[d]=j;E[i][j]=E[j][i]=d;
   inc[i]|=Mask(1)<<d;inc[j]|=Mask(1)<<d;
 }
 for(int v=0;v<512;v++)if(4<=pc(v)&&pc(v)<=6){
   Mask m=0;
   for(int i=0;i<36;i++)if((v>>X[i])&(v>>Y[i])&1)m|=Mask(1)<<i;
   targets[pc(v)].push_back(m);
 }
 for(int k=4;k<=6;k++)for(int j=0;j<3;j++)for(int z=0;z<4096;z++){
   for(int i=0;i<int(targets[k].size());i++)
    if(!(targets[k][i]&(Mask(z)<<(12*j))))good[k][j][z]|=Wide(1)<<i;
 }
}
template<class F> void visit(int k,Mask their,F f){
 Wide w=good[k][0][their&4095]&good[k][1][(their>>12)&4095]&good[k][2][their>>24];
 for(;w;w&=w-1){
   int i=Mask(w)?first(Mask(w)):64+first(Mask(w>>64));
   if(!f(targets[k][i]))return;
 }
}
// A terminal bound. At a Bob node he may block red target sets.
// The score is floored at 3 on both sides by R(3,4) = 9.
constexpr int scale=32768;
struct Risks {
 int sum=0, maxgain=0;
 int gain[36]={};
};
int owned(Mask b){
 int k=3;
 for(;k<6;k++){
   bool h=false;
   visit(k+1,all^b,[&](Mask){h=true;return false;});
   if(!h)break;
 }
 return k;
}
Risks risk(int k,Mask red,Mask blue){
 Risks r;
 if(k>6)return r;
 visit(k,blue,[&](Mask m){
    Mask g=m&~red;
    int z=scale>>pc(g);
    r.sum+=z;
    for(;g;g&=g-1){
      int i=first(g);r.gain[i]+=z;
      r.maxgain=max(r.maxgain,r.gain[i]);
    }
    return true;
 });
 return r;
}
unordered_map<Key,int,Hash> policy;
uint64_t cost=0,budget=30000000;
int defense=10,attack=40;
bool bob(Mask a, Mask b);
bool afterBob(Mask a,Mask b) {
 int k=owned(b);
 Risks r=risk(k+1,a,b);
 if(r.sum+r.maxgain<scale)return true;
 if((a|b)==all)return false;
 int j=owned(a);
 if(j>k && risk(j,b,a).sum<scale)return false;
 Mask free=all^(a|b);
 // Try the most threatening red replies early.
 while(free){
    int z=first(free);
    for(Mask t=free;t;t&=t-1){
       int i=first(t);
       if(r.gain[i]>r.gain[z])z=i;
    }
    if(!bob(a|(Mask(1)<<z),b))return false;
    free^=Mask(1)<<z;
 }
 return true;
}

bool bob(Mask a,Mask b){
 if(++cost>budget){fprintf(stderr,"budget exceeded, %zu stored\n",policy.size());exit(3);}
 int k=owned(b);
 Risks r=risk(k+1,a,b);
 if(r.sum<scale)return true;
 auto key=normalize(a,b);
 auto it=policy.find(key);
 if(it!=policy.end())return it->second>=0;
 a=key.first;b=key.second;
 int j=owned(a);
 if(j>k){
    auto u=risk(j,b,a);
    if(u.sum+u.maxgain<scale)return false;
 }
 int scores[36]={};
 for(int p=0;p<2;p++){
   int goal=p?max(k+1,j):max(k,j)+1;
   if(goal>6)continue;
   visit(goal,p?a:b,[&](Mask m){
     Mask g=m&~(a|b);
     int z=(scale>>pc(g))*(p?attack:defense);
     if(p&&pc(g)<=2)z*=3;
     for(;g;g&=g-1)scores[first(g)]+=z;
     return true;
   });
 }
 Mask free=all^(a|b);
 while(free){
    int z=first(free);
    for(Mask t=free;t;t&=t-1){
       int i=first(t);
       if(scores[i]>scores[z])z=i;
    }
    if(afterBob(a,b|(Mask(1)<<z))){
       policy[key]=z;return true;
    }
    free^=Mask(1)<<z;
 }
 policy[key]=-1;
 return false;
}
int main(int argc,char **argv){
 init();
 if(argc<6||argc%2!=0)return 2;
 attack=atoi(argv[1]);
 Mask a=0,b=0;
 for(int i=2;i<argc;i++){
    int x=argv[i][0]-'0',y=argv[i][1]-'0';
    if(x<0||x>8||y<0||y>8||x==y)return 2;
    Mask bit=Mask(1)<<E[x][y];
    if((a|b)&bit)return 2;
    (i%2?b:a)|=bit;
 }
 bool ok=afterBob(a,b);
 fprintf(stderr,"ok=%d visits=%llu entries=%zu\n",int(ok),(unsigned long long)cost,policy.size());
 if(!ok)return 1;
 for(auto &t:policy)if(t.second>=0)
   printf("%llx %llx %d\n",(unsigned long long)t.first.first,(unsigned long long)t.first.second,t.second);
}

