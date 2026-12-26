// The 9-vertex board has been played, leaving only the spokes
// from x,y, where xy is blue and x0 is red. Alice moves next.
#include <algorithm>
#include <cstdlib>
#include <cstdint>
#include <cstdio>
using namespace std;
using u=uint64_t;
bool red[512],blue[512],edge[512];
constexpr int FULL=(1<<18)-1;
struct Slot {uint64_t pos;};
Slot cache[1<<21];
long long calls;
bool fullGoal;
bool solve(int a,int b){
 ++calls;
 if(blue[b&511]||blue[b>>9]||edge[b&(b>>9)&511])return true;
 int f=FULL^(a|b);
 if(!f)return !fullGoal&&!red[a&511]&&!red[a>>9];
 if((fullGoal||red[a&511]||red[a>>9])&&!blue[511&~a]&&!blue[511&~(a>>9)]&&!edge[511&~(a|(a>>9))])return false;
 u key=((u(a)<<18)|b)+1;
 auto &row=cache[(key*0x9e3779b97f4a7c15ULL)>>(64-21)];
 if((row.pos>>1)==key)return row.pos&1;
 int d=__builtin_popcount(f);
 bool alice=d%2!=0;
 for(int z=f;z;z&=z-1){
   int x=z&-z;
   bool g=alice?solve(a|x,b):solve(a,b|x);
   if(g!=alice){row.pos=2*key+g;return g;}
 }
 row.pos=2*key+alice;
 return alice;
}
int main(int argc,char**argv){
 if(argc<2)return 1;
 for(int x=1;x<argc;++x){
  u r=atoll(argv[x]);
  if(__builtin_popcountll(r)!=18 || (r>>36))return 2;
  for(int i=0;i<512;i++){
    int n=__builtin_popcount(i),cnt=0;
    for(int v=1;v<9;v++)if(i>>v&1)for(int j=0;j<v;j++)if(i>>j&1)
       cnt+=(r>>(v*(v-1)/2+j))&1;
    if(n==4&&(cnt==0||cnt==6))return 3;
    bool b3=n>=3&&cnt==0,r3=n>=3&&cnt==n*(n-1)/2;
    for(int z=i;z;z&=z-1){
     b3|=blue[i^(z&-z)];r3|=red[i^(z&-z)];
    }
    red[i]=r3;blue[i]=b3;edge[i]=cnt<n*(n-1)/2;
  }
  printf("core %s",argv[x]);fflush(stdout);
  for(int h=1;h>=0;h--){
    fullGoal=h;calls=0;fill_n(cache,1<<21,Slot{0});
    bool g=solve(1,0);
    printf(" %s %d (%lld visits)",h?"four":"tie",int(g),calls);
  }
  puts("");fflush(stdout);
 }
}
