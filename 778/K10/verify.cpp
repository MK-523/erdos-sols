// Independent verifier for a K10 strategy. No game search code is shared.
// Reads a stream of red-mask, blue-mask, proposed edge triples.
// Every position is either justified by an exact bound or fully expanded.
#include <array>
#include <algorithm>
#include <numeric>
#include <vector>
#include <unordered_map>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
using M = unsigned long long;
using Key = unsigned __int128;
using V = array<int,10>;
constexpr M board = (1ULL << 45) - 1;
int edge(int a,int b) { if(a>b) swap(a,b); return b*(b-1)/2+a; }
M bit(int i) { return 1ULL<<i; }
int indexOf(M x) { return __builtin_ctzll(x); }
int sizeOf(M x) { return __builtin_popcountll(x); }
struct Hash {
 size_t operator()(Key x) const {
   return M(x)*0x63c4a4414e7965b9ULL ^ M(x>>45)*0x9e3779b97f4a7c15ULL;
 }
};
vector<M> fours, fives;
struct Row {M r,b; int move; bool checked;};
unordered_map<Key,Row,Hash> table;
long long visits, seen, forks, instant, replies, safe, completed, guards;

void require(bool h,const char *msg,M r=0,M b=0){
 if(!h){fprintf(stderr,"%s R=%llu B=%llu\n",msg,r,b);exit(1);}
}
Key key(M r,M b){return (Key(r)<<45)+b;}

void init(){
 for(int s=0;s<1024;s++) {
   int k=sizeOf(s);
   if(k!=4 && k!=5)continue;
   M m=0;
   for(int a=0;a<10;a++) for(int b=a+1;b<10;b++)
     if((s&bit(a)) && (s&bit(b)))m|=bit(edge(a,b));
   (k==4?fours:fives).push_back(m);
 }
 require(fours.size()==210 && fives.size()==252,"wrong target count");
}

// The only use of the degrees is to choose a permutation. Reordering
// either set by the same bijection preserves the game.
void reorder(M &r,M &b){
 V deg{}, rank{}, order{}, value{};
 iota(order.begin(),order.end(),0);
 for(int i=0;i<10;i++)for(int j=0;j<10;j++)if(i!=j){
   M e=bit(edge(i,j));
   if(r&e) deg[i]+=10;
   if(b&e) deg[i]++;
 }
 for(int i=0;i<10;i++){
   value[i]=deg[i]*1048576;
   for(int j=0;j<10;j++)if(i!=j){
     M e=bit(edge(i,j));
     if(r&e)value[i]+=1024*deg[j];
     if(b&e)value[i]+=deg[j];
   }
 }
 sort(order.begin(),order.end(),[&](int i,int j){
   return value[i]==value[j]? i<j : value[i]>value[j];
 });
 for(int j=0;j<10;j++)rank[order[j]]=j;
 M rr=0,bb=0;
 for(int i=0;i<10;i++)for(int j=i+1;j<10;j++){
   M x=bit(edge(i,j)), y=bit(edge(rank[i],rank[j]));
   if(r&x)rr|=y;
   if(b&x)bb|=y;
 }
 r=rr; b=bb;
}

// At scale 1024, a live five-set has weight 2^(number of red edges).
struct Weights {
 int total=0;
 array<int,45> gain{};
 Weights(M r,M b){
   for(M t:fives)if(!(b&t)){
     int w=1<<sizeOf(r&t);
     total+=w;
     for(M z=t&~r;z;z&=z-1)gain[indexOf(z)]+=w;
   }
 }
 int maxGain()const{return *max_element(gain.begin(),gain.end());}
};

// Called on Alice's turn with an actual blue K4. If an Alice move
// could take the potential to 1024 or above, play out that round.
void protect(M r,M b){
 ++guards;
 for(M t:fives) require((r&t)!=t,"red K5",r,b);
 Weights w(r,b);
 require(w.total<1024 || ((r|b)!=board),"endgame",r,b);
 for(M cells=board&~(r|b);cells;cells&=cells-1){
   M x=cells&-cells;
   if(w.total+w.gain[indexOf(x)]<1024)continue;
   M red=r|x;
   Weights v(red,b);
   require(v.total==w.total+w.gain[indexOf(x)],"gain mismatch",r,b);
   int j=int(max_element(v.gain.begin(),v.gain.end())-v.gain.begin());
   require(v.gain[j]>0 && !(bit(j)&(red|b)),"no legal guard",red,b);
   protect(red,b|bit(j));
 }
}
bool hasFour(M b){
 for(M t:fours)if((t&b)==t)return true;
 return false;
}

// Bob's turn. A two-move threat consists of a common free move and
// two DISTINCT follow-up moves. Alice can take at most one of them.
void verify(M r,M b){
 visits++;
 require(!((r|b)&~board)&&!(r&b)&&sizeOf(r)==sizeOf(b)+1,"invalid input",r,b);
 require(sizeOf(r)<=12,"blue construction too long",r,b);
 reorder(r,b);
 auto pos=table.find(key(r,b));
 if(pos!=table.end() && pos->second.checked){seen++;return;}
 Weights w(r,b);
 int h=w.maxGain();
 M twice[45]={};
 for(M t:fours)if(!(r&t)){
   M m=t&~b;
   if(!m && w.total<1024){safe++;return;}
   if(sizeOf(m)==1 && w.total+h<1024){instant++;return;}
   if(sizeOf(m)==2 && sizeOf(r)<12 && w.total+3*h<1024){
     for(M z=m;z;z&=z-1){
       int i=indexOf(z);
       twice[i]|=(m^bit(i));
       if(sizeOf(twice[i])>=2){forks++;return;}
     }
   }
 }
 require(pos!=table.end(),"no certified reply",r,b);
 // This row has the same reordered masks. Undo its permutation
 // by starting in its original labels, including for the child calls.
 auto &row=pos->second;
 r=row.r;b=row.b;M x=bit(row.move);
 require(!(x&(r|b)),"occupied reply",r,b);
 b|=x;
 replies++;
 if(hasFour(b)){
   completed++;
   protect(r,b);
 }else{
   require((r|b)!=board,"no move",r,b);
   for(M left=board&~(r|b);left;left&=left-1)
      verify(r|(left&-left),b);
 }
 row.checked=true;
}

int main(int argc,char**argv){
 require(argc==2 && strlen(argv[1])==2,"expected opening code");
 const char *arg=argv[1];
 require(!strcmp(arg,"02")||!strcmp(arg,"24")||!strcmp(arg,"04")||!strcmp(arg,"45"),"case");
 init();
 table.reserve(1000000);
 M r,b;int y;
 while(scanf("%llu%llu%d",&r,&b,&y)==3){
   require(0<=y&&y<45&&!((r|b)&~board)&&!(r&b),"malformed row");
   Row m{r,b,y,false};
   reorder(r,b);
   require(table.emplace(key(r,b),m).second,"duplicate",r,b);
 }
 verify(bit(edge(0,1))|bit(edge(arg[0]-'0',arg[1]-'0')),bit(edge(2,3)));
 require(visits==seen+safe+instant+forks+replies,"count");
 printf("ACCEPT %s visits %lld reused %lld safe %lld immediate %lld fork %lld replies %lld completed %lld guards %lld\n",
    arg,visits,seen,safe,instant,forks,replies,completed,guards);
}
