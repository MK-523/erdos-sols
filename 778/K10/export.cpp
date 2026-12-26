// Convert the searcher's text policy into a compact Lean witness.
// Run: ./export 02 < action02.txt > k02.txt
#include <string>
#include <iostream>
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
V reorder(M &r,M &b){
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
 r=rr; b=bb;return rank;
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


// Each integer is little-endian, six bits per printable character.
string enc(M m,int len){
 string out;
 while(len--){out+=char(48+(m&63));m>>=6;}
 require(!m,"overflow");
 return out;
}
M pack(const V &p){
 M m=0;
 for(int i=0;i<10;i++)m|=M(p[i])<<(4*i);
 return m;
}
int tri(int i){return i*(i-1)/2;}
int image(int e,const V &p){
 int y=1;
 while(tri(y+1)<=e)y++;
 return edge(p[e-tri(y)],p[y]);
}
V inverse(const V &p){
 V q{};for(int i=0;i<10;i++)q[p[i]]=i;return q;
}
int idFour(M b){
 for(int j=0;j<210;j++)if((b&fours[j])==fours[j])return j;
 return -1;
}
unordered_map<Key,int,Hash> ids;
vector<pair<M,M>> todo;
int rowId(M r,M b){
 auto res=ids.emplace(key(r,b),int(todo.size()));
 if(res.second)todo.emplace_back(r,b);
 return res.first->second;
}
struct Answer{int x; int dest; M p;};
const int leaf=1<<29;
Answer answer(M r,M b){
 V id{};iota(id.begin(),id.end(),0);
 // Immediate and fork leaves are expanded into individual replies.
 Weights w(r,b);int h=w.maxGain();
 M follows[45]={};
 for(M t:fours)if(!(r&t)){
   M z=t&~b;
   if(sizeOf(z)==1 && w.total+h<1024)
     return {indexOf(z),leaf+idFour(b|z),pack(id)};
   if(sizeOf(z)==2 && sizeOf(r)<12 && w.total+3*h<1024){
     for(M bits=z;bits;bits&=bits-1){
       int i=indexOf(bits);follows[i]|=(z^bit(i));
       if(sizeOf(follows[i])>=2)return {i,rowId(r,b|bit(i)),pack(id)};
     }
   }
 }
 M a=r,c=b;auto p=reorder(a,c);
 auto it=table.find(key(a,c));
 require(it!=table.end(),"missing row",r,b);
 Row q=it->second;
 M ar=q.r,ab=q.b;
 auto undo=inverse(reorder(ar,ab));
 for(int &v:p)v=undo[v];
 int x=image(q.move,inverse(p));
 M blue=q.b|bit(q.move);
 int j=idFour(blue);
 return {x,j<0?rowId(q.r,blue):leaf+j,pack(p)};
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

 // chooseVertices recursively considers omitting vertex i before including i.
 fours.clear();
 for(int z=0;z<1024;z++)if(sizeOf(z)==4){
   M m=0;
   for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)
     if((z&bit(9-i))&&(z&bit(9-j)))m|=bit(edge(i,j));
   fours.push_back(m);
 }
 V id{};iota(id.begin(),id.end(),0);
 M a=bit(edge(0,1))|bit(edge(arg[0]-'0',arg[1]-'0')),c=bit(edge(2,3));
 Answer initial=answer(a,c);
 require(initial.dest==0,"bad root");
 string mainBlock,aux;
 long long moves=0,direct=0;
 for(size_t k=0;k<todo.size();k++){
   auto [rr,bb]=todo[k];
   mainBlock+=enc(rr,8)+enc(bb,8)+enc(aux.size(),5);
   int used=0;
   for(int i=0;i<45;i++){
     if((rr|bb)&bit(i)){mainBlock+="000";continue;}
     moves++;
     Answer ans=answer(rr|bit(i),bb);
     mainBlock+=enc(ans.x,1);
     if(ans.dest>=leaf && ans.p==pack(id)){
       mainBlock+=enc(ans.dest-leaf,2);
       direct++;
     }else{
       mainBlock+=enc(210+used,2);
       aux+=enc(ans.dest,5)+enc(ans.p,7);used++;
     }
   }
 }
 fprintf(stderr,"%s rows %zu moves %lld direct %lld bytes %zu\n",
   arg,todo.size(),moves,direct,mainBlock.size()+aux.size()+13);
 cout << enc(initial.x,1) << enc(initial.p,7) << enc(todo.size(),5) << mainBlock << aux;
}
