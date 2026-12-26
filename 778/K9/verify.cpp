// Independent certificate check for the unbiased clique game on nine vertices.
// Each policy entry contains a red mask, a blue mask and a single legal Bob move.
// The only pruning here is the potential test on Bob's turn.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
using namespace std;

using M = uint64_t;
using State = pair<M,M>;
constexpr M full = (M(1)<<36)-1;
M edge(int x,int y) {
    int i=min(x,y), j=max(x,y);
    return M(1)<<(j*(j-1)/2+i);
}
int sizeOf(M s) { return __builtin_popcountll(s); }
void require(bool h,const char* msg) {
    if(!h){cerr<<"Rejected: "<<msg<<'\n';exit(1);}
}
vector<M> clique[10];
void initialize(){
    for(int s=0;s<512;s++){
        M m=0;
        for(int i=0;i<9;++i)for(int j=i+1;j<9;++j)
            if((s&(1<<i)) && (s&(1<<j))) m|=edge(i,j);
        clique[sizeOf(s)].push_back(m);
    }
}
// Each surviving target needs its non-red edges. On Bob's turn the
// sum of their weights must be strictly less than one. The common
// denominator 2^21 suffices, since Bob has at most 18 edges.
bool leaf(M a,M b){
    int k=3;
    for(int t=4;t<=6;t++){
        bool has=false;
        for(M m:clique[t])if((m&b)==m){has=true;break;}
        if(!has)break;
        k=t;
    }
    uint64_t sum=0;
    for(M m:clique[k+1])if((m&b)==0){
        sum+=uint64_t(1)<<(21-sizeOf(m&~a));
        if(sum>=(1u<<21))return false;
    }
    return true;
}

// Relabeling never forgets information. The actual permutation is
// checked below. Its particular ordering only helps find more hits.
State relabel(M a,M b){
    array<int,9> order{},degree{},key{};
    for(int i=0;i<9;i++){
        order[i]=i;
        for(int j=0;j<9;j++)if(i!=j){
            M e=edge(i,j);
            degree[i]+=(a&e)?10:((b&e)?1:0);
        }
    }
    for(int i=0;i<9;i++){
        key[i]=degree[i]*1048576;
        for(int j=0;j<9;j++)if(i!=j){
            M e=edge(i,j);
            key[i]+=degree[j]*((a&e)?1024:((b&e)?1:0));
        }
    }
    sort(order.begin(),order.end(),[&](int x,int y){
        if(key[x]==key[y])return x<y;
        return key[x]>key[y];
    });
    int used=0;M u=0,v=0;
    for(int i=0;i<9;i++){
        used|=1<<order[i];
        for(int j=0;j<i;j++){
            M e=edge(order[i],order[j]);
            if(a&e)u|=edge(i,j);
            if(b&e)v|=edge(i,j);
        }
    }
    require(used==511,"not a permutation");
    return {u,v};
}

struct Record { int move; bool checked; };
map<State,Record> moves;
uint64_t calls=0,leaves=0,hits=0,expanded=0,terminal=0;
void alice(M a,M b);
void bob(M a,M b){
    calls++;
    require(sizeOf(a)==1+sizeOf(b) && !(a&b),"turn or disjointness");
    if(leaf(a,b)){leaves++;return;}
    auto pos=relabel(a,b);
    auto it=moves.find(pos);
    if(it==moves.end()){
        cerr<<hex<<pos.first<<" "<<pos.second<<dec<<'\n';
        require(false,"missing Bob reply");
    }
    auto &r=it->second;
    if(r.checked){hits++;return;}
    M move=M(1)<<r.move;
    require(!((pos.first|pos.second)&move),"illegal reply");
    expanded++;
    alice(pos.first,pos.second|move);
    r.checked=true;
}
void alice(M a,M b){
    require(sizeOf(a)==sizeOf(b) && !(a&b),"Alice turn");
    if((a|b)==full) {
        auto score=[](M g){
            for(int k=9;k>=2;k--)for(M t:clique[k])if((g&t)==t)return k;
            return 1;
        };
        require(score(a)<=score(b),"losing terminal");
        terminal++;
        return;
    }
    for(int i=0;i<36;++i){
        M t=M(1)<<i;
        if(!((a|b)&t))bob(a|t,b);
    }
}

const int start[4][4]={
    {0,2,1,2}, {0,4,1,4}, {2,4,0,4}, {4,5,0,4}
};

// Check every first edge. Bob chooses a disjoint edge. Check that
// every second Alice move maps to one of the four representatives.
void openings(){
    int count=0;
    for(int i=0;i<9;i++)for(int j=i+1;j<9;j++){
        array<int,9> p{};
        p[0]=i;p[1]=j;
        int d=2;
        for(int z=0;z<9;z++)if(z!=i&&z!=j)p[d++]=z;
        M taken=edge(i,j)|edge(p[2],p[3]);
        for(int x=0;x<9;x++)for(int y=x+1;y<9;y++){
            M e=edge(x,y);
            if(taken&e)continue;
            auto q=p;
            bool ok=false;
            do{
                for(int u=0;u<2;u++){
                    for(int v=0;v<2;v++){
                        for(int s=0;s<4;s++)
                            if(edge(q[start[s][0]],q[start[s][1]])==e)ok=true;
                        swap(q[2],q[3]);
                    }
                    swap(q[0],q[1]);
                }
            }while(!ok&&next_permutation(q.begin()+4,q.end()));
            require(ok,"opening uncovered");
            count++;
        }
    }
    require(count==36*34,"opening count");
}
int main(int argc,char **argv){
    require(argc==3,"usage: verify CASE POLICY");
    int s=stoi(argv[1]);
    require(0<=s&&s<4,"case number");
    initialize();openings();
    ifstream f(argv[2]);
    require(bool(f),"open policy");
    M a,b;
    int m;
    while(f>>hex>>a>>b>>dec>>m){
        require(0<=m&&m<36,"bad edge");
        require(moves.emplace(State{a,b},Record{m,false}).second,"duplicate");
    }
    require(f.eof(),"bad policy");
    auto row=start[s];
    a=edge(0,1)|edge(row[0],row[1]);
    b=edge(2,3)|edge(row[2],row[3]);
    require(sizeOf(a)==2&&sizeOf(b)==2,"opening length");
    alice(a,b);
    cout<<"ACCEPT case "<<s<<" calls "<<calls<<" replies "<<expanded
        <<" reused "<<hits<<" potential "<<leaves<<" terminal "<<terminal<<endl;
}

