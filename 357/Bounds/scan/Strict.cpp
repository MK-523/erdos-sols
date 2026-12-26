// Three streams Y,X,Z at relative positions 9,12,6.  The fourth
// stream is known only through disjoint runs of length 21 near 16.
// Usage: c++ -O3 -std=c++17 Strict.cpp -o Strict && ./Strict 0 9
#include <algorithm>
#include <bitset>
#include <cstdio>
#include <cstdlib>
using namespace std;

constexpr int horizon=120;
constexpr int rate=1, hole=4, freeCost=6;
constexpr int y=0, x=1, z=2;
int prefix[3][256], sizeNow[3];
bitset<512> impossible;
int assigned[256], used;
long long calls;
int depth, initial, maxDeficit;

bool feasible() {
    int last=0;
    for(int i=0;i<used;++i) {
        int m=assigned[i], first=max(last+21,(4*m+2)/3-20);
        while(3*first<=4*m && impossible[first]) ++first;
        if(3*first>4*m) return false;
        last=first;
    }
    return true;
}

// Consecutive positions of a fixed length have strictly increasing sums.
// Test all harmonic pairs, including two Y versus three Z positions.
bool add(int stream, int pos) {
    int j=++sizeNow[stream], *p=prefix[stream];
    p[j]=p[j-1]+pos;
    for(int other=0;other<3;++other) if(other!=stream) {
        constexpr int width[3][3]={{0,4,2},{3,0,1},{3,2,0}};
        int a=width[stream][other], b=width[other][stream];
        int *q=prefix[other];
        for(int d=1; d*a<=j && d*b<=sizeNow[other]; ++d) {
            int s=p[j]-p[j-d*a];
            for(int i=sizeNow[other]; i>=d*b; --i) {
                int v=q[i]-q[i-d*b];
                if(v==s) return false;
                if(v<s) break;
            }
        }
    }
    // Forbid all 21-runs containing a block with that same sum.
    constexpr int left[3]={16,4,8}, right[3]={9,3,3};
    for(int d=1;d*left[stream]<=j && d*right[stream]<=21; ++d) {
        int w=d*right[stream];
        int u=p[j]-p[j-d*left[stream]]-w*(w-1)/2;
        if(u%w==0)
            for(int i=u/w+w-21;i<=u/w;++i) impossible.set(i);
    }
    return true;
}

// The first unprocessed positions are i in Y, j in X, k in Z.
// p is the last Z term (or -1). For known p, the next Z term
// is at least lo and equals lo if required. Before the first Z,
// required just records whether the possible crossing pair was used.
void scan(int i,int j,int k,int p,int lo,bool required,int deficit) {
    ++calls;
    if(!feasible()) return;
    int t=i-initial;
    depth=max(depth,t);
    maxDeficit=max(maxDeficit,deficit);
    if(t>=horizon) { puts("Search failed."); exit(1); }
    auto saved=impossible;
    if(3*j>=4*(i+1)) {
        if(add(y,i)) scan(i+1,j,k,p,lo,required,deficit+rate);
        --sizeNow[y]; impossible=saved;
        if(deficit+rate>=hole) scan(i+1,j,k,p,lo,required,deficit+rate-hole);
        return;
    }
    if(2*k<=j) {
        if(k>=lo) {
            if(add(z,k)) scan(i,j,k+1,k,k+1,false,deficit);
            --sizeNow[z]; impossible=saved;
            if(required && p>=0) return;
        }
        scan(i,j,k+1,p,lo,required,deficit);
        return;
    }
    // A pair claim needs p + next = j. Non-claims exclude next = j-p.
    int next=j-p;
    if(!required && (p<0 || next>=lo))
        scan(i,j+1,k,p,p<0?lo:next,true,deficit);
    int l=(required || p<0)?lo:max(lo,next+1);
    if(add(x,j)) scan(i,j+1,k,p,l,required,deficit);
    --sizeNow[x]; impossible=saved;
    assigned[used++]=j;
    scan(i,j+1,k,p,l,required,deficit);
    --used;
    if(deficit+rate>=freeCost) scan(i,j+1,k,p,l,required,deficit-freeCost);
}

int main(int argc,char **argv) {
    for(initial=atoi(argv[1])+27; initial<atoi(argv[2])+27; ++initial) {
        calls=depth=maxDeficit=0;
        scan(initial,(4*initial+2)/3,2*initial/3,-1,0,false,0);
        printf("Phase %d visits %lld deepest %d max deficit %d\n",
               initial-27,calls,depth,maxDeficit);
        fflush(stdout);
    }
    puts("All checks passed.");
}

