// Integer verifier for the three scans and harmonic collision test.
// Build: c++ -O3 -std=c++17 RunW.cpp -o RunW
// No input or third-party libraries. The proof specifies the meaning of each bit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
void check(bool b) {
    if (!b) { cerr << "Verification failed.\n"; exit(1); }
}
constexpr int Y = 7, X = 5, C = 6;
constexpr int states = 1 << (Y + X + C + 1);
struct Edge { int dest; bool h, u; };
struct Phase {
    vector<int> code, id;
    vector<int> offsets;
    vector<Edge> edges;
    vector<int> pot,left,right;
};
array<Phase,12> P;

// Is target a sum of k consecutive set-bit positions, indexed from zero?
bool block(int bits, int k, int target) {
    int a[7], n = 0;
    for (int i = 0; i < 7; i++) if ((bits >> i) & 1) a[n++] = i;
    for (int i = 0; i + k <= n; i++) {
        int s = 0;
        for (int j = 0; j < k; j++) s += a[i+j];
        if (s == target) return true;
    }
    return false;
}
int step(int bits, int width, bool advance, int fresh) {
    return advance ? (bits >> 1) | (fresh << (width-1)) : bits;
}
int ybits(int s) { return s & 127; }
int xbits(int s) { return (s >> 7) & 31; }
int cbits(int s) { return (s >> 12) & 63; }
int flag(int s) { return s >> 18; }

void build() {
    long long nodes=0, edges=0;
    for (int t=0; t<12; ++t) {
        Phase &p=P[t];
        p.id.assign(states,-1);
        int a=t%3, b=t%2, c=t%4;
        for (int s=0; s<states; ++s) {
            int y=ybits(s), x=xbits(s), z=cbits(s);
            if (flag(s) && (z & 4)) continue;
            if ((x & 4) && block(z,2,4+c/2)) continue;
            if (block(y,3,9+a)+block(x,2,4+b)+block(z,4,8+c)>1) continue;
            bool forbid=false;
            for (int j=0; j<=1; j++)
                if (block(y,6,18+2*a+j) && block(x,4,8+2*b+j)) forbid=true;
            if (forbid) continue;
            p.id[s]=int(p.code.size());
            p.code.push_back(s);
        }
        nodes+=p.code.size();
    }
    for (int t=0; t<12; ++t) {
        Phase &p=P[t], &r=P[(t+1)%12];
        bool dy=t%3==2, dx=t%2==1, dc=t%4==3;
        for (int s:p.code) {
            p.offsets.push_back(int(p.edges.size()));
            int y=ybits(s), x=xbits(s), z=cbits(s);
            bool h=t%3==0 && !(y & 8);
            bool vacant=t%2==0 && !(x & 4) && !block(z,2,4+(t%4)/2);
            bool remote=vacant && !flag(s) && ((t%4==0) ? !(z&31) : z==0);
            for (int claim=0; claim<=int(remote); ++claim)
            for (int i=0; i<=int(dy); ++i)
            for (int j=0; j<=int(dx); ++j)
            for (int k=0; k<=int(dc); ++k) {
                int yy=step(y,Y,dy,i), xx=step(x,X,dx,j), zz=step(z,C,dc,k);
                int w=(dc && (zz&4)) ? 0 : (flag(s)|claim);
                int u=r.id[yy|(xx<<7)|(zz<<12)|(w<<18)];
                if (u>=0) p.edges.push_back({u,h,vacant && !claim});
            }
        }
        p.offsets.push_back(int(p.edges.size()));
        edges+=p.edges.size();
    }
    for (auto& p:P) vector<int>().swap(p.id);
    cout << "Base states " << nodes << ", transitions " << edges << endl;
}

struct Price {
    char region;
    int h,u,rh,rate;
    // Memory 0 means last event H, 1 means U. At a tie process H first.
    int cost(int mem, Edge e) const {
        return h*e.h+u*e.u+rh*(e.h && !mem)-rate;
    }
    int next(int mem, Edge e) const {
        return 2*e.dest+(e.u ? 1 : e.h ? 0 : mem);
    }
    // Optionally keep only zero integer slack for the reachability checks.
    template<class Callback>
    void visit(int t,int i,bool equality,Callback f) const {
        auto &p=P[t],&r=P[(t+1)%12];
        for (int j=p.offsets[i/2]; j<p.offsets[i/2+1]; ++j) {
            Edge e=p.edges[j];
            int v=next(i%2,e);
            int gap=cost(i%2,e)+p.pot[i]-r.pot[v];
            if (!equality || gap==0) f(v,gap);
        }
    }
    void verify() const {
        for (auto& p:P) p.pot.assign(2*p.code.size(),0);
        // Construct a potential, then check all inequalities in a separate pass.
        for (int sweep=0; sweep<20; ++sweep) {
            bool changed=false;
            for (int t=11; t>=0; --t) {
                auto& p=P[t];
                for (int i=0; i<int(p.pot.size()); ++i) {
                    int add=0;
                    visit(t,i,false,[&](int,int gap){ add=max(add,-gap); });
                    if (add) { p.pot[i]+=add; changed=true; }
                }
            }
            if (!changed) break;
        }
        // Snap potentials to a phase class. All edge weights are multiples
        // of the modulus, and the period 12 is also a multiple of it.
        int mod=region=='F' ? 6 : 4;
        for (int t=0; t<12; ++t)
            for (int &v:P[t].pot) v+=mod-(v+t*rate)%mod;
        int height=0;
        for (int t=0; t<12; ++t) {
            auto& p=P[t];
            for (int i=0; i<int(p.pot.size()); ++i) {
                visit(t,i,false,[&](int,int gap){ check(gap>=0 && gap%mod==0); });
                height=max(height,p.pot[i]);
            }
        }
        cout << region << " potential verified, height " << height << endl;
    }

    // Use only D=0 edges for these bounds.
    // left and right upper-bound zero-excess run lengths up to a cap.
    static constexpr int cap=12;
    void reach() const {
        for (auto& p:P) {
            p.left.assign(p.pot.size(),0);
            p.right.assign(p.pot.size(),0);
        }
        for (int pass=0; pass<2; ++pass)
        for (int t=0; t<12; ++t) {
            auto &p=P[t], &r=P[(t+1)%12];
            for (int i=0; i<int(p.pot.size()); ++i)
                visit(t,i,true,[&](int v,int){
                    r.left[v]=max(r.left[v],min(cap,1+p.left[i]));
                });
        }
        for (int pass=0; pass<2; ++pass)
        for (int t=11; t>=0; --t) {
            auto &p=P[t], &r=P[(t+1)%12];
            for (int i=0; i<int(p.pot.size()); ++i)
                visit(t,i,true,[&](int v,int){
                    p.right[i]=max(p.right[i],min(cap,1+r.right[v]));
                });
        }
        // These inequalities alone suffice to justify all run-length pruning.
        for (int t=0; t<12; ++t) {
            auto &p=P[t], &r=P[(t+1)%12];
            for (int i=0; i<int(p.pot.size()); ++i) {
                check(p.left[i]>=0 && p.right[i]>=0);
                visit(t,i,true,[&](int v,int){
                    check(r.left[v]>=min(cap,1+p.left[i]));
                    check(p.right[i]>=min(cap,1+r.right[v]));
                });
            }
        }
    }

    // Store the prefix sums of occupied positions in each stream.
    // At most seven initial bits and 336 appended bits per stream.
    static constexpr int length = 360;
    struct Seen {
        int a[3][350]={};
        array<int,3> len{};
        static constexpr int stride[3]={3,2,4};
        bool matches(int stream,int width,int value) const {
            for (int j=len[stream]; j>=width; --j){
                int x=a[stream][j]-a[stream][j-width];
                if(x<=value)return x==value;
            }
            return false;
        }
        bool add(int l,int d) {
            int n=++len[l];
            check(n<350);
            a[l][n]=a[l][n-1]+d;
            // Compare each new block at the common multiple h.
            for (int h=1; h<=8 && h*stride[l]<=n; ++h) {
                int val=a[l][n]-a[l][n-h*stride[l]];
                for (int k=0; k<3; ++k)
                    if (k!=l && matches(k,h*stride[k],val)) return false;
            }
            // X lengths 1,3,5,...,15 against twice as many entries in Z.
            if(l!=0) for (int j=1; j<16; j+=2) {
                int width=l==1?j:2*j;
                if(width>n) break;
                if(matches(3-l,l==1?2*j:j,a[l][n]-a[l][n-width])) return false;
            }
            return true;
        }
        bool read(int t,int code,bool first) {
            int bits[]={ybits(code),xbits(code),cbits(code)};
            int left[]={3,2,2}, size[]={7,5,6};
            for (int j=0; j<3; ++j) if (first || t%stride[j]==0)
                for (int b=first?0:size[j]-1; b<size[j]; ++b)
                    if (((bits[j]>>b)&1) && !add(j,t/stride[j]-left[j]+b)) return false;
            return true;
        }
    };

    // Units are 2 in F, 1 in W. The target is num/den units.
    int num,den,pre;
    int excess(int D) const { return D/(region=='F'?6:4); }
    long long count=0;
    int deepest=0;
    // Look for a path on which every nonempty prefix falls short.
    // Only the lengths in Seen need restoring,
    // since each edge appends to the lists .
    bool dfs(int t,int i,int j,int paid,Seen &seen,int consecutive) {
        ++count;

        int u=t%12;
        if (!seen.read(t,P[u].code[i/2],j==pre)) return false;
        deepest=max(deepest,j);
        if (j==length)return true;
        auto saved=seen.len;

        auto &p=P[u], &r=P[(u+1)%12];
        for (int k=p.offsets[i/2]; k<p.offsets[i/2+1]; ++k) {
            Edge e=p.edges[k];
            int v=next(i%2,e);
            int D=cost(i%2,e)+p.pot[i]-r.pot[v];
            int q=paid+excess(D);
            if (den*q>=num*(j+1)) continue;
            // Every disjoint run of 21 occupied X values gives
            // a distinct vacancy in M (see Middle.py).
            int run=consecutive;
            if (t%2==0) {
                if (xbits(p.code[i/2]) & 4) {
                    if(++run==21) {
                        q+=6;
                        run=0;
                    }
                } else run=0;
            }
            if (den*q>=num*(j+1)) continue;
            int future=min(length,den*(q+1)/num);
            if (r.right[v]<min(cap,future-(j+1))) continue;
            if (dfs(t+1,v,j+1,q,seen,run)) return true;
            seen.len=saved;
        }
        return false;
    }
    void run() {
        verify();
        reach();
        check(num>0 && den>0 && pre==den/num && pre<=cap);
        for (int t=0; t<12; ++t)
        for (int i=0; i<int(P[t].pot.size()); ++i) {
            if (i==0) cout<<"Phase "<<t<<" visits "<<count<<" deepest "<<deepest<<endl;
            if (P[t].left[i]<pre) continue;
            Seen seen;

            check(!dfs(t,i,pre,0,seen,0));
        }
        cout << region << " verified " << num << "/" << den
             << " units per tick, visits " << count
             << ", deepest " << deepest << endl;
    }
};
int main(int argc,char**argv) {
    build();
    Price w{'W',24,24,0,1,3,10,3};
    if(argc==2 && string(argv[1])=="29") {w.num=29; w.den=100;}
    w.run();
    cout << "All checks passed." << endl;
}
