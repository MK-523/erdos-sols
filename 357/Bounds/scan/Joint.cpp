// Integer verifier for the three scans and harmonic collision test.
// Build: c++ -O3 -std=c++17 Joint.cpp -o Joint
// No input or third-party libraries. The proof specifies the meaning of each bit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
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
        int mod=4;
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
    // At most seven initial bits and 180 appended bits per stream.
    static constexpr int length=360;
    struct Seen {
        int a[3][192]={};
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
            check(n<192);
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

    struct Events {
        // Index the runs by their first occupied element.
        struct State { int n=0, groups=0, firstH=0; } s;
        int time[400], start[400], pick[400];
        int kind(int j) const {return tag[j];}
        int tag[400];
        Seen* occupied;
        bool possible(int lo,int hi,int j) {
            if(j>hi)return true;
            for(int q=start[j];q<start[j+1];q++){
                int now=pick[j]=time[q];
                if(j-lo>=1 && now-pick[j-1]<3)continue;
                // An H U H triple determines the three consecutive z's.
                if(j-lo>=2 && kind(j)==0) {
                    int a=pick[j-2]/3,b=pick[j-1]/2,c=now/3;
                    int x=b-c,y=a+c-b,z=b-a;
                    if(!(x<y&&y<z))continue;
                    if(j-lo>=3){
                        int w=pick[j-3]/2-a;
                        if(w>=x)continue;
                        if(j-lo>=4 && w+x!=pick[j-4]/3)continue;
                    }
                }
                if(j-lo>=3 && kind(j)==1) {
                    int z=pick[j-2]/2-pick[j-3]/3;
                    int w=now/2-pick[j-1]/3;
                    if(w<=z)continue;
                }
                if(kind(j)==0 && j-lo>=4) {
                    bool good=true;
                    int z=0;
                    for(int r=j;r>=lo;r-=4){
                        z += pick[r]/3;
                        int cnt=(j-r)/4+1;
                        if(cnt>=2 && occupied->matches(0,cnt,z)) {good=false;break;}
                    }
                    if(!good) continue;
                }
                if(possible(lo,hi,j+1))return true;
            }
            return false;
        }
        // Charge rh/4 units only when we have proved a complete H run
        // in the current group has no selected event. Each such charge
        // starts a new group at the next H run.
        int put(int t,int k,int prev) {
            check(s.n<400);
            int bonus=0;
            if(s.groups==0 || tag[s.groups-1]!=k) {
                int last=s.groups-1;
                start[s.groups]=s.n;
                tag[s.groups++]=k;
                if(last<0) {
                    // If the first H run may cross the cut, skip it.
                    s.firstH=(k==1 ? 1 : prev==0 ? 2 : 0);
                } else if(k==1 && last-s.firstH>=2 &&
                          !possible(s.firstH,last,s.firstH)) {
                    s.firstH=last+2;
                    bonus=2;
                }
            }
            time[s.n++]=t;
            return bonus;
        }
    } ev;

    // Units are 1. The target is num/den units.
    int num,den,pre;
    int excess(int D) const { return D/4; }
    long long count=0;
    int lo,first,deadline=-1,lower=-1;
    bool U[256]={};
    bool occurrence(int t,int code,Edge e,Seen& seen) {
        if ((t&1)!=0 || (xbits(code)&4)) return true;
        int x=t/2,c=t/4,r=c+3;
        U[x]=e.u;
        auto&z=seen.a[2];
        int i=seen.len[2];
        while(i>0 && z[i]-z[i-1]>c)--i;
        if(i>0 && i<seen.len[2])return ((z[i+1]-z[i-1]==x)!=e.u);
        if (e.u)return true;
        if(i>0){
            deadline=x-(z[i]-z[i-1]);
            return deadline>r;
        }
        if(i<seen.len[2])return x-z[i+1]<lo;
        lower=x-lo;
        return true;
    }
    bool advance(int t,int code,int j, Seen&seen) {
        if (j==pre) {lo=t/4-2; first=(t+1)/2;return true;}
        if ((t&3)!=0) return true;
        int b=t/4+3;
        if(!(cbits(code)&32))return deadline!=b;
        if(b<=lower || (deadline>=0 && b!=deadline))return false;
        lower=deadline=-1;
        if(seen.len[2]>=2){
            auto&z=seen.a[2];
            int w=z[seen.len[2]]-z[seen.len[2]-2];
            if(w>=first && w*2<t && U[w])return false;
        }
        return true;
    }

    int deepest=0;
    // Look for a path on which every nonempty prefix falls short.
    // Only the lengths in Seen and the fields of ev.s need restoring,
    // since each edge appends to the lists and pick is scratch space.
    bool dfs(int t,int i,int j,int paid,Seen &seen,int consecutive) {
        ++count;
        check(count<2500000000LL);

        int u=t%12;
        if (!seen.read(t,P[u].code[i/2],j==pre)) return false;
        if(!advance(t,P[u].code[i/2],j,seen))return false;
        auto d0=deadline,l0=lower;
        deepest=max(deepest,j);
        if(j==length)return true;
        auto saved=seen.len;
        auto record=ev.s;
        auto &p=P[u], &r=P[(u+1)%12];
        for (int k=p.offsets[i/2]; k<p.offsets[i/2+1]; ++k) {
            Edge e=p.edges[k];
            int v=next(i%2,e);
            int D=cost(i%2,e)+p.pot[i]-r.pot[v];
            int q=paid+excess(D);
            if (den*q>=num*(j+1)) continue;
            if (rh>0) {
                ev.occupied=&seen;
                ev.s=record;
                if(e.h) q+=ev.put(t,0,i%2);
                if(e.u) q+=ev.put(t,1,e.h?0:i%2);
                if (den*q>=num*(j+1)) continue;
            }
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
            deadline=d0;lower=l0;
            if(!occurrence(t,P[u].code[i/2],e,seen))continue;
            if (dfs(t+1,v,j+1,q,seen,run)) return true;
            seen.len=saved;
        }
        return false;
    }
    void run(int a,int b) {
        verify();
        reach();
        check(num>0 && den>0 && pre==den/num && pre<=cap);
        for (int t=a; t<b; ++t)
        for (int i=0; i<int(P[t].pot.size()); ++i) {
            if(i==0)cout<<"Phase "<<t<<" visits "<<count<<" depth "<<deepest<<endl;
            if (P[t].left[i]<pre) continue;
            Seen seen;
            ev.s=Events::State{};
            deadline=lower=-1;
            check(!dfs(t,i,pre,0,seen,0));
        }
        cout << region << " verified " << num << "/" << den
             << " units per tick, visits " << count
             << ", deepest " << deepest << endl;
    }
};
int main(int argc,char**argv) {
    check(argc==6);
    int a=atoi(argv[1]),b=atoi(argv[2]),r=atoi(argv[3]),n=atoi(argv[4]),d=atoi(argv[5]);
    check(0<=a && a<b && b<=12 && (r==0||r==2) && 1<=n && n<d && d<=100);
    build();
    cout<<"Surcharge "<<r<<endl;
    Price f{'J',24,24,4*r,1}; f.num=n; f.den=d; f.pre=d/n;
    f.run(a,b);
    cout<<"Verified phases from "<<a<<" through "<<b-1<<endl;
}
