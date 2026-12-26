// One-step rank certificates for strictly increasing lists.
// c++ -std=c++17 -O3 OneStep.cpp -o OneStep && ./OneStep < forms.txt
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
using W=__int128;
void check(bool x,const char *reason){
 if(!x){fprintf(stderr,"check failed: %s\n",reason);exit(1);}
}
I narrow(W x){
 check(x>-(W(1)<<63)&&x<(W(1)<<63),"integer range");
 return I(x);
}
const I S=10000000000000LL;
struct IV{I l,h;};
IV add(IV a,IV b){return {narrow(W(a.l)+b.l),narrow(W(a.h)+b.h)};}
IV mul(IV a,IV b,I d=S){
 W lo=min({W(a.l)*b.l,W(a.l)*b.h,W(a.h)*b.l,W(a.h)*b.h});
 W hi=max({W(a.l)*b.l,W(a.l)*b.h,W(a.h)*b.l,W(a.h)*b.h});
 return {narrow(lo/d-1),narrow(hi/d+1)};
}
// Interval for S exp(x / 2000000). Degree-60 Horner series.
// The absolute tail is < 2*4^61/61! < 1/S.
IV expBound(I x){
 check(-8000000<=x&&x<=8000000,"exponential argument");
 IV a{S,S};
 for(int k=60;k>=1;--k) a=add({S,S},mul({x,x},a,2000000*k));
 a=add(a,{-1,1});
 check(a.l>0,"positive exponential");
 return a;
}

using Mat=array<array<I,16>,16>;
I least;
void positive(Mat H,int n){
 for(int r=0;r<n;r++){
   I pivot=H[r][r];
   least=min(least,pivot); check(pivot>0,"Schur pivot");
   for(int i=r+1;i<n;i++)for(int j=r+1;j<=i;j++){
     W update=W(H[i][r])*H[j][r]/pivot;
     H[i][j]=narrow(W(H[i][j])-update-(i==j?n:0));
   }
 }
}

// The triple indices are in order of increasing rank on the outer
// menus and decreasing rank on the middle menu. Enumerate all upper
// sets. On allowed cells p is the minimum rank of an allowed predecessor.
using Pattern=array<int,64>;
struct Grid {
 int a,b,c,N;
 Pattern p;
 vector<Pattern> good;
 int cells=0;
 void keep(Pattern P){
   for(int j=0;j<int(good.size());){
     int k=0;
     while(k<N&&good[j][k]>=P[k])k++;
     if(k==N)return;
     k=0;
     while(k<N&&P[k]>=good[j][k])k++;
     if(k==N){good[j]=good.back();good.pop_back();}
     else j++;
   }
   good.push_back(P);
 }
 int rankOf(int l){return l%a+2*((l/a)%b)+l/(a*b);}
 void visit(int l){
   if(l<N){
     int t=min({l%a?p[l-1]:99,(l/a)%b?p[l-a]:99,l/(a*b)?p[l-a*b]:99});
     if(t==99){p[l]=99;visit(l+1);t=rankOf(l);}
     p[l]=t; visit(l+1); return;
   }
   ++cells;
   int h=0;
   for(int r=0;r<N;r++)if(p[r]==99)h=max(h,rankOf(r)+1);
   for(int H:{h,h+1}){
     auto e=[&](int y){return max(0,H-p[y]);};
     Pattern P{};
     for(int r=0;r<N;r++){
       int i=r%a, j=(r/a)%b*a, k=r/(a*b)*a*b;
       P[r]=p[r]==99?-999:min({p[r],p[i+j]-e(k),p[i+k]-e(j),p[j+k]-e(i),H-e(i)-e(j)-e(k)});
     }
     keep(P);
   }
 }
 Grid(int x,int y,int z):a(x),b(y),c(z),N(x*y*z){visit(0);}
};
Mat Q[5][5];
void verifyGrid(const Grid& g,int mu,int alpha,int pen){
 const int a=g.a,b=g.b,c=g.c,n=b*c;
 // weight cache for the range of rank bounds actually used
 IV cache[81];
 bool known[81]{};
 for(auto &P:g.good){
   IV T[16][4]{};
   for(int j=0;j<b;j++)for(int k=0;k<c;k++)for(int i=0;i<a;i++){
    int p=P[i+a*(b-1-j+b*k)];
    if(p==-999)continue;
    check(p>=-60&&p<=20,"rank");
    if(!known[p+60]){
      cache[p+60]=expBound(I(mu)*(2*p-a-c-2*b+2)-2*I(alpha)*(2*b-1)+(b==4?2*pen:0));
      known[p+60]=true;
    }
    T[j*c+k][i]=cache[p+60];
   }
   // Column s=(j,k) of T is supported on rows (i,j).
   IV QT[16][16]{};
   for(int s=0;s<n;s++)for(int v=0;v<a*b;v++){
     IV total{0,0};
     for(int i=0;i<a;i++){
       I q=Q[a][b][v][i*b+s/c];
       total=add(total,mul({q,q},T[s][i]));
     }
     QT[v][s]=total;
   }
   Mat H=Q[b][c];
   for(int s=0;s<n;s++)for(int t=0;t<=s;t++){
     IV v{0,0};
     for(int i=0;i<a;i++)v=add(v,mul(QT[i*b+s/c][t],T[s][i]));
     H[s][t]=narrow(W(H[s][t])-v.h);
     if(s!=t){
       W wid=W(v.h)-v.l;
       H[s][s]=narrow(W(H[s][s])-wid);
       H[t][t]=narrow(W(H[t][t])-wid);
     }
   }
   positive(H,n);
 }
}
int main(){
 vector<Grid> grids;long long shapes=0,systems=0;
 for(int a=1;a<=4;a++)for(int b=1;b<=4;b++)for(int c=1;c<=4;c++)if(a*b*c!=64){
   grids.emplace_back(a,b,c);
   shapes+=grids.back().good.size();
   systems+=grids.back().cells;
 }
 cout<<grids.size()<<" sizes, "<<systems<<" upper sets, "<<shapes<<" undominated bounds"<<endl;
 int count=0,mu=0,alpha=0;
 while(cin>>mu>>alpha){
   check(mu>0&&mu<=180000&&alpha>=92000&&alpha<=150000,"parameter");
   least=INT64_MAX;
   int d=max(0,111572-alpha),pen=max(0,143842-alpha+3*d);
   check(3*expBound(4*(alpha+pen-3*d)).l>=4*S,"truncate 4");
   check(4*expBound(4*(alpha+d)).l>=5*S,"truncate 5");
   check(5*expBound(4*alpha).l>=6*S,"truncate 6+");
   for(int a=1;a<=4;a++)for(int b=1;b<=4;b++){
    for(int i=0;i<a*b;i++)for(int j=0;j<=i;j++){
     I x=0;
     check(bool(cin>>x)&&x>=-100*S&&x<=100*S,"form");
     Q[a][b][i][j]=Q[a][b][j][i]=x;
    }
    positive(Q[a][b],a*b);
   }
   for(auto &g:grids)verifyGrid(g,mu,alpha,pen);
   ++count;
   cout<<"verified "<<mu<<" "<<alpha<<" extra "<<pen<<" minimum pivot "<<least<<endl;
 }
 check(cin.eof()&&count>0,"end of data");
}

