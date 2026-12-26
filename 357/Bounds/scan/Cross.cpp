// C++17 finite check of the 9:12:16 comparison in the lower part of F.
// Build with c++ -O3 -std=c++17 Cross.cpp -o Cross
#include <algorithm>
#include <bitset>
#include <cstdlib>
#include <iostream>
using namespace std;

void check(bool ok) {
    if (!ok) {
        cerr<<"Verification failed.\n";
        exit(1);
    }
}

constexpr int Y=0, S=1, D=2;
constexpr int horizon=120, num=5, den=21;
constexpr int allowance=115;
int prefix[3][256]={}, len[3]={};
bitset<512> blocked;
int assigned[256], countAssigned=0;
long long visits;
int maxDepth, maxDeficit;

// Match the sum of 'width' consecutive entries in Y or S.
// In D, take every second entry, testing both parities.
bool matches(int stream, int width, int value) {
    if (stream==D) {
        for (int j=len[D];j>=2*width-1;--j) {
            int sum=0;
            for (int i=j;i>j-2*width;i-=2)
                sum+=prefix[D][i]-prefix[D][i-1];
            if (sum<=value) return sum==value;
        }
    } else {
        for (int j=len[stream];j>=width;--j) {
            int sum=prefix[stream][j]-prefix[stream][j-width];
            if (sum<=value) return sum==value;
        }
    }
    return false;
}

// If the sum is that of 'width' consecutive integers starting
// at x, this forbids any occupied X group of 21 containing them.
void forbid(int width, int value) {
    if (width>21) return;
    value-=width*(width-1)/2;
    if (value%width) return;
    int x=value/width;
    for (int i=x+width-21;i<=x;++i) blocked.set(i);
}

// Assign the earliest available start to each required group.
bool canAssign() {
    int last=-21;
    for (int r=0;r<countAssigned;++r) {
        int m=assigned[r];
        int x=max(last+21,(4*m+2)/3-20);
        while (3*x<=4*m && blocked[x]) ++x;
        if (3*x>4*m) return false;
        last=x;
    }
    return true;
}

// Successive D values d_i are sums of adjacent C entries.
// Their successive gaps equal g_i+g_(i+1), with g_0 of the
// same parity as d_0 since g_0=d_0-2c_0.
bool possibleGaps() {
    if (len[D]<2) return true;
    int first=prefix[D][1];
    int firstStep=prefix[D][2]-2*first;
    for (int g=(first%2 ? 1 : 2);g<firstStep;g+=2) {
        int p=g;
        bool ok=true;
        for (int i=2;i<=len[D];++i) {
            p=prefix[D][i]-2*prefix[D][i-1]+prefix[D][i-2]-p;
            if (p<1) {ok=false; break;}
        }
        if (ok) return true;
    }
    return false;
}

bool append(int stream, int position) {
    int t=++len[stream];
    prefix[stream][t]=prefix[stream][t-1]+position;
    if (stream==Y) {
        for (int h=1;4*h<=t;++h) {
            int v=prefix[Y][t]-prefix[Y][t-4*h];
            if (h%4==0) forbid(h/4*9,v);
            if (matches(S,3*h,v) || matches(D,3*h,v)) return false;
        }
    } else {
        if (stream==D && !possibleGaps()) return false;
        int v=0,step=(stream==D ? 2 : 1);
        for (int i=t,h=1;i>0;i-=step,++h) {
            v+=prefix[stream][i]-prefix[stream][i-1];
            if (h%4==0) forbid(h/4*3,v);
            if (h>=2 && matches(stream==S ? D : S,h,v)) return false;
            if (h%3==0 && matches(Y,h/3*4,v)) return false;
        }
    }
    return true;
}

// n Y positions have been processed. Cost includes all missing Y values
// processed so far and all free M vacancies, even on the current tick.
// y and m are the next positions to process in their two intervals.
void explore(int n, int cost, int y, int m) {
    ++visits;
    if (!canAssign()) return;
    maxDepth=max(maxDepth,n);
    maxDeficit=max(maxDeficit,num*(n+1)-cost);
    check(n<horizon);
    auto old=blocked;
    if (3*m<=4*y) {
        // Consider singleton, pair sum and vacancy assigned to W.
        for (int k : {S,D}) {
            if (append(k,m)) explore(n,cost,y,m+1);
            --len[k];
            blocked=old;
        }
        assigned[countAssigned++]=m;
        explore(n,cost,y,m+1);
        --countAssigned;
        // Also allow a vacancy not assigned to W unless it meets the target.
        if (cost+allowance<num*(n+1)) explore(n,cost+allowance,y,m+1);
    } else {
        if (append(Y,y)) explore(n+1,cost,y+1,m);
        --len[Y];
        blocked=old;
        if (cost+den<num*(n+1))
            explore(n+1,cost+den,y+1,m);
    }
}

int main() {
    for (int y=27;y<36;++y) {
        visits=maxDepth=maxDeficit=0;
        explore(0,0,y,(4*y+2)/3);
        cout<<"Phase "<<y-27<<" visits "<<visits
            <<" deepest "<<maxDepth<<" largest deficit "<<maxDeficit<<endl;
    }
    cout<<"All checks passed."<<endl;
}
