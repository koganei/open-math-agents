// Independent exhaustive verification over F_2. Matrix entries are row-major bits.
#include <cassert>
#include <iostream>
#include <array>
#include <map>
#include <vector>
using namespace std;
struct basis {
  int rows[32] = {}, dim = 0;
  void add(int u) {
    while (u) {
      int col = __builtin_ctz(u);
      if (rows[col]) u ^= rows[col];
      else {rows[col] = u; ++dim; return;}
    }
  }
};
void check(int n) {
  const int d=n*n,N=1<<d,V=1<<n;
  const auto v = [=](int A,int u) {
    int y=0;
    for(int i=0;i<n;i++) y |= __builtin_parity((A>>(i*n)) & u)<<i;
    return y;
  };
  const auto transpose = [=](int A) {
    int T=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
      if(A&(1<<(i*n+j))) T|=1<<(j*n+i);
    return T;
  };
  const auto mul = [=](int A,int B) {
    int C=0,T=transpose(B);
    for(int j=0;j<n;j++) C|=v(A,(T>>(n*j))&(V-1))<<(n*j);
    return transpose(C);
  };
  int I=0;
  for(int i=0;i<n;i++) I|=1<<(i*n+i);
  vector<vector<int>> bracket(N,vector<int>(N)),Z(N),charts(N,vector<int>(N));
  int G=1;
  for(int i=0;i<n;i++) G*=V-(1<<i);
  for (int A=0;A<N;A++) {
    for(int B=0;B<N;B++) {
      bracket[A][B]=mul(A,B)^mul(B,A);
      if(!bracket[A][B]) Z[A].push_back(B);
    }
    for(int u=1;u<V;u++){
      basis orbit;
      for(int i=0,x=u;i<n;i++,x=v(A,x)) orbit.add(x);
      if(orbit.dim<n) continue;
      for(int y=1;y<V;y++){
        int B=0;
        for(int i=0;i<n;i++) if((u>>i)&1) B|=y<<(i*n);
        for(int b:{0,I}){
          charts[A][B^b]++;
          charts[A][B^b^A]++;
          charts[B^b][A]++;
        }
      }
    }
  }
  auto defective=[&](int L){
    vector<int> im(N,0);
    for(int e:bracket[L]) if(e) im[e]=1;
    for(int i:Z[L]) for(int j:Z[L]) if(im[bracket[i][j]])return true;
    return false;
  };
  vector<int> bad(N);
  for(int L=0;L<N;L++) bad[L]=defective(L);
  long long total=0,ordinary=0,commuting=0,noncommuting=0,cyclic=0;
  int Ncy=0,Nboth=0,Nh3=0;
  map<int,int> hist;
  for(int A=0;A<N;A++) for(int B=0;B<N;B++) {
    basis rnk;
    for(int k=1;k<N;k<<=1){
      int C=bracket[A][k],D=bracket[B][k];
      rnk.add(C | (D<<(2*d)));
      rnk.add((D<<d) | (C<<(2*d)));
    }
    int dim=2*d-rnk.dim;
    hist[dim]++;
    int count=1<<dim;
    int z=0,r=0,mark[512]={};
    for(int C:Z[A]){ z+=!bracket[B][C]; mark[bracket[B][C]]=1; }
    for(int D:Z[B]){ int e=bracket[A][D]; r+=mark[e]; mark[e]=0; }
    assert(count==z*z*r);
    for(int L : {A,B,A^B}) assert(r*z<=int(Z[L].size()));
    total+=count;
    bool comm=!bracket[A][B];
    int base=z*z*(comm ? 1 : 2);
    ordinary+=base;
    assert(count>=base);
    int excess=count-base;
    if(charts[A][B]){
      assert(!comm && z==2 && count==(1<<(n+1)));
      if(n>=3)assert(charts[A][B]==1);
      ++Ncy;
      if(charts[transpose(A)][transpose(B)]) ++Nboth;
      cyclic+=excess;
    } else if(comm) {
      if(excess) for(int L:{A,B,A^B}) assert(bad[L]);
      commuting+=excess;
    } else {
      if(excess){
        for(int L:{A,B,A^B}) assert(2*z<int(Z[L].size()));
        ++Nh3;
      }
      noncommuting+=excess;
    }
  }
  assert(total==ordinary+commuting+noncommuting+cyclic);
  assert(cyclic==6LL*G*V*(V-1)*(2*V-8));
  if(n==2)assert(total==128*(16+16-2-1));
  if(n==3){
    assert(Ncy==6*G*V*(V-1)); assert(total==6078976);
    assert(Nboth==6*G*V*V/2);
  }
  cout<<"n="<<n<<", q=2, ordered initial pairs="<<N*N<<", total="<<total<<"\n";
  cout<<"baseline="<<ordinary<<", commuting excess="<<commuting<<", cyclic excess="<<cyclic
      <<", remaining noncommuting excess="<<noncommuting<<"\n";
  cout<<"cyclic pairs="<<Ncy<<", cyclic pairs with cyclic transpose="<<Nboth
      <<", remaining noncommuting pairs with excess="<<Nh3<<"\n";
  cout<<"dimension -> number of fibers\n";
  for(auto [k,t]:hist)cout<<k<<" -> "<<t<<"\n";
}
int main(){check(2);check(3);}
