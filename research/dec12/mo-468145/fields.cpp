// Exhaustive independent checks over F_3, F_4 = F_2[t]/(t²+t+1) and F_5.
// n=2 uses all ordered initial pairs. n=4 uses cyclic companion form.
#include <array>
#include <iostream>
#include <vector>
#include <cassert>
#include <algorithm>
using namespace std;
using Row=array<int,48>;
using Matrix=array<int,16>;
int q,n,d,plusq[8][8],mulq[8][8],negq[8],invq[8];
void init(int q_,int n_){
  q=q_;n=n_;d=n*n;
  for(int i=0;i<q;++i)for(int j=0;j<q;++j){
    int a=(i+j)%q,b=(i*j)%q;
    if(q==4){
      a=i^j;
      b=(i&1?j:0)^(i&2?(j<<1):0);
      if(b&4) b^=7;
    }
    plusq[i][j]=a;
    mulq[i][j]=b;
    if(a==0)negq[i]=j;
    if(b==1)invq[i]=j;
  }
  for(int i=1;i<q;i++) assert(mulq[i][invq[i]]==1);
}
int power(int x,int k){int v=1;while(k--)v*=x;return v;}
Matrix digits(int a){
  Matrix r={};
  for(int i=0;i<d;i++){r[i]=a%q; a/=q;}
  return r;
}
void basisComm(Row &r,int offset,const Matrix &A,int k,int sign){
  // [A, E_ij] = Σ_l (A_li E_lj − A_jl E_il).
  int i=k/n,j=k%n;
  for(int l=0;l<n;l++){
    int x=offset+l*n+j,y=offset+i*n+l;
    r[x]=plusq[r[x]][mulq[sign][A[l*n+i]]];
    r[y]=plusq[r[y]][mulq[negq[sign]][A[j*n+l]]];
  }
}
int dim(const Matrix &A,const Matrix &B){
  // Compute the rank of (C,D) ↦ ([A,C],[B,D],[A,D]−[C,B]).
  Row R[48];bool present[48]={};int nullity=2*d;
  for(int i=0;i<2*d;i++){
    Row row={};
    if(i<d){
      basisComm(row,0,A,i,1);
      basisComm(row,2*d,B,i,1);
    } else {
      basisComm(row,d,B,i-d,1);
      basisComm(row,2*d,A,i-d,1);
    }
    for(int j=0;j<3*d;j++){
      if(!row[j])continue;
      if(!present[j]){
        int scale=invq[row[j]];
        for(int k=j;k<3*d;k++) R[j][k]=mulq[row[k]][scale];
        present[j]=true; --nullity; break;
      }
      int scale=negq[row[j]];
      for(int k=j;k<3*d;k++)row[k]=plusq[row[k]][mulq[scale][R[j][k]]];
    }
  }
  return nullity;
}
void small(int q_){
  init(q_,2);int N=power(q,4);
  long long total=0;
  vector<int> hist(9);
  for(int a=0;a<N;a++)for(int b=0;b<N;b++){
    int D=dim(digits(a),digits(b)); hist[D]++; total+=power(q,D);
  }
  assert(hist[8]==q*q);
  assert(hist[4]==(N-q)*(q*q+q));
  assert(hist[3]==N*N-q*q-hist[4]);
  assert(total==1LL*power(q,7)*(N+2*q*q*q-q-1));
  cout<<"n=2 q="<<q<<", all "<<N*N<<" initial pairs. Total "<<total
      <<". Fibers at dimensions 3,4,8 = "<<hist[3]<<","<<hist[4]<<","<<hist[8]<<"\n";
}
void companion(int q_){
  init(q_,4);int V=power(q,4);
  for(int a=0;a<V;a++){
    Matrix A={},v=digits(a);
    for(int i=0;i<n;i++){
      A[i*n+n-1]=v[i];
      if(i)A[i*n+i-1]=1;
    }
    for(int b=1;b<V;b++){
      Matrix B=digits(b);
      // B initially has only row 0 nonzero. Vary scalar shift and shear.
      int c=(a+b)%q, t=(a+b/q)%q;
      for(int k=0;k<d;k++){
        B[k]=plusq[B[k]][mulq[A[k]][c]];
        if(k%(n+1)==0)B[k]=plusq[B[k]][t];
      }
      int h=(a+b)%2?dim(A,B):dim(B,A);
      assert(h==n+1);
    }
  }
  cout<<"n=4 q="<<q<<", "<<V*(V-1)
      <<" cyclic companion pairs with varying shift, shear, order. All dimensions 5.\n";
}
int main(){for(int q0:{2,3,4,5})small(q0);for(int q0:{2,3,4,5})companion(q0);}
