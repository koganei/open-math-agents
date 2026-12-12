// Independent verifier. Keep an exact hash set of all individual terms.
// No use of the frontier representation or the merged-support code in walk.cpp.
#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <stdexcept>
#include <algorithm>
using namespace std;
using word = uint64_t;
static constexpr int M=20000000, H=1<<25;
struct History{
 vector<word> h=vector<word>(H);
 bool insert(word z) {
   int t=(z*11400714819323198485ull)>>(64-25);
   while(h[t] && h[t]!=z)t=(t+1)&(H-1);
   if(h[t])return false;
   h[t]=z;return true;
 }
};
int main(){
 History seen;
 vector<int> divisor(M+1), next_coeff(M+1,1);
 for(int k=2;k<=M;k++)if(!divisor[k])for(int j=k;j<=M;j+=k)divisor[j]=k;
 vector<int> previous,current{2},difference;
 seen.insert(1);seen.insert(2);
 word checksum=0;int peak=2;
 for(int i=3;i<=M;i++){
   difference.clear();
   set_symmetric_difference(previous.begin(),previous.end(),current.begin(),current.end(),back_inserter(difference));
   int p=difference.empty()?current.back():difference.back();
   if(p==2)cout<<"driver2 "<<i<<"\n";
   int& k=next_coeff.at(p);
   while(!seen.insert(word(p)*k))k++;
   word value=word(p)*k;
   if(value==64)throw runtime_error("64 found");
   checksum=checksum*1000003+value;
   previous.swap(current);current.clear();
   current.push_back(p);
   for(int u=k;u>1;){
     int t=divisor.at(u);
     if(t!=p)current.push_back(t);
     while(u%t==0)u/=t;
   }
   sort(current.begin(),current.end());
   if(peak<=524287 && current.back()>524287)cout<<"crossing "<<i<<" "<<value<<" prime "<<current.back()<<"\n";
   peak=max(peak,current.back());
   k++;
 }
 cout<<"length "<<M<<" largest_prime "<<peak<<" checksum "<<checksum<<"\n";
}
