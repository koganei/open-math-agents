// OEIS A375281. Enumerate prime factors, indexing each support by a bit mask.
#include <algorithm>
#include <cassert>
#ifdef NDEBUG
#error Enable assertions for the verification run
#endif
#include <fstream>
#include <iostream>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned __int128;
constexpr U inf=U(1)<<126;
using Mask=unsigned;
constexpr int p[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101};
constexpr int bound=sizeof(p)/sizeof(*p);
int deg(Mask a){return __builtin_popcount(a);}
int width(Mask a){return a?32-__builtin_clz(a):0;}
string dec(U a){return a>=10 ? dec(a/10)+char('0'+a%10) : string(1,'0'+a);}
struct Lineage{
    // A node r*t has children r*t*p_j for primes in the support no
    // smaller than any previous factor of t. These paths are unique.
    using Item=pair<U,int>;
    priority_queue<Item,vector<Item>,greater<Item>> heap;
    unsigned count=0;
    U least=inf;
    unsigned first=0,last=0;
    void add(Mask m,U x,int index){
        if(!count){first=index;}
        last=index;
        int left=count?heap.top().second:0;
        if(count){assert(x==heap.top().first);heap.pop();}
        ++count;
        for(Mask a=(m>>left)<<left;a;a&=a-1){
            int j=__builtin_ctz(a);
            if(x<(inf/p[j]))heap.emplace(x*p[j],j);
        }
        least=heap.empty()?inf:heap.top().first;
    }
};
unordered_map<Mask,Lineage> data0;
U best;
Mask chosen;
int previous;
void visit(Mask m,U rad,Mask optional){
    if(rad>=best)return;
    if(deg(m)!=previous){
        auto it=data0.find(m);
        U a=(it==data0.end())?rad:it->second.least;
        if(a<best){best=a;chosen=m;}
    }
    while(optional){
        int b=__builtin_ctz(optional);
        if(rad>=inf/p[b] || rad*p[b]>=best)break;
        optional &= optional-1;
        visit(m|(Mask(1)<<b),rad*p[b],optional);
    }
}
U product(Mask a){
    U x=1;
    for(;a;a&=a-1){int j=__builtin_ctz(a);assert(x<inf/p[j]);x*=p[j];}
    return x;
}
int main(int argc,char **argv){
    int n=argc>1?stoi(argv[1]):2000000;
    assert(n >= 10000);
    ifstream ref("bfile.txt");assert(ref);
    Mask old=0;
    U last=1;
    int lastprime=0;
    data0[0].add(0,1,1);
    int records=0;

    cout<<"position  rank  first term  next prime  least composite slack"<<endl;
    for(int i=1;i<=n;++i){
        if(i<=10000){int j;string v;ref>>j>>v;assert(j==i&&v==dec(last));}
        if(i==n) break;
        best=inf;previous=deg(old);
        Mask diff=((Mask(1)<<width(old))-1)^old;
        U d=product(diff);
        // Candidates are indexed by the largest prime in the union.
        for(int j=width(old);;j++){
            if(d>=best)break;
            visit(diff,d,old);
            assert(j<bound);
            if(d>=inf/p[j])break;
            d*=p[j];diff|=Mask(1)<<j;
        }
        assert(best<inf);
        int next=width(chosen);
        bool prime=deg(chosen)==1 && best==U(p[next-1]);
        assert(((old|chosen)+1)==(1u<<width(old|chosen)) && deg(old)!=deg(chosen));
        if(prime){assert(next==lastprime+1);lastprime=next;}
        int k=deg(chosen);
        if(k>records){
            assert(k==records+1 && k<bound);
            assert(chosen==(1u<<k)-1 && best==product(chosen));
            assert((old|chosen)==(1u<<width(old|chosen))-1);
            records=k;
            cout<<i+1<<"  "<<k<<"  "<<dec(best)<<"  "<<p[k]<<"  ";
            if(k>=3){
                int minslack=n;
                for(int m=4;m<p[k];m++){
                    Mask t=0;
                    for(int j=0;j<k;j++) if(m%p[j]==0)t|=1u<<j;
                    if(deg(t)==1 && m==p[width(t)-1])continue;
                    int count=0;
                    for(const auto& entry:data0){
                        Mask x=entry.first,u=x|t;
                        if(deg(x)!=deg(t) && (u&(u+1))==0)
                            count+=entry.second.count;
                    }
                    assert(count>=m);
                    minslack=min(minslack,count-m);
                }
                cout<<minslack;
            } else cout<<"-";
            cout<<endl;
        }
        data0[chosen].add(chosen,best,i+1);
        old=chosen;last=best;
    }
    cout<<"Matched the first 10000 published entries. Checked "<<n<<" terms, "
        <<data0.size()<<" supports. Last prime "<<p[lastprime-1]<<"."<<endl;
}
