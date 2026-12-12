// C++17. Enumerate David James Sycamore's A361629 by both tie conventions.
// A chosen multiple d*k certifies use of d,2d,...,kd. Keep just k per
// driver d. The program-mode composite driver is checked to have form 2*p.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
using U = std::uint32_t;
using W = std::uint64_t;
struct Support {
    U f[22]{};
    int n=0;
    void insert(U p){ if (n==22) throw std::runtime_error("support limit"); f[n++]=p; }
};
struct Run {
    const U B;
    std::vector<U> least, last;
    Run(U b): B(b), least(B+1,0),last(2*B+1,0) {
        for(U i=2;i<=B;i++)if(!least[i]) {
            least[i]=i;
            if(W(i)*i<=B)
                for(U j=i*i;j<=B;j+=i)if(!least[j])least[j]=i;
        }
    }
    // s and t are sorted sets. Choose the largest prime appearing once.
    static U drive(Support const& s,Support const& t,bool product) {
        int i=s.n-1,j=t.n-1;
        while(i>=0 && j>=0 && s.f[i]==t.f[j]) {i--;j--;}
        if(i>=0 || j>=0) return std::max(i<0?0:s.f[i], j<0?0:t.f[j]);
        if(!product || s.n==1)return s.f[s.n-1];
        if(s.n!=2 || s.f[0]!=2) throw std::runtime_error("new kind of common support");
        return 2*s.f[1];
    }
    // d may be 2p. Merge its support and that of the trial coefficient.
    Support join(U d,U k){
        Support res;
        if(d!=2 && d%2==0){res.insert(2);d/=2;while(k%2==0)k/=2;}
        if(d>B || least[d]!=d || k>B)throw std::runtime_error("raise sieve bound");
        while(k>1){
            U p=least[k];
            if(d && d<p){res.insert(d);d=0;}
            if(p==d)d=0;
            res.insert(p);
            do{k/=p;}while(k%p==0);
        }
        if(d)res.insert(d);
        return res;
    }
    bool used(W v,Support const& s) {
        for(int j=0;j<s.n;j++){
            U p=s.f[j];
            if(W(p)*last[p]>=v) return true;
            if(s.f[0]==2 && p!=2 && W(2*p)*last[2*p]>=v)return true;
        }
        return false;
    }
    void run(bool product,W count,W print){
        std::fill(last.begin(),last.end(),0);
        Support x,y; y.insert(2);
        W a=1,b=2,peak=2,op=0;
        last[2]=1;
        U largest=2;
        std::cout<<"rule "<<(product?"product":"prime")<<"\n";
        if(print>=2)std::cout<<"1 1\n2 2\n";
        for(W i=3;i<=count;i++){
            U d=drive(x,y,product),k=last[d];
            Support z;
            W v;
            do{
                ++k;
                if(k>B)throw std::runtime_error("raise sieve bound");
                z=join(d,k);v=W(d)*k;
            }while(used(v,z));
            if(i<=print)std::cout<<i<<" "<<v<<"\n";
            if(d==2)std::cout<<"driver2 "<<i<<" "<<a<<" "<<b<<" -> "<<v<<"\n";
            U r=z.f[z.n-1];
            if(r>largest){
                if((r&(r+1))==0 || ((r-1)&(r-2))==0)
                    std::cout<<"candidate "<<r<<" at "<<i<<" c "<<v/r<<"\n";
                largest=r;
            }
            if(v==W(largest)*largest && ((largest&(largest+1))==0 || ((largest-1)&(largest-2))==0))
                std::cout<<"square "<<largest<<" at "<<i<<"\n";
            last[d]=k;x=y;y=z;a=b;b=v;
            peak=std::max(peak,v);
            // Rolling checksum modulo 2^64 for cross-checking independent implementations.
            op=op*1000003+v;
        }
        std::cout<<"length "<<count<<" largest_prime "<<largest<<" maximum "<<peak<<" checksum "<<op<<"\n";
    }
};
int main(int argc,char** argv){
    std::cout<<std::unitbuf;
    if(argc!=4){std::cerr<<"usage: walk term_count sieve_bound print_first\n";return 1;}
    W n=std::stoull(argv[1]),prefix=std::stoull(argv[3]),limit=std::stoull(argv[2]);
    if(n<3 || limit<16 || limit>500000000)return 2;
    Run run(static_cast<U>(limit));for(bool b:{false,true})run.run(b,n,prefix);
}
