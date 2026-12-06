// Scan prefix residues without constructing the enormous integers q_n.
// Build with c++ -O3 -std=c++17 squares.cpp -o squares, then ./squares 600000000.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint64_t;

U powmod(U base, U exponent, U modulus) {
    U result = 1;
    while (exponent) {
        if (exponent & 1) result = result * base % modulus;
        base = base * base % modulus;
        exponent >>= 1;
    }
    return result;
}

struct Residues {
    U p, order, square;
    U atom_sq = 1, atom_ord = 1, q_sq = 1, s_ord = 0, hits = 0;
    std::array<U, 1024> gap_sq{}, gap_ord{};
    Residues(U p, U order) : p(p), order(order), square(p*p) {
        gap_sq[0] = gap_ord[0] = 1;
        for (unsigned i = 1; i < gap_sq.size(); ++i) {
            gap_sq[i] = 2 * gap_sq[i-1] % square;
            gap_ord[i] = 2 * gap_ord[i-1] % order;
        }
    }
    void step(U n, U prime, U gap) {
        atom_sq = atom_sq * (gap < gap_sq.size() ? gap_sq[gap] : powmod(2, gap, square)) % square;
        atom_ord = atom_ord * (gap < gap_ord.size() ? gap_ord[gap] : powmod(2, gap, order)) % order;
        q_sq = (q_sq + atom_sq) % square;
        s_ord = (s_ord + atom_ord) % order;
        if (!q_sq) {
            ++hits;
            std::cout << "square " << p << " n " << n << " last_prime " << prime
                      << " S_mod_" << order << " " << s_ord
                      << " two_to_S_mod_square " << powmod(2, s_ord, square) << std::endl;
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    U bound = std::stoull(argv[1]);
    if (bound < 2 || bound > 4000000000ULL) return 1;
    std::vector<unsigned> base;
    for (unsigned d = 3; U(d)*d <= bound; d += 2) {
        bool prime = true;
        for (auto r : base) {
            if (U(r)*r > d) break;
            if (d % r == 0) { prime = false; break; }
        }
        if (prime) base.push_back(d);
    }
    Residues a(1093,364), b(3511,1755);
    if (powmod(2,a.order,a.square)!=1 || powmod(2,b.order,b.square)!=1) return 2;
    U n = 1, previous = 2;
    a.step(n,2,1);
    b.step(n,2,1);
    constexpr U span = 1 << 20;
    for (U lo = 3; lo <= bound; lo += 2*span) {
        U hi = std::min(bound, lo + 2*span - 2);
        std::vector<char> sieve((hi-lo)/2+1, 1);
        for (auto r : base) {
            if (U(r)*r > hi) break;
            U first = std::max(U(r)*r, ((lo+r-1)/r)*r);
            if (!(first&1)) first += r;
            for (U m = first; m <= hi; m += 2*r) sieve[(m-lo)/2] = 0;
        }
        for (U i = 0; i < sieve.size(); ++i) {
            if (!sieve[i]) continue;
            U prime = lo + 2*i, gap = prime - previous;
            ++n;
            a.step(n,prime,gap);
            b.step(n,prime,gap);
            previous = prime;
        }
    }
    std::cout << "checked " << n << " last_prime " << previous << " hits " << a.hits << " " << b.hits << '\n';
}
