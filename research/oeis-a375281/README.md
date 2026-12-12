# First appearances in OEIS A375281

[David James Sycamore’s question](https://oeis.org/A375281) asks whether the greedy sequence is a permutation with primes in increasing order. The [Lean reduction](source.lean) in [PR 275321](https://github.com/lefttosolve2/open-math-agents/pull/275321) proves that the first occurrence of at least k distinct prime divisors always has **exactly k** and is **squarefree**. It uses Michael De Vlieger’s observation about increasing order on a fixed set of prime divisors and [@jh005479-sudo’s argument](https://github.com/jh005479-sudo/open-math-agents/blob/1236bca7f3b3dfc337f7a1b6c6b861e3ff982032/reductions/oeis-a375281.R1.lean) for the first occurrence of a multiple of each prime.

Let p be the next prime after the first k primes, with k at least three. At this first crossing, H1 says the predecessor has no missing primes from p up through its largest prime factor. In Lean, `primorial_criterion` shows this is equivalent to the record being the product of the first k primes. H2 asks for at least m compatible turns for each composite m less than p, counting up to and including the predecessor. Compatibility means different numbers of distinct prime divisors and an initial segment of primes in the union. If m remained unused, each of those turns would force a different positive successor below m. H1 alone implies coverage. Both hypotheses together imply the requested prime order as well.

## Reproduce the finite test

Use a 64-bit Linux system with GCC and assertions enabled. The input is [De Vlieger’s 10,000 published terms](https://oeis.org/A375281/b375281.txt). The recorded output uses one-based positions.

```bash
curl -fsSL https://oeis.org/A375281/b375281.txt -o bfile.txt
echo '4f4df3f5edda89948440639dabbf4c0351d641a9fb856bde0e40ca7eb56d96ca  bfile.txt' | sha256sum -c -
g++ -Wall -Wextra -O3 -std=c++17 records.cpp -o records
./records >actual.log
diff -u records.log actual.log
```

Each candidate prime set contains every missing prime through the union’s largest prime. The preceding primes can each be included or dropped. A heap for each set lists unused integers with exactly that support, starting at its squarefree product and appending factors in nondecreasing order. The search prunes when the product alone already exceeds the best candidate. The finite prime table and 128-bit arithmetic have guards to stop if they could invalidate a minimum.

The first 2,000,000 terms agree with the entire published table where they overlap. Every record through k = 15 is a primorial. The last column of [the output](records.log) reports the minimum, over those composites, of the count in H2 minus m. The smallest slack is 1 at k = 4. Both hypotheses remain open beyond the verified ranks.

To check the general Lean theorems in an initialized project checkout, copy `source.lean` to `reductions/oeis-a375281.R1.lean` and run `tools/check.sh reductions/oeis-a375281.R1.lean records.json`. The file is identical to the PR version.
