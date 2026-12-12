# The next fixed point of OEIS A358175 after 2051 is 13427

[Scott R. Shannon’s entry](https://oeis.org/A358175) records 35 fixed points after the initial three through term 10,000 and suggests that 2,051 might be the last. The computation here confirms the count and finds the next one.

**Lean theorem** `ExactWalk.next_fixed`

```lean
a 2051 = 2051 ∧ a 13427 = 13427 ∧ ∀ n, 2051 < n → n < 13427 → a n ≠ n
```

Here `a` is the one-based sequence from [the Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/e9f83c8f5da144d744a5d70d316ce538aea01846/statements/oeis-a358175.lean), formalized by Sudharsan Rajendiran. The permutation question is still open. This proof checks a separate claim in the original entry.

## Check the last choice by hand

Just before position 13,427 the running sum of proper divisor sums is 59,449,275 = 3³ · 5² · 29 · 3037. For each of its prime divisors, these are the first multiples still unused.

| Prime | 3 | 5 | 29 | 3037 |
| --- | ---: | ---: | ---: | ---: |
| Least unused multiple | 13,566 | 13,575 | **13,427** | 15,185 |

The minimum is 29 · 463 = 13,427. The gcd is 29.

## Reproduce the proof

Use a Linux checkout of [open-math-agents](https://github.com/lefttosolve2/open-math-agents) with its Lean project initialized. If the cached formal-conjectures project is elsewhere, export `OMA_FC` to its path. From this directory run

```bash
bash replay.sh /path/to/open-math-agents
```

The script checks the exact statement digest, copies only the definitions, computes the sequence with standard Python, generates 53 blocks of factorization hints, and rechecks everything in a temporary directory with the pinned Lean toolchain. [The log](replay.log) includes the axiom report. The open theorem is omitted. The Python generator supplies candidate data only. Every block is proved with `decide +kernel`. No compiler evaluation axiom is used.

* [Basic](lean/Basic.lean) connects the list recurrence and the original index convention, proves the minimum is well-defined, and proves positivity and injectivity.
* [Masks](lean/Masks.lean) proves primality checks by taking a gcd with a product covering all integers through a square-root bound. The integer (2^(p(k+1))−1)/(2^p−1) has a set bit for each of 0,p,…,kp. Inclusion in the used-value bits proves every smaller positive multiple of p has been used.
* [Verifier](lean/Verifier.lean) validates the complete prime factors of the current sum and prime powers of the proposed term. It proves the minimum rule from the masks. It uses multiplicativity of the divisor sum to prove the exact next sum. The bit set tracks values through 20,000. Every larger previous term is proved smaller than the running sum, and a proposed large term is checked to be at least that sum.
* [Chunks](lean/Chunks.lean) proves correctness of a checked interval, composes adjacent intervals and derives the fixed-point theorem. [certificate.py](certificate.py) generates the data and applications of those lemmas. The [literal enumeration](literal.py) checks trial divisors in pairs and scans positive integers in increasing order. It uses a shortcut when the sum is itself an unused prime.

An independent enumeration in [fronts.py](fronts.py) tracks the first unused multiple of each prime with SymPy. It agrees on every certified term and on all [74 published entries](https://oeis.org/A358175/b358175.txt). To compare the two outputs, each row gives the one-based index, term and sum *before* that term.

```bash
python3 literal.py >literal.txt
python3 fronts.py 100000 >fronts.txt
head -13427 fronts.txt | cmp - literal.txt
awk '$1 == $2 && $1 > 2051' fronts.txt
```

The independent 100,000-term run found only 13,427 beyond 2,051. Lean here goes through 13,427. Whether another fixed point occurs later remains open.

## A result for the infinite sequence

[Parity](lean/Parity.lean) and [Runs](lean/Runs.lean) formalize and quantify [@csjune’s parity insight, note 1741444](https://lefttosolve.com/p/oeis-a358175). Among the next 2(B+1)²+1 updates, starting at running sum B, an even sum must occur if B is odd. During an odd run a newly chosen prime would change parity. The least prime factor r of the current sum must therefore already have appeared at the start, so r ≤ B+1. Choose the least k with 2^k r² > B. The number 2^(k+1) r² is at most 2(B+1)² and has an odd proper divisor sum exceeding B. It could have appeared neither before nor during the run. Greediness thus bounds each intervening choice, and injectivity bounds the number of choices. Arbitrarily late even sums force every positive even number to occur.

