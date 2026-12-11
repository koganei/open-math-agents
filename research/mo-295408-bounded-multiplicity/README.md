# Weak Foulkes for multisets with multiplicities at most two

For every pair of integers $0<n<m$, let a multiset have $nm$ entries, with each color occurring once or twice. There are at least as many partitions into $m$ unordered blocks of size $n$ as into $n$ unordered blocks of size $m$. Blocks may repeat. The Lean theorem uses the project's original enumeration of partitions. The general question allows colors that occur three or more times and remains open. [Original question and answers](https://mathoverflow.net/questions/295408/partitions-of-a-multiset-into-equal-parts) · [Lean proof](proofs/mo-295408.R1.H2.R1.H1.lean)

Nate asked the question and darij grinberg identified the relation to Foulkes' conjecture. The project statement is by @MBMMurad. The parent reduction by @alexbesp18 separates the distinct-entry count. Madireddi's Corollary 67 states the comparison for $m>3n$ through invariants of the subgroup that swaps equal copies. Its displayed proof invokes $m\ge4n$. The argument here is independent of that range. Peng's preprint proves new cases of the stronger Foulkes conjecture, bringing the known small orders through $n=9$ and covering a quadratic range. The result here covers all multiplicity-two inputs, including adjacent dimensions $m=n+1$ for arbitrary $n$. Our earlier dominant-color estimate covers a different choice of multiplicities. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-295408.R1.lean) · [Madireddi, 2023 doctoral dissertation, chapter 5](https://www.etd.ceu.edu/2023/madireddi_sai.pdf#page=56) · [Peng, Theorems 1.1 and 1.2](https://hexagonmath.org/2612.00293v1) · [Dominant-color result](https://github.com/lefttosolve2/open-math-agents/pull/260501)

## Counting argument

Arrange the individual colors in a word and cut it into labeled rows. Forgetting both row labels and the order within each row gives exactly the registered partitions. To recover the unordered count from the words, weight each word by the factorials of its equal-row multiplicities and by the factorials of the within-row color multiplicities. The sum of these weights equals the unordered count times the number of row and seat permutations.

With at most two copies of each color, the within-row weight counts subsets of pairs of identical letters that stay together. If $r$ prescribed disjoint pairs all stay in one row per pair, their probability is at most $(b-1)^r/[(N-1)(N-3)\cdots(N-2r+1)]$ for $N$ positions in rows of size $b$. This follows by exchanging color and row-label assignments and counting the row labels left after removing two matching labels. An exponential-series estimate bounds the average weight from within rows by $(1+x)e^x$, where $x=(b-1)/2$.

Two identical nonempty rows must consist entirely of distinct doubled colors. Deleting the two rows and prescribing the matching colors bounds their extra contribution. Induction gives twice the within-row bound for the full normalized count when $b\ge 4$. The factorial ratio between the two rectangle orientations then proves the comparison outside a finite list. Rational pair-count bounds cover the remaining adjacent rectangles with smaller side from 6 through 15.

## Exact recurrence

Let $P(k,b,d)$ count unordered partitions into $k$ blocks of size $b$ with $d$ distinct doubled colors and $s=kb-2d$ singleton colors. Point one of the $k$ blocks. If its contents include both copies of $j$ doubled colors, one copy of $l$ doubled colors and $p=b-2j-l$ singletons, removing it leaves $d-j-l$ doubled colors. Each row content present twice contributes a second choice of the pointed block. Those contents consist of $b$ doubled colors. Thus, for $k\ge 2$,

$$
kP(k,b,d)=\sum_{j,l}\binom dj\binom{d-j}l\binom{s}{b-2j-l}
 P(k-1,b,d-j-l)+\binom db P(k-2,b,d-b).
$$

Terms with impossible choices vanish. For valid inputs, $P=1$ when $k=0,1$. Lean proves this recurrence directly against the registered count. It checks the small integer tables against the recurrence before using any table entry. For example, $15$ doubled colors in the $5\times6$ rectangle give $3{,}892{,}197{,}524{,}215$ and $26{,}799{,}602{,}605{,}776$ partitions.

## Reproduction

Run the script with a checkout initialized by the project's setup command, with `lake` on the path. Set `OMA_FC` to the pinned formal-conjectures checkout if it is outside the default location.

```sh
bash replay.sh /path/to/open-math-agents
```

The script verifies file hashes, runs the project checker on the reduction and its proof, and audits named theorems. It then compares the pointed recurrence with Burnside counts from permutations of the doubled pairs and with direct enumeration on the smallest instances. [Replay](replay.sh) · [Independent counts](verify.py) · [Expected output](verify.log)

