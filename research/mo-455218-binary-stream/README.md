# Every binary word by its prescribed deadline

For every $n\ge1$, every binary word of length $n$ occurs as a contiguous, nonwrapping substring of the first $2^{n+1}$ bits of one explicit infinite stream. The accompanying generator outputs any requested prefix. The stream begins with 00; moreover, infinitely many of its blocks at the conventional boundaries for successive ordinary de Bruijn sequences fail the cyclic de Bruijn condition. [Original question](https://mathoverflow.net/questions/455218)

### Construction

Start with `001110110001000001101010010111110011`. The 36-bit seed meets the separate deadlines for orders one through five. For each subsequent order $n\ge6$, traverse precisely the length-$n$ words with at least two ones. View such a word as an edge from its length-$(n-1)$ prefix to its length-$(n-1)$ suffix. Start at the all-ones vertex, prefer an unused zero edge, and use the one edge last. Emit one bit per edge.

The allowed graph is balanced at every vertex. If the greedy tour stopped with unused edges, the residual graph would be balanced and contain the reserved one edge at every vertex with residual outgoing degree. Following one edges reaches the all-ones root, where stopping requires zero residual degree. Thus the tour uses all $2^n-n-1$ allowed words exactly once and ends at the root.

At orders $n=6,11,16,\ldots$, first emit $0^{n+4}1\,0^{n+4}$, then $n-1$ ones to initialize the tour. That first fragment contains every word with at most one 1 at each of the next five orders, including order $n$. At any other order, appending a single 1 to the previous tour's final run initializes the next tour. The savings from the omitted $n+1$ edges at each stage pay for the extra fragments. The proof bounds the total length at the end of *each* stage by the required $2^{n+1}$.

For $p=5,10,15,\ldots$, the interval of $2^p$ bits starting at zero-based position $2^p-2$ contains at least $p+1$ consecutive zeros. It therefore repeats the $p$-bit all-zero word even without wrapping. This rules out every choice of rotations for consecutive ordinary de Bruijn blocks at their prescribed positions.

### Computation and prior work

The generator keeps one byte per active vertex and updates a rolling bit mask. It uses $O(m)$ working bytes to produce $m$ bits, with $O(m)$ operations on $O(\log(m+1))$-bit words, counting population count as a word operation. With linear bit cost per such operation the time bound is $O(m\log(m+1))$. Lean proves that the total number of available binary edge slots up to its own prefix cutoff is at most $8(m+1)$, and proves that the general tour's edge choice is precisely the indexed generator's zero-before-one test. The claim concerns generating the first $m$ output bits. Polylogarithmic-time random access to bit $m$ is a separate question.

Universal cycles for fixed weight ranges, including words with at least two ones, are established work of Sawada, Williams and Wong. Becher and Heiber proved that binary de Bruijn sequences extend across two orders. The addition here is the coordinated treatment of the low-weight words across orders, with the exact linear-prefix bound and a proof of failure of infinitely many ordinary de Bruijn blocks. The prior @Genbox statement and pending proofs check three orders of the asker's finite example. [Sawada, Williams and Wong](https://www.socs.uoguelph.ca/~sawada/papers/den-range.pdf) · [Becher and Heiber](https://staff.dc.uba.ar/becher/papers/edb.pdf) · [Earlier formalization](https://github.com/lefttosolve2/open-math-agents/pull/90637) · [Earlier finite proof and scope note](https://github.com/lefttosolve2/open-math-agents/pull/174962)

### Reproduce

In a disposable project checkout, set `rev` to the signed companion commit linked by the reviewer note.

```sh
git fetch https://github.com/koganei/open-math-agents.git "$rev"
git restore --source=FETCH_HEAD -- research/mo-455218-binary-stream
src=research/mo-455218-binary-stream
cp "$src/statements/mo-455218.lean" statements/mo-455218.lean
cp "$src/proofs/mo-455218.lean" proofs/mo-455218.lean
tools/oma.sh setup
tools/check.sh statements/mo-455218.lean /tmp/stream-statement.json
tools/check.sh proofs/mo-455218.lean /tmp/stream-proof.json
python3 -I "$src/prefix.py" --check 20
python3 -I "$src/prefix.py" 100
```

Both project checks passed on formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1. The Python check verifies each word at its own deadline through order 20, verifies the exact high-weight tours, and checks repeated windows in the ordinary block positions. The first 488 bits also matched a direct evaluation of the Lean generator.
