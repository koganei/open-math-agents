# A bijection for Sulanke’s recurrence in dimension two

[MathOverflow 348907](https://mathoverflow.net/questions/348907) asks for a bijection in dimension two or three. Robert Sulanke had already proved the numerical identity in [Proposition 9](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v11i1r54). Here is a direct deletion and insertion proof in dimension two, for every size. It leaves the higher-dimensional bijection open.

Write U for the second coordinate step and D for the first. A legal path is a Dyck word, and a strict ascent in the question is DU. Let $N(n,k)$ count the Dyck paths of semilength $n$ with $k$ such occurrences. Append one D and regard the resulting word as an oriented circle, up to rotation. Each circle with $n$ letters U and $n+1$ letters D has a unique legal cut. Indeed, assign increments $+1,-1$ and cut at the first minimum among the partial sums before the last endpoint. Every later partial sum is at least that minimum. Every earlier partial sum is strictly greater, so it remains at least the minimum after crossing the endpoint of total height $-1$. These same two inequalities are necessary for a legal cut. Its last letter is D, and removing it recovers the Dyck path. This is the sum-minus-one case of the Dvoretzky–Motzkin cycle lemma. [Dershowitz and Zaks, *The Cycle Lemma and Some Applications*](https://groups.csail.mit.edu/tds/papers/Zaks/TM-271.pdf) The cut transports any marks on letters or gaps.

For $n\ge2$, mark an unordered pair of the $n+1$ letters D in the large circle. Delete them and exchange U with D on the surviving letters. This gives the smaller circle with $n-1$ letters U and $n$ letters D. For each of its $2n-1$ gaps, retain the number of deleted letters that occupied the gap. The sum of those numbers is two. Conversely, place that many U into each recorded gap, mark them all, exchange U and D everywhere, and take the unique legal cut. These operations are mutual inverses. In particular, two adjacent deleted letters give a double insertion in one gap. The added terminal D is eligible to be marked, which explains the factor $\binom{n+1}{2}$.

A nonempty Dyck word with $j$ occurrences of DU has $j+1$ circular U-runs after adjoining D. Interchanging the letters preserves the run count, since a circle containing both letters has equally many U-runs and D-runs. Inserting a positive block of U into a gap of the smaller circle increases the run count by one exactly when both neighbors are D. Multiple insertions into the same gap increase it only once.

Fix a smaller path with $k-h$ ascents. Its circle has $k-h+1$ D-runs. Among its $n$ letters D there are thus $g=n-1-k+h$ gaps DD. Exactly $h$ distinct DD gaps must receive insertions to obtain a large path with $k$ ascents. Choose the $h$ gaps and put one U into each. The remaining $2-h$ identical letters may go into any of the $2n-1-g+h=n+k$ gaps that are ordinary or already chosen. Stars and bars gives $\binom{n+k+1-h}{2-h}$ choices. Summing the disjoint fibers proves

$$
\binom{n+1}{2}N(n,k)=
\sum_{h=0}^2
\binom{n-1-k+h}{h}\binom{n+k+1-h}{2-h}N(n-1,k-h).
$$

The permitted range is $0\le k\le n-1$. An impossible smaller statistic contributes zero. For $n=1$ the unique size-one path and the empty path give the identity directly. As a small example, the smaller circle UDD has three gaps. Its only DD gap can receive both letters or one letter accompanied by another in either ordinary gap. These three choices increase the statistic by one. The other three choices leave it unchanged.

The project’s [existing finite statement](https://github.com/lefttosolve2/open-math-agents/blob/78dcd93703d02862f014ec39483070482f919eb7/statements/mo-348907.lean), credited to Genbox, checks small values including one three-dimensional size. This construction gives an explicit inverse for arbitrary size in dimension two. Sulanke also gave a combinatorial proof for a different recurrence involving three successive Narayana polynomials. [The Narayana distribution](https://www.sciencedirect.com/science/article/pii/S0378375801001926)

## Lean and independent verification

The [Lean proof](proofs/mo-348907.lean) uses the original `N`, `isPath`, and `asc` from the [upstream statement](statements/mo-348907.lean). Its declarations include the following.

| Declaration | Verified claim |
| --- | --- |
| `unique_good_cut`, `changeCut` | Each decorated circle has one legal representative. Changing weights transports its marks bijectively. |
| `deletionEquiv` | Deleting two marked down-steps and recording the insertion gaps has a two-sided inverse. |
| `runs_after_insert` | The new circular run count equals the old count plus the number of distinct occupied DD gaps. |
| `card_occupied` | The two binomial factors count insertions with a prescribed number of occupied special gaps. |
| `card_paths`, `circleEquiv` | The count of legal circles with a specified statistic agrees with the original path enumeration. |
| `all_sizes` | The two-dimensional recurrence holds for every positive semilength and every admissible ascent count. |

All six named groups are in the `Sulanke` namespace. The code indexes a gap by its following surviving letter. The independent [Python implementation](compare.py) indexes a gap by its preceding letter. Each program uses the same convention in both directions. The test enumerates every marked path and every possible gap multiset at sizes two through nine. It checks both composites, matches the change in ascents, and counts the three fibers separately for every smaller path. The [recorded output](compare.log) covers 285,860 objects in each direction.

Use Lean 4.33.1, [open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/78dcd93703d02862f014ec39483070482f919eb7) and the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From this directory run

```sh
OMA_FC=/path/to/formal-conjectures bash replay.sh /path/to/open-math-agents
```

The script runs the project's checker on the original finite statement, audits the two all-size declarations separately, and repeats the enumeration with Python 3. The proof and the upstream statement are pinned by SHA-256.
