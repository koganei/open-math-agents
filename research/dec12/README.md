# Independent checks for four reductions

The Lean files in the upstream submission carry the exact claims. These supplements give additional checks and arguments. No supplement is an axiom or computational oracle in a submitted proof.

## [A361629](https://oeis.org/A361629)

Run `bash oeis-a361629/replay.sh` on Linux with Python 3, a C++17 compiler, curl and sha256sum. It downloads the [extended table](https://oeis.org/A361629/b361629.txt) from Michael De Vlieger, checks its digest and compares both recurrences with the table. Pass a path to the same table as the first argument to run offline. The recorded file has 16,384 entries. Its data are not redistributed here.

With the written greatest-prime rule the first difference is at 89. The prime supports of 46 and 92 both equal {2,23}. All of 23, 46, 69 and 92 are used. The next term is 115, independently certified by the Lean theorem `term_89`. With the product tie rule from the Mathematica code the driver is 46. Its next unused multiple is 138. The product rule agrees with every entry in the extended table. The short data on the OEIS page end at position 83.

Three independent implementations are included.

* [reference.py](oeis-a361629/reference.py) keeps a set and factors both preceding terms from scratch.
* [check.cpp](oeis-a361629/check.cpp) stores all used values in a hash table, computes symmetric differences directly and tests the first 20 million terms of the written rule. It confirms the [three finite inputs](oeis-a361629/direct.log) of `bound64`. The value at 976 is 32, the value at 18,538,563 is 1,572,927 (three times 524,309), and there is no driver 2 between positions 977 and 20,000,000 inclusive.
* [walk.cpp](oeis-a361629/walk.cpp) uses a different representation. When a driver d chooses kd, every positive multiple up to kd is used. A number greater than 1 is used exactly when it belongs to at least one such progression, including the seed 2. The implementation checks all prime divisors and, for product ties, all drivers of the form 2p with p odd prime. It stops on any other composite driver. The two independent [20-million-term checksums](oeis-a361629/trial.log) for the written rule agree, with every term from 3 onward included. The [100-million-term runs](oeis-a361629/run.log) show the last driver 2 at 976 for the written rule and at 873 for the program.

The finite checks are computations outside Lean. Given precisely the three finite inputs, `bound64` excludes 64 before index 4,294,967,294. The first later 2-step cannot be inherited. A prime r at least 524,309 one away from a power of two must have its square in its own block. Arithmetic excludes all such r below 2,147,483,647. Entering r takes at least r positions, and the block must contain the r−1 smaller positive multiples before the square. This proves the bound. The unconditional prime order and odd-factor coverage theorems and the proof of the reduction use none of the numerical inputs.

## [Prime-square tilings](https://mathoverflow.net/questions/487157)

See [two further Lean corollaries](mo-487157/README.md). Use `bash mo-487157/replay.sh` with the staged project as described there.

## [Manin matrices](https://mathoverflow.net/questions/468145)

Compile `g++ -std=c++17 -O3 mo-468145/audit.cpp -o audit` with assertions enabled. Run `./audit | diff -u mo-468145/audit.txt -`. It compares the original equations to the dimension formula for all 256 and 262,144 initial pairs in sizes two and three over the binary field. There are 3,712 and 6,078,976 completions respectively.

Run the same check with `fields.cpp` and `fields.txt` for the additional fields of orders 3, 4 and 5, as well as the size-four cyclic examples.

## [Birthday conjecture](https://oeis.org/A033810)

[The counting argument](oeis-a033810/extras.md) uses the Lean threshold estimate to bound the number of possible exceptions. The argument here is a mathematical supplement. The project checker verifies the two-sided localization and the exact reduction. The proof of Brink's conjecture remains open.
