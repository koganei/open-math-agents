# Comparing the two machine models

The registered graph problem and CLRS-Lean define NP using different verifier inputs. The project encodes an instance and its certificate as a Boolean word with a unary length header. CLRS-Lean puts the certificate first, uses an extra separator symbol, and requires a Mathlib polynomial-time machine. The project also asks for finiteness on every stack alphabet.

The theorem `PathExtension.Interop.np_iff` proves that the definitions agree for **every Boolean language**. It retains the same certificate and the same length polynomial in both directions. The theorem `transport_hardness` then lets a hardness source retain its own alphabet when reducing to a Boolean graph language. [Project definition](statements/mo-267038.lean) · [CLRS-Lean verifier definition](https://github.com/TankTechnology/CLRS-Lean/blob/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8/src/CLRSLean/Chapter_34/Section_34_2_Polynomial_Time_Verification.lean) · [Equivalence proof](Interoperability.lean)

## The machine constructions

- **Finite working alphabets.** A finite program has finitely many push instructions, and their arguments have finite range over the finite control state. CLRS-Lean previously used this observation to bound all symbols reachable during execution. The new construction includes all input and output letters and builds an actual replacement Mathlib machine whose stack types are finite. Erasing its subtype tags commutes with individual instructions and every bounded execution. The replacement uses the same polynomial and number of transitions as the original machine. [Prior reachable-alphabet proof](https://github.com/TankTechnology/CLRS-Lean/blob/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8/src/CLRSLean/Chapter_34/Section_34_4_NP_Completeness_Proofs/CookLevin/ReachableAlphabet.lean) · [Replacement machine](Alphabet.lean)
- **Pair conversion.** Each direction takes at most `3|x| + 2|w| + 5` Mathlib TM2 transitions for instance `x` and certificate `w`. The output order agrees with the destination verifier. Both machines halt with their control reset and all auxiliary stacks empty. The replay separately runs each machine on all 3,969 pairs of Boolean words of lengths zero through five. [Project to CLRS](Frame.lean) · [CLRS to project](Unframe.lean)
- **Binary coding of a source alphabet.** A fixed-width, injective symbol code takes a source word to a binary word in at most `2n+2` TM2 transitions on `n` letters. Each program for a fixed alphabet and width contains a fixed finite number of push instructions per transition. The bit length is exactly the width times `n`. Applying this machine to an NP-hard source language gives a hard binary language in the graph problem’s model. [Block encoding](Blocks.lean) · [Hardness transport](BinarySource.lean)

## Verification

Run the following command with the project environment initialized and `lake` on the path.

~~~sh
bash replay_models.sh /path/to/open-math-agents
~~~

The replay first includes the machine sources in a temporary copy of the registered witness proof and runs the project checker. It then downloads four digest-pinned CLRS-Lean sources, uses their public definitions and composition theorem, compiles the equivalence proof, checks 16 axiom reports and runs the pair-conversion tests. The project-side replay covers the general equivalence and transport theorem. The graph-specific reduction from satisfiability to a partially colored cubic bipartite graph and the graph verifier machine remain open.


## A concrete NP-hard binary source

`PathExtension.ThreeCNF.binary_three_cnf_hard` proves that binary 3-CNF satisfiability is NP-hard under the registered graph definition. The source alphabet’s clause, positive, negative, variable and end markers use codes 000, 001, 010, 011 and 100. The binary language is the image of the published CLRS-Lean language under this injection. On every source-symbol list, including malformed lists, its answer agrees with the upstream total decoder. A bitstring outside the image is rejected. [Binary source theorem](NativeAnchor.lean) · [Upstream hardness theorem](https://github.com/TankTechnology/CLRS-Lean/blob/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8/src/CLRSLean/Chapter_34/Section_34_4_NP_Completeness_Proofs/GeneralClique/Completeness.lean)

The independent upstream replay used CLRS-Lean’s original Lean 4.32.0-rc1 release. All 842 transitive CLRS modules for the selected import compiled from the pinned sources. This build imports the original verifier definitions and Cook–Levin-to-3-CNF reduction chain. The other replay checks the machine equivalence on the graph project’s Lean 4.33.1 release. The upstream hardness theorem, the binary membership equivalence and the final binary hardness theorem each report only `propext`, `Classical.choice` and `Quot.sound`. [Audit output](replay-native.log)

With a CLRS-Lean checkout at commit `9352a92ba9b1d44ad1349f9e57ac31c858ec81b8`, its dependencies installed and its Mathlib cache initialized, run the following command.

~~~sh
bash replay_native.sh /path/to/CLRS-Lean
~~~

The remaining source-side problem is a polynomial-time many-one reduction from this binary language to the registered precoloring language. The theorem above supplies the NP-hard starting language for that construction.
