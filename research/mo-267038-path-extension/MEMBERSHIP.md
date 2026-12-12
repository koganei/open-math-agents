# A polynomial-time verifier under the project checker

The original binary language for MO 267038 is in NP. The submission `proofs/mo-267038.R2.H1.lean` proves the exact H1 of the existing reduction using only its registered parent and Mathlib. The project’s Lean toolchain checks the whole finite-alphabet verifier. Together with the previously submitted H4 this discharges the membership side. The joint replay also proves the original NP-completeness theorem with the Cook–Levin hardness source. [Project H1](proofs/mo-267038.R2.H1.lean) · [Graph-theoretic proof](SOLUTION.md) · [Hardness](HARDNESS.md)

The witness gives a complete partition as three-edge paths. The verifier checks that both binary words encode the same simple graph, that every vertex has degree three, that deleting each edge leaves its endpoints connected, and that the requested paths belong to a partition covering every graph edge exactly once. Coverage is unique among distinct unordered edge sets. Duplicating or reversing a path description therefore has exactly the semantics of the registered problem. Re-encoding both inputs catches malformed lengths, asymmetric matrices and invalid one-hot labels. The existing witness proof bounds a shortest certificate by three times the input length. [H4 and the certificate bound](proofs/mo-267038.R2.H4.lean)

## Finite-stack implementations

CLRS-Lean already provides machine constructions for composition, streaming rewrites, word comparison and same-input concatenation. The joint proof uses those constructions. The project checker restricts imports, so this H1 supplies independent finite-stack implementations for its graph verifier. [Prior composition proof](https://github.com/TankTechnology/CLRS-Lean/blob/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8/src/CLRSLean/Chapter_34/Section_34_1_Polynomial_Time/Composition.lean) · [Prior word-machine library](https://github.com/TankTechnology/CLRS-Lean/tree/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8/src/CLRSLean/Chapter_34/Section_34_4_NP_Completeness_Proofs/PolyBuilder)

The following properties hold on arbitrary words and permitted finite alphabets.

- Sequential composition runs the first machine, copies its output through a buffer using the intermediate alphabet equivalence, and starts the second machine with that word. A syntactic upper bound on pushes per transition gives a polynomial bound on intermediate length. [Composition](PipelinePoly.lean) · [Output-length bound](StackGrowth.lean)
- Same-input concatenation duplicates the input, invokes both machines on private stacks, and places the left output ahead of the right output. The transfer uses the explicit input and output alphabet equivalences and permits either machine to share its own input and output stack. [Machine and clock](ForkRuns.lean)
- A finite-state streaming machine emits a finite packet per input letter and a final packet on end of input. A separate comparison machine handles arbitrary delimited pairs, including unequal lengths and empty words. Both have linear time bounds for a fixed finite rule table. [Streaming](StreamPoly.lean) · [Comparison](ComparePoly.lean)
- The graph search uses fixed-length Boolean layers and at most one round per vertex. The machine-level iteration proof controls time across rounds, including empty input and zero iterations. [Search](DepthSearch.lean) · [Edge deletion](BridgeSearch.lean)

Fiala’s precoloring theorem and the reduction by @grp06 concern hardness. @leyanpan registered the binary language and @theopavlove separated the complexity obligations. This H1 implements polynomial-time membership for that language and connects it to the verifier used in the joint proof. [Original statement](https://github.com/lefttosolve2/open-math-agents/pull/129032) · [Earlier split](https://github.com/lefttosolve2/open-math-agents/pull/243902)

## Reproduce

From this companion directory, run the official replay with the initialized project and its pinned Lean 4.33.1.

```sh
bash replay.sh /path/to/open-math-agents
```

The replay checks the parent reduction and the H1, H3 and H4 children with the project checker. It audits named declarations and exercises all four new word-machine operations over 4,858 complete runs, checking their outputs, exact step counts and every final stack. The indexed verifier also agrees with independent graph and exact-cover checks on 1,733 raw pairs. The single submitted H1 file is sufficient for the official checker. `prepare_membership.py` documents its assembly from the readable component files. [Replay](replay.sh) · [Assembly](prepare_membership.py) · [Machine tests](library_driver.lean.txt)

The hardness companion still uses its external Cook–Levin dependency. From the same directory, run `bash replay_native_graph.sh /path/to/CLRS-Lean` with CLRS-Lean commit `9352a92ba9b1d44ad1349f9e57ac31c858ec81b8` for the joint proof. [Joint kernel transcript](native-complete-full.log)

