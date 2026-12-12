# From Cook–Levin to the registered path problem

The seven files in PR #262302 prove the registered assertion `InNP Recognition ∧ NPHard Recognition` for extending prescribed three-edge paths in a bridgeless cubic graph. Both halves use Mathlib’s finite-alphabet stack Turing machines. The four original reduction obligations are membership, hardness, the color/path correspondence and the witness bound. The hardness obligation has two children. [Original question](https://mathoverflow.net/questions/267038) · [Submitted files](https://github.com/lefttosolve2/open-math-agents/pull/262302/files)

The two children meet at a language of signed not-all-equal triples over Boolean words. A literal is a sign bit, one 1 for each unit of its variable index, and a terminating 0. Three successive literals form a clause. A word belongs to the language exactly when it parses completely and some assignment gives both truth values in every clause. This admits the empty formula and excludes incomplete literals and clauses. [Parser](CanonicalParser.lean) · [Language](CanonicalLanguage.lean) · [Registered hardness reduction](reductions/mo-267038.R2.H2.R1.lean)

1. The first child proves this Boolean language NP-hard. It takes finite-alphabet Cook–Levin and the conversion from typed 3-SAT to monotone NAE from @jonradoff’s proof for MO 156324. The Cook–Levin library originated in Google DeepMind’s *formal-papers* (Apache 2.0). The new writer serializes the positive literals and proves polynomial running time and equivalence for every typed formula. Independent truth tables and a Lean bit comparison cover 435 formulas, including nine unsatisfiable ones and 61,181 output bits. [Prior project proof](https://github.com/lefttosolve2/open-math-agents/blob/71fb7fd5b673bc6473f830626d26c6fdad75d0f5/proofs/mo-156324.R1.H2.lean) · [New writer](PaperBridge.lean) · [Independent cases](paper_source_cases.py)
2. The second child writes the cubic bipartite graph instance and its prescribed paths using a polynomial stack machine. It gives a valid rejecting instance for malformed inputs. The reduction proves that the input belongs to the signed language exactly when the output extends. This includes the graph gadgets and the bit-level writer on all input words. Fiala supplied the source gadgets, @grp06 contributed an earlier two-block path gadget, @leyanpan formalized the question and @theopavlove separated membership from hardness. [Graph proof and tests](BINARY-GRAPH.md) · [Submitted writer](proofs/mo-267038.R2.H2.R1.H2.lean)

## Reproduction

Run these commands from this directory with an initialized open-math-agents checkout using its pinned Lean 4.33.1. If the project Mathlib cache lives elsewhere, set `OMA_FC` to its directory.

```sh
bash replay.sh /path/to/open-math-agents
bash replay_registered.sh /path/to/open-math-agents
```

The first command checks the hashes and invokes the project’s unmodified `tools/check.sh` on every submitted file. The second builds dependencies in a clean temporary directory, applies the reductions to the proved obligations and checks the resulting term against `type_of% @OMA.S_mo_267038.main`. Its four axiom audits report only `propext`, `Classical.choice` and `Quot.sound`. Both commands use the project’s own toolchain and Mathlib. [Project transcript](replay-official-complete.log) · [Original theorem and source tests](registered-replay.log) · [Staging code](prepare_registered_replay.py)

For planar graphs a different cube replacement preserves the number of solutions. On simple planar cubic bipartite graphs the decision problem remains NP-complete, and counting partitions is #P-complete even without prescriptions. The planar conclusions also use published source theorems identified in the separate proof. [Planarity, counting and reproduction](PLANAR.md)
