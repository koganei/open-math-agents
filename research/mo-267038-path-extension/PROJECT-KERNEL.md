# Independent CLRS-Lean proof on Lean 4.33.1

All seven submitted files and the original theorem also check using only the project’s own dependencies. [Official proof and replay](REGISTERED-HARDNESS.md)

The project’s version of Lean proves both membership and hardness for the registered binary language of partial three-edge path partitions in bridgeless cubic graphs. The statement is `InNP Recognition ∧ NPHard Recognition`. Membership uses the project’s verifier as submitted. Hardness uses the polynomial binary NAE-3-SAT reduction and a Cook–Levin proof from CLRS-Lean. [Registered definitions](statements/mo-267038.lean) · [Binary graph reduction](BINARY-GRAPH.md) · [Mathematical solution](SOLUTION.md)

The final term applies the registered reduction theorem to four proved obligations. The two axiom audits are for `PathExtension.project_np_complete` and `PathExtension.project_hardness`. Both report precisely Lean’s standard `propext`, `Classical.choice` and `Quot.sound`. The ordinary submission checker restricts imports to Mathlib and the registered parent. The external Cook–Levin library enters through this companion replay. [Joint theorem and staging code](prepare_joint_bridge.py) · [Project checker replay](replay.sh)

## Reproduction

Use an initialized Left to Solve checkout and a checkout of TankTechnology/CLRS-Lean at commit `9352a92ba9b1d44ad1349f9e57ac31c858ec81b8`. Run the following command from this directory. If the project stores its Mathlib checkout outside `.oma/formal-conjectures`, set `OMA_FC` to that checkout first.

```sh
bash replay_joint_project.sh /path/to/open-math-agents /path/to/CLRS-Lean
```

The replay starts with an empty temporary directory. It exports the pinned Git tree, verifies SHA-256 digests before and after applying 17 compatibility diffs, and checks the 695-module dependency closure with two parallel Lean processes. The small source module for 3-CNF hardness takes the theorem declaration and its proof verbatim from the upstream CLIQUE completeness file, together with its three relevant imports. The rest of that upstream file concerns CLIQUE. The graph stages and the two final theorems are checked against the project’s own definitions on the same toolchain. [Source export](prepare_cook_levin.py) · [Compatibility patch](cook-levin-433.patch) · [Dependency builder](port_dependencies.py) · [Replay](replay_joint_project.sh) · [Transcript on the submitted graph proof](joint-final-replay.log)

The original project source remains independently reproducible on CLRS-Lean’s pinned Lean 4.32.0-rc1. [Pinned upstream source](https://github.com/TankTechnology/CLRS-Lean/tree/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8) · [Original-toolchain replay](replay_native_graph.sh)

