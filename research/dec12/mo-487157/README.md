# Two direct consequences for the prime-square problem

[SquareCorollaries.lean](SquareCorollaries.lean) reuses the core of the accepted local check for MO 487157, including all credit lines. The file is a standalone supplement. Compile it with the same Lean project and its staged statement `OMAStatements.S_mo_487157`, then compile `Audit.lean`. The checked SHA256 and both axiom reports appear in [audit.log](audit.log).

* `symmetric_square` proves that any nonidentity linear symmetry of the southwest tile, up to translation, forces bars. A symmetry would identify two directed profiles up to monomials, whose values at one are units.
* `orientation_barrier` proves that any nonbar tiling requires at least three distinct linear orientations. In the three-orientation case all placements are rotations and the side prime is one modulo four. In particular a nonbar tiling that uses reflections needs at least four orientations.

The number of orientations counts distinct signed permutation matrices after assigning the southwest tile the identity. All translations with the same linear part count once.
