# Extending a partial P₄ edge partition is NP-complete on planar cubic bipartite graphs

The extension problem from MathOverflow is NP-complete when the input graph is planar and bipartite and the prescribed paths are pairwise vertex-disjoint. Here a partition covers **edges**, and P₄ denotes a path with three edges. The proof starts from Dániel Marx’s NP-completeness theorem for extending a prescribed 3-edge-coloring of a planar cubic bipartite graph. The reduction below replaces each prescribed edge by a cube with one edge removed. [Original question](https://mathoverflow.net/questions/267038) · [Marx, *Journal of Graph Theory* 49 (2005), 313–324](https://doi.org/10.1002/jgt.20085)

### From colors to paths

Fix the bipartition (L, R). In any partition into three-edge paths, each vertex is internal to at most one path because its degree is three. A graph on v vertices has v/2 such paths, hence v internal positions. Every vertex is internal exactly once. Give a middle edge color 0, the leg at its internal left vertex color 1 and the leg at its internal right vertex color 2. This is a proper 3-edge-coloring. Conversely, each color-0 edge and the color-1 and color-2 legs at its left and right ends make a unique simple P₄. These operations are inverse on edge partitions. A prescribed path therefore fixes three edge colors. [Formal equivalence](proofs/mo-267038.R2.H3.lean)

### A planar replacement for one precolor

Label the two sides of the cube L₀ through L₃ and R₀ through R₃. Join Lᵢ to Rⱼ exactly when i ≠ j, then delete L₀R₁. For an original prescribed edge uv, with u on the left, delete uv, insert a fresh copy of the open cube and add uR₁ and L₀v. In that copy prescribe the path corresponding to the required color.

| Required color of uv | Prescribed path |
|---|---|
| 0 | R₃ – L₁ – R₀ – L₂ |
| 1 | R₃ – L₁ – R₂ – L₀ |
| 2 | R₃ – L₀ – R₂ – L₁ |

![The three prescribed paths on the open cube. Each panel shows both exterior attachment sites.](planar-cube.png)

In a proper coloring the two exterior edges have the same color. For any color, count its incidences at the four left and the four right vertices inside the cube. The internal edges contribute equally on both sides, leaving identical contributions from the two exterior edges. Restoring the deleted edge in their common color gives a proper coloring of the cube.

At each Lᵢ, list the colors in order of increasing neighboring right index. Each row is one of the six permutations of 012. Number these permutations from 0 in lexicographic order. Keeping the rows whose columns also have distinct colors and whose three specified edges have their prescribed roles leaves exactly one row code per case.

| Case | Row codes at L₀, L₁, L₂, L₃ | Color of L₀R₁ |
|---|---|---|
| 0 | 0, 1, 5, 3 | 0 |
| 1 | 3, 4, 2, 1 | 1 |
| 2 | 4, 3, 0, 4 | 2 |

Thus any source coloring extends through the copy, and any resulting partition recovers the required source color. Each prescribed path lies entirely inside its own copy. With n vertices per side and m precolored edges, each new side has exactly n + 4m vertices. The correspondence even preserves exact counts. With the bipartition and the three color names fixed, the proper source extensions are in bijection with the target edge partitions containing the prescribed paths. The resulting simple cubic bipartite graph is bridgeless. Indeed any bridge would separate a component in which 3(|L| − |R|) = ±1, which is impossible. [Local certificate](PlanarCube.lean) · [Simultaneous substitution](CubeGraft.lean) · [Registered graph language](CubeOutput.lean) · [Bijection and equality of counts](CubeBijection.lean)

### Why the replacement preserves planarity

Draw the cube as two nested squares using the positions in the figure. The two outside attachment sites have coordinates (−5, 0) and (5, 0). All eight cube vertices lie in the interior of [−5, 5] × [−7, 1]. In a polygonal drawing of the source choose a short straight subsegment in the interior of each prescribed edge. Each subsegment can be enclosed in a small rectangle meeting only that edge, with the two cut points on opposite sides. There are finitely many edges, so these rectangles may be chosen pairwise disjoint. Insert an affine copy of the drawn cube inside each rectangle, matching the cut points. The two stubs become parts of the two exterior edges. The drawing has no crossings, even when several original precolors share a vertex.

Lean verifies the simultaneous insertion in the complex plane. Start with a straight-line drawing of the source, which exists for every finite simple planar graph by Fáry’s theorem. For each marked edge the proof selects a positive radius at its midpoint and shrinks the cube into that neighborhood. Only the two exterior connectors extend outside it, where they follow the original edge. The images of all target vertices and all open edge interiors are jointly injective. The last theorem identifies this drawing with the undirected adjacency matrix in the actual serialized output, also on no instances. [Simultaneous insertion](PlaneSubstitution.lean) · [Graph and serialized-word theorems](PlaneWord.lean) · [Fáry, 1948](https://acta.bibl.u-szeged.hu/13574/1/math_011_fasc_004_229-233.pdf)

The construction takes polynomial time. A partition supplies the NP witness, and planarity of a supplied graph can be checked in polynomial time. [Integer coordinates and Lean segment-separation proof](CubeDrawing.lean) · [Polynomial graph writer](CubeWriter.lean) · [Hopcroft–Tarjan planarity testing](https://doi.org/10.1145/321850.321852)

### Counting partitions without prescriptions

Counting the partitions is #P-complete even for a simple planar cubic bipartite graph with **no prescribed paths**. Boehmer, Cai, Faliszewski, Fan, Janeczko, Kaczmarczyk and Wąs prove hardness of counting proper named 3-edge-colorings of cubic bipartite graphs, and establish the planar restriction immediately after Theorem 2. Given such a graph, give its vertices a bipartition and leave the graph itself unchanged. The color/path correspondence above is a bijection, so the identity transformation preserves the count exactly, with no factor of six or path-orientation factor. Independent choices of which side to call left in different components can change the bijection but preserve its cardinality. Lean proves the count equality for Mathlib’s line-graph colorings and the original definition’s unordered sets of unordered graph edges. [Boehmer et al., AAAI 2023, p. 5510](https://ojs.aaai.org/index.php/AAAI/article/download/25684/25456#page=4) · [Registered count equivalence](RegisteredCounting.lean)

For membership in #P, list all simple three-edge paths in lexicographic order, retaining just one orientation of each. There are at most the fourth power of the vertex count. Guess one bit for each path. Check that the selected paths include the prescriptions and that each graph edge occurs in exactly one selected path. Each partition has exactly one accepting bit vector. Thus the counting upper bound also applies with prescribed paths.

### Verification

Run `bash replay_planar_cube.sh /path/to/open-math-agents` with the project’s initialized Lean checkout. Lean checks the finite color table, both directions of the reduction for every cubic input table, the polynomial-time writer, the vertex-disjoint-path promise, equality of solution counts, and planarity of the actual output for every straight-line input drawing. The planar NP-completeness conclusion also uses the published theorems of Marx, Fáry and Hopcroft–Tarjan. Independent exact covers agreed with the source coloring counts on 545 instances, including 163 no instances. The serializer matched all 826,605 output bits and 1,453 prescribed paths. [Test generator](planar_cube_cases.py) · [Replay transcript](planar-replay.log)

Fiala established the cubic bipartite precoloring source for the unrestricted argument. @grp06 supplied the earlier two-block construction, @leyanpan registered the binary path problem, and @theopavlove separated its complexity obligations. The planar restriction here uses Marx’s source and a different replacement with both terminals on one face. [Unrestricted solution and credits](SOLUTION.md)

