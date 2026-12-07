# Fragments in Symmetric Configurations with Block Size 3

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Grahame Erskine, Terry Griggs, and Jozef Širáň, *"Fragments in symmetric configurations with block size 3"* (`arXiv:2108.06795`, `arXiv:2108.06795v1`), from `Fragments.tex` and its companion TikZ figure fragments (`FragB1.tex`–`FragB5.tex`, `GraphG.tex`, `GraphGp.tex`, `GraphH.tex`, `EDH.tex`, `Heawood3.tex`).

## Source & Attribution

- **Title**: *Fragments in symmetric configurations with block size 3*
- **Author(s)**: Grahame Erskine, Terry Griggs, Jozef Širáň
- **Copyright**: Copyright © 2021 Grahame Erskine, Terry Griggs, Jozef Širáň (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06795 (`arXiv:2108.06795`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Section 5 formula discrepancy (`Fragments.tex`, line 220, `arXiv:2108.06795v1`)**: The unscaled disjoint-pair formula $a_1 = rv(rv - 9r + 6)$ printed in `Fragments.tex:220` (`arXiv:2108.06795v1`) omits the denominator $18$: in any partial linear tactical configuration $(v_r, b_3)$, double counting gives $b = rv/3$ blocks and $a_2 = r(r - 1)v/2$ intersecting block pairs, whence $a_1 = \binom{b}{2} - a_2 = rv(rv - 9r + 6)/18$. In [`GeneralExtensions.lean`](Papers/arxiv_2108_06795/GeneralExtensions.lean), `Papers.arxiv_2108_06795.disjointPairFinset_counterexample_unscaled` establishes an explicit counterexample to the unscaled formula on the connected symmetric Möbius–Kantor configuration $8_3$ (`(ZMod 8, Configuration.CyclicLine 8 {0, 1, 3})`, where $a_1 = 4 \ne 72 = rv(rv - 9r + 6)$), and `eighteen_mul_card_disjointPairFinset_eq_int`, `eighteen_mul_card_disjointPairFinset_add`, `card_disjointPairFinset_general_rat`, and `two_mul_card_disjointPairFinset_of_general` prove the repaired identity $18a_1 = rv(rv - 9r + 6)$ and its $r = 3$ specialization $2a_1 = v(v - 7)$.
- **Constructive small-order impossibility (`v = 16`)**: In Section 2, the paper cites Royle (`[R]`) for an exhaustive computer search showing that no cubic bipartite graph of order $32$ and girth $8$ exists. This formalization proves that impossibility directly from first principles under standard Lean axioms (`not_exists_cubic_bipartite_eight_le_egirth_card_32` and `card_points_ne_sixteen_of_hasNoTriangles` in [`SmallGirthEight.lean`](Papers/arxiv_2108_06795/SmallGirthEight.lean)), without axiomatizing external computational results.
- **Informal items outside formal theorem scope**:
  - **Appendix Table 1** (`tab:triangles`, enumerating isomorphism-class counts of $t$ for $7 \le v \le 16$) is a computer-generated tabular census not enumerated in Lean; the extremal and isolated entries referenced in the main text ($7_3$ with $t = 28$, $8_3$ with $t = 24$, cyclic $9_3$ with $t = 21$, Cremona–Richmond $15_3$ with $t = 0$, and non-existence of $t = 0$ for $7 \le v \le 14$ and $v = 16$) are all proved.
  - **Open research problems and discussion remarks**: existence of further edge-girth-regular configurations attaining $T(v) = 3v$ for $v > 8$ (Section 3), general fragment decompositions, counting the remaining four-block fragments beyond $C_7$ and $C_{10}$ or recursively constructing girth-$\ge 10$ configurations, and spatial $(v_r, b_3)_\lambda$ configurations with $\lambda = 2$ (Section 5) are posed in the paper as future research directions rather than proved theorems.

## Canonical Upstream Carriers

The formalization states its definitions and theorems directly on canonical incidence-geometry, Levi-graph, generalized-quadrangle, and filter-limit infrastructure:

- `PaperLib.Combinatorics.Configuration.LeviGraph`: `Configuration.PartialLinear`, `Configuration.IsPointRegular`, `Configuration.IsLineRegular`, `Configuration.IsSymmetricConfig`, `Configuration.IsTactical`, `Configuration.HasNoTriangles`, `Configuration.leviGraph`, `Configuration.leviGraphColoring`, `Configuration.Iso`, `Configuration.Collineation`, `Configuration.CyclicLine`, and `Configuration.FanoCyclicLine`.
- `PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic`: `Configuration.IsGeneralizedQuadrangle`, `Configuration.SymplecticTwoPoint`, and `Configuration.SymplecticTwoLine`.
- `PaperLib.Order.Filter.LiminfLimsup`: `Filter.le_liminf_of_eventually_mem_Icc`, `Filter.liminf_le_limsup_of_eventually_mem_Icc`, and `Filter.limsup_le_of_eventually_mem_Icc`.

## Module Map

Root import module: [`Papers/arxiv_2108_06795.lean`](Papers/arxiv_2108_06795/).

### Section 1: Introduction & Fragment Counting (``)

- [`Fragments.lean`](Papers/arxiv_2108_06795/Fragments.lean): `IsConnectedSymmetricConfig`, `Decomposable`, `indecomposable_iff_connected_leviGraph`, `pointIncidenceGraph` (`6`-regularity and connectivity equivalence with the Levi graph), `seven_le_card_points` ($v = b \ge 7$), two-block fragment counts (`card_intersectingPairFinset` giving $a_2 = 3v$, `two_mul_card_disjointPairFinset` giving $2a_1 = v(v - 7)$), classification and partition of the five three-block fragments `IsFragB1`–`IsFragB5` (Figure 1), covered-point cardinalities, and isomorphism invariance of fragment counts.
- [`Counting.lean`](Papers/arxiv_2108_06795/Counting.lean): bijection `triangleEquivLeviSixCycle` between triangles (`IsFragB5`) and unordered `6`-cycles in the Levi graph, edge-cycle double counting (`sum_edgeSixCycleCount_eq`), all five three-block fragment formulae (`fragCountB1_eq_int`–`fragCountB4_eq`, `triangleCount`), the global bound $T(v) \le 4v$ (`triangleCount_le_four_mul`, `maxTriangleCount_le_four_mul`), attainment `maxTriangleCount_attained` ($v \ge 7$), and exact counts `fanoCyclic_counts` for the Fano plane $7_3$ ($t = 28$).

### Section 2: Configurations with No Triangles (``)

- [`BipartiteGirthEight.lean`](Papers/arxiv_2108_06795/BipartiteGirthEight.lean): embedded `10`-cycles (`TenCycle`, `HasTenCycle`), incidence configurations `(BipPoint, BipLine)` from `Bool`-colored bipartite graphs, the equivalence `hasNoTriangles_iff_eight_le_egirth_leviGraph` between triangle-free configurations $v_3$ and cubic bipartite graphs of girth $\ge 8$, and the `6`-element subset/partition model `(CremonaRichmondPoint, CremonaRichmondLine)` of $15_3$ (`egirth = 8`, `HasTenCycle`).
- [`VPlus10Gadget.lean`](Papers/arxiv_2108_06795/VPlus10Gadget.lean): the `20`-vertex gadget attachment `vplus10Graph` (`G ↦ G^*` from Proposition `` and Figure 2), preserving `3`-regularity, bipartiteness, order $2v + 10$, connectivity, and `10`-cycle containment, together with internal walk-length lower bounds.
- [`VPlus10.lean`](Papers/arxiv_2108_06795/VPlus10.lean): girth-`8` preservation (`egirth_vplus10Graph_eq_eight`), Proposition `` (`proposition_vplus10`, `proposition_vplus10_connected`), the configuration-level `v ↦ v + 5` step `exists_connected_triangleFree_add_five`, and the $v = 15 \mapsto 20$ witness `exists_connected_triangleFree_twenty`.
- [`SmallGirthEight.lean`](Papers/arxiv_2108_06795/SmallGirthEight.lean): cubic Moore bounds (`twentyTwo_le_card_of_isRegularOfDegree_three_seven_le_egirth`, `thirty_le_card_of_isRegularOfDegree_three_eight_le_egirth`, `fifteen_le_card_points_of_hasNoTriangles` for $v \ge 15$) and first-principles proof of $v \ne 16$ (`card_points_ne_sixteen_of_hasNoTriangles`, `not_exists_cubic_bipartite_eight_le_egirth_card_32`) via the `Far` polarity graph and `5`-cycle double counting.
- [`AvoidTriangles.lean`](Papers/arxiv_2108_06795/AvoidTriangles.lean): verified constructions of all six explicit base configurations in `Fragments.tex` lines 133–150 (`v = 17`, all three for `v = 18`, `v = 19`, and `v = 21`) with embedded `10`-cycles, modulo-`5` induction, and Theorem `` (`avoidtri`, `avoidtri_triangleCount`, `avoidtri_any`: $v = 15$ or $v \ge 17$).

### Section 3: Configurations with Many Triangles (``)

- [`SimpleSixCycle.lean`](Papers/arxiv_2108_06795/SimpleSixCycle.lean): walk lifting, two-port boundary cycle lower bounds, generic per-edge `6`-cycle counts (`simpleEdgeSixCycleCount`), and the `14`-vertex, `20`-edge, `20`-six-cycle edge-deleted Heawood graph `edhGraph` (Figure 3) with port distance $\ge 5$.
- [`EdgeNeighborhood.lean`](Papers/arxiv_2108_06795/EdgeNeighborhood.lean): distance-`2` neighborhood decomposition `EdgeNbhd` around an edge $ab$ of the Levi graph, proving `edgeSixCycleCount_le_eight`, `card_points_eq_seven_of_edgeSixCycleCount_eq_eight` ($v = 7$ at $8$ six-cycles), and `edgeSixCycleCount_le_seven` for $v \ge 8$.
- [`ExtremalUpper.lean`](Papers/arxiv_2108_06795/ExtremalUpper.lean): induced `edhGraph` decomposition `IsEdhSubgraph`, vertex disjointness, boundary edges lying in zero `6`-cycles, strict inequality `triangleCount_lt_of_exists_seven`, Theorem `` (`triangleCount_le_three_mul`, `maxTriangleCount_le_three_mul`), edge-girth-regularity equality condition `triangleCount_eq_three_mul_iff`, uniqueness of $v = 7$ at $4v$ (`triangleCount_eq_four_mul_iff`), and the Möbius–Kantor configuration $8_3$ attaining $T(8) = 24$ (`maxTriangleCount_eight_eq`, `mobiusKantor_edgeSixCycleCount_eq_six`).
- [`ExtremalAsymptotic.lean`](Papers/arxiv_2108_06795/ExtremalAsymptotic.lean): cyclic chains `(EdhChainPoint, EdhChainLine)` on $7n$ points with $20n$ triangles (including $21_3$ with $60$ triangles in Figure 4), mixed cyclic chains on $7n + r$ points ($r \in \{7, \dots, 13\}$) for all $v \ge 14$, and the asymptotic sandwich theorem `asymptotic_maxTriangleCount_div_bounds`:
  $$\frac{20}{7} \le \liminf_{v \to \infty} \frac{T(v)}{v} \le \limsup_{v \to \infty} \frac{T(v)}{v} \le 3.$$

### Section 4: Cyclic Configurations (``)

- [`CyclicOrbit.lean`](Papers/arxiv_2108_06795/CyclicOrbit.lean): `IsCyclicConfig`, point/line single-orbit transitivity, difference-triple representation `exists_iso_cyclicLine`, and exact validity and connectivity criteria `cyclicDiffConfig_valid` ($\langle a, b, c \rangle$, $\gcd(a, b, c) = 1$).
- [`CyclicCounting.lean`](Papers/arxiv_2108_06795/CyclicCounting.lean): Cayley connection set `S = {±a, ±b, ±(a + b)}`, identity `cyclicLine_six_mul_triangleCount_eq` ($6v + 6t = v \cdot |\mathrm{Sol}|$), and separation of the `12` generic permutation triples `cyclicBaseTriples` from repeated-entry zero-sum triples.
- [`Cyclic.lean`](Papers/arxiv_2108_06795/Cyclic.lean): complete case analysis (`cyctri`, `cyctri_of_collineation`, `cyctri_rat`, `cyctri_real`) for $v = 7, 8, 9$ and $v \ge 10$, plus explicit witnesses for every branch (`cyclic_witness_v7`, `cyclic_witness_v8`, `cyclic_witness_v9`, `cyclic_witness_two_mul` for $v \ge 10$, `cyclic_witness_one_mul` for $v \ge 13$, and `cyclic_witness_four_thirds` for $v = 3k, k \ge 4$).

### Section 5: Extensions & Small-Order Uniqueness (``)

- [`GeneralExtensions.lean`](Papers/arxiv_2108_06795/GeneralExtensions.lean): non-symmetric $(v_r, b_3)$ counting identities ($3b = rv$, $2a_2 = r(r - 1)v$, repaired $18a_1 = rv(rv - 9r + 6)$ with $8_3$ counterexample `disjointPairFinset_counterexample_unscaled`), non-existence of the `4`-star $C_7$ (`not_isFragC7`), Levi girth $\ge 8$ equivalence, bijection `fragC10EquivLeviEightCycle` between squares $C_{10}$ and Levi `8`-cycles when triangle-free, girth $\ge 10$ avoidance (`ten_le_egirth_leviGraph_iff`), and attainment on $15_3$.
- [`Uniqueness.lean`](Papers/arxiv_2108_06795/Uniqueness.lean): configuration-isomorphism uniqueness theorems `iso_fanoCyclic_of_card_seven` ($7_3$), `iso_mobiusKantor_of_card_eight` ($8_3$), `iso_cyclicNine_of_isCyclicConfig` (cyclic $9_3$), and the explicit isomorphism `cremonaRichmondIsoSymplecticTwo` between the `6`-set Cremona–Richmond model $15_3$ and the symplectic generalized quadrangle `GQ(2, 2)`.
