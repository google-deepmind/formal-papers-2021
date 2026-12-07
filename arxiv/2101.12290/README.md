# Independent Hyperplanes in Oriented Paving Matroids (`arXiv:2101.12290v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lamar Chidiac and Winfried Hochstättler, *"Independent Hyperplanes in
Oriented Paving Matroids"*, `arXiv:2101.12290v1` (`math.CO`, 2021).

## Formalization Notes

The notes below record statement and proof discrepancies identified during the Lean 4 formalization of
Lamar Chidiac and Winfried Hochstättler, *"Independent Hyperplanes in Oriented Paving Matroids"*,
`arXiv:2101.12290v1` (`Independent_hyperplanes_in_oriented_paving_matroids.tex`),
together with their machine-checked counterexamples and repairs under standard Lean axioms.

### 1. Simplicity Hypothesis and Scope of the Rank-3 Topological Representation Correspondence (Section 1, Theorem 1)

- **Compiled location**: `Independent_hyperplanes_in_oriented_paving_matroids.tex`, lines 170–175
  (Theorem 1 and the immediately following paragraph).
- **Source statement**: Theorem 1 states *"Any reorientation class of a rank-3
  oriented matroid has a representation as a pseudoline arrangement"*, and the immediately following
  paragraph asserts *"In this representation, the pseudolines in the pseudoline arrangement are the
  elements of the oriented matroid. Their intersection points are the hyperplanes of the matroids
  and their simple points of intersection are exactly the independent hyperplanes in the oriented
  matroid."*
- **Note**:
  1. In a pseudoline arrangement in the sense of Definition 1 (lines 122–128), any
     two distinct curves intersect in a unique point. In the classical Folkman–Lawrence
     representation of a general rank-$3$ oriented matroid (Folkman and Lawrence 1978;
     Björner et al. 1999, §6.2; Hochstättler 2002, Theorem 1), loops are omitted and parallel
     elements map to the *same* pseudoline, so the arrangement represents the *simplification* of
     the oriented matroid; a one-to-one correspondence between matroid elements and distinct
     pseudolines (and between independent hyperplanes and simple intersection points) requires the
     rank-$3$ oriented matroid to be **simple** (loopless and free of parallel elements).
  2. Our formalization via `PaperLib`'s proved `LineArrangement.folkman_lawrence_rank_three_representation`
     establishes the exact incidence-preserving element-to-pseudoline / hyperplane-to-vertex
     bijection and independent-hyperplane-to-simple-point cardinality correspondence stated in
     lines 170–175 and used in the Section 3 induction (lines 245–247), simultaneously valid for
     every chirotope in the reorientation class, rather than a full oriented covector-lattice /
     cell-complex equivalence.
- **Counterexample**:
  `Papers.arxiv_2101_12290.not_exists_pseudolineArrangement_rep_parallelPair`
  (`Papers/arxiv_2101_12290/MainTheorem.lean`, proved under standard Lean axioms) exhibits the
  real-realizable rank-$3$ chirotope `LineArrangement.parallelPairRankThreeChirotope` on `Fin 4`
  induced by the $3 \times 4$ real matrix $[e_0 \mid e_1 \mid e_2 \mid e_0]$ with parallel columns
  $0$ and $3$. Its underlying matroid has rank $3$, $4$ elements, and only $1$ independent
  hyperplane ($\{1, 2\}$), whereas every non-pencil arrangement of $4$ pseudolines has at least $3$
  simple points of intersection, ruling out any incidence-preserving bijection between elements and
  pseudolines and between hyperplanes and intersection vertices.
- **Formalization**:
  - `Papers.arxiv_2101_12290.topological_representation_chirotope_rank_three`,
    `Papers.arxiv_2101_12290.topological_representation_reorientationClass_rank_three`, and
    `Papers.arxiv_2101_12290.topological_representation_rank_three`
    (`Papers/arxiv_2101_12290/MainTheorem.lean`) state the one-to-one element-to-pseudoline and
    independent-hyperplane-to-simple-point correspondence under `Simple`.
  - `Papers.arxiv_2101_12290.topological_representation_simplification_rank_three`
    (`Papers/arxiv_2101_12290/MainTheorem.lean`) establishes the unconditional representation of
    `M.simplification` for every rank-$3$ orientable matroid `M`.
  - Note that Theorem 2 requires no added `Simple` hypothesis because every paving
    matroid of rank $r \ge 3$ is automatically simple (`Matroid.IsPaving.simple_of_three_le_rank`).

### 2. Specialization of Theorem 2 at $(n, r) = (8, 4)$ Below the $n \ge 5 + r$ Threshold (Section 2)

- **Compiled location**: `Independent_hyperplanes_in_oriented_paving_matroids.tex`, lines 230–235
  (Section 2, *"Application of Theorem 2"*).
- **Source statement**: Applying Theorem 2 to the $8$-element rank-$4$ simple
  paving matroid $AG(3, 2)'$, Section 2 writes: *"By our theorem, in order for $AG(3, 2)'$ to be
  orientable, it should have at least $f(8, 4) = \frac{12}{13 \cdot 3} \binom{8}{2} =
  \frac{336}{39} \cong 8.6$ independent hyperplanes."*
- **Note**: Theorem 2 explicitly assumes $n \ge 5 + r$ so that every single-element
  contraction down to rank $3$ has at least $8$ elements and avoids the $7$-line Kelly–Moser
  configuration. For rank $r = 4$, Theorem 2 requires $n \ge 9$, so $(n, r) = (8, 4)$ lies outside
  its domain, and the quantitative threshold $\ge \frac{336}{39} > 8$ does not hold for orientable
  simple paving matroids of rank $4$ on $8$ elements.
- **Counterexample**: `Papers.arxiv_2101_12290.unitCubeMatroid`
  (`Papers/arxiv_2101_12290/UnitCube.lean`, proved under standard Lean axioms) is the
  real-representable matroid of the $8$ vertices $\{0, 1\}^3 \subset \mathbb{R}^3$
  of the Euclidean unit cube. It is orientable (`unitCubeMatroid_isOrientable`), simple
  (`unitCubeMatroid_simple`), and paving (`unitCubeMatroid_isPaving`) of rank $4$ on $8$ elements,
  yet has $12$ four-point planes ($6$ cube faces and $6$ diagonal planes) and only $8$ independent
  hyperplanes (`unitCubeMatroid_ncard_indepHyperplane`, namely the $8$ triangular faces of the two
  inscribed regular tetrahedra), violating $8 \ge f(8, 4) = \frac{336}{39}$
  (`unitCubeMatroid_violates_f84`). Each single-element contraction of `unitCubeMatroid` is a
  $7$-element rank-$3$ Kelly–Moser configuration with $3$ independent hyperplanes.
- **Formalization**: Replacing the $n \ge 8$ Csima–Sawyer base step by Kelly and Moser's
  unconditional $n \ge 7$ bound $t_2 \ge \frac{3}{7} n$ (cited on line 183 of the paper) yields the
  sharp $n \ge 4 + r$ bound
  \[
    7 (r - 1) \, \lvert\mathcal{H}_{\mathrm{ind}}(M)\rvert \ge 6 \binom{n}{r - 2}
  \]
  (`Papers.arxiv_2101_12290.oriented_paving_kelly_moser_nat_bound` in
  `Papers/arxiv_2101_12290/MainTheorem.lean`), which at $(n, r) = (8, 4)$ requires at least
  $\frac{6}{21} \binom{8}{2} = 8$ independent hyperplanes (attained with equality by
  `unitCubeMatroid`). Because $AG(3, 2)'$ has only $4 < 8$ independent hyperplanes, its
  non-orientability follows rigorously (`not_isOrientable_ag32CubePrimeMatroid` and
  `not_isOrientable_ag32PrimeMatroid` in `Papers/arxiv_2101_12290/Application.lean`).

## Source & Attribution

- **Title**: *Independent Hyperplanes in Oriented Paving Matroids*
- **Author(s)**: Lamar Chidiac, Winfried Hochstättler
- **Copyright**: Copyright © 2021 Lamar Chidiac, Winfried Hochstättler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.12290 (`arXiv:2101.12290v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

Every definition, proposition, theorem, application, and discussion construction in
`arXiv:2101.12290v1` is formalized inside `namespace Papers.arxiv_2101_12290` on shared matroid,
Grassmann–Plücker chirotope, and projective pseudoline-arrangement carriers — covering Section 1
definitions and Hansen's rank-$4$ configuration (`Defs.lean`), the Section 3 contraction-extension
bijection, double-counting identity, and Csima–Sawyer / Kelly–Moser independent-hyperplane lower
bounds (`MainTheorem.lean`), the Section 2 binary affine cube $AG(3, 2)$ and relaxation $AG(3, 2)'$
construction (`Ag32Cube.lean`), hyperplane enumeration and non-orientability of $AG(3, 2)'$
(`Application.lean`), the Euclidean unit-cube counterexample (`UnitCube.lean`), and the Section 4
near-general-position family (`NearGeneralPosition.lean`), $M(K_4)$ hyperplane spectrum
(`K4Matroid.lean`), sparse paving results, open Problems 1–2 (`Prop` definitions), and
universe-polymorphic rank-$3$ $M(K_4)$ counterexample (`Discussion.lean`).

All results in this formalization — including Theorem 1, Theorem 2, and the Section 2
non-orientability of $AG(3, 2)'$ — are proved purely under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s. Both the rank-$3$
Folkman–Lawrence topological representation theorem
(`LineArrangement.folkman_lawrence_rank_three_representation`) and the Csima–Sawyer
crossing-pseudoline lower bound (`PaperLib.LineArrangement.csima_sawyer_crossing_pseudoline_bound`)
are proved in `PaperLib` under standard Lean axioms.

See `## Formalization Notes` for two statement/specialization notes (simplicity and scope in
Theorem 1's element-to-pseudoline bijection and the $(n, r) = (8, 4)$ threshold in Section 2,
repaired via the Kelly–Moser bound).

## Correspondence Table

| Paper item (`Independent_hyperplanes_in_oriented_paving_matroids.tex`) | Compiled reference | Lean declaration(s) (`Papers.arxiv_2101_12290.*`) | Module |
| --- | --- | --- | --- |
| Pseudoline arrangement & simple points (lines 122–129) | Section 1, Definition 1 | `IsPseudolineArrangement`, `IsSimplePoint`, `isPseudolineArrangement_iff_not_isPencil`, `ncard_isSimplePoint_eq_pointCountOfMultiplicity` | `Papers/arxiv_2101_12290/Defs.lean` |
| Simple, independent, and multiple hyperplanes (lines 142–150) | Section 1, Definition 2 | `IsSimpleHyperplane`, `IsIndepHyperplane`, `IsMultipleHyperplane`, `isIndepHyperplane_iff_forall_isFlat_sdiff`, `isIndepHyperplane_iff_ncard_eq_rank_sub_one` | `Papers/arxiv_2101_12290/Defs.lean` |
| Uniform and paving matroids (lines 156–158) | Section 1, Definition 3 | `unifOn_isBase_iff_ncard`, `isPaving_iff_circuit_ncard_eq_rank_or_add_one`, `isPaving_iff_forall_isFlat_codim_two` | `Papers/arxiv_2101_12290/Defs.lean` |
| Paving matroids closed under minors (lines 160–163) | Section 1, Proposition 1 | `isPaving_minor` | `Papers/arxiv_2101_12290/Defs.lean` |
| Hansen's $6$-point configuration (lines 90–110) | Section 1, Figure 1 | `hansenPoints`, `hansenMatroid`, `hansenMatroid_no_indepHyperplane`, `hansenMatroid_exists_simpleHyperplane` | `Papers/arxiv_2101_12290/Defs.lean` |
| Topological Representation Theorem in rank $3$ (lines 170–175) | Section 1, Theorem 1 | `ReorientationEquivalent`, `topological_representation_chirotope_rank_three`, `topological_representation_reorientationClass_rank_three`, `topological_representation_rank_three`, `topological_representation_simplification_rank_three`, `not_exists_pseudolineArrangement_rep_parallelPair` | `Papers/arxiv_2101_12290/MainTheorem.lean` |
| Independent-hyperplane lower bound for $r \ge 3$, $n \ge 5 + r$ (lines 192–196) | Section 1, Theorem 2 | `indepHyperplaneBound`, `oriented_paving_indep_hyperplane_nat_bound`, `oriented_paving_indep_hyperplane_bound` | `Papers/arxiv_2101_12290/MainTheorem.lean` |
| Construction & non-orientability of $AG(3, 2)'$ (lines 201–236) | Section 2, Figure 3 | `ag32CubeMatroid`, `ag32CubePrimeMatroid`, `ag32CubePrimeMatroid_ncard_indepHyperplane`, `not_isOrientable_ag32CubePrimeMatroid`, `not_isOrientable_ag32PrimeMatroid`, `unitCubeMatroid_violates_f84` | `Papers/arxiv_2101_12290/Ag32Cube.lean`, `Application.lean`, `UnitCube.lean` |
| Inductive proof, contraction-extension bijection & Kelly–Moser repair (lines 239–269) | Section 3 | `isIndepHyperplane_insert_of_contractElem`, `indepHyperplaneContractEquiv`, `mul_ncard_indepHyperplane_eq_sum_contract`, `oriented_paving_kelly_moser_nat_bound`, `exists_indepHyperplane_of_oriented_paving` | `Papers/arxiv_2101_12290/MainTheorem.lean` |
| Near-general-position family, sparse paving, Problems 1–2, $M(K_4)$ counterexample (lines 272–311) | Section 4, Problems 1–2 | `nearGeneralMatroid_summary_dim`, `rank_three_simple_iff_isPaving`, `exists_isPaving_not_dual_isPaving`, `isSparsePaving_iff_circuit_inter`, `ProblemOneSubcubicRankFourSparsePaving`, `ProblemTwoSimpleVsMultiplePoints`, `not_forall_rank_three_simple_vs_multiple_points` | `Papers/arxiv_2101_12290/NearGeneralPosition.lean`, `K4Matroid.lean`, `Discussion.lean` |

## Module Map

- `Papers/arxiv_2101_12290/Defs.lean`: Section 1 definitions and preliminaries:
  - Definition 1 (`IsPseudolineArrangement`, `IsSimplePoint`) and equivalence with non-pencil
    crossing pseudoline arrangements and ordinary vertices.
  - Definition 2 (`IsSimpleHyperplane`, `IsIndepHyperplane`, `IsMultipleHyperplane`), flat-removal
    and cardinality characterizations (`isIndepHyperplane_iff_forall_isFlat_sdiff`,
    `isIndepHyperplane_iff_ncard_eq_rank_sub_one`), and `IsIndepHyperplane.isSimpleHyperplane`.
  - Definition 3 (`unifOn_isBase_iff_ncard`, `isPaving_iff_circuit_ncard_eq_rank_or_add_one`,
    `isPaving_iff_forall_isFlat_codim_two`) and Proposition 1 (`isPaving_minor`).
  - Figure 1: Hansen's $6$-point configuration (`hansenPoints`,
    `hansenMatroid`) as a rank-$4$ real-representable (hence orientable), simple, non-paving matroid
    with zero independent hyperplanes (`hansenMatroid_no_indepHyperplane`) and at least one simple
    hyperplane (`hansenMatroid_exists_simpleHyperplane`).
- `Papers/arxiv_2101_12290/MainTheorem.lean`: Section 1 Theorems 1–2
  and Section 3 proof:
  - Reorientation equivalence (`ReorientationEquivalent`) and Theorem 1:
    `topological_representation_chirotope_rank_three`,
    `topological_representation_reorientationClass_rank_three`,
    `topological_representation_rank_three`, unconditional `M.simplification` representation
    (`topological_representation_simplification_rank_three`), and the parallel-pair counterexample
    when `Simple` is omitted (`not_exists_pseudolineArrangement_rep_parallelPair`).
  - Section 3 contraction-extension bijection
    (`isIndepHyperplane_insert_of_contractElem`, `indepHyperplaneContractEquiv`) and double-counting
    identity (`mul_ncard_indepHyperplane_eq_sum_contract`).
  - Theorem 2: `indepHyperplaneBound`, cleared-denominator natural-number bound
    `oriented_paving_indep_hyperplane_nat_bound`, real bound `oriented_paving_indep_hyperplane_bound`
    for $r \ge 3$ and $n \ge 5 + r$, the Kelly–Moser $n \ge 4 + r$ bound
    `oriented_paving_kelly_moser_nat_bound`, and unconditional existence
    `exists_indepHyperplane_of_oriented_paving`.
- `Papers/arxiv_2101_12290/Ag32Cube.lean`: Section 2, Figure 3
  binary affine cube `ag32CubeMatroid` and circuit-hyperplane relaxation
  `ag32CubePrimeMatroid` on `Fin 8`, explicit `Matroid.Iso` bridges to canonical
  `Matroid.ag32Matroid` and `Matroid.ag32PrimeMatroid`, and uniqueness of circuit-hyperplane
  relaxation up to isomorphism.
- `Papers/arxiv_2101_12290/Application.lean`: Section 2 hyperplane
  enumeration of $AG(3, 2)'$ ($13$ four-point dependent planes and $4$ independent hyperplanes) and
  deduced non-orientability (`not_isOrientable_ag32CubePrimeMatroid`,
  `not_isOrientable_ag32PrimeMatroid`).
- `Papers/arxiv_2101_12290/UnitCube.lean`: Section 2 Euclidean
  unit-cube counterexample (`unitCubeMatroid`) to $f(8, 4) = 336/39$ at $(n, r) = (8, 4)$ having $8$
  independent hyperplanes and attaining equality (`168 = 168`) in
  `oriented_paving_kelly_moser_nat_bound`.
- `Papers/arxiv_2101_12290/NearGeneralPosition.lean`: Section 4 real
  near-general-position point configuration (`nearGeneralPoints`, `nearGeneralMatroid`) of rank $r$
  on $n$ elements ($r \ge 3$, $n \ge r + 1$) with $1$ multiple hyperplane and
  $\binom{n - 1}{r - 2}$ independent hyperplanes.
- `Papers/arxiv_2101_12290/K4Matroid.lean`: Section 4 canonical cycle
  matroid `k4Matroid` of $K_4$ with $4$ triangle multiple hyperplanes and $3$ matching independent
  hyperplanes ($2$ multiple and $1$ simple hyperplane through each edge).
- `Papers/arxiv_2101_12290/Discussion.lean`: Section 4 rank-`3`
  equivalence `Simple ↔ IsPaving`, rank-`4` separation (`hansenMatroid`), non-closure of paving
  matroids under duality, sparse paving circuit-intersection characterization, open Problems 1–2
  (`Prop` definitions), and the universe-polymorphic $M(K_4)$ rank-`3` counterexample to Problem 2.
