# Remarks on Fixed Point Assertions in Digital Topology, 5

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laurence Boxer, *Remarks on Fixed Point Assertions in Digital Topology, 5* (`arXiv:2111.07813v3`, accepted for *Applied General Topology*), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Point of Coincidence vs. Coincidence Point in Theorem 4.2 (``)

- **Source location**: `4-4-22notInAGTformat.tex` (`arXiv:2111.07813v3`), Section 4.1, Theorem 4.2 (``, lines 910–919) and proof (lines 969–973).
- **Note**: In Theorem 4.2, Boxer proves that any mappings $G, H : N \to X$ and $P, Q : N \to N$ satisfying the hypotheses of Theorem 3.1 of Barve, Kabir, and Daheriya (2019) satisfy $P(x) = Q(y)$ for all $x, y \in N$ and $G(x) = P(x) = Q(x) = H(x)$ for all $x \in N$, so all four maps coincide and take a single constant value $z_0 \in X$ across the nonempty set $N$. The theorem statement then concludes that $(P, G)$ and $(Q, H)$ have a unique common *point of coincidence* if and only if $N$ consists of a single point.
  - Under standard fixed-point terminology, $z \in X$ is a *point of coincidence* of $(P, G)$ if $z = P(x) = G(x)$ for some $x \in N$, whereas $x \in N$ is a *coincidence point* if $P(x) = G(x)$.
  - Because $P, Q, G, H$ all send every point of the nonempty set $N$ to the same element $z_0 \in X$, the pairs $(P, G)$ and $(Q, H)$ **always** have a unique common *point of coincidence* $z_0 \in X$ regardless of the cardinality of $N$. What holds if and only if $N$ is a singleton is uniqueness of the common *coincidence point* $x \in N$ (since every point of $N$ is a coincidence point).
- **Lean counterexample**: `Papers.arxiv_2111_07813.boxer_thm4_2_counterexample` (`Papers/arxiv_2111_07813/WeaklyCompatible.lean`) constructs a genuine instance on $X = \mathbb{Z}$ (`Fin 1 → ℤ`) with the Euclidean metric, $N = \{0, 1\} \subset \mathbb{Z}$, constant maps $P(x) = Q(x) = G(x) = H(x) = 0$, and $\Psi = \varphi = \mathrm{id}_{[0,\infty)}$, satisfying every hypothesis of Theorem 3.1 of Barve et al. and possessing the unique common point of coincidence $0 \in X$ while $\neg\,\mathrm{Subsingleton}\,N$.
- **Amended statements**:
  - `Papers.arxiv_2111_07813.barve_thm3_1_unique_point_of_coincidence` proves existence and uniqueness of the common point of coincidence in $X$ for any nonempty $N$.
  - `Papers.arxiv_2111_07813.barve_thm3_1_unique_coincidence_point_iff` proves that $(P, G)$ and $(Q, H)$ have a unique common coincidence point in $N$ if and only if `Subsingleton N`.
  - `Papers.arxiv_2111_07813.boxer_thm4_2_repaired` packages the full collapse together with both the point-of-coincidence and coincidence-point conclusions.

## Source & Attribution

- **Title**: *Remarks on Fixed Point Assertions in Digital Topology, 5*
- **Author(s)**: Laurence Boxer
- **Copyright**: Copyright © 2021 Laurence Boxer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.07813 (`arXiv:2111.07813v3`); arXiv math.GT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, theorems, proof analyses, and counterexamples in the compiled manuscript `4-4-22notInAGTformat.tex` (`arXiv:2111.07813v3`, excluding `\begin{comment}` blocks) together with the 15 quoted definitions, examples, and assertions embedded as figures in the paper, reusing canonical carriers and contraction theorems from `PaperLib`:

1. **Digital images and digital metric spaces** (`Preliminaries.lean`): reuses `SimpleGraph.DigitalImage`, `Combinatorics.Grid.cuAdj`, `Combinatorics.Grid.cuAdjGraph`, `Combinatorics.Grid.intInterval`, and `SimpleGraph.IsDigitalContinuous` (`PaperLib.Combinatorics.DigitalTopology.Basic`); defines `DigitalMetricSpace` and `DigitalMetricSpace.ofDigitalImage`, canonical `ℓ_p` metrics (`lpLatticeMetric`, `euclideanLatticeMetric`, `1 ≤ p ≤ ∞`) on `ℤ^n`, completeness and closedness of any subset `X ⊆ ℤ^n` (`lpLattice_completeSpace`, `lpLattice_isClosed`), and attainment of the minimum positive `ℓ_p` distance on any subset `X ⊆ ℤ^n` with at least two distinct points (`exists_min_pos_lpLattice_dist`).
2. **Contraction assertions in Jyoti and Rani (2018)** (`Contractions.lean`, Section 3, Figures 1–8):
   - Kannan digital contractions (`IsKannanDigitalContraction`, bridged to `_root_.IsKannanContraction`): equivalence analyzing the step monotonicity inequality (`kannan_proof_step_iff`), non-Cauchy behavior when consecutive step distances do not decrease (`not_cauchySeq_of_step_nondecreasing`), a 6-point counterexample on `[0, 5]_ℤ` with `d_2` and `c₁`-adjacency showing Kannan contractions need not be digitally continuous (`kannanContraction_not_digitallyContinuous`, giving a counterexample to Proposition 2.7), and complete fixed point proofs (`kannan_fixed_point`, `kannan_fixed_point_lattice`, `kannan_fixed_point_digitalImage`).
   - Counterexample to the example on pp. 10769–10770 on `[0, 2]_ℤ` (`jrExampleDist_not_metric`, `jrExampleMap_not_mem`, `jrExampleMap_two_fixed_points`).
   - Generalized Kannan contractions (`IsGenKannanContraction`): non-decreasing counterexample for Equation `(1)` (`genKannan_eq1_not_decreasing`), Boxer's corrected iterate inequality `(2)` (`genKannan_iterate_ineq`), counterexample showing `a_{n+1} ≤ Υ(a_n + a_{n+1})` does not yield `a_{n+1} ≤ Υ(a_n)` (`genKannan_eq2_not_imply_Y_single`), and complete fixed point and orbit-convergence proofs (`genKannan_fixed_point`, `genKannan_fixed_point_lattice`, `genKannan_fixed_point_digitalImage`).
   - Zamfirescu digital contractions (`IsZamfirescuContraction`, bridged to `IsRhoadesContraction`): Case 1 conditional induction (`zamfirescu_case1_of_all_eq`), Case 2 equivalence (`zamfirescu_case2_iff`), Boxer's Case 3 upper bound (`zamfirescu_case3_bound`), and complete fixed point proofs (`zamfirescu_fixed_point`, `zamfirescu_fixed_point_lattice`, `zamfirescu_fixed_point_digitalImage`).
   - Rhoades digital contractions (`IsRhoadesContraction`, bridged to `Metric.IsCiricQuasiContractionWith`): Boxer's Case 1–4 deductions (`rhoades_case1_of_all_eq`, `rhoades_case2_fixed_point`, `rhoades_case2_iff`, `rhoades_case3_zero`, `rhoades_case4_eq`) and complete fixed point proofs (`rhoades_fixed_point`, `rhoades_fixed_point_lattice`, `rhoades_fixed_point_digitalImage`).
3. **Weakly compatible mappings in Barve, Kabir, and Daheriya (2019)** (`WeaklyCompatible.lean`, Section 4, Figures 9–11):
   - Reuses `Function.WeaklyCompatible` (`weaklyCompatible_def_eq`) and `IsWeaklyContractiveWrt.existsUnique_commonFixedPt` (`PaperLib.Topology.FixedPoint.WeakContraction`); proves Boxer's Theorem 4.2 (``) showing that the hypotheses of Barve et al.'s Theorem 3.1 force `G = H = P = Q` and constancy on `N` (`barve_thm3_1_collapse`, `boxer_thm4_2_repaired`).
   - Exact characterization distinguishing points of coincidence in `X` (`barve_thm3_1_unique_point_of_coincidence`) from coincidence points in `N` (`barve_thm3_1_unique_coincidence_point_iff`), accompanied by a two-point counterexample (`boxer_thm4_2_counterexample`; see `## Formalization Notes`).
   - Literal piecewise relations for Barve et al.'s Example 3.1 (`barveEx31GSpec`, `barveEx31HSpec`, `barveEx31QSpec`, `barveEx31P`) and formal verification of each issue examined (`barveEx31_flaws`), plus analysis and amended `k = 1` / commuting-map versions of Corollary 3.2 (`barveCor32_not_from_thm31`, `barveCor32_counterexample_without_closed_range`, `barveCor32_k1_repaired`, `barveCor32_weaklyCompatible_counterexample_k2`, `barveCor32_repaired_commuting`, `barveCor32_repaired_commuting_lattice`).
4. **Assertions in Mishra et al. (2019), Rana and Garg (2020), and Chauhan et al. (2021)** (`MishraRanaChauhan.lean`, Sections 5–7, Figures 12–15):
   - Vacuity of Theorem 4 of Mishra et al. when `h = 0` (`mishraThm4_holds_for_zero`) and a two-point counterexample on `[0, 1]_ℤ` without coincidence or fixed points (`mishraThm4_counterexample`).
   - Boxer's Theorem 6.1 (`boxer_thm6_1_of_injective_strict`, `boxer_thm6_1`, `boxer_thm6_1_fn`, `boxer_thm6_1_literal`, `boxer_thm6_1_digitalImage`) proving that on any subset `X ⊆ ℤ^n` with at least two points equipped with any `ℓ_p` metric (`1 ≤ p ≤ ∞`), no self-map `T : X → X` satisfies the hypotheses of Theorem 4.1 of Rana and Garg (including Equation `(4.1)`).
   - Section 7 cross-references the refutation of Proposition 2.7 (`kannanContraction_not_digitallyContinuous`), formalizes Definition 3.1 and Theorem 3.3 of Chauhan et al. (`chauhanM`, `IsChauhanGeneralizedExpansive`, `IsChauhanGeneralizedExpansiveWith`, `chauhanM_iterate_term_eq`), verifies non-negativity/sign properties and lower bounds of `chauhanM` (`chauhanM_nonneg_of_nonneg`, `chauhanM_nonpos_neg_one_one`, `chauhanM_ge_mul_dist`), proves vacuity when negative coefficients `μ, ω` are permitted (`chauhan_thm3_3_negative_coeff_vacuity`), and constructs a fixed-point-free bijective `c₁`-digitally continuous counterexample on `[0, 1]_ℤ` with measurable surjective selector `ξ = id` and `α`-admissible `S⁻¹` (`chauhan_thm3_3_counterexample`).

## Module Map

All paper declarations live in `namespace Papers.arxiv_2111_07813`.

| Source Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv_2111_07813.lean` | Umbrella re-export of all four submodules |
| Section 2 & 2.1 | `Papers/arxiv_2111_07813/Preliminaries.lean` | `DigitalMetricSpace`, `DigitalMetricSpace.ofDigitalImage`, `lpLatticeMetric`, `euclideanLatticeMetric`, `lpLattice_completeSpace`, `lpLattice_isClosed`, `exists_min_pos_lpLattice_dist` |
| Section 3 (Figs. 1–8) | `Papers/arxiv_2111_07813/Contractions.lean` | `IsKannanDigitalContraction`, `kannan_proof_step_iff`, `kannanContraction_not_digitallyContinuous`, `kannan_fixed_point_digitalImage`, `jrExampleDist_not_metric`, `jrExampleMap_two_fixed_points`, `IsGenKannanContraction`, `genKannan_iterate_ineq`, `genKannan_fixed_point_digitalImage`, `IsZamfirescuContraction`, `zamfirescu_case1_of_all_eq`, `zamfirescu_fixed_point_digitalImage`, `IsRhoadesContraction`, `rhoades_fixed_point_digitalImage` |
| Section 4 (Figs. 9–11) | `Papers/arxiv_2111_07813/WeaklyCompatible.lean` | `weaklyCompatible_def_eq`, `barveDGH`, `barve_thm3_1_collapse`, `barve_thm3_1_unique_point_of_coincidence`, `barve_thm3_1_unique_coincidence_point_iff`, `boxer_thm4_2_repaired`, `boxer_thm4_2_counterexample`, `barveEx31GSpec`, `barveEx31HSpec`, `barveEx31QSpec`, `barveEx31_flaws`, `barveCor32_k1_repaired`, `barveCor32_weaklyCompatible_counterexample_k2`, `barveCor32_repaired_commuting`, `barveCor32_repaired_commuting_lattice` |
| Sections 5–7 (Figs. 12–15) | `Papers/arxiv_2111_07813/MishraRanaChauhan.lean` | `MishraThm4Condition`, `mishraThm4_counterexample`, `RanaThm41Hypotheses`, `RanaThm41FnHypotheses`, `boxer_thm6_1`, `chauhanM`, `IsChauhanGeneralizedExpansive`, `IsChauhanGeneralizedExpansiveWith`, `chauhan_thm3_3_negative_coeff_vacuity`, `chauhan_thm3_3_counterexample`, `chauhanM_iterate_term_eq` |
