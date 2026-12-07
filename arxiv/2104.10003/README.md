# Exact Hypergraph Matching for Nuclear Identification in Embryonic *C. elegans* (`arXiv:2104.10003v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a standalone Lean 4 formalization of the mathematical theory, branch-and-bound algorithms, model-fitting formulation, and 3D posture-modeling features from *An Exact Hypergraph Matching Algorithm for Nuclear Identification in Embryonic Caenorhabditis elegans* (`arXiv:2104.10003v3`, `plos_latex_template.tex`). All theorems and counterexamples are verified with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `plos_latex_template.tex` (`arXiv:2104.10003v3`). All counterexample theorems and amended results below are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2104_10003`.

---

### 1. Midpoint Bend Angle Orientation (Supporting Information *Pairs*, Eq. (52), `plos_latex_template.tex:1077–1081`, Figure 8A)

- **Source statement**: Eq. (52) (line 1078) defines
  $$\Theta_i = \frac{180}{\pi} \arccos \frac{\langle \mathbf{M}_{i+1} - \mathbf{M}_i,\, \mathbf{M}_{i+2} - \mathbf{M}_{i+1} \rangle}{\|\mathbf{M}_{i+1} - \mathbf{M}_i\|_2 \|\mathbf{M}_{i+2} - \mathbf{M}_{i+1}\|_2},$$
  and line 1081 states: *"Each angle $\Theta \in [0, 180]$ where $0$ would denote the worm perfectly folded upon itself, and $180$ would define a flat worm."* (Figure 8A similarly illustrates the interior vertex angle at $\mathbf{M}_{i+1}$.)
- **Note**: Because $\mathbf{M}_{i+1} - \mathbf{M}_i$ enters $\mathbf{M}_{i+1}$ while $\mathbf{M}_{i+2} - \mathbf{M}_{i+1}$ exits $\mathbf{M}_{i+1}$, the literal expression (`midpointBendAngleRaw`) evaluates the supplementary exterior turning angle $180^\circ - \Theta_i$, giving $0^\circ$ on a straight/flat midline and $180^\circ$ when folded back upon itself.
- **Formal witness & repair**: In `PostureModeling.lean`:
  - `midpointBendAngleRaw_flatCollinearPosture`: on `flatCollinearPosture` ($\mathbf{M}_0 = (0,0,0), \mathbf{M}_1 = (0,1,0), \mathbf{M}_2 = (0,2,0)$ with distinct left/right seam cells), `midpointBendAngleRaw flatCollinearPosture 0 = 0 ≠ 180`, while the repaired angle equals `180`.
  - `midpointBendAngleRaw_foldedBackPosture`: on `foldedBackPosture` ($\mathbf{M}_0 = (0,0,0), \mathbf{M}_1 = (0,1,0), \mathbf{M}_2 = (0,-1,0)$), `midpointBendAngleRaw foldedBackPosture 0 = 180 ≠ 0`, while the repaired angle equals `0`.
  - `exists_nondegenerate_bend_errata_witness` packages both non-degenerate witnesses together, and `midpointBendAngle_add_midpointBendAngleRaw` proves `midpointBendAngle p i + midpointBendAngleRaw p i = 180` identically.
  - `midpointBendAngle` reverses the first segment to $\mathbf{M}_i - \mathbf{M}_{i+1}$ so that $0^\circ$ denotes folded and $180^\circ$ denotes flat, matching line 1081, Figure 8A, Supp Fig. 2F, and Supp Fig. 3F.

---

### 2. Planar Intersection Angle Formula and Orientation (Supporting Information *Pairs*, Eq. (53), `plos_latex_template.tex:1081–1085`, Supp Fig. 2G, Supp Fig. 3G)

- **Source statement**: Eq. (53) (line 1084) prints
  $$\zeta_i = \frac{180}{\pi} \frac{\langle (\mathbf{R}_{i+1} - \mathbf{L}_{i+1}) \times (\mathbf{M}_{i+1} - \mathbf{M}_i),\; ((\mathbf{R}_{i+1} - \mathbf{L}_{i+1}) \times (\mathbf{M}_{i+1} - \mathbf{M}_{i+1})) \rangle}{\| (\mathbf{R}_{i+1} - \mathbf{L}_{i+1}) \times (\mathbf{M}_{i+1} - \mathbf{M}_i) \|_2 \| (\mathbf{R}_{i+1} - \mathbf{L}_{i+1}) \times (\mathbf{M}_{i+1} - \mathbf{M}_{i+1}) \|_2},$$
  described at line 1081 as a second posterior-to-anterior bend angle in $[0, 180]$ (matching the interior orientation of $\Theta_i$, as confirmed by Supp Fig. 2G and Supp Fig. 3G where $\sum_{i=1}^8 \zeta_i \approx 1260^\circ$ at $z = 0$ decreases toward $\approx 850^\circ$ at $z = 1$).
- **Note**: The right cross-product factor contains the typographical difference $\mathbf{M}_{i+1} - \mathbf{M}_{i+1} = 0$ instead of $\mathbf{M}_{i+1} - \mathbf{M}_{i+2}$ (so both vectors would enter $\mathbf{M}_{i+1}$, or equivalently exit $\mathbf{M}_{i+1}$ as $\mathbf{M}_i - \mathbf{M}_{i+1}$ and $\mathbf{M}_{i+2} - \mathbf{M}_{i+1}$), and $\arccos$ is omitted from the outer expression (yielding a scaled inner product rather than a degree angle in $[0, 180]$).
- **Formal witness & repair**: In `PostureModeling.lean`:
  - `planarAngleRaw_eq_zero` proves the literal formula `planarAngleRaw p i` vanishes identically on all postures.
  - `planarAngle` uses `angleDeg3` on cross products with $\mathbf{M}_i - \mathbf{M}_{i+1}$ and $\mathbf{M}_{i+2} - \mathbf{M}_{i+1}$ (`planarAngle_eq_incoming` proves equivalence with using incoming rays $\mathbf{M}_{i+1} - \mathbf{M}_i$ and $\mathbf{M}_{i+1} - \mathbf{M}_{i+2}$), restoring `planarAngle_mem_Icc` ($\zeta_i \in [0, 180]$), translation invariance (`planarAngle_translate`), and full interior-angle consistency with `midpointBendAngle`: `planarAngle_flatCollinearPosture` (`180°` when flat), `planarAngle_foldedBackPosture` (`0°` when folded), and `planarAngle_bentRightAnglePosture` (`90°` on `bentRightAnglePosture`, packaged together in `exists_nondegenerate_planar_errata_witness`).

---

### 3. Global Convergence Theorem Hypotheses and Algorithm Indexing (Theorem 2 & Algorithms 1–3, `plos_latex_template.tex:555–659, 900–956`)

Three related discrepancies appear between the statement/pseudocode of *EHGM* (Algorithms 1–3: *EHGM*, *Visit*, *Enqueue*) and the convergence argument in Supporting Information *Convergence & Exactness of EHGM* (Theorem 2):

1. **Omitted non-negativity hypothesis on dissimilarity tensors (`plos_latex_template.tex:900–914` vs. `948`)**:
   - **Note**: The statement of Theorem 2 (lines 900–914) claims convergence of *EHGM* to a global optimum for arbitrary dissimilarity tensors $\mathbf{Z}^{(1)}, \dots, \mathbf{Z}^{(n_1)}$, whereas the proof explicitly relies at line 948 on *"the assumed non-negativity of the dissimilarity tensors $\mathbf{Z}^{(j)}$"* so that partial costs $\tilde{C}$ increase monotonically along branches. Without `IsNonnegDissimilarity Z`, Algorithm 3 (*Enqueue*, line 651) can prune a branch whose higher-degree dissimilarity entries are negative and yield the true global minimum.
   - **Formal witness & repair**: In `ExactMatching.lean`, `ehgm_negative_dissimilarity_counterexample` constructs `negDissim2 : DissimilarityFamily 2 2` (with $n_1 = n_2 = 2, k = 1, C_0 = 1$) where the assignment $(0 \mapsto 1, 1 \mapsto 0)$ has true objective `-8 < 1`, yet `ehgm negDissim2 1 1` prunes branch `0 ↦ 1` (`selectionRule = 2 ≥ 1`) and returns `(0 ↦ 0, 1 ↦ 1)` with cost `0`. Moreover, `ehgm_negative_dissimilarity_top_counterexample` shows that even under uninformed initialization $C_0 = \infty$ (`⊤ : WithTop ℝ`, line 942), `ehgm negDissim3 1 ⊤` on $n_1 = n_2 = 3, k = 1$ returns cost `1` while missing the global minimum `-8` at `(2, 0, 1)`. Adding `IsNonnegDissimilarity Z` yields global optimality (`ehgm_converges_to_global_optimum`, `ehgm_converges_to_global_optimum_of_lt`).

2. **Strict pruning inequality under a tight initial upper bound $C_0$ (`plos_latex_template.tex:555, 651, 942`)**:
   - **Note**: Section *EHGM Pseudocode* (line 555) allows *"optionally an initial upper bound $C_0$ on the global minimum $C^*$."* However, Algorithm 3 (*Enqueue*, line 651) admits a candidate block only under the strict inequality $\tilde{C} + H_m(\mathbf{k} \mid \tilde{\mathbf{x}}) < C^*$. If $C_0$ equals the true global minimum $C_{\min}$ (so $C_0 \leq f(X)$ for every $X \in \mathcal{X}$), every branch reaching an optimal leaf has $\tilde{C} + H_m \geq C_{\min} = C_0$ and is pruned before leaf comparison.
   - **Formal witness & repair**: In `ExactMatching.lean`, `ehgm_eq_none_of_le_minObj` and `ehgm_tight_upper_bound_counterexample` prove that for constant unit dissimilarities (`Z ≡ 1`) on $n_1 = n_2 = k = 1$ ($C_{\min} = 1$) and $n_1 = n_2 = k = 2$ ($C_{\min} = 3$), passing $C_0 = C_{\min}$ yields `ehgm Z k C₀ = (none, C₀)`. Global optimality holds whenever $C_0 = \infty$ (`⊤ : WithTop ℝ`, matching line 942, `ehgm_converges_to_global_optimum`) or $\min_{X \in \mathcal{X}} f(X) < C_0$ (`ehgm_converges_to_global_optimum_of_lt`).

3. **Pre-increment `m += 1` inside Algorithm 2 (*Visit*, `plos_latex_template.tex:583–584, 604, 618–623`)**:
   - **Note**: Algorithm 1 (*EHGM*, lines 583–584) increments $m$ from $1$ to $2$ before calling *Visit*, and Algorithm 2 (*Visit*, line 604) immediately executes `m += 1` inside its loop *before* evaluating $H_m$ (line 605) and branching on `m < M` versus `m = M` (lines 618–623). For $M = 2$ (e.g., $n_1 = n_2 = 2, k = 1$), *Visit* enters at $m = 2$, increments $m$ to $m' = 3 > M$, and bypasses both the recursive branch (`m' < M`) and the leaf update (`m' = M`).
   - **Formal witness & repair**: In `ExactMatching.lean`, `literalVisit` and `literalEhgm` faithfully model the pre-increment pseudocode, `literalVisit_eq_of_le` proves `literalVisit` is a no-op whenever `M ≤ m`, and `literal_visit_preincrement_skips_leaf_counterexample` proves that on `n₁ = n₂ = 2, k = 1` (`M = 2`) with unit dissimilarities, `literalEhgm Z 1 ⊤ = (none, ⊤)`, whereas the repaired recursion `visit` (which passes `m + 1` to child calls rather than mutating `m` before leaf checking) returns a global minimizer with exact cost `3`.

---

### 4. Note on Branch Count in Theorem 1 (Supporting Information *Hypergraphical Objective Decomposition*, Eq. (7), `plos_latex_template.tex:683–723`)

- **Clarification**: Line 692 writes *"for $k \in \{1, 2, \dots, n_1\}$, the stratification fully describes the objective $f$ after $M = \frac{n_1}{k}$ branches"* (where $n_1 = 20, k = 2$ or $n_1 = 22, k = 2$ in the paper's worm models satisfy $k \mid n_1$, and line 720 prints dummy upper limits $m$ for $M$). Theorem 1 (Eq. (7)) is formalized both in the exact divisibility case $k \mid n_1$ (`hypergraphObjective_decomposition_of_dvd`) and in full generality for any $0 < k$ using $M = \lceil n_1 / k \rceil$ (`branchCount n₁ k`, `hypergraphObjective_decomposition`, `hypergraphObjective_decomposition_matrix`).

---

### 5. Additional Posture Formula and Figure Consistency Notes (`plos_latex_template.tex:1021, 1029–1033, 1096–1101`)

- **Pair distance ratio (Eq. (27), `plos_latex_template.tex:1029–1033`, Supp Fig. 2A)**: Eq. (27) (line 1030) defines `PDR_i = PD_i / PD_{i+1}` (formalized verbatim as `pairDistanceRatio`), whereas line 1033 comments that *"Each feature's estimated mean is slightly greater than $1$, indicating that, on average, the worm is widening from tail to head"* and Supp Fig. 2A plots values $\approx 2.1$ for the first ratio (consistent with Supp Fig. 1B where the tail width is narrower than `V6`), which corresponds to the reciprocal ratio $PD_{i+1} / PD_i$ (`pairDistanceRatio_lt_one_of_lt` confirms `PD_i < PD_{i+1} → pairDistanceRatio p i < 1`).
- **Supplemental figure labels (Supp Fig. 1, Supp Fig. 3)**: In Supp Fig. 1 (`plos_latex_template.tex:1018–1023`), panel A shows side chord lengths and panel B shows lateral pair distances (reversed relative to the caption order). In Supp Fig. 3A–B, plot titles append `"- No Tail"`, whereas the *Posture* text (line 1096) and caption (line 1101) specify full summations of each local *Pairs* feature (`sumPairDistanceRatio`, `sumMidpointDistance`).

## Source & Attribution

- **Title**: *An Exact Hypergraph Matching Algorithm for Nuclear Identification in Embryonic Caenorhabditis elegans*
- **Author(s)**: Andrew Lauziere, Ryan Christensen, Hari Shroff, Radu Balan
- **Copyright**: Copyright © 2021 Andrew Lauziere, Ryan Christensen, Hari Shroff, Radu Balan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10003 (`arXiv:2104.10003v3`); DOI: https://doi.org/10.1371/journal.pone.0277343; arXiv cs.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized under standard Lean axioms**: All definitions, structural identities, decomposition theorems (Theorem 1), exact branch-and-bound algorithms (Algorithms 1–4 and top-`x` solution tracking), global convergence proofs (Theorem 2), empirical mean/scatter/Mahalanobis dissimilarity modeling, developmental time normalization, 3D seam-cell posture features (*Sides*, *Pairs*, *Posture*), and end-to-end `n₁ = 20` and `n₁ = 22` optimality bridges are formalized in full inside `namespace Papers.arxiv_2104_10003`.
- **Statement discrepancies and repairs**: Minor formula and hypothesis discrepancies identified in the Supporting Information (Eq. (52), Eq. (53), Theorem 2, and Algorithms 2–3) are documented in `## Formalization Notes`. Every discrepancy is accompanied by a verified counterexample on non-degenerate domain objects and an amended formulation under which all downstream theorems hold.
- **Experimental evaluations**: Empirical runtime and accuracy measurements on the 16 *C. elegans* embryos (Tables 1–3, Figure 5, and empirical feature scatter plots Supp Fig. 1–3) are experimental results from biological image volumes and are outside the scope of deductive mathematical proof.

## Module Overview

1. **[`Defs.lean`](Papers/arxiv_2104_10003/Defs.lean)**: Assignment matrix space `IsAssignmentMatrix` / `assignmentMatrixSet` (Eq. (1)), equivalence `assignmentMatrixEquiv : {X // IsAssignmentMatrix X} ≃ (Fin n₁ ↪ Fin n₂)`, feasibility (`n₁ ≤ n₂`), column-sum conservation when `n₁ = n₂`, QAP objective `qapObjective` (Eq. (2)), degree-`d` and full degree-`n₁` hypergraph matching objectives (`degreeObjective`, `hypergraphObjective`, Eqs. (3) and (7)), ordered `k`-permutation pool `branchPermutations` (cardinality `n₂.descFactorial k`), branch hyperedge stratification `branchHyperedges`, selection rules `selectionRule1` / `selectionRule` (Eqs. (4)–(5)), and higher-order aggregation rule `aggregationRule` (Eq. (6)).
2. **[`Decomposition.lean`](Papers/arxiv_2104_10003/Decomposition.lean)**: Supporting Information *Hypergraphical Objective Decomposition* (Theorem 1, Eq. (7)). Establishes explicit iterated-sum forms for `degreeObjective` (`1 ≤ d ≤ 4`) and reversed branch sums `branchDegreeCost`, hyperedge partition completeness across branches, single-branching (`k = 1`, `n₁ = 3, 4`, inductive step), plural-branching (`k > 1`, `M = 4`, inductive step), general decomposition (`hypergraphObjective_decomposition`, `hypergraphObjective_decomposition_of_dvd`, `hypergraphObjective_decomposition_matrix`), cumulative branch cost bounds (`branchPartialCost`), and a strictly positive `Fin 6` non-vacuity witness (`witness_decomposition`, `witness_strictly_positive`).
3. **[`PostureModeling.lean`](Papers/arxiv_2104_10003/PostureModeling.lean)**: Supporting Information *Model Fitting* (Eqs. (22)–(24)) and *Posture Modeling* (Eqs. (25)–(53)). Connects sample feature means and unnormalized scatter matrices to `TauCeti.sampleSecondMoment` / `Matrix.sampleCovariance`, establishes symmetry and positive semidefiniteness, builds `mahalanobisDissimilarityFamily` via `ProbabilityTheory.mahalanobisSq`, formalizes developmental time normalization (`normalizedTime`, Eq. (25)), constructs `SeamCellPosture P` in `EuclideanSpace ℝ (Fin 3)` with *Sides* (`qapObjective_sidesPairwiseCost_embeddingToMatrix`, Eq. (26)), *Pairs* (`pairDistanceRatio`, `midpointDistance`, `sideCosineSimilarity`, `lateralTwistAngle`, `axialTwistAngle`, repaired `midpointBendAngle`, repaired `planarAngle`, Eqs. (27)–(53)), and *Posture* summations, proves range/translation-invariance laws, proves non-degenerate counterexamples for Eq. (52) and Eq. (53), and exhibits a `P = 10` (`n₁ = 20, k = 2`) positive-definite Mahalanobis witness (`wormPosture20_nondegenerate`, `wormPosture20_mahalanobis_nonvacuity`).
4. **[`ExactMatching.lean`](Papers/arxiv_2104_10003/ExactMatching.lean)**: Formalizes Algorithms 1–4 (`ehgm`, `visit`, `enqueue`, `backtrackStep`) and the top-`x` ranked tracker `ehgmTop`, proves queue cardinality bounds (`enqueue_length_le{,_of_dvd}`), incumbent soundness (`ehgm_sound`, `ehgmTop_sound`), global optimality convergence (`ehgm_converges_to_global_optimum_of_lt`, `ehgm_converges_to_global_optimum`, `ehgm_optimal_on_assignmentMatrixSet`, `ehgmTop_contains_global_optimum`, Theorem 2), end-to-end Mahalanobis and `n₁ = 20, 22` seam-cell posture optimality bridges (`ehgm_mahalanobis_converges_to_global_optimum`, `ehgm_wormPosture20_optimal`, `ehgm_wormPosture22_optimal`), and counterexamples for non-negativity, tight initial upper bounds, and *Visit* pre-increment indexing.

## Canonical Upstream Carriers

- `Matrix (Fin n₁) (Fin n₂) ℝ` (`Mathlib.Data.Matrix.Basic`)
- `Fin n₁ ↪ Fin n₂` (`Mathlib.Logic.Embedding.Basic`, `Mathlib.Data.Fintype.CardEmbedding`)
- `WithTop ℝ` (`Mathlib.Order.WithBot`)
- `EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin q)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- `crossProduct` (`Mathlib.LinearAlgebra.CrossProduct`)
- `Real.arccos` (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse`)
- `Real.arctan2` (`PaperLib.Geometry.Euclidean.AnnularSector`)
- `ProbabilityTheory.mahalanobisSq`, `ProbabilityTheory.covShrinkage` (`PaperLib.Statistics.Multivariate.MahalanobisCalibration`)
- `TauCeti.sampleSecondMoment`, `Matrix.sampleCovariance` (`TauCeti.Analysis.Matrix.SampleSecondMoment`)
