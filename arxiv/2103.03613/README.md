# Polyhedral Lyapunov Functions with Fixed Complexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dimitris Kousoulidis and Fulvio Forni, *Polyhedral Lyapunov Functions with Fixed Complexity* (`arXiv:2103.03613v1`), compiled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

Notes documenting statement discrepancies identified during formalization of Dimitris Kousoulidis and Fulvio Forni, *Polyhedral Lyapunov Functions with Fixed Complexity* (`arXiv:2103.03613v1`, submitted `2021-03-05`).

### 1. Initialization Conditions in ``

- **Source location**: `paper.tex`, lines 551–565 (`` in Section 4, `arXiv:2103.03613v1`).
- **Statement in preprint**: Remark `` proposes forming an initial `m`-vertex polyhedron in `ℝ^n` (`m ≥ n + 1`) by sampling `m - 1` vectors in `ℝ^n`, normalizing them to unit length, and appending an `m`-th vertex equal to minus their sum normalized to unit length, stating that this yields `m` irreducible vertices and satisfies standing assumption `(A2)` (`0 ∈ int C_V(V)`).
- **Note**: As stated without additional geometric or algebraic hypotheses on the sampled vectors (and unconditionally for `n = 1, m ≥ 3`), neither `m`-vertex irreducibility nor `(A2)` holds in general:
  1. **Dimension `n = 1`, `m = 3 ≥ n + 1` (impossible for any choice)**: On `ℝ¹`, every nonzero unit vector lies in `{-1, 1}`, and `0` is the midpoint of `-1` and `1`. Consequently, any `1 × 3` matrix formed by `initPolyhedronMatrix u` (`m' = 2`, `m = 3`) has at least one column lying in the convex hull of the remaining two columns, even for distinct nonzero inputs.
  2. **Failure of `(A2)` (`HasZeroMemInterior`)**: If the normalized input vectors do not span `ℝ^n`, `(A2)` fails, even when the input vectors are pairwise distinct unit vectors (`(1, 0), (-1, 0)` in `ℝ²`) or pairwise distinct nonzero vectors with nonzero normalized sum (`(1, 0), (2, 0)` in `ℝ²`).
  3. **Zero sum of normalized inputs**: Even when `m - 1` distinct unit vectors span `ℝ^n` (e.g., `(±1, 0), (0, ±1)` in `ℝ²` with `m = 5`), their sum can be `0`, making the appended `m`-th vertex `0` and placing it inside the convex hull of the first `m - 1` vertices.
  4. **Duplicate vertex despite full span, nonzero sum, and `(A2)`**: Even when `m - 1` distinct unit vectors span `ℝ²` with nonzero sum so `(A2)` holds, the normalized opposite sum `-∑ u_j / ‖∑ u_j‖` can coincide with one of the existing `m - 1` unit vectors, failing `m`-vertex irreducibility.
- **Formalized counterexamples (`Papers/arxiv_2103_03613/AlgorithmInit.lean`)**:
  - `exists_colVec_mem_convexHull_ne_initPolyhedronMatrix_fin_one_two`: for *every* `u : Fin 2 → EuclideanSpace ℝ (Fin 1)`, some column of `initPolyhedronMatrix u` lies in the convex hull of the other two columns (and `exists_colVec_mem_convexHull_ne_of_norm_eq_one_fin_one_three` shows the same for any `1 × 3` unit-column matrix).
  - `exists_fin_two_three_initPolyhedron_not_hasZeroMemInterior_distinct`: distinct unit vectors `(1, 0), (-1, 0)` in `ℝ²` (`m = 3`) give a zero 3rd vertex, violating both irreducibility and `(A2)`.
  - `exists_fin_two_three_initPolyhedron_sum_ne_zero_not_hasZeroMemInterior`: distinct nonzero vectors `(1, 0), (2, 0)` in `ℝ²` (`m = 3`) have nonzero normalized sum yet duplicate column `0` and violate `(A2)`.
  - `exists_fin_two_five_initPolyhedron_span_top_sum_zero`: four distinct unit vectors spanning `ℝ²` (`m = 5`) sum to `0`, making the 5th vertex `0` and reducible.
  - `exists_fin_two_five_initPolyhedron_hasZeroMemInterior_not_irreducible`: four distinct unit vectors `[(-1, 0), (1, 0), (3/5, 4/5), (3/5, -4/5)]` span `ℝ²` with nonzero sum `(6/5, 0)` and satisfy `HasZeroMemInterior`, yet the 5th column equals column `0` (`(-1, 0)`), failing 5-vertex irreducibility.
- **Amended statements (`Papers/arxiv_2103_03613/AlgorithmInit.lean`)**:
  - `hasZeroMemInterior_initPolyhedronMatrix`: `HasZeroMemInterior (initPolyhedronMatrix u)` holds under `Submodule.span ℝ (Set.range fun j ↦ unitNormalize (u j)) = ⊤` and `∑ j, unitNormalize (u j) ≠ 0`.
  - `forall_colVec_notMem_convexHull_ne_initPolyhedronMatrix`: every column of `initPolyhedronMatrix u` is both an extreme point of `vPolyhedron` and irreducible (`∉ convexHull ℝ (colVec _ '' {k | k ≠ j})`) when `∀ j, u j ≠ 0`, `∑ j, unitNormalize (u j) ≠ 0`, and `Function.Injective (colVec (initPolyhedronMatrix u))`.
  - `hasZeroMemInterior_and_irreducible_initPolyhedronMatrix_of_linearIndependent`: in the simplex case `m = n + 1`, linear independence of `fun j ↦ unitNormalize (u j)` implies both `HasZeroMemInterior (initPolyhedronMatrix u)` and extreme-point irreducibility of all `n + 1` vertices.

## Source & Attribution

- **Title**: *Polyhedral Lyapunov Functions with Fixed Complexity*
- **Author(s)**: Dimitris Kousoulidis, Fulvio Forni
- **Copyright**: Copyright © 2021 Dimitris Kousoulidis, Fulvio Forni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.03613 (`arXiv:2103.03613v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Source version**: Single staged arXiv preprint `arXiv:2103.03613v1` (`paper.tex`, submitted `2021-03-05`, lines 1–1085 up to `\end{document}`).
- **Axioms and completeness**: Every declaration compiles in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) (verified via `lake exe axioms --module 'Papers.arxiv_2103_03613'`).
- **Source remark clarification (``)**: Remark `` (`paper.tex:551–565`) is analyzed in `## Formalization Notes` with explicit counterexamples and repaired positive theorems formalized in [AlgorithmInit.lean](Papers/arxiv_2103_03613/AlgorithmInit.lean).
- **Section 7 DC motor figures and numerical certificates**: The source archive the source archive does not include the companion PDFs `motorspeed.pdf` and `motorposition.pdf` referenced in `` (`paper.tex:989–1005`). Accordingly, [DCMotorData.lean](Papers/arxiv_2103_03613/DCMotorData.lean) and [DCMotor.lean](Papers/arxiv_2103_03613/DCMotor.lean) supply and formally verify synthesized 6-vertex (`V_speed`, `2 × 6`) and 9-vertex (`V_pos`, `3 × 9`) rational certificates satisfying all Section 7 equations, parameter intervals (`γ_s = 10` with rate `η = 7 / 100` for DC motor speed; `γ_p = 4` with output feedback `u = [-19.7, -18.7] y` and rate `η = 1 / 250` for DC motor position). At the nominal position parameters `(J₀, K₀) = (1 / 100, 1 / 100)`, `V_pos` certifies `η = 11 / 1000` (`0.011`), and `contractingGap_dcMotorPosNominal_lt_three_hundredths` proves via an exact dual witness that this `V_pos` has nominal contraction gap strictly below `3 / 100` (whereas `paper.tex:1002` reports `0.03` on the omitted `motorposition.pdf` polyhedron).
- **Narrative and omitted parts**:
  - `verifyAlgorithm` in [Algorithm.lean](Papers/arxiv_2103_03613/Algorithm.lean) formalizes the bounded-horizon iterative procedure (``) and its unconditional soundness (`verifyAlgorithm_sound`) and local directional strict improvement (`exists_pos_step_contractingGap_gt_of_bfsDirDerivEta_pos`), without claiming global finite-step termination (cf. `paper.tex:930–931`).
  - Dynamic state feedback is mentioned in passing at `paper.tex:951` without dynamic-controller equations or gain matrices in the preprint, and Section 6 (``) and the numerical LMI comparison (`γ_s = 8.7` at `paper.tex:988`) are qualitative comparisons without formal theorems; these items are outside the formalization scope.

## Section-to-Module Mapping

| Source Section / Label | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| §2 (``) | [Prelims.lean](Papers/arxiv_2103_03613/Prelims.lean) | `vPolyhedron`, `hPolyhedron`, `HasZeroMemInterior` (`(A2)`), `polyGauge` (``, primal/dual LP equivalences ``–``), `subdifferential_polyGauge_eq` (``), `polyGauge_sub_eq_integral_sSup_subdifferential` (``) |
| §3 (``) | [Contraction.lean](Papers/arxiv_2103_03613/Contraction.lean) | `TauCeti.strictInwardCone` (``), `IsGeoContracting` (``), `IsContractingMatrix` (``), `isGeoContracting_iff_exists_pos_isContractingMatrix` (``), `contractingGap` (``), `lyapunov_contracting_iff_exists_isContractingMatrix` (``), global exponential stability |
| §4 (``) | [AlgorithmInit.lean](Papers/arxiv_2103_03613/AlgorithmInit.lean) | `unitNormalize`, `initPolyhedronMatrix`, repaired `(A2)` and irreducibility criteria, and counterexamples to the unconditioned claim in `` |
| §4 (``, ``, ``, ``) | [AlgorithmLP.lean](Papers/arxiv_2103_03613/AlgorithmLP.lean) | `matrixL1Norm`, openness of `HasZeroMemInterior`, rate existence/monotonicity, `IsLinearizedRateStep` and quadratic residual, standard-form LP `sfMat`/`sfRhs`/`sfCost`, full row rank `injective_vecMul_sfMat`, `IsBasicFeasibleSol`, `exists_isBasicFeasibleSol_of_isPrimalOptimal`, `exists_optimal_bfs_sf_of_hasZeroMemInterior` |
| §4 (``, ``, ``, ``, ``) | [Algorithm.lean](Papers/arxiv_2103_03613/Algorithm.lean) | `gradConstraintMat`, `bfsJacobian`, IFT strict differentiability `hasStrictFDerivAt_basicVarImplicit`, local BFS persistence, fast-step LP attainment `exists_optimal_fastStep`, strict rate improvement `exists_pos_step_contractingGap_gt_of_bfsDirDerivEta_pos`, `verifyAlgorithm`, `verifyAlgorithm_sound`, `Fin 2` witnesses |
| §5 (``, ``, ``) | [FeedbackAndLDI.lean](Papers/arxiv_2103_03613/FeedbackAndLDI.lean) | `closedLoopMatrix`, `IsFeedbackContractingMatrix` (``), fixed-`V` convexity, common polytopic LDI contraction over `convexHull`, LTV/LPV/differential-inclusion stability (``), nonlinear differential contraction along `jacobianMatrix` |
| §7 (``, ``–``) | [DCMotorData.lean](Papers/arxiv_2103_03613/DCMotorData.lean), [DCMotor.lean](Papers/arxiv_2103_03613/DCMotor.lean) | Rational vertex/Metzler certificates `V_speed`, `M_speed`, `V_pos`, `M_pos`, `M_pos_nom`, dual nominal facet bound `V_pos_nominal_rate_le`, LPV/LDI stability theorems for DC motor speed (`γ_s = 10`, `η = 7 / 100`) and output-feedback position (`γ_p = 4`, `η = 1 / 250`), open-loop non-contraction `not_isGeoContracting_dcMotorPosA` |
| Umbrella module | [../arxiv-2103.03613.lean](Papers/arxiv_2103_03613/) | Re-exports all eight formalization submodules under `Papers.arxiv_2103_03613` |
