# Image Reconstruction in Light-Sheet Microscopy: Spatially Varying Deconvolution and Mixed Noise (`arXiv:2108.03642v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bogdan Toader, Jerome Boulanger, Yury Korolev, Martin O. Lenz, James
Manton, Carola-Bibiane Schonlieb, and Leila Muresan, *"Image reconstruction in light-sheet
microscopy: spatially varying deconvolution and mixed noise"* (`arXiv:2108.03642v1`).

## Source & Attribution

- **Title**: *Image reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise*
- **Author(s)**: Bogdan Toader, Jerome Boulanger, Yury Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan
- **Copyright**: Copyright © 2021 Bogdan Toader, Jerome Boulanger, Yury Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.03642 (`arXiv:2108.03642v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes the forward model, PSF models, discrete normalization, and
  bead-calibration optimization in Section 2 (``), the inverse-problem functional
  analysis, well-posedness, convergence rates, and non-vacuity/errata constructions in Section 3
  (``), the composite PDHG saddle-point splitting, Moreau identity, joint KL proximal
  Newton system, and box-constrained KL conjugate KKT analysis in Section 4
  (``), and the baseline comparison objectives, normalised
  primal-dual gap, and Poisson KL discrepancy asymptotics (Lemma 10, ``) in
  Section 5.1 (``).
- **Boundaries outside theorem scope**: For Condat's over-relaxed composite PDHG iteration
  (`condatPDHGIter`), we formalize the primal-dual gap, weak/strong duality, Moreau's identity,
  and zero-gap fixed-point optimality; asymptotic iterate convergence of general over-relaxed
  composite PDHG (`condat2013primal`, Thm. 5.3) and Section 5's Matlab numerical experiments,
  GPU/CPU runtime benchmarks, and reconstructed bead/Marchantia imaging datasets are empirical or
  cited external results not asserted as proved theorems.
- **Repaired statements**: Four statements in `arXiv:2108.03642v1` (Proposition 3 kernel support
  overlap, Proposition 4 primal uniqueness, Section 3.2 a priori `α` lower bound, and Section 3.2
  discrepancy principle non-constancy `0 < TV(u†)`) require refined hypotheses; compiling
  genuine-carrier counterexamples and sharp repaired theorems are documented in [Formalization Notes](#formalization-notes).

## Module Map

- Root export: [`Papers/arxiv_2108_03642.lean`](Papers/arxiv_2108_03642/)
- [`Defs.lean`](Papers/arxiv_2108_03642/Defs.lean): Euclidean spatial carriers (`Space2`, `Space3`), rectangular domain
  `rectDomain`, optical PSF and 15-mode fringe Zernike definitions, continuous and discrete
  light-sheet operators, KL divergence, infimal-convolution fidelity `infConvFidelity`, extended total
  variation `tvExtended`, Bregman distances, source condition, and Morozov discrepancy definitions.
- [`ForwardModel.lean`](Papers/arxiv_2108_03642/ForwardModel.lean): Three-step microscope derivation of
  `lightSheetIntegral`, 2D transverse-convolution decomposition, non-translation invariance witness,
  closed-form Zernike polar identities, PSF continuity/bounds, boundedness and positivity of
  `lightSheetCLM` / `lightSheetCLM_L2`, sharp `𝟏 ∉ ker L` criterion
  (`constOneLp_notMem_ker_lightSheetCLM`), and Errata 1 counterexample
  (`exists_overlapping_support_constOneLp_mem_ker`).
- [`CalibrationAndBayesian.lean`](Papers/arxiv_2108_03642/CalibrationAndBayesian.lean): Discrete grid operator
  `discreteGridLightSheetCLM` and unit operator-norm normalization, joint parameter continuity of
  `blurredZernikePSF` and `simulatedBeadImage`, compact-box attainment and non-compactness for bead
  calibration, and Stirling-approximated Bayesian MAP objective derivation.
- [`KullbackLeibler.lean`](Papers/arxiv_2108_03642/KullbackLeibler.lean): Inclusion `l2ToL1 : L²(Ω) →L[ℝ] L¹(Ω)`, finite
  entropy (`L²(Ω) ↪ L log L(Ω)`), properness, joint convexity, and joint lower semicontinuity of
  `klDivergence`.
- [`InfimalConvolution.lean`](Papers/arxiv_2108_03642/InfimalConvolution.lean): Exactness of `infConvFidelity` via the
  unique proximal minimiser `infConvMinimizer` (Proposition 1), joint convexity, and joint and
  marginal lower semicontinuity via Mazur's theorem (Proposition 2).
- [`FidelityCoercivity.lean`](Papers/arxiv_2108_03642/FidelityCoercivity.lean): Pinsker `L¹` lower bound and strong
  `2`-coercivity of `infConvFidelity` (Proposition 5), zero-fidelity characterization, sequential
  mixed-noise bound `Φ(f_bar, f) ≤ σ_G² / 2 + γ`, and strict convexity on `l1ProbSimplex Ω`.
- [`TotalVariationReg.lean`](Papers/arxiv_2108_03642/TotalVariationReg.lean): Properness, sublinearity, convexity, and
  `L^p` lower semicontinuity of `tvExtended`; null space `ker(TV) = span{𝟏}`; Poincaré–Wirtinger
  inequality and coercivity (`1 ≤ p ≤ 3 / 2`); Rellich–Kondrachov precompactness (`1 ≤ p < 3 / 2`);
  and existence of TV-minimising exact solutions `IsTVMinimizingSolution`.
- [`WellPosedness.lean`](Papers/arxiv_2108_03642/WellPosedness.lean): Exact equivalence between reduced `\eqref{eq:var-reg1}`
  and joint `\eqref{eq:var-reg2}` regularisation problems, existence of minimisers, universal
  uniqueness of `(L u*, v*)`, and conditional uniqueness of `u*` and `(u*, v*)` under
  `Set.InjOn L (lpNonnegCone Ω p)` (repaired Proposition 4).
- [`ConvergenceRates.lean`](Papers/arxiv_2108_03642/ConvergenceRates.lean): Quantitative non-asymptotic Bregman error bound,
  explicit and asymptotic `O(σ_G + √γ)` Bregman convergence under two-sided linear a priori rules,
  monotonicity in `α`, small-noise boundedness above of `discrepancySet` for `0 < TV(u†)`, exact
  attainment `Φ(L u*, f) = τ δ`, and `O(σ_G + √γ)` discrepancy convergence rates.
- [`Section3Nonvacuity.lean`](Papers/arxiv_2108_03642/Section3Nonvacuity.lean): Explicit Section 3 joint non-vacuity witness
  (`exists_joint_nonvacuous_section3_instance`) on `(-1 / 4, 1 / 4)³` with non-constant `u_dag` and
  nonzero source multiplier `μ_dag ≠ 0`.
- [`NonuniquenessCounterexample.lean`](Papers/arxiv_2108_03642/NonuniquenessCounterexample.lean): Errata 2 counterexample
  (`exists_nonunique_varRegMinimizer_on_rectDomain`) exhibiting distinct minimisers `u₁ ≠ u₂` of both
  `\eqref{eq:var-reg1}` and `\eqref{eq:var-reg2}`.
- [`OscillatoryKernelEstimates.lean`](Papers/arxiv_2108_03642/OscillatoryKernelEstimates.lean): Stationary/non-stationary
  phase, integration-by-parts, Fubini adjoint, and total-variation estimates on `(-1 / 4, 1 / 4)³`.
- [`VariationalCounterexamples.lean`](Papers/arxiv_2108_03642/VariationalCounterexamples.lean): Errata 3a and 3b
  counterexamples (`exists_apriori_bigO_not_bregman_bigO_on_rectDomain` and
  `exists_const_ground_truth_discrepancySet_not_bddAbove_on_rectDomain`) for the Section 3.2 a
  priori and discrepancy convergence rate theorems.
- [`PrimalDualSplitting.lean`](Papers/arxiv_2108_03642/PrimalDualSplitting.lean): Discrete joint KL objective, `LS-IC`
  convexity, composite primal-dual Lagrangian, weak and strong duality, Condat PDHG iteration and
  fixed-point optimality, Moreau's identity, `m = 3` splitting equivalence, baseline objectives
  (`PSF-L2`, `LS-L2`, `PSF-IC`), and normalised primal-dual gap.
- [`JointKLAndPoisson.lean`](Papers/arxiv_2108_03642/JointKLAndPoisson.lean): Separable pixelwise proximal optimality and
  positive-root uniqueness for the joint KL Newton step, KKT characterization for the box-constrained
  joint KL conjugate, and Lemma 10 Poisson discrepancy expectation `𝔼[F(Y_β)] = 1 + O(1 / β)`.
- Shared foundation addition:
  [`PaperLib/Analysis/BoundedVariation/LipschitzEmbedding.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BoundedVariation/LipschitzEmbedding.lean)
  (`strict W^{1,1}` approximation, BV Sobolev embedding, Rellich–Kondrachov compactness, and
  Poincaré–Wirtinger inequality on bounded Lipschitz domains).

## Formalization Notes

This document records mathematical statement discrepancies identified during the formalization of
Bogdan Toader, Jerome Boulanger, Yury Korolev, Martin O. Lenz, James Manton, Carola-Bibiane
Schonlieb, and Leila Muresan, *"Image reconstruction in light-sheet microscopy: spatially varying
deconvolution and mixed noise"* (`arXiv:2108.03642v1`), together
with compiling genuine-carrier counterexamples and the sharp repaired theorems proved in Lean 4
under standard Lean axioms.

---

### 1. Proposition 3 (`3_inverse_problem.tex:169–248`, ``): Unshifted Support Overlap Is Insufficient for `𝟏 ∉ ker L`

- **Compiled statement**: Proposition 3 asserts that if the light-sheet kernel `l` and detection
  PSF `h` are nonnegative and satisfy `supp(l) ∩ supp(h) ≠ ∅`, then `𝟏 ∉ ker L` for the
  spatially varying operator `L : L^p(Ω) → L¹(Ω)`. In its proof (`3_inverse_problem.tex:228–247`),
  the axial shift `w' = w - z` present in `L u` is omitted and the double integral over `Ω × Ω` is
  bounded below as if `(x - s, y - t)` coincided with `(x, y)`.
- **Why the stated hypothesis is insufficient**: Even when `l` and `h` are smooth, compactly
  supported inside `Ω`, nonnegative, and satisfy `supp(l) ∩ supp(h) ≠ ∅` (even `l = h`), the
  shifted kernel product `l(s₀, s₁, s₂ + q₂) * h(q₀ - s₀, q₁ - s₁, s₂ + q₂)` can vanish
  identically on `Ω × Ω` when their shared support lies away from the origin, forcing `L = 0` on
  `L^p(Ω)` and hence `𝟏 ∈ ker L`.
- **Compiling counterexample**: `Papers.arxiv_2108_03642.exists_overlapping_support_constOneLp_mem_ker`
  in [`Papers/arxiv_2108_03642/ForwardModel.lean`](Papers/arxiv_2108_03642/ForwardModel.lean) constructs on
  `Ω = rectDomain 2 2 2 = (-1, 1)³` (for every `p ≥ 1`) identical smooth compactly supported
  nonnegative bump kernels `l = h` supported strictly inside `Ω` around `(4/5, 0, 0)` with
  `(Function.support l ∩ Function.support h).Nonempty` and `(tsupport l ∩ tsupport h).Nonempty`
  such that `lightSheetCLM Ω ... p l h = 0`, `constOneLp Ω ... p ∈ LinearMap.ker L.toLinearMap`,
  and even the unshifted integral `∫ s in Ω, l s * h (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2))`
  vanishes everywhere on `Ω`.
- **Sharp repair**: `Papers.arxiv_2108_03642.constOneLp_notMem_ker_lightSheetCLM` and
  `Papers.arxiv_2108_03642.constOneLp_notMem_ker_of_pos_at_zero` in
  [`Papers/arxiv_2108_03642/ForwardModel.lean`](Papers/arxiv_2108_03642/ForwardModel.lean) prove `0 < ∫_Ω (L 𝟏)(q) dq` and
  `constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap` for continuous nonnegative bounded `l, h`
  whenever there exists `(q₀, s₀) ∈ Ω × Ω` with `0 < l(s₀₀, s₀₁, s₀₂ + q₀₂)` and
  `0 < h(q₀₀ - s₀₀, q₀₁ - s₀₁, s₀₂ + q₀₂)` (in particular whenever `0 ∈ Ω`, `0 < l 0`, and
  `0 < h 0`).

---

### 2. Proposition 4 (`3_inverse_problem.tex:459–461`, ``): Non-Uniqueness of the Primal Minimiser `u*`

- **Compiled statement**: Proposition 4 states that each of the reduced variational problem
  `\eqref{eq:var-reg1}` and the joint variational problem `\eqref{eq:var-reg2}` admits a *unique*
  minimiser.
- **Why unconditional primal uniqueness fails**: Strict convexity of the infimal-convolution
  fidelity `g ↦ Φ(g, f)` on `l1ProbSimplex Ω` forces `L u₁ = L u₂` and `v₁ = v₂` for any two
  minimisers, whereas the total-variation regulariser `TV` is only convex (not strictly convex). If
  `L` fails to be injective on `L^p_+(Ω)` (even with `𝟏 ∉ ker L`), distinct elements `u₁ ≠ u₂` in
  `L^p_+(Ω)` can share the same image `L u₁ = L u₂` and minimal total variation, yielding multiple
  minimisers for both `\eqref{eq:var-reg1}` and `\eqref{eq:var-reg2}`.
- **Compiling counterexample**: `Papers.arxiv_2108_03642.exists_nonunique_varRegMinimizer_on_rectDomain`
  in [`Papers/arxiv_2108_03642/NonuniquenessCounterexample.lean`](Papers/arxiv_2108_03642/NonuniquenessCounterexample.lean)
  constructs on `Ω = rectDomain (1 / 2) (1 / 2) (1 / 2) = (-1 / 4, 1 / 4)³` with
  `p = 5 / 4 ∈ (1, 3 / 2)` smooth nonnegative compactly supported symmetric kernels `l, h` (`l`
  `y`-invariant on `[-1 / 2, 1 / 2]`, symmetric in `(x, z)` for `l` and `(x, y, z)` for `h`, with
  overlapping support and `constOneLp ∉ ker L`), measured data `f ∈ l2ProbSimplex Ω`, parameter
  `α > 0`, joint variable `v_star ∈ l2ProbSimplex Ω`, and distinct reconstructions `u₁ ≠ u₂` such
  that both `u₁, u₂` satisfy `IsVarRegMinimizer Ω p L f α` and both `(u₁, v_star)`,
  `(u₂, v_star)` satisfy `IsJointVarRegMinimizer Ω p L f α`.
- **Sharp repair**: In [`Papers/arxiv_2108_03642/WellPosedness.lean`](Papers/arxiv_2108_03642/WellPosedness.lean),
  `exists_isVarRegMinimizer` and `exists_isJointVarRegMinimizer_of_mapsTo_lpNonnegCone` establish
  existence; `apply_eq_and_infConvMinimizer_eq_of_isVarRegMinimizer` establishes universal
  uniqueness of `(L u*, v*)`; and `existsUnique_isVarRegMinimizer_of_injOn` and
  `existsUnique_isJointVarRegMinimizer_of_injOn` (plus `existsUnique_isVarRegMinimizer_of_injective`
  and `existsUnique_isJointVarRegMinimizer_of_injective`) establish uniqueness of `u*` and
  `(u*, v*)` under `Set.InjOn L (lpNonnegCone Ω p)`.

---

### 3. Section 3.2 A Priori Rate Theorem (`3_inverse_problem.tex:552–562`): One-Sided `α = O(σ_G + √γ)` Is Insufficient

- **Compiled statement**: The a priori parameter choice theorem assumes only the upper asymptotic
  condition `α(σ_G, γ) = O(σ_G + √γ)` and concludes `D_TV^{q†}(u_{σ_G, γ}, u†) = O(σ_G + √γ)`
  at mixed noise level `δ = σ_G² / 2 + γ`.
- **Why a lower rate bound is needed**: The quantitative Bregman estimate
  `D_TV^{q†}(u_α, u†) ≤ δ / α + (‖μ†‖ / √C) √δ + (‖μ†‖² / (4 C)) α` contains the term `δ / α`.
  An arbitrary parameter sequence obeying only `α = O(σ_G + √γ)` may decay faster than `δ` (for
  example `α_n ~ (σ_n + √γ_n)³`), driving `δ / α → ∞` and violating `O(σ_G + √γ)` Bregman decay.
- **Compiling counterexample**:
  `Papers.arxiv_2108_03642.exists_apriori_bigO_not_bregman_bigO_on_rectDomain` in
  [`Papers/arxiv_2108_03642/VariationalCounterexamples.lean`](Papers/arxiv_2108_03642/VariationalCounterexamples.lean)
  constructs on `Ω = rectDomain (1 / 2) (1 / 2) (1 / 2)` with `p = 5 / 4 ∈ (1, 3 / 2)`
  nonnegative compactly supported symmetric kernels `l, h` (`l` smooth, `h` continuous,
  `constOneLp ∉ ker L`, cone-preserving `L`), a TV-minimising ground truth `u_dag` satisfying the
  source condition with `μ_dag = 0`, and vanishing positive sequences `σ_seq, γ_seq, α_seq` with
  `α_seq =O[atTop] (fun n ↦ σ_seq n + Real.sqrt (γ_seq n))` and
  `infConvFidelity Ω f_bar (f_seq n) ≤ σ_seq n ^ 2 / 2 + γ_seq n` such that minimisers `u_seq n`
  exist at every `n`, yet no sequence of minimisers satisfies
  `(fun n ↦ (genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L μ_dag) (u_seq n) u_dag).toReal) =O[atTop] (fun n ↦ σ_seq n + Real.sqrt (γ_seq n))`.
- **Sharp repair**: `Papers.arxiv_2108_03642.genBregmanDist_le_of_apriori_param` and
  `Papers.arxiv_2108_03642.isBigO_genBregmanDist_apriori` in
  [`Papers/arxiv_2108_03642/ConvergenceRates.lean`](Papers/arxiv_2108_03642/ConvergenceRates.lean) prove the explicit
  and asymptotic `O(σ_G + √γ)` Bregman convergence rate under the two-sided linear scaling
  `c₁ * (σ_G + Real.sqrt γ) ≤ α ≤ c₂ * (σ_G + Real.sqrt γ)` with `0 < c₁`.

---

### 4. Section 3.2 Discrepancy Principle Rate Theorem (`3_inverse_problem.tex:575–582`, ``): Missing Non-Constancy Hypothesis `0 < TV(u†)`

- **Compiled statement**: The discrepancy principle theorem defines
  `α = sup { α > 0 : Φ(L u^α, f) ≤ τ δ }` (`τ > 1`) and asserts the `O(σ_G + √γ)` Bregman rate
  under `` without requiring `0 < TV(u†)`.
- **Why `0 < TV(u†)` is needed**: When `u†` is constant on `Ω`, we have `TV(u†) = 0`. For every
  `α > 0`, minimisation against `u†` gives `Φ(L u^α, f) ≤ Φ(L u^α, f) + α TV(u^α) ≤ Φ(L u†, f) +
  α TV(u†) = Φ(f_bar, f) ≤ δ ≤ τ δ`. Hence the discrepancy set equals `(0, ∞)`, is unbounded
  above, and admits no real supremum.
- **Compiling counterexample**:
  `Papers.arxiv_2108_03642.discrepancySet_eq_Ioi_and_not_bddAbove_of_const_ground_truth` and
  `Papers.arxiv_2108_03642.exists_const_ground_truth_discrepancySet_not_bddAbove_on_rectDomain` in
  [`Papers/arxiv_2108_03642/VariationalCounterexamples.lean`](Papers/arxiv_2108_03642/VariationalCounterexamples.lean) (along
  with the general sharpness theorem `discrepancySet_eq_Ioi_of_tvExtended_eq_zero` in
  [`Papers/arxiv_2108_03642/ConvergenceRates.lean`](Papers/arxiv_2108_03642/ConvergenceRates.lean)) exhibit on
  `Ω = rectDomain (1 / 2) (1 / 2) (1 / 2)` (`p = 5 / 4`) smooth nonnegative compactly supported
  symmetric kernels `l, h` (`constOneLp ∉ ker L`), a constant TV-minimising ground truth
  `u_dag = c₀ • constOneLp Ω hbdd p` (`L u_dag = f_bar ∈ l1ProbSimplex Ω`,
  `SatisfiesSourceCondition Ω p L u_dag 0`), and `f ∈ l2ProbSimplex Ω` such that for every `τ > 1`
  and `δ > 0`, `infConvFidelity Ω f_bar f ≤ δ`, `discrepancySet Ω p L f τ δ = Set.Ioi 0`, and
  `¬ BddAbove (discrepancySet Ω p L f τ δ)`.
- **Sharp repair**: Under the non-constancy hypothesis `0 < tvExtended Ω p u_dag`,
  `exists_pos_bddAbove_discrepancySet`, `discrepancyParam_mem_and_infConvFidelity_eq`,
  `genBregmanDist_le_of_discrepancyParam`, `exists_threshold_genBregmanDist_le_of_discrepancyParam`,
  and `isBigO_genBregmanDist_discrepancy` in
  [`Papers/arxiv_2108_03642/ConvergenceRates.lean`](Papers/arxiv_2108_03642/ConvergenceRates.lean) establish small-noise
  boundedness above of `discrepancySet`, exact discrepancy attainment `Φ(L u*, f) = τ δ`, and
  the `O(σ_G + √γ)` Bregman convergence rate.

---

### 5. Minor Display and Parameter-Domain Notes

In addition to the four mathematical discrepancies above, the formalization notes the following minor
notation and domain details in `arXiv:2108.03642v1`:

1. **Squared norm in `H₁` (`4_solving.tex:38–42`)**: Equation `(4.4)` writes
   `H₁(·) = (1 / (2 σ_G²)) ‖· - f‖_2` without the exponent `2`, whereas
   `\eqref{eq:min problem impl}` (`4_solving.tex:16`) carries `‖f - v‖_2²`.
   `Papers.arxiv_2108_03642.lsicDualH` follows `\eqref{eq:min problem impl}` with `‖· - f‖² / (2 σ_G²)`.
2. **Saddle-point variable name (`4_solving.tex:73`)**: `\eqref{eq:saddle point problem}` prints
   `⟨y_i, L_i x⟩` in place of `⟨y_i, L_i w⟩`.
3. **Copy-pasted box dimension in single-variable baselines (`5_results.tex:98, 112`)**: Equations
   `\eqref{eq:psf l2}` and `\eqref{eq:ls l2}` write `χ_{[0, B]^{2N}}([u, v]^T)` even though the
   minimization is over `u` alone and `v` does not appear; `discreteL2TVObjective` applies the
   single-image box `χ_{[0, B]^N}(u)`.
4. **Discrete KL argument-order display (`4_solving.tex:186–257`) and Newton root threshold**: In
   Section 4.2, the proximal display writes `D_{KL}(u, v)` while using the same integrand
   `u_j - v_j + v_j log(v_j / u_j)` as `\eqref{eq:discrete dkl}` (`D_{KL}(v, u)`). In
   `\eqref{eq:newton v}`, a strictly positive interior stationary root `v_j > 0` exists if and only
   if `γ (1 - exp(v_j* / γ)) < u_j*` (satisfied whenever `u_j* > 0` and `v_j* ≥ 0`; see
   `existsUnique_pos_jointKLProxResidual_eq_zero` in
   [`Papers/arxiv_2108_03642/JointKLAndPoisson.lean`](Papers/arxiv_2108_03642/JointKLAndPoisson.lean)).
