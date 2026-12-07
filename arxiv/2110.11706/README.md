# Formalization of `arXiv:2110.11706v1`: Accelerated Fixed-Point Iteration for Algebraic Riccati Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source
`CDARE_by_Chiang_1009_revise.tex` (`arXiv:2110.11706v1`, 2021-10-22). Every discrepancy below is formalized with a concrete, machine-checked counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Counterexamples.lean`](Papers/arxiv_2110_11706/Counterexamples.lean) and an amended theorem in the corresponding module.

### 1. Missing continuity hypothesis in Theorem 2.1 (1b)–(1d)

- **Source location**: `CDARE_by_Chiang_1009_revise.tex:329-371` (`arXiv:2110.11706v1`).
- **Note**: Part (1a) (line 341) assumes that `F` is continuous on the order interval `[\widehat{X}_2, \widehat{X}_1]`, whereas parts (1b)–(1d) (lines 342–349) state only that `F` is order-preserving. However, the proof (lines 383–387) passes the limit inside `X_{k+1} = F(X_k)` to conclude that `X_\star^-` and `X_\star^+` are fixed points of `F`. Without continuity on `[\widehat{X}_2, \widehat{X}_1]`, the monotone limit need not solve `F(X) = X`.
- **Counterexample**: `Papers.arxiv_2110_11706.erratum_pre_discontinuous_counterexample` constructs the `1 × 1` Hermitian order-preserving operator `F(X) = f((X 0 0).re) · I₁` with `f(x) = x / 2 + 1 / 4` for `x < 1 / 2` and `f(x) = 1` for `x ≥ 1 / 2`. Taking `X₂ = 0` and `X₁ = I₁` gives `X₂ ≤ X₁`, `X₂ ≤ F(X₂)`, and `F(X₁) ≤ X₁`, while `F^[k](0) = (1/2 - (1/2)^(k+1)) · I₁` increases to `(1/2) · I₁`, yet `F((1/2) · I₁) = I₁ ≠ (1/2) · I₁`.
- **Repair in formalization**: `monotone_subsol_tendsto_fixedPoint`, `monotone_supersol_tendsto_fixedPoint`, `monotone_extremal_fixedPoints`, and `monotone_orderInterval_theorem` in [`Preliminaries.lean`](Papers/arxiv_2110_11706/Preliminaries.lean) include `ContinuousOn F (Set.Icc X₂ X₁)`.

### 2. Nullity equality vs. inequality in Lemma 2.2 (2)

- **Source location**: `CDARE_by_Chiang_1009_revise.tex:497-498` and Appendix `1370-1380` (`arXiv:2110.11706v1`).
- **Note**: Part (2) states that there exists `X₀ > 0` with `S_A(X₀) ≥ 0` iff `A` is discrete-time Lyapunov stable, and adds: *"Furthermore, the numbers of unimodular eigenvalues (counting multiplicities) is the nullity of `S_A(X₀)`."* For an arbitrary `X₀ > 0` satisfying `S_A(X₀) ≥ 0`, only the inequality `(unimodular multiplicity count) ≤ nullity(S_A(X₀))` holds; equality holds for the particular matrix `X₀ > 0` constructed in the Appendix (`lines 1370-1380`).
- **Counterexample**: `Papers.arxiv_2110_11706.erratum_op_nullity_counterexample` takes `A = [[0, 1], [0, 0]]` and `X₀ = I₂ > 0`. Then `S_A(X₀) = diag(1, 0) ≥ 0` has nullity `1`, whereas `A` is discrete-time Lyapunov stable (`σ(A) = {0}`) with `0` unimodular eigenvalues.
- **Repair in formalization**: [`SteinStability.lean`](Papers/arxiv_2110_11706/SteinStability.lean) proves both the universal bound `card_unimodular_charpoly_roots_le_nullity_steinOp` for all `X₀ > 0` with `S_A(X₀) ≥ 0` and the attainment theorem `exists_posDef_steinOp_posSemidef_nullity_eq` constructing `X₀ > 0` with equality.

### 3. Single-block assumption in Lemma 2.3 (1) & (2)

- **Source location**: `CDARE_by_Chiang_1009_revise.tex:524-559` (`arXiv:2110.11706v1`).
- **Note**: Lemma 2.3 is stated for any `n × n` Jordan canonical matrix `J` with `ρ(J) ≥ 1`, `X_p ≥ 0`, and `S_J(X_p) ≥ 0`, claiming (1) `S_J(X_p) = 0` and (2) `X_p = 0` if `ρ(J) > 1` and `X_p = x e_n e_n^T` (`x ≥ 0`) if `ρ(J) = 1`. The proof (`line 543`) sets `J = a I_n + N` with `|a| ≥ 1`, assuming a single Jordan block. For multi-block Jordan canonical matrices, (2) fails even at `ρ(J) = 1` when multiple unimodular blocks occur, and both (1) and (2) fail when `ρ(J) > 1` is caused by one block while another block has eigenvalue modulus `< 1`.
- **Counterexamples**:
  - `Papers.arxiv_2110_11706.erratum_op1_multiblock_counterexample`: `J = J₁(1) ⊕ J₁(1) = I₂` (`ρ(J) = 1`) and `X_p = diag(1, 0) ≥ 0` satisfy `S_J(X_p) = 0`, yet `X_p ≠ x e₂ e₂^T` for all `x ∈ ℂ`.
  - `Papers.arxiv_2110_11706.erratum_op1_mixed_block_counterexample`: `J = J₁(2) ⊕ J₁(0) = diag(2, 0)` (`ρ(J) = 2 > 1`) and `X_p = diag(0, 1) ≥ 0` satisfy `S_J(X_p) = X_p ≥ 0`, yet `S_J(X_p) ≠ 0` and `X_p ≠ 0`.
- **Repair in formalization**: [`SteinStability.lean`](Papers/arxiv_2110_11706/SteinStability.lean) proves the single-block theorem `steinOp_upperJordanBlock_posSemidef_classify` for `upperJordanBlock m a` with `|a| ≥ 1`, and the sharp multi-block generalizations `steinOp_jordanNormalMatrix_eq_zero_of_posSemidef` (when `∀ i, 1 ≤ ‖μ i‖`), `jordanNormalMatrix_block_eq_zero_of_norm_gt_one` (blockwise vanishing for every block with `1 < ‖μ i‖`), and `eq_zero_of_steinOp_jordanNormalMatrix_posSemidef_of_one_lt` (when `∀ i, 1 < ‖μ i‖`).

### 4. Strict inequality `ρ(A^* A) < 1` in Corollary 3.1 (2)

- **Source location**: `CDARE_by_Chiang_1009_revise.tex:592-608` (`arXiv:2110.11706v1`).
- **Note**: Condition (2) (`line 597`) states `G` is singular and `ρ(A^* A) ≤ 1`, whereas the proof (`line 608`) uses `a < 1` (with `a = ρ(A^* A)`) so the scalar quadratic inequality has a nonnegative solution. At the boundary `ρ(A^* A) = 1`, a PSD solution and supersolution need not exist.
- **Counterexample**: `Papers.arxiv_2110_11706.erratum_pd1_boundary_counterexample` takes `n = 1`, `A = 1`, `G = 0`, `H = 1`. Here `G` is singular PSD, `H ≥ 0`, and `ρ(Aᴴ A) = 1`, yet `dareSuperSet A G H = ∅` and `dareOp A G H X = 1 + X ≠ X` for all `X`.
- **Repair in formalization**: `exists_posSemidef_dareSol_of_posDef_or_norm_lt_one` in [`ExtremalSolutions.lean`](Papers/arxiv_2110_11706/ExtremalSolutions.lean) assumes `G.PosDef ∨ spectralRadius ℂ (Aᴴ * A) < 1 ∨ H = 0`.

### 5. Condition `|A| ≥ 1` and closed-loop formula in Remark 3.1

- **Source location**: `CDARE_by_Chiang_1009_revise.tex:966-969` (`arXiv:2110.11706v1`).
- **Note**: For `n = 1`, `G > 0`, and `H = 0`, Remark 3.1 states that the DARE has two positive semidefinite solutions `X₁ = 0` with `T_{X₁} = A` and `X₂ = (|A|² - 1)/G` with `T_{X₂} = 1/|A|`. Two details require refinement: (i) `X₂ ≥ 0` requires `|A| ≥ 1` (for `|A| < 1`, `X₂ < 0`), and (ii) for general `A ∈ ℂ` (`|A| ≥ 1`), `T_{X₂} = (1 + G X₂)⁻¹ A = (|A|²)⁻¹ A = (A^*)⁻¹`, which equals `1/|A|` only when `A` is positive real.
- **Counterexample**: `Papers.arxiv_2110_11706.erratum_scalar_remark_counterexample` verifies that for `n = 1, g = 1, a = 1/2`, `X₂ = -3/4` solves the DARE but is not PSD, and for `n = 1, g = 1, a = -2`, `X₂ = 3 ≥ 0` solves the DARE with `T_{X₂} = -1/2 ≠ 1/|a| = 1/2`.
- **Repair in formalization**: `scalar_dare_two_solutions` in [`Convergence.lean`](Papers/arxiv_2110_11706/Convergence.lean) assumes `0 < g` and `1 ≤ ‖a‖` and proves `closedLoop A G X₂ = Matrix.of fun _ _ ↦ (star a)⁻¹`.

### 6. Stability of `T_{X_+}` vs. `T_{X_⋆}` and `H ≠ 0` in Corollary 3.2

- **Source location**: `CDARE_by_Chiang_1009_revise.tex:971-980` (`arXiv:2110.11706v1`).
- **Note**: Assuming a positive definite DARE solution `X_+ > 0` exists, Corollary 3.2 asserts that `X_k` converges R-linearly to the minimal PSD solution `X_⋆` and that `T_{X_⋆}` is discrete-time Lyapunov stable. As established in the proof (`lines 977-979`), the Stein identity proves that `T_{X_+}` (not necessarily `T_{X_⋆}`) is discrete-time Lyapunov stable; furthermore, R-linear convergence at rate `< 1` via Theorem 3.2 requires `H ≠ 0` (when `H = 0`, `X_k = X_⋆ = 0` for all `k` with `σ(T_{X_⋆}) = σ(A)`). When `H > 0`, `T_{X_⋆}` is both discrete-time asymptotically stable and Lyapunov stable.
- **Counterexamples**:
  - `Papers.arxiv_2110_11706.erratum_pdd_not_lyap_counterexample`: `n = 1, A = 2, G = 1, H = 0`, `X_+ = 3 > 0`, `X_⋆ = 0`, where `T_{X_⋆} = 2` is not discrete-time Lyapunov stable (`2 ≤ ρ(T_{X_⋆})`). (Also formalized as `Papers.arxiv_2110_11706.erratum_solution_zeroH_counterexample`, showing why Theorem 3.2 requires `H ≠ 0` so `σ(T_{X_⋆}) ∩ D ≠ ∅`.)
  - `Papers.arxiv_2110_11706.erratum_pdd_nonzeroH_counterexample`: `n = 2, A = diag(2, 0), G = diag(1, 0), H = diag(0, 1) ≠ 0`, `X_+ = diag(3, 1) > 0`, `X_⋆ = diag(0, 1)`, where `T_{X_⋆} = diag(2, 0)` has `2 ∈ σ(T_{X_⋆})` and is not discrete-time Lyapunov stable.
- **Repair in formalization**: `posDef_dareSol_minimal_convergence` in [`Convergence.lean`](Papers/arxiv_2110_11706/Convergence.lean) proves `isDiscreteLyapStable (closedLoop A G Xplus)`, convergence of `dareIter A G H H` to `X_⋆`, the R-linear rate `< 1` assuming `H ≠ 0`, and `X_⋆.PosDef ∧ isStabilizing A G H X_⋆ ∧ isDiscreteLyapStable (closedLoop A G X_⋆)` assuming `H.PosDef`.

### 7. AFPI index shift in Theorem 4.1 (and missing inverse on line 1055)

- **Source location**: `CDARE_by_Chiang_1009_revise.tex:1055, 1119-1134` (`arXiv:2110.11706v1`).
- **Note**:
  - On `line 1055`, the definition of `\Delta_{G_k, H_1}` prints `I + G_k H_1` without the inverse, whereas Eq. (4.5) (`line 1068`) correctly defines `\Delta_{Y_2, Z_3} = (I + Y_2 Z_3)^{-1}`.
  - With 1-based indexing in Algorithm 4.1 (`\widehat{\mathbb{X}}_1 = \mathbb{X}_1`, `line 1078`), step 2 and step 3 yield `\widehat{H}_k = H_{r^{k-1}} = X_{r^{k-1}}` for `k ≥ 1`, rather than `\widehat{H}_k = X_{r^k}` printed on `line 1130`. Consequently, the sharp rate bound from Theorem 3.2 applies to the `r^{k-1}`-th root `‖\widehat{H}_k - X_⋆‖^(1 / r^{k-1})` (equivalently `‖\widehat{H}_{k+1} - X_⋆‖^(1 / r^k)`), whereas the unshifted `r^k`-th root `‖\widehat{H}_k - X_⋆‖^(1 / r^k)` has `limsup` bounded by `(max { |λ|² : λ ∈ σ(T_{X_⋆}) ∩ D })^(1/r) < 1` rather than `max { |λ|² : λ ∈ σ(T_{X_⋆}) ∩ D }`.
- **Counterexample**: `Papers.arxiv_2110_11706.erratum_afpi_exponent_counterexample` checks `n = 1, A = [[1/2]], G = 0, H = 1, r = 2`. Here `X_⋆ = (4/3) I₁` and `stableSpecMaxSq (closedLoop A G X_⋆) = 1/4`, yet `afpiSeq A G H 2 1 = 1 ≠ dareIter A G H H (2^1) = 5/4` and `limsup_{k → ∞} ‖afpiSeq A G H 2 k - X_⋆‖^(1 / 2^k) = 1/2 > 1/4`.
- **Repair in formalization**: [`Accelerated.lean`](Papers/arxiv_2110_11706/Accelerated.lean) proves `afpiSeq_eq_dareIter_pow_sub_one` (`\widehat{H}_k = X_{r^{k-1}}`), `afpiSeq_succ_eq_dareIter_pow` (`\widehat{H}_{k+1} = X_{r^k}`), and `afpiSeq_converges_minimalSol_rSuperlinear` establishing both the `≤ stableSpecMaxSq (T_{X_⋆})` bound for the `r^{k-1}`-th / `(k+1)`-shifted `r^k`-th roots and the unshifted `r^k`-th root bound `≤ (stableSpecMaxSq (T_{X_⋆}))^(1/r) < 1` (`IsRSuperlinearConvergent`).

## Source & Attribution

- **Title**: *The convergence analysis of an accelerated iteration for solving algebraic Riccati equations*
- **Author(s)**: Chun-Yueh Chiang
- **Copyright**: Copyright © 2021 Chun-Yueh Chiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11706v1 (`arXiv:2110.11706v1`, 2021-10-22); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, algorithms, and mathematical examples from the compiled LaTeX source `CDARE_by_Chiang_1009_revise.tex` (`arXiv:2110.11706v1`, lines 1–1516, ending at `\end{document}`). All declarations are placed strictly inside `namespace Papers.arxiv_2110_11706` and are proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Where literal source statements require sharpened hypotheses or corrected constants (such as continuity on the order interval in Theorem 2.1, single-block vs. multi-block conditions in Lemma 2.3, `ρ(Aᴴ A) < 1` in Corollary 3.1, Lyapunov stability of `T_{X_+}` vs. `T_{X_⋆}` in Corollary 3.2, and the 1-based index shift in Theorem 4.1), the sharp amended theorems are proved and the exact counterexamples to the unsharpened statements are machine-checked in [`Counterexamples.lean`](Papers/arxiv_2110_11706/Counterexamples.lean) and documented in `## Formalization Notes`. In Section 4.2, the mathematical setup and convergence guarantees for Example 4.1 (`ex1_directSum_convergence`, `ex1_concrete_witness`) and the definiteness and spectral properties for Example 4.2 (`ex2_coeff_properties`, `ex2A_spectrum`) are proved formally; the empirical MATLAB floating-point residual plots (Figures 1 and 2, whose image files are absent from the source archive) and the open future-work remark for negative-definite `H` in Example 4.2 lie outside formal theorem scope.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`../arxiv_2110_11706.lean`](Papers/arxiv_2110_11706/) | Umbrella export | Public imports of all 9 submodules |
| [`Defs.lean`](Papers/arxiv_2110_11706/Defs.lean) | Intro Eq. (1.1), Definition 2.1, Eq. (2.4), Def 11.8.1, Lemma 3.1 | `dareOp`, `closedLoop`, `steinOp`, `jordanIndex`, `isDiscreteAsympStable`, `isDiscreteLyapStable`, `isStabilizing`, `isAlmostStabilizing`, `dareSuperSet`, `steinSuperSet`, `IsRLinearConvergent`, `IsRSuperlinearConvergent`, `ThreeBlockJordanDecomp` |
| [`Preliminaries.lean`](Papers/arxiv_2110_11706/Preliminaries.lean) | Lemma 2.1, Proposition 2.1, Theorem 2.1 (1a–1d) | `loewnerLim`, `posSemidef_monotone_tendsto`, `one_add_mul_inv_mul_le`, `dareOp_monoOn`, `dareOp_continuousOn_posSemidef`, `fixedPoint_interval_exists`, `monotone_orderInterval_theorem` |
| [`SteinStability.lean`](Papers/arxiv_2110_11706/SteinStability.lean) | Lemma 2.2, Corollary 2.1, Lemma 2.3, Sec. 3.1 Theorem 3.1, Appendix | `steinSeries`, `steinOp_posDef_iff_isDiscreteAsympStable`, `steinOp_posSemidef_iff_isDiscreteLyapStable`, `exists_posDef_steinOp_posSemidef_nullity_eq`, `steinOp_upperJordanBlock_posSemidef_classify`, `posDef_dareSol_isDiscreteLyapStable`, `posDef_dareSol_isDiscreteAsympStable_of_posDef` |
| [`ThreeBlockJcf.lean`](Papers/arxiv_2110_11706/ThreeBlockJcf.lean) | Sec. 3.2, Lemma 3.3 (a)–(b) | `dareOp_conj_units`, `closedLoop_conj_units`, `exists_threeBlock_jcf_supersol`, `exists_threeBlock_jcf_dareSol` |
| [`ExtremalSolutions.lean`](Papers/arxiv_2110_11706/ExtremalSolutions.lean) | Sec. 3.1–3.2, Lemma 3.1, Corollary 3.1, Lemma 3.2 | `dareIter`, `minimalDareSol`, `dareIter_converges_minimalSol`, `dareIter_converges_of_mem_steinSuperSet`, `dareIter_converges_maximalSol_of_asympStable`, `exists_posSemidef_dareSol_of_posDef_or_norm_lt_one`, `dareIter_limsup_le_spectralRadius_sq` |
| [`Convergence.lean`](Papers/arxiv_2110_11706/Convergence.lean) | Sec. 3.2, Theorem 3.2, Remark 3.1, Corollary 3.2 | `stableSpecMaxSq`, `dareIter_converges_minimalSol_rLinear`, `dareIter_zero_of_H_eq_zero`, `scalar_dare_two_solutions`, `posDef_dareSol_minimal_convergence` |
| [`Accelerated.lean`](Papers/arxiv_2110_11706/Accelerated.lean) | Sec. 4.1, Definition 4.1, Eq. (4.3), Eq. (4.5), Algorithm 4.1, Theorem 4.1 | `HasSemigroupPropOn`, `semigroupIter`, `discreteFlow_eq`, `dareAction`, `dareAction_assoc`, `afpiTriple`, `afpiSeq`, `afpiTriple_two_step`, `afpiSeq_eq_dareIter_pow_sub_one`, `afpiSeq_converges_minimalSol_rSuperlinear` |
| [`Examples.lean`](Papers/arxiv_2110_11706/Examples.lean) | Sec. 4.2, Example 4.1 and Example 4.2 | `twoBlockDiag`, `ex1_block1_properties`, `ex1_directSum_convergence`, `ex1_unitary_blocks_posDef`, `ex1_concrete_witness`, `ex2_coeff_properties`, `ex2A_spectrum` |
| [`Counterexamples.lean`](Papers/arxiv_2110_11706/Counterexamples.lean) | Formalization notes & sharpness witnesses | `erratum_op_nullity_counterexample`, `erratum_op1_multiblock_counterexample`, `erratum_pd1_boundary_counterexample`, `erratum_pdd_not_lyap_counterexample`, `erratum_pdd_nonzeroH_counterexample`, `erratum_solution_zeroH_counterexample`, `erratum_pre_discontinuous_counterexample`, `erratum_op1_mixed_block_counterexample`, `erratum_scalar_remark_counterexample`, `erratum_afpi_exponent_counterexample` |
