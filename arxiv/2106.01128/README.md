# Linear-Time Gromov Wasserstein Distances using Low Rank Couplings and Costs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Meyer Scetbon, Gabriel Peyré, and Marco Cuturi**,
*Linear-Time Gromov Wasserstein Distances using Low Rank Couplings and Costs*
(`arXiv:2106.01128`).

Every compiled mathematical definition, algebraic identity, and proposition in
`main.tex` is formalized in `namespace Papers.arxiv_2106_01128`
and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero megatheorem axioms. Three minor discrepancies in the compiled preprint
statements are repaired cleanly and documented with compiling counterexamples in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Linear-Time Gromov Wasserstein Distances using Low Rank Couplings and Costs*
- **Author(s)**: Meyer Scetbon, Gabriel Peyré, Marco Cuturi
- **Copyright**: Copyright © 2021 Meyer Scetbon, Gabriel Peyré, Marco Cuturi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01128 (`arXiv:2106.01128v2`); arXiv:2106.01128
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

The formalization directly builds on canonical carriers and theorems from `Mathlib`, `TauCeti`,
and `CslibFrontier`:

- **Coupling polytopes & relative entropy (`TauCeti.Data.Matrix.Scaling.Basic`)**:
  `Matrix.HasMarginals`, `Matrix.relEntropy`, `Matrix.isCompact_setOf_nonneg_hasMarginals`, and
  `Matrix.convex_setOf_nonneg_hasMarginals`.
- **Measure-theoretic Gromov-Wasserstein distortion
  (`TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic`)**:
  `TauCeti.gromovWassersteinDistortion` and `TauCeti.IsCoupling`, bridged via
  `tauCeti_gromovWassersteinDistortion_sq_eq_gwEnergy`.
- **Logarithmic entropy inequalities (`TauCeti.Analysis.SpecialFunctions.Log.MulLog`)**:
  `Real.mul_log_sub_mul_log_ge` and `Real.sq_sub_le_mul_sub_mul_log_sub_log`.
- **Bregman divergence (`CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent`)**:
  `Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv`, `bregmanDiv_self`, and
  `bregmanDiv_three_point`.
- **Matrix norms, Hadamard products & Fréchet gradients (`Mathlib`)**:
  `Matrix.Norms.L2Operator` (`‖·‖₂`), `Matrix.Norms.Frobenius` (`‖·‖_F`),
  `Matrix.hadamard` (`⊙`), `HasGradientAt`, and `Real.convexOn_mul_log`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2106_01128.Defs` | Simplices, couplings, GW energies, low-rank factorizations, `LowRankFactor` inner-product space, `𝒞(a, b, r, α)`, `𝒞₊(a, b, r, α)`, `negEntropy`, `klDiv`, gradients, MD kernels, `IsRelativelySmooth`, `mdCriterion`, `projGrad` |
| `Papers.arxiv_2106_01128.GromovWasserstein` | Quadratic GW reformulation (eq. (3)), `TauCeti` GW distortion equivalence, Algorithm 1 KL identity, squared-Euclidean rank-`(d+2)` & Algorithm 2 identities, Hadamard-square lift & Section 5 / Algorithm 3 factorized gradient/eval identities, compactness & attainment of minima |
| `Papers.arxiv_2106_01128.Initialization` | **Proposition 1 (`prop:init`)** and entropic variant (Appendix A.1), pointwise reverse-Minkowski bound, and 1D rank-3 factorization of `C̃` |
| `Papers.arxiv_2106_01128.EntropyAndNorms` | Spectral/Frobenius norm inequalities, KL nonnegativity, `1`-strong convexity in `ℓ₂`, sharp `1/3`-strong convexity in joint `ℓ₁`, exact Fréchet gradients `hasGradientAt_negEntropy` and `hasGradientAt_gwObjF` |
| `Papers.arxiv_2106_01128.RelativeSmoothness` | **Proposition 4 (Appendix A.2)**, Euclidean descent lemma, and `L_{ε,α}`-relative smoothness of `F_ε` and `𝒬_{A,B} - ε H` w.r.t. `H_neg` |
| `Papers.arxiv_2106_01128.MirrorDescent` | **Proposition 3 (`prop-MD-general`)**, kernel equivalence, existence/uniqueness/strict interior positivity of KL projections, criterion dominance, **Proposition 5 (`prop:cvg-MD-Dykstra-ent`)**, **Proposition 2 (`prop:cvg-MD-Dykstra`)**, counterexamples, and joint non-vacuity witness |

## Mapping from Source Paper to Lean Declarations

All declarations below are inside `namespace Papers.arxiv_2106_01128`.

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Section 2, eq. (1)–(3) (L350–387): GW energy, discrepancy & quadratic reformulation | `gwEnergy`, `gwDiscrepancy`, `gwEnergy_eq_reformulation`, `tauCeti_gromovWassersteinDistortion_sq_eq_gwEnergy` | Connects finite-matrix GW energy directly to `TauCeti.gromovWassersteinDistortion` |
| Section 2, Algo. 1 (L390–411): Entropic GW mirror descent & KL equivalence | `entropicOT_eq_mul_relEntropy_sub`, `exists_isMinOn_gwEnergy` | Exact identity using `TauCeti`'s `Matrix.relEntropy` |
| Section 3, Assumption 1 (`assump-low-rank`, L447–451) & squared-Euclidean factorization (L455–465) | `LowRankFactorization`, `sqEuclidFactor₁`, `sqEuclidFactor₂`, `sqEuclidean_lowRankFactorization` | Exact rank-`(d + 2)` factorization for `X : n → EuclideanSpace ℝ (Fin k)` |
| Section 3, Algo. 2 (L475–513): Quadratic-time GW cost & objective evaluation | `quadCost_factorized`, `matInner_factorized`, `algQuadGW_eval_eq_gwEnergy` | Exact algebraic identities for `O(nm(d + d'))` updates |
| Section 4 (L545–623): Nonnegative low-rank couplings `Π_{a,b}(r)`, `𝒞(a, b, r, α)`, `GW-LR⁽ʳ⁾_α` | `LowRankFactor`, `feasibleC`, `feasibleCAlpha`, `feasibleCAlphaPos`, `gwLowRank`, `gwLowRankAlpha`, `exists_isMinOn_gwLowRankAlpha` | Compactness, convexity, monotonicity, and minimum attainment |
| Section 4, Proposition 1 (`prop:init`, L626–638; Appendix A.1, L975–992) | `prop_init`, `prop_init_entropic`, `initCostMatrix_eq_mul_transpose` | Both unregularized and entropic forms, plus 1D rank-3 factorization of `C̃` |
| Section 4 (L603–615, L670–675) & Appendix B (L1154–1169): KL MD updates & criterion dominance | `mdKernel`, `isMinOn_prox_iff_isMinOn_klDiv_mdKernel`, `exists_unique_isMinOn_klDiv_feasibleCAlpha`, `klDiv_minimizer_mem_feasibleCAlphaPos`, `mdStep`, `mdIterate`, `one_third_l1Norm_projGrad_sq_le_mdCriterion`, `norm_projGrad_sq_le_mdCriterion` | Proves existence, uniqueness, and strict interior positivity (`𝒞₊`) of every MD iterate; sharp `1/3` joint-`ℓ₁` constant (see Note 1) |
| Section 4, Proposition 2 (`prop:cvg-MD-Dykstra`, L678–684) | `prop_cvg_md_dykstra` | `min_{1 ≤ k ≤ N} Δ_α(ξ_k, γ) ≤ 4 L_α D₀ / N` for `γ = (2 L_α)⁻¹` |
| Section 5 & Algo. 3 (L689–753): Hadamard-square lift & double low-rank gradient/eval | `hadamardSq_lowRankFactorization`, `initCostVector_factorized`, `hadamardSq_quadForm_factorized`, `doubleLowRank_C1_eq`, `doubleLowRank_C2_eq`, `doubleLowRank_grad_Q_term`, `doubleLowRank_grad_R_term`, `doubleLowRank_omega_eq`, `doubleLowRank_gwEnergy_eq` | Uses `C₁ = A Q diag(1/g)` consistent with Section 4 (L610–612) |
| Appendix A.2, Definition 1 (L1001–1006): Relative smoothness | `IsRelativelySmooth` | Expressed via `Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv` |
| Appendix A.2, Proposition 3 (`prop-MD-general`, L1012–1022) | `prop_md_general`, `prop_md_general_range_of_firstOrderOpt`, `prop_md_general_Icc_of_firstOrderOpt` | General `O(1/N)` convergence under `L`-relative smoothness |
| Appendix A.2, Proposition 4 (L1031–1144) & relative smoothness of `F_ε` | `norm_gradGwObjF_zero_sub_le`, `prop_grad_lipschitz_rel_entropy`, `gwObjF_isRelativelySmooth`, `gwFullObj_isRelativelySmooth` | Repaired RHS `∇ H_neg` (see Note 2); exact constant `L_{ε,α}` preserved |
| Appendix B, Proposition 5 (`prop:cvg-MD-Dykstra-ent`, L1171–1178) | `prop_cvg_md_dykstra_ent`, `exists_isMinOn_gwLowRankEnt` | Repaired entropic gap `D₀` and entropic operator `𝒢_{ε,α}` (see Note 3) |
| Intended-domain non-vacuity | `joint_nonvacuity_witness` | Non-degenerate 2-point metric spaces (`A ≠ 0`, `B ≠ 0`, non-uniform `a, b, ξ₀`) jointly satisfying Propositions 1, 2, 4, and 5 |

## Formalization Notes

Three compiled statements in `arXiv:2106.01128` (`main.tex`)
require minor repairs to hold as stated. Each discrepancy is confirmed by a public compiling
counterexample under standard Lean axioms in `Papers.arxiv_2106_01128.MirrorDescent`, together
with a proof of the repaired result and all downstream consequences.

1. **Joint `ℓ₁` strong-convexity factor in Section 4 (`main.tex:671–675`, `arXiv:2106.01128`)**:
   The display claims `Δ_α(ξ, γ) ≥ (1/2) ‖P_{𝒞(a,b,r,α)}(ξ, γ)‖₁²`, applying the `1`-strong
   convexity modulus of negative entropy on a single probability simplex. Because
   `ξ = (Q, R, g) ∈ 𝒞(a, b, r, α)` consists of three probability distributions (total mass `3`),
   the sharp strong-convexity modulus of `H_neg` in the joint `ℓ₁` norm is `1/3`, giving
   `(1/3) ‖P_𝒞(ξ, γ)‖₁² ≤ Δ_α(ξ, γ)` (`one_third_l1Norm_projGrad_sq_le_mdCriterion`) alongside the
   Euclidean bound `‖P_𝒞(ξ, γ)‖₂² ≤ Δ_α(ξ, γ)` (`norm_projGrad_sq_le_mdCriterion`).
   The literal `1/2` factor is disproved on `𝒞₊(a, b, r, α)` (with `n = m = 1`, `r = 2`,
   `α = 1/4`, `γ = 1`, `g = (3/5, 2/5)`, `g' = (2/5, 3/5)`) by
   `Papers.arxiv_2106_01128.counterexample_strong_convexity_half_l1`.

2. **Missing gradient `∇` on `H` in Appendix A.2, Proposition 4 (`main.tex:1034`, `arXiv:2106.01128`)**:
   The displayed inequality writes `‖∇ F_ε(ξ₁) - ∇ F_ε(ξ₂)‖₂ ≤ L_{ε,α} ‖H(ξ₁) - H(ξ₂)‖₂` using the
   scalar entropy `H` instead of its gradient `∇ H`, whereas the proof (`main.tex:1141`) bounds
   `‖∇ F_ε(ξ₁) - ∇ F_ε(ξ₂)‖₂` against `‖∇ H(ξ₁) - ∇ H(ξ₂)‖₂ = ‖(log Q₁, log R₁, log g₁) -
   (log Q₂, log R₂, log g₂)‖₂`. Taking two column-swapped factors on a symmetric 2-point metric
   space yields `H(ξ₁) = H(ξ₂)` with `∇ F_0(ξ₁) ≠ ∇ F_0(ξ₂)`, disproving the literal scalar-`H`
   RHS in `Papers.arxiv_2106_01128.counterexample_prop4_literal_H`. With the intended `∇ H_neg`
   RHS (and using the exact `+4` sign on `∇_g F_ε` matching the mirror-descent kernels in
   `main.tex:612` and `main.tex:1161`), the block-matrix norm bound yields `√560 < 27`, so
   `prop_grad_lipschitz_rel_entropy` holds with the exact claimed constant
   `L_{ε,α} = 27 (‖A‖₂ ‖B‖₂ / α⁴ + ε)`. Relative smoothness (`gwObjF_isRelativelySmooth` and
   `gwFullObj_isRelativelySmooth`) is proved directly from Euclidean `L_α`-Lipschitzness of
   `∇ F_0`, the descent lemma, `1`-strong convexity of `H_neg` in `ℓ₂`, and the exact Bregman
   identity for `ε H_neg`.

3. **Unregularized initial gap `D₀` and operator `𝒢_{ε,α}` in Appendix B, Proposition 5
   (`prop:cvg-MD-Dykstra-ent`, `main.tex:1169` and `main.tex:1177`, `arXiv:2106.01128`)**:
   Line 1177 writes `D₀ := ℰ_{A,B}(Q₀ diag(1/g₀) R₀ᵀ) - GW-LR⁽ʳ⁾((a, A), (b, B))`, omitting the
   entropic regularization term `- ε H(Q₀, R₀, g₀)` and the subscripts `ε, α` (and line 1169
   likewise omits the `ε ∇ H_neg` term in the proximal formula for `𝒢_{ε,α}`, whereas the MD
   update in `main.tex:1157–1161` includes it). For `A = B = 0`, `ε = 1`, `α = 1/4`, `N = 1`, and
   non-uniform `ξ₀ ∈ 𝒞₊(a, b, r, α)`, the literal `D₀` vanishes while `Δ_{1, 1/4}(ξ₁, γ) > 0`,
   disproving the literal inequality in `Papers.arxiv_2106_01128.counterexample_prop5_literal_D0`.
   With the intended regularized initial gap
   `D₀ = 𝒬_{A,B}(P₀) - ε H(ξ₀) - GW-LR⁽ʳ⁾_{ε,α}((a, A), (b, B))` and the entropic mirror-descent
   step `mdStep`, Proposition 5 holds unconditionally (`prop_cvg_md_dykstra_ent`), and its `ε = 0`
   specialization yields Proposition 2 (`prop_cvg_md_dykstra`).
