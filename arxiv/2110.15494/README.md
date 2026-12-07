# Extended Source Inversion for an Acoustic Transmission Inverse Problem (`arXiv:2110.15494v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of William W. Symes, *Error bounds for extended source
inversion applied to an acoustic transmission inverse problem*.

## Source & Attribution

- **Title**: *Error bounds for extended source inversion applied to an acoustic transmission inverse problem*
- **Author(s)**: William W. Symes
- **Copyright**: Copyright © 2022 William W. Symes (retained under CC BY 4.0).
- **Source**: Preprint `arXiv:2110.15494v2` (2021), https://arxiv.org/abs/2110.15494; published in *Inverse Problems* (2022-09-14), DOI: https://doi.org/10.1088/1361-6420/ac8cac
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical Scope**: The formalization takes the 1D acoustic transmission forward modeling operator `F[m] w(t) = (4πr)⁻¹ w(t - mr)` on `L²(ℝ) → L²([t_min, t_max])` (Section 2, motivated in prose via the causal 3D wave equation in Section 1) as the starting mathematical model, and covers 100% of the paper's formal definitions, propositions, theorems, corollaries, and proofs across Sections 2–5 and the `H¹(ℝ)` / `H_0^1((t_min, t_max))` commutator derivation in the Appendix. The informal expository outlook on microlocal Fourier Integral Operators and Egorov's theorem in the closing paragraphs of the Appendix contains no numbered theorem statements and is not formalized.
- **Statement Repairs & Disproofs**: Several inequalities and normalization factors in the source paper require sharpened hypotheses or corrected constants (`2η` vs `η(1 + η)`, domain-width factors `((m_max - m_min) r + μ)²`, missing `r` / `(4πr)⁴` / `1 / ‖d‖²` factors), and the Appendix density step uses `H_0^1` boundary regularity. The repaired theorems, compiling Lean counterexamples refuting the unguarded source versions, and regularity/typographical notes are cataloged in [Formalization Notes](#formalization-notes).
- **Standing Non-Degeneracy & Intended-Domain Witnesses**: Standing data-normalization non-degeneracy (`d ≠ 0`, `w_* ≠ 0`, `d_* ≠ 0`) is required wherever dividing by `‖d‖²` or `‖d_*‖`. Joint non-vacuity witnesses on the intended domain (`noiseFree_intendedWitness`, `rampgood_intendedWitness`, `noisyBounds_intendedWitness`, and asymmetric-noise `noisy_intendedWitness`) verify simultaneous satisfiability of all hypotheses and conclusions.

## Module Architecture

Package library: `Papers_arxiv_2110_15494` ([`Papers/arxiv_2110_15494/`](Papers/arxiv_2110_15494/)), exporting leaf modules under `Papers.arxiv_2110_15494.*`.

| Module | Source Coverage | Key Contents |
| :--- | :--- | :--- |
| [`Setup.lean`](Papers/arxiv_2110_15494/Setup.lean) | Sec. 2 (forward model, full-record condition, objectives, and ramp annihilator) | `waveletSuppSubmodule`, cutoffs (`intervalCutoffL`, `waveletCutoffL`, `dataIntervalCutoffL`), `forwardOp`, `forwardAdjointOp`, `FullRecordCondition`, coercivity of `F_λ[m]`, `relError`, `extPenalty`, `extObj`, `vpmObj`, `rampFun`, `rampLInfty` |
| [`Rayleigh.lean`](Papers/arxiv_2110_15494/Rayleigh.lean) | Sec. 5b (gradient perturbation bound, noisy resolution, and noisy sufficiency) | Sharp `2 M η` Hilbert-space Rayleigh perturbation bound, counterexample to `M η (1 + η)`, sharp `3√3 / 16` peak bounds for `|y| / (1 + y²)²`, orthogonal residual inequality |
| [`FWI.lean`](Papers/arxiv_2110_15494/FWI.lean) | Sec. 3 (FWI orthogonality and cycle-skipping theorem) | Disjoint-support orthogonality and FWI cycle-skipping local minimizers (`fwi_cycle_skipping`) |
| [`NormalEquations.lean`](Papers/arxiv_2110_15494/NormalEquations.lean) | Sec. 4a (normal operator invertibility, VPM equivalence, and integral representations) | `normalOp` coercivity and `ContinuousLinearEquiv` inverse (`normalOpEquiv`), closed-form `normalSol`, Variable Projection equivalence (`isLocalMinOn_extObj_iff_vpmObj`), explicit integrals, `α = 0` disproof |
| [`Differentiability.lean`](Papers/arxiv_2110_15494/Differentiability.lean) | Sec. 4b (VPM differentiability, noise-free formulas, and high-`α` limit) | `MemW1InftyLoc` / `MemW1Infty` via `TauCeti.HasWeakLineDerivOn`, `ContDiff ℝ 1` of `vpmObj`, noise-free formulas, high-`α` limit (`1/2`), disproofs for the unscaled derivative, residual norm, and unnormalized high-`α` limit |
| [`NoiseFree.lean`](Papers/arxiv_2110_15494/NoiseFree.lean) | Sec. 5a (noise-free ramp gradient, slowness localization, and sufficiency) | Exact ramp gradient, repaired gradient lower bounds, strict localization `|m - m_*| < λ / r` (including boundary `|m - m_*| = λ / r`), noise-free inverse-problem sufficiency, disproofs, witnesses |
| [`NoisyBounds.lean`](Papers/arxiv_2110_15494/NoisyBounds.lean) | Sec. 5b (`α_max` bound, Rayleigh gradient perturbation, and noisy localization bounds) | `exists_alphaMax_of_relError_le`, noisy support failure, Rayleigh gradient perturbation, repaired noisy localization theorem & `α⁻¹` corollary (general & small-`α`), disproofs, witness |
| [`NoisySolution.lean`](Papers/arxiv_2110_15494/NoisySolution.lean) | Sec. 5b (noisy slowness resolution and noisy inverse-problem sufficiency) | Repaired noisy slowness resolution & inverse-problem sufficiency (arbitrary `α` and small-`α` regimes), orthogonal `‖d‖` residual bound, wide-domain disproofs, asymmetric-noise witness (`noisy_intendedWitness`) |
| [`Appendix.lean`](Papers/arxiv_2110_15494/Appendix.lean) | Appendix (inner-product reduction, smoothness, derivative factorization, and commutator derivation) | Inner-product reduction, smoothness of `F[m] w_α`, factorization `D(F[m] w) = F[m] Q[m]` on `TauCeti.W1p`, `Q`-commutator gradient identity via `TauCeti.W1p0` density |

## Verification

Build and check the complete formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2110_15494.FWI Papers.arxiv_2110_15494.NoisySolution Papers.arxiv_2110_15494.Appendix
lake exe axioms --module Papers.arxiv_2110_15494.FWI --module Papers.arxiv_2110_15494.NoisySolution --module Papers.arxiv_2110_15494.Appendix
```

## Formalization Notes

Formalization target: William W. Symes, *Error bounds for extended source inversion applied to an
acoustic transmission inverse problem*, `arXiv:2110.15494v2` (2021 preprint; published in *Inverse
Problems*, 2022-09-14, DOI `10.1088/1361-6420/ac8cac`).

### Substantive Statement and Proof Discrepancies (with Lean Counterexamples)

1. **Missing distance factor `r` in the general VPM derivative formula (Section 4b)**:
   The derivative formula for `\tilde{J}_α[m; d]` prints `-(4πrα)² / ‖d‖² ∫ ...`, omitting the
   chain-rule factor `r` from `d/dm (a(t - mr)) = -r a'(t - mr)`. Disproved under `0 < mMin` on
   `[tMin, tMax] = [0, 8]`, `r = 2`, `[mMin, mMax] = [1, 3]`, `α = 1`, `a = rampLInfty 10`,
   `m = 2`, `d = 1_{[5, 6]}` in `dexpjgen_missing_r_false` (`Differentiability.lean`) and repaired
   with `-r (4πrα)² / ‖d‖²` in `hasDerivAt_vpmObj`.

2. **Normalization factors in the noise-free explicit residual formula (Section 4b) and noise-free inverse-problem sufficiency proof (Section 5a)**:
   The noise-free explicit residual formula prints `α⁴ / (2 ‖w_*‖²) ∫ ...`, omitting `(4πr)⁴` from
   `‖d‖ = ‖w_*‖ / (4πr)`. Disproved in `residnorm_missing_four_pi_r_pow_four_false`
   (`Differentiability.lean`) and repaired in `relError_normalSol_noiseFree_eq`. In the proof of
   the noise-free inverse-problem sufficiency theorem (Section 5a), the intermediate estimate also
   omits `(4πr)² / ‖w_*‖²` (printing `8π²r²α⁴`) and includes an extra `‖d‖²` factor on normalized
   `e[m, w_α[m; d]; d]`; repaired in `relError_normalSol_cutoff_le_of_stationary`
   (`NoiseFree.lean`).

3. **Unnormalized high-`α` limit and `α_max` corollary (Section 4b / Section 5b)**:
   The high-`α` limit formula equates `lim_{α → ∞} e[m, w_α[m; d]; d]` to
   `(1/2)(4πr)⁻² ‖w_*‖² = (1/2) ‖d‖²`, and the `α_max` corollary writes
   `e[m, w_α[m; d]; d] ≤ (1/2) ε² ‖d‖²`. Because `e` is already normalized by `‖d‖²` (Section 2),
   the limit equals `1/2` (requiring `a ≠ 0` a.e. for general `a ∈ L∞(ℝ)`, automatic for
   `rampLInfty τ` with `τ > 0`), and when `‖d‖ > 2` and `ε = 1/2`, the unnormalized inequality
   holds for every `α : ℝ`. Disproved in `elimit_unnormalized_false` (`Differentiability.lean`) and
   `elimit_alphaMax_unnormalized_false` (`NoisyBounds.lean`), and repaired in
   `tendsto_relError_normalSol_atTop` and `exists_alphaMax_of_relError_le`.

4. **Denominator bound in the noise-free ramp gradient lower bound proposition (Section 5a)**:
   The proof falsely deduces `-μ - λ < t` from `t + (m - m_*) r ∈ supp w_*` and `m > m_* + λ / r`,
   giving denominator `(1 + (4πrα)² (λ + μ)²)²`. Since `|t| ≤ |m - m_*| r + μ ≤ (m_max - m_min) r + μ`
   can exceed `λ + μ` on wide slowness domains, the gradient lower bound fails for large
   `|m - m_*| r` or large `α`. Disproved in `rampgood_symes_false` (`NoiseFree.lean`, at `r = 1`,
   `α = 1`, `λ = 1`, `μ = 1/2`, `m_* = 2`, `m = 10`, `w_* = 1_{[-1/2, 1/2]}`), repaired generally in
   `abs_deriv_vpmObj_ramp_gt` and `abs_deriv_vpmObj_ramp_gt_of_mem_Icc`, and validated with the
   `(λ + μ)²` denominator under the small-`α` regime `4πrα(|m - m_*| r + μ) ≤ 1/√3`
   (`abs_deriv_vpmObj_ramp_symes_denom_of_small_alpha`).

5. **Rayleigh quotient perturbation bound (Section 5b)**:
   The perturbation formula omits `r` in `b(t; m, α)`, and the proof treats the difference of
   normalized Rayleigh quotients `⟨d, B d⟩ / ‖d‖² - ⟨d_*, B d_*⟩ / ‖d_*‖²` as
   `⟨d + d_*, B(d - d_*)⟩` with bound `M η (1 + η)` (or `M η (1 + η) ‖d_*‖²`). The `η(1 + η)`
   factor fails on general inner product spaces (`rayleigh_symes_bound_false` in `Rayleigh.lean` on
   `EuclideanSpace ℝ (Fin 2)` with `d₀ = (1, 0)`, `n = (0, 1/10)`, `B(x₀, x₁) = (x₁, x₀)`, giving
   `20/101 > 11/100`) and for the VPM derivative under `FullRecordCondition`, `0 < mMin`, and
   forward-modeled `d_* = F[m_*] w_*` (`gradlip_symes_bound_false` in `NoisyBounds.lean`, on
   `[tMin, tMax] = [-2, 10]`, `[mMin, mMax] = [1, 5]`, `m_* = m = 2`,
   `w_* = 4π (1_{[-1/20, -1/24]} + 1_{[1/24, 1/20]})`, refuting both normalized and
   `‖d_*‖²`-weighted forms). The sharp general constant is `2 M η` (`abs_rayleigh_sub_rayleigh_le`,
   `abs_deriv_vpmObj_ramp_sub_le`).

6. **Noisy localization bounds and `α⁻¹` corollary (Section 5b)**:
   Both results inherit `η(1 + η)` instead of `2η` from the Rayleigh quotient bound and the
   `(λ + μ)²` denominator discrepancy from the noise-free ramp gradient lower bound. The `α⁻¹`
   corollary additionally prints `3√3 (1 + η) / (64πr²)` in place of `3√3 / (32πr²)`. On wide slowness
   domains with `n = (1/10) F[1000] w_*`, a stationary point exists in `[999, 1000]`, refuting both
   unguarded statements (`mnoise_symes_false`, `mnoisecor_symes_false` in `NoisyBounds.lean`).
   Repaired generally on `[m_min, m_max]` in `abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy` and
   `abs_sub_le_mnoisecor`, with small-`α` `(λ + μ)²` / `(8πrαλ_max)²` specializations in
   `abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_small_alpha` and
   `abs_sub_le_mnoisecor_small_alpha`.

7. **Noisy slowness resolution theorem (Section 5b)**:
   Uses `η < (√5 - 1)/2` (`η(1 + η) < 1`) and `2η(1 + η) / (1 - η(1 + η))` instead of `2η < 1`
   (`η < 1/2`) and `4η / (1 - 2η)`, and asserts the resolution bound for *all* `α > 0` without a
   small-`α` / peak-matching condition. On wide domains at `α = 1`, `m_* = 2`, `m_♭ = 1000`,
   `w_* = 1_{[-1/25, 1/25]}`, `n = (1/10) F[1000] w_*`, both the `η < (√5 - 1)/2` and `2η < 1`
   forms fail (`mnoiseres_symes_false` in `NoisySolution.lean`). Repaired for arbitrary `α > 0` via
   domain-width dependence (`abs_sub_le_mnoiseres_of_domain_bound`,
   `exists_alpha_abs_sub_le_mnoiseres`) and in the small-`α` regime
   `4πrα ((m_max - m_min) r + μ) ≤ 1/√3` with free `δ ≥ 0` (`abs_sub_le_mnoiseres_small_alpha`,
   where `(2 + δ) μ` replaces `(m_max - m_min) r + μ` in the denominator on wide domains
   `(1 + δ) μ < (m_max - m_min) r`).

8. **Noisy inverse-problem sufficiency theorem (Section 5b)**:
   Inherits the unguarded noisy slowness resolution bound, which fails for small `α` on wide
   domains (`ipnoisesuf_symes_false` in `NoisySolution.lean`, at `α = 1/1000`, `m_♭ = 10⁵`,
   `ε = 1/2`). Additionally, the residual estimate bounds `‖F[m](E_λ w_α[m; d]) - d‖` in terms of
   `‖d_*‖` rather than `‖d‖`, whereas the inverse-problem definition (Section 2) requires
   `≤ ε ‖d‖` (and `‖d_*‖` can exceed `‖d‖`). Repaired orthogonally via
   `sq_weighted_sum_le_add_mul_sum_sq` (`Rayleigh.lean`) in
   `norm_forwardOp_cutoff_normalSol_sub_le_of_abs_sub_le`, `isInverseProblemSolution_of_abs_sub_le`,
   `isInverseProblemSolution_of_stationary_vpmObj_ramp_noisy`, and the free-`δ` small-`α`
   specialization `isInverseProblemSolution_of_stationary_vpmObj_ramp_noisy_small_alpha`
   (`NoisySolution.lean`).

9. **Unnormalized Appendix inner-product identity (Appendix)**:
   Both display equations omit `1 / ‖d‖²` in `J_α` and `\tilde{J}_α` (contrast the normalized
   definitions in Section 2), and the subsequent norm identity omits the square on `‖A w[m; d]‖`.
   Disproved at `‖d‖ = 2 ≠ 1` in `redsimple_unnormalized_false` (`Appendix.lean`) and repaired in
   `vpmObj_eq_sub_inner`.

### Minor Omitted Hypotheses and Typographical Notes

- **Boundary regularity in the Appendix density argument (Appendix)**:
  The density argument assumes `d ∈ H¹(ℝ)` to conclude `w_α[m; d] ∈ H¹(ℝ)` from the
  normal-equation representation (Section 4a) and assumes `a ∈ C^∞(ℝ) ∩ L^∞(ℝ)`. Because
  `d ∈ L²([t_min, t_max])` is extended by zero outside `[t_min, t_max]` in `F[m]^T d`, preserving
  `H¹(ℝ)` regularity under zero-extension requires vanishing boundary values, i.e.,
  `d ∈ H_0^1((t_min, t_max))`, and global `L²` differentiability in `m` uses `a ∈ C¹(ℝ) ∩ W^{1,∞}(ℝ)`
  (`a, a' ∈ L^∞(ℝ)`, satisfied by any smooth compactly stabilized cutoff of `min(|t|, τ)`).
  Formalized via `TauCeti.W1p0` and its dense embedding into `L²([t_min, t_max])` in
  `normalSol_mem_w1p_of_w1p0`, `deriv_vpmObj_eq_commutator_of_w1p0`, and
  `deriv_vpmObj_eq_commutator` (`Appendix.lean`).
- **Omitted explicit `α > 0` in the VPM equivalence theorem (Section 4a) and noise-free inverse-problem sufficiency theorem (Section 5a)**:
  Whereas the normal-operator invertibility theorem (Section 4a) and noise-free stationary-point
  localization theorem (Section 5a) state `α > 0` explicitly, the VPM equivalence theorem omits
  `α > 0` while citing normal-operator invertibility, and the noise-free sufficiency theorem prints
  `α, μ ∈ (0, λ_max]` omitting `> 0` after `α` while citing stationary-point localization. When
  `α = 0` (even with `d ≠ 0` and `w_* ≠ 0`), uniqueness of normal-equation solutions and
  `w = w_0[m; d]` fail (`normInv_zero_alpha_false` in `NormalEquations.lean`), and noise-free
  inverse-problem sufficiency fails (`ipnonoisesuf_zero_alpha_false` in `NoiseFree.lean`). Repaired
  with `0 < alpha`.
- **Boundary case `|m - m_*| = λ / r` in the noise-free stationary-point localization theorem (Section 5a)**:
  Its proof invokes the noise-free ramp gradient lower bound alone, which yields
  `|m - m_*| ≤ λ / r` rather than strict inequality; `abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero`
  (`NoiseFree.lean`) settles the boundary via a.e. strict positivity on `[-λ, λ]`.
- **Typographical slips**:
  - Section 2 (zero-inclusion support condition): prints `[-\lambda_{\rm max}, -\lambda_{\rm max}]`
    for `[-\lambda_{\rm max}, \lambda_{\rm max}]`
    (`Icc_neg_lamMax_subset_shift_of_fullRecordCondition`, `Setup.lean`).
  - Section 4a (proof of normal-operator coercivity): prints `min{(4πr)², ...}` for
    `min{(4πr)⁻², ...}` (`coercive_normalOp`, `NormalEquations.lean`).
  - Section 4a (explicit penalty integral): prints `p[m, w_α[m, d]; d]` for `g[w_α[m; d]; d]`
    (`extPenalty_normalSol_eq`, `NormalEquations.lean`).
  - Section 5a (noise-free ramp gradient formula): omits `r` inside `w_*(t + (m - m_*) r)²`,
    printing `w_*(t + (m - m_*))²` (formalized in `gradfinal_ramp_eq`, `NoiseFree.lean`).
  - Section 5b (noisy inverse-problem sufficiency): prints `(8πrαλ)² / (1 + (8πrαλ)²)` in the
    residual bound, whereas the tighter bound `(4πrαλ)² / (1 + (4πrαλ)²)` suffices
    (`isInverseProblemSolution_of_abs_sub_le`, `NoisySolution.lean`).
  - Appendix (commutator derivation): omits `"m ↦ F[m] w is"` before `"differentiable"`; writes
    `D(F[m] w_α[m; d]) δm` instead of `(DF[m] δm) w_α[m; d]` (the `F[m](Dw_α δm)` term cancels via
    the normal equation, proved explicitly in `deriv_vpmObj_eq_commutator_of_w1p0`); and specializes
    `A^T A` to `t²` whereas the general derivative formula holds for general `a`
    (`commutator_normalSol_eq_dexpjgen`, `Appendix.lean`).
