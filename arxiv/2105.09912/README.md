# Formalization of arXiv:2105.09912v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section documents five statement discrepancies encountered in the compiled source of `arXiv:2105.09912v1` (`main.tex`), together with compiling Lean 4 counterexamples on genuine carriers and the corresponding sharp amended statements. None of these items alters the main structural theorems of the paper (Theorem II.2, Corollary II.3, or Theorem III.5).

### 1. Small-Gain Diagonal Certificate for Non-Identity `Δ` (Section II)

- **Source location**: `main.tex`, Section II (line 690, `arXiv:2105.09912v1`).
- **Note**: The introductory small-gain remark states that `‖Δ⁻¹ S‖₂ < 1` implies `A = -Δ + S` is diagonally stable with certificate `D = I_N`. In general, `‖Δ⁻¹ S‖₂ < 1` certifies diagonal stability of the rescaled matrix `A_I = Δ⁻¹ A = -I_N + Δ⁻¹ S` with `D_I = I_N`, which lifts via diagonal scaling to the certificate `D = Δ⁻¹` for `A = -Δ + S` rather than `D = I_N` (the two coincide when `Δ = I_N`).
- **Counterexample**: `Papers.arxiv_2105_09912.smallGain_identity_certificate_counterexample` (`Papers/arxiv_2105_09912/RankOneDiagonalStability.lean`) takes `N = 2`, `Δ = diag(1, 100)`, and `S = ![![0, 0], ![50, 0]]`, for which `‖Δ⁻¹ S‖₂ = 1 / 2 < 1` and `D = Δ⁻¹` certifies diagonal stability, yet `vᵀ (I_2 A) v = 300 > 0` at `v = (10, 1)` so `D = I_2` is not a valid certificate.
- **Formalized statement**: `Papers.arxiv_2105_09912.isDiagonallyStableWith_neg_diagonal_add_of_l2_opNorm_lt_one` proves that `‖Δ⁻¹ S‖₂ < 1` implies `A = -Δ + S` is diagonally stable with certificate `D = Δ⁻¹` (and `D = I_N` when `Δ = I_N`, proved in `isDiagonallyStableWith_neg_one_add_of_l2_opNorm_lt_one`).

### 2. Strict Positivity of AGC Participation Factors (Sections III-C–III-D)

- **Source location**: `main.tex`, Section III-C (lines 1309–1312) and Section III-D (proof of Theorem III.5, lines 1522–1526, `arXiv:2105.09912v1`).
- **Note**: Section III-C introduces the participation factors `{α_{k,i}}_{i ∈ 𝒢_k^{AGC}}` as nonnegative (`α_{k,i} ≥ 0`) with `∑_{i ∈ 𝒢_k^{AGC}} α_{k,i} = 1`. However, the equilibrium argument in Section III-D divides by `α_{k,i}` to form the preimage interval `𝒫_k` and asserts `image(φ_k) = closure(𝒞_k)` where `𝒞_k` sums capacities over all `i ∈ 𝒢_k^{AGC}`. If a participating generator has `α_{k,i} = 0`, its set-point remains frozen at `u⋆_{k,i}`, so its capacity contributes to `𝒞_k` without contributing to `image(φ_k)`, and a strictly feasible disturbance `ΔP_k^L ∈ 𝒞_k` can fail to admit any equilibrium.
- **Counterexample**: `Papers.arxiv_2105_09912.agc_zero_participation_no_equilibrium_counterexample` (`Papers/arxiv_2105_09912/AGCModel.lean`) takes `N = 1`, two participating generators with `[-1, 1]` bounds and `u⋆ = (0, 0)`, nonnegative normalized participation factors `α = (1, 0)`, and disturbance `ΔP_0^L = 3 / 2 ∈ (-2, 2) = 𝒞_0`, proving `φ_0(η) ≠ 3 / 2` for all `η ∈ ℝ`.
- **Formalized statement**: Assuming strict positivity `α_{k,i} > 0` for participating generators `i ∈ 𝒢_k^{AGC}` (non-participating generators belong to `𝒢_k \ 𝒢_k^{AGC}`), `Papers.arxiv_2105_09912.agcAreaResponse_mem_Ioo_iff`, `existsUnique_agcAreaResponse_eq`, `existsUnique_agcReduced_equilibrium`, and `agc_closedLoop_stability` hold as stated.

### 3. Uniform Proportional Bias Stability Margin Bound (Section III-E2)

- **Source location**: `main.tex`, Section III-E2 (line 1606, `arXiv:2105.09912v1`).
- **Note**: For `Q = β diag(1 / β_k) - (1 - κ) 𝟏 𝟏ᵀ` under uniform proportional bias tuning `b_k = κ β_k` (`κ > 0`), the text states `λ_min(Q) ≥ (β / min_k β_k) · min{κ, 1}`. Since `min_k (β / β_k) = β / max_k β_k`, the denominator is `max_k β_k` rather than `min_k β_k`.
- **Counterexample**: `Papers.arxiv_2105_09912.agcUniform_min_beta_bound_counterexample` (`Papers/arxiv_2105_09912/AGCPerformanceMargin.lean`) takes `N = 2`, `βv = (1, 3)` (`β = 4`, `min_k β_k = 1`), and `κ = 2`, where `(β / min_k β_k) · min(κ, 1) = 4` whereas `λ_min(Q) ≤ 7 / 3 < 4`.
- **Formalized statement**: `Papers.arxiv_2105_09912.agcUniform_lyapunovMatrix_min_eigenvalue_ge` proves the sharp bound `λ_min(Q) ≥ (β / max_k β_k) · min(κ, 1)`, preserving the qualitative conclusion that underbiasing (`κ < 1`) degrades the guaranteed stability margin while overbiasing (`κ > 1`) does not.

### 4. LTI Sign and Missing `τ' s` Factor in Intermediate Sensitivity Matrix Display (Section III-E3)

- **Source location**: `main.tex`, Section III-E3 (Eq. (42), lines 1627–1642, `arXiv:2105.09912v1`).
- **Note**: Eq. (42) writes `η̇ = -(1 / τ') ℬ (η - ΔP^L)` and `ACE = ℬ (η - ΔP^L)` with opposite sign to Eq. (37) (where `ℬ = -I_N + β⁻¹ (βv - b) 𝟏ᵀ` is Hurwitz and `τ' η̇ = ℬ (η - ΔP^L)`, `ACE = -ℬ (η - ΔP^L)`). Furthermore, the intermediate display `S_{ij}(s) = -e_iᵀ (τ' s I_N - ℬ)⁻¹ ℬ e_j` omits a leading factor `τ' s` relative to the closed-form rational expression on line 1640 (`- (τ' s / (τ' s + 1)) [δ_{ij} - β⁻¹ (β_i - b_i) (τ' s / (τ' s + α))]`), which vanishes at `s = 0` whereas `-e_iᵀ (τ' s I_N - ℬ)⁻¹ ℬ e_j` equals `δ_{ij}` at `s = 0`.
- **Counterexample**: `Papers.arxiv_2105_09912.agcSensitivity_literal_display_discrepancy` (`Papers/arxiv_2105_09912/AGCSensitivity.lean`) evaluates both expressions on `N = 2`, `βv = (1, 1)`, `b = (1, 1)`, `τ' = 1`, showing `-e_0ᵀ (0 · I - ℬ)⁻¹ ℬ e_0 = 1` at `s = 0` (whereas the closed form vanishes at `s = 0`) and `-e_0ᵀ (j I - ℬ)⁻¹ ℬ e_0 = (j + 1)⁻¹ ≠ -j / (j + 1)` at `s = j`.
- **Formalized statement**: `Papers.arxiv_2105_09912.agcSensitivity_transfer_apply` proves that for the consistent Hurwitz sign convention `τ' η̇ = ℬ (η - ΔP^L)`, `ACE = -ℬ (η - ΔP^L)`, the exact transfer matrix is `S(s) = (τ' s) (τ' s I_N - ℬ)⁻¹ ℬ` (equivalently `-ℬ + ℬ (τ' s I_N - ℬ)⁻¹ ℬ`), whose `(i, j)` entry equals the closed-form formula on line 1640 identically for all `s ∈ ℂ` with `τ' s + 1 ≠ 0` and `τ' s + α ≠ 0`.

### 5. `H_∞` Peak Sensitivity of `S_{ii}` in Strongly Underbiased Regimes (Section III-E3)

- **Source location**: `main.tex`, Section III-E3 (Eq. (43), lines 1644–1646, `arXiv:2105.09912v1`).
- **Note**: Eq. (43) states unconditionally that `‖S_{ii}‖_{H_∞} = sup_{ω ∈ ℝ} |S_{ii}(j ω)| = |1 - β⁻¹ (β_i - b_i)|`. The quantity `c_i = 1 - β⁻¹ (β_i - b_i) > 0` is always the exact high-frequency limit `lim_{ω → +∞} |S_{ii}(j ω)|` (`agcSensitivity_diag_tendsto_highFreq`), and equals the `H_∞` norm whenever `α² ≤ c_i² (1 + α²)` (where `α = (∑_k b_k) / β`), which holds automatically for every overbiased or ideally tuned area (`b_i ≥ β_i`). However, when an area is strongly underbiased relative to the aggregate bias (`c_i² (1 + α²) < α²`), `|S_{ii}(j ω)|` exhibits a strict finite-frequency resonance peak exceeding `c_i`.
- **Counterexample**: `Papers.arxiv_2105_09912.agcSensitivity_hInf_counterexample` (`Papers/arxiv_2105_09912/AGCSensitivity.lean`) takes `N = 2`, `βv = (1, 3)`, `b = (7 / 2, 1 / 2)`, `τ' = 1`, and area `i = 1`, where `c_1 = 3 / 8` and `α = 1`, proving at `ω = 1` that `|S_{11}(j)|² = 73 / 256 > 9 / 64 = (3 / 8)²` and hence `3 / 8 < ‖S_{11}‖_{H_∞}` (in fact the exact peak is `‖S_{11}‖_{H_∞} = 4 / √55`, attained at `ω_* = √(32 / 23)`).
- **Formalized statement**: `Papers.arxiv_2105_09912.agcSensitivity_diag_iSup_eq_highFreq_iff` proves `⨆ ω : ℝ, ‖S_{ii}(j ω)‖ = c_i ↔ α² ≤ c_i² (1 + α²)`, `agcSensitivity_diag_iSup_eq_highFreq_of_overbiased` verifies this unconditionally for `b_i ≥ β_i`, and `agcSensitivity_diag_iSup_eq_peak` computes the exact global resonant peak when `c_i² (1 + α²) < α²`.

## Source & Attribution

- **Title**: *Diagonal Stability of Systems with Rank-1 Interconnections and Application to Automatic Generation Control in Power Systems*
- **Author(s)**: John W. Simpson-Porco, Nima Monshizadeh
- **Copyright**: Copyright © 2021 John W. Simpson-Porco, Nima Monshizadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09912 (`arXiv:2105.09912v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formalizable mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and analytical remarks in the compiled LaTeX source (`main.tex`, `arXiv:2105.09912v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture assumptions.

Five statement discrepancies identified in the source preprint are documented with compiling counterexamples on genuine carriers and sharp amended theorems in [Formalization Notes](#formalization-notes).

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2105_09912` across the six modules under `Papers/arxiv_2105_09912/`:

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2105_09912/RankOneDiagonalStability.lean` | Section I, Section II (through Corollary II.3), Appendix A | Output-strictly passive gather-and-broadcast composite Lyapunov dissipation, Hurwitz stability of `-I + x yᵀ`, rank-one operator norm and small-gain criteria (plus `D = I_N` counterexample), Example II.1, Theorem II.2 (necessary and sufficient rank-1 diagonal stability), Corollary II.3 (explicit certificate `d_i = y_i / |x_i|` and quantitative Loewner margin), and Appendix A (Lemma A.1, Lemma A.2 via `PaperLib.Analysis.Matrix.DiagonalStability`). |
| `Papers/arxiv_2105_09912/RankOneRobustnessSVD.lean` | Section II (Eq. (17), Example II.4, Remark II.5) | Higher-rank additive perturbation robustness bounds, the `5 × 5` numerical example (`|a| < 0.1278`) certified via a rational sum-of-squares operator-norm bound, Eckart–Young rank-one remainder norm `‖S - σ₁ u₁ v₁ᵀ‖₂ = σ₂`, SVD dominant-mode diagonal stability criteria, and Perron–Frobenius strict dominance and positivity for irreducible Gram matrices `Sᵀ S` / `S Sᵀ`. |
| `Papers/arxiv_2105_09912/AGCModel.lean` | Sections III-B–III-C and Section III-D (reduced dynamics) | Interconnected power system steady-state area balance, Lemma III.4 (steady-state zeroing of ACE), steady-state frequency/interchange/ACE formulas, diagonal stability of the reduced AGC matrix `ℬ`, saturation map `φ_k` and exact preimage `𝒫_k`, unique equilibrium under strict local feasibility, participation-factor positivity counterexample, Popov Lyapunov function `V`, quadratic/gradient bounds, `τ`-independent Popov decrease, and local exponential stability of the reduced AGC ODE. |
| `Papers/arxiv_2105_09912/AGCStability.lean` | Section III-D (Theorem III.5) | Closed-loop singular perturbation stability with saturated AGC (`agc_closedLoop_stability`) for arbitrary heterogeneous slow time constants `τ_k ≥ τ⋆`, yielding a unique locally exponentially stable equilibrium `(x̄, η̄) ∈ X × ℝ^N` and `ACE_k(t) → 0`, together with a concrete two-area, three-state AC swing-equation witness (`agc_twoArea_swing_witness`) exhibiting non-AGC generation, active saturation, heterogeneous FRCs, and mixed overbiased/underbiased tuning. |
| `Papers/arxiv_2105_09912/AGCPerformanceMargin.lean` | Sections III-E1–III-E2 | Ideal bias tuning decoupling (`b_k = β_k`), uniform proportional bias tuning (`b_k = κ β_k`), exact Lyapunov matrix identities, spectrum `{1, κ}`, counterexample to the literal `β / min_k β_k` lower bound, and sharp repaired stability-margin bound `λ_min(Q) ≥ (β / max_k β_k) min(κ, 1)`. |
| `Papers/arxiv_2105_09912/AGCSensitivity.lean` | Section III-E3 | Linearized equal-time-constant ACE disturbance sensitivity transfer matrix `S(s)`, Sherman–Morrison closed form, witness for the omitted `τ' s` factor in the intermediate matrix display, high-frequency limit `c_i = 1 - (β_i - b_i)/β`, underbiased `H_∞` counterexample, and complete necessary-and-sufficient `H_∞` resonance dichotomy. |

### Supporting Reusable Library Modules

- `PaperLib/Analysis/Matrix/DiagonalStability.lean`: general theory of matrix diagonal stability on finite index types (symmetry, quadratic forms, invariance under transposition, positive two-sided diagonal scaling, reindexing, permutation conjugation, principal submatrix inheritance, Hurwitz implication, and upper/lower block-triangular equivalences covering Appendix A Lemmas A.1–A.2).
- `PaperLib/Analysis/ODE/LocalSingularPerturbation.lean`: converse Hurwitz stability from local exponential decay, frozen-Jacobian boundary-layer quadratic Lyapunov construction, and Khalil Lemma 11.4 local composite-Lyapunov singular perturbation stability (including piecewise-smooth right-derivative quasi-steady-state manifolds for saturated control laws).
