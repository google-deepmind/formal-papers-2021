module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi
   Wang, "Ergodic Rate Analysis of Reconfigurable Intelligent Surface-Aided Massive MIMO Systems
   with ZF Detectors", arXiv:2107.07925 (v2), https://arxiv.org/abs/2107.07925. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
public import Papers.arxiv_2107_07925.AsymptoticScaling

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Statistical Rate Analysis via Complex Matrix-Normal and Wishart Laws

Formalization of Section III (Eqs. (11)–(22)) of Zhi, Pan, Ren, and Wang (`arXiv:2107.07925v2`):
column-wise proper complex Gaussian laws of the cascaded Rician channel and Rayleigh direct
channel, convolution of independent proper complex Gaussian vectors, matrix-normal and Kronecker
vectorized laws of the aggregated channel `Q`, exact complex noncentral Wishart distribution and
first-order moment of `Qᴴ * Q`, first-order moment matching with the virtual central Wishart law,
exact central Wishart inverse first moment, and substitution into Jensen's inequality to derive the
closed-form ergodic achievable rate lower bound.

## Main declarations

* `Papers.arxiv_2107_07925.aggregatedChannelQ_star_row`: column expansion of `Qᴴ` (Eq. (11)).
* `Papers.arxiv_2107_07925.hasLaw_tildec_and_iIndepFun`,
  `Papers.arxiv_2107_07925.hasLaw_tilded_and_iIndepFun`: standard proper complex Gaussian laws
  and mutual independence of the columns `c̃_m` of `H̃₂ᴴ` and `d̃_m` of `D̃ᴴ` (Eq. (12)).
* `Papers.arxiv_2107_07925.hasLaw_cascadedColumn`,
  `Papers.arxiv_2107_07925.hasLaw_directColumn`: proper complex Gaussian laws of the transformed
  cascaded and direct column terms (Eqs. (13)–(14)).
* `Papers.arxiv_2107_07925.hasLaw_add_properComplexGaussianMeasure`,
  `Papers.arxiv_2107_07925.hasLaw_aggregatedColumn`: convolution of independent proper complex
  Gaussian vectors and the distribution `q_m ~ 𝒞𝒩(√(β δ / (δ + 1)) H₁ᴴ Φᴴ c̄_m, Σ₀)` of the `m`-th
  column of `Qᴴ` (Eq. (15)).
* `Papers.arxiv_2107_07925.hasLaw_aggregatedChannelQ`,
  `Papers.arxiv_2107_07925.hasLaw_aggregatedColumn_and_iIndepFun`,
  `Papers.arxiv_2107_07925.hasLaw_vec_conjTranspose_aggregatedChannelQ`,
  `Papers.arxiv_2107_07925.integral_vec_conjTranspose_aggregatedChannelQ`,
  `Papers.arxiv_2107_07925.cov_vec_conjTranspose_aggregatedChannelQ`: matrix-normal law of `Q`,
  mutual independence of `{q_m}_{m=1}^M`, and vectorized mean and Kronecker covariance of
  `vec(Qᴴ)` (Eqs. (15)–(17)).
* `Papers.arxiv_2107_07925.hasLaw_conjTranspose_mul_aggregatedChannelQ`,
  `Papers.arxiv_2107_07925.integral_conjTranspose_mul_aggregatedChannelQ`,
  `Papers.arxiv_2107_07925.integral_noncentralWishart_losChannelH2Bar`: noncentral Wishart law
  and exact first-order moment `𝔼[Qᴴ Q] = M • effectiveWishartScale β δ H₁ Φ aN γ` under the
  rank-one LoS identity `H̄₂ᴴ H̄₂ = M • (a_N a_Nᴴ)` (Eqs. (18)–(19)).
* `Papers.arxiv_2107_07925.integral_noncentralWishart_eq_integral_centralWishart`,
  `Papers.arxiv_2107_07925.integral_inv_centralWishart_effectiveWishartScale`,
  `Papers.arxiv_2107_07925.integral_inv_diag_re_centralWishart_effectiveWishartScale`:
  first-order moment matching with the virtual central Wishart law and exact inverse expectation
  `𝔼_CW[W⁻¹] = (M - K)⁻¹ • Σ_eff⁻¹` for `K < M` (Eqs. (20)–(21)).
* `Papers.arxiv_2107_07925.closedFormRateLowerBound_eq_jensen_centralWishart`,
  `Papers.arxiv_2107_07925.closedFormRateLowerBound_le_ergodicRate_of_centralWishart_inv`:
  derivation of the closed-form ergodic rate lower bound `R_k ≥ closedFormRateLowerBound` by
  combining Jensen's inequality with the central Wishart inverse expectation (Eq. (22)).

## Source correspondence

* `IRS_ZF.tex` (`arXiv:2107.07925v2`), Section III:
  * Eqs. (11)–(14): `aggregatedChannelQ_star_row`, `hasLaw_tildec_and_iIndepFun`,
    `hasLaw_tilded_and_iIndepFun`, `hasLaw_cascadedColumn`, `hasLaw_directColumn`.
  * Eqs. (15)–(17): `hasLaw_add_properComplexGaussianMeasure`, `hasLaw_aggregatedColumn`,
    `hasLaw_aggregatedChannelQ`, `hasLaw_aggregatedColumn_and_iIndepFun`,
    `hasLaw_vec_conjTranspose_aggregatedChannelQ`,
    `integral_vec_conjTranspose_aggregatedChannelQ`,
    `cov_vec_conjTranspose_aggregatedChannelQ`.
  * Eqs. (18)–(22):
    `hasLaw_conjTranspose_mul_aggregatedChannelQ`,
    `integral_conjTranspose_mul_aggregatedChannelQ`,
    `integral_noncentralWishart_losChannelH2Bar`,
    `integral_noncentralWishart_eq_integral_centralWishart`,
    `integral_inv_centralWishart_effectiveWishartScale`,
    `integral_inv_diag_re_centralWishart_effectiveWishartScale`,
    `closedFormRateLowerBound_eq_jensen_centralWishart`,
    `closedFormRateLowerBound_le_ergodicRate_of_centralWishart_inv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2107_07925

/-! ### Column-Wise Decomposition and Proper Complex Gaussian Laws (Eqs. (11)–(15)) -/

/-- Column-wise expansion of `Qᴴ` (Eq. (11)): for each BS antenna index `m : Fin M`, the `m`-th
column `q_m = star (Q m)` of `Qᴴ` decomposes into the LoS cascaded mean term, the NLoS cascaded
Rayleigh term, and the direct-link Rayleigh term. -/
theorem aggregatedChannelQ_star_row {M N K : ℕ} (β δ : ℝ)
    (Hbar2 Htilde2 : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Dtilde : Matrix (Fin M) (Fin K) ℂ)
    (γ : Fin K → ℝ) (m : Fin M) :
    star (aggregatedChannelQ
      (cascadedChannelG (ricianChannelH2 β δ Hbar2 Htilde2) Φ H1)
      (directChannelD Dtilde γ) m) =
      ((√(β * δ / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ star (Hbar2 m)) +
        (√(β / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ star (Htilde2 m))) +
        directPathLossMatrix γ *ᵥ star (Dtilde m) := by
  ext k
  have hmat := congrFun (congrFun
    (aggregatedChannelQ_conjTranspose β δ Hbar2 Htilde2 Φ H1 Dtilde γ) k) m
  simpa only [Matrix.conjTranspose_apply, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    add_assoc] using hmat

private lemma iIndepFun_star_row_of_hasLaw {M K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : Matrix (Fin M) (Fin K) ℂ} {Sigma : Matrix (Fin K) (Fin K) ℂ}
    {X : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hX : HasLaw X (complexGaussianMatrix M K m Sigma) P) :
    iIndepFun (fun (r : Fin M) ω ↦ star (X ω r)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hrow (r : Fin M) : HasLaw (fun ω ↦ star (X ω r))
      (properComplexGaussianMeasure (star (m r)) Sigma) P :=
    (hasLaw_star_row_complexGaussianMatrix M K m Sigma r).fun_comp hX
  have hmeas : ∀ r : Fin M, AEMeasurable (fun ω ↦ star (X ω r)) P :=
    fun r ↦ (hrow r).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
  simp_rw [(hrow _).map_eq]
  have hrows : Measurable (fun A : Matrix (Fin M) (Fin K) ℂ ↦ fun r : Fin M ↦ star (A r)) :=
    Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦
      continuous_star.measurable.comp Matrix.measurable_apply
  have hcomp : (fun ω (r : Fin M) ↦ star (X ω r)) =
      (fun A : Matrix (Fin M) (Fin K) ℂ ↦ fun r : Fin M ↦ star (A r)) ∘ X := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (hX.map_eq ▸ hrows.aemeasurable)
    hX.aemeasurable, hX.map_eq, map_star_rows_complexGaussianMatrix]

/-- Under `H̃₂ ~ stdComplexGaussianMatrix M N`, the columns `c̃_m = star (H̃₂ m)` of `H̃₂ᴴ` are
mutually independent standard proper complex Gaussian vectors `c̃_m ~ 𝒞𝒩(0, I_N)` (Eq. (12)). -/
theorem hasLaw_tildec_and_iIndepFun {M N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Htilde2 : Ω → Matrix (Fin M) (Fin N) ℂ}
    (hHtilde2 : HasLaw Htilde2 (stdComplexGaussianMatrix M N) P) :
    (∀ m : Fin M, HasLaw (fun ω ↦ star (Htilde2 ω m))
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) P) ∧
    iIndepFun (fun (m : Fin M) ω ↦ star (Htilde2 ω m)) P := by
  rw [stdComplexGaussianMatrix_def] at hHtilde2
  refine ⟨fun m ↦ ?_, iIndepFun_star_row_of_hasLaw hHtilde2⟩
  have h := (hasLaw_star_row_complexGaussianMatrix M N 0 1 m).fun_comp hHtilde2
  have h0 : star ((0 : Matrix (Fin M) (Fin N) ℂ) m) = (0 : Fin N → ℂ) := by
    ext n; simp
  rwa [h0] at h

/-- Under `D̃ ~ stdComplexGaussianMatrix M K`, the columns `d̃_m = star (D̃ m)` of `D̃ᴴ` are
mutually independent standard proper complex Gaussian vectors `d̃_m ~ 𝒞𝒩(0, I_K)` (Eq. (12)). -/
theorem hasLaw_tilded_and_iIndepFun {M K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Dtilde : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hDtilde : HasLaw Dtilde (stdComplexGaussianMatrix M K) P) :
    (∀ m : Fin M, HasLaw (fun ω ↦ star (Dtilde ω m))
      (properComplexGaussianMeasure (0 : Fin K → ℂ) 1) P) ∧
    iIndepFun (fun (m : Fin M) ω ↦ star (Dtilde ω m)) P :=
  hasLaw_tildec_and_iIndepFun hDtilde

private lemma cascadedColumn_cov_eq {N K : ℕ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) {Φ : Matrix (Fin N) (Fin N) ℂ} (hΦ : Φᴴ * Φ = 1) :
    ((√(β / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ)) * (1 : Matrix (Fin N) (Fin N) ℂ) *
        ((√(β / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ))ᴴ =
      ((β / (δ + 1) : ℝ) : ℂ) • (H1ᴴ * H1) := by
  have hratio : 0 ≤ β / (δ + 1) := div_nonneg hβ (by linarith)
  have hsq : (√(β / (δ + 1)) : ℂ) * (√(β / (δ + 1)) : ℂ) = ((β / (δ + 1) : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hratio
  have hgram : (H1ᴴ * Φᴴ) * (H1ᴴ * Φᴴ)ᴴ = H1ᴴ * H1 := by
    calc (H1ᴴ * Φᴴ) * (H1ᴴ * Φᴴ)ᴴ
        = H1ᴴ * (Φᴴ * Φ) * H1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = H1ᴴ * H1 := by rw [hΦ, Matrix.mul_one]
  rw [Matrix.mul_one, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, hgram]

/-- Linear transformation of the standard complex Gaussian column `c̃_m ~ 𝒞𝒩(0, I_N)` yields the
cascaded column distribution
`√(β δ / (δ + 1)) H₁ᴴ Φᴴ c̄_m + √(β / (δ + 1)) H₁ᴴ Φᴴ c̃_m`
`~ 𝒞𝒩(√(β δ / (δ + 1)) H₁ᴴ Φᴴ c̄_m, (β / (δ + 1)) H₁ᴴ H₁)`
when `Φᴴ * Φ = 1`, `0 ≤ β`, and `0 ≤ δ` (Eq. (13)). -/
theorem hasLaw_cascadedColumn {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    {Φ : Matrix (Fin N) (Fin N) ℂ} (hΦ : Φᴴ * Φ = 1) (cbar_m : Fin N → ℂ)
    {ctilde_m : Ω → Fin N → ℂ}
    (hctilde : HasLaw ctilde_m (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) P) :
    HasLaw
      (fun ω ↦ (√(β * δ / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ cbar_m) +
        (√(β / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ ctilde_m ω))
      (properComplexGaussianMeasure
        ((√(β * δ / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ cbar_m))
        (((β / (δ + 1) : ℝ) : ℂ) • (H1ᴴ * H1))) P := by
  let L : Matrix (Fin K) (Fin N) ℂ := (√(β / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ)
  let c : Fin K → ℂ := (√(β * δ / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ cbar_m)
  have haff := hctilde.affine_properComplexGaussianMeasure Matrix.PosDef.one.posSemidef L c
  rw [Matrix.mulVec_zero, zero_add, cascadedColumn_cov_eq hβ hδ H1 hΦ] at haff
  have hfun : (fun ω ↦ L *ᵥ ctilde_m ω + c) =
      fun ω ↦ c + (√(β / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ ctilde_m ω) := by
    funext ω; simp [L, Matrix.smul_mulVec, add_comm]
  rwa [hfun] at haff

/-- Linear transformation of the standard complex Gaussian column `d̃_m ~ 𝒞𝒩(0, I_K)` by
`Ω_d^{1/2}` yields `Ω_d^{1/2} d̃_m ~ 𝒞𝒩(0, Ω_d)` when `∀ k, 0 ≤ γ k` (Eq. (14)). -/
theorem hasLaw_directColumn {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) {dtilde_m : Ω → Fin K → ℂ}
    (hdtilde : HasLaw dtilde_m (properComplexGaussianMeasure (0 : Fin K → ℂ) 1) P) :
    HasLaw (fun ω ↦ directPathLossMatrix γ *ᵥ dtilde_m ω)
      (properComplexGaussianMeasure (0 : Fin K → ℂ) (directPathLossCov γ)) P := by
  have hcov : directPathLossMatrix γ * (1 : Matrix (Fin K) (Fin K) ℂ) *
      (directPathLossMatrix γ)ᴴ = directPathLossCov γ := by
    simpa only [Matrix.mul_one, (isHermitian_directPathLossMatrix γ).eq] using
      directPathLossMatrix_conjTranspose_mul_self hγ
  have haff := hdtilde.affine_properComplexGaussianMeasure Matrix.PosDef.one.posSemidef
    (directPathLossMatrix γ) 0
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  simpa only [add_zero] using haff

/-- The sum of two independent proper complex Gaussian random vectors `X ~ 𝒞𝒩(m₁, C₁)` and
`Y ~ 𝒞𝒩(m₂, C₂)` with positive-semidefinite covariances `C₁, C₂` has law
`X + Y ~ 𝒞𝒩(m₁ + m₂, C₁ + C₂)`. -/
theorem hasLaw_add_properComplexGaussianMeasure {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ι → ℂ} {m₁ m₂ : ι → ℂ}
    {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef)
    (hX : HasLaw X (properComplexGaussianMeasure m₁ C₁) P)
    (hY : HasLaw Y (properComplexGaussianMeasure m₂ C₂) P)
    (hindep : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω + Y ω) (properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂)) P := by
  let e := complexToRealEuclidean ι
  have hX_real : HasLaw (fun ω ↦ e (X ω))
      (multivariateGaussian (e m₁) (complexGaussianRealCovariance C₁)) P :=
    hX.complexToRealEuclidean_properComplexGaussianMeasure
  have hY_real : HasLaw (fun ω ↦ e (Y ω))
      (multivariateGaussian (e m₂) (complexGaussianRealCovariance C₂)) P :=
    hY.complexToRealEuclidean_properComplexGaussianMeasure
  have hindep_real : IndepFun (fun ω ↦ e (X ω)) (fun ω ↦ e (Y ω)) P :=
    hindep.comp e.continuous.measurable e.continuous.measurable
  have hcov_add : complexGaussianRealCovariance C₁ + complexGaussianRealCovariance C₂ =
      complexGaussianRealCovariance (C₁ + C₂) := by
    simp [complexGaussianRealCovariance_def, Matrix.realify_add, smul_add]
  have hsum_real := hindep_real.hasLaw_fun_add hX_real hY_real
  rw [multivariateGaussian_conv_multivariateGaussian (e m₁) (e m₂)
    ((posSemidef_complexGaussianRealCovariance_iff C₁).mpr hC₁)
    ((posSemidef_complexGaussianRealCovariance_iff C₂).mpr hC₂),
    ← map_add, hcov_add] at hsum_real
  have hsymm : HasLaw e.symm (properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂))
      (multivariateGaussian (e (m₁ + m₂)) (complexGaussianRealCovariance (C₁ + C₂))) :=
    ⟨e.symm.continuous.measurable.aemeasurable, (properComplexGaussianMeasure_def _ _).symm⟩
  have hcomp := hsymm.fun_comp hsum_real
  have hfun : (fun ω ↦ e.symm (e (X ω) + e (Y ω))) = fun ω ↦ X ω + Y ω := by
    funext ω; simp [← map_add, e.symm_apply_apply]
  rwa [hfun] at hcomp

/-- Distribution of the `m`-th column `q_m` of `Qᴴ` (Eq. (15)): when `c̃_m ~ 𝒞𝒩(0, I_N)` and
`d̃_m ~ 𝒞𝒩(0, I_K)` are independent, `Φᴴ * Φ = 1`, `0 ≤ β`, `0 ≤ δ`, and `∀ k, 0 ≤ γ k`, the sum
`q_m = √(β δ / (δ + 1)) H₁ᴴ Φᴴ c̄_m + √(β / (δ + 1)) H₁ᴴ Φᴴ c̃_m + Ω_d^{1/2} d̃_m` has law
`𝒞𝒩(√(β δ / (δ + 1)) H₁ᴴ Φᴴ c̄_m, aggregatedChannelCov β δ H1 γ)`. -/
theorem hasLaw_aggregatedColumn {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    {Φ : Matrix (Fin N) (Fin N) ℂ} (hΦ : Φᴴ * Φ = 1)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (cbar_m : Fin N → ℂ)
    {ctilde_m : Ω → Fin N → ℂ} {dtilde_m : Ω → Fin K → ℂ}
    (hctilde : HasLaw ctilde_m (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) P)
    (hdtilde : HasLaw dtilde_m (properComplexGaussianMeasure (0 : Fin K → ℂ) 1) P)
    (hindep : IndepFun ctilde_m dtilde_m P) :
    HasLaw
      (fun ω ↦ ((√(β * δ / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ cbar_m) +
        (√(β / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ ctilde_m ω)) +
        directPathLossMatrix γ *ᵥ dtilde_m ω)
      (properComplexGaussianMeasure
        ((√(β * δ / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ cbar_m))
        (aggregatedChannelCov β δ H1 γ)) P := by
  have hC₁ : (((β / (δ + 1) : ℝ) : ℂ) • (H1ᴴ * H1)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self H1).smul
      (Complex.zero_le_real.mpr (div_nonneg hβ (by linarith)))
  have hC₂ : (directPathLossCov γ).PosSemidef := posSemidef_directPathLossCov hγ
  have hmeas_c : Measurable
      (fun z : Fin N → ℂ ↦ (√(β * δ / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ cbar_m) +
        (√(β / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ z)) := by
    refine Measurable.of_eval fun k ↦ measurable_const.add ?_
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun n _ ↦
      measurable_const.mul (measurable_pi_apply n))
  have hmeas_d : Measurable (fun z : Fin K → ℂ ↦ directPathLossMatrix γ *ᵥ z) := by
    refine Measurable.of_eval fun k ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)
  have hsum := hasLaw_add_properComplexGaussianMeasure hC₁ hC₂
    (hasLaw_cascadedColumn hβ hδ H1 hΦ cbar_m hctilde)
    (hasLaw_directColumn hγ hdtilde)
    (hindep.comp hmeas_c hmeas_d)
  simpa only [add_zero, aggregatedChannelCov_def] using hsum

/-! ### Matrix-Normal and Vectorized Laws of the Aggregated Channel `Q` (Eqs. (16)–(17)) -/

@[local fun_prop] private lemma measurable_vecConjInv (M K : ℕ) :
    Measurable (fun v : Fin M × Fin K → ℂ ↦ Matrix.of fun r c ↦ star (v (r, c))) :=
  Measurable.of_eval_matrix _ fun r c ↦
    continuous_star.measurable.comp (measurable_pi_apply (r, c))

@[local fun_prop] private lemma measurable_vecConj (M K : ℕ) :
    Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec) :=
  Measurable.of_eval fun ⟨_, _⟩ ↦ continuous_star.measurable.comp Matrix.measurable_apply

@[local fun_prop] private lemma measurable_mul_right {M N K : ℕ}
    (R : Matrix (Fin N) (Fin K) ℂ) :
    Measurable (fun X : Matrix (Fin M) (Fin N) ℂ ↦ X * R) :=
  Measurable.of_eval_matrix _ fun r c ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      Matrix.measurable_apply.mul_const _

private lemma vecConjInv_vecConj {M K : ℕ} (X : Matrix (Fin M) (Fin K) ℂ) :
    (Matrix.of fun r c ↦ star ((Xᴴ).vec (r, c))) = X := by
  ext r c; simp

private lemma hasLaw_complexGaussianMatrix_of_vec_conjTranspose {M K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix (Fin M) (Fin K) ℂ}
    {m : Matrix (Fin M) (Fin K) ℂ} {Sigma : Matrix (Fin K) (Fin K) ℂ}
    (hSigma : Sigma.PosSemidef)
    (hvec : HasLaw (fun ω ↦ (X ω)ᴴ.vec)
      (properComplexGaussianMeasure (mᴴ).vec ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma)) P) :
    HasLaw X (complexGaussianMatrix M K m Sigma) P := by
  let invF : (Fin M × Fin K → ℂ) → Matrix (Fin M) (Fin K) ℂ :=
    fun v ↦ Matrix.of fun r c ↦ star (v (r, c))
  have hmap_inv : (properComplexGaussianMeasure (mᴴ).vec
      ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma)).map invF =
      complexGaussianMatrix M K m Sigma := by
    rw [← map_vec_conjTranspose_complexGaussianMatrix M K m hSigma,
      Measure.map_map (measurable_vecConjInv M K) (measurable_vecConj M K)]
    have hid : (invF ∘ fun A : Matrix (Fin M) (Fin K) ℂ ↦ (Aᴴ).vec) = id :=
      funext vecConjInv_vecConj
    rw [hid, Measure.map_id]
  have hinv_law : HasLaw invF (complexGaussianMatrix M K m Sigma)
      (properComplexGaussianMeasure (mᴴ).vec ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma)) :=
    ⟨(measurable_vecConjInv M K).aemeasurable, hmap_inv⟩
  have hcomp := hinv_law.fun_comp hvec
  have hfun : (fun ω ↦ invF (X ω)ᴴ.vec) = X := funext fun ω ↦ vecConjInv_vecConj (X ω)
  rwa [hfun] at hcomp

/-- The sum of two independent matrix-normal random matrices `X ~ 𝒞𝒩(m₁, I_M ⊗ Σ₁)` and
`Y ~ 𝒞𝒩(m₂, I_M ⊗ Σ₂)` with positive-semidefinite `Σ₁, Σ₂` has matrix-normal law
`X + Y ~ 𝒞𝒩(m₁ + m₂, I_M ⊗ (Σ₁ + Σ₂))`. -/
theorem hasLaw_add_complexGaussianMatrix {M K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → Matrix (Fin M) (Fin K) ℂ}
    {m₁ m₂ : Matrix (Fin M) (Fin K) ℂ} {Sigma₁ Sigma₂ : Matrix (Fin K) (Fin K) ℂ}
    (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef)
    (hX : HasLaw X (complexGaussianMatrix M K m₁ Sigma₁) P)
    (hY : HasLaw Y (complexGaussianMatrix M K m₂ Sigma₂) P)
    (hindep : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω + Y ω) (complexGaussianMatrix M K (m₁ + m₂) (Sigma₁ + Sigma₂)) P := by
  have hX_vec := (hasLaw_vec_conjTranspose_complexGaussianMatrix M K m₁ hSigma₁).fun_comp hX
  have hY_vec := (hasLaw_vec_conjTranspose_complexGaussianMatrix M K m₂ hSigma₂).fun_comp hY
  have hindep_vec : IndepFun (fun ω ↦ (X ω)ᴴ.vec) (fun ω ↦ (Y ω)ᴴ.vec) P :=
    hindep.comp (measurable_vecConj M K) (measurable_vecConj M K)
  have hsum_vec := hasLaw_add_properComplexGaussianMeasure
    (posSemidef_one_kronecker M hSigma₁) (posSemidef_one_kronecker M hSigma₂)
    hX_vec hY_vec hindep_vec
  have hmean : (m₁ᴴ).vec + (m₂ᴴ).vec = ((m₁ + m₂)ᴴ).vec := by
    rw [Matrix.conjTranspose_add, Matrix.vec_add]
  have hcov : ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma₁) +
      ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma₂) =
      (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ (Sigma₁ + Sigma₂) :=
    (Matrix.kronecker_add _ _ _).symm
  have hfun : (fun ω ↦ (X ω)ᴴ.vec + (Y ω)ᴴ.vec) = fun ω ↦ (X ω + Y ω)ᴴ.vec := by
    funext ω; rw [Matrix.conjTranspose_add, Matrix.vec_add]
  rw [hmean, hcov, hfun] at hsum_vec
  exact hasLaw_complexGaussianMatrix_of_vec_conjTranspose (hSigma₁.add hSigma₂) hsum_vec

/-- Matrix-normal law of the cascaded channel `G = H₂ Φ H₁`: when
`H̃₂ ~ stdComplexGaussianMatrix M N`, `Φᴴ * Φ = 1`, `0 ≤ β`, and `0 ≤ δ`,
`cascadedChannelG (ricianChannelH2 β δ H̄₂ H̃₂) Φ H₁` has law
`complexGaussianMatrix M K (√(β δ / (δ + 1)) • (H̄₂ * Φ * H₁)) ((β / (δ + 1)) • (H₁ᴴ * H₁))`. -/
theorem hasLaw_cascadedChannelG {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    {Φ : Matrix (Fin N) (Fin N) ℂ} (hΦ : Φᴴ * Φ = 1) (H1 : Matrix (Fin N) (Fin K) ℂ)
    {Htilde2 : Ω → Matrix (Fin M) (Fin N) ℂ}
    (hHtilde2 : HasLaw Htilde2 (stdComplexGaussianMatrix M N) P) :
    HasLaw (fun ω ↦ cascadedChannelG (ricianChannelH2 β δ Hbar2 (Htilde2 ω)) Φ H1)
      (complexGaussianMatrix M K
        ((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (((β / (δ + 1) : ℝ) : ℂ) • (H1ᴴ * H1))) P := by
  have : IsProbabilityMeasure P := by
    have hH := hHtilde2
    rw [stdComplexGaussianMatrix_def] at hH
    exact hH.isProbabilityMeasure
  have hR_cov :
      ((√(β / (δ + 1)) : ℂ) • (Φ * H1))ᴴ * (1 : Matrix (Fin N) (Fin N) ℂ) *
        ((√(β / (δ + 1)) : ℂ) • (Φ * H1)) =
      ((β / (δ + 1) : ℝ) : ℂ) • (H1ᴴ * H1) := by
    have h1 : ((√(β / (δ + 1)) : ℂ) • (Φ * H1))ᴴ = (√(β / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Complex.star_def,
        Complex.conj_ofReal]
    have h2 : ((√(β / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ))ᴴ = (√(β / (δ + 1)) : ℂ) • (Φ * H1) := by
      rw [← h1, Matrix.conjTranspose_conjTranspose]
    rw [h1, ← h2]
    exact cascadedColumn_cov_eq hβ hδ H1 hΦ
  have hmul : HasLaw (fun ω ↦ Htilde2 ω * ((√(β / (δ + 1)) : ℂ) • (Φ * H1)))
      (complexGaussianMatrix M K 0 (((β / (δ + 1) : ℝ) : ℂ) • (H1ᴴ * H1))) P := by
    have hmap := map_mul_right_complexGaussianMatrix M N K 0 Matrix.PosDef.one.posSemidef
      ((√(β / (δ + 1)) : ℂ) • (Φ * H1))
    rw [Matrix.zero_mul, hR_cov, ← stdComplexGaussianMatrix_def] at hmap
    exact (HasLaw.mk (measurable_mul_right _).aemeasurable hmap).fun_comp hHtilde2
  let m₀ : Matrix (Fin M) (Fin K) ℂ := (√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1)
  have hdirac : HasLaw (fun _ : Ω ↦ m₀) (complexGaussianMatrix M K m₀ 0) P := by
    rw [complexGaussianMatrix_zero]
    exact ⟨measurable_const.aemeasurable, Measure.map_const P m₀ |>.trans (by simp)⟩
  have hsum := hasLaw_add_complexGaussianMatrix Matrix.PosSemidef.zero
    ((Matrix.posSemidef_conjTranspose_mul_self H1).smul
      (Complex.zero_le_real.mpr (div_nonneg hβ (by linarith))))
    hdirac hmul (indepFun_const_left m₀ _)
  rw [add_zero, zero_add] at hsum
  have hfun : (fun ω ↦ m₀ + Htilde2 ω * ((√(β / (δ + 1)) : ℂ) • (Φ * H1))) =
      fun ω ↦ cascadedChannelG (ricianChannelH2 β δ Hbar2 (Htilde2 ω)) Φ H1 := by
    funext ω
    simp [m₀, cascadedChannelG_def, ricianChannelH2_def, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
  rwa [hfun] at hsum

/-- Matrix-normal law of the direct channel `D = D̃ Ω_d^{1/2}`: when
`D̃ ~ stdComplexGaussianMatrix M K` and `∀ k, 0 ≤ γ k`,
`directChannelD D̃ γ` has law `complexGaussianMatrix M K 0 (directPathLossCov γ)`. -/
theorem hasLaw_directChannelD {M K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) {Dtilde : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hDtilde : HasLaw Dtilde (stdComplexGaussianMatrix M K) P) :
    HasLaw (fun ω ↦ directChannelD (Dtilde ω) γ)
      (complexGaussianMatrix M K 0 (directPathLossCov γ)) P := by
  have hmap := map_mul_right_complexGaussianMatrix M K K 0 Matrix.PosDef.one.posSemidef
    (directPathLossMatrix γ)
  rw [Matrix.zero_mul, Matrix.mul_one,
    directPathLossMatrix_conjTranspose_mul_self hγ, ← stdComplexGaussianMatrix_def] at hmap
  exact (HasLaw.mk (measurable_mul_right _).aemeasurable hmap).fun_comp hDtilde

/-- **Eq. (17) — Matrix-normal law of the aggregated channel `Q`**: when
`H̃₂ ~ stdComplexGaussianMatrix M N` and `D̃ ~ stdComplexGaussianMatrix M K` are independent,
`Φᴴ * Φ = 1`, `0 ≤ β`, `0 ≤ δ`, and `∀ k, 0 ≤ γ k`, the aggregated channel
`Q = H₂ Φ H₁ + D` has complex matrix-normal distribution
`Q ~ 𝒞𝒩(√(β δ / (δ + 1)) H̄₂ Φ H₁, I_M ⊗ aggregatedChannelCov β δ H₁ γ)`. -/
theorem hasLaw_aggregatedChannelQ {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    {Φ : Matrix (Fin N) (Fin N) ℂ} (hΦ : Φᴴ * Φ = 1) (H1 : Matrix (Fin N) (Fin K) ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {Htilde2 : Ω → Matrix (Fin M) (Fin N) ℂ} {Dtilde : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hHtilde2 : HasLaw Htilde2 (stdComplexGaussianMatrix M N) P)
    (hDtilde : HasLaw Dtilde (stdComplexGaussianMatrix M K) P)
    (hindep : IndepFun Htilde2 Dtilde P) :
    HasLaw
      (fun ω ↦ aggregatedChannelQ
        (cascadedChannelG (ricianChannelH2 β δ Hbar2 (Htilde2 ω)) Φ H1)
        (directChannelD (Dtilde ω) γ))
      (complexGaussianMatrix M K
        ((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (aggregatedChannelCov β δ H1 γ)) P := by
  have hG := hasLaw_cascadedChannelG hβ hδ Hbar2 hΦ H1 hHtilde2
  have hD := hasLaw_directChannelD hγ hDtilde
  have hmeas_add : Measurable
      (fun X : Matrix (Fin M) (Fin K) ℂ ↦
        (√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1) + X) :=
    Measurable.of_eval_matrix _ fun r c ↦ measurable_const.add Matrix.measurable_apply
  have hmeas_G : Measurable
      (fun X : Matrix (Fin M) (Fin N) ℂ ↦
        cascadedChannelG (ricianChannelH2 β δ Hbar2 X) Φ H1) := by
    have hfun : (fun X : Matrix (Fin M) (Fin N) ℂ ↦
        cascadedChannelG (ricianChannelH2 β δ Hbar2 X) Φ H1) =
        (fun Y : Matrix (Fin M) (Fin K) ℂ ↦
          (√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1) + Y) ∘
          (fun X : Matrix (Fin M) (Fin N) ℂ ↦ X * ((√(β / (δ + 1)) : ℂ) • (Φ * H1))) := by
      funext X
      simp [cascadedChannelG_def, ricianChannelH2_def, Matrix.add_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
    rw [hfun]
    exact hmeas_add.comp (measurable_mul_right _)
  have hmeas_D : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ directChannelD X γ) :=
    measurable_mul_right (directPathLossMatrix γ)
  have hsum := hasLaw_add_complexGaussianMatrix
    ((Matrix.posSemidef_conjTranspose_mul_self H1).smul
      (Complex.zero_le_real.mpr (div_nonneg hβ (by linarith))))
    (posSemidef_directPathLossCov hγ) hG hD (hindep.comp hmeas_G hmeas_D)
  simpa only [add_zero, aggregatedChannelQ_def, aggregatedChannelCov_def] using hsum

/-- **Eq. (15) — Joint law and mutual independence of all `M` columns `q_m` of `Qᴴ`**: whenever `Q`
has the matrix-normal law of Eq. (17), its conjugated rows `q_m = star (Q m)` (the columns of
`Qᴴ`) are mutually independent across `m : Fin M` with marginal distributions
`q_m ~ 𝒞𝒩(√(β δ / (δ + 1)) H₁ᴴ Φᴴ c̄_m, aggregatedChannelCov β δ H₁ γ)`. -/
theorem hasLaw_aggregatedColumn_and_iIndepFun {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (β δ : ℝ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ) (γ : Fin K → ℝ)
    {Q : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hQ : HasLaw Q
      (complexGaussianMatrix M K
        ((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (aggregatedChannelCov β δ H1 γ)) P) :
    (∀ m : Fin M,
      HasLaw (fun ω ↦ star (Q ω m))
        (properComplexGaussianMeasure
          ((√(β * δ / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ star (Hbar2 m)))
          (aggregatedChannelCov β δ H1 γ)) P) ∧
    iIndepFun (fun (m : Fin M) ω ↦ star (Q ω m)) P := by
  have hmean (m : Fin M) :
      star (((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1)) m) =
        (√(β * δ / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) *ᵥ star (Hbar2 m)) := by
    have hmat : ((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1))ᴴ =
        (√(β * δ / (δ + 1)) : ℂ) • ((H1ᴴ * Φᴴ) * Hbar2ᴴ) := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    ext k
    have hk := congrFun (congrFun hmat k) m
    simpa only [Matrix.conjTranspose_apply, Pi.star_apply, Pi.smul_apply, Matrix.smul_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply] using hk
  refine ⟨fun m ↦ ?_, iIndepFun_star_row_of_hasLaw hQ⟩
  rw [← hmean m]
  exact (hasLaw_star_row_complexGaussianMatrix M K _ _ m).fun_comp hQ

/-- **Eq. (16) — Proper complex Gaussian law of `vec(Qᴴ)`**: when `Q` has the matrix-normal law of
Eq. (17), `0 ≤ β`, `0 ≤ δ`, and `∀ k, 0 ≤ γ k`, the column-stacked vectorization `(Q ω)ᴴ.vec` has
law `𝒞𝒩(vec(√(β δ / (δ + 1)) H₁ᴴ Φᴴ H̄₂ᴴ), I_M ⊗ aggregatedChannelCov β δ H₁ γ)`. -/
theorem hasLaw_vec_conjTranspose_aggregatedChannelQ {M N K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {Q : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hQ : HasLaw Q
      (complexGaussianMatrix M K
        ((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (aggregatedChannelCov β δ H1 γ)) P) :
    HasLaw (fun ω ↦ (Q ω)ᴴ.vec)
      (properComplexGaussianMeasure
        (((√(β * δ / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ * Hbar2ᴴ)).vec)
        ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ aggregatedChannelCov β δ H1 γ)) P := by
  have hSigma : (aggregatedChannelCov β δ H1 γ).PosSemidef :=
    ((Matrix.posSemidef_conjTranspose_mul_self H1).smul
      (Complex.zero_le_real.mpr (div_nonneg hβ (by linarith)))).add
      (posSemidef_directPathLossCov hγ)
  have hmean : (((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1))ᴴ) =
      (√(β * δ / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ * Hbar2ᴴ) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hvec := (hasLaw_vec_conjTranspose_complexGaussianMatrix M K _ hSigma).fun_comp hQ
  rwa [hmean] at hvec

/-- **Eq. (16a) — Mean of `vec(Qᴴ)`**:
`𝔼[vec(Qᴴ)] = vec(√(β δ / (δ + 1)) H₁ᴴ Φᴴ H̄₂ᴴ)`. -/
theorem integral_vec_conjTranspose_aggregatedChannelQ {M N K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {Q : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hQ : HasLaw Q
      (complexGaussianMatrix M K
        ((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (aggregatedChannelCov β δ H1 γ)) P) :
    ∫ ω, (Q ω)ᴴ.vec ∂P = ((√(β * δ / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ * Hbar2ᴴ)).vec := by
  have hvec := hasLaw_vec_conjTranspose_aggregatedChannelQ hβ hδ Hbar2 Φ H1 hγ hQ
  rw [hvec.integral_eq]
  exact integral_id_properComplexGaussianMeasure _ _

/-- **Eq. (16b) — Entrywise covariance of `vec(Qᴴ)`**: for all indices `p, q : Fin M × Fin K`,
`𝔼[(vec(Qᴴ)_p - 𝔼[vec(Qᴴ)]_p) * conj(vec(Qᴴ)_q - 𝔼[vec(Qᴴ)]_q)] = (I_M ⊗ Σ₀)_{p, q}`. -/
theorem cov_vec_conjTranspose_aggregatedChannelQ {M N K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {Q : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hQ : HasLaw Q
      (complexGaussianMatrix M K
        ((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (aggregatedChannelCov β δ H1 γ)) P)
    (p q : Fin M × Fin K) :
    let mVec := ((√(β * δ / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ * Hbar2ᴴ)).vec
    ∫ ω, ((Q ω)ᴴ.vec p - mVec p) * star ((Q ω)ᴴ.vec q - mVec q) ∂P =
      ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ aggregatedChannelCov β δ H1 γ) p q := by
  intro mVec
  have hSigma : (aggregatedChannelCov β δ H1 γ).PosSemidef :=
    ((Matrix.posSemidef_conjTranspose_mul_self H1).smul
      (Complex.zero_le_real.mpr (div_nonneg hβ (by linarith)))).add
      (posSemidef_directPathLossCov hγ)
  have hvec := hasLaw_vec_conjTranspose_aggregatedChannelQ hβ hδ Hbar2 Φ H1 hγ hQ
  have hmeas : AEStronglyMeasurable
      (fun z : Fin M × Fin K → ℂ ↦ (z p - mVec p) * star (z q - mVec q))
      (P.map (fun ω ↦ (Q ω)ᴴ.vec)) := by fun_prop
  have hmap := (integral_map hvec.aemeasurable hmeas).symm
  rw [hvec.map_eq] at hmap
  exact hmap.trans (integral_mul_conj_sub_properComplexGaussianMeasure mVec
    (posSemidef_one_kronecker M hSigma) p q)

/-! ### Complex Noncentral and Virtual Central Wishart Analysis (Eqs. (18)–(22)) -/

open scoped Matrix.Norms.L2Operator

/-- **Eq. (18) — Noncentral Wishart law of `Qᴴ * Q`**: when `Q` has the
complex matrix-normal law of Eq. (17), the Gram matrix `Qᴴ * Q` follows the noncentral complex
Wishart law `complexNoncentralWishartMeasure (√(β δ / (δ + 1)) • (H̄₂ * Φ * H₁)) Σ₀`. -/
theorem hasLaw_conjTranspose_mul_aggregatedChannelQ {M N K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    (β δ : ℝ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ) (γ : Fin K → ℝ)
    {Q : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hQ : HasLaw Q
      (complexGaussianMatrix M K
        ((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (aggregatedChannelCov β δ H1 γ)) P) :
    HasLaw (fun ω ↦ (Q ω)ᴴ * Q ω)
      (complexNoncentralWishartMeasure
        ((√(β * δ / (δ + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (aggregatedChannelCov β δ H1 γ)) P :=
  (hasLaw_conjTranspose_mul_complexGaussianMatrix M K _ _).fun_comp hQ

/-- **Eqs. (18)–(19) — First-order moment of `Qᴴ * Q` under the rank-one LoS channel
`H̄₂ = a_M a_Nᴴ`**: when `star aM ⬝ᵥ aM = M`, `0 ≤ β`, `0 ≤ δ`, and `∀ k, 0 ≤ γ k`, the noncentral
complex Wishart distribution of `Qᴴ * Q` has first moment
`𝔼[W] = M • Σ₀ + (β δ / (δ + 1)) • (H₁ᴴ Φᴴ H̄₂ᴴ H̄₂ Φ H₁)`
`= (M : ℂ) • effectiveWishartScale β δ H₁ Φ aN γ`. -/
theorem integral_noncentralWishart_losChannelH2Bar {M N K : ℕ}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {aM : Fin M → ℂ} (aN : Fin N → ℂ)
    (haM : star aM ⬝ᵥ aM = (M : ℂ))
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) :
    ∫ W : Matrix (Fin K) (Fin K) ℂ, W
        ∂complexNoncentralWishartMeasure
          ((√(β * δ / (δ + 1)) : ℂ) • (losChannelH2Bar M N aM aN * Φ * H1))
          (aggregatedChannelCov β δ H1 γ) =
      (M : ℂ) • effectiveWishartScale β δ H1 Φ aN γ := by
  have hSigma : (aggregatedChannelCov β δ H1 γ).PosSemidef :=
    ((Matrix.posSemidef_conjTranspose_mul_self H1).smul
      (Complex.zero_le_real.mpr (div_nonneg hβ (by linarith)))).add
      (posSemidef_directPathLossCov hγ)
  have hratio : 0 ≤ β * δ / (δ + 1) := div_nonneg (mul_nonneg hβ hδ) (by linarith)
  have hsq : (√(β * δ / (δ + 1)) : ℂ) * (√(β * δ / (δ + 1)) : ℂ) =
      ((β * δ / (δ + 1) : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hratio
  rw [integral_id_complexNoncentralWishartMeasure _ hSigma, Fintype.card_fin]
  have hMbar :
      (((√(β * δ / (δ + 1)) : ℂ) • (losChannelH2Bar M N aM aN * Φ * H1))ᴴ *
        ((√(β * δ / (δ + 1)) : ℂ) • (losChannelH2Bar M N aM aN * Φ * H1))) =
      (M : ℂ) • (((β * δ / (δ + 1) : ℝ) : ℂ) •
        (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1)) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    have hprod :
        (losChannelH2Bar M N aM aN * Φ * H1)ᴴ * (losChannelH2Bar M N aM aN * Φ * H1) =
          (M : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1) := by
      calc (losChannelH2Bar M N aM aN * Φ * H1)ᴴ * (losChannelH2Bar M N aM aN * Φ * H1)
          = H1ᴴ * Φᴴ * ((losChannelH2Bar M N aM aN)ᴴ * losChannelH2Bar M N aM aN) * Φ * H1 := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (M : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1) := by
            rw [losChannelH2Bar_conjTranspose_mul_self M N aN haM]
            simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hprod, smul_comm]
  rw [hMbar, effectiveWishartScale_def, smul_add]

/-- Expectation `𝔼[Qᴴ * Q] = (M : ℂ) • effectiveWishartScale β δ H₁ Φ aN γ` on the underlying
probability space `(Ω, P)` (Eqs. (18)–(19)). -/
theorem integral_conjTranspose_mul_aggregatedChannelQ {M N K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {aM : Fin M → ℂ} (aN : Fin N → ℂ)
    (haM : star aM ⬝ᵥ aM = (M : ℂ))
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {Q : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hQ : HasLaw Q
      (complexGaussianMatrix M K
        ((√(β * δ / (δ + 1)) : ℂ) • (losChannelH2Bar M N aM aN * Φ * H1))
        (aggregatedChannelCov β δ H1 γ)) P) :
    ∫ ω, (Q ω)ᴴ * Q ω ∂P = (M : ℂ) • effectiveWishartScale β δ H1 Φ aN γ := by
  have hW := hasLaw_conjTranspose_mul_aggregatedChannelQ β δ
    (losChannelH2Bar M N aM aN) Φ H1 γ hQ
  rw [hW.integral_eq]
  exact integral_noncentralWishart_losChannelH2Bar hβ hδ aN haM Φ H1 hγ

/-- **Eq. (20) — First-order moment matching between the noncentral
Wishart law of `Qᴴ * Q` and the virtual central Wishart law
`complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H₁ Φ aN γ)`**: both laws have
identical first moment `(M : ℂ) • effectiveWishartScale β δ H₁ Φ aN γ`. -/
theorem integral_noncentralWishart_eq_integral_centralWishart {M N K : ℕ}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {aM : Fin M → ℂ} (aN : Fin N → ℂ)
    (haM : star aM ⬝ᵥ aM = (M : ℂ))
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) :
    ∫ W : Matrix (Fin K) (Fin K) ℂ, W
        ∂complexNoncentralWishartMeasure
          ((√(β * δ / (δ + 1)) : ℂ) • (losChannelH2Bar M N aM aN * Φ * H1))
          (aggregatedChannelCov β δ H1 γ) =
      ∫ W : Matrix (Fin K) (Fin K) ℂ, W
        ∂complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H1 Φ aN γ) := by
  have hrank1 : (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1).PosSemidef := by
    rw [show H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1 =
      (Φ * H1)ᴴ * Matrix.vecMulVec aN (star aN) * (Φ * H1) by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    exact (Matrix.posSemidef_vecMulVec_self_star aN).conjTranspose_mul_mul_same (Φ * H1)
  have hEff : (effectiveWishartScale β δ H1 Φ aN γ).PosSemidef :=
    (((Matrix.posSemidef_conjTranspose_mul_self H1).smul
      (Complex.zero_le_real.mpr (div_nonneg hβ (by linarith)))).add
      (posSemidef_directPathLossCov hγ)).add
      (hrank1.smul (Complex.zero_le_real.mpr (div_nonneg (mul_nonneg hβ hδ) (by linarith))))
  rw [integral_noncentralWishart_losChannelH2Bar hβ hδ aN haM Φ H1 hγ,
    integral_id_complexCentralWishartMeasure (Fin M) hEff, Fintype.card_fin]

/-- **Eq. (21) — Exact inverse matrix expectation under the virtual central
Wishart law**: for `K < M`, `0 ≤ β`, `0 ≤ δ`, and `∀ k, 0 < γ k`,
`∫ W, W⁻¹ ∂complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H₁ Φ aN γ)`
`= ((M : ℂ) - K)⁻¹ • (effectiveWishartScale β δ H₁ Φ aN γ)⁻¹`. -/
theorem integral_inv_centralWishart_effectiveWishartScale {M N K : ℕ} (hKM : K < M)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (aN : Fin N → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    ∫ W : Matrix (Fin K) (Fin K) ℂ, W⁻¹
        ∂complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H1 Φ aN γ) =
      ((M : ℂ) - (K : ℂ))⁻¹ • (effectiveWishartScale β δ H1 Φ aN γ)⁻¹ :=
  integral_inv_complexCentralWishartMeasure hKM (posDef_effectiveWishartScale hβ hδ H1 Φ aN hγ)

/-- Real diagonal form of Eq. (21): for `K < M`, `0 ≤ β`, `0 ≤ δ`, `∀ j, 0 < γ j`, and any user
`k : Fin K`,
`∫ W, (W⁻¹ k k).re ∂complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H₁ Φ aN γ)`
`= ((effectiveWishartScale β δ H₁ Φ aN γ)⁻¹ k k).re / ((M : ℝ) - K)`. -/
theorem integral_inv_diag_re_centralWishart_effectiveWishartScale {M N K : ℕ} (hKM : K < M)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (aN : Fin N → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    ∫ W : Matrix (Fin K) (Fin K) ℂ, (W⁻¹ k k).re
        ∂complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H1 Φ aN γ) =
      ((effectiveWishartScale β δ H1 Φ aN γ)⁻¹ k k).re / ((M : ℝ) - K) := by
  have hPosDef := posDef_effectiveWishartScale hβ hδ H1 Φ aN hγ
  have hint_mat := integrable_inv_complexCentralWishartMeasure hKM hPosDef
  let ev : Matrix (Fin K) (Fin K) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A k k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hint_entry : Integrable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹ k k)
      (complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H1 Φ aN γ)) :=
    ev.integrable_comp hint_mat
  have hre := Complex.reCLM.integral_comp_comm hint_entry
  simp only [Complex.reCLM_apply] at hre
  rw [hre, integral_inv_apply_complexCentralWishartMeasure hKM hPosDef k k]
  have hcast : ((M : ℂ) - (K : ℂ))⁻¹ = ((((M : ℝ) - K)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    inv_mul_eq_div]

/-- **Eq. (22) — Substitution of Eq. (21) into the Jensen lower bound Eq. (10)**:
evaluating the Jensen ergodic rate lower bound
`log₂(1 + p / (σSq * ∫ W, (W⁻¹ k k).re))` under the virtual central Wishart law
`complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H₁ Φ aN γ)` yields the closed-form
rate expression `closedFormRateLowerBound M p σSq β δ H₁ Φ aN γ k`. -/
theorem closedFormRateLowerBound_eq_jensen_centralWishart {M N K : ℕ} (hKM : K < M)
    (p σSq : ℝ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (aN : Fin N → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    Real.logb 2 (1 + p / (σSq *
      ∫ W : Matrix (Fin K) (Fin K) ℂ, (W⁻¹ k k).re
        ∂complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H1 Φ aN γ))) =
      closedFormRateLowerBound M p σSq β δ H1 Φ aN γ k := by
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hKM)
  rw [integral_inv_diag_re_centralWishart_effectiveWishartScale hKM hβ hδ H1 Φ aN hγ k,
    closedFormRateLowerBound_eq_effectiveWishartScale M p σSq β hδ H1 Φ aN γ k]
  congr 2
  have hMK_ne : (M : ℝ) - K ≠ 0 := hMK_pos.ne'
  rw [mul_div_assoc', div_div_eq_mul_div]

/-- **Eq. (22) — End-to-end derivation of the closed-form ergodic rate lower bound
from Jensen's inequality and the central Wishart inverse moment**: whenever `Q` has almost surely
positive-definite Gram matrix `Qᴴ * Q` and its inverse diagonal expectation matches that of the
virtual central Wishart law
`complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H₁ Φ aN γ)`,
user `k`'s ergodic achievable rate satisfies
`closedFormRateLowerBound M p σSq β δ H₁ Φ aN γ k ≤ ergodicRate P Q p σSq k`. -/
theorem closedFormRateLowerBound_le_ergodicRate_of_centralWishart_inv {M N K : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Ω → Matrix (Fin M) (Fin K) ℂ) (hKM : K < M)
    {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) (aN : Fin N → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K)
    (hQ : ∀ᵐ ω ∂P, ((Q ω)ᴴ * Q ω).PosDef)
    (hIntInv : Integrable (fun ω ↦ (((Q ω)ᴴ * Q ω)⁻¹ k k).re) P)
    (hIntRate : Integrable (fun ω ↦ Real.logb 2 (1 + zfSINR p σSq (Q ω) k)) P)
    (hMomentApprox :
      ∫ ω, (((Q ω)ᴴ * Q ω)⁻¹ k k).re ∂P =
        ∫ W : Matrix (Fin K) (Fin K) ℂ, (W⁻¹ k k).re
          ∂complexCentralWishartMeasure (Fin M) (effectiveWishartScale β δ H1 Φ aN γ)) :
    closedFormRateLowerBound M p σSq β δ H1 Φ aN γ k ≤ ergodicRate P Q p σSq k := by
  have hjensen := ergodicRate_jensen_lower_bound P Q hp hσ k hQ hIntInv hIntRate
  rw [hMomentApprox,
    closedFormRateLowerBound_eq_jensen_centralWishart hKM p σSq hβ hδ H1 Φ aN hγ k] at hjensen
  exact hjensen

/-! ### Non-Vacuity Benchmark Verification -/

/-- Non-vacuity benchmark for Section III rate analysis: on the canonical product probability space
`(stdComplexGaussianMatrix 4 4).prod (stdComplexGaussianMatrix 4 2)` for `M = 4` BS antennas
(`2 × 2` USPA), `N = 4` RIS elements (`2 × 2` USPA), and `K = 2` users, the random aggregated
channel `Q` satisfies the matrix-normal law Eq. (17), the noncentral Wishart law Eq. (18), the
exact first-order moment identity Eq. (19), the virtual central Wishart moment match Eq. (20), the
exact central Wishart inverse expectation Eq. (21), and the closed-form Jensen identity Eq. (22). -/
theorem benchmark_rateAnalysis_nonvacuous :
    let P := (stdComplexGaussianMatrix 4 4).prod (stdComplexGaussianMatrix 4 2)
    let γ : Fin 2 → ℝ := ![1, 2]
    let H1 := uspaChannelH1 2 2 (1 / 2) 1 ![1, 1] ![0, Real.pi / 4] ![Real.pi / 3, Real.pi / 6]
    let Φ := phaseShiftMatrix ![0, Real.pi / 2, Real.pi, 0]
    let aM := uspaArrayResponseVec 2 (1 / 2) 1 0 (Real.pi / 3)
    let aN := uspaArrayResponseVec 2 (1 / 2) 1 0 (Real.pi / 4)
    let Hbar2 := losChannelH2Bar 4 4 aM aN
    let Q : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 2) ℂ → Matrix (Fin 4) (Fin 2) ℂ :=
      fun ω ↦ aggregatedChannelQ
        (cascadedChannelG (ricianChannelH2 1 1 Hbar2 ω.1) Φ H1)
        (directChannelD ω.2 γ)
    HasLaw Q
      (complexGaussianMatrix 4 2
        ((√((1 : ℝ) * 1 / (1 + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (aggregatedChannelCov 1 1 H1 γ)) P ∧
    HasLaw (fun ω ↦ (Q ω)ᴴ * Q ω)
      (complexNoncentralWishartMeasure
        ((√((1 : ℝ) * 1 / (1 + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (aggregatedChannelCov 1 1 H1 γ)) P ∧
    (∫ ω, (Q ω)ᴴ * Q ω ∂P = (4 : ℂ) • effectiveWishartScale 1 1 H1 Φ aN γ) ∧
    (∫ W : Matrix (Fin 2) (Fin 2) ℂ, W⁻¹
        ∂complexCentralWishartMeasure (Fin 4) (effectiveWishartScale 1 1 H1 Φ aN γ) =
      ((4 : ℂ) - (2 : ℂ))⁻¹ • (effectiveWishartScale 1 1 H1 Φ aN γ)⁻¹) ∧
    (Real.logb 2 (1 + (1 : ℝ) / (1 *
      ∫ W : Matrix (Fin 2) (Fin 2) ℂ, (W⁻¹ 0 0).re
        ∂complexCentralWishartMeasure (Fin 4) (effectiveWishartScale 1 1 H1 Φ aN γ))) =
      closedFormRateLowerBound 4 1 1 1 1 H1 Φ aN γ 0) := by
  intro P γ H1 Φ aM aN Hbar2 Q
  have hγ_pos : ∀ k : Fin 2, 0 < γ k := fun k ↦ by fin_cases k <;> norm_num [γ]
  have hγ_nn : ∀ k : Fin 2, 0 ≤ γ k := fun k ↦ (hγ_pos k).le
  have hΦ : Φᴴ * Φ = 1 := phaseShiftMatrix_conjTranspose_mul_self _
  have haM : star aM ⬝ᵥ aM = (4 : ℂ) :=
    dotProduct_star_uspaArrayResponseVec 2 (1 / 2) 1 0 (Real.pi / 3)
  have hfst : HasLaw Prod.fst (stdComplexGaussianMatrix 4 4) P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hsnd : HasLaw Prod.snd (stdComplexGaussianMatrix 4 2) P :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hindep : IndepFun Prod.fst Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hid : (fun ω : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 2) ℂ ↦ (ω.1, ω.2)) = id :=
      rfl
    rw [hid, Measure.map_id]
    exact (congrArg₂ Measure.prod Measure.fst_prod Measure.snd_prod).symm
  have hQ_law : HasLaw Q
      (complexGaussianMatrix 4 2
        ((√((1 : ℝ) * 1 / (1 + 1)) : ℂ) • (Hbar2 * Φ * H1))
        (aggregatedChannelCov 1 1 H1 γ)) P :=
    hasLaw_aggregatedChannelQ zero_le_one zero_le_one Hbar2 hΦ H1 hγ_nn hfst hsnd hindep
  refine ⟨hQ_law,
    hasLaw_conjTranspose_mul_aggregatedChannelQ 1 1 Hbar2 Φ H1 γ hQ_law,
    integral_conjTranspose_mul_aggregatedChannelQ zero_le_one zero_le_one aN haM Φ H1 hγ_nn hQ_law,
    integral_inv_centralWishart_effectiveWishartScale (by decide) zero_le_one zero_le_one
      H1 Φ aN hγ_pos,
    closedFormRateLowerBound_eq_jensen_centralWishart (by decide) 1 1 zero_le_one zero_le_one
      H1 Φ aN hγ_pos 0⟩

end Papers.arxiv_2107_07925

end
