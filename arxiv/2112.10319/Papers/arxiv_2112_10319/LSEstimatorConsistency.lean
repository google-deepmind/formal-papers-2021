module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, Lennart
   Ljung, "Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite
   Impulse Response Model", arXiv:2112.10319, https://arxiv.org/abs/2112.10319. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, and
Lennart Ljung, "A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator
for Finite Impulse Response Model", arXiv:2112.10319 (v2), https://arxiv.org/abs/2112.10319.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2112_10319.BuildingBlockAsymptotics
public import Papers.arxiv_2112_10319.MatrixInequalities

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Ordinary Least Squares Optimality and Almost-Sure Consistency for FIR Models

This module formalizes the Section I ordinary least-squares (OLS) optimality and normal-equation
identities together with the almost-sure convergence results of Section II Theorem 2 and
Section IV eq. (22a) of `arXiv:2112.10319v2` under standard Lean axioms, for both the pre-windowed
FIR design matrix $\Phi$ (`firDesignMatrix`) and the stationary FIR design matrix
$\Phi_{\mathrm{stat}}$ (`stationaryDesignMatrix`):

1. **Almost-everywhere measurability API**: `aemeasurable_prewindowedInput`,
   `aemeasurable_firDesignMatrix`, `aemeasurable_stationaryDesignMatrix`,
   `aemeasurable_firNoiseVec`, `aemeasurable_firOutputVec`, `aemeasurable_stationaryOutputVec`,
   `measurable_lsEstimator`, `aemeasurable_lsEstimator`, `measurable_lsNoiseVarEstimator`, and
   `aemeasurable_lsNoiseVarEstimator`.
2. **Section I OLS optimality, uniqueness, and eventual full column rank (eqs. (5a)–(5b), (7))**:
   `isMinOn_olsObjective_iff_eq_lsEstimator`, `olsObjective_lsEstimator_le`,
   `lsEstimator_eq_inv_gram_mulVec`, `eventually_posDef_stationaryGram_div_N`,
   `eventually_posDef_stationaryGram`, `eventually_isUnit_det_stationaryGram`,
   `eventually_posDef_gram_div_N`, `eventually_posDef_gram`, `eventually_isUnit_det_gram`,
   `eventually_ae_stationary_lsEstimator_sub_true_eq`, `eventually_ae_lsEstimator_sub_true_eq`,
   `eventually_ae_isMinOn_olsObjective_stationary`, and
   `eventually_ae_isMinOn_olsObjective_fir`.
3. **Deterministic residual quadratic identity (Appendix A.2 eq. (919))**:
   `olsObjective_lsEstimator_eq_sub_dotProduct`.
4. **Almost-sure convergence (Theorem 2 eqs. (16a)–(16c) and Section IV eq. (22a))**:
   `tendstoAE_N_mul_inv_stationaryGram`, `tendstoAE_N_mul_inv_gram`,
   `tendstoAE_sqrt_N_mul_inv_stationaryGram`, `tendstoAE_sqrt_N_mul_inv_gram`,
   `tendstoAE_stationary_lsEstimator`, `tendstoAE_lsEstimator`,
   `tendstoAE_stationary_lsNoiseVarEstimator`, and `tendstoAE_lsNoiseVarEstimator`.

## Source correspondence

- Section I, eqs. (5a)–(5b), Section II eq. (7): `isMinOn_olsObjective_iff_eq_lsEstimator`,
  `olsObjective_lsEstimator_le`, `lsEstimator_eq_inv_gram_mulVec`,
  `eventually_ae_lsEstimator_sub_true_eq`, `eventually_ae_isMinOn_olsObjective_fir`.
- Section II, Theorem 2 (`\label{thm:properties of ls estimate}`, eqs. (16a)–(16c); Appendix A.2,
  lines 900–922): `tendstoAE_N_mul_inv_gram`, `tendstoAE_lsEstimator`,
  `olsObjective_lsEstimator_eq_sub_dotProduct`, `tendstoAE_lsNoiseVarEstimator` (together with
  their stationary design counterparts).
- Section IV, eq. (22a): `tendstoAE_sqrt_N_mul_inv_gram`,
  `tendstoAE_sqrt_N_mul_inv_stationaryGram`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Almost-Everywhere Measurability API for FIR Model Objects -/

section AEMeasurabilityAPI

private lemma aemeasurable_matrix_of_entrywise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, AEMeasurable (fun ω ↦ M ω i j) P) :
    AEMeasurable M P := by
  have hpi : AEMeasurable (fun ω i j ↦ M ω i j) P :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hM i j
  have hof : Measurable (Matrix.of : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) :=
    (continuous_matrixOf.mpr continuous_id).measurable
  have heq : (Matrix.of ∘ fun ω i j ↦ M ω i j) = M := funext fun ω ↦ by ext i j; rfl
  exact heq ▸ hof.comp_aemeasurable hpi

private lemma measurable_matrix_mulVec {m n : ℕ} :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) ↦ p.1 *ᵥ p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply.comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd))

/-- Almost-everywhere measurability of the causal filtered white-noise input process $u(t)$. -/
theorem IsFIRInputProcess.aemeasurable_input {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ} {P : Measure Ω}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (t : ℤ) :
    AEMeasurable (u t) P := by
  obtain ⟨_, _, _, _, hmem⟩ := hu.exists_memLp_four_add
  exact (hmem t).1.aemeasurable

/-- Almost-everywhere measurability of the pre-windowed input `prewindowedInput u t` when each
`u s` is `P`-almost everywhere measurable. -/
theorem aemeasurable_prewindowedInput {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℤ → Ω → ℝ} (hu : ∀ t : ℤ, AEMeasurable (u t) P) (t : ℤ) :
    AEMeasurable (prewindowedInput u t) P := by
  by_cases ht : t < 0
  · rw [show prewindowedInput u t = fun _ ↦ 0 from funext (prewindowedInput_of_neg u ht)]
    exact aemeasurable_const
  · rw [show prewindowedInput u t = u t from funext (prewindowedInput_of_nonneg u (not_lt.mp ht))]
    exact hu t

/-- Almost-everywhere measurability of the pre-windowed FIR design matrix `firDesignMatrix n N u`
under `IsFIRInputProcess`. -/
theorem aemeasurable_firDesignMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n N : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    AEMeasurable (firDesignMatrix n N u) P :=
  aemeasurable_matrix_of_entrywise fun t j ↦ by
    simpa only [firDesignMatrix_apply] using
      aemeasurable_prewindowedInput hu.aemeasurable_input ((t : ℤ) - (j : ℤ))

/-- Almost-everywhere measurability of the stationary FIR design matrix
`stationaryDesignMatrix n N u` under `IsFIRInputProcess`. -/
theorem aemeasurable_stationaryDesignMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n N : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    AEMeasurable (stationaryDesignMatrix n N u) P :=
  aemeasurable_matrix_of_entrywise fun t j ↦ by
    simpa only [stationaryDesignMatrix_apply] using hu.aemeasurable_input ((t : ℤ) - (j : ℤ))

/-- Almost-everywhere measurability of the FIR measurement-noise vector `firNoiseVec N v` under
`IsFIRNoiseProcess`. -/
theorem aemeasurable_firNoiseVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {v : ℤ → Ω → ℝ} {σ_sq : ℝ} (hv : IsFIRNoiseProcess v σ_sq P) :
    AEMeasurable (firNoiseVec N v) P :=
  aemeasurable_pi_iff.mpr fun t ↦ by
    simpa only [firNoiseVec_apply] using hv.aemeasurable_noise ((t : ℤ) + 1)

/-- Almost-everywhere measurability of the pre-windowed FIR output vector
`firOutputVec n N u v θ₀` under `IsFIRInputProcess` and `IsFIRNoiseProcess`. -/
theorem aemeasurable_firOutputVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n N : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (θ₀ : Fin n → ℝ) :
    AEMeasurable (firOutputVec n N u v θ₀) P := by
  have hΦ : AEMeasurable (firDesignMatrix n N u) P := aemeasurable_firDesignMatrix hu
  have hV : AEMeasurable (firNoiseVec N v) P := aemeasurable_firNoiseVec hv
  have hlin : Measurable (fun Φ : Matrix (Fin N) (Fin n) ℝ ↦ Φ *ᵥ θ₀) :=
    measurable_matrix_mulVec.comp (measurable_id.prodMk measurable_const)
  rw [show firOutputVec n N u v θ₀ = fun ω ↦ (firDesignMatrix n N u ω) *ᵥ θ₀ + firNoiseVec N v ω
    from funext (firOutputVec_def n N u v θ₀)]
  exact (hlin.comp_aemeasurable hΦ).add hV

/-- Almost-everywhere measurability of the stationary FIR output vector
`stationaryOutputVec n N u v θ₀` under `IsFIRInputProcess` and `IsFIRNoiseProcess`. -/
theorem aemeasurable_stationaryOutputVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n N : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (θ₀ : Fin n → ℝ) :
    AEMeasurable (stationaryOutputVec n N u v θ₀) P := by
  have hΦ : AEMeasurable (stationaryDesignMatrix n N u) P :=
    aemeasurable_stationaryDesignMatrix hu
  have hV : AEMeasurable (firNoiseVec N v) P := aemeasurable_firNoiseVec hv
  have hlin : Measurable (fun Φ : Matrix (Fin N) (Fin n) ℝ ↦ Φ *ᵥ θ₀) :=
    measurable_matrix_mulVec.comp (measurable_id.prodMk measurable_const)
  rw [show stationaryOutputVec n N u v θ₀ =
      fun ω ↦ (stationaryDesignMatrix n N u ω) *ᵥ θ₀ + firNoiseVec N v ω
    from funext (stationaryOutputVec_def n N u v θ₀)]
  exact (hlin.comp_aemeasurable hΦ).add hV

/-- Borel measurability of the totalized OLS estimator `(Φ, Y) ↦ lsEstimator Φ Y`. -/
theorem measurable_lsEstimator {N n : ℕ} :
    Measurable (fun p : Matrix (Fin N) (Fin n) ℝ × (Fin N → ℝ) ↦ lsEstimator p.1 p.2) := by
  have htr : Measurable (fun Φ : Matrix (Fin N) (Fin n) ℝ ↦ Φᵀ) :=
    (Continuous.matrix_transpose continuous_id).measurable
  have hgram : Measurable (fun Φ : Matrix (Fin N) (Fin n) ℝ ↦ Φᵀ * Φ) :=
    TauCeti.measurable_matrix_mul.comp (htr.prodMk measurable_id)
  have hinv : Measurable (fun Φ : Matrix (Fin N) (Fin n) ℝ ↦ (Φᵀ * Φ)⁻¹) :=
    TauCeti.measurable_matrix_inv.comp hgram
  have hrhs : Measurable (fun p : Matrix (Fin N) (Fin n) ℝ × (Fin N → ℝ) ↦ p.1ᵀ *ᵥ p.2) :=
    measurable_matrix_mulVec.comp ((htr.comp measurable_fst).prodMk measurable_snd)
  have heq : (fun p : Matrix (Fin N) (Fin n) ℝ × (Fin N → ℝ) ↦ lsEstimator p.1 p.2) =
      fun p ↦ ((p.1ᵀ * p.1)⁻¹) *ᵥ (p.1ᵀ *ᵥ p.2) := by
    ext p i
    exact lsEstimator_apply p.1 p.2 i
  rw [heq]
  exact measurable_matrix_mulVec.comp ((hinv.comp measurable_fst).prodMk hrhs)

/-- Almost-everywhere measurability of `ω ↦ lsEstimator (Φ ω) (Y ω)` whenever `Φ` and `Y` are
`P`-almost everywhere measurable. -/
theorem aemeasurable_lsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N n : ℕ} {Φ : Ω → Matrix (Fin N) (Fin n) ℝ} {Y : Ω → Fin N → ℝ}
    (hΦ : AEMeasurable Φ P) (hY : AEMeasurable Y P) :
    AEMeasurable (fun ω ↦ lsEstimator (Φ ω) (Y ω)) P :=
  measurable_lsEstimator.comp_aemeasurable (hΦ.prodMk hY)

/-- Borel measurability of the OLS residual variance estimator
`(Φ, Y) ↦ lsNoiseVarEstimator Φ Y`. -/
theorem measurable_lsNoiseVarEstimator {N n : ℕ} :
    Measurable (fun p : Matrix (Fin N) (Fin n) ℝ × (Fin N → ℝ) ↦
      lsNoiseVarEstimator p.1 p.2) := by
  have heq : (fun p : Matrix (Fin N) (Fin n) ℝ × (Fin N → ℝ) ↦
      lsNoiseVarEstimator p.1 p.2) =
      fun p ↦ (∑ t : Fin N, (p.2 t - (p.1 *ᵥ lsEstimator p.1 p.2) t) ^ 2) /
        ((N : ℝ) - (n : ℝ)) := by
    ext p
    exact lsNoiseVarEstimator_apply p.1 p.2
  rw [heq]
  have hfit : Measurable (fun p : Matrix (Fin N) (Fin n) ℝ × (Fin N → ℝ) ↦
      p.1 *ᵥ lsEstimator p.1 p.2) :=
    measurable_matrix_mulVec.comp (measurable_fst.prodMk measurable_lsEstimator)
  have hsum : Measurable (fun p : Matrix (Fin N) (Fin n) ℝ × (Fin N → ℝ) ↦
      ∑ t : Fin N, (p.2 t - (p.1 *ᵥ lsEstimator p.1 p.2) t) ^ 2) :=
    Finset.measurable_sum Finset.univ fun t _ ↦
      (((measurable_pi_apply t).comp measurable_snd).sub
        ((measurable_pi_apply t).comp hfit)).pow_const 2
  exact hsum.div_const ((N : ℝ) - (n : ℝ))

/-- Almost-everywhere measurability of `ω ↦ lsNoiseVarEstimator (Φ ω) (Y ω)` whenever `Φ` and `Y`
are `P`-almost everywhere measurable. -/
theorem aemeasurable_lsNoiseVarEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N n : ℕ} {Φ : Ω → Matrix (Fin N) (Fin n) ℝ} {Y : Ω → Fin N → ℝ}
    (hΦ : AEMeasurable Φ P) (hY : AEMeasurable Y P) :
    AEMeasurable (fun ω ↦ lsNoiseVarEstimator (Φ ω) (Y ω)) P :=
  measurable_lsNoiseVarEstimator.comp_aemeasurable (hΦ.prodMk hY)

end AEMeasurabilityAPI

/-! ### 2. Section I OLS Optimality, Uniqueness, and Eventual Full Column Rank -/

section OLSOptimalityAndRank

/-- Global uniqueness of the OLS minimizer (Section I, eqs. (5a)–(5b)): when `Φᵀ * Φ` has
invertible determinant, `θ` minimizes `olsObjective Φ Y` over `ℝⁿ` if and only if
`θ = lsEstimator Φ Y`. -/
theorem isMinOn_olsObjective_iff_eq_lsEstimator {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (hGram : IsUnit (Φᵀ * Φ).det) (Y : Fin N → ℝ) (θ : Fin n → ℝ) :
    IsMinOn (olsObjective Φ Y) Set.univ θ ↔ θ = lsEstimator Φ Y := by
  have hG : IsUnit (gramMatrix Φ).det := by rwa [gramMatrix_def]
  simpa only [lsEstimator_def] using
    isMinOn_olsObjective_iff_eq_multipleOlsEstimate hG Y θ

/-- Global optimality of `lsEstimator Φ Y` when `Φᵀ * Φ` has invertible determinant. -/
theorem olsObjective_lsEstimator_le {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (hGram : IsUnit (Φᵀ * Φ).det) (Y : Fin N → ℝ) (θ : Fin n → ℝ) :
    olsObjective Φ Y (lsEstimator Φ Y) ≤ olsObjective Φ Y θ := by
  have hG : IsUnit (gramMatrix Φ).det := by rwa [gramMatrix_def]
  simpa only [lsEstimator_def] using olsObjective_multipleOlsEstimate_le hG Y θ

/-- Normal-equation closed form `lsEstimator Φ Y = (Φᵀ * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ Y)` (Section I,
eq. (5b)). -/
theorem lsEstimator_eq_inv_gram_mulVec {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (Y : Fin N → ℝ) :
    lsEstimator Φ Y = (Φᵀ * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ Y) := by
  rw [lsEstimator_def, multipleOlsEstimate_def, gramMatrix_def]

private theorem eventually_posDef_div_N_of_tendstoAE {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef)
    (hgram : TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω)) (fun _ ↦ S₀) P) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ((N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω)).PosDef := by
  filter_upwards [tendstoAE_iff.mp hgram] with ω hω
  refine hS₀.eventually_posDef_of_isHermitian hω (Eventually.of_forall fun N ↦ ?_)
  have hsymm : ((M N ω)ᵀ * M N ω).IsHermitian := by
    rw [← gramMatrix_def]
    exact gramMatrix_isSymm (M N ω)
  exact hsymm.smul (IsSelfAdjoint.all ((N : ℝ)⁻¹))

private theorem eventually_posDef_of_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    (hpos : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ((N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω)).PosDef) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ((M N ω)ᵀ * M N ω).PosDef := by
  filter_upwards [hpos] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with N hN_pos hN1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have heq : (M N ω)ᵀ * M N ω = (N : ℝ) • ((N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω)) := by
    rw [smul_smul, mul_inv_cancel₀ hN0, one_smul]
  rw [heq]
  exact hN_pos.smul hN_pos_real

private theorem eventually_isUnit_det_of_posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    (hpos : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ((M N ω)ᵀ * M N ω).PosDef) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, IsUnit ((M N ω)ᵀ * M N ω).det := by
  filter_upwards [hpos] with ω hω
  filter_upwards [hω] with N hN
  exact isUnit_iff_ne_zero.mpr hN.det_pos.ne'

/-- Eventual positive definiteness of the normalized stationary Gram matrix
$(\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}}) / N$. -/
theorem eventually_posDef_stationaryGram_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)).PosDef :=
  eventually_posDef_div_N_of_tendstoAE (fun N ω ↦ stationaryDesignMatrix n N u ω)
    hu.posDef_cov (tendstoAE_stationaryGram_div_N hu)

/-- Eventual positive definiteness of the stationary Gram matrix
$\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}}$. -/
theorem eventually_posDef_stationaryGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω).PosDef :=
  eventually_posDef_of_div_N (fun N ω ↦ stationaryDesignMatrix n N u ω)
    (eventually_posDef_stationaryGram_div_N hu)

/-- Eventual full column rank (`IsUnit det`) of the stationary Gram matrix
$\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}}$. -/
theorem eventually_isUnit_det_stationaryGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      IsUnit ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω).det :=
  eventually_isUnit_det_of_posDef (fun N ω ↦ stationaryDesignMatrix n N u ω)
    (eventually_posDef_stationaryGram hu)

/-- Eventual positive definiteness of the normalized pre-windowed Gram matrix
$(\Phi^\top \Phi) / N$. -/
theorem eventually_posDef_gram_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)).PosDef :=
  eventually_posDef_div_N_of_tendstoAE (fun N ω ↦ firDesignMatrix n N u ω)
    hu.posDef_cov (tendstoAE_gram_div_N hu)

/-- Eventual positive definiteness of the pre-windowed Gram matrix $\Phi^\top \Phi$. -/
theorem eventually_posDef_gram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω).PosDef :=
  eventually_posDef_of_div_N (fun N ω ↦ firDesignMatrix n N u ω)
    (eventually_posDef_gram_div_N hu)

/-- Eventual full column rank (`IsUnit det`) of the pre-windowed Gram matrix
$\Phi^\top \Phi$. -/
theorem eventually_isUnit_det_gram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      IsUnit ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω).det :=
  eventually_isUnit_det_of_posDef (fun N ω ↦ firDesignMatrix n N u ω)
    (eventually_posDef_gram hu)

private theorem eventually_ae_lsEstimator_sub_true_of_isUnit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    (v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ)
    (hunit : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, IsUnit ((M N ω)ᵀ * M N ω).det) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      lsEstimator (M N ω) ((M N ω) *ᵥ θ₀ + firNoiseVec N v ω) - θ₀ =
        ((N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) *ᵥ
          ((N : ℝ)⁻¹ • ((M N ω)ᵀ *ᵥ firNoiseVec N v ω)) := by
  filter_upwards [hunit] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with N hGram hN1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [lsEstimator_sub_true_eq (M N ω) θ₀ (firNoiseVec N v ω) hGram,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hN0, one_smul]

/-- Eventual almost-everywhere LS error decomposition (stationary design, Section II eq. (7)):
$\hat{\theta}^{\mathrm{LS}} - \theta_0 =
N (\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}})^{-1} (\Phi_{\mathrm{stat}}^\top V / N)$. -/
theorem eventually_ae_stationary_lsEstimator_sub_true_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ}
    {σ_e_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P) (v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      lsEstimator (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω) - θ₀ =
        ((N : ℝ) • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)⁻¹) *ᵥ
          ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) := by
  simpa only [stationaryOutputVec_def] using
    eventually_ae_lsEstimator_sub_true_of_isUnit (fun N ω ↦ stationaryDesignMatrix n N u ω)
      v θ₀ (eventually_isUnit_det_stationaryGram hu)

/-- Eventual almost-everywhere LS error decomposition (pre-windowed FIR design, Section II
eq. (7)):
$\hat{\theta}^{\mathrm{LS}} - \theta_0 =
N (\Phi^\top \Phi)^{-1} (\Phi^\top V / N)$. -/
theorem eventually_ae_lsEstimator_sub_true_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ}
    {σ_e_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P) (v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      lsEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) - θ₀ =
        ((N : ℝ) • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)⁻¹) *ᵥ
          ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)) := by
  simpa only [firOutputVec_def] using
    eventually_ae_lsEstimator_sub_true_of_isUnit (fun N ω ↦ firDesignMatrix n N u ω)
      v θ₀ (eventually_isUnit_det_gram hu)

/-- Eventual almost-everywhere global uniqueness of `lsEstimator` as the minimizer of
`olsObjective` for the stationary FIR model. -/
theorem eventually_ae_isMinOn_olsObjective_stationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ}
    {σ_e_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P) (v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ θ : Fin n → ℝ,
      IsMinOn (olsObjective (stationaryDesignMatrix n N u ω)
        (stationaryOutputVec n N u v θ₀ ω)) Set.univ θ ↔
        θ = lsEstimator (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω) := by
  filter_upwards [eventually_isUnit_det_stationaryGram hu] with ω hω
  filter_upwards [hω] with N hGram θ
  exact isMinOn_olsObjective_iff_eq_lsEstimator _ hGram _ θ

/-- Eventual almost-everywhere global uniqueness of `lsEstimator` as the minimizer of
`olsObjective` for the pre-windowed FIR model. -/
theorem eventually_ae_isMinOn_olsObjective_fir {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ}
    {σ_e_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P) (v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ θ : Fin n → ℝ,
      IsMinOn (olsObjective (firDesignMatrix n N u ω)
        (firOutputVec n N u v θ₀ ω)) Set.univ θ ↔
        θ = lsEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) := by
  filter_upwards [eventually_isUnit_det_gram hu] with ω hω
  filter_upwards [hω] with N hGram θ
  exact isMinOn_olsObjective_iff_eq_lsEstimator _ hGram _ θ

end OLSOptimalityAndRank

/-! ### 3. Deterministic Residual Quadratic Identity (Appendix A.2 Eq. (919)) -/

section ResidualQuadraticIdentity

/-- Deterministic residual quadratic identity (Appendix A.2 eq. (919)): in the linear regression
model $Y = \Phi \theta_0 + V$ with nonsingular Gram matrix $\Phi^\top \Phi$, the minimum residual
sum of squares satisfies
$\|Y - \Phi \hat{\theta}^{\mathrm{LS}}\|_2^2 = V^\top V -
(\hat{\theta}^{\mathrm{LS}} - \theta_0)^\top \Phi^\top V$. -/
theorem olsObjective_lsEstimator_eq_sub_dotProduct {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (θ₀ : Fin n → ℝ) (V : Fin N → ℝ) (hGram : IsUnit (Φᵀ * Φ).det) :
    olsObjective Φ (Φ *ᵥ θ₀ + V) (lsEstimator Φ (Φ *ᵥ θ₀ + V)) =
      dotProduct V V - dotProduct (lsEstimator Φ (Φ *ᵥ θ₀ + V) - θ₀) (Φᵀ *ᵥ V) := by
  let Y := Φ *ᵥ θ₀ + V
  let r := multipleOlsResidual Φ Y
  have hG : IsUnit (gramMatrix Φ).det := by rwa [gramMatrix_def]
  have horth : Φᵀ *ᵥ r = 0 := transpose_mulVec_multipleOlsResidual hG Y
  have hobj : olsObjective Φ Y (lsEstimator Φ Y) = dotProduct r r := by
    rw [lsEstimator_def, olsObjective_multipleOlsEstimate]
    simp only [r, dotProduct, sq]
  have hr_eq : r = V - Φ *ᵥ (lsEstimator Φ Y - θ₀) := by
    ext t
    simp only [r, multipleOlsResidual_apply, lsEstimator_def, Y, Matrix.mulVec_sub,
      Pi.add_apply, Pi.sub_apply]
    ring
  have hdot_fit : dotProduct r (Φ *ᵥ (lsEstimator Φ Y - θ₀)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, horth, zero_dotProduct]
  have hdot_V : dotProduct r V =
      dotProduct V V - dotProduct (lsEstimator Φ Y - θ₀) (Φᵀ *ᵥ V) := by
    rw [hr_eq, sub_dotProduct, dotProduct_comm (Φ *ᵥ (lsEstimator Φ Y - θ₀)) V,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm (Φᵀ *ᵥ V)]
  calc
    olsObjective Φ Y (lsEstimator Φ Y) = dotProduct r r := hobj
    _ = dotProduct r (V - Φ *ᵥ (lsEstimator Φ Y - θ₀)) := by conv_lhs => rhs; rw [hr_eq]
    _ = dotProduct r V - dotProduct r (Φ *ᵥ (lsEstimator Φ Y - θ₀)) := dotProduct_sub _ _ _
    _ = dotProduct V V - dotProduct (lsEstimator Φ Y - θ₀) (Φᵀ *ᵥ V) := by
      rw [hdot_fit, sub_zero, hdot_V]

end ResidualQuadraticIdentity

/-! ### 4. Theorem 2 Almost-Sure Consistency (Eqs. (16a)–(16c)) and Eq. (22a) -/

section TheoremTwoAlmostSureConsistency

private theorem tendstoAE_N_mul_inv_of_gram_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ) {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef)
    (hgram : TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω)) (fun _ ↦ S₀) P) :
    TendstoAE (fun N ω ↦ (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) (fun _ ↦ S₀⁻¹) P := by
  rw [tendstoAE_iff] at hgram ⊢
  filter_upwards [hgram] with ω hω
  have hinv := hS₀.tendsto_inv hω
  have hev_unit := hS₀.eventually_isUnit hω
  refine hinv.congr' ?_
  filter_upwards [hev_unit, eventually_ge_atTop 1] with N hUnit hN1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA_unit : IsUnit ((M N ω)ᵀ * M N ω).det := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    rw [Matrix.det_smul] at hdet
    have hpow : IsUnit (((N : ℝ)⁻¹) ^ Fintype.card (Fin n)) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hN0)).pow _
    exact (IsUnit.mul_iff.mp hdet).2
  let : Invertible ((N : ℝ)⁻¹ : ℝ) := invertibleOfNonzero (inv_ne_zero hN0)
  rw [Matrix.inv_smul ((M N ω)ᵀ * M N ω) (N : ℝ)⁻¹ hA_unit]
  simp [invOf_eq_inv]

/-- **Almost-sure inverse Gram convergence (stationary design, Theorem 2 eq. (16a))**:
$N (\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}})^{-1} \to \Sigma^{-1}$ almost surely as
$N \to \infty$. -/
theorem tendstoAE_N_mul_inv_stationaryGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    TendstoAE
      (fun N ω ↦ (N : ℝ) • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)⁻¹)
      (fun _ ↦ (inputCovMatrix n σ_e_sq h)⁻¹) P :=
  tendstoAE_N_mul_inv_of_gram_div_N (fun N ω ↦ stationaryDesignMatrix n N u ω) hu.posDef_cov
    (tendstoAE_stationaryGram_div_N hu)

/-- **Almost-sure inverse Gram convergence (pre-windowed FIR design, Theorem 2 eq. (16a))**:
$N (\Phi^\top \Phi)^{-1} \to \Sigma^{-1}$ almost surely as $N \to \infty$. -/
theorem tendstoAE_N_mul_inv_gram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    TendstoAE (fun N ω ↦ (N : ℝ) • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)⁻¹)
      (fun _ ↦ (inputCovMatrix n σ_e_sq h)⁻¹) P :=
  tendstoAE_N_mul_inv_of_gram_div_N (fun N ω ↦ firDesignMatrix n N u ω) hu.posDef_cov
    (tendstoAE_gram_div_N hu)

private theorem tendstoAE_sqrt_N_mul_inv_of_N_mul_inv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hNinv : TendstoAE (fun N ω ↦ (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) (fun _ ↦ S₀⁻¹) P) :
    TendstoAE (fun N ω ↦ Real.sqrt (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) (fun _ ↦ 0) P := by
  have hprod : TendstoAE
      (fun N ω ↦ (Real.sqrt (N : ℝ))⁻¹ • ((N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹))
      (fun _ ↦ (0 : ℝ) • S₀⁻¹) P :=
    (tendstoAE_iff.mpr (ae_of_all _ fun _ ↦ tendsto_inv_sqrt_nat)).smul hNinv
  refine hprod.congr_eventually (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ zero_smul ℝ _)
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hs : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN1)
  have hsq : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
    calc
      (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ)
          = (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
      _ = ((Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := by
            rw [mul_assoc]
      _ = Real.sqrt (N : ℝ) := by rw [inv_mul_cancel₀ hs, one_mul]
  rw [smul_smul, hsq]

/-- **Almost-sure vanishing of $\sqrt{N} (\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}})^{-1}$
(Section IV eq. (22a))**:
$\sqrt{N} (\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}})^{-1} \to 0$ almost surely as
$N \to \infty$. -/
theorem tendstoAE_sqrt_N_mul_inv_stationaryGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    TendstoAE
      (fun N ω ↦ Real.sqrt (N : ℝ) •
        ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)⁻¹)
      (fun _ ↦ 0) P :=
  tendstoAE_sqrt_N_mul_inv_of_N_mul_inv (fun N ω ↦ stationaryDesignMatrix n N u ω)
    (tendstoAE_N_mul_inv_stationaryGram hu)

/-- **Almost-sure vanishing of $\sqrt{N} (\Phi^\top \Phi)^{-1}$ (Section IV eq. (22a))**:
$\sqrt{N} (\Phi^\top \Phi)^{-1} \to 0$ almost surely as $N \to \infty$. -/
theorem tendstoAE_sqrt_N_mul_inv_gram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    TendstoAE
      (fun N ω ↦ Real.sqrt (N : ℝ) • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)⁻¹)
      (fun _ ↦ 0) P :=
  tendstoAE_sqrt_N_mul_inv_of_N_mul_inv (fun N ω ↦ firDesignMatrix n N u ω)
    (tendstoAE_N_mul_inv_gram hu)

private theorem tendstoAE_lsEstimator_of_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ) (v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hNinv : TendstoAE (fun N ω ↦ (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) (fun _ ↦ S₀⁻¹) P)
    (hcross : TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ • ((M N ω)ᵀ *ᵥ firNoiseVec N v ω)) (fun _ ↦ 0) P)
    (hsub : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      lsEstimator (M N ω) ((M N ω) *ᵥ θ₀ + firNoiseVec N v ω) - θ₀ =
        ((N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) *ᵥ
          ((N : ℝ)⁻¹ • ((M N ω)ᵀ *ᵥ firNoiseVec N v ω))) :
    TendstoAE (fun N ω ↦ lsEstimator (M N ω) ((M N ω) *ᵥ θ₀ + firNoiseVec N v ω))
      (fun _ ↦ θ₀) P := by
  have hmulVec_cont : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ p.1 *ᵥ p.2) :=
    continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
  rw [tendstoAE_iff] at hNinv hcross ⊢
  filter_upwards [hNinv, hcross, hsub] with ω hω_inv hω_cross hω_sub
  have hprod : Tendsto (fun N : ℕ ↦ ((N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) *ᵥ
      ((N : ℝ)⁻¹ • ((M N ω)ᵀ *ᵥ firNoiseVec N v ω))) atTop (𝓝 (S₀⁻¹ *ᵥ 0)) :=
    (hmulVec_cont.continuousAt.tendsto).comp (hω_inv.prodMk_nhds hω_cross)
  rw [Matrix.mulVec_zero] at hprod
  have hlim := (tendsto_const_nhds (x := θ₀)).add hprod
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hω_sub] with N hN
  rw [← hN, add_sub_cancel]

/-- **Almost-sure consistency of the OLS estimator (stationary design, Theorem 2 eq. (16b))**:
$\hat{\theta}^{\mathrm{LS}} \to \theta_0$ almost surely as $N \to \infty$. -/
theorem tendstoAE_stationary_lsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ)
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    TendstoAE
      (fun N ω ↦ lsEstimator (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω))
      (fun _ ↦ θ₀) P := by
  simpa only [stationaryOutputVec_def] using
    tendstoAE_lsEstimator_of_blocks (fun N ω ↦ stationaryDesignMatrix n N u ω) v θ₀
      (tendstoAE_N_mul_inv_stationaryGram hu) (tendstoAE_stationaryCross_div_N hu hv hind)
      (by simpa only [stationaryOutputVec_def] using
        eventually_ae_stationary_lsEstimator_sub_true_eq hu v θ₀)

/-- **Almost-sure consistency of the OLS estimator (pre-windowed FIR design, Theorem 2
eq. (16b))**:
$\hat{\theta}^{\mathrm{LS}} \to \theta_0$ almost surely as $N \to \infty$. -/
theorem tendstoAE_lsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ)
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    TendstoAE
      (fun N ω ↦ lsEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω))
      (fun _ ↦ θ₀) P := by
  simpa only [firOutputVec_def] using
    tendstoAE_lsEstimator_of_blocks (fun N ω ↦ firDesignMatrix n N u ω) v θ₀
      (tendstoAE_N_mul_inv_gram hu) (tendstoAE_cross_div_N hu hv hind)
      (by simpa only [firOutputVec_def] using
        eventually_ae_lsEstimator_sub_true_eq hu v θ₀)

private theorem tendstoAE_lsNoiseVarEstimator_of_blocks {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ) (v : ℤ → Ω → ℝ)
    (θ₀ : Fin n → ℝ) {σ_sq : ℝ}
    (hunit : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, IsUnit ((M N ω)ᵀ * M N ω).det)
    (hcross : TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ • ((M N ω)ᵀ *ᵥ firNoiseVec N v ω)) (fun _ ↦ 0) P)
    (hvv : TendstoAE (fun N ω ↦ dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ))
      (fun _ ↦ σ_sq) P)
    (hθ : TendstoAE (fun N ω ↦ lsEstimator (M N ω) ((M N ω) *ᵥ θ₀ + firNoiseVec N v ω))
      (fun _ ↦ θ₀) P) :
    TendstoAE
      (fun N ω ↦ lsNoiseVarEstimator (M N ω) ((M N ω) *ᵥ θ₀ + firNoiseVec N v ω))
      (fun _ ↦ σ_sq) P := by
  have hN_ratio : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - (n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (1 - (n : ℝ) * (N : ℝ)⁻¹)) atTop
        (𝓝 ((1 : ℝ) / (1 - (n : ℝ) * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_nat))
        (by norm_num)
    norm_num at h1
    refine h1.congr' ((eventually_ge_atTop (n + 1)).mono fun N hN ↦ ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  have hdot_cont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotProduct p.1 p.2) := by
    simp only [dotProduct]
    fun_prop
  rw [tendstoAE_iff] at hcross hvv hθ ⊢
  filter_upwards [hunit, hcross, hvv, hθ] with ω hω_unit hω_cross hω_vv hω_θ
  have hθ_sub : Tendsto (fun N : ℕ ↦
      lsEstimator (M N ω) ((M N ω) *ᵥ θ₀ + firNoiseVec N v ω) - θ₀) atTop (𝓝 0) := by
    simpa only [sub_self] using hω_θ.sub (tendsto_const_nhds (x := θ₀))
  have hdot_lim : Tendsto (fun N : ℕ ↦
      dotProduct (lsEstimator (M N ω) ((M N ω) *ᵥ θ₀ + firNoiseVec N v ω) - θ₀)
        ((N : ℝ)⁻¹ • ((M N ω)ᵀ *ᵥ firNoiseVec N v ω))) atTop (𝓝 0) := by
    have h := (hdot_cont.continuousAt.tendsto).comp (hθ_sub.prodMk_nhds hω_cross)
    simpa only [Function.comp_def, dotProduct_zero] using h
  have hlim := hN_ratio.mul (hω_vv.sub hdot_lim)
  rw [sub_zero, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hω_unit, eventually_ge_atTop (n + 1)] with N hGram hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNn : (N : ℝ) - (n : ℝ) ≠ 0 := by
    have hlt : (n : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : n < N)
    linarith
  rw [lsNoiseVarEstimator_def, olsObjective_lsEstimator_eq_sub_dotProduct (M N ω) θ₀
    (firNoiseVec N v ω) hGram, dotProduct_smul, smul_eq_mul]
  field_simp [hN0, hNn]

/-- **Almost-sure consistency of the OLS residual noise variance estimator (stationary design,
Theorem 2 eq. (16c))**:
$\widehat{\sigma^2} \to \sigma^2$ almost surely as $N \to \infty$. -/
theorem tendstoAE_stationary_lsNoiseVarEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ)
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    TendstoAE
      (fun N ω ↦ lsNoiseVarEstimator (stationaryDesignMatrix n N u ω)
        (stationaryOutputVec n N u v θ₀ ω))
      (fun _ ↦ σ_sq) P := by
  simpa only [stationaryOutputVec_def] using
    tendstoAE_lsNoiseVarEstimator_of_blocks (fun N ω ↦ stationaryDesignMatrix n N u ω) v θ₀
      (eventually_isUnit_det_stationaryGram hu) (tendstoAE_stationaryCross_div_N hu hv hind)
      (tendstoAE_noise_sq_div_N hv)
      (by simpa only [stationaryOutputVec_def] using
        tendstoAE_stationary_lsEstimator θ₀ hu hv hind)

/-- **Almost-sure consistency of the OLS residual noise variance estimator (pre-windowed FIR
design, Theorem 2 eq. (16c))**:
$\widehat{\sigma^2} \to \sigma^2$ almost surely as $N \to \infty$. -/
theorem tendstoAE_lsNoiseVarEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ)
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    TendstoAE
      (fun N ω ↦ lsNoiseVarEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω))
      (fun _ ↦ σ_sq) P := by
  simpa only [firOutputVec_def] using
    tendstoAE_lsNoiseVarEstimator_of_blocks (fun N ω ↦ firDesignMatrix n N u ω) v θ₀
      (eventually_isUnit_det_gram hu) (tendstoAE_cross_div_N hu hv hind)
      (tendstoAE_noise_sq_div_N hv)
      (by simpa only [firOutputVec_def] using
        tendstoAE_lsEstimator θ₀ hu hv hind)

end TheoremTwoAlmostSureConsistency

end Papers.arxiv_2112_10319.FIRLeastSquares
