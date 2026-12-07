module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import Papers.arxiv_2104_06355.SimpleAsymptotics

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Minimax Inner Bounds, Bayes Mixture Lower Bound, and Commuting Classes for `arXiv:2104.06355v1`

This module formalizes the minimax inner-bound theory from Sections 1 and 3 of M. V. Burnashev,
*"On Minimax Detection of Gaussian Stochastic Sequences and Gaussian Stationary Signals"*
(`arXiv:2104.06355v1`):

* **Theorem 1 inner bound** (`missProbMatrix_acceptRegion_le_exp_mul_fFactor`,
  `theorem_1_inner_bound`, `theorem_1_inner_bound_tendsto`): uniform `fFactor ≤ exp(o(n))`
  control yields `LRTRateClass` and `MinimaxRateClass` with common exponent `-L / 2`
  (Eq. (48), Eq. (51), Eq. (25)).
* **Bayes mixture strong data-processing step** (`bayesMixtureDensity`, `bayesMissProb`,
  `bayesMixtureMeasure`, `klDivMixture`, `klDivMixture_eq_klDivOne_sub_integral`,
  `bayesMissProb_ge_strong_data_processing`): Burnashev's two-point mixture density
  Eq. (54)–Eq. (63) and its `binaryKL_measureReal_le_klDiv` lower bound
  Eq. (59).
* **Commuting inner classes, repaired Theorem 2, and Remark 2** (`repairedCommClass`,
  `convex_repairedCommClass`, `repaired_theorem_2`, `remark_2_core_class`): convexity via
  `Matrix.log_det_convex_combination_ge`, simultaneous-eigenvalue form Eq. (27), and
  the unit-threshold core class Eq. (30).
* **Repaired Proposition 1 and Remark 3** (`repaired_proposition_1_enlargement`,
  `repaired_proposition_1_eq`, `repaired_remark_3_commuting_convexHull`): asymptotic equivalence
  Eq. (31) under `AssumptionI`/`AssumptionII` on `{M0 n}` and `M0 n ∈ ℳ n`, and convex
  hull invariance inside `repairedCommClass`.

## Source correspondence

* `main.tex`, Section 1 (Eq. (23)–Eq. (32),
  Theorem 1, Remark 1, Theorem 2, Remark 2, Proposition 1, Remark 3) and Section 3
  (Eq. (48)–Eq. (79)).

## Formalization Notes

Theorem 2 (Eq. (29)), Remark 2 (Eq. (30)), Proposition 1 (Eq. (31),
Eq. (32)), and Remark 3 (`conv ℳ_n`) are stated in their repaired forms with explicit
compatibility `1 + V⁻¹ - M⁻¹ > 0`, upper bound `f(M, V) ≤ exp(o(n))`, `AssumptionI`/`II` on
`{M0 n}`, membership `M0 n ∈ ℳ n` for three-way limit equality in Eq. (31), and
commutativity with `M0` for convex-hull preservation.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

/-! ### 1. Theorem 1 inner bound (Eq. (48), Eq. (51), Eq. (25)) -/

/-- Algebraic cancellation `1 + M⁻¹ - M⁻¹ = 1`. -/
theorem one_add_inv_sub_inv_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    1 + M⁻¹ - M⁻¹ = (1 : Matrix (Fin n) (Fin n) ℝ) :=
  add_sub_cancel_right 1 M⁻¹

/-- Self-compatibility factor `f(M, M) = 1` for any positive-definite matrix `M`. -/
theorem fFactor_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    fFactor M M = 1 := by
  have hM_mul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hmat : 1 + M * (1 - M⁻¹) = M := by
    rw [mul_sub, Matrix.mul_one, hM_mul]
    abel
  rw [fFactor_def, hmat, div_self (Real.rpow_pos_of_pos hM.det_pos _).ne']

/-- Integrability of the likelihood ratio `p_V / p_M` under `P_{I_n}` when `M, V` and
`I_n + V⁻¹ - M⁻¹` are positive definite. -/
theorem integrable_pdfRatio_noiseLaw {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hV : V.PosDef) (hcompat : (1 + V⁻¹ - M⁻¹).PosDef) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      multivariateGaussianPDFReal 0 V y / multivariateGaussianPDFReal 0 M y) (noiseLaw n) := by
  have hA : (V⁻¹ - M⁻¹).IsHermitian := hV.inv.1.sub hM.inv.1
  have hmat : 1 - (2 * (-2⁻¹ : ℝ)) • (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ) * (V⁻¹ - M⁻¹) *
      CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 + V⁻¹ - M⁻¹ := by
    rw [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one,
      show (2 * (-2⁻¹ : ℝ)) = -1 by norm_num, neg_one_smul, sub_neg_eq_add, add_sub_assoc]
  have hsqrt : (1 - (2 * (-2⁻¹ : ℝ)) • (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ) * (V⁻¹ - M⁻¹) *
      CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ))).PosDef := by
    rw [hmat]
    exact hcompat
  have hmem : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-2⁻¹ * ⟪y, (V⁻¹ - M⁻¹).toEuclideanLin y⟫)) (noiseLaw n) := by
    rw [noiseLaw_def]
    exact (mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff 1 hA (-2⁻¹)).mpr hsqrt
  have hpt : (fun y : EuclideanSpace ℝ (Fin n) ↦
      multivariateGaussianPDFReal 0 V y / multivariateGaussianPDFReal 0 M y) =
      fun y ↦ (M.det / V.det) ^ (1 / 2 : ℝ) *
        Real.exp (-2⁻¹ * ⟪y, (V⁻¹ - M⁻¹).toEuclideanLin y⟫) := by
    ext y
    rw [pdfRatio_eq_exp_llrPair hV hM y, llrPair_def, mul_add, Real.exp_add]
    have hlog : Real.exp (2⁻¹ * Real.log (M.det / V.det)) = (M.det / V.det) ^ (1 / 2 : ℝ) := by
      rw [show (2⁻¹ : ℝ) * Real.log (M.det / V.det) =
          Real.log (M.det / V.det) * (1 / 2 : ℝ) by ring,
        ← Real.rpow_def_of_pos (div_pos hM.det_pos hV.det_pos)]
    have hquad : 2⁻¹ * ⟪y, (M⁻¹ - V⁻¹).toEuclideanLin y⟫ =
        -2⁻¹ * ⟪y, (V⁻¹ - M⁻¹).toEuclideanLin y⟫ := by
      simp only [map_sub, LinearMap.sub_apply, inner_sub_right]
      ring
    rw [hlog, hquad]
  rw [hpt]
  exact hmem.const_mul _

/-- Non-asymptotic LRT miss-probability bound Eq. (48) for an alternative covariance `V`:
`Q_V({ f_M ≥ D(I_n || M) - μ }) ≤ exp(-D(I_n || M) + μ) * f(M, V)`. -/
theorem missProbMatrix_acceptRegion_le_exp_mul_fFactor {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hV : V.PosDef) (hcompat : (1 + V⁻¹ - M⁻¹).PosDef) (μ : ℝ) :
    missProbMatrix (acceptRegion M (klDivOne M - μ)) V ≤
      Real.exp (-klDivOne M + μ) * fFactor M V := by
  let A : Set (EuclideanSpace ℝ (Fin n)) := acceptRegion M (klDivOne M - μ)
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    multivariateGaussianPDFReal 0 V y / multivariateGaussianPDFReal 0 M y
  have hr_meas : Measurable (fun y ↦ ENNReal.ofReal (r y)) :=
    ((measurable_multivariateGaussianPDFReal 0 V).div
      (measurable_multivariateGaussianPDFReal 0 M)).ennreal_ofReal
  have hnoise_eq : noiseLaw n = volume.withDensity (multivariateGaussianPDF 0 1) := by
    rw [noiseLaw_def, multivariateGaussian_eq_withDensity Matrix.PosDef.one]
  have hle_lint : ∫⁻ y in A, multivariateGaussianPDF 0 V y ∂volume ≤
      ENNReal.ofReal (Real.exp (-klDivOne M + μ)) *
        ∫⁻ y, multivariateGaussianPDF 0 1 y * ENNReal.ofReal (r y) ∂volume := by
    have hset : ∫⁻ y in A, multivariateGaussianPDF 0 V y ∂volume ≤
        ∫⁻ y in A, ENNReal.ofReal (Real.exp (-klDivOne M + μ)) *
          (multivariateGaussianPDF 0 1 y * ENNReal.ofReal (r y)) ∂volume := by
      refine setLIntegral_mono_ae
        (measurable_const.mul
          ((measurable_multivariateGaussianPDF 0 1).mul hr_meas)).aemeasurable ?_
      filter_upwards with y hy
      dsimp only [A] at hy
      rw [acceptRegion_def, Set.mem_ofPred_eq] at hy
      have hp1 : 0 < multivariateGaussianPDFReal 0 1 y :=
        multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 y
      have hpM : 0 < multivariateGaussianPDFReal 0 M y :=
        multivariateGaussianPDFReal_pos hM.det_pos 0 y
      have hp1_nn : 0 ≤ multivariateGaussianPDFReal 0 1 y := hp1.le
      have hr_nn : 0 ≤ r y :=
        div_nonneg (multivariateGaussianPDFReal_nonneg 0 V y) hpM.le
      have hy_eq : multivariateGaussianPDFReal 0 V y =
          Real.exp (-llrFun M y) * (multivariateGaussianPDFReal 0 1 y * r y) := by
        dsimp only [r]
        rw [multivariateGaussianPDFReal_eq_noise_mul_exp hM y]
        field_simp [hpM.ne', hp1.ne']
      have hy_le : multivariateGaussianPDFReal 0 V y ≤
          Real.exp (-klDivOne M + μ) * (multivariateGaussianPDFReal 0 1 y * r y) := by
        rw [hy_eq]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
          (mul_nonneg hp1_nn hr_nn)
      rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
        ← ENNReal.ofReal_mul hp1_nn,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal hy_le
    refine hset.trans ?_
    refine (setLIntegral_le_lintegral A _).trans_eq ?_
    exact lintegral_const_mul _ ((measurable_multivariateGaussianPDF 0 1).mul hr_meas)
  have hlhs_eq : missProbMatrix A V =
      (∫⁻ y in A, multivariateGaussianPDF 0 V y ∂volume).toReal := by
    rw [missProbMatrix_def, altLaw_def, multivariateGaussian_eq_withDensity hV,
      measureReal_def, withDensity_apply _ (measurableSet_acceptRegion M _)]
  have hrhs_eq : ∫⁻ y, multivariateGaussianPDF 0 1 y * ENNReal.ofReal (r y) ∂volume =
      ENNReal.ofReal (fFactor M V) := by
    have hmul := (lintegral_withDensity_eq_lintegral_mul volume
      (measurable_multivariateGaussianPDF 0 1) hr_meas).symm
    simp only [Pi.mul_apply] at hmul
    rw [hmul, ← hnoise_eq, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_pdfRatio_noiseLaw hM hV hcompat)
        (Eventually.of_forall fun y ↦
          div_nonneg (multivariateGaussianPDFReal_nonneg 0 V y)
            (multivariateGaussianPDFReal_nonneg 0 M y)),
      integral_pdfRatio_noiseLaw_eq_fFactor hM hV hcompat]
  rw [hrhs_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hle_lint
  rw [hlhs_eq]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint
  have hf_nn : 0 ≤ fFactor M V := (fFactor_pos hM hV hcompat).le
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hf_nn)] at hto

/-- Convergence of the LRT, simple, and minimax exponential decay rates to `-L / 2` under the
Theorem 1 inner-bound hypotheses (Eqs. (25), (67), (70) at `main.tex:457-478, 888-892`). -/
theorem theorem_1_inner_bound_tendsto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L)) (hII : AssumptionII (fun n ↦ {M n}))
    {𝒱 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hmem : ∀ n, M n ∈ 𝒱 n)
    (hcompat : ∀ n, ∀ V ∈ 𝒱 n, V.PosDef ∧ (1 + V⁻¹ - (M n)⁻¹).PosDef)
    (hf : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒱 n, fFactor (M n) V ≤ Real.exp (δ * (n : ℝ))) :
    let D : ∀ n, Set (EuclideanSpace ℝ (Fin n)) :=
      fun n ↦ acceptRegion (M n) (klDivOne (M n) - mu0 α (M n))
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M n))) atTop (𝓝 (-L / 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (missProb (D n) (𝒱 n))) atTop (𝓝 (-L / 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (𝒱 n))) atTop (𝓝 (-L / 2)) := by
  intro D
  have hlim_simple :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M n))) atTop (𝓝 (-L / 2)) :=
    tendsto_log_simpleMissProb_div_n hI hII hα0 hα1
  have hkl_tend : Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹ * klDivOne (M n)) atTop (𝓝 (-L / 2)) :=
    (tendsto_stein_limit hI hII).1
  have hpos_M : ∀ n, ∀ X ∈ ({M n} : Set (Matrix (Fin n) (Fin n) ℝ)), X.PosDef :=
    fun n X hX ↦ by rw [Set.mem_singleton_iff.mp hX]; exact (hcompat n (M n) (hmem n)).1
  have hlim_D :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (missProb (D n) (𝒱 n))) atTop (𝓝 (-L / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N_s, hN_s⟩ := Metric.tendsto_atTop.mp hlim_simple ε hε
    obtain ⟨N_kl, hN_kl⟩ := Metric.tendsto_atTop.mp hkl_tend (ε / 3) (by linarith)
    obtain ⟨N_mu, hN_mu⟩ :=
      assumptionII_mu0_div_n_tendsto_zero hII hpos_M hα0 hα1 (ε / 3) (by linarith)
    obtain ⟨N_f, hN_f⟩ := eventually_atTop.mp (hf (ε / 3) (by linarith))
    refine ⟨max (max N_s N_kl) (max N_mu (max N_f 1)), fun n hn ↦ ?_⟩
    have hn_s : N_s ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_kl : N_kl ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_mu : N_mu ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_f : N_f ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn1 : 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hMn : (M n).PosDef := (hcompat n (M n) (hmem n)).1
    have hsm_pos : 0 < simpleMissProb α (M n) := simpleMissProb_pos hα0.le hα1 hMn
    have hD_feas : MeasurableSet (D n) ∧ falseAlarmProb (D n) ≤ α :=
      ⟨measurableSet_acceptRegion (M n) _, falseAlarmProb_acceptRegion_mu0_le hα0 hα1 (M n)⟩
    have hsm_le_D : simpleMissProb α (M n) ≤ missProb (D n) (𝒱 n) :=
      (simpleMissProb_le_missProbMatrix hD_feas.1 hD_feas.2).trans
        (missProbMatrix_le_missProb (hmem n))
    have hD_pos : 0 < missProb (D n) (𝒱 n) := hsm_pos.trans_le hsm_le_D
    have hlow : -L / 2 - ε < (n : ℝ)⁻¹ * Real.log (missProb (D n) (𝒱 n)) := by
      have hs := abs_lt.mp (by simpa [Real.dist_eq] using hN_s n hn_s)
      have hlog_le : Real.log (simpleMissProb α (M n)) ≤ Real.log (missProb (D n) (𝒱 n)) :=
        Real.log_le_log hsm_pos hsm_le_D
      have hmul_le : (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M n)) ≤
          (n : ℝ)⁻¹ * Real.log (missProb (D n) (𝒱 n)) :=
        mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hn_pos.le)
      linarith [hs.1]
    have hD_le_exp :
        missProb (D n) (𝒱 n) ≤
          Real.exp (-klDivOne (M n) + mu0 α (M n) + (ε / 3) * (n : ℝ)) := by
      rw [missProb_def]
      refine csSup_le ⟨missProbMatrix (D n) (M n), M n, hmem n, rfl⟩ ?_
      rintro _ ⟨V, hV, rfl⟩
      have hVc := hcompat n V hV
      have h1 := missProbMatrix_acceptRegion_le_exp_mul_fFactor hMn hVc.1 hVc.2 (mu0 α (M n))
      have h2 := hN_f n hn_f V hV
      calc missProbMatrix (D n) V
          ≤ Real.exp (-klDivOne (M n) + mu0 α (M n)) * fFactor (M n) V := h1
        _ ≤ Real.exp (-klDivOne (M n) + mu0 α (M n)) * Real.exp ((ε / 3) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp (-klDivOne (M n) + mu0 α (M n) + (ε / 3) * (n : ℝ)) :=
            (Real.exp_add _ _).symm
    have hhigh : (n : ℝ)⁻¹ * Real.log (missProb (D n) (𝒱 n)) < -L / 2 + ε := by
      have hlog_le : Real.log (missProb (D n) (𝒱 n)) ≤
          -klDivOne (M n) + mu0 α (M n) + (ε / 3) * (n : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log hD_pos hD_le_exp
      have hmul_le : (n : ℝ)⁻¹ * Real.log (missProb (D n) (𝒱 n)) ≤
          -(n : ℝ)⁻¹ * klDivOne (M n) + (n : ℝ)⁻¹ * mu0 α (M n) + ε / 3 := by
        have h1 := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hn_pos.le)
        have h2 : (n : ℝ)⁻¹ * (-klDivOne (M n) + mu0 α (M n) + (ε / 3) * (n : ℝ)) =
            -(n : ℝ)⁻¹ * klDivOne (M n) + (n : ℝ)⁻¹ * mu0 α (M n) + ε / 3 := by
          field_simp [hn_pos.ne']
        linarith
      have hkl_b := abs_lt.mp (by simpa [Real.dist_eq] using hN_kl n hn_kl)
      have hmu_b := hN_mu n hn_mu (M n) rfl
      linarith [hkl_b.2]
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlim_mm :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (𝒱 n))) atTop (𝓝 (-L / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_simple hlim_D ?_ ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hMn : (M n).PosDef := (hcompat n (M n) (hmem n)).1
      have hsm_pos : 0 < simpleMissProb α (M n) := simpleMissProb_pos hα0.le hα1 hMn
      have hle := simpleMissProb_le_minimaxMissProb hα0.le (hmem n)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hsm_pos hle)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    · refine Eventually.of_forall fun n ↦ ?_
      have hMn : (M n).PosDef := (hcompat n (M n) (hmem n)).1
      have hsm_pos : 0 < simpleMissProb α (M n) := simpleMissProb_pos hα0.le hα1 hMn
      have hmm_pos : 0 < minimaxMissProb α (𝒱 n) :=
        hsm_pos.trans_le (simpleMissProb_le_minimaxMissProb hα0.le (hmem n))
      have hle := minimaxMissProb_le_missProb ⟨M n, hmem n⟩
        (measurableSet_acceptRegion (M n) _) (falseAlarmProb_acceptRegion_mu0_le hα0 hα1 (M n))
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hmm_pos hle)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact ⟨hlim_simple, hlim_D, hlim_mm⟩

/-- **Theorem 1 (Inner Bound, Eq. (25) at `main.tex:457-478`)**: if `M n ∈ 𝒱 n`, every `V ∈ 𝒱 n`
satisfies `V.PosDef` and `(1 + V⁻¹ - (M n)⁻¹).PosDef`, and `fFactor (M n) V ≤ exp(o(n))`
uniformly over `V ∈ 𝒱 n`, then the LRT acceptance region
`D_n = { f_{M_n} ≥ D(I_n || M_n) - μ₀(α, M_n) }` satisfies `LRTRateClass α M 𝒱 D` and
`MinimaxRateClass α M 𝒱` for every fixed `0 < α < 1`. -/
theorem theorem_1_inner_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L)) (hII : AssumptionII (fun n ↦ {M n}))
    {𝒱 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hmem : ∀ n, M n ∈ 𝒱 n)
    (hcompat : ∀ n, ∀ V ∈ 𝒱 n, V.PosDef ∧ (1 + V⁻¹ - (M n)⁻¹).PosDef)
    (hf : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒱 n, fFactor (M n) V ≤ Real.exp (δ * (n : ℝ))) :
    LRTRateClass α M 𝒱 (fun n ↦ acceptRegion (M n) (klDivOne (M n) - mu0 α (M n))) ∧
      MinimaxRateClass α M 𝒱 := by
  obtain ⟨hlim_s, hlim_D, _⟩ :=
    theorem_1_inner_bound_tendsto hα0 hα1 hI hII hmem hcompat hf
  have hLRT :
      LRTRateClass α M 𝒱 (fun n ↦ acceptRegion (M n) (klDivOne (M n) - mu0 α (M n))) := by
    rw [lrtRateClass_def]
    refine ⟨fun n ↦ ⟨measurableSet_acceptRegion (M n) _,
        falseAlarmProb_acceptRegion_mu0_le hα0 hα1 (M n)⟩,
      hmem, fun n V hV ↦ (hcompat n V hV).1, -L / 2, hlim_s, hlim_D⟩
  exact ⟨hLRT, hLRT.minimaxRateClass hα0.le hα1⟩

/-- Iterated `α → 0⁺` Stein limit (Eq. (20) at `main.tex:372-378`) for the Theorem 1 inner-bound
minimax and LRT error exponents. -/
theorem theorem_1_inner_bound_stein_limit
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L)) (hII : AssumptionII (fun n ↦ {M n}))
    {𝒱 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hmem : ∀ n, M n ∈ 𝒱 n)
    (hcompat : ∀ n, ∀ V ∈ 𝒱 n, V.PosDef ∧ (1 + V⁻¹ - (M n)⁻¹).PosDef)
    (hf : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒱 n, fFactor (M n) V ≤ Real.exp (δ * (n : ℝ))) :
    Tendsto (fun α : ℝ ↦ limUnder atTop fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (𝒱 n)))
      (𝓝[>] 0) (𝓝 (-L / 2)) ∧
    Tendsto (fun α : ℝ ↦ limUnder atTop fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log (missProb (acceptRegion (M n) (klDivOne (M n) - mu0 α (M n))) (𝒱 n)))
      (𝓝[>] 0) (𝓝 (-L / 2)) :=
  ⟨tendsto_minimaxMissProb_stein_limit hI hII fun _ hα ↦
      (theorem_1_inner_bound hα.1 hα.2 hI hII hmem hcompat hf).2,
   tendsto_lrt_missProb_stein_limit hI hII fun _ hα ↦
      (theorem_1_inner_bound hα.1 hα.2 hI hII hmem hcompat hf).1⟩

/-! ### 2. Bayes mixture lower bound (Eq. (54)–Eq. (59), Eq. (63)) -/

/-- Bayes two-point mixture Gaussian density `q_δ(y) = (1 - δ) p_M(y) + δ p_V(y)`
(Eq. (54)). -/
def bayesMixtureDensity {n : ℕ} (δ : ℝ) (M V : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - δ) * multivariateGaussianPDFReal 0 M y + δ * multivariateGaussianPDFReal 0 V y

theorem bayesMixtureDensity_def {n : ℕ} (δ : ℝ) (M V : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    bayesMixtureDensity δ M V y =
      (1 - δ) * multivariateGaussianPDFReal 0 M y + δ * multivariateGaussianPDFReal 0 V y := by
  rfl

/-- Strict positivity of the Bayes mixture density `q_δ` for `0 ≤ δ ≤ 1` and `M, V > 0`. -/
theorem bayesMixtureDensity_pos {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {M V : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hV : V.PosDef)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 < bayesMixtureDensity δ M V y := by
  have hpM : 0 < multivariateGaussianPDFReal 0 M y :=
    multivariateGaussianPDFReal_pos hM.det_pos 0 y
  have hpV : 0 < multivariateGaussianPDFReal 0 V y :=
    multivariateGaussianPDFReal_pos hV.det_pos 0 y
  rw [bayesMixtureDensity_def]
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simpa using hpM
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hδ1) hpM.le) (mul_pos hδ_pos hpV)

/-- Bayes two-point mixture second-kind error probability `β_δ = (1 - δ) Q_M(D) + δ Q_V(D)`
(Eq. (55)). -/
def bayesMissProb {n : ℕ} (δ : ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (M V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 - δ) * missProbMatrix D M + δ * missProbMatrix D V

theorem bayesMissProb_def {n : ℕ} (δ : ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (M V : Matrix (Fin n) (Fin n) ℝ) :
    bayesMissProb δ D M V = (1 - δ) * missProbMatrix D M + δ * missProbMatrix D V := by
  rfl

/-- Bayes two-point mixture alternative probability measure `(1 - δ) Q_M + δ Q_V`
(Eq. (54)). -/
def bayesMixtureMeasure {n : ℕ} (δ : ℝ) (M V : Matrix (Fin n) (Fin n) ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ENNReal.ofReal (1 - δ) • altLaw M + ENNReal.ofReal δ • altLaw V

theorem bayesMixtureMeasure_def {n : ℕ} (δ : ℝ) (M V : Matrix (Fin n) (Fin n) ℝ) :
    bayesMixtureMeasure δ M V =
      ENNReal.ofReal (1 - δ) • altLaw M + ENNReal.ofReal δ • altLaw V := by
  rfl

/-- Expression of `bayesMixtureMeasure δ M V` with `ℝ≥0` scalar weights. -/
theorem bayesMixtureMeasure_eq_nnreal {n : ℕ} (δ : ℝ) (M V : Matrix (Fin n) (Fin n) ℝ) :
    bayesMixtureMeasure δ M V =
      (Real.toNNReal (1 - δ)) • altLaw M + (Real.toNNReal δ) • altLaw V := by
  rw [bayesMixtureMeasure_def, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul]
  rfl

/-- `bayesMixtureMeasure δ M V` is a probability measure whenever `0 ≤ δ ≤ 1`. -/
theorem isProbabilityMeasure_bayesMixtureMeasure {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (M V : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (bayesMixtureMeasure δ M V) := by
  refine ⟨?_⟩
  rw [bayesMixtureMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0, sub_add_cancel, ENNReal.ofReal_one]

/-- The real-valued measure of `D` under `bayesMixtureMeasure δ M V` equals `bayesMissProb`. -/
theorem bayesMixtureMeasure_real_eq_bayesMissProb {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (D : Set (EuclideanSpace ℝ (Fin n))) (M V : Matrix (Fin n) (Fin n) ℝ) :
    (bayesMixtureMeasure δ M V).real D = bayesMissProb δ D M V := by
  rw [measureReal_def, bayesMixtureMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (altLaw M) D))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (altLaw V) D)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1),
    ENNReal.toReal_ofReal hδ0, ← measureReal_def, ← measureReal_def,
    ← missProbMatrix_def, ← missProbMatrix_def, bayesMissProb_def]

/-- Radon--Nikodym density representation of `bayesMixtureMeasure δ M V` with respect to
Lebesgue measure. -/
theorem bayesMixtureMeasure_eq_withDensity {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {M V : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hV : V.PosDef) :
    bayesMixtureMeasure δ M V =
      volume.withDensity (fun y ↦ ENNReal.ofReal (bayesMixtureDensity δ M V y)) := by
  have hmM : Measurable (multivariateGaussianPDF 0 M) := measurable_multivariateGaussianPDF 0 M
  have hmV : Measurable (multivariateGaussianPDF 0 V) := measurable_multivariateGaussianPDF 0 V
  rw [bayesMixtureMeasure_def, altLaw_def, altLaw_def,
    multivariateGaussian_eq_withDensity hM, multivariateGaussian_eq_withDensity hV,
    ← withDensity_smul (ENNReal.ofReal (1 - δ)) hmM,
    ← withDensity_smul (ENNReal.ofReal δ) hmV,
    ← withDensity_add_left (hmM.const_smul (ENNReal.ofReal (1 - δ)))]
  congr 1
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, multivariateGaussianPDF_def,
    bayesMixtureDensity_def]
  have h1 : 0 ≤ (1 - δ) * multivariateGaussianPDFReal 0 M y :=
    mul_nonneg (sub_nonneg.mpr hδ1) (multivariateGaussianPDFReal_nonneg 0 M y)
  have h2 : 0 ≤ δ * multivariateGaussianPDFReal 0 V y :=
    mul_nonneg hδ0 (multivariateGaussianPDFReal_nonneg 0 V y)
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1), ← ENNReal.ofReal_mul hδ0,
    ← ENNReal.ofReal_add h1 h2]

/-- Finiteness of `klDiv (noiseLaw n) (bayesMixtureMeasure δ M V)` for `0 ≤ δ ≤ 1` and
`M, V > 0`. -/
theorem klDiv_noiseLaw_bayesMixtureMeasure_ne_top {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {M V : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hV : V.PosDef) :
    klDiv (noiseLaw n) (bayesMixtureMeasure δ M V) ≠ ∞ := by
  let a : ℝ≥0 := Real.toNNReal (1 - δ)
  let b : ℝ≥0 := Real.toNNReal δ
  have hab : a + b = 1 := by
    ext
    simp only [a, b, NNReal.coe_add, Real.coe_toNNReal', NNReal.coe_one]
    rw [max_eq_left (sub_nonneg.mpr hδ1), max_eq_left hδ0]
    ring
  rw [bayesMixtureMeasure_eq_nnreal]
  have hle := klDiv_smul_add_smul_right_le (μ := noiseLaw n) (ν₁ := altLaw M) (ν₂ := altLaw V) hab
  have hM_fin : klDiv (noiseLaw n) (altLaw M) ≠ ∞ := by
    rw [noiseLaw_def, altLaw_def]
    exact klDiv_multivariateGaussian_ne_top Matrix.PosDef.one hM
  have hV_fin : klDiv (noiseLaw n) (altLaw V) ≠ ∞ := by
    rw [noiseLaw_def, altLaw_def]
    exact klDiv_multivariateGaussian_ne_top Matrix.PosDef.one hV
  have htop : (a : ℝ≥0∞) * klDiv (noiseLaw n) (altLaw M) +
      (b : ℝ≥0∞) * klDiv (noiseLaw n) (altLaw V) < ∞ :=
    ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hM_fin.lt_top,
        ENNReal.mul_lt_top ENNReal.coe_lt_top hV_fin.lt_top⟩
  exact (hle.trans_lt htop).ne

/-- Real-valued KL divergence `D(P_{I_n} || q_δ)` (Eq. (62)). -/
def klDivMixture {n : ℕ} (δ : ℝ) (M V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (klDiv (noiseLaw n) (bayesMixtureMeasure δ M V)).toReal

theorem klDivMixture_def {n : ℕ} (δ : ℝ) (M V : Matrix (Fin n) (Fin n) ℝ) :
    klDivMixture δ M V = (klDiv (noiseLaw n) (bayesMixtureMeasure δ M V)).toReal := by
  rfl

private lemma llr_noiseLaw_bayesMixtureMeasure_ae {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {M V : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hV : V.PosDef) :
    llr (noiseLaw n) (bayesMixtureMeasure δ M V) =ᵐ[noiseLaw n]
      fun y ↦ Real.log (multivariateGaussianPDFReal 0 1 y / bayesMixtureDensity δ M V y) := by
  have : IsProbabilityMeasure (bayesMixtureMeasure δ M V) :=
    isProbabilityMeasure_bayesMixtureMeasure hδ0 hδ1 M V
  have hdens := bayesMixtureMeasure_eq_withDensity hδ0 hδ1 hM hV
  have hmeas_q : Measurable (bayesMixtureDensity δ M V) := by
    unfold bayesMixtureDensity
    exact ((measurable_const.mul (measurable_multivariateGaussianPDFReal 0 M)).add
      (measurable_const.mul (measurable_multivariateGaussianPDFReal 0 V)))
  have hpos_q : ∀ y, 0 < bayesMixtureDensity δ M V y := bayesMixtureDensity_pos hδ0 hδ1 hM hV
  have hac_vol : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ bayesMixtureMeasure δ M V := by
    rw [hdens]
    exact absolutelyContinuous_withDensity_ofReal hmeas_q.aemeasurable (.of_forall hpos_q)
  have hnoise_ac_vol : noiseLaw n ≪ volume := by
    rw [noiseLaw_def]
    exact multivariateGaussian_absolutelyContinuous_volume 0 Matrix.PosDef.one
  have hmix_ac_vol : bayesMixtureMeasure δ M V ≪ volume := by
    rw [hdens]
    exact withDensity_absolutelyContinuous _ _
  have hdiv : (noiseLaw n).rnDeriv (bayesMixtureMeasure δ M V) =ᵐ[volume]
      fun y ↦ (noiseLaw n).rnDeriv volume y / (bayesMixtureMeasure δ M V).rnDeriv volume y :=
    hac_vol.ae_le (Measure.rnDeriv_eq_div hnoise_ac_vol hmix_ac_vol)
  have hrn_mix : (bayesMixtureMeasure δ M V).rnDeriv volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (bayesMixtureDensity δ M V y) := by
    rw [hdens]
    exact Measure.rnDeriv_withDensity volume hmeas_q.ennreal_ofReal
  have hrn_noise : (noiseLaw n).rnDeriv volume =ᵐ[volume] multivariateGaussianPDF 0 1 := by
    rw [noiseLaw_def]
    exact rnDeriv_multivariateGaussian Matrix.PosDef.one 0
  have hvol_ae : llr (noiseLaw n) (bayesMixtureMeasure δ M V) =ᵐ[volume]
      fun y ↦ Real.log (multivariateGaussianPDFReal 0 1 y / bayesMixtureDensity δ M V y) := by
    filter_upwards [hdiv, hrn_noise, hrn_mix] with y hy hn hm
    rw [llr, hy, hn, hm, ENNReal.toReal_div, toReal_multivariateGaussianPDF,
      ENNReal.toReal_ofReal (hpos_q y).le]
  exact hnoise_ac_vol.ae_le hvol_ae

/-- Burnashev's KL mixture decomposition Eq. (62)--Eq. (63):
`D(P_{I_n} || q_δ) = D(I_n || M_n) - E_{I_n}[ln(1 - δ + δ (p_{V_n} / p_{M_n}))]`. -/
theorem klDivMixture_eq_klDivOne_sub_integral {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {M V : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hV : V.PosDef) :
    klDivMixture δ M V =
      klDivOne M - ∫ y : EuclideanSpace ℝ (Fin n),
        Real.log (1 - δ + δ * (multivariateGaussianPDFReal 0 V y /
          multivariateGaussianPDFReal 0 M y)) ∂(noiseLaw n) := by
  have : IsProbabilityMeasure (bayesMixtureMeasure δ M V) :=
    isProbabilityMeasure_bayesMixtureMeasure hδ0 hδ1 M V
  have hkl_fin : klDiv (noiseLaw n) (bayesMixtureMeasure δ M V) ≠ ∞ :=
    klDiv_noiseLaw_bayesMixtureMeasure_ne_top hδ0 hδ1 hM hV
  have hklM_fin : klDiv (noiseLaw n) (altLaw M) ≠ ∞ := by
    rw [noiseLaw_def, altLaw_def]
    exact klDiv_multivariateGaussian_ne_top Matrix.PosDef.one hM
  obtain ⟨hac_mix, hint_mix⟩ := klDiv_ne_top_iff.mp hkl_fin
  obtain ⟨hac_M, hint_M⟩ := klDiv_ne_top_iff.mp hklM_fin
  have hkl_mix_int : klDivMixture δ M V = ∫ y,
      Real.log (multivariateGaussianPDFReal 0 1 y / bayesMixtureDensity δ M V y)
        ∂(noiseLaw n) := by
    rw [klDivMixture_def, toReal_klDiv_of_measure_eq hac_mix (by simp)]
    exact integral_congr_ae (llr_noiseLaw_bayesMixtureMeasure_ae hδ0 hδ1 hM hV)
  have hklM_int : klDivOne M = ∫ y, llrFun M y ∂(noiseLaw n) := by
    rw [klDivOne_def, toReal_klDiv_of_measure_eq hac_M (by simp)]
    exact integral_congr_ae (llrFun_ae_eq_llr hM)
  have hlog_mix_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.log (multivariateGaussianPDFReal 0 1 y / bayesMixtureDensity δ M V y))
      (noiseLaw n) :=
    (integrable_congr (llr_noiseLaw_bayesMixtureMeasure_ae hδ0 hδ1 hM hV)).mp hint_mix
  have hllr_int : Integrable (llrFun M) (noiseLaw n) :=
    (integrable_congr (llrFun_ae_eq_llr hM)).mp hint_M
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      Real.log (1 - δ + δ * (multivariateGaussianPDFReal 0 V y /
        multivariateGaussianPDFReal 0 M y)) =
      llrFun M y - Real.log (multivariateGaussianPDFReal 0 1 y /
        bayesMixtureDensity δ M V y) := by
    intro y
    have hp1 : 0 < multivariateGaussianPDFReal 0 1 y :=
      multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 y
    have hpM : 0 < multivariateGaussianPDFReal 0 M y :=
      multivariateGaussianPDFReal_pos hM.det_pos 0 y
    have hq : 0 < bayesMixtureDensity δ M V y := bayesMixtureDensity_pos hδ0 hδ1 hM hV y
    have hllr_eq : Real.exp (llrFun M y) =
        multivariateGaussianPDFReal 0 1 y / multivariateGaussianPDFReal 0 M y := by
      rw [llrFun_eq_llrPair, pdfRatio_eq_exp_llrPair Matrix.PosDef.one hM y]
    have hllr_log : llrFun M y =
        Real.log (multivariateGaussianPDFReal 0 1 y / multivariateGaussianPDFReal 0 M y) := by
      rw [← hllr_eq, Real.log_exp]
    have hdiv_eq :
        (multivariateGaussianPDFReal 0 1 y / multivariateGaussianPDFReal 0 M y) /
          (multivariateGaussianPDFReal 0 1 y / bayesMixtureDensity δ M V y) =
        1 - δ + δ * (multivariateGaussianPDFReal 0 V y / multivariateGaussianPDFReal 0 M y) := by
      rw [bayesMixtureDensity_def]
      field_simp [hp1.ne', hpM.ne', hq.ne']
    rw [hllr_log, ← Real.log_div (div_pos hp1 hpM).ne' (div_pos hp1 hq).ne', hdiv_eq]
  simp_rw [hpt]
  rw [hkl_mix_int, hklM_int, integral_sub hllr_int hlog_mix_int]
  ring

private lemma binEntropy_eq_local (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [Real.negMulLog]
  ring

private lemma exp_neg_klDiv_add_binEntropy_le_measureReal {n : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ν] (hkl_fin : klDiv (noiseLaw n) ν ≠ ∞)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hDm : MeasurableSet D) (hDα : falseAlarmProb D ≤ α) :
    Real.exp (-((klDiv (noiseLaw n) ν).toReal + Real.binEntropy α) / (1 - α)) ≤ ν.real D := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hp_ge : 1 - α ≤ (noiseLaw n).real D := by
    have hsum : (noiseLaw n).real D + (noiseLaw n).real Dᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl hDm (μ := noiseLaw n)
    rw [falseAlarmProb_def] at hDα
    linarith
  have hp0 : 0 < (noiseLaw n).real D := h1α.trans_le hp_ge
  have hp1 : (noiseLaw n).real D ≤ 1 := measureReal_le_one
  have hbin := binaryKL_measureReal_le_klDiv (noiseLaw n) ν hDm
  set p : unitInterval := ⟨(noiseLaw n).real D, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  set q : unitInterval := ⟨ν.real D, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  have hp_val : (p : ℝ) = (noiseLaw n).real D := rfl
  have hq0 : 0 < (q : ℝ) := by
    by_contra hq_le
    have hq_zero : q = 0 := Subtype.ext (le_antisymm (not_lt.mp hq_le) measureReal_nonneg)
    have hp_ne : p ≠ 0 := fun hp_z ↦ hp0.ne' (congrArg Subtype.val hp_z)
    rw [hq_zero, binaryKL_zero_right, ite_eq_right hp_ne] at hbin
    exact hkl_fin (top_le_iff.mp hbin)
  have hlog_lb : -((klDiv (noiseLaw n) ν).toReal + Real.binEntropy α) / (1 - α) ≤
      Real.log (q : ℝ) := by
    rcases eq_or_lt_of_le (show (q : ℝ) ≤ 1 from measureReal_le_one) with hq1 | hq1
    · rw [hq1, Real.log_one]
      have hnum : 0 ≤ (klDiv (noiseLaw n) ν).toReal + Real.binEntropy α :=
        add_nonneg ENNReal.toReal_nonneg (Real.binEntropy_nonneg hα0 hα1.le)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) h1α.le
    · rw [binaryKL_of_pos_of_lt_one p hq0 hq1, ← ENNReal.ofReal_toReal hkl_fin,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hbin
      have hp_log : -((klDiv (noiseLaw n) ν).toReal + Real.binEntropy (p : ℝ)) / (p : ℝ) ≤
          Real.log (q : ℝ) := by
        rcases eq_or_lt_of_le (show (p : ℝ) ≤ 1 from hp1) with hp_one | hp_lt
        · have hbin1 : -Real.log (q : ℝ) ≤ (klDiv (noiseLaw n) ν).toReal := by
            rw [hp_one, one_mul, sub_self, zero_mul, add_zero, one_div, Real.log_inv] at hbin
            exact hbin
          rw [hp_one, Real.binEntropy_one, add_zero, div_one]
          linarith
        · have h1q_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
          have h1q_le : 1 - (q : ℝ) ≤ 1 := sub_le_self _ hq0.le
          have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
          have hdecomp :
              (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
                (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) =
              -Real.binEntropy (p : ℝ) - (p : ℝ) * Real.log (q : ℝ) -
                (1 - (p : ℝ)) * Real.log (1 - (q : ℝ)) := by
            rw [Real.log_div (hp_val.symm ▸ hp0).ne' hq0.ne',
              Real.log_div h1p_pos.ne' h1q_pos.ne', binEntropy_eq_local]
            ring
          have hneg : 0 ≤ -(1 - (p : ℝ)) * Real.log (1 - (q : ℝ)) := by
            rw [neg_mul, neg_nonneg]
            exact mul_nonpos_of_nonneg_of_nonpos h1p_pos.le (Real.log_nonpos h1q_pos.le h1q_le)
          rw [hdecomp] at hbin
          have h2 : -Real.log (q : ℝ) ≤
              ((klDiv (noiseLaw n) ν).toReal + Real.binEntropy (p : ℝ)) / (p : ℝ) :=
            (le_div_iff₀' (hp_val.symm ▸ hp0)).mpr (by linarith)
          rw [neg_div]
          linarith
      have hmono :
          ((klDiv (noiseLaw n) ν).toReal + Real.binEntropy (p : ℝ)) / (p : ℝ) ≤
            ((klDiv (noiseLaw n) ν).toReal + Real.binEntropy (1 - α)) / (1 - α) := by
        have hd : (klDiv (noiseLaw n) ν).toReal / (p : ℝ) ≤
            (klDiv (noiseLaw n) ν).toReal / (1 - α) :=
          div_le_div_of_nonneg_left ENNReal.toReal_nonneg h1α hp_ge
        have hh : Real.binEntropy (p : ℝ) / (p : ℝ) ≤ Real.binEntropy (1 - α) / (1 - α) :=
          binEntropy_div_antitoneOn ⟨h1α, by linarith⟩ ⟨hp0, hp1⟩ hp_ge
        rw [add_div, add_div]
        exact add_le_add hd hh
      rw [Real.binEntropy_one_sub] at hmono
      rw [neg_div] at *
      linarith
  have h1 : Real.exp (-((klDiv (noiseLaw n) ν).toReal + Real.binEntropy α) / (1 - α)) ≤
      Real.exp (Real.log (q : ℝ)) :=
    Real.exp_le_exp.mpr hlog_lb
  rwa [Real.exp_log hq0] at h1

/-- **Bayes mixture strong data-processing lower bound (Eq. (57)--Eq. (59))**:
for any `0 ≤ α < 1`, `0 ≤ δ ≤ 1`, positive-definite `M, V`, and measurable region `D` with
`falseAlarmProb D ≤ α`,
`exp(-(D(P_{I_n} || q_δ) + h(α)) / (1 - α)) ≤ (1 - δ) Q_M(D) + δ Q_V(D)`. -/
theorem bayesMissProb_ge_strong_data_processing {n : ℕ} {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {M V : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hV : V.PosDef)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hDm : MeasurableSet D) (hDα : falseAlarmProb D ≤ α) :
    Real.exp (-((klDiv (noiseLaw n) (bayesMixtureMeasure δ M V)).toReal + Real.binEntropy α) /
        (1 - α)) ≤
      bayesMissProb δ D M V := by
  have : IsProbabilityMeasure (bayesMixtureMeasure δ M V) :=
    isProbabilityMeasure_bayesMixtureMeasure hδ0 hδ1 M V
  have hkl_fin : klDiv (noiseLaw n) (bayesMixtureMeasure δ M V) ≠ ∞ :=
    klDiv_noiseLaw_bayesMixtureMeasure_ne_top hδ0 hδ1 hM hV
  rw [← bayesMixtureMeasure_real_eq_bayesMissProb hδ0 hδ1 D M V]
  exact exp_neg_klDiv_add_binEntropy_le_measureReal hα0 hα1 hkl_fin hDm hDα

/-! ### 3. Commuting inner classes, repaired Theorem 2, and Remark 2 -/

/-- Repaired commuting inner class (Eq. (26)--Eq. (30)):
matrices `V` that are positive definite, commute with `M`, satisfy `I_n + V⁻¹ - M⁻¹ > 0`, and
have compatibility factor `f(M, V) ≤ c`. -/
def repairedCommClass {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  { V | V.PosDef ∧ Commute M V ∧ (1 + V⁻¹ - M⁻¹).PosDef ∧ fFactor M V ≤ c }

theorem repairedCommClass_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    repairedCommClass M c =
      { V | V.PosDef ∧ Commute M V ∧ (1 + V⁻¹ - M⁻¹).PosDef ∧ fFactor M V ≤ c } := by
  rfl

/-- For `M > 0` and `1 ≤ c`, `M` lies in its own commuting compatibility class
`repairedCommClass M c`. -/
theorem mem_repairedCommClass_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 1 ≤ c) :
    M ∈ repairedCommClass M c := by
  refine ⟨hM, Commute.refl M, ?_, ?_⟩
  · rw [one_add_inv_sub_inv_self]; exact Matrix.PosDef.one
  · rw [fFactor_self hM]; exact hc

private lemma commute_inv_right {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hcomm : Commute A B) : Commute A B⁻¹ := by
  have hB1 : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hB2 : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  rw [commute_iff_eq]
  calc A * B⁻¹ = (B⁻¹ * B) * A * B⁻¹ := by rw [hB2, Matrix.one_mul]
    _ = B⁻¹ * (B * A) * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (A * B) * B⁻¹ := by rw [hcomm.eq]
    _ = B⁻¹ * A * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * A := by rw [hB1, Matrix.mul_one]

private lemma posDef_mul_of_commute {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hcomm : Commute A B) : (A * B).PosDef := by
  have hAs : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.1
  have hBs : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.1
  obtain ⟨Q, hQ, dA, dB, hQA, hQB⟩ :=
    (Matrix.exists_mem_orthogonalGroup_diagonal_pair_iff_commute hAs hBs).mpr hcomm
  have hQ_mul : Q * Qᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.mul_star_self_of_mem hQ
  have hQ_unit : IsUnit Q := by
    refine (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_)
    have hdet : Q.det * Q.det = 1 := by
      calc Q.det * Q.det = (Q * Qᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose]
        _ = 1 := by rw [hQ_mul, Matrix.det_one]
    simp [h0] at hdet
  have hdA : ∀ i, 0 < dA i := (Matrix.posDef_diagonal_iff).mp
    (by rw [← hQA]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := A) hQ_unit).mpr hA)
  have hdB : ∀ i, 0 < dB i := (Matrix.posDef_diagonal_iff).mp
    (by rw [← hQB]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := B) hQ_unit).mpr hB)
  have hAB_diag : Qᵀ * (A * B) * Q = Matrix.diagonal (fun i ↦ dA i * dB i) := by
    calc Qᵀ * (A * B) * Q = Qᵀ * A * (Q * Qᵀ) * B * Q := by
          rw [hQ_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Qᵀ * A * Q) * (Qᵀ * B * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal dA * Matrix.diagonal dB := by rw [hQA, hQB]
      _ = Matrix.diagonal (fun i ↦ dA i * dB i) := Matrix.diagonal_mul_diagonal dA dB
  have hdiag_pd : (Matrix.diagonal (fun i ↦ dA i * dB i)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ mul_pos (hdA i) (hdB i)
  rw [← hAB_diag] at hdiag_pd
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := A * B) hQ_unit).mp hdiag_pd

private lemma posDef_convex_combo {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • A + b • B).PosDef := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hB
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hA
    · exact (hA.smul ha_pos).add (hB.smul hb_pos)

/-- Convexity of the commuting compatibility class `repairedCommClass M c` (Eq. (26),
Eq. (30)) for `M.PosDef` and `0 < c`, via `Matrix.log_det_convex_combination_ge`. -/
theorem convex_repairedCommClass {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : Convex ℝ (repairedCommClass M c) := by
  intro V₁ h1 V₂ h2 a b ha hb hab
  rcases h1 with ⟨hV₁, hcomm₁, hcompat₁, hf₁⟩
  rcases h2 with ⟨hV₂, hcomm₂, hcompat₂, hf₂⟩
  set V : Matrix (Fin n) (Fin n) ℝ := a • V₁ + b • V₂
  have hV : V.PosDef := posDef_convex_combo hV₁ hV₂ ha hb hab
  have hcomm : Commute M V := (hcomm₁.smul_right a).add_right (hcomm₂.smul_right b)
  let B : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun X ↦ 1 + X * (1 - M⁻¹)
  have hB_affine : B V = a • B V₁ + b • B V₂ := by
    dsimp only [B, V]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = a • (1 : Matrix (Fin n) (Fin n) ℝ) +
        b • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← add_smul, hab, one_smul]
    calc 1 + (a • V₁ + b • V₂) * (1 - M⁻¹)
        = (a • 1 + b • 1) + (a • (V₁ * (1 - M⁻¹)) + b • (V₂ * (1 - M⁻¹))) := by
          nth_rw 1 [h1]
          rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      _ = a • (1 + V₁ * (1 - M⁻¹)) + b • (1 + V₂ * (1 - M⁻¹)) := by
          rw [smul_add, smul_add]; abel
  have hB_pd (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosDef) (hcX : Commute M X)
      (hcompX : (1 + X⁻¹ - M⁻¹).PosDef) : (B X).PosDef := by
    have hcommX_inv : Commute X X⁻¹ := commute_inv_right hX (Commute.refl X)
    have hcommM_inv : Commute X M⁻¹ := commute_inv_right hM hcX.symm
    have hcomm_prod : Commute X (1 + X⁻¹ - M⁻¹) :=
      ((Commute.one_right X).add_right hcommX_inv).sub_right hcommM_inv
    have hBX_eq : B X = X * (1 + X⁻¹ - M⁻¹) := one_add_mul_one_sub_inv_eq_mul hX
    rw [hBX_eq]
    exact posDef_mul_of_commute hX hcompX hcomm_prod
  have hB₁ : (B V₁).PosDef := hB_pd V₁ hV₁ hcomm₁ hcompat₁
  have hB₂ : (B V₂).PosDef := hB_pd V₂ hV₂ hcomm₂ hcompat₂
  have hB_V : (B V).PosDef := by rw [hB_affine]; exact posDef_convex_combo hB₁ hB₂ ha hb hab
  have hcompat : (1 + V⁻¹ - M⁻¹).PosDef := by
    have hV_inv : V⁻¹ * V = 1 :=
      Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV.det_pos.ne')
    have hBV_eq : B V = V * (1 + V⁻¹ - M⁻¹) := one_add_mul_one_sub_inv_eq_mul hV
    have hinv_eq : 1 + V⁻¹ - M⁻¹ = V⁻¹ * B V := by
      calc 1 + V⁻¹ - M⁻¹ = (V⁻¹ * V) * (1 + V⁻¹ - M⁻¹) := by rw [hV_inv, Matrix.one_mul]
        _ = V⁻¹ * (V * (1 + V⁻¹ - M⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = V⁻¹ * B V := by rw [← hBV_eq]
    have hcomm_V_Minv : Commute V M⁻¹ := commute_inv_right hM hcomm.symm
    have hcomm_V_B : Commute V (B V) := by
      dsimp only [B]
      exact (Commute.one_right V).add_right
        ((Commute.refl V).mul_right ((Commute.one_right V).sub_right hcomm_V_Minv))
    have hcomm_Vinv_B : Commute V⁻¹ (B V) := (commute_inv_right hV hcomm_V_B.symm).symm
    rw [hinv_eq]
    exact posDef_mul_of_commute hV.inv hB_V hcomm_Vinv_B
  have hf_log (X : Matrix (Fin n) (Fin n) ℝ) (hBX : (B X).PosDef) :
      Real.log (fFactor M X) = 2⁻¹ * Real.log M.det - 2⁻¹ * Real.log (B X).det := by
    rw [fFactor_def]
    change Real.log (M.det ^ (1 / 2 : ℝ) / (B X).det ^ (1 / 2 : ℝ)) = _
    rw [Real.log_div (Real.rpow_pos_of_pos hM.det_pos _).ne'
        (Real.rpow_pos_of_pos hBX.det_pos _).ne',
      Real.log_rpow hM.det_pos, Real.log_rpow hBX.det_pos]
    ring
  have hlog_det := Matrix.log_det_convex_combination_ge hB₁ hB₂ ha hb hab
  rw [← hB_affine] at hlog_det
  have hf_V_pos : 0 < fFactor M V := fFactor_pos hM hV hcompat
  have hf_V1_pos : 0 < fFactor M V₁ := fFactor_pos hM hV₁ hcompat₁
  have hf_V2_pos : 0 < fFactor M V₂ := fFactor_pos hM hV₂ hcompat₂
  have hlog_f1 : Real.log (fFactor M V₁) ≤ Real.log c :=
    (Real.log_le_log_iff hf_V1_pos hc).mpr hf₁
  have hlog_f2 : Real.log (fFactor M V₂) ≤ Real.log c :=
    (Real.log_le_log_iff hf_V2_pos hc).mpr hf₂
  have hlog_fV : Real.log (fFactor M V) ≤ Real.log c := by
    rw [hf_log V hB_V]
    have h1 : 2⁻¹ * Real.log M.det - 2⁻¹ * Real.log (B V).det ≤
        2⁻¹ * Real.log M.det - 2⁻¹ * (a * Real.log (B V₁).det + b * Real.log (B V₂).det) := by
      linarith
    have h2 : 2⁻¹ * Real.log M.det - 2⁻¹ * (a * Real.log (B V₁).det + b * Real.log (B V₂).det) =
        a * Real.log (fFactor M V₁) + b * Real.log (fFactor M V₂) := by
      rw [hf_log V₁ hB₁, hf_log V₂ hB₂]
      calc 2⁻¹ * Real.log M.det - 2⁻¹ * (a * Real.log (B V₁).det + b * Real.log (B V₂).det)
          = (a + b) * (2⁻¹ * Real.log M.det) -
              2⁻¹ * (a * Real.log (B V₁).det + b * Real.log (B V₂).det) := by
            rw [hab, one_mul]
        _ = a * (2⁻¹ * Real.log M.det - 2⁻¹ * Real.log (B V₁).det) +
              b * (2⁻¹ * Real.log M.det - 2⁻¹ * Real.log (B V₂).det) := by ring
    have h3 : a * Real.log (fFactor M V₁) + b * Real.log (fFactor M V₂) ≤
        a * Real.log c + b * Real.log c :=
      add_le_add (mul_le_mul_of_nonneg_left hlog_f1 ha) (mul_le_mul_of_nonneg_left hlog_f2 hb)
    have h4 : a * Real.log c + b * Real.log c = Real.log c := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hf_le : fFactor M V ≤ c := (Real.log_le_log_iff hf_V_pos hc).mp hlog_fV
  exact ⟨hV, hcomm, hcompat, hf_le⟩

/-- Simultaneous-eigenvalue product bound for any element of `repairedCommClass M c`
(Eq. (27)). -/
theorem repairedCommClass_eigenvalue_formula {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {c : ℝ} (hV : V ∈ repairedCommClass M c) :
    ∃ (lam nu : Fin n → ℝ),
      (∀ i, 0 < lam i) ∧ (∀ i, 0 < nu i) ∧
      (∀ i, 0 < lam i + nu i * (lam i - 1)) ∧
      ∏ i : Fin n, lam i / (lam i + nu i * (lam i - 1)) ^ (1 / 2 : ℝ) ≤ c := by
  rcases hV with ⟨hVpd, hcomm, hcompat, hf⟩
  obtain ⟨lam, nu, hlam, hnu, hpos_iff, hprod⟩ := exists_fFactor_comm_eq hM hVpd hcomm
  have hpos := hpos_iff.mp hcompat
  exact ⟨lam, nu, hlam, hnu, hpos, (hprod hpos).symm ▸ hf⟩

/-- **Repaired Theorem 2 (Eq. (27), Eq. (29))**: if `M n ∈ 𝒱 n`, every `V ∈ 𝒱 n`
is positive definite, commutes with `M n`, and satisfies `1 + V⁻¹ - (M n)⁻¹ > 0`, and the
simultaneous-eigenvalue formula Eq. (27) is uniformly bounded by `exp(δ * n)` for every
`δ > 0`, then `LRTRateClass α M 𝒱 D` and `MinimaxRateClass α M 𝒱` hold. -/
theorem repaired_theorem_2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L)) (hII : AssumptionII (fun n ↦ {M n}))
    {𝒱 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hmem : ∀ n, M n ∈ 𝒱 n)
    (hcomm : ∀ n, ∀ V ∈ 𝒱 n, V.PosDef ∧ Commute (M n) V ∧ (1 + V⁻¹ - (M n)⁻¹).PosDef)
    (heig : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒱 n,
      ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ lam nu : Fin n → ℝ,
        Qᵀ * M n * Q = Matrix.diagonal lam ∧
        Qᵀ * V * Q = Matrix.diagonal nu ∧
        (∀ i, 0 < lam i + nu i * (lam i - 1)) ∧
        ∏ i : Fin n, lam i / (lam i + nu i * (lam i - 1)) ^ (1 / 2 : ℝ) ≤
          Real.exp (δ * (n : ℝ))) :
    LRTRateClass α M 𝒱 (fun n ↦ acceptRegion (M n) (klDivOne (M n) - mu0 α (M n))) ∧
      MinimaxRateClass α M 𝒱 := by
  have hpos_all := ((assumptionI_iff _ _).mp hI).2.1
  have hcompat : ∀ n, ∀ V ∈ 𝒱 n, V.PosDef ∧ (1 + V⁻¹ - (M n)⁻¹).PosDef :=
    fun n V hV ↦ ⟨(hcomm n V hV).1, (hcomm n V hV).2.2⟩
  have hf : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒱 n, fFactor (M n) V ≤ Real.exp (δ * (n : ℝ)) := by
    intro δ hδ
    filter_upwards [heig δ hδ] with n hn V hV
    obtain ⟨Q, hQ, lam, nu, hQM, hQV, hpos, hle⟩ := hn V hV
    have hMn : (M n).PosDef := hpos_all () n
    have hVn : V.PosDef := (hcomm n V hV).1
    have hf_eq := (fFactor_of_orthogonal_diag hMn hVn hQ hQM hQV).2 hpos
    rwa [hf_eq]
  exact theorem_1_inner_bound hα0 hα1 hI hII hmem hcompat hf

/-- **Remark 2 (Eq. (30) at `main.tex:548-563`)**: the unit-threshold commuting core class
`𝒱_n^{(1)}(M_n) = repairedCommClass (M n) 1` is convex, contains `M n`, and satisfies both
`LRTRateClass` and `MinimaxRateClass`. -/
theorem remark_2_core_class {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L)) (hII : AssumptionII (fun n ↦ {M n})) :
    let 𝒱 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) := fun n ↦ repairedCommClass (M n) 1
    (∀ n, Convex ℝ (𝒱 n)) ∧
    (∀ n, M n ∈ 𝒱 n) ∧
    LRTRateClass α M 𝒱 (fun n ↦ acceptRegion (M n) (klDivOne (M n) - mu0 α (M n))) ∧
    MinimaxRateClass α M 𝒱 := by
  intro 𝒱
  have hpos_all := ((assumptionI_iff _ _).mp hI).2.1
  have hconv : ∀ n, Convex ℝ (𝒱 n) := fun n ↦
    convex_repairedCommClass (hpos_all () n) one_pos
  have hmem : ∀ n, M n ∈ 𝒱 n := fun n ↦
    mem_repairedCommClass_self (hpos_all () n) le_rfl
  have hcomm : ∀ n, ∀ V ∈ 𝒱 n, V.PosDef ∧ Commute (M n) V ∧ (1 + V⁻¹ - (M n)⁻¹).PosDef :=
    fun n V ⟨hV, hcm, hcp, _⟩ ↦ ⟨hV, hcm, hcp⟩
  have heig : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒱 n,
      ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ lam nu : Fin n → ℝ,
        Qᵀ * M n * Q = Matrix.diagonal lam ∧
        Qᵀ * V * Q = Matrix.diagonal nu ∧
        (∀ i, 0 < lam i + nu i * (lam i - 1)) ∧
        ∏ i : Fin n, lam i / (lam i + nu i * (lam i - 1)) ^ (1 / 2 : ℝ) ≤
          Real.exp (δ * (n : ℝ)) := by
    intro δ hδ
    refine Eventually.of_forall fun n V hV ↦ ?_
    have hMn : (M n).PosDef := hpos_all () n
    rcases hV with ⟨hVn, hcm, hcp, hf1⟩
    have hMs : (M n).IsSymm := Matrix.isHermitian_iff_isSymm.mp hMn.1
    have hVs : V.IsSymm := Matrix.isHermitian_iff_isSymm.mp hVn.1
    obtain ⟨Q, hQ, lam, nu, hQM, hQV⟩ :=
      (Matrix.exists_mem_orthogonalGroup_diagonal_pair_iff_commute hMs hVs).mpr hcm
    obtain ⟨hpos_iff, hprod_eq⟩ := fFactor_of_orthogonal_diag hMn hVn hQ hQM hQV
    have hpos := hpos_iff.mp hcp
    refine ⟨Q, hQ, lam, nu, hQM, hQV, hpos, ?_⟩
    rw [← hprod_eq hpos]
    exact hf1.trans (Real.one_le_exp (mul_nonneg hδ.le (Nat.cast_nonneg n)))
  obtain ⟨hLRT, hMM⟩ := repaired_theorem_2 hα0 hα1 hI hII hmem hcomm heig
  exact ⟨hconv, hmem, hLRT, hMM⟩

/-! ### 4. Repaired Proposition 1 (`Eqs. (31), (32)`) and Repaired Remark 3 -/

/-- **Repaired Proposition 1 (Enlargement Form, Eqs. (31)–(32) at `main.tex:591-624`)**:
if `{M0 n}` satisfies `AssumptionI` and `AssumptionII`, and `ℳ n` satisfies `1 + V⁻¹ - M0⁻¹ > 0`
and uniform `fFactor (M0 n) V ≤ exp(o(n))`, then the enlargement `ℳ' n := ℳ n ∪ {M0 n}` satisfies
`LRTRateClass` and `MinimaxRateClass` with respect to `M0`. -/
theorem repaired_proposition_1_enlargement {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M0 : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M0) (fun _ ↦ L)) (hII : AssumptionII (fun n ↦ {M0 n}))
    {ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hcompat : ∀ n, ∀ V ∈ ℳ n, V.PosDef ∧ (1 + V⁻¹ - (M0 n)⁻¹).PosDef)
    (hf : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ ℳ n, fFactor (M0 n) V ≤ Real.exp (δ * (n : ℝ))) :
    let ℳ' : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) := fun n ↦ ℳ n ∪ {M0 n}
    LRTRateClass α M0 ℳ' (fun n ↦ acceptRegion (M0 n) (klDivOne (M0 n) - mu0 α (M0 n))) ∧
      MinimaxRateClass α M0 ℳ' := by
  intro ℳ'
  have hpos_all := ((assumptionI_iff _ _).mp hI).2.1
  have hmem : ∀ n, M0 n ∈ ℳ' n := fun n ↦ Set.mem_union_right _ rfl
  have hcompat' : ∀ n, ∀ V ∈ ℳ' n, V.PosDef ∧ (1 + V⁻¹ - (M0 n)⁻¹).PosDef := by
    intro n V hV
    rcases hV with hV | hV
    · exact hcompat n V hV
    · rw [Set.mem_singleton_iff.mp hV]
      refine ⟨hpos_all () n, ?_⟩
      rw [one_add_inv_sub_inv_self]
      exact Matrix.PosDef.one
  have hf' : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ ℳ' n,
      fFactor (M0 n) V ≤ Real.exp (δ * (n : ℝ)) := by
    intro δ hδ
    filter_upwards [hf δ hδ] with n hn V hV
    rcases hV with hV | hV
    · exact hn V hV
    · rw [Set.mem_singleton_iff.mp hV, fFactor_self (hpos_all () n)]
      exact Real.one_le_exp (mul_nonneg hδ.le (Nat.cast_nonneg n))
  exact theorem_1_inner_bound hα0 hα1 hI hII hmem hcompat' hf'

/-- **Repaired Proposition 1 (Three-Limit Equality Form, Eq. (31) at `main.tex:591-624`)**:
when additionally `M0 n ∈ ℳ n` for all `n`, all three normalized log-miss-probability sequences
`simpleMissProb α (M0 n)`, `minimaxMissProb α (ℳ n)`, and `minimaxMissProb α (ℳ n ∪ {M0 n})`
converge to `-L / 2`. -/
theorem repaired_proposition_1_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M0 : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M0) (fun _ ↦ L)) (hII : AssumptionII (fun n ↦ {M0 n}))
    {ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hmem : ∀ n, M0 n ∈ ℳ n)
    (hcompat : ∀ n, ∀ V ∈ ℳ n, V.PosDef ∧ (1 + V⁻¹ - (M0 n)⁻¹).PosDef)
    (hf : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ ℳ n, fFactor (M0 n) V ≤ Real.exp (δ * (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M0 n))) atTop (𝓝 (-L / 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (ℳ n))) atTop (𝓝 (-L / 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (ℳ n ∪ {M0 n})))
      atTop (𝓝 (-L / 2)) := by
  obtain ⟨hlim_s, _, hlim_m⟩ :=
    theorem_1_inner_bound_tendsto hα0 hα1 hI hII hmem hcompat hf
  have h_eq : ∀ n : ℕ, ℳ n ∪ {M0 n} = ℳ n := fun n ↦ by
    rw [Set.union_singleton, Set.insert_eq_of_mem (hmem n)]
  refine ⟨hlim_s, hlim_m, ?_⟩
  simp_rw [h_eq]
  exact hlim_m

/-- **Repaired Remark 3 (`conv ℳ_n` in the commuting regime)**:
every set `ℳ` of positive-definite matrices commuting with `M0` that satisfy
`1 + V⁻¹ - M0⁻¹ > 0` and `f(M0, V) ≤ c` (`c > 0`) has its real convex hull contained in
`repairedCommClass M0 c`. -/
theorem repaired_remark_3_commuting_convexHull {n : ℕ} {M0 : Matrix (Fin n) (Fin n) ℝ}
    (hM0 : M0.PosDef) {c : ℝ} (hc : 0 < c) {ℳ : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hsub : ∀ V ∈ ℳ,
      V.PosDef ∧ Commute M0 V ∧ (1 + V⁻¹ - M0⁻¹).PosDef ∧ fFactor M0 V ≤ c) :
    convexHull ℝ ℳ ⊆ repairedCommClass M0 c :=
  convexHull_min hsub (convex_repairedCommClass hM0 hc)

end Papers.arxiv_2104_06355

end
