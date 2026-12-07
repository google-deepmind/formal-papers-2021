module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02796.PBA
public import Papers.arxiv_2106_02796.VariableRate

import PaperLib.InformationTheory.FisherInformation.StamInequality
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Formal Counterexamples to Source Discrepancies (`arXiv:2106.02796v2`)

Two-dimensional (`Fin 2`) counterexamples for the five discrepancies in `arXiv:2106.02796v2`:
`erratum_posSemidef_counterexample`, `erratum_posSemidef_lagrangian_counterexample`,
`erratum_missing_continuity_counterexample`, `erratum_rows_vs_columns_counterexample`,
`erratum_literal_algPBA_lagrange_suboptimal`, `erratum_omitted_r0_candidate_suboptimal`, and
`erratum_unclamped_rootPlus_infeasible`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2106_02796

/-- Predicate stating that every nonzero **row** of `W` is an eigenvector of `K`. -/
def NonzeroRowsAreEigenvectors {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i : Fin d, (fun j : Fin d ↦ W i j) ≠ 0 →
    ∃ μ : ℝ, K *ᵥ (fun j : Fin d ↦ W i j) = μ • (fun j : Fin d ↦ W i j)

/-- Definitional characterization of `NonzeroRowsAreEigenvectors`. -/
theorem nonzeroRowsAreEigenvectors_def {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) :
    NonzeroRowsAreEigenvectors K W ↔ ∀ i : Fin d, (fun j : Fin d ↦ W i j) ≠ 0 →
      ∃ μ : ℝ, K *ᵥ (fun j : Fin d ↦ W i j) = μ • (fun j : Fin d ↦ W i j) := Iff.rfl

private lemma sortedEigenvalues_two_of_trace {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hHerm : K.IsHermitian) {a b : ℝ} (hab : b < a)
    (htr1 : K.trace = a + b) (htr2 : (K * K).trace = a ^ 2 + b ^ 2) :
    sortedEigenvalues hHerm 0 = a ∧ sortedEigenvalues hHerm 1 = b ∧
      StrictAnti (sortedEigenvalues hHerm) := by
  set U := sortedEigenMatrix hHerm; set D := diagonal (sortedEigenvalues hHerm)
  have hK_eq : K = U * D * Uᵀ := K_eq_sortedEigenMatrix_mul_diagonal hHerm
  have hUtU : Uᵀ * U = 1 := sortedEigenMatrix_transpose_mul hHerm
  have htrD : K.trace = D.trace := by rw [hK_eq, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
  have hD1 : D.trace = sortedEigenvalues hHerm 0 + sortedEigenvalues hHerm 1 := by
    simp [D, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hK2 : K * K = U * (D * D) * Uᵀ := by
    rw [hK_eq, show U * D * Uᵀ * (U * D * Uᵀ) = U * (D * (Uᵀ * U) * D) * Uᵀ by
      simp only [Matrix.mul_assoc], hUtU, Matrix.mul_one]
  have htrD2 : (K * K).trace = (D * D).trace := by
    rw [hK2, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
  have hD2 : (D * D).trace = sortedEigenvalues hHerm 0 ^ 2 + sortedEigenvalues hHerm 1 ^ 2 := by
    simp [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hsum : sortedEigenvalues hHerm 0 + sortedEigenvalues hHerm 1 = a + b := by linarith
  have hsq : sortedEigenvalues hHerm 0 ^ 2 + sortedEigenvalues hHerm 1 ^ 2 = a ^ 2 + b ^ 2 := by
    linarith
  have hant := sortedEigenvalues_antitone hHerm (Fin.zero_le 1)
  have hfac : (sortedEigenvalues hHerm 0 - sortedEigenvalues hHerm 1 - (a - b)) *
      (sortedEigenvalues hHerm 0 - sortedEigenvalues hHerm 1 + (a - b)) = 0 := by
    linear_combination 2 * hsq - (sortedEigenvalues hHerm 0 + sortedEigenvalues hHerm 1 + a + b) *
      hsum
  have hdiff : sortedEigenvalues hHerm 0 - sortedEigenvalues hHerm 1 = a - b := by
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  have hx : sortedEigenvalues hHerm 0 = a := by linarith
  have hy : sortedEigenvalues hHerm 1 = b := by linarith
  refine ⟨hx, hy, fun i j hij ↦ ?_⟩; fin_cases i <;> fin_cases j
  · exact False.elim (lt_irrefl _ hij)
  · simp only [Fin.zero_eta, Fin.mk_one]; rw [hx, hy]; exact hab
  · exact False.elim (absurd hij (by decide))
  · exact False.elim (lt_irrefl _ hij)

private lemma exists_nonneg_pair_le_mmseObj {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    {a b : ℝ} (hσ0 : sortedEigenvalues hK.isHermitian 0 = a)
    (hσ1 : sortedEigenvalues hK.isHermitian 1 = b) {σ2 : ℝ} (hσ2 : 0 < σ2)
    {ρ : (Fin 2 → ℝ) → ℝ} (hρ : TauCeti.IsSchurConcaveOn (nonnegOrthant 2) ρ) {R : ℝ}
    {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : IsRateFeasible K ρ R W) :
    ∃ y0 y1 : ℝ, 0 ≤ y0 ∧ 0 ≤ y1 ∧ ρ ![y0, y1] ≤ R ∧
      σ2 * a / (σ2 + y0) + σ2 * b / (σ2 + y1) ≤ mmseObj K σ2 W := by
  obtain ⟨s, hs_feas, hs_mmse, _⟩ := exists_diag_encoder_le_mmseObj hK hσ2 hρ hW
  obtain ⟨_, hlat, hmmse, _⟩ := diagEncoder_properties hK.posSemidef hσ2 s
  set Wstar := sortedEigenMatrix hK.isHermitian * diagonal s
  change latentVariances K Wstar = fun i ↦ s i ^ 2 * sortedEigenvalues hK.isHermitian i at hlat
  change mmseObj K σ2 Wstar = diagMmseObj (sortedEigenvalues hK.isHermitian) σ2 s at hmmse
  have ha : 0 ≤ a := hσ0 ▸ (sortedEigenvalues_pos hK 0).le
  have hb : 0 ≤ b := hσ1 ▸ (sortedEigenvalues_pos hK 1).le
  refine ⟨s 0 ^ 2 * a, s 1 ^ 2 * b, by positivity, by positivity, ?_, ?_⟩
  · have hlat_eq : latentVariances K Wstar = ![s 0 ^ 2 * a, s 1 ^ 2 * b] := by
      ext i; fin_cases i <;> simp [hlat, hσ0, hσ1]
    rwa [isRateFeasible_def, hlat_eq] at hs_feas
  · rw [diagMmseObj_def, Fin.sum_univ_two, hσ0, hσ1] at hmmse; linarith

private lemma gram_diag_zero_right (c : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    Wᵀ * diagonal ![c, 0] * W =
      Matrix.of ![![c * W 0 0 ^ 2, c * W 0 0 * W 0 1], ![c * W 0 1 * W 0 0, c * W 0 1 ^ 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, diagonal_apply, Matrix.of_apply,
      cons_val_zero, cons_val_one, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero] <;> ring

private lemma latentVariances_diag_zero_right (c : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    latentVariances (diagonal ![c, 0]) W = ![c * W 0 0 ^ 2, c * W 0 1 ^ 2] := by
  ext i; fin_cases i <;> simp [latentVariances_def, gram_diag_zero_right]

private lemma mmseObj_diag_zero_right {c : ℝ} (hc : 0 ≤ c) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    mmseObj (diagonal ![c, 0]) (1 / 12 : ℝ) W = c / (1 + 12 * (c * (W 0 0 ^ 2 + W 0 1 ^ 2))) := by
  set a := W 0 0; set b := W 0 1; set y := c * (a ^ 2 + b ^ 2)
  have hden : 1 + 12 * y ≠ 0 := by positivity
  have hM_inv : (Wᵀ * diagonal ![c, 0] * W + (1 / 12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      ((1 + 12 * y)⁻¹ • Matrix.of ![![144 * c * b ^ 2 + 12, -(144 * c * a * b)],
        ![-(144 * c * a * b), 144 * c * a ^ 2 + 12]]) = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [gram_diag_zero_right, a, b, y, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hden]
      ring
    · simp [gram_diag_zero_right, a, b, y, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [gram_diag_zero_right, a, b, y, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [gram_diag_zero_right, a, b, y, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hden]
      ring
  rw [mmseObj_def, inv_eq_right_inv hM_inv]
  simp [a, b, y, Matrix.trace, Matrix.diag, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two]
  field_simp [hden]; ring

private lemma not_eigenvectors_diag_zero_right {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ¬ NonzeroColsAreEigenvectors (diagonal ![c, 0]) (Matrix.of ![![a, 0], ![1, 1]]) ∧
      ¬ NonzeroRowsAreEigenvectors (diagonal ![c, 0]) (Matrix.of ![![a, 0], ![1, 1]]) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, 0], ![1, 1]]
  refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
  · rw [nonzeroColsAreEigenvectors_def] at hall
    obtain ⟨μ, hμ⟩ := hall 0 (fun h0 ↦ by simpa [W] using congrFun h0 1)
    have h0 := congrFun hμ 0; have h1 := congrFun hμ 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, diagonal_apply, Matrix.of_apply, cons_val_zero,
      cons_val_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Pi.smul_apply,
      smul_eq_mul] at h0 h1; nlinarith
  · rw [nonzeroRowsAreEigenvectors_def] at hall
    obtain ⟨μ, hμ⟩ := hall 1 (fun h0 ↦ by simpa [W] using congrFun h0 0)
    have h0 := congrFun hμ 0; have h1 := congrFun hμ 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, diagonal_apply, Matrix.of_apply, cons_val_zero,
      cons_val_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Pi.smul_apply,
      smul_eq_mul] at h0 h1; linarith

private lemma strictMonoOn_Ici_variableRateSL : StrictMonoOn variableRateSL (Set.Ici 0) := by
  have hioi : StrictMonoOn variableRateSL (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun s (hs : 0 < s) ↦ (hasDerivAt_variableRateSL hs).continuousAt.continuousWithinAt) ?_
    intro s hs; rw [interior_Ioi] at hs; rw [(hasDerivAt_variableRateSL hs).deriv]
    exact mul_pos (by norm_num) (InformationTheory.hasLocationScore_gaussianSmoothedScore
      uniformDither (Real.toNNReal_pos.mpr hs).ne').toReal_locationFisherInfo_pos
  intro x hx y _ hxy; rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
  · linarith [variableRateSL_zero, variableRateSL_nonneg (half_pos hxy).le,
      hioi (half_pos hxy) hxy (half_lt_self hxy)]
  · exact hioi hx_pos (hx_pos.trans hxy) hxy

private lemma variableRateSL_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    variableRateSL (a + b) ≤ variableRateSL a + variableRateSL b := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [variableRateSL_zero]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [variableRateSL_zero]
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have hpart {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ a + b) :
      (u / (a + b)) * variableRateSL (a + b) ≤ variableRateSL u := by
    have h := strictConcaveOn_Ici_variableRateSL.concaveOn.2 (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hab.le) (sub_nonneg.mpr ((div_le_one hab).mpr hu1))
      (div_nonneg hu0 hab.le) (sub_add_cancel 1 _)
    simpa [smul_eq_mul, variableRateSL_zero, div_mul_cancel₀ _ hab.ne'] using h
  have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
  have hadd := add_le_add (hpart ha_pos.le (by linarith)) (hpart hb_pos.le (by linarith))
  rwa [← add_mul, hsum, one_mul] at hadd

private lemma variance_uniformDither_conv_gaussianReal (v : ℝ≥0) :
    Var[id; uniformDither ∗ gaussianReal 0 v] = 1 / 12 + (v : ℝ) := by
  have hg_id : Integrable (fun y : ℝ ↦ y) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two
  have hp_id : Integrable (fun x : ℝ ↦ x) uniformDither :=
    memLp_id_two_uniformDither.integrable one_le_two
  have hm : ∫ z, z ∂(uniformDither ∗ gaussianReal 0 v) = 0 := by
    rw [Measure.conv, integral_map measurable_add.aemeasurable (f := fun z : ℝ ↦ z) (by fun_prop)]
    simp_rw [show ∀ p : ℝ × ℝ, p.1 + p.2 = p.1 * (1 : ℝ) + (1 : ℝ) * p.2 from fun _ ↦ by ring]
    rw [integral_add (hp_id.mul_prod (integrable_const 1)) ((integrable_const 1).mul_prod hg_id),
      integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ (1 : ℝ)),
      integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y),
      integral_id_uniformDither, integral_id_gaussianReal]; simp
  have hv_eq := variance_eq_integral
    (InformationTheory.memLp_id_two_conv_gaussianReal memLp_id_two_uniformDither v).aemeasurable
  simp only [id_eq] at hv_eq; rw [hv_eq, hm, Measure.conv,
    integral_map measurable_add.aemeasurable (f := fun z : ℝ ↦ (z - 0) ^ 2) (by fun_prop)]
  simp_rw [show ∀ p : ℝ × ℝ, (p.1 + p.2 - 0) ^ 2 =
    (p.1 ^ 2 * (1 : ℝ) + (1 : ℝ) * p.2 ^ 2) + 2 * (p.1 * p.2) from fun _ ↦ by ring]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * (1 : ℝ))
      (uniformDither.prod (gaussianReal 0 v)) :=
    memLp_id_two_uniformDither.integrable_sq.mul_prod (integrable_const 1)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * p.2 ^ 2)
      (uniformDither.prod (gaussianReal 0 v)) := (integrable_const 1).mul_prod
      (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)).integrable_sq
  have h12 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * (1 : ℝ) + (1 : ℝ) * p.2 ^ 2)
      (uniformDither.prod (gaussianReal 0 v)) := h1.add h2
  rw [integral_add h12 ((hp_id.mul_prod hg_id).const_mul 2), integral_add h1 h2,
    integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y ^ 2), integral_const_mul,
    integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
    integral_id_uniformDither, integral_id_gaussianReal]
  have hvu := variance_eq_integral memLp_id_two_uniformDither.aemeasurable
  have hvg := variance_eq_integral
    (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)).aemeasurable
  simp only [id_eq, integral_id_uniformDither, integral_id_gaussianReal, sub_zero] at hvu hvg
  rw [← hvu, ← hvg, variance_id_uniformDither, variance_id_gaussianReal]; simp

private lemma half_log_one_add_twelve_mul_le_variableRateSL {s : ℝ} (hs : 0 ≤ s) :
    (1 / 2 : ℝ) * Real.log (1 + 12 * s) ≤ variableRateSL s := by
  let f : ℝ → ℝ := fun t ↦ variableRateSL t - (1 / 2 : ℝ) * Real.log (1 + 12 * t)
  have hlog_deriv : ∀ t : ℝ, 0 < t → HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + 12 * u))
      ((1 / 2 : ℝ) * (12 / (1 + 12 * t))) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + 12 * u) 12 t := by
      simpa using ((hasDerivAt_id t).const_mul (12 : ℝ)).const_add 1
    exact (hlin.log (by positivity)).const_mul (1 / 2 : ℝ)
  have hlin_cont : ContinuousOn (fun t : ℝ ↦ 1 + 12 * t) (Set.Ici 0) := by fun_prop
  have hf_cont : ContinuousOn f (Set.Ici 0) := continuousOn_Ici_variableRateSL.sub
    (continuousOn_const.mul <| hlin_cont.log fun t ht ↦ by linarith [Set.mem_Ici.mp ht])
  have hf_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt f
      (2⁻¹ * (InformationTheory.locationFisherInfo
        (uniformDither ∗ gaussianReal 0 t.toNNReal)).toReal -
        (1 / 2 : ℝ) * (12 / (1 + 12 * t))) t := fun t ht ↦ by
    rw [interior_Ici] at ht; exact (hasDerivAt_variableRateSL ht).sub (hlog_deriv t ht)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont
      (fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hf_deriv t ht).deriv]; rw [interior_Ici] at ht; have ht_pos : 0 < t := ht
    have hcr := (InformationTheory.hasLocationScore_gaussianSmoothedScore uniformDither
      (Real.toNNReal_pos.mpr ht_pos).ne').one_le_locationFisherInfo_mul_variance
      (InformationTheory.memLp_id_two_conv_gaussianReal memLp_id_two_uniformDither t.toNNReal)
    rw [variance_uniformDither_conv_gaussianReal, Real.coe_toNNReal t ht_pos.le] at hcr
    have hvar_pos : 0 < (1 / 12 : ℝ) + t := by positivity
    have h1 := (div_le_iff₀ hvar_pos).mpr hcr
    rw [show (1 : ℝ) / (1 / 12 + t) = 12 / (1 + 12 * t) by
      field_simp [hvar_pos.ne', (by positivity : (1 : ℝ) + 12 * t ≠ 0)]] at h1; linarith
  have h0 : f 0 ≤ f s := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  dsimp only [f] at h0; rw [variableRateSL_zero] at h0
  simp only [mul_zero, add_zero, Real.log_one, sub_zero] at h0; linarith

private lemma variableRateSL_one_lt_two : variableRateSL 1 < 2 := by
  rw [variableRateSL_def, InformationTheory.toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv
    memLp_id_two_uniformDither zero_lt_one, variance_id_uniformDither]
  have hkl_nn : 0 ≤ (InformationTheory.klDiv (uniformDither ∗ gaussianReal 0 (1 : ℝ).toNNReal)
      (gaussianReal (∫ x, x ∂uniformDither) (1 / 12 + (1 : ℝ)).toNNReal)).toReal :=
    ENNReal.toReal_nonneg
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (125 / 8 : ℝ) ≤ Real.exp 3 := by
    have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) he1 3]
  have harg_lt : 2 * Real.pi * Real.exp 1 * (1 / 12 + 1) < Real.exp 4 := by
    have hexp4 : Real.exp 3 * Real.exp 1 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.pi_le_four, Real.exp_pos 1, Real.pi_pos]
  linarith [(Real.log_lt_iff_lt_exp (by positivity)).mpr harg_lt]

private lemma exists_pos_min_lagrangian_1d {c : ℝ} (hc_lo : 20 ≤ c) (hc_hi : c ≤ 25) :
    ∃ y_star : ℝ, 0 < y_star ∧ ∀ y : ℝ, 0 ≤ y →
      c / (1 + 12 * y_star) + 3 * variableRateSL y_star ≤
        c / (1 + 12 * y) + 3 * variableRateSL y := by
  let g : ℝ → ℝ := fun y ↦ c / (1 + 12 * y) + 3 * variableRateSL y; set B : ℝ := Real.exp 18
  have hB_ge1 : 1 ≤ B := Real.one_le_exp (by norm_num)
  have hden_cont : ContinuousOn (fun y : ℝ ↦ 1 + 12 * y) (Set.Icc 0 B) := by fun_prop
  have hg_cont : ContinuousOn g (Set.Icc 0 B) :=
    (continuousOn_const.div hden_cont fun y hy ↦ by linarith [hy.1]).add
      (continuousOn_const.mul (continuousOn_Ici_variableRateSL.mono Set.Icc_subset_Ici_self))
  obtain ⟨y_star, hy_mem, hy_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, by linarith⟩ hg_cont
  have hg0 : g 0 = c := by simp [g, variableRateSL_zero]
  have hg1_lt : g 1 < c := by have h1 := variableRateSL_one_lt_two; dsimp only [g]; linarith
  have hy_lt_c : g y_star < c := (hy_min ⟨zero_le_one, hB_ge1⟩).trans_lt hg1_lt
  have hy_pos : 0 < y_star := by
    rcases hy_mem.1.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, hg0] at hy_lt_c; exact lt_irrefl _ hy_lt_c
    · exact hpos
  refine ⟨y_star, hy_pos, fun y hy ↦ ?_⟩; by_cases hyB : y ≤ B
  · exact hy_min ⟨hy, hyB⟩
  · push Not at hyB
    have hlog_ge : 18 ≤ Real.log (1 + 12 * y) := by
      rw [← Real.log_exp 18]; exact Real.log_le_log (Real.exp_pos 18) (by linarith)
    have hdiv_nn : 0 ≤ c / (1 + 12 * y) := div_nonneg (by linarith) (by positivity)
    dsimp only [g] at hy_lt_c ⊢; linarith [half_log_one_add_twelve_mul_le_variableRateSL hy]

/-- `2 × 2` positive semidefinite covariance `diag(1, 0)` with distinct eigenvalues `1 > 0`. -/
noncomputable def erratum1Cov : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]

/-- Perturbed optimal encoder `[[1, 0], [1, 1]]` on `erratum1Cov`. -/
noncomputable def erratum1BadEncoder : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]

/-- `2 × 2` positive semidefinite covariance `diag(20, 0)` for the Lagrangian counterexample. -/
noncomputable def erratum1LagCov : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![20, 0]

private lemma erratum1Cov_posSemidef : erratum1Cov.PosSemidef := by
  rw [erratum1Cov, posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- `erratum1Cov` is Hermitian (symmetric). -/
lemma erratum1Cov_isHermitian : erratum1Cov.IsHermitian := erratum1Cov_posSemidef.isHermitian

private lemma erratum1LagCov_posSemidef : erratum1LagCov.PosSemidef := by
  rw [erratum1LagCov, posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- `erratum1LagCov` is Hermitian (symmetric). -/
lemma erratum1LagCov_isHermitian : erratum1LagCov.IsHermitian :=
  erratum1LagCov_posSemidef.isHermitian

/-- Rate-constrained optimal encoder on `diag(1, 0)` failing eigenvector alignment. -/
theorem erratum_posSemidef_counterexample :
    erratum1Cov.PosSemidef ∧ StrictAnti (sortedEigenvalues erratum1Cov_isHermitian) ∧
      0 < variableRate (![1, 0] : Fin 2 → ℝ) ∧
      IsOptimalEncoder erratum1Cov (1 / 12 : ℝ) variableRate
        (variableRate (![1, 0] : Fin 2 → ℝ)) erratum1BadEncoder ∧
      ¬ NonzeroColsAreEigenvectors erratum1Cov erratum1BadEncoder ∧
      ¬ NonzeroRowsAreEigenvectors erratum1Cov erratum1BadEncoder := by
  have hdist : StrictAnti (sortedEigenvalues erratum1Cov_isHermitian) :=
    (sortedEigenvalues_two_of_trace erratum1Cov_isHermitian (a := 1) (b := 0) (by norm_num)
      (by simp [erratum1Cov, Matrix.trace, Matrix.diag, Fin.sum_univ_two])
      (by simp [erratum1Cov, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two])).2.2
  have hR_pos : 0 < variableRate (![1, 0] : Fin 2 → ℝ) := by
    rw [variableRate_def, Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one, variableRateSL_zero, add_zero]
    linarith [variableRateSL_zero, strictMonoOn_Ici_variableRateSL (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr zero_le_one) zero_lt_one]
  obtain ⟨hncol, hnrow⟩ := not_eigenvectors_diag_zero_right zero_lt_one zero_lt_one
  refine ⟨erratum1Cov_posSemidef, hdist, hR_pos, ?_, hncol, hnrow⟩
  have hlat_bad : latentVariances erratum1Cov erratum1BadEncoder = ![1, 0] := by
    rw [erratum1Cov, latentVariances_diag_zero_right]; ext i; fin_cases i <;>
      simp [erratum1BadEncoder]
  refine ⟨by rw [isRateFeasible_def, hlat_bad], fun W hW ↦ ?_⟩
  rw [isRateFeasible_def, erratum1Cov, latentVariances_diag_zero_right, variableRate_def,
    variableRate_def, Fin.sum_univ_two, Fin.sum_univ_two] at hW
  simp only [cons_val_zero, cons_val_one, one_mul, variableRateSL_zero, add_zero] at hW
  have hle_rate : variableRateSL (W 0 0 ^ 2 + W 0 1 ^ 2) ≤ variableRateSL 1 :=
    (variableRateSL_add_le (sq_nonneg _) (sq_nonneg _)).trans hW
  have hs_le1 : W 0 0 ^ 2 + W 0 1 ^ 2 ≤ 1 := by
    by_contra hgt; push Not at hgt; linarith [strictMonoOn_Ici_variableRateSL
      (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by positivity)) hgt]
  change mmseObj (diagonal ![1, 0]) (1 / 12 : ℝ) erratum1BadEncoder ≤
    mmseObj (diagonal ![1, 0]) (1 / 12 : ℝ) W
  rw [mmseObj_diag_zero_right zero_le_one erratum1BadEncoder, mmseObj_diag_zero_right zero_le_one W,
    show erratum1BadEncoder 0 0 ^ 2 + erratum1BadEncoder 0 1 ^ 2 = 1 by simp [erratum1BadEncoder]]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)

/-- Global Lagrangian minimizer on `diag(20, 0)` failing eigenvector alignment. -/
theorem erratum_posSemidef_lagrangian_counterexample :
    erratum1LagCov.PosSemidef ∧ StrictAnti (sortedEigenvalues erratum1LagCov_isHermitian) ∧
      (0 : ℝ) < 3 ∧ ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
        (∀ W' : Matrix (Fin 2) (Fin 2) ℝ,
          mmseObj erratum1LagCov (1 / 12 : ℝ) W +
              3 * variableRate (latentVariances erratum1LagCov W) ≤
            mmseObj erratum1LagCov (1 / 12 : ℝ) W' +
              3 * variableRate (latentVariances erratum1LagCov W')) ∧
        ¬ NonzeroColsAreEigenvectors erratum1LagCov W ∧
        ¬ NonzeroRowsAreEigenvectors erratum1LagCov W := by
  have hdist : StrictAnti (sortedEigenvalues erratum1LagCov_isHermitian) :=
    (sortedEigenvalues_two_of_trace erratum1LagCov_isHermitian (a := 20) (b := 0) (by norm_num)
      (by simp [erratum1LagCov, Matrix.trace, Matrix.diag, Fin.sum_univ_two])
      (by simp [erratum1LagCov, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two]; norm_num)).2.2
  obtain ⟨y_star, hy_pos, hy_min⟩ := exists_pos_min_lagrangian_1d (c := 20) le_rfl (by norm_num)
  set a_star := Real.sqrt (y_star / 20)
  have ha_pos : 0 < a_star := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : 20 * a_star ^ 2 = y_star := by
    dsimp only [a_star]; rw [Real.sq_sqrt (by positivity)]; ring
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a_star, 0], ![1, 1]]
  obtain ⟨hncol, hnrow⟩ := not_eigenvectors_diag_zero_right (by norm_num : (0 : ℝ) < 20) ha_pos
  refine ⟨erratum1LagCov_posSemidef, hdist, by norm_num, W, ⟨fun W' ↦ ?_, hncol, hnrow⟩⟩
  have hmmse_W : mmseObj erratum1LagCov (1 / 12 : ℝ) W = 20 / (1 + 12 * y_star) := by
    change mmseObj (diagonal ![20, 0]) (1 / 12 : ℝ) W = _
    rw [mmseObj_diag_zero_right (by norm_num) W,
      show 20 * (W 0 0 ^ 2 + W 0 1 ^ 2) = y_star by simp [W]; linarith]
  have hrate_W : variableRate (latentVariances erratum1LagCov W) = variableRateSL y_star := by
    rw [erratum1LagCov, latentVariances_diag_zero_right, variableRate_def, Fin.sum_univ_two]
    simp [W, ha_sq, variableRateSL_zero]
  set y' := 20 * (W' 0 0 ^ 2 + W' 0 1 ^ 2)
  have hmmse_W' : mmseObj erratum1LagCov (1 / 12 : ℝ) W' = 20 / (1 + 12 * y') :=
    mmseObj_diag_zero_right (by norm_num) W'
  have hrate_W' : variableRateSL y' ≤ variableRate (latentVariances erratum1LagCov W') := by
    rw [erratum1LagCov, latentVariances_diag_zero_right, variableRate_def, Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one]
    rw [show y' = 20 * W' 0 0 ^ 2 + 20 * W' 0 1 ^ 2 by dsimp only [y']; ring]
    exact variableRateSL_add_le (by positivity) (by positivity)
  rw [hmmse_W, hrate_W, hmmse_W']; linarith [hy_min y' (by positivity)]

/-- `2 × 2` positive definite covariance `diag(25, 4)` with distinct eigenvalues `25 > 4`. -/
noncomputable def erratum2Cov : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![25, 4]

/-- Discontinuous strictly Schur-concave rate proxy jumping across `v 0 + v 1 = 5`. -/
noncomputable def erratum2Rate (v : Fin 2 → ℝ) : ℝ :=
  (if v 0 + v 1 ≤ 5 then 0 else 10) + (1 / 2 : ℝ) * (Real.log (1 + v 0) + Real.log (1 + v 1))

/-- Non-diagonal encoder `diag(2/5, 1/2) * Q` with orthogonal `Q = (1/5) [[3, 4], [-4, 3]]`. -/
noncomputable def erratum2BadEncoder : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![2 / 5, 1 / 2] * ((5 : ℝ)⁻¹ • Matrix.of ![![3, 4], ![-4, 3]])

private lemma erratum2Cov_posDef : erratum2Cov.PosDef := by
  rw [erratum2Cov, posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- `erratum2Cov` is Hermitian (symmetric). -/
lemma erratum2Cov_isHermitian : erratum2Cov.IsHermitian := erratum2Cov_posDef.isHermitian

private lemma erratum2Rate_eq_add_pbaRate (v : Fin 2 → ℝ) :
    erratum2Rate v = (if v 0 + v 1 ≤ 5 then 0 else 10) + pbaRate 1 v := by
  rw [erratum2Rate, pbaRate_def, Fin.sum_univ_two, pbaRateFn_def, pbaRateFn_def]; ring

private lemma erratum2Rate_strictlySchurConcave :
    IsStrictlySchurConcaveOn (nonnegOrthant 2) erratum2Rate := by
  obtain ⟨hbase_sc, hbase_strict⟩ := isStrictlySchurConcaveOn_pbaRate (d := 2) zero_lt_one
  rw [TauCeti.isSchurConcaveOn_iff] at hbase_sc; rw [isStrictlySchurConcaveOn_def]
  refine ⟨TauCeti.isSchurConcaveOn_iff.mpr fun u hu v hv huv ↦ ?_, fun u hu v hv huv hnot ↦ ?_⟩
  · have hsum : u 0 + u 1 = v 0 + v 1 := by simpa [Fin.sum_univ_two] using huv.sum_eq
    rw [erratum2Rate_eq_add_pbaRate, erratum2Rate_eq_add_pbaRate, hsum, pbaRate_def, pbaRate_def]
    linarith [hbase_sc hu hv huv]
  · have hsum : u 0 + u 1 = v 0 + v 1 := by simpa [Fin.sum_univ_two] using huv.sum_eq
    rw [erratum2Rate_eq_add_pbaRate, erratum2Rate_eq_add_pbaRate, hsum]
    have hlt := hbase_strict hu hv huv hnot; dsimp only at hlt
    rw [pbaRate_def, pbaRate_def]; linarith

private lemma erratum2Rate_feasible_iff {v : Fin 2 → ℝ} (hv : v ∈ nonnegOrthant 2) :
    erratum2Rate v ≤ 5 ↔ v 0 + v 1 ≤ 5 := by
  have hv0 : 0 ≤ v 0 := hv 0; have hv1 : 0 ≤ v 1 := hv 1
  have hpba : 0 ≤ pbaRate 1 v := pbaRate_nonneg zero_lt_one.le hv
  refine ⟨fun hle ↦ by
      by_contra hgt; simp only [erratum2Rate_eq_add_pbaRate, hgt, ↓reduceIte] at hle; linarith,
    fun hsum ↦ ?_⟩
  simp only [erratum2Rate, hsum, ↓reduceIte]
  have hexp5 : (6 : ℝ) ≤ Real.exp 5 := by
    have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith
  linarith [Real.log_le_log (by linarith) (by linarith : 1 + v 0 ≤ 6),
    Real.log_le_log (by linarith) (by linarith : 1 + v 1 ≤ 6),
    (Real.log_le_iff_le_exp (by norm_num)).mpr hexp5]

private lemma erratum2_gram_bad : erratum2BadEncoderᵀ * erratum2Cov * erratum2BadEncoder =
    (25 : ℝ)⁻¹ • Matrix.of ![![52, 36], ![36, 73]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [erratum2BadEncoder, erratum2Cov, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two] <;>
    norm_num

private lemma erratum2_mmseObj_bad : mmseObj erratum2Cov 1 erratum2BadEncoder = 7 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (5 : ℝ)⁻¹ • Matrix.of ![![3, 4], ![-4, 3]]
  have hQ1 : Q * Qᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hQ2 : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  change mmseObj erratum2Cov 1 (diagonal ![2 / 5, 1 / 2] * Q) = 7
  rw [mmseObj_mul_orthogonal erratum2Cov_posDef.posSemidef zero_lt_one _ Q hQ1 hQ2, erratum2Cov,
    mmseObj_diagonal_eq (fun i ↦ by fin_cases i <;> norm_num) zero_lt_one, diagMmseObj_def,
    Fin.sum_univ_two]; norm_num

/-- Discontinuous strictly Schur-concave `ρ` admitting a non-diagonal optimal encoder. -/
theorem erratum_missing_continuity_counterexample :
    erratum2Cov.PosDef ∧ StrictAnti (sortedEigenvalues erratum2Cov_isHermitian) ∧
      (∀ v ∈ nonnegOrthant 2, 0 ≤ erratum2Rate v) ∧ MonotoneOn erratum2Rate (nonnegOrthant 2) ∧
      IsStrictlySchurConcaveOn (nonnegOrthant 2) erratum2Rate ∧
      ¬ ContinuousOn erratum2Rate (nonnegOrthant 2) ∧ (0 : ℝ) < 5 ∧
      IsOptimalEncoder erratum2Cov 1 erratum2Rate 5 erratum2BadEncoder ∧
      (erratum2BadEncoderᵀ * erratum2Cov * erratum2BadEncoder) 0 1 ≠ 0 ∧
      ¬ NonzeroColsAreEigenvectors erratum2Cov erratum2BadEncoder := by
  obtain ⟨hσ0, hσ1, hdist⟩ := sortedEigenvalues_two_of_trace erratum2Cov_isHermitian
    (a := 25) (b := 4) (by norm_num)
    (by simp [erratum2Cov, Matrix.trace, Matrix.diag, Fin.sum_univ_two])
    (by simp [erratum2Cov, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have hnn : ∀ v ∈ nonnegOrthant 2, 0 ≤ erratum2Rate v := fun v hv ↦ by
    rw [erratum2Rate_eq_add_pbaRate]
    have hite : 0 ≤ (if v 0 + v 1 ≤ 5 then (0 : ℝ) else 10) := by split_ifs <;> norm_num
    linarith [pbaRate_nonneg zero_lt_one.le hv]
  have hmono : MonotoneOn erratum2Rate (nonnegOrthant 2) := fun u hu v _ huv ↦ by
    have hu0 : 0 ≤ u 0 := hu 0; have hu1 : 0 ≤ u 1 := hu 1
    have h0 : u 0 ≤ v 0 := huv 0; have h1 : u 1 ≤ v 1 := huv 1; simp only [erratum2Rate]
    have hite : (if u 0 + u 1 ≤ 5 then (0 : ℝ) else 10) ≤ if v 0 + v 1 ≤ 5 then 0 else 10 := by
      split_ifs <;> linarith
    linarith [Real.log_le_log (by linarith) (by linarith : 1 + u 0 ≤ 1 + v 0),
      Real.log_le_log (by linarith) (by linarith : 1 + u 1 ≤ 1 + v 1)]
  have hopt : IsOptimalEncoder erratum2Cov 1 erratum2Rate 5 erratum2BadEncoder := by
    have hfeas : IsRateFeasible erratum2Cov erratum2Rate 5 erratum2BadEncoder := by
      rw [isRateFeasible_def, erratum2Rate_feasible_iff
        (fun i ↦ latentVariances_nonneg erratum2Cov_posDef.posSemidef erratum2BadEncoder i)]
      simp [latentVariances_def, erratum2_gram_bad]; norm_num
    refine ⟨hfeas, fun W hW ↦ ?_⟩; rw [erratum2_mmseObj_bad]
    obtain ⟨y0, y1, hy0, hy1, hy_feas, hy_mmse⟩ := exists_nonneg_pair_le_mmseObj erratum2Cov_posDef
      hσ0 hσ1 zero_lt_one erratum2Rate_strictlySchurConcave.1 hW
    rw [erratum2Rate_feasible_iff (fun i ↦ by fin_cases i <;> assumption)] at hy_feas
    simp only [cons_val_zero, cons_val_one] at hy_feas
    have hcs : (7 : ℝ) ≤ 1 * 25 / (1 + y0) + 1 * 4 / (1 + y1) := by
      rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (5 * (1 + y1) - 2 * (1 + y0))]
    exact hcs.trans hy_mmse
  have hncol : ¬ NonzeroColsAreEigenvectors erratum2Cov erratum2BadEncoder := by
    rw [nonzeroColsAreEigenvectors_def]; intro hall
    obtain ⟨μ, hμ⟩ := hall 0 (fun h0 ↦ by simpa [erratum2BadEncoder] using congrFun h0 0)
    have h0 := congrFun hμ 0; have h1 := congrFun hμ 1
    simp [erratum2Cov, erratum2BadEncoder, mulVec, dotProduct, diagonal_apply] at h0 h1; linarith
  exact ⟨erratum2Cov_posDef, hdist, hnn, hmono, erratum2Rate_strictlySchurConcave,
    fun hcont ↦ hncol (thm_diagisoptimal_eigenvectors erratum2Cov_posDef hdist zero_lt_one
      erratum2Rate_strictlySchurConcave hcont hopt),
    by norm_num, hopt, by simp [erratum2_gram_bad], hncol⟩

/-- `2 × 2` positive definite covariance `(1/2) [[26, 24], [24, 26]]` with eigenvalues `25 > 1`. -/
noncomputable def erratum3Cov : Matrix (Fin 2) (Fin 2) ℝ :=
  (2⁻¹ : ℝ) • Matrix.of ![![26, 24], ![24, 26]]

/-- Optimal rank-1 PBA encoder `[[1/5, 0], [1/5, 0]]` aligned with eigenvector `(1, 1)`. -/
noncomputable def erratum3Encoder : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 5, 0], ![1 / 5, 0]]

private lemma erratum3Cov_posDef : erratum3Cov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [erratum3Cov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  have hval : star x ⬝ᵥ erratum3Cov *ᵥ x = 12 * (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp [erratum3Cov, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hval]; rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- `erratum3Cov` is Hermitian (symmetric). -/
lemma erratum3Cov_isHermitian : erratum3Cov.IsHermitian := erratum3Cov_posDef.isHermitian

private lemma erratum3_rank1_props {c : ℝ} (hc : c ≠ 0) {σ2 : ℝ} (hσ2 : 0 < σ2) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, 0], ![c, 0]]
    latentVariances erratum3Cov W = ![50 * c ^ 2, 0] ∧
      mmseObj erratum3Cov σ2 W = 25 * σ2 / (σ2 + 50 * c ^ 2) + 1 ∧
      NonzeroColsAreEigenvectors erratum3Cov W ∧ ¬ NonzeroRowsAreEigenvectors erratum3Cov W := by
  intro W; set y := 50 * c ^ 2; have hden : σ2 + y ≠ 0 := by positivity
  have hgram : Wᵀ * erratum3Cov * W = diagonal ![y, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, erratum3Cov, y, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hlat : latentVariances erratum3Cov W = ![y, 0] := by
    ext i; fin_cases i <;> simp [latentVariances_def, hgram]
  have hinv : (Wᵀ * erratum3Cov * W + σ2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      diagonal ![(σ2 + y)⁻¹, σ2⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hgram]; ext i j; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, diagonal_apply, add_comm y σ2, mul_inv_cancel₀ hden]
    · simp
    · simp
    · simp [mul_inv_cancel₀ hσ2.ne']
  have hmmse : mmseObj erratum3Cov σ2 W = 25 * σ2 / (σ2 + y) + 1 := by
    rw [mmseObj_def, hinv]
    simp only [W, erratum3Cov, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.of_apply, diagonal_apply, cons_val_zero, cons_val_one,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
    dsimp only [y] at hden ⊢; field_simp [hden]; ring
  have hcols : NonzeroColsAreEigenvectors erratum3Cov W := by
    rw [nonzeroColsAreEigenvectors_def]; intro j hj; fin_cases j
    · refine ⟨25, ?_⟩
      ext i; fin_cases i <;> simp [erratum3Cov, W, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · exfalso; exact hj (funext fun i ↦ by fin_cases i <;> simp [W])
  have hrows : ¬ NonzeroRowsAreEigenvectors erratum3Cov W := by
    rw [nonzeroRowsAreEigenvectors_def]; intro hall
    obtain ⟨μ, hμ⟩ := hall 0 (fun h0 ↦ hc (by simpa [W] using congrFun h0 0))
    exact hc (by simpa [erratum3Cov, W, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hμ 1)
  exact ⟨hlat, hmmse, hcols, hrows⟩

/-- Global optimizers for `pbaRate` and `variableRate` align nonzero **columns**, not nonzero
**rows**, with eigenvectors of `K ≻ 0`. -/
theorem erratum_rows_vs_columns_counterexample :
    erratum3Cov.PosDef ∧ StrictAnti (sortedEigenvalues erratum3Cov_isHermitian) ∧
      (0 < pbaRate 1 (![2, 0] : Fin 2 → ℝ) ∧
        IsOptimalEncoder erratum3Cov 1 (pbaRate 1) (pbaRate 1 (![2, 0] : Fin 2 → ℝ))
          erratum3Encoder ∧
        NonzeroColsAreEigenvectors erratum3Cov erratum3Encoder ∧
        ¬ NonzeroRowsAreEigenvectors erratum3Cov erratum3Encoder) ∧
      ((0 : ℝ) < 3 ∧ ∃ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
          (∀ W' : Matrix (Fin 2) (Fin 2) ℝ,
            mmseObj erratum3Cov (1 / 12 : ℝ) W₂ +
                3 * variableRate (latentVariances erratum3Cov W₂) ≤
              mmseObj erratum3Cov (1 / 12 : ℝ) W' +
                3 * variableRate (latentVariances erratum3Cov W')) ∧
          NonzeroColsAreEigenvectors erratum3Cov W₂ ∧
          ¬ NonzeroRowsAreEigenvectors erratum3Cov W₂) := by
  obtain ⟨hσ0, hσ1, hdist⟩ := sortedEigenvalues_two_of_trace erratum3Cov_isHermitian
    (a := 25) (b := 1) (by norm_num)
    (by simp [erratum3Cov, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num)
    (by simp [erratum3Cov, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  refine ⟨erratum3Cov_posDef, hdist, ?_, ?_⟩
  · obtain ⟨hlat1, hmmse1, hcols1, hrows1⟩ :=
      erratum3_rank1_props (c := 1 / 5) (by norm_num) zero_lt_one
    change latentVariances erratum3Cov erratum3Encoder = _ at hlat1
    change mmseObj erratum3Cov 1 erratum3Encoder = _ at hmmse1
    have hlat1' : latentVariances erratum3Cov erratum3Encoder = ![2, 0] := by
      rw [hlat1]; ext i; fin_cases i <;> norm_num
    have hR1 : pbaRate 1 (![2, 0] : Fin 2 → ℝ) = (1 / 2 : ℝ) * Real.log 3 := by
      rw [pbaRate_def, Fin.sum_univ_two, pbaRateFn_def, pbaRateFn_def]; norm_num
    have hR1_pos : 0 < pbaRate 1 (![2, 0] : Fin 2 → ℝ) := by
      rw [hR1]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
    refine ⟨hR1_pos, ⟨by rw [isRateFeasible_def, hlat1'], fun W' hW' ↦ ?_⟩, hcols1, hrows1⟩
    rw [show mmseObj erratum3Cov 1 erratum3Encoder = 28 / 3 by rw [hmmse1]; norm_num]
    obtain ⟨y0, y1, hy0, hy1, hy_feas, hy_mmse⟩ := exists_nonneg_pair_le_mmseObj erratum3Cov_posDef
      hσ0 hσ1 zero_lt_one (isStrictlySchurConcaveOn_pbaRate (d := 2) zero_lt_one).1 hW'
    have hprod_le : (1 + y0) * (1 + y1) ≤ 3 := by
      rw [hR1, Fin.sum_univ_two, pbaRateFn_def, pbaRateFn_def] at hy_feas
      simp only [cons_val_zero, cons_val_one, one_mul] at hy_feas
      rw [add_comm y0 1, add_comm y1 1] at hy_feas
      refine (Real.log_le_log_iff (by positivity) (by norm_num)).mp ?_
      rw [Real.log_mul (by positivity) (by positivity)]; linarith
    have hbound : (28 / 3 : ℝ) ≤ 1 * 25 / (1 + y0) + 1 * 1 / (1 + y1) := by
      set u := 1 + y0; set v := 1 + y1
      rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
      have hid : 75 * v + 3 * u - 28 * (u * v) =
          25 * v * (3 - u * v) + u * (v - 1) * (25 * v - 3) := by ring
      have hnn : 0 ≤ 25 * v * (3 - u * v) + u * (v - 1) * (25 * v - 3) :=
        add_nonneg (mul_nonneg (by positivity) (by linarith))
          (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
      linarith
    exact hbound.trans hy_mmse
  · refine ⟨by norm_num, ?_⟩
    obtain ⟨y0_star, hy0_pos, hy0_min⟩ :=
      exists_pos_min_lagrangian_1d (c := 25) (by norm_num) le_rfl
    set c₂ := Real.sqrt (y0_star / 50)
    have hc₂_pos : 0 < c₂ := Real.sqrt_pos.mpr (by positivity)
    have hc₂_sq : 50 * c₂ ^ 2 = y0_star := by
      dsimp only [c₂]; rw [Real.sq_sqrt (by positivity)]; ring
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c₂, 0], ![c₂, 0]]
    obtain ⟨hlat2, hmmse2, hcols2, hrows2⟩ :=
      erratum3_rank1_props hc₂_pos.ne' (by norm_num : (0 : ℝ) < 1 / 12)
    change latentVariances erratum3Cov W₂ = _ at hlat2
    change mmseObj erratum3Cov (1 / 12 : ℝ) W₂ = _ at hmmse2
    refine ⟨W₂, fun W' ↦ ?_, hcols2, hrows2⟩
    have hmmse2' : mmseObj erratum3Cov (1 / 12 : ℝ) W₂ = 25 / (1 + 12 * y0_star) + 1 := by
      rw [hmmse2, hc₂_sq]; field_simp [show (1 / 12 : ℝ) + y0_star ≠ 0 by positivity,
        show (1 : ℝ) + 12 * y0_star ≠ 0 by positivity]
    have hrate2' : variableRate (latentVariances erratum3Cov W₂) = variableRateSL y0_star := by
      rw [hlat2, hc₂_sq, variableRate_def, Fin.sum_univ_two]; simp [variableRateSL_zero]
    obtain ⟨y0, y1, hy0, hy1, hy_feas, hy_mmse⟩ := exists_nonneg_pair_le_mmseObj erratum3Cov_posDef
      hσ0 hσ1 (by norm_num : (0 : ℝ) < 1 / 12) (isStrictlySchurConcaveOn_variableRate 2).1
      (le_rfl : IsRateFeasible erratum3Cov variableRate
        (variableRate (latentVariances erratum3Cov W')) W')
    rw [variableRate_def, Fin.sum_univ_two] at hy_feas
    simp only [cons_val_zero, cons_val_one] at hy_feas
    have hrew : (1 / 12 : ℝ) * 25 / (1 / 12 + y0) + (1 / 12 : ℝ) * 1 / (1 / 12 + y1) =
        25 / (1 + 12 * y0) + 1 / (1 + 12 * y1) := by
      field_simp [show (1 / 12 : ℝ) + y0 ≠ 0 by positivity,
        show (1 / 12 : ℝ) + y1 ≠ 0 by positivity,
        show (1 : ℝ) + 12 * y0 ≠ 0 by positivity, show (1 : ℝ) + 12 * y1 ≠ 0 by positivity]
    have hcoord1 : 1 ≤ 1 / (1 + 12 * y1) + 3 * variableRateSL y1 := by
      set u := 1 + 12 * y1; have hu_pos : 0 < u := by positivity
      have hexp := Real.add_one_le_exp (-Real.log u)
      rw [Real.exp_neg, Real.exp_log hu_pos, ← one_div] at hexp
      have hinv_le1 : 1 / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
      have hvr_lb := half_log_one_add_twelve_mul_le_variableRateSL hy1
      change (1 / 2 : ℝ) * Real.log u ≤ variableRateSL y1 at hvr_lb; linarith
    rw [hmmse2', hrate2']; linarith [hy0_min y0 hy0, hy_mmse, hrew]

/-- Unscaled `literalAlgPBAObj` fails to achieve the diagonal Lagrangian infimum. -/
theorem erratum_literal_algPBA_lagrange_suboptimal :
    Antitone (![12, 4] : Fin 2 → ℝ) ∧ (∀ i : Fin 2, 0 < (![12, 4] : Fin 2 → ℝ) i) ∧
      (2 : ℝ) < 4 * 1 ∧ (0 : ℝ) < 3 ∧ pbaCutoffCount (![12, 4] : Fin 2 → ℝ) 4 3 = 0 ∧
      literalAlgPBAObj (![12, 4] : Fin 2 → ℝ) 4 3 = 16 ∧
      pbaDiagLagrangian (![12, 4] : Fin 2 → ℝ) 1 4 3 (![1, 0] : Fin 2 → ℝ) <
        literalAlgPBAObj (![12, 4] : Fin 2 → ℝ) 4 3 := by
  let σ0 : Fin 2 → ℝ := ![12, 4]
  have hanti : Antitone σ0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [σ0]; norm_num
  have hpos : ∀ i : Fin 2, 0 < σ0 i := fun i ↦ by fin_cases i <;> simp [σ0]
  have hcut : pbaCutoffCount σ0 4 3 = 0 := by
    rw [pbaCutoffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; fin_cases i <;> simp [σ0] <;> norm_num
  have hlit : literalAlgPBAObj σ0 4 3 = 16 := by
    rw [literalAlgPBAObj_of_cutoff_zero hcut, Fin.sum_univ_two]; simp [σ0]; norm_num
  have htrue : pbaDiagLagrangian σ0 1 4 3 (![1, 0] : Fin 2 → ℝ) =
      64 / 13 + (3 / 2 : ℝ) * Real.log 49 := by
    rw [pbaDiagLagrangian_def, diagMmseObj_def, pbaRate_def, Fin.sum_univ_two, Fin.sum_univ_two,
      pbaRateFn_def, pbaRateFn_def]; simp only [σ0, cons_val_zero, cons_val_one]; norm_num; ring
  have hlog49 : Real.log 49 < 6 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith
  refine ⟨hanti, hpos, by norm_num, by norm_num, hcut, hlit, ?_⟩
  change pbaDiagLagrangian σ0 1 4 3 ![1, 0] < literalAlgPBAObj σ0 4 3
  rw [hlit, htrue]; linarith

/-- Omitting the `r = 0` candidate when `pbaCutoffCount ≥ 1` yields a strictly suboptimal value. -/
theorem erratum_omitted_r0_candidate_suboptimal :
    Antitone (![28, 4] : Fin 2 → ℝ) ∧ (∀ i : Fin 2, 0 < (![28, 4] : Fin 2 → ℝ) i) ∧
      (2 : ℝ) < 8 * 1 ∧ (0 : ℝ) < 396 / 25 ∧
      pbaCutoffCount (![28, 4] : Fin 2 → ℝ) (8 * 1) ((396 / 25) / (2 * (8 * 1))) = 1 ∧
      pbaAlgDist (![28, 4] : Fin 2 → ℝ) 1 8 (396 / 25) 0 false +
          (396 / 25 : ℝ) * pbaAlgRate (![28, 4] : Fin 2 → ℝ) 1 8 (396 / 25) 0 false = 32 ∧
      pbaAlgDist (![28, 4] : Fin 2 → ℝ) 1 8 (396 / 25) 0 false +
          (396 / 25 : ℝ) * pbaAlgRate (![28, 4] : Fin 2 → ℝ) 1 8 (396 / 25) 0 false <
        min
          (pbaAlgDist (![28, 4] : Fin 2 → ℝ) 1 8 (396 / 25) 1 false +
            (396 / 25 : ℝ) * pbaAlgRate (![28, 4] : Fin 2 → ℝ) 1 8 (396 / 25) 1 false)
          (pbaAlgDist (![28, 4] : Fin 2 → ℝ) 1 8 (396 / 25) 1 true +
            (396 / 25 : ℝ) * pbaAlgRate (![28, 4] : Fin 2 → ℝ) 1 8 (396 / 25) 1 true) := by
  let σ0 : Fin 2 → ℝ := ![28, 4]
  have hanti : Antitone σ0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [σ0]; norm_num
  have hpos : ∀ i : Fin 2, 0 < σ0 i := fun i ↦ by fin_cases i <;> simp [σ0]
  have hdbar : pbaCutoffCount σ0 (8 * 1) ((396 / 25) / (2 * (8 * 1))) = 1 := by
    rw [pbaCutoffCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
        (396 / 25 : ℝ) / (2 * (8 * 1)) < σ0 i / (4 * (8 * 1 - 1))) = {0} := by
      ext i; fin_cases i <;> simp [σ0] <;> norm_num
    rw [hfilt, Finset.card_singleton]
  have hdisc : pbaDiscriminant 28 (8 * 1) ((396 / 25) / (2 * (8 * 1))) = 1 / 10 := by
    rw [pbaDiscriminant_def]
    have harg : 1 - 4 * ((396 / 25 : ℝ) / (2 * (8 * 1))) * (8 * 1 - 1) / 28 = (1 / 10) ^ 2 := by
      norm_num
    rw [harg, Real.sqrt_sq (by norm_num)]
  have h0 : pbaAlgDist σ0 1 8 (396 / 25) 0 false +
      (396 / 25 : ℝ) * pbaAlgRate σ0 1 8 (396 / 25) 0 false = 32 := by
    rw [pbaAlgDist_zero _ (by norm_num) (by norm_num),
      pbaAlgRate_zero (fun i ↦ (hpos i).ne') (by norm_num) (by norm_num), Fin.sum_univ_two]
    simp [σ0]; norm_num
  have hodd : pbaAlgDist σ0 1 8 (396 / 25) 1 false +
      (396 / 25 : ℝ) * pbaAlgRate σ0 1 8 (396 / 25) 1 false =
      92 / 5 + (198 / 25 : ℝ) * Real.log (77 / 9) := by
    rw [pbaAlgDist_def, pbaAlgRate_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [σ0, pbaAlgDistVec_def, pbaRootMinus_def, pbaRateTerm_def, Fin.val_zero, Fin.val_one,
      cons_val_zero, cons_val_one]; rw [hdisc]; norm_num; ring
  have heven : pbaAlgDist σ0 1 8 (396 / 25) 1 true +
      (396 / 25 : ℝ) * pbaAlgRate σ0 1 8 (396 / 25) 1 true =
      108 / 5 + (198 / 25 : ℝ) * Real.log (63 / 11) := by
    rw [pbaAlgDist_def, pbaAlgRate_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [σ0, pbaAlgDistVec_def, pbaClampedRootPlus_def, pbaRootPlus_def, pbaRateTerm_def,
      Fin.val_zero, Fin.val_one, cons_val_zero, cons_val_one]; rw [hdisc]; norm_num; ring
  have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp2 : Real.exp 2 < 77 / 9 := by
    have hpow := pow_lt_pow_left₀ he (Real.exp_nonneg 1) (by norm_num : 2 ≠ 0)
    have hexp_eq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hexp32 : Real.exp (3 / 2) < 63 / 11 := by
    have hpow3 := pow_lt_pow_left₀ he (Real.exp_nonneg 1) (by norm_num : 3 ≠ 0)
    have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hlt_sq : Real.exp (3 / 2) ^ 2 < (63 / 11 : ℝ) ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt_sq
  have hlog_odd : 2 < Real.log (77 / 9) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  have hlog_even : 3 / 2 < Real.log (63 / 11) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp32
  refine ⟨hanti, hpos, by norm_num, by norm_num, hdbar, h0, ?_⟩
  change pbaAlgDist σ0 1 8 (396 / 25) 0 false + _ < min _ _
  rw [h0, hodd, heven, lt_min_iff]; constructor <;> linarith

/-- Unclamped `pbaRootPlus` exceeds `σ_1² / α` and yields a strictly negative rate term. -/
theorem erratum_unclamped_rootPlus_infeasible :
    (1 / 4 : ℝ) < (28 : ℝ) / (4 * (8 - 1)) ∧ (28 : ℝ) / 8 < pbaRootPlus 28 8 (1 / 4) ∧
      pbaRootPlus 28 8 (1 / 4) < (28 : ℝ) / (8 - 1) ∧
      pbaRateTerm 28 8 (pbaRootPlus 28 8 (1 / 4)) < 0 := by
  have hd : pbaRootPlus 28 8 (1 / 4) = 2 * (1 + Real.sqrt (3 / 4)) := by
    rw [pbaRootPlus_def, pbaDiscriminant_def]
    rw [show 1 - 4 * (1 / 4 : ℝ) * (8 - 1) / 28 = 3 / 4 by norm_num]; ring
  have hsqrt_gt : (3 / 4 : ℝ) < Real.sqrt (3 / 4) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4), Real.sqrt_nonneg (3 / 4)]
  have hsqrt_lt : Real.sqrt (3 / 4) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨by norm_num, by linarith, by linarith, ?_⟩
  rw [pbaRateTerm_def]; set D := pbaRootPlus 28 8 (1 / 4); have hD_pos : 0 < D := by linarith
  exact Real.log_neg
    (by linarith [(lt_div_iff₀ hD_pos).mpr (by linarith : (8 - 1 : ℝ) * D < 28)])
    (by linarith [(div_lt_iff₀ hD_pos).mpr (by linarith : (28 : ℝ) < 8 * D)])

end Papers.arxiv_2106_02796
