module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2107_06040.GaussianComparisonAux

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.Probability.Distributions.GaussianResolvent
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Berman's Normal Comparison Inequality

Formalization of Berman's normal comparison inequality (Berman 1971, Eq. 4.5,
`ArkivCCT.tex:725–731`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.06040».berman_normal_comparison_inequality`

## Source correspondence

- `ArkivCCT.tex` (`arXiv:2107.06040v4`), Section 5
  (`ArkivCCT.tex:725–731`): `berman_normal_comparison_inequality`.

## Notes on source exposition

- In `ArkivCCT.tex:727`, Berman's comparison inequality is printed with `≥` instead of `≤` and
  with index typo `|\rho_{j,k}|` inside a sum over `1 \le q < s \le m`;
  `berman_normal_comparison_inequality` formalizes the mathematically sound `≤` bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix ContDiff


private lemma berman_kernel_mono {a r₁ r₂ : ℝ} (ha : 0 ≤ a) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hr₂ : r₂ < 1) :
    (Real.sqrt (1 - r₁ ^ 2))⁻¹ * (Real.exp (-a / (1 + r₁)) + Real.exp (-a / (1 - r₁))) ≤
      (Real.sqrt (1 - r₂ ^ 2))⁻¹ * (Real.exp (-a / (1 + r₂)) + Real.exp (-a / (1 - r₂))) := by
  let f : ℝ → ℝ := fun r ↦
    (Real.sqrt (1 - r ^ 2))⁻¹ * (Real.exp (-a / (1 + r)) + Real.exp (-a / (1 - r)))
  have hcont : ContinuousOn f (Ico 0 1) := by
    intro r hr_mem
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr_mem.1, hr_mem.2]
    have h1pr : (1 + r) ≠ 0 := by linarith [hr_mem.1]
    have h1mr : (1 - r) ≠ 0 := by linarith [hr_mem.2]
    have hc1 : ContinuousAt (fun x : ℝ ↦ (Real.sqrt (1 - x ^ 2))⁻¹) r :=
      ((continuous_const.sub (continuous_pow 2)).sqrt).continuousAt.inv₀
        (Real.sqrt_pos.mpr h1r2).ne'
    have hc2 : ContinuousAt (fun x : ℝ ↦ Real.exp (-a / (1 + x))) r :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) h1pr)
    have hc3 : ContinuousAt (fun x : ℝ ↦ Real.exp (-a / (1 - x))) r :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1mr)
    exact (hc1.mul (hc2.add hc3)).continuousWithinAt
  have hderiv : ∀ r ∈ interior (Ico (0 : ℝ) 1),
      HasDerivAt f
        ((r * (1 + r) + a * (1 - r)) / ((1 - r ^ 2) * (1 + r) * Real.sqrt (1 - r ^ 2)) *
            Real.exp (-a / (1 + r)) +
          (r * (1 - r) - a * (1 + r)) / ((1 - r ^ 2) * (1 - r) * Real.sqrt (1 - r ^ 2)) *
            Real.exp (-a / (1 - r))) r := by
    rw [interior_Ico]
    intro r hr_mem
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_mem.2
    have h1pr : 0 < 1 + r := by linarith [hr_mem.1]
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr_mem.1, hr_mem.2]
    have hs_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1r2
    have hd_sq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
        ((-2 * r) / (2 * Real.sqrt (1 - r ^ 2))) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
        simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_pow 2 r)
      exact h1.sqrt h1r2.ne'
    have hd_inv : HasDerivAt (fun x : ℝ ↦ (Real.sqrt (1 - x ^ 2))⁻¹)
        (r / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2))) r := by
      refine (hd_sq.inv hs_pos.ne').congr_deriv ?_
      have hsq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r2.le
      calc -(-2 * r / (2 * Real.sqrt (1 - r ^ 2))) / Real.sqrt (1 - r ^ 2) ^ 2
          = r / (Real.sqrt (1 - r ^ 2) ^ 2 * Real.sqrt (1 - r ^ 2)) := by
              field_simp [hs_pos.ne']
        _ = r / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) := by rw [hsq]
    have hd_e1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a / (1 + x)))
        (Real.exp (-a / (1 + r)) * (a / (1 + r) ^ 2)) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -a / (1 + x)) (a / (1 + r) ^ 2) r := by
        refine ((hasDerivAt_const r (-a)).div
          ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r)) h1pr.ne').congr_deriv ?_
        simp only [Pi.add_apply, id_eq]; ring
      exact h1.exp
    have hd_e2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a / (1 - x)))
        (Real.exp (-a / (1 - r)) * (-a / (1 - r) ^ 2)) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -a / (1 - x)) (-a / (1 - r) ^ 2) r := by
        refine ((hasDerivAt_const r (-a)).div
          ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)) h1mr.ne').congr_deriv ?_
        simp only [id_eq]; ring
      exact h1.exp
    refine (hd_inv.mul (hd_e1.add hd_e2)).congr_deriv ?_
    have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    calc r / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) *
            (Real.exp (-a / (1 + r)) + Real.exp (-a / (1 - r))) +
          (Real.sqrt (1 - r ^ 2))⁻¹ *
            (Real.exp (-a / (1 + r)) * (a / (1 + r) ^ 2) +
              Real.exp (-a / (1 - r)) * (-a / (1 - r) ^ 2))
        = (r / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) +
            (Real.sqrt (1 - r ^ 2))⁻¹ * (a / (1 + r) ^ 2)) * Real.exp (-a / (1 + r)) +
          (r / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) +
            (Real.sqrt (1 - r ^ 2))⁻¹ * (-a / (1 - r) ^ 2)) * Real.exp (-a / (1 - r)) := by ring
      _ = (r * (1 + r) + a * (1 - r)) / ((1 - r ^ 2) * (1 + r) * Real.sqrt (1 - r ^ 2)) *
            Real.exp (-a / (1 + r)) +
          (r * (1 - r) - a * (1 + r)) / ((1 - r ^ 2) * (1 - r) * Real.sqrt (1 - r ^ 2)) *
            Real.exp (-a / (1 - r)) := by
          congr 2
          · simp only [hfac]; field_simp [h1mr.ne', h1pr.ne', hs_pos.ne']
          · simp only [hfac]; field_simp [h1mr.ne', h1pr.ne', hs_pos.ne']; ring
  have hmono : MonotoneOn f (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont
      (fun r hr_mem ↦ (hderiv r hr_mem).differentiableAt.differentiableWithinAt) ?_
    intro r hr_mem
    rw [(hderiv r hr_mem).deriv]
    rw [interior_Ico] at hr_mem
    have hr0 : 0 < r := hr_mem.1
    have hr1' : r < 1 := hr_mem.2
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1'
    have h1pr : 0 < 1 + r := by linarith
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hs_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1r2
    let x : ℝ := 2 * a * r / (1 - r ^ 2)
    have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have hexp_rel : Real.exp (-a / (1 + r)) = Real.exp x * Real.exp (-a / (1 - r)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [x]
      have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [hfac]; field_simp [h1mr.ne', h1pr.ne']; ring
    have hexp_lb : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx_nn 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
        pow_one, Nat.cast_one] at hsum
      linarith
    have hcoeff_pos : 0 ≤ (1 - r) * (r * (1 + r) + a * (1 - r)) := by positivity
    have hnum_nn : 0 ≤ (1 - r) * (r * (1 + r) + a * (1 - r)) * (1 + x + x ^ 2 / 2) +
        (1 + r) * (r * (1 - r) - a * (1 + r)) := by
      refine nonneg_of_mul_nonneg_left ?_ (by positivity : 0 < (1 - r ^ 2) ^ 3)
      have hpoly :
          ((1 - r) * (r * (1 + r) + a * (1 - r)) * (1 + x + x ^ 2 / 2) +
            (1 + r) * (r * (1 - r) - a * (1 + r))) * (1 - r ^ 2) ^ 3 =
          2 * r * (1 - r ^ 2) *
            ((1 - r ^ 2) * (1 - r ^ 2 - a) ^ 2 +
              r * a * (1 - r) ^ 2 * (1 + r - a) ^ 2) := by
        dsimp only [x]; field_simp [h1r2.ne']; ring
      rw [hpoly]
      have hsq1 : 0 ≤ (1 - r ^ 2 - a) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (1 + r - a) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ 2 * r * (1 - r ^ 2) := by positivity
      have h2 : 0 ≤ (1 - r ^ 2) * (1 - r ^ 2 - a) ^ 2 := by positivity
      have h3 : 0 ≤ r * a * (1 - r) ^ 2 * (1 + r - a) ^ 2 := by positivity
      nlinarith
    have hbrack_nn : 0 ≤ (1 - r) * (r * (1 + r) + a * (1 - r)) * Real.exp (-a / (1 + r)) +
        (1 + r) * (r * (1 - r) - a * (1 + r)) * Real.exp (-a / (1 - r)) := by
      rw [hexp_rel, ← mul_assoc, ← add_mul]
      refine mul_nonneg ?_ (Real.exp_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hexp_lb hcoeff_pos
      linarith
    have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    have h_eq :
        (r * (1 + r) + a * (1 - r)) / ((1 - r ^ 2) * (1 + r) * Real.sqrt (1 - r ^ 2)) *
            Real.exp (-a / (1 + r)) +
          (r * (1 - r) - a * (1 + r)) / ((1 - r ^ 2) * (1 - r) * Real.sqrt (1 - r ^ 2)) *
            Real.exp (-a / (1 - r)) =
        ((1 - r) * (r * (1 + r) + a * (1 - r)) * Real.exp (-a / (1 + r)) +
          (1 + r) * (r * (1 - r) - a * (1 + r)) * Real.exp (-a / (1 - r))) /
        ((1 - r ^ 2) ^ 2 * Real.sqrt (1 - r ^ 2)) := by
      simp only [hfac]; field_simp [h1mr.ne', h1pr.ne', hs_pos.ne']
    rw [h_eq]
    exact div_nonneg hbrack_nn (by positivity)
  exact hmono ⟨hr₁, hr.trans_lt hr₂⟩ ⟨hr₁.trans hr, hr₂⟩ hr

private lemma interpCorrMatrix_eq {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    interpCorrMatrix R t = (1 - t) • (1 : Matrix (Fin m) (Fin m) ℝ) + t • R := rfl

private lemma cutoffErase1_eq {m : ℕ} (u ε : ℝ) (q : Fin m)
    (z : EuclideanSpace ℝ (Fin m)) :
    cutoffErase1 u ε q z = ∏ i ∈ Finset.univ.erase q, smoothBox u ε (z i) := rfl

private lemma cutoffErase2_eq {m : ℕ} (u ε : ℝ) (q s : Fin m)
    (z : EuclideanSpace ℝ (Fin m)) :
    cutoffErase2 u ε q s z =
      ∏ i ∈ (Finset.univ.erase q).erase s, smoothBox u ε (z i) := rfl

private lemma integral_abs_deriv_pair_le {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1)
    {u ε t : ℝ} (hu : 0 < u) (hε : 0 < ε) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q s : Fin m} (hqs : q ≠ s) :
    ∫ z, |smoothBoxDeriv u ε (z q)| * |smoothBoxDeriv u ε (z s)|
        ∂(multivariateGaussian 0 (interpCorrMatrix R t)) ≤
      2 * ((2 * π * Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
        (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|)))) := by
  obtain ⟨B₁, _, hB₁, _, hB₁_le, _⟩ := exists_smoothBoxDeriv_bounds (u := u) hε
  let Rt := interpCorrMatrix R t
  have hRt_pd : Rt.PosDef := interpCorrMatrix_posDef hR ht0 ht1
  have hRt_diag : ∀ i, Rt i i = 1 := fun i ↦ by
    dsimp only [Rt]; rw [interpCorrMatrix_eq]; simp [hdiag i]
  have hRt_qs : Rt q s = t * R q s := by
    dsimp only [Rt]; rw [interpCorrMatrix_eq]; simp [hqs]
  have hmp := measurePreserving_pair_multivariateGaussian hRt_pd.posSemidef hRt_diag hqs
  let ρ : ℝ := t * R q s
  let ρ₀ : ℝ := |R q s|
  have hρ₀_lt : ρ₀ < 1 := abs_offDiag_lt_one_of_posDef hR hdiag hqs
  have hρ_le : |ρ| ≤ ρ₀ := by
    dsimp only [ρ, ρ₀]; rw [abs_mul, abs_of_nonneg ht0]; nlinarith [abs_nonneg (R q s)]
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have : |ρ| < 1 := hρ_le.trans_lt hρ₀_lt
    rw [← sq_abs ρ]; nlinarith [abs_nonneg ρ]
  have hS2_pd : (bivariateCovMatrix 1 1 ρ).PosDef := by
    have hpsd := posSemidef_bivariateCovMatrix (σ₁ := 1) (σ₂ := 1) (δ := ρ)
      zero_lt_one (by nlinarith)
    rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective]
    refine ⟨hpsd, ?_⟩
    rw [← Matrix.PosSemidef.posDef_iff_mulVec_injective hpsd,
      hpsd.posDef_iff_det_ne_zero, det_bivariateCovMatrix]
    simpa using h1ρ.ne'
  let g' : ℝ → ℝ := fun x ↦ |smoothBoxDeriv u ε x|
  have hg'_cont : Continuous g' := (continuous_smoothBoxDeriv u ε).abs
  have hg'_nonneg : ∀ x, 0 ≤ g' x := fun _ ↦ abs_nonneg _
  have hg'_le : ∀ x, g' x ≤ B₁ := fun x ↦ hB₁_le x
  let proj2 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then z q else z s)
  have h_push :
      ∫ z, g' (z q) * g' (z s) ∂(multivariateGaussian 0 Rt) =
        ∫ w : EuclideanSpace ℝ (Fin 2), g' (w 0) * g' (w 1)
          ∂(multivariateGaussian 0 (bivariateCovMatrix 1 1 ρ)) := by
    have hmp' : MeasurePreserving proj2 (multivariateGaussian 0 Rt)
        (multivariateGaussian 0 (bivariateCovMatrix 1 1 ρ)) := by
      simpa only [proj2, ρ, ← hRt_qs] using hmp
    rw [← hmp'.map_eq,
      integral_map (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ g' (w 0) * g' (w 1))
        hmp'.measurable.aemeasurable
        (((hg'_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
          (hg'_cont.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).aestronglyMeasurable)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [proj2])
  rw [h_push, TauCeti.Probability.multivariateGaussian_eq_withDensity hS2_pd 0]
  rw [integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
    (Eventually.of_forall fun w ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDF_def]; exact ENNReal.ofReal_lt_top)
    (fun w : EuclideanSpace ℝ (Fin 2) ↦ g' (w 0) * g' (w 1))]
  let φ₂ : ℝ → ℝ → ℝ := fun x y ↦
    (2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ *
      Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
  have hpdf_eq : ∀ w : EuclideanSpace ℝ (Fin 2),
      ((TauCeti.Probability.multivariateGaussianPDF 0 (bivariateCovMatrix 1 1 ρ) w).toReal •
        (g' (w 0) * g' (w 1))) = g' (w 0) * (g' (w 1) * φ₂ (w 0) (w 1)) := by
    intro w
    rw [smul_eq_mul, TauCeti.Probability.toReal_multivariateGaussianPDF,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hdet : (bivariateCovMatrix 1 1 ρ).det = 1 - ρ ^ 2 := by
      rw [det_bivariateCovMatrix]; ring
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    have hpref : (2 * π) ^ (-(2 : ℝ) / 2) * (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) =
        (2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ := by
      rw [show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
        show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1ρ.le,
        ← Real.sqrt_eq_rpow]
      field_simp [h1ρ.ne', Real.pi_ne_zero]
    have hquad : inner ℝ (w - 0) ((bivariateCovMatrix 1 1 ρ)⁻¹.toEuclideanLin (w - 0)) =
        ((w 0) ^ 2 - 2 * ρ * (w 0) * (w 1) + (w 1) ^ 2) / (1 - ρ ^ 2) := by
      have hinv : (bivariateCovMatrix 1 1 ρ)⁻¹ =
          (1 - ρ ^ 2)⁻¹ • !![(1 : ℝ), -ρ; -ρ, 1] := by
        rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [bivariateCovMatrix_def, Matrix.adjugate_fin_two]
      rw [sub_zero, PiLp.inner_apply, hinv]
      dsimp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Fin.sum_univ_two,
        Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      field_simp [h1ρ.ne']; ring
    dsimp only [φ₂]; rw [hcard, hdet, hpref, hquad]
    have hexp :
        Real.exp (-((w.ofLp 0 ^ 2 - 2 * ρ * w.ofLp 0 * w.ofLp 1 + w.ofLp 1 ^ 2) /
            (1 - ρ ^ 2)) / 2) =
          Real.exp (-(w.ofLp 0 ^ 2 - 2 * ρ * w.ofLp 0 * w.ofLp 1 + w.ofLp 1 ^ 2) /
            (2 * (1 - ρ ^ 2))) := by
      congr 1; rw [neg_div, div_div, mul_comm (1 - ρ ^ 2) 2]; ring
    rw [hexp]; ring
  simp_rw [hpdf_eq]
  let e2 : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun w ↦ (w 0, w 1)
  have hmp_e2 : MeasurePreserving e2 volume (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))
  have h_to_prod :
      ∫ w : EuclideanSpace ℝ (Fin 2), g' (w 0) * (g' (w 1) * φ₂ (w 0) (w 1)) =
        ∫ p : ℝ × ℝ, g' p.1 * (g' p.2 * φ₂ p.1 p.2) ∂(volume.prod volume) := by
    rw [← hmp_e2.map_eq,
      integral_map (f := fun p : ℝ × ℝ ↦ g' p.1 * (g' p.2 * φ₂ p.1 p.2))
        hmp_e2.measurable.aemeasurable
        (((hg'_cont.comp continuous_fst).mul ((hg'_cont.comp continuous_snd).mul
          (by dsimp only [φ₂]; fun_prop))).aestronglyMeasurable)]
  rw [h_to_prod]
  let M_diag : ℝ := (2 * π * Real.sqrt (1 - |ρ| ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 + |ρ|))
  let M_anti : ℝ := (2 * π * Real.sqrt (1 - |ρ| ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 - |ρ|))
  let B_fun : ℝ → ℝ := fun x ↦
    if x ∈ Icc (-u - ε) (-u) ∪ Icc u (u + ε) then M_diag + M_anti else 0
  obtain ⟨hint_neg1, hint_pos1⟩ := integral_abs_smoothBoxDeriv_side hu hε
  have hρ_abs_lt : |ρ| < 1 := hρ_le.trans_lt hρ₀_lt
  have h_anti_bound : ∀ {x y : ℝ}, ρ * (x * y) ≤ 0 → u ≤ |x| → u ≤ |y| → φ₂ x y ≤ M_anti := by
    intro x y hsign hx hy
    dsimp only [φ₂, M_anti]
    rw [sq_abs ρ]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1m_abs : 0 < 1 - |ρ| := sub_pos.mpr hρ_abs_lt
    have h1p_abs : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
    have hfac : 2 * (1 - ρ ^ 2) = 2 * (1 - |ρ|) * (1 + |ρ|) := by rw [← sq_abs ρ]; ring
    have hquad_anti : 2 * (1 + |ρ|) * u ^ 2 ≤ x ^ 2 - 2 * ρ * x * y + y ^ 2 := by
      have hneg_prod : -2 * ρ * x * y = 2 * |ρ| * (|x| * |y|) := by
        have habs : |ρ * (x * y)| = -(ρ * (x * y)) := abs_of_nonpos hsign
        rw [abs_mul ρ (x * y), abs_mul x y] at habs
        linarith
      have hxy : u ^ 2 ≤ |x| * |y| := by nlinarith [abs_nonneg x, abs_nonneg y]
      nlinarith [abs_nonneg ρ, sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]
    rw [div_le_div_iff₀ (by positivity) h1m_abs, hfac]
    calc -(x ^ 2 - 2 * ρ * x * y + y ^ 2) * (1 - |ρ|)
        ≤ -(2 * (1 + |ρ|) * u ^ 2) * (1 - |ρ|) :=
          mul_le_mul_of_nonneg_right (by linarith) h1m_abs.le
      _ = -u ^ 2 * (2 * (1 - |ρ|) * (1 + |ρ|)) := by ring
  have h_side_bound : ∀ {a b x M : ℝ}, a ≤ b →
      (∀ y ∈ Ioc a b, u ≤ |y| ∧ φ₂ x y ≤ M) →
      (∫ y in a..b, g' y) = 1 → ∫ y in a..b, g' y * φ₂ x y ≤ M := by
    intro a b x M hab hpt hint1
    rw [intervalIntegral.integral_of_le hab]
    calc ∫ y in Ioc a b, g' y * φ₂ x y
        ≤ ∫ y in Ioc a b, g' y * M :=
          setIntegral_mono_on ((hg'_cont.mul (by dsimp only [φ₂]; fun_prop)).integrableOn_Ioc)
            ((hg'_cont.mul continuous_const).integrableOn_Ioc) measurableSet_Ioc
            fun y hy ↦ mul_le_mul_of_nonneg_left (hpt y hy).2 (hg'_nonneg y)
      _ = (∫ y in a..b, g' y) * M := by
          rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const]
      _ = M := by rw [hint1, one_mul]
  have h_inner_bound : ∀ x : ℝ, ∫ y : ℝ, g' x * (g' y * φ₂ x y) ≤ g' x * B_fun x := by
    intro x
    dsimp only [B_fun]
    by_cases hx_mem : x ∈ Icc (-u - ε) (-u) ∪ Icc u (u + ε)
    · split_ifs
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hg'_nonneg x)
      rw [integral_mul_abs_smoothBoxDeriv_eq hu hε (by dsimp only [φ₂]; fun_prop)]
      dsimp only [g'] at h_side_bound hint_neg1 hint_pos1
      rcases hx_mem with hx_neg | hx_pos
      · have hx_abs : u ≤ |x| := by
          rw [abs_of_nonpos (by linarith [hx_neg.2])]; linarith [hx_neg.2]
        rcases le_or_gt 0 ρ with hρ_pos | hρ_neg
        · have h_neg_int : ∫ y in (-u - ε)..(-u), |smoothBoxDeriv u ε y| * φ₂ x y ≤ M_diag := by
            refine h_side_bound (by linarith) (fun y hy ↦ ?_) hint_neg1
            have hy_abs : u ≤ |y| := by
              rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2]
            exact ⟨hy_abs, bivariateNormalPDFReal_le_exp le_rfl hρ_abs_lt hu hx_abs hy_abs⟩
          have h_pos_int : ∫ y in u..(u + ε), |smoothBoxDeriv u ε y| * φ₂ x y ≤ M_anti := by
            refine h_side_bound (by linarith) (fun y hy ↦ ?_) hint_pos1
            have hy_abs : u ≤ |y| := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1.le
            have hxy_neg : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hx_neg.2])
              (by linarith [hy.1])
            exact ⟨hy_abs, h_anti_bound (mul_nonpos_of_nonneg_of_nonpos hρ_pos hxy_neg)
              hx_abs hy_abs⟩
          linarith
        · have h_neg_int : ∫ y in (-u - ε)..(-u), |smoothBoxDeriv u ε y| * φ₂ x y ≤ M_anti := by
            refine h_side_bound (by linarith) (fun y hy ↦ ?_) hint_neg1
            have hy_abs : u ≤ |y| := by
              rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2]
            have hxy_pos : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos (by linarith [hx_neg.2])
              (by linarith [hy.2])
            exact ⟨hy_abs, h_anti_bound (mul_nonpos_of_nonpos_of_nonneg hρ_neg.le hxy_pos)
              hx_abs hy_abs⟩
          have h_pos_int : ∫ y in u..(u + ε), |smoothBoxDeriv u ε y| * φ₂ x y ≤ M_diag := by
            refine h_side_bound (by linarith) (fun y hy ↦ ?_) hint_pos1
            have hy_abs : u ≤ |y| := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1.le
            exact ⟨hy_abs, bivariateNormalPDFReal_le_exp le_rfl hρ_abs_lt hu hx_abs hy_abs⟩
          linarith
      · have hx_abs : u ≤ |x| := by rw [abs_of_pos (by linarith [hx_pos.1])]; exact hx_pos.1
        rcases le_or_gt 0 ρ with hρ_pos | hρ_neg
        · have h_neg_int : ∫ y in (-u - ε)..(-u), |smoothBoxDeriv u ε y| * φ₂ x y ≤ M_anti := by
            refine h_side_bound (by linarith) (fun y hy ↦ ?_) hint_neg1
            have hy_abs : u ≤ |y| := by
              rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2]
            have hxy_neg : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hx_pos.1])
              (by linarith [hy.2])
            exact ⟨hy_abs, h_anti_bound (mul_nonpos_of_nonneg_of_nonpos hρ_pos hxy_neg)
              hx_abs hy_abs⟩
          have h_pos_int : ∫ y in u..(u + ε), |smoothBoxDeriv u ε y| * φ₂ x y ≤ M_diag := by
            refine h_side_bound (by linarith) (fun y hy ↦ ?_) hint_pos1
            have hy_abs : u ≤ |y| := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1.le
            exact ⟨hy_abs, bivariateNormalPDFReal_le_exp le_rfl hρ_abs_lt hu hx_abs hy_abs⟩
          linarith
        · have h_neg_int : ∫ y in (-u - ε)..(-u), |smoothBoxDeriv u ε y| * φ₂ x y ≤ M_diag := by
            refine h_side_bound (by linarith) (fun y hy ↦ ?_) hint_neg1
            have hy_abs : u ≤ |y| := by
              rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2]
            exact ⟨hy_abs, bivariateNormalPDFReal_le_exp le_rfl hρ_abs_lt hu hx_abs hy_abs⟩
          have h_pos_int : ∫ y in u..(u + ε), |smoothBoxDeriv u ε y| * φ₂ x y ≤ M_anti := by
            refine h_side_bound (by linarith) (fun y hy ↦ ?_) hint_pos1
            have hy_abs : u ≤ |y| := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1.le
            have hxy_pos : 0 ≤ x * y := mul_nonneg (by linarith [hx_pos.1]) (by linarith [hy.1])
            exact ⟨hy_abs, h_anti_bound (mul_nonpos_of_nonpos_of_nonneg hρ_neg.le hxy_pos)
              hx_abs hy_abs⟩
          linarith
    · have hnot : x ∉ Ioo (-u - ε) (-u) ∪ Ioo u (u + ε) := fun hm ↦
        hx_mem (hm.elim (fun h ↦ Or.inl ⟨h.1.le, h.2.le⟩) (fun h ↦ Or.inr ⟨h.1.le, h.2.le⟩))
      simp [g', smoothBoxDeriv_eq_zero_of_not_mem hu hε hnot]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ g' p.1 * (g' p.2 * φ₂ p.1 p.2))
      (volume.prod volume) := by
    have h_orig : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
        g' (w 0) * (g' (w 1) * φ₂ (w 0) (w 1))) volume := by
      have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
          (multivariateGaussian 0 (bivariateCovMatrix 1 1 ρ)) := integrable_const 1
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS2_pd 0,
        integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
          (Eventually.of_forall fun w ↦ by
            rw [TauCeti.Probability.multivariateGaussianPDF_def]; exact ENNReal.ofReal_lt_top)]
        at h1
      have h_prob : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
          (TauCeti.Probability.multivariateGaussianPDF 0 (bivariateCovMatrix 1 1 ρ) w).toReal)
          volume := by
        simpa only [smul_eq_mul, one_mul] using h1
      refine (h_prob.smul_const (B₁ * B₁)).mono'
        (((hg'_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
          ((hg'_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mul
            (by dsimp only [φ₂]; fun_prop))).aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ ?_)
      have hpe := hpdf_eq w
      rw [← hpe, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [abs_mul, abs_of_nonneg (hg'_nonneg _), abs_of_nonneg (hg'_nonneg _)]
      exact mul_le_mul (hg'_le (w 0)) (hg'_le (w 1)) (hg'_nonneg _) hB₁.le
    rw [← hmp_e2.map_eq]
    have hφ₂_cont : Continuous (fun p : ℝ × ℝ ↦ φ₂ p.1 p.2) := by dsimp only [φ₂]; fun_prop
    have h_meas_f : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g' p.1 * (g' p.2 * φ₂ p.1 p.2))
        (Measure.map e2 volume) :=
      ((hg'_cont.comp continuous_fst).mul
        ((hg'_cont.comp continuous_snd).mul hφ₂_cont)).aestronglyMeasurable
    exact (integrable_map_measure h_meas_f hmp_e2.measurable.aemeasurable).mpr h_orig
  rw [integral_prod _ hint_prod]
  have hB_eq : ∀ x : ℝ, g' x * B_fun x = g' x * (M_diag + M_anti) := fun x ↦ by
    dsimp only [B_fun]; split_ifs with h1
    · rfl
    · have hnot : x ∉ Ioo (-u - ε) (-u) ∪ Ioo u (u + ε) := fun hm ↦
        h1 (hm.elim (fun h ↦ Or.inl ⟨h.1.le, h.2.le⟩) (fun h ↦ Or.inr ⟨h.1.le, h.2.le⟩))
      simp [g', smoothBoxDeriv_eq_zero_of_not_mem hu hε hnot]
  have hg'_int : Integrable g' := by
    have hsupp : Function.support g' ⊆ Icc (-u - ε) (u + ε) := by
      intro x hx
      simp only [Function.mem_support, ne_eq, g', abs_eq_zero] at hx
      have hmem : x ∈ Ioo (-u - ε) (-u) ∪ Ioo u (u + ε) := by
        by_contra hnot; exact hx (smoothBoxDeriv_eq_zero_of_not_mem hu hε hnot)
      rcases hmem with h1 | h2
      · exact ⟨h1.1.le, by linarith [h1.2]⟩
      · exact ⟨by linarith [h2.1], h2.2.le⟩
    exact hg'_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  calc ∫ x : ℝ, ∫ y : ℝ, g' x * (g' y * φ₂ x y)
      ≤ ∫ x : ℝ, g' x * B_fun x :=
        integral_mono hint_prod.integral_prod_left ((hg'_int.mul_const (M_diag + M_anti)).congr
          (Eventually.of_forall fun x ↦ (hB_eq x).symm)) h_inner_bound
    _ = (∫ x : ℝ, g' x) * (M_diag + M_anti) := by
        simp_rw [hB_eq]; exact integral_mul_const _ _
    _ = 2 * (M_diag + M_anti) := by
        have h1 : (∫ x : ℝ, g' x) = ∫ x : ℝ, |smoothBoxDeriv u ε x| * 1 := by simp [g']
        rw [h1, integral_mul_abs_smoothBoxDeriv_eq hu hε continuous_const]
        simp only [mul_one, hint_neg1, hint_pos1]; norm_num
    _ ≤ 2 * ((2 * π * Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
          (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|)))) := by
        dsimp only [M_diag, M_anti]
        have hmono_k := berman_kernel_mono (sq_nonneg u) (abs_nonneg ρ) hρ_le hρ₀_lt
        dsimp only [ρ₀] at hmono_k
        rw [sq_abs (R q s)] at hmono_k
        have hfactor :
            (2 * π * Real.sqrt (1 - |ρ| ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 + |ρ|)) +
              (2 * π * Real.sqrt (1 - |ρ| ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 - |ρ|)) =
            (2 * π)⁻¹ * ((Real.sqrt (1 - |ρ| ^ 2))⁻¹ *
              (Real.exp (-u ^ 2 / (1 + |ρ|)) + Real.exp (-u ^ 2 / (1 - |ρ|)))) := by
          rw [mul_inv]; ring
        have hfactor0 :
            (2 * π * Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
              (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|))) =
            (2 * π)⁻¹ * ((Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
              (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|)))) := by
          rw [mul_inv]; ring
        rw [hfactor, hfactor0]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmono_k (by positivity)) zero_le_two

private lemma integral_dXdt_eq {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1)
    {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        (∑ q : Fin m,
          (-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 q + (1 / (2 * Real.sqrt t₀)) * p.2 q) *
            (smoothBoxDeriv u ε ((Real.sqrt (1 - t₀) • p.1 + Real.sqrt t₀ • p.2) q) *
              cutoffErase1 u ε q (Real.sqrt (1 - t₀) • p.1 + Real.sqrt t₀ • p.2)))
      ∂((multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) R)) =
      ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, R q s *
        ∫ z, (smoothBoxDeriv u ε (z q) * smoothBoxDeriv u ε (z s) *
          cutoffErase2 u ε q s z) ∂(multivariateGaussian 0 (interpCorrMatrix R t₀)) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hB₁_le, hB₂_le⟩ := exists_smoothBoxDeriv_bounds (u := u) hε
  let P := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1).prod
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) R)
  let X0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ Real.sqrt (1 - t₀) • p.1 + Real.sqrt t₀ • p.2
  let H_q : Fin m → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun q z ↦ smoothBoxDeriv u ε (z q) * cutoffErase1 u ε q z
  let pairTerm : Fin m → Fin m → EuclideanSpace ℝ (Fin m) → ℝ := fun q s z ↦
    smoothBoxDeriv u ε (z q) * smoothBoxDeriv u ε (z s) * cutoffErase2 u ε q s z
  have hg1 := continuous_smoothBoxDeriv u ε
  have hg2 := continuous_smoothBoxDeriv2 u ε
  have hXt : Continuous X0 :=
    (continuous_fst.const_smul (Real.sqrt (1 - t₀))).add
      (continuous_snd.const_smul (Real.sqrt t₀))
  have hHq_cont : ∀ q, Continuous (H_q q) := fun q ↦
    (hg1.comp (EuclideanSpace.proj (𝕜 := ℝ) q).continuous).mul (continuous_cutoffErase1 u ε q)
  have hHq_bdd : ∀ q z, |H_q q z| ≤ B₁ := fun q z ↦ by
    dsimp only [H_q]; rw [abs_mul]
    calc |smoothBoxDeriv u ε (z q)| * |cutoffErase1 u ε q z|
        ≤ B₁ * 1 := mul_le_mul (hB₁_le _) (cutoffErase1_abs_le_one hu hε q _)
          (abs_nonneg _) hB₁.le
      _ = B₁ := mul_one _
  have hpair_cont : ∀ q s, Continuous (pairTerm q s) := fun q s ↦
    ((hg1.comp (EuclideanSpace.proj (𝕜 := ℝ) q).continuous).mul
      (hg1.comp (EuclideanSpace.proj (𝕜 := ℝ) s).continuous)).mul (continuous_cutoffErase2 u ε q s)
  have hpair_bdd : ∀ q s z, |pairTerm q s z| ≤ B₁ ^ 2 := fun q s z ↦ by
    dsimp only [pairTerm]; rw [abs_mul, abs_mul]
    have he2 := cutoffErase2_bounds hu hε q s z
    rw [abs_of_nonneg he2.1]
    have hp1 : |smoothBoxDeriv u ε (z q)| * |smoothBoxDeriv u ε (z s)| ≤ B₁ * B₁ :=
      mul_le_mul (hB₁_le _) (hB₁_le _) (abs_nonneg _) hB₁.le
    calc |smoothBoxDeriv u ε (z q)| * |smoothBoxDeriv u ε (z s)| * cutoffErase2 u ε q s z
        ≤ (B₁ * B₁) * 1 := mul_le_mul hp1 he2.2 he2.1 (by positivity)
      _ = B₁ ^ 2 := by ring
  have h1_int : ∀ q : Fin m,
      Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        p.1 q * H_q q (X0 p)) P := fun q ↦
    integrable_linear_mul_bdd_of_isGaussian
      ((EuclideanSpace.proj (𝕜 := ℝ) q).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))))
      ((hHq_cont q).comp hXt) (fun p ↦ hHq_bdd q _)
  have h2_int : ∀ q : Fin m,
      Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        p.2 q * H_q q (X0 p)) P := fun q ↦
    integrable_linear_mul_bdd_of_isGaussian
      ((EuclideanSpace.proj (𝕜 := ℝ) q).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))))
      ((hHq_cont q).comp hXt) (fun p ↦ hHq_bdd q _)
  have h_int_q : ∀ q : Fin m,
      Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        (-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 q + (1 / (2 * Real.sqrt t₀)) * p.2 q) *
          H_q q (X0 p)) P := fun q ↦ by
    have heq : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        (-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 q + (1 / (2 * Real.sqrt t₀)) * p.2 q) *
          H_q q (X0 p)) =
        fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          (-(1 / (2 * Real.sqrt (1 - t₀))) * (p.1 q * H_q q (X0 p))) +
          ((1 / (2 * Real.sqrt t₀)) * (p.2 q * H_q q (X0 p))) := by ext p; ring
    rw [heq]; exact ((h1_int q).const_mul _).add ((h2_int q).const_mul _)
  change ∫ p, ∑ q : Fin m,
      (-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 q + (1 / (2 * Real.sqrt t₀)) * p.2 q) *
        H_q q (X0 p) ∂P = _
  rw [integral_finsetSum _ fun q _ ↦ h_int_q q]
  have h_term_q : ∀ q : Fin m,
      ∫ p, (-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 q + (1 / (2 * Real.sqrt t₀)) * p.2 q) *
          H_q q (X0 p) ∂P =
        (1 / 2) * ∑ s ∈ Finset.univ.erase q, R q s *
          ∫ z, pairTerm q s z ∂(multivariateGaussian 0 (interpCorrMatrix R t₀)) := by
    intro q
    have hsplit : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        (-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 q + (1 / (2 * Real.sqrt t₀)) * p.2 q) *
          H_q q (X0 p)) =
        fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          (-(1 / (2 * Real.sqrt (1 - t₀))) * (p.1 q * H_q q (X0 p))) +
          ((1 / (2 * Real.sqrt t₀)) * (p.2 q * H_q q (X0 p))) := by ext p; ring
    rw [hsplit, integral_add ((h1_int q).const_mul _) ((h2_int q).const_mul _),
      integral_const_mul, integral_const_mul]
    have h_g2_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        smoothBoxDeriv2 u ε (X0 p q) * cutoffErase1 u ε q (X0 p)) P :=
      integrable_of_continuous_bound
        (((hg2.comp (EuclideanSpace.proj (𝕜 := ℝ) q).continuous).mul
          (continuous_cutoffErase1 u ε q)).comp hXt)
        fun p ↦ by
          rw [abs_mul]
          calc |smoothBoxDeriv2 u ε (X0 p q)| * |cutoffErase1 u ε q (X0 p)|
              ≤ B₂ * 1 := mul_le_mul (hB₂_le _) (cutoffErase1_abs_le_one hu hε q _)
                (abs_nonneg _) hB₂.le
            _ = B₂ := mul_one _
    have h_stein1 :
        ∫ p, p.1 q * H_q q (X0 p) ∂P =
          Real.sqrt (1 - t₀) *
            ∫ p, smoothBoxDeriv2 u ε (X0 p q) * cutoffErase1 u ε q (X0 p) ∂P := by
      dsimp only [P] at h_g2_int ⊢
      have h_rhs_symm := integral_prod_symm
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          smoothBoxDeriv2 u ε (X0 p q) * cutoffErase1 u ε q (X0 p)) h_g2_int
      rw [integral_prod_symm (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          p.1 q * H_q q (X0 p)) (h1_int q),
        h_rhs_symm, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      have hst := stein_cutoffTerm_scaled_multivariateGaussian
        (Matrix.PosDef.one (R := ℝ)) (fun i ↦ by simp) hu hε q
        (Real.sqrt (1 - t₀)) (Real.sqrt t₀ • z)
      simp only [Matrix.one_apply] at hst
      have hsum0 : ∑ s ∈ Finset.univ.erase q, (if q = s then (1 : ℝ) else 0) *
          ∫ y, pairTerm q s (Real.sqrt (1 - t₀) • y + Real.sqrt t₀ • z)
            ∂(multivariateGaussian 0 1) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by simp [(Finset.ne_of_mem_erase hs).symm]
      dsimp only [pairTerm] at hsum0
      rw [hsum0, add_zero] at hst; simpa only [H_q, X0] using hst
    have h_stein2 :
        ∫ p, p.2 q * H_q q (X0 p) ∂P =
          Real.sqrt t₀ *
            ((∫ p, smoothBoxDeriv2 u ε (X0 p q) * cutoffErase1 u ε q (X0 p) ∂P) +
              ∑ s ∈ Finset.univ.erase q, R q s *
                ∫ z, pairTerm q s z ∂(multivariateGaussian 0 (interpCorrMatrix R t₀))) := by
      dsimp only [P] at h_g2_int ⊢
      rw [integral_prod (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          p.2 q * H_q q (X0 p)) (h2_int q)]
      have h_inner_eq : ∀ y : EuclideanSpace ℝ (Fin m),
          ∫ z, z q * H_q q (X0 (y, z)) ∂(multivariateGaussian 0 R) =
            Real.sqrt t₀ *
              ((∫ z, smoothBoxDeriv2 u ε (X0 (y, z) q) *
                  cutoffErase1 u ε q (X0 (y, z)) ∂(multivariateGaussian 0 R)) +
                ∑ s ∈ Finset.univ.erase q, R q s *
                  ∫ z, pairTerm q s (X0 (y, z)) ∂(multivariateGaussian 0 R)) := by
        intro y
        have hst := stein_cutoffTerm_scaled_multivariateGaussian hR hdiag hu hε q
          (Real.sqrt t₀) (Real.sqrt (1 - t₀) • y)
        have hcomm : ∀ z : EuclideanSpace ℝ (Fin m),
            Real.sqrt t₀ • z + Real.sqrt (1 - t₀) • y = X0 (y, z) :=
          fun z ↦ by dsimp only [X0]; abel
        simp_rw [hcomm] at hst; dsimp only [H_q, pairTerm]; exact hst
      simp_rw [h_inner_eq]; rw [integral_const_mul]; congr 1
      have h_unpair : ∀ s : Fin m,
          Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
            pairTerm q s (X0 p))
            ((multivariateGaussian 0 1).prod (multivariateGaussian 0 R)) :=
        fun s ↦ integrable_of_continuous_bound ((hpair_cont q s).comp hXt)
          fun p ↦ hpair_bdd q s _
      have hlaw_t := hasLaw_gaussianInterp hR.posSemidef ht₀.1.le ht₀.2.le
      rw [integral_add h_g2_int.integral_prod_left
        (integrable_finsetSum _ fun s _ ↦ ((h_unpair s).integral_prod_left).const_mul (R q s)),
        integral_prod (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          smoothBoxDeriv2 u ε (X0 p q) * cutoffErase1 u ε q (X0 p)) h_g2_int,
        integral_finsetSum _ fun s _ ↦ ((h_unpair s).integral_prod_left).const_mul (R q s)]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_const_mul,
        ← integral_prod (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          pairTerm q s (X0 p)) (h_unpair s),
        ← hlaw_t.map_eq,
        integral_map hlaw_t.aemeasurable (hpair_cont q s).aestronglyMeasurable]
    rw [h_stein1, h_stein2]
    have hs1_ne : Real.sqrt (1 - t₀) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht₀.2)).ne'
    have hs2_ne : Real.sqrt t₀ ≠ 0 := (Real.sqrt_pos.mpr ht₀.1).ne'
    field_simp [hs1_ne, hs2_ne]; ring
  dsimp only [H_q] at h_term_q
  rw [Finset.sum_congr rfl fun q _ ↦ h_term_q q, ← Finset.mul_sum]
  let Φ : Fin m → Fin m → ℝ := fun q s ↦
    R q s * ∫ z, pairTerm q s z ∂(multivariateGaussian 0 (interpCorrMatrix R t₀))
  have hΦ_symm : ∀ q s, Φ q s = Φ s q := fun q s ↦ by
    dsimp only [Φ, pairTerm]
    have hR_symm : R s q = R q s := by
      have h := hR.1.apply s q; simpa using h.symm
    have herase : ∀ z, cutoffErase2 u ε s q z = cutoffErase2 u ε q s z := fun z ↦ by
      rw [cutoffErase2_eq, cutoffErase2_eq]
      have hset : (Finset.univ.erase s).erase q = (Finset.univ.erase q).erase s := by
        ext i; simp [and_comm]
      rw [hset]
    simp_rw [herase]; rw [hR_symm]
    exact congrArg (R q s * ·) (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
  have h_split : ∀ q : Fin m,
      ∑ s ∈ Finset.univ.erase q, Φ q s =
        (∑ s ∈ Finset.Iio q, Φ q s) + ∑ s ∈ Finset.Ioi q, Φ q s := fun q ↦ by
    have hunion : Finset.Iio q ∪ Finset.Ioi q = Finset.univ.erase q := by
      ext s; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
        Finset.mem_univ, and_true]; exact ne_iff_lt_or_gt.symm
    rw [← hunion, Finset.sum_union (Finset.disjoint_left.mpr fun s hs1 hs2 ↦
      lt_asymm (Finset.mem_Iio.mp hs1) (Finset.mem_Ioi.mp hs2))]
  have h_swap : ∑ q : Fin m, ∑ s ∈ Finset.Iio q, Φ q s =
      ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, Φ q s := by
    simp_rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
        Finset.mem_Ioi, true_and] at hp ⊢; exact hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
        exact ⟨⟨p.2, p.1⟩, by simp [hp], rfl⟩)
      (fun p _ ↦ hΦ_symm p.1 p.2)
  have h_sum_eq : ∑ q : Fin m, ∑ s ∈ Finset.univ.erase q, Φ q s =
      2 * ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, Φ q s := by
    simp_rw [h_split, Finset.sum_add_distrib, h_swap]; ring
  dsimp only [Φ, pairTerm] at h_sum_eq
  rw [h_sum_eq]; ring

private lemma abs_integral_cutoffProd_sub_le {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1)
    {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    |(∫ z, cutoffProd u ε z ∂(multivariateGaussian 0 R)) -
        (∫ y, cutoffProd u ε y ∂(multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)))| ≤
      2 * ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, |R q s| *
        ((2 * π * Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
          (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|)))) := by
  obtain ⟨B₁, _, hB₁, _, hB₁_le, _⟩ := exists_smoothBoxDeriv_bounds (u := u) hε
  let E := EuclideanSpace ℝ (Fin m)
  let P := (multivariateGaussian (0 : E) 1).prod (multivariateGaussian (0 : E) R)
  let X : ℝ → E × E → E := fun t p ↦ Real.sqrt (1 - t) • p.1 + Real.sqrt t • p.2
  let ψ : ℝ → ℝ := fun t ↦ ∫ p, cutoffProd u ε (X t p) ∂P
  let pairTerm : Fin m → Fin m → E → ℝ := fun q s z ↦
    smoothBoxDeriv u ε (z q) * smoothBoxDeriv u ε (z s) * cutoffErase2 u ε q s z
  let ψ' : ℝ → ℝ := fun t ↦
    ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, R q s *
      ∫ z, pairTerm q s z ∂(multivariateGaussian 0 (interpCorrMatrix R t))
  have hg1 := continuous_smoothBoxDeriv u ε
  have hF_cont : Continuous (cutoffProd (m := m) u ε) := continuous_cutoffProd u ε
  have hF_bounds : ∀ z : E, 0 ≤ cutoffProd u ε z ∧ cutoffProd u ε z ≤ 1 :=
    fun z ↦ ⟨Finset.prod_nonneg fun i _ ↦ (smoothBox_bounds hu hε (z i)).1,
      finset_prod_le_one _ (fun i _ ↦ (smoothBox_bounds hu hε (z i)).1)
        (fun i _ ↦ (smoothBox_bounds hu hε (z i)).2)⟩
  have hψ0 :
      ψ 0 = ∫ y : EuclideanSpace ℝ (Fin m), cutoffProd u ε y ∂(multivariateGaussian 0 1) := by
    have hlaw := hasLaw_gaussianInterp hR.posSemidef (t := 0) le_rfl zero_le_one
    rw [show interpCorrMatrix R 0 = 1 by rw [interpCorrMatrix_eq]; simp] at hlaw
    dsimp only [ψ]
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hF_cont.aestronglyMeasurable]
  have hψ1 : ψ 1 = ∫ z, cutoffProd u ε z ∂(multivariateGaussian 0 R) := by
    have hlaw := hasLaw_gaussianInterp hR.posSemidef (t := 1) zero_le_one le_rfl
    rw [show interpCorrMatrix R 1 = R by rw [interpCorrMatrix_eq]; simp] at hlaw
    dsimp only [ψ]
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hF_cont.aestronglyMeasurable]
  have hψ_cont : Continuous ψ := by
    refine continuous_iff_seqContinuous.mpr fun seq t₀ hseq ↦ ?_
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hF_cont.comp (by unfold X; fun_prop)).aestronglyMeasurable) (integrable_const 1)
      (fun _ ↦ Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (hF_bounds _).1]; exact (hF_bounds _).2)
      (Eventually.of_forall fun p ↦ (hF_cont.continuousAt).tendsto.comp
        (((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).tendsto t₀ |>.comp
          hseq |>.smul_const p.1).add
          ((Real.continuous_sqrt.tendsto t₀ |>.comp hseq).smul_const p.2)))
  have hpair_cont : ∀ q s, Continuous (pairTerm q s) := fun q s ↦
    ((hg1.comp (EuclideanSpace.proj (𝕜 := ℝ) q).continuous).mul
      (hg1.comp (EuclideanSpace.proj (𝕜 := ℝ) s).continuous)).mul (continuous_cutoffErase2 u ε q s)
  have hpair_bdd : ∀ q s z, |pairTerm q s z| ≤ B₁ ^ 2 := fun q s z ↦ by
    dsimp only [pairTerm]; rw [abs_mul, abs_mul]
    have he2 := cutoffErase2_bounds hu hε q s z
    rw [abs_of_nonneg he2.1]
    have hp1 : |smoothBoxDeriv u ε (z q)| * |smoothBoxDeriv u ε (z s)| ≤ B₁ * B₁ :=
      mul_le_mul (hB₁_le _) (hB₁_le _) (abs_nonneg _) hB₁.le
    calc |smoothBoxDeriv u ε (z q)| * |smoothBoxDeriv u ε (z s)| * cutoffErase2 u ε q s z
        ≤ (B₁ * B₁) * 1 := mul_le_mul hp1 he2.2 he2.1 (by positivity)
      _ = B₁ ^ 2 := by ring
  have hψ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t₀ ht₀
    let δ : ℝ := min t₀ (1 - t₀) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; have : 0 < min t₀ (1 - t₀) := lt_min ht₀.1 (sub_pos.mpr ht₀.2); positivity
    have hball_sub : Metric.ball t₀ δ ⊆ Ioo (t₀ / 2) (1 - (1 - t₀) / 2) := by
      intro t ht; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have hδ1 : δ ≤ t₀ / 2 := by dsimp only [δ]; linarith [min_le_left t₀ (1 - t₀)]
      have hδ2 : δ ≤ (1 - t₀) / 2 := by dsimp only [δ]; linarith [min_le_right t₀ (1 - t₀)]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let dXdt : ℝ → E × E → ℝ := fun t p ↦
      ∑ q : Fin m,
        (-(1 / (2 * Real.sqrt (1 - t))) * p.1 q + (1 / (2 * Real.sqrt t)) * p.2 q) *
          (smoothBoxDeriv u ε (X t p q) * cutoffErase1 u ε q (X t p))
    let C_t₀ : ℝ :=
      ((1 / (2 * Real.sqrt (t₀ / 2))) + (1 / (2 * Real.sqrt ((1 - t₀) / 2)))) * B₁
    let bound_fn : E × E → ℝ := fun p ↦ C_t₀ * ∑ q : Fin m, (|p.1 q| + |p.2 q|)
    have h_bound_int : Integrable bound_fn P := by
      refine (integrable_finsetSum _ fun q _ ↦ ?_).const_mul C_t₀
      have h1' : Integrable (fun p : E × E ↦ |p.1 q|) P :=
        (((EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp'
          (IsGaussian.memLp_id _ 1 (by simp))).integrable le_rfl |>.norm).comp_fst
          (multivariateGaussian (0 : E) R)
      have h2' : Integrable (fun p : E × E ↦ |p.2 q|) P :=
        (((EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp'
          (IsGaussian.memLp_id _ 1 (by simp))).integrable le_rfl |>.norm).comp_snd
          (multivariateGaussian (0 : E) 1)
      exact h1'.add h2'
    have hX_cont : ∀ t : ℝ, Continuous (X t) := fun t ↦
      (continuous_fst.const_smul (Real.sqrt (1 - t))).add
        (continuous_snd.const_smul (Real.sqrt t))
    have hdXdt_cont : Continuous (dXdt t₀) := by
      have hterm : ∀ q : Fin m, Continuous (fun p : E × E ↦
          (-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 q + (1 / (2 * Real.sqrt t₀)) * p.2 q) *
            (smoothBoxDeriv u ε (X t₀ p q) * cutoffErase1 u ε q (X t₀ p))) := fun q ↦
        ((continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp continuous_fst)).add
          (continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp continuous_snd))).mul
          ((hg1.comp ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp (hX_cont t₀))).mul
            ((continuous_cutoffErase1 u ε q).comp (hX_cont t₀)))
      have hsum_cont : ∀ s : Finset (Fin m), Continuous (fun p : E × E ↦ ∑ q ∈ s,
          (-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 q + (1 / (2 * Real.sqrt t₀)) * p.2 q) *
            (smoothBoxDeriv u ε (X t₀ p q) * cutoffErase1 u ε q (X t₀ p))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s' ha ih =>
          have heq : (fun p : E × E ↦ ∑ q ∈ insert a s',
              (-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 q + (1 / (2 * Real.sqrt t₀)) * p.2 q) *
                (smoothBoxDeriv u ε (X t₀ p q) * cutoffErase1 u ε q (X t₀ p))) =
              fun p : E × E ↦
                ((-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 a + (1 / (2 * Real.sqrt t₀)) * p.2 a) *
                  (smoothBoxDeriv u ε (X t₀ p a) * cutoffErase1 u ε a (X t₀ p))) +
                ∑ q ∈ s',
                  (-(1 / (2 * Real.sqrt (1 - t₀))) * p.1 q + (1 / (2 * Real.sqrt t₀)) * p.2 q) *
                    (smoothBoxDeriv u ε (X t₀ p q) * cutoffErase1 u ε q (X t₀ p)) := by
            ext p; exact Finset.sum_insert ha
          rw [heq]; exact (hterm a).add ih
      exact hsum_cont Finset.univ
    have h_bound_loc : ∀ᵐ p ∂P, ∀ t ∈ Metric.ball t₀ δ, ‖dXdt t p‖ ≤ bound_fn p := by
      refine Eventually.of_forall fun p t ht ↦ ?_
      obtain ⟨ht_lo, ht_hi⟩ := hball_sub ht
      have ht_pos : 0 < t := by linarith [ht₀.1]
      have h1t_pos : 0 < 1 - t := by linarith [ht₀.2]
      rw [Real.norm_eq_abs]; dsimp only [dXdt, bound_fn]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [abs_mul, abs_mul]
      have h_coeff : |-(1 / (2 * Real.sqrt (1 - t))) * p.1 q + (1 / (2 * Real.sqrt t)) * p.2 q| ≤
          ((1 / (2 * Real.sqrt (t₀ / 2))) + (1 / (2 * Real.sqrt ((1 - t₀) / 2)))) *
            (|p.1 q| + |p.2 q|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg,
          abs_of_pos (one_div_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr h1t_pos))),
          abs_of_pos (one_div_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr ht_pos)))]
        have h_s1 : 1 / (2 * Real.sqrt (1 - t)) ≤ 1 / (2 * Real.sqrt ((1 - t₀) / 2)) :=
          one_div_le_one_div_of_le
            (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith [ht₀.2])))
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two)
        have h_s2 : 1 / (2 * Real.sqrt t) ≤ 1 / (2 * Real.sqrt (t₀ / 2)) :=
          one_div_le_one_div_of_le
            (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith [ht₀.1])))
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two)
        have h_nn1 : 0 ≤ 1 / (2 * Real.sqrt ((1 - t₀) / 2)) :=
          le_of_lt (one_div_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith [ht₀.2]))))
        have h_nn2 : 0 ≤ 1 / (2 * Real.sqrt (t₀ / 2)) :=
          le_of_lt (one_div_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith [ht₀.1]))))
        calc 1 / (2 * Real.sqrt (1 - t)) * |p.1 q| + 1 / (2 * Real.sqrt t) * |p.2 q|
            ≤ 1 / (2 * Real.sqrt ((1 - t₀) / 2)) * |p.1 q| +
                1 / (2 * Real.sqrt (t₀ / 2)) * |p.2 q| :=
              add_le_add (mul_le_mul_of_nonneg_right h_s1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right h_s2 (abs_nonneg _))
          _ ≤ ((1 / (2 * Real.sqrt (t₀ / 2))) + (1 / (2 * Real.sqrt ((1 - t₀) / 2)))) *
                (|p.1 q| + |p.2 q|) := by
              nlinarith [abs_nonneg (p.1 q), abs_nonneg (p.2 q)]
      have h_cut : |smoothBoxDeriv u ε (X t p q)| * |cutoffErase1 u ε q (X t p)| ≤ B₁ := by
        calc |smoothBoxDeriv u ε (X t p q)| * |cutoffErase1 u ε q (X t p)|
            ≤ B₁ * 1 := mul_le_mul (hB₁_le _) (cutoffErase1_abs_le_one hu hε q _)
              (abs_nonneg _) hB₁.le
          _ = B₁ := mul_one _
      calc |-(1 / (2 * Real.sqrt (1 - t))) * p.1 q + (1 / (2 * Real.sqrt t)) * p.2 q| *
            (|smoothBoxDeriv u ε (X t p q)| * |cutoffErase1 u ε q (X t p)|)
          ≤ (((1 / (2 * Real.sqrt (t₀ / 2))) + (1 / (2 * Real.sqrt ((1 - t₀) / 2)))) *
              (|p.1 q| + |p.2 q|)) * B₁ :=
            mul_le_mul h_coeff h_cut (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (by positivity)
        _ = C_t₀ * (|p.1 q| + |p.2 q|) := by dsimp only [C_t₀]; ring
    have h_diff_loc : ∀ᵐ p ∂P, ∀ t ∈ Metric.ball t₀ δ,
        HasDerivAt (fun x ↦ cutoffProd u ε (X x p)) (dXdt t p) t := by
      refine Eventually.of_forall fun p t ht ↦ ?_
      obtain ⟨ht_lo, ht_hi⟩ := hball_sub ht
      have ht_pos : 0 < t := by linarith [ht₀.1]
      have h1t_pos : 0 < 1 - t := by linarith [ht₀.2]
      have hd_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          HasDerivAt (fun r : ℝ ↦ smoothBox u ε (X r p i))
            (smoothBoxDeriv u ε (X t p i) *
              (-(1 / (2 * Real.sqrt (1 - t))) * p.1 i + (1 / (2 * Real.sqrt t)) * p.2 i)) t := by
        intro i _
        have h_sq1 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 - r))
            (-(1 / (2 * Real.sqrt (1 - t)))) t :=
          (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).sqrt h1t_pos.ne').congr_deriv
            (by simp only [id_eq]; ring)
        have h_sq2 : HasDerivAt (fun r : ℝ ↦ Real.sqrt r) (1 / (2 * Real.sqrt t)) t :=
          (hasDerivAt_id t).sqrt ht_pos.ne'
        have h_xi : HasDerivAt (fun r : ℝ ↦ X r p i)
            (-(1 / (2 * Real.sqrt (1 - t))) * p.1 i + (1 / (2 * Real.sqrt t)) * p.2 i) t := by
          have h_eq : (fun r : ℝ ↦ X r p i) =
              fun r ↦ Real.sqrt (1 - r) * p.1 i + Real.sqrt r * p.2 i := by
            ext r; dsimp only [X]; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
              smul_eq_mul, smul_eq_mul]
          rw [h_eq]; exact (h_sq1.mul_const (p.1 i)).add (h_sq2.mul_const (p.2 i))
        exact (hasDerivAt_smoothBox u ε (X t p i)).comp t h_xi
      have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun i (r : ℝ) ↦ smoothBox u ε (X r p i)) hd_i
      have hprod' : HasDerivAt (fun x : ℝ ↦ cutoffProd u ε (X x p))
          (∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, smoothBox u ε (X t p j)) •
            (smoothBoxDeriv u ε (X t p i) *
              (-(1 / (2 * Real.sqrt (1 - t))) * p.1 i + (1 / (2 * Real.sqrt t)) * p.2 i))) t :=
        hprod
      refine hprod'.congr_deriv ?_
      dsimp only [dXdt]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [cutoffErase1_eq, smul_eq_mul]; ring
    have h_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t p ↦ cutoffProd u ε (X t p)) (F' := dXdt)
      (Metric.ball_mem_nhds t₀ hδ_pos)
      (Eventually.of_forall fun t ↦ (hF_cont.comp (hX_cont t)).aestronglyMeasurable)
      (integrable_of_continuous_bound (hF_cont.comp (hX_cont t₀)) fun p ↦ by
        rw [abs_of_nonneg (hF_bounds _).1]; exact (hF_bounds _).2)
      hdXdt_cont.aestronglyMeasurable
      h_bound_loc h_bound_int h_diff_loc
    have h_stein_eval : ∫ p, dXdt t₀ p ∂P = ψ' t₀ :=
      integral_dXdt_eq hR hdiag hu hε ht₀
    rw [← h_stein_eval]; dsimp only [ψ]; exact h_dom.2
  have h_deriv_bound : ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψ' t‖ ≤
      2 * ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, |R q s| *
        ((2 * π * Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
          (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|)))) := by
    intro t ht; rw [Real.norm_eq_abs]; dsimp only [ψ']
    calc |∑ q : Fin m, ∑ s ∈ Finset.Ioi q, R q s *
            ∫ z, pairTerm q s z ∂(multivariateGaussian 0 (interpCorrMatrix R t))|
        ≤ ∑ q : Fin m, |∑ s ∈ Finset.Ioi q, R q s *
            ∫ z, pairTerm q s z ∂(multivariateGaussian 0 (interpCorrMatrix R t))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, |R q s *
            ∫ z, pairTerm q s z ∂(multivariateGaussian 0 (interpCorrMatrix R t))| :=
          Finset.sum_le_sum fun q _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, |R q s| *
            (2 * ((2 * π * Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
              (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|))))) := by
          refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
          have hqs : q ≠ s := (Finset.mem_Ioi.mp hs).ne
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |∫ z, pairTerm q s z ∂(multivariateGaussian 0 (interpCorrMatrix R t))|
              ≤ ∫ z, |pairTerm q s z| ∂(multivariateGaussian 0 (interpCorrMatrix R t)) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ z, |smoothBoxDeriv u ε (z q)| * |smoothBoxDeriv u ε (z s)|
                  ∂(multivariateGaussian 0 (interpCorrMatrix R t)) := by
                have h_int_pair : Integrable (fun z ↦
                    |smoothBoxDeriv u ε (z q)| * |smoothBoxDeriv u ε (z s)|)
                    (multivariateGaussian 0 (interpCorrMatrix R t)) :=
                  integrable_of_continuous_bound
                    ((hg1.abs.comp (EuclideanSpace.proj (𝕜 := ℝ) q).continuous).mul
                      (hg1.abs.comp (EuclideanSpace.proj (𝕜 := ℝ) s).continuous))
                    fun z ↦ by
                      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
                      exact mul_le_mul (hB₁_le _) (hB₁_le _) (abs_nonneg _) hB₁.le
                refine integral_mono
                  (integrable_of_continuous_bound (hpair_cont q s).abs fun z ↦ by
                    rw [abs_abs]; exact hpair_bdd q s z)
                  h_int_pair fun z ↦ ?_
                dsimp only [pairTerm]; rw [abs_mul, abs_mul]
                have he2 := cutoffErase2_bounds hu hε q s z
                rw [abs_of_nonneg he2.1]
                simpa only [mul_one] using
                  mul_le_mul_of_nonneg_left he2.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ ≤ 2 * ((2 * π * Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
                  (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|)))) :=
                integral_abs_deriv_pair_le hR hdiag hu hε ht.1.le ht.2.le hqs
      _ = 2 * ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, |R q s| *
            ((2 * π * Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
              (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|)))) := by
          simp_rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hψ_cont.continuousOn
    (fun t ht ↦ hψ_deriv t ht)
  rw [sub_zero, div_one] at hslope
  rw [← hψ1, ← hψ0, ← hslope]
  exact h_deriv_bound c hc

/-- **Berman's Normal Comparison Inequality** (Berman 1971, Eq. 4.5, `ArkivCCT.tex:725–731`):
for a centered Gaussian vector `Z ~ N_m(0, R)` with positive definite correlation matrix `R`
(`R i i = 1`) and an independent standard Gaussian vector `Y ~ N_m(0, I_m)`, the orthant box
probabilities satisfy
$$|P(\max_{1 \le s \le m} |Z_s| < u) - P(\max_{1 \le s \le m} |Y_s| < u)|
  \le 2 \sum_{1 \le q < s \le m} |R_{qs}| \, (2\pi \sqrt{1 - R_{qs}^2})^{-1}
    \bigl(e^{-u^2 / (1 + |R_{qs}|)} + e^{-u^2 / (1 - |R_{qs}|)}\bigr).$$ -/
theorem berman_normal_comparison_inequality {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (hdiag : ∀ i, R i i = 1) (u : ℝ) :
    |(multivariateGaussian 0 R).real {z : EuclideanSpace ℝ (Fin m) | ∀ s : Fin m, |z s| < u} -
        (multivariateGaussian 0 1).real {y : EuclideanSpace ℝ (Fin m) | ∀ s : Fin m, |y s| < u}| ≤
      2 * ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, |R q s| *
        ((2 * π * Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
          (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|)))) := by
  have hB_nonneg : 0 ≤ 2 * ∑ q : Fin m, ∑ s ∈ Finset.Ioi q, |R q s| *
      ((2 * π * Real.sqrt (1 - (R q s) ^ 2))⁻¹ *
        (Real.exp (-u ^ 2 / (1 + |R q s|)) + Real.exp (-u ^ 2 / (1 - |R q s|)))) := by
    refine mul_nonneg zero_le_two (Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun s hs ↦ ?_)
    have hqs : q ≠ s := (Finset.mem_Ioi.mp hs).ne
    have hρ1 : |R q s| < 1 := abs_offDiag_lt_one_of_posDef hR hdiag hqs
    have h1ρ : 0 ≤ 1 - (R q s) ^ 2 := by rw [← sq_abs (R q s)]; nlinarith [abs_nonneg (R q s)]
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have huniv : {z : EuclideanSpace ℝ (Fin 0) | ∀ s : Fin 0, |z s| < u} = Set.univ := by
      ext z; simp
    simp only [huniv, probReal_univ, sub_self, abs_zero]
    exact hB_nonneg
  · rcases le_or_gt u 0 with hu0 | hu_pos
    · have i₀ : Fin m := ⟨0, hm⟩
      have hemp : {z : EuclideanSpace ℝ (Fin m) | ∀ s : Fin m, |z s| < u} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, not_lt.mpr (hu0.trans (abs_nonneg _))⟩
      simp only [hemp, measureReal_empty, sub_self, abs_zero]
      exact hB_nonneg
    · let box : Set (EuclideanSpace ℝ (Fin m)) := {z | ∀ s : Fin m, |z s| < u}
      have hbox_meas : MeasurableSet box := by
        have hbox_eq : box = ⋂ s : Fin m, {z : EuclideanSpace ℝ (Fin m) | |z s| < u} := by
          ext z; simp [box]
        rw [hbox_eq]
        exact MeasurableSet.iInter fun s ↦
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) s).continuous)
            continuous_const).measurableSet
      have h_ind_eq : ∀ z : EuclideanSpace ℝ (Fin m),
          box.indicator (fun _ ↦ (1 : ℝ)) z =
            ∏ i : Fin m, (Ioo (-u) u).indicator (fun _ ↦ (1 : ℝ)) (z i) := by
        intro z
        by_cases hz : z ∈ box
        · rw [Set.indicator_of_mem hz]; symm
          exact Finset.prod_eq_one fun i _ ↦
            Set.indicator_of_mem (s := Ioo (-u) u) (abs_lt.mp (hz i)) (fun _ ↦ (1 : ℝ))
        · rw [Set.indicator_of_notMem hz]
          simp only [box, mem_ofPred_eq, not_forall] at hz
          obtain ⟨i₀, hi₀⟩ := hz; symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀)
            (Set.indicator_of_notMem (s := Ioo (-u) u)
              (fun hm_i ↦ hi₀ (abs_lt.mpr hm_i)) (fun _ ↦ (1 : ℝ)))
      have h_null_boundary : ∀ (S : Matrix (Fin m) (Fin m) ℝ) (_ : S.PosDef)
          (_ : ∀ i, S i i = 1),
          ∀ᵐ z ∂(multivariateGaussian 0 S), ∀ i : Fin m, |z i| ≠ u := by
        intro S hS hS_diag; rw [ae_all_iff]; intro i
        have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS.posSemidef (i := i)
        simp only [PiLp.zero_apply, hS_diag i, Real.toNNReal_one] at hmp
        have h_set : {z : EuclideanSpace ℝ (Fin m) | |z i| = u} =
            (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) ⁻¹' {u, -u} := by
          ext z; simp only [mem_ofPred_eq, mem_preimage, mem_insert_iff, mem_singleton_iff]
          constructor
          · intro h
            rcases le_or_gt 0 (z i) with h0 | h0
            · left; rwa [abs_of_nonneg h0] at h
            · right; have := abs_of_neg h0; linarith
          · rintro (h | h) <;> simp [h, abs_of_pos hu_pos]
        have : NullSingletonClass (gaussianReal 0 1) :=
          ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
        simp only [ae_iff, Classical.not_not]
        rw [h_set,
          hmp.measure_preimage (by simp : MeasurableSet ({u, -u} : Set ℝ)).nullMeasurableSet,
          Set.insert_eq]
        exact measure_union_null (measure_singleton u) (measure_singleton (-u))
      have h_tendsto_gauss : ∀ (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
          (hS_diag : ∀ i, S i i = 1),
          Tendsto (fun k : ℕ ↦
              ∫ z, cutoffProd u (1 / ((k : ℝ) + 1)) z ∂(multivariateGaussian 0 S))
            atTop (𝓝 ((multivariateGaussian 0 S).real box)) := by
        intro S hS hS_diag
        have h_lim_eq : (multivariateGaussian 0 S).real box =
            ∫ z, box.indicator (fun _ ↦ (1 : ℝ)) z ∂(multivariateGaussian 0 S) := by
          rw [integral_indicator hbox_meas, setIntegral_const, smul_eq_mul, mul_one]
        rw [h_lim_eq]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ (continuous_cutoffProd u (1 / ((k : ℝ) + 1))).aestronglyMeasurable)
          (integrable_const 1)
          (fun k ↦ Eventually.of_forall fun z ↦ ?_) ?_
        · have hb : 0 ≤ cutoffProd u (1 / ((k : ℝ) + 1)) z ∧
              cutoffProd u (1 / ((k : ℝ) + 1)) z ≤ 1 :=
            ⟨Finset.prod_nonneg fun i _ ↦ (smoothBox_bounds hu_pos (by positivity) (z i)).1,
              finset_prod_le_one _ (fun i _ ↦ (smoothBox_bounds hu_pos (by positivity) (z i)).1)
                (fun i _ ↦ (smoothBox_bounds hu_pos (by positivity) (z i)).2)⟩
          rw [Real.norm_of_nonneg hb.1]; exact hb.2
        · filter_upwards [h_null_boundary S hS hS_diag] with z hz
          rw [h_ind_eq z]
          exact tendsto_finsetProd _ fun i _ ↦ smoothBox_tendsto_indicator hu_pos (hz i)
      have h_lim1 := h_tendsto_gauss R hR hdiag
      have h_lim2 := h_tendsto_gauss 1 (Matrix.PosDef.one (R := ℝ)) (fun _ ↦ by simp)
      have h_lim_diff :
          Tendsto (fun k : ℕ ↦
              |(∫ z, cutoffProd u (1 / ((k : ℝ) + 1)) z ∂(multivariateGaussian 0 R)) -
                (∫ y, cutoffProd u (1 / ((k : ℝ) + 1)) y ∂(multivariateGaussian 0 1))|)
            atTop
            (𝓝 |(multivariateGaussian 0 R).real box - (multivariateGaussian 0 1).real box|) :=
        (h_lim1.sub h_lim2).norm
      exact le_of_tendsto h_lim_diff (Eventually.of_forall fun k ↦
        abs_integral_cutoffProd_sub_le hR hdiag hu_pos (by positivity))

end Papers.arxiv_2107_06040
