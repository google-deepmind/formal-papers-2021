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

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Probability.Distributions.GaussianResolvent

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Smooth Cutoff and Gaussian Interpolation Helpers for Berman Comparison

Auxiliary smooth indicator approximations, Gaussian interpolation laws, and Stein integration
by parts identities used in `Papers/arxiv-2107.06040/BermanComparison.lean` to prove Berman's
normal comparison inequality (`ArkivCCT.tex:725–731`), proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix ContDiff


/-- A finite product of factors in `[0, 1]` is at most `1`. -/
lemma finset_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_of_le_one_left
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (h1 a (Finset.mem_insert_self a s))).trans
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))

/-- Smooth `C^∞` box cutoff approximating the indicator `1_{|x| ≤ u}` with transition width `ε`. -/
@[expose] def smoothBox (u ε x : ℝ) : ℝ :=
  smoothTransition ((x + u + ε) / ε) - smoothTransition ((x - u) / ε)

/-- First derivative of `smoothBox u ε` with respect to `x`. -/
@[expose] def smoothBoxDeriv (u ε x : ℝ) : ℝ :=
  ε⁻¹ * deriv smoothTransition ((x + u + ε) / ε) -
    ε⁻¹ * deriv smoothTransition ((x - u) / ε)

/-- Second derivative of `smoothBox u ε` with respect to `x`. -/
@[expose] def smoothBoxDeriv2 (u ε x : ℝ) : ℝ :=
  ε⁻¹ ^ 2 * deriv (deriv smoothTransition) ((x + u + ε) / ε) -
    ε⁻¹ ^ 2 * deriv (deriv smoothTransition) ((x - u) / ε)

/-- `smoothBox u ε x = 1` whenever `|x| ≤ u`. -/
lemma smoothBox_eq_one_of_abs_le {u ε x : ℝ} (hε : 0 < ε) (hx : |x| ≤ u) :
    smoothBox u ε x = 1 := by
  rw [abs_le] at hx
  have h1 : 1 ≤ (x + u + ε) / ε := (one_le_div hε).mpr (by linarith)
  have h2 : (x - u) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  rw [smoothBox, smoothTransition.one_of_one_le h1, smoothTransition.zero_of_nonpos h2, sub_zero]

/-- `smoothBox u ε x = 0` whenever `u + ε ≤ |x|`. -/
lemma smoothBox_eq_zero_of_le_abs {u ε x : ℝ} (_hu : 0 < u) (hε : 0 < ε)
    (hx : u + ε ≤ |x|) :
    smoothBox u ε x = 0 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    have h1 : 1 ≤ (x + u + ε) / ε := (one_le_div hε).mpr (by linarith)
    have h2 : 1 ≤ (x - u) / ε := (one_le_div hε).mpr (by linarith)
    rw [smoothBox, smoothTransition.one_of_one_le h1, smoothTransition.one_of_one_le h2, sub_self]
  · rw [abs_of_neg hx0] at hx
    have h1 : (x + u + ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    have h2 : (x - u) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    rw [smoothBox, smoothTransition.zero_of_nonpos h1, smoothTransition.zero_of_nonpos h2, sub_self]

/-- Pointwise bounds `0 ≤ smoothBox u ε x ≤ 1`. -/
lemma smoothBox_bounds {u ε : ℝ} (_hu : 0 < u) (hε : 0 < ε) (x : ℝ) :
    0 ≤ smoothBox u ε x ∧ smoothBox u ε x ≤ 1 := by
  refine ⟨sub_nonneg.mpr (smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hε.le)), ?_⟩
  rcases le_or_gt x (-u) with hx | hx
  · have h2 : (x - u) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    rw [smoothBox, smoothTransition.zero_of_nonpos h2, sub_zero]
    exact smoothTransition.le_one _
  · have h1 : 1 ≤ (x + u + ε) / ε := (one_le_div hε).mpr (by linarith)
    rw [smoothBox, smoothTransition.one_of_one_le h1]
    linarith [smoothTransition.nonneg ((x - u) / ε)]

/-- Pointwise convergence of `smoothBox u (1 / (k + 1)) x` to the open-interval indicator
`1_{(-u, u)}(x)` away from `|x| = u`. -/
lemma smoothBox_tendsto_indicator {u x : ℝ} (hu : 0 < u) (hx : |x| ≠ u) :
    Tendsto (fun k : ℕ ↦ smoothBox u (1 / ((k : ℝ) + 1)) x) atTop
      (𝓝 ((Ioo (-u) u).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Set.indicator_of_mem (s := Ioo (-u) u) (abs_lt.mp hlt)]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
      (smoothBox_eq_one_of_abs_le (by positivity) hlt.le).symm)
  · rw [Set.indicator_of_notMem (s := Ioo (-u) u) fun hm ↦ not_lt.mpr hgt.le (abs_lt.mpr hm)]
    have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) ≤ |x| - u := by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (Iic_mem_nhds (sub_pos.mpr hgt))] with k hk
      simpa using hk
    exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦
      (smoothBox_eq_zero_of_le_abs hu (by positivity) (by linarith)).symm)

/-- Differentiability of `smoothBox u ε` with derivative `smoothBoxDeriv u ε`. -/
lemma hasDerivAt_smoothBox (u ε x : ℝ) :
    HasDerivAt (smoothBox u ε) (smoothBoxDeriv u ε x) x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ smoothTransition ((y + u + ε) / ε))
      (ε⁻¹ * deriv smoothTransition ((x + u + ε) / ε)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y + u + ε) / ε) ε⁻¹ x := by
      simpa [div_eq_mul_inv] using (((hasDerivAt_id x).add_const u).add_const ε).div_const ε
    convert hlin.smoothTransition using 1
    ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ smoothTransition ((y - u) / ε))
      (ε⁻¹ * deriv smoothTransition ((x - u) / ε)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y - u) / ε) ε⁻¹ x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const u).div_const ε
    convert hlin.smoothTransition using 1
    ring
  exact hd1.fun_sub hd2

/-- Differentiability of `smoothBoxDeriv u ε` with derivative `smoothBoxDeriv2 u ε`. -/
lemma hasDerivAt_smoothBoxDeriv (u ε x : ℝ) :
    HasDerivAt (smoothBoxDeriv u ε) (smoothBoxDeriv2 u ε x) x := by
  have hdd : Differentiable ℝ (deriv smoothTransition) :=
    (smoothTransition.contDiff.iterate_deriv 1).differentiable (by simp)
  have hd1 : HasDerivAt (fun y : ℝ ↦ ε⁻¹ * deriv smoothTransition ((y + u + ε) / ε))
      (ε⁻¹ ^ 2 * deriv (deriv smoothTransition) ((x + u + ε) / ε)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y + u + ε) / ε) ε⁻¹ x := by
      simpa [div_eq_mul_inv] using (((hasDerivAt_id x).add_const u).add_const ε).div_const ε
    refine (((hdd _).hasDerivAt.comp x hlin).const_mul ε⁻¹).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ ε⁻¹ * deriv smoothTransition ((y - u) / ε))
      (ε⁻¹ ^ 2 * deriv (deriv smoothTransition) ((x - u) / ε)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y - u) / ε) ε⁻¹ x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const u).div_const ε
    refine (((hdd _).hasDerivAt.comp x hlin).const_mul ε⁻¹).congr_deriv ?_
    ring
  exact hd1.fun_sub hd2

/-- Continuity of `smoothBox u ε`. -/
lemma continuous_smoothBox (u ε : ℝ) : Continuous (smoothBox u ε) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_smoothBox u ε x).continuousAt

/-- Continuity of `smoothBoxDeriv u ε`. -/
lemma continuous_smoothBoxDeriv (u ε : ℝ) : Continuous (smoothBoxDeriv u ε) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_smoothBoxDeriv u ε x).continuousAt

/-- Continuity of `smoothBoxDeriv2 u ε`. -/
lemma continuous_smoothBoxDeriv2 (u ε : ℝ) : Continuous (smoothBoxDeriv2 u ε) := by
  have hc2 : Continuous (deriv (deriv smoothTransition)) :=
    (smoothTransition.contDiff.iterate_deriv 2).continuous
  exact (continuous_const.mul (hc2.comp (by fun_prop))).sub
    (continuous_const.mul (hc2.comp (by fun_prop)))

/-- Support localization: `smoothBoxDeriv u ε x = 0` outside `(-u - ε, -u) ∪ (u, u + ε)`. -/
lemma smoothBoxDeriv_eq_zero_of_not_mem {u ε x : ℝ} (_hu : 0 < u) (hε : 0 < ε)
    (hx : x ∉ Ioo (-u - ε) (-u) ∪ Ioo u (u + ε)) :
    smoothBoxDeriv u ε x = 0 := by
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hx
  have h1 : deriv smoothTransition ((x + u + ε) / ε) = 0 := by
    rcases hx.1 with hle | hge
    · rcases hle.eq_or_lt with h_eq | hlt
      · have hmin : IsLocalMin smoothTransition 0 :=
          Eventually.of_forall fun y ↦ by simpa using smoothTransition.nonneg y
        have h0 : (x + u + ε) / ε = 0 := by rw [h_eq]; ring
        rw [h0]; exact hmin.deriv_eq_zero
      · exact smoothTransition.deriv_of_neg (div_neg_of_neg_of_pos (by linarith) hε)
    · rcases hge.eq_or_lt with h_eq | hgt
      · have hmax : IsLocalMax smoothTransition 1 :=
          Eventually.of_forall fun y ↦ by simpa using smoothTransition.le_one y
        have h1 : (x + u + ε) / ε = 1 := by rw [← h_eq]; field_simp [hε.ne']; ring
        rw [h1]; exact hmax.deriv_eq_zero
      · exact smoothTransition.deriv_of_one_lt ((one_lt_div hε).mpr (by linarith))
  have h2 : deriv smoothTransition ((x - u) / ε) = 0 := by
    rcases hx.2 with hle | hge
    · rcases hle.eq_or_lt with h_eq | hlt
      · have hmin : IsLocalMin smoothTransition 0 :=
          Eventually.of_forall fun y ↦ by simpa using smoothTransition.nonneg y
        have h0 : (x - u) / ε = 0 := by rw [h_eq]; ring
        rw [h0]; exact hmin.deriv_eq_zero
      · exact smoothTransition.deriv_of_neg (div_neg_of_neg_of_pos (by linarith) hε)
    · rcases hge.eq_or_lt with h_eq | hgt
      · have hmax : IsLocalMax smoothTransition 1 :=
          Eventually.of_forall fun y ↦ by simpa using smoothTransition.le_one y
        have h1 : (x - u) / ε = 1 := by rw [← h_eq, add_sub_cancel_left]; exact div_self hε.ne'
        rw [h1]; exact hmax.deriv_eq_zero
      · exact smoothTransition.deriv_of_one_lt ((one_lt_div hε).mpr (by linarith))
  rw [smoothBoxDeriv, h1, h2]; ring

/-- Uniform upper bounds on `|smoothBoxDeriv u ε x|` and `|smoothBoxDeriv2 u ε x|`. -/
lemma exists_smoothBoxDeriv_bounds {u ε : ℝ} (hε : 0 < ε) :
    ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ 0 < B₂ ∧
      (∀ x, |smoothBoxDeriv u ε x| ≤ B₁) ∧ (∀ x, |smoothBoxDeriv2 u ε x| ≤ B₂) := by
  obtain ⟨L₁, hL₁⟩ := smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨L₂, hL₂⟩ := smoothTransition.exists_forall_norm_deriv_deriv_le
  have hL₁_nn : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  have hL₂_nn : 0 ≤ L₂ := (norm_nonneg _).trans (hL₂ 0)
  refine ⟨2 * ε⁻¹ * L₁ + 1, 2 * ε⁻¹ ^ 2 * L₂ + 1, by positivity, by positivity,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [smoothBoxDeriv]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    have ha := hL₁ ((x + u + ε) / ε)
    have hb := hL₁ ((x - u) / ε)
    rw [Real.norm_eq_abs] at ha hb
    nlinarith [inv_pos.mpr hε]
  · dsimp only [smoothBoxDeriv2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.mpr hε))]
    have ha := hL₂ ((x + u + ε) / ε)
    have hb := hL₂ ((x - u) / ε)
    rw [Real.norm_eq_abs] at ha hb
    nlinarith [sq_pos_of_pos (inv_pos.mpr hε)]

/-- Total variation `∫ |smoothBoxDeriv u ε x| dx = 1` on each transition interval. -/
lemma integral_abs_smoothBoxDeriv_side {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    (∫ x in (-u - ε)..(-u), |smoothBoxDeriv u ε x|) = 1 ∧
      (∫ x in u..(u + ε), |smoothBoxDeriv u ε x|) = 1 := by
  have hd_nn : ∀ t, 0 ≤ deriv smoothTransition t :=
    fun _ ↦ smoothTransition.monotone.deriv_nonneg
  refine ⟨?_, ?_⟩
  · have hae : EqOn (fun x ↦ |smoothBoxDeriv u ε x|) (smoothBoxDeriv u ε)
        (Ioc (-u - ε) (-u)) := fun x hx ↦ by
      have h2 : deriv smoothTransition ((x - u) / ε) = 0 :=
        smoothTransition.deriv_of_neg (div_neg_of_neg_of_pos (by linarith [hx.2]) hε)
      have hnonneg : 0 ≤ smoothBoxDeriv u ε x := by
        rw [smoothBoxDeriv, h2, mul_zero, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr hε.le) (hd_nn _)
      exact abs_of_nonneg hnonneg
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_congr_fun measurableSet_Ioc hae,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_smoothBox u ε x)
        ((continuous_smoothBoxDeriv u ε).intervalIntegrable _ _),
      smoothBox_eq_one_of_abs_le hε (by rw [abs_neg, abs_of_pos hu]),
      smoothBox_eq_zero_of_le_abs hu hε (by rw [abs_of_neg (by linarith)]; linarith),
      sub_zero]
  · have hae : EqOn (fun x ↦ |smoothBoxDeriv u ε x|) (fun x ↦ -smoothBoxDeriv u ε x)
        (Ioc u (u + ε)) := fun x hx ↦ by
      have h1 : deriv smoothTransition ((x + u + ε) / ε) = 0 :=
        smoothTransition.deriv_of_one_lt ((one_lt_div hε).mpr (by linarith [hx.1]))
      have hnonpos : smoothBoxDeriv u ε x ≤ 0 := by
        rw [smoothBoxDeriv, h1, mul_zero, zero_sub, neg_nonpos]
        exact mul_nonneg (inv_nonneg.mpr hε.le) (hd_nn _)
      exact abs_of_nonpos hnonpos
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_congr_fun measurableSet_Ioc hae,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hasDerivAt_smoothBox u ε x).neg)
        ((continuous_smoothBoxDeriv u ε).neg.intervalIntegrable _ _)]
    simp only [Pi.neg_apply,
      smoothBox_eq_zero_of_le_abs hu hε (le_of_eq (abs_of_pos (by linarith)).symm),
      smoothBox_eq_one_of_abs_le hε (by rw [abs_of_pos hu])]
    ring

/-- Splitting an integral weighted by `|smoothBoxDeriv u ε x|` onto its two transition intervals. -/
lemma integral_mul_abs_smoothBoxDeriv_eq {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x : ℝ, |smoothBoxDeriv u ε x| * f x =
      (∫ x in (-u - ε)..(-u), |smoothBoxDeriv u ε x| * f x) +
        ∫ x in u..(u + ε), |smoothBoxDeriv u ε x| * f x := by
  let g : ℝ → ℝ := fun x ↦ |smoothBoxDeriv u ε x| * f x
  have hg_cont : Continuous g := (continuous_smoothBoxDeriv u ε).abs.mul hf
  have hsupp : Function.support g ⊆ Icc (-u - ε) (u + ε) := by
    intro x hx
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, abs_eq_zero, g] at hx
    have hmem : x ∈ Ioo (-u - ε) (-u) ∪ Ioo u (u + ε) := by
      by_contra hnot
      exact hx.1 (smoothBoxDeriv_eq_zero_of_not_mem hu hε hnot)
    rcases hmem with h1 | h2
    · exact ⟨h1.1.le, by linarith [h1.2]⟩
    · exact ⟨by linarith [h2.1], h2.2.le⟩
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := -u - ε) (b := -u) (c := u + ε)
    (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := -u) (b := u) (c := u + ε)
    (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hmid : ∫ x in (-u)..u, g x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by linarith)] at hx
    have hnot : x ∉ Ioo (-u - ε) (-u) ∪ Ioo u (u + ε) := by
      simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt]
      exact ⟨Or.inr hx.1, Or.inl hx.2⟩
    simp [g, smoothBoxDeriv_eq_zero_of_not_mem hu hε hnot]
  have hall : ∫ x : ℝ, g x = ∫ x in (-u - ε)..(u + ε), g x := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← setIntegral_univ]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
      fun x hx ↦ by
        by_contra hne
        exact hx.2 (hsupp (by simpa using hne))
  linarith

/-- Linear correlation-matrix interpolation `(1 - t) I + t R` for `t ∈ [0, 1]`. -/
@[expose] def interpCorrMatrix {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 - t) • (1 : Matrix (Fin m) (Fin m) ℝ) + t • R

/-- Positive definiteness of `interpCorrMatrix R t` for `t ∈ [0, 1]` when `R.PosDef`. -/
lemma interpCorrMatrix_posDef {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (interpCorrMatrix R t).PosDef := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · have hmat0 : interpCorrMatrix R 0 = 1 := by ext i j; simp [interpCorrMatrix]
    rw [hmat0]
    exact Matrix.PosDef.one (R := ℝ)
  · have hsymm : (interpCorrMatrix R t).IsHermitian := by
      ext i j
      simp only [interpCorrMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hR.1.eq, star_trivial]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun x hx ↦ ?_⟩
    have h1 : 0 < star x ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp (Matrix.PosDef.one (R := ℝ))).2 hx
    have h2 : 0 < star x ⬝ᵥ R *ᵥ x :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hx
    have hquad : star x ⬝ᵥ interpCorrMatrix R t *ᵥ x =
        (1 - t) * (star x ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) +
          t * (star x ⬝ᵥ R *ᵥ x) := by
      simp only [interpCorrMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    rw [hquad]
    nlinarith

/-- Every off-diagonal entry of a positive definite unit-diagonal correlation matrix satisfies
`|R q s| < 1`. -/
lemma abs_offDiag_lt_one_of_posDef {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) (hdiag : ∀ i, R i i = 1) {q s : Fin m} (hqs : q ≠ s) :
    |R q s| < 1 := by
  let v : Fin m → ℝ := fun i ↦ (if i = q then 1 else 0) - R q s * (if i = s then 1 else 0)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hq := congrFun h0 q
    simp [v, hqs] at hq
  have hpos : 0 < star v ⬝ᵥ R *ᵥ v :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hv_ne
  simp only [star_trivial, dotProduct, Matrix.mulVec] at hpos
  have hsum : ∑ i : Fin m, v i * ∑ j : Fin m, R i j * v j = 1 - (R q s) ^ 2 := by
    have hinner : ∀ i : Fin m, ∑ j : Fin m, R i j * v j = R i q - R q s * R i s := fun i ↦ by
      simp only [v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hinner]
    simp only [v, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsymm : R s q = R q s := by
      have h := hR.1.apply s q
      simpa using h.symm
    rw [hdiag q, hdiag s, hsymm]
    ring
  rw [hsum] at hpos
  have hsq : |R q s| ^ 2 < 1 ^ 2 := by rw [sq_abs]; linarith
  exact (sq_lt_sq.mp hsq |> fun h ↦ by rwa [abs_abs, abs_one] at h)

/-- Gaussian interpolation law: `√(1 - t) • Y + √t • Z` has distribution
`multivariateGaussian 0 (interpCorrMatrix R t)` for independent `Y ~ N(0, I)` and `Z ~ N(0, R)`. -/
lemma hasLaw_gaussianInterp {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosSemidef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasLaw (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        Real.sqrt (1 - t) • p.1 + Real.sqrt t • p.2)
      (multivariateGaussian 0 (interpCorrMatrix R t))
      ((multivariateGaussian 0 1).prod (multivariateGaussian 0 R)) := by
  let X : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ Real.sqrt (1 - t) • p.1 + Real.sqrt t • p.2
  have hX_meas : Measurable X := by fun_prop
  refine ⟨hX_meas.aemeasurable, ?_⟩
  apply Measure.ext_of_charFunDual
  ext L
  have hRt_psd : (interpCorrMatrix R t).PosSemidef :=
    ((Matrix.PosDef.one (R := ℝ)).posSemidef.smul (sub_nonneg.mpr ht1)).add (hR.smul ht0)
  rw [charFunDual_apply, integral_map hX_meas.aemeasurable (by fun_prop)]
  have hfn : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      Complex.exp ((L (X p) : ℂ) * Complex.I)) =
      fun p ↦ Complex.exp (((Real.sqrt (1 - t) • L) p.1 : ℂ) * Complex.I) *
        Complex.exp (((Real.sqrt t • L) p.2 : ℂ) * Complex.I) := by
    ext p
    dsimp only [X]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← Complex.exp_add,
      FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    congr 1
    ring
  rw [hfn,
    integral_prod_mul (μ := multivariateGaussian 0 1) (ν := multivariateGaussian 0 R)
      (fun x ↦ Complex.exp (((Real.sqrt (1 - t) • L) x : ℂ) * Complex.I))
      (fun y ↦ Complex.exp (((Real.sqrt t • L) y : ℂ) * Complex.I)),
    ← charFunDual_apply, ← charFunDual_apply,
    multivariateGaussian_zero_one, charFunDual_stdGaussian,
    IsGaussian.charFunDual_eq, integral_complex_ofReal]
  have hmeanR : ∫ x, (Real.sqrt t • L) x ∂(multivariateGaussian 0 R) = 0 := by
    have hid1 : Integrable (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
        (multivariateGaussian 0 R) :=
      (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
    simpa using (Real.sqrt t • L).integral_comp_comm hid1
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ L (EuclideanSpace.single i 1))
  have hL_inner : ∀ z : EuclideanSpace ℝ (Fin m), L z = inner ℝ v z := fun z ↦ by
    have hz : z = ∑ i : Fin m, z i • EuclideanSpace.single i 1 := by
      ext j
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hz, map_sum]
    simp [v, PiLp.inner_apply, RCLike.inner_apply]
  have hvarR : Var[Real.sqrt t • L; multivariateGaussian 0 R] =
      t * (v.ofLp ⬝ᵥ R *ᵥ v.ofLp) := by
    have hL_eq : (⇑(Real.sqrt t • L) : EuclideanSpace ℝ (Fin m) → ℝ) =
        fun z ↦ Real.sqrt t * inner ℝ v z := by
      ext z; simp [hL_inner z]
    rw [hL_eq, variance_const_mul, Real.sq_sqrt ht0,
      ← covarianceBilin_self (IsGaussian.memLp_id _ 2 (by simp)) v,
      covarianceBilin_multivariateGaussian hR]
  rw [hmeanR, hvarR, ← Complex.exp_add]
  have hnormL : ‖Real.sqrt (1 - t) • L‖ ^ 2 =
      (1 - t) * (v.ofLp ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ v.ofLp) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr ht1)]
    congr 1
    have hL_riesz : L = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))) v := by
      ext z; exact hL_inner z
    rw [hL_riesz, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    simp [v, dotProduct, Matrix.one_mulVec, sq]
  have hnormL_c : -((‖Real.sqrt (1 - t) • L‖ ^ 2) : ℂ) / 2 =
      -((((1 - t) * (v.ofLp ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ v.ofLp) : ℝ) : ℂ)) / 2 := by
    rw [← Complex.ofReal_pow, hnormL]
  rw [hnormL_c]
  have hrhs_gauss : charFunDual (multivariateGaussian 0 (interpCorrMatrix R t)) L =
      Complex.exp (-((v.ofLp ⬝ᵥ interpCorrMatrix R t *ᵥ v.ofLp : ℝ) : ℂ) / 2) := by
    rw [IsGaussian.charFunDual_eq, integral_complex_ofReal]
    have hmeanRt : ∫ x, L x ∂(multivariateGaussian 0 (interpCorrMatrix R t)) = 0 := by
      have hid1 : Integrable (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
          (multivariateGaussian 0 (interpCorrMatrix R t)) :=
        (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
      simpa using L.integral_comp_comm hid1
    have hvarRt : Var[L; multivariateGaussian 0 (interpCorrMatrix R t)] =
        v.ofLp ⬝ᵥ interpCorrMatrix R t *ᵥ v.ofLp := by
      rw [funext hL_inner,
        ← covarianceBilin_self (IsGaussian.memLp_id _ 2 (by simp)) v,
        covarianceBilin_multivariateGaussian hRt_psd]
    rw [hmeanRt, hvarRt]
    simp [div_eq_mul_inv, mul_comm]
  rw [hrhs_gauss]
  congr 1
  simp only [interpCorrMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_zero, zero_mul]
  ring

/-- Orthogonal Gaussian regression decomposition: under `multivariateGaussian 0 S` with
`S q q = 1`, `z q` is independent of the residual `z - z q • S_{q, ·}`. -/
lemma indepFun_coord_residual_multivariateGaussian {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hdiag : ∀ i, S i i = 1) (q : Fin m) :
    IndepFun (fun z : EuclideanSpace ℝ (Fin m) ↦ z q)
      (fun z : EuclideanSpace ℝ (Fin m) ↦ z - z q • WithLp.toLp 2 (fun s ↦ S q s))
      (multivariateGaussian 0 S) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) S
  let sCol : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun s ↦ S q s)
  let L₁ : EuclideanSpace ℝ (Fin m) →L[ℝ] (Unit → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) q
  let L₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun s : Fin m ↦
      EuclideanSpace.proj (𝕜 := ℝ) s - S q s • EuclideanSpace.proj (𝕜 := ℝ) q
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] (Unit → ℝ) × (Fin m → ℝ) := L₁.prod L₂
  have hG : HasGaussianLaw (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) μ :=
    IsGaussian.hasGaussianLaw_id
  have hGL : HasGaussianLaw L μ := hG.map L
  have hind : IndepFun (fun z : EuclideanSpace ℝ (Fin m) ↦ L₁ z ())
      (fun z : EuclideanSpace ℝ (Fin m) ↦ L₂ z) μ := by
    have h0 := hGL.indepFun_of_covariance_eval fun (_ : Unit) (s : Fin m) ↦ ?_
    · exact h0.comp (measurable_pi_apply ()) measurable_id
    · have hc1 : cov[fun z : EuclideanSpace ℝ (Fin m) ↦ z q,
          fun z : EuclideanSpace ℝ (Fin m) ↦ z s; μ] = S q s :=
        covariance_eval_multivariateGaussian hS.posSemidef q s
      have hc2 : cov[fun z : EuclideanSpace ℝ (Fin m) ↦ z q,
          fun z : EuclideanSpace ℝ (Fin m) ↦ z q; μ] = 1 := by
        simpa [hdiag q] using covariance_eval_multivariateGaussian hS.posSemidef q q
      have hid : MemLp (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2 μ :=
        IsGaussian.memLp_id μ 2 (by simp)
      have hzq : MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ z q) 2 μ :=
        (EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp' hid
      have hzs : MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ z s) 2 μ :=
        (EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp' hid
      have heq2 : (fun z : EuclideanSpace ℝ (Fin m) ↦ L₂ z s) =
          (fun z ↦ z s) - (fun z ↦ S q s * z q) := by
        ext z; simp [L₂, sub_eq_add_neg]
      change cov[fun z : EuclideanSpace ℝ (Fin m) ↦ z q,
        fun z : EuclideanSpace ℝ (Fin m) ↦ L₂ z s; μ] = 0
      rw [heq2, covariance_sub_right hzq hzs (hzq.const_mul (S q s)),
        covariance_const_mul_right, hc1, hc2]
      ring
  have hcomp := hind.comp measurable_id (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable
  refine hcomp.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun z ↦ ?_)
  ext s
  simp [L₂, sub_eq_add_neg, mul_comm]

/-- Product of `smoothBox u ε` cutoffs across all `m` coordinates. -/
@[expose] def cutoffProd {m : ℕ} (u ε : ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ i : Fin m, smoothBox u ε (z i)

/-- Product of `smoothBox u ε` cutoffs across all coordinates except `q`. -/
@[expose] def cutoffErase1 {m : ℕ} (u ε : ℝ) (q : Fin m)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ i ∈ Finset.univ.erase q, smoothBox u ε (z i)

/-- Product of `smoothBox u ε` cutoffs across all coordinates except `q` and `s`. -/
@[expose] def cutoffErase2 {m : ℕ} (u ε : ℝ) (q s : Fin m)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ i ∈ (Finset.univ.erase q).erase s, smoothBox u ε (z i)

/-- Directional derivative along `r ↦ r • a + b` of `smoothBoxDeriv u ε (· q) * cutoffErase1`. -/
lemma hasDerivAt_cutoffTerm_line {m : ℕ} (u ε : ℝ)
    (q : Fin m) (a b : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ smoothBoxDeriv u ε ((r • a + b) q) *
        cutoffErase1 u ε q (r • a + b))
      (a q * (smoothBoxDeriv2 u ε ((t • a + b) q) * cutoffErase1 u ε q (t • a + b)) +
        ∑ s ∈ Finset.univ.erase q, a s * (smoothBoxDeriv u ε ((t • a + b) q) *
          smoothBoxDeriv u ε ((t • a + b) s) *
          cutoffErase2 u ε q s (t • a + b))) t := by
  have hd_q : HasDerivAt (fun r : ℝ ↦ smoothBoxDeriv u ε ((r • a + b) q))
      (smoothBoxDeriv2 u ε ((t • a + b) q) * a q) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ (r • a + b) q) (a q) t := by
      simpa using ((hasDerivAt_id t).mul_const (a q)).add_const (b q)
    exact (hasDerivAt_smoothBoxDeriv u ε ((t • a + b) q)).comp t hlin
  have hd_rest : ∀ i ∈ Finset.univ.erase q,
      HasDerivAt (fun r : ℝ ↦ smoothBox u ε ((r • a + b) i))
        (smoothBoxDeriv u ε ((t • a + b) i) * a i) t := fun i _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ (r • a + b) i) (a i) t := by
      simpa using ((hasDerivAt_id t).mul_const (a i)).add_const (b i)
    exact (hasDerivAt_smoothBox u ε ((t • a + b) i)).comp t hlin
  have hprod := hd_q.mul (HasDerivAt.fun_finsetProd (u := Finset.univ.erase q)
    (f := fun i (r : ℝ) ↦ smoothBox u ε ((r • a + b) i)) hd_rest)
  refine hprod.congr_deriv ?_
  rw [Finset.mul_sum]
  congr 1
  · dsimp only [cutoffErase1]; ring
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [cutoffErase2, smul_eq_mul]; ring

/-- Uniform bound `|cutoffErase1 u ε q z| ≤ 1`. -/
lemma cutoffErase1_abs_le_one {m : ℕ} {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (q : Fin m)
    (z : EuclideanSpace ℝ (Fin m)) :
    |cutoffErase1 u ε q z| ≤ 1 := by
  dsimp only [cutoffErase1]
  rw [Finset.abs_prod]
  refine finset_prod_le_one _ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have hb := smoothBox_bounds hu hε (z i)
  rw [abs_of_nonneg hb.1]
  exact hb.2

/-- Pointwise bounds `0 ≤ cutoffErase2 u ε q s z ≤ 1`. -/
lemma cutoffErase2_bounds {m : ℕ} {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (q s : Fin m)
    (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ cutoffErase2 u ε q s z ∧ cutoffErase2 u ε q s z ≤ 1 := by
  dsimp only [cutoffErase2]
  exact ⟨Finset.prod_nonneg fun i _ ↦ (smoothBox_bounds hu hε (z i)).1,
    finset_prod_le_one _ (fun i _ ↦ (smoothBox_bounds hu hε (z i)).1)
      (fun i _ ↦ (smoothBox_bounds hu hε (z i)).2)⟩

/-- Any bounded continuous real function is integrable with respect to a finite Borel measure. -/
lemma integrable_of_continuous_bound {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

/-- Continuity of `cutoffProd u ε`. -/
lemma continuous_cutoffProd {m : ℕ} (u ε : ℝ) :
    Continuous (cutoffProd (m := m) u ε) :=
  continuous_finsetProd (Finset.univ : Finset (Fin m)) fun i _ ↦
    (continuous_smoothBox u ε).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Continuity of `cutoffErase1 u ε q`. -/
lemma continuous_cutoffErase1 {m : ℕ} (u ε : ℝ) (q : Fin m) :
    Continuous (cutoffErase1 u ε q) :=
  continuous_finsetProd (Finset.univ.erase q) fun i _ ↦
    (continuous_smoothBox u ε).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Continuity of `cutoffErase2 u ε q s`. -/
lemma continuous_cutoffErase2 {m : ℕ} (u ε : ℝ) (q s : Fin m) :
    Continuous (cutoffErase2 u ε q s) :=
  continuous_finsetProd ((Finset.univ.erase q).erase s) fun i _ ↦
    (continuous_smoothBox u ε).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Integrability of `L x * f x` under a Gaussian measure `μ` when `L` is continuous linear and
`f` is continuous and bounded. -/
lemma integrable_linear_mul_bdd_of_isGaussian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsGaussian μ] (L : E →L[ℝ] ℝ)
    {f : E → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun x ↦ L x * f x) μ := by
  have hL : Integrable (fun x ↦ |L x| * C) μ :=
    ((L.comp_memLp' (IsGaussian.memLp_id μ 1 (by simp))).integrable le_rfl).norm.mul_const C
  refine hL.mono' ((L.continuous.mul hf).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

private def cutoffTermH {m : ℕ} (u ε : ℝ) (q : Fin m)
    (c : ℝ) (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  smoothBoxDeriv u ε ((c • z + b) q) * cutoffErase1 u ε q (c • z + b)

private def cutoffTermD {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (u ε : ℝ) (q : Fin m)
    (c : ℝ) (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  smoothBoxDeriv2 u ε ((c • z + b) q) * cutoffErase1 u ε q (c • z + b) +
    ∑ s ∈ Finset.univ.erase q, S q s *
      (smoothBoxDeriv u ε ((c • z + b) q) * smoothBoxDeriv u ε ((c • z + b) s) *
        cutoffErase2 u ε q s (c • z + b))

private lemma continuous_cutoffTermH {m : ℕ} (u ε : ℝ) (q : Fin m)
    (c : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (cutoffTermH u ε q c b) :=
  (((continuous_smoothBoxDeriv u ε).comp (EuclideanSpace.proj (𝕜 := ℝ) q).continuous).mul
    (continuous_cutoffErase1 u ε q)).comp ((continuous_id.const_smul c).add continuous_const)

private lemma continuous_cutoffTermD {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (u ε : ℝ) (q : Fin m) (c : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (cutoffTermD S u ε q c b) :=
  ((((continuous_smoothBoxDeriv2 u ε).comp (EuclideanSpace.proj (𝕜 := ℝ) q).continuous).mul
      (continuous_cutoffErase1 u ε q)).add
    (continuous_finsetSum _ fun s _ ↦ continuous_const.mul
      ((((continuous_smoothBoxDeriv u ε).comp (EuclideanSpace.proj (𝕜 := ℝ) q).continuous).mul
        ((continuous_smoothBoxDeriv u ε).comp (EuclideanSpace.proj (𝕜 := ℝ) s).continuous)).mul
        (continuous_cutoffErase2 u ε q s)))).comp
    ((continuous_id.const_smul c).add continuous_const)

private lemma abs_cutoffTermH_le {m : ℕ} {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (q : Fin m)
    (c : ℝ) (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m)) :
    |cutoffTermH u ε q c b z| ≤ (exists_smoothBoxDeriv_bounds (u := u) hε).choose := by
  have hB₁_le := (exists_smoothBoxDeriv_bounds (u := u) hε).choose_spec.choose_spec.2.2.1
  have hB₁_pos := (exists_smoothBoxDeriv_bounds (u := u) hε).choose_spec.choose_spec.1
  dsimp only [cutoffTermH]; rw [abs_mul]
  calc |smoothBoxDeriv u ε ((c • z + b) q)| * |cutoffErase1 u ε q (c • z + b)|
      ≤ _ * 1 := mul_le_mul (hB₁_le _) (cutoffErase1_abs_le_one hu hε q _)
        (abs_nonneg _) hB₁_pos.le
    _ = _ := mul_one _

private lemma abs_cutoffTermD_le {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hdiag : ∀ i, S i i = 1) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε)
    (q : Fin m) (c : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ∃ C : ℝ, ∀ z : EuclideanSpace ℝ (Fin m), |cutoffTermD S u ε q c b z| ≤ C := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hB₁_le, hB₂_le⟩ := exists_smoothBoxDeriv_bounds (u := u) hε
  refine ⟨B₂ + (m : ℝ) * B₁ ^ 2, fun z ↦ ?_⟩
  dsimp only [cutoffTermD]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    calc |smoothBoxDeriv2 u ε ((c • z + b) q)| * |cutoffErase1 u ε q (c • z + b)|
        ≤ B₂ * 1 := mul_le_mul (hB₂_le _) (cutoffErase1_abs_le_one hu hε q _)
          (abs_nonneg _) hB₂.le
      _ = B₂ := mul_one _
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ s ∈ Finset.univ.erase q,
        |S q s * (smoothBoxDeriv u ε ((c • z + b) q) * smoothBoxDeriv u ε ((c • z + b) s) *
          cutoffErase2 u ε q s (c • z + b))| ≤ B₁ ^ 2 := fun s _ ↦ by
      rw [abs_mul, abs_mul, abs_mul]
      have hS_le : |S q s| ≤ 1 := by
        rcases eq_or_ne q s with rfl | hqs
        · simp [hdiag q]
        · exact (abs_offDiag_lt_one_of_posDef hS hdiag hqs).le
      have he2 := cutoffErase2_bounds hu hε q s (c • z + b)
      rw [abs_of_nonneg he2.1]
      have hp1 : |smoothBoxDeriv u ε ((c • z + b) q)| *
          |smoothBoxDeriv u ε ((c • z + b) s)| ≤ B₁ * B₁ :=
        mul_le_mul (hB₁_le _) (hB₁_le _) (abs_nonneg _) hB₁.le
      have hp2 : |smoothBoxDeriv u ε ((c • z + b) q)| * |smoothBoxDeriv u ε ((c • z + b) s)| *
          cutoffErase2 u ε q s (c • z + b) ≤ B₁ * B₁ * 1 :=
        mul_le_mul hp1 he2.2 he2.1 (by positivity)
      calc |S q s| * (|smoothBoxDeriv u ε ((c • z + b) q)| *
            |smoothBoxDeriv u ε ((c • z + b) s)| * cutoffErase2 u ε q s (c • z + b))
          ≤ 1 * (B₁ * B₁ * 1) :=
            mul_le_mul hS_le hp2 (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) he2.1)
              zero_le_one
        _ = B₁ ^ 2 := by ring
    calc ∑ s ∈ Finset.univ.erase q, _ ≤ ∑ _ ∈ Finset.univ.erase q, B₁ ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ (m : ℝ) * B₁ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_erase_le.trans (by simp))) (sq_nonneg B₁)

private lemma stein_cutoffTerm_fubini {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hdiag : ∀ i, S i i = 1)
    {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (q : Fin m)
    (c : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ∫ z, z q * cutoffTermH u ε q c b z ∂(multivariateGaussian 0 S) =
      c * ∫ z, cutoffTermD S u ε q c b z ∂(multivariateGaussian 0 S) := by
  let sCol : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun s ↦ S q s)
  let W : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun z ↦ z - z q • sCol
  have hmp_q : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin m) ↦ z q)
      (multivariateGaussian 0 S) (gaussianReal 0 1) := by
    simpa [hdiag q] using
      measurePreserving_eval_multivariateGaussian (μ := 0) hS.posSemidef (i := q)
  have hind := indepFun_coord_residual_multivariateGaussian hS hdiag q
  have hW_meas : Measurable W :=
    measurable_id.sub ((EuclideanSpace.proj (𝕜 := ℝ) q).measurable.smul_const sCol)
  have hprod_law : (multivariateGaussian 0 S).map (fun z ↦ (z q, W z)) =
      (gaussianReal 0 1).prod ((multivariateGaussian 0 S).map W) :=
    (hind.hasLaw_prod ⟨hmp_q.measurable.aemeasurable, hmp_q.map_eq⟩
      ⟨hW_meas.aemeasurable, rfl⟩).map_eq
  obtain ⟨C_D, hD_bdd⟩ := abs_cutoffTermD_le hS hdiag hu hε q c b
  let B₁ := (exists_smoothBoxDeriv_bounds (u := u) hε).choose
  have hz_eq : ∀ z : EuclideanSpace ℝ (Fin m), z q • sCol + W z = z := fun z ↦ by
    dsimp only [W]; abel
  have hmeas_pair : Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦ (z q, W z)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) q).measurable.prodMk hW_meas
  have hshift : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ p.1 • sCol + p.2) :=
    (continuous_fst.smul continuous_const).add continuous_snd
  have h_lhs_prod : ∫ z, z q * cutoffTermH u ε q c b z ∂(multivariateGaussian 0 S) =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin m), p.1 * cutoffTermH u ε q c b (p.1 • sCol + p.2)
        ∂((gaussianReal 0 1).prod ((multivariateGaussian 0 S).map W)) := by
    rw [← hprod_law, integral_map (f := fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        p.1 * cutoffTermH u ε q c b (p.1 • sCol + p.2)) hmeas_pair.aemeasurable
      ((continuous_fst.mul ((continuous_cutoffTermH u ε q c b).comp hshift)).aestronglyMeasurable)]
    exact integral_congr_ae
      (Eventually.of_forall fun z : EuclideanSpace ℝ (Fin m) ↦ by dsimp only; rw [hz_eq z])
  have h_rhs_prod : ∫ z, cutoffTermD S u ε q c b z ∂(multivariateGaussian 0 S) =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin m), cutoffTermD S u ε q c b (p.1 • sCol + p.2)
        ∂((gaussianReal 0 1).prod ((multivariateGaussian 0 S).map W)) := by
    rw [← hprod_law, integral_map (f := fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        cutoffTermD S u ε q c b (p.1 • sCol + p.2)) hmeas_pair.aemeasurable
      (((continuous_cutoffTermD S u ε q c b).comp hshift).aestronglyMeasurable)]
    exact integral_congr_ae
      (Eventually.of_forall fun z : EuclideanSpace ℝ (Fin m) ↦ by dsimp only; rw [hz_eq z])
  have h_int_lhs : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      p.1 * cutoffTermH u ε q c b (p.1 • sCol + p.2))
      ((gaussianReal 0 1).prod ((multivariateGaussian 0 S).map W)) := by
    have hfst : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ |p.1| * B₁)
        ((gaussianReal 0 1).prod ((multivariateGaussian 0 S).map W)) :=
      (((IsGaussian.memLp_id (gaussianReal 0 1) 1 (by simp)).integrable le_rfl).norm.mul_const
        B₁).comp_fst ((multivariateGaussian 0 S).map W)
    refine hfst.mono'
      ((continuous_fst.mul ((continuous_cutoffTermH u ε q c b).comp hshift)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_cutoffTermH_le hu hε q c b _) (abs_nonneg _)
  have h_int_rhs : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      cutoffTermD S u ε q c b (p.1 • sCol + p.2))
      ((gaussianReal 0 1).prod ((multivariateGaussian 0 S).map W)) :=
    integrable_of_continuous_bound ((continuous_cutoffTermD S u ε q c b).comp hshift)
      (fun p ↦ hD_bdd (p.1 • sCol + p.2))
  rw [h_lhs_prod, h_rhs_prod, integral_prod_symm _ h_int_lhs,
    integral_prod_symm _ h_int_rhs, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  have hd_line : ∀ r : ℝ,
      HasDerivAt (fun x : ℝ ↦ cutoffTermH u ε q c b (x • sCol + w))
        (c * cutoffTermD S u ε q c b (r • sCol + w)) r := by
    intro r
    have hlin : (fun x : ℝ ↦ c • (x • sCol + w) + b) =
        fun x : ℝ ↦ x • (c • sCol) + (c • w + b) := by
      ext x i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hd := hasDerivAt_cutoffTerm_line u ε q (c • sCol) (c • w + b) r
    have hfun : (fun x : ℝ ↦ cutoffTermH u ε q c b (x • sCol + w)) =
        fun x : ℝ ↦ smoothBoxDeriv u ε ((x • (c • sCol) + (c • w + b)) q) *
          cutoffErase1 u ε q (x • (c • sCol) + (c • w + b)) := by
      ext x; dsimp only [cutoffTermH]; rw [congr_fun hlin x]
    rw [hfun]
    refine hd.congr_deriv ?_
    have hev : r • (c • sCol) + (c • w + b) = c • (r • sCol + w) + b := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hev]; dsimp only [cutoffTermD, sCol]
    simp only [PiLp.smul_apply, smul_eq_mul, hdiag q, mul_one]
    rw [mul_add, Finset.mul_sum]
    refine congr_arg₂ (· + · : ℝ → ℝ → ℝ) rfl (Finset.sum_congr rfl fun s _ ↦ by ring)
  have hderiv_eq : deriv (fun r : ℝ ↦ cutoffTermH u ε q c b (r • sCol + w)) =
      fun r ↦ c * cutoffTermD S u ε q c b (r • sCol + w) :=
    funext fun r ↦ (hd_line r).deriv
  have key := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun r : ℝ ↦ cutoffTermH u ε q c b (r • sCol + w))
    (fun r ↦ (hd_line r).differentiableAt)
    (by
      simpa using integrable_linear_mul_bdd_of_isGaussian (ContinuousLinearMap.id ℝ ℝ)
        ((continuous_cutoffTermH u ε q c b).comp
          ((continuous_id.smul continuous_const).add continuous_const))
        (fun r ↦ abs_cutoffTermH_le hu hε q c b _))
    (by
      rw [hderiv_eq]
      exact integrable_of_continuous_bound
        (continuous_const.mul ((continuous_cutoffTermD S u ε q c b).comp
          ((continuous_id.smul continuous_const).add continuous_const)))
        fun r ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD_bdd _) (abs_nonneg _))
  rw [key, hderiv_eq]

private lemma integrable_cutoffTermD_main {m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (q : Fin m)
    (c : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      smoothBoxDeriv2 u ε ((c • z + b) q) * cutoffErase1 u ε q (c • z + b))
      (multivariateGaussian 0 S) := by
  obtain ⟨_, B₂, _, hB₂, _, hB₂_le⟩ := exists_smoothBoxDeriv_bounds (u := u) hε
  refine integrable_of_continuous_bound (C := B₂)
    ((((continuous_smoothBoxDeriv2 u ε).comp (EuclideanSpace.proj (𝕜 := ℝ) q).continuous).mul
      (continuous_cutoffErase1 u ε q)).comp ((continuous_id.const_smul c).add continuous_const))
    fun z ↦ ?_
  rw [abs_mul]
  calc |smoothBoxDeriv2 u ε ((c • z + b) q)| * |cutoffErase1 u ε q (c • z + b)|
      ≤ B₂ * 1 := mul_le_mul (hB₂_le _) (cutoffErase1_abs_le_one hu hε q _)
        (abs_nonneg _) hB₂.le
    _ = B₂ := mul_one _

private lemma integrable_cutoffTermD_offDiag {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hdiag : ∀ i, S i i = 1)
    {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (q s : Fin m)
    (c : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      S q s * (smoothBoxDeriv u ε ((c • z + b) q) * smoothBoxDeriv u ε ((c • z + b) s) *
        cutoffErase2 u ε q s (c • z + b))) (multivariateGaussian 0 S) := by
  obtain ⟨B₁, _, hB₁, _, hB₁_le, _⟩ := exists_smoothBoxDeriv_bounds (u := u) hε
  refine integrable_of_continuous_bound (C := B₁ ^ 2)
    ((continuous_const.mul
      ((((continuous_smoothBoxDeriv u ε).comp (EuclideanSpace.proj (𝕜 := ℝ) q).continuous).mul
        ((continuous_smoothBoxDeriv u ε).comp (EuclideanSpace.proj (𝕜 := ℝ) s).continuous)).mul
        (continuous_cutoffErase2 u ε q s))).comp
      ((continuous_id.const_smul c).add continuous_const))
    fun z ↦ ?_
  rw [abs_mul, abs_mul, abs_mul]
  have hS_le : |S q s| ≤ 1 := by
    rcases eq_or_ne q s with rfl | hqs
    · simp [hdiag q]
    · exact (abs_offDiag_lt_one_of_posDef hS hdiag hqs).le
  have he2 := cutoffErase2_bounds hu hε q s (c • z + b)
  rw [abs_of_nonneg he2.1]
  have hp1 : |smoothBoxDeriv u ε ((c • z + b) q)| *
      |smoothBoxDeriv u ε ((c • z + b) s)| ≤ B₁ * B₁ :=
    mul_le_mul (hB₁_le _) (hB₁_le _) (abs_nonneg _) hB₁.le
  have hp2 : |smoothBoxDeriv u ε ((c • z + b) q)| * |smoothBoxDeriv u ε ((c • z + b) s)| *
      cutoffErase2 u ε q s (c • z + b) ≤ B₁ * B₁ * 1 :=
    mul_le_mul hp1 he2.2 he2.1 (by positivity)
  calc |S q s| * (|smoothBoxDeriv u ε ((c • z + b) q)| *
        |smoothBoxDeriv u ε ((c • z + b) s)| * cutoffErase2 u ε q s (c • z + b))
      ≤ 1 * (B₁ * B₁ * 1) :=
        mul_le_mul hS_le hp2 (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) he2.1)
          zero_le_one
    _ = B₁ ^ 2 := by ring

/-- Scaled multivariate Stein identity for the smooth box-cutoff derivative product along
coordinate `q`. -/
lemma stein_cutoffTerm_scaled_multivariateGaussian {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hdiag : ∀ i, S i i = 1)
    {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (q : Fin m)
    (c : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ∫ z, z q * (smoothBoxDeriv u ε ((c • z + b) q) *
        cutoffErase1 u ε q (c • z + b)) ∂(multivariateGaussian 0 S) =
      c * ((∫ z, smoothBoxDeriv2 u ε ((c • z + b) q) *
            cutoffErase1 u ε q (c • z + b) ∂(multivariateGaussian 0 S)) +
        ∑ s ∈ Finset.univ.erase q, S q s *
          ∫ z, smoothBoxDeriv u ε ((c • z + b) q) *
            smoothBoxDeriv u ε ((c • z + b) s) *
            cutoffErase2 u ε q s (c • z + b) ∂(multivariateGaussian 0 S)) := by
  have h0 := stein_cutoffTerm_fubini hS hdiag hu hε q c b
  dsimp only [cutoffTermH, cutoffTermD] at h0
  rw [h0, integral_add (integrable_cutoffTermD_main S hu hε q c b)
      (integrable_finsetSum _ fun s _ ↦ integrable_cutoffTermD_offDiag hS hdiag hu hε q s c b),
    integral_finsetSum _ fun s _ ↦ integrable_cutoffTermD_offDiag hS hdiag hu hε q s c b]
  congr 1
  refine congr_arg₂ (· + · : ℝ → ℝ → ℝ) rfl (Finset.sum_congr rfl fun s _ ↦ ?_)
  exact integral_const_mul (S q s)
    (fun z : EuclideanSpace ℝ (Fin m) ↦
      smoothBoxDeriv u ε ((c • z + b) q) * smoothBoxDeriv u ε ((c • z + b) s) *
        cutoffErase2 u ε q s (c • z + b))

/-- Two-coordinate projection `(z q, z s)` under `multivariateGaussian 0 S` (`S i i = 1`)
is measure-preserving onto `multivariateGaussian 0 (bivariateCovMatrix 1 1 (S q s))`. -/
lemma measurePreserving_pair_multivariateGaussian {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    {q s : Fin m} (_hqs : q ≠ s) :
    MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then z q else z s))
      (multivariateGaussian 0 S)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 (S q s))) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) S
  let proj : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then z q else z s)
  have hproj_meas : Measurable proj := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun k ↦ ?_)
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) q).measurable
    · exact (EuclideanSpace.proj (𝕜 := ℝ) s).measurable
  refine ⟨hproj_meas, ?_⟩
  apply Measure.ext_of_charFunDual
  ext L
  let t₀ : ℝ := L (EuclideanSpace.single 0 1)
  let t₁ : ℝ := L (EuclideanSpace.single 1 1)
  have hL_apply : ∀ w : EuclideanSpace ℝ (Fin 2), L w = t₀ * w 0 + t₁ * w 1 := fun w ↦ by
    have hw : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (w 0), mul_comm (w 1)]
  have hS2_psd : (bivariateCovMatrix 1 1 (S q s)).PosSemidef := by
    have hD : 0 ≤ 1 ^ 2 * 1 ^ 2 - (S q s) ^ 2 := by
      let v : Fin m → ℝ := fun i ↦ (if i = q then 1 else 0) - S q s * (if i = s then 1 else 0)
      have hnn : 0 ≤ star v ⬝ᵥ S *ᵥ v := hS.re_dotProduct_nonneg v
      simp only [star_trivial, dotProduct, Matrix.mulVec] at hnn
      have hsum : ∑ i : Fin m, v i * ∑ j : Fin m, S i j * v j = 1 - (S q s) ^ 2 := by
        have hinner : ∀ i : Fin m, ∑ j : Fin m, S i j * v j = S i q - S q s * S i s := fun i ↦ by
          simp only [v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        simp_rw [hinner]
        simp only [v, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, zero_mul,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hsymm : S s q = S q s := by
          have h := hS.1.apply s q; simpa using h.symm
        rw [hdiag q, hdiag s, hsymm]; ring
      rw [hsum] at hnn; nlinarith
    exact posSemidef_bivariateCovMatrix zero_lt_one hD
  let L_m : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    t₀ • EuclideanSpace.proj (𝕜 := ℝ) q + t₁ • EuclideanSpace.proj (𝕜 := ℝ) s
  rw [charFunDual_apply, integral_map hproj_meas.aemeasurable (by fun_prop)]
  have h_lhs : (∫ z, Complex.exp ((L (proj z) : ℂ) * Complex.I) ∂μ) = charFunDual μ L_m := by
    rw [charFunDual_apply]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [hL_apply]; simp [proj, L_m]
  rw [h_lhs, IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq,
    integral_complex_ofReal, integral_complex_ofReal]
  have hid_m : Integrable (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) μ :=
    (IsGaussian.memLp_id μ 1 (by simp)).integrable le_rfl
  have hid_2 : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (bivariateCovMatrix 1 1 (S q s))) :=
    (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
  have hmean_m : ∫ z, L_m z ∂μ = 0 := by simpa [μ] using L_m.integral_comp_comm hid_m
  have hmean_2 : ∫ w, L w ∂(multivariateGaussian 0 (bivariateCovMatrix 1 1 (S q s))) = 0 := by
    simpa using L.integral_comp_comm hid_2
  have hvar_m : Var[L_m; μ] = t₀ ^ 2 + 2 * t₀ * t₁ * S q s + t₁ ^ 2 := by
    have hid2 := IsGaussian.memLp_id μ 2 (by simp)
    have hzq : MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ z q) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp' hid2
    have hzs : MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ z s) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp' hid2
    have hLm_eq : (L_m : EuclideanSpace ℝ (Fin m) → ℝ) =
        (fun z ↦ t₀ * z q) + (fun z ↦ t₁ * z s) := by ext z; simp [L_m]
    rw [hLm_eq, variance_add (hzq.const_mul t₀) (hzs.const_mul t₁),
      variance_const_mul, variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
    have hcqq : Var[fun z : EuclideanSpace ℝ (Fin m) ↦ z q; μ] = 1 := by
      rw [← covariance_self hzq.aemeasurable]
      simpa [μ, hdiag q] using covariance_eval_multivariateGaussian hS q q
    have hcss : Var[fun z : EuclideanSpace ℝ (Fin m) ↦ z s; μ] = 1 := by
      rw [← covariance_self hzs.aemeasurable]
      simpa [μ, hdiag s] using covariance_eval_multivariateGaussian hS s s
    have hcqs : cov[fun z : EuclideanSpace ℝ (Fin m) ↦ z q,
        fun z : EuclideanSpace ℝ (Fin m) ↦ z s; μ] = S q s :=
      covariance_eval_multivariateGaussian hS q s
    rw [hcqq, hcss, hcqs]; ring
  have hvar_2 : Var[L; multivariateGaussian 0 (bivariateCovMatrix 1 1 (S q s))] =
      t₀ ^ 2 + 2 * t₀ * t₁ * S q s + t₁ ^ 2 := by
    set μ₂ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 (S q s))
    have hid2 := IsGaussian.memLp_id μ₂ 2 (by simp)
    have hw0 : MemLp (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) 2 μ₂ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' hid2
    have hw1 : MemLp (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) 2 μ₂ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' hid2
    have hL_eq : (L : EuclideanSpace ℝ (Fin 2) → ℝ) =
        (fun w ↦ t₀ * w 0) + (fun w ↦ t₁ * w 1) := funext hL_apply
    rw [hL_eq, variance_add (hw0.const_mul t₀) (hw1.const_mul t₁),
      variance_const_mul, variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
    have hc00 : Var[fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0; μ₂] = 1 := by
      rw [← covariance_self hw0.aemeasurable]
      simpa [μ₂] using covariance_eval_multivariateGaussian hS2_psd 0 0
    have hc11 : Var[fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1; μ₂] = 1 := by
      rw [← covariance_self hw1.aemeasurable]
      simpa [μ₂] using covariance_eval_multivariateGaussian hS2_psd 1 1
    have hc01 : cov[fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0,
        fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1; μ₂] = S q s := by
      simpa [μ₂] using covariance_eval_multivariateGaussian hS2_psd 0 1
    rw [hc00, hc11, hc01]; ring
  rw [hmean_m, hmean_2, hvar_m, hvar_2]

/-- Uniform upper bound on the standard bivariate normal density for `|ρ| ≤ ρ₀ < 1` and
`|x|, |y| ≥ u > 0`. -/
lemma bivariateNormalPDFReal_le_exp {ρ ρ₀ u x y : ℝ}
    (hρ : |ρ| ≤ ρ₀) (hρ₀ : ρ₀ < 1) (hu : 0 < u) (hx : u ≤ |x|) (hy : u ≤ |y|) :
    (2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) ≤
      (2 * π * Real.sqrt (1 - ρ₀ ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 + ρ₀)) := by
  have hρ_abs_lt : |ρ| < 1 := hρ.trans_lt hρ₀
  have hρ₀_nn : 0 ≤ ρ₀ := (abs_nonneg ρ).trans hρ
  have h1ρ : 0 < 1 - ρ ^ 2 := by rw [← sq_abs ρ]; nlinarith [abs_nonneg ρ]
  have h1ρ₀ : 0 < 1 - ρ₀ ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (1 - ρ₀ ^ 2) ≤ Real.sqrt (1 - ρ ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    have hsq : ρ ^ 2 ≤ ρ₀ ^ 2 := by
      rw [← sq_abs ρ]; exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hρ₀_nn]; exact hρ)
    linarith
  have hpref_le : (2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ ≤ (2 * π * Real.sqrt (1 - ρ₀ ^ 2))⁻¹ :=
    inv_anti₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr h1ρ₀))
      (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
  have hx2 : u ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]; exact sq_le_sq.mpr (by rw [abs_of_pos hu, abs_abs]; exact hx)
  have hy2 : u ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]; exact sq_le_sq.mpr (by rw [abs_of_pos hu, abs_abs]; exact hy)
  have hfac : 2 * (1 - ρ ^ 2) = 2 * (1 - |ρ|) * (1 + |ρ|) := by rw [← sq_abs ρ]; ring
  have h1m : 0 < 1 - |ρ| := sub_pos.mpr hρ_abs_lt
  refine mul_le_mul hpref_le (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
  have hquad1 : (1 - |ρ|) * (x ^ 2 + y ^ 2) ≤ x ^ 2 - 2 * ρ * x * y + y ^ 2 := by
    have habs_prod : 2 * ρ * x * y ≤ 2 * |ρ| * (|x| * |y|) := by
      calc 2 * ρ * x * y ≤ |2 * ρ * x * y| := le_abs_self _
        _ = 2 * |ρ| * (|x| * |y|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_two (α := ℝ))]; ring
    have hxy : 2 * (|x| * |y|) ≤ x ^ 2 + y ^ 2 := by
      nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]
    nlinarith [abs_nonneg ρ]
  have h1p₀ : 0 < 1 + ρ₀ := by linarith
  rw [div_le_div_iff₀ (by positivity) h1p₀, hfac]
  have hstep1 : -(x ^ 2 - 2 * ρ * x * y + y ^ 2) ≤ -(2 * (1 - |ρ|) * u ^ 2) := by nlinarith
  calc -(x ^ 2 - 2 * ρ * x * y + y ^ 2) * (1 + ρ₀)
      ≤ -(2 * (1 - |ρ|) * u ^ 2) * (1 + ρ₀) := mul_le_mul_of_nonneg_right hstep1 h1p₀.le
    _ ≤ -(2 * (1 - |ρ|) * u ^ 2) * (1 + |ρ|) := by
        have : 0 ≤ 2 * (1 - |ρ|) * u ^ 2 := by positivity
        nlinarith
    _ = -u ^ 2 * (2 * (1 - |ρ|) * (1 + |ρ|)) := by ring

end Papers.arxiv_2107_06040
