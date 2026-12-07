/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2102_01137.Functionals
public import Papers.arxiv_2102_01137.NonlinearODI

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Finite-Time Blow-Up and Lifespan Bounds for Einstein–de Sitter Waves

Formalization of the coupled differential inequalities, Hölder estimate, and finite-time
blow-up/lifespan theorem from `arXiv:2102.01137v2`, plus non-degenerate Cauchy-data witnesses in
`H¹(ℝ^N) × L²(ℝ^N)`:

## Main declarations

* `Papers.arxiv_2102_01137.auxFunctionalH`, `Papers.arxiv_2102_01137.auxFunctionalH_def`,
  `Papers.arxiv_2102_01137.auxFunctionalH_self`, `Papers.arxiv_2102_01137.auxFunctionalH_ge`,
  `Papers.arxiv_2102_01137.IsEnergySolution.absolutelyContinuousOnInterval_auxFunctionalH`,
  `Papers.arxiv_2102_01137.IsEnergySolution.ae_hasDerivAt_auxFunctionalH`:
  auxiliary functional `H(t) := C₂ ε + (1/16) ∫_{T₃}^t ∫ |u_t|^p ψ`, AC regularity, a.e. deriv.
* `Papers.arxiv_2102_01137.IsEnergySolution.functionalU_nonneg`:
  nonnegativity `0 ≤ 𝓤(t)` on `[1, T)`.
* `Papers.arxiv_2102_01137.IsEnergySolution.ae_hasDerivAt_functionalV_alpha_eq`,
  `Papers.arxiv_2102_01137.exists_blowUp_thresholds`,
  `Papers.arxiv_2102_01137.IsEnergySolution.ae_hasDerivAt_functionalV_alpha_ge`,
  `Papers.arxiv_2102_01137.IsEnergySolution.ae_hasDerivAt_functionalV_alpha_lower`,
  `Papers.arxiv_2102_01137.IsEnergySolution.ae_hasDerivAt_diff_functionalV_auxFunctionalH`,
  `Papers.arxiv_2102_01137.IsEnergySolution.rpow_mul_diff_functionalV_auxFunctionalH_le`,
  `Papers.arxiv_2102_01137.IsEnergySolution.auxFunctionalH_le_functionalV`:
  coupled differential inequalities and comparison `H(t) ≤ 𝓥(t)`.
* `Papers.arxiv_2102_01137.functionalV_rpow_le_nonlinWeightIntegral_mul`,
  `Papers.arxiv_2102_01137.exists_nonlinWeightIntegral_odi_const`:
  Hölder's inequality for `𝓥(t)` and the nonlinear ODI lower bound.
* `Papers.arxiv_2102_01137.blowUp_lifespan_bound`,
  `Papers.arxiv_2102_01137.blowUp_lifespan_bound_cases`:
  finite-time blow-up (`T ≠ ⊤`) and subcritical/critical lifespan bounds.
* `Papers.arxiv_2102_01137.exists_nondegenerate_cauchyData`,
  `Papers.arxiv_2102_01137.exists_nondegenerate_cauchyData_closedBall`,
  `Papers.arxiv_2102_01137.exists_nondegenerate_cauchyData_and_blowUp_bound`,
  `Papers.arxiv_2102_01137.exists_nondegenerate_cauchyData_and_blowUp_bound_subcritical`:
  non-degenerate bump witnesses `(f, g) ∈ H¹(ℝ^N) × L²(ℝ^N)` jointly satisfying all hypotheses
  (including closed-ball support `1 ≤ ‖x‖` and the subcritical/critical lifespan branches).

## Source correspondence

* `arXiv:2102.01137v2`: `` (`auxFunctionalH`, `exists_blowUp_thresholds`),
  `\eqref{G2+bis55}` (`IsEnergySolution.ae_hasDerivAt_functionalV_alpha_eq`),
  `\eqref{G2+bis555}`, `\eqref{G2+bis555bb}` (`ae_hasDerivAt_functionalV_alpha_ge`,
  `ae_hasDerivAt_functionalV_alpha_lower`), `\eqref{Cond-T3}`, `\eqref{Cond-T3-bis}`
  (`exists_blowUp_thresholds`), `\eqref{G2+bis6}`, `\eqref{G2+bis7}`
  (`ae_hasDerivAt_diff_functionalV_auxFunctionalH`), `\eqref{est-G111}`, `\eqref{G2-est}`
  (`rpow_mul_diff_functionalV_auxFunctionalH_le`, `auxFunctionalH_le_functionalV`),
  `\eqref{inequalityfornonlinearin}` (`exists_nonlinWeightIntegral_odi_const`),
  `` (`blowUp_lifespan_bound`, `blowUp_lifespan_bound_cases`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_01137

open MeasureTheory Set Filter TopologicalSpace Metric
open scoped ContDiff Distributions Topology

/-! ### Auxiliary functional `H(t)` and its local AC regularity -/

/-- Auxiliary nonlinear energy-integral functional
`H(t) := C₂ ε + (1 / 16) ∫_{T₃}^t ∫ |u_t(x, s)|^p ψ(x, s) dx ds`. -/
def auxFunctionalH {N : ℕ} (ut : ℝ → L2Space N) (k μ pExp ε C₂ T₃ t : ℝ) : ℝ :=
  C₂ * ε + (1 / 16 : ℝ) * ∫ s in T₃..t, nonlinWeightIntegral ut k μ pExp s

/-- Definitional unfolding of `auxFunctionalH`. -/
theorem auxFunctionalH_def {N : ℕ} (ut : ℝ → L2Space N) (k μ pExp ε C₂ T₃ t : ℝ) :
    auxFunctionalH ut k μ pExp ε C₂ T₃ t =
      C₂ * ε + (1 / 16 : ℝ) * ∫ s in T₃..t, nonlinWeightIntegral ut k μ pExp s := by
  rfl

/-- Evaluation of `auxFunctionalH` at the lower integration endpoint: `H(T₃) = C₂ ε`. -/
@[simp]
theorem auxFunctionalH_self {N : ℕ} (ut : ℝ → L2Space N) (k μ pExp ε C₂ T₃ : ℝ) :
    auxFunctionalH ut k μ pExp ε C₂ T₃ T₃ = C₂ * ε := by
  rw [auxFunctionalH_def, intervalIntegral.integral_same, mul_zero, add_zero]

/-- Lower bound `C₂ ε ≤ H(t)` for `k < 1`, `0 < T₃`, and `T₃ ≤ t`. -/
theorem auxFunctionalH_ge {N : ℕ} (ut : ℝ → L2Space N) {k μ pExp ε C₂ T₃ t : ℝ}
    (hk : k < 1) (hT3 : 0 < T₃) (ht : T₃ ≤ t) :
    C₂ * ε ≤ auxFunctionalH ut k μ pExp ε C₂ T₃ t := by
  rw [auxFunctionalH_def]
  have hint : 0 ≤ ∫ s in T₃..t, nonlinWeightIntegral ut k μ pExp s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      nonlinWeightIntegral_nonneg ut hk (hT3.trans_le hs.1)
  linarith

private lemma intervalIntegrable_nonlinWeightIntegral_range {N : ℕ} {k μ pExp R : ℝ}
    {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {T₃ a b : ℝ}
    (hT3 : T₃ ∈ timeInterval T) (ha : a ∈ timeInterval T) (hb : b ∈ timeInterval T) :
    IntervalIntegrable (nonlinWeightIntegral ut k μ pExp) volume (min T₃ (min a b))
      (max T₃ (max a b)) := by
  let M : ℝ := max T₃ (max a b)
  have hMT : M ∈ timeInterval T := mem_timeInterval.mpr
    ⟨(mem_timeInterval.mp hT3).1.trans (le_max_left _ _),
      max_lt (mem_timeInterval.mp hT3).2 (max_lt (mem_timeInterval.mp ha).2
        (mem_timeInterval.mp hb).2)⟩
  have hm1 : 1 ≤ min T₃ (min a b) :=
    le_min (mem_timeInterval.mp hT3).1
      (le_min (mem_timeInterval.mp ha).1 (mem_timeInterval.mp hb).1)
  refine (hsol.functionalV_add_mul_functionalU_eq hk hp hsupp hMT).1.mono_set ?_
  rw [uIcc_of_le ((min_le_left T₃ (min a b)).trans (le_max_left _ _)),
    uIcc_of_le (mem_timeInterval.mp hMT).1]
  exact fun s hs ↦ ⟨hm1.trans hs.1, hs.2⟩

/-- Local absolute continuity of `auxFunctionalH` on any compact subinterval `[a, b] ⊂ [1, T)`
when `T₃ ∈ [1, T)`. -/
theorem IsEnergySolution.absolutelyContinuousOnInterval_auxFunctionalH {N : ℕ}
    {k μ pExp R ε C₂ T₃ a b : ℝ} {f : H1Space N} {g : L2Space N} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) (hT3 : T₃ ∈ timeInterval T)
    (ha : a ∈ timeInterval T) (hb : b ∈ timeInterval T) :
    AbsolutelyContinuousOnInterval (auxFunctionalH ut k μ pExp ε C₂ T₃) a b := by
  let m : ℝ := min T₃ (min a b)
  let M : ℝ := max T₃ (max a b)
  have hmM : m ≤ M := (min_le_left _ _).trans (le_max_left _ _)
  have hAC_I := (intervalIntegrable_nonlinWeightIntegral_range hk hp hsol hsupp hT3 ha
    hb).absolutelyContinuousOnInterval_intervalIntegral'
    (by rw [uIcc_of_le hmM]; exact ⟨min_le_left _ _, le_max_left _ _⟩)
  have hsub : uIcc a b ⊆ uIcc m M := by
    rw [uIcc_of_le hmM]; intro s hs
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab] at hs
      exact ⟨(min_le_right _ _).trans ((min_le_left _ _).trans hs.1),
        hs.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · rw [uIcc_of_ge hba] at hs
      exact ⟨(min_le_right _ _).trans ((min_le_right _ _).trans hs.1),
        hs.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  exact (((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).add
    ((hAC_I.mono hsub).const_mul (1 / 16 : ℝ))).congr
    fun s _ ↦ (auxFunctionalH_def ut k μ pExp ε C₂ T₃ s).symm

/-- Almost-everywhere derivative of `auxFunctionalH`: for any `a, b, T₃ ∈ [1, T)`, for a.e.
`t ∈ Icc a b` with `t ∈ Ioo a b`, `auxFunctionalH` has derivative `(1 / 16) ∫ |u_t(x, t)|^p ψ`. -/
theorem IsEnergySolution.ae_hasDerivAt_auxFunctionalH {N : ℕ}
    {k μ pExp R ε C₂ T₃ a b : ℝ} {f : H1Space N} {g : L2Space N} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) (hT3 : T₃ ∈ timeInterval T)
    (ha : a ∈ timeInterval T) (hb : b ∈ timeInterval T) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ Ioo a b →
      HasDerivAt (auxFunctionalH ut k μ pExp ε C₂ T₃)
        ((1 / 16 : ℝ) * nonlinWeightIntegral ut k μ pExp t) t := by
  let m : ℝ := min T₃ (min a b)
  let M : ℝ := max T₃ (max a b)
  have hmM : m ≤ M := (min_le_left _ _).trans (le_max_left _ _)
  have hInt := intervalIntegrable_nonlinWeightIntegral_range hk hp hsol hsupp hT3 ha hb
  have hT3_mem : T₃ ∈ uIcc m M := by
    rw [uIcc_of_le hmM]; exact ⟨min_le_left _ _, le_max_left _ _⟩
  filter_upwards [(IntervalIntegrable.ae_hasDerivAt_integral hInt).filter_mono
    (ae_mono (Measure.restrict_le_self (s := Icc a b)))] with t ht ht_ioo
  have ht_mem : t ∈ uIcc m M := by
    rw [uIcc_of_le hmM]
    exact ⟨(min_le_right _ _).trans ((min_le_left _ _).trans ht_ioo.1.le),
      ht_ioo.2.le.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hfun : (fun s ↦ C₂ * ε + (1 / 16 : ℝ) * ∫ r in T₃..s, nonlinWeightIntegral ut k μ pExp r) =
      auxFunctionalH ut k μ pExp ε C₂ T₃ := funext (auxFunctionalH_def ut k μ pExp ε C₂ T₃)
  rw [← hfun]
  exact ((hasDerivAt_const t (C₂ * ε)).add
    ((ht ht_mem T₃ hT3_mem).const_mul (1 / 16 : ℝ))).congr_deriv (zero_add _)

/-! ### Nonnegativity of `𝓤(t)` on `[1, T)` and coupled differential inequalities -/

/-- Global nonnegativity `0 ≤ 𝓤(t)` on `[1, T)` for `1 ≤ N`, `k < 1`, `1 < p`, `0 ≤ ε`, and
nonnegative compactly supported Cauchy data `(f, g)`. -/
theorem IsEnergySolution.functionalU_nonneg {N : ℕ} (hN : 1 ≤ N)
    {k μ pExp R : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp) (hε : 0 ≤ ε)
    (hf_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value f x)
    (hg_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x)
    (hf_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      R < ‖x‖ → TauCeti.W1p.value f x = 0)
    (hg_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → g x = 0)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {t : ℝ} (ht : t ∈ timeInterval T) :
    0 ≤ functionalU u k μ t := by
  have ht1 : 1 ≤ t := (mem_timeInterval.mp ht).1
  have hC_nn := initDataConst_nonneg (μ := μ) hN hk hf_nonneg hg_nonneg hf_supp hg_supp
  let w : ℝ → ℝ := fun s ↦ s ^ μ / (besselWeight k μ s) ^ 2
  have hw_pos : ∀ s, 0 < s → 0 < w s := fun s hs ↦
    div_pos (Real.rpow_pos_of_pos hs μ) (pow_pos (besselWeight_pos hk hs) 2)
  have hw_deriv : ∀ s, 0 < s → HasDerivAt w (w s * dampingMultiplier k μ s) s := fun s hs ↦ by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).div
      ((differentiableAt_besselWeight (μ := μ) hk hs).hasDerivAt.pow 2)
      (pow_ne_zero 2 (besselWeight_ne_zero hk hs))).congr_deriv ?_
    rw [show s ^ (μ - 1) = s ^ μ * s⁻¹ by rw [Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv],
      dampingMultiplier_def]
    dsimp only [w, Pi.pow_apply]; norm_num; field_simp [hs.ne', besselWeight_ne_zero hk hs]
  let H : ℝ → ℝ := fun s ↦ w s * functionalU u k μ s
  have hH_deriv : ∀ s ∈ Icc (1 : ℝ) t, HasDerivWithinAt H (w s * ((∫ τ in (1 : ℝ)..s,
      nonlinWeightIntegral ut k μ pExp τ) + ε * initDataConst N k μ f g)) (Icc 1 t) s :=
    fun s hs ↦ ((hw_deriv s (zero_lt_one.trans_le hs.1)).hasDerivWithinAt.mul
      ((hsol.hasDerivWithinAt_functionalU_add_eq hk hp hsupp
        (Icc_subset_timeInterval ht hs)).mono (Icc_subset_timeInterval ht))).congr_deriv (by ring)
  have hH_mono : MonotoneOn H (Icc 1 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 t)
      (fun s hs ↦ (hH_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hH_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦
      mul_nonneg (hw_pos s (zero_lt_one.trans_le (interior_subset hs).1)).le
        (add_nonneg (intervalIntegral.integral_nonneg (interior_subset hs).1 fun τ hτ ↦
          nonlinWeightIntegral_nonneg ut hk (zero_lt_one.trans_le hτ.1)) (mul_nonneg hε hC_nn))
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (hw_pos 1 zero_lt_one).le
      (functionalU_one_nonneg hk hsol hε hf_nonneg)).trans
      (hH_mono (left_mem_Icc.mpr ht1) (right_mem_Icc.mpr ht1) ht1))
    (hw_pos t (pos_of_mem_timeInterval ht))

/-- Almost-everywhere `α`-shifted differential identity for `𝓥(t)`. -/
theorem IsEnergySolution.ae_hasDerivAt_functionalV_alpha_eq {N : ℕ} {k μ pExp R α : ℝ}
    {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N}
    {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {a b : ℝ}
    (ha : a ∈ timeInterval T) (hb : b ∈ timeInterval T) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ Ioo a b →
      HasDerivAt (functionalV ut k μ)
        (-(μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) *
            functionalV ut k μ t -
          ε * α * (deriv (besselWeight k μ) t / besselWeight k μ t) * initDataConst N k μ f g +
          (t ^ (-2 * k) + α * (deriv (besselWeight k μ) t / besselWeight k μ t) *
            (μ / t - deriv (besselWeight k μ) t / besselWeight k μ t)) * functionalU u k μ t +
          nonlinWeightIntegral ut k μ pExp t -
          α * (deriv (besselWeight k μ) t / besselWeight k μ t) *
            ∫ s in (1 : ℝ)..t, nonlinWeightIntegral ut k μ pExp s) t := by
  have hIoo_sub : Ioo a b ⊆ timeInterval T :=
    Ioo_subset_Icc_self.trans fun s hs ↦ mem_timeInterval.mpr
      ⟨(mem_timeInterval.mp ha).1.trans hs.1,
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) (mem_timeInterval.mp hb).2⟩
  filter_upwards [hsol.ae_hasDerivAt_functionalV_eq hk hp hsupp ha hb] with t hV ht_ioo
  refine (hV ht_ioo).congr_deriv ?_
  have heq := (hsol.functionalV_add_mul_functionalU_eq hk hp hsupp (hIoo_sub ht_ioo)).2
  linear_combination -(α * (deriv (besselWeight k μ) t / besselWeight k μ t)) * heq

/-- Large-time threshold construction: for `k < 1`, `μ : ℝ`, `α ∈ (1/7, 1/4)`, and any
`T₁ : ℝ`, there exist `T₂ ≥ T₁` and `T₃ > T₂` (independent of `ε, T, u, u_t`) satisfying all
asymptotic coefficient bounds for `t ≥ T₂` and `t ≥ T₃`. -/
theorem exists_blowUp_thresholds {k μ α : ℝ} (T₁ : ℝ) (hk : k < 1) (hα1 : 1 / 7 < α)
    (hα2 : α < 1 / 4) :
    ∃ T₂ : ℝ, T₁ ≤ T₂ ∧ ∃ T₃ : ℝ, T₂ < T₃ ∧
      (∀ t : ℝ, T₂ ≤ t → 0 < t →
        t ^ k * (deriv (besselWeight k μ) t / besselWeight k μ t) ≤ -1 / 2 ∧
        1 - 4 * α ≤ 1 + α * (t ^ k * (deriv (besselWeight k μ) t / besselWeight k μ t)) *
          (μ * t ^ (k - 1) - t ^ k * (deriv (besselWeight k μ) t / besselWeight k μ t))) ∧
      (∀ t : ℝ, T₃ ≤ t → 0 < t →
        0 ≤ t ^ k * (μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) ∧
        t ^ k * (μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) ≤
          2 * (1 + α) ∧
        t ^ k * (μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) ≤ 8 * α) := by
  let q : ℝ → ℝ := fun t ↦ t ^ k * (deriv (besselWeight k μ) t / besselWeight k μ t)
  let r : ℝ → ℝ := fun t ↦ t ^ (k - 1)
  have hq_lim : Tendsto q atTop (𝓝 (-1)) :=
    (tendsto_rpow_mul_deriv_div_besselWeight μ hk).congr fun t ↦ by dsimp only [q]; ring
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    simpa [r, neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hk)
  let b1 : ℝ → ℝ := fun t ↦ 1 + α * q t * (μ * r t - q t)
  have hb1_lim : Tendsto b1 atTop (𝓝 (1 - α)) := by
    simpa [b1, sub_eq_add_neg] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := α)).mul hq_lim).mul
        (((tendsto_const_nhds (x := μ)).mul hr_lim).sub hq_lim))
  let w : ℝ → ℝ := fun t ↦ μ * r t - (1 + α) * q t
  have hw_lim : Tendsto w atTop (𝓝 (1 + α)) := by
    simpa [w] using ((tendsto_const_nhds (x := μ)).mul hr_lim).sub
      ((tendsto_const_nhds (x := 1 + α)).mul hq_lim)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    ((hq_lim.eventually (ge_mem_nhds (by norm_num) : ∀ᶠ x : ℝ in 𝓝 (-1), x ≤ -1 / 2)).and
      (hb1_lim.eventually (le_mem_nhds (by linarith) : ∀ᶠ x : ℝ in 𝓝 (1 - α), 1 - 4 * α ≤ x)))
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp
    ((hw_lim.eventually (le_mem_nhds (by linarith) : ∀ᶠ x : ℝ in 𝓝 (1 + α), 0 ≤ x)).and
      ((hw_lim.eventually (ge_mem_nhds (by linarith) :
          ∀ᶠ x : ℝ in 𝓝 (1 + α), x ≤ 2 * (1 + α))).and
        (hw_lim.eventually (ge_mem_nhds (by linarith) : ∀ᶠ x : ℝ in 𝓝 (1 + α), x ≤ 8 * α))))
  refine ⟨max T₁ M₂, le_max_left _ _, max (max T₁ M₂ + 1) M₃,
    by linarith [le_max_left (max T₁ M₂ + 1) M₃],
    fun t ht _ ↦ hM₂ t ((le_max_right T₁ M₂).trans ht), fun t ht ht_pos ↦ ?_⟩
  have hw_eq : t ^ k * (μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) =
      w t := by
    have htkm1 : t ^ k * (μ / t) = μ * r t := by
      dsimp only [r]; rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_left_comm,
        ← Real.rpow_add ht_pos, ← sub_eq_add_neg]
    dsimp only [w, q]; linear_combination htkm1
  exact hw_eq ▸ hM₃ t ((le_max_right (max T₁ M₂ + 1) M₃).trans ht)

private lemma rpow_neg_two_mul_add_alpha_eq {k μ t α : ℝ} (ht_pos : 0 < t) :
    let q := t ^ k * (deriv (besselWeight k μ) t / besselWeight k μ t)
    t ^ (-2 * k) + α * (deriv (besselWeight k μ) t / besselWeight k μ t) *
        (μ / t - deriv (besselWeight k μ) t / besselWeight k μ t) =
      t ^ (-2 * k) * (1 + α * q * (μ * t ^ (k - 1) - q)) := by
  have htk : t ^ (-k) * t ^ k = 1 := by
    rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
  have ht2k : t ^ (-2 * k) = t ^ (-k) * t ^ (-k) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  have htkm1 : t ^ k * (μ / t) = μ * t ^ (k - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add ht_pos,
      ← sub_eq_add_neg]
  dsimp only; set d := deriv (besselWeight k μ) t / besselWeight k μ t
  calc t ^ (-2 * k) + α * d * (μ / t - d)
      = t ^ (-2 * k) + α * ((t ^ (-k) * t ^ k) * d) * ((t ^ (-k) * t ^ k) * (μ / t - d)) := by
          simp_rw [htk, one_mul]
    _ = t ^ (-2 * k) * (1 + α * (t ^ k * d) * (μ * t ^ (k - 1) - t ^ k * d)) := by
          rw [ht2k, ← htkm1]; ring

section Section4ODE

variable {N : ℕ} {k μ pExp R α ε : ℝ} {f : H1Space N} {g : L2Space N} {T : WithTop ℝ}
  {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
  (hN : 1 ≤ N) (hk : k < 1) (hp : 1 < pExp) (hε : 0 ≤ ε) (hα0 : 0 ≤ α)
  (hf_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ TauCeti.W1p.value f x)
  (hg_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x)
  (hf_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
    R < ‖x‖ → TauCeti.W1p.value f x = 0)
  (hg_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → g x = 0)
  (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
  (hsupp : HasCompactPropagation N k R T u) {T₂ : ℝ}
  (hbd2 : ∀ t : ℝ, T₂ ≤ t → 0 < t →
    t ^ k * (deriv (besselWeight k μ) t / besselWeight k μ t) ≤ -1 / 2 ∧
    1 - 4 * α ≤ 1 + α * (t ^ k * (deriv (besselWeight k μ) t / besselWeight k μ t)) *
      (μ * t ^ (k - 1) - t ^ k * (deriv (besselWeight k μ) t / besselWeight k μ t)))

include hN hk hp hε hα0 hf_nonneg hg_nonneg hf_supp hg_supp hsol hsupp hbd2 in
/-- Lower-bound differential inequality for `𝓥(t)` on `[T₂, T)` when `1 ≤ T₂` and `t ≥ T₂`
satisfies the large-time ratio bounds. -/
theorem IsEnergySolution.ae_hasDerivAt_functionalV_alpha_ge {a b : ℝ}
    (hT2_1 : 1 ≤ T₂) (hT2_a : T₂ ≤ a) (ha : a ∈ timeInterval T) (hb : b ∈ timeInterval T) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ Ioo a b →
      ∃ V' : ℝ, HasDerivAt (functionalV ut k μ) V' t ∧
        (ε * α * t ^ (-k) / 2) * initDataConst N k μ f g +
          (1 - 4 * α) * t ^ (-2 * k) * functionalU u k μ t +
          nonlinWeightIntegral ut k μ pExp t +
          (α * t ^ (-k) / 2) * ∫ s in (1 : ℝ)..t, nonlinWeightIntegral ut k μ pExp s ≤
        V' + (μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) *
          functionalV ut k μ t := by
  have hC_nn := initDataConst_nonneg (μ := μ) hN hk hf_nonneg hg_nonneg hf_supp hg_supp
  have hIoo_sub : Ioo a b ⊆ timeInterval T :=
    Ioo_subset_Icc_self.trans fun s hs ↦ mem_timeInterval.mpr
      ⟨(mem_timeInterval.mp ha).1.trans hs.1,
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) (mem_timeInterval.mp hb).2⟩
  filter_upwards [hsol.ae_hasDerivAt_functionalV_alpha_eq (α := α) hk hp hsupp ha hb] with
      t ht_d ht_ioo
  refine ⟨_, ht_d ht_ioo, ?_⟩
  have htT2 : T₂ ≤ t := hT2_a.trans ht_ioo.1.le
  have ht1 : 1 ≤ t := hT2_1.trans htT2
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  obtain ⟨hq_le, hb1_ge⟩ := hbd2 t htT2 ht_pos
  have htk : t ^ (-k) * t ^ k = 1 := by
    rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
  have hneg_q : (1 / 2 : ℝ) * t ^ (-k) ≤ -(deriv (besselWeight k μ) t / besselWeight k μ t) := by
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hq_le) (Real.rpow_nonneg ht_pos.le (-k))
    rw [← mul_neg, ← mul_assoc, htk, one_mul] at hmul; linarith
  have hterm1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hneg_q (mul_nonneg hε hα0)) hC_nn
  have hterm3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hneg_q hα0)
    (intervalIntegral.integral_nonneg ht1 fun s hs ↦
      nonlinWeightIntegral_nonneg ut hk (zero_lt_one.trans_le hs.1) :
      0 ≤ ∫ s in (1 : ℝ)..t, nonlinWeightIntegral ut k μ pExp s)
  have hterm2_coeff : (1 - 4 * α) * t ^ (-2 * k) ≤
      t ^ (-2 * k) + α * (deriv (besselWeight k μ) t / besselWeight k μ t) *
        (μ / t - deriv (besselWeight k μ) t / besselWeight k μ t) := by
    rw [rpow_neg_two_mul_add_alpha_eq ht_pos]
    linarith [mul_le_mul_of_nonneg_left hb1_ge (Real.rpow_nonneg ht_pos.le (-2 * k))]
  have hterm2 := mul_le_mul_of_nonneg_right hterm2_coeff
    (hsol.functionalU_nonneg hN hk hp hε hf_nonneg hg_nonneg hf_supp hg_supp hsupp
      (hIoo_sub ht_ioo))
  linarith

section AlphaLt

variable (hα1 : α < 1 / 4)

include hN hk hp hε hα0 hα1 hf_nonneg hg_nonneg hf_supp hg_supp hsol hsupp hbd2 in
/-- Simplified lower-bound differential inequality for `𝓥(t)` on `[T₂, T)` after dropping the
nonnegative `(1 - 4α) t^{-2k} 𝓤(t)` term (`α < 1 / 4`). -/
theorem IsEnergySolution.ae_hasDerivAt_functionalV_alpha_lower {a b : ℝ}
    (hT2_1 : 1 ≤ T₂) (hT2_a : T₂ ≤ a) (ha : a ∈ timeInterval T) (hb : b ∈ timeInterval T) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ Ioo a b →
      ∃ V' : ℝ, HasDerivAt (functionalV ut k μ) V' t ∧
        (ε * α * t ^ (-k) / 2) * initDataConst N k μ f g +
          nonlinWeightIntegral ut k μ pExp t +
          (α * t ^ (-k) / 2) * ∫ s in (1 : ℝ)..t, nonlinWeightIntegral ut k μ pExp s ≤
        V' + (μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) *
          functionalV ut k μ t := by
  have hIoo_sub : Ioo a b ⊆ timeInterval T :=
    Ioo_subset_Icc_self.trans fun s hs ↦ mem_timeInterval.mpr
      ⟨(mem_timeInterval.mp ha).1.trans hs.1,
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) (mem_timeInterval.mp hb).2⟩
  filter_upwards [hsol.ae_hasDerivAt_functionalV_alpha_ge hN hk hp hε hα0 hf_nonneg hg_nonneg
    hf_supp hg_supp hsupp hbd2 hT2_1 hT2_a ha hb] with t ht ht_ioo
  obtain ⟨V', hV', hineq⟩ := ht ht_ioo
  have hdrop : 0 ≤ (1 - 4 * α) * t ^ (-2 * k) * functionalU u k μ t :=
    mul_nonneg (mul_nonneg (by linarith)
      (Real.rpow_nonneg (pos_of_mem_timeInterval (hIoo_sub ht_ioo)).le (-2 * k)))
      (hsol.functionalU_nonneg hN hk hp hε hf_nonneg hg_nonneg hf_supp hg_supp hsupp
        (hIoo_sub ht_ioo))
  exact ⟨V', hV', by linarith⟩

section DiffH

variable {T₃ : ℝ}
  (hbd3 : ∀ t : ℝ, T₃ ≤ t → 0 < t →
    0 ≤ t ^ k * (μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) ∧
    t ^ k * (μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) ≤ 2 * (1 + α) ∧
    t ^ k * (μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) ≤ 8 * α)

include hN hk hp hε hα0 hα1 hf_nonneg hg_nonneg hf_supp hg_supp hsol hsupp hbd2 hbd3 in
/-- Differential inequality for `F(t) := 𝓥(t) - H(t)` on `[T₃, b] ⊂ [1, T)`. -/
theorem IsEnergySolution.ae_hasDerivAt_diff_functionalV_auxFunctionalH {C₂ b : ℝ}
    (hT2_1 : 1 ≤ T₂) (hT2_T3 : T₂ ≤ T₃) (hT3 : T₃ ∈ timeInterval T) (hb : b ∈ timeInterval T)
    (hC2 : C₂ ≤ α * initDataConst N k μ f g / (4 * (1 + α))) :
    ∀ᵐ t ∂(volume.restrict (Icc T₃ b)), t ∈ Ioo T₃ b →
      ∃ F' : ℝ, HasDerivAt (fun s ↦ functionalV ut k μ s -
          auxFunctionalH ut k μ pExp ε C₂ T₃ s) F' t ∧
        0 ≤ F' + (μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)) *
          (functionalV ut k μ t - auxFunctionalH ut k μ pExp ε C₂ T₃ t) := by
  have ht1 : 1 ≤ T₃ := (mem_timeInterval.mp hT3).1
  have hIoo_sub : Ioo T₃ b ⊆ timeInterval T :=
    Ioo_subset_Icc_self.trans fun s hs ↦ mem_timeInterval.mpr
      ⟨ht1.trans hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) (mem_timeInterval.mp hb).2⟩
  have hC_nn := initDataConst_nonneg (μ := μ) hN hk hf_nonneg hg_nonneg hf_supp hg_supp
  filter_upwards [hsol.ae_hasDerivAt_functionalV_alpha_lower hN hk hp hε hα0 hf_nonneg
      hg_nonneg hf_supp hg_supp hsupp hbd2 hα1 hT2_1 hT2_T3 hT3 hb,
    hsol.ae_hasDerivAt_auxFunctionalH hk hp hsupp hT3 hT3 hb] with t htV htH ht_ioo
  obtain ⟨V', hV', hineq⟩ := htV ht_ioo
  refine ⟨V' - (1 / 16 : ℝ) * nonlinWeightIntegral ut k μ pExp t, hV'.sub (htH ht_ioo), ?_⟩
  have htT3 : T₃ ≤ t := ht_ioo.1.le
  have ht_pos : 0 < t := pos_of_mem_timeInterval (hIoo_sub ht_ioo)
  obtain ⟨hw_nn, hw_le1, hw_le2⟩ := hbd3 t htT3 ht_pos
  have hint_mono : ∫ s in T₃..t, nonlinWeightIntegral ut k μ pExp s ≤
      ∫ s in (1 : ℝ)..t, nonlinWeightIntegral ut k μ pExp s :=
    intervalIntegral.integral_mono_interval ht1 htT3 le_rfl
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        nonlinWeightIntegral_nonneg ut hk (zero_lt_one.trans hs.1))
      (hsol.functionalV_add_mul_functionalU_eq hk hp hsupp (hIoo_sub ht_ioo)).1
  have hint_T3t_nn : 0 ≤ ∫ s in T₃..t, nonlinWeightIntegral ut k μ pExp s :=
    intervalIntegral.integral_nonneg htT3 fun s hs ↦
      nonlinWeightIntegral_nonneg ut hk (lt_of_lt_of_le (zero_lt_one.trans_le ht1) hs.1)
  have htk : t ^ (-k) * t ^ k = 1 := by
    rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
  set q := μ / t - (1 + α) * (deriv (besselWeight k μ) t / besselWeight k μ t)
  have hq_eq : q = t ^ (-k) * (t ^ k * q) := by rw [← mul_assoc, htk, one_mul]
  have hcond_T3 : 0 ≤ (α / 2) * initDataConst N k μ f g - C₂ * (t ^ k * q) := by
    have h1 := mul_le_mul_of_nonneg_left hw_le1
      (by positivity : 0 ≤ α * initDataConst N k μ f g / (4 * (1 + α)))
    have h2 := mul_le_mul_of_nonneg_right hC2 hw_nn
    have h3 : (α * initDataConst N k μ f g / (4 * (1 + α))) * (2 * (1 + α)) =
        (α / 2) * initDataConst N k μ f g := by field_simp [(by linarith : 1 + α ≠ 0)]; ring
    linarith
  have hmul_int := mul_le_mul_of_nonneg_left hint_mono
    (div_nonneg (mul_nonneg hα0 (Real.rpow_nonneg ht_pos.le (-k))) zero_le_two)
  have hG2_bis6 : (15 / 16 : ℝ) * nonlinWeightIntegral ut k μ pExp t +
      (α / 2 - (1 / 16 : ℝ) * (t ^ k * q)) * t ^ (-k) *
        (∫ s in T₃..t, nonlinWeightIntegral ut k μ pExp s) +
      ((α / 2) * initDataConst N k μ f g - C₂ * (t ^ k * q)) * ε * t ^ (-k) ≤
      (V' - (1 / 16 : ℝ) * nonlinWeightIntegral ut k μ pExp t) +
        q * (functionalV ut k μ t - auxFunctionalH ut k μ pExp ε C₂ T₃ t) := by
    have hrew : (15 / 16 : ℝ) * nonlinWeightIntegral ut k μ pExp t +
        (α / 2 - (1 / 16 : ℝ) * (t ^ k * q)) * t ^ (-k) *
          (∫ s in T₃..t, nonlinWeightIntegral ut k μ pExp s) +
        ((α / 2) * initDataConst N k μ f g - C₂ * (t ^ k * q)) * ε * t ^ (-k) =
        (ε * α * t ^ (-k) / 2) * initDataConst N k μ f g + nonlinWeightIntegral ut k μ pExp t +
          (α * t ^ (-k) / 2) * (∫ s in T₃..t, nonlinWeightIntegral ut k μ pExp s) -
          (1 / 16 : ℝ) * nonlinWeightIntegral ut k μ pExp t - (t ^ (-k) * (t ^ k * q)) *
            (C₂ * ε + (1 / 16 : ℝ) * ∫ s in T₃..t, nonlinWeightIntegral ut k μ pExp s) := by ring
    rw [← hq_eq] at hrew
    rw [auxFunctionalH_def]; linarith
  have h1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 16)
    (nonlinWeightIntegral_nonneg ut (μ := μ) (pExp := pExp) hk ht_pos)
  have h2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ α / 2 - (1 / 16 : ℝ) * (t ^ k * q))
    (Real.rpow_nonneg ht_pos.le (-k))) hint_T3t_nn
  have h3 := mul_nonneg (mul_nonneg hcond_T3 hε) (Real.rpow_nonneg ht_pos.le (-k))
  linarith

private lemma ae_uIoc_of_ae_restrict_Icc {a b : ℝ} (hab : a ≤ b) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ Ioo a b → P t) :
    ∀ᵐ t, t ∈ uIoc a b → P t := by
  have hne : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h, hne] with t ht htb ht_u
  rw [uIoc_of_le hab] at ht_u
  exact ht ⟨ht_u.1.le, ht_u.2⟩ ⟨ht_u.1, lt_of_le_of_ne ht_u.2 htb⟩

private lemma hasDerivAt_integratingFactor {k μ α s : ℝ} (hk : k < 1) (hs : 0 < s) :
    HasDerivAt (fun r ↦ r ^ μ / (besselWeight k μ r) ^ (1 + α))
      ((s ^ μ / (besselWeight k μ s) ^ (1 + α)) *
        (μ / s - (1 + α) * (deriv (besselWeight k μ) s / besselWeight k μ s))) s := by
  have hρ_pos := besselWeight_pos (μ := μ) hk hs
  have hρpow_pos : 0 < (besselWeight k μ s) ^ (1 + α) := Real.rpow_pos_of_pos hρ_pos _
  have hden := (Real.hasDerivAt_rpow_const (p := 1 + α) (Or.inl hρ_pos.ne')).comp s
    (differentiableAt_besselWeight hk hs).hasDerivAt
  refine ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).div hden hρpow_pos.ne').congr_deriv ?_
  rw [show s ^ (μ - 1) = s ^ μ * s⁻¹ by rw [Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv],
    show (besselWeight k μ s) ^ (1 + α - 1) =
      (besselWeight k μ s) ^ (1 + α) * (besselWeight k μ s)⁻¹ by
      rw [Real.rpow_sub hρ_pos, Real.rpow_one, div_eq_mul_inv]]
  dsimp only [Function.comp_def]
  field_simp [hs.ne', hρ_pos.ne', hρpow_pos.ne']

include hN hk hp hε hα0 hα1 hf_nonneg hg_nonneg hf_supp hg_supp hsol hsupp hbd2 hbd3 in
/-- Weighted monotonicity estimate:
`(T₃^μ ρ(t)^{1+α}) / (t^μ ρ(T₃)^{1+α}) * (𝓥(T₃) - H(T₃)) ≤ 𝓥(t) - H(t)` for `T₃ ≤ t < T`. -/
theorem IsEnergySolution.rpow_mul_diff_functionalV_auxFunctionalH_le {C₂ t : ℝ}
    (hT2_1 : 1 ≤ T₂) (hT2_T3 : T₂ ≤ T₃) (hT3 : T₃ ∈ timeInterval T) (ht : t ∈ timeInterval T)
    (hT3t : T₃ ≤ t) (hC2 : C₂ ≤ α * initDataConst N k μ f g / (4 * (1 + α))) :
    (functionalV ut k μ T₃ - auxFunctionalH ut k μ pExp ε C₂ T₃ T₃) *
        (T₃ ^ μ * (besselWeight k μ t) ^ (1 + α) / (t ^ μ * (besselWeight k μ T₃) ^ (1 + α))) ≤
      functionalV ut k μ t - auxFunctionalH ut k μ pExp ε C₂ T₃ t := by
  let w : ℝ → ℝ := fun s ↦ s ^ μ / (besselWeight k μ s) ^ (1 + α)
  let F : ℝ → ℝ := fun s ↦ functionalV ut k μ s - auxFunctionalH ut k μ pExp ε C₂ T₃ s
  have hw_cont : ContinuousOn w (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').div
      ((continuousOn_besselWeight_Ioi hk).rpow_const fun s hs ↦
        Or.inl (besselWeight_ne_zero hk (mem_Ioi.mp hs)))
      fun s hs ↦ (Real.rpow_pos_of_pos (besselWeight_pos hk (mem_Ioi.mp hs)) _).ne'
  have hw'_cont : ContinuousOn (fun s ↦ w s * (μ / s - (1 + α) *
      (deriv (besselWeight k μ) s / besselWeight k μ s))) (Ioi 0) :=
    hw_cont.mul ((continuousOn_const.div continuousOn_id fun s hs ↦ (mem_Ioi.mp hs).ne').sub
      (continuousOn_const.mul ((continuousOn_deriv_besselWeight_Ioi hk).div
        (continuousOn_besselWeight_Ioi hk) fun s hs ↦ besselWeight_ne_zero hk (mem_Ioi.mp hs))))
  have hw_ac : AbsolutelyContinuousOnInterval w T₃ t := by
    have hsub : Icc T₃ t ⊆ Ioi 0 := fun s hs ↦ (pos_of_mem_timeInterval hT3).trans_le hs.1
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (by rw [uIcc_of_le hT3t]; exact hw_cont.mono hsub) countable_empty
      (fun s hs ↦ hasDerivAt_integratingFactor hk ((pos_of_mem_timeInterval hT3).trans
        (by rw [min_eq_left hT3t, max_eq_right hT3t, sdiff_empty] at hs; exact hs.1)))
      ((hw'_cont.mono hsub).intervalIntegrable_of_Icc hT3t)
  have hG_ac : AbsolutelyContinuousOnInterval (fun s ↦ w s * F s) T₃ t :=
    hw_ac.mul ((hsol.absolutelyContinuousOnInterval_functionalV hk hp hsupp hT3 ht).sub
      (hsol.absolutelyContinuousOnInterval_auxFunctionalH hk hp hsupp hT3 hT3 ht))
  have hG_ae_all : ∀ᵐ s ∂(volume.restrict (Icc T₃ t)), s ∈ Ioo T₃ t →
      ∃ G' : ℝ, HasDerivAt (fun r ↦ w r * F r) G' s ∧ 0 ≤ G' := by
    filter_upwards [hsol.ae_hasDerivAt_diff_functionalV_auxFunctionalH hN hk hp hε hα0
        hf_nonneg hg_nonneg hf_supp hg_supp hsupp hbd2 hα1 hbd3 hT2_1 hT2_T3 hT3 ht hC2] with
      s hs hs_ioo
    obtain ⟨F', hF', hnn⟩ := hs hs_ioo
    have hs_pos : 0 < s := (pos_of_mem_timeInterval hT3).trans hs_ioo.1
    refine ⟨w s * (F' + (μ / s - (1 + α) *
        (deriv (besselWeight k μ) s / besselWeight k μ s)) * F s),
      ((hasDerivAt_integratingFactor hk hs_pos).mul hF').congr_deriv (by
        change w s * (μ / s - (1 + α) * (deriv (besselWeight k μ) s / besselWeight k μ s)) *
          F s + w s * F' = _
        ring),
      mul_nonneg (div_pos (Real.rpow_pos_of_pos hs_pos μ)
        (Real.rpow_pos_of_pos (besselWeight_pos hk hs_pos) _)).le hnn⟩
  let G' : ℝ → ℝ := fun s ↦ deriv (fun r ↦ w r * F r) s
  have hG_deriv : ∀ᵐ s, s ∈ uIoc T₃ t → HasDerivAt (fun r ↦ w r * F r) (G' s) s :=
    ae_uIoc_of_ae_restrict_Icc hT3t (hG_ae_all.mono fun _ hs hs_ioo ↦
      let ⟨_, hd, _⟩ := hs hs_ioo; by dsimp only [G']; rw [hd.deriv]; exact hd)
  have hmono : 0 ≤ w t * F t - w T₃ * F T₃ := by
    rw [← hG_ac.integral_eq_sub_of_ae_hasDerivAt hG_deriv, intervalIntegral.integral_of_le hT3t]
    refine integral_nonneg_of_ae ((?_: (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc T₃ t)] G').filter_mono
      (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hG_ae_all,
      (by simp [ae_iff, measure_singleton] : ∀ᵐ s : ℝ, s ≠ T₃),
      (by simp [ae_iff, measure_singleton] : ∀ᵐ s : ℝ, s ≠ t)] with s hs h1 h2 hmem
    obtain ⟨_, hd, hnn⟩ := hs hmem ⟨lt_of_le_of_ne hmem.1 h1.symm, lt_of_le_of_ne hmem.2 h2⟩
    simpa [G', hd.deriv] using hnn
  have hwt_pos : 0 < w t := div_pos (Real.rpow_pos_of_pos (pos_of_mem_timeInterval ht) μ)
    (Real.rpow_pos_of_pos (besselWeight_pos hk (pos_of_mem_timeInterval ht)) _)
  have hdiv := div_le_div_of_nonneg_right (show w T₃ * F T₃ ≤ w t * F t by linarith) hwt_pos.le
  rw [mul_div_cancel_left₀ _ hwt_pos.ne'] at hdiv
  refine le_trans (le_of_eq ?_) (by simpa only [div_mul_eq_mul_div] using hdiv)
  dsimp only [w, F]
  field_simp [(Real.rpow_pos_of_pos (pos_of_mem_timeInterval ht) μ).ne',
    (Real.rpow_pos_of_pos (besselWeight_pos hk (pos_of_mem_timeInterval ht)) (1 + α)).ne',
    (Real.rpow_pos_of_pos (besselWeight_pos hk (pos_of_mem_timeInterval hT3)) (1 + α)).ne']

include hN hk hp hε hα0 hα1 hf_nonneg hg_nonneg hf_supp hg_supp hsol hsupp hbd2 hbd3 in
/-- Pointwise comparison `H(t) ≤ 𝓥(t)` for all `t ∈ [1, T)` with `T₃ ≤ t`. -/
theorem IsEnergySolution.auxFunctionalH_le_functionalV {C_V C₂ T₁ t : ℝ}
    (hT1 : 1 ≤ T₁) (hT1_T2 : T₁ ≤ T₂) (hT2_T3 : T₂ ≤ T₃)
    (hT3 : T₃ ∈ timeInterval T) (ht : t ∈ timeInterval T) (hT3t : T₃ ≤ t)
    (hCV : ∀ s ∈ timeInterval T, T₁ ≤ s → C_V * ε ≤ functionalV ut k μ s)
    (hC2_CV : C₂ ≤ C_V) (hC2 : C₂ ≤ α * initDataConst N k μ f g / (4 * (1 + α))) :
    auxFunctionalH ut k μ pExp ε C₂ T₃ t ≤ functionalV ut k μ t := by
  have hF_le := hsol.rpow_mul_diff_functionalV_auxFunctionalH_le hN hk hp hε hα0 hf_nonneg
    hg_nonneg hf_supp hg_supp hsupp hbd2 hα1 hbd3 (hT1.trans hT1_T2) hT2_T3 hT3 ht hT3t hC2
  have hFT3_nn : 0 ≤ functionalV ut k μ T₃ - auxFunctionalH ut k μ pExp ε C₂ T₃ T₃ := by
    rw [auxFunctionalH_self]
    linarith [hCV T₃ hT3 (hT1_T2.trans hT2_T3), mul_le_mul_of_nonneg_right hC2_CV hε]
  have hfac_nn : 0 ≤ T₃ ^ μ * (besselWeight k μ t) ^ (1 + α) /
      (t ^ μ * (besselWeight k μ T₃) ^ (1 + α)) :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (pos_of_mem_timeInterval hT3).le _)
      (Real.rpow_nonneg (besselWeight_pos hk (pos_of_mem_timeInterval ht)).le _))
      (mul_nonneg (Real.rpow_nonneg (pos_of_mem_timeInterval ht).le _)
        (Real.rpow_nonneg (besselWeight_pos hk (pos_of_mem_timeInterval hT3)).le _))
  linarith [mul_nonneg hFT3_nn hfac_nn, hF_le]

end DiffH

end AlphaLt

end Section4ODE

/-! ### Hölder inequality and nonlinear ODI -/

/-- Hölder's inequality for `𝓥(t)`: when `1 < p`, `k < 1`, `0 < t`, `u_t(t)` vanishes a.e.
outside `closedBall 0 (φ_k(t) + R)`, `|u_t(t)|^p ψ(·, t)` is integrable, and `0 ≤ 𝓥(t)`,
`𝓥(t)^p ≤ (∫ |u_t|^p ψ) * (∫_{|x| ≤ φ_k(t) + R} ψ)^{p - 1}`. -/
theorem functionalV_rpow_le_nonlinWeightIntegral_mul {N : ℕ} {k μ pExp R : ℝ}
    (hk : k < 1) (hp : 1 < pExp) {t : ℝ} (ht : 0 < t) {ut : ℝ → L2Space N}
    (hut_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      scaleFun k t + R < ‖x‖ → ut t x = 0)
    (hut_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      |ut t x| ^ pExp * spaceTimeWeight N k μ (x, t)))
    (hV_nonneg : 0 ≤ functionalV ut k μ t) :
    (functionalV ut k μ t) ^ pExp ≤
      nonlinWeightIntegral ut k μ pExp t *
        (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k t + R),
          spaceTimeWeight N k μ (x, t)) ^ (pExp - 1) := by
  let K : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 (scaleFun k t + R)
  let μK : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict K
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ spaceTimeWeight N k μ (x, t)
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ spaceTimeWeight_nonneg hk ht
  have hψ_cont : Continuous ψ := by
    have hfn : ψ = fun x ↦ spatialWeight N x * besselWeight k μ t := by
      ext x; dsimp only [ψ]; rw [spaceTimeWeight_def]
    exact hfn ▸ (continuous_spatialWeight N).mul continuous_const
  let q : ℝ := Real.conjExponent pExp
  have hpq : pExp.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ |ut t x| * (ψ x) ^ (1 / pExp)
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (ψ x) ^ (1 - 1 / pExp)
  have hf_meas : AEStronglyMeasurable f μK :=
    ((Lp.memLp (ut t)).aestronglyMeasurable.mono_measure Measure.restrict_le_self).norm.mul
      (hψ_cont.rpow_const fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g μK :=
    (hψ_cont.rpow_const fun _ ↦
      Or.inr (sub_nonneg.mpr (div_le_self zero_le_one hp.le))).aestronglyMeasurable
  have hf_pow_eq : (fun x ↦ f x ^ pExp) = fun x ↦ |ut t x| ^ pExp * ψ x := by
    ext x; dsimp only [f]; rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (hψ_nn x) _),
      ← Real.rpow_mul (hψ_nn x), one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  have hg_pow_eq : (fun x ↦ g x ^ q) = ψ := by
    ext x; dsimp only [g]; rw [← Real.rpow_mul (hψ_nn x), one_div, hpq.one_sub_inv,
      inv_mul_cancel₀ hpq.symm.ne_zero, Real.rpow_one]
  have hf_memLp : MemLp f (ENNReal.ofReal pExp) μK := by
    rw [← integrable_norm_rpow_iff hf_meas (by simp [hpq.pos]) (by simp),
      ENNReal.toReal_ofReal hpq.nonneg]
    refine hut_int.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_closedBall
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hψ_nn x) _))]
    exact congrFun hf_pow_eq x |>.symm
  have hg_memLp : MemLp g (ENNReal.ofReal q) μK := by
    rw [← integrable_norm_rpow_iff hg_meas (by simp [hpq.symm.pos]) (by simp),
      ENNReal.toReal_ofReal hpq.symm.nonneg]
    refine (integrableOn_spaceTimeWeight_rpow (N := N) k μ t 1
      (scaleFun k t + R)).congr_fun (fun x _ ↦ ?_) measurableSet_closedBall
    dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg (hψ_nn x) _), Real.rpow_one]
    exact (congrFun hg_pow_eq x).symm
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hψ_nn x) _))
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hψ_nn x) _) hf_memLp hg_memLp
  rw [show (fun x ↦ f x * g x) = fun x ↦ |ut t x| * ψ x from funext fun x ↦ by
      dsimp only [f, g]; rw [mul_assoc,
        ← Real.rpow_add' (hψ_nn x) (by ring_nf; exact one_ne_zero), add_sub_cancel, Real.rpow_one],
    hf_pow_eq, hg_pow_eq] at hholder
  have hV_eq_set : functionalV ut k μ t = ∫ x in K, ut t x * ψ x := by
    rw [functionalV_def, ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (hut_supp.mono fun x hx ↦ ?_)
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · dsimp only
      rw [indicator_of_notMem hxK, hx (by simpa [K, mem_closedBall_zero_iff, not_le] using hxK),
        zero_mul]
  have hV_abs_le : functionalV ut k μ t ≤ ∫ x in K, |ut t x| * ψ x := by
    rw [hV_eq_set]
    calc ∫ x in K, ut t x * ψ x ≤ ‖∫ x in K, ut t x * ψ x‖ := le_abs_self _
      _ ≤ ∫ x in K, ‖ut t x * ψ x‖ := norm_integral_le_integral_norm _
      _ = ∫ x in K, |ut t x| * ψ x := integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn x)])
  have hnonlin_le : ∫ x in K, |ut t x| ^ pExp * ψ x ≤ nonlinWeightIntegral ut k μ pExp t := by
    rw [nonlinWeightIntegral_def]
    exact setIntegral_le_integral hut_int (Eventually.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hψ_nn x))
  have hV_prod_le : functionalV ut k μ t ≤
      (nonlinWeightIntegral ut k μ pExp t) ^ (1 / pExp) * (∫ x in K, ψ x) ^ (1 / q) :=
    hV_abs_le.trans (hholder.trans (mul_le_mul (Real.rpow_le_rpow
        (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hψ_nn x))
        hnonlin_le (by positivity)) le_rfl
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ hψ_nn _) _)
      (Real.rpow_nonneg (nonlinWeightIntegral_nonneg ut hk ht) _)))
  have hrpow := Real.rpow_le_rpow hV_nonneg hV_prod_le hpq.nonneg
  have hnonlin_nn := nonlinWeightIntegral_nonneg ut (μ := μ) (pExp := pExp) hk ht
  have hK_nn : 0 ≤ ∫ x in K, ψ x := setIntegral_nonneg measurableSet_closedBall fun x _ ↦ hψ_nn x
  rwa [Real.mul_rpow (Real.rpow_nonneg hnonlin_nn _) (Real.rpow_nonneg hK_nn _),
    ← Real.rpow_mul hnonlin_nn, ← Real.rpow_mul hK_nn, one_div_mul_cancel hpq.ne_zero,
    Real.rpow_one, one_div_mul_eq_div, hpq.div_conj_eq_sub_one] at hrpow

/-- Combined Hölder and weight-integral ODI estimate:
for `1 ≤ N`, `0 ≤ k < 1`, `1 < p`, `0 ≤ R`, and any `μ : ℝ`, there exists `c₁ > 0`
(independent of `ε, T, u, u_t`) such that whenever `1 ≤ t`, `u_t(t)` vanishes a.e. outside
`closedBall 0 (φ_k(t) + R)`, `|u_t(t)|^p ψ(·, t)` is integrable, and `0 ≤ H ≤ 𝓥(t)`,
`c₁ * H^p * t^{-odiTimeExponent N k μ p} ≤ (1 / 16) ∫ |u_t(x, t)|^p ψ(x, t) dx`. -/
theorem exists_nonlinWeightIntegral_odi_const {N : ℕ} (hN : 1 ≤ N) {k μ pExp R : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hp1 : 1 < pExp) (hR : 0 ≤ R) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (ut : ℝ → L2Space N) (t : ℝ), 1 ≤ t →
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
        scaleFun k t + R < ‖x‖ → ut t x = 0) →
      Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
        |ut t x| ^ pExp * spaceTimeWeight N k μ (x, t)) →
      ∀ H : ℝ, 0 ≤ H → H ≤ functionalV ut k μ t →
        c₁ * H ^ pExp * t ^ (-odiTimeExponent N k μ pExp) ≤
          (1 / 16 : ℝ) * nonlinWeightIntegral ut k μ pExp t := by
  obtain ⟨C_ψ, hCψ_pos, hψ_le⟩ :=
    exists_integral_closedBall_spaceTimeWeight_le hN (μ := μ) hk1 hR
  obtain ⟨C₁, hC1_pos, hρ_bd⟩ := exists_besselWeight_bounds (μ := μ) hk1
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  let e : ℝ := ((N : ℝ) - 1) / 2
  have he_nn : 0 ≤ e :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hN : (1 : ℝ) ≤ N)) zero_le_two
  let M : ℝ := C_ψ * C₁ * (2 / (1 - k)) ^ e
  have hM_pos : 0 < M := by positivity
  let c₁ : ℝ := (16 * M ^ (pExp - 1))⁻¹
  refine ⟨c₁, by positivity, fun ut t ht1 hut_supp hut_int H hH_nn hHV ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hI_pos := setIntegral_closedBall_spaceTimeWeight_pos hN (μ := μ) hk1 ht_pos hR
  have hρ_exp : besselWeight k μ t * Real.exp (scaleFun k t) ≤ C₁ * t ^ ((k + μ) / 2) := by
    have hmul := mul_le_mul_of_nonneg_right (hρ_bd t ht1).2 (Real.exp_pos (scaleFun k t)).le
    rwa [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  have hsc_pow : (1 + scaleFun k t) ^ e ≤ (2 / (1 - k)) ^ e * t ^ ((1 - k) * e) := by
    have hsc_1 : 1 + scaleFun k t ≤ (2 / (1 - k)) * t ^ (1 - k) := by
      have h1 := one_le_scaleFun hk0 hk1 ht1
      rw [scaleFun_def] at h1 ⊢
      rw [show (2 / (1 - k)) * t ^ (1 - k) = 2 * (t ^ (1 - k) / (1 - k)) by ring]; linarith
    exact (Real.rpow_le_rpow (by linarith [scaleFun_pos hk1 ht_pos]) hsc_1 he_nn).trans_eq (by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le])
  let I : ℝ := ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k t + R),
    spaceTimeWeight N k μ (x, t)
  have hI_le : I ≤ M * t ^ (((1 - k) * ((N : ℝ) - 1) + k + μ) / 2) := by
    have hsc_e_nn : 0 ≤ (1 + scaleFun k t) ^ e :=
      Real.rpow_nonneg (by linarith [scaleFun_pos hk1 ht_pos]) e
    calc I ≤ C_ψ * besselWeight k μ t * Real.exp (scaleFun k t) * (1 + scaleFun k t) ^ e :=
          hψ_le t ht_pos
      _ = C_ψ * (besselWeight k μ t * Real.exp (scaleFun k t)) * (1 + scaleFun k t) ^ e := by ring
      _ ≤ C_ψ * (C₁ * t ^ ((k + μ) / 2)) * ((2 / (1 - k)) ^ e * t ^ ((1 - k) * e)) := by gcongr
      _ = M * t ^ (((1 - k) * ((N : ℝ) - 1) + k + μ) / 2) := by
          rw [show C_ψ * (C₁ * t ^ ((k + μ) / 2)) * ((2 / (1 - k)) ^ e * t ^ ((1 - k) * e)) =
            M * (t ^ ((k + μ) / 2) * t ^ ((1 - k) * e)) by dsimp only [M]; ring,
            ← Real.rpow_add ht_pos]; congr 2; dsimp only [e]; ring
  have hI_pow_le : I ^ (pExp - 1) ≤ M ^ (pExp - 1) * t ^ odiTimeExponent N k μ pExp :=
    (Real.rpow_le_rpow hI_pos.le hI_le (sub_pos.mpr hp1).le).trans_eq (by
      rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, odiTimeExponent_def]; congr 2; ring)
  have hHp_le : H ^ pExp ≤ nonlinWeightIntegral ut k μ pExp t *
      (M ^ (pExp - 1) * t ^ odiTimeExponent N k μ pExp) :=
    (Real.rpow_le_rpow hH_nn hHV (zero_lt_one.trans hp1).le).trans
      ((functionalV_rpow_le_nonlinWeightIntegral_mul hk1 hp1 ht_pos hut_supp hut_int
        (hH_nn.trans hHV)).trans (mul_le_mul_of_nonneg_left hI_pow_le
          (nonlinWeightIntegral_nonneg ut hk1 ht_pos)))
  have hdiv := div_le_div_of_nonneg_right hHp_le
    (by positivity : 0 < 16 * M ^ (pExp - 1) * t ^ odiTimeExponent N k μ pExp).le
  rwa [show H ^ pExp / (16 * M ^ (pExp - 1) * t ^ odiTimeExponent N k μ pExp) =
      c₁ * H ^ pExp * t ^ (-odiTimeExponent N k μ pExp) by
      dsimp only [c₁]; rw [Real.rpow_neg ht_pos.le]; ring,
    show nonlinWeightIntegral ut k μ pExp t * (M ^ (pExp - 1) * t ^ odiTimeExponent N k μ pExp) /
        (16 * M ^ (pExp - 1) * t ^ odiTimeExponent N k μ pExp) =
      (1 / 16 : ℝ) * nonlinWeightIntegral ut k μ pExp t by
      field_simp [(Real.rpow_pos_of_pos hM_pos _).ne',
        (Real.rpow_pos_of_pos ht_pos (odiTimeExponent N k μ pExp)).ne']] at hdiv

section MainTheorem

variable {N : ℕ} (hN : 1 ≤ N) {k μ pExp R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
  (hμ : 0 < μ) (hp1 : 1 < pExp) (hpE : pExp ≤ criticalExp N k μ) (hR : 0 < R)
  {f : H1Space N} {g : L2Space N}
  (hf_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ TauCeti.W1p.value f x)
  (hg_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x)
  (hf_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
    R < ‖x‖ → TauCeti.W1p.value f x = 0)
  (hg_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → g x = 0)
  (hfg : f ≠ 0 ∨ g ≠ 0)

include hN hk0 hk1 hμ hp1 hpE hR hf_nonneg hg_nonneg hf_supp hg_supp hfg in
/-- **Main blow-up and lifespan bound**:
For `1 ≤ N`, `0 ≤ k < 1`, `0 < μ`, `1 < p ≤ p_E(N, k, μ)`, `0 < R`, and nontrivial nonnegative
Cauchy data `(f, g) ∈ H¹(ℝ^N) × L²(ℝ^N)` supported in `closedBall 0 R`, there exist `ε₀ > 0` and
`C > 0` such that every energy solution `(u, u_t)` on `[1, T)` with finite-speed propagation in
`closedBall 0 (φ_k(t) + R)` and data scale `0 < ε ≤ ε₀` satisfies
`T ≤ lifespanBound k μ N p C ε`. -/
theorem blowUp_lifespan_bound :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N},
        IsEnergySolution N k μ pExp f g ε T u ut →
        HasCompactPropagation N k R T u →
        T ≤ ((lifespanBound k μ N pExp C ε : ℝ) : WithTop ℝ) := by
  let α : ℝ := 1 / 5
  obtain ⟨T₁, hT1_gt, C_V, hCV_pos, hCV_bd⟩ :=
    IsEnergySolution.exists_functionalV_lowerBound hN hk0 hk1 hμ hp1 hf_nonneg hg_nonneg
      hf_supp hg_supp hfg
  obtain ⟨T₂, hT1_T2, T₃, hT2_T3, hbd2, hbd3⟩ :=
    exists_blowUp_thresholds T₁ hk1 (by norm_num [α] : 1 / 7 < α) (by norm_num [α] : α < 1 / 4)
  have hT1_1 : 1 ≤ T₁ := by linarith
  have hT3_gt1 : 1 < T₃ := by linarith
  have hCfg_pos := initDataConst_pos (μ := μ) hN hk1 hf_nonneg hg_nonneg hf_supp hg_supp hfg
  let C₂ : ℝ := min (α * initDataConst N k μ f g / (4 * (1 + α))) C_V
  have hC2_pos : 0 < C₂ := lt_min (by positivity) hCV_pos
  obtain ⟨c₁, hc1_pos, h_odi_pt⟩ :=
    exists_nonlinWeightIntegral_odi_const hN (μ := μ) hk0 hk1 hp1 hR.le
  obtain ⟨ε₀, hε₀_pos, C, hC_pos, hodi_bound⟩ :=
    exists_lifespanBound_le_of_ae_odi hN hk0 hk1 hμ hp1 hpE hT3_gt1 hC2_pos hc1_pos
  refine ⟨ε₀, hε₀_pos, C, hC_pos, fun {ε} hε hε₀ {T u ut} hsol hsupp ↦ ?_⟩
  let H : ℝ → ℝ := auxFunctionalH ut k μ pExp ε C₂ T₃
  refine hodi_bound (H := H) (H' := fun t ↦ (1 / 16 : ℝ) * nonlinWeightIntegral ut k μ pExp t)
    hε hε₀ (fun b hT3b hbT ↦ hsol.absolutelyContinuousOnInterval_auxFunctionalH hk1 hp1 hsupp
      (mem_timeInterval.mpr ⟨hT3_gt1.le, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hT3b) hbT⟩)
      (mem_timeInterval.mpr ⟨hT3_gt1.le, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hT3b) hbT⟩)
      (mem_timeInterval.mpr ⟨hT3_gt1.le.trans hT3b, hbT⟩))
    (fun t hT3t _ ↦ auxFunctionalH_ge ut hk1 (zero_lt_one.trans hT3_gt1) hT3t) fun b hT3b hbT ↦ ?_
  have hT3_mem : T₃ ∈ timeInterval T :=
    mem_timeInterval.mpr ⟨hT3_gt1.le, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hT3b) hbT⟩
  have hb_mem : b ∈ timeInterval T := mem_timeInterval.mpr ⟨hT3_gt1.le.trans hT3b, hbT⟩
  obtain ⟨utJoint, _, hut_ae, _, hweak⟩ := hsol.exists_utJoint
  have hfubini := HasCompactPropagation.nonlin_mul_weight_fubini hp1 hk1 hut_ae
    (fun s hs ↦ hsupp.ut_ae_eq_zero hsol hs) hT3_gt1.le hT3b hbT
    (IsEnergySolution.integrableOn_utJoint_rpow hweak (isCompact_closedBall 0 (scaleFun k b + R))
      hT3_gt1.le hT3b hbT) (continuous_spaceTimeWeight_clamp (N := N) (μ := μ) hk1)
  filter_upwards [hsol.ae_hasDerivAt_auxFunctionalH hk1 hp1 hsupp hT3_mem hT3_mem hb_mem,
    hfubini.2.1] with t ht_d ht_int ht_ioo
  have ht_mem : t ∈ timeInterval T := mem_timeInterval.mpr
    ⟨hT3_gt1.le.trans ht_ioo.1.le, lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht_ioo.2.le) hbT⟩
  have ht1 : 1 ≤ t := (mem_timeInterval.mp ht_mem).1
  have ht_int_w : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      |ut t x| ^ pExp * spaceTimeWeight N k μ (x, t)) :=
    ht_int.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [spaceTimeWeight_def, max_eq_right ht1])
  have hH_nn : 0 ≤ H t := (mul_pos hC2_pos hε).le.trans
    (auxFunctionalH_ge ut hk1 (zero_lt_one.trans hT3_gt1) ht_ioo.1.le)
  have hH_le_V := hsol.auxFunctionalH_le_functionalV hN hk1 hp1 hε.le (by positivity) hf_nonneg
    hg_nonneg hf_supp hg_supp hsupp hbd2 (by norm_num [α] : α < 1 / 4) hbd3 hT1_1 hT1_T2
    hT2_T3.le hT3_mem ht_mem ht_ioo.1.le (fun s hs h1s ↦ hCV_bd ε hε T u ut hsol hsupp s hs h1s)
    (min_le_right _ _) (min_le_left _ _)
  exact ⟨ht_d ht_ioo, h_odi_pt ut t ht1 (hsupp.ut_ae_eq_zero hsol ht_mem) ht_int_w
    (H t) hH_nn hH_le_V⟩

include hN hk0 hk1 hμ hp1 hpE hR hf_nonneg hg_nonneg hf_supp hg_supp hfg in
/-- Explicit finite-time blow-up (`T ≠ ⊤`) and case-split subcritical/critical lifespan bounds:
- for `1 < p < p_E(N, k, μ)`: `T ≤ C ε^{-2(p - 1) / (2 - ((1 - k)(N - 1) + k + μ)(p - 1))}`;
- for `p = p_E(N, k, μ)`: `T ≤ exp(C ε^{-(p - 1)})`. -/
theorem blowUp_lifespan_bound_cases :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N},
        IsEnergySolution N k μ pExp f g ε T u ut →
        HasCompactPropagation N k R T u →
        T ≠ ⊤ ∧
          (pExp < criticalExp N k μ →
            T ≤ ((C * ε ^ (-(2 * (pExp - 1)) /
              (2 - ((1 - k) * ((N : ℝ) - 1) + k + μ) * (pExp - 1))) : ℝ) : WithTop ℝ)) ∧
          (pExp = criticalExp N k μ →
            T ≤ (Real.exp (C * ε ^ (-(pExp - 1))) : WithTop ℝ)) := by
  obtain ⟨ε₀, hε₀, C, hC, hbd⟩ := blowUp_lifespan_bound hN hk0 hk1 hμ hp1 hpE hR
    hf_nonneg hg_nonneg hf_supp hg_supp hfg
  refine ⟨ε₀, hε₀, C, hC, fun {ε} hε hε₀ {T u ut} hsol hsupp ↦ ?_⟩
  have hle := hbd hε hε₀ hsol hsupp
  refine ⟨ne_top_of_le_ne_top WithTop.coe_ne_top hle, fun hp_lt ↦ ?_, fun hp_eq ↦ ?_⟩
  · simpa only [lifespanBound_of_lt hp_lt, lifespanExponent_def] using hle
  · simpa only [lifespanBound_of_eq hp_eq] using hle

end MainTheorem

/-! ### Genuine intended-domain non-vacuity witness -/

/-- Smooth radial bump construction of nontrivial nonnegative Cauchy data
`(f, g) ∈ H¹(ℝ^N) × L²(ℝ^N)` vanishing outside the open unit ball (`1 ≤ ‖x‖`, hence
compactly supported inside `closedBall 0 1`) for every dimension `N : ℕ`. -/
theorem exists_nondegenerate_cauchyData_closedBall (N : ℕ) :
    ∃ (f : H1Space N) (g : L2Space N), f ≠ 0 ∧ g ≠ 0 ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ TauCeti.W1p.value f x) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
        (1 : ℝ) ≤ ‖x‖ → TauCeti.W1p.value f x = 0) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), (1 : ℝ) ≤ ‖x‖ → g x = 0) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  let f : H1Space N := TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ
  let g : L2Space N := TestFunction.ambientToLp 2 volume φ
  have hf_ae : (TauCeti.W1p.value f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] b :=
    TauCeti.W1p.value_ofTestFunctionₗ_top_ae φ
  have hg_ae : (g : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] b := TestFunction.coeFn_ambientToLp φ
  have hφ0 : φ 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hφ_eq : φ = 0 := TauCeti.W1p.ofTestFunctionₗ_injective
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (Omega := ⊤) (p := 2)
      (by rw [map_zero]; exact h0)
    linarith [show φ 0 = 0 by rw [hφ_eq]; rfl]
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have hnorm := TestFunction.norm_ambientToLp_sq (ν := volume) φ
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖φ x‖ ^ 2) :=
      φ.continuous.norm.pow 2
    have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin N), ‖φ x‖ ^ 2 :=
      integral_pos_of_integrable_nonneg_ne_zero (x := (0 : EuclideanSpace ℝ (Fin N)))
        hcont (hcont.integrable_of_hasCompactSupport
          (φ.hasCompactSupport.comp_left (g := fun y : ℝ ↦ ‖y‖ ^ 2) (by simp)))
        (fun _ ↦ sq_nonneg _) (by rw [hφ0]; norm_num)
    change ‖g‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin N), ‖φ x‖ ^ 2 at hnorm
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm; linarith
  exact ⟨f, g, hf_ne, hg_ne, hf_ae.mono fun x hx ↦ hx ▸ b.nonneg,
    hg_ae.mono fun x hx ↦ hx ▸ b.nonneg,
    hf_ae.mono fun x hx hle ↦ hx ▸ b.zero_of_le_dist (by simpa [b, dist_zero_right] using hle),
    hg_ae.mono fun x hx hle ↦ hx ▸ b.zero_of_le_dist (by simpa [b, dist_zero_right] using hle)⟩

/-- Smooth radial bump construction of nontrivial nonnegative Cauchy data
`(f, g) ∈ H¹(ℝ^N) × L²(ℝ^N)` supported in `closedBall 0 1` for every dimension `N : ℕ`. -/
theorem exists_nondegenerate_cauchyData (N : ℕ) :
    ∃ (f : H1Space N) (g : L2Space N), f ≠ 0 ∧ g ≠ 0 ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ TauCeti.W1p.value f x) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
        (1 : ℝ) < ‖x‖ → TauCeti.W1p.value f x = 0) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), (1 : ℝ) < ‖x‖ → g x = 0) := by
  obtain ⟨f, g, hf_ne, hg_ne, hf_nn, hg_nn, hf_sp, hg_sp⟩ :=
    exists_nondegenerate_cauchyData_closedBall N
  exact ⟨f, g, hf_ne, hg_ne, hf_nn, hg_nn,
    hf_sp.mono fun x hx hlt ↦ hx hlt.le, hg_sp.mono fun x hx hlt ↦ hx hlt.le⟩

/-- Non-vacuity specialization of `blowUp_lifespan_bound` at
`N = 3, k = 1 / 2, μ = 1, pExp = criticalExp 3 (1 / 2) 1, R = 1`, showing all parameter and
initial-data hypotheses are jointly consistent and yield the explicit critical blow-up bound. -/
theorem exists_nondegenerate_cauchyData_and_blowUp_bound :
    ∃ (f : H1Space 3) (g : L2Space 3), f ≠ 0 ∧ g ≠ 0 ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), 0 ≤ TauCeti.W1p.value f x) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), 0 ≤ g x) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
        (1 : ℝ) < ‖x‖ → TauCeti.W1p.value f x = 0) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), (1 : ℝ) < ‖x‖ → g x = 0) ∧
      (1 : ℕ) ≤ 3 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      1 < criticalExp 3 (1 / 2) 1 ∧ criticalExp 3 (1 / 2) 1 ≤ criticalExp 3 (1 / 2) 1 ∧
      (0 : ℝ) < 1 ∧
      (∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {T : WithTop ℝ} {u : ℝ → H1Space 3} {ut : ℝ → L2Space 3},
          IsEnergySolution 3 (1 / 2) 1 (criticalExp 3 (1 / 2) 1) f g ε T u ut →
          HasCompactPropagation 3 (1 / 2) 1 T u →
          T ≤ ((lifespanBound (1 / 2) 1 3 (criticalExp 3 (1 / 2) 1) C ε : ℝ) : WithTop ℝ)) := by
  obtain ⟨f, g, hf_ne, hg_ne, hf_nn, hg_nn, hf_sp, hg_sp⟩ := exists_nondegenerate_cauchyData 3
  have hp1 : 1 < criticalExp 3 (1 / 2) 1 :=
    one_lt_criticalExp (by decide) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨f, g, hf_ne, hg_ne, hf_nn, hg_nn, hf_sp, hg_sp, by decide, by norm_num, by norm_num,
    by norm_num, hp1, le_rfl, by norm_num, blowUp_lifespan_bound (by decide) (by norm_num)
      (by norm_num) (by norm_num) hp1 le_rfl (by norm_num) hf_nn hg_nn hf_sp hg_sp
      (Or.inl hf_ne)⟩

/-- Subcritical non-vacuity specialization of `blowUp_lifespan_bound_cases` at
`N = 3, k = 1 / 2, μ = 1, pExp = (1 + criticalExp 3 (1 / 2) 1) / 2, R = 1` with closed-ball
support `1 ≤ ‖x‖`, witnessing finite-time blow-up (`T ≠ ⊤`) and the subcritical lifespan bound. -/
theorem exists_nondegenerate_cauchyData_and_blowUp_bound_subcritical :
    ∃ (f : H1Space 3) (g : L2Space 3), f ≠ 0 ∧ g ≠ 0 ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), 0 ≤ TauCeti.W1p.value f x) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), 0 ≤ g x) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
        (1 : ℝ) ≤ ‖x‖ → TauCeti.W1p.value f x = 0) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), (1 : ℝ) ≤ ‖x‖ → g x = 0) ∧
      (1 : ℕ) ≤ 3 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      1 < (1 + criticalExp 3 (1 / 2) 1) / 2 ∧
      (1 + criticalExp 3 (1 / 2) 1) / 2 < criticalExp 3 (1 / 2) 1 ∧
      (0 : ℝ) < 1 ∧
      (∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {T : WithTop ℝ} {u : ℝ → H1Space 3} {ut : ℝ → L2Space 3},
          IsEnergySolution 3 (1 / 2) 1 ((1 + criticalExp 3 (1 / 2) 1) / 2) f g ε T u ut →
          HasCompactPropagation 3 (1 / 2) 1 T u →
          T ≠ ⊤ ∧
            T ≤ ((C * ε ^ (-(2 * ((1 + criticalExp 3 (1 / 2) 1) / 2 - 1)) /
              (2 - ((1 - (1 / 2 : ℝ)) * ((3 : ℝ) - 1) + 1 / 2 + 1) *
                ((1 + criticalExp 3 (1 / 2) 1) / 2 - 1))) : ℝ) : WithTop ℝ)) := by
  obtain ⟨f, g, hf_ne, hg_ne, hf_nn, hg_nn, hf_sp, hg_sp⟩ :=
    exists_nondegenerate_cauchyData_closedBall 3
  have hcrit : 1 < criticalExp 3 (1 / 2) 1 :=
    one_lt_criticalExp (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hp1 : 1 < (1 + criticalExp 3 (1 / 2) 1) / 2 := by linarith
  have hp_lt : (1 + criticalExp 3 (1 / 2) 1) / 2 < criticalExp 3 (1 / 2) 1 := by linarith
  have hf_sp' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      (1 : ℝ) < ‖x‖ → TauCeti.W1p.value f x = 0 :=
    hf_sp.mono fun x hx hlt ↦ hx hlt.le
  have hg_sp' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      (1 : ℝ) < ‖x‖ → g x = 0 :=
    hg_sp.mono fun x hx hlt ↦ hx hlt.le
  obtain ⟨ε₀, hε₀, C, hC, hcases⟩ := blowUp_lifespan_bound_cases (by decide) (by norm_num)
    (by norm_num) (by norm_num) hp1 hp_lt.le (by norm_num) hf_nn hg_nn hf_sp' hg_sp'
    (Or.inl hf_ne)
  exact ⟨f, g, hf_ne, hg_ne, hf_nn, hg_nn, hf_sp, hg_sp, by decide, by norm_num, by norm_num,
    by norm_num, hp1, hp_lt, by norm_num, ε₀, hε₀, C, hC,
    fun {ε} hε hε₀ {T u ut} hsol hsupp ↦
      ⟨(hcases hε hε₀ hsol hsupp).1, (hcases hε hε₀ hsol hsupp).2.1 hp_lt⟩⟩

end Papers.arxiv_2102_01137

end
