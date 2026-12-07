module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, Joseph O. Indekeu, "The BLUES
   function method applied to partial differential equations and analytic approximants for
   interface growth under shear", arXiv:2103.08356 (v4), https://arxiv.org/abs/2103.08356, DOI:
   https://doi.org/10.1103/PhysRevResearch.3.033113. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08356.InterfacePeriodicFourier

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2103_08356.SizeExcessKernel

/-!
# Higher-Order Periodic BLUES Iterates and Asymptotic Size Excess

Connects the recursive BLUES iteration operator `bluesIter` at $n = 0, 1, 2$ to the closed-form
periodic approximants $u^{(0)}, u^{(1)}, u^{(2)}$, and computes the exact rational asymptotic
interface size excess $\Delta^{(n)} = \lim_{t\to\infty} c_0(u^{(n)})(t)$ for $n = 3, 4$ at the
benchmark parameters $D = \alpha = 1, \beta = -1$ from Section 5.2 of Berx and Indekeu
(`arXiv:2103.08356v4`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `bluesIter_periodic_zero`, `bluesIter_periodic_one`, `bluesIter_periodic_two`: equivalence of
  `bluesIter` at $n = 0, 1, 2$ with `periodicBluesZero`, `periodicBluesOne`, `periodicBluesTwo`
  for $D > 0$ and $t > 0$.
- `tendsto_sizeExcessBluesIter_zero`, `tendsto_sizeExcessBluesIter_one`,
  `tendsto_sizeExcessBluesIter_two`: asymptotic size excess limits directly on `bluesIter` for
  $n = 0, 1, 2$.
- `sizeExcessBluesThreeVal`, `sizeExcessBluesFourVal`: exact rational values of $\Delta^{(3)}$
  and $\Delta^{(4)}$ at $D = \alpha = 1, \beta = -1$.
- `tendsto_sizeExcessBluesThree`, `tendsto_sizeExcessBluesFour`, `sizeExcessBlues_benchmark_seq`:
  verified long-time limits for $n = 3, 4$ and benchmark agreement with Section 5.2.

## Source correspondence

- Section 5.2 (`sec:interface`, `eq:Delta`), line 820 in `BLUESPDE21JulyResub.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2103_08356

open Filter MeasureTheory Topology intervalIntegral
open SizeExcessKernel

public section

/-! ### Equivalence of `bluesIter` ($n = 0, 1, 2$) and Closed-Form Approximants -/

private lemma burgersKpzResidual_congr_time {α β : ℝ} {u v : ℝ → ℝ → ℝ} {s : ℝ}
    (h : ∀ z, u z s = v z s) (y : ℝ) :
    burgersKpzResidual α β u y s = burgersKpzResidual α β v y s := by
  simp only [burgersKpzResidual_apply]
  rw [show (fun z ↦ u z s) = fun z ↦ v z s from funext h, h y]

private lemma bluesStep_congr_pos {D α β t : ℝ} (ht : 0 < t) {u v : ℝ → ℝ → ℝ}
    (h : ∀ s, 0 < s → ∀ z, u z s = v z s) (x : ℝ) :
    bluesStep (heatKernel1D D) Real.sin (burgersKpzResidual α β) u x t =
      bluesStep (heatKernel1D D) Real.sin (burgersKpzResidual α β) v x t := by
  rw [bluesStep_apply, bluesStep_apply, bluesSpaceTimeConv_apply, bluesSpaceTimeConv_apply]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (le_of_lt ht)]; filter_upwards [Ioo_ae_eq_Ioc] with s hs hmem
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [burgersKpzResidual_congr_time (h s (hs.mpr hmem).1) y])

private lemma fourierComplexCoeff_congr_time {p : ℤ} {u v : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ∀ x, u x t = v x t) : fourierComplexCoeff p u t = fourierComplexCoeff p v t := by
  simp only [fourierComplexCoeff_apply]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [h x]

/-- For $D > 0$ and $t > 0$, `bluesIter` at $n = 0$ equals `periodicBluesZero`. -/
theorem bluesIter_periodic_zero {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (α β x : ℝ) :
    bluesIter (heatKernel1D D) Real.sin (burgersKpzResidual α β) 0 x t =
      periodicBluesZero D x t := by
  rw [bluesIter_zero, bluesSpatialConv_heatKernel1D_sin hD ht x]

/-- For $D > 0$ and $t > 0$, `bluesIter` at $n = 1$ equals `periodicBluesOne`. -/
theorem bluesIter_periodic_one {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (α β x : ℝ) :
    bluesIter (heatKernel1D D) Real.sin (burgersKpzResidual α β) 1 x t =
      periodicBluesOne D α β x t := by
  rw [bluesIter_succ, bluesStep_congr_pos ht (fun _ hs0 z ↦ bluesIter_periodic_zero hD hs0 α β z),
    bluesStep_periodicBluesZero hD ht α β x]

/-- For $D > 0$ and $t > 0$, `bluesIter` at $n = 2$ equals `periodicBluesTwo`. -/
theorem bluesIter_periodic_two {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (α β x : ℝ) :
    bluesIter (heatKernel1D D) Real.sin (burgersKpzResidual α β) 2 x t =
      periodicBluesTwo D α β x t := by
  rw [bluesIter_succ, bluesStep_congr_pos ht (fun _ hs0 z ↦ bluesIter_periodic_one hD hs0 α β z),
    bluesStep_periodicBluesOne hD ht α β x]

/-- Asymptotic size excess $\Delta^{(n=0)} = 0$ directly on `bluesIter`. -/
theorem tendsto_sizeExcessBluesIter_zero {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ fourierComplexCoeff 0
        (bluesIter (heatKernel1D D) Real.sin (burgersKpzResidual α β) 0) t)
      atTop (𝓝 (0 : ℂ)) :=
  (tendsto_sizeExcessBluesZero D).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (fourierComplexCoeff_congr_time fun x ↦ bluesIter_periodic_zero hD ht α β x).symm

/-- Asymptotic size excess $\Delta^{(n=1)} = -\beta/(4D)$ directly on `bluesIter`. -/
theorem tendsto_sizeExcessBluesIter_one {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ fourierComplexCoeff 0
        (bluesIter (heatKernel1D D) Real.sin (burgersKpzResidual α β) 1) t)
      atTop (𝓝 (((-β / (4 * D) : ℝ) : ℂ))) :=
  (tendsto_sizeExcessBluesOne hD α β).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (fourierComplexCoeff_congr_time fun x ↦ bluesIter_periodic_one hD ht α β x).symm

/-- Asymptotic size excess $\Delta^{(n=2)}$ directly on `bluesIter`. -/
theorem tendsto_sizeExcessBluesIter_two {D : ℝ} (hD : 0 < D) (α β : ℝ) :
    Tendsto (fun t ↦ fourierComplexCoeff 0
        (bluesIter (heatKernel1D D) Real.sin (burgersKpzResidual α β) 2) t)
      atTop (𝓝 (((-β / (4 * D) - β * (α ^ 2 + β ^ 2) / (192 * D ^ 3) : ℝ) : ℂ))) :=
  (tendsto_sizeExcessBluesTwo hD α β).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (fourierComplexCoeff_congr_time fun x ↦ bluesIter_periodic_two hD ht α β x).symm

/-! ### General Finite Trigonometric Sums and BLUES Duhamel Reduction -/

private lemma natDiff_eq_zero {p q : ℕ} : natDiff p q = 0 ↔ p = q := by
  dsimp only [natDiff]; split_ifs <;> omega

private lemma natDiff_le_add (p q : ℕ) : natDiff p q ≤ p + q := by
  dsimp only [natDiff]; split_ifs <;> omega

private noncomputable def trigSum (c s : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (N + 1), (c p * Real.cos ((p : ℝ) * x) + s p * Real.sin ((p : ℝ) * x))

private lemma trigSum_apply (c s : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    trigSum c s N x = ∑ p ∈ Finset.range (N + 1),
      (c p * Real.cos ((p : ℝ) * x) + s p * Real.sin ((p : ℝ) * x)) := rfl

private lemma trigSum_continuous (c s : ℕ → ℝ) (N : ℕ) : Continuous (trigSum c s N) := by
  rw [show trigSum c s N = fun x ↦ ∑ p ∈ Finset.range (N + 1), (c p * Real.cos ((p : ℝ) * x) +
    s p * Real.sin ((p : ℝ) * x)) from funext (trigSum_apply c s N)]; fun_prop

private lemma hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun z ↦ Real.sin (k * z)) (k * Real.cos (k * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)

private lemma hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun z ↦ Real.cos (k * z)) (-k * Real.sin (k * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cos (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)

private lemma deriv_trigSum (c s : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    deriv (trigSum c s N) x =
      trigSum (fun p ↦ (p : ℝ) * s p) (fun p ↦ -((p : ℝ) * c p)) N x := by
  refine HasDerivAt.deriv ?_
  rw [show trigSum c s N = fun z ↦ ∑ p ∈ Finset.range (N + 1), (c p * Real.cos ((p : ℝ) * z) +
      s p * Real.sin ((p : ℝ) * z)) from funext (trigSum_apply c s N), trigSum_apply]
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  convert ((hasDerivAt_cos_mul (p : ℝ) x).const_mul (c p)).add
    ((hasDerivAt_sin_mul (p : ℝ) x).const_mul (s p)) using 1; ring

private lemma integrable_heatKernel1D_mul_trig_fn {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (x : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (hle : ∀ y, |g y| ≤ 1) :
    Integrable (fun y : ℝ ↦ heatKernel1D D (x - y) τ * g y) := by
  have hpi : 0 < 4 * Real.pi * D * τ := by positivity
  have h4 : 0 < 4 * D * τ := by positivity
  refine (((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * D * τ))).comp_sub_right
    x).const_mul (1 / Real.sqrt (4 * Real.pi * D * τ))).mono'
    (by simp only [heatKernel1D_apply]; fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [heatKernel1D_apply, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr hpi)]
  exact (mul_le_mul_of_nonneg_left (hle y) (by positivity)).trans_eq (by ring_nf)

private lemma integral_heatKernel1D_mul_trigSum {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (c s : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    ∫ y : ℝ, heatKernel1D D (x - y) τ * trigSum c s N y =
      trigSum (fun p ↦ c p * Real.exp (-(p : ℝ) ^ 2 * D * τ))
        (fun p ↦ s p * Real.exp (-(p : ℝ) ^ 2 * D * τ)) N x := by
  have hci (p : ℕ) : Integrable (fun y ↦
      c p * (heatKernel1D D (x - y) τ * Real.cos ((p : ℝ) * y))) :=
    (integrable_heatKernel1D_mul_trig_fn hD hτ x (by fun_prop)
      fun y ↦ Real.abs_cos_le_one _).const_mul _
  have hsi (p : ℕ) : Integrable (fun y ↦
      s p * (heatKernel1D D (x - y) τ * Real.sin ((p : ℝ) * y))) :=
    (integrable_heatKernel1D_mul_trig_fn hD hτ x (by fun_prop)
      fun y ↦ Real.abs_sin_le_one _).const_mul _
  have hint (p : ℕ) : Integrable (fun y ↦
      c p * (heatKernel1D D (x - y) τ * Real.cos ((p : ℝ) * y)) +
        s p * (heatKernel1D D (x - y) τ * Real.sin ((p : ℝ) * y))) := (hci p).add (hsi p)
  rw [show (∫ y : ℝ, heatKernel1D D (x - y) τ * trigSum c s N y) =
      ∫ y : ℝ, ∑ p ∈ Finset.range (N + 1),
        (c p * (heatKernel1D D (x - y) τ * Real.cos ((p : ℝ) * y)) +
          s p * (heatKernel1D D (x - y) τ * Real.sin ((p : ℝ) * y))) from
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        simp only [trigSum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring),
    MeasureTheory.integral_finsetSum _ (fun p _ ↦ hint p), trigSum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MeasureTheory.integral_add (hci p) (hsi p), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_heatKernel1D_mul_cos hD hτ (p : ℝ) x,
    integral_heatKernel1D_mul_sin hD hτ (p : ℝ) x]; ring

private noncomputable def trigMulCos (c1 s1 : ℕ → ℝ) (N1 : ℕ) (c2 s2 : ℕ → ℝ) (N2 r : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (N1 + 1), ∑ q ∈ Finset.range (N2 + 1),
    ((if p + q = r then (c1 p * c2 q - s1 p * s2 q) / 2 else 0) +
     (if natDiff p q = r then (c1 p * c2 q + s1 p * s2 q) / 2 else 0))

private noncomputable def trigMulSin (c1 s1 : ℕ → ℝ) (N1 : ℕ) (c2 s2 : ℕ → ℝ) (N2 r : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (N1 + 1), ∑ q ∈ Finset.range (N2 + 1),
    ((if p + q = r then (c1 p * s2 q + s1 p * c2 q) / 2 else 0) +
     (if natDiff p q = r then (if q ≤ p then (s1 p * c2 q - c1 p * s2 q) / 2
        else (c1 p * s2 q - s1 p * c2 q) / 2) else 0))

private lemma trig_pair_mul (a b c d : ℝ) (p q : ℕ) (x : ℝ) :
    (a * Real.cos ((p : ℝ) * x) + b * Real.sin ((p : ℝ) * x)) *
      (c * Real.cos ((q : ℝ) * x) + d * Real.sin ((q : ℝ) * x)) =
      ((a * c - b * d) / 2 * Real.cos (((p + q : ℕ) : ℝ) * x) +
        (a * d + b * c) / 2 * Real.sin (((p + q : ℕ) : ℝ) * x)) +
      ((a * c + b * d) / 2 * Real.cos ((natDiff p q : ℝ) * x) +
        (if q ≤ p then (b * c - a * d) / 2 else (a * d - b * c) / 2) *
          Real.sin ((natDiff p q : ℝ) * x)) := by
  rw [show ((p + q : ℕ) : ℝ) * x = (p : ℝ) * x + (q : ℝ) * x by push_cast; ring,
    Real.cos_add, Real.sin_add]
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt),
      show (natDiff p q : ℝ) * x = (q : ℝ) * x - (p : ℝ) * x by
        simp [natDiff, le_of_lt hlt, Nat.cast_sub (le_of_lt hlt)]; ring,
      Real.cos_sub, Real.sin_sub]; ring
  · simp only [natDiff, le_rfl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul,
      Real.cos_zero, Real.sin_zero]
    linear_combination ((a * c + b * d) / 2) * Real.sin_sq_add_cos_sq ((p : ℝ) * x)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hgt) h,
      show (natDiff p q : ℝ) * x = (p : ℝ) * x - (q : ℝ) * x by
        simp [natDiff, not_le.mpr hgt, Nat.cast_sub (le_of_lt hgt)]; ring,
      Real.cos_sub, Real.sin_sub]; ring

private lemma trigSum_mul_trigSum (c1 s1 : ℕ → ℝ) (N1 : ℕ) (c2 s2 : ℕ → ℝ) (N2 : ℕ) (x : ℝ) :
    trigSum c1 s1 N1 x * trigSum c2 s2 N2 x =
      trigSum (trigMulCos c1 s1 N1 c2 s2 N2) (trigMulSin c1 s1 N1 c2 s2 N2) (N1 + N2) x := by
  simp only [trigSum_apply, trigMulCos, trigMulSin]
  conv_lhs => simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (N2 + 1))]
  conv_rhs => simp only [Finset.sum_mul]
  simp_rw [← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hp_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hq_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hadd : p + q ∈ Finset.range (N1 + N2 + 1) := Finset.mem_range.mpr (by omega)
  have hdiff : natDiff p q ∈ Finset.range (N1 + N2 + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((natDiff_le_add p q).trans (by omega)))
  simp_rw [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, hadd, hdiff]
  simp only [ite_true]
  rw [← add_mul, trig_pair_mul]; split_ifs <;> ring

private noncomputable def burgersKpzResidualCos (α β : ℝ) (a b : ℕ → ℝ) (N r : ℕ) : ℝ :=
  -α * trigMulCos a b N (fun p ↦ (p : ℝ) * b p) (fun p ↦ -((p : ℝ) * a p)) N r -
    β * trigMulCos (fun p ↦ (p : ℝ) * b p) (fun p ↦ -((p : ℝ) * a p)) N
      (fun p ↦ (p : ℝ) * b p) (fun p ↦ -((p : ℝ) * a p)) N r

private noncomputable def burgersKpzResidualSin (α β : ℝ) (a b : ℕ → ℝ) (N r : ℕ) : ℝ :=
  -α * trigMulSin a b N (fun p ↦ (p : ℝ) * b p) (fun p ↦ -((p : ℝ) * a p)) N r -
    β * trigMulSin (fun p ↦ (p : ℝ) * b p) (fun p ↦ -((p : ℝ) * a p)) N
      (fun p ↦ (p : ℝ) * b p) (fun p ↦ -((p : ℝ) * a p)) N r

private lemma burgersKpzResidual_trigSum (α β : ℝ) (u : ℝ → ℝ → ℝ) (a b : ℕ → ℝ) (N : ℕ)
    {s : ℝ} (hu : ∀ y, u y s = trigSum a b N y) (y : ℝ) :
    burgersKpzResidual α β u y s =
      trigSum (burgersKpzResidualCos α β a b N) (burgersKpzResidualSin α β a b N) (N + N) y := by
  let a' : ℕ → ℝ := fun p ↦ (p : ℝ) * b p
  let b' : ℕ → ℝ := fun p ↦ -((p : ℝ) * a p)
  rw [burgersKpzResidual_apply, hu y, show (fun z ↦ u z s) = trigSum a b N from funext hu,
    deriv_trigSum, show -α * trigSum a b N y * trigSum a' b' N y - β * trigSum a' b' N y ^ 2 =
      -α * (trigSum a b N y * trigSum a' b' N y) - β * (trigSum a' b' N y * trigSum a' b' N y)
      by ring, trigSum_mul_trigSum, trigSum_mul_trigSum]
  simp only [trigSum_apply, burgersKpzResidualCos, burgersKpzResidualSin,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma burgersKpzResidualCos_zero (α β : ℝ) (a b : ℕ → ℝ) (N : ℕ) :
    burgersKpzResidualCos α β a b N 0 =
      -(β / 2) * ∑ p ∈ Finset.range (N + 1), (p : ℝ) ^ 2 * (a p ^ 2 + b p ^ 2) := by
  simp only [burgersKpzResidualCos, trigMulCos, Nat.add_eq_zero_iff, natDiff_eq_zero]
  have h1 (p q : ℕ) : (if p = 0 ∧ q = 0 then
        (a p * ((q : ℝ) * b q) - b p * -((q : ℝ) * a q)) / 2 else 0) +
      (if p = q then (a p * ((q : ℝ) * b q) + b p * -((q : ℝ) * a q)) / 2 else 0) = 0 := by
    by_cases h0 : p = 0 ∧ q = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_add]
      split_ifs with hpq <;> [subst hpq; rfl]; ring
  have h2 (p q : ℕ) : (if p = 0 ∧ q = 0 then ((p : ℝ) * b p * ((q : ℝ) * b q) -
      -((p : ℝ) * a p) * -((q : ℝ) * a q)) / 2 else 0) = 0 := by
    by_cases h0 : p = 0 ∧ q = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · simp [h0]
  simp_rw [h1, h2, zero_add, Finset.sum_const_zero, mul_zero, zero_sub]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Finset.sum_ite_eq, hp, ↓reduceIte]; ring

private lemma continuous_trigMul (c1 s1 : ℕ → ℝ → ℝ) (N1 : ℕ) (c2 s2 : ℕ → ℝ → ℝ) (N2 r : ℕ)
    (hc1 : ∀ p ∈ Finset.range (N1 + 1), Continuous (c1 p))
    (hs1 : ∀ p ∈ Finset.range (N1 + 1), Continuous (s1 p))
    (hc2 : ∀ q ∈ Finset.range (N2 + 1), Continuous (c2 q))
    (hs2 : ∀ q ∈ Finset.range (N2 + 1), Continuous (s2 q)) :
    Continuous (fun s ↦ trigMulCos (fun p ↦ c1 p s) (fun p ↦ s1 p s) N1
      (fun q ↦ c2 q s) (fun q ↦ s2 q s) N2 r) ∧
    Continuous (fun s ↦ trigMulSin (fun p ↦ c1 p s) (fun p ↦ s1 p s) N1
      (fun q ↦ c2 q s) (fun q ↦ s2 q s) N2 r) := by
  constructor <;> [simp only [trigMulCos]; simp only [trigMulSin]] <;>
    (refine continuous_finsetSum _ fun p hp ↦ continuous_finsetSum _ fun q hq ↦ ?_;
      have := hc1 p hp; have := hs1 p hp; have := hc2 q hq; have := hs2 q hq;
      refine Continuous.add ?_ ?_ <;> split_ifs <;> fun_prop)

private lemma bluesStep_trigSum {D α β t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (u : ℝ → ℝ → ℝ) (a b : ℕ → ℝ → ℝ) (N : ℕ)
    (ha : ∀ p ∈ Finset.range (N + 1), Continuous (a p))
    (hb : ∀ p ∈ Finset.range (N + 1), Continuous (b p))
    (hu : ∀ s, 0 < s → ∀ y, u y s = trigSum (fun p ↦ a p s) (fun p ↦ b p s) N y) (x : ℝ) :
    bluesStep (heatKernel1D D) Real.sin (burgersKpzResidual α β) u x t =
      Real.exp (-D * t) * Real.sin x +
        trigSum
          (fun r ↦ ∫ s in (0 : ℝ)..t,
            burgersKpzResidualCos α β (fun p ↦ a p s) (fun p ↦ b p s) N r *
              Real.exp (-(r : ℝ) ^ 2 * D * (t - s)))
          (fun r ↦ ∫ s in (0 : ℝ)..t,
            burgersKpzResidualSin α β (fun p ↦ a p s) (fun p ↦ b p s) N r *
              Real.exp (-(r : ℝ) ^ 2 * D * (t - s)))
          (N + N) x := by
  let rc (r : ℕ) (s : ℝ) := burgersKpzResidualCos α β (fun p ↦ a p s) (fun p ↦ b p s) N r *
    Real.exp (-(r : ℝ) ^ 2 * D * (t - s))
  let rs (r : ℕ) (s : ℝ) := burgersKpzResidualSin α β (fun p ↦ a p s) (fun p ↦ b p s) N r *
    Real.exp (-(r : ℝ) ^ 2 * D * (t - s))
  rw [bluesStep_apply, bluesSpatialConv_heatKernel1D_sin hD ht x, periodicBluesZero_apply,
    bluesSpaceTimeConv_apply]; congr 1
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) t →
      (∫ y : ℝ, heatKernel1D D (x - y) (t - s) * burgersKpzResidual α β u y s) =
      trigSum (fun r ↦ rc r s) (fun r ↦ rs r s) (N + N) x := by
    rw [Set.uIoc_of_le (le_of_lt ht)]
    filter_upwards [Ioo_ae_eq_Ioc] with s hs hmem
    refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        rw [burgersKpzResidual_trigSum α β u (fun p ↦ a p s) (fun p ↦ b p s) N
          (hu s (hs.mpr hmem).1) y])).trans
      (integral_heatKernel1D_mul_trigSum hD (sub_pos.mpr (hs.mpr hmem).2) _ _ (N + N) x)
  have hcb p (hp : p ∈ Finset.range (N + 1)) := (hb p hp).const_mul (p : ℝ)
  have hca p (hp : p ∈ Finset.range (N + 1)) := ((ha p hp).const_mul (p : ℝ)).neg
  have hrc (r : ℕ) : Continuous (rc r) := Continuous.mul (by
    simp only [burgersKpzResidualCos]
    exact ((continuous_trigMul a b N _ _ N r ha hb hcb hca).1.const_mul (-α)).sub
      ((continuous_trigMul _ _ N _ _ N r hcb hca hcb hca).1.const_mul β)) (by fun_prop)
  have hrs (r : ℕ) : Continuous (rs r) := Continuous.mul (by
    simp only [burgersKpzResidualSin]
    exact ((continuous_trigMul a b N _ _ N r ha hb hcb hca).2.const_mul (-α)).sub
      ((continuous_trigMul _ _ N _ _ N r hcb hca hcb hca).2.const_mul β)) (by fun_prop)
  have hci (r : ℕ) : IntervalIntegrable (fun s ↦ rc r s * Real.cos ((r : ℝ) * x)) volume 0 t :=
    ((hrc r).mul continuous_const).intervalIntegrable 0 t
  have hsi (r : ℕ) : IntervalIntegrable (fun s ↦ rs r s * Real.sin ((r : ℝ) * x)) volume 0 t :=
    ((hrs r).mul continuous_const).intervalIntegrable 0 t
  have hi (r : ℕ) : IntervalIntegrable
      (fun s ↦ rc r s * Real.cos ((r : ℝ) * x) + rs r s * Real.sin ((r : ℝ) * x)) volume 0 t :=
    (hci r).add (hsi r)
  rw [intervalIntegral.integral_congr_ae hae,
    show (fun s ↦ trigSum (fun r ↦ rc r s) (fun r ↦ rs r s) (N + N) x) = fun s ↦
      ∑ r ∈ Finset.range (N + N + 1),
        (rc r s * Real.cos ((r : ℝ) * x) + rs r s * Real.sin ((r : ℝ) * x)) from
      funext fun s ↦ trigSum_apply _ _ _ _,
    intervalIntegral.integral_finsetSum fun r _ ↦ hi r, trigSum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [intervalIntegral.integral_add (hci r) (hsi r),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

private lemma integral_cos_int_mul_symm (k : ℤ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * x) = if k = 0 then 2 * Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [two_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun z ↦ Real.sin ((k : ℝ) * z) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x :=
      fun x _ ↦ by convert (hasDerivAt_sin_mul (k : ℝ) x).div_const (k : ℝ) using 1; field_simp
    rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _),
      mul_neg, Real.sin_neg, Real.sin_int_mul_pi k]; ring

private lemma integral_sin_int_mul_symm (k : ℤ) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * x) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun z ↦ -Real.cos ((k : ℝ) * z) / (k : ℝ)) (Real.sin ((k : ℝ) * x)) x :=
      fun x _ ↦ by
        convert ((hasDerivAt_cos_mul (k : ℝ) x).neg).div_const (k : ℝ) using 1; field_simp
    rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _),
      mul_neg, Real.cos_neg]; ring

private lemma integral_trigSum_symm (c s : ℕ → ℝ) (M : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, trigSum c s M x = 2 * Real.pi * c 0 := by
  rw [show (fun x ↦ trigSum c s M x) = fun x ↦ ∑ p ∈ Finset.range (M + 1),
      (c p * Real.cos ((p : ℝ) * x) + s p * Real.sin ((p : ℝ) * x)) from
    funext (trigSum_apply c s M),
    intervalIntegral.integral_finsetSum fun p _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  have hterm : ∀ p ∈ Finset.range (M + 1),
      ∫ x in (-Real.pi)..Real.pi,
        (c p * Real.cos ((p : ℝ) * x) + s p * Real.sin ((p : ℝ) * x)) =
        if p = 0 then 2 * Real.pi * c 0 else 0 := fun p _ ↦ by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hc := integral_cos_int_mul_symm (p : ℤ)
    have hs := integral_sin_int_mul_symm (p : ℤ)
    push_cast at hc hs; simp only [Int.natCast_eq_zero] at hc
    rw [hc, hs, mul_zero, add_zero]; split_ifs with hp <;> [subst hp; simp]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp

private lemma fourierComplexCoeff_zero_bluesStep_trigSum {D α β t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (u : ℝ → ℝ → ℝ) (a b : ℕ → ℝ → ℝ) (N : ℕ)
    (ha : ∀ p ∈ Finset.range (N + 1), Continuous (a p))
    (hb : ∀ p ∈ Finset.range (N + 1), Continuous (b p))
    (hu : ∀ s, 0 < s → ∀ y, u y s = trigSum (fun p ↦ a p s) (fun p ↦ b p s) N y) :
    fourierComplexCoeff 0 (bluesStep (heatKernel1D D) Real.sin (burgersKpzResidual α β) u) t =
      (((-(β / 2) * ∑ p ∈ Finset.range (N + 1),
        (p : ℝ) ^ 2 * ∫ s in (0 : ℝ)..t, (a p s ^ 2 + b p s ^ 2) : ℝ) : ℝ) : ℂ) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let rc (r : ℕ) := ∫ s in (0 : ℝ)..t,
    burgersKpzResidualCos α β (fun p ↦ a p s) (fun p ↦ b p s) N r *
      Real.exp (-(r : ℝ) ^ 2 * D * (t - s))
  rw [fourierComplexCoeff_apply]
  simp_rw [show ∀ x, ((bluesStep (heatKernel1D D) Real.sin (burgersKpzResidual α β) u x t : ℝ) :
      ℂ) * Complex.exp (-Complex.I * (0 : ℤ) * (x : ℂ)) =
      (((Real.exp (-D * t) * Real.sin x + trigSum rc (fun r ↦ ∫ s in (0 : ℝ)..t,
        burgersKpzResidualSin α β (fun p ↦ a p s) (fun p ↦ b p s) N r *
          Real.exp (-(r : ℝ) ^ 2 * D * (t - s))) (N + N) x : ℝ) : ℝ) : ℂ) from
    fun x ↦ by rw [bluesStep_trigSum hD ht u a b N ha hb hu x]; simp [rc]]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((trigSum_continuous _ _ _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, show (∫ x in (-Real.pi)..Real.pi, Real.sin x) =
      ∫ x in (-Real.pi)..Real.pi, Real.sin ((1 : ℤ) * x) by simp,
    integral_sin_int_mul_symm, mul_zero, zero_add, integral_trigSum_symm]
  simp only [rc, Nat.cast_zero, zero_pow two_ne_zero, neg_zero, zero_mul, Real.exp_zero,
    mul_one, burgersKpzResidualCos_zero]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun p hp ↦ by
    have := ha p hp; have := hb p hp; exact Continuous.intervalIntegrable (by fun_prop) 0 t]
  simp_rw [intervalIntegral.integral_const_mul]; push_cast; field_simp

/-! ### Verified Kernel-Reducible Rational and Exponential-Polynomial Engine -/

private noncomputable def qVal (q : QFrac) : ℝ := (q.1 : ℝ) / ((q.2 + 1 : ℕ) : ℝ)

private lemma qVal_qf (n : ℤ) {d : ℕ} (hd : 0 < d) : qVal (qf n d) = (n : ℝ) / (d : ℝ) := by
  simp only [qVal, qf, Nat.sub_add_cancel hd]

private lemma qVal_eq_zero_of_isZero {q : QFrac} (h : qIsZero q = true) : qVal q = 0 := by
  simp only [qIsZero, beq_iff_eq] at h; simp [qVal, h]

private lemma qVal_eq_of_qEq {a b : QFrac} (h : qEq a b = true) : qVal a = qVal b := by
  simp only [qEq, beq_iff_eq] at h; simp only [qVal]
  rw [div_eq_div_iff (by positivity) (by positivity)]; exact_mod_cast h

private lemma intDivNat_mul (n : ℤ) {g : ℕ} (hg : g ∣ n.natAbs) :
    intDivNat n g * (g : ℤ) = n := by
  rcases n with k | k
  · simp only [intDivNat, Int.ofNat_eq_natCast]
    exact_mod_cast Nat.div_mul_cancel (by simpa using hg)
  · have hmul : (((k + 1) / g : ℕ) : ℤ) * (g : ℤ) = ((k + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (by simpa using hg)
    rw [intDivNat, Int.ofNat_eq_natCast, neg_mul, hmul, Int.negSucc_eq]; push_cast; rfl

private lemma qVal_qNorm (num : ℤ) {den : ℕ} (hden : 0 < den) :
    qVal (qNorm num den) = (num : ℝ) / (den : ℝ) := by
  simp only [qNorm, Nat.ne_of_gt hden, ↓reduceIte]
  set g0 := fastGcdAux 140 num.natAbs den
  set g := if g0 ≠ 0 ∧ num.natAbs % g0 = 0 ∧ den % g0 = 0 then g0 else 1
  have hgs : 0 < g ∧ g ∣ num.natAbs ∧ g ∣ den := by
    dsimp only [g]; split_ifs with h
    · exact ⟨Nat.pos_of_ne_zero h.1, Nat.dvd_of_mod_eq_zero h.2.1, Nat.dvd_of_mod_eq_zero h.2.2⟩
    · exact ⟨one_pos, one_dvd _, one_dvd _⟩
  simp only [qVal, Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd hden hgs.2.2) hgs.1)]
  rw [← mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hgs.1))]
  congr 1
  · exact_mod_cast intDivNat_mul num hgs.2.1
  · exact_mod_cast Nat.div_mul_cancel hgs.2.2

private lemma qVal_qAdd (a b : QFrac) : qVal (qAdd a b) = qVal a + qVal b := by
  rw [qAdd, qVal_qNorm _ (by positivity)]; simp only [qVal]; push_cast; field_simp

private lemma qVal_qMul (a b : QFrac) : qVal (qMul a b) = qVal a * qVal b := by
  by_cases h : (a.1 == 0 || b.1 == 0) = true
  · simp only [qMul, h, ↓reduceIte, qVal, Int.cast_zero, zero_div]
    rcases (by simpa using h : a.1 = 0 ∨ b.1 = 0) with h0 | h0 <;> simp [h0]
  · simp only [qMul, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    rw [qVal_qNorm _ (by positivity)]; simp only [qVal]; push_cast; field_simp

private lemma qVal_qMulNat (a : QFrac) (k : ℕ) : qVal (qMulNat a k) = qVal a * (k : ℝ) := by
  by_cases h : (k == 0 || a.1 == 0) = true
  · simp only [qMulNat, h, ↓reduceIte, qVal, Int.cast_zero, zero_div]
    rcases (by simpa using h : k = 0 ∨ a.1 = 0) with h0 | h0 <;> simp [h0]
  · simp only [qMulNat, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    rw [qVal_qNorm _ (by positivity)]; simp only [qVal]; push_cast; ring

private lemma qVal_qDivInt (a : QFrac) {k : ℤ} (hk : k ≠ 0) :
    qVal (qDivInt a k) = qVal a / (k : ℝ) := by
  have hkRne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  by_cases hpos : 0 < k <;>
    simp only [qDivInt, hk, ↓reduceIte, hpos] <;> rw [qVal_qNorm _ (by positivity)]
  · have hkR : (k.natAbs : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, show (k.natAbs : ℤ) = k by omega]
    simp only [qVal]; push_cast; rw [hkR]; field_simp
  · have hkR : (k.natAbs : ℝ) = -(k : ℝ) := by
      rw [← Int.cast_natCast, show (k.natAbs : ℤ) = -k by omega]; push_cast; rfl
    simp only [qVal]; push_cast; rw [hkR]; field_simp

private noncomputable def epEval (e : ExpPoly) (t : ℝ) : ℝ :=
  (e.map fun (m, j, c) ↦ qVal c * t ^ j * Real.exp (-(m : ℝ) * t)).sum

private lemma epEval_nil (t : ℝ) : epEval [] t = 0 := rfl

private lemma epEval_cons (m j : ℕ) (c : QFrac) (xs : ExpPoly) (t : ℝ) :
    epEval ((m, j, c) :: xs) t = qVal c * t ^ j * Real.exp (-(m : ℝ) * t) + epEval xs t := rfl

private lemma epEval_continuous (e : ExpPoly) : Continuous (epEval e) := by
  induction e with
  | nil => rw [show epEval [] = fun _ ↦ 0 from funext epEval_nil]; exact continuous_const
  | cons hd tl ih =>
      rcases hd with ⟨m, j, c⟩
      rw [show epEval ((m, j, c) :: tl) = fun t ↦ qVal c * t ^ j * Real.exp (-(m : ℝ) * t) +
        epEval tl t from funext (epEval_cons m j c tl)]; fun_prop

private lemma epEval_epAddAux (t : ℝ) (m1 j1 : ℕ) (c1 : QFrac) (goR1 : ExpPoly → ExpPoly)
    (hgo : ∀ e2, epEval (goR1 e2) t = epEval (goR1 []) t + epEval e2 t) (e2 : ExpPoly) :
    epEval (epAddAux m1 j1 c1 goR1 e2) t =
      qVal c1 * t ^ j1 * Real.exp (-(m1 : ℝ) * t) + epEval (goR1 []) t + epEval e2 t := by
  induction e2 with
  | nil => simp only [epAddAux, epEval_cons, epEval_nil, add_zero]
  | cons hd r2 ih =>
      rcases hd with ⟨m2, j2, c2⟩
      by_cases h1 : m1 < m2 ∨ (m1 = m2 ∧ j1 < j2)
      · rw [epAddAux, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, epEval_cons, hgo]; ring
      · by_cases h2 : m2 < m1 ∨ (m2 = m1 ∧ j2 < j1)
        · rw [epAddAux, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h, epEval_cons, ih, epEval_cons]; ring
        · have hm : m1 = m2 := by omega
          have hj : j1 = j2 := by omega
          rw [epAddAux, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          by_cases hc : qIsZero (qAdd c1 c2) = true
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, hgo, epEval_cons, hm, hj]
            linear_combination -t ^ j2 * Real.exp (-(m2 : ℝ) * t) *
              ((qVal_qAdd c1 c2).symm.trans (qVal_eq_zero_of_isZero hc))
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, epEval_cons, hgo, epEval_cons,
              hm, hj, qVal_qAdd]; ring

private lemma epEval_epAdd (e1 e2 : ExpPoly) (t : ℝ) :
    epEval (epAdd e1 e2) t = epEval e1 t + epEval e2 t := by
  induction e1 generalizing e2 with
  | nil => simp [epAdd, epEval_nil]
  | cons hd r1 ih =>
      rcases hd with ⟨m1, j1, c1⟩
      rw [epAdd, epEval_epAddAux t m1 j1 c1 (epAdd r1)
        (fun x ↦ by rw [ih x, ih [], epEval_nil, add_zero]), ih [], epEval_nil, add_zero,
        epEval_cons]

private lemma epEval_epScale (q : QFrac) (e : ExpPoly) (t : ℝ) :
    epEval (epScale q e) t = qVal q * epEval e t := by
  by_cases hq : qIsZero q = true
  · simp [epScale, hq, epEval_nil, qVal_eq_zero_of_isZero hq]
  · induction e with
    | nil => simp [epScale, hq, epEval_nil]
    | cons hd tl ih =>
        rcases hd with ⟨m, j, c⟩
        simp only [epScale, hq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          epEval_cons] at ih ⊢
        rw [ih, qVal_qMul]; ring

private lemma epEval_epMulTerm (m j : ℕ) (c : QFrac) (e : ExpPoly) (t : ℝ) :
    epEval (epMulTerm m j c e) t = (qVal c * t ^ j * Real.exp (-(m : ℝ) * t)) * epEval e t := by
  by_cases hc : qIsZero c = true
  · simp [epMulTerm, hc, epEval_nil, qVal_eq_zero_of_isZero hc]
  · induction e with
    | nil => simp [epMulTerm, hc, epEval_nil]
    | cons hd tl ih =>
        rcases hd with ⟨m', j', c'⟩
        simp only [epMulTerm, hc, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          epEval_cons] at ih ⊢
        rw [ih, qVal_qMul, Nat.cast_add, neg_add, add_mul, Real.exp_add, pow_add]; ring

private lemma epEval_epMul_aux (init e1 e2 : ExpPoly) (t : ℝ) :
    epEval (e1.foldl (fun acc (m, j, c) ↦ epAdd acc (epMulTerm m j c e2)) init) t =
      epEval init t + epEval e1 t * epEval e2 t := by
  induction e1 generalizing init with
  | nil => simp [epEval_nil]
  | cons hd tl ih =>
      rcases hd with ⟨m, j, c⟩
      simp only [List.foldl_cons, epEval_cons]; rw [ih, epEval_epAdd, epEval_epMulTerm]; ring

private lemma epEval_epMul (e1 e2 : ExpPoly) (t : ℝ) :
    epEval (epMul e1 e2) t = epEval e1 t * epEval e2 t := by
  simp only [epMul]; rw [epEval_epMul_aux, epEval_nil, zero_add]

private lemma duhamel_nat_integral (target : ℕ) (F r : ℝ → ℝ) (t : ℝ) (hF0 : F 0 = 0)
    (hFderiv : ∀ s, HasDerivAt F (r s - (target : ℝ) * F s) s) (hr_cont : Continuous r) :
    ∫ s in (0 : ℝ)..t, r s * Real.exp (-(target : ℝ) * (t - s)) = F t := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (-(target : ℝ) * (t - τ)) * F τ)
        (r s * Real.exp (-(target : ℝ) * (t - s))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun τ ↦ -(target : ℝ) * (t - τ)) (target : ℝ) s := by
      refine (((hasDerivAt_id s).const_sub t).const_mul (-(target : ℝ))).congr_deriv ?_; ring
    refine (((Real.hasDerivAt_exp _).comp s h1).mul (hFderiv s)).congr_deriv ?_; simp; ring
  rw [integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (hr_cont.mul (by fun_prop)) 0 t)]; simp [hF0]

private lemma epEval_epDuhamelNeq_zero (target m j : ℕ) (c : QFrac) :
    epEval (epDuhamelNeq target m j c) 0 = 0 := by
  induction j generalizing c with
  | zero =>
      by_cases hc : qIsZero c = true
      · simp [epDuhamelNeq, hc, epEval_nil]
      · simp [epDuhamelNeq, hc, epEval_epAdd, epEval_cons, epEval_nil, qVal]; ring
  | succ j ih =>
      by_cases hc : qIsZero c = true
      · simp [epDuhamelNeq, hc, epEval_nil]
      · simp [epDuhamelNeq, hc, epEval_epAdd, epEval_epScale, epEval_cons, epEval_nil, ih]

private lemma hasDerivAt_epEval_epDuhamelNeq {target m : ℕ} (hm : m ≠ target) (j : ℕ) (c : QFrac)
    (s : ℝ) :
    HasDerivAt (epEval (epDuhamelNeq target m j c))
      (qVal c * s ^ j * Real.exp (-(m : ℝ) * s) -
        (target : ℝ) * epEval (epDuhamelNeq target m j c) s) s := by
  have ha_Z : ((target : ℤ) - (m : ℤ)) ≠ 0 := by omega
  have ha_ne : ((target : ℝ) - (m : ℝ)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hm.symm)
  induction j generalizing c with
  | zero =>
      by_cases hc : qIsZero c = true
      · simpa [epDuhamelNeq, hc, qVal_eq_zero_of_isZero hc,
          show epEval [] = fun _ ↦ 0 from funext epEval_nil] using hasDerivAt_const s 0
      · rw [show epEval (epDuhamelNeq target m 0 c) =
            fun x ↦ qVal c / ((target : ℝ) - (m : ℝ)) * Real.exp (-(m : ℝ) * x) +
              (-(qVal c / ((target : ℝ) - (m : ℝ)))) * Real.exp (-(target : ℝ) * x) by
          ext x; simp only [epDuhamelNeq, hc, Bool.false_eq_true, ↓reduceIte, epEval_epAdd,
            epEval_cons, epEval_nil]
          rw [show qVal (-((qDivInt c ((target : ℤ) - (m : ℤ))).1),
                (qDivInt c ((target : ℤ) - (m : ℤ))).2) =
              -qVal (qDivInt c ((target : ℤ) - (m : ℤ))) by simp [qVal, neg_div],
            qVal_qDivInt c ha_Z]; push_cast; ring]
        refine (((hasDerivAt_exp_mul (-(m : ℝ)) s).const_mul _).add
          ((hasDerivAt_exp_mul (-(target : ℝ)) s).const_mul _)).congr_deriv ?_
        field_simp; ring
  | succ j ih =>
      by_cases hc : qIsZero c = true
      · simpa [epDuhamelNeq, hc, qVal_eq_zero_of_isZero hc,
          show epEval [] = fun _ ↦ 0 from funext epEval_nil] using hasDerivAt_const s 0
      · let c' : QFrac := qDivInt (qMulNat c (j + 1)) ((target : ℤ) - (m : ℤ))
        rw [show epEval (epDuhamelNeq target m (j + 1) c) =
            fun x ↦ (qVal c / ((target : ℝ) - (m : ℝ))) * x ^ (j + 1) *
              Real.exp (-(m : ℝ) * x) - epEval (epDuhamelNeq target m j c') x by
          ext x; simp only [epDuhamelNeq, hc, Bool.false_eq_true, ↓reduceIte, epEval_epAdd,
            epEval_epScale, epEval_cons, epEval_nil, c']
          rw [qVal_qDivInt c ha_Z, show qVal (-1, 0) = (-1 : ℝ) by simp [qVal]]; push_cast; ring]
        have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * s ^ j) s := by
          simpa using hasDerivAt_pow (j + 1) s
        refine (((hpow.const_mul _).mul (hasDerivAt_exp_mul (-(m : ℝ)) s)).sub
          (ih c')).congr_deriv ?_
        rw [show qVal c' = qVal c * ((j + 1 : ℕ) : ℝ) / ((target : ℝ) - (m : ℝ)) by
          simp only [c']; rw [qVal_qDivInt _ ha_Z, qVal_qMulNat]; push_cast; rfl]
        field_simp; ring

private lemma integral_epDuhamelTerm (target m j : ℕ) (c : QFrac) (t : ℝ) :
    ∫ s in (0 : ℝ)..t,
      (qVal c * s ^ j * Real.exp (-(m : ℝ) * s)) * Real.exp (-(target : ℝ) * (t - s)) =
      epEval (epDuhamelTerm target m j c) t := by
  by_cases hc : qIsZero c = true
  · simp [epDuhamelTerm, hc, epEval_nil, qVal_eq_zero_of_isZero hc]
  · by_cases hm : m = target
    · subst hm
      refine duhamel_nat_integral m (epEval (epDuhamelTerm m m j c)) _ t
        (by simp [epDuhamelTerm, hc, epEval_cons, epEval_nil]) (fun s ↦ ?_) (by fun_prop)
      rw [show epEval (epDuhamelTerm m m j c) = fun x ↦
          (qVal c / ((j + 1 : ℕ) : ℝ)) * x ^ (j + 1) * Real.exp (-(m : ℝ) * x) by
        ext x; simp only [epDuhamelTerm, hc, Bool.false_eq_true, ↓reduceIte, epEval_cons,
          epEval_nil, qVal_qDivInt c (by omega : ((j + 1 : ℕ) : ℤ) ≠ 0)]; push_cast; ring]
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * s ^ j) s := by
        simpa using hasDerivAt_pow (j + 1) s
      refine ((hpow.const_mul _).mul (hasDerivAt_exp_mul (-(m : ℝ)) s)).congr_deriv ?_
      field_simp; ring
    · rw [show epDuhamelTerm target m j c = epDuhamelNeq target m j c by
        simp [epDuhamelTerm, hc, hm]]
      exact duhamel_nat_integral target _ _ t (epEval_epDuhamelNeq_zero target m j c)
        (hasDerivAt_epEval_epDuhamelNeq hm j c) (by fun_prop)

private lemma epDuhamel_aux (target : ℕ) (init e : ExpPoly) (t : ℝ) :
    epEval init t + ∫ s in (0 : ℝ)..t, epEval e s * Real.exp (-(target : ℝ) * (t - s)) =
      epEval (e.foldl (fun acc (m, j, c) ↦ epAdd acc (epDuhamelTerm target m j c)) init) t := by
  induction e generalizing init with
  | nil => simp [epEval_nil]
  | cons hd tl ih =>
      rcases hd with ⟨m, j, c⟩; simp only [List.foldl_cons]; have := epEval_continuous tl
      rw [show (fun s ↦ epEval ((m, j, c) :: tl) s * Real.exp (-(target : ℝ) * (t - s))) =
          fun s ↦ (qVal c * s ^ j * Real.exp (-(m : ℝ) * s)) * Real.exp
            (-(target : ℝ) * (t - s)) + epEval tl s * Real.exp (-(target : ℝ) * (t - s))
          by ext s; rw [epEval_cons]; ring,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
          (Continuous.intervalIntegrable (by fun_prop) 0 t),
        integral_epDuhamelTerm, ← add_assoc, ← epEval_epAdd, ih]

private lemma integral_epDuhamel (target : ℕ) (e : ExpPoly) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, epEval e s * Real.exp (-(target : ℝ) * (t - s)) =
      epEval (epDuhamel target e) t := by
  simp only [epDuhamel]; simpa [epEval_nil] using epDuhamel_aux target [] e t

private lemma tendsto_pow_mul_exp_neg_nat {m : ℕ} (hm : 0 < m) (j : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ j * Real.exp (-(m : ℝ) * t)) atTop (𝓝 0) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (tendsto_id.const_mul_atTop hmR)).div_const ((m : ℝ) ^ j)
  rw [zero_div] at h2; refine h2.congr fun t ↦ ?_
  dsimp only [Function.comp_def, id_eq]; rw [mul_pow, neg_mul]; field_simp [ne_of_gt hmR]

private lemma tendsto_epEval_epLimit (e : ExpPoly) (he : epAllLimitSafe e = true) :
    Tendsto (epEval e) atTop (𝓝 (qVal (epLimit e))) := by
  induction e with
  | nil => rw [show epEval [] = fun _ ↦ 0 from funext epEval_nil]; simp [epLimit, qVal]
  | cons hd tl ih =>
      rcases hd with ⟨m, j, c⟩
      simp only [epAllLimitSafe, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at he
      have hterm : Tendsto (fun t ↦ qVal c * t ^ j * Real.exp (-(m : ℝ) * t)) atTop
          (𝓝 (if m = 0 ∧ j = 0 then qVal c else 0)) := by
        rcases he.1 with hm | ⟨rfl, rfl⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Nat.ne_of_gt hm)]
          simpa [mul_assoc, zero_mul] using (tendsto_pow_mul_exp_neg_nat hm j).const_mul (qVal c)
        · simp
      refine ((hterm.add (ih he.2)).congr'
        (Filter.Eventually.of_forall fun t ↦ (epEval_cons m j c tl t).symm)).trans ?_
      simp only [epLimit, qVal_qAdd]; split_ifs <;> simp [qVal]

private lemma tendsto_integral_pow_mul_exp_neg {m : ℕ} (hm : 0 < m) (j : ℕ) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, s ^ j * Real.exp (-(m : ℝ) * s))
      atTop (𝓝 (((Nat.factorial j : ℕ) : ℝ) / (m : ℝ) ^ (j + 1))) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  induction j with
  | zero =>
      have heq (t : ℝ) : (∫ s in (0 : ℝ)..t, s ^ 0 * Real.exp (-(m : ℝ) * s)) =
          (1 - Real.exp (-(m : ℝ) * t)) / (m : ℝ) := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun τ ↦ -Real.exp (-(m : ℝ) * τ) / (m : ℝ))
              (s ^ 0 * Real.exp (-(m : ℝ) * s)) s := fun s _ ↦ by
          convert ((hasDerivAt_exp_mul (-(m : ℝ)) s).neg).div_const (m : ℝ) using 1
          simp; field_simp
        rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) 0 t)]
        simp; ring
      simp_rw [heq]
      convert ((tendsto_const_nhds.sub (by simpa using tendsto_pow_mul_exp_neg_nat hm 0 :
        Tendsto (fun t : ℝ ↦ Real.exp (-(m : ℝ) * t)) atTop (𝓝 0))).div_const (m : ℝ))
        using 2; simp
  | succ j ih =>
      have heq (t : ℝ) : (∫ s in (0 : ℝ)..t, s ^ (j + 1) * Real.exp (-(m : ℝ) * s)) =
          -(t ^ (j + 1) * Real.exp (-(m : ℝ) * t)) / (m : ℝ) +
            (((j + 1 : ℕ) : ℝ) / (m : ℝ)) *
              ∫ s in (0 : ℝ)..t, s ^ j * Real.exp (-(m : ℝ) * s) := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun τ ↦ -(τ ^ (j + 1) * Real.exp (-(m : ℝ) * τ)) / (m : ℝ))
              (s ^ (j + 1) * Real.exp (-(m : ℝ) * s) -
                (((j + 1 : ℕ) : ℝ) / (m : ℝ)) * (s ^ j * Real.exp (-(m : ℝ) * s))) s := by
          intro s _
          have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * s ^ j) s := by
            simpa using hasDerivAt_pow (j + 1) s
          convert ((hp.mul (hasDerivAt_exp_mul (-(m : ℝ)) s)).neg).div_const (m : ℝ) using 1
          field_simp; ring
        have hI := integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
        rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 t)
            (Continuous.intervalIntegrable (by fun_prop) 0 t),
          intervalIntegral.integral_const_mul] at hI
        simp only [zero_pow (Nat.succ_ne_zero j), zero_mul, neg_zero, zero_div, sub_zero] at hI
        linarith
      simp_rw [heq]
      convert ((by simpa using ((tendsto_pow_mul_exp_neg_nat hm (j + 1)).neg).div_const (m : ℝ) :
          Tendsto (fun t ↦ -(t ^ (j + 1) * Real.exp (-(m : ℝ) * t)) / (m : ℝ)) atTop
            (𝓝 0))).add (ih.const_mul (((j + 1 : ℕ) : ℝ) / (m : ℝ))) using 2
      rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-! ### Trigonometric-Exponential Polynomial Engine for Higher BLUES Steps -/

private lemma listGetD_eq_getD {α : Type*} (l : List α) (p : ℕ) (d : α) :
    listGetD l p d = l.getD p d := by
  induction l generalizing p <;> cases p <;> simp_all [listGetD]

private lemma listGetD_length_le {α : Type*} (l : List α) {p : ℕ} (hp : l.length ≤ p) (d : α) :
    listGetD l p d = d := by
  rw [listGetD_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hp, Option.getD_none]

private lemma listMapIdxAux_length {α β : Type*} (f : ℕ → α → β) (i : ℕ) (l : List α) :
    (listMapIdxAux f i l).length = l.length := by
  induction l generalizing i with | nil => rfl | cons _ _ ih => simp [listMapIdxAux, ih]

private lemma listGetD_mapIdxAux {α β : Type*} (f : ℕ → α → β) (l : List α) (i p : ℕ)
    (d1 : α) (d2 : β) (hp : p < l.length) :
    listGetD (listMapIdxAux f i l) p d2 = f (i + p) (listGetD l p d1) := by
  induction l generalizing i p with
  | nil => simp at hp
  | cons _ _ ih => cases p with
    | zero => rfl
    | succ p =>
        simp only [listMapIdxAux, listGetD]
        rw [ih (i + 1) p (Nat.lt_of_succ_lt_succ hp), show i + 1 + p = i + (p + 1) by omega]

private noncomputable def tpCos (U : TrigPoly) (t : ℝ) (p : ℕ) : ℝ :=
  epEval (listGetD U p ([], [])).1 t

private noncomputable def tpSin (U : TrigPoly) (t : ℝ) (p : ℕ) : ℝ :=
  epEval (listGetD U p ([], [])).2 t

private noncomputable def tpEval (U : TrigPoly) (x t : ℝ) : ℝ :=
  trigSum (tpCos U t) (tpSin U t) (U.length - 1) x

private lemma natFact_eq_factorial : ∀ n : ℕ, natFact n = Nat.factorial n
  | 0 => rfl
  | n + 1 => by simp [natFact, Nat.factorial_succ, natFact_eq_factorial n]

private lemma tendsto_epTermScaledCheck {D : ℕ} (hD : 0 < D) {m1 : ℕ} (hm1 : 0 < m1)
    (j1 : ℕ) (c1 : QFrac) (e2 : ExpPoly) (hok : (epTermScaledCheck D m1 j1 c1 e2).1 = true) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
        (qVal c1 * s ^ j1 * Real.exp (-(m1 : ℝ) * s)) * epEval e2 s)
      atTop (𝓝 (((epTermScaledCheck D m1 j1 c1 e2).2 : ℝ) / (D : ℝ))) := by
  induction e2 with
  | nil => simp [epTermScaledCheck, epEval_nil]
  | cons hd tl ih =>
      rcases hd with ⟨m2, j2, c2⟩
      simp only [epTermScaledCheck, Bool.and_eq_true, beq_iff_eq, natFact_eq_factorial] at hok ⊢
      set den := (c1.2 + 1) * (c2.2 + 1) * (m1 + m2) ^ (j1 + j2 + 1)
      set num := c1.1 * c2.1 * ((Nat.factorial (j1 + j2) : ℕ) : ℤ)
      have hm12 : 0 < m1 + m2 := Nat.add_pos_left hm1 m2
      have hmulD : ((D / den : ℕ) : ℝ) * (den : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hok.2)
      have hsplit (t : ℝ) : (∫ s in (0 : ℝ)..t,
          (qVal c1 * s ^ j1 * Real.exp (-(m1 : ℝ) * s)) * epEval ((m2, j2, c2) :: tl) s) =
          (qVal c1 * qVal c2) *
              (∫ s in (0 : ℝ)..t, s ^ (j1 + j2) * Real.exp (-((m1 + m2 : ℕ) : ℝ) * s)) +
            ∫ s in (0 : ℝ)..t, (qVal c1 * s ^ j1 * Real.exp (-(m1 : ℝ) * s)) * epEval tl s := by
        have := epEval_continuous tl
        rw [show (fun s ↦ (qVal c1 * s ^ j1 * Real.exp (-(m1 : ℝ) * s)) *
              epEval ((m2, j2, c2) :: tl) s) = fun s ↦ (qVal c1 * qVal c2) *
                (s ^ (j1 + j2) * Real.exp (-((m1 + m2 : ℕ) : ℝ) * s)) +
              (qVal c1 * s ^ j1 * Real.exp (-(m1 : ℝ) * s)) * epEval tl s by
            ext s; rw [epEval_cons, Nat.cast_add, neg_add, add_mul, Real.exp_add, pow_add]; ring,
          intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
            (Continuous.intervalIntegrable (by fun_prop) 0 t),
          intervalIntegral.integral_const_mul]
      simp_rw [hsplit]
      convert ((tendsto_integral_pow_mul_exp_neg hm12 (j1 + j2)).const_mul
        (qVal c1 * qVal c2)).add (ih hok.1) using 2
      have hne : ((c1.2 + 1 : ℕ) : ℝ) ≠ 0 ∧ ((c2.2 + 1 : ℕ) : ℝ) ≠ 0 ∧
          ((m1 + m2 : ℕ) : ℝ) ≠ 0 := by refine ⟨?_, ?_, ?_⟩ <;> positivity
      rw [show qVal c1 * qVal c2 * (((Nat.factorial (j1 + j2) : ℕ) : ℝ) /
            ((m1 + m2 : ℕ) : ℝ) ^ (j1 + j2 + 1)) = (num : ℝ) / (den : ℝ) by
          simp only [qVal, num, den]; field_simp [hne.1, hne.2.1, hne.2.2]; push_cast; ring,
        show (num : ℝ) / (den : ℝ) = (num : ℝ) * ((D / den : ℕ) : ℝ) / (D : ℝ) by
          rw [div_eq_div_iff (by positivity) (by positivity), ← hmulD]; ring,
        add_comm, ← add_div, Int.cast_add, Int.cast_mul, Int.cast_natCast]

private lemma tendsto_epPairScaledCheck {D : ℕ} (hD : 0 < D) (e1 e2 : ExpPoly)
    (h1 : epAllPosM e1 = true) (hok : (epPairScaledCheck D e1 e2).1 = true) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, epEval e1 s * epEval e2 s)
      atTop (𝓝 (((epPairScaledCheck D e1 e2).2 : ℝ) / (D : ℝ))) := by
  induction e1 with
  | nil => simp [epPairScaledCheck, epEval_nil]
  | cons hd tl ih =>
      rcases hd with ⟨m1, j1, c1⟩
      simp only [epAllPosM, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h1
      simp only [epPairScaledCheck, Bool.and_eq_true] at hok
      have hsplit (t : ℝ) : (∫ s in (0 : ℝ)..t, epEval ((m1, j1, c1) :: tl) s * epEval e2 s) =
          (∫ s in (0 : ℝ)..t, (qVal c1 * s ^ j1 * Real.exp (-(m1 : ℝ) * s)) * epEval e2 s) +
            ∫ s in (0 : ℝ)..t, epEval tl s * epEval e2 s := by
        have := epEval_continuous tl; have := epEval_continuous e2
        rw [show (fun s ↦ epEval ((m1, j1, c1) :: tl) s * epEval e2 s) = fun s ↦
              (qVal c1 * s ^ j1 * Real.exp (-(m1 : ℝ) * s)) * epEval e2 s +
              epEval tl s * epEval e2 s by ext s; rw [epEval_cons]; ring,
          intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
            (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      simp_rw [hsplit]
      convert (tendsto_epTermScaledCheck hD h1.1 j1 c1 e2 hok.1).add (ih h1.2 hok.2) using 2
      simp only [epPairScaledCheck, Int.cast_add, add_div]

private noncomputable def tpSqIntSum : ℕ → TrigPoly → ℝ → ℝ
  | _, [], _ => 0
  | k, (ap, bp) :: tl, t => (if k = 0 then 0 else (k : ℝ) ^ 2 *
      ∫ s in (0 : ℝ)..t, (epEval ap s ^ 2 + epEval bp s ^ 2)) + tpSqIntSum (k + 1) tl t

private lemma tpSqIntSum_eq_range (k : ℕ) (U : TrigPoly) (t : ℝ) :
    ∑ i ∈ Finset.range U.length, (if k + i = 0 then (0 : ℝ) else ((k + i : ℕ) : ℝ) ^ 2 *
        ∫ s in (0 : ℝ)..t, (tpCos U s i ^ 2 + tpSin U s i ^ 2)) = tpSqIntSum k U t := by
  induction U generalizing k with
  | nil => simp [tpSqIntSum]
  | cons hd tl ih =>
      rcases hd with ⟨ap, bp⟩
      rw [List.length_cons, Finset.sum_range_succ', add_comm, Nat.add_zero]
      simp only [tpSqIntSum]; congr 1
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (ih (k + 1))
      rw [show k + (i + 1) = k + 1 + i by omega]; rfl

private lemma tpSqIntSum_zero_eq (U : TrigPoly) (t : ℝ) :
    ∑ p ∈ Finset.range (U.length - 1 + 1), (p : ℝ) ^ 2 *
        ∫ s in (0 : ℝ)..t, (tpCos U s p ^ 2 + tpSin U s p ^ 2) = tpSqIntSum 0 U t := by
  cases U with
  | nil => simp [tpSqIntSum, tpCos, tpSin, listGetD]
  | cons hd tl =>
      rw [List.length_cons, Nat.add_sub_cancel, ← tpSqIntSum_eq_range 0 (hd :: tl) t]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [zero_add]; split_ifs with hp <;> [subst hp; rfl]; simp

private lemma tendsto_tpSqIntSum {D : ℕ} (hD : 0 < D) (k : ℕ) (U : TrigPoly)
    (hpos : tpPosFrom k U = true) (hok : (c0u4ScaledAux D k U).1 = true) :
    Tendsto (tpSqIntSum k U) atTop (𝓝 (((c0u4ScaledAux D k U).2 : ℝ) / (D : ℝ))) := by
  induction U generalizing k with
  | nil => simp [tpSqIntSum, c0u4ScaledAux]
  | cons hd tl ih =>
      rcases hd with ⟨ap, bp⟩
      simp only [tpPosFrom, Bool.and_eq_true] at hpos; simp only [c0u4ScaledAux] at hok ⊢
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, zero_add] at hok ⊢
        rw [show tpSqIntSum 0 ((ap, bp) :: tl) = tpSqIntSum 1 tl from
          funext fun _ ↦ by simp [tpSqIntSum]]; exact ih 1 hpos.2 hok
      · simp only [hk, ↓reduceIte, Bool.and_eq_true] at hpos hok ⊢
        have hint (t : ℝ) : (∫ s in (0 : ℝ)..t, (epEval ap s ^ 2 + epEval bp s ^ 2)) =
            (∫ s in (0 : ℝ)..t, epEval ap s * epEval ap s) +
              ∫ s in (0 : ℝ)..t, epEval bp s * epEval bp s := by
          have := epEval_continuous ap; have := epEval_continuous bp
          rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
            (Continuous.intervalIntegrable (by fun_prop) 0 t)]; simp only [sq]
        have hab := (tendsto_epPairScaledCheck hD ap ap hpos.1.1 hok.1.2).add
          (tendsto_epPairScaledCheck hD bp bp hpos.1.2 hok.2)
        simp_rw [← hint] at hab
        rw [show tpSqIntSum k ((ap, bp) :: tl) = fun t ↦ ((k : ℝ) ^ 2 *
            ∫ s in (0 : ℝ)..t, (epEval ap s ^ 2 + epEval bp s ^ 2)) + tpSqIntSum (k + 1) tl t by
          ext t; simp [tpSqIntSum, hk]]
        convert (hab.const_mul ((k : ℝ) ^ 2)).add (ih (k + 1) hpos.2 hok.1.1) using 2
        have hDR : (D : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring

private lemma trigSum_eq_of_ge {c s : ℕ → ℝ} {N M : ℕ} (hNM : N ≤ M)
    (hc : ∀ p, N < p → c p = 0) (hs : ∀ p, N < p → s p = 0) (x : ℝ) :
    trigSum c s N x = trigSum c s M x := by
  simp only [trigSum_apply]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun p _ hnot ↦ ?_
  have hgt : N < p := by simp only [Finset.mem_range] at hnot ⊢; omega
  simp [hc p hgt, hs p hgt]

private lemma tpCos_tpDeriv (U : TrigPoly) {p : ℕ} (hp : p < U.length) (t : ℝ) :
    tpCos (tpDeriv U) t p = (p : ℝ) * tpSin U t p := by
  simp [tpCos, tpSin, tpDeriv, listMapIdx, listGetD_mapIdxAux _ U 0 p ([], []) ([], []) hp,
    epEval_epScale, qVal]

private lemma tpSin_tpDeriv (U : TrigPoly) {p : ℕ} (hp : p < U.length) (t : ℝ) :
    tpSin (tpDeriv U) t p = -((p : ℝ) * tpCos U t p) := by
  simp [tpCos, tpSin, tpDeriv, listMapIdx, listGetD_mapIdxAux _ U 0 p ([], []) ([], []) hp,
    epEval_epScale, qVal]

private noncomputable def tpCosTerm (U V : TrigPoly) (r p q : ℕ) (t : ℝ) : ℝ :=
  (if p + q = r then (tpCos U t p * tpCos V t q - tpSin U t p * tpSin V t q) / 2 else 0) +
  (if natDiff p q = r then (tpCos U t p * tpCos V t q + tpSin U t p * tpSin V t q) / 2 else 0)

private noncomputable def tpSinTerm (U V : TrigPoly) (r p q : ℕ) (t : ℝ) : ℝ :=
  (if p + q = r then (tpCos U t p * tpSin V t q + tpSin U t p * tpCos V t q) / 2 else 0) +
  (if natDiff p q = r then (if q ≤ p then
      (tpSin U t p * tpCos V t q - tpCos U t p * tpSin V t q) / 2
    else (tpCos U t p * tpSin V t q - tpSin U t p * tpCos V t q) / 2) else 0)

private lemma epEval_tpMulPair (U V : TrigPoly) (r p q : ℕ) (acc : ExpPoly × ExpPoly) (t : ℝ) :
    epEval (tpMulPair U V r p q acc).1 t = epEval acc.1 t + tpCosTerm U V r p q t ∧
    epEval (tpMulPair U V r p q acc).2 t = epEval acc.2 t + tpSinTerm U V r p q t := by
  dsimp only [tpMulPair, tpCosTerm, tpSinTerm]; constructor <;> split_ifs <;>
    simp [epEval_epAdd, epEval_epScale, epEval_epMul, qVal, tpCos, tpSin] <;> ring

private lemma epEval_tpMul_inner (U V : TrigPoly) (r p n2 : ℕ) (acc : ExpPoly × ExpPoly) (t : ℝ) :
    let F := (List.range n2).foldl (fun acc2 q ↦ tpMulPair U V r p q acc2) acc
    epEval F.1 t = epEval acc.1 t + ∑ q ∈ Finset.range n2, tpCosTerm U V r p q t ∧
    epEval F.2 t = epEval acc.2 t + ∑ q ∈ Finset.range n2, tpSinTerm U V r p q t := by
  induction n2 with
  | zero => simp
  | succ n2 ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ]
      have hp := epEval_tpMulPair U V r p n2
        ((List.range n2).foldl (fun acc2 q ↦ tpMulPair U V r p q acc2) acc) t
      exact ⟨by rw [hp.1, ih.1]; ring, by rw [hp.2, ih.2]; ring⟩

private lemma epEval_tpMul_outer (U V : TrigPoly) (r n1 n2 : ℕ) (t : ℝ) :
    let G := (List.range n1).foldl
      (fun acc p ↦ (List.range n2).foldl (fun acc2 q ↦ tpMulPair U V r p q acc2) acc) ([], [])
    epEval G.1 t = ∑ p ∈ Finset.range n1, ∑ q ∈ Finset.range n2, tpCosTerm U V r p q t ∧
    epEval G.2 t = ∑ p ∈ Finset.range n1, ∑ q ∈ Finset.range n2, tpSinTerm U V r p q t := by
  induction n1 with
  | zero => simp [epEval_nil]
  | succ n1 ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ]
      have hin := epEval_tpMul_inner U V r n1 n2 ((List.range n1).foldl
        (fun acc p ↦ (List.range n2).foldl (fun acc2 q ↦ tpMulPair U V r p q acc2) acc)
        ([], [])) t
      exact ⟨by rw [hin.1, ih.1], by rw [hin.2, ih.2]⟩

private lemma epEval_tpMul (U V : TrigPoly) {r : ℕ}
    (hr : r < (U.length - 1) + (V.length - 1) + 1) (t : ℝ) :
    tpCos (tpMul U V) t r =
      trigMulCos (tpCos U t) (tpSin U t) (U.length - 1) (tpCos V t) (tpSin V t)
        (V.length - 1) r ∧
    tpSin (tpMul U V) t r =
      trigMulSin (tpCos U t) (tpSin U t) (U.length - 1) (tpCos V t) (tpSin V t)
        (V.length - 1) r := by
  simp only [tpCos, tpSin, trigMulCos, trigMulSin]
  rw [listGetD_eq_getD, List.getD_eq_getElem?_getD]
  simp only [tpMul, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
  simpa [tpCosTerm, tpSinTerm, tpCos, tpSin] using
    epEval_tpMul_outer U V r (U.length - 1 + 1) (V.length - 1 + 1) t

private lemma epEval_tpSub (U V : TrigPoly) {r : ℕ} (hr : r < max U.length V.length) (t : ℝ) :
    tpCos (tpSub U V) t r = tpCos U t r - tpCos V t r ∧
    tpSin (tpSub U V) t r = tpSin U t r - tpSin V t r := by
  simp only [tpCos, tpSin]; rw [listGetD_eq_getD, List.getD_eq_getElem?_getD]
  simp [tpSub, hr, epEval_epAdd, epEval_epScale, qVal]; constructor <;> ring

private lemma tpEval_tpAdd (U V : TrigPoly) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length) (x t : ℝ) :
    tpEval (tpAdd U V) x t = tpEval U x t + tpEval V x t := by
  have hlen : (tpAdd U V).length = max U.length V.length := by simp [tpAdd]
  let M := max U.length V.length - 1
  have hU' : tpEval U x t = trigSum (tpCos U t) (tpSin U t) M x := trigSum_eq_of_ge (by omega)
    (fun p hp ↦ by rw [tpCos, listGetD_length_le U (p := p) (by omega), epEval_nil])
    (fun p hp ↦ by rw [tpSin, listGetD_length_le U (p := p) (by omega), epEval_nil]) x
  have hV' : tpEval V x t = trigSum (tpCos V t) (tpSin V t) M x := trigSum_eq_of_ge (by omega)
    (fun p hp ↦ by rw [tpCos, listGetD_length_le V (p := p) (by omega), epEval_nil])
    (fun p hp ↦ by rw [tpSin, listGetD_length_le V (p := p) (by omega), epEval_nil]) x
  rw [hU', hV', tpEval, hlen]; simp only [trigSum_apply, M]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_lt : p < max U.length V.length := by simp only [Finset.mem_range] at hp; omega
  simp [tpCos, tpSin, listGetD_eq_getD, List.getD_eq_getElem?_getD, tpAdd, hp_lt,
    epEval_epAdd]; ring

private lemma tpEval_u0Trig (x t : ℝ) : tpEval u0Trig x t = Real.exp (-t) * Real.sin x := by
  simp [tpEval, u0Trig, tpCos, tpSin, trigSum_apply, Finset.sum_range_succ, listGetD,
    epEval_nil, epEval_cons, qVal]

private lemma trigMul_congr {c1 s1 c1' s1' c2 s2 c2' s2' : ℕ → ℝ} {N1 N2 r : ℕ}
    (hc1 : ∀ p ∈ Finset.range (N1 + 1), c1 p = c1' p)
    (hs1 : ∀ p ∈ Finset.range (N1 + 1), s1 p = s1' p)
    (hc2 : ∀ q ∈ Finset.range (N2 + 1), c2 q = c2' q)
    (hs2 : ∀ q ∈ Finset.range (N2 + 1), s2 q = s2' q) :
    trigMulCos c1 s1 N1 c2 s2 N2 r = trigMulCos c1' s1' N1 c2' s2' N2 r ∧
    trigMulSin c1 s1 N1 c2 s2 N2 r = trigMulSin c1' s1' N1 c2' s2' N2 r := by
  simp only [trigMulCos, trigMulSin]
  constructor <;> refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_ <;>
    rw [hc1 p hp, hs1 p hp, hc2 q hq, hs2 q hq]

private lemma bluesStep_tpBluesStep1 {t : ℝ} (ht : 0 < t) (U : TrigPoly) (hU : 1 ≤ U.length)
    (u : ℝ → ℝ → ℝ) (hu : ∀ s, 0 < s → ∀ y, u y s = tpEval U y s) (x : ℝ) :
    bluesStep (heatKernel1D 1) Real.sin (burgersKpzResidual 1 (-1)) u x t =
      tpEval (tpBluesStep1 U) x t := by
  let N := U.length - 1
  rw [bluesStep_trigSum one_pos ht u (fun p s ↦ tpCos U s p) (fun p s ↦ tpSin U s p) N
    (fun _ _ ↦ epEval_continuous _) (fun _ _ ↦ epEval_continuous _) hu x]
  let Ux := tpDeriv U; let R := tpSub (tpMul Ux Ux) (tpMul U Ux)
  have hUx_len : Ux.length = U.length := listMapIdxAux_length _ 0 U
  have hR_len : R.length = N + N + 1 := by simp [R, tpSub, tpMul, hUx_len, N]
  have hDR_len : (tpDuhamel R).length = N + N + 1 := by
    rw [tpDuhamel, listMapIdx, listMapIdxAux_length, hR_len]
  have hR_eval : ∀ r ∈ Finset.range (N + N + 1), ∀ s,
      tpCos R s r = burgersKpzResidualCos 1 (-1) (fun p ↦ tpCos U s p)
        (fun p ↦ tpSin U s p) N r ∧
      tpSin R s r = burgersKpzResidualSin 1 (-1) (fun p ↦ tpCos U s p)
        (fun p ↦ tpSin U s p) N r := by
    intro r hr s
    have hr_lt : r < N + N + 1 := Finset.mem_range.mp hr
    have hsub := epEval_tpSub (tpMul Ux Ux) (tpMul U Ux) (r := r)
      (by simp [tpMul, hUx_len]; omega) s
    have hm1 := epEval_tpMul Ux Ux (by rw [hUx_len]; exact hr_lt) s
    have hm2 := epEval_tpMul U Ux (by rw [hUx_len]; exact hr_lt) s
    rw [hUx_len] at hm1 hm2
    have hUx_c : ∀ p ∈ Finset.range (N + 1), tpCos Ux s p = (p : ℝ) * tpSin U s p :=
      fun p hp ↦ tpCos_tpDeriv U (by simp only [Finset.mem_range] at hp; omega) s
    have hUx_s : ∀ p ∈ Finset.range (N + 1), tpSin Ux s p = -((p : ℝ) * tpCos U s p) :=
      fun p hp ↦ tpSin_tpDeriv U (by simp only [Finset.mem_range] at hp; omega) s
    have hc1 := trigMul_congr (r := r) hUx_c hUx_s hUx_c hUx_s
    have hc2 := trigMul_congr (c1 := tpCos U s) (s1 := tpSin U s)
      (N1 := N) (r := r) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hUx_c hUx_s
    rw [burgersKpzResidualCos, burgersKpzResidualSin]
    exact ⟨by rw [hsub.1, hm1.1, hm2.1, hc1.1, hc2.1]; ring,
           by rw [hsub.2, hm1.2, hm2.2, hc1.2, hc2.2]; ring⟩
  have hduhamel : trigSum
      (fun r ↦ ∫ s in (0 : ℝ)..t,
        burgersKpzResidualCos 1 (-1) (fun p ↦ tpCos U s p) (fun p ↦ tpSin U s p) N r *
          Real.exp (-(r : ℝ) ^ 2 * 1 * (t - s)))
      (fun r ↦ ∫ s in (0 : ℝ)..t,
        burgersKpzResidualSin 1 (-1) (fun p ↦ tpCos U s p) (fun p ↦ tpSin U s p) N r *
          Real.exp (-(r : ℝ) ^ 2 * 1 * (t - s))) (N + N) x = tpEval (tpDuhamel R) x t := by
    rw [tpEval, hDR_len, Nat.add_one_sub_one, trigSum_apply, trigSum_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrR : r < R.length := by rw [hR_len]; exact Finset.mem_range.mp hr
    rw [show (fun s ↦ burgersKpzResidualCos 1 (-1) (fun p ↦ tpCos U s p)
            (fun p ↦ tpSin U s p) N r * Real.exp (-(r : ℝ) ^ 2 * 1 * (t - s))) =
          fun s ↦ epEval (listGetD R r ([], [])).1 s * Real.exp (-((r * r : ℕ) : ℝ) * (t - s))
        from funext fun s ↦ by rw [← (hR_eval r hr s).1, tpCos]; push_cast; ring_nf,
      show (fun s ↦ burgersKpzResidualSin 1 (-1) (fun p ↦ tpCos U s p)
            (fun p ↦ tpSin U s p) N r * Real.exp (-(r : ℝ) ^ 2 * 1 * (t - s))) =
          fun s ↦ epEval (listGetD R r ([], [])).2 s * Real.exp (-((r * r : ℕ) : ℝ) * (t - s))
        from funext fun s ↦ by rw [← (hR_eval r hr s).2, tpSin]; push_cast; ring_nf,
      integral_epDuhamel (r * r), integral_epDuhamel (r * r)]
    simp only [tpCos, tpSin, tpDuhamel, listMapIdx,
      listGetD_mapIdxAux _ R 0 r ([], []) ([], []) hrR, zero_add]
  rw [hduhamel, show Real.exp (-(1 : ℝ) * t) * Real.sin x = tpEval u0Trig x t by
      simp [tpEval_u0Trig], ← tpEval_tpAdd u0Trig (tpDuhamel R) (by decide) (by omega)]; rfl

private lemma exp_neg_nat (n : ℕ) (t : ℝ) : Real.exp (-(n : ℝ) * t) = Real.exp (-t) ^ n := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma periodicBluesTwo_benchmark_eq (x t : ℝ) :
    periodicBluesTwo 1 1 (-1) x t = tpEval u2Trig x t := by
  simp only [periodicBluesTwo_apply, a0Blues_apply, a1Blues_apply, b1Blues_apply, a2Blues_apply,
    b2Blues_apply, a3Blues_apply, b3Blues_apply, a4Blues_apply, b4Blues_apply, tpEval, u2Trig,
    tpCos, tpSin, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one,
    trigSum_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    listGetD, epEval_nil, epEval_cons, qVal, qf]
  have h2 := exp_neg_nat 2 t; have h3 := exp_neg_nat 3 t; have h4 := exp_neg_nat 4 t
  have h5 := exp_neg_nat 5 t; have h6 := exp_neg_nat 6 t; have h8 := exp_neg_nat 8 t
  have h9 := exp_neg_nat 9 t; have h16 := exp_neg_nat 16 t
  push_cast at h2 h3 h4 h5 h6 h8 h9 h16 ⊢
  simp only [zero_mul, Real.cos_zero, Real.sin_zero, pow_zero, pow_one, one_mul, mul_one,
    h2, h3, h4, h5, h6, h8, h9, h16]
  norm_num; ring

private lemma bluesIter_three_benchmark (x t : ℝ) (ht : 0 < t) :
    bluesIter (heatKernel1D 1) Real.sin (burgersKpzResidual 1 (-1)) 3 x t =
      tpEval u3Trig x t := by
  rw [bluesIter_succ, bluesStep_congr_pos ht fun s hs0 z ↦
      (bluesIter_periodic_two one_pos hs0 1 (-1) z).trans (periodicBluesTwo_benchmark_eq z s)]
  exact bluesStep_tpBluesStep1 ht u2Trig (by decide) _ (fun _ _ _ ↦ rfl) x

private lemma fourierComplexCoeff_zero_trigSum (c s : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    fourierComplexCoeff 0 (fun x _ ↦ trigSum c s M x) t = ((c 0 : ℝ) : ℂ) := by
  rw [fourierComplexCoeff_apply]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    intervalIntegral.integral_ofReal, integral_trigSum_symm]
  push_cast; field_simp [Real.pi_ne_zero]

/-- Exact rational asymptotic size excess $\Delta^{(3)} = 9818293/40550400 \approx 0.242125676$
at $D = \alpha = 1, \beta = -1$. -/
@[expose] noncomputable def sizeExcessBluesThreeVal : ℝ := 9818293 / 40550400

theorem sizeExcessBluesThreeVal_def : sizeExcessBluesThreeVal = 9818293 / 40550400 := rfl

@[simp] theorem sizeExcessBluesThreeVal_apply :
    sizeExcessBluesThreeVal = 9818293 / 40550400 := rfl

/-- Exact rational asymptotic size excess $\Delta^{(4)} \approx 0.235822159$ at
$D = \alpha = 1, \beta = -1$. -/
@[expose] noncomputable def sizeExcessBluesFourVal : ℝ :=
  783426724572559095135349494055765093820463409 /
    3322108186398257987231020009530877752115200000

theorem sizeExcessBluesFourVal_def : sizeExcessBluesFourVal =
    783426724572559095135349494055765093820463409 /
      3322108186398257987231020009530877752115200000 := rfl

@[simp] theorem sizeExcessBluesFourVal_apply : sizeExcessBluesFourVal =
    783426724572559095135349494055765093820463409 /
      3322108186398257987231020009530877752115200000 := rfl

/-- Asymptotic size excess limit for the third BLUES iterate at $D = \alpha = 1, \beta = -1$. -/
theorem tendsto_sizeExcessBluesThree :
    Tendsto (fun t ↦ fourierComplexCoeff 0
        (bluesIter (heatKernel1D 1) Real.sin (burgersKpzResidual 1 (-1)) 3) t)
      atTop (𝓝 (sizeExcessBluesThreeVal : ℂ)) := by
  have hlim : Tendsto (fun t ↦ tpCos u3Trig t 0) atTop (𝓝 sizeExcessBluesThreeVal) := by
    have hq := qVal_eq_of_qEq u3_limit_check.2
    rw [qVal_qf _ (by norm_num)] at hq
    convert tendsto_epEval_epLimit _ u3_limit_check.1 using 2
    · rfl
    · rw [hq, sizeExcessBluesThreeVal_apply]; norm_num
  refine hlim.ofReal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [fourierComplexCoeff_congr_time fun x ↦ bluesIter_three_benchmark x t ht]
  exact (fourierComplexCoeff_zero_trigSum (tpCos u3Trig t) (tpSin u3Trig t)
    (u3Trig.length - 1) t).symm

/-- Asymptotic size excess limit for the fourth BLUES iterate at $D = \alpha = 1, \beta = -1$. -/
theorem tendsto_sizeExcessBluesFour :
    Tendsto (fun t ↦ fourierComplexCoeff 0
        (bluesIter (heatKernel1D 1) Real.sin (burgersKpzResidual 1 (-1)) 4) t)
      atTop (𝓝 (sizeExcessBluesFourVal : ℂ)) := by
  have hD : 0 < c0u4MasterD := by decide
  have hcheck := c0u4_limit_check
  have hlim : Tendsto (fun t ↦ (1 / 2 : ℝ) * tpSqIntSum 0 u3Trig t) atTop
      (𝓝 sizeExcessBluesFourVal) := by
    convert (tendsto_tpSqIntSum hD 0 u3Trig u3_pos_check hcheck.1).const_mul (1 / 2 : ℝ) using 2
    have hcast : ((c0u4ScaledAux c0u4MasterD 0 u3Trig).2 : ℝ) *
        (3322108186398257987231020009530877752115200000 : ℝ) =
        2 * (c0u4MasterD : ℝ) * (783426724572559095135349494055765093820463409 : ℝ) := by
      exact_mod_cast hcheck.2
    have hDR : (c0u4MasterD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
    rw [sizeExcessBluesFourVal_apply]; field_simp; linarith
  refine hlim.ofReal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [bluesIter_succ, @fourierComplexCoeff_zero_bluesStep_trigSum 1 1 (-1) t one_pos ht
      (bluesIter (heatKernel1D 1) Real.sin (burgersKpzResidual 1 (-1)) 3)
      (fun p s ↦ tpCos u3Trig s p) (fun p s ↦ tpSin u3Trig s p) (u3Trig.length - 1)
      (fun _ _ ↦ epEval_continuous _) (fun _ _ ↦ epEval_continuous _)
      (fun s hs0 y ↦ bluesIter_three_benchmark y s hs0), tpSqIntSum_zero_eq u3Trig t]
  congr 1; norm_num

/-- Benchmark asymptotic size excess sequence ($n = 0, 1, 2, 3, 4$) at $D = \alpha = 1$,
$\beta = -1$, matching Section 5.2. -/
theorem sizeExcessBlues_benchmark_seq :
    Tendsto (fun t ↦ fourierComplexCoeff 0
        (bluesIter (heatKernel1D 1) Real.sin (burgersKpzResidual 1 (-1)) 0) t)
      atTop (𝓝 (0 : ℂ)) ∧
    Tendsto (fun t ↦ fourierComplexCoeff 0
        (bluesIter (heatKernel1D 1) Real.sin (burgersKpzResidual 1 (-1)) 1) t)
      atTop (𝓝 (((1 / 4 : ℝ) : ℂ))) ∧
    Tendsto (fun t ↦ fourierComplexCoeff 0
        (bluesIter (heatKernel1D 1) Real.sin (burgersKpzResidual 1 (-1)) 2) t)
      atTop (𝓝 (((25 / 96 : ℝ) : ℂ))) ∧
    Tendsto (fun t ↦ fourierComplexCoeff 0
        (bluesIter (heatKernel1D 1) Real.sin (burgersKpzResidual 1 (-1)) 3) t)
      atTop (𝓝 (sizeExcessBluesThreeVal : ℂ)) ∧
    Tendsto (fun t ↦ fourierComplexCoeff 0
        (bluesIter (heatKernel1D 1) Real.sin (burgersKpzResidual 1 (-1)) 4) t)
      atTop (𝓝 (sizeExcessBluesFourVal : ℂ)) ∧
    |(25 : ℝ) / 96 - 0.2604| < (10 : ℝ) ^ (-4 : ℤ) ∧
    |sizeExcessBluesThreeVal - 0.2421| < (10 : ℝ) ^ (-4 : ℤ) ∧
    |sizeExcessBluesFourVal - 0.2358| < (10 : ℝ) ^ (-4 : ℤ) := by
  refine ⟨tendsto_sizeExcessBluesIter_zero one_pos 1 (-1),
    by convert tendsto_sizeExcessBluesIter_one one_pos 1 (-1) using 3; norm_num,
    by convert tendsto_sizeExcessBluesIter_two one_pos 1 (-1) using 3; norm_num,
    tendsto_sizeExcessBluesThree, tendsto_sizeExcessBluesFour, by norm_num,
    by rw [sizeExcessBluesThreeVal_apply]; norm_num,
    by rw [sizeExcessBluesFourVal_apply]; norm_num⟩

end

end Papers.arxiv_2103_08356
