module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Fourth-Order Central Finite Difference Approximation

This module formalizes Appendix A (``) of Białończyk, Gómez-Ruiz, and del Campo,
*Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature:
Exact Results*, New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`), establishing linearity,
polynomial exactness up to degree five, leading-order error $-8\,\Delta x^4$ on $x^6$, and
fourth-order $\mathcal{O}(\Delta x^4)$ convergence to $f''(x)$ for $C^6$ functions.

## Main declarations

* `Papers.arxiv_2105_05055.fourthOrderCentralSecondDiff`: five-point fourth-order central
  finite difference operator for the second derivative.
* `Papers.arxiv_2105_05055.fourthOrderCentralSecondDiff_polynomial_eq_of_natDegree_le_five`,
  `Papers.arxiv_2105_05055.fourthOrderCentralSecondDiff_polynomial_eq`,
  `Papers.arxiv_2105_05055.fourthOrderCentralSecondDiff_X_pow_five`: exactness on all real
  polynomials of degree at most $5$.
* `Papers.arxiv_2105_05055.fourthOrderCentralSecondDiff_X_pow_six_sub`: leading-order truncation
  error $-8\,\Delta x^4$ on $X^6$.
* `Papers.arxiv_2105_05055.fourthOrderCentralSecondDiff_sub_iteratedDeriv_isBigO`: fourth-order
  $\mathcal{O}(\Delta x^4)$ convergence to `iteratedDeriv 2 f x` along `𝓝[≠] 0` for $C^6$
  functions.

## Source correspondence

* Appendix A (``): `fourthOrderCentralSecondDiff`,
  `fourthOrderCentralSecondDiff_polynomial_eq`, `fourthOrderCentralSecondDiff_X_pow_five`,
  `fourthOrderCentralSecondDiff_X_pow_six_sub`,
  `fourthOrderCentralSecondDiff_sub_iteratedDeriv_isBigO`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter
open scoped Asymptotics Topology

namespace Papers.arxiv_2105_05055

/-- Five-point fourth-order central finite difference approximation to the second derivative
$f''(x)$ at step size `Δx`. -/
def fourthOrderCentralSecondDiff (f : ℝ → ℝ) (x Δx : ℝ) : ℝ :=
  (1 / Δx ^ 2) *
    (-(1 / 12 : ℝ) * f (x - 2 * Δx) + (4 / 3 : ℝ) * f (x - Δx) - (5 / 2 : ℝ) * f x +
      (4 / 3 : ℝ) * f (x + Δx) - (1 / 12 : ℝ) * f (x + 2 * Δx))

/-- Definitional expansion of `fourthOrderCentralSecondDiff`. -/
theorem fourthOrderCentralSecondDiff_def (f : ℝ → ℝ) (x Δx : ℝ) :
    fourthOrderCentralSecondDiff f x Δx = (1 / Δx ^ 2) *
      (-(1 / 12 : ℝ) * f (x - 2 * Δx) + (4 / 3 : ℝ) * f (x - Δx) - (5 / 2 : ℝ) * f x +
        (4 / 3 : ℝ) * f (x + Δx) - (1 / 12 : ℝ) * f (x + 2 * Δx)) := by rfl

/-- Additivity of `fourthOrderCentralSecondDiff` in the function argument. -/
theorem fourthOrderCentralSecondDiff_add (f g : ℝ → ℝ) (x Δx : ℝ) :
    fourthOrderCentralSecondDiff (fun t ↦ f t + g t) x Δx =
      fourthOrderCentralSecondDiff f x Δx + fourthOrderCentralSecondDiff g x Δx := by
  simp only [fourthOrderCentralSecondDiff_def]; ring

/-- Subtraction compatibility of `fourthOrderCentralSecondDiff` in the function argument. -/
theorem fourthOrderCentralSecondDiff_sub (f g : ℝ → ℝ) (x Δx : ℝ) :
    fourthOrderCentralSecondDiff (fun t ↦ f t - g t) x Δx =
      fourthOrderCentralSecondDiff f x Δx - fourthOrderCentralSecondDiff g x Δx := by
  simp only [fourthOrderCentralSecondDiff_def]; ring

/-- Homogeneity of `fourthOrderCentralSecondDiff` under scalar multiplication. -/
theorem fourthOrderCentralSecondDiff_const_mul (c : ℝ) (f : ℝ → ℝ) (x Δx : ℝ) :
    fourthOrderCentralSecondDiff (fun t ↦ c * f t) x Δx =
      c * fourthOrderCentralSecondDiff f x Δx := by
  simp only [fourthOrderCentralSecondDiff_def]; ring

/-- Vanishing of `fourthOrderCentralSecondDiff` on constant functions. -/
@[simp]
theorem fourthOrderCentralSecondDiff_const (c x Δx : ℝ) :
    fourthOrderCentralSecondDiff (fun _ ↦ c) x Δx = 0 := by
  simp only [fourthOrderCentralSecondDiff_def]; ring

private theorem fourthOrderCentralSecondDiff_monomial_zero {k : ℕ} (hk : k ≤ 5) {Δx : ℝ}
    (hΔ : Δx ≠ 0) :
    fourthOrderCentralSecondDiff (fun t ↦ t ^ k) 0 Δx = if k = 2 then 2 else 0 := by
  rw [fourthOrderCentralSecondDiff_def]; interval_cases k
  · rw [ite_eq_right_iff.mpr (by decide)]; simp only [zero_sub, zero_add, pow_zero, mul_one]; ring
  · rw [ite_eq_right_iff.mpr (by decide)]; simp only [zero_sub, zero_add, pow_one]; ring
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; simp only [zero_sub, zero_add]
    field_simp [hΔ]; ring
  · rw [ite_eq_right_iff.mpr (by decide)]; simp only [zero_sub, zero_add]; ring
  · rw [ite_eq_right_iff.mpr (by decide)]; simp only [zero_sub, zero_add]; field_simp [hΔ]; ring
  · rw [ite_eq_right_iff.mpr (by decide)]; simp only [zero_sub, zero_add]; ring

/-- Exactness of `fourthOrderCentralSecondDiff` on all real polynomials of degree at most `5`
whenever `Δx ≠ 0`. -/
theorem fourthOrderCentralSecondDiff_polynomial_eq_of_natDegree_le_five {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ 5) (x : ℝ) {Δx : ℝ} (hΔ : Δx ≠ 0) :
    fourthOrderCentralSecondDiff (fun t ↦ P.eval t) x Δx =
      (Polynomial.derivative (Polynomial.derivative P)).eval x := by
  let Q := Polynomial.taylor x P
  have hQ_deg : Q.natDegree ≤ 5 := by simpa [Q, Polynomial.natDegree_taylor] using hdeg
  have hf (t : ℝ) : P.eval t = ∑ k ∈ Finset.range 6, Q.coeff k * (t - x) ^ k := by
    have h1 : P.eval (x + (t - x)) = Q.eval (t - x) := by
      rw [add_comm, ← Polynomial.taylor_eval x P (t - x)]
    rw [add_sub_cancel] at h1; rw [h1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
  rw [fourthOrderCentralSecondDiff_def,
    hf (x - 2 * Δx), hf (x - Δx), hf x, hf (x + Δx), hf (x + 2 * Δx)]
  have hlin : (1 / Δx ^ 2) *
        (-(1 / 12 : ℝ) * ∑ k ∈ Finset.range 6, Q.coeff k * (x - 2 * Δx - x) ^ k +
          (4 / 3 : ℝ) * ∑ k ∈ Finset.range 6, Q.coeff k * (x - Δx - x) ^ k -
          (5 / 2 : ℝ) * ∑ k ∈ Finset.range 6, Q.coeff k * (x - x) ^ k +
          (4 / 3 : ℝ) * ∑ k ∈ Finset.range 6, Q.coeff k * (x + Δx - x) ^ k -
          (1 / 12 : ℝ) * ∑ k ∈ Finset.range 6, Q.coeff k * (x + 2 * Δx - x) ^ k) =
      ∑ k ∈ Finset.range 6, Q.coeff k * fourthOrderCentralSecondDiff (fun t ↦ t ^ k) 0 Δx := by
    simp only [fourthOrderCentralSecondDiff_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show x - 2 * Δx - x = 0 - 2 * Δx by ring, show x - Δx - x = 0 - Δx by ring,
      sub_self x, show x + Δx - x = 0 + Δx by ring, show x + 2 * Δx - x = 0 + 2 * Δx by ring]; ring
  rw [hlin, Finset.sum_eq_single 2]
  · rw [fourthOrderCentralSecondDiff_monomial_zero (by omega) hΔ,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_comm, Polynomial.taylor_coeff]
    simpa [Polynomial.eval_smul, nsmul_eq_mul, Nat.factorial_two, Function.iterate_succ_apply',
      Function.iterate_zero_apply] using congrArg (fun p : Polynomial ℝ ↦ p.eval x)
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := 2)) P)
  · intro k hk hk2
    rw [fourthOrderCentralSecondDiff_monomial_zero (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hΔ,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk2), mul_zero]
  · intro h2; exact absurd (Finset.mem_range.mpr (by omega)) h2

/-- Exactness of `fourthOrderCentralSecondDiff` on all real polynomials of degree at most `4`
whenever `Δx ≠ 0`. -/
theorem fourthOrderCentralSecondDiff_polynomial_eq {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 4)
    (x : ℝ) {Δx : ℝ} (hΔ : Δx ≠ 0) :
    fourthOrderCentralSecondDiff (fun t ↦ P.eval t) x Δx =
      (Polynomial.derivative (Polynomial.derivative P)).eval x :=
  fourthOrderCentralSecondDiff_polynomial_eq_of_natDegree_le_five (hdeg.trans (by omega)) x hΔ

/-- Exactness of `fourthOrderCentralSecondDiff` on the quintic monomial `Polynomial.X ^ 5`
whenever `Δx ≠ 0`. -/
theorem fourthOrderCentralSecondDiff_X_pow_five (x : ℝ) {Δx : ℝ} (hΔ : Δx ≠ 0) :
    fourthOrderCentralSecondDiff (fun t ↦ (Polynomial.X ^ 5 : Polynomial ℝ).eval t) x Δx =
      (Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ 5 : Polynomial ℝ))).eval x :=
  fourthOrderCentralSecondDiff_polynomial_eq_of_natDegree_le_five (by simp) x hΔ

/-- Leading-order error of `fourthOrderCentralSecondDiff` on `Polynomial.X ^ 6` equals `-8 * Δx ^ 4`
whenever `Δx ≠ 0`. -/
theorem fourthOrderCentralSecondDiff_X_pow_six_sub (x : ℝ) {Δx : ℝ} (hΔ : Δx ≠ 0) :
    fourthOrderCentralSecondDiff (fun t ↦ (Polynomial.X ^ 6 : Polynomial ℝ).eval t) x Δx -
      (Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ 6 : Polynomial ℝ))).eval x =
      -8 * Δx ^ 4 := by
  have hd2 :
      (Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ 6 : Polynomial ℝ))).eval x =
        30 * x ^ 4 := by simp; ring
  rw [hd2, fourthOrderCentralSecondDiff_def]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]; field_simp [hΔ]; ring

/-- Fourth-order $\mathcal{O}(\Delta x^4)$ convergence of `fourthOrderCentralSecondDiff` on any
$C^6$ function `f : ℝ → ℝ` along `𝓝[≠] 0`. -/
theorem fourthOrderCentralSecondDiff_sub_iteratedDeriv_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiff ℝ 6 f) :
    (fun Δx ↦ fourthOrderCentralSecondDiff f x Δx - iteratedDeriv 2 f x) =O[𝓝[≠] (0 : ℝ)]
      (fun Δx ↦ Δx ^ 4) := by
  let P : Polynomial ℝ := ∑ k ∈ Finset.range 6,
    Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDeriv k f x) * (Polynomial.X - Polynomial.C x) ^ k
  have hP_deg : P.natDegree ≤ 5 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le.trans (by simp)).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hP_deriv2 :
      (Polynomial.derivative (Polynomial.derivative P)).eval x = iteratedDeriv 2 f x := by
    have hP_shift : P.comp (Polynomial.X + Polynomial.C x) = ∑ k ∈ Finset.range 6,
        Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDeriv k f x) * Polynomial.X ^ k := by
      simp [P, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
    have htay_coeff :
        (Polynomial.taylor x P).coeff 2 = ((2 : ℕ).factorial : ℝ)⁻¹ * iteratedDeriv 2 f x := by
      change (P.comp (Polynomial.X + Polynomial.C x)).coeff 2 = _
      rw [hP_shift, Polynomial.finsetSum_coeff, Finset.sum_eq_single 2]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · intro k _ hk2
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hk2.symm)]
      · intro h2; exact absurd (Finset.mem_range.mpr (by omega)) h2
    rw [Polynomial.taylor_coeff] at htay_coeff
    have hfac := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := 2)) P)
    simp only [nsmul_eq_mul, Nat.factorial_two, Function.iterate_succ_apply',
      Function.iterate_zero_apply] at hfac
    have hfac2 : (2 : ℝ) * (Polynomial.hasseDeriv 2 P).eval x =
        (Polynomial.derivative (Polynomial.derivative P)).eval x := by simpa using hfac
    rw [htay_coeff] at hfac2; norm_num at hfac2; linarith
  have hrem_O : ∀ c : ℝ,
      (fun Δx ↦ f (x + c * Δx) - P.eval (x + c * Δx)) =O[𝓝[≠] (0 : ℝ)] (fun Δx ↦ Δx ^ 6) := by
    intro c
    have hcont : Continuous (fun Δx : ℝ ↦ x + c * Δx) := by fun_prop
    have hcomp : Tendsto (fun Δx : ℝ ↦ x + c * Δx) (𝓝[≠] (0 : ℝ)) (𝓝 x) :=
      Tendsto.mono_left (by simpa using hcont.tendsto 0) nhdsWithin_le_nhds
    have hsub := (taylor_isLittleO_univ hf (x₀ := x)).comp_tendsto hcomp
    have hP_eq : ∀ y : ℝ, P.eval y = taylorWithinEval f 5 Set.univ x y := fun y ↦ by
      rw [taylor_within_apply]; dsimp [P]; rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [iteratedDerivWithin_univ]; ring
    have hterm6 : (fun Δx : ℝ ↦ (c * Δx) ^ 6) =O[𝓝[≠] (0 : ℝ)] (fun Δx ↦ Δx ^ 6) := by
      rw [show (fun Δx : ℝ ↦ (c * Δx) ^ 6) = fun Δx ↦ c ^ 6 * Δx ^ 6 from
        funext fun Δx ↦ mul_pow c Δx 6]
      exact (Asymptotics.isBigO_refl _ _).const_mul_left (c ^ 6)
    have htay6 : (fun Δx ↦ f (x + c * Δx) - taylorWithinEval f 6 Set.univ x (x + c * Δx))
        =o[𝓝[≠] (0 : ℝ)] (fun Δx ↦ Δx ^ 6) :=
      (hsub.congr (fun _ ↦ rfl) (fun _ ↦ by simp [add_sub_cancel_left])).trans_isBigO hterm6
    have hdiff_O : (fun Δx ↦ taylorWithinEval f 6 Set.univ x (x + c * Δx) - P.eval (x + c * Δx))
        =O[𝓝[≠] (0 : ℝ)] (fun Δx ↦ Δx ^ 6) := by
      have heq : (fun Δx ↦ taylorWithinEval f 6 Set.univ x (x + c * Δx) - P.eval (x + c * Δx)) =
          fun Δx ↦ (((Nat.factorial 6 : ℝ)⁻¹ * c ^ 6 * iteratedDeriv 6 f x)) * Δx ^ 6 := by
        funext Δx
        rw [hP_eq (x + c * Δx), taylor_within_apply, taylor_within_apply, Finset.sum_range_succ]
        simp [iteratedDerivWithin_univ, smul_eq_mul]; ring
      rw [heq]; exact (Asymptotics.isBigO_refl _ _).const_mul_left _
    exact (htay6.isBigO.add hdiff_O).congr'
      (Eventually.of_forall fun Δx ↦ by simp [sub_add_sub_cancel])
      (Eventually.of_forall fun _ ↦ rfl)
  let R (c : ℝ) (Δx : ℝ) : ℝ := f (x + c * Δx) - P.eval (x + c * Δx)
  have hcomb : (fun Δx ↦ -(1 / 12 : ℝ) * R (-2) Δx + (4 / 3 : ℝ) * R (-1) Δx -
      (5 / 2 : ℝ) * R 0 Δx + (4 / 3 : ℝ) * R 1 Δx - (1 / 12 : ℝ) * R 2 Δx) =O[𝓝[≠] (0 : ℝ)]
      (fun Δx ↦ Δx ^ 6) :=
    (((((hrem_O (-2)).const_mul_left _).add ((hrem_O (-1)).const_mul_left _)).sub
      ((hrem_O 0).const_mul_left _)).add ((hrem_O 1).const_mul_left _)).sub
      ((hrem_O 2).const_mul_left _)
  refine ((Asymptotics.isBigO_refl (fun Δx : ℝ ↦ 1 / Δx ^ 2) (𝓝[≠] 0)).mul hcomb).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with Δx hΔ
    have hP_exact : fourthOrderCentralSecondDiff (fun t ↦ P.eval t) x Δx = iteratedDeriv 2 f x :=
      (fourthOrderCentralSecondDiff_polynomial_eq_of_natDegree_le_five hP_deg x hΔ).trans hP_deriv2
    rw [← hP_exact, fourthOrderCentralSecondDiff_def, fourthOrderCentralSecondDiff_def]
    dsimp [R]; simp only [neg_mul, one_mul, zero_mul, add_zero, ← sub_eq_add_neg]; ring
  · filter_upwards [self_mem_nhdsWithin] with Δx hΔ; field_simp [hΔ]

end Papers.arxiv_2105_05055
