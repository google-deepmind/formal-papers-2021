module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09039.KahlerModelBridge

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Large-`p` Asymptotic Flatness of the Explicit Theta Construction

Formalization of the large-`p` asymptotic flatness of the explicit theta-function band model of
Section 6 (`main.tex:405–409, 513`) of Mera and Ozawa (`arXiv:2107.09039v2`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact 2D Poisson expansion of the Bergman kernel diagonal**: for all `p : ℕ+`, `τ : ℍ`, and
   `k : Fin 2 → ℝ`,
   `B_p(k) = √(p / (2 Im τ)) * (1 + explicitBergmanRemainder p τ k)`,
   where all `k₂`-dependence in the Gaussian amplitude cancels identically.
2. **Smoothness and uniform exponential `C²` decay**: `explicitBergmanRemainder p τ` is `C²`
   with uniform-in-`k` exponential bounds `|r_p| ≤ C₀ e^{-βp}`, `‖Dr_p‖ ≤ C₀ p e^{-βp}`, and
   `‖D²r_p‖ ≤ C₀ p² e^{-βp}` for `β > 0`.
3. **Asymptotic flatness & Kähler property for large `p`**: uniform convergence
   `(1/p) pullbackFSSymp12 (explicitThetaBasis p τ) τ → 1/(4π)` and
   `(1/p) pullbackFSMetric (explicitThetaBasis p τ) τ → flatKahlerMetric 1 τ`, hence
   `IsKahlerBand p (explicitBandProjector p τ)` for all sufficiently large `p`.
-/

namespace Papers.arxiv_2107_09039

public section
noncomputable section

open ComplexConjugate Finset
open scoped ContDiff UpperHalfPlane

/-- Oscillatory Bergman kernel remainder `r_p(k)` in the 2D Poisson summation expansion of
`bergmanDiag (hStar 1 τ) p (explicitThetaBasis p τ) τ k`. -/
@[expose] def explicitBergmanRemainder (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) : ℝ :=
  ∑' rs : {q : ℤ × ℤ // q ≠ (0, 0)},
    (-1 : ℝ) ^ ((p : ℤ) * rs.1.1 * rs.1.2) *
      Real.exp (-Real.pi * (p : ℝ) / (2 * τ.im) *
        Complex.normSq ((rs.1.1 : ℂ) - (rs.1.2 : ℂ) * (τ : ℂ))) *
      Real.cos ((p : ℝ) * (rs.1.2 * k 0 + rs.1.1 * k 1))

theorem explicitBergmanRemainder_def :
    explicitBergmanRemainder = fun (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) ↦
      ∑' rs : {q : ℤ × ℤ // q ≠ (0, 0)},
        (-1 : ℝ) ^ ((p : ℤ) * rs.1.1 * rs.1.2) *
          Real.exp (-Real.pi * (p : ℝ) / (2 * τ.im) *
            Complex.normSq ((rs.1.1 : ℂ) - (rs.1.2 : ℂ) * (τ : ℂ))) *
          Real.cos ((p : ℝ) * (rs.1.2 * k 0 + rs.1.1 * k 1)) := rfl

@[simp] theorem explicitBergmanRemainder_apply (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    explicitBergmanRemainder p τ k =
      ∑' rs : {q : ℤ × ℤ // q ≠ (0, 0)},
        (-1 : ℝ) ^ ((p : ℤ) * rs.1.1 * rs.1.2) *
          Real.exp (-Real.pi * (p : ℝ) / (2 * τ.im) *
            Complex.normSq ((rs.1.1 : ℂ) - (rs.1.2 : ℂ) * (τ : ℂ))) *
          Real.cos ((p : ℝ) * (rs.1.2 * k 0 + rs.1.1 * k 1)) := rfl

/-! ### 1. Elementary Quadratic Lower Bounds and 2D Gaussian Summability -/

private lemma normSq_int_sub_tau_ge (τ : ℍ) (r s : ℝ) :
    (τ.im ^ 2 / (4 * (τ.re ^ 2 + τ.im ^ 2 + 1))) * (r ^ 2 + s ^ 2) ≤
      Complex.normSq ((r : ℂ) - (s : ℂ) * (τ : ℂ)) := by
  let D : ℝ := τ.re ^ 2 + τ.im ^ 2 + 1
  have hD : 0 < D := by positivity
  let α : ℝ := τ.im ^ 2 / (2 * D)
  have hα_pos : 0 < α := div_pos (sq_pos_of_pos τ.im_pos) (by positivity)
  have hα_le : α ≤ 1 := by
    rw [div_le_one (by positivity)]; dsimp only [D]; nlinarith [sq_nonneg τ.re]
  have hns : Complex.normSq ((r : ℂ) - (s : ℂ) * (τ : ℂ)) =
      (r - s * τ.re) ^ 2 + (s * τ.im) ^ 2 := by
    simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have h1 : r ^ 2 / 2 - s ^ 2 * τ.re ^ 2 ≤ (r - s * τ.re) ^ 2 := by
    nlinarith [sq_nonneg (r - 2 * s * τ.re)]
  have h2 : α * τ.re ^ 2 ≤ τ.im ^ 2 / 2 := by
    rw [show α * τ.re ^ 2 = (τ.im ^ 2 * τ.re ^ 2) / (2 * D) by dsimp [α]; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    dsimp only [D]; nlinarith [sq_nonneg τ.im]
  have h3 : α / 2 ≤ τ.im ^ 2 / 2 := by
    rw [show α / 2 = τ.im ^ 2 / (4 * D) by dsimp [α]; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    dsimp only [D]; nlinarith [sq_nonneg τ.re, sq_nonneg τ.im]
  rw [hns]
  calc (τ.im ^ 2 / (4 * (τ.re ^ 2 + τ.im ^ 2 + 1))) * (r ^ 2 + s ^ 2)
      = (α / 2) * r ^ 2 + (α / 2) * s ^ 2 := by dsimp only [α, D]; field_simp [hD.ne']; ring
    _ ≤ (α / 2) * r ^ 2 + (τ.im ^ 2 - α * τ.re ^ 2) * s ^ 2 := by nlinarith [sq_nonneg s]
    _ = α * (r ^ 2 / 2 - s ^ 2 * τ.re ^ 2) + (s * τ.im) ^ 2 := by ring
    _ ≤ α * (r - s * τ.re) ^ 2 + (s * τ.im) ^ 2 := by gcongr
    _ ≤ (r - s * τ.re) ^ 2 + (s * τ.im) ^ 2 := by
        linarith [mul_le_of_le_one_left (sq_nonneg (r - s * τ.re)) hα_le]

private lemma summable_abs_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable (fun n : ℤ ↦ (|(n : ℝ)| ^ k : ℝ) * Real.exp (-c * (n : ℝ) ^ 2)) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 (div_pos hc Real.pi_pos) k).congr fun n ↦ ?_
  simp only [Int.cast_abs]; congr 2; field_simp [Real.pi_ne_zero]; ring

private lemma summable_prod_abs_pow_exp_neg_sq {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Summable (fun q : ℤ × ℤ ↦
      (|(q.1 : ℝ)| + |(q.2 : ℝ)|) ^ m * Real.exp (-c * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))) := by
  have h0 : Summable (fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
    simpa using summable_abs_pow_mul_exp_neg_sq hc 0
  have h1 := summable_abs_pow_mul_exp_neg_sq hc m
  have hsum := ((h1.mul_of_nonneg h0 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).add
    (h0.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity))).mul_left (2 ^ m)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hsum
  have hexp : Real.exp (-c * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) =
      Real.exp (-c * (q.1 : ℝ) ^ 2) * Real.exp (-c * (q.2 : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hm1 : |(q.1 : ℝ)| + |(q.2 : ℝ)| ≤ 2 * max |(q.1 : ℝ)| |(q.2 : ℝ)| := by
    linarith [le_max_left |(q.1 : ℝ)| |(q.2 : ℝ)|, le_max_right |(q.1 : ℝ)| |(q.2 : ℝ)|]
  have hpow : (|(q.1 : ℝ)| + |(q.2 : ℝ)|) ^ m ≤
      (2 : ℝ) ^ m * (|(q.1 : ℝ)| ^ m + |(q.2 : ℝ)| ^ m) := by
    calc (|(q.1 : ℝ)| + |(q.2 : ℝ)|) ^ m
        ≤ (2 * max |(q.1 : ℝ)| |(q.2 : ℝ)|) ^ m := pow_le_pow_left₀ (by positivity) hm1 m
      _ = (2 : ℝ) ^ m * (max |(q.1 : ℝ)| |(q.2 : ℝ)|) ^ m := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ m * (|(q.1 : ℝ)| ^ m + |(q.2 : ℝ)| ^ m) := by
          gcongr; cases le_total |(q.1 : ℝ)| |(q.2 : ℝ)| with
          | inl h => rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg (q.1 : ℝ)) m]
          | inr h => rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg (q.2 : ℝ)) m]
  rw [hexp]; calc (|(q.1 : ℝ)| + |(q.2 : ℝ)|) ^ m *
        (Real.exp (-c * (q.1 : ℝ) ^ 2) * Real.exp (-c * (q.2 : ℝ) ^ 2))
      ≤ ((2 : ℝ) ^ m * (|(q.1 : ℝ)| ^ m + |(q.2 : ℝ)| ^ m)) *
          (Real.exp (-c * (q.1 : ℝ) ^ 2) * Real.exp (-c * (q.2 : ℝ) ^ 2)) := by gcongr
    _ = _ := by ring

private lemma summable_exp_neg_normSq (τ : ℍ) {α : ℝ} (hα : 0 < α) :
    Summable (fun q : ℤ × ℤ ↦
      Real.exp (-α * Complex.normSq ((q.1 : ℂ) - (q.2 : ℂ) * (τ : ℂ)))) := by
  let c₀ : ℝ := τ.im ^ 2 / (4 * (τ.re ^ 2 + τ.im ^ 2 + 1))
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun q ↦ ?_)
    (by simpa using summable_prod_abs_pow_exp_neg_sq (mul_pos hα (by positivity : 0 < c₀)) 0)
  rw [Real.exp_le_exp]
  have hge := mul_le_mul_of_nonneg_left (normSq_int_sub_tau_ge τ (q.1 : ℝ) (q.2 : ℝ)) hα.le
  calc -α * Complex.normSq ((q.1 : ℂ) - (q.2 : ℂ) * (τ : ℂ))
      = -(α * Complex.normSq ((q.1 : ℂ) - (q.2 : ℂ) * (τ : ℂ))) := by ring
    _ ≤ -(α * (c₀ * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))) := neg_le_neg hge
    _ = -(α * c₀ * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) := by ring

/-! ### 2. Exact 2D Poisson Summation Expansion of `bergmanDiag` -/

private def thetaTermP (p : ℕ+) (τ : ℍ) (z : ℂ) (N : ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (τ : ℂ) / (p : ℂ) * (N : ℂ) ^ 2 + Complex.I * (N : ℂ) * z)

private lemma hasSum_explicitThetaBasis_termP (p : ℕ+) (τ : ℍ) (j : Fin p) (z : ℂ) :
    HasSum (fun m : ℤ ↦ thetaTermP p τ z ((j : ℤ) + (p : ℤ) * m))
      (explicitThetaBasis p τ j z) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  refine (hasSum_explicitThetaBasis p τ j z).congr_fun fun m ↦ ?_
  dsimp only [thetaTermP]; rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hp, h2pi]; ring

private lemma summable_norm_thetaTermP (p : ℕ+) (τ : ℍ) (z : ℂ) :
    Summable (fun N : ℤ ↦ ‖thetaTermP p τ z N‖) := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.pos
  have hbd := summable_pow_mul_jacobiTheta₂_term_bound (|z.im| / (2 * Real.pi))
    (div_pos τ.im_pos hp) 0
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbd
  dsimp only [thetaTermP]; rw [Complex.norm_exp]
  have hre : (Real.pi * Complex.I * (τ : ℂ) / (p : ℂ) * (N : ℂ) ^ 2 +
      Complex.I * (N : ℂ) * z).re =
      -(Real.pi * τ.im / (p : ℝ)) * (N : ℝ) ^ 2 - (N : ℝ) * z.im := by
    have h1 : Real.pi * Complex.I * (τ : ℂ) / (p : ℂ) * (N : ℂ) ^ 2 =
        (((Real.pi / (p : ℝ)) * (N : ℝ) ^ 2 : ℝ) : ℂ) * (Complex.I * (τ : ℂ)) := by push_cast; ring
    rw [Complex.add_re, h1, Complex.re_ofReal_mul]; simp [UpperHalfPlane.coe_im]; ring
  rw [hre]; simp only [pow_zero, one_mul, Int.cast_abs, Real.exp_le_exp]
  have hlin : -(N : ℝ) * z.im ≤ |z.im| * |(N : ℝ)| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, mul_comm])
  rw [show -Real.pi * (τ.im / (p : ℝ) * (N : ℝ) ^ 2 -
    2 * (|z.im| / (2 * Real.pi)) * |(N : ℝ)|) =
    -(Real.pi * τ.im / (p : ℝ)) * (N : ℝ) ^ 2 + |z.im| * |(N : ℝ)| by
      field_simp [Real.pi_ne_zero]; ring]
  linarith

private def pairShiftEquiv (p : ℕ+) : Fin p × ℤ × ℤ ≃ ℤ × ℤ where
  toFun q := (q.2.2 - q.2.1, (q.1 : ℤ) + (p : ℤ) * q.2.1)
  invFun ns := (⟨(ns.2 % (p : ℤ)).toNat, by
    have hp : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr p.pos
    have := Int.emod_nonneg ns.2 hp.ne'; have := Int.emod_lt_of_pos ns.2 hp; omega⟩,
    ns.2 / (p : ℤ), ns.2 / (p : ℤ) + ns.1)
  left_inv q := by
    have hp : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr p.pos
    have h0 : 0 ≤ (q.1 : ℤ) := Int.natCast_nonneg _
    have hlt : (q.1 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr q.1.isLt
    have hmod : ((q.1 : ℤ) + (p : ℤ) * q.2.1) % (p : ℤ) = (q.1 : ℤ) := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 hlt]
    have hdiv : ((q.1 : ℤ) + (p : ℤ) * q.2.1) / (p : ℤ) = q.2.1 := by
      rw [Int.add_mul_ediv_left _ _ hp.ne', Int.ediv_eq_zero_of_lt h0 hlt, zero_add]
    ext <;> simp [hmod, hdiv]
  right_inv ns := by
    have hp : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr p.pos
    ext
    · simp only; ring
    · simp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg ns.2 hp.ne'),
        add_comm, Int.mul_ediv_add_emod]

private lemma complex_exp_neg_pi_I_mul_int (m : ℤ) :
    Complex.exp (-Real.pi * Complex.I * (m : ℂ)) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
  rw [show -Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (-(Real.pi * Complex.I)) by ring,
    Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
    show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_zpow]

private lemma poissonTerm_identity (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) (s N : ℤ) :
    let a : ℂ := ((2 * τ.im / (p : ℝ) : ℝ) : ℂ)
    let b : ℂ := -((τ.im * k 1 / Real.pi : ℝ) : ℂ) - Complex.I * star (τ : ℂ) * (s : ℂ)
    (((hStar 1 τ k) ^ (p : ℕ) : ℝ) : ℂ) * thetaTermP p τ (toComplexCoord τ k) N *
        star (thetaTermP p τ (toComplexCoord τ k) (N + (p : ℤ) * s)) =
      Complex.exp (-(((p : ℂ) * (τ.im : ℂ) * (k 1 : ℂ) ^ 2) / (2 * Real.pi)) -
          Real.pi * Complex.I * star (τ : ℂ) * (p : ℂ) * (s : ℂ) ^ 2 -
          Complex.I * (p : ℂ) * (s : ℂ) * ((k 0 : ℂ) + star (τ : ℂ) * (k 1 : ℂ))) *
        Complex.exp (-Real.pi * a * (N : ℂ) ^ 2 + 2 * Real.pi * b * (N : ℂ)) := by
  intro a b
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  rw [hStar_pow_eq, Complex.ofReal_exp]; dsimp only [thetaTermP]
  rw [Complex.star_def, ← Complex.exp_conj, map_add, map_mul, map_mul, map_div₀, map_mul,
    map_mul, map_mul]
  simp only [Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast, map_intCast, map_pow,
    ← Complex.star_def]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
  have htau : (τ : ℂ) = (τ.re : ℂ) + Complex.I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have hstau : star (τ : ℂ) = (τ.re : ℂ) - Complex.I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  dsimp only [a, b]
  rw [show toComplexCoord τ k = (k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ) from toComplexCoord_apply τ k,
    show star ((k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ)) = (k 0 : ℂ) + star (τ : ℂ) * (k 1 : ℂ) by
      simp [Complex.conj_ofReal], hstau, htau]
  push_cast; field_simp [hp, hpi, him]; ring_nf; simp only [Complex.I_sq]; ring

private lemma poisson_exponent_simplify (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) (r s : ℤ) :
    let a : ℂ := ((2 * τ.im / (p : ℝ) : ℝ) : ℂ)
    let b : ℂ := -((τ.im * k 1 / Real.pi : ℝ) : ℂ) - Complex.I * star (τ : ℂ) * (s : ℂ)
    (-(((p : ℂ) * (τ.im : ℂ) * (k 1 : ℂ) ^ 2) / (2 * Real.pi)) -
        Real.pi * Complex.I * star (τ : ℂ) * (p : ℂ) * (s : ℂ) ^ 2 -
        Complex.I * (p : ℂ) * (s : ℂ) * ((k 0 : ℂ) + star (τ : ℂ) * (k 1 : ℂ))) +
        (-Real.pi / a * ((-r : ℂ) + Complex.I * b) ^ 2) =
      ((-Real.pi * (p : ℝ) / (2 * τ.im) * Complex.normSq ((r : ℂ) - (s : ℂ) * (τ : ℂ)) : ℝ) : ℂ) -
        Real.pi * Complex.I * ((p : ℤ) * r * s : ℤ) -
        Complex.I * ((p : ℝ) * (s * k 0 + r * k 1) : ℝ) := by
  intro a b
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have htau : (τ : ℂ) = (τ.re : ℂ) + Complex.I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have hstau : star (τ : ℂ) = (τ.re : ℂ) - Complex.I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have hns_rs : (Complex.normSq ((r : ℂ) - (s : ℂ) * (τ : ℂ)) : ℂ) =
      ((r : ℂ) - (s : ℂ) * (τ : ℂ)) * ((r : ℂ) - (s : ℂ) * star (τ : ℂ)) := by
    rw [← Complex.mul_conj, ← Complex.star_def, star_sub, star_mul, star_intCast, star_intCast,
      mul_comm (star (τ : ℂ)) (s : ℂ)]
  dsimp only [a, b]
  rw [Complex.ofReal_mul, hns_rs, hstau, htau]; push_cast
  field_simp [hp, hpi, him]; ring_nf; norm_num [Complex.I_sq]; ring

/-- **Exact 2D Poisson summation expansion of `bergmanDiag (hStar 1 τ) p (explicitThetaBasis p τ)`**
(`main.tex:405–409`). -/
theorem bergmanDiag_explicitThetaBasis_eq (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    bergmanDiag (hStar 1 τ) p (explicitThetaBasis p τ) τ k =
      Real.sqrt ((p : ℝ) / (2 * τ.im)) * (1 + explicitBergmanRemainder p τ k) := by
  let z := toComplexCoord τ k
  let c₀ : ℝ := (hStar 1 τ k) ^ (p : ℕ)
  let F : ℤ × ℤ → ℂ := fun sn ↦
    (c₀ : ℂ) * thetaTermP p τ z sn.2 * star (thetaTermP p τ z (sn.2 + (p : ℤ) * sn.1))
  have hterm_sum (j : Fin p) :
      Summable (fun m : ℤ ↦ ‖thetaTermP p τ z ((j : ℤ) + (p : ℤ) * m)‖) :=
    (summable_norm_thetaTermP p τ z).comp_injective fun m₁ m₂ hm ↦
      mul_left_cancel₀ (Int.natCast_ne_zero.mpr p.ne_zero) (by linarith)
  have hns (j : Fin p) : (Complex.normSq (explicitThetaBasis p τ j z) : ℂ) =
      ∑' m : ℤ × ℤ, thetaTermP p τ z ((j : ℤ) + (p : ℤ) * m.1) *
        star (thetaTermP p τ z ((j : ℤ) + (p : ℤ) * m.2)) := by
    have hs1 := hasSum_explicitThetaBasis_termP p τ j z
    have hs2 : HasSum (fun m : ℤ ↦ star (thetaTermP p τ z ((j : ℤ) + (p : ℤ) * m)))
        (star (explicitThetaBasis p τ j z)) := by
      simpa only [Complex.star_def, Function.comp_def, Complex.conjCLE_apply] using
        hs1.map Complex.conjCLE Complex.conjCLE.continuous
    have h1 : explicitThetaBasis p τ j z = ∑' m : ℤ, thetaTermP p τ z ((j : ℤ) + (p : ℤ) * m) :=
      hs1.tsum_eq.symm
    have h2 : star (explicitThetaBasis p τ j z) =
        ∑' m : ℤ, star (thetaTermP p τ z ((j : ℤ) + (p : ℤ) * m)) := hs2.tsum_eq.symm
    rw [← Complex.mul_conj, ← Complex.star_def, h2, h1]
    exact tsum_mul_tsum_of_summable_norm (hterm_sum j)
      (by simpa [Complex.norm_conj] using hterm_sum j)
  have hsum_F_pre : Summable (fun q : Fin p × ℤ × ℤ ↦ F (pairShiftEquiv p q)) := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun j ↦ ?_,
      Summable.of_finite⟩)
    refine ((((hterm_sum j).mul_norm (by simpa [Complex.norm_conj] using hterm_sum j)).mul_left
      ‖(c₀ : ℂ)‖)).congr fun m ↦ ?_
    simp only [F, pairShiftEquiv, Equiv.coe_fn_mk,
      show (j : ℤ) + (p : ℤ) * m.1 + (p : ℤ) * (m.2 - m.1) = (j : ℤ) + (p : ℤ) * m.2 by ring,
      norm_mul, norm_star, mul_assoc]
  have hsum_F : Summable F := (pairShiftEquiv p).summable_iff.mp hsum_F_pre
  have hB_eq_tsum : (bergmanDiag (hStar 1 τ) p (explicitThetaBasis p τ) τ k : ℂ) = ∑' sn, F sn := by
    rw [bergmanDiag_apply, sumSqNorm_apply, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    have h1 : (∑ j : Fin p, (c₀ : ℂ) * (Complex.normSq (explicitThetaBasis p τ j z) : ℂ)) =
        ∑ j : Fin p, ∑' m : ℤ × ℤ, F (pairShiftEquiv p (j, m)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hns j, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      simp only [F, pairShiftEquiv, Equiv.coe_fn_mk,
        show (j : ℤ) + (p : ℤ) * m.1 + (p : ℤ) * (m.2 - m.1) = (j : ℤ) + (p : ℤ) * m.2 by ring]
      ring
    rw [h1, ← tsum_fintype (L := .unconditional _), ← hsum_F_pre.tsum_prod,
      (pairShiftEquiv p).tsum_eq F]
  let pref : ℂ := ((Real.sqrt ((p : ℝ) / (2 * τ.im)) : ℝ) : ℂ)
  let G : ℤ × ℤ → ℂ := fun rs ↦ pref * (((-1 : ℝ) ^ ((p : ℤ) * rs.1 * rs.2) : ℝ) : ℂ) *
    ((Real.exp (-Real.pi * (p : ℝ) / (2 * τ.im) *
      Complex.normSq ((rs.1 : ℂ) - (rs.2 : ℂ) * (τ : ℂ))) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((p : ℝ) * (rs.2 * k 0 + rs.1 * k 1) : ℝ))
  have hG_sum : Summable G := by
    have hbase := (summable_exp_neg_normSq τ (div_pos (mul_pos Real.pi_pos
      (Nat.cast_pos.mpr p.pos)) (mul_pos two_pos τ.im_pos))).mul_left
      (Real.sqrt ((p : ℝ) / (2 * τ.im)))
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun rs ↦ ?_) hbase)
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, abs_zpow, abs_neg, abs_one,
      one_zpow, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -Complex.I * ((p : ℝ) * (rs.2 * k 0 + rs.1 * k 1) : ℝ) =
        ((-(p : ℝ) * (rs.2 * k 0 + rs.1 * k 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact le_of_eq (by congr 2; ring)
  have hinner (s : ℤ) : (∑' N : ℤ, F (s, N)) = ∑' r : ℤ, G (r, s) := by
    let aR : ℝ := 2 * τ.im / (p : ℝ)
    let a : ℂ := (aR : ℂ)
    let b : ℂ := -((τ.im * k 1 / Real.pi : ℝ) : ℂ) - Complex.I * star (τ : ℂ) * (s : ℂ)
    have haR : 0 < aR := div_pos (mul_pos two_pos τ.im_pos) (Nat.cast_pos.mpr p.pos)
    have ha_re : 0 < a.re := by simpa [a] using haR
    have hsqrt : (1 / a ^ (1 / 2 : ℂ)) = pref := by
      have ha_cpow : a ^ (1 / 2 : ℂ) = ((Real.sqrt aR : ℝ) : ℂ) := by
        dsimp only [a]; rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow haR.le, ← Real.sqrt_eq_rpow]
      rw [ha_cpow, ← Complex.ofReal_one, ← Complex.ofReal_div]; congr 1
      dsimp only [aR]
      rw [Real.sqrt_div (mul_pos two_pos τ.im_pos).le, one_div_div,
        ← Real.sqrt_div (Nat.cast_nonneg _)]
    let Cfac := Complex.exp (-(((p : ℂ) * (τ.im : ℂ) * (k 1 : ℂ) ^ 2) / (2 * Real.pi)) -
      Real.pi * Complex.I * star (τ : ℂ) * (p : ℂ) * (s : ℂ) ^ 2 -
      Complex.I * (p : ℂ) * (s : ℂ) * ((k 0 : ℂ) + star (τ : ℂ) * (k 1 : ℂ)))
    have hF_eq (N : ℤ) : F (s, N) =
        Cfac * Complex.exp (-Real.pi * a * (N : ℂ) ^ 2 + 2 * Real.pi * b * (N : ℂ)) :=
      poissonTerm_identity p τ k s N
    simp_rw [hF_eq, tsum_mul_left, Complex.tsum_exp_neg_quadratic ha_re b, hsqrt]
    rw [mul_left_comm Cfac pref _, ← tsum_mul_left, ← tsum_mul_left,
      ← (Equiv.neg ℤ).tsum_eq (fun r : ℤ ↦ G (r, s))]
    refine tsum_congr fun r ↦ ?_
    have hexp := poisson_exponent_simplify p τ k (-r) s
    simp only [Int.cast_neg, neg_neg] at hexp
    simp only [Equiv.neg_apply, Int.cast_neg, G]
    rw [← mul_assoc, mul_assoc pref Cfac _, ← Complex.exp_add, hexp,
      sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add, Complex.ofReal_exp,
      show -(Real.pi * Complex.I * ((p : ℤ) * -r * s : ℤ)) =
        -Real.pi * Complex.I * ((p : ℤ) * -r * s : ℤ) by ring,
      complex_exp_neg_pi_I_mul_int]; ring
  have hB_G : (bergmanDiag (hStar 1 τ) p (explicitThetaBasis p τ) τ k : ℂ) = ∑' rs, G rs := by
    rw [hB_eq_tsum, hsum_F.tsum_prod]; simp_rw [hinner]
    have hcomm := ((Equiv.prodComm ℤ ℤ).summable_iff.mpr hG_sum).tsum_prod
    simpa [Equiv.prodComm] using hcomm.symm.trans ((Equiv.prodComm ℤ ℤ).tsum_eq G)
  have hre := congr_arg Complex.re hB_G
  rw [Complex.ofReal_re, show (∑' rs, G rs).re = Complex.reCLM (∑' rs, G rs) from rfl,
    Complex.reCLM.map_tsum hG_sum] at hre
  let R : ℤ × ℤ → ℝ := fun rs ↦ (-1 : ℝ) ^ ((p : ℤ) * rs.1 * rs.2) *
    Real.exp (-Real.pi * (p : ℝ) / (2 * τ.im) *
      Complex.normSq ((rs.1 : ℂ) - (rs.2 : ℂ) * (τ : ℂ))) *
    Real.cos ((p : ℝ) * (rs.2 * k 0 + rs.1 * k 1))
  have hG_re (rs : ℤ × ℤ) : Complex.reCLM (G rs) = Real.sqrt ((p : ℝ) / (2 * τ.im)) * R rs := by
    have hpre : pref * (((-1 : ℝ) ^ ((p : ℤ) * rs.1 * rs.2) : ℝ) : ℂ) *
        ((Real.exp (-Real.pi * (p : ℝ) / (2 * τ.im) *
          Complex.normSq ((rs.1 : ℂ) - (rs.2 : ℂ) * (τ : ℂ))) : ℝ) : ℂ) =
        ((Real.sqrt ((p : ℝ) / (2 * τ.im)) * ((-1 : ℝ) ^ ((p : ℤ) * rs.1 * rs.2) *
          Real.exp (-Real.pi * (p : ℝ) / (2 * τ.im) *
            Complex.normSq ((rs.1 : ℂ) - (rs.2 : ℂ) * (τ : ℂ)))) : ℝ) : ℂ) := by
      dsimp only [pref]; push_cast; ring
    let θ : ℝ := -(p : ℝ) * (rs.2 * k 0 + rs.1 * k 1)
    dsimp only [G, R]; rw [hpre, Complex.reCLM_apply, Complex.re_ofReal_mul, mul_assoc]
    congr 2; rw [show -Complex.I * ((p : ℝ) * (rs.2 * k 0 + rs.1 * k 1) : ℝ) =
      (θ : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_im, add_zero, θ, neg_mul, Real.cos_neg]
  have hp_sqrt_pos : 0 < Real.sqrt ((p : ℝ) / (2 * τ.im)) :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr p.pos) (mul_pos two_pos τ.im_pos))
  have hR_sum : Summable R :=
    (((Complex.reCLM.summable hG_sum).congr hG_re).mul_left
      (Real.sqrt ((p : ℝ) / (2 * τ.im)))⁻¹).congr fun rs ↦ by
        rw [inv_mul_cancel_left₀ hp_sqrt_pos.ne']
  simp_rw [hG_re, tsum_mul_left] at hre
  have hsplit := hR_sum.sum_add_tsum_compl (s := ({(0, 0)} : Finset (ℤ × ℤ)))
  simp only [Finset.sum_singleton] at hsplit
  have htail : (∑' x : ↑(({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ, R x.1) =
      explicitBergmanRemainder p τ k := by
    let eqv : ↑(({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ ≃ {q : ℤ × ℤ // q ≠ (0, 0)} :=
      Equiv.subtypeEquivRight fun q ↦ by simp
    rw [explicitBergmanRemainder_apply, ← eqv.tsum_eq]; rfl
  rw [show R (0, 0) = 1 by simp [R], htail] at hsplit; rw [hre, hsplit]

/-! ### 3. Smoothness (`ContDiff ℝ 2`) and Uniform Exponential Decay of `r_p` -/

private noncomputable def decayRate (τ : ℍ) : ℝ :=
  Real.pi * (τ.im ^ 2 / (4 * (τ.re ^ 2 + τ.im ^ 2 + 1))) / (4 * τ.im)

private lemma decayRate_pos (τ : ℍ) : 0 < decayRate τ := by dsimp [decayRate]; positivity

private noncomputable def remLin (p : ℕ+) (rs : {q : ℤ × ℤ // q ≠ (0, 0)}) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ((p : ℝ) * (rs.1.2 : ℝ)) • ContinuousLinearMap.proj 0 +
    ((p : ℝ) * (rs.1.1 : ℝ)) • ContinuousLinearMap.proj 1

private noncomputable def remCoeff (p : ℕ+) (τ : ℍ) (rs : {q : ℤ × ℤ // q ≠ (0, 0)}) : ℝ :=
  (-1 : ℝ) ^ ((p : ℤ) * rs.1.1 * rs.1.2) *
    Real.exp (-Real.pi * (p : ℝ) / (2 * τ.im) *
      Complex.normSq ((rs.1.1 : ℂ) - (rs.1.2 : ℂ) * (τ : ℂ)))

private noncomputable def remTerm (p : ℕ+) (τ : ℍ) (rs : {q : ℤ × ℤ // q ≠ (0, 0)})
    (k : Fin 2 → ℝ) : ℝ :=
  remCoeff p τ rs * Real.cos (remLin p rs k)

private noncomputable def remDeriv1 (p : ℕ+) (τ : ℍ) (rs : {q : ℤ × ℤ // q ≠ (0, 0)})
    (k : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (-remCoeff p τ rs * Real.sin (remLin p rs k)) • remLin p rs

private noncomputable def remDeriv2 (p : ℕ+) (τ : ℍ) (rs : {q : ℤ × ℤ // q ≠ (0, 0)})
    (k : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
  let Φ : ℝ →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (remLin p rs)
  (-remCoeff p τ rs * Real.cos (remLin p rs k)) • Φ.comp (remLin p rs)

private lemma remLin_apply (p : ℕ+) (rs : {q : ℤ × ℤ // q ≠ (0, 0)}) (k : Fin 2 → ℝ) :
    remLin p rs k = (p : ℝ) * (rs.1.2 * k 0 + rs.1.1 * k 1) := by
  simp only [remLin, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

private lemma opNorm_remLin_le (p : ℕ+) (rs : {q : ℤ × ℤ // q ≠ (0, 0)}) :
    ‖remLin p rs‖ ≤ (p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|) := by
  have hproj (i : Fin 2) :
      ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun k ↦ by simpa using norm_le_pi_norm k i
  calc ‖remLin p rs‖
      ≤ ‖((p : ℝ) * (rs.1.2 : ℝ)) • ContinuousLinearMap.proj 0‖ +
          ‖((p : ℝ) * (rs.1.1 : ℝ)) • ContinuousLinearMap.proj 1‖ := norm_add_le _ _
    _ = |(p : ℝ) * rs.1.2| * ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0‖ +
          |(p : ℝ) * rs.1.1| * ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |(p : ℝ) * rs.1.2| * 1 + |(p : ℝ) * rs.1.1| * 1 := by gcongr <;> exact hproj _
    _ = (p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|) := by
        rw [abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr p.pos)]; ring

private lemma remCoeff_le_exp_split (p : ℕ+) (τ : ℍ) (rs : {q : ℤ × ℤ // q ≠ (0, 0)}) :
    |remCoeff p τ rs| ≤ Real.exp (-decayRate τ * (p : ℝ)) *
      Real.exp (-decayRate τ * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2)) := by
  let c₀ : ℝ := τ.im ^ 2 / (4 * (τ.re ^ 2 + τ.im ^ 2 + 1))
  have hβ : 0 < decayRate τ := decayRate_pos τ
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr p.pos
  have hnz : (1 : ℝ) ≤ (rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2 := by
    have hsq : (1 : ℤ) ≤ rs.1.1 ^ 2 + rs.1.2 ^ 2 := by
      by_contra! hlt
      exact rs.2 (Prod.ext (by nlinarith [sq_nonneg rs.1.1, sq_nonneg rs.1.2])
        (by nlinarith [sq_nonneg rs.1.1, sq_nonneg rs.1.2]))
    exact_mod_cast hsq
  have hsplit : ((p : ℝ) + ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2)) / 2 ≤
      (p : ℝ) * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hnz)]
  dsimp only [remCoeff]
  rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_pos (Real.exp_pos _),
    ← Real.exp_add, Real.exp_le_exp]
  have hns := normSq_int_sub_tau_ge τ (rs.1.1 : ℝ) (rs.1.2 : ℝ)
  have hmul : 2 * decayRate τ * ((p : ℝ) * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2)) ≤
      Real.pi * (p : ℝ) / (2 * τ.im) *
        Complex.normSq ((rs.1.1 : ℂ) - (rs.1.2 : ℂ) * (τ : ℂ)) := by
    calc 2 * decayRate τ * ((p : ℝ) * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2))
        = (Real.pi * (p : ℝ) / (2 * τ.im)) *
            ((τ.im ^ 2 / (4 * (τ.re ^ 2 + τ.im ^ 2 + 1))) *
              ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2)) := by
          dsimp only [decayRate]; ring
      _ ≤ (Real.pi * (p : ℝ) / (2 * τ.im)) *
            Complex.normSq ((rs.1.1 : ℂ) - (rs.1.2 : ℂ) * (τ : ℂ)) :=
          mul_le_mul_of_nonneg_left hns (by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hsplit (mul_nonneg zero_le_two hβ.le)
  rw [show -decayRate τ * (p : ℝ) + -decayRate τ * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2) =
    -(2 * decayRate τ * (((p : ℝ) + ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2)) / 2)) by ring,
    show -Real.pi * (p : ℝ) / (2 * τ.im) *
      Complex.normSq ((rs.1.1 : ℂ) - (rs.1.2 : ℂ) * (τ : ℂ)) =
    -(Real.pi * (p : ℝ) / (2 * τ.im) *
      Complex.normSq ((rs.1.1 : ℂ) - (rs.1.2 : ℂ) * (τ : ℂ))) by ring]
  linarith [hmul, hmul2]

private lemma remTerm_hasFDerivAt (p : ℕ+) (τ : ℍ) (rs : {q : ℤ × ℤ // q ≠ (0, 0)})
    (k : Fin 2 → ℝ) : HasFDerivAt (remTerm p τ rs) (remDeriv1 p τ rs k) k := by
  refine (((Real.hasDerivAt_cos (remLin p rs k)).hasFDerivAt.comp k
    (remLin p rs).hasFDerivAt).const_mul (remCoeff p τ rs)).congr_fderiv ?_
  ext v; simp [remDeriv1]; ring

private lemma remDeriv1_hasFDerivAt (p : ℕ+) (τ : ℍ) (rs : {q : ℤ × ℤ // q ≠ (0, 0)})
    (k : Fin 2 → ℝ) : HasFDerivAt (remDeriv1 p τ rs) (remDeriv2 p τ rs k) k := by
  let Φ : ℝ →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (remLin p rs)
  have hs := (((Real.hasDerivAt_sin (remLin p rs k)).hasFDerivAt.comp k
    (remLin p rs).hasFDerivAt).const_mul (-remCoeff p τ rs))
  rw [show remDeriv1 p τ rs = Φ ∘ fun x ↦ -remCoeff p τ rs * Real.sin (remLin p rs x) from
    funext fun x ↦ by ext v; simp [Φ, remDeriv1]]
  refine (Φ.hasFDerivAt.comp k hs).congr_fderiv ?_
  ext v w
  simp only [remDeriv2, Φ, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, neg_mul]
  ring

private lemma norm_remDeriv1_le (p : ℕ+) (τ : ℍ) (rs : {q : ℤ × ℤ // q ≠ (0, 0)})
    (k : Fin 2 → ℝ) :
    ‖remDeriv1 p τ rs k‖ ≤ |remCoeff p τ rs| * ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|)) := by
  dsimp only [remDeriv1]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
  calc |remCoeff p τ rs| * |Real.sin (remLin p rs k)| * ‖remLin p rs‖
      ≤ |remCoeff p τ rs| * 1 * ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|)) := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact opNorm_remLin_le p rs
    _ = _ := by ring

private lemma norm_remDeriv2_le (p : ℕ+) (τ : ℍ) (rs : {q : ℤ × ℤ // q ≠ (0, 0)})
    (k : Fin 2 → ℝ) :
    ‖remDeriv2 p τ rs k‖ ≤
      |remCoeff p τ rs| * ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|)) ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [remDeriv2, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg]
  calc |remCoeff p τ rs| * |Real.cos (remLin p rs k)| * (|remLin p rs v| * |remLin p rs w|)
      ≤ |remCoeff p τ rs| * 1 * ((‖remLin p rs‖ * ‖v‖) * (‖remLin p rs‖ * ‖w‖)) := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact (remLin p rs).le_opNorm v
        · exact (remLin p rs).le_opNorm w
    _ = |remCoeff p τ rs| * ‖remLin p rs‖ ^ 2 * ‖v‖ * ‖w‖ := by ring
    _ ≤ |remCoeff p τ rs| * ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|)) ^ 2 * ‖v‖ * ‖w‖ := by
        gcongr; exact opNorm_remLin_le p rs

private lemma summable_rem_majorant (p : ℕ+) (τ : ℍ) (m : ℕ) :
    Summable (fun rs : {q : ℤ × ℤ // q ≠ (0, 0)} ↦
      |remCoeff p τ rs| * ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|)) ^ m) := by
  have hsub := ((summable_prod_abs_pow_exp_neg_sq (decayRate_pos τ) m).mul_left
    (Real.exp (-decayRate τ * (p : ℝ)) * (p : ℝ) ^ m)).subtype (fun q : ℤ × ℤ ↦ q ≠ (0, 0))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun rs ↦ ?_) hsub
  calc |remCoeff p τ rs| * ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|)) ^ m
      ≤ (Real.exp (-decayRate τ * (p : ℝ)) *
            Real.exp (-decayRate τ * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2))) *
          ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|)) ^ m :=
        mul_le_mul_of_nonneg_right (remCoeff_le_exp_split p τ rs) (by positivity)
    _ = Real.exp (-decayRate τ * (p : ℝ)) * (p : ℝ) ^ m * ((|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|) ^ m *
          Real.exp (-decayRate τ * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2))) := by
        rw [mul_pow]; ring

private lemma explicitBergmanRemainder_fderiv_eq (p : ℕ+) (τ : ℍ) :
    (∀ k, HasFDerivAt (explicitBergmanRemainder p τ) (∑' rs, remDeriv1 p τ rs k) k) ∧
    (∀ k, HasFDerivAt (fderiv ℝ (explicitBergmanRemainder p τ))
      (∑' rs, remDeriv2 p τ rs k) k) := by
  have heq : explicitBergmanRemainder p τ = fun k ↦ ∑' rs, remTerm p τ rs k :=
    funext fun k ↦ by
      rw [explicitBergmanRemainder_apply]
      refine tsum_congr fun rs ↦ ?_; rw [remTerm, remCoeff, remLin_apply]
  have hu0 : Summable (fun rs : {q : ℤ × ℤ // q ≠ (0, 0)} ↦ |remCoeff p τ rs|) := by
    simpa using summable_rem_majorant p τ 0
  have hu1 : Summable (fun rs : {q : ℤ × ℤ // q ≠ (0, 0)} ↦
      |remCoeff p τ rs| * ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|))) := by
    simpa using summable_rem_majorant p τ 1
  have hf0 : Summable (fun rs ↦ remTerm p τ rs 0) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun rs ↦ by
      dsimp only [remTerm]; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hu0)
  have hf1_0 : Summable (fun rs ↦ remDeriv1 p τ rs 0) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun rs ↦ norm_remDeriv1_le p τ rs 0) hu1)
  have hd1 (k : Fin 2 → ℝ) :
      HasFDerivAt (explicitBergmanRemainder p τ) (∑' rs, remDeriv1 p τ rs k) k := by
    rw [heq]; exact hasFDerivAt_tsum hu1 (fun rs x ↦ remTerm_hasFDerivAt p τ rs x)
      (fun rs x ↦ norm_remDeriv1_le p τ rs x) hf0 k
  have hd1_eq : fderiv ℝ (explicitBergmanRemainder p τ) = fun k ↦ ∑' rs, remDeriv1 p τ rs k :=
    funext fun k ↦ (hd1 k).fderiv
  have hd2 (k : Fin 2 → ℝ) :
      HasFDerivAt (fderiv ℝ (explicitBergmanRemainder p τ)) (∑' rs, remDeriv2 p τ rs k) k := by
    rw [hd1_eq]; exact hasFDerivAt_tsum (summable_rem_majorant p τ 2)
      (fun rs x ↦ remDeriv1_hasFDerivAt p τ rs x) (fun rs x ↦ norm_remDeriv2_le p τ rs x) hf1_0 k
  exact ⟨hd1, hd2⟩

/-- `explicitBergmanRemainder p τ` is `C²` on `ℝ²`. -/
theorem explicitBergmanRemainder_contDiff (p : ℕ+) (τ : ℍ) :
    ContDiff ℝ 2 (explicitBergmanRemainder p τ) := by
  obtain ⟨hd1, hd2⟩ := explicitBergmanRemainder_fderiv_eq p τ
  have hd2_eq : fderiv ℝ (fderiv ℝ (explicitBergmanRemainder p τ)) =
      fun k ↦ ∑' rs, remDeriv2 p τ rs k := funext fun k ↦ (hd2 k).fderiv
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ (explicitBergmanRemainder p τ))) := by
    rw [hd2_eq]
    refine continuous_tsum (f := remDeriv2 p τ) (fun rs ↦ ?_) (summable_rem_majorant p τ 2)
      (fun rs k ↦ norm_remDeriv2_le p τ rs k)
    exact (continuous_const.mul (Real.continuous_cos.comp (remLin p rs).continuous)).smul
      continuous_const
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun k ↦ (hd1 k).differentiableAt, fun h ↦ False.elim (by simp at h), ?_⟩
  rw [contDiff_one_iff_fderiv]; exact ⟨fun k ↦ (hd2 k).differentiableAt, hcont2⟩

private lemma norm_tsum_le_exp_pow {E : Type*} [NormedAddCommGroup E]
    (p : ℕ+) (τ : ℍ) (m : ℕ) (f : {q : ℤ × ℤ // q ≠ (0, 0)} → E)
    (hf : ∀ rs,
      ‖f rs‖ ≤ |remCoeff p τ rs| * ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|)) ^ m) :
    ‖∑' rs, f rs‖ ≤ (p : ℝ) ^ m * Real.exp (-decayRate τ * (p : ℝ)) *
      ∑' rs : {q : ℤ × ℤ // q ≠ (0, 0)},
        (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|) ^ m *
          Real.exp (-decayRate τ * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2)) := by
  have hsum_bd : Summable (fun rs ↦ ‖f rs‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf (summable_rem_majorant p τ m)
  have hS_sum : Summable (fun rs : {q : ℤ × ℤ // q ≠ (0, 0)} ↦
      (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|) ^ m *
        Real.exp (-decayRate τ * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2))) :=
    (summable_prod_abs_pow_exp_neg_sq (decayRate_pos τ) m).subtype _
  calc ‖∑' rs, f rs‖
      ≤ ∑' rs, ‖f rs‖ := norm_tsum_le_tsum_norm hsum_bd
    _ ≤ ∑' rs : {q : ℤ × ℤ // q ≠ (0, 0)}, (p : ℝ) ^ m * Real.exp (-decayRate τ * (p : ℝ)) *
          ((|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|) ^ m *
            Real.exp (-decayRate τ * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2))) := by
        refine hsum_bd.tsum_le_tsum (fun rs ↦ ?_) (hS_sum.mul_left _)
        calc ‖f rs‖
            ≤ |remCoeff p τ rs| * ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|)) ^ m := hf rs
          _ ≤ (Real.exp (-decayRate τ * (p : ℝ)) *
                Real.exp (-decayRate τ * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2))) *
                ((p : ℝ) * (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|)) ^ m :=
              mul_le_mul_of_nonneg_right (remCoeff_le_exp_split p τ rs) (by positivity)
          _ = _ := by rw [mul_pow]; ring
    _ = _ := tsum_mul_left

/-- Uniform-in-`k` exponential `C²` decay bounds for `explicitBergmanRemainder p τ`. -/
theorem explicitBergmanRemainder_exp_bounds (τ : ℍ) :
    ∃ C₀ > 0, ∃ β > 0, ∀ (p : ℕ+) (k : Fin 2 → ℝ),
      |explicitBergmanRemainder p τ k| ≤ C₀ * Real.exp (-β * (p : ℝ)) ∧
        ‖fderiv ℝ (explicitBergmanRemainder p τ) k‖ ≤ C₀ * (p : ℝ) * Real.exp (-β * (p : ℝ)) ∧
        ‖fderiv ℝ (fderiv ℝ (explicitBergmanRemainder p τ)) k‖ ≤
          C₀ * (p : ℝ) ^ 2 * Real.exp (-β * (p : ℝ)) := by
  let S (m : ℕ) : ℝ := ∑' rs : {q : ℤ × ℤ // q ≠ (0, 0)},
    (|(rs.1.1 : ℝ)| + |(rs.1.2 : ℝ)|) ^ m *
      Real.exp (-decayRate τ * ((rs.1.1 : ℝ) ^ 2 + (rs.1.2 : ℝ) ^ 2))
  have hS_nn (m : ℕ) : 0 ≤ S m := tsum_nonneg fun _ ↦ by positivity
  let C₀ : ℝ := S 0 + S 1 + S 2 + 1
  have hS_le (m : ℕ) (hm : m ≤ 2) : S m ≤ C₀ := by
    interval_cases m <;> dsimp only [C₀] <;> linarith [hS_nn 0, hS_nn 1, hS_nn 2]
  refine ⟨C₀, by linarith [hS_nn 0, hS_nn 1, hS_nn 2], decayRate τ, decayRate_pos τ, fun p k ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := explicitBergmanRemainder_fderiv_eq p τ
  have hb0 : |explicitBergmanRemainder p τ k| ≤ C₀ * Real.exp (-decayRate τ * (p : ℝ)) := by
    have hsum_eq : explicitBergmanRemainder p τ k = ∑' rs, remTerm p τ rs k := by
      rw [explicitBergmanRemainder_apply]
      refine tsum_congr fun rs ↦ ?_; rw [remTerm, remCoeff, remLin_apply]
    have h0 := norm_tsum_le_exp_pow p τ 0 (fun rs ↦ remTerm p τ rs k) fun rs ↦ by
      dsimp only [remTerm]; rw [Real.norm_eq_abs, abs_mul, pow_zero, mul_one]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [← Real.norm_eq_abs, hsum_eq]
    calc ‖∑' rs, remTerm p τ rs k‖
        ≤ (p : ℝ) ^ 0 * Real.exp (-decayRate τ * (p : ℝ)) * S 0 := h0
      _ ≤ (p : ℝ) ^ 0 * Real.exp (-decayRate τ * (p : ℝ)) * C₀ :=
          mul_le_mul_of_nonneg_left (hS_le 0 (by omega)) (by positivity)
      _ = C₀ * Real.exp (-decayRate τ * (p : ℝ)) := by ring
  have hb1 : ‖fderiv ℝ (explicitBergmanRemainder p τ) k‖ ≤
      C₀ * (p : ℝ) * Real.exp (-decayRate τ * (p : ℝ)) := by
    rw [(hd1 k).fderiv]
    have h1 := norm_tsum_le_exp_pow p τ 1 (fun rs ↦ remDeriv1 p τ rs k) fun rs ↦ by
      simpa using norm_remDeriv1_le p τ rs k
    calc ‖∑' rs, remDeriv1 p τ rs k‖
        ≤ (p : ℝ) ^ 1 * Real.exp (-decayRate τ * (p : ℝ)) * S 1 := h1
      _ ≤ (p : ℝ) ^ 1 * Real.exp (-decayRate τ * (p : ℝ)) * C₀ :=
          mul_le_mul_of_nonneg_left (hS_le 1 (by omega)) (by positivity)
      _ = C₀ * (p : ℝ) * Real.exp (-decayRate τ * (p : ℝ)) := by ring
  have hb2 : ‖fderiv ℝ (fderiv ℝ (explicitBergmanRemainder p τ)) k‖ ≤
      C₀ * (p : ℝ) ^ 2 * Real.exp (-decayRate τ * (p : ℝ)) := by
    rw [(hd2 k).fderiv]
    have h2 := norm_tsum_le_exp_pow p τ 2 (fun rs ↦ remDeriv2 p τ rs k)
      (fun rs ↦ norm_remDeriv2_le p τ rs k)
    calc ‖∑' rs, remDeriv2 p τ rs k‖
        ≤ (p : ℝ) ^ 2 * Real.exp (-decayRate τ * (p : ℝ)) * S 2 := h2
      _ ≤ (p : ℝ) ^ 2 * Real.exp (-decayRate τ * (p : ℝ)) * C₀ :=
          mul_le_mul_of_nonneg_left (hS_le 2 le_rfl) (by positivity)
      _ = C₀ * (p : ℝ) ^ 2 * Real.exp (-decayRate τ * (p : ℝ)) := by ring
  exact ⟨hb0, hb1, hb2⟩

private lemma exp_neg_mul_le_two_div {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    Real.exp (-β * x) ≤ 2 / (β ^ 2 * x ^ 2) := by
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hβ.le hx.le) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  have hsq : (β * x) ^ 2 / 2 ≤ Real.exp (β * x) := by linarith [mul_nonneg hβ.le hx.le]
  rw [show -β * x = -(β * x) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  calc 1 * (β ^ 2 * x ^ 2) = 2 * ((β * x) ^ 2 / 2) := by ring
    _ ≤ 2 * Real.exp (β * x) := by gcongr

private lemma eventually_div_nat_lt (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in Filter.atTop, M / (p : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / ε)
  rw [Filter.eventually_atTop]; refine ⟨N + 1, fun p hp ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (Nat.succ_pos N) hp
  have hNp : (N : ℝ) < (p : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hp
  rw [div_lt_iff₀ hp_pos]
  calc M ≤ max M 0 := le_max_left _ _
    _ = ε * (max M 0 / ε) := by field_simp [hε.ne']
    _ < ε * (N : ℝ) := mul_lt_mul_of_pos_left hN hε
    _ < ε * (p : ℝ) := mul_lt_mul_of_pos_left hNp hε

/-- Uniform-in-`k` asymptotic bounds on `r_p`, `‖Dr_p‖² / p`, and `‖D²r_p‖ / p`. -/
theorem explicitBergmanRemainder_uniform_bounds (τ : ℍ) :
    (∀ᶠ p : ℕ in Filter.atTop, ∀ (hp : 0 < p) (k : Fin 2 → ℝ),
      |explicitBergmanRemainder ⟨p, hp⟩ τ k| ≤ (1 / 2 : ℝ)) ∧
    (∀ ε > 0, ∀ᶠ p : ℕ in Filter.atTop, ∀ (hp : 0 < p) (k : Fin 2 → ℝ),
      ‖fderiv ℝ (explicitBergmanRemainder ⟨p, hp⟩ τ) k‖ ^ 2 / (p : ℝ) < ε) ∧
    (∀ ε > 0, ∀ᶠ p : ℕ in Filter.atTop, ∀ (hp : 0 < p) (k : Fin 2 → ℝ),
      ‖fderiv ℝ (fderiv ℝ (explicitBergmanRemainder ⟨p, hp⟩ τ)) k‖ / (p : ℝ) < ε) := by
  obtain ⟨C₀, hC₀, β, hβ, hbd⟩ := explicitBergmanRemainder_exp_bounds τ
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_div_nat_lt (2 * C₀ / β ^ 2) (by norm_num : (0 : ℝ) < 1 / 2),
      Filter.eventually_ge_atTop 1] with p hdiv hp1 hp k
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    calc |explicitBergmanRemainder ⟨p, hp⟩ τ k|
        ≤ C₀ * Real.exp (-β * (p : ℝ)) := (hbd ⟨p, hp⟩ k).1
      _ ≤ C₀ * (2 / (β ^ 2 * (p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (exp_neg_mul_le_two_div hβ hp_pos) hC₀.le
      _ ≤ (2 * C₀ / β ^ 2) / (p : ℝ) := by
          rw [show C₀ * (2 / (β ^ 2 * (p : ℝ) ^ 2)) = ((2 * C₀ / β ^ 2) / (p : ℝ)) / (p : ℝ) by
            field_simp [hβ.ne', hp_pos.ne']]
          exact div_le_self (by positivity) (Nat.one_le_cast.mpr hp1)
      _ ≤ 1 / 2 := hdiv.le
  · intro ε hε
    filter_upwards [eventually_div_nat_lt (C₀ ^ 2 / (2 * β ^ 2)) hε] with p hdiv hp k
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hexp2 : Real.exp (-2 * β * (p : ℝ)) = Real.exp (-β * (p : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have he2 := exp_neg_mul_le_two_div (mul_pos two_pos hβ) hp_pos
    calc ‖fderiv ℝ (explicitBergmanRemainder ⟨p, hp⟩ τ) k‖ ^ 2 / (p : ℝ)
        ≤ (C₀ * (p : ℝ) * Real.exp (-β * (p : ℝ))) ^ 2 / (p : ℝ) := by
          gcongr; exact (hbd ⟨p, hp⟩ k).2.1
      _ = C₀ ^ 2 * (p : ℝ) * Real.exp (-(2 * β) * (p : ℝ)) := by
          rw [show -(2 * β) * (p : ℝ) = -2 * β * (p : ℝ) by ring, hexp2]; field_simp [hp_pos.ne']
      _ ≤ C₀ ^ 2 * (p : ℝ) * (2 / ((2 * β) ^ 2 * (p : ℝ) ^ 2)) := by gcongr
      _ = (C₀ ^ 2 / (2 * β ^ 2)) / (p : ℝ) := by field_simp [hβ.ne', hp_pos.ne']
      _ < ε := hdiv
  · intro ε hε
    filter_upwards [eventually_div_nat_lt (2 * C₀ / β ^ 2) hε] with p hdiv hp k
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    calc ‖fderiv ℝ (fderiv ℝ (explicitBergmanRemainder ⟨p, hp⟩ τ)) k‖ / (p : ℝ)
        ≤ (C₀ * (p : ℝ) ^ 2 * Real.exp (-β * (p : ℝ))) / (p : ℝ) := by
          gcongr; exact (hbd ⟨p, hp⟩ k).2.2
      _ = C₀ * (p : ℝ) * Real.exp (-β * (p : ℝ)) := by field_simp [hp_pos.ne']
      _ ≤ C₀ * (p : ℝ) * (2 / (β ^ 2 * (p : ℝ) ^ 2)) := by
          gcongr; exact exp_neg_mul_le_two_div hβ hp_pos
      _ = (2 * C₀ / β ^ 2) / (p : ℝ) := by field_simp [hβ.ne', hp_pos.ne']
      _ < ε := hdiv

/-! ### 4. Large-`p` Asymptotic Flatness and Kähler Band Property -/

private lemma pullbackFSSymp12_explicitThetaBasis_congr {p q : ℕ+} (hpq : p = q) (τ : ℍ)
    (k : Fin 2 → ℝ) :
    pullbackFSSymp12 (explicitThetaBasis p τ) τ k =
      pullbackFSSymp12 (explicitThetaBasis q τ) τ k := by subst hpq; rfl

private lemma pullbackFSMetric_explicitThetaBasis_congr {p q : ℕ+} (hpq : p = q) (τ : ℍ)
    (k : Fin 2 → ℝ) :
    pullbackFSMetric (explicitThetaBasis p τ) τ k =
      pullbackFSMetric (explicitThetaBasis q τ) τ k := by subst hpq; rfl

/-- **Large-`p` asymptotic flatness of `explicitThetaBasis p τ`** (`main.tex:405–409, 513`):
`(1/p) pullbackFSSymp12 → flatSymplectic12 1 = 1/(4π)` and
`(1/p) pullbackFSMetric → flatKahlerMetric 1 τ` uniformly over `k ∈ ℝ²`. -/
theorem explicitThetaBasis_asymptotic_flatness (τ : ℍ) :
    (∀ ε > 0, ∀ᶠ p : ℕ in Filter.atTop, ∀ (hp : 2 ≤ p) (k : Fin 2 → ℝ),
      |(1 / (p : ℝ)) * pullbackFSSymp12 (explicitThetaBasis ⟨p, by omega⟩ τ) τ k -
        flatSymplectic12 1| < ε) ∧
    (∀ ε > 0, ∀ᶠ p : ℕ in Filter.atTop, ∀ (hp : 2 ≤ p) (k : Fin 2 → ℝ), ∀ i j : Fin 2,
      |(1 / (p : ℝ)) * pullbackFSMetric (explicitThetaBasis ⟨p, by omega⟩ τ) τ k i j -
        flatKahlerMetric 1 τ i j| < ε) := by
  let pPos (p : ℕ) : ℕ+ := ⟨max p 2, by omega⟩
  let a : ∀ p : ℕ, Fin (pPos p) → ℂ → ℂ := fun p ↦ explicitThetaBasis (pPos p) τ
  let c : ℕ → ℝ := fun p ↦ Real.sqrt ((pPos p : ℝ) / (2 * τ.im))
  let r : ℕ → (Fin 2 → ℝ) → ℝ := fun p ↦ explicitBergmanRemainder (pPos p) τ
  have h2p (p : ℕ) (hp : 2 ≤ p) : pPos p = ⟨p, by omega⟩ := by
    apply Subtype.ext; simp [pPos, Nat.max_eq_left hp]
  have hc : ∀ᶠ p : ℕ in Filter.atTop, 0 < c p :=
    Filter.Eventually.of_forall fun p ↦
      Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (pPos p).pos) (mul_pos two_pos τ.im_pos))
  have hr_sm : ∀ᶠ p : ℕ in Filter.atTop, ∀ k, ContDiffAt ℝ 2 (r p) k :=
    Filter.Eventually.of_forall fun p _ ↦ (explicitBergmanRemainder_contDiff (pPos p) τ).contDiffAt
  have hB : ∀ᶠ p : ℕ in Filter.atTop, ∀ k,
      bergmanDiag (hStar 1 τ) p (a p) τ k = c p * (1 + r p k) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with p hp2 k
    have hberg := bergmanDiag_explicitThetaBasis_eq ⟨p, by omega⟩ τ k
    dsimp only [a, c, r]
    rw [h2p p hp2]
    exact hberg
  obtain ⟨hb0, hb1, hb2⟩ := explicitBergmanRemainder_uniform_bounds τ
  have hr_unif : ∀ᶠ p : ℕ in Filter.atTop, ∀ k, |r p k| ≤ (1 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hb0] with p hp2 h k
    dsimp only [r]; rw [h2p p hp2]; exact h (by omega) k
  have hr_d1 : ∀ ε > 0, ∀ᶠ p : ℕ in Filter.atTop, ∀ k : Fin 2 → ℝ,
      ‖fderiv ℝ (r p) k‖ ^ 2 / (p : ℝ) < ε := fun ε hε ↦ by
    filter_upwards [Filter.eventually_ge_atTop 2, hb1 ε hε] with p hp2 h k
    dsimp only [r]; rw [h2p p hp2]; exact h (by omega) k
  have hr_d2 : ∀ ε > 0, ∀ᶠ p : ℕ in Filter.atTop, ∀ k : Fin 2 → ℝ,
      ‖fderiv ℝ (fderiv ℝ (r p)) k‖ / (p : ℝ) < ε := fun ε hε ↦ by
    filter_upwards [Filter.eventually_ge_atTop 2, hb2 ε hε] with p hp2 h k
    dsimp only [r]; rw [h2p p hp2]; exact h (by omega) k
  obtain ⟨hflat_w, hflat_g⟩ := flatness_of_bergman_asymptotics 1 τ
    (fun p j ↦ explicitThetaBasis_diff (pPos p) τ j)
    (fun p k ↦ explicitThetaBasis_nz (pPos p) (by dsimp [pPos]; omega) τ (toComplexCoord τ k))
    hc hr_sm hB hr_unif hr_d1 hr_d2
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 2, hflat_w ε hε] with p hp2 h hp k
    rw [pullbackFSSymp12_explicitThetaBasis_congr (h2p p hp2).symm]; exact h k
  · filter_upwards [Filter.eventually_ge_atTop 2, hflat_g ε hε] with p hp2 h hp k i j
    rw [pullbackFSMetric_explicitThetaBasis_congr (h2p p hp2).symm]; exact h k i j

/-- For all sufficiently large `p`, `pullbackFSSymp12 (explicitThetaBasis p τ) τ k > 0` everywhere
and `explicitBandProjector p τ` is a genuine Kähler band (`main.tex:513`). -/
theorem explicitBandProjector_eventually_isKahlerBand (τ : ℍ) :
    ∀ᶠ p : ℕ in Filter.atTop, ∀ (hp : 2 ≤ p),
      (∀ k : Fin 2 → ℝ, 0 < pullbackFSSymp12 (explicitThetaBasis ⟨p, by omega⟩ τ) τ k) ∧
        IsKahlerBand p (explicitBandProjector ⟨p, by omega⟩ τ) := by
  have hflat := (explicitThetaBasis_asymptotic_flatness τ).1 (flatSymplectic12 1 / 2)
    (by rw [flatSymplectic12_apply]; positivity)
  filter_upwards [Filter.eventually_ge_atTop 2, hflat] with p hp2 h hp
  have hpos : ∀ k : Fin 2 → ℝ, 0 < pullbackFSSymp12 (explicitThetaBasis ⟨p, by omega⟩ τ) τ k := by
    intro k
    have hlt := (abs_lt.mp (h hp k)).1
    have hw_pos : 0 < flatSymplectic12 1 := by rw [flatSymplectic12_apply]; positivity
    have hmul : 0 < (1 / (p : ℝ)) * pullbackFSSymp12 (explicitThetaBasis ⟨p, by omega⟩ τ) τ k := by
      linarith
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 2) hp2
    exact pos_of_mul_pos_right hmul (by positivity)
  exact ⟨hpos, explicitBandProjector_isKahlerBand_of_pos ⟨p, by omega⟩ hp τ hpos⟩

/-- Existential form: for all sufficiently large `p`, there exists `hp : 2 ≤ p` such that
`explicitBandProjector ⟨p, _⟩ τ` is a Kähler band. -/
theorem explicitBandProjector_eventually_exists_isKahlerBand (τ : ℍ) :
    ∀ᶠ p : ℕ in Filter.atTop, ∃ (hp : 2 ≤ p),
      IsKahlerBand p (explicitBandProjector ⟨p, by omega⟩ τ) := by
  filter_upwards [Filter.eventually_ge_atTop 2, explicitBandProjector_eventually_isKahlerBand τ]
    with p hp2 h
  exact ⟨hp2, (h hp2).2⟩

end
end
end Papers.arxiv_2107_09039
