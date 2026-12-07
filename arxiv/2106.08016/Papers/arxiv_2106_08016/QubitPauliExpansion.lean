module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dariusz Chruscinski, Ryohei Fujii, Gen
   Kimura, Hiromichi Ohno, "Constraints for the spectra of generators of quantum dynamical
   semigroups", arXiv:2106.08016 (v2), https://arxiv.org/abs/2106.08016, DOI:
   https://doi.org/10.1016/j.laa.2021.08.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2106_08016.Defs

import Papers.arxiv_2106_08016.RelaxationFunctional

/-!
# Normalized Pauli Basis, Vector Calculus, and Qubit Relaxation Expansion

This module formalizes the three-dimensional Euclidean vector calculus, scalar–vector quadratic
inequalities (``, ``), normalized Pauli basis built on
`TauCeti.pauli` and `TauCeti.pauliCoord`, and exact Pauli expansion of the relaxation functional
$r(A, B)$ (`\eqref{eq:gBex}`, `\eqref{eq:gBex2}`) from Appendix A (``) of
Chruściński–Fujii–Kimura–Ohno, *Constraints for the spectra of generators of quantum dynamical
semigroups* (`RFunctDynamicalSemigroup_LAA.tex`,
`arXiv:2106.08016v2`), strictly inside `namespace Papers.arxiv_2106_08016`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_08016

/-! ### 1. Complex and Real Three-Vector Calculus -/

/-- Coordinatewise real part of a complex Euclidean three-vector. -/
def vecRe (b : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (b i).re

/-- Definitional expansion of `vecRe`. -/
theorem vecRe_def (b : EuclideanSpace ℂ (Fin 3)) :
    vecRe b = WithLp.toLp 2 fun i ↦ (b i).re := by rfl

@[simp, grind =] theorem vecRe_apply (b : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    vecRe b i = (b i).re := by rw [vecRe_def]
@[simp, grind =] theorem vecRe_zero : vecRe 0 = 0 := by ext i; simp

/-- Coordinatewise imaginary part of a complex Euclidean three-vector. -/
def vecIm (b : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (b i).im

/-- Definitional expansion of `vecIm`. -/
theorem vecIm_def (b : EuclideanSpace ℂ (Fin 3)) :
    vecIm b = WithLp.toLp 2 fun i ↦ (b i).im := by rfl

@[simp, grind =] theorem vecIm_apply (b : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    vecIm b i = (b i).im := by rw [vecIm_def]
@[simp, grind =] theorem vecIm_zero : vecIm 0 = 0 := by ext i; simp

/-- Canonical isometric inclusion of `EuclideanSpace ℝ (Fin 3)` into `EuclideanSpace ℂ (Fin 3)`. -/
def ofRealVec3 (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (u i : ℂ)

/-- Definitional expansion of `ofRealVec3`. -/
theorem ofRealVec3_def (u : EuclideanSpace ℝ (Fin 3)) :
    ofRealVec3 u = WithLp.toLp 2 fun i ↦ (u i : ℂ) := by rfl

@[simp, grind =] theorem ofRealVec3_apply (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ofRealVec3 u i = (u i : ℂ) := by rw [ofRealVec3_def]
@[simp, grind =] theorem ofRealVec3_zero : ofRealVec3 0 = 0 := by ext i; simp
@[simp, grind =] theorem vecRe_ofRealVec3 (u : EuclideanSpace ℝ (Fin 3)) :
    vecRe (ofRealVec3 u) = u := by ext i; simp
@[simp, grind =] theorem vecIm_ofRealVec3 (u : EuclideanSpace ℝ (Fin 3)) :
    vecIm (ofRealVec3 u) = 0 := by ext i; simp

/-- `ofRealVec3` preserves the Euclidean norm. -/
@[simp, grind =] theorem norm_ofRealVec3 (u : EuclideanSpace ℝ (Fin 3)) : ‖ofRealVec3 u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp

/-- `ofRealVec3` intertwines the real and complex inner products. -/
@[simp, grind =] theorem inner_ofRealVec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪ofRealVec3 u, ofRealVec3 v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Decomposition `b = ofRealVec3 (vecRe b) + i • ofRealVec3 (vecIm b)`. -/
theorem eq_ofRealVec3_vecRe_add_I_smul_vecIm (b : EuclideanSpace ℂ (Fin 3)) :
    b = ofRealVec3 (vecRe b) + Complex.I • ofRealVec3 (vecIm b) := by
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofRealVec3_apply, vecRe_apply,
    vecIm_apply]; rw [mul_comm, Complex.re_add_im]

/-- Pythagorean norm identity `‖b‖ ^ 2 = ‖vecRe b‖ ^ 2 + ‖vecIm b‖ ^ 2`. -/
theorem norm_sq_eq_norm_vecRe_sq_add_norm_vecIm_sq (b : EuclideanSpace ℂ (Fin 3)) :
    ‖b‖ ^ 2 = ‖vecRe b‖ ^ 2 + ‖vecIm b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

/-- Coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin 3)`. -/
def vecConj (a : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ star (a i)

/-- Definitional expansion of `vecConj`. -/
theorem vecConj_def (a : EuclideanSpace ℂ (Fin 3)) :
    vecConj a = WithLp.toLp 2 fun i ↦ star (a i) := by rfl

@[simp, grind =] theorem vecConj_apply (a : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    vecConj a i = star (a i) := by rw [vecConj_def]
@[simp, grind =] theorem vecConj_zero : vecConj 0 = 0 := by ext i; simp
@[simp, grind =] theorem vecConj_vecConj (a : EuclideanSpace ℂ (Fin 3)) :
    vecConj (vecConj a) = a := by ext i; simp
@[simp, grind =] theorem vecConj_ofRealVec3 (u : EuclideanSpace ℝ (Fin 3)) :
    vecConj (ofRealVec3 u) = ofRealVec3 u := by ext i; simp

/-- Decomposition `vecConj b = ofRealVec3 (vecRe b) - i • ofRealVec3 (vecIm b)`. -/
theorem vecConj_eq_ofRealVec3_vecRe_sub_I_smul_vecIm (b : EuclideanSpace ℂ (Fin 3)) :
    vecConj b = ofRealVec3 (vecRe b) - Complex.I • ofRealVec3 (vecIm b) := by
  ext i; simp only [vecConj_apply, RCLike.star_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    ofRealVec3_apply, vecRe_apply, vecIm_apply]; apply Complex.ext <;> simp

/-- Coordinatewise conjugation preserves the Euclidean norm on `EuclideanSpace ℂ (Fin 3)`. -/
@[simp, grind =] theorem norm_vecConj (a : EuclideanSpace ℂ (Fin 3)) : ‖vecConj a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp

/-- Pairing `vecConj a` with `b` in the complex inner product yields `∑ i, a i * b i`. -/
theorem inner_vecConj_left (a b : EuclideanSpace ℂ (Fin 3)) :
    ⟪vecConj a, b⟫_ℂ = ∑ i : Fin 3, a i * b i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Pairing `a` with `vecConj b` conjugates `⟪vecConj a, b⟫_ℂ`. -/
theorem inner_vecConj_right (a b : EuclideanSpace ℂ (Fin 3)) :
    ⟪a, vecConj b⟫_ℂ = star ⟪vecConj a, b⟫_ℂ := by
  rw [PiLp.inner_apply, inner_vecConj_left, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- **Complex Lagrange identity** for Mathlib's `crossProduct` on `EuclideanSpace ℂ (Fin 3)`. -/
theorem norm_crossProduct_sq (u v : EuclideanSpace ℂ (Fin 3)) :
    ‖WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply]
  simp only [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, RCLike.inner_apply, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im]; ring

/-- **Real Lagrange identity** for Mathlib's `crossProduct` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_crossProduct_real_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Norm submultiplicativity for the real cross product. -/
theorem norm_crossProduct_real_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)‖ ≤ ‖u‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  rw [norm_crossProduct_real_sq]; nlinarith [sq_nonneg ⟪u, v⟫_ℝ]

theorem inner_crossProduct_real_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem inner_crossProduct_real_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Cross product of `vecConj b` with `b`. -/
theorem crossProduct_vecConj_self (b : EuclideanSpace ℂ (Fin 3)) :
    WithLp.toLp 2 ((vecConj b).ofLp ⨯₃ b.ofLp) =
      (2 * Complex.I) • ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp)) := by
  ext i; fin_cases i <;>
    (apply Complex.ext <;> simp [cross_apply, Complex.mul_re, Complex.mul_im] <;> ring)

/-! ### 2. Scalar–Vector Quadratic Inequalities (`` and ``) -/

private lemma eq_of_quad_sum_sq {C A Y Z α x : ℝ} (hC : 0 < C) (hA : 0 < A) (hα : 0 < α)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hYZ : 0 < Y ^ 2 + Z ^ 2)
    (hsub : C * (x - α * A) ^ 2 + A * x * (Y - Z) ^ 2 = 0)
    (hadd : C * (x + α * A) ^ 2 - A * x * (Y + Z) ^ 2 = 0) : x = α * A ∧ Y = Z := by
  have hx_pos : 0 < x := by
    by_contra hx_le; push Not at hx_le
    rcases hx_le.eq_or_lt with rfl | hx_neg
    · have h0 : C * (α * A) ^ 2 = 0 := by linear_combination hsub
      linarith [mul_pos hC (pow_pos (mul_pos hα hA) 2)]
    · have h1 : 0 ≤ C * (x + α * A) ^ 2 := by positivity
      have h2 : A * x * (Y + Z) ^ 2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA hx_neg) (by nlinarith)
      linarith
  have h1 : 0 ≤ C * (x - α * A) ^ 2 := by positivity
  have h2 : 0 ≤ A * x * (Y - Z) ^ 2 := by positivity
  have h1z : (x - α * A) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : C * (x - α * A) ^ 2 = 0)).resolve_left hC.ne'
  have h2z : (Y - Z) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : A * x * (Y - Z) ^ 2 = 0)).resolve_left (mul_pos hA hx_pos).ne'
  exact ⟨by linarith [sq_eq_zero_iff.mp h1z], by linarith [sq_eq_zero_iff.mp h2z]⟩

private lemma upper_quadratic_diff (a b : EuclideanSpace ℂ (Fin 3)) (x s : ℝ) (hs : s ^ 2 = 1) :
    ((1 + √2) / 2) * (x ^ 2 + ‖a‖ ^ 2) * ‖b‖ ^ 2 -
        (‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * x * ‖a‖ * ‖vecRe b‖ * ‖vecIm b‖) =
      ((1 + √2) / 2) * ‖b‖ ^ 2 * (x - s * (√2 - 1) * ‖a‖) ^ 2 +
        s * ‖a‖ * x * (‖vecRe b‖ - s * ‖vecIm b‖) ^ 2 := by
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  rw [norm_sq_eq_norm_vecRe_sq_add_norm_vecIm_sq b]
  linear_combination ((‖vecRe b‖ ^ 2 + ‖vecIm b‖ ^ 2) * ‖a‖ * x * s +
    ((1 - √2) / 2) * (‖vecRe b‖ ^ 2 + ‖vecIm b‖ ^ 2) * ‖a‖ ^ 2) * hsq2 +
    (-((1 + √2) / 2) * (‖vecRe b‖ ^ 2 + ‖vecIm b‖ ^ 2) * (√2 - 1) ^ 2 * ‖a‖ ^ 2 -
      s * ‖a‖ * x * ‖vecIm b‖ ^ 2 + 2 * x * ‖a‖ * ‖vecRe b‖ * ‖vecIm b‖) * hs

/-- Upper scalar–vector quadratic inequality (``). -/
theorem qubit_upper_quadratic_le (a b : EuclideanSpace ℂ (Fin 3)) (x : ℝ) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * x * ‖a‖ * ‖vecRe b‖ * ‖vecIm b‖ ≤
      ((1 + √2) / 2) * (x ^ 2 + ‖a‖ ^ 2) * ‖b‖ ^ 2 := by
  by_cases hx : 0 ≤ x
  · have h := upper_quadratic_diff a b x 1 (by norm_num)
    have h1 : 0 ≤ ((1 + √2) / 2) * ‖b‖ ^ 2 * (x - 1 * (√2 - 1) * ‖a‖) ^ 2 := by positivity
    have h2 : 0 ≤ 1 * ‖a‖ * x * (‖vecRe b‖ - 1 * ‖vecIm b‖) ^ 2 := by positivity
    linarith
  · push Not at hx; have h := upper_quadratic_diff a b x (-1) (by norm_num)
    have h1 : 0 ≤ ((1 + √2) / 2) * ‖b‖ ^ 2 * (x - (-1) * (√2 - 1) * ‖a‖) ^ 2 := by positivity
    have h2 : (-1) * ‖a‖ * x * (‖vecRe b‖ - (-1) * ‖vecIm b‖) ^ 2 ≥ 0 :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [norm_nonneg a]) hx.le) (sq_nonneg _)
    linarith

/-- Equality attainment in `qubit_upper_quadratic_le` when `‖vecRe b‖ = ‖vecIm b‖`. -/
theorem qubit_upper_quadratic_eq_of_norm_vecRe_eq (a b : EuclideanSpace ℂ (Fin 3))
    (hb : ‖vecRe b‖ = ‖vecIm b‖) :
    let x := (√2 - 1) * ‖a‖
    ‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * x * ‖a‖ * ‖vecRe b‖ * ‖vecIm b‖ =
      ((1 + √2) / 2) * (x ^ 2 + ‖a‖ ^ 2) * ‖b‖ ^ 2 := by
  intro x; have h := upper_quadratic_diff a b x 1 (by norm_num)
  rw [hb] at h ⊢; simp at h; linarith

/-- Necessary and sufficient equality condition in `qubit_upper_quadratic_le` for `a, b ≠ 0`. -/
theorem qubit_upper_quadratic_eq_iff {a b : EuclideanSpace ℂ (Fin 3)} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : ℝ) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * x * ‖a‖ * ‖vecRe b‖ * ‖vecIm b‖ =
      ((1 + √2) / 2) * (x ^ 2 + ‖a‖ ^ 2) * ‖b‖ ^ 2 ↔
      x = (√2 - 1) * ‖a‖ ∧ ‖vecRe b‖ = ‖vecIm b‖ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hx, hbi⟩ ↦ hx ▸ qubit_upper_quadratic_eq_of_norm_vecRe_eq a b hbi⟩
  have hsqrt_gt : 1 < √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hc : 0 < (1 + √2) / 2 := by linarith
  have hb_pos : 0 < ‖b‖ ^ 2 := pow_pos (norm_pos_iff.mpr hb) 2
  have hsub := upper_quadratic_diff a b x 1 (by norm_num)
  have hadd := upper_quadratic_diff a b x (-1) (by norm_num)
  rw [heq, sub_self] at hsub hadd
  simp only [one_mul, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg] at hsub hadd
  exact eq_of_quad_sum_sq (mul_pos hc hb_pos) (norm_pos_iff.mpr ha) (by linarith)
    (norm_nonneg _) (norm_nonneg _) (norm_sq_eq_norm_vecRe_sq_add_norm_vecIm_sq b ▸ hb_pos)
    hsub.symm hadd.symm

private lemma lower_quadratic_diff (x s : ℝ) (y z w : EuclideanSpace ℂ (Fin 3)) (hs : s ^ 2 = 1) :
    (‖y‖ ^ 2 + ‖z‖ ^ 2) * (((1 + √2) / 2) * ‖w‖ ^ 2 - ((1 - √2) / 2) * x ^ 2) -
        2 * ‖w‖ * ‖y‖ * ‖z‖ * x =
      ((√2 - 1) / 2) * (‖y‖ ^ 2 + ‖z‖ ^ 2) * (x - s * (√2 + 1) * ‖w‖) ^ 2 +
        s * ‖w‖ * x * (‖y‖ - s * ‖z‖) ^ 2 := by
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  linear_combination ((‖y‖ ^ 2 + ‖z‖ ^ 2) * ‖w‖ * x * s -
    ((√2 + 1) / 2) * (‖y‖ ^ 2 + ‖z‖ ^ 2) * ‖w‖ ^ 2) * hsq2 +
    (-((√2 - 1) / 2) * (‖y‖ ^ 2 + ‖z‖ ^ 2) * (√2 + 1) ^ 2 * ‖w‖ ^ 2 -
      s * ‖w‖ * x * ‖z‖ ^ 2 + 2 * ‖w‖ * ‖y‖ * ‖z‖ * x) * hs

/-- Lower scalar–vector quadratic inequality (``). -/
theorem qubit_lower_quadratic_le (x : ℝ) (y z w : EuclideanSpace ℂ (Fin 3)) :
    2 * ‖w‖ * ‖y‖ * ‖z‖ * x ≤
      (‖y‖ ^ 2 + ‖z‖ ^ 2) * (((1 + √2) / 2) * ‖w‖ ^ 2 - ((1 - √2) / 2) * x ^ 2) := by
  have hsqrt_gt : 1 < √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hc : 0 < (√2 - 1) / 2 := by linarith
  by_cases hx : 0 ≤ x
  · have h := lower_quadratic_diff x 1 y z w (by norm_num)
    have h1 : 0 ≤ ((√2 - 1) / 2) * (‖y‖ ^ 2 + ‖z‖ ^ 2) * (x - 1 * (√2 + 1) * ‖w‖) ^ 2 := by
      positivity
    have h2 : 0 ≤ 1 * ‖w‖ * x * (‖y‖ - 1 * ‖z‖) ^ 2 := by positivity
    linarith
  · push Not at hx; have h := lower_quadratic_diff x (-1) y z w (by norm_num)
    have h1 : 0 ≤ ((√2 - 1) / 2) * (‖y‖ ^ 2 + ‖z‖ ^ 2) * (x - (-1) * (√2 + 1) * ‖w‖) ^ 2 := by
      positivity
    have h2 : (-1) * ‖w‖ * x * (‖y‖ - (-1) * ‖z‖) ^ 2 ≥ 0 :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [norm_nonneg w]) hx.le) (sq_nonneg _)
    linarith

/-- Repaired equality attainment in `qubit_lower_quadratic_le` when `‖y‖ = ‖z‖`. -/
theorem qubit_lower_quadratic_eq_of_norm_eq (y z w : EuclideanSpace ℂ (Fin 3))
    (hyz : ‖y‖ = ‖z‖) :
    let x := (√2 + 1) * ‖w‖
    (‖y‖ ^ 2 + ‖z‖ ^ 2) * (((1 + √2) / 2) * ‖w‖ ^ 2 - ((1 - √2) / 2) * x ^ 2) =
      2 * ‖w‖ * ‖y‖ * ‖z‖ * x := by
  intro x; have h := lower_quadratic_diff x 1 y z w (by norm_num)
  rw [hyz] at h ⊢; simp at h; linarith

/-- Necessary and sufficient equality condition in `qubit_lower_quadratic_le`. -/
theorem qubit_lower_quadratic_eq_iff {y z w : EuclideanSpace ℂ (Fin 3)}
    (hyz_ne : ‖y‖ ^ 2 + ‖z‖ ^ 2 ≠ 0) (hw : w ≠ 0) (x : ℝ) :
    (‖y‖ ^ 2 + ‖z‖ ^ 2) * (((1 + √2) / 2) * ‖w‖ ^ 2 - ((1 - √2) / 2) * x ^ 2) =
      2 * ‖w‖ * ‖y‖ * ‖z‖ * x ↔ x = (√2 + 1) * ‖w‖ ∧ ‖y‖ = ‖z‖ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hx, hyz⟩ ↦ hx ▸ qubit_lower_quadratic_eq_of_norm_eq y z w hyz⟩
  have hsqrt_gt : 1 < √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hc : 0 < (√2 - 1) / 2 := by linarith
  have hyz_pos : 0 < ‖y‖ ^ 2 + ‖z‖ ^ 2 := lt_of_le_of_ne (by positivity) hyz_ne.symm
  have hsub := lower_quadratic_diff x 1 y z w (by norm_num)
  have hadd := lower_quadratic_diff x (-1) y z w (by norm_num)
  rw [heq, sub_self] at hsub hadd
  simp only [one_mul, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg] at hsub hadd
  exact eq_of_quad_sum_sq (mul_pos hc hyz_pos) (norm_pos_iff.mpr hw) (by positivity)
    (norm_nonneg _) (norm_nonneg _) hyz_pos hsub.symm hadd.symm

/-- Counterexample refuting the unedited equality condition `‖y‖ ^ 2 = ‖z‖`. -/
theorem not_qubit_lower_quadratic_eq_of_norm_sq_eq :
    ¬ (∀ y z w : EuclideanSpace ℂ (Fin 3),
        ‖y‖ ^ 2 + ‖z‖ ^ 2 ≠ 0 → ‖y‖ ^ 2 = ‖z‖ →
          let x := (√2 + 1) * ‖w‖
          (‖y‖ ^ 2 + ‖z‖ ^ 2) * (((1 + √2) / 2) * ‖w‖ ^ 2 - ((1 - √2) / 2) * x ^ 2) =
            2 * ‖w‖ * ‖y‖ * ‖z‖ * x) := by
  intro hall
  let y : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 2
  let z : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 4
  let w : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  have hy : ‖y‖ = 2 := by simp [y, PiLp.norm_single]
  have hz : ‖z‖ = 4 := by simp [z, PiLp.norm_single]
  have hw : ‖w‖ = 1 := by simp [w, PiLp.norm_single]
  have heq := hall y z w (by rw [hy, hz]; norm_num) (by rw [hy, hz]; norm_num)
  dsimp only at heq
  have hdiff := lower_quadratic_diff ((√2 + 1) * ‖w‖) 1 y z w (by norm_num)
  rw [heq, sub_self, hy, hz, hw] at hdiff; norm_num at hdiff
  linarith [show 0 < √2 + 1 by positivity]

/-! ### 3. Normalized Pauli Basis Built on `TauCeti.pauli` -/

private lemma inv_sqrt_two_mul_self_complex :
    ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by positivity)]; norm_num

/-- Zeroth normalized Pauli basis element `F₀ = (1 / √2) • 1` of `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliBasis0 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / √2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional expansion of `pauliBasis0`. -/
theorem pauliBasis0_def :
    pauliBasis0 = ((1 / √2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

@[simp, grind =] theorem pauliBasis0_apply (i j : Fin 2) :
    pauliBasis0 i j = ((1 / √2 : ℝ) : ℂ) * (if i = j then 1 else 0) := by
  simp [pauliBasis0_def, Matrix.one_apply]

/-- Spatial normalized Pauli basis elements `F₁, F₂, F₃ = σᵢ / √2` built on `TauCeti.pauli`. -/
def pauliBasisVec (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / √2 : ℝ) : ℂ) • TauCeti.pauli (Pi.single i 1)

/-- Definitional expansion of `pauliBasisVec`. -/
theorem pauliBasisVec_def (i : Fin 3) :
    pauliBasisVec i = ((1 / √2 : ℝ) : ℂ) • TauCeti.pauli (Pi.single i 1) := by rfl

@[simp, grind =] theorem conjTranspose_pauliBasis0 : pauliBasis0ᴴ = pauliBasis0 := by
  simp [pauliBasis0_def]

@[simp, grind =] theorem conjTranspose_pauliBasisVec (i : Fin 3) :
    (pauliBasisVec i)ᴴ = pauliBasisVec i := by
  rw [pauliBasisVec_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (TauCeti.isHermitian_pauli (Pi.single i 1)).eq]

@[simp, grind =] theorem trace_pauliBasis0 : pauliBasis0.trace = (√2 : ℂ) := by
  rw [pauliBasis0_def, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have h : (1 / √2 : ℝ) * 2 = √2 := by
    have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hne]; exact (Real.sq_sqrt (by positivity)).symm
  exact_mod_cast h

@[simp, grind =] theorem trace_pauliBasisVec (i : Fin 3) : (pauliBasisVec i).trace = 0 := by
  rw [pauliBasisVec_def, Matrix.trace_smul, TauCeti.trace_pauli, smul_zero]

/-- Unit normalization of `pauliBasis0` in the Frobenius inner product. -/
@[grind =] theorem inner_pauliBasis0_self : ⟪pauliBasis0, pauliBasis0⟫_ℂ = 1 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_pauliBasis0,
    pauliBasis0_def, smul_mul_smul_comm, mul_one, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, inv_sqrt_two_mul_self_complex]; norm_num

/-- Orthogonality of `pauliBasis0` and `pauliBasisVec i` in the Frobenius inner product. -/
@[grind =] theorem inner_pauliBasis0_pauliBasisVec (i : Fin 3) :
    ⟪pauliBasis0, pauliBasisVec i⟫_ℂ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_pauliBasis0,
    pauliBasis0_def, smul_mul_assoc, one_mul, Matrix.trace_smul, trace_pauliBasisVec, smul_zero]

/-- Orthogonality of `pauliBasisVec i` and `pauliBasis0` in the Frobenius inner product. -/
@[grind =] theorem inner_pauliBasisVec_pauliBasis0 (i : Fin 3) :
    ⟪pauliBasisVec i, pauliBasis0⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_pauliBasis0_pauliBasisVec, map_zero]

/-- Orthonormality of the spatial Pauli basis elements in the Frobenius inner product. -/
theorem inner_pauliBasisVec (i j : Fin 3) :
    ⟪pauliBasisVec i, pauliBasisVec j⟫_ℂ = if i = j then 1 else 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_pauliBasisVec,
    pauliBasisVec_def, pauliBasisVec_def, smul_mul_smul_comm, Matrix.trace_smul,
    TauCeti.trace_pauli_mul_pauli, smul_eq_mul, inv_sqrt_two_mul_self_complex]
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]

private def pauliComplex (a : EuclideanSpace ℂ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (vecRe a).ofLp + Complex.I • TauCeti.pauli (vecIm a).ofLp

private lemma pauliComplex_trace (a : EuclideanSpace ℂ (Fin 3)) : (pauliComplex a).trace = 0 := by
  simp [pauliComplex, TauCeti.trace_pauli]

private lemma pauliComplex_conjTranspose (a : EuclideanSpace ℂ (Fin 3)) :
    (pauliComplex a)ᴴ = pauliComplex (vecConj a) := by
  rw [pauliComplex, pauliComplex, show (vecRe (vecConj a)).ofLp = (vecRe a).ofLp by ext i; simp,
    show (vecIm (vecConj a)).ofLp = -(vecIm a).ofLp by ext i; simp, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, (TauCeti.isHermitian_pauli _).eq,
    (TauCeti.isHermitian_pauli _).eq, Complex.star_def, Complex.conj_I, map_neg, smul_neg, neg_smul]

private lemma pauliComplex_add (a b : EuclideanSpace ℂ (Fin 3)) :
    pauliComplex (a + b) = pauliComplex a + pauliComplex b := by
  rw [pauliComplex, pauliComplex, pauliComplex,
    show (vecRe (a + b)).ofLp = (vecRe a).ofLp + (vecRe b).ofLp by ext i; simp,
    show (vecIm (a + b)).ofLp = (vecIm a).ofLp + (vecIm b).ofLp by ext i; simp,
    map_add, map_add, smul_add]; abel

private lemma pauliComplex_smul (c : ℂ) (a : EuclideanSpace ℂ (Fin 3)) :
    pauliComplex (c • a) = c • pauliComplex a := by
  have hreal (r : ℝ) (v : EuclideanSpace ℂ (Fin 3)) :
      pauliComplex ((r : ℂ) • v) = (r : ℂ) • pauliComplex v := by
    rw [pauliComplex, pauliComplex,
      show (vecRe ((r : ℂ) • v)).ofLp = r • (vecRe v).ofLp by ext i; simp,
      show (vecIm ((r : ℂ) • v)).ofLp = r • (vecIm v).ofLp by ext i; simp,
      TauCeti.pauli.map_smul, TauCeti.pauli.map_smul, ← Complex.coe_smul, ← Complex.coe_smul,
      smul_add, smul_comm]
  have hI (v : EuclideanSpace ℂ (Fin 3)) :
      pauliComplex (Complex.I • v) = Complex.I • pauliComplex v := by
    rw [pauliComplex, pauliComplex, show (vecRe (Complex.I • v)).ofLp =
      -(vecIm v).ofLp by ext i; simp,
      show (vecIm (Complex.I • v)).ofLp = (vecRe v).ofLp by ext i; simp,
      map_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]
  have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by rw [mul_comm, Complex.re_add_im]
  rw [hc, add_smul, mul_smul, pauliComplex_add, hreal, hI, hreal, add_smul, mul_smul]

private lemma pauliComplex_single_one (i : Fin 3) :
    pauliComplex (EuclideanSpace.single i 1) = TauCeti.pauli (Pi.single i 1) := by
  rw [pauliComplex, show (vecRe (EuclideanSpace.single i 1)).ofLp = Pi.single i 1 by
      ext j; fin_cases i <;> fin_cases j <;> simp,
    show (vecIm (EuclideanSpace.single i 1)).ofLp =
      0 by ext j; fin_cases i <;> fin_cases j <;> simp,
    map_zero, smul_zero, add_zero]

private lemma pauliComplex_mul_pauliComplex (a b : EuclideanSpace ℂ (Fin 3)) :
    pauliComplex a * pauliComplex b =
      ⟪vecConj a, b⟫_ℂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.I • pauliComplex (WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)) := by
  let x₁ : Fin 3 → ℝ := (vecRe a).ofLp; let y₁ : Fin 3 → ℝ := (vecIm a).ofLp
  let x₂ : Fin 3 → ℝ := (vecRe b).ofLp; let y₂ : Fin 3 → ℝ := (vecIm b).ofLp
  have hre_cross : (vecRe (WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp))).ofLp = x₁ ⨯₃ x₂ - y₁ ⨯₃ y₂ := by
    ext i; fin_cases i <;> simp [x₁, y₁, x₂, y₂, cross_apply] <;> ring
  have him_cross : (vecIm (WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp))).ofLp = x₁ ⨯₃ y₂ + y₁ ⨯₃ x₂ := by
    ext i; fin_cases i <;> simp [x₁, y₁, x₂, y₂, cross_apply] <;> ring
  have hinner : ⟪vecConj a, b⟫_ℂ =
      ((x₁ ⬝ᵥ x₂ - y₁ ⬝ᵥ y₂ : ℝ) : ℂ) + Complex.I * ((x₁ ⬝ᵥ y₂ + y₁ ⬝ᵥ x₂ : ℝ) : ℂ) := by
    rw [inner_vecConj_left]; apply Complex.ext
    · simp [x₁, y₁, x₂, y₂, dotProduct, Fin.sum_univ_three, Complex.mul_re]; ring
    · simp [x₁, y₁, x₂, y₂, dotProduct, Fin.sum_univ_three, Complex.mul_im]; ring
  change (TauCeti.pauli x₁ + Complex.I • TauCeti.pauli y₁) *
      (TauCeti.pauli x₂ + Complex.I • TauCeti.pauli y₂) = _
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm,
    Complex.I_mul_I, neg_one_smul, TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli,
    TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli, pauliComplex, hre_cross, him_cross,
    hinner, map_sub, map_add, Complex.ofReal_sub, Complex.ofReal_add]
  ext r s; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]; ring

/-- Expansion `pauliMatrix a₀ a = a₀ • F₀ + ∑ i, a i • Fᵢ` in the normalized Pauli basis. -/
def pauliMatrix (a₀ : ℂ) (a : EuclideanSpace ℂ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  a₀ • pauliBasis0 + ∑ i : Fin 3, a i • pauliBasisVec i

/-- Definitional expansion of `pauliMatrix`. -/
theorem pauliMatrix_def (a₀ : ℂ) (a : EuclideanSpace ℂ (Fin 3)) :
    pauliMatrix a₀ a = a₀ • pauliBasis0 + ∑ i : Fin 3, a i • pauliBasisVec i := by rfl

private lemma pauliMatrix_eq_smul_one_add_pauliComplex (a₀ : ℂ) (a : EuclideanSpace ℂ (Fin 3)) :
    pauliMatrix a₀ a =
      ((1 / √2 : ℝ) : ℂ) • (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliComplex a) := by
  have ha : a = ∑ i : Fin 3, a i • EuclideanSpace.single i 1 := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  have hsum : ∑ i : Fin 3, a i • pauliBasisVec i = ((1 / √2 : ℝ) : ℂ) • pauliComplex a := by
    conv_rhs => rw [ha]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, pauliComplex_add, pauliComplex_add,
      pauliComplex_smul, pauliComplex_smul, pauliComplex_smul, pauliComplex_single_one,
      pauliComplex_single_one, pauliComplex_single_one, pauliBasisVec_def, pauliBasisVec_def,
      pauliBasisVec_def, smul_add, smul_add, smul_comm (a 0), smul_comm (a 1), smul_comm (a 2)]
  rw [pauliMatrix_def, pauliBasis0_def, hsum, smul_add, smul_comm]

@[simp, grind =] theorem pauliMatrix_zero_zero : pauliMatrix 0 0 = 0 := by simp [pauliMatrix_def]

@[simp, grind =] theorem conjTranspose_pauliMatrix (a₀ : ℂ) (a : EuclideanSpace ℂ (Fin 3)) :
    (pauliMatrix a₀ a)ᴴ = pauliMatrix (star a₀) (vecConj a) := by
  simp [pauliMatrix_def, Matrix.conjTranspose_sum]

/-- Trace of `pauliMatrix a₀ a`: `(pauliMatrix a₀ a).trace = √2 * a₀`. -/
@[simp, grind =] theorem trace_pauliMatrix (a₀ : ℂ) (a : EuclideanSpace ℂ (Fin 3)) :
    (pauliMatrix a₀ a).trace = (√2 : ℂ) * a₀ := by
  rw [pauliMatrix_def, Matrix.trace_add, Matrix.trace_smul, trace_pauliBasis0,
    Matrix.trace_sum]; simp [mul_comm]

/-- `pauliMatrix a₀ a` is traceless if and only if its scalar coordinate `a₀` vanishes. -/
@[grind =] theorem trace_pauliMatrix_eq_zero_iff (a₀ : ℂ) (a : EuclideanSpace ℂ (Fin 3)) :
    (pauliMatrix a₀ a).trace = 0 ↔ a₀ = 0 := by
  have hne : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [trace_pauliMatrix, mul_eq_zero]; simp [hne]

/-- `pauliMatrix a₀ a` is Hermitian when `a₀` is real and `a = ofRealVec3 u`. -/
theorem isHermitian_pauliMatrix_ofReal (x : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (pauliMatrix (x : ℂ) (ofRealVec3 u)).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_pauliMatrix]; simp

/-- Frobenius inner product of two Pauli-expanded $2 \times 2$ matrices. -/
theorem inner_pauliMatrix (a₀ b₀ : ℂ) (a b : EuclideanSpace ℂ (Fin 3)) :
    ⟪pauliMatrix a₀ a, pauliMatrix b₀ b⟫_ℂ = star a₀ * b₀ + ⟪a, b⟫_ℂ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_pauliMatrix,
    pauliMatrix_eq_smul_one_add_pauliComplex, pauliMatrix_eq_smul_one_add_pauliComplex,
    smul_mul_smul_comm, inv_sqrt_two_mul_self_complex]
  simp only [add_mul, mul_add, mul_one, smul_mul_assoc, one_mul, mul_smul_comm, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, pauliComplex_trace, add_zero,
    pauliComplex_mul_pauliComplex, vecConj_vecConj, smul_eq_mul]; ring

/-- **Parseval identity**: `‖pauliMatrix a₀ a‖ ^ 2 = ‖a₀‖ ^ 2 + ‖a‖ ^ 2`. -/
theorem norm_pauliMatrix_sq (a₀ : ℂ) (a : EuclideanSpace ℂ (Fin 3)) :
    ‖pauliMatrix a₀ a‖ ^ 2 = ‖a₀‖ ^ 2 + ‖a‖ ^ 2 := by
  have hc := inner_pauliMatrix a₀ a₀ a a
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, RCLike.star_def,
    Complex.conj_mul'] at hc
  simpa [← Complex.ofReal_pow] using congrArg Complex.re hc

/-- Scalar Pauli coordinate `a₀ = ⟪pauliBasis0, M⟫_ℂ` of a $2 \times 2$ complex matrix. -/
def pauliScalarCoord (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := ⟪pauliBasis0, M⟫_ℂ

/-- Definitional expansion of `pauliScalarCoord`. -/
theorem pauliScalarCoord_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliScalarCoord M = ⟪pauliBasis0, M⟫_ℂ := by rfl

/-- Spatial Pauli coordinate vector `aᵢ = ⟪pauliBasisVec i, M⟫_ℂ` in `EuclideanSpace ℂ (Fin 3)`. -/
def pauliVecCoord (M : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ ⟪pauliBasisVec i, M⟫_ℂ

/-- Definitional expansion of `pauliVecCoord`. -/
theorem pauliVecCoord_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliVecCoord M = WithLp.toLp 2 fun i ↦ ⟪pauliBasisVec i, M⟫_ℂ := by rfl

@[simp, grind =] theorem pauliVecCoord_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 3) :
    pauliVecCoord M i = ⟪pauliBasisVec i, M⟫_ℂ := by rw [pauliVecCoord_def]

@[simp, grind =] theorem pauliScalarCoord_pauliMatrix (a₀ : ℂ) (a : EuclideanSpace ℂ (Fin 3)) :
    pauliScalarCoord (pauliMatrix a₀ a) = a₀ := by
  have h0 : pauliBasis0 = pauliMatrix 1 0 := by simp [pauliMatrix_def]
  rw [pauliScalarCoord_def, h0, inner_pauliMatrix]; simp

@[simp, grind =] theorem pauliVecCoord_pauliMatrix (a₀ : ℂ) (a : EuclideanSpace ℂ (Fin 3)) :
    pauliVecCoord (pauliMatrix a₀ a) = a := by
  ext i
  have hi : pauliBasisVec i = pauliMatrix 0 (EuclideanSpace.single i 1) := by
    simp [pauliMatrix_def, PiLp.single_apply]
  rw [pauliVecCoord_apply, hi, inner_pauliMatrix, EuclideanSpace.inner_single_left]; simp

private lemma exists_pauli_decomp_of_isHermitian {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H.IsHermitian) :
    ∃ (c : ℝ) (x : Fin 3 → ℝ), H = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli x := by
  let c : ℝ := (1 / 2 : ℝ) * H.trace.re
  let H₀ : Matrix (Fin 2) (Fin 2) ℂ := H - (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hH₀_herm : H₀.IsHermitian := hH.sub (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal])
  have htr_im : H.trace.im = 0 :=
    Complex.conj_eq_iff_im.mp (by rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, hH.eq])
  have hH₀_tr : H₀.trace = 0 := by
    apply Complex.ext; · simp [H₀, c, Matrix.trace_fin_two]; ring
    · simp [H₀, htr_im]
  exact ⟨c, TauCeti.pauliCoord H₀, by rw [TauCeti.pauli_pauliCoord hH₀_herm hH₀_tr]; simp [H₀]⟩

/-- Completeness reconstruction identity: every $2 \times 2$ complex matrix equals the Pauli
expansion of its scalar and spatial Pauli coordinates. -/
@[simp, grind =] theorem pauliMatrix_pauliScalarCoord_pauliVecCoord (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliMatrix (pauliScalarCoord M) (pauliVecCoord M) = M := by
  let H₁ : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (M + Mᴴ)
  let H₂ : Matrix (Fin 2) (Fin 2) ℂ := (-(Complex.I * ((1 / 2 : ℝ) : ℂ))) • (M - Mᴴ)
  obtain ⟨c₁, x₁, hx₁⟩ := exists_pauli_decomp_of_isHermitian
    (show H₁.IsHermitian by ext r s; simp [H₁, Complex.ext_iff]; constructor <;> ring)
  obtain ⟨c₂, x₂, hx₂⟩ := exists_pauli_decomp_of_isHermitian
    (show H₂.IsHermitian by ext r s; simp [H₂, Complex.ext_iff]; constructor <;> ring)
  let u : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun i ↦ (x₁ i : ℂ) + Complex.I * (x₂ i : ℂ)
  have hM : M = pauliMatrix ((√2 : ℂ) * ((c₁ : ℂ) + Complex.I * (c₂ : ℂ))) ((√2 : ℂ) • u) := by
    have hsplit : M = H₁ + Complex.I • H₂ := by
      ext r s; simp [H₁, H₂, Complex.ext_iff]; constructor <;> ring
    have hscale : ((1 / √2 : ℝ) : ℂ) * (√2 : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div_mul_cancel (Real.sqrt_pos.mpr zero_lt_two).ne',
        Complex.ofReal_one]
    rw [pauliMatrix_eq_smul_one_add_pauliComplex, pauliComplex_smul, smul_add, ← smul_assoc,
      smul_eq_mul, ← mul_assoc, hscale, one_mul, ← smul_assoc, smul_eq_mul, hscale, one_smul,
      hsplit, hx₁, hx₂, pauliComplex, show (vecRe u).ofLp = x₁ by ext i; simp [u],
      show (vecIm u).ofLp = x₂ by ext i; simp [u], add_smul, mul_smul, smul_add]; abel
  rw [hM, pauliScalarCoord_pauliMatrix, pauliVecCoord_pauliMatrix]

/-- Every $2 \times 2$ complex matrix admits an explicit expansion in the normalized Pauli basis. -/
theorem exists_pauliMatrix_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (a₀ : ℂ) (a : EuclideanSpace ℂ (Fin 3)),
      M = pauliMatrix a₀ a ∧ a₀ = ⟪pauliBasis0, M⟫_ℂ ∧ ∀ i, a i = ⟪pauliBasisVec i, M⟫_ℂ :=
  ⟨pauliScalarCoord M, pauliVecCoord M,
    (pauliMatrix_pauliScalarCoord_pauliVecCoord M).symm, by rw [pauliScalarCoord_def],
    fun _ ↦ by rw [pauliVecCoord_apply]⟩

/-- The scalar Pauli coordinate vanishes if and only if the matrix is traceless. -/
@[simp, grind =] theorem pauliScalarCoord_eq_zero_iff_trace_eq_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliScalarCoord M = 0 ↔ M.trace = 0 := by
  conv_rhs => rw [← pauliMatrix_pauliScalarCoord_pauliVecCoord M]
  rw [trace_pauliMatrix_eq_zero_iff]

/-- Each standard Pauli matrix `TauCeti.pauli (Pi.single i 1)` equals `pauliMatrix 0 (√2 • eᵢ)`. -/
theorem pauli_single_eq_pauliMatrix (i : Fin 3) :
    TauCeti.pauli (Pi.single i 1) = pauliMatrix 0 (EuclideanSpace.single i (√2 : ℂ)) := by
  have he : EuclideanSpace.single i (√2 : ℂ) = (√2 : ℂ) • EuclideanSpace.single i 1 := by
    ext j; by_cases hij : j = i <;> simp [hij]
  have hscale : ((1 / √2 : ℝ) : ℂ) * (√2 : ℂ) = 1 := by
    exact_mod_cast one_div_mul_cancel (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [pauliMatrix_eq_smul_one_add_pauliComplex, zero_smul, zero_add, he, pauliComplex_smul,
    pauliComplex_single_one, smul_smul, hscale, one_smul]

/-! ### 4. Pauli Expansion of `relaxationFunctional` and Conjugation Erratum -/

private lemma vecConj_add (a b : EuclideanSpace ℂ (Fin 3)) :
    vecConj (a + b) = vecConj a + vecConj b := by ext i; simp

private lemma vecConj_smul (c : ℂ) (a : EuclideanSpace ℂ (Fin 3)) :
    vecConj (c • a) = star c • vecConj a := by ext i; simp

private lemma pauliMatrix_commutator (a₀ b₀ : ℂ) (a b : EuclideanSpace ℂ (Fin 3)) :
    pauliMatrix a₀ a * pauliMatrix b₀ b - pauliMatrix b₀ b * pauliMatrix a₀ a =
      (Complex.I * (√2 : ℂ)) • pauliMatrix 0 (WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)) := by
  have hanti : WithLp.toLp 2 (b.ofLp ⨯₃ a.ofLp) =
      (-1 : ℂ) • WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp) := by
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  have hneg : pauliComplex ((-1 : ℂ) • WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)) =
      -pauliComplex (WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)) := by rw [pauliComplex_smul, neg_one_smul]
  have hscale : (Complex.I * (√2 : ℂ)) * ((1 / √2 : ℝ) : ℂ) = Complex.I := by
    have hc : (√2 : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_one_div_cancel (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [mul_assoc, hc, mul_one]
  rw [pauliMatrix_eq_smul_one_add_pauliComplex 0, zero_smul, zero_add, smul_smul, hscale,
    pauliMatrix_eq_smul_one_add_pauliComplex a₀ a, pauliMatrix_eq_smul_one_add_pauliComplex b₀ b,
    smul_mul_smul_comm, smul_mul_smul_comm, inv_sqrt_two_mul_self_complex, ← smul_sub]
  have hcomm : (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliComplex a) *
        (b₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliComplex b) -
      (b₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliComplex b) *
        (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliComplex a) =
      (2 * Complex.I) • pauliComplex (WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)) := by
    simp only [add_mul, mul_add, mul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      pauliComplex_mul_pauliComplex, hanti, hneg]
    rw [show ⟪vecConj b, a⟫_ℂ = ⟪vecConj a, b⟫_ℂ by simp only [inner_vecConj_left, mul_comm],
      smul_neg]
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  rw [hcomm, smul_smul]; congr 1; ring

private lemma norm_pauliMatrix_commutator_sq (a₀ b₀ : ℂ) (a b : EuclideanSpace ℂ (Fin 3)) :
    ‖pauliMatrix a₀ a * pauliMatrix b₀ b - pauliMatrix b₀ b * pauliMatrix a₀ a‖ ^ 2 =
      2 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ‖⟪a, b⟫_ℂ‖ ^ 2) := by
  rw [pauliMatrix_commutator, norm_smul, mul_pow, norm_pauliMatrix_sq, norm_zero, zero_pow
    two_ne_zero, zero_add, norm_crossProduct_sq, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by positivity)]

private lemma inner_cross_vecConj_self_eq (a b : EuclideanSpace ℂ (Fin 3)) :
    ⟪vecConj (WithLp.toLp 2 ((vecConj a).ofLp ⨯₃ a.ofLp)),
        WithLp.toLp 2 ((vecConj b).ofLp ⨯₃ b.ofLp)⟫_ℂ =
      ((‖⟪vecConj a, b⟫_ℂ‖ ^ 2 - ‖⟪a, b⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_vecConj_left]
  have hlhs : (∑ i : Fin 3, (WithLp.toLp 2 ((vecConj a).ofLp ⨯₃ a.ofLp)) i *
      (WithLp.toLp 2 ((vecConj b).ofLp ⨯₃ b.ofLp)) i) =
      (vecConj a).ofLp ⨯₃ a.ofLp ⬝ᵥ (vecConj b).ofLp ⨯₃ b.ofLp := rfl
  rw [hlhs, cross_dot_cross,
    show (vecConj a).ofLp ⬝ᵥ (vecConj b).ofLp = star ⟪vecConj a, b⟫_ℂ by
      simp [dotProduct, inner_vecConj_left, star_sum],
    show a.ofLp ⬝ᵥ b.ofLp = ⟪vecConj a, b⟫_ℂ by simp [dotProduct, inner_vecConj_left],
    show (vecConj a).ofLp ⬝ᵥ b.ofLp = ⟪a, b⟫_ℂ by
      simp [dotProduct, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm],
    show a.ofLp ⬝ᵥ (vecConj b).ofLp = star ⟪a, b⟫_ℂ by
      simp [dotProduct, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, star_sum, mul_comm],
    RCLike.star_def, Complex.conj_mul', Complex.mul_conj']
  push_cast; ring

/-- Exact Pauli-basis expansion of `relaxationFunctional` (`\eqref{eq:gBex}`). -/
theorem relaxationFunctional_pauliMatrix (a₀ b₀ : ℂ) (a b : EuclideanSpace ℂ (Fin 3)) :
    relaxationFunctional (pauliMatrix a₀ a) (pauliMatrix b₀ b) =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 - (1 / 2) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪vecConj a, b⟫_ℂ‖ ^ 2) -
        (a₀ * ⟪a, WithLp.toLp 2 ((vecConj b).ofLp ⨯₃ b.ofLp)⟫_ℂ).im := by
  let A := pauliMatrix a₀ a; let B := pauliMatrix b₀ b
  let ca := WithLp.toLp 2 ((vecConj a).ofLp ⨯₃ a.ofLp)
  let cb := WithLp.toLp 2 ((vecConj b).ofLp ⨯₃ b.ofLp)
  rw [relaxationFunctional_eq_norm_commutator_add_re_trace]
  have hBself : Bᴴ * B - B * Bᴴ = Complex.I • pauliComplex cb := by
    have h1 : Bᴴ * B - B * Bᴴ = (Complex.I * (√2 : ℂ)) • pauliMatrix 0 cb := by
      simpa [B, cb] using pauliMatrix_commutator (star b₀) b₀ (vecConj b) b
    have hc : (√2 : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_one_div_cancel (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [h1, pauliMatrix_eq_smul_one_add_pauliComplex, zero_smul, zero_add, smul_smul, mul_assoc,
      hc, mul_one]
  have hAA : Aᴴ * A = ((1 / 2 : ℂ)) •
      ((star a₀ * a₀ + ⟪vecConj (vecConj a), a⟫_ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        pauliComplex (star a₀ • a + a₀ • vecConj a + Complex.I • ca)) := by
    dsimp only [A, ca]
    rw [conjTranspose_pauliMatrix, pauliMatrix_eq_smul_one_add_pauliComplex,
      pauliMatrix_eq_smul_one_add_pauliComplex, smul_mul_smul_comm, inv_sqrt_two_mul_self_complex]
    congr 1; simp only [add_mul, mul_add, mul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      smul_add, pauliComplex_mul_pauliComplex, pauliComplex_add, pauliComplex_smul]
    ext r s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have htr : (Aᴴ * A * (Bᴴ * B - B * Bᴴ)).trace =
      Complex.I * star a₀ * ⟪vecConj a, cb⟫_ℂ + Complex.I * a₀ * ⟪a, cb⟫_ℂ -
        ⟪vecConj ca, cb⟫_ℂ := by
    rw [hAA, hBself, smul_mul_smul_comm, add_mul, smul_mul_assoc, one_mul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_smul, pauliComplex_trace, smul_zero, zero_add,
      pauliComplex_mul_pauliComplex, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Matrix.trace_smul, pauliComplex_trace, smul_zero, add_zero, smul_eq_mul,
      vecConj_add, vecConj_add, vecConj_smul, vecConj_smul, vecConj_smul, inner_add_left,
      inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, vecConj_vecConj]
    simp only [RCLike.star_def, Complex.conj_I, starRingEnd_self_apply, map_neg]
    linear_combination ⟪vecConj ca, cb⟫_ℂ * Complex.I_sq
  have hconj_term : Complex.I * star a₀ * ⟪vecConj a, cb⟫_ℂ =
      star (Complex.I * a₀ * ⟪a, cb⟫_ℂ) := by
    have hw : vecConj cb = -cb := by ext i; fin_cases i <;> simp [cb, cross_apply] <;> ring
    have h2 := congrArg star (hw ▸ inner_vecConj_right a cb)
    rw [inner_neg_right, star_neg, star_star] at h2
    rw [show ⟪vecConj a, cb⟫_ℂ = -star ⟪a, cb⟫_ℂ by linear_combination -h2,
      star_mul, star_mul, RCLike.star_def, Complex.conj_I]; ring
  rw [norm_pauliMatrix_commutator_sq, htr, hconj_term, inner_cross_vecConj_self_eq,
    mul_assoc Complex.I a₀ ⟪a, cb⟫_ℂ]
  let Z : ℂ := a₀ * ⟪a, cb⟫_ℂ
  have hre : (star (Complex.I * Z) + Complex.I * Z -
        ((‖⟪vecConj a, b⟫_ℂ‖ ^ 2 - ‖⟪a, b⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re =
      -2 * Z.im - (‖⟪vecConj a, b⟫_ℂ‖ ^ 2 - ‖⟪a, b⟫_ℂ‖ ^ 2) := by
    simp only [Complex.sub_re, Complex.add_re, RCLike.star_def, Complex.conj_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.ofReal_re]; ring
  change (1 / 2 : ℝ) * (2 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ‖⟪a, b⟫_ℂ‖ ^ 2) +
      (star (Complex.I * Z) + Complex.I * Z -
        ((‖⟪vecConj a, b⟫_ℂ‖ ^ 2 - ‖⟪a, b⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re) = _
  rw [hre]; ring

/-- Equivalent real-cross-product Pauli expansion (`\eqref{eq:gBex2}`). -/
theorem relaxationFunctional_pauliMatrix_eq_re_crossProduct (a₀ b₀ : ℂ)
    (a b : EuclideanSpace ℂ (Fin 3)) :
    relaxationFunctional (pauliMatrix a₀ a) (pauliMatrix b₀ b) =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 - (1 / 2) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪vecConj a, b⟫_ℂ‖ ^ 2) -
        2 * (a₀ * ⟪a, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ).re := by
  rw [relaxationFunctional_pauliMatrix, crossProduct_vecConj_self, inner_smul_right]
  let W : ℂ := a₀ * ⟪a, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ
  have him : (a₀ * (2 * Complex.I *
      ⟪a, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ)).im = 2 * W.re := by
    rw [show a₀ * (2 * Complex.I *
      ⟪a, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ) =
      2 * (Complex.I * W) by dsimp only [W]; ring]; simp [Complex.mul_im]
  rw [him]

/-- When `a₀.im = 0`, `star a₀ = a₀` and both `star a₀` formulas coincide with
`relaxationFunctional (pauliMatrix a₀ a) (pauliMatrix b₀ b)`. -/
theorem relaxationFunctional_pauliMatrix_of_im_eq_zero {a₀ : ℂ} (ha₀ : a₀.im = 0) (b₀ : ℂ)
    (a b : EuclideanSpace ℂ (Fin 3)) :
    relaxationFunctional (pauliMatrix a₀ a) (pauliMatrix b₀ b) =
        ‖a‖ ^ 2 * ‖b‖ ^ 2 - (1 / 2) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪vecConj a, b⟫_ℂ‖ ^ 2) -
          (star a₀ * ⟪a, WithLp.toLp 2 ((vecConj b).ofLp ⨯₃ b.ofLp)⟫_ℂ).im ∧
      relaxationFunctional (pauliMatrix a₀ a) (pauliMatrix b₀ b) =
        ‖a‖ ^ 2 * ‖b‖ ^ 2 - (1 / 2) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪vecConj a, b⟫_ℂ‖ ^ 2) -
          2 * (star a₀ *
            ⟪a, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ).re := by
  rw [show star a₀ = a₀ by rw [RCLike.star_def]; exact Complex.conj_eq_iff_im.mpr ha₀]
  exact ⟨relaxationFunctional_pauliMatrix a₀ b₀ a b,
    relaxationFunctional_pauliMatrix_eq_re_crossProduct a₀ b₀ a b⟩

/-- Counterexample refuting the unedited `star a₀` imaginary-part Pauli formula
(`\eqref{eq:gBex}`). -/
theorem not_relaxationFunctional_pauliMatrix_star_im :
    ¬ (∀ (a₀ b₀ : ℂ) (a b : EuclideanSpace ℂ (Fin 3)),
        relaxationFunctional (pauliMatrix a₀ a) (pauliMatrix b₀ b) =
          ‖a‖ ^ 2 * ‖b‖ ^ 2 - (1 / 2) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪vecConj a, b⟫_ℂ‖ ^ 2) -
            (star a₀ * ⟪a, WithLp.toLp 2 ((vecConj b).ofLp ⨯₃ b.ofLp)⟫_ℂ).im) := by
  intro hall
  let a : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 Complex.I
  let b : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 Complex.I
  have heq := hall Complex.I 0 a b
  rw [relaxationFunctional_pauliMatrix] at heq
  have hcross : WithLp.toLp 2 ((vecConj b).ofLp ⨯₃ b.ofLp) =
      EuclideanSpace.single 2 (2 * Complex.I) := by
    rw [crossProduct_vecConj_self]; ext i; fin_cases i <;> simp [b, cross_apply, two_mul]
  rw [show ⟪a, WithLp.toLp 2 ((vecConj b).ofLp ⨯₃ b.ofLp)⟫_ℂ = 2 by
    rw [hcross]; simp [a, PiLp.inner_apply, PiLp.single_apply, mul_assoc]] at heq
  simp only [RCLike.star_def, Complex.conj_I, neg_mul, Complex.neg_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at heq; linarith

/-- Counterexample refuting the unedited `star a₀` real-part Pauli formula
(`\eqref{eq:gBex2}`). -/
theorem not_relaxationFunctional_pauliMatrix_star_re :
    ¬ (∀ (a₀ b₀ : ℂ) (a b : EuclideanSpace ℂ (Fin 3)),
        relaxationFunctional (pauliMatrix a₀ a) (pauliMatrix b₀ b) =
          ‖a‖ ^ 2 * ‖b‖ ^ 2 - (1 / 2) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪vecConj a, b⟫_ℂ‖ ^ 2) -
            2 * (star a₀ *
              ⟪a, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ).re) := by
  intro hall
  let a : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 Complex.I
  let b : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 Complex.I
  have heq := hall Complex.I 0 a b
  rw [relaxationFunctional_pauliMatrix_eq_re_crossProduct] at heq
  have hcross : ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp)) =
      EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp [b, cross_apply]
  rw [show ⟪a, ofRealVec3 (WithLp.toLp 2 ((vecRe b).ofLp ⨯₃ (vecIm b).ofLp))⟫_ℂ = -Complex.I by
    rw [hcross]; simp [a, PiLp.inner_apply, PiLp.single_apply]] at heq
  simp only [RCLike.star_def, Complex.conj_I, neg_mul, mul_neg, neg_neg, Complex.I_mul_I,
    Complex.neg_re, Complex.one_re] at heq; linarith

end Papers.arxiv_2106_08016
