module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Observer Path Planning: Kinematics, Fisher Information, and Sobolev Carriers

This module formalizes the observer kinematics, bearing measurement model, Fisher information
matrix, Sobolev/Lebesgue carriers, and vector representative API from C. Yalçın Kaya,
*Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`, Sections 1–2), built on
canonical carriers (`Real.arctan2`, `TauCeti.W1p`, `Lp`, `EuclideanSpace`, and `Matrix`).

## Main declarations

* `Papers.arxiv_2103_02059.relativePos`, `Papers.arxiv_2103_02059.tan_arctan2`,
  `Papers.arxiv_2103_02059.cos_arctan2`, `Papers.arxiv_2103_02059.sin_arctan2`,
  `Papers.arxiv_2103_02059.fisherMatrix`, `Papers.arxiv_2103_02059.fisherMatrix_posSemidef`,
  `Papers.arxiv_2103_02059.det_fisherMatrix_pos`,
  `Papers.arxiv_2103_02059.fisherMatrix_posDef`: bearing kinematics and Fisher information
  matrix properties.
* `Papers.arxiv_2103_02059.W12Interval`, `Papers.arxiv_2103_02059.L2Interval`,
  `Papers.arxiv_2103_02059.LinfInterval`, `Papers.arxiv_2103_02059.w12VecRep`,
  `Papers.arxiv_2103_02059.exists_w12Vec_of_eq_add_intervalIntegral`: Sobolev and Lebesgue
  function-space carriers and vector representatives.

## Source correspondence

* `hasDerivAt_relativePos`: `bot6.tex`, Section 1, Eqs. (1)–(2).
* `tan_arctan2`, `cos_arctan2`, `sin_arctan2`, `fisherMatrix`, `fisherMatrix_posSemidef`,
  `det_fisherMatrix_pos`, `fisherMatrix_posDef`: `bot6.tex`,
  Section 1, Eqs. (3)–(4).
* `W12Interval`, `L2Interval`, `LinfInterval`, `w12VecRep`,
  `exists_w12Vec_of_eq_add_intervalIntegral`: `bot6.tex`,
  Section 2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2103_02059

/-! ### Section 1: Kinematics, bearing measurements, and Fisher information matrix -/

section KinematicsAndFIM

/-- Relative observer position `(xs t - xT, ys t - yT)` with respect to a stationary target
`(xT, yT)`. -/
def relativePos (xT yT : ℝ) (xs ys : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (xs t - xT, ys t - yT)

/-- Definitional unfolding of `relativePos`. -/
theorem relativePos_def (xT yT : ℝ) (xs ys : ℝ → ℝ) (t : ℝ) :
    relativePos xT yT xs ys t = (xs t - xT, ys t - yT) := rfl

@[simp]
theorem relativePos_fst (xT yT : ℝ) (xs ys : ℝ → ℝ) (t : ℝ) :
    (relativePos xT yT xs ys t).1 = xs t - xT := rfl

@[simp]
theorem relativePos_snd (xT yT : ℝ) (xs ys : ℝ → ℝ) (t : ℝ) :
    (relativePos xT yT xs ys t).2 = ys t - yT := rfl

/-- Relative observer kinematics: if the observer position `(xs, ys)` satisfies
`ẋ_s(t) = v cos θ(t)`, `ẏ_s(t) = v sin θ(t)` with initial position `(xs0, ys0)` and stationary
target `(xT, yT)`, then the relative coordinates `(x, y) = (xs - xT, ys - yT)` satisfy
`ẋ(t) = v cos θ(t)`, `ẏ(t) = v sin θ(t)` with `(x 0, y 0) = (xs0 - xT, ys0 - yT)`. -/
theorem hasDerivAt_relativePos {xT yT xs0 ys0 v : ℝ} {xs ys θ : ℝ → ℝ}
    (hxs0 : xs 0 = xs0) (hys0 : ys 0 = ys0) {t : ℝ}
    (hxs : HasDerivAt xs (v * Real.cos (θ t)) t)
    (hys : HasDerivAt ys (v * Real.sin (θ t)) t) :
    (relativePos xT yT xs ys 0 = (xs0 - xT, ys0 - yT)) ∧
      HasDerivAt (fun τ ↦ (relativePos xT yT xs ys τ).1) (v * Real.cos (θ t)) t ∧
      HasDerivAt (fun τ ↦ (relativePos xT yT xs ys τ).2) (v * Real.sin (θ t)) t := by
  refine ⟨by simp [relativePos_def, hxs0, hys0], ?_, ?_⟩
  · simpa [relativePos_fst] using hxs.sub_const xT
  · simpa [relativePos_snd] using hys.sub_const yT

/-- Tangent of the two-argument bearing angle `Real.arctan2 y x` equals `y / x` for `x ≠ 0`. -/
theorem tan_arctan2 {x y : ℝ} (hx : x ≠ 0) : Real.tan (Real.arctan2 y x) = y / x := by
  have hr : √(x ^ 2 + y ^ 2) ≠ 0 :=
    left_ne_zero_of_mul ((Real.norm_mul_cos_arctan2 y x).trans_ne hx)
  rw [Real.tan_eq_sin_div_cos, ← mul_div_mul_left _ _ hr, Real.norm_mul_sin_arctan2,
    Real.norm_mul_cos_arctan2]

/-- Cosine of the two-argument bearing angle `Real.arctan2 y x` for `(x, y) ≠ (0, 0)`. -/
theorem cos_arctan2 {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    Real.cos (Real.arctan2 y x) = x / √(x ^ 2 + y ^ 2) := by
  have hpos : 0 < √(x ^ 2 + y ^ 2) := by
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) ?_)
    intro h
    apply hxy
    ext <;> nlinarith [sq_nonneg x, sq_nonneg y]
  exact (eq_div_iff hpos.ne').mpr (by rw [mul_comm]; exact Real.norm_mul_cos_arctan2 y x)

/-- Sine of the two-argument bearing angle `Real.arctan2 y x` for `(x, y) ≠ (0, 0)`. -/
theorem sin_arctan2 {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    Real.sin (Real.arctan2 y x) = y / √(x ^ 2 + y ^ 2) := by
  have hpos : 0 < √(x ^ 2 + y ^ 2) := by
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) ?_)
    intro h
    apply hxy
    ext <;> nlinarith [sq_nonneg x, sq_nonneg y]
  exact (eq_div_iff hpos.ne').mpr (by rw [mul_comm]; exact Real.norm_mul_sin_arctan2 y x)

/-- `(1, 1)` integrand `y² / (x² + y²)²` of the normalized Fisher information matrix. -/
def fisherIntegrand11 (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2

/-- `(1, 2)` integrand `-x y / (x² + y²)²` of the normalized Fisher information matrix. -/
def fisherIntegrand12 (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(x t * y t) / (x t ^ 2 + y t ^ 2) ^ 2

/-- `(2, 2)` integrand `x² / (x² + y²)²` of the normalized Fisher information matrix. -/
def fisherIntegrand22 (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2

/-- Definitional unfolding of `fisherIntegrand11`. -/
theorem fisherIntegrand11_def (x y : ℝ → ℝ) (t : ℝ) :
    fisherIntegrand11 x y t = y t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2 := rfl

/-- Definitional unfolding of `fisherIntegrand12`. -/
theorem fisherIntegrand12_def (x y : ℝ → ℝ) (t : ℝ) :
    fisherIntegrand12 x y t = -(x t * y t) / (x t ^ 2 + y t ^ 2) ^ 2 := rfl

/-- Definitional unfolding of `fisherIntegrand22`. -/
theorem fisherIntegrand22_def (x y : ℝ → ℝ) (t : ℝ) :
    fisherIntegrand22 x y t = x t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2 := rfl

/-- The `2 × 2` Fisher information matrix over `[0, tf]` for bearing measurement variance `σ²`. -/
def fisherMatrix (tf σ : ℝ) (x y : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t
    | 0, 1 => (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t
    | 1, 0 => (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t
    | 1, 1 => (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t

/-- Definitional unfolding of `fisherMatrix`. -/
theorem fisherMatrix_def (tf σ : ℝ) (x y : ℝ → ℝ) :
    fisherMatrix tf σ x y =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t
        | 0, 1 => (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t
        | 1, 0 => (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t
        | 1, 1 => (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t := rfl

@[simp]
theorem fisherMatrix_00 (tf σ : ℝ) (x y : ℝ → ℝ) :
    fisherMatrix tf σ x y 0 0 =
      (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t := rfl

@[simp]
theorem fisherMatrix_01 (tf σ : ℝ) (x y : ℝ → ℝ) :
    fisherMatrix tf σ x y 0 1 =
      (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t := rfl

@[simp]
theorem fisherMatrix_10 (tf σ : ℝ) (x y : ℝ → ℝ) :
    fisherMatrix tf σ x y 1 0 =
      (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t := rfl

@[simp]
theorem fisherMatrix_11 (tf σ : ℝ) (x y : ℝ → ℝ) :
    fisherMatrix tf σ x y 1 1 =
      (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t := rfl

/-- Off-diagonal entry `(0, 1)` of `fisherMatrix` with the minus sign pulled out of the
integral. -/
theorem fisherMatrix_01' (tf σ : ℝ) (x y : ℝ → ℝ) :
    fisherMatrix tf σ x y 0 1 =
      -((σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..tf, x t * y t / (x t ^ 2 + y t ^ 2) ^ 2) := by
  rw [fisherMatrix_01]
  have h : (fun t ↦ fisherIntegrand12 x y t) =
      fun t ↦ -(x t * y t / (x t ^ 2 + y t ^ 2) ^ 2) := by
    ext t; simp only [fisherIntegrand12, neg_div]
  rw [h, intervalIntegral.integral_neg, mul_neg]

/-- The Fisher information matrix is symmetric. -/
theorem fisherMatrix_symm (tf σ : ℝ) (x y : ℝ → ℝ) :
    (fisherMatrix tf σ x y).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma fisher_quadForm_eq_integral {tf σ : ℝ} {x y : ℝ → ℝ}
    (h11 : IntervalIntegrable (fisherIntegrand11 x y) volume 0 tf)
    (h12 : IntervalIntegrable (fisherIntegrand12 x y) volume 0 tf)
    (h22 : IntervalIntegrable (fisherIntegrand22 x y) volume 0 tf) (a b : ℝ) :
    a ^ 2 * fisherMatrix tf σ x y 0 0 + 2 * a * b * fisherMatrix tf σ x y 0 1 +
        b ^ 2 * fisherMatrix tf σ x y 1 1 =
      (σ ^ 2)⁻¹ *
        ∫ t in (0 : ℝ)..tf, (a * y t - b * x t) ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2 := by
  have heq :
      (fun t ↦ a ^ 2 * fisherIntegrand11 x y t + (2 * a * b) * fisherIntegrand12 x y t +
          b ^ 2 * fisherIntegrand22 x y t) =
        fun t ↦ (a * y t - b * x t) ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2 := by
    ext t
    simp only [fisherIntegrand11, fisherIntegrand12, fisherIntegrand22]
    ring
  rw [← heq, intervalIntegral.integral_add ((h11.const_mul _).add (h12.const_mul _))
    (h22.const_mul _), intervalIntegral.integral_add (h11.const_mul _) (h12.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [fisherMatrix_00, fisherMatrix_01, fisherMatrix_11]
  ring

/-- The Fisher information matrix is positive semidefinite whenever `0 ≤ tf` and its three
integrands are interval-integrable on `[0, tf]`. -/
theorem fisherMatrix_posSemidef {tf σ : ℝ} {x y : ℝ → ℝ} (htf : 0 ≤ tf)
    (h11 : IntervalIntegrable (fisherIntegrand11 x y) volume 0 tf)
    (h12 : IntervalIntegrable (fisherIntegrand12 x y) volume 0 tf)
    (h22 : IntervalIntegrable (fisherIntegrand22 x y) volume 0 tf) :
    (fisherMatrix tf σ x y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian] using (fisherMatrix_symm tf σ x y).eq, fun v ↦ ?_⟩
  have hdot : star v ⬝ᵥ (fisherMatrix tf σ x y).mulVec v =
      v 0 ^ 2 * fisherMatrix tf σ x y 0 0 + 2 * v 0 * v 1 * fisherMatrix tf σ x y 0 1 +
        v 1 ^ 2 * fisherMatrix tf σ x y 1 1 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, fisherMatrix_10, fisherMatrix_01]
    ring
  rw [hdot, fisher_quadForm_eq_integral h11 h12 h22 (v 0) (v 1)]
  refine mul_nonneg (inv_nonneg.mpr (sq_nonneg σ)) ?_
  exact intervalIntegral.integral_nonneg htf fun t _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma intervalIntegrable_fisherIntegrands_of_continuousOn {tf : ℝ} {x y : ℝ → ℝ}
    (htf : 0 ≤ tf) (hx : ContinuousOn x (Icc 0 tf)) (hy : ContinuousOn y (Icc 0 tf))
    (hne : ∀ t ∈ Icc 0 tf, x t ^ 2 + y t ^ 2 ≠ 0) :
    IntervalIntegrable (fisherIntegrand11 x y) volume 0 tf ∧
      IntervalIntegrable (fisherIntegrand12 x y) volume 0 tf ∧
      IntervalIntegrable (fisherIntegrand22 x y) volume 0 tf := by
  have hc11 : ContinuousOn (fisherIntegrand11 x y) (Icc 0 tf) :=
    (hy.pow 2).div (((hx.pow 2).add (hy.pow 2)).pow 2) fun t ht ↦ pow_ne_zero 2 (hne t ht)
  have hc12 : ContinuousOn (fisherIntegrand12 x y) (Icc 0 tf) :=
    ((hx.mul hy).neg).div (((hx.pow 2).add (hy.pow 2)).pow 2) fun t ht ↦ pow_ne_zero 2 (hne t ht)
  have hc22 : ContinuousOn (fisherIntegrand22 x y) (Icc 0 tf) :=
    (hx.pow 2).div (((hx.pow 2).add (hy.pow 2)).pow 2) fun t ht ↦ pow_ne_zero 2 (hne t ht)
  rw [← uIcc_of_le htf] at hc11 hc12 hc22
  exact ⟨hc11.intervalIntegrable, hc12.intervalIntegrable, hc22.intervalIntegrable⟩

/-- Continuity and non-collision on `[0, tf]` ensure that the Fisher information matrix is
positive semidefinite. -/
theorem fisherMatrix_posSemidef_of_continuousOn {tf σ : ℝ} {x y : ℝ → ℝ} (htf : 0 ≤ tf)
    (hx : ContinuousOn x (Icc 0 tf)) (hy : ContinuousOn y (Icc 0 tf))
    (hne : ∀ t ∈ Icc 0 tf, x t ^ 2 + y t ^ 2 ≠ 0) :
    (fisherMatrix tf σ x y).PosSemidef := by
  obtain ⟨h11, h12, h22⟩ := intervalIntegrable_fisherIntegrands_of_continuousOn htf hx hy hne
  exact fisherMatrix_posSemidef htf h11 h12 h22

/-- Determinant formula for the `2 × 2` Fisher information matrix. -/
theorem det_fisherMatrix_eq (tf σ : ℝ) (x y : ℝ → ℝ) :
    (fisherMatrix tf σ x y).det =
      (σ ^ 4)⁻¹ *
        ((∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t) *
            (∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t) -
          (∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t) ^ 2) := by
  rw [fisherMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  have hinv : (σ ^ 2)⁻¹ * (σ ^ 2)⁻¹ = (σ ^ 4)⁻¹ := by
    rw [← mul_inv]; congr 1; ring
  calc (σ ^ 2)⁻¹ * (∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t) *
        ((σ ^ 2)⁻¹ * (∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t)) -
      (σ ^ 2)⁻¹ * (∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t) *
        ((σ ^ 2)⁻¹ * (∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t))
    _ = ((σ ^ 2)⁻¹ * (σ ^ 2)⁻¹) *
        ((∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t) *
            (∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t) -
          (∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t) ^ 2) := by ring
    _ = _ := by rw [hinv]

/-- Nonnegativity of the determinant of the Fisher information matrix. -/
theorem det_fisherMatrix_nonneg {tf σ : ℝ} {x y : ℝ → ℝ} (htf : 0 ≤ tf)
    (h11 : IntervalIntegrable (fisherIntegrand11 x y) volume 0 tf)
    (h12 : IntervalIntegrable (fisherIntegrand12 x y) volume 0 tf)
    (h22 : IntervalIntegrable (fisherIntegrand22 x y) volume 0 tf) :
    0 ≤ (fisherMatrix tf σ x y).det := by
  rw [det_fisherMatrix_eq]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  set I11 := ∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t
  set I12 := ∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t
  set I22 := ∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t
  have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * I11 + 2 * a * b * I12 + b ^ 2 * I22 := by
    intro a b
    have hq := fisher_quadForm_eq_integral (σ := 1) h11 h12 h22 a b
    simp only [one_pow, inv_one, one_mul, fisherMatrix_00, fisherMatrix_01,
      fisherMatrix_11] at hq
    change a ^ 2 * I11 + 2 * a * b * I12 + b ^ 2 * I22 =
      ∫ t in (0 : ℝ)..tf, (a * y t - b * x t) ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2 at hq
    rw [hq]
    exact intervalIntegral.integral_nonneg htf fun t _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hI22 : 0 ≤ I22 := by simpa using hquad 0 1
  rcases hI22.eq_or_lt with h0 | hpos
  · have hlin : ∀ b : ℝ, 0 ≤ I11 + 2 * b * I12 := fun b ↦ by
      simpa [← h0] using hquad 1 b
    have hI12 : I12 = 0 := by
      by_contra hne
      have := hlin (-(I11 + 1) / (2 * I12))
      have h2 : 2 * I12 ≠ 0 := mul_ne_zero two_ne_zero hne
      field_simp [h2] at this
      linarith
    have hI11 : 0 ≤ I11 := by simpa using hquad 1 0
    rw [← h0, hI12]; simp
  · have hq := hquad I22 (-I12)
    have hfact : I22 ^ 2 * I11 + 2 * I22 * (-I12) * I12 + (-I12) ^ 2 * I22 =
        I22 * (I11 * I22 - I12 ^ 2) := by ring
    rw [hfact] at hq
    exact nonneg_of_mul_nonneg_right hq hpos

/-- Strict positivity of `det F` when `0 < tf`, `σ ≠ 0`, `(x, y)` is continuous and non-colliding
on `[0, tf]`, and `(x, y)` does not lie in a fixed line through the origin on `[0, tf]`. -/
theorem det_fisherMatrix_pos {tf σ : ℝ} {x y : ℝ → ℝ} (htf : 0 < tf) (hσ : σ ≠ 0)
    (hx : ContinuousOn x (Icc 0 tf)) (hy : ContinuousOn y (Icc 0 tf))
    (hne : ∀ t ∈ Icc 0 tf, x t ^ 2 + y t ^ 2 ≠ 0)
    (hlin : ¬ ∃ a b : ℝ, (a, b) ≠ (0, 0) ∧ ∀ t ∈ Icc 0 tf, a * x t + b * y t = 0) :
    0 < (fisherMatrix tf σ x y).det := by
  obtain ⟨h11, h12, h22⟩ := intervalIntegrable_fisherIntegrands_of_continuousOn htf.le hx hy hne
  refine lt_of_le_of_ne (det_fisherMatrix_nonneg htf.le h11 h12 h22) (Ne.symm ?_)
  intro hdet0
  rw [det_fisherMatrix_eq] at hdet0
  have hσ4 : (σ ^ 4)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 4 hσ)
  have hD0 : (∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t) *
        (∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t) -
      (∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t) ^ 2 = 0 :=
    (mul_eq_zero.mp hdet0).resolve_left hσ4
  set I11 := ∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t
  set I12 := ∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t
  set I22 := ∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t
  have hq : ∀ c d : ℝ,
      c ^ 2 * I11 + 2 * c * d * I12 + d ^ 2 * I22 =
        ∫ t in (0 : ℝ)..tf, (c * y t - d * x t) ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2 := by
    intro c d
    have hq' := fisher_quadForm_eq_integral (σ := 1) h11 h12 h22 c d
    simpa only [one_pow, inv_one, one_mul, fisherMatrix_00, fisherMatrix_01, fisherMatrix_11]
      using hq'
  have hcd : ∃ c d : ℝ, (c, d) ≠ (0, 0) ∧
      c ^ 2 * I11 + 2 * c * d * I12 + d ^ 2 * I22 = 0 := by
    by_cases hI22 : I22 = 0
    · have hI12 : I12 = 0 := by
        rw [hI22, mul_zero, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hD0
        exact hD0
      by_cases hI11 : I11 = 0
      · exact ⟨1, 0, by simp, by simp [hI11, hI12, hI22]⟩
      · exact ⟨0, 1, by simp, by simp [hI22]⟩
    · refine ⟨I22, -I12, fun h ↦ hI22 (congrArg Prod.fst h), ?_⟩
      calc I22 ^ 2 * I11 + 2 * I22 * (-I12) * I12 + (-I12) ^ 2 * I22
        _ = I22 * (I11 * I22 - I12 ^ 2) := by ring
        _ = 0 := by rw [hD0, mul_zero]
  obtain ⟨c, d, hne_cd, hzero⟩ := hcd
  rw [hq c d] at hzero
  let g : ℝ → ℝ := fun t ↦ (c * y t - d * x t) ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2
  have hg_cont : ContinuousOn g (Icc 0 tf) :=
    (((hy.const_smul c).sub (hx.const_smul d)).pow 2).div
      (((hx.pow 2).add (hy.pow 2)).pow 2) fun t ht ↦ pow_ne_zero 2 (hne t ht)
  have hg_nn : ∀ t ∈ Icc 0 tf, 0 ≤ g t := fun t _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg_zero : ∀ t ∈ Icc 0 tf, g t = 0 := by
    intro t ht
    by_contra hne_g
    have hpos_g : 0 < g t := lt_of_le_of_ne (hg_nn t ht) (Ne.symm hne_g)
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt htf
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 tf)) hg_cont
      (fun s hs ↦ hg_nn s (Ioc_subset_Icc_self hs)) ⟨t, ht, hpos_g⟩
    rw [intervalIntegral.integral_zero] at hlt
    exact hlt.ne hzero.symm
  apply hlin
  refine ⟨-d, c, fun h ↦ hne_cd (Prod.ext (congrArg Prod.snd h) (by
      have := congrArg Prod.fst h; linarith)), fun t ht ↦ ?_⟩
  have hgt := hg_zero t ht
  simp only [g, div_eq_zero_iff, pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)] at hgt
  rcases hgt with hnum | hden
  · linarith
  · exact absurd hden (hne t ht)

/-- Strict positive definiteness of the Fisher information matrix when `0 < tf`, `σ ≠ 0`,
`(x, y)` is continuous and non-colliding on `[0, tf]`, and `(x, y)` does not lie in a fixed line
through the origin on `[0, tf]`. -/
theorem fisherMatrix_posDef {tf σ : ℝ} {x y : ℝ → ℝ} (htf : 0 < tf) (hσ : σ ≠ 0)
    (hx : ContinuousOn x (Icc 0 tf)) (hy : ContinuousOn y (Icc 0 tf))
    (hne : ∀ t ∈ Icc 0 tf, x t ^ 2 + y t ^ 2 ≠ 0)
    (hlin : ¬ ∃ a b : ℝ, (a, b) ≠ (0, 0) ∧ ∀ t ∈ Icc 0 tf, a * x t + b * y t = 0) :
    (fisherMatrix tf σ x y).PosDef := by
  obtain ⟨h11, h12, h22⟩ := intervalIntegrable_fisherIntegrands_of_continuousOn htf.le hx hy hne
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian] using (fisherMatrix_symm tf σ x y).eq, fun v hv ↦ ?_⟩
  have hdot : star v ⬝ᵥ (fisherMatrix tf σ x y).mulVec v =
      v 0 ^ 2 * fisherMatrix tf σ x y 0 0 + 2 * v 0 * v 1 * fisherMatrix tf σ x y 0 1 +
        v 1 ^ 2 * fisherMatrix tf σ x y 1 1 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, fisherMatrix_10, fisherMatrix_01]
    ring
  rw [hdot, fisher_quadForm_eq_integral h11 h12 h22 (v 0) (v 1)]
  refine mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hσ)) ?_
  let g : ℝ → ℝ := fun t ↦ (v 0 * y t - v 1 * x t) ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2
  have hg_cont : ContinuousOn g (Icc 0 tf) :=
    (((hy.const_smul (v 0)).sub (hx.const_smul (v 1))).pow 2).div
      (((hx.pow 2).add (hy.pow 2)).pow 2) fun t ht ↦ pow_ne_zero 2 (hne t ht)
  have hg_nn : ∀ t ∈ Icc 0 tf, 0 ≤ g t := fun t _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hex : ∃ t ∈ Icc 0 tf, 0 < g t := by
    by_contra! hall
    apply hlin
    refine ⟨-v 1, v 0, fun h ↦ hv ?_, fun t ht ↦ ?_⟩
    · ext i
      fin_cases i
      · exact congrArg Prod.snd h
      · simpa using congrArg Prod.fst h
    · have hgt : g t = 0 := le_antisymm (hall t ht) (hg_nn t ht)
      simp only [g, div_eq_zero_iff, pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)] at hgt
      rcases hgt with hnum | hden
      · linarith
      · exact absurd hden (hne t ht)
  obtain ⟨t₀, ht₀, hpos_g⟩ := hex
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt htf
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 tf)) hg_cont
    (fun s hs ↦ hg_nn s (Ioc_subset_Icc_self hs)) ⟨t₀, ht₀, hpos_g⟩
  rwa [intervalIntegral.integral_zero] at hlt

end KinematicsAndFIM

/-! ### Section 2: Sobolev and Lebesgue carriers -/

section Carriers

/-- First-order Hilbert Sobolev space `W^{1,2}(0, tf)`. -/
abbrev W12Interval (tf : ℝ) :=
  TauCeti.W1p MeasureTheory.volume ⟨Ioo 0 tf, isOpen_Ioo⟩ 2

/-- Hilbert space `L²([0, tf])`. -/
abbrev L2Interval (tf : ℝ) :=
  Lp ℝ 2 (volume.restrict (Icc 0 tf))

/-- Essentially bounded measurable functions `L^∞([0, tf])`. -/
abbrev LinfInterval (tf : ℝ) :=
  Lp ℝ ⊤ (volume.restrict (Icc 0 tf))

/-- Coordinatewise characterization of `HasDerivAt` for curves in `EuclideanSpace ℝ (Fin n)`. -/
lemma hasDerivAt_euclideanSpace_iff {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin n, HasDerivAt (fun r ↦ f r i) (f' i) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  refine ⟨fun h i ↦ (hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h)) i,
    fun h ↦ ?_⟩
  have h1 : HasDerivAt (fun r ↦ e.symm (fun i ↦ f r i)) (e.symm (fun i ↦ f' i)) t :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h)
  have hf_eq : (fun r ↦ e.symm (fun i ↦ f r i)) = f := by
    ext r i; rfl
  have hf'_eq : e.symm (fun i ↦ f' i) = f' := by
    ext i; rfl
  rwa [hf_eq, hf'_eq] at h1

/-- Continuous representative curve on `[0, tf]` (extended constantly outside `[0, tf]`) of an
`n`-tuple of `W^{1,2}(0, tf)` functions. -/
def w12VecRep {n : ℕ} {tf : ℝ} (htf : 0 < tf) (s : Fin n → W12Interval tf) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    TauCeti.W1p.intervalRepresentativeL htf (s i) (projIcc 0 tf htf.le t)

@[simp]
theorem w12VecRep_apply {n : ℕ} {tf : ℝ} (htf : 0 < tf) (s : Fin n → W12Interval tf)
    (t : ℝ) (i : Fin n) :
    w12VecRep htf s t i =
      TauCeti.W1p.intervalRepresentativeL htf (s i) (projIcc 0 tf htf.le t) := rfl

/-- The continuous representative curve `w12VecRep` is continuous on `ℝ`. -/
theorem w12VecRep_continuous {n : ℕ} {tf : ℝ} (htf : 0 < tf) (s : Fin n → W12Interval tf) :
    Continuous (w12VecRep htf s) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  refine e.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact (TauCeti.W1p.intervalRepresentativeL htf (s i)).continuous.comp continuous_projIcc

/-- The continuous representative curve `w12VecRep` is continuous on `[0, tf]`. -/
theorem w12VecRep_continuousOn {n : ℕ} {tf : ℝ} (htf : 0 < tf) (s : Fin n → W12Interval tf) :
    ContinuousOn (w12VecRep htf s) (Icc 0 tf) :=
  (w12VecRep_continuous htf s).continuousOn

/-- Componentwise absolute continuity of `w12VecRep` on `[0, tf]`. -/
theorem w12VecRep_absolutelyContinuousOnInterval {n : ℕ} {tf : ℝ} (htf : 0 < tf)
    (s : Fin n → W12Interval tf) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun t ↦ w12VecRep htf s t i) 0 tf :=
  TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL htf (s i)

/-- Almost-everywhere differentiability of `w12VecRep` on `[0, tf]` with derivative equal to
the weak gradient vector. -/
theorem w12VecRep_ae_hasDerivAt {n : ℕ} {tf : ℝ} (htf : 0 < tf) (s : Fin n → W12Interval tf) :
    ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt (w12VecRep htf s) (WithLp.toLp 2 fun i ↦ TauCeti.W1p.gradient (s i) t) t := by
  have hall : ∀ i : Fin n, ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt (fun r ↦ w12VecRep htf s r i) (TauCeti.W1p.gradient (s i) t) t := by
    intro i
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL htf (s i), hne0]
      with t ht htz hmem
    refine ht ?_
    rw [uIoc_of_le htf.le]
    exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm htz), hmem.2⟩
  filter_upwards [ae_all_iff.mpr hall] with t ht
  exact hasDerivAt_euclideanSpace_iff.mpr fun i ↦ ht i

/-- Forward integral representation of `w12VecRep` on `[0, tf]`. -/
theorem w12VecRep_eq_add_intervalIntegral {n : ℕ} {tf : ℝ} (htf : 0 < tf)
    (s : Fin n → W12Interval tf) (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    w12VecRep htf s t i =
      w12VecRep htf s 0 i + ∫ τ in (0 : ℝ)..t, TauCeti.W1p.gradient (s i) τ := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub htf (s i)
    ⟨0, left_mem_Icc.mpr htf.le⟩ ⟨t, ht⟩
  simp only [w12VecRep_apply, projIcc_of_mem htf.le (left_mem_Icc.mpr htf.le),
    projIcc_of_mem htf.le ht] at hftc ⊢
  linarith

/-- Backward integral representation of `w12VecRep` on `[0, tf]`. -/
theorem w12VecRep_eq_sub_intervalIntegral {n : ℕ} {tf : ℝ} (htf : 0 < tf)
    (s : Fin n → W12Interval tf) (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    w12VecRep htf s t i =
      w12VecRep htf s tf i - ∫ τ in t..tf, TauCeti.W1p.gradient (s i) τ := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub htf (s i)
    ⟨t, ht⟩ ⟨tf, right_mem_Icc.mpr htf.le⟩
  simp only [w12VecRep_apply, projIcc_of_mem htf.le (right_mem_Icc.mpr htf.le),
    projIcc_of_mem htf.le ht] at hftc ⊢
  linarith

/-- Joint vector-valued absolute continuity of `w12VecRep` on `[0, tf]`. -/
lemma w12VecRep_absolutelyContinuousOnInterval_vec {n : ℕ} {tf : ℝ} (htf : 0 < tf)
    (s : Fin n → W12Interval tf) :
    AbsolutelyContinuousOnInterval (w12VecRep htf s) 0 tf := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 tf)) := ⟨by simp⟩
  have hgrad_int : IntegrableOn
      (fun t ↦ (WithLp.toLp 2 fun i ↦ TauCeti.W1p.gradient (s i) t : EuclideanSpace ℝ (Fin n)))
      (Icc 0 tf) := by
    rw [IntegrableOn, integrable_piLp_iff]
    intro i
    have hi : IntegrableOn (fun t ↦ (TauCeti.W1p.gradient (s i) t : ℝ)) (Ioo 0 tf) :=
      (Lp.memLp (TauCeti.W1p.gradient (s i))).integrable one_le_two
    simpa [IntegrableOn, restrict_Ioo_eq_restrict_Icc] using hi
  refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htf.le hgrad_int).mpr ?_).1
  intro t ht
  have heq : ∀ i : Fin n, w12VecRep htf s t i =
      (w12VecRep htf s 0 +
        ∫ τ in (0 : ℝ)..t,
          (WithLp.toLp 2 fun j ↦ TauCeti.W1p.gradient (s j) τ : EuclideanSpace ℝ (Fin n))) i := by
    intro i
    have hint_t : IntervalIntegrable
        (fun τ ↦ (WithLp.toLp 2 fun j ↦ TauCeti.W1p.gradient (s j) τ : EuclideanSpace ℝ (Fin n)))
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hgrad_int.mono_set (Icc_subset_Icc_right ht.2))
    have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) i) hint_t
    simp only [PiLp.add_apply, EuclideanSpace.proj, PiLp.proj_apply] at hproj ⊢
    rw [← hproj]
    exact w12VecRep_eq_add_intervalIntegral htf s i ht
  ext i
  exact heq i

/-- Construct a `Fin n → W12Interval tf` tuple representing an integral curve `x t = x 0 + ∫_0^t g`
whenever `g ∈ L²([0, tf])`. -/
theorem exists_w12Vec_of_eq_add_intervalIntegral {n : ℕ} {tf : ℝ} (htf : 0 < tf)
    {x g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg : MemLp g 2 (volume.restrict (Icc 0 tf)))
    (hsol : ∀ t ∈ Icc 0 tf, x t = x 0 + ∫ τ in (0 : ℝ)..t, g τ) :
    ∃ s : Fin n → W12Interval tf,
      (∀ t ∈ Icc 0 tf, w12VecRep htf s t = x t) ∧
      (∀ i : Fin n,
        (TauCeti.W1p.gradient (s i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 tf)]
          fun t ↦ g t i) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
  have hg_int : IntegrableOn g (Icc 0 tf) := hg.integrable one_le_two
  obtain ⟨hx_ac, hx_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      htf.le hg_int).mpr hsol
  have hcomp : ∀ i : Fin n, ∃ ui : W12Interval tf,
      (∀ t : Icc 0 tf, TauCeti.W1p.intervalRepresentativeL htf ui t = x t.1 i) ∧
      (TauCeti.W1p.gradient ui : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 tf)] fun t ↦ g t i := by
    intro i
    have hxi_ac : AbsolutelyContinuousOnInterval (fun t ↦ x t i) 0 tf :=
      ((EuclideanSpace.proj (𝕜 := ℝ)
        i).lipschitzWith.lipschitzOnWith).comp_absolutelyContinuousOnInterval
        (mapsTo_univ _ _) hx_ac
    have hxi_deriv : ∀ᵐ t ∂volume.restrict (Ioo 0 tf),
        HasDerivAt (fun r ↦ x r i) (g t i) t := by
      have hsub := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hx_deriv
      filter_upwards [hsub] with t ht
      exact (hasDerivAt_euclideanSpace_iff.mp ht) i
    have hxi_memLp : MemLp (deriv fun t ↦ x t i) 2 (volume.restrict (Ioo 0 tf)) := by
      have hgi : MemLp (fun t ↦ g t i) 2 (volume.restrict (Ioo 0 tf)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hg).mono_measure
          (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      refine hgi.ae_eq ?_
      filter_upwards [hxi_deriv] with t ht
      exact ht.deriv.symm
    obtain ⟨ui, hui, -⟩ :=
      TauCeti.W1p.existsUnique_intervalRepresentativeL_eq htf hxi_ac hxi_memLp
    refine ⟨ui, hui, ?_⟩
    have hae_rep : ∀ᵐ t ∂volume.restrict (Ioo 0 tf),
        HasDerivAt (fun r ↦ TauCeti.W1p.intervalRepresentativeL htf ui
          (projIcc 0 tf htf.le r)) (TauCeti.W1p.gradient ui t) t := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL htf ui] with t ht hmem
      exact ht (uIoc_of_le htf.le ▸ Ioo_subset_Ioc_self hmem)
    filter_upwards [hae_rep, hxi_deriv, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 hmem
    have hev : (fun r ↦ x r i) =ᶠ[𝓝 t]
        fun r ↦ TauCeti.W1p.intervalRepresentativeL htf ui (projIcc 0 tf htf.le r) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with r hr
      have hrIcc := Ioo_subset_Icc_self hr
      rw [projIcc_of_mem htf.le hrIcc]
      exact (hui ⟨r, hrIcc⟩).symm
    exact ht1.unique (ht2.congr_of_eventuallyEq hev.symm)
  choose s hs_rep hs_grad using hcomp
  refine ⟨s, fun t ht ↦ ?_, hs_grad⟩
  ext i
  rw [w12VecRep_apply, projIcc_of_mem htf.le ht]
  exact hs_rep i ⟨t, ht⟩

end Carriers

end Papers.arxiv_2103_02059
