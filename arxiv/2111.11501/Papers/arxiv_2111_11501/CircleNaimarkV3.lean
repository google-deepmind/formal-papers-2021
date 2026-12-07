module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.Multiplier
public import PaperLib.Analysis.OperatorDilation.NaimarkDilation
public import Papers.arxiv_2111_11501.ToeplitzNaimark

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Space `V₃` Naimark Realization, Complex `PosOpValMeasure` Dilation, and Witness

This module formalizes the single-space `V₃` Toeplitz–Naimark realization (`Eq. MfV5`), the
PaperLib `OperatorDilation.PosOpValMeasure` Naimark dilation of `circleQuantPOVM`, and the
non-vacuity witness for Section 3.2 of Beneduci, Frion, and Gazeau, *Quantum Description of Angles
in the Plane* (`arXiv:2111.11501v2`), under standard Lean axioms.

## Main declarations

- `naimarkSingleV3Iso`, `naimarkSingleV3Iso_mulOp_eq_circleQuant`: single-`L²(S¹, dφ/π)`
  isometric embedding using harmonics `1` and `5` satisfying `V* M_f V = circleQuant r φ₀ f`
  for all `f ∈ V₃` and `0 ≤ r ≤ 1` (`Eq. MfV5`).
- `circleQuantPosOpValMeasure`, `circleQuantPosOpValMeasure_naimark_dilation`: complexification of
  `circleQuantPOVM` to `OperatorDilation.PosOpValMeasure` and its PaperLib Naimark dilation.
- `exists_integralQuant_witness`: joint non-vacuity witness for circle quantization, `V₃`
  non-commutativity, and mixed-state convex superposition.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 3.2:
Eq. `\eqref{MfV5}` (`naimarkSingleV3Iso_mulOp_eq_circleQuant`) and Naimark extension
(`circleQuantPosOpValMeasure_naimark_dilation`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_11501

section SingleV3AndComplexNaimark

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-- Single-space Naimark isometric embedding `V_{r, φ₀} : ℝ² →ₗᵢ[ℝ] L²(S¹, dφ/π)` for `0 ≤ r ≤ 1`
using harmonics `1` and `5`, realizing `A_f = V* M_f V` on `V₃` (Eq. `MfV5`). -/
noncomputable def naimarkSingleV3Iso (r φ₀ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Lp ℝ 2 circleMeasure where
  toFun x :=
    x 0 • (Real.sqrt r • circleL2 (g := fun φ ↦ Real.cos (φ + φ₀)) (by fun_prop) +
        Real.sqrt (1 - r) • circleL2 (g := fun φ ↦ Real.cos (5 * (φ + φ₀))) (by fun_prop)) +
      x 1 • (Real.sqrt r • circleL2 (g := fun φ ↦ Real.sin (φ + φ₀)) (by fun_prop) +
        Real.sqrt (1 - r) • circleL2 (g := fun φ ↦ Real.sin (5 * (φ + φ₀))) (by fun_prop))
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [smul_add, smul_smul, mul_assoc]
  norm_map' x := by
    change ‖x 0 • (Real.sqrt r • circleL2 (g := fun φ ↦ Real.cos (φ + φ₀)) (by fun_prop) +
          Real.sqrt (1 - r) • circleL2 (g := fun φ ↦ Real.cos (5 * (φ + φ₀))) (by fun_prop)) +
        x 1 • (Real.sqrt r • circleL2 (g := fun φ ↦ Real.sin (φ + φ₀)) (by fun_prop) +
          Real.sqrt (1 - r) • circleL2 (g := fun φ ↦ Real.sin (5 * (φ + φ₀))) (by fun_prop))‖ =
      ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x)).mp ?_
    let u₀ : Lp ℝ 2 circleMeasure :=
      Real.sqrt r • circleL2 (g := fun φ ↦ Real.cos (φ + φ₀)) (by fun_prop) +
        Real.sqrt (1 - r) • circleL2 (g := fun φ ↦ Real.cos (5 * (φ + φ₀))) (by fun_prop)
    let u₁ : Lp ℝ 2 circleMeasure :=
      Real.sqrt r • circleL2 (g := fun φ ↦ Real.sin (φ + φ₀)) (by fun_prop) +
        Real.sqrt (1 - r) • circleL2 (g := fun φ ↦ Real.sin (5 * (φ + φ₀))) (by fun_prop)
    have hnorm0 : ⟪u₀, u₀⟫_ℝ = 1 := by
      dsimp only [u₀]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_circleL2_eq]
      have h11 := integral_circleMeasure_cos_mul_cos (a := 1) (b := 1) (by decide) (by decide) φ₀ φ₀
      have h55 := integral_circleMeasure_cos_mul_cos (a := 5) (b := 5) (by decide) (by decide)
        (5 * φ₀) (5 * φ₀)
      have h15 := integral_circleMeasure_cos_mul_cos (a := 1) (b := 5) (by decide) (by decide)
        φ₀ (5 * φ₀)
      have h51 := integral_circleMeasure_cos_mul_cos (a := 5) (b := 1) (by decide) (by decide)
        (5 * φ₀) φ₀
      simp only [↓reduceIte, sub_self, Real.cos_zero] at h11 h55
      simp only [Nat.reduceEqDiff, ↓reduceIte] at h15 h51
      rw [show (fun φ ↦ Real.cos (φ + φ₀) * Real.cos (φ + φ₀)) =
          fun φ ↦ Real.cos ((1 : ℕ) * φ + φ₀) * Real.cos ((1 : ℕ) * φ + φ₀) by ext φ; simp,
        show (fun φ ↦ Real.cos (5 * (φ + φ₀)) * Real.cos (5 * (φ + φ₀))) =
          fun φ ↦ Real.cos ((5 : ℕ) * φ + 5 * φ₀) * Real.cos ((5 : ℕ) * φ + 5 * φ₀) by
          ext φ; ring_nf,
        show (fun φ ↦ Real.cos (φ + φ₀) * Real.cos (5 * (φ + φ₀))) =
          fun φ ↦ Real.cos ((1 : ℕ) * φ + φ₀) * Real.cos ((5 : ℕ) * φ + 5 * φ₀) by
          ext φ; ring_nf,
        show (fun φ ↦ Real.cos (5 * (φ + φ₀)) * Real.cos (φ + φ₀)) =
          fun φ ↦ Real.cos ((5 : ℕ) * φ + 5 * φ₀) * Real.cos ((1 : ℕ) * φ + φ₀) by
          ext φ; ring_nf]
      simp only [Nat.cast_one, Nat.cast_ofNat] at *
      rw [h11, h55, h15, h51]
      nlinarith [Real.mul_self_sqrt hr0, Real.mul_self_sqrt (sub_nonneg.mpr hr1)]
    have hnorm1 : ⟪u₁, u₁⟫_ℝ = 1 := by
      dsimp only [u₁]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_circleL2_eq]
      have h11 := integral_circleMeasure_sin_mul_sin (a := 1) (b := 1) (by decide) (by decide) φ₀ φ₀
      have h55 := integral_circleMeasure_sin_mul_sin (a := 5) (b := 5) (by decide) (by decide)
        (5 * φ₀) (5 * φ₀)
      have h15 := integral_circleMeasure_sin_mul_sin (a := 1) (b := 5) (by decide) (by decide)
        φ₀ (5 * φ₀)
      have h51 := integral_circleMeasure_sin_mul_sin (a := 5) (b := 1) (by decide) (by decide)
        (5 * φ₀) φ₀
      simp only [↓reduceIte, sub_self, Real.cos_zero] at h11 h55
      simp only [Nat.reduceEqDiff, ↓reduceIte] at h15 h51
      rw [show (fun φ ↦ Real.sin (φ + φ₀) * Real.sin (φ + φ₀)) =
          fun φ ↦ Real.sin ((1 : ℕ) * φ + φ₀) * Real.sin ((1 : ℕ) * φ + φ₀) by ext φ; simp,
        show (fun φ ↦ Real.sin (5 * (φ + φ₀)) * Real.sin (5 * (φ + φ₀))) =
          fun φ ↦ Real.sin ((5 : ℕ) * φ + 5 * φ₀) * Real.sin ((5 : ℕ) * φ + 5 * φ₀) by
          ext φ; ring_nf,
        show (fun φ ↦ Real.sin (φ + φ₀) * Real.sin (5 * (φ + φ₀))) =
          fun φ ↦ Real.sin ((1 : ℕ) * φ + φ₀) * Real.sin ((5 : ℕ) * φ + 5 * φ₀) by
          ext φ; ring_nf,
        show (fun φ ↦ Real.sin (5 * (φ + φ₀)) * Real.sin (φ + φ₀)) =
          fun φ ↦ Real.sin ((5 : ℕ) * φ + 5 * φ₀) * Real.sin ((1 : ℕ) * φ + φ₀) by
          ext φ; ring_nf]
      simp only [Nat.cast_one, Nat.cast_ofNat] at *
      rw [h11, h55, h15, h51]
      nlinarith [Real.mul_self_sqrt hr0, Real.mul_self_sqrt (sub_nonneg.mpr hr1)]
    have h01 : ⟪u₀, u₁⟫_ℝ = 0 := by
      dsimp only [u₀, u₁]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_circleL2_eq]
      have h11 := integral_circleMeasure_cos_mul_sin (a := 1) (b := 1) (by decide) (by decide) φ₀ φ₀
      have h55 := integral_circleMeasure_cos_mul_sin (a := 5) (b := 5) (by decide) (by decide)
        (5 * φ₀) (5 * φ₀)
      have h15 := integral_circleMeasure_cos_mul_sin (a := 1) (b := 5) (by decide) (by decide)
        φ₀ (5 * φ₀)
      have h51 := integral_circleMeasure_cos_mul_sin (a := 5) (b := 1) (by decide) (by decide)
        (5 * φ₀) φ₀
      simp only [↓reduceIte, sub_self, Real.sin_zero, neg_zero] at h11 h55
      simp only [Nat.reduceEqDiff, ↓reduceIte] at h15 h51
      rw [show (fun φ ↦ Real.cos (φ + φ₀) * Real.sin (φ + φ₀)) =
          fun φ ↦ Real.cos ((1 : ℕ) * φ + φ₀) * Real.sin ((1 : ℕ) * φ + φ₀) by ext φ; simp,
        show (fun φ ↦ Real.cos (5 * (φ + φ₀)) * Real.sin (5 * (φ + φ₀))) =
          fun φ ↦ Real.cos ((5 : ℕ) * φ + 5 * φ₀) * Real.sin ((5 : ℕ) * φ + 5 * φ₀) by
          ext φ; ring_nf,
        show (fun φ ↦ Real.cos (φ + φ₀) * Real.sin (5 * (φ + φ₀))) =
          fun φ ↦ Real.cos ((1 : ℕ) * φ + φ₀) * Real.sin ((5 : ℕ) * φ + 5 * φ₀) by
          ext φ; ring_nf,
        show (fun φ ↦ Real.cos (5 * (φ + φ₀)) * Real.sin (φ + φ₀)) =
          fun φ ↦ Real.cos ((5 : ℕ) * φ + 5 * φ₀) * Real.sin ((1 : ℕ) * φ + φ₀) by
          ext φ; ring_nf]
      simp only [Nat.cast_one, Nat.cast_ofNat] at *
      rw [h11, h55, h15, h51]
      ring
    have h10 : ⟪u₁, u₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
    change ‖x 0 • u₀ + x 1 • u₁‖ ^ 2 = ‖x‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hnorm0, hnorm1, h01, h10, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring

lemma naimarkSingleV3Iso_apply (r φ₀ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    naimarkSingleV3Iso r φ₀ hr0 hr1 x =
      x 0 • (Real.sqrt r • circleL2 (g := fun φ ↦ Real.cos (φ + φ₀)) (by fun_prop) +
          Real.sqrt (1 - r) • circleL2 (g := fun φ ↦ Real.cos (5 * (φ + φ₀))) (by fun_prop)) +
        x 1 • (Real.sqrt r • circleL2 (g := fun φ ↦ Real.sin (φ + φ₀)) (by fun_prop) +
          Real.sqrt (1 - r) • circleL2 (g := fun φ ↦ Real.sin (5 * (φ + φ₀))) (by fun_prop)) := by
  rfl

lemma continuous_v3_lincomb (c₀ c₁ c₂ : ℝ) :
    Continuous fun φ ↦ c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ :=
  ((continuous_const.mul continuous_circleE0).add
    (continuous_const.mul continuous_circleE1)).add
    (continuous_const.mul continuous_circleE2)

private lemma v3_integral_cos_eq_zero (c₀ c₁ c₂ : ℝ) {n : ℕ} (hn0 : n ≠ 0) (hn2 : n ≠ 2)
    (α : ℝ) :
    ∫ φ, (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
      Real.cos ((n : ℝ) * φ + α) ∂circleMeasure = 0 := by
  have heq :
      (fun φ ↦ (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
        Real.cos ((n : ℝ) * φ + α)) =
      fun φ ↦ (c₀ / Real.sqrt 2) * Real.cos ((n : ℝ) * φ + α) +
        (c₁ * (Real.cos (2 * φ) * Real.cos ((n : ℝ) * φ + α)) +
          c₂ * (Real.cos ((n : ℝ) * φ + α) * Real.sin (2 * φ))) := by
    ext φ; simp only [circleE0_apply, circleE1_apply, circleE2_apply]; ring
  rw [heq, integral_add (integrable_circleMeasure_of_continuous (by fun_prop))
      (integrable_circleMeasure_of_continuous (by fun_prop)),
    integral_add (integrable_circleMeasure_of_continuous (by fun_prop))
      (integrable_circleMeasure_of_continuous (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_circleMeasure_cos_nat_mul_add hn0 α]
  have h1 : (fun φ ↦ Real.cos (2 * φ) * Real.cos ((n : ℝ) * φ + α)) =
      fun φ ↦ Real.cos ((2 : ℕ) * φ + 0) * Real.cos ((n : ℝ) * φ + α) := by
    ext φ; simp
  have h2 : (fun φ ↦ Real.cos ((n : ℝ) * φ + α) * Real.sin (2 * φ)) =
      fun φ ↦ Real.cos ((n : ℝ) * φ + α) * Real.sin ((2 : ℕ) * φ + 0) := by
    ext φ; simp
  rw [h1, h2, integral_circleMeasure_cos_mul_cos (a := 2) (b := n) (by decide) hn0 0 α,
    integral_circleMeasure_cos_mul_sin (a := n) (b := 2) hn0 (by decide) α 0,
    ite_eq_right hn2.symm, ite_eq_right hn2]
  ring

private lemma v3_integral_sin_eq_zero (c₀ c₁ c₂ : ℝ) {n : ℕ} (hn0 : n ≠ 0) (hn2 : n ≠ 2)
    (α : ℝ) :
    ∫ φ, (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
      Real.sin ((n : ℝ) * φ + α) ∂circleMeasure = 0 := by
  have heq :
      (fun φ ↦ (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
        Real.sin ((n : ℝ) * φ + α)) =
      fun φ ↦ (c₀ / Real.sqrt 2) * Real.sin ((n : ℝ) * φ + α) +
        (c₁ * (Real.cos (2 * φ) * Real.sin ((n : ℝ) * φ + α)) +
          c₂ * (Real.sin (2 * φ) * Real.sin ((n : ℝ) * φ + α))) := by
    ext φ; simp only [circleE0_apply, circleE1_apply, circleE2_apply]; ring
  rw [heq, integral_add (integrable_circleMeasure_of_continuous (by fun_prop))
      (integrable_circleMeasure_of_continuous (by fun_prop)),
    integral_add (integrable_circleMeasure_of_continuous (by fun_prop))
      (integrable_circleMeasure_of_continuous (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_circleMeasure_sin_nat_mul_add hn0 α]
  have h1 : (fun φ ↦ Real.cos (2 * φ) * Real.sin ((n : ℝ) * φ + α)) =
      fun φ ↦ Real.cos ((2 : ℕ) * φ + 0) * Real.sin ((n : ℝ) * φ + α) := by
    ext φ; simp
  have h2 : (fun φ ↦ Real.sin (2 * φ) * Real.sin ((n : ℝ) * φ + α)) =
      fun φ ↦ Real.sin ((2 : ℕ) * φ + 0) * Real.sin ((n : ℝ) * φ + α) := by
    ext φ; simp
  rw [h1, h2, integral_circleMeasure_cos_mul_sin (a := 2) (b := n) (by decide) hn0 0 α,
    integral_circleMeasure_sin_mul_sin (a := 2) (b := n) (by decide) hn0 0 α,
    ite_eq_right hn2.symm, ite_eq_right hn2.symm]
  ring

private lemma singleV3_orthogonal_terms (φ₀ : ℝ) {f : ℝ → ℝ}
    (hf : ∃ c₀ c₁ c₂ : ℝ, ∀ φ, f φ = c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) :
    (∫ φ, f φ * (Real.cos (φ + φ₀) * Real.cos (5 * (φ + φ₀))) ∂circleMeasure = 0) ∧
    (∫ φ, f φ * (Real.sin (φ + φ₀) * Real.sin (5 * (φ + φ₀))) ∂circleMeasure = 0) ∧
    (∫ φ, f φ * (Real.cos (φ + φ₀) * Real.sin (5 * (φ + φ₀))) ∂circleMeasure = 0) ∧
    (∫ φ, f φ * (Real.sin (φ + φ₀) * Real.cos (5 * (φ + φ₀))) ∂circleMeasure = 0) ∧
    (∫ φ, f φ * (Real.cos (5 * (φ + φ₀)) * Real.cos (5 * (φ + φ₀))) ∂circleMeasure =
      ∫ φ, f φ * (1 / 2) ∂circleMeasure) ∧
    (∫ φ, f φ * (Real.sin (5 * (φ + φ₀)) * Real.sin (5 * (φ + φ₀))) ∂circleMeasure =
      ∫ φ, f φ * (1 / 2) ∂circleMeasure) ∧
    (∫ φ, f φ * (Real.cos (5 * (φ + φ₀)) * Real.sin (5 * (φ + φ₀))) ∂circleMeasure = 0) := by
  obtain ⟨c₀, c₁, c₂, hfeq⟩ := hf
  have hf_eq : f = fun φ ↦ c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ := funext hfeq
  subst hf_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq :
        (fun φ ↦ (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
          (Real.cos (φ + φ₀) * Real.cos (5 * (φ + φ₀)))) =
        fun φ ↦
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.cos ((6 : ℕ) * φ + 6 * φ₀)) +
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.cos ((4 : ℕ) * φ + 4 * φ₀)) := by
      ext φ
      have h := Real.two_mul_cos_mul_cos (φ + φ₀) (5 * (φ + φ₀))
      have hc : Real.cos ((φ + φ₀) - 5 * (φ + φ₀)) = Real.cos (4 * φ + 4 * φ₀) := by
        rw [← Real.cos_neg]; congr 1; ring
      have ha : Real.cos ((φ + φ₀) + 5 * (φ + φ₀)) = Real.cos (6 * φ + 6 * φ₀) := by
        congr 1; ring
      rw [hc, ha] at h
      have hprod : Real.cos (φ + φ₀) * Real.cos (5 * (φ + φ₀)) =
          (Real.cos (6 * φ + 6 * φ₀) + Real.cos (4 * φ + 4 * φ₀)) / 2 := by linarith
      rw [hprod]; push_cast; ring
    have hc1 : Continuous fun φ ↦ c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ :=
      continuous_v3_lincomb c₀ c₁ c₂
    rw [heq, integral_add (integrable_circleMeasure_of_continuous (by fun_prop))
        (integrable_circleMeasure_of_continuous (by fun_prop)),
      integral_const_mul, integral_const_mul,
      v3_integral_cos_eq_zero c₀ c₁ c₂ (by decide) (by decide),
      v3_integral_cos_eq_zero c₀ c₁ c₂ (by decide) (by decide)]
    ring
  · have heq :
        (fun φ ↦ (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
          (Real.sin (φ + φ₀) * Real.sin (5 * (φ + φ₀)))) =
        fun φ ↦
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.cos ((4 : ℕ) * φ + 4 * φ₀)) -
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.cos ((6 : ℕ) * φ + 6 * φ₀)) := by
      ext φ
      have h := Real.two_mul_sin_mul_sin (φ + φ₀) (5 * (φ + φ₀))
      have hc : Real.cos ((φ + φ₀) - 5 * (φ + φ₀)) = Real.cos (4 * φ + 4 * φ₀) := by
        rw [← Real.cos_neg]; congr 1; ring
      have ha : Real.cos ((φ + φ₀) + 5 * (φ + φ₀)) = Real.cos (6 * φ + 6 * φ₀) := by
        congr 1; ring
      rw [hc, ha] at h
      have hprod : Real.sin (φ + φ₀) * Real.sin (5 * (φ + φ₀)) =
          (Real.cos (4 * φ + 4 * φ₀) - Real.cos (6 * φ + 6 * φ₀)) / 2 := by linarith
      rw [hprod]; push_cast; ring
    have hc1 : Continuous fun φ ↦ c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ :=
      continuous_v3_lincomb c₀ c₁ c₂
    rw [heq, integral_sub (integrable_circleMeasure_of_continuous (by fun_prop))
        (integrable_circleMeasure_of_continuous (by fun_prop)),
      integral_const_mul, integral_const_mul,
      v3_integral_cos_eq_zero c₀ c₁ c₂ (by decide) (by decide),
      v3_integral_cos_eq_zero c₀ c₁ c₂ (by decide) (by decide)]
    ring
  · have heq :
        (fun φ ↦ (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
          (Real.cos (φ + φ₀) * Real.sin (5 * (φ + φ₀)))) =
        fun φ ↦
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.sin ((6 : ℕ) * φ + 6 * φ₀)) +
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.sin ((4 : ℕ) * φ + 4 * φ₀)) := by
      ext φ
      have h := Real.two_mul_sin_mul_cos (5 * (φ + φ₀)) (φ + φ₀)
      have hs : Real.sin (5 * (φ + φ₀) - (φ + φ₀)) = Real.sin (4 * φ + 4 * φ₀) := by
        congr 1; ring
      have ha : Real.sin (5 * (φ + φ₀) + (φ + φ₀)) = Real.sin (6 * φ + 6 * φ₀) := by
        congr 1; ring
      rw [hs, ha] at h
      have hprod : Real.cos (φ + φ₀) * Real.sin (5 * (φ + φ₀)) =
          (Real.sin (6 * φ + 6 * φ₀) + Real.sin (4 * φ + 4 * φ₀)) / 2 := by linarith
      rw [hprod]; push_cast; ring
    have hc1 : Continuous fun φ ↦ c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ :=
      continuous_v3_lincomb c₀ c₁ c₂
    rw [heq, integral_add (integrable_circleMeasure_of_continuous (by fun_prop))
        (integrable_circleMeasure_of_continuous (by fun_prop)),
      integral_const_mul, integral_const_mul,
      v3_integral_sin_eq_zero c₀ c₁ c₂ (by decide) (by decide),
      v3_integral_sin_eq_zero c₀ c₁ c₂ (by decide) (by decide)]
    ring
  · have heq :
        (fun φ ↦ (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
          (Real.sin (φ + φ₀) * Real.cos (5 * (φ + φ₀)))) =
        fun φ ↦
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.sin ((6 : ℕ) * φ + 6 * φ₀)) -
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.sin ((4 : ℕ) * φ + 4 * φ₀)) := by
      ext φ
      have h := Real.two_mul_sin_mul_cos (φ + φ₀) (5 * (φ + φ₀))
      have hs : Real.sin ((φ + φ₀) - 5 * (φ + φ₀)) = -Real.sin (4 * φ + 4 * φ₀) := by
        rw [← Real.sin_neg]; congr 1; ring
      have ha : Real.sin ((φ + φ₀) + 5 * (φ + φ₀)) = Real.sin (6 * φ + 6 * φ₀) := by
        congr 1; ring
      rw [hs, ha] at h
      have hprod : Real.sin (φ + φ₀) * Real.cos (5 * (φ + φ₀)) =
          (Real.sin (6 * φ + 6 * φ₀) - Real.sin (4 * φ + 4 * φ₀)) / 2 := by linarith
      rw [hprod]; push_cast; ring
    have hc1 : Continuous fun φ ↦ c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ :=
      continuous_v3_lincomb c₀ c₁ c₂
    rw [heq, integral_sub (integrable_circleMeasure_of_continuous (by fun_prop))
        (integrable_circleMeasure_of_continuous (by fun_prop)),
      integral_const_mul, integral_const_mul,
      v3_integral_sin_eq_zero c₀ c₁ c₂ (by decide) (by decide),
      v3_integral_sin_eq_zero c₀ c₁ c₂ (by decide) (by decide)]
    ring
  · have heq :
        (fun φ ↦ (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
          (Real.cos (5 * (φ + φ₀)) * Real.cos (5 * (φ + φ₀)))) =
        fun φ ↦
          (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) * (1 / 2) +
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.cos ((10 : ℕ) * φ + 10 * φ₀)) := by
      ext φ
      have h := Real.two_mul_cos_mul_cos (5 * (φ + φ₀)) (5 * (φ + φ₀))
      have ha : Real.cos (5 * (φ + φ₀) + 5 * (φ + φ₀)) = Real.cos (10 * φ + 10 * φ₀) := by
        congr 1; ring
      rw [sub_self, Real.cos_zero, ha] at h
      have hprod : Real.cos (5 * (φ + φ₀)) * Real.cos (5 * (φ + φ₀)) =
          (Real.cos (10 * φ + 10 * φ₀) + 1) / 2 := by linarith
      rw [hprod]; push_cast; ring
    have hc1 : Continuous fun φ ↦ c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ :=
      continuous_v3_lincomb c₀ c₁ c₂
    rw [heq, integral_add (integrable_circleMeasure_of_continuous (by fun_prop))
        (integrable_circleMeasure_of_continuous (by fun_prop)),
      integral_const_mul, v3_integral_cos_eq_zero c₀ c₁ c₂ (by decide) (by decide),
      mul_zero, add_zero]
  · have heq :
        (fun φ ↦ (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
          (Real.sin (5 * (φ + φ₀)) * Real.sin (5 * (φ + φ₀)))) =
        fun φ ↦
          (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) * (1 / 2) -
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.cos ((10 : ℕ) * φ + 10 * φ₀)) := by
      ext φ
      have h := Real.two_mul_sin_mul_sin (5 * (φ + φ₀)) (5 * (φ + φ₀))
      have ha : Real.cos (5 * (φ + φ₀) + 5 * (φ + φ₀)) = Real.cos (10 * φ + 10 * φ₀) := by
        congr 1; ring
      rw [sub_self, Real.cos_zero, ha] at h
      have hprod : Real.sin (5 * (φ + φ₀)) * Real.sin (5 * (φ + φ₀)) =
          (1 - Real.cos (10 * φ + 10 * φ₀)) / 2 := by linarith
      rw [hprod]; push_cast; ring
    have hc1 : Continuous fun φ ↦ c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ :=
      continuous_v3_lincomb c₀ c₁ c₂
    rw [heq, integral_sub (integrable_circleMeasure_of_continuous (by fun_prop))
        (integrable_circleMeasure_of_continuous (by fun_prop)),
      integral_const_mul, v3_integral_cos_eq_zero c₀ c₁ c₂ (by decide) (by decide),
      mul_zero, sub_zero]
  · have heq :
        (fun φ ↦ (c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
          (Real.cos (5 * (φ + φ₀)) * Real.sin (5 * (φ + φ₀)))) =
        fun φ ↦
          (1 / 2 : ℝ) * ((c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) *
            Real.sin ((10 : ℕ) * φ + 10 * φ₀)) := by
      ext φ
      have h := Real.two_mul_sin_mul_cos (5 * (φ + φ₀)) (5 * (φ + φ₀))
      have ha : Real.sin (5 * (φ + φ₀) + 5 * (φ + φ₀)) = Real.sin (10 * φ + 10 * φ₀) := by
        congr 1; ring
      rw [sub_self, Real.sin_zero, zero_add, ha] at h
      have hprod : Real.cos (5 * (φ + φ₀)) * Real.sin (5 * (φ + φ₀)) =
          Real.sin (10 * φ + 10 * φ₀) / 2 := by linarith
      rw [hprod]; push_cast; ring
    have hc1 : Continuous fun φ ↦ c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ :=
      continuous_v3_lincomb c₀ c₁ c₂
    rw [heq, integral_const_mul, v3_integral_sin_eq_zero c₀ c₁ c₂ (by decide) (by decide),
      mul_zero]

private lemma inner_mulOp_circleLinfty {f g₁ g₂ : ℝ → ℝ} (hf : Continuous f)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    ⟪circleL2 hg₁, Lp.mulOp (circleLinfty hf) (circleL2 hg₂)⟫_ℝ =
      ∫ φ, f φ * (g₁ φ * g₂ φ) ∂circleMeasure := by
  rw [inner_mulOp_circleL2]
  refine integral_congr_ae ?_
  filter_upwards [circleLinfty_coeFn hf] with φ hφ
  rw [hφ]

private lemma circleQuant_entry_decomp (r φ₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    circleQuant r φ₀ f 0 0 =
      r * ∫ φ, f φ * (Real.cos (φ + φ₀) * Real.cos (φ + φ₀)) ∂circleMeasure +
        (1 - r) * ∫ φ, f φ * (1 / 2) ∂circleMeasure ∧
    circleQuant r φ₀ f 0 1 =
      r * ∫ φ, f φ * (Real.cos (φ + φ₀) * Real.sin (φ + φ₀)) ∂circleMeasure ∧
    circleQuant r φ₀ f 1 0 =
      r * ∫ φ, f φ * (Real.sin (φ + φ₀) * Real.cos (φ + φ₀)) ∂circleMeasure ∧
    circleQuant r φ₀ f 1 1 =
      r * ∫ φ, f φ * (Real.sin (φ + φ₀) * Real.sin (φ + φ₀)) ∂circleMeasure +
        (1 - r) * ∫ φ, f φ * (1 / 2) ∂circleMeasure := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfun : (fun φ ↦ f φ * mixedState r (φ + φ₀) 0 0) =
        fun φ ↦ r * (f φ * (Real.cos (φ + φ₀) * Real.cos (φ + φ₀))) +
          (1 - r) * (f φ * (1 / 2)) := by
      ext φ
      have hcos2 : Real.cos (2 * (φ + φ₀)) = 2 * Real.cos (φ + φ₀) ^ 2 - 1 := by
        rw [Real.cos_two_mul]
      simp only [mixedState_00, hcos2]; ring
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq]
    rw [hfun, integral_add (integrable_circleMeasure_of_continuous (by fun_prop))
        (integrable_circleMeasure_of_continuous (by fun_prop)),
      integral_const_mul, integral_const_mul]
  · have hfun : (fun φ ↦ f φ * mixedState r (φ + φ₀) 0 1) =
        fun φ ↦ r * (f φ * (Real.cos (φ + φ₀) * Real.sin (φ + φ₀))) := by
      ext φ
      simp only [mixedState_01, Real.sin_two_mul]; ring
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq]
    rw [hfun, integral_const_mul]
  · have hfun : (fun φ ↦ f φ * mixedState r (φ + φ₀) 1 0) =
        fun φ ↦ r * (f φ * (Real.sin (φ + φ₀) * Real.cos (φ + φ₀))) := by
      ext φ
      simp only [mixedState_10, Real.sin_two_mul]; ring
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq]
    rw [hfun, integral_const_mul]
  · have hfun : (fun φ ↦ f φ * mixedState r (φ + φ₀) 1 1) =
        fun φ ↦ r * (f φ * (Real.sin (φ + φ₀) * Real.sin (φ + φ₀))) +
          (1 - r) * (f φ * (1 / 2)) := by
      ext φ
      have hcos2 : Real.cos (2 * (φ + φ₀)) = 1 - 2 * Real.sin (φ + φ₀) ^ 2 := by
        rw [Real.cos_two_mul', Real.cos_sq']; ring
      simp only [mixedState_11, hcos2]; ring
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq]
    rw [hfun, integral_add (integrable_circleMeasure_of_continuous (by fun_prop))
        (integrable_circleMeasure_of_continuous (by fun_prop)),
      integral_const_mul, integral_const_mul]

private lemma naimarkSingleV3Iso_mulOp_eq_circleQuant_aux {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (φ₀ : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hfv3 : ∃ c₀ c₁ c₂ : ℝ, ∀ φ, f φ = c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ) :
    (naimarkSingleV3Iso r φ₀ hr0 hr1).toContinuousLinearMap.adjoint ∘L Lp.mulOp (circleLinfty hf) ∘L
      (naimarkSingleV3Iso r φ₀ hr0 hr1).toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (circleQuant r φ₀ f) := by
  obtain ⟨h15cc, h15ss, h15cs, h15sc, h55cc, h55ss, h55cs⟩ :=
    singleV3_orthogonal_terms φ₀ hfv3
  obtain ⟨hc00, hc01, hc10, hc11⟩ := circleQuant_entry_decomp r φ₀ hf
  have h51cc : ∫ φ, f φ * (Real.cos (5 * (φ + φ₀)) * Real.cos (φ + φ₀)) ∂circleMeasure = 0 := by
    rw [← h15cc]; congr 1; ext φ; ring
  have h51ss : ∫ φ, f φ * (Real.sin (5 * (φ + φ₀)) * Real.sin (φ + φ₀)) ∂circleMeasure = 0 := by
    rw [← h15ss]; congr 1; ext φ; ring
  have h51cs : ∫ φ, f φ * (Real.cos (5 * (φ + φ₀)) * Real.sin (φ + φ₀)) ∂circleMeasure = 0 := by
    rw [← h15sc]; congr 1; ext φ; ring
  have h51sc : ∫ φ, f φ * (Real.sin (5 * (φ + φ₀)) * Real.cos (φ + φ₀)) ∂circleMeasure = 0 := by
    rw [← h15cs]; congr 1; ext φ; ring
  have h55sc :
      ∫ φ, f φ * (Real.sin (5 * (φ + φ₀)) * Real.cos (5 * (φ + φ₀))) ∂circleMeasure = 0 := by
    rw [← h55cs]; congr 1; ext φ; ring
  ext1 x
  apply ext_inner_left ℝ
  intro w
  rw [inner_adjoint_mulOp_iso]
  rw [naimarkSingleV3Iso_apply, naimarkSingleV3Iso_apply]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_mulOp_circleLinfty hf]
  rw [h15cc, h15ss, h15cs, h15sc, h51cc, h51ss, h51cs, h51sc, h55cc, h55ss, h55cs, h55sc]
  have hr_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0
  have h1r_sq : Real.sqrt (1 - r) * Real.sqrt (1 - r) = 1 - r :=
    Real.mul_self_sqrt (sub_nonneg.mpr hr1)
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hc00, hc01, hc10, hc11]
  calc _
      = w 0 * x 0 * ((Real.sqrt r * Real.sqrt r) *
            ∫ φ, f φ * (Real.cos (φ + φ₀) * Real.cos (φ + φ₀)) ∂circleMeasure +
          (Real.sqrt (1 - r) * Real.sqrt (1 - r)) * ∫ φ, f φ * (1 / 2) ∂circleMeasure) +
        w 0 * x 1 * ((Real.sqrt r * Real.sqrt r) *
            ∫ φ, f φ * (Real.cos (φ + φ₀) * Real.sin (φ + φ₀)) ∂circleMeasure) +
        w 1 * x 0 * ((Real.sqrt r * Real.sqrt r) *
            ∫ φ, f φ * (Real.sin (φ + φ₀) * Real.cos (φ + φ₀)) ∂circleMeasure) +
        w 1 * x 1 * ((Real.sqrt r * Real.sqrt r) *
            ∫ φ, f φ * (Real.sin (φ + φ₀) * Real.sin (φ + φ₀)) ∂circleMeasure +
          (Real.sqrt (1 - r) * Real.sqrt (1 - r)) * ∫ φ, f φ * (1 / 2) ∂circleMeasure) := by
          ring
    _ = _ := by rw [hr_sq, h1r_sq]; ring

/-- Single-`L²(S¹)` Toeplitz–Naimark realization on `V₃` (Eq. `MfV5`):
for every `f ∈ V₃` and `0 ≤ r ≤ 1`,
`(naimarkSingleV3Iso r φ₀ hr0 hr1)* M_f (naimarkSingleV3Iso r φ₀ hr0 hr1) = circleQuant r φ₀ f`. -/
theorem naimarkSingleV3Iso_mulOp_eq_circleQuant {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (φ₀ : ℝ)
    (c₀ c₁ c₂ : ℝ) :
    let f : ℝ → ℝ := fun φ ↦ c₀ * circleE0 φ + c₁ * circleE1 φ + c₂ * circleE2 φ
    let hf : Continuous f := continuous_v3_lincomb c₀ c₁ c₂
    (naimarkSingleV3Iso r φ₀ hr0 hr1).toContinuousLinearMap.adjoint ∘L Lp.mulOp (circleLinfty hf) ∘L
      (naimarkSingleV3Iso r φ₀ hr0 hr1).toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (circleQuant r φ₀ f) :=
  naimarkSingleV3Iso_mulOp_eq_circleQuant_aux hr0 hr1 φ₀ _ _ ⟨c₀, c₁, c₂, fun _ ↦ rfl⟩

private lemma matrix_map_ofReal_posSemidef {m : Type*} [Finite m]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) : (A.map Complex.ofReal).PosSemidef := by
  have := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext i j
    have hij : A j i = A i j := by
      simpa [Matrix.conjTranspose_apply] using
        (congrFun (congrFun hA.isHermitian.eq j) i).symm
    simp [Matrix.conjTranspose_apply, hij]
  · set u : m → ℝ := fun i ↦ (z i).re
    set v : m → ℝ := fun i ↦ (z i).im
    have hz : ∀ i, z i = (u i : ℂ) + (v i : ℂ) * Complex.I :=
      fun i ↦ (Complex.re_add_im (z i)).symm
    have hsym : ∑ i : m, ∑ j : m, u i * (A i j * v j) =
        ∑ i : m, ∑ j : m, v i * (A i j * u j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : A i j = A j i := by
        simpa [Matrix.conjTranspose_apply] using
          (congrFun (congrFun hA.isHermitian.eq i) j).symm
      rw [hij]; ring
    have hquad : star z ⬝ᵥ (A.map Complex.ofReal) *ᵥ z =
        ((u ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v : ℝ) : ℂ) := by
      have hterm : ∀ i j : m,
          star (z i) * ((A i j : ℂ) * z j) =
            ((u i * (A i j * u j) + v i * (A i j * v j) : ℝ) : ℂ) +
              ((u i * (A i j * v j) - v i * (A i j * u j) : ℝ) : ℂ) * Complex.I := by
        intro i j
        rw [hz i, hz j]
        apply Complex.ext
        · simp
        · simp; ring
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      have him0 :
          (∑ i : m, ∑ j : m, ((u i * (A i j * v j) - v i * (A i j * u j) : ℝ) : ℂ)) = 0 := by
        have h :
            (∑ i : m, ∑ j : m, (u i * (A i j * v j) - v i * (A i j * u j))) = 0 := by
          simp only [Finset.sum_sub_distrib, hsym, sub_self]
        exact_mod_cast h
      rw [him0, zero_mul, add_zero]
      push_cast
      simp only [Finset.sum_add_distrib]
    rw [hquad]
    have hu : 0 ≤ u ⬝ᵥ A *ᵥ u := by simpa using hA.dotProduct_mulVec_nonneg u
    have hv : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa using hA.dotProduct_mulVec_nonneg v
    exact Complex.zero_le_real.mpr (add_nonneg hu hv)

/-- Canonical Naimark `PosOpValMeasure` over `ℂ` obtained by complexifying `circleQuantPOVM r φ₀`.
-/
noncomputable def circleQuantPosOpValMeasure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (φ₀ : ℝ) :
    OperatorDilation.PosOpValMeasure ℝ (EuclideanSpace ℂ (Fin 2)) :=
  OperatorDilation.PosOpValMeasure.ofWeakCountablyAdditive
    (fun Δ _ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) ((circleQuantPOVM r φ₀ Δ).map Complex.ofReal))
    (by
      have h0 : circleQuantPOVM r φ₀ ∅ = 0 := by
        simp only [circleQuantPOVM_apply, integralQuantMatrixPOVM_apply _ _ MeasurableSet.empty,
          Set.indicator_empty]
        ext i j
        simp [integralQuantMatrix_apply]
      have hmap0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 0 := by ext i j; simp
      rw [h0, hmap0, map_zero])
    (by
      have huniv : circleQuantPOVM r φ₀ Set.univ = 1 :=
        (isMatrixPOVM_iff.mp (circleQuantPOVM_isMatrixPOVM hr0 hr1 φ₀)).2.1
      have hmap1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 := by
        ext i j
        rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp
      rw [huniv, hmap1, map_one]
      rfl)
    (fun Δ hΔ ↦ by
      change ((Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((circleQuantPOVM r φ₀ Δ).map Complex.ofReal) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))).IsPositive
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isPositive_toEuclideanLin_iff]
      exact matrix_map_ofReal_posSemidef
        ((isMatrixPOVM_iff.mp (circleQuantPOVM_isMatrixPOVM hr0 hr1 φ₀)).1 Δ hΔ))
    (fun f hf hdisj ξ ↦ by
      let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) ξ⟫_ℂ
          map_add' := fun A B ↦ by
            have hadd : (A + B).map Complex.ofReal =
                A.map Complex.ofReal + B.map Complex.ofReal := by
              ext i j; simp
            rw [hadd, map_add, add_apply, inner_add_right]
          map_smul' := fun c A ↦ by
            have hsmul : (c • A).map Complex.ofReal = (c : ℂ) • (A.map Complex.ofReal) := by
              ext i j; simp
            rw [hsmul, map_smul, smul_apply, inner_smul_right]
            simp [Complex.real_smul] }
      exact L.hasSum
        ((isMatrixPOVM_iff.mp (circleQuantPOVM_isMatrixPOVM hr0 hr1 φ₀)).2.2 f hf hdisj))

/-- Application of PaperLib's Naimark dilation theorem (`naimarkPVM`, `naimark_dilation`) to
`circleQuantPosOpValMeasure`. -/
theorem circleQuantPosOpValMeasure_naimark_dilation {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (φ₀ : ℝ)
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    let Q := circleQuantPosOpValMeasure hr0 hr1 φ₀
    Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L Q.naimarkPVM.proj Δ hΔ ∘L
      Q.naimarkIsometry.toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℂ) ((circleQuantPOVM r φ₀ Δ).map Complex.ofReal) := by
  intro Q
  rw [Q.naimark_dilation Δ hΔ]
  dsimp only [Q, circleQuantPosOpValMeasure]
  exact OperatorDilation.PosOpValMeasure.ofWeakCountablyAdditive_op _ _ _ _ _ Δ hΔ

/-- Non-vacuity witness for integral quantization on the circle, non-commuting `V₃` images, and
convex mixed-state superposition. -/
theorem exists_integralQuant_witness :
    let f : ℝ → ℝ := fun φ ↦ 1 + Real.cos (2 * φ)
    circleQuant (1 / 2) 0 f = !![(5 / 4 : ℝ), 0; 0, (3 / 4 : ℝ)] ∧
      circleQuant (1 / 2) 0 circleE1 * circleQuant (1 / 2) 0 circleE2 -
        circleQuant (1 / 2) 0 circleE2 * circleQuant (1 / 2) 0 circleE1 ≠ 0 ∧
      circleQuant (1 / 2) 0 (circleMixedWeight (1 / 4) (1 / 2)) = mixedState (1 / 4) 0 ∧
      IsProbabilityMeasure (circleMeasure.withDensity
        fun φ ↦ ENNReal.ofReal (circleMixedWeight (1 / 4) (1 / 2) φ)) := by
  refine ⟨?_, ?_, ?_, isProbabilityMeasure_withDensity_circleMixedWeight (by norm_num) (by norm_num)
    (by norm_num)⟩
  · let f₁ : ℝ → ℝ := fun _ ↦ 1
    have hsplit : (fun φ ↦ 1 + Real.cos (2 * φ)) = f₁ + circleE1 := by
      ext φ; simp [f₁, circleE1_apply]
    have hint1 : ∀ i j, Integrable
        (fun φ ↦ (f₁ φ : ℝ) * mixedState (1 / 2) (φ + 0) i j) circleMeasure :=
      fun i j ↦ integrable_circleQuant_entries (1 / 2) 0
        (intervalIntegrable_const (c := (1 : ℝ))) i j
    have hint2 : ∀ i j, Integrable
        (fun φ ↦ (circleE1 φ : ℝ) * mixedState (1 / 2) (φ + 0) i j) circleMeasure :=
      fun i j ↦ integrable_circleQuant_entries (1 / 2) 0
        (continuous_circleE1.intervalIntegrable _ _) i j
    rw [circleQuant_def, hsplit,
      integralQuantMatrix_add (f := f₁) (g := circleE1) hint1 hint2,
      ← circleQuant_def, ← circleQuant_def]
    dsimp only [f₁]
    rw [circleQuant_one, circleQuant_circleE1]
    ext i j
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · simp; norm_num
    · simp
    · simp
    · simp; norm_num
  · rw [circleQuant_commutator_e1_e2]
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp at h01
  · exact mixedState_eq_circleQuant (by norm_num) (1 / 4) 0

end SingleV3AndComplexNaimark

end Papers.arxiv_2111_11501
