module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Q. Song, J. D. H. Smith, L. Luo, J.
   Wang, "Geometric pumping and dephasing at topological phase transition", arXiv:2107.05560,
   https://arxiv.org/abs/2107.05560, DOI: https://doi.org/10.1103/PhysRevB.105.035101. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.MultiTranslate
public import PaperLib.NumberTheory.FibonacciPolynomial.Roots
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2107_05560.SpinModel
public import TauCeti.RepresentationTheory.SU2.Borel

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Niven
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.RepresentationTheory.SU2.ConjugacyClasses
import TauCeti.RepresentationTheory.SU2.Weyl.Integration

/-!
# Stability Set, Phase-Space Density, and Measure-Zero Theorems

This module formalizes the stability/instability classification of one-loop evolution operators,
the Fibonacci-root and rational-multiple-of-`\pi` characterizations of stable parameters, the
boundary-stability, countability, and slice-density theorems, and the 1D, 2D, 3D, and `SU(2)`
measure-zero theorems under standard Lean axioms, following Song, Smith, Luo, and Wang
(`arXiv:2107.05560v3`).

## Main declarations

* **Stable and unstable points**: `IsStablePointOfOrder`, `IsStablePoint`, `IsStablePoint3D`,
  `IsUnstablePoint`, `IsUnstablePoint3D`, `isStablePoint3D_iff_isStablePoint`,
  `isStablePointOfOrder_iff`, `isStablePoint_iff`, `stableSet2D`, `unstableSet2D`,
  `stableSet3D`, and `unstableSet3D`.
* **Fibonacci roots and rational-angle curves**: `tildeLambda_mem_Icc_roots_iff`,
  `isStablePoint_iff_rational_pi_of_Ioo`, `isStablePoint_Ioo_iff_exists_cos_div`,
  `isStablePoint_iff_eq20`, `eq20_counterexample_theta_zero`, and `countable_cos_prod_stable`.
* **Boundary stability, countability, and slice density**: `isStablePoint_of_theta_zero`,
  `isStablePoint_of_theta_pi`, `isStablePoint_of_phi_pi_div_two`,
  `isStablePoint_of_phi_neg_pi_div_two`, `countable_stableSlice_phi`,
  `dense_stableSlice_phi`, `dense_unstableSlice_phi`, `countable_stableSlice_theta`,
  `dense_stableSlice_theta`, and `dense_unstableSlice_theta`.
* **1D, 2D, 3D, and `SU(2)` Haar measure-zero results**: `phaseMeasure1D`,
  `phaseMeasure1D_unstableSlice`, `phaseMeasure1D_stableSlice`, `phaseMeasure2D`,
  `phaseMeasure2D_stableSet2D`, `phaseMeasure2D_unstableSet2D`, `phaseMeasure3D`,
  `phaseMeasure3D_stableSet3D`, `phaseMeasure3D_unstableSet3D`,
  `phaseMeasure3D_withDensity_sin_two_theta_stableSet3D`, `su2StableSet`,
  `su2_haarProbMeasure_su2StableSet`, and `su2_haarProbMeasure_su2StableSet_compl`.

## Source correspondence

Corresponds to `Ad_Pump_8.tex` (`arXiv:2107.05560`):
* Section 2, Definition 2: `IsStablePointOfOrder`, `IsStablePoint`, `IsStablePoint3D`,
  `IsUnstablePoint`, `stableSet2D`, `unstableSet2D`, `stableSet3D`, and `unstableSet3D`.
* Appendix C, Eq. (20) and Appendix D, Eqs. (25)-(26): `isStablePointOfOrder_iff`,
  `isStablePoint_iff`, `tildeLambda_mem_Icc_roots_iff`, `isStablePoint_iff_rational_pi_of_Ioo`,
  `isStablePoint_iff_eq20`, and `countable_cos_prod_stable`.
* Section 2 & Appendix D, Theorem 2.1: `isStablePoint_of_theta_zero`, `isStablePoint_of_theta_pi`,
  `isStablePoint_of_phi_pi_div_two`, `isStablePoint_of_phi_neg_pi_div_two`,
  `countable_stableSlice_phi`, `dense_stableSlice_phi`, `dense_unstableSlice_phi`,
  `countable_stableSlice_theta`, `dense_stableSlice_theta`, and `dense_unstableSlice_theta`.
* Section 2 & Appendix D, Theorem 2.2: `phaseMeasure1D_unstableSlice`,
  `phaseMeasure1D_stableSlice`, `phaseMeasure2D_stableSet2D`, `phaseMeasure2D_unstableSet2D`,
  `phaseMeasure3D_stableSet3D`, `phaseMeasure3D_unstableSet3D`,
  `su2_haarProbMeasure_su2StableSet`, and `su2_haarProbMeasure_su2StableSet_compl`.

## Formalization Notes

* In Appendix C, Eq. (20) of `Ad_Pump_8.tex` (`arXiv:2107.05560`),
  the stable set `A` is stated as
  `{(\Theta, \Phi) | \cos(\Theta/2)\cos(\Phi) = \cos(\delta/2), \delta/\pi \in \mathbb{Q}}`
  (preceded in prose by `\delta \in \mathbb{Q}` for `\delta/\pi \in \mathbb{Q}`). On the
  parameter domain `\Theta \in [0, \pi]`, `\Phi \in [-\pi/2, \pi/2]`, points with `\Theta = 0`
  are stable of order `1` (Theorem 2.1(a)), yet `\cos(\Phi)` need not take the form
  `\cos(q \pi / 2)` for rational `q`: for instance, `(\Theta, \Phi) = (0, \arccos(1/3))` is
  stable while `\cos(\delta/2) = 1/3` has no solution with `\delta/\pi \in \mathbb{Q}` by Niven's
  theorem (`eq20_counterexample_theta_zero`). Adjoining the `\Theta = 0` boundary yields the exact
  characterization `isStablePoint_iff_eq20`.
* In Appendix D of `Ad_Pump_8.tex`, the proof note for Theorem 2.1(a) states that
  `\sin(\Theta/2) = 0` for `\Theta = 0` or `\pi`. While Theorem 2.1(a) holds as stated, at
  `\Theta = \pi` one has `\sin(\pi/2) = 1 \neq 0` and stability holds at order `2` via
  `\cos(\pi/2) = 0` and `F_2(0) = 0` (`isStablePointOfOrder_theta_pi`).
-/

@[expose] public section

namespace Papers.arxiv_2107_05560

open Complex MeasureTheory Set
open scoped ENNReal Pointwise Topology

/-! ### 1. Definition of stable and unstable points -/

/-- `(Θ, Ω, Φ)` is stable of order `N` when `1 ≤ N` and `(evolOpMat Θ Ω Φ) ^ N` is diagonal. -/
def IsStablePointOfOrder (N : ℕ) (Θ Ω Φ : ℝ) : Prop :=
  1 ≤ N ∧ ((evolOpMat Θ Ω Φ) ^ N).IsDiag

theorem isStablePointOfOrder_def (N : ℕ) (Θ Ω Φ : ℝ) :
    IsStablePointOfOrder N Θ Ω Φ ↔ 1 ≤ N ∧ ((evolOpMat Θ Ω Φ) ^ N).IsDiag := Iff.rfl

/-- Algebraic characterization of `N`-th-order stability via Fibonacci polynomials and
`Real.sin (Θ / 2)`. -/
theorem isStablePointOfOrder_iff (N : ℕ) (Θ Ω Φ : ℝ) :
    IsStablePointOfOrder N Θ Ω Φ ↔
      1 ≤ N ∧
        ((Polynomial.fibonacciPoly ℂ N).eval (tildeLambda Θ Φ) = 0 ∨ Real.sin (Θ / 2) = 0) := by
  rw [isStablePointOfOrder_def, isDiag_evolOpMat_pow_iff]

/-- `IsStablePointOfOrder N Θ Ω Φ` is independent of the azimuthal angle `Ω`. -/
theorem isStablePointOfOrder_omega_iff (N : ℕ) (Θ Ω Ω' Φ : ℝ) :
    IsStablePointOfOrder N Θ Ω Φ ↔ IsStablePointOfOrder N Θ Ω' Φ := by
  rw [isStablePointOfOrder_iff, isStablePointOfOrder_iff]

/-- `(Θ, Φ)` is stable if `(evolOpMat Θ Ω Φ) ^ N` is diagonal for some `Ω : ℝ` and `N ≥ 1`. -/
def IsStablePoint (Θ Φ : ℝ) : Prop := ∃ Ω : ℝ, ∃ N : ℕ, IsStablePointOfOrder N Θ Ω Φ

theorem isStablePoint_def (Θ Φ : ℝ) :
    IsStablePoint Θ Φ ↔ ∃ Ω : ℝ, ∃ N : ℕ, IsStablePointOfOrder N Θ Ω Φ := Iff.rfl

/-- `(Θ, Ω, Φ)` is stable if `(evolOpMat Θ Ω Φ) ^ N` is diagonal for some `N ≥ 1`. -/
def IsStablePoint3D (Θ Ω Φ : ℝ) : Prop := ∃ N : ℕ, IsStablePointOfOrder N Θ Ω Φ

theorem isStablePoint3D_def (Θ Ω Φ : ℝ) :
    IsStablePoint3D Θ Ω Φ ↔ ∃ N : ℕ, IsStablePointOfOrder N Θ Ω Φ := Iff.rfl

/-- Stability of `(Θ, Ω, Φ)` is independent of `Ω` and equivalent to `IsStablePoint Θ Φ`. -/
theorem isStablePoint3D_iff_isStablePoint (Θ Ω Φ : ℝ) :
    IsStablePoint3D Θ Ω Φ ↔ IsStablePoint Θ Φ :=
  ⟨fun ⟨N, hN⟩ => ⟨Ω, N, hN⟩,
    fun ⟨Ω', N, hN⟩ => ⟨N, (isStablePointOfOrder_omega_iff N Θ Ω' Ω Φ).mp hN⟩⟩

/-- `(Θ, Φ)` is unstable when it is not stable for any order `N ≥ 1`. -/
def IsUnstablePoint (Θ Φ : ℝ) : Prop := ¬ IsStablePoint Θ Φ

theorem isUnstablePoint_def (Θ Φ : ℝ) : IsUnstablePoint Θ Φ ↔ ¬ IsStablePoint Θ Φ := Iff.rfl

/-- `(Θ, Ω, Φ)` is unstable when it is not stable for any order `N ≥ 1`. -/
def IsUnstablePoint3D (Θ Ω Φ : ℝ) : Prop := ¬ IsStablePoint3D Θ Ω Φ

theorem isUnstablePoint3D_def (Θ Ω Φ : ℝ) :
    IsUnstablePoint3D Θ Ω Φ ↔ ¬ IsStablePoint3D Θ Ω Φ := Iff.rfl

/-- 3D instability is independent of `Ω` and equivalent to `IsUnstablePoint Θ Φ`. -/
theorem isUnstablePoint3D_iff_isUnstablePoint (Θ Ω Φ : ℝ) :
    IsUnstablePoint3D Θ Ω Φ ↔ IsUnstablePoint Θ Φ := by
  rw [isUnstablePoint3D_def, isUnstablePoint_def, isStablePoint3D_iff_isStablePoint]

/-- The set of stable 2D points `(Θ, Φ)`. -/
def stableSet2D : Set (ℝ × ℝ) := {p | IsStablePoint p.1 p.2}

theorem stableSet2D_def : stableSet2D = {p | IsStablePoint p.1 p.2} := rfl

@[simp, grind =]
theorem mem_stableSet2D_iff (p : ℝ × ℝ) : p ∈ stableSet2D ↔ IsStablePoint p.1 p.2 := Iff.rfl

/-- The set of unstable 2D points `(Θ, Φ)`. -/
def unstableSet2D : Set (ℝ × ℝ) := {p | IsUnstablePoint p.1 p.2}

theorem unstableSet2D_def : unstableSet2D = {p | IsUnstablePoint p.1 p.2} := rfl

@[simp, grind =]
theorem mem_unstableSet2D_iff (p : ℝ × ℝ) : p ∈ unstableSet2D ↔ IsUnstablePoint p.1 p.2 := Iff.rfl

theorem unstableSet2D_eq_compl : unstableSet2D = stableSet2Dᶜ := rfl

/-- The set of stable 3D points `(Θ, Ω, Φ)`. -/
def stableSet3D : Set (ℝ × ℝ × ℝ) := {p | IsStablePoint p.1 p.2.2}

theorem stableSet3D_def : stableSet3D = {p | IsStablePoint p.1 p.2.2} := rfl

@[simp, grind =]
theorem mem_stableSet3D_iff (p : ℝ × ℝ × ℝ) : p ∈ stableSet3D ↔ IsStablePoint p.1 p.2.2 := Iff.rfl

theorem mem_stableSet3D_iff_isStablePoint3D (p : ℝ × ℝ × ℝ) :
    p ∈ stableSet3D ↔ IsStablePoint3D p.1 p.2.1 p.2.2 :=
  (isStablePoint3D_iff_isStablePoint p.1 p.2.1 p.2.2).symm

/-- The set of unstable 3D points `(Θ, Ω, Φ)`. -/
def unstableSet3D : Set (ℝ × ℝ × ℝ) := {p | IsUnstablePoint p.1 p.2.2}

theorem unstableSet3D_def : unstableSet3D = {p | IsUnstablePoint p.1 p.2.2} := rfl

@[simp, grind =]
theorem mem_unstableSet3D_iff (p : ℝ × ℝ × ℝ) :
    p ∈ unstableSet3D ↔ IsUnstablePoint p.1 p.2.2 := Iff.rfl

theorem unstableSet3D_eq_compl : unstableSet3D = stableSet3Dᶜ := rfl

/-- Exact Fibonacci-root characterization of `IsStablePoint Θ Φ`. -/
theorem isStablePoint_iff (Θ Φ : ℝ) :
    IsStablePoint Θ Φ ↔
      (∃ N ≥ 1, (Polynomial.fibonacciPoly ℂ N).IsRoot (tildeLambda Θ Φ)) ∨
        Real.sin (Θ / 2) = 0 := by
  constructor
  · rintro ⟨Ω, N, hN⟩
    obtain ⟨hN1, hF | hsin⟩ := (isStablePointOfOrder_iff N Θ Ω Φ).mp hN
    · exact Or.inl ⟨N, hN1, hF⟩
    · exact Or.inr hsin
  · rintro (⟨N, hN1, hF⟩ | hsin)
    · exact ⟨0, N, (isStablePointOfOrder_iff N Θ 0 Φ).mpr ⟨hN1, Or.inl hF⟩⟩
    · exact ⟨0, 1, (isStablePointOfOrder_iff 1 Θ 0 Φ).mpr ⟨le_rfl, Or.inr hsin⟩⟩

/-- Exact Fibonacci-nonroot characterization of `IsUnstablePoint Θ Φ`. -/
theorem isUnstablePoint_iff (Θ Φ : ℝ) :
    IsUnstablePoint Θ Φ ↔
      (∀ N ≥ 1, ¬ (Polynomial.fibonacciPoly ℂ N).IsRoot (tildeLambda Θ Φ)) ∧
        Real.sin (Θ / 2) ≠ 0 := by
  rw [isUnstablePoint_def, isStablePoint_iff]; push Not; rfl

/-- `IsStablePoint Θ Φ` is invariant under `Φ ↦ -Φ`. -/
theorem isStablePoint_neg_phi (Θ Φ : ℝ) : IsStablePoint Θ (-Φ) ↔ IsStablePoint Θ Φ := by
  have hlam : tildeLambda Θ (-Φ) = tildeLambda Θ Φ := by simp [tildeLambda_def]
  rw [isStablePoint_iff, isStablePoint_iff, hlam]

/-- `IsStablePoint Θ Φ` is invariant under `Θ ↦ -Θ`. -/
theorem isStablePoint_neg_theta (Θ Φ : ℝ) : IsStablePoint (-Θ) Φ ↔ IsStablePoint Θ Φ := by
  have hlam : tildeLambda (-Θ) Φ = tildeLambda Θ Φ := by simp [tildeLambda_def, neg_div]
  have hsin : Real.sin ((-Θ) / 2) = 0 ↔ Real.sin (Θ / 2) = 0 := by
    rw [neg_div, Real.sin_neg, neg_eq_zero]
  rw [isStablePoint_iff, isStablePoint_iff, hlam, hsin]

/-! ### 2. Fibonacci roots, rational-angle curves, and countability -/

/-- Express `tildeLambda Θ Φ` in the standard `2 * I * y` parameterization. -/
theorem tildeLambda_eq_two_mul_I_mul (Θ Φ : ℝ) :
    tildeLambda Θ Φ = 2 * Complex.I * ((-(Real.cos (Θ / 2) * Real.cos Φ) : ℝ) : ℂ) := by
  rw [tildeLambda_def]; push_cast; ring

/-- Every `tildeLambda Θ Φ` lies on the purely imaginary segment `2 * I * [-1, 1]`. -/
theorem tildeLambda_mem_Icc (Θ Φ : ℝ) :
    tildeLambda Θ Φ ∈ (fun y : ℝ => 2 * Complex.I * (y : ℂ)) '' Set.Icc (-1) 1 := by
  refine ⟨-(Real.cos (Θ / 2) * Real.cos Φ), abs_le.mp ?_, (tildeLambda_eq_two_mul_I_mul Θ Φ).symm⟩
  rw [abs_neg, abs_mul]
  exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma cos_pi_sub_div {n k : ℕ} (hk : k ≤ n) (hn : n ≠ 0) :
    Real.cos (((n - k : ℕ) : ℝ) * Real.pi / n) = -Real.cos (k * Real.pi / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Nat.cast_sub hk, show ((n : ℝ) - k) * Real.pi / n = Real.pi - k * Real.pi / n by field_simp,
    Real.cos_pi_sub]

/-- Root sets of `Polynomial.fibonacciPoly ℂ n` (`n ≥ 1`) are invariant under negation `z ↦ -z`. -/
private theorem isRoot_fibonacciPoly_neg_iff {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (Polynomial.fibonacciPoly ℂ n).IsRoot (-z) ↔ (Polynomial.fibonacciPoly ℂ n).IsRoot z := by
  suffices h : ∀ w : ℂ, (Polynomial.fibonacciPoly ℂ n).IsRoot w →
      (Polynomial.fibonacciPoly ℂ n).IsRoot (-w) from
    ⟨fun hz => neg_neg z ▸ h (-z) hz, h z⟩
  intro w hw
  rw [Polynomial.isRoot_fibonacciPoly_iff_Ico hn] at hw ⊢
  obtain ⟨k, hk, rfl⟩ := hw
  rw [Finset.mem_Ico] at hk
  refine ⟨n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [cos_pi_sub_div (by omega) (by omega)]; push_cast; ring

/-- `IsStablePoint Θ Φ` is invariant under `Φ ↦ Φ + π`. -/
theorem isStablePoint_add_pi_phi (Θ Φ : ℝ) :
    IsStablePoint Θ (Φ + Real.pi) ↔ IsStablePoint Θ Φ := by
  have hlam : tildeLambda Θ (Φ + Real.pi) = -tildeLambda Θ Φ := by
    rw [tildeLambda_def, tildeLambda_def, Real.cos_add_pi]; push_cast; ring
  rw [isStablePoint_iff, isStablePoint_iff, hlam]
  exact or_congr_left (exists_congr fun N => and_congr_right fun hN =>
    isRoot_fibonacciPoly_neg_iff hN (tildeLambda Θ Φ))

/-- On `Θ ∈ [0, π]`, `IsStablePoint Θ Φ` holds iff `Θ = 0`, `Θ = π`, or `tildeLambda Θ Φ` is a
root of some Fibonacci polynomial `F_n` (`n ≥ 1`). -/
theorem tildeLambda_mem_Icc_roots_iff {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi) (Φ : ℝ) :
    IsStablePoint Θ Φ ↔
      Θ = 0 ∨ Θ = Real.pi ∨
        ∃ n ≥ 1, (Polynomial.fibonacciPoly ℂ n).IsRoot (tildeLambda Θ Φ) := by
  rw [isStablePoint_iff]
  constructor
  · rintro (hroot | hsin)
    · exact Or.inr (Or.inr hroot)
    · refine Or.inl ?_
      by_contra hne
      exact (Real.sin_pos_of_pos_of_lt_pi (half_pos (lt_of_le_of_ne hΘ.1 (Ne.symm hne)))
        (by linarith [hΘ.2, Real.pi_pos])).ne' hsin
  · rintro (rfl | rfl | hroot)
    · exact Or.inr (by simp)
    · exact Or.inl ⟨2, by omega, by simp [tildeLambda_def, Real.cos_pi_div_two]⟩
    · exact Or.inl hroot

private lemma cos_half_abs_lt_one {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) (Φ : ℝ) :
    |Real.cos (Θ / 2) * Real.cos Φ| < 1 := by
  have hpos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], by linarith [hΘ.2]⟩
  have hlt1 : Real.cos (Θ / 2) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hΘ.2, Real.pi_pos])
      (half_pos hΘ.1)
  rw [abs_mul, abs_of_pos hpos]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one Φ) hpos.le).trans_lt (by linarith)

private lemma exists_nat_Ico_cos_eq_cos_rat_pi {r : ℚ} (hlt : |Real.cos (r * Real.pi)| < 1) :
    ∃ n k : ℕ, 1 ≤ k ∧ k < n ∧ Real.cos (r * Real.pi) = Real.cos (k * Real.pi / n) := by
  let j : ℤ := ⌊r / 2⌋
  let s : ℚ := r - 2 * j
  have hs_nonneg : 0 ≤ s := by dsimp [s]; linarith [Int.floor_le (r / 2)]
  have hs_lt2 : s < 2 := by dsimp [s]; linarith [Int.lt_floor_add_one (r / 2)]
  have hcos_s : Real.cos (r * Real.pi) = Real.cos (s * Real.pi) := by
    have hr : (r : ℝ) * Real.pi = (s : ℝ) * Real.pi + j * (2 * Real.pi) := by
      have hrs : (r : ℝ) = (s : ℝ) + 2 * (j : ℝ) := by dsimp [s]; push_cast; ring
      rw [hrs]; ring
    rw [hr, Real.cos_add_int_mul_two_pi]
  have hneq1 : Real.cos (s * Real.pi) ≠ 1 := by rw [← hcos_s]; linarith [abs_lt.mp hlt]
  have hneqm1 : Real.cos (s * Real.pi) ≠ -1 := by rw [← hcos_s]; linarith [abs_lt.mp hlt]
  let t : ℚ := if s ≤ 1 then s else 2 - s
  have ht_pos : 0 < t := by
    by_cases hs1 : s ≤ 1
    · simp only [t, hs1, ↓reduceIte]
      exact lt_of_le_of_ne hs_nonneg fun hs0 => hneq1 (by rw [← hs0]; simp)
    · simp only [t, hs1, ↓reduceIte]; linarith
  have ht_lt1 : t < 1 := by
    by_cases hs1 : s ≤ 1
    · simp only [t, hs1, ↓reduceIte]
      exact lt_of_le_of_ne hs1 fun hs1eq => hneqm1 (by rw [hs1eq]; simp)
    · simp only [t, hs1, ↓reduceIte]; linarith
  have hcos_t : Real.cos (r * Real.pi) = Real.cos (t * Real.pi) := by
    by_cases hs1 : s ≤ 1
    · simp [t, hs1, hcos_s]
    · simp only [t, hs1, ↓reduceIte]; rw [hcos_s]
      rw [show ((2 - s : ℚ) : ℝ) * Real.pi = 2 * Real.pi - (s : ℝ) * Real.pi by push_cast; ring,
        Real.cos_two_pi_sub]
  let k : ℕ := t.num.natAbs
  let n : ℕ := t.den
  have hnum_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
  have hk_lt_n : k < n := by have := Rat.num_lt_denom_iff.mpr ht_lt1; dsimp [k, n]; omega
  have ht_eq : (t : ℝ) = (k : ℝ) / n := by
    rw [Rat.cast_def, ← Int.natAbs_of_nonneg hnum_pos.le, Int.cast_natCast]
  refine ⟨n, k, by dsimp [k]; omega, hk_lt_n, ?_⟩
  rw [hcos_t, ht_eq, div_mul_eq_mul_div]

private lemma rat_two_div_Ioo {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    0 < (((2 : ℚ) * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) ∧
      (((2 : ℚ) * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) < 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  push_cast
  exact ⟨div_pos (mul_pos two_pos hk_pos) hn_pos,
    (div_lt_iff₀ hn_pos).mpr (by linarith [Nat.cast_lt (α := ℝ).mpr hkn])⟩

/-- For `Θ ∈ (0, π)`, `IsStablePoint Θ Φ` holds if and only if
`cos (Θ / 2) * cos Φ = cos (k * π / n)` for integers `1 ≤ k < n`. -/
theorem isStablePoint_Ioo_iff_exists_cos_div {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) (Φ : ℝ) :
    IsStablePoint Θ Φ ↔
      ∃ n k : ℕ, 1 ≤ k ∧ k < n ∧ Real.cos (Θ / 2) * Real.cos Φ = Real.cos (k * Real.pi / n) := by
  have hsin_ne : Real.sin (Θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hΘ.1]) (by linarith [hΘ.2, Real.pi_pos])).ne'
  rw [isStablePoint_iff]; simp only [hsin_ne, or_false]
  constructor
  · rintro ⟨n, hn, hroot⟩
    rw [Polynomial.isRoot_fibonacciPoly_iff_Ico hn, tildeLambda_eq_two_mul_I_mul] at hroot
    obtain ⟨k, hk, heq⟩ := hroot
    rw [Finset.mem_Ico] at hk
    have hre : -(Real.cos (Θ / 2) * Real.cos Φ) = Real.cos (k * Real.pi / n) :=
      Complex.ofReal_injective (mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) heq)
    refine ⟨n, n - k, by omega, by omega, ?_⟩
    rw [cos_pi_sub_div (by omega) (by omega), ← hre, neg_neg]
  · rintro ⟨n, k, hk1, hkn, hcos⟩
    refine ⟨n, by omega, ?_⟩
    rw [Polynomial.isRoot_fibonacciPoly_iff_Ico (by omega), tildeLambda_eq_two_mul_I_mul]
    refine ⟨n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [cos_pi_sub_div (by omega) (by omega), ← hcos]

/-- For `Θ ∈ (0, π)`, `IsStablePoint Θ Φ` holds if and only if
`cos (q * π / 2) = cos (Θ / 2) * cos Φ` for some rational `q ∈ (0, 2)`. -/
theorem isStablePoint_iff_rational_pi_of_Ioo {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) (Φ : ℝ) :
    IsStablePoint Θ Φ ↔
      ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 2 ∧
        Real.cos ((q : ℝ) * Real.pi / 2) = Real.cos (Θ / 2) * Real.cos Φ := by
  rw [isStablePoint_Ioo_iff_exists_cos_div hΘ]
  constructor
  · rintro ⟨n, k, hk1, hkn, hcos⟩
    refine ⟨(2 : ℚ) * (k : ℚ) / (n : ℚ), (rat_two_div_Ioo hk1 hkn).1,
      (rat_two_div_Ioo hk1 hkn).2, ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; rw [show 2 * (k : ℝ) / n * Real.pi / 2 = k * Real.pi / n by field_simp, hcos]
  · rintro ⟨q, -, -, hcos⟩
    have hrew : ((q / 2 : ℚ) : ℝ) * Real.pi = (q : ℝ) * Real.pi / 2 := by push_cast; ring
    have hlt : |Real.cos (((q / 2 : ℚ) : ℝ) * Real.pi)| < 1 := by
      rw [hrew, hcos]; exact cos_half_abs_lt_one hΘ Φ
    obtain ⟨n, k, hk1, hkn, hkeq⟩ := exists_nat_Ico_cos_eq_cos_rat_pi hlt
    exact ⟨n, k, hk1, hkn, by rw [← hcos, ← hrew, hkeq]⟩

/-- Repaired trigonometric curve characterization on `Θ ∈ [0, π]`: `(Θ, Φ)` is stable iff `Θ = 0`,
`Θ = π`, or `cos (δ / 2) = cos (Θ / 2) * cos Φ` for some `δ` with `δ / π ∈ ℚ`. -/
theorem isStablePoint_iff_eq20 {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi) (Φ : ℝ) :
    IsStablePoint Θ Φ ↔
      Θ = 0 ∨ Θ = Real.pi ∨
        ∃ δ : ℝ, (δ / Real.pi) ∈ Set.range ((↑) : ℚ → ℝ) ∧
          Real.cos (δ / 2) = Real.cos (Θ / 2) * Real.cos Φ := by
  by_cases h0 : Θ = 0
  · subst h0; simp only [true_or, iff_true]
    exact ⟨0, 1, (isStablePointOfOrder_iff 1 0 0 Φ).mpr ⟨le_rfl, Or.inr (by simp)⟩⟩
  by_cases hpi : Θ = Real.pi
  · subst hpi; simp only [true_or, or_true, iff_true]
    exact ⟨0, 2, (isStablePointOfOrder_iff 2 Real.pi 0 Φ).mpr
      ⟨by omega, Or.inl (by simp [tildeLambda_def, Real.cos_pi_div_two])⟩⟩
  have hΘ_Ioo : Θ ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne hΘ.1 (Ne.symm h0), lt_of_le_of_ne hΘ.2 hpi⟩
  simp only [h0, hpi, false_or]
  rw [isStablePoint_iff_rational_pi_of_Ioo hΘ_Ioo]
  constructor
  · rintro ⟨q, -, -, hcos⟩
    exact ⟨(q : ℝ) * Real.pi, ⟨q, (mul_div_cancel_right₀ (q : ℝ) Real.pi_ne_zero).symm⟩, hcos⟩
  · rintro ⟨δ, ⟨q, hq⟩, hcos⟩
    have hδ : δ = (q : ℝ) * Real.pi := (div_eq_iff Real.pi_ne_zero).mp hq.symm
    subst hδ
    have hrew : ((q / 2 : ℚ) : ℝ) * Real.pi = (q : ℝ) * Real.pi / 2 := by push_cast; ring
    have hlt : |Real.cos (((q / 2 : ℚ) : ℝ) * Real.pi)| < 1 := by
      rw [hrew, hcos]; exact cos_half_abs_lt_one hΘ_Ioo Φ
    obtain ⟨n, k, hk1, hkn, hkeq⟩ := exists_nat_Ico_cos_eq_cos_rat_pi hlt
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨(2 : ℚ) * (k : ℚ) / (n : ℚ), (rat_two_div_Ioo hk1 hkn).1,
      (rat_two_div_Ioo hk1 hkn).2, ?_⟩
    rw [← hcos, ← hrew, hkeq]; push_cast; congr 1; field_simp

/-- Boundary counterexample showing that the literal rational-angle condition omits stable points
on `Θ = 0`: `(0, arccos (1 / 3))` is stable of order `1`, yet `1 / 3 ≠ cos (δ / 2)` for all `δ`
with `δ / π ∈ ℚ` by Niven's theorem. -/
theorem eq20_counterexample_theta_zero :
    let Θ : ℝ := 0
    let Φ : ℝ := Real.arccos (1 / 3)
    Θ ∈ Set.Icc 0 Real.pi ∧ Φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧
      IsStablePoint Θ Φ ∧
      ¬ ∃ δ : ℝ, (δ / Real.pi) ∈ Set.range ((↑) : ℚ → ℝ) ∧
        Real.cos (δ / 2) = Real.cos (Θ / 2) * Real.cos Φ := by
  intro Θ Φ
  refine ⟨⟨le_rfl, Real.pi_pos.le⟩,
    ⟨by linarith [Real.pi_pos, Real.arccos_nonneg (1 / 3 : ℝ)],
      Real.arccos_le_pi_div_two.mpr (by norm_num)⟩,
    ⟨0, 1, (isStablePointOfOrder_iff 1 Θ 0 Φ).mpr ⟨le_rfl, Or.inr (by simp [Θ])⟩⟩, ?_⟩
  rintro ⟨δ, ⟨q, hq⟩, hcos⟩
  have hδ : δ / 2 = ((q / 2 : ℚ) : ℝ) * Real.pi := by
    rw [(div_eq_iff Real.pi_ne_zero).mp hq.symm]; push_cast; ring
  have hcos_val : Real.cos (δ / 2) = ((1 / 3 : ℚ) : ℝ) := by
    rw [hcos, show Θ / 2 = 0 by simp [Θ], Real.cos_zero, one_mul,
      Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num
  have hniven := niven ⟨q / 2, hδ⟩ ⟨1 / 3, hcos_val⟩
  rw [hcos_val] at hniven
  norm_num at hniven

/-- On `(0, π) × ℝ`, the image `(Θ, Φ) ↦ cos (Θ / 2) * cos Φ` of the stable points is
countable. -/
theorem countable_cos_prod_stable :
    ((fun p : ℝ × ℝ => Real.cos (p.1 / 2) * Real.cos p.2) ''
      {p : ℝ × ℝ | p.1 ∈ Set.Ioo 0 Real.pi ∧ IsStablePoint p.1 p.2}).Countable := by
  have hsub :
      (fun p : ℝ × ℝ => Real.cos (p.1 / 2) * Real.cos p.2) ''
          {p : ℝ × ℝ | p.1 ∈ Set.Ioo 0 Real.pi ∧ IsStablePoint p.1 p.2} ⊆
        Neg.neg ⁻¹'
          {y : ℝ | ∃ n ≥ 1, (Polynomial.fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))} := by
    rintro c ⟨⟨Θ, Φ⟩, ⟨hΘ, hst⟩, rfl⟩
    have hsin : Real.sin (Θ / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hΘ.1]) (by linarith [hΘ.2, Real.pi_pos])).ne'
    rcases (isStablePoint_iff Θ Φ).mp hst with ⟨n, hn, hroot⟩ | h0
    · refine ⟨n, hn, ?_⟩; simpa [tildeLambda_eq_two_mul_I_mul] using hroot
    · exact absurd h0 hsin
  exact (Polynomial.countable_fibonacciPoly_real_root_params.preimage neg_injective).mono hsub

/-! ### 3. Boundary stability, slice countability, and density -/

/-- Points with `Θ = 0` are stable of order `1` for every `Ω` and `Φ`. -/
theorem isStablePointOfOrder_theta_zero (Ω Φ : ℝ) : IsStablePointOfOrder 1 0 Ω Φ :=
  (isStablePointOfOrder_iff 1 0 Ω Φ).mpr ⟨le_rfl, Or.inr (by simp)⟩

/-- Points with `Θ = 0` are stable for every `Φ`. -/
theorem isStablePoint_of_theta_zero (Φ : ℝ) : IsStablePoint 0 Φ :=
  ⟨0, 1, isStablePointOfOrder_theta_zero 0 Φ⟩

/-- Points with `Θ = π` are stable of order `2` for every `Ω` and `Φ`. -/
theorem isStablePointOfOrder_theta_pi (Ω Φ : ℝ) : IsStablePointOfOrder 2 Real.pi Ω Φ :=
  (isStablePointOfOrder_iff 2 Real.pi Ω Φ).mpr
    ⟨by omega, Or.inl (by simp [tildeLambda_def, Real.cos_pi_div_two])⟩

/-- Points with `Θ = π` are stable for every `Φ`. -/
theorem isStablePoint_of_theta_pi (Φ : ℝ) : IsStablePoint Real.pi Φ :=
  ⟨0, 2, isStablePointOfOrder_theta_pi 0 Φ⟩

/-- Points with `Φ = π / 2` are stable of order `2` for every `Θ` and `Ω`. -/
theorem isStablePointOfOrder_phi_pi_div_two (Θ Ω : ℝ) :
    IsStablePointOfOrder 2 Θ Ω (Real.pi / 2) :=
  (isStablePointOfOrder_iff 2 Θ Ω (Real.pi / 2)).mpr
    ⟨by omega, Or.inl (by simp [tildeLambda_def, Real.cos_pi_div_two])⟩

/-- Points with `Φ = π / 2` are stable for every `Θ`. -/
theorem isStablePoint_of_phi_pi_div_two (Θ : ℝ) : IsStablePoint Θ (Real.pi / 2) :=
  ⟨0, 2, isStablePointOfOrder_phi_pi_div_two Θ 0⟩

/-- Points with `Φ = -π / 2` are stable of order `2` for every `Θ` and `Ω`. -/
theorem isStablePointOfOrder_phi_neg_pi_div_two (Θ Ω : ℝ) :
    IsStablePointOfOrder 2 Θ Ω (-Real.pi / 2) := by
  have hcos : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  exact (isStablePointOfOrder_iff 2 Θ Ω (-Real.pi / 2)).mpr
    ⟨by omega, Or.inl (by simp [tildeLambda_def, hcos])⟩

/-- Points with `Φ = -π / 2` are stable for every `Θ`. -/
theorem isStablePoint_of_phi_neg_pi_div_two (Θ : ℝ) : IsStablePoint Θ (-Real.pi / 2) :=
  ⟨0, 2, isStablePointOfOrder_phi_neg_pi_div_two Θ 0⟩

private lemma countable_cos_preimage (y : ℝ) : ({x : ℝ | Real.cos x = y}).Countable := by
  by_cases hy : |y| ≤ 1
  · have hle := abs_le.mp hy
    have hsub : {x : ℝ | Real.cos x = y} ⊆
        ⋃ k : ℤ, ({2 * (k : ℝ) * Real.pi + Real.arccos y,
          2 * (k : ℝ) * Real.pi - Real.arccos y} : Set ℝ) := by
      intro x hx
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp ((Real.cos_arccos hle.1 hle.2).trans hx.symm)
      · exact Set.mem_iUnion.mpr ⟨k, Or.inl hk⟩
      · exact Set.mem_iUnion.mpr ⟨k, Or.inr hk⟩
    exact (Set.countable_iUnion fun k => Set.Finite.countable (by simp)).mono hsub
  · have hemp : {x : ℝ | Real.cos x = y} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hy (hx ▸ Real.abs_cos_le_one x)
    rw [hemp]; exact Set.countable_empty

private lemma countable_sin_half_eq_zero : ({Θ : ℝ | Real.sin (Θ / 2) = 0}).Countable := by
  have hsub : {Θ : ℝ | Real.sin (Θ / 2) = 0} ⊆
      ⋃ k : ℤ, ({2 * (k : ℝ) * Real.pi} : Set ℝ) := by
    intro Θ hΘ
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hΘ
    exact Set.mem_iUnion.mpr ⟨k, by simp only [Set.mem_singleton_iff]; linarith⟩
  exact (Set.countable_iUnion fun k => Set.countable_singleton _).mono hsub

private lemma countable_cos_mul_eq_root_param {c : ℝ} (hc : c ≠ 0) :
    ({x : ℝ | ∃ n ≥ 1,
      (Polynomial.fibonacciPoly ℂ n).IsRoot
        (2 * Complex.I * (-(c * Real.cos x) : ℝ))}).Countable := by
  let R : Set ℝ :=
    {y : ℝ | ∃ n ≥ 1, (Polynomial.fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))}
  have hsub :
      {x : ℝ | ∃ n ≥ 1,
        (Polynomial.fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (-(c * Real.cos x) : ℝ))} ⊆
        ⋃ y ∈ R, {x : ℝ | Real.cos x = (-y) / c} := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨-(c * Real.cos x), hx, ?_⟩
    simp only [Set.mem_ofPred_eq, neg_neg]
    exact (mul_div_cancel_left₀ (Real.cos x) hc).symm
  exact (Polynomial.countable_fibonacciPoly_real_root_params.biUnion fun y _ =>
    countable_cos_preimage ((-y) / c)).mono hsub

/-- For any `Θ` with `sin (Θ / 2) ≠ 0` and `cos (Θ / 2) ≠ 0`, `{Φ : ℝ | IsStablePoint Θ Φ}` is
countable. -/
theorem countable_stableSlice_phi_of_ne_zero {Θ : ℝ}
    (hsin : Real.sin (Θ / 2) ≠ 0) (hcos : Real.cos (Θ / 2) ≠ 0) :
    ({Φ : ℝ | IsStablePoint Θ Φ}).Countable := by
  have heq : {Φ : ℝ | IsStablePoint Θ Φ} =
      {Φ : ℝ | ∃ n ≥ 1,
        (Polynomial.fibonacciPoly ℂ n).IsRoot
          (2 * Complex.I * (-(Real.cos (Θ / 2) * Real.cos Φ) : ℝ))} := by
    ext Φ
    simp only [Set.mem_ofPred_eq, isStablePoint_iff, hsin, or_false,
      ← tildeLambda_eq_two_mul_I_mul]
  rw [heq]; exact countable_cos_mul_eq_root_param hcos

/-- For `Θ ∈ (0, π)`, the full real slice `{Φ : ℝ | IsStablePoint Θ Φ}` is countable. -/
theorem countable_stableSlice_phi_real {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) :
    ({Φ : ℝ | IsStablePoint Θ Φ}).Countable :=
  countable_stableSlice_phi_of_ne_zero
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hΘ.1]) (by linarith [hΘ.2, Real.pi_pos])).ne'
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], by linarith [hΘ.2]⟩).ne'

/-- For `Θ ∈ (0, π)`, the stable `Φ`-slice in `[-π / 2, π / 2]` is countable. -/
theorem countable_stableSlice_phi {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) :
    ({Φ : ℝ | Φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧ IsStablePoint Θ Φ}).Countable :=
  (countable_stableSlice_phi_real hΘ).mono fun _ h => h.2

private lemma exists_arccos_div_root_param (c x₀ η : ℝ) (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (hx₀ : x₀ ∈ Set.Ioo 0 (Real.pi / 2)) (hη : 0 < η) :
    ∃ α ∈ Set.Ioo 0 (Real.pi / 2),
      (∃ n ≥ 1, (Polynomial.fibonacciPoly ℂ n).IsRoot
        (2 * Complex.I * ((-(c * Real.cos α) : ℝ) : ℂ))) ∧ |α - x₀| < η := by
  have hx₀_cos_pos : 0 < Real.cos x₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx₀.1, Real.pi_pos], hx₀.2⟩
  have hx₀_cos_lt1 : Real.cos x₀ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hx₀.2, Real.pi_pos]) hx₀.1
  set r₀ : ℝ := c * Real.cos x₀
  have hr₀_pos : 0 < r₀ := mul_pos hc_pos hx₀_cos_pos
  have hr₀_lt_c : r₀ < c := (mul_lt_mul_of_pos_left hx₀_cos_lt1 hc_pos).trans_eq (mul_one c)
  have hcont : ContinuousAt (fun r : ℝ => Real.arccos (r / c)) r₀ :=
    Real.continuous_arccos.continuousAt.comp (continuousAt_id.div_const c)
  have hval : Real.arccos (r₀ / c) = x₀ := by
    rw [show r₀ / c = Real.cos x₀ by dsimp [r₀]; exact mul_div_cancel_left₀ _ hc_pos.ne']
    exact Real.arccos_cos hx₀.1.le (by linarith [hx₀.2, Real.pi_pos])
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont η hη
  set δ : ℝ := min δ₁ (min r₀ (c - r₀))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hr₀_pos (sub_pos.mpr hr₀_lt_c))
  obtain ⟨y, ⟨n, hn, hy_root⟩, hy_dist⟩ :=
    Metric.mem_closure_iff.mp (Polynomial.Icc_subset_closure_fibonacciPoly_real_root_params
      (show (-r₀) ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)) δ hδ_pos
  set r : ℝ := -y
  have hr_dist : |r - r₀| < δ := by
    rwa [show |r - r₀| = dist (-r₀) y by rw [Real.dist_eq]; congr 1; dsimp [r]; ring]
  have hr_pos : 0 < r := by
    have hlt := hr_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith [abs_lt.mp hlt]
  have hr_lt_c : r < c := by
    have hlt := hr_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith [abs_lt.mp hlt]
  set α : ℝ := Real.arccos (r / c)
  refine ⟨α, ⟨Real.arccos_pos.mpr ((div_lt_one hc_pos).mpr hr_lt_c),
    Real.arccos_lt_pi_div_two.mpr (div_pos hr_pos hc_pos)⟩, ⟨n, hn, ?_⟩, ?_⟩
  · have hcosα : Real.cos α = r / c :=
      Real.cos_arccos (by linarith [div_pos hr_pos hc_pos]) ((div_lt_one hc_pos).mpr hr_lt_c).le
    have hcprod : -(c * Real.cos α) = y := by
      rw [hcosα, mul_div_cancel₀ _ hc_pos.ne']; dsimp [r]; ring
    simpa [hcprod] using hy_root
  · have hres := hδ₁ (show dist r r₀ < δ₁ by
      rw [Real.dist_eq]; exact hr_dist.trans_le (min_le_left _ _))
    rwa [Real.dist_eq, hval] at hres

/-- For `Θ ∈ (0, π)`, `[-π / 2, π / 2]` lies in the closure of its stable `Φ`-slice. -/
theorem Icc_subset_closure_stableSlice_phi {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) :
    Set.Icc (-Real.pi / 2) (Real.pi / 2) ⊆
      closure {Φ : ℝ | Φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧ IsStablePoint Θ Φ} := by
  have hc_pos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], by linarith [hΘ.2]⟩
  have hc_le1 : Real.cos (Θ / 2) ≤ 1 := Real.cos_le_one _
  intro φ hφ; rw [Metric.mem_closure_iff]; intro ε hε
  by_cases hpi2 : φ = Real.pi / 2
  · subst hpi2; exact ⟨Real.pi / 2, ⟨hφ, isStablePoint_of_phi_pi_div_two Θ⟩, by simpa using hε⟩
  by_cases hnpi2 : φ = -Real.pi / 2
  · subst hnpi2
    exact ⟨-Real.pi / 2, ⟨hφ, isStablePoint_of_phi_neg_pi_div_two Θ⟩, by simpa using hε⟩
  have hφ_Ioo : φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨lt_of_le_of_ne hφ.1 (Ne.symm hnpi2), lt_of_le_of_ne hφ.2 hpi2⟩
  by_cases hpos : 0 < φ
  · obtain ⟨Φ, hΦ_Ioo, ⟨n, hn, hroot⟩, hdist⟩ :=
      exists_arccos_div_root_param _ φ ε hc_pos hc_le1 ⟨hpos, hφ_Ioo.2⟩ hε
    refine ⟨Φ, ⟨⟨by linarith [hΦ_Ioo.1, Real.pi_pos], hΦ_Ioo.2.le⟩,
      (isStablePoint_iff Θ Φ).mpr (Or.inl ⟨n, hn, by rwa [tildeLambda_eq_two_mul_I_mul]⟩)⟩, ?_⟩
    rwa [Real.dist_eq, abs_sub_comm]
  · by_cases hneg : φ < 0
    · obtain ⟨Φ, hΦ_Ioo, ⟨n, hn, hroot⟩, hdist⟩ :=
        exists_arccos_div_root_param _ (-φ) ε hc_pos hc_le1
          ⟨neg_pos.mpr hneg, by linarith [hφ_Ioo.1]⟩ hε
      have hst : IsStablePoint Θ (-Φ) := (isStablePoint_neg_phi Θ Φ).mpr
        ((isStablePoint_iff Θ Φ).mpr (Or.inl ⟨n, hn, by rwa [tildeLambda_eq_two_mul_I_mul]⟩))
      refine ⟨-Φ, ⟨⟨by linarith [hΦ_Ioo.2], by linarith [hΦ_Ioo.1, Real.pi_pos]⟩, hst⟩, ?_⟩
      rwa [Real.dist_eq, abs_sub_comm, show -Φ - φ = -(Φ - -φ) by ring, abs_neg]
    · have hφ0 : φ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hφ0
      let ψ : ℝ := min (ε / 2) (Real.pi / 4)
      have hψ_pos : 0 < ψ := lt_min (half_pos hε) (by positivity)
      have hψ_lt : ψ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
      obtain ⟨Φ, hΦ_Ioo, ⟨n, hn, hroot⟩, hdist⟩ :=
        exists_arccos_div_root_param _ ψ (ε / 2) hc_pos hc_le1 ⟨hψ_pos, hψ_lt⟩ (half_pos hε)
      refine ⟨Φ, ⟨⟨by linarith [hΦ_Ioo.1, Real.pi_pos], hΦ_Ioo.2.le⟩,
        (isStablePoint_iff Θ Φ).mpr (Or.inl ⟨n, hn, by rwa [tildeLambda_eq_two_mul_I_mul]⟩)⟩, ?_⟩
      rw [Real.dist_eq, zero_sub, abs_neg]
      calc |Φ| = |(Φ - ψ) + ψ| := by ring_nf
        _ ≤ |Φ - ψ| + |ψ| := abs_add_le _ _
        _ = |Φ - ψ| + ψ := by rw [abs_of_pos hψ_pos]
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hdist (min_le_left _ _)
        _ = ε := add_halves ε

/-- For `Θ ∈ (0, π)`, `{Φ ∈ [-π / 2, π / 2] | IsStablePoint Θ Φ}` is dense in
`[-π / 2, π / 2]`. -/
theorem dense_stableSlice_phi {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) :
    Dense {Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) | IsStablePoint Θ Φ} := by
  rw [Metric.dense_iff]
  intro Φ ε hε
  obtain ⟨r, ⟨hr_Icc, hr_st⟩, hr_dist⟩ :=
    Metric.mem_closure_iff.mp (Icc_subset_closure_stableSlice_phi hΘ Φ.2) ε hε
  exact ⟨⟨r, hr_Icc⟩, by rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]; exact hr_dist, hr_st⟩

private lemma Icc_subset_closure_sdiff_of_countable {a b : ℝ} (hab : a < b) {S : Set ℝ}
    (hS : S.Countable) : Set.Icc a b ⊆ closure (Set.Icc a b \ S) := by
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  have hlu : max a (x - ε) < min b (x + ε) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hnonempty : (Set.Ioo (max a (x - ε)) (min b (x + ε)) \ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (Cardinal.Real.Ioo_countable_iff.not.mpr (not_le_of_gt hlu)) (hS.mono hemp)
  obtain ⟨y, hy_Ioo, hy_not⟩ := hnonempty
  refine ⟨y, ⟨⟨(le_max_left a _).trans hy_Ioo.1.le, (hy_Ioo.2.le).trans (min_le_left b _)⟩,
    hy_not⟩, ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_lt]
  exact ⟨by linarith [le_max_right a (x - ε), hy_Ioo.1],
    by linarith [min_le_right b (x + ε), hy_Ioo.2]⟩

/-- For `Θ ∈ (0, π)`, `[-π / 2, π / 2]` lies in the closure of its unstable `Φ`-slice. -/
theorem Icc_subset_closure_unstableSlice_phi {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) :
    Set.Icc (-Real.pi / 2) (Real.pi / 2) ⊆
      closure {Φ : ℝ | Φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧ IsUnstablePoint Θ Φ} := by
  have heq :
      {Φ : ℝ | Φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧ IsUnstablePoint Θ Φ} =
        Set.Icc (-Real.pi / 2) (Real.pi / 2) \
          {Φ : ℝ | Φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧ IsStablePoint Θ Φ} := by
    ext Φ; simp only [IsUnstablePoint, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact Icc_subset_closure_sdiff_of_countable (by linarith [Real.pi_pos])
    (countable_stableSlice_phi hΘ)

/-- For `Θ ∈ (0, π)`, `{Φ ∈ [-π / 2, π / 2] | IsUnstablePoint Θ Φ}` is dense in
`[-π / 2, π / 2]`. -/
theorem dense_unstableSlice_phi {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) :
    Dense {Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) | IsUnstablePoint Θ Φ} := by
  rw [Metric.dense_iff]
  intro Φ ε hε
  obtain ⟨r, ⟨hr_Icc, hr_ust⟩, hr_dist⟩ :=
    Metric.mem_closure_iff.mp (Icc_subset_closure_unstableSlice_phi hΘ Φ.2) ε hε
  exact ⟨⟨r, hr_Icc⟩, by rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]; exact hr_dist, hr_ust⟩

/-- For `Φ ∈ (-π / 2, π / 2)`, `{Θ : ℝ | IsStablePoint Θ Φ}` is countable. -/
theorem countable_stableSlice_theta_real {Φ : ℝ} (hΦ : Φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ({Θ : ℝ | IsStablePoint Θ Φ}).Countable := by
  have hcos_ne : Real.cos Φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hΦ.1], hΦ.2⟩).ne'
  have hroot_cnt :
      ({Θ : ℝ | ∃ n ≥ 1,
        (Polynomial.fibonacciPoly ℂ n).IsRoot
          (2 * Complex.I * (-(Real.cos Φ * Real.cos (Θ / 2)) : ℝ))}).Countable := by
    refine ((countable_cos_mul_eq_root_param hcos_ne).image (fun u : ℝ => 2 * u)).mono ?_
    intro Θ hΘ
    exact ⟨Θ / 2, hΘ, by ring⟩
  have hsub : {Θ : ℝ | IsStablePoint Θ Φ} ⊆
      {Θ : ℝ | ∃ n ≥ 1,
        (Polynomial.fibonacciPoly ℂ n).IsRoot
          (2 * Complex.I * (-(Real.cos Φ * Real.cos (Θ / 2)) : ℝ))} ∪
      {Θ : ℝ | Real.sin (Θ / 2) = 0} := by
    intro Θ hΘ
    rcases (isStablePoint_iff Θ Φ).mp hΘ with ⟨n, hn, hroot⟩ | hsin
    · left; refine ⟨n, hn, ?_⟩
      rwa [tildeLambda_eq_two_mul_I_mul, mul_comm (Real.cos (Θ / 2)) (Real.cos Φ)] at hroot
    · exact Or.inr hsin
  exact (hroot_cnt.union countable_sin_half_eq_zero).mono hsub

/-- For `Φ ∈ (-π / 2, π / 2)`, the stable `Θ`-slice in `[0, π]` is countable. -/
theorem countable_stableSlice_theta {Φ : ℝ} (hΦ : Φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ({Θ : ℝ | Θ ∈ Set.Icc 0 Real.pi ∧ IsStablePoint Θ Φ}).Countable :=
  (countable_stableSlice_theta_real hΦ).mono fun _ h => h.2

/-- For `Φ ∈ (-π / 2, π / 2)`, `[0, π]` lies in the closure of its stable `Θ`-slice. -/
theorem Icc_subset_closure_stableSlice_theta {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Set.Icc 0 Real.pi ⊆ closure {Θ : ℝ | Θ ∈ Set.Icc 0 Real.pi ∧ IsStablePoint Θ Φ} := by
  have hc_pos : 0 < Real.cos Φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hΦ.1], hΦ.2⟩
  intro θ hθ; rw [Metric.mem_closure_iff]; intro ε hε
  by_cases h0 : θ = 0
  · subst h0; exact ⟨0, ⟨hθ, isStablePoint_of_theta_zero Φ⟩, by simpa using hε⟩
  by_cases hpi : θ = Real.pi
  · subst hpi; exact ⟨Real.pi, ⟨hθ, isStablePoint_of_theta_pi Φ⟩, by simpa using hε⟩
  have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne hθ.1 (Ne.symm h0), lt_of_le_of_ne hθ.2 hpi⟩
  obtain ⟨α, hα_Ioo, ⟨n, hn, hroot⟩, hdist⟩ :=
    exists_arccos_div_root_param (Real.cos Φ) (θ / 2) (ε / 2) hc_pos (Real.cos_le_one Φ)
      ⟨by linarith [hθ_Ioo.1], by linarith [hθ_Ioo.2]⟩ (half_pos hε)
  refine ⟨2 * α, ⟨⟨by linarith [hα_Ioo.1], by linarith [hα_Ioo.2]⟩, ?_⟩, ?_⟩
  · refine (isStablePoint_iff (2 * α) Φ).mpr (Or.inl ⟨n, hn, ?_⟩)
    rwa [tildeLambda_eq_two_mul_I_mul, show (2 * α) / 2 = α by ring, mul_comm (Real.cos α)]
  · rw [Real.dist_eq, abs_sub_comm, show 2 * α - θ = 2 * (α - θ / 2) by ring, abs_mul,
      abs_of_pos two_pos]
    linarith

/-- For `Φ ∈ (-π / 2, π / 2)`, `{Θ ∈ [0, π] | IsStablePoint Θ Φ}` is dense in `[0, π]`. -/
theorem dense_stableSlice_theta {Φ : ℝ} (hΦ : Φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Dense {Θ : Set.Icc 0 Real.pi | IsStablePoint Θ Φ} := by
  rw [Metric.dense_iff]
  intro Θ ε hε
  obtain ⟨r, ⟨hr_Icc, hr_st⟩, hr_dist⟩ :=
    Metric.mem_closure_iff.mp (Icc_subset_closure_stableSlice_theta hΦ Θ.2) ε hε
  exact ⟨⟨r, hr_Icc⟩, by rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]; exact hr_dist, hr_st⟩

/-- For `Φ ∈ (-π / 2, π / 2)`, `[0, π]` lies in the closure of its unstable `Θ`-slice. -/
theorem Icc_subset_closure_unstableSlice_theta {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Set.Icc 0 Real.pi ⊆ closure {Θ : ℝ | Θ ∈ Set.Icc 0 Real.pi ∧ IsUnstablePoint Θ Φ} := by
  have heq :
      {Θ : ℝ | Θ ∈ Set.Icc 0 Real.pi ∧ IsUnstablePoint Θ Φ} =
        Set.Icc 0 Real.pi \ {Θ : ℝ | Θ ∈ Set.Icc 0 Real.pi ∧ IsStablePoint Θ Φ} := by
    ext Θ; simp only [IsUnstablePoint, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact Icc_subset_closure_sdiff_of_countable Real.pi_pos (countable_stableSlice_theta hΦ)

/-- For `Φ ∈ (-π / 2, π / 2)`, `{Θ ∈ [0, π] | IsUnstablePoint Θ Φ}` is dense in `[0, π]`. -/
theorem dense_unstableSlice_theta {Φ : ℝ} (hΦ : Φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Dense {Θ : Set.Icc 0 Real.pi | IsUnstablePoint Θ Φ} := by
  rw [Metric.dense_iff]
  intro Θ ε hε
  obtain ⟨r, ⟨hr_Icc, hr_ust⟩, hr_dist⟩ :=
    Metric.mem_closure_iff.mp (Icc_subset_closure_unstableSlice_theta hΦ Θ.2) ε hε
  exact ⟨⟨r, hr_Icc⟩, by rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]; exact hr_dist, hr_ust⟩

/-! ### 4. Lebesgue measure zero in 1D, 2D, and 3D and `SU(2)` Haar measure zero -/

/-- `stableSet2D` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_stableSet2D : MeasurableSet stableSet2D := by
  have heq :
      stableSet2D =
        (⋃ n : ℕ, {p : ℝ × ℝ |
          (Polynomial.fibonacciPoly ℂ (n + 1)).eval (tildeLambda p.1 p.2) = 0}) ∪
          {p : ℝ × ℝ | Real.sin (p.1 / 2) = 0} := by
    ext p
    simp only [mem_stableSet2D_iff, isStablePoint_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    constructor
    · rintro (⟨n, hn, h⟩ | h)
      · cases n with
        | zero => omega
        | succ m => exact Or.inl ⟨m, h⟩
      · exact Or.inr h
    · rintro (⟨m, h⟩ | h)
      · exact Or.inl ⟨m + 1, Nat.succ_pos m, h⟩
      · exact Or.inr h
  rw [heq]
  refine (MeasurableSet.iUnion fun n => ?_).union
    (isClosed_eq (by fun_prop : Continuous fun p : ℝ × ℝ => Real.sin (p.1 / 2))
      continuous_zero).measurableSet
  have hcont : Continuous fun p : ℝ × ℝ =>
      (Polynomial.fibonacciPoly ℂ (n + 1)).eval (tildeLambda p.1 p.2) := by
    refine (Polynomial.continuous_eval₂ _ _).comp ?_
    change Continuous fun p : ℝ × ℝ => -2 * Complex.I * Real.cos (p.1 / 2) * Real.cos p.2
    fun_prop
  exact (isClosed_eq hcont continuous_zero).measurableSet

theorem measurableSet_unstableSet2D : MeasurableSet unstableSet2D := measurableSet_stableSet2D.compl

/-- `stableSet3D` is Borel measurable in `ℝ × ℝ × ℝ`. -/
theorem measurableSet_stableSet3D : MeasurableSet stableSet3D := by
  have hpre : stableSet3D = (fun p : ℝ × ℝ × ℝ => (p.1, p.2.2)) ⁻¹' stableSet2D := by ext p; simp
  rw [hpre]
  exact measurableSet_stableSet2D.preimage (continuous_fst.prodMk continuous_snd.snd).measurable

theorem measurableSet_unstableSet3D : MeasurableSet unstableSet3D := measurableSet_stableSet3D.compl

/-- The 1D reduced phase domain `[-π / 2, π / 2]`. -/
noncomputable def phaseDomain1D : Set ℝ := Set.Icc (-Real.pi / 2) (Real.pi / 2)

theorem phaseDomain1D_def : phaseDomain1D = Set.Icc (-Real.pi / 2) (Real.pi / 2) := rfl

/-- Normalized Lebesgue probability measure on `[-π / 2, π / 2]`. -/
noncomputable def phaseMeasure1D : Measure ℝ :=
  (1 / ENNReal.ofReal Real.pi) • volume.restrict phaseDomain1D

theorem phaseMeasure1D_def :
    phaseMeasure1D = (1 / ENNReal.ofReal Real.pi) • volume.restrict phaseDomain1D := rfl

instance isProbabilityMeasure_phaseMeasure1D : IsProbabilityMeasure phaseMeasure1D where
  measure_univ := by
    rw [phaseMeasure1D_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      phaseDomain1D_def, Real.volume_Icc, show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring,
      one_div]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos) ENNReal.ofReal_ne_top

theorem unstableSlice_phi_eq_empty {Θ : ℝ} (hΘ : Θ ∈ ({0, Real.pi} : Set ℝ)) :
    {Φ : ℝ | IsUnstablePoint Θ Φ} = ∅ := by
  ext Φ; simp only [Set.mem_ofPred_eq, IsUnstablePoint, Set.mem_empty_iff_false, iff_false, not_not]
  rcases hΘ with rfl | rfl
  · exact isStablePoint_of_theta_zero Φ
  · exact isStablePoint_of_theta_pi Φ

theorem stableSlice_phi_eq_univ {Θ : ℝ} (hΘ : Θ ∈ ({0, Real.pi} : Set ℝ)) :
    {Φ : ℝ | IsStablePoint Θ Φ} = Set.univ := by
  ext Φ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rcases hΘ with rfl | rfl
  · exact isStablePoint_of_theta_zero Φ
  · exact isStablePoint_of_theta_pi Φ

/-- In 1D (`Θ ∈ {0, π}`), the unstable `Φ`-slice has normalized Lebesgue measure `0`. -/
theorem phaseMeasure1D_unstableSlice {Θ : ℝ} (hΘ : Θ ∈ ({0, Real.pi} : Set ℝ)) :
    phaseMeasure1D {Φ : ℝ | IsUnstablePoint Θ Φ} = 0 := by
  rw [unstableSlice_phi_eq_empty hΘ, measure_empty]

/-- In 1D (`Θ ∈ {0, π}`), the stable `Φ`-slice has normalized Lebesgue measure `1`. -/
theorem phaseMeasure1D_stableSlice {Θ : ℝ} (hΘ : Θ ∈ ({0, Real.pi} : Set ℝ)) :
    phaseMeasure1D {Φ : ℝ | IsStablePoint Θ Φ} = 1 := by
  rw [stableSlice_phi_eq_univ hΘ, measure_univ]

/-- The 2D reduced phase domain `[0, π] × [-π / 2, π / 2]`. -/
noncomputable def phaseDomain2D : Set (ℝ × ℝ) :=
  Set.Icc 0 Real.pi ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2)

theorem phaseDomain2D_def :
    phaseDomain2D = Set.Icc 0 Real.pi ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2) := rfl

/-- Normalized Lebesgue probability measure on `[0, π] × [-π / 2, π / 2]`. -/
noncomputable def phaseMeasure2D : Measure (ℝ × ℝ) :=
  (1 / ENNReal.ofReal (Real.pi ^ 2)) • volume.restrict phaseDomain2D

theorem phaseMeasure2D_def :
    phaseMeasure2D = (1 / ENNReal.ofReal (Real.pi ^ 2)) • volume.restrict phaseDomain2D := rfl

instance isProbabilityMeasure_phaseMeasure2D : IsProbabilityMeasure phaseMeasure2D where
  measure_univ := by
    rw [phaseMeasure2D_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      phaseDomain2D_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, sub_zero, show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring,
      ← ENNReal.ofReal_mul Real.pi_pos.le, ← sq, one_div]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos Real.pi_pos))
      ENNReal.ofReal_ne_top

private lemma ae_sin_cos_half_ne_zero :
    ∀ᵐ Θ ∂(volume : Measure ℝ), Real.sin (Θ / 2) ≠ 0 ∧ Real.cos (Θ / 2) ≠ 0 := by
  have hcos_cnt : ({Θ : ℝ | Real.cos (Θ / 2) = 0}).Countable := by
    refine ((countable_cos_preimage 0).image (fun u : ℝ => 2 * u)).mono ?_
    intro Θ (hΘ : Real.cos (Θ / 2) = 0)
    exact ⟨Θ / 2, hΘ, by ring⟩
  have hbad_null : (volume : Measure ℝ) {Θ : ℝ | Real.sin (Θ / 2) = 0 ∨ Real.cos (Θ / 2) = 0} = 0 :=
    (countable_sin_half_eq_zero.union hcos_cnt).measure_zero _
  filter_upwards [compl_mem_ae_iff.mpr hbad_null] with Θ hΘ
  have hnot : ¬ (Real.sin (Θ / 2) = 0 ∨ Real.cos (Θ / 2) = 0) := hΘ
  push Not at hnot
  exact hnot

/-- `stableSet2D` has full 2D Lebesgue measure `0` on `ℝ × ℝ`. -/
theorem volume_stableSet2D : (volume : Measure (ℝ × ℝ)) stableSet2D = 0 := by
  rw [Measure.volume_eq_prod, Measure.measure_prod_null measurableSet_stableSet2D]
  filter_upwards [ae_sin_cos_half_ne_zero] with Θ hΘ
  exact (countable_stableSlice_phi_of_ne_zero hΘ.1 hΘ.2).measure_zero _

theorem volume_stableSet2D_inter_phaseDomain2D :
    (volume : Measure (ℝ × ℝ)) (stableSet2D ∩ phaseDomain2D) = 0 :=
  measure_mono_null Set.inter_subset_left volume_stableSet2D

/-- `stableSet2D` has normalized 2D Lebesgue measure `0`. -/
theorem phaseMeasure2D_stableSet2D : phaseMeasure2D stableSet2D = 0 := by
  rw [phaseMeasure2D_def, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_stableSet2D,
    volume_stableSet2D_inter_phaseDomain2D, mul_zero]

/-- `unstableSet2D` has normalized 2D Lebesgue measure `1`. -/
theorem phaseMeasure2D_unstableSet2D : phaseMeasure2D unstableSet2D = 1 := by
  rw [unstableSet2D_eq_compl, measure_compl measurableSet_stableSet2D (measure_ne_top _ _),
    phaseMeasure2D_stableSet2D, tsub_zero, measure_univ]

/-- The 3D phase domain `[0, π] × [0, 2π] × [-π / 2, π / 2]` in coordinates `(Θ, Ω, Φ)`. -/
noncomputable def phaseDomain3D : Set (ℝ × ℝ × ℝ) :=
  Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2)

theorem phaseDomain3D_def :
    phaseDomain3D =
      Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2) := rfl

/-- Normalized Lebesgue probability measure on the 3D phase domain. -/
noncomputable def phaseMeasure3D : Measure (ℝ × ℝ × ℝ) :=
  (1 / ENNReal.ofReal (2 * Real.pi ^ 3)) • volume.restrict phaseDomain3D

theorem phaseMeasure3D_def :
    phaseMeasure3D = (1 / ENNReal.ofReal (2 * Real.pi ^ 3)) • volume.restrict phaseDomain3D := rfl

instance isProbabilityMeasure_phaseMeasure3D : IsProbabilityMeasure phaseMeasure3D where
  measure_univ := by
    rw [phaseMeasure3D_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      phaseDomain3D_def, Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.prod_prod,
      Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      Real.volume_Icc, sub_zero, sub_zero, show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring,
      ← ENNReal.ofReal_mul (mul_nonneg two_pos.le Real.pi_pos.le),
      ← ENNReal.ofReal_mul Real.pi_pos.le,
      show Real.pi * (2 * Real.pi * Real.pi) = 2 * Real.pi ^ 3 by ring, one_div]
    exact ENNReal.inv_mul_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos two_pos (pow_pos Real.pi_pos 3)))
      ENNReal.ofReal_ne_top

/-- `stableSet3D` has full 3D Lebesgue measure `0` on `ℝ × ℝ × ℝ`. -/
theorem volume_stableSet3D : (volume : Measure (ℝ × ℝ × ℝ)) stableSet3D = 0 := by
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.measure_prod_null measurableSet_stableSet3D]
  filter_upwards [ae_sin_cos_half_ne_zero] with Θ hΘ
  have hpre : Prod.mk Θ ⁻¹' stableSet3D = Set.univ ×ˢ {Φ : ℝ | IsStablePoint Θ Φ} := by
    ext q; simp [stableSet3D]
  rw [hpre, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
    (countable_stableSlice_phi_of_ne_zero hΘ.1 hΘ.2).measure_zero _, mul_zero]
  rfl

theorem volume_stableSet3D_inter_phaseDomain3D :
    (volume : Measure (ℝ × ℝ × ℝ)) (stableSet3D ∩ phaseDomain3D) = 0 :=
  measure_mono_null Set.inter_subset_left volume_stableSet3D

/-- `stableSet3D` has normalized 3D Lebesgue measure `0`. -/
theorem phaseMeasure3D_stableSet3D : phaseMeasure3D stableSet3D = 0 := by
  rw [phaseMeasure3D_def, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_stableSet3D,
    volume_stableSet3D_inter_phaseDomain3D, mul_zero]

/-- `unstableSet3D` has normalized 3D Lebesgue measure `1`. -/
theorem phaseMeasure3D_unstableSet3D : phaseMeasure3D unstableSet3D = 1 := by
  rw [unstableSet3D_eq_compl, measure_compl measurableSet_stableSet3D (measure_ne_top _ _),
    phaseMeasure3D_stableSet3D, tsub_zero, measure_univ]

/-- Any weighted measure `phaseMeasure3D.withDensity g` assigns measure `0` to `stableSet3D`;
in particular, the Haar-weighted density `2 |sin (2 Θ)|` vanishes on `stableSet3D`. -/
theorem phaseMeasure3D_withDensity_sin_two_theta_stableSet3D :
    (phaseMeasure3D.withDensity (fun p => ENNReal.ofReal (2 * |Real.sin (2 * p.1)|)))
      stableSet3D = 0 :=
  withDensity_absolutelyContinuous phaseMeasure3D _ phaseMeasure3D_stableSet3D

/-- The set of stable elements in `TauCeti.SU2`. -/
def su2StableSet : Set TauCeti.SU2 :=
  {g : TauCeti.SU2 | ∃ N ≥ 1, ((g : Matrix (Fin 2) (Fin 2) ℂ) ^ N).IsDiag}

theorem su2StableSet_def :
    su2StableSet = {g : TauCeti.SU2 | ∃ N ≥ 1, ((g : Matrix (Fin 2) (Fin 2) ℂ) ^ N).IsDiag} :=
  rfl

/-- `evolOp Θ Ω Φ` lies in `su2StableSet` if and only if `(Θ, Φ)` is stable. -/
theorem evolOp_mem_su2StableSet_iff (Θ Ω Φ : ℝ) :
    evolOp Θ Ω Φ ∈ su2StableSet ↔ IsStablePoint Θ Φ := by
  rw [su2StableSet_def, Set.mem_ofPred_eq, ← isStablePoint3D_iff_isStablePoint Θ Ω Φ,
    isStablePoint3D_def]
  rfl

private theorem matrix_su2_pow_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det = 1) :
    ∀ m : ℕ, (-Complex.I • M) ^ (m + 1) =
      (Polynomial.fibonacciPoly ℂ (m + 1)).eval (-Complex.I * M.trace) • (-Complex.I • M) +
        (Polynomial.fibonacciPoly ℂ m).eval (-Complex.I * M.trace) • 1 := by
  have hsq : (-Complex.I • M) ^ 2 = (-Complex.I * M.trace) • (-Complex.I • M) + 1 := by
    have hmul := Matrix.mul_adjugate M
    rw [Matrix.adjugate_fin_two_eq_trace_smul_one_sub, hdet, one_smul, mul_sub, mul_smul_comm,
      mul_one, ← sq] at hmul
    have hM2 : M ^ 2 = M.trace • M - 1 :=
      eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hmul).symm)
    rw [sq, smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, ← sq, hM2, neg_one_smul, neg_sub,
      smul_smul, show (-Complex.I * M.trace) * (-Complex.I) = -M.trace by
        calc (-Complex.I * M.trace) * (-Complex.I) = (Complex.I * Complex.I) * M.trace := by ring
          _ = -M.trace := by rw [Complex.I_mul_I, neg_one_mul],
      sub_eq_add_neg, add_comm, neg_smul]
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, hsq, Polynomial.fibonacciPoly_two,
      Polynomial.fibonacciPoly_one, Polynomial.eval_X, Polynomial.eval_one, one_smul]
  | more m ih0 ih1 =>
    have hrec : (-Complex.I • M) ^ (m + 3) =
        (-Complex.I * M.trace) • (-Complex.I • M) ^ (m + 2) + (-Complex.I • M) ^ (m + 1) := by
      rw [show m + 3 = 2 + (m + 1) from by omega, pow_add, hsq, add_mul, one_mul, smul_mul_assoc,
        ← pow_succ']
    have hF2 : (Polynomial.fibonacciPoly ℂ (m + 2)).eval (-Complex.I * M.trace) =
        (-Complex.I * M.trace) *
            (Polynomial.fibonacciPoly ℂ (m + 1)).eval (-Complex.I * M.trace) +
          (Polynomial.fibonacciPoly ℂ m).eval (-Complex.I * M.trace) := by
      simp [Polynomial.fibonacciPoly_add_two]
    rw [show m + 2 + 1 = m + 3 from rfl, hrec, show m + 1 + 1 = m + 2 from rfl]
    rw [show m + 1 + 1 = m + 2 from rfl] at ih1
    rw [ih1, ih0, Polynomial.fibonacciPoly_add_two ℂ (m + 1), show m + 1 + 1 = m + 2 from rfl,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    simp only [smul_add, smul_smul]
    rw [add_add_add_comm]
    simp only [← add_smul, ← hF2]
    congr 2; ring

private theorem isDiag_su2_pow_iff (g : TauCeti.SU2) {N : ℕ} (hN : 1 ≤ N) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) ^ N).IsDiag ↔
      (Polynomial.fibonacciPoly ℂ N).IsRoot (-Complex.I * (g : Matrix (Fin 2) (Fin 2) ℂ).trace) ∨
        g ∈ TauCeti.SU2.torus := by
  cases N with
  | zero => omega
  | succ m =>
    have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
    have hMpow : (g : Matrix (Fin 2) (Fin 2) ℂ) ^ (m + 1) =
        Complex.I ^ (m + 1) • (-Complex.I • (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ (m + 1) := by
      rw [← smul_pow, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    have hdiag_off : ∀ i j : Fin 2, i ≠ j →
        ((g : Matrix (Fin 2) (Fin 2) ℂ) ^ (m + 1)) i j =
          -(Complex.I ^ (m + 2)) *
            (Polynomial.fibonacciPoly ℂ (m + 1)).eval
              (-Complex.I * (g : Matrix (Fin 2) (Fin 2) ℂ).trace) *
            (g : Matrix (Fin 2) (Fin 2) ℂ) i j := by
      intro i j hij
      rw [hMpow, matrix_su2_pow_eq _ hdet m]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        mul_zero, add_zero, pow_succ]
      ring
    rw [TauCeti.SU2.mem_torus_iff]
    constructor
    · intro hdiag
      by_cases hroot : (Polynomial.fibonacciPoly ℂ (m + 1)).eval
          (-Complex.I * (g : Matrix (Fin 2) (Fin 2) ℂ).trace) = 0
      · exact Or.inl hroot
      · refine Or.inr fun {i j} hij => ?_
        have h0 : ((g : Matrix (Fin 2) (Fin 2) ℂ) ^ (m + 1)) i j = 0 := hdiag hij
        rw [hdiag_off i j hij] at h0
        have hi : -(Complex.I ^ (m + 2)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ Complex.I_ne_zero)
        exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hi hroot)
    · rintro (hroot | hdiag) i j hij
      · rw [hdiag_off i j hij, Polynomial.IsRoot.def.mp hroot, mul_zero, zero_mul]
      · rw [hdiag_off i j hij, hdiag hij, mul_zero]

private lemma continuous_su2_trace :
    Continuous fun g : TauCeti.SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  have hentry (i j : Fin 2) :
      Continuous fun g : TauCeti.SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ) i j :=
    (continuous_apply (A := fun _ : Fin 2 => ℂ) j).comp
      ((continuous_apply (A := fun _ : Fin 2 => Fin 2 → ℂ) i).comp continuous_subtype_val)
  have htr : (fun g : TauCeti.SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ).trace) =
      fun g : TauCeti.SU2 =>
        (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 :=
    funext fun g => Matrix.trace_fin_two (g : Matrix (Fin 2) (Fin 2) ℂ)
  rw [htr]
  exact (hentry 0 0).add (hentry 1 1)

private lemma torus_eq_range_torusHom :
    (TauCeti.SU2.torus : Set TauCeti.SU2) = Set.range TauCeti.SU2.torusHom := by
  ext g; exact TauCeti.SU2.mem_torus_iff_exists_torusHom

/-- `su2StableSet` is Borel measurable in `TauCeti.SU2`. -/
theorem measurableSet_su2StableSet : MeasurableSet su2StableSet := by
  have heq :
      su2StableSet =
        (TauCeti.SU2.torus : Set TauCeti.SU2) ∪
          ⋃ n : ℕ, {g : TauCeti.SU2 |
            (Polynomial.fibonacciPoly ℂ (n + 1)).IsRoot
              (-Complex.I * (g : Matrix (Fin 2) (Fin 2) ℂ).trace)} := by
    ext g
    simp only [su2StableSet_def, Set.mem_ofPred_eq, Set.mem_union, SetLike.mem_coe, Set.mem_iUnion]
    constructor
    · rintro ⟨N, hN, hdiag⟩
      rcases (isDiag_su2_pow_iff g hN).mp hdiag with hroot | htor
      · cases N with | zero => omega | succ m => exact Or.inr ⟨m, hroot⟩
      · exact Or.inl htor
    · rintro (htor | ⟨m, hroot⟩)
      · exact ⟨1, le_rfl, (isDiag_su2_pow_iff g le_rfl).mpr (Or.inr htor)⟩
      · exact ⟨m + 1, Nat.succ_pos m, (isDiag_su2_pow_iff g (Nat.succ_pos m)).mpr (Or.inl hroot)⟩
  rw [heq, torus_eq_range_torusHom]
  refine (isCompact_range TauCeti.SU2.continuous_torusHom).isClosed.measurableSet.union
    (MeasurableSet.iUnion fun n => ?_)
  exact (isClosed_eq ((Polynomial.continuous_eval₂ _ _).comp
    (continuous_const.mul continuous_su2_trace)) continuous_zero).measurableSet

/-- The maximal torus of `TauCeti.SU2` has normalized Haar measure `0`. -/
theorem su2_haarProbMeasure_torus :
    Measure.haarProbMeasure TauCeti.SU2 (TauCeti.SU2.torus : Set TauCeti.SU2) = 0 := by
  let θ : ℕ → ℝ := fun n => Real.pi / ((n : ℝ) + 2)
  let coset : ℕ → Set TauCeti.SU2 :=
    fun n => rotSU2 (Real.pi / 2) 0 (θ n) • (TauCeti.SU2.torus : Set TauCeti.SU2)
  have htor_meas : MeasurableSet (TauCeti.SU2.torus : Set TauCeti.SU2) := by
    rw [torus_eq_range_torusHom]
    exact (isCompact_range TauCeti.SU2.continuous_torusHom).isClosed.measurableSet
  have hdisj : Pairwise fun m n => Disjoint (coset m) (coset n) := by
    intro m n hmn; rw [Set.disjoint_left]; rintro g ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
    have hprod_mem : (rotSU2 (Real.pi / 2) 0 (θ n))⁻¹ * rotSU2 (Real.pi / 2) 0 (θ m) ∈
        TauCeti.SU2.torus := by
      have heq : (rotSU2 (Real.pi / 2) 0 (θ n))⁻¹ * rotSU2 (Real.pi / 2) 0 (θ m) = t₂ * t₁⁻¹ := by
        have h12 : rotSU2 (Real.pi / 2) 0 (θ m) * t₁ = rotSU2 (Real.pi / 2) 0 (θ n) * t₂ :=
          h1.trans h2.symm
        calc (rotSU2 (Real.pi / 2) 0 (θ n))⁻¹ * rotSU2 (Real.pi / 2) 0 (θ m)
            = (rotSU2 (Real.pi / 2) 0 (θ n))⁻¹ * (rotSU2 (Real.pi / 2) 0 (θ m) * t₁) * t₁⁻¹ := by
              group
          _ = (rotSU2 (Real.pi / 2) 0 (θ n))⁻¹ * (rotSU2 (Real.pi / 2) 0 (θ n) * t₂) * t₁⁻¹ := by
              rw [h12]
          _ = t₂ * t₁⁻¹ := by group
      rw [heq]; exact TauCeti.SU2.torus.mul_mem ht₂ (TauCeti.SU2.torus.inv_mem ht₁)
    rw [rotSU2_inv, rotSU2_mul, TauCeti.SU2.mem_torus_iff] at hprod_mem
    have h01 : (((rotSU2 (Real.pi / 2) 0 (-θ n + θ m) : TauCeti.SU2) :
        Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = 0 := hprod_mem (by decide)
    rw [coe_rotSU2, rotMat_apply] at h01
    have hsin_pi : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    have hsin_diff :
        Complex.sin (((-θ n + θ m : ℝ) : ℂ) / 2) = (Real.sin ((-θ n + θ m) / 2) : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_sin]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsin_pi, hsin_diff,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_eq_zero, neg_eq_zero,
      Complex.I_ne_zero, false_or, Complex.ofReal_eq_zero] at h01
    have hdiff_ne : (-θ n + θ m) / 2 ≠ 0 := by
      intro h0
      have hdiv : Real.pi / ((m : ℝ) + 2) = Real.pi / ((n : ℝ) + 2) := by dsimp [θ] at *; linarith
      have hmn_r : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        simpa [div_div_eq_mul_div, Real.pi_ne_zero] using congrArg (fun x => Real.pi / x) hdiv
      exact hmn (Nat.cast_injective (add_right_cancel hmn_r))
    have hm_le : θ m ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    have hn_le : θ n ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have hm_pos : 0 < θ m := div_pos Real.pi_pos (by positivity)
    have hn_pos : 0 < θ n := div_pos Real.pi_pos (by positivity)
    rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
    · have hsin_pos : 0 < Real.sin (-((-θ n + θ m) / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [Real.pi_pos])
      rw [Real.sin_neg, h01, neg_zero] at hsin_pos
      exact lt_irrefl 0 hsin_pos
    · exact lt_irrefl 0 (h01 ▸ Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos]))
  have hsum : ∑' n : ℕ, Measure.haarProbMeasure TauCeti.SU2 (coset n) =
      Measure.haarProbMeasure TauCeti.SU2 (⋃ n : ℕ, coset n) :=
    (measure_iUnion hdisj fun n => htor_meas.const_smul (rotSU2 (Real.pi / 2) 0 (θ n))).symm
  have hle1 : ∑' _ : ℕ, Measure.haarProbMeasure TauCeti.SU2
      (TauCeti.SU2.torus : Set TauCeti.SU2) ≤ 1 := by
    have hconst : ∀ n : ℕ, Measure.haarProbMeasure TauCeti.SU2 (coset n) =
        Measure.haarProbMeasure TauCeti.SU2 (TauCeti.SU2.torus : Set TauCeti.SU2) := fun n =>
      measure_smul _ (rotSU2 (Real.pi / 2) 0 (θ n)) (TauCeti.SU2.torus : Set TauCeti.SU2)
    simp_rw [hconst] at hsum; rw [hsum]
    exact (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
  by_contra hne0
  have htop : ∑' _ : ℕ, Measure.haarProbMeasure TauCeti.SU2
      (TauCeti.SU2.torus : Set TauCeti.SU2) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (pos_iff_ne_zero.mpr hne0).ne'
  rw [htop] at hle1
  exact ENNReal.top_ne_one (top_le_iff.mp hle1).symm

/-- Every constant-trace fiber `{g : TauCeti.SU2 | tr g = c}` has normalized Haar measure `0`. -/
theorem su2_haarProbMeasure_trace_eq_zero (c : ℂ) :
    Measure.haarProbMeasure TauCeti.SU2
      {g : TauCeti.SU2 | (g : Matrix (Fin 2) (Fin 2) ℂ).trace = c} = 0 := by
  let E : Set TauCeti.SU2 := {g : TauCeti.SU2 | (g : Matrix (Fin 2) (Fin 2) ℂ).trace = c}
  change Measure.haarProbMeasure TauCeti.SU2 E = 0
  by_cases him : c.im ≠ 0
  · have hemp : E = ∅ := by
      ext g; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hg
      have hself := TauCeti.SU2.isSelfAdjoint_trace g
      rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_eq_iff_im] at hself
      exact him (hg ▸ hself)
    rw [hemp, measure_empty]
  let r : ℝ := c.re
  have hμeq : TauCeti.haarProb TauCeti.SU2 = Measure.haarProbMeasure TauCeti.SU2 :=
    Measure.eq_haarProbMeasure_of_isMulLeftInvariant (TauCeti.haarProb TauCeti.SU2)
  have hE_meas : MeasurableSet E :=
    (isClosed_eq continuous_su2_trace continuous_const).measurableSet
  let fn : ℕ → TauCeti.SU2 → ℝ := fun n g =>
    max 0 (1 - ((n : ℝ) + 1) * |(g : Matrix (Fin 2) (Fin 2) ℂ).trace.re - r|)
  have hfn_cont : ∀ n : ℕ, Continuous (fn n) := fun n =>
    continuous_const.max (continuous_const.sub (continuous_const.mul
      ((Complex.continuous_re.comp continuous_su2_trace).sub continuous_const).abs))
  have hfn_nonneg : ∀ n : ℕ, ∀ g : TauCeti.SU2, 0 ≤ fn n g := fun _ _ => le_max_left _ _
  have hfn_le1 : ∀ n : ℕ, ∀ g : TauCeti.SU2, fn n g ≤ 1 := fun n g =>
    max_le (by norm_num) (sub_le_self _ (by positivity))
  have hμ_le : ∀ n : ℕ, (Measure.haarProbMeasure TauCeti.SU2).real E ≤
      ∫ g, fn n g ∂Measure.haarProbMeasure TauCeti.SU2 := by
    intro n
    have hind : E.indicator (fun _ => (1 : ℝ)) ≤ fn n := fun g => by
      by_cases hg : g ∈ E
      · have hre : (g : Matrix (Fin 2) (Fin 2) ℂ).trace.re = r := by
          dsimp [E] at hg; simp [r, hg]
        simp [Set.indicator_of_mem hg, fn, hre]
      · simp [Set.indicator_of_notMem hg, hfn_nonneg n g]
    have hmono := integral_mono
      ((integrable_const (1 : ℝ) (μ := Measure.haarProbMeasure TauCeti.SU2)).indicator hE_meas)
      ((hfn_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (fn n))) hind
    simpa [Measure.real, integral_indicator hE_meas] using hmono
  have hweyl : ∀ n : ℕ, ∫ g, fn n g ∂Measure.haarProbMeasure TauCeti.SU2 = (1 / (2 * Real.pi)) *
      ∫ θ in Set.Ioc 0 Real.pi, fn n (TauCeti.SU2.torusExp θ) * (4 * Real.sin θ ^ 2) := by
    intro n
    have hconj : ∀ u g : TauCeti.SU2, (fn n (u * g * u⁻¹) : ℂ) = (fn n g : ℂ) := fun u g => by
      have htr :=
        TauCeti.SU2.trace_eq_of_isConj (isConj_iff.mpr ⟨u, rfl⟩ : IsConj g (u * g * u⁻¹)).symm
      simp only [Submonoid.coe_mul] at htr
      exact congrArg Complex.ofReal (by dsimp [fn]; rw [htr])
    have hw := TauCeti.SU2.weyl_integration_formula (f := fun g => (fn n g : ℂ))
      (Complex.continuous_ofReal.comp (hfn_cont n)) hconj
    rw [hμeq] at hw
    have hlhs : ∫ g, (fn n g : ℂ) ∂Measure.haarProbMeasure TauCeti.SU2 =
        ((∫ g, fn n g ∂Measure.haarProbMeasure TauCeti.SU2 : ℝ) : ℂ) := integral_ofReal
    have hrhs_int :
        ∫ θ in (0 : ℝ)..Real.pi,
          ((fn n (TauCeti.SU2.torusExp θ) : ℂ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)) =
        ((∫ θ in (0 : ℝ)..Real.pi,
          fn n (TauCeti.SU2.torusExp θ) * (4 * Real.sin θ ^ 2) : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_mul]; exact intervalIntegral.integral_ofReal
    rw [hlhs, hrhs_int, ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, ← Complex.ofReal_mul] at hw
    have hw_real := Complex.ofReal_injective hw
    rwa [intervalIntegral.integral_of_le Real.pi_pos.le] at hw_real
  let rootTheta : Set ℝ := {θ ∈ Set.Icc 0 Real.pi | 2 * Real.cos θ = r}
  have hroot_sub : rootTheta.Subsingleton := fun θ₁ h₁ θ₂ h₂ =>
    Real.injOn_cos h₁.1 h₂.1 (by linarith [h₁.2, h₂.2])
  have hroot_null : (volume.restrict (Set.Ioc 0 Real.pi)) rootTheta = 0 := by
    rw [Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono_null Set.inter_subset_left (hroot_sub.countable.measure_zero volume)
  have hlim : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 Real.pi)),
      Filter.Tendsto (fun n : ℕ => fn n (TauCeti.SU2.torusExp θ) * (4 * Real.sin θ ^ 2))
        Filter.atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, compl_mem_ae_iff.mpr hroot_null]
      with θ hθ_Ioc hθ_not
    have hpos : 0 < |2 * Real.cos θ - r| :=
      abs_pos.mpr (sub_ne_zero.mpr fun heq => hθ_not ⟨⟨hθ_Ioc.1.le, hθ_Ioc.2⟩, heq⟩)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |2 * Real.cos θ - r|)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun {n} hn => ?_
    have hn1 : 1 / |2 * Real.cos θ - r| < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1))
    have hprod : 1 ≤ ((n : ℝ) + 1) * |2 * Real.cos θ - r| := ((div_lt_iff₀ hpos).mp hn1).le
    have htr_re : (TauCeti.SU2.torusExp θ : Matrix (Fin 2) (Fin 2) ℂ).trace.re =
        2 * Real.cos θ := by rw [TauCeti.SU2.trace_torusExp]; norm_cast
    have hfn0 : fn n (TauCeti.SU2.torusExp θ) = 0 := by
      dsimp [fn]; rw [htr_re]; exact max_eq_left (by linarith)
    rw [hfn0, zero_mul]
  have hbound : ∀ n : ℕ, ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 Real.pi)),
      ‖fn n (TauCeti.SU2.torusExp θ) * (4 * Real.sin θ ^ 2)‖ ≤ 4 := fun n =>
    Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfn_nonneg n _), abs_of_nonneg (by positivity)]
      exact (mul_le_mul (hfn_le1 n _) (show 4 * Real.sin θ ^ 2 ≤ 4 by
        linarith [Real.sin_sq_le_one θ]) (by positivity) zero_le_one).trans_eq (one_mul 4)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun θ => fn n (TauCeti.SU2.torusExp θ) * (4 * Real.sin θ ^ 2))
      (volume.restrict (Set.Ioc 0 Real.pi)) := fun n =>
    (((hfn_cont n).comp TauCeti.SU2.continuous_torusExp).mul
      (continuous_const.mul (Real.continuous_sin.pow 2))).aestronglyMeasurable
  have htend := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (4 : ℝ))
    (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall hbound)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hlim
  have htend_scaled : Filter.Tendsto
      (fun n : ℕ => ∫ g, fn n g ∂Measure.haarProbMeasure TauCeti.SU2) Filter.atTop (𝓝 0) := by
    simp_rw [hweyl]; simpa using tendsto_const_nhds.mul htend
  have hreal_eq0 : (Measure.haarProbMeasure TauCeti.SU2).real E = 0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend_scaled (Filter.Eventually.of_forall hμ_le))
    ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff (Measure.haarProbMeasure TauCeti.SU2 E)).mp hreal_eq0
    |>.resolve_right (measure_ne_top _ E)

/-- The stable set `su2StableSet` in `TauCeti.SU2` has normalized Haar probability measure `0`. -/
theorem su2_haarProbMeasure_su2StableSet :
    Measure.haarProbMeasure TauCeti.SU2 su2StableSet = 0 := by
  let C : Set ℂ :=
    {c : ℂ | ∃ N ≥ 1, (Polynomial.fibonacciPoly ℂ N).IsRoot (-Complex.I * c)}
  have hC_cnt : C.Countable :=
    Polynomial.countable_fibonacciPoly_roots.preimage_of_injOn fun _ _ _ _ hab =>
      mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hab
  have hsub : su2StableSet ⊆ (TauCeti.SU2.torus : Set TauCeti.SU2) ∪
      ⋃ c ∈ C, {g : TauCeti.SU2 | (g : Matrix (Fin 2) (Fin 2) ℂ).trace = c} := by
    rintro g ⟨N, hN, hdiag⟩
    rcases (isDiag_su2_pow_iff g hN).mp hdiag with hroot | htor
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨_, ⟨N, hN, hroot⟩, rfl⟩)
    · exact Or.inl htor
  refine measure_mono_null hsub (measure_union_null su2_haarProbMeasure_torus ?_)
  exact (measure_biUnion_null_iff hC_cnt).mpr fun c _ => su2_haarProbMeasure_trace_eq_zero c

/-- The unstable set `su2StableSetᶜ` in `TauCeti.SU2` has normalized Haar probability measure
`1`. -/
theorem su2_haarProbMeasure_su2StableSet_compl :
    Measure.haarProbMeasure TauCeti.SU2 su2StableSetᶜ = 1 := by
  rw [measure_compl measurableSet_su2StableSet (measure_ne_top _ _),
    su2_haarProbMeasure_su2StableSet, tsub_zero, measure_univ]

end Papers.arxiv_2107_05560
