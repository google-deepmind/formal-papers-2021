module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2108_08694.CovariantFieldEquations
public import Papers.arxiv_2108_08694.CovariantFieldEquationsEven
public import Papers.arxiv_2108_08694.EvenPolysphericalChart
public import Papers.arxiv_2108_08694.FieldEquationsAndStressTensor
public import Papers.arxiv_2108_08694.FirstSubmodelSolutions
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.HedgehogWindingAndLagrangian
public import Papers.arxiv_2108_08694.RadialFieldEquations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval

/-!
# Field-Equation and Stress-Tensor Errata Counterexamples (`arXiv:2108.08694v3`)

This module formalizes compiling, genuine-carrier counterexamples for the verified mathematical
discrepancies in Appendices B.1, B.2, and C of `arXiv:2108.08694v3`, proved under standard Lean
axioms:

1. **Appendix B.1 omitted `(d - 1)!`**: `erratum_appendixB1_missing_factorial_counterexample`
   refutes printed `L563` at `d = 3, s = 6`.
2. **Appendix B.2 omitted `(d/2 - 1)!` and reduced equation (`L593, L601`)**:
   `erratum_appendixB2_missing_factorial_counterexample` (`d = 6`) and
   `erratum_appendixB2_reduced_eq_counterexample` (`d = 4`).
3. **Appendix B.2 non-separating angular equations (`L591`)**:
   `erratum_appendixB2_angular_equation_counterexample` exhibits a `d = 4, w = ![1, 2]` Bogomolnyi
   profile solving the radial equation (`c = 0`) everywhere while violating the `c = 1` and `c = 3`
   full covariant Euler–Lagrange equations.
4. **Appendix C omitted `γ_N` (`L650–659`)**:
   `erratum_appendixC_missing_gammaN_counterexample` refutes printed eqs. (650)–(652)
   (`T^{(2)}_{22}`, 0-indexed `k = 1`) and (657)–(659) (`T^{(2)}_{44}`, 0-indexed `k = 3`) at
   `d = 4, γ₂ = 2, w = ![1, 2], θ = ![π / 4], r = 1`.
-/

public section

noncomputable section

open Finset Set
open scoped ContDiff Topology

namespace Papers.arxiv_2108_08694

/-! ### 7. Appendix B Radial Field Equations Errors -/

section AppendixBErratum

/-- Printed Appendix B.1 radial field equation (``) omitting `(d - 1)!`
inside the first radial derivative term. -/
def firstSubmodelPrintedRadialEq (d : ℕ) (B γ₀ γd : ℝ) (V ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 * γd / (Nat.factorial (d - 1) : ℝ)) *
      (-(1 / r ^ (d - 1)) *
          deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
            (B ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (d - 1)))) r +
        (Nat.factorial d : ℝ) * Real.cos (ξ r) * B ^ 2 *
          (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2) +
    γ₀ * deriv V (ξ r) * Real.sin (ξ r)

theorem firstSubmodelPrintedRadialEq_def (d : ℕ) (B γ₀ γd : ℝ) (V ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelPrintedRadialEq d B γ₀ γd V ξ r =
      (2 * γd / (Nat.factorial (d - 1) : ℝ)) *
          (-(1 / r ^ (d - 1)) *
              deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
                (B ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (d - 1)))) r +
            (Nat.factorial d : ℝ) * Real.cos (ξ r) * B ^ 2 *
              (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2) +
        γ₀ * deriv V (ξ r) * Real.sin (ξ r) := by rfl

@[simp]
theorem firstSubmodelPrintedRadialEq_apply (d : ℕ) (B γ₀ γd : ℝ) (V ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelPrintedRadialEq d B γ₀ γd V ξ r =
      (2 * γd / (Nat.factorial (d - 1) : ℝ)) *
          (-(1 / r ^ (d - 1)) *
              deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
                (B ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (d - 1)))) r +
            (Nat.factorial d : ℝ) * Real.cos (ξ r) * B ^ 2 *
              (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2) +
        γ₀ * deriv V (ξ r) * Real.sin (ξ r) := by rfl

/-- Repaired Appendix B.1 radial field equation restoring `(d - 1)!` from
`H₀⁰(d, d) = (d - 1)! * B² * (sin ξ / r)^{2(d-1)}`. -/
def firstSubmodelRepairedRadialEq (d : ℕ) (B γ₀ γd : ℝ) (V ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 * γd / (Nat.factorial (d - 1) : ℝ)) *
      (-(1 / r ^ (d - 1)) *
          deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
            ((Nat.factorial (d - 1) : ℝ) * B ^ 2 *
              (Real.sin (ξ t) / t) ^ (2 * (d - 1)))) r +
        (Nat.factorial d : ℝ) * Real.cos (ξ r) * B ^ 2 *
          (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2) +
    γ₀ * deriv V (ξ r) * Real.sin (ξ r)

theorem firstSubmodelRepairedRadialEq_def (d : ℕ) (B γ₀ γd : ℝ) (V ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelRepairedRadialEq d B γ₀ γd V ξ r =
      (2 * γd / (Nat.factorial (d - 1) : ℝ)) *
          (-(1 / r ^ (d - 1)) *
              deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
                ((Nat.factorial (d - 1) : ℝ) * B ^ 2 *
                  (Real.sin (ξ t) / t) ^ (2 * (d - 1)))) r +
            (Nat.factorial d : ℝ) * Real.cos (ξ r) * B ^ 2 *
              (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2) +
        γ₀ * deriv V (ξ r) * Real.sin (ξ r) := by rfl

@[simp]
theorem firstSubmodelRepairedRadialEq_apply (d : ℕ) (B γ₀ γd : ℝ) (V ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelRepairedRadialEq d B γ₀ γd V ξ r =
      (2 * γd / (Nat.factorial (d - 1) : ℝ)) *
          (-(1 / r ^ (d - 1)) *
              deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
                ((Nat.factorial (d - 1) : ℝ) * B ^ 2 *
                  (Real.sin (ξ t) / t) ^ (2 * (d - 1)))) r +
            (Nat.factorial d : ℝ) * Real.cos (ξ r) * B ^ 2 *
              (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2) +
        γ₀ * deriv V (ξ r) * Real.sin (ξ r) := by rfl

private lemma sin_two_arctan_inv {r : ℝ} (hr : r ≠ 0) :
    Real.sin (2 * Real.arctan (1 / r)) = 2 * r / (1 + r ^ 2) := by
  have hden : 0 < 1 + (1 / r) ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hsq : Real.sqrt (1 + (1 / r) ^ 2) ^ 2 = 1 + (1 / r) ^ 2 := Real.sq_sqrt hden.le
  calc
    2 * ((1 / r) / Real.sqrt (1 + (1 / r) ^ 2)) * (1 / Real.sqrt (1 + (1 / r) ^ 2)) =
        2 * (1 / r) / (Real.sqrt (1 + (1 / r) ^ 2) ^ 2) := by ring
    _ = 2 * (1 / r) / (1 + (1 / r) ^ 2) := by rw [hsq]
    _ = 2 * r / (1 + r ^ 2) := by field_simp [hr]; ring

private lemma cos_two_arctan_inv {r : ℝ} (hr : r ≠ 0) :
    Real.cos (2 * Real.arctan (1 / r)) = (r ^ 2 - 1) / (1 + r ^ 2) := by
  have hden : 0 < 1 + (1 / r) ^ 2 := by positivity
  have hden2 : 1 + r ^ 2 ≠ 0 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt hden.le]
  field_simp [hr, hden.ne', hden2]; ring

private lemma hasDerivAt_two_arctan_inv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan (1 / t)) (-(2 / (1 + r ^ 2))) r := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / r ^ 2)) r := by
    simpa [one_div] using hasDerivAt_inv hr
  have harc := (hinv.arctan.const_mul 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine harc.congr_deriv ?_
  have h1r : 1 + (1 / r) ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [hr, h1r, hden2]; ring

/-- **Counterexample to the omitted `(d - 1)!` factor in Appendix B.1**:
for `d = 3, B = 1, γ₀ = 1, γ₃ = 1` with the `s = 6` pion-mass potential `V = pionMassPotential 6`,
`ξ(r) = 2 * arctan (1 / r)` is a global `d = 3` Bogomolnyi Skyrmion on `(0, ∞)` satisfying the
repaired radial field equation identically on `(0, ∞)`, whereas the printed equation omitting
`(d - 1)! = 2` evaluates to `3 ≠ 0` at `r = 1`. -/
theorem erratum_appendixB1_missing_factorial_counterexample :
    let ξ : ℝ → ℝ := fun r ↦ 2 * Real.arctan (1 / r)
    let V : ℝ → ℝ := pionMassPotential 6
    (∀ r > (0 : ℝ), ξ r ∈ Set.Ioo 0 Real.pi) ∧
      (∀ r > (0 : ℝ), IsFirstSubmodelBogomolnyiPm (-1) 3 1 1 1 6 ξ r) ∧
      (∀ r > (0 : ℝ), firstSubmodelRepairedRadialEq 3 1 1 1 V ξ r = 0) ∧
      firstSubmodelPrintedRadialEq 3 1 1 1 V ξ 1 = 3 ∧
      firstSubmodelPrintedRadialEq 3 1 1 1 V ξ 1 ≠ 0 := by
  intro ξ V
  have hmem : ∀ r > (0 : ℝ), ξ r ∈ Set.Ioo 0 Real.pi := fun r hr ↦ by
    have hpos : 0 < 1 / r := div_pos one_pos hr
    exact ⟨by linarith [Real.arctan_pos.mpr hpos],
      by linarith [Real.arctan_lt_pi_div_two (1 / r)]⟩
  have hbog : ∀ r > (0 : ℝ), IsFirstSubmodelBogomolnyiPm (-1) 3 1 1 1 6 ξ r := fun r hr ↦ by
    have hsin : Real.sin (ξ r) = 2 * r / (1 + r ^ 2) := sin_two_arctan_inv hr.ne'
    have hcos : Real.cos (ξ r) = (r ^ 2 - 1) / (1 + r ^ 2) := cos_two_arctan_inv hr.ne'
    have h1cos : 1 - Real.cos (ξ r) = 2 / (1 + r ^ 2) := by
      rw [hcos]; field_simp [(by positivity : 1 + r ^ 2 ≠ 0)]; ring
    have hpot : Real.sqrt (pionMassPotential 6 (ξ r)) = (2 / (1 + r ^ 2)) ^ 3 := by
      rw [pionMassPotential_apply, h1cos, show (6 : ℝ) = ((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) by
        norm_num, Real.rpow_mul (by positivity), Real.rpow_natCast, Real.rpow_natCast]
      exact Real.sqrt_sq (by positivity)
    rw [isFirstSubmodelBogomolnyiPm_iff, one_mul, div_self one_ne_zero, Real.sqrt_one,
      show (3 - 1 : ℕ) = 2 from rfl, hsin, (hasDerivAt_two_arctan_inv hr.ne').deriv, hpot]
    have hden : 1 + r ^ 2 ≠ 0 := by positivity
    field_simp [hr.ne', hden]; ring
  have hderiv_V : ∀ θ : ℝ, deriv V θ = 6 * (1 - Real.cos θ) ^ 5 * Real.sin θ := fun θ ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - Real.cos x) (0 - -Real.sin θ) θ :=
      (hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (6 : ℝ)) (6 * (1 - Real.cos θ) ^ (6 - 1 : ℝ))
        (1 - Real.cos θ) := by
      simpa using Real.hasDerivAt_rpow_const (p := (6 : ℝ))
        (Or.inr (by norm_num : (1 : ℝ) ≤ 6)) (x := 1 - Real.cos θ)
    have h1 : HasDerivAt V (6 * (1 - Real.cos θ) ^ (5 : ℕ) * (0 - -Real.sin θ)) θ := by
      refine ((hpow.comp θ hsub).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
      · dsimp only [Function.comp_apply, V]; rw [pionMassPotential_apply]
      · rw [show (6 : ℝ) - 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1.deriv]; ring
  have hflux_eq : ∀ t : ℝ, 0 < t →
      t ^ (3 - 1) * Real.sin (ξ t) * deriv ξ t * (1 ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (3 - 1))) =
        -(64 * t ^ 3 / (1 + t ^ 2) ^ 6) := fun t ht ↦ by
    have hsin : Real.sin (ξ t) = 2 * t / (1 + t ^ 2) := sin_two_arctan_inv ht.ne'
    have hd : deriv ξ t = -(2 / (1 + t ^ 2)) := (hasDerivAt_two_arctan_inv ht.ne').deriv
    rw [show (3 - 1 : ℕ) = 2 by rfl, show (2 * 2 : ℕ) = 4 by rfl, hsin, hd]
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [ht.ne', hden]; ring
  have hflux_deriv : ∀ r > (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ (3 - 1) * Real.sin (ξ t) * deriv ξ t *
        (1 ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (3 - 1))))
        (192 * r ^ 2 * (3 * r ^ 2 - 1) / (1 + r ^ 2) ^ 7) r := fun r hr ↦ by
    have hden : 1 + r ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun t : ℝ ↦ 64 * t ^ 3) (192 * r ^ 2) r := by
      refine ((hasDerivAt_pow 3 r).const_mul 64).congr_deriv ?_; ring
    have hdenom : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 6)
        (12 * r * (1 + r ^ 2) ^ 5) r := by
      have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r :=
        (((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      refine (hbase.pow 6).congr_deriv ?_; ring
    have hrat := (hnum.div hdenom (pow_ne_zero 6 hden)).neg
    have hev : (fun t : ℝ ↦ t ^ (3 - 1) * Real.sin (ξ t) * deriv ξ t *
        (1 ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (3 - 1)))) =ᶠ[nhds r]
        fun t : ℝ ↦ -(64 * t ^ 3 / (1 + t ^ 2) ^ 6) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact hflux_eq t ht
    refine (hrat.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hden]; ring
  have hrep : ∀ r > (0 : ℝ), firstSubmodelRepairedRadialEq 3 1 1 1 V ξ r = 0 := fun r hr ↦ by
    have hden : 1 + r ^ 2 ≠ 0 := by positivity
    have hsin : Real.sin (ξ r) = 2 * r / (1 + r ^ 2) := sin_two_arctan_inv hr.ne'
    have hcos : Real.cos (ξ r) = (r ^ 2 - 1) / (1 + r ^ 2) := cos_two_arctan_inv hr.ne'
    have hd : deriv ξ r = -(2 / (1 + r ^ 2)) := (hasDerivAt_two_arctan_inv hr.ne').deriv
    have hfac2 : (Nat.factorial (3 - 1) : ℝ) = 2 := by norm_num
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    have hmul : (fun t : ℝ ↦ t ^ (3 - 1) * Real.sin (ξ t) * deriv ξ t *
        ((Nat.factorial (3 - 1) : ℝ) * 1 ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (3 - 1)))) =
        fun t : ℝ ↦ (Nat.factorial (3 - 1) : ℝ) * (t ^ (3 - 1) * Real.sin (ξ t) * deriv ξ t *
          (1 ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (3 - 1)))) := by
      ext t; ring
    have hder := ((hflux_deriv r hr).const_mul (Nat.factorial (3 - 1) : ℝ)).deriv
    rw [firstSubmodelRepairedRadialEq_apply, hmul, hder, hfac2, hfac3, hderiv_V, hsin, hcos, hd,
      show (3 - 1 : ℕ) = 2 by rfl, show (2 * 2 : ℕ) = 4 by rfl]
    field_simp [hr.ne', hden]; ring
  have hpr1 : firstSubmodelPrintedRadialEq 3 1 1 1 V ξ 1 = 3 := by
    have hsin : Real.sin (ξ 1) = 1 := sin_two_arctan_inv one_ne_zero |>.trans (by norm_num)
    have hcos : Real.cos (ξ 1) = 0 := cos_two_arctan_inv one_ne_zero |>.trans (by norm_num)
    have hd : deriv ξ 1 = -1 :=
      (hasDerivAt_two_arctan_inv one_ne_zero).deriv.trans (by norm_num)
    have hder := (hflux_deriv 1 one_pos).deriv
    rw [firstSubmodelPrintedRadialEq_apply, hder, hderiv_V, hsin, hcos, hd]
    norm_num [Nat.factorial]
  exact ⟨hmem, hbog, hrep, hpr1, by rw [hpr1]; norm_num⟩

/-- Printed Appendix B.2 radial field equation (``) omitting `(d/2 - 1)!`
in the first radial derivative term. -/
def secondSubmodelPrintedRadialEq (d : ℕ) (K_sub K_half : ℝ) (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / r ^ (d - 1)) *
      deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
        ((Nat.factorial (d / 2) : ℝ) * K_sub * (Real.sin (ξ t) / t) ^ (d - 2))) r +
    Real.cos (ξ r) * (Nat.factorial (d / 2) : ℝ) ^ 2 *
      (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
      (Real.sin (ξ r) / r) ^ (d - 2)

theorem secondSubmodelPrintedRadialEq_def (d : ℕ) (K_sub K_half : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    secondSubmodelPrintedRadialEq d K_sub K_half ξ r =
      -(1 / r ^ (d - 1)) *
          deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
            ((Nat.factorial (d / 2) : ℝ) * K_sub * (Real.sin (ξ t) / t) ^ (d - 2))) r +
        Real.cos (ξ r) * (Nat.factorial (d / 2) : ℝ) ^ 2 *
          (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (d - 2) := by rfl

@[simp]
theorem secondSubmodelPrintedRadialEq_apply (d : ℕ) (K_sub K_half : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    secondSubmodelPrintedRadialEq d K_sub K_half ξ r =
      -(1 / r ^ (d - 1)) *
          deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
            ((Nat.factorial (d / 2) : ℝ) * K_sub * (Real.sin (ξ t) / t) ^ (d - 2))) r +
        Real.cos (ξ r) * (Nat.factorial (d / 2) : ℝ) ^ 2 *
          (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (d - 2) := by rfl

/-- Repaired Appendix B.2 radial field equation restoring `(d/2 - 1)!` from
`H₀⁰(d/2, d) = (d/2 - 1)! * (d/2)! * K_{(d/2)-1} * (sin ξ / r)^{d-2}`. -/
def secondSubmodelRepairedRadialEq (d : ℕ) (K_sub K_half : ℝ) (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / r ^ (d - 1)) *
      deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
        ((Nat.factorial (d / 2 - 1) : ℝ) * (Nat.factorial (d / 2) : ℝ) *
          K_sub * (Real.sin (ξ t) / t) ^ (d - 2))) r +
    Real.cos (ξ r) * (Nat.factorial (d / 2) : ℝ) ^ 2 *
      (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
      (Real.sin (ξ r) / r) ^ (d - 2)

theorem secondSubmodelRepairedRadialEq_def (d : ℕ) (K_sub K_half : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    secondSubmodelRepairedRadialEq d K_sub K_half ξ r =
      -(1 / r ^ (d - 1)) *
          deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
            ((Nat.factorial (d / 2 - 1) : ℝ) * (Nat.factorial (d / 2) : ℝ) *
              K_sub * (Real.sin (ξ t) / t) ^ (d - 2))) r +
        Real.cos (ξ r) * (Nat.factorial (d / 2) : ℝ) ^ 2 *
          (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (d - 2) := by rfl

@[simp]
theorem secondSubmodelRepairedRadialEq_apply (d : ℕ) (K_sub K_half : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    secondSubmodelRepairedRadialEq d K_sub K_half ξ r =
      -(1 / r ^ (d - 1)) *
          deriv (fun t ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
            ((Nat.factorial (d / 2 - 1) : ℝ) * (Nat.factorial (d / 2) : ℝ) *
              K_sub * (Real.sin (ξ t) / t) ^ (d - 2))) r +
        Real.cos (ξ r) * (Nat.factorial (d / 2) : ℝ) ^ 2 *
          (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (d - 2) := by rfl

/-- Printed Appendix B.2 reduced radial equation after substituting `ξ' = -α sin(ξ) / r`. -/
def secondSubmodelPrintedReducedEq (d : ℕ) (K_sub K_half α r₀ r : ℝ) : ℝ :=
  ((2 : ℝ) ^ d * (d : ℝ) / r) * (-1 + r₀ ^ (2 * α) / r ^ (2 * α)) *
    (1 / (r ^ α / r₀ ^ α + r₀ ^ α / r ^ α)) * (α ^ 2 * K_sub - K_half)

theorem secondSubmodelPrintedReducedEq_def (d : ℕ) (K_sub K_half α r₀ r : ℝ) :
    secondSubmodelPrintedReducedEq d K_sub K_half α r₀ r =
      ((2 : ℝ) ^ d * (d : ℝ) / r) * (-1 + r₀ ^ (2 * α) / r ^ (2 * α)) *
        (1 / (r ^ α / r₀ ^ α + r₀ ^ α / r ^ α)) * (α ^ 2 * K_sub - K_half) := by rfl

@[simp]
theorem secondSubmodelPrintedReducedEq_apply (d : ℕ) (K_sub K_half α r₀ r : ℝ) :
    secondSubmodelPrintedReducedEq d K_sub K_half α r₀ r =
      ((2 : ℝ) ^ d * (d : ℝ) / r) * (-1 + r₀ ^ (2 * α) / r ^ (2 * α)) *
        (1 / (r ^ α / r₀ ^ α + r₀ ^ α / r ^ α)) * (α ^ 2 * K_sub - K_half) := by rfl

private lemma sin_two_mul_arctan_rpow {α r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    Real.sin (2 * Real.arctan ((r₀ / r) ^ α)) =
      2 * r₀ ^ α * r ^ α / (r₀ ^ (2 * α) + r ^ (2 * α)) := by
  have hden : 0 < 1 + ((r₀ / r) ^ α) ^ 2 := by positivity
  have hsin : Real.sin (2 * Real.arctan ((r₀ / r) ^ α)) =
      2 * (r₀ / r) ^ α / (1 + ((r₀ / r) ^ α) ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc
      2 * ((r₀ / r) ^ α / Real.sqrt (1 + ((r₀ / r) ^ α) ^ 2)) *
          (1 / Real.sqrt (1 + ((r₀ / r) ^ α) ^ 2)) =
          2 * (r₀ / r) ^ α / (Real.sqrt (1 + ((r₀ / r) ^ α) ^ 2) ^ 2) := by ring
      _ = 2 * (r₀ / r) ^ α / (1 + ((r₀ / r) ^ α) ^ 2) := by rw [Real.sq_sqrt hden.le]
  rw [hsin, Real.div_rpow hr₀.le hr.le]
  have h1 : (r₀ ^ α / r ^ α) ^ 2 = r₀ ^ (2 * α) / r ^ (2 * α) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr₀.le,
      ← Real.rpow_mul hr.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]
  have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hr2α : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * α)).ne'
  have hsq : (r ^ α) ^ 2 = r ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]
  rw [h1]
  field_simp [hrα, hr2α]
  rw [hsq, add_comm]

private lemma cos_two_mul_arctan_rpow {α r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    Real.cos (2 * Real.arctan ((r₀ / r) ^ α)) =
      (r ^ (2 * α) - r₀ ^ (2 * α)) / (r₀ ^ (2 * α) + r ^ (2 * α)) := by
  have hden : 0 < 1 + ((r₀ / r) ^ α) ^ 2 := by positivity
  have hcos : Real.cos (2 * Real.arctan ((r₀ / r) ^ α)) =
      (1 - ((r₀ / r) ^ α) ^ 2) / (1 + ((r₀ / r) ^ α) ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt hden.le]
    field_simp [hden.ne']; ring
  rw [hcos, Real.div_rpow hr₀.le hr.le]
  have h1 : (r₀ ^ α / r ^ α) ^ 2 = r₀ ^ (2 * α) / r ^ (2 * α) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr₀.le,
      ← Real.rpow_mul hr.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]
  have hr2α : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * α)).ne'
  rw [h1]
  field_simp [hr2α]
  rw [add_comm]

private lemma hasDerivAt_arctan_profile {α r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan ((r₀ / t) ^ α))
      (-(α * (Real.sin (2 * Real.arctan ((r₀ / r) ^ α)) / r))) r := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ r₀ / t) (-(r₀ / r ^ 2)) r := by
    have hinv := (hasDerivAt_inv hr.ne').const_mul r₀
    have hfun : (fun t : ℝ ↦ r₀ * t⁻¹) = fun t : ℝ ↦ r₀ / t := by
      funext t; rw [div_eq_mul_inv]
    rw [hfun] at hinv
    exact hinv.congr_deriv (by ring)
  have hu : HasDerivAt (fun t : ℝ ↦ (r₀ / t) ^ α)
      (α * (r₀ / r) ^ (α - 1) * (-(r₀ / r ^ 2))) r := by
    simpa only [Function.comp_def] using
      ((Real.hasDerivAt_rpow_const (p := α) (Or.inl (div_pos hr₀ hr).ne')).comp r hdiv).congr_deriv
        (by ring)
  have harc := (hu.arctan.const_mul 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine harc.congr_deriv ?_
  have hsin : Real.sin (2 * Real.arctan ((r₀ / r) ^ α)) =
      2 * (r₀ / r) ^ α / (1 + ((r₀ / r) ^ α) ^ 2) := by
    have hden : 0 < 1 + ((r₀ / r) ^ α) ^ 2 := by positivity
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc
      2 * ((r₀ / r) ^ α / Real.sqrt (1 + ((r₀ / r) ^ α) ^ 2)) *
          (1 / Real.sqrt (1 + ((r₀ / r) ^ α) ^ 2)) =
          2 * (r₀ / r) ^ α / (Real.sqrt (1 + ((r₀ / r) ^ α) ^ 2) ^ 2) := by ring
      _ = 2 * (r₀ / r) ^ α / (1 + ((r₀ / r) ^ α) ^ 2) := by rw [Real.sq_sqrt hden.le]
  rw [hsin]
  set u : ℝ := (r₀ / r) ^ α
  have h1u : 1 + u ^ 2 ≠ 0 := by positivity
  have hsub : (r₀ / r) ^ (α - 1) * (r₀ / r) = u := by
    rw [← Real.rpow_add_one (div_pos hr₀ hr).ne', sub_add_cancel]
  calc
    2 * (1 / (1 + u ^ 2) * (α * (r₀ / r) ^ (α - 1) * (-(r₀ / r ^ 2)))) =
        -(α * (2 * ((r₀ / r) ^ (α - 1) * (r₀ / r)) / ((1 + u ^ 2) * r))) := by
      field_simp [hr.ne', h1u]
    _ = -(α * (2 * u / (1 + u ^ 2) / r)) := by rw [hsub, div_div]

private lemma secondSubmodel_flux_deriv {N : ℕ} (hN : 1 ≤ N) (α r₀ : ℝ)
    (hr₀ : 0 < r₀) {r : ℝ} (hr : 0 < r) :
    let ξ : ℝ → ℝ := fun t ↦ 2 * Real.arctan ((r₀ / t) ^ α)
    HasDerivAt (fun t ↦ t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t *
      (Real.sin (ξ t) / t) ^ (2 * N - 2))
      ((2 * (N : ℝ)) * α ^ 2 * Real.cos (ξ r) * (Real.sin (ξ r) ^ (2 * N) / r)) r := by
  intro ξ
  have hev : (fun t ↦ t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t *
      (Real.sin (ξ t) / t) ^ (2 * N - 2)) =ᶠ[nhds r]
      fun t ↦ -α * Real.sin (ξ t) ^ (2 * N) := by
    filter_upwards [Ioi_mem_nhds hr] with t (ht : 0 < t)
    have hder := (hasDerivAt_arctan_profile (α := α) hr₀ ht).deriv
    change deriv ξ t = -(α * (Real.sin (ξ t) / t)) at hder
    rw [hder, div_pow]
    have hpow_t : t ^ (2 * N - 1) = t * t ^ (2 * N - 2) := by
      rw [← pow_succ', show (2 * N - 2) + 1 = 2 * N - 1 by omega]
    have hpow_s : Real.sin (ξ t) * Real.sin (ξ t) * Real.sin (ξ t) ^ (2 * N - 2) =
        Real.sin (ξ t) ^ (2 * N) := by
      rw [← sq, ← pow_add, show 2 + (2 * N - 2) = 2 * N by omega]
    have htn : t ^ (2 * N - 2) ≠ 0 := pow_ne_zero _ ht.ne'
    rw [← hpow_s]; conv_lhs => rw [hpow_t]
    field_simp [ht.ne', htn]
  have hξ_r := hasDerivAt_arctan_profile (α := α) hr₀ hr
  have hpow_sin : HasDerivAt (fun t ↦ -α * Real.sin (ξ t) ^ (2 * N))
      (-α * ((2 * N : ℝ) * Real.sin (ξ r) ^ (2 * N - 1) * Real.cos (ξ r) *
        (-(α * (Real.sin (ξ r) / r))))) r :=
    (((hξ_r.sin).pow (2 * N)).const_mul (-α)).congr_deriv (by
      push_cast; ring)
  refine (hpow_sin.congr_of_eventuallyEq hev).congr_deriv ?_
  have hpow_s : Real.sin (ξ r) ^ (2 * N - 1) * Real.sin (ξ r) = Real.sin (ξ r) ^ (2 * N) := by
    rw [← pow_succ, show (2 * N - 1) + 1 = 2 * N by omega]
  calc
    -α * ((2 * (N : ℝ)) * Real.sin (ξ r) ^ (2 * N - 1) * Real.cos (ξ r) *
        (-(α * (Real.sin (ξ r) / r)))) =
        (2 * (N : ℝ)) * α ^ 2 * Real.cos (ξ r) *
          ((Real.sin (ξ r) ^ (2 * N - 1) * Real.sin (ξ r)) / r) := by ring
    _ = _ := by rw [hpow_s]

private lemma secondSubmodelRepairedRadialEq_along_profile {N : ℕ} (hN : 1 ≤ N)
    (K_sub K_half α r₀ : ℝ) (hr₀ : 0 < r₀) {r : ℝ} (hr : 0 < r) :
    let ξ : ℝ → ℝ := fun t ↦ 2 * Real.arctan ((r₀ / t) ^ α)
    secondSubmodelRepairedRadialEq (2 * N) K_sub K_half ξ r =
      (Nat.factorial N : ℝ) ^ 2 * Real.cos (ξ r) * (Real.sin (ξ r) / r) ^ (2 * N) *
        (K_half - α ^ 2 * K_sub) := by
  intro ξ
  have hflux := secondSubmodel_flux_deriv hN α r₀ hr₀ hr
  have hmul_eq : (fun t ↦ t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t *
      ((Nat.factorial (2 * N / 2 - 1) : ℝ) * (Nat.factorial (2 * N / 2) : ℝ) *
        K_sub * (Real.sin (ξ t) / t) ^ (2 * N - 2))) =
      fun t ↦ ((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * K_sub) *
        (t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t * (Real.sin (ξ t) / t) ^ (2 * N - 2)) := by
    ext t; rw [Nat.mul_div_right N (by norm_num)]; ring
  have hderiv_flux := (hflux.const_mul
    ((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * K_sub)).deriv
  have hderiv_xi := (hasDerivAt_arctan_profile (α := α) hr₀ hr).deriv
  have hfac_rel : (Nat.factorial (N - 1) : ℝ) * (2 * (N : ℝ)) = 2 * (Nat.factorial N : ℝ) := by
    have hmul : N * Nat.factorial (N - 1) = Nat.factorial N :=
      Nat.mul_factorial_pred (by omega : N ≠ 0)
    have hcast : (N : ℝ) * (Nat.factorial (N - 1) : ℝ) = (Nat.factorial N : ℝ) := by
      exact_mod_cast hmul
    linarith
  have hpow_r : (1 / r ^ (2 * N - 1)) * (Real.sin (ξ r) ^ (2 * N) / r) =
      (Real.sin (ξ r) / r) ^ (2 * N) := by
    rw [div_pow, show r ^ (2 * N) = r ^ (2 * N - 1) * r by
      rw [← pow_succ, show (2 * N - 1) + 1 = 2 * N by omega]]
    field_simp [hr.ne']
  have hpow_s2 : (Real.sin (ξ r) / r) ^ 2 * (Real.sin (ξ r) / r) ^ (2 * N - 2) =
      (Real.sin (ξ r) / r) ^ (2 * N) := by
    rw [← pow_add, show 2 + (2 * N - 2) = 2 * N by omega]
  rw [secondSubmodelRepairedRadialEq_apply, hmul_eq, hderiv_flux, hderiv_xi,
    Nat.mul_div_right N (by norm_num)]
  have ht1 : -(1 / r ^ (2 * N - 1)) * ((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) *
      K_sub * ((2 * (N : ℝ)) * α ^ 2 * Real.cos (ξ r) * (Real.sin (ξ r) ^ (2 * N) / r))) =
      -(2 * (Nat.factorial N : ℝ) ^ 2 * α ^ 2 * K_sub * Real.cos (ξ r) *
        (Real.sin (ξ r) / r) ^ (2 * N)) := by
    calc
      -(1 / r ^ (2 * N - 1)) * ((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * K_sub *
          ((2 * (N : ℝ)) * α ^ 2 * Real.cos (ξ r) * (Real.sin (ξ r) ^ (2 * N) / r))) =
          -((Nat.factorial (N - 1) : ℝ) * (2 * (N : ℝ))) * (Nat.factorial N : ℝ) *
            α ^ 2 * K_sub * Real.cos (ξ r) *
            ((1 / r ^ (2 * N - 1)) * (Real.sin (ξ r) ^ (2 * N) / r)) := by ring
      _ = _ := by rw [hfac_rel, hpow_r]; ring
  have ht2 : Real.cos (ξ r) * (Nat.factorial N : ℝ) ^ 2 *
      (K_sub * (-(α * (Real.sin (ξ r) / r))) ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
      (Real.sin (ξ r) / r) ^ (2 * N - 2) =
      (Nat.factorial N : ℝ) ^ 2 * Real.cos (ξ r) * (Real.sin (ξ r) / r) ^ (2 * N) *
        (K_half + α ^ 2 * K_sub) := by
    calc
      Real.cos (ξ r) * (Nat.factorial N : ℝ) ^ 2 *
          (K_sub * (-(α * (Real.sin (ξ r) / r))) ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (2 * N - 2) =
          (Nat.factorial N : ℝ) ^ 2 * Real.cos (ξ r) *
            ((Real.sin (ξ r) / r) ^ 2 * (Real.sin (ξ r) / r) ^ (2 * N - 2)) *
            (K_half + α ^ 2 * K_sub) := by ring
      _ = _ := by rw [hpow_s2]
  rw [ht1, ht2]; ring

/-- **Counterexample to omitted `(N - 1)!` in Appendix B.2 (``)**:
in `d = 6` (`N = 3`) with `w = ![1, 1, 2]` (`K₂ = 22`, `K₃ = 28`), `α = √(K₃ / K₂)`, and
`ξ(r) = 2 arctan((1 / r) ^ α)`, the repaired radial field equation vanishes identically on `(0, ∞)`,
whereas the printed equation (omitting `(N - 1)! = 2` on the first term) is strictly positive
at `r = 2`. -/
theorem erratum_appendixB2_missing_factorial_counterexample :
    let w : Fin 3 → ℤ := ![1, 1, 2]
    let K₂ : ℝ := windingK 6 2 w
    let K₃ : ℝ := windingK 6 3 w
    let α : ℝ := Real.sqrt (K₃ / K₂)
    let ξ : ℝ → ℝ := fun r ↦ 2 * Real.arctan ((1 / r) ^ α)
    K₂ = 22 ∧ K₃ = 28 ∧
      (∀ r > (0 : ℝ), secondSubmodelRepairedRadialEq 6 K₂ K₃ ξ r = 0) ∧
      0 < secondSubmodelPrintedRadialEq 6 K₂ K₃ ξ 2 ∧
      secondSubmodelPrintedRadialEq 6 K₂ K₃ ξ 2 ≠ 0 := by
  intro w K₂ K₃ α ξ
  have he1 : (MvPolynomial.esymm (Fin (6 / 2)) ℝ 1).eval (fun k ↦ (w k : ℝ) ^ 2) = 6 := by
    simp only [MvPolynomial.esymm_one, map_sum, MvPolynomial.eval_X]
    rw [Fin.sum_univ_three]
    simp [w]; norm_num
  have he2 : (MvPolynomial.esymm (Fin (6 / 2)) ℝ 2).eval (fun k ↦ (w k : ℝ) ^ 2) = 9 := by
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
    rw [show (Finset.univ : Finset (Fin (6 / 2))).powersetCard 2 =
        {{0, 1}, {0, 2}, {1, 2}} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    simp [w]; norm_num
  have he3 : (MvPolynomial.esymm (Fin (6 / 2)) ℝ 3).eval (fun k ↦ (w k : ℝ) ^ 2) = 4 := by
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
    rw [show (Finset.univ : Finset (Fin (6 / 2))).powersetCard 3 = {Finset.univ} by decide,
      Finset.sum_singleton, Fin.prod_univ_three]
    simp [w]; norm_num
  have hK2 : K₂ = 22 := by
    dsimp only [K₂]
    rw [windingK_even (by decide : Even 6), show (6 / 2 - 1 : ℕ) = 2 by rfl,
      show (2 + 1 : ℕ) = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.choose_succ_self_right, Nat.choose_self, Nat.choose_zero_right,
      Nat.cast_one, one_mul, MvPolynomial.esymm_zero, map_one, he1, he2]
    norm_num
  have hK3 : K₃ = 28 := by
    dsimp only [K₃]
    rw [windingK_even (by decide : Even 6), show (6 / 2 - 1 : ℕ) = 2 by rfl,
      show (3 + 1 : ℕ) = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.choose_eq_zero_of_lt (by decide : 2 < 3), Nat.cast_zero,
      zero_mul, zero_add, Nat.choose_self, Nat.choose_succ_self_right, Nat.choose_zero_right,
      Nat.cast_one, one_mul, he1, he2, he3]
    norm_num
  have hα_sq : α ^ 2 = K₃ / K₂ := Real.sq_sqrt (by rw [hK2, hK3]; norm_num)
  have hrep : ∀ r > (0 : ℝ), secondSubmodelRepairedRadialEq 6 K₂ K₃ ξ r = 0 := fun r hr ↦ by
    have h6 := secondSubmodelRepairedRadialEq_along_profile (N := 3) (by decide) K₂ K₃ α 1
      one_pos hr
    have hzero : K₃ - α ^ 2 * K₂ = 0 := by
      rw [hα_sq, hK2, hK3]; norm_num
    simpa only [show 2 * 3 = 6 by rfl, hzero, mul_zero] using h6
  have hflux2 :=
    secondSubmodel_flux_deriv (N := 3) (by decide) α 1 one_pos (by norm_num : (0 : ℝ) < 2)
  have hmul_pr : (fun t ↦ t ^ (6 - 1) * Real.sin (ξ t) * deriv ξ t *
      ((Nat.factorial (6 / 2) : ℝ) * K₂ * (Real.sin (ξ t) / t) ^ (6 - 2))) =
      fun t ↦ ((Nat.factorial 3 : ℝ) * K₂) *
        (t ^ (2 * 3 - 1) * Real.sin (ξ t) * deriv ξ t * (Real.sin (ξ t) / t) ^ (2 * 3 - 2)) := by
    ext t; ring
  have hmul_rep : (fun t ↦ t ^ (6 - 1) * Real.sin (ξ t) * deriv ξ t *
      ((Nat.factorial (6 / 2 - 1) : ℝ) * (Nat.factorial (6 / 2) : ℝ) *
        K₂ * (Real.sin (ξ t) / t) ^ (6 - 2))) =
      fun t ↦ ((Nat.factorial 2 : ℝ) * (Nat.factorial 3 : ℝ) * K₂) *
        (t ^ (2 * 3 - 1) * Real.sin (ξ t) * deriv ξ t * (Real.sin (ξ t) / t) ^ (2 * 3 - 2)) := by
    ext t; ring
  have hpr_sub_rep : secondSubmodelPrintedRadialEq 6 K₂ K₃ ξ 2 -
      secondSubmodelRepairedRadialEq 6 K₂ K₃ ξ 2 =
      36 * K₃ * Real.cos (ξ 2) * (Real.sin (ξ 2) / 2) ^ 6 := by
    rw [secondSubmodelPrintedRadialEq_apply, secondSubmodelRepairedRadialEq_apply, hmul_pr,
      hmul_rep, (hflux2.const_mul ((Nat.factorial 3 : ℝ) * K₂)).deriv,
      (hflux2.const_mul ((Nat.factorial 2 : ℝ) * (Nat.factorial 3 : ℝ) * K₂)).deriv]
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    have hpow2 : (1 / (2 : ℝ) ^ (6 - 1)) * (Real.sin (ξ 2) ^ (2 * 3) / 2) =
        (Real.sin (ξ 2) / 2) ^ 6 := by
      rw [div_pow]; ring
    have hK3_eq : α ^ 2 * K₂ = K₃ := by rw [hα_sq, hK2, hK3]; norm_num
    calc
      (-(1 / (2 : ℝ) ^ (6 - 1)) * ((Nat.factorial 3 : ℝ) * K₂ *
          ((2 * (3 : ℝ)) * α ^ 2 * Real.cos (ξ 2) * (Real.sin (ξ 2) ^ (2 * 3) / 2))) +
          Real.cos (ξ 2) * (Nat.factorial (6 / 2) : ℝ) ^ 2 *
            (K₂ * deriv ξ 2 ^ 2 + K₃ * (Real.sin (ξ 2) / 2) ^ 2) * (Real.sin (ξ 2) / 2) ^ (6 - 2)) -
        (-(1 / (2 : ℝ) ^ (6 - 1)) * ((Nat.factorial 2 : ℝ) * (Nat.factorial 3 : ℝ) * K₂ *
          ((2 * (3 : ℝ)) * α ^ 2 * Real.cos (ξ 2) * (Real.sin (ξ 2) ^ (2 * 3) / 2))) +
          Real.cos (ξ 2) * (Nat.factorial (6 / 2) : ℝ) ^ 2 *
            (K₂ * deriv ξ 2 ^ 2 + K₃ * (Real.sin (ξ 2) / 2) ^ 2) * (Real.sin (ξ 2) / 2) ^ (6 - 2)) =
          ((Nat.factorial 2 : ℝ) - 1) * (Nat.factorial 3 : ℝ) * (2 * (3 : ℝ)) *
            (α ^ 2 * K₂) * Real.cos (ξ 2) *
            ((1 / (2 : ℝ) ^ (6 - 1)) * (Real.sin (ξ 2) ^ (2 * 3) / 2)) := by ring
      _ = 36 * K₃ * Real.cos (ξ 2) * (Real.sin (ξ 2) / 2) ^ 6 := by
          rw [hfac2, hfac3, hK3_eq, hpow2]; ring
  have hpr_eq : secondSubmodelPrintedRadialEq 6 K₂ K₃ ξ 2 =
      36 * K₃ * Real.cos (ξ 2) * (Real.sin (ξ 2) / 2) ^ 6 := by
    have h0 := hrep 2 (by norm_num)
    linarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by rw [hK2, hK3]; norm_num)
  have hcos_pos : 0 < Real.cos (ξ 2) := by
    rw [show ξ 2 = 2 * Real.arctan (((1 : ℝ) / 2) ^ α) from rfl,
      cos_two_mul_arctan_rpow one_pos (by norm_num : (0 : ℝ) < 2), Real.one_rpow]
    have h2pos : 1 < (2 : ℝ) ^ (2 * α) := Real.one_lt_rpow (by norm_num) (by positivity)
    exact div_pos (by linarith) (by linarith)
  have hsin_pos : 0 < Real.sin (ξ 2) := by
    rw [show ξ 2 = 2 * Real.arctan (((1 : ℝ) / 2) ^ α) from rfl,
      sin_two_mul_arctan_rpow one_pos (by norm_num : (0 : ℝ) < 2), Real.one_rpow]
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) α)) (by positivity)
  have hpr_pos : 0 < secondSubmodelPrintedRadialEq 6 K₂ K₃ ξ 2 := by
    rw [hpr_eq]
    have hK3_pos : 0 < K₃ := by rw [hK3]; norm_num
    positivity
  exact ⟨hK2, hK3, hrep, hpr_pos, hpr_pos.ne'⟩

/-- **Counterexample to the Appendix B.2 reduced radial equation**:
at `d = 4` (`N = 2`, where `(N - 1)! = 1! = 1` so printed and repaired field equations agree),
with `w = ![1, 1]` (`K₁ = 3`, `K₂ = 3`), `α = 2`, `r₀ = 1`, `r = 2`, the true radial field
equation evaluates to `-138240 / 1419857` whereas the printed reduced equation (even reading the
exponent `a` as `α`) evaluates to `-1080 / 17`. -/
theorem erratum_appendixB2_reduced_eq_counterexample :
    let w : Fin 2 → ℤ := ![1, 1]
    let K₁ : ℝ := windingK 4 1 w
    let K₂ : ℝ := windingK 4 2 w
    let ξ : ℝ → ℝ := fun r ↦ 2 * Real.arctan ((1 / r) ^ (2 : ℝ))
    K₁ = 3 ∧ K₂ = 3 ∧
      secondSubmodelRepairedRadialEq 4 K₁ K₂ ξ 2 = -138240 / 1419857 ∧
      secondSubmodelPrintedRadialEq 4 K₁ K₂ ξ 2 = -138240 / 1419857 ∧
      secondSubmodelPrintedReducedEq 4 K₁ K₂ 2 1 2 = -1080 / 17 ∧
      secondSubmodelRepairedRadialEq 4 K₁ K₂ ξ 2 ≠
        secondSubmodelPrintedReducedEq 4 K₁ K₂ 2 1 2 := by
  intro w K₁ K₂ ξ
  have hK1 : K₁ = 3 := by
    dsimp only [K₁]
    rw [windingK_of_sq_eq_one (by decide) (fun k ↦ by fin_cases k <;> simp [w])]
    norm_num
  have hK2 : K₂ = 3 := by
    dsimp only [K₂]
    rw [windingK_of_sq_eq_one (by decide) (fun k ↦ by fin_cases k <;> simp [w])]
    norm_num
  have hsin2 : Real.sin (ξ 2) = 8 / 17 := by
    rw [show ξ 2 = 2 * Real.arctan (((1 : ℝ) / 2) ^ (2 : ℝ)) from rfl,
      sin_two_mul_arctan_rpow one_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hcos2 : Real.cos (ξ 2) = 15 / 17 := by
    rw [show ξ 2 = 2 * Real.arctan (((1 : ℝ) / 2) ^ (2 : ℝ)) from rfl,
      cos_two_mul_arctan_rpow one_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hrep : secondSubmodelRepairedRadialEq 4 K₁ K₂ ξ 2 = -138240 / 1419857 := by
    have h4 := secondSubmodelRepairedRadialEq_along_profile (N := 2) (by decide) K₁ K₂ 2 1
      one_pos (by norm_num : (0 : ℝ) < 2)
    rw [show 2 * 2 = 4 by rfl] at h4
    rw [h4, hK1, hK2, hcos2, hsin2]
    norm_num [Nat.factorial]
  have hpr_eq : secondSubmodelPrintedRadialEq 4 K₁ K₂ ξ 2 = -138240 / 1419857 := by
    have hsame : secondSubmodelPrintedRadialEq 4 K₁ K₂ ξ 2 =
        secondSubmodelRepairedRadialEq 4 K₁ K₂ ξ 2 := by
      simp only [secondSubmodelPrintedRadialEq_apply, secondSubmodelRepairedRadialEq_apply,
        show (4 / 2 - 1 : ℕ) = 1 by rfl, Nat.factorial_one, Nat.cast_one, one_mul]
    rw [hsame, hrep]
  have hred : secondSubmodelPrintedReducedEq 4 K₁ K₂ 2 1 2 = -1080 / 17 := by
    rw [secondSubmodelPrintedReducedEq_apply, hK1, hK2]
    norm_num
  refine ⟨hK1, hK2, hrep, hpr_eq, hred, ?_⟩
  rw [hrep, hred]; norm_num

end AppendixBErratum


/-! ### 8. Appendix B.2 Non-Separation of Covariant Angular Equations (`L591`) -/

section AppendixB2AngularErratum

private lemma contDiffAt_arctan_inv_rpow {α r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ 2 * Real.arctan ((1 / t) ^ α)) r := by
  have hinv : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 : ℝ) / t) r :=
    contDiffAt_const.div contDiffAt_id hr.ne'
  have hrpow : ContDiffAt ℝ 2 (fun t : ℝ ↦ ((1 : ℝ) / t) ^ α) r :=
    hinv.rpow_const_of_ne (div_pos one_pos hr).ne'
  exact contDiffAt_const.mul ((Real.contDiff_arctan.contDiffAt).comp r hrpow)

/-- **Counterexample to Appendix B.2 covariant angular separation (`L591`)**:
in `d = 4` (`N = 2`) with `w = ![1, 2]` (`B = 2`, `K₁ = 6`, `K₂ = 9`, `α = √(3 / 2)`), along the
second-submodel Bogomolnyi profile `ξ(r) = 2 * arctan ((1 / r) ^ α)` on the regular polyspherical
point `(r, θ₀, φ₀) = (r, ![π / 4], ![0, 0])`, the radial equation (`c = 0`) vanishes identically
for all `r > 0`, whereas the full covariant Euler–Lagrange PDE `\eqref{dynEq2}` (`c = 1, 3`) is
strictly nonzero at `r = 1` (`(15 / 2) * √2` and `-(15 / 2) * √2`), refuting the claim at
`arXiv:2108.08694v3` line 591 that all `d + 1` equations reduce to `secondSubmodelRadialEL = 0`
up to angular factors when `|w_j| ≠ 1`. -/
theorem erratum_appendixB2_angular_equation_counterexample :
    let w : Fin 2 → ℤ := ![1, 2]
    let K₁ := windingK 4 1 (w ∘ Fin.cast (by omega))
    let K₂ := windingK 4 2 (w ∘ Fin.cast (by omega))
    let α := Real.sqrt (K₂ / K₁)
    let ξ : ℝ → ℝ := fun r ↦ 2 * Real.arctan ((1 / r) ^ α)
    let θ₀ : Fin 1 → ℝ := ![Real.pi / 4]
    let φ₀ : Fin 2 → ℝ := ![0, 0]
    let xOf : ℝ → EuclideanSpace ℝ (Fin 4) := fun r ↦
      evenCoordMap 2 (by decide)
        (WithLp.toLp 2 (fun k : Fin 4 ↦
          if h0 : k.val = 0 then r
          else if h : k.val < 2 then θ₀ ⟨k.val - 1, by omega⟩
          else φ₀ ⟨k.val - 2, by omega⟩))
    (K₁ = 6 ∧ K₂ = 9 ∧ α = Real.sqrt (3 / 2)) ∧
    (∀ r > (0 : ℝ),
      secondSubmodelRadialEL 2 K₁ K₂ ξ r = 0 ∧
      covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
        (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf r) 0 = 0) ∧
    (secondSubmodelAngularResidual 2 w θ₀ ξ 1 0 = 15 ∧
      secondSubmodelAngularResidual 2 w θ₀ ξ 1 1 = -15) ∧
    (covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
        (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf 1) 1 = (15 / 2) * Real.sqrt 2 ∧
      covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
        (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf 1) 1 ≠ 0 ∧
      covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
        (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf 1) 3 = -((15 / 2) * Real.sqrt 2) ∧
      covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
        (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf 1) 3 ≠ 0) := by
  intro w K₁ K₂ α ξ θ₀ φ₀ xOf
  have hw : ∀ j : Fin 2, w j ≠ 0 := fun j ↦ by fin_cases j <;> decide
  have hK1 : K₁ = 6 := by
    dsimp only [K₁]
    rw [show w ∘ Fin.cast (by omega : 4 / 2 = 2) = w from rfl,
      windingK_even (by decide : Even 4)]
    simp [Finset.sum_range_succ, MvPolynomial.esymm_one, Fin.sum_univ_two, w]; norm_num
  have hK2 : K₂ = 9 := by
    dsimp only [K₂]
    rw [show w ∘ Fin.cast (by omega : 4 / 2 = 2) = w from rfl,
      windingK_even (by decide : Even 4)]
    simp only [Nat.reduceDiv, Nat.reduceSub, Finset.sum_range_succ,
      Nat.choose_eq_zero_of_lt (by decide : 1 < 2), Nat.cast_zero, zero_mul,
      Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, MvPolynomial.esymm_one,
      Fin.sum_univ_two]
    have he2 : (MvPolynomial.esymm (Fin 2) ℝ 2).eval (fun k ↦ (w k : ℝ) ^ 2) = 4 := by
      rw [MvPolynomial.esymm,
        show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by decide,
        map_sum, Finset.sum_singleton, map_prod, Fin.prod_univ_two]
      simp [w]; norm_num
    rw [he2]; simp [w]; norm_num
  have hα : α = Real.sqrt (3 / 2) := by
    dsimp only [α]; rw [hK1, hK2, show (9 : ℝ) / 6 = 3 / 2 by norm_num]
  have hα_sq : α ^ 2 = 3 / 2 := by rw [hα, Real.sq_sqrt (by norm_num)]
  have hθ₀ : ∀ a : Fin 1, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2) := fun a ↦ by
    obtain ⟨i, hi⟩ := a
    obtain rfl : i = 0 := by omega
    change Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2)
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hrad_all : ∀ r > (0 : ℝ),
      secondSubmodelRadialEL 2 K₁ K₂ ξ r = 0 ∧
      covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
        (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf r) 0 = 0 := fun r hr ↦ by
    have hrad := secondSubmodelRadialEL_winding_eq_zero (N := 2) (by decide)
      (w ∘ Fin.cast (by omega)) (fun j ↦ hw _) one_pos hr
    have hEL0 := covariantProjectedEL_secondSubmodel_zero (N := 2) (by decide) 1 ξ w φ₀
      hr hθ₀ (contDiffAt_arctan_inv_rpow hr)
    dsimp only at hEL0
    have hEL0' : covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
        (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf r) 0 =
        1 * secondSubmodelRadialEL 2 K₁ K₂ ξ r := hEL0
    rw [hrad, mul_zero] at hEL0'
    exact ⟨hrad, hEL0'⟩
  have hsin1 : Real.sin (ξ 1) = 1 := by
    rw [show ξ 1 = Real.pi / 2 by
      dsimp only [ξ]; rw [div_one, Real.one_rpow, Real.arctan_one]; ring, Real.sin_pi_div_two]
  have hcos1 : Real.cos (ξ 1) = 0 := by
    rw [show ξ 1 = Real.pi / 2 by
      dsimp only [ξ]; rw [div_one, Real.one_rpow, Real.arctan_one]; ring, Real.cos_pi_div_two]
  have hd1 : deriv ξ 1 ^ 2 = 3 / 2 := by
    have hd := (hasDerivAt_arctan_profile (α := α) one_pos one_pos).deriv
    change deriv ξ 1 = -(α * (Real.sin (ξ 1) / 1)) at hd
    rw [hd, hsin1, div_one, mul_one, neg_sq, hα_sq]
  have hμ0 : Geometry.Polyspherical.polysphericalCosineEven 2 θ₀ 0 ^ 2 = 1 / 2 := by
    rw [Geometry.Polyspherical.polysphericalCosineEven_succ,
      Geometry.Polyspherical.hypersphericalDirection_succ_zero]
    change Real.cos (Real.pi / 4) ^ 2 = 1 / 2
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hμ1 : Geometry.Polyspherical.polysphericalCosineEven 2 θ₀ 1 ^ 2 = 1 / 2 := by
    rw [Geometry.Polyspherical.polysphericalCosineEven_succ,
      show (1 : Fin 2) = Fin.succ 0 by rfl,
      Geometry.Polyspherical.hypersphericalDirection_succ_succ,
      Geometry.Polyspherical.hypersphericalDirection_zero]
    change (Real.sin (Real.pi / 4) * 1) ^ 2 = 1 / 2
    rw [Real.sin_pi_div_four, mul_one, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hres0 : secondSubmodelAngularResidual 2 w θ₀ ξ 1 0 = 15 := by
    rw [secondSubmodelAngularResidual_dimFour_eq, hsin1, div_one, one_pow, one_mul, one_mul,
      hd1, hμ0]
    simp [w]; norm_num
  have hres1 : secondSubmodelAngularResidual 2 w θ₀ ξ 1 1 = -15 := by
    rw [secondSubmodelAngularResidual_dimFour_eq, hsin1, div_one, one_pow, one_mul, one_mul,
      hd1, hμ1]
    simp [w]; norm_num
  have hn0 : hedgehogUnitVecEven 2 w θ₀ φ₀ 0 = Real.sqrt 2 / 2 := by
    rw [hedgehogUnitVecEven_def,
      show (0 : Fin 4) = ⟨2 * (0 : Fin 2).val, by omega⟩ from rfl,
      Geometry.Polyspherical.polysphericalEven_apply_even 2 1 θ₀ _ 0,
      Geometry.Polyspherical.polysphericalCosineEven_succ,
      Geometry.Polyspherical.hypersphericalDirection_succ_zero]
    simp [θ₀, φ₀, Real.cos_pi_div_four]
  have hn2 : hedgehogUnitVecEven 2 w θ₀ φ₀ 2 = Real.sqrt 2 / 2 := by
    have h2 := Geometry.Polyspherical.polysphericalEven_apply_even 2 1 θ₀
      (fun i ↦ (w i : ℝ) * φ₀ i) 1
    dsimp only at h2
    have hdir : Geometry.Polyspherical.hypersphericalDirection 1 θ₀ 1 = Real.sin (θ₀ 0) := by
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl,
        Geometry.Polyspherical.hypersphericalDirection_succ_succ,
        Geometry.Polyspherical.hypersphericalDirection_zero, mul_one]
    rw [hedgehogUnitVecEven_def,
      show (2 : Fin 4) = ⟨2 * (1 : Fin 2).val, by omega⟩ from rfl, h2,
      Geometry.Polyspherical.polysphericalCosineEven_succ, hdir]
    simp [θ₀, φ₀, Real.sin_pi_div_four]
  have hEL1 : covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
      (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf 1) 1 = (15 / 2) * Real.sqrt 2 := by
    have hs := covariantProjectedEL_secondSubmodel_succ (N := 2) (by decide) 1 ξ w φ₀
      one_pos hθ₀ (contDiffAt_arctan_inv_rpow one_pos) 0
    dsimp only at hs
    change Real.sin (ξ 1) * covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
        (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf 1) 1 +
      Real.cos (ξ 1) * hedgehogUnitVecEven 2 w θ₀ φ₀ 0 *
        covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
          (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf 1) 0 =
      1 * ((Real.sin (ξ 1) / 1) ^ 2 * hedgehogUnitVecEven 2 w θ₀ φ₀ 0 *
        secondSubmodelAngularResidual 2 w θ₀ ξ 1 0) at hs
    rw [hsin1, hcos1, zero_mul, zero_mul, add_zero, one_mul, one_mul, div_one, one_pow,
      one_mul, hn0, hres0] at hs
    rw [hs]; ring
  have hEL3 : covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
      (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf 1) 3 = -((15 / 2) * Real.sqrt 2) := by
    have hs := covariantProjectedEL_secondSubmodel_succ (N := 2) (by decide) 1 ξ w φ₀
      one_pos hθ₀ (contDiffAt_arctan_inv_rpow one_pos) 2
    dsimp only at hs
    change Real.sin (ξ 1) * covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
        (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf 1) 3 +
      Real.cos (ξ 1) * hedgehogUnitVecEven 2 w θ₀ φ₀ 2 *
        covariantProjectedEL 4 2 0 1 (fun _ ↦ 0)
          (hedgehogChartEven 2 (by decide) ξ w φ₀) (xOf 1) 0 =
      1 * ((Real.sin (ξ 1) / 1) ^ 2 * hedgehogUnitVecEven 2 w θ₀ φ₀ 2 *
        secondSubmodelAngularResidual 2 w θ₀ ξ 1 1) at hs
    rw [hsin1, hcos1, zero_mul, zero_mul, add_zero, one_mul, one_mul, div_one, one_pow,
      one_mul, hn2, hres1] at hs
    rw [hs]; ring
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨⟨hK1, hK2, hα⟩, hrad_all, ⟨hres0, hres1⟩, hEL1, by rw [hEL1]; positivity,
    hEL3, by rw [hEL3]; linarith⟩

end AppendixB2AngularErratum

/-! ### 9. Appendix C Stress-Energy Tensor Omitted `γ_N` (`L650–659`) -/

section AppendixCErratum

/-- Printed first polar stress-energy component formula `\eqref{nonvanishTpol}` for
`T^{(2)}_{22}` (`arXiv:2108.08694v3` eq. (650)–(652), 0-indexed `k = 1` where `g_{22} = r^2`),
which omits the coupling factor `γ_N` (guarding `C^{N-2}_{-1} = 0`). -/
noncomputable def secondSubmodelPrintedPolarStress (N : ℕ) (w : Fin N → ℤ)
    (xiDeriv sinDivR r : ℝ) : ℝ :=
  -(r ^ 2) *
    (xiDeriv ^ 2 * sinDivR ^ (2 * (N - 1)) *
        ∑ i ∈ Finset.range N, ((Nat.choose (N - 2) (N - 1 - i) : ℝ) -
            if i < N - 1 then (Nat.choose (N - 2) (N - 2 - i) : ℝ) else 0) *
          (MvPolynomial.esymm (Fin N) ℝ i).eval (fun j ↦ (w j : ℝ) ^ 2) +
      sinDivR ^ (2 * N) *
        ∑ i ∈ Finset.range (N + 1), ((Nat.choose (N - 2) (N - i) : ℝ) -
            if i < N then (Nat.choose (N - 2) (N - 1 - i) : ℝ) else 0) *
          (MvPolynomial.esymm (Fin N) ℝ i).eval (fun j ↦ (w j : ℝ) ^ 2))

theorem secondSubmodelPrintedPolarStress_def (N : ℕ) (w : Fin N → ℤ)
    (xiDeriv sinDivR r : ℝ) :
    secondSubmodelPrintedPolarStress N w xiDeriv sinDivR r =
      -(r ^ 2) *
        (xiDeriv ^ 2 * sinDivR ^ (2 * (N - 1)) *
            ∑ i ∈ Finset.range N, ((Nat.choose (N - 2) (N - 1 - i) : ℝ) -
                if i < N - 1 then (Nat.choose (N - 2) (N - 2 - i) : ℝ) else 0) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (fun j ↦ (w j : ℝ) ^ 2) +
          sinDivR ^ (2 * N) *
            ∑ i ∈ Finset.range (N + 1), ((Nat.choose (N - 2) (N - i) : ℝ) -
                if i < N then (Nat.choose (N - 2) (N - 1 - i) : ℝ) else 0) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (fun j ↦ (w j : ℝ) ^ 2)) := by rfl

@[simp]
theorem secondSubmodelPrintedPolarStress_apply (N : ℕ) (w : Fin N → ℤ)
    (xiDeriv sinDivR r : ℝ) :
    secondSubmodelPrintedPolarStress N w xiDeriv sinDivR r =
      -(r ^ 2) *
        (xiDeriv ^ 2 * sinDivR ^ (2 * (N - 1)) *
            ∑ i ∈ Finset.range N, ((Nat.choose (N - 2) (N - 1 - i) : ℝ) -
                if i < N - 1 then (Nat.choose (N - 2) (N - 2 - i) : ℝ) else 0) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (fun j ↦ (w j : ℝ) ^ 2) +
          sinDivR ^ (2 * N) *
            ∑ i ∈ Finset.range (N + 1), ((Nat.choose (N - 2) (N - i) : ℝ) -
                if i < N then (Nat.choose (N - 2) (N - 1 - i) : ℝ) else 0) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (fun j ↦ (w j : ℝ) ^ 2)) := by rfl

/-- Printed azimuthal stress-energy component formula `\eqref{nonvanishTazi}`
(`arXiv:2108.08694v3` eq. (657)–(659)), omitting the coupling factor `γ_N`. -/
noncomputable def secondSubmodelPrintedAzimuthStress (N : ℕ) (w : Fin N → ℤ)
    (xiDeriv sinDivR : ℝ) (g : Fin (2 * N) → ℝ) (k : Fin (2 * N)) : ℝ :=
  let j : Fin N := ⟨k.val - N, by have := k.isLt; omega⟩;
  let wSq : Fin N → ℝ := fun m ↦ (w m : ℝ) ^ 2;
  -g k *
    (xiDeriv ^ 2 * sinDivR ^ (2 * (N - 1)) *
        ∑ i ∈ Finset.range N, (Nat.choose (N - 1) (N - 1 - i) : ℝ) *
          (MvPolynomial.esymm (Fin N) ℝ i).eval (Function.update wSq j (-wSq j)) +
      sinDivR ^ (2 * N) *
        ∑ i ∈ Finset.range (N + 1), (Nat.choose (N - 1) (N - i) : ℝ) *
          (MvPolynomial.esymm (Fin N) ℝ i).eval (Function.update wSq j (-wSq j)))

theorem secondSubmodelPrintedAzimuthStress_def (N : ℕ) (w : Fin N → ℤ)
    (xiDeriv sinDivR : ℝ) (g : Fin (2 * N) → ℝ) (k : Fin (2 * N)) :
    secondSubmodelPrintedAzimuthStress N w xiDeriv sinDivR g k =
      let j : Fin N := ⟨k.val - N, by have := k.isLt; omega⟩;
      let wSq : Fin N → ℝ := fun m ↦ (w m : ℝ) ^ 2;
      -g k *
        (xiDeriv ^ 2 * sinDivR ^ (2 * (N - 1)) *
            ∑ i ∈ Finset.range N, (Nat.choose (N - 1) (N - 1 - i) : ℝ) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (Function.update wSq j (-wSq j)) +
          sinDivR ^ (2 * N) *
            ∑ i ∈ Finset.range (N + 1), (Nat.choose (N - 1) (N - i) : ℝ) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (Function.update wSq j (-wSq j))) := by
  rfl

@[simp]
theorem secondSubmodelPrintedAzimuthStress_apply (N : ℕ) (w : Fin N → ℤ)
    (xiDeriv sinDivR : ℝ) (g : Fin (2 * N) → ℝ) (k : Fin (2 * N)) :
    secondSubmodelPrintedAzimuthStress N w xiDeriv sinDivR g k =
      let j : Fin N := ⟨k.val - N, by have := k.isLt; omega⟩;
      let wSq : Fin N → ℝ := fun m ↦ (w m : ℝ) ^ 2;
      -g k *
        (xiDeriv ^ 2 * sinDivR ^ (2 * (N - 1)) *
            ∑ i ∈ Finset.range N, (Nat.choose (N - 1) (N - 1 - i) : ℝ) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (Function.update wSq j (-wSq j)) +
          sinDivR ^ (2 * N) *
            ∑ i ∈ Finset.range (N + 1), (Nat.choose (N - 1) (N - i) : ℝ) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (Function.update wSq j (-wSq j))) := by
  rfl

/-- **Counterexample to Appendix C omitted `γ_N` (`L650–659`)**:
in `d = 4` (`N = 2`) with `γ₂ = 2`, `w = ![1, 2]`, `θ = ![π / 4]`, along the Bogomolnyi
profile `ξ(r) = 2 * arctan ((1 / r) ^ √(3 / 2))` at `r = 1` on the canonical polyspherical
metric `g = Geometry.Polyspherical.polysphericalMetricEvenDiag 2 1 θ`, the true stress components
are `T^{(2)}_{22} = -10` (0-indexed `k = 1`) and `T^{(2)}_{44} = 10` (0-indexed `k = 3`),
whereas printed `\eqref{nonvanishTpol}` and `\eqref{nonvanishTazi}` evaluate to `-5 ≠ -10` and
`5 ≠ 10`. -/
theorem erratum_appendixC_missing_gammaN_counterexample :
    let w : Fin 2 → ℤ := ![1, 2]
    let θ : Fin 1 → ℝ := ![Real.pi / 4]
    let g := Geometry.Polyspherical.polysphericalMetricEvenDiag 2 1 θ
    let γ : ℕ → ℝ := fun n ↦ if n = 2 then 2 else 0
    let α := Real.sqrt (3 / 2)
    let ξ : ℝ → ℝ := fun r ↦ 2 * Real.arctan ((1 / r) ^ α)
    let lam := hedgehogStrainEigenvaluesEven 2 w (deriv ξ 1) (Real.sin (ξ 1) / 1)
    (skyrmeStressDiag 4 0 γ 0 g lam 1 = -10 ∧
      secondSubmodelPrintedPolarStress 2 w (deriv ξ 1) (Real.sin (ξ 1) / 1) 1 = -5 ∧
      skyrmeStressDiag 4 0 γ 0 g lam 1 ≠
        secondSubmodelPrintedPolarStress 2 w (deriv ξ 1) (Real.sin (ξ 1) / 1) 1) ∧
    (skyrmeStressDiag 4 0 γ 0 g lam 3 = 10 ∧
      secondSubmodelPrintedAzimuthStress 2 w (deriv ξ 1) (Real.sin (ξ 1) / 1) g 3 = 5 ∧
      skyrmeStressDiag 4 0 γ 0 g lam 3 ≠
        secondSubmodelPrintedAzimuthStress 2 w (deriv ξ 1) (Real.sin (ξ 1) / 1) g 3) := by
  intro w θ g γ α ξ lam
  have hg1 : g 1 = 1 := by
    dsimp only [g]
    rw [show (1 : Fin 4) = ⟨(0 : Fin 1).val + 1, by omega⟩ from rfl,
      Geometry.Polyspherical.polysphericalMetricEvenDiag_apply_polar,
      show Finset.univ.filter (fun c : Fin 1 ↦ c.val < (0 : Fin 1).val) = ∅ by decide,
      Finset.prod_empty]
    norm_num
  have hg3 : g 3 = 1 / 2 := by
    dsimp only [g]
    rw [show (3 : Fin 4) = ⟨(1 : Fin 2).val + 2, by omega⟩ from rfl,
      Geometry.Polyspherical.polysphericalMetricEvenDiag_apply_azim,
      Geometry.Polyspherical.polysphericalCosineEven_succ,
      show (1 : Fin 2) = Fin.succ 0 by rfl,
      Geometry.Polyspherical.hypersphericalDirection_succ_succ,
      Geometry.Polyspherical.hypersphericalDirection_zero]
    change 1 ^ 2 * (Real.sin (Real.pi / 4) * 1) ^ 2 = 1 / 2
    rw [one_pow, one_mul, mul_one, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hγ : ∀ n ∈ Finset.Icc 1 4, n ≠ 2 → γ n = 0 :=
    fun n _ hn ↦ ite_eq_right_iff.mpr fun h ↦ (hn h).elim
  let γ1 : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 0
  have hγ1 : ∀ n ∈ Finset.Icc 1 4, n ≠ 2 → γ1 n = 0 :=
    fun n _ hn ↦ ite_eq_right_iff.mpr fun h ↦ (hn h).elim
  have hwit := secondSubmodel_dimFour_stress_witness γ hγ g
  have hwit1 := secondSubmodel_dimFour_stress_witness γ1 hγ1 g
  dsimp only at hwit hwit1
  have hα_eq : α = Real.sqrt (windingK 4 2 (w ∘ Fin.cast (by omega)) /
      windingK 4 1 (w ∘ Fin.cast (by omega))) := by
    rw [hwit.1.1, hwit.1.2.1]; dsimp only [α]; norm_num
  have hlam_eq : lam = hedgehogStrainEigenvaluesEven 2 w
      (deriv (fun t ↦ 2 * Real.arctan ((1 / t) ^ Real.sqrt
        (windingK 4 2 (w ∘ Fin.cast (by omega)) /
          windingK 4 1 (w ∘ Fin.cast (by omega))))) 1)
      (Real.sin (2 * Real.arctan ((1 / 1) ^ Real.sqrt
        (windingK 4 2 (w ∘ Fin.cast (by omega)) /
          windingK 4 1 (w ∘ Fin.cast (by omega))))) / 1) := by
    simp only [lam, ξ, ← hα_eq]
  have hT1 : skyrmeStressDiag 4 0 γ 0 g lam 1 = -10 := by
    rw [hlam_eq, hwit.2.2.1, hg1]; simp [γ]; norm_num
  have hT3 : skyrmeStressDiag 4 0 γ 0 g lam 3 = 10 := by
    rw [hlam_eq, hwit.2.2.2.2, hg3]; simp [γ]
  have hpr_pol : secondSubmodelPrintedPolarStress 2 w (deriv ξ 1) (Real.sin (ξ 1) / 1) 1 = -5 := by
    have hp := secondSubmodel_skyrmeStressDiag_hedgehogEven_polar (N := 2) (by decide) γ1 hγ1 w
      (deriv ξ 1) (Real.sin (ξ 1) / 1) g (k := 1) (by decide) (by decide)
    have hmatch : secondSubmodelPrintedPolarStress 2 w (deriv ξ 1) (Real.sin (ξ 1) / 1) 1 =
        skyrmeStressDiag 4 0 γ1 0 g lam 1 := by
      rw [hp, secondSubmodelPrintedPolarStress_apply, hg1]; simp [γ1]
    rw [hmatch, hlam_eq, hwit1.2.2.1, hg1]; simp [γ1]
  have hpr_az :
      secondSubmodelPrintedAzimuthStress 2 w (deriv ξ 1) (Real.sin (ξ 1) / 1) g 3 = 5 := by
    have ha := secondSubmodel_skyrmeStressDiag_hedgehogEven_azimuth (N := 2) (by decide) γ1 hγ1 w
      (deriv ξ 1) (Real.sin (ξ 1) / 1) g (k := 3) (by decide)
    dsimp only at ha
    have hmatch : secondSubmodelPrintedAzimuthStress 2 w (deriv ξ 1) (Real.sin (ξ 1) / 1) g 3 =
        skyrmeStressDiag 4 0 γ1 0 g lam 3 := by
      rw [ha, secondSubmodelPrintedAzimuthStress_apply]; simp [γ1]
    rw [hmatch, hlam_eq, hwit1.2.2.2.2, hg3]; simp [γ1]; norm_num
  exact ⟨⟨hT1, hpr_pol, by rw [hT1, hpr_pol]; norm_num⟩,
    ⟨hT3, hpr_az, by rw [hT3, hpr_az]; norm_num⟩⟩

end AppendixCErratum

end Papers.arxiv_2108_08694
