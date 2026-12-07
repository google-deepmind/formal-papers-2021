module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovic Righetti, Jonas Buchli, Auke J.
   Ijspeert, "Slow-fast dynamics of strongly coupled adaptive frequency oscillators",
   arXiv:2108.07423, https://arxiv.org/abs/2108.07423, DOI: https://doi.org/10.1137/20m1357755.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Slow-Fast Maps for Adaptive Frequency Oscillators under Periodic Inputs

This module formalizes the discrete-map convergence analysis for periodic inputs in
Righetti, Buchli, and Ijspeert, *Slow-fast dynamics of strongly coupled adaptive frequency
oscillators* (`arXiv:2108.07423`), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* Simple cosine forcing: one-event linear discrete maps `cosineMapPlus` and `cosineMapMinus`,
  unique fixed points `cosineFixedPlus` and `cosineFixedMinus`, exact oscillation amplitude
  `π`, exact `n`-th iterate and midpoint exponential convergence formulas, global asymptotic
  stability, sharp global bounds, exact hyperbolic cotangent average formula, non-asymptotic
  and asymptotic `O(λ π / (2 ωF))` error estimates.
* General periodic forcing: single-event maps `stepMapPlus` and `stepMapMinus`, exact
  `N`-crossing period-return maps `periodMapPlus` and `periodMapMinus`, counterexample showing
  that replacing `ω_n^-` by `ω_n^+` in the second single-event update fails to reproduce
  `periodMapMinus`, unique exponentially stable fixed points, small-`λ` average limit
  `ωF * N / 2`, and parity of non-extremum zero crossings for continuous periodic inputs.
* Strictly positive inputs: absence of sign changes keeps even-index critical manifolds
  attracting everywhere and drives `ω(t) → 0` exponentially along the critical slow flow.
-/

public section

namespace Papers.arxiv_2108_07423

noncomputable section

open Filter Topology Asymptotics

/-! ### Affine contraction helpers -/

private lemma exp_ne_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.exp x ≠ 1 :=
  fun h ↦ hx (Real.exp_injective (h.trans Real.exp_zero.symm))

private lemma affine_iterate {r b ω₀ ωb : ℝ} (hfix : ωb * r + b = ωb) (n : ℕ) :
    (fun ω ↦ ω * r + b)^[n] ω₀ = (ω₀ - ωb) * r ^ n + ωb := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    linear_combination hfix

private lemma affine_global_stability {r b ωb : ℝ} (hfix : ωb * r + b = ωb)
    (hr0 : 0 < r) (hr1 : r < 1) (ω₀ : ℝ) :
    (∀ n : ℕ, |(fun ω ↦ ω * r + b)^[n] ω₀ - ωb| = |ω₀ - ωb| * r ^ n) ∧
    (∀ n : ℕ, |(fun ω ↦ ω * r + b)^[n] ω₀ - ωb| ≤ |ω₀ - ωb|) ∧
    Tendsto (fun n : ℕ ↦ (fun ω ↦ ω * r + b)^[n] ω₀) atTop (𝓝 ωb) := by
  have hdist : ∀ n : ℕ, |(fun ω ↦ ω * r + b)^[n] ω₀ - ωb| = |ω₀ - ωb| * r ^ n := by
    intro n
    rw [affine_iterate hfix n, add_sub_cancel_right, abs_mul, abs_of_pos (pow_pos hr0 n)]
  refine ⟨hdist, fun n ↦ ?_, ?_⟩
  · rw [hdist n]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr0.le hr1.le)
  · have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (ω₀ - ωb)).add
      (tendsto_const_nhds (x := ωb))
    simp only [mul_zero, zero_add] at hlim
    exact hlim.congr fun n ↦ (affine_iterate hfix n).symm

private lemma period_affine_fixed_iff {lam T S : ℝ} (h : lam * T ≠ 0) (ω : ℝ) :
    ω * Real.exp (-lam * T) + Real.pi * Real.exp (-lam * T) * S = ω ↔
      ω = Real.pi / (Real.exp (lam * T) - 1) * S := by
  have hden : Real.exp (lam * T) - 1 ≠ 0 := sub_ne_zero.mpr (exp_ne_one_of_ne_zero h)
  have hexp : Real.exp (lam * T) ≠ 0 := (Real.exp_pos _).ne'
  rw [neg_mul, Real.exp_neg]
  constructor
  · intro heq
    have hmul : (ω * (Real.exp (lam * T))⁻¹ + Real.pi * (Real.exp (lam * T))⁻¹ * S) *
        Real.exp (lam * T) = ω * Real.exp (lam * T) := congrArg (· * Real.exp (lam * T)) heq
    have h1 : ω + Real.pi * S = ω * Real.exp (lam * T) := by
      have : (ω * (Real.exp (lam * T))⁻¹ + Real.pi * (Real.exp (lam * T))⁻¹ * S) *
          Real.exp (lam * T) = ω + Real.pi * S := by field_simp [hexp]
      linarith
    have h2 : ω * (Real.exp (lam * T) - 1) = Real.pi * S := by linarith
    calc
      ω = Real.pi * S / (Real.exp (lam * T) - 1) := (eq_div_iff hden).mpr h2
      _ = Real.pi / (Real.exp (lam * T) - 1) * S := by ring
  · intro heq
    rw [heq]
    field_simp [hden, hexp]
    ring

/-! ### Simple cosine discrete maps -/

/-- Discrete slow-then-fast update map for a cosine input of frequency `ωF` and decay rate
`lam`: `ω ↦ ω * exp (-(lam * π / ωF)) + π`. -/
@[expose] def cosineMapPlus (lam ωF ω : ℝ) : ℝ :=
  ω * Real.exp (-(lam * Real.pi / ωF)) + Real.pi

/-- Definitional equation for `cosineMapPlus`. -/
theorem cosineMapPlus_def :
    cosineMapPlus = fun lam ωF ω ↦ ω * Real.exp (-(lam * Real.pi / ωF)) + Real.pi := rfl

/-- Evaluation of `cosineMapPlus`. -/
@[simp]
theorem cosineMapPlus_apply (lam ωF ω : ℝ) :
    cosineMapPlus lam ωF ω = ω * Real.exp (-(lam * Real.pi / ωF)) + Real.pi := rfl

/-- Discrete fast-then-slow update map for a cosine input of frequency `ωF` and decay rate
`lam`: `ω ↦ (π + ω) * exp (-(lam * π / ωF))`. -/
@[expose] def cosineMapMinus (lam ωF ω : ℝ) : ℝ :=
  (Real.pi + ω) * Real.exp (-(lam * Real.pi / ωF))

/-- Definitional equation for `cosineMapMinus`. -/
theorem cosineMapMinus_def :
    cosineMapMinus = fun lam ωF ω ↦ (Real.pi + ω) * Real.exp (-(lam * Real.pi / ωF)) := rfl

/-- Evaluation of `cosineMapMinus`. -/
@[simp]
theorem cosineMapMinus_apply (lam ωF ω : ℝ) :
    cosineMapMinus lam ωF ω = (Real.pi + ω) * Real.exp (-(lam * Real.pi / ωF)) := rfl

/-- Fixed point of `cosineMapPlus lam ωF`. -/
@[expose] def cosineFixedPlus (lam ωF : ℝ) : ℝ :=
  Real.pi / (1 - Real.exp (-(lam * Real.pi / ωF)))

/-- Definitional equation for `cosineFixedPlus`. -/
theorem cosineFixedPlus_def :
    cosineFixedPlus = fun lam ωF ↦ Real.pi / (1 - Real.exp (-(lam * Real.pi / ωF))) := rfl

/-- Evaluation of `cosineFixedPlus`. -/
@[simp]
theorem cosineFixedPlus_apply (lam ωF : ℝ) :
    cosineFixedPlus lam ωF = Real.pi / (1 - Real.exp (-(lam * Real.pi / ωF))) := rfl

/-- Fixed point of `cosineMapMinus lam ωF`. -/
@[expose] def cosineFixedMinus (lam ωF : ℝ) : ℝ :=
  Real.pi / (Real.exp (lam * Real.pi / ωF) - 1)

/-- Definitional equation for `cosineFixedMinus`. -/
theorem cosineFixedMinus_def :
    cosineFixedMinus = fun lam ωF ↦ Real.pi / (Real.exp (lam * Real.pi / ωF) - 1) := rfl

/-- Evaluation of `cosineFixedMinus`. -/
@[simp]
theorem cosineFixedMinus_apply (lam ωF : ℝ) :
    cosineFixedMinus lam ωF = Real.pi / (Real.exp (lam * Real.pi / ωF) - 1) := rfl

/-- Arithmetic average of the two cosine discrete-map fixed points. -/
@[expose] def cosineFixedAvg (lam ωF : ℝ) : ℝ :=
  (cosineFixedPlus lam ωF + cosineFixedMinus lam ωF) / 2

/-- Definitional equation for `cosineFixedAvg`. -/
theorem cosineFixedAvg_def :
    cosineFixedAvg = fun lam ωF ↦ (cosineFixedPlus lam ωF + cosineFixedMinus lam ωF) / 2 := rfl

/-- Evaluation of `cosineFixedAvg`. -/
@[simp]
theorem cosineFixedAvg_apply (lam ωF : ℝ) :
    cosineFixedAvg lam ωF = (cosineFixedPlus lam ωF + cosineFixedMinus lam ωF) / 2 := rfl

/-- `cosineFixedPlus lam ωF` is the unique fixed point of `cosineMapPlus lam ωF` whenever
`lam ≠ 0` and `ωF ≠ 0`. -/
theorem cosineMapPlus_fixed_iff {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0) (ω : ℝ) :
    cosineMapPlus lam ωF ω = ω ↔ ω = cosineFixedPlus lam ωF := by
  have hx : -(lam * Real.pi / ωF) ≠ 0 := by simp [hlam, hωF, Real.pi_ne_zero]
  have hden : 1 - Real.exp (-(lam * Real.pi / ωF)) ≠ 0 :=
    sub_ne_zero.mpr (exp_ne_one_of_ne_zero hx).symm
  simp only [cosineMapPlus_apply, cosineFixedPlus_apply]
  constructor
  · intro h; exact (eq_div_iff hden).mpr (by linarith)
  · intro h; have := (eq_div_iff hden).mp h; linarith

/-- `cosineFixedMinus lam ωF` is the unique fixed point of `cosineMapMinus lam ωF` whenever
`lam ≠ 0` and `ωF ≠ 0`. -/
theorem cosineMapMinus_fixed_iff {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0) (ω : ℝ) :
    cosineMapMinus lam ωF ω = ω ↔ ω = cosineFixedMinus lam ωF := by
  have hx : lam * (Real.pi / ωF) ≠ 0 := by simp [hlam, hωF, Real.pi_ne_zero]
  have hiff := period_affine_fixed_iff (S := 1) hx ω
  simp only [cosineMapMinus_apply, cosineFixedMinus_apply, mul_one] at hiff ⊢
  have he1 : -(lam * Real.pi / ωF) = -lam * (Real.pi / ωF) := by ring
  have he2 : lam * Real.pi / ωF = lam * (Real.pi / ωF) := by ring
  rw [he1, he2, add_mul, add_comm]
  exact hiff

/-- The oscillation amplitude between the upper and lower cosine fixed points is exactly `π`. -/
theorem cosineFixedPlus_sub_cosineFixedMinus {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0) :
    cosineFixedPlus lam ωF - cosineFixedMinus lam ωF = Real.pi := by
  have hx : lam * Real.pi / ωF ≠ 0 := by simp [hlam, hωF, Real.pi_ne_zero]
  have hden : Real.exp (lam * Real.pi / ωF) - 1 ≠ 0 := sub_ne_zero.mpr (exp_ne_one_of_ne_zero hx)
  have hexp : Real.exp (lam * Real.pi / ωF) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : 1 - Real.exp (-(lam * Real.pi / ωF)) =
      (Real.exp (lam * Real.pi / ωF) - 1) / Real.exp (lam * Real.pi / ωF) := by
    rw [Real.exp_neg]; field_simp [hexp]
  rw [cosineFixedPlus_apply, cosineFixedMinus_apply, h1, div_div_eq_mul_div, ← sub_div]
  calc
    (Real.pi * Real.exp (lam * Real.pi / ωF) - Real.pi) / (Real.exp (lam * Real.pi / ωF) - 1)
        = Real.pi * ((Real.exp (lam * Real.pi / ωF) - 1) /
            (Real.exp (lam * Real.pi / ωF) - 1)) := by ring
    _ = Real.pi := by rw [div_self hden, mul_one]

/-- Closed-form expression for the `n`-th iterate of `cosineMapPlus`. -/
theorem cosineMapPlus_iterate {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0) (ω₀ : ℝ) (n : ℕ) :
    (cosineMapPlus lam ωF)^[n] ω₀ =
      (ω₀ - cosineFixedPlus lam ωF) * Real.exp (-lam * (n * Real.pi / ωF)) +
        cosineFixedPlus lam ωF := by
  have hfix := (cosineMapPlus_fixed_iff hlam hωF (cosineFixedPlus lam ωF)).mpr rfl
  rw [show cosineMapPlus lam ωF = fun ω ↦ ω * Real.exp (-(lam * Real.pi / ωF)) + Real.pi from rfl,
    affine_iterate hfix n, ← Real.exp_nat_mul]
  congr 2; congr 1; ring

/-- Closed-form expression for the `n`-th iterate of `cosineMapMinus`. -/
theorem cosineMapMinus_iterate {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0) (ω₀ : ℝ) (n : ℕ) :
    (cosineMapMinus lam ωF)^[n] ω₀ =
      (ω₀ - cosineFixedMinus lam ωF) * Real.exp (-lam * (n * Real.pi / ωF)) +
        cosineFixedMinus lam ωF := by
  have hfun : cosineMapMinus lam ωF =
      fun ω ↦ ω * Real.exp (-(lam * Real.pi / ωF)) +
        Real.pi * Real.exp (-(lam * Real.pi / ωF)) := by
    funext ω; simp only [cosineMapMinus_apply]; ring
  have hfix : cosineFixedMinus lam ωF * Real.exp (-(lam * Real.pi / ωF)) +
      Real.pi * Real.exp (-(lam * Real.pi / ωF)) = cosineFixedMinus lam ωF := by
    have h := (cosineMapMinus_fixed_iff hlam hωF (cosineFixedMinus lam ωF)).mpr rfl
    rwa [hfun] at h
  rw [hfun, affine_iterate hfix n, ← Real.exp_nat_mul]
  congr 2; congr 1; ring

/-- Exact midpoint exponential convergence formula for the average of the `n`-th iterates of
`cosineMapPlus` and `cosineMapMinus`. -/
theorem cosineMapAvg_iterate {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0)
    (ω₀p ω₀m : ℝ) (n : ℕ) :
    ((cosineMapPlus lam ωF)^[n] ω₀p + (cosineMapMinus lam ωF)^[n] ω₀m) / 2 =
      ((ω₀p + ω₀m) / 2 - cosineFixedAvg lam ωF) * Real.exp (-lam * (n * Real.pi / ωF)) +
        cosineFixedAvg lam ωF := by
  rw [cosineMapPlus_iterate hlam hωF ω₀p n, cosineMapMinus_iterate hlam hωF ω₀m n,
    cosineFixedAvg_apply]
  ring

/-! ### Global stability, bounds, and `coth` approximation for cosine forcing -/

/-- Global asymptotic stability (exponential contraction, Lyapunov stability, and global
convergence) of `cosineFixedPlus` and `cosineFixedMinus` for `lam > 0` and `ωF > 0`. -/
theorem cosineFixed_globally_asymptotically_stable {lam ωF : ℝ} (hlam : 0 < lam) (hωF : 0 < ωF) :
    (0 < Real.exp (-(lam * Real.pi / ωF)) ∧ Real.exp (-(lam * Real.pi / ωF)) < 1) ∧
    (∀ ω₀ : ℝ,
      (∀ n : ℕ,
        |(cosineMapPlus lam ωF)^[n] ω₀ - cosineFixedPlus lam ωF| =
          |ω₀ - cosineFixedPlus lam ωF| * Real.exp (-(lam * Real.pi / ωF)) ^ n) ∧
      (∀ n : ℕ,
        |(cosineMapPlus lam ωF)^[n] ω₀ - cosineFixedPlus lam ωF| ≤
          |ω₀ - cosineFixedPlus lam ωF|) ∧
      Tendsto (fun n ↦ (cosineMapPlus lam ωF)^[n] ω₀) atTop (𝓝 (cosineFixedPlus lam ωF))) ∧
    (∀ ω₀ : ℝ,
      (∀ n : ℕ,
        |(cosineMapMinus lam ωF)^[n] ω₀ - cosineFixedMinus lam ωF| =
          |ω₀ - cosineFixedMinus lam ωF| * Real.exp (-(lam * Real.pi / ωF)) ^ n) ∧
      (∀ n : ℕ,
        |(cosineMapMinus lam ωF)^[n] ω₀ - cosineFixedMinus lam ωF| ≤
          |ω₀ - cosineFixedMinus lam ωF|) ∧
      Tendsto (fun n ↦ (cosineMapMinus lam ωF)^[n] ω₀) atTop (𝓝 (cosineFixedMinus lam ωF))) := by
  have hr_pos : 0 < Real.exp (-(lam * Real.pi / ωF)) := Real.exp_pos _
  have hr_lt : Real.exp (-(lam * Real.pi / ωF)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hfixP := (cosineMapPlus_fixed_iff hlam.ne' hωF.ne' (cosineFixedPlus lam ωF)).mpr rfl
  have hfunM : cosineMapMinus lam ωF =
      fun ω ↦ ω * Real.exp (-(lam * Real.pi / ωF)) +
        Real.pi * Real.exp (-(lam * Real.pi / ωF)) := by
    funext ω; simp only [cosineMapMinus_apply]; ring
  have hfixM : cosineFixedMinus lam ωF * Real.exp (-(lam * Real.pi / ωF)) +
      Real.pi * Real.exp (-(lam * Real.pi / ωF)) = cosineFixedMinus lam ωF := by
    have h := (cosineMapMinus_fixed_iff hlam.ne' hωF.ne' (cosineFixedMinus lam ωF)).mpr rfl
    rwa [hfunM] at h
  refine ⟨⟨hr_pos, hr_lt⟩, fun ω₀ ↦ affine_global_stability hfixP hr_pos hr_lt ω₀, fun ω₀ ↦ ?_⟩
  rw [hfunM]
  exact affine_global_stability hfixM hr_pos hr_lt ω₀

/-- Global strict bounds `ωF < lam * cosineFixedPlus lam ωF < ωF + lam * π` for all positive
`lam` and `ωF`. -/
theorem cosineFixedPlus_bounds {lam ωF : ℝ} (hlam : 0 < lam) (hωF : 0 < ωF) :
    ωF < lam * cosineFixedPlus lam ωF ∧ lam * cosineFixedPlus lam ωF < ωF + lam * Real.pi := by
  set x : ℝ := lam * Real.pi / ωF
  have hx_pos : 0 < x := by positivity
  have hωx : ωF * x = lam * Real.pi := by simp only [x]; field_simp [hωF.ne']
  have h1 : 1 - x < Real.exp (-x) := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr hx_pos.ne'); linarith
  have h2 : x + 1 < Real.exp x := Real.add_one_lt_exp hx_pos.ne'
  have hden_pos : 0 < 1 - Real.exp (-x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos))
  have hlower : ωF < lam * cosineFixedPlus lam ωF := by
    rw [cosineFixedPlus_apply]
    change ωF < lam * (Real.pi / (1 - Real.exp (-x)))
    rw [← mul_div_assoc, lt_div_iff₀ hden_pos]
    nlinarith [mul_lt_mul_of_pos_left (show 1 - Real.exp (-x) < x by linarith) hωF]
  have hminus_lt : lam * cosineFixedMinus lam ωF < ωF := by
    rw [cosineFixedMinus_apply]
    change lam * (Real.pi / (Real.exp x - 1)) < ωF
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith [mul_lt_mul_of_pos_left (show x < Real.exp x - 1 by linarith) hωF]
  have hdiff := congrArg (lam * ·) (cosineFixedPlus_sub_cosineFixedMinus hlam.ne' hωF.ne')
  exact ⟨hlower, by linarith⟩

/-- Global strict bounds `ωF - lam * π < lam * cosineFixedMinus lam ωF < ωF` for all positive
`lam` and `ωF`. -/
theorem cosineFixedMinus_bounds {lam ωF : ℝ} (hlam : 0 < lam) (hωF : 0 < ωF) :
    ωF - lam * Real.pi < lam * cosineFixedMinus lam ωF ∧ lam * cosineFixedMinus lam ωF < ωF := by
  have ⟨hlo, hhi⟩ := cosineFixedPlus_bounds hlam hωF
  have hdiff := congrArg (lam * ·) (cosineFixedPlus_sub_cosineFixedMinus hlam.ne' hωF.ne')
  exact ⟨by linarith, by linarith⟩

/-- Exact hyperbolic cotangent expression for the average cosine fixed point. -/
theorem cosineFixedAvg_eq_coth {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0) :
    cosineFixedAvg lam ωF =
      (Real.pi / 2) * (Real.cosh (lam * Real.pi / (2 * ωF)) /
        Real.sinh (lam * Real.pi / (2 * ωF))) := by
  set u : ℝ := lam * Real.pi / (2 * ωF)
  have hu : u ≠ 0 := by simp [u, hlam, hωF, Real.pi_ne_zero]
  have hexp2 : Real.exp (lam * Real.pi / ωF) = Real.exp u * Real.exp u := by
    rw [← Real.exp_add]; congr 1; simp only [u]; field_simp [hωF]; ring
  have hexpn2 : Real.exp (-(lam * Real.pi / ωF)) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; simp only [u]; field_simp [hωF]; ring
  have hexp_mul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsub3 : Real.exp u - Real.exp (-u) ≠ 0 := by
    intro h
    exact hu (by linarith [Real.exp_injective (by linarith : Real.exp u = Real.exp (-u))])
  have hf1 : 1 - Real.exp (-u) * Real.exp (-u) =
      Real.exp (-u) * (Real.exp u - Real.exp (-u)) := by linear_combination -hexp_mul
  have hf2 : Real.exp u * Real.exp u - 1 =
      Real.exp u * (Real.exp u - Real.exp (-u)) := by linear_combination hexp_mul
  have h1 : Real.pi / (1 - Real.exp (-(lam * Real.pi / ωF))) =
      Real.pi * Real.exp u / (Real.exp u - Real.exp (-u)) := by
    rw [hexpn2, hf1]
    field_simp [hsub3, (Real.exp_pos (-u)).ne']
    rw [mul_comm, hexp_mul]
  have h2 : Real.pi / (Real.exp (lam * Real.pi / ωF) - 1) =
      Real.pi * Real.exp (-u) / (Real.exp u - Real.exp (-u)) := by
    rw [hexp2, hf2]
    field_simp [hsub3, (Real.exp_pos u).ne']
    exact hexp_mul.symm
  rw [cosineFixedAvg_apply, cosineFixedPlus_apply, cosineFixedMinus_apply, h1, h2]
  change (Real.pi * Real.exp u / (Real.exp u - Real.exp (-u)) +
      Real.pi * Real.exp (-u) / (Real.exp u - Real.exp (-u))) / 2 =
    (Real.pi / 2) * (Real.cosh u / Real.sinh u)
  rw [Real.cosh_eq, Real.sinh_eq]
  field_simp [hsub3]

/-- Sharp non-asymptotic bounds `0 < u * coth u - 1 ≤ u^2 / 3` for every `u > 0`. -/
theorem mul_coth_sub_one_le {u : ℝ} (hu : 0 < u) :
    0 < u * (Real.cosh u / Real.sinh u) - 1 ∧
      u * (Real.cosh u / Real.sinh u) - 1 ≤ u ^ 2 / 3 := by
  have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hAux : ∀ x : ℝ, 0 < x → Real.sinh x < x * Real.cosh x := by
    intro x hx
    let h : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
    have hderiv : ∀ t : ℝ, HasDerivAt h (t * Real.sinh t) t := by
      intro t
      have h1 := ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
        (Real.hasDerivAt_sinh t)
      convert h1 using 1
      ring
    have hmono : StrictMonoOn h (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (Differentiable.continuous fun t ↦ (hderiv t).differentiableAt).continuousOn
        fun t ht ↦ by
          rw [interior_Ici] at ht
          rw [(hderiv t).deriv]
          exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
    have hgt : h 0 < h x := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx.le hx
    simp only [h, zero_mul, Real.sinh_zero, sub_self] at hgt
    linarith
  have hUpper_num : u * Real.cosh u < (1 + u ^ 2 / 3) * Real.sinh u := by
    let g : ℝ → ℝ := fun t ↦ (1 + t ^ 2 / 3) * Real.sinh t - t * Real.cosh t
    have hderiv : ∀ t : ℝ, HasDerivAt g ((t / 3) * (t * Real.cosh t - Real.sinh t)) t := by
      intro t
      have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 3) (2 * t / 3) t := by
        have h1 := (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_pow 2 t).div_const 3)
        convert h1 using 1
        ring
      have h2 := (hpoly.fun_mul (Real.hasDerivAt_sinh t)).fun_sub
        ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t))
      convert h2 using 1
      ring
    have hmono : StrictMonoOn g (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (Differentiable.continuous fun t ↦ (hderiv t).differentiableAt).continuousOn
        fun t ht ↦ by
          rw [interior_Ici] at ht
          rw [(hderiv t).deriv]
          exact mul_pos (div_pos ht (by norm_num)) (sub_pos.mpr (hAux t ht))
    have hgt : g 0 < g u := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu.le hu
    simp only [g, zero_mul, Real.sinh_zero, mul_zero, sub_self] at hgt
    linarith
  constructor
  · rw [sub_pos, ← mul_div_assoc, one_lt_div hsinh_pos]
    exact hAux u hu
  · rw [sub_le_iff_le_add', ← mul_div_assoc, div_le_iff₀ hsinh_pos]
    linarith

/-- Non-asymptotic error bounds for the average cosine fixed point for all `lam > 0` and
`ωF > 0`. -/
theorem cosineFixedAvg_error_bounds {lam ωF : ℝ} (hlam : 0 < lam) (hωF : 0 < ωF) :
    0 < lam * cosineFixedAvg lam ωF - ωF ∧
      lam * cosineFixedAvg lam ωF - ωF ≤
        (lam * Real.pi / 6) * (lam * Real.pi / (2 * ωF)) := by
  set u : ℝ := lam * Real.pi / (2 * ωF)
  have ⟨hlo, hhi⟩ := mul_coth_sub_one_le (show 0 < u by positivity)
  have hωu : ωF * u = lam * Real.pi / 2 := by simp only [u]; field_simp [hωF.ne']
  have hid : lam * cosineFixedAvg lam ωF - ωF = ωF * (u * (Real.cosh u / Real.sinh u) - 1) := by
    rw [cosineFixedAvg_eq_coth hlam.ne' hωF.ne']
    change lam * ((Real.pi / 2) * (Real.cosh u / Real.sinh u)) - ωF = _
    linear_combination -(Real.cosh u / Real.sinh u) * hωu
  rw [hid]
  refine ⟨mul_pos hωF hlo, (mul_le_mul_of_nonneg_left hhi hωF.le).trans_eq ?_⟩
  simp only [u]; field_simp [hωF.ne']; ring

/-- Quadratic asymptotic error bound as `lam → 0⁺` for fixed `ωF > 0`. -/
theorem cosineFixedAvg_isBigO_lam_zero_sq {ωF : ℝ} (hωF : 0 < ωF) :
    (fun lam ↦ lam * cosineFixedAvg lam ωF - ωF) =O[𝓝[>] 0]
      (fun lam ↦ (lam * Real.pi / (2 * ωF)) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨ωF / 3, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have ⟨hlo, hhi⟩ := cosineFixedAvg_error_bounds (show 0 < lam from hlam) hωF
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlo, abs_of_nonneg (sq_nonneg _)]
  refine hhi.trans_eq ?_
  field_simp [hωF.ne']; ring

/-- First-order asymptotic error bound `O(lam * π / (2 * ωF))` as `lam → 0⁺` for fixed
`ωF > 0`. -/
theorem cosineFixedAvg_isBigO_lam_zero {ωF : ℝ} (hωF : 0 < ωF) :
    (fun lam ↦ lam * cosineFixedAvg lam ωF - ωF) =O[𝓝[>] 0]
      (fun lam ↦ lam * Real.pi / (2 * ωF)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.pi / 6, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with lam hlam
  have ⟨hlo, hhi⟩ := cosineFixedAvg_error_bounds hlam.1 hωF
  have hu_pos : 0 < lam * Real.pi / (2 * ωF) := by have := hlam.1; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlo, abs_of_pos hu_pos]
  refine hhi.trans (mul_le_mul_of_nonneg_right ?_ hu_pos.le)
  nlinarith [Real.pi_pos, hlam.2]

/-- First-order asymptotic error bound `O(lam * π / (2 * ωF))` as `ωF → +∞` for fixed
`lam > 0`. -/
theorem cosineFixedAvg_isBigO_omegaF_top {lam : ℝ} (hlam : 0 < lam) :
    (fun ωF ↦ lam * cosineFixedAvg lam ωF - ωF) =O[atTop]
      (fun ωF ↦ lam * Real.pi / (2 * ωF)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨lam * Real.pi / 6, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ωF hωF
  have ⟨hlo, hhi⟩ := cosineFixedAvg_error_bounds hlam hωF
  have hu_pos : 0 < lam * Real.pi / (2 * ωF) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlo, abs_of_pos hu_pos]
  exact hhi

/-- Combined characterization of the simple cosine discrete-map fixed points: global asymptotic
stability, sharp global bounds, exact hyperbolic cotangent representation, and asymptotic
approximation in both the small-`lam` and large-`ωF` regimes. -/
theorem lemma_cosine_fixedPoints {lam ωF : ℝ} (hlam : 0 < lam) (hωF : 0 < ωF) :
    (∀ ω₀ : ℝ,
      Tendsto (fun n ↦ (cosineMapPlus lam ωF)^[n] ω₀) atTop (𝓝 (cosineFixedPlus lam ωF)) ∧
      Tendsto (fun n ↦ (cosineMapMinus lam ωF)^[n] ω₀) atTop (𝓝 (cosineFixedMinus lam ωF))) ∧
    (ωF < lam * cosineFixedPlus lam ωF ∧ lam * cosineFixedPlus lam ωF < ωF + lam * Real.pi) ∧
    (ωF - lam * Real.pi < lam * cosineFixedMinus lam ωF ∧ lam * cosineFixedMinus lam ωF < ωF) ∧
    (cosineFixedAvg lam ωF =
      (Real.pi / 2) * (Real.cosh (lam * Real.pi / (2 * ωF)) /
        Real.sinh (lam * Real.pi / (2 * ωF)))) ∧
    (0 < lam * cosineFixedAvg lam ωF - ωF ∧
      lam * cosineFixedAvg lam ωF - ωF ≤
        (lam * Real.pi / 6) * (lam * Real.pi / (2 * ωF))) ∧
    ((fun lam' ↦ lam' * cosineFixedAvg lam' ωF - ωF) =O[𝓝[>] 0]
      (fun lam' ↦ lam' * Real.pi / (2 * ωF))) ∧
    ((fun ωF' ↦ lam * cosineFixedAvg lam ωF' - ωF') =O[atTop]
      (fun ωF' ↦ lam * Real.pi / (2 * ωF'))) := by
  have hstab := cosineFixed_globally_asymptotically_stable hlam hωF
  exact ⟨fun ω₀ ↦ ⟨(hstab.2.1 ω₀).2.2, (hstab.2.2 ω₀).2.2⟩,
    cosineFixedPlus_bounds hlam hωF, cosineFixedMinus_bounds hlam hωF,
    cosineFixedAvg_eq_coth hlam.ne' hωF.ne', cosineFixedAvg_error_bounds hlam hωF,
    cosineFixedAvg_isBigO_lam_zero hωF, cosineFixedAvg_isBigO_omegaF_top hlam⟩

/-! ### General periodic step maps and period-return maps -/

/-- Single slow-then-fast event map over duration `Δt` with decay rate `lam`. -/
@[expose] def stepMapPlus (lam Δt ω : ℝ) : ℝ :=
  ω * Real.exp (-lam * Δt) + Real.pi

/-- Definitional equation for `stepMapPlus`. -/
theorem stepMapPlus_def :
    stepMapPlus = fun lam Δt ω ↦ ω * Real.exp (-lam * Δt) + Real.pi := rfl

/-- Evaluation of `stepMapPlus`. -/
@[simp]
theorem stepMapPlus_apply (lam Δt ω : ℝ) :
    stepMapPlus lam Δt ω = ω * Real.exp (-lam * Δt) + Real.pi := rfl

/-- Single fast-then-slow event map over duration `Δt` with decay rate `lam`. -/
@[expose] def stepMapMinus (lam Δt ω : ℝ) : ℝ :=
  (Real.pi + ω) * Real.exp (-lam * Δt)

/-- Definitional equation for `stepMapMinus`. -/
theorem stepMapMinus_def :
    stepMapMinus = fun lam Δt ω ↦ (Real.pi + ω) * Real.exp (-lam * Δt) := rfl

/-- Evaluation of `stepMapMinus`. -/
@[simp]
theorem stepMapMinus_apply (lam Δt ω : ℝ) :
    stepMapMinus lam Δt ω = (Real.pi + ω) * Real.exp (-lam * Δt) := rfl

/-- Elapsed duration between consecutive zero-crossing instants `0, t 0, t 1, ..., t (N - 1)`. -/
@[expose] def crossingDuration {N : ℕ} (t : Fin N → ℝ) (i : Fin N) : ℝ :=
  match i with
  | ⟨0, _⟩ => t i
  | ⟨k + 1, hk⟩ => t ⟨k + 1, hk⟩ - t ⟨k, Nat.lt_of_succ_lt hk⟩

/-- Evaluation of `crossingDuration` at index `0`. -/
@[simp]
theorem crossingDuration_zero {N : ℕ} (t : Fin (N + 1) → ℝ) :
    crossingDuration t 0 = t 0 := rfl

/-- Evaluation of `crossingDuration` at successor indices. -/
@[simp]
theorem crossingDuration_succ {N : ℕ} (t : Fin (N + 1) → ℝ) (k : Fin N) :
    crossingDuration t k.succ = t k.succ - t k.castSucc := rfl

/-- Composition of `N` single-event `stepMapPlus` updates over crossing instants `t`. -/
@[expose] def composeStepMapPlus (lam : ℝ) : {N : ℕ} → (Fin N → ℝ) → ℝ → ℝ
  | 0, _, ω => ω
  | _ + 1, t, ω =>
      stepMapPlus lam (crossingDuration t (Fin.last _))
        (composeStepMapPlus lam (fun i ↦ t i.castSucc) ω)

/-- Composition of `N` single-event `stepMapMinus` updates over crossing instants `t`. -/
@[expose] def composeStepMapMinus (lam : ℝ) : {N : ℕ} → (Fin N → ℝ) → ℝ → ℝ
  | 0, _, ω => ω
  | _ + 1, t, ω =>
      stepMapMinus lam (crossingDuration t (Fin.last _))
        (composeStepMapMinus lam (fun i ↦ t i.castSucc) ω)

/-- Period-return upper discrete map over one period `2π / ωF` with `N` zero crossings `t`. -/
@[expose] def periodMapPlus {N : ℕ} (lam ωF : ℝ) (t : Fin N → ℝ) (ω : ℝ) : ℝ :=
  ω * Real.exp (-lam * (2 * Real.pi / ωF)) +
    Real.pi * Real.exp (-lam * (2 * Real.pi / ωF)) * ∑ i : Fin N, Real.exp (lam * t i)

/-- Definitional equation for `periodMapPlus`. -/
theorem periodMapPlus_def {N : ℕ} :
    @periodMapPlus N = fun lam ωF t ω ↦
      ω * Real.exp (-lam * (2 * Real.pi / ωF)) +
        Real.pi * Real.exp (-lam * (2 * Real.pi / ωF)) * ∑ i : Fin N, Real.exp (lam * t i) := rfl

/-- Evaluation of `periodMapPlus`. -/
@[simp]
theorem periodMapPlus_apply {N : ℕ} (lam ωF : ℝ) (t : Fin N → ℝ) (ω : ℝ) :
    periodMapPlus lam ωF t ω =
      ω * Real.exp (-lam * (2 * Real.pi / ωF)) +
        Real.pi * Real.exp (-lam * (2 * Real.pi / ωF)) * ∑ i : Fin N, Real.exp (lam * t i) := rfl

/-- Period-return lower discrete map over one period `2π / ωF` with `N` zero crossings `t`. -/
@[expose] def periodMapMinus {N : ℕ} (lam ωF : ℝ) (t : Fin N → ℝ) (ω : ℝ) : ℝ :=
  ω * Real.exp (-lam * (2 * Real.pi / ωF)) +
    Real.pi * Real.exp (-lam * (2 * Real.pi / ωF)) *
      (1 + ∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i)))

/-- Definitional equation for `periodMapMinus`. -/
theorem periodMapMinus_def {N : ℕ} :
    @periodMapMinus N = fun lam ωF t ω ↦
      ω * Real.exp (-lam * (2 * Real.pi / ωF)) +
        Real.pi * Real.exp (-lam * (2 * Real.pi / ωF)) *
          (1 + ∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i))) := rfl

/-- Evaluation of `periodMapMinus`. -/
@[simp]
theorem periodMapMinus_apply {N : ℕ} (lam ωF : ℝ) (t : Fin N → ℝ) (ω : ℝ) :
    periodMapMinus lam ωF t ω =
      ω * Real.exp (-lam * (2 * Real.pi / ωF)) +
        Real.pi * Real.exp (-lam * (2 * Real.pi / ωF)) *
          (1 + ∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i))) := rfl

/-- Fixed point of `periodMapPlus lam ωF t`. -/
@[expose] def periodFixedPlus {N : ℕ} (lam ωF : ℝ) (t : Fin N → ℝ) : ℝ :=
  (Real.pi / (Real.exp (lam * (2 * Real.pi / ωF)) - 1)) * ∑ i : Fin N, Real.exp (lam * t i)

/-- Definitional equation for `periodFixedPlus`. -/
theorem periodFixedPlus_def {N : ℕ} :
    @periodFixedPlus N = fun lam ωF t ↦
      (Real.pi / (Real.exp (lam * (2 * Real.pi / ωF)) - 1)) *
        ∑ i : Fin N, Real.exp (lam * t i) := rfl

/-- Evaluation of `periodFixedPlus`. -/
@[simp]
theorem periodFixedPlus_apply {N : ℕ} (lam ωF : ℝ) (t : Fin N → ℝ) :
    periodFixedPlus lam ωF t =
      (Real.pi / (Real.exp (lam * (2 * Real.pi / ωF)) - 1)) *
        ∑ i : Fin N, Real.exp (lam * t i) := rfl

/-- Fixed point of `periodMapMinus lam ωF t`. -/
@[expose] def periodFixedMinus {N : ℕ} (lam ωF : ℝ) (t : Fin N → ℝ) : ℝ :=
  (Real.pi / (Real.exp (lam * (2 * Real.pi / ωF)) - 1)) *
    (1 + ∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i)))

/-- Definitional equation for `periodFixedMinus`. -/
theorem periodFixedMinus_def {N : ℕ} :
    @periodFixedMinus N = fun lam ωF t ↦
      (Real.pi / (Real.exp (lam * (2 * Real.pi / ωF)) - 1)) *
        (1 + ∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i))) := rfl

/-- Evaluation of `periodFixedMinus`. -/
@[simp]
theorem periodFixedMinus_apply {N : ℕ} (lam ωF : ℝ) (t : Fin N → ℝ) :
    periodFixedMinus lam ωF t =
      (Real.pi / (Real.exp (lam * (2 * Real.pi / ωF)) - 1)) *
        (1 + ∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i))) := rfl

/-- Arithmetic average of the two period-return fixed points. -/
@[expose] def periodFixedAvg {N : ℕ} (lam ωF : ℝ) (t : Fin N → ℝ) : ℝ :=
  (periodFixedPlus lam ωF t + periodFixedMinus lam ωF t) / 2

/-- Definitional equation for `periodFixedAvg`. -/
theorem periodFixedAvg_def {N : ℕ} :
    @periodFixedAvg N =
      fun lam ωF t ↦ (periodFixedPlus lam ωF t + periodFixedMinus lam ωF t) / 2 :=
  rfl

/-- Evaluation of `periodFixedAvg`. -/
@[simp]
theorem periodFixedAvg_apply {N : ℕ} (lam ωF : ℝ) (t : Fin N → ℝ) :
    periodFixedAvg lam ωF t = (periodFixedPlus lam ωF t + periodFixedMinus lam ωF t) / 2 := rfl

private lemma composeStepMapPlus_succ_formula (lam : ℝ) :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ) (ω : ℝ),
      composeStepMapPlus lam t ω =
        ω * Real.exp (-lam * t (Fin.last m)) +
          Real.pi * Real.exp (-lam * t (Fin.last m)) *
            ∑ i : Fin (m + 1), Real.exp (lam * t i)
  | 0, t, ω => by
    have hsum : (∑ i : Fin 1, Real.exp (lam * t i)) = Real.exp (lam * t 0) := Fin.sum_univ_one _
    have hmul : Real.exp (-lam * t 0) * Real.exp (lam * t 0) = 1 := by
      rw [← Real.exp_add]; simp
    change ω * Real.exp (-lam * t 0) + Real.pi =
      ω * Real.exp (-lam * t 0) +
        Real.pi * Real.exp (-lam * t 0) * ∑ i : Fin 1, Real.exp (lam * t i)
    rw [hsum]
    linear_combination -Real.pi * hmul
  | m + 1, t, ω => by
    let t' : Fin (m + 1) → ℝ := fun i ↦ t i.castSucc
    have ih := composeStepMapPlus_succ_formula lam t' ω
    have hcomb :
        Real.exp (-lam * t' (Fin.last m)) *
            Real.exp (-lam * (t (Fin.last (m + 1)) - t' (Fin.last m))) =
          Real.exp (-lam * t (Fin.last (m + 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hone :
        Real.exp (-lam * t (Fin.last (m + 1))) * Real.exp (lam * t (Fin.last (m + 1))) = 1 := by
      rw [← Real.exp_add]; simp
    change composeStepMapPlus lam t' ω *
        Real.exp (-lam * (t (Fin.last (m + 1)) - t' (Fin.last m))) + Real.pi =
      ω * Real.exp (-lam * t (Fin.last (m + 1))) +
        Real.pi * Real.exp (-lam * t (Fin.last (m + 1))) *
          ∑ i : Fin (m + 2), Real.exp (lam * t i)
    rw [ih]
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (m + 2) ↦ Real.exp (lam * t i))]
    linear_combination
      (ω + Real.pi * ∑ i : Fin (m + 1), Real.exp (lam * t' i)) * hcomb - Real.pi * hone

private lemma composeStepMapMinus_succ_formula (lam : ℝ) :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ) (ω : ℝ),
      composeStepMapMinus lam t ω =
        ω * Real.exp (-lam * t (Fin.last m)) +
          Real.pi * Real.exp (-lam * t (Fin.last m)) *
            (1 + ∑ i : Fin m, Real.exp (lam * t i.castSucc))
  | 0, t, ω => by
    simp only [composeStepMapMinus, stepMapMinus_apply, crossingDuration, Fin.last,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_one]
    ring
  | m + 1, t, ω => by
    let t' : Fin (m + 1) → ℝ := fun i ↦ t i.castSucc
    have ih := composeStepMapMinus_succ_formula lam t' ω
    have hcomb :
        Real.exp (-lam * t' (Fin.last m)) *
            Real.exp (-lam * (t (Fin.last (m + 1)) - t' (Fin.last m))) =
          Real.exp (-lam * t (Fin.last (m + 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hshift :
        Real.exp (-lam * (t (Fin.last (m + 1)) - t' (Fin.last m))) =
          Real.exp (-lam * t (Fin.last (m + 1))) * Real.exp (lam * t' (Fin.last m)) := by
      rw [← Real.exp_add]; congr 1; ring
    change (Real.pi + composeStepMapMinus lam t' ω) *
        Real.exp (-lam * (t (Fin.last (m + 1)) - t' (Fin.last m))) =
      ω * Real.exp (-lam * t (Fin.last (m + 1))) +
        Real.pi * Real.exp (-lam * t (Fin.last (m + 1))) *
          (1 + ∑ i : Fin (m + 1), Real.exp (lam * t' i))
    rw [ih, Fin.sum_univ_castSucc]
    linear_combination
      (ω + Real.pi * (1 + ∑ i : Fin m, Real.exp (lam * t' i.castSucc))) * hcomb +
        Real.pi * hshift

/-- Composing the `N` single-event `stepMapPlus` updates over one period reproduces
`periodMapPlus` exactly. -/
theorem composeStepMapPlus_eq_periodMapPlus {N : ℕ} (hN : 0 < N) {lam ωF : ℝ}
    (t : Fin N → ℝ) (htN : t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 2 * Real.pi / ωF) (ω : ℝ) :
    composeStepMapPlus lam t ω = periodMapPlus lam ωF t ω := by
  cases N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ m =>
    rw [composeStepMapPlus_succ_formula, periodMapPlus_apply]
    rw [show t (Fin.last m) = 2 * Real.pi / ωF from htN]

/-- Composing the `N` single-event `stepMapMinus` updates over one period reproduces
`periodMapMinus` exactly. -/
theorem composeStepMapMinus_eq_periodMapMinus {N : ℕ} (hN : 0 < N) {lam ωF : ℝ}
    (t : Fin N → ℝ) (htN : t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 2 * Real.pi / ωF) (ω : ℝ) :
    composeStepMapMinus lam t ω = periodMapMinus lam ωF t ω := by
  cases N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ m =>
    rw [composeStepMapMinus_succ_formula, periodMapMinus_apply]
    rw [show t (Fin.last m) = 2 * Real.pi / ωF from htN]
    rfl

/-- Counterexample showing that evaluating the second single-event update on `ω_n^+` instead of
`ω_n^-` over a two-crossing period `t = ![π / ωF, 2π / ωF]` disagrees strictly with
`periodMapMinus` for every `lam > 0`, `ωF > 0`, and initial value `ω₀`. -/
theorem eq_discrete_maps_ti2_typo_counterexample {lam ωF : ℝ} (hlam : 0 < lam) (hωF : 0 < ωF)
    (ω₀ : ℝ) :
    let t : Fin 2 → ℝ := ![Real.pi / ωF, 2 * Real.pi / ωF]
    let ω₁Plus : ℝ := stepMapPlus lam (crossingDuration t 0) ω₀
    let ω₂MinusLiteral : ℝ := (Real.pi + ω₁Plus) * Real.exp (-lam * crossingDuration t 1)
    ω₂MinusLiteral ≠ periodMapMinus lam ωF t ω₀ := by
  intro t ω₁Plus ω₂MinusLiteral
  have hdur0 : crossingDuration t 0 = Real.pi / ωF := rfl
  have hdur1 : crossingDuration t 1 = Real.pi / ωF := by
    change 2 * Real.pi / ωF - Real.pi / ωF = Real.pi / ωF; ring
  have hsum :
      (∑ i : Fin (2 - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le 2 1) i))) =
        Real.exp (lam * (Real.pi / ωF)) := by
    simp [t]
  have hexp2 : Real.exp (-lam * (2 * Real.pi / ωF)) =
      Real.exp (-lam * (Real.pi / ωF)) * Real.exp (-lam * (Real.pi / ωF)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_cancel : Real.exp (-lam * (Real.pi / ωF)) * Real.exp (lam * (Real.pi / ωF)) = 1 := by
    rw [← Real.exp_add]; simp
  have hdiff :
      ω₂MinusLiteral - periodMapMinus lam ωF t ω₀ =
        Real.pi * Real.exp (-lam * (Real.pi / ωF)) * (1 - Real.exp (-lam * (Real.pi / ωF))) := by
    simp only [ω₂MinusLiteral, ω₁Plus, stepMapPlus_apply, periodMapMinus_apply,
      hdur0, hdur1, hsum]
    rw [hexp2]
    linear_combination -Real.pi * Real.exp (-lam * (Real.pi / ωF)) * hexp_cancel
  have hpos :
      0 < Real.pi * Real.exp (-lam * (Real.pi / ωF)) * (1 - Real.exp (-lam * (Real.pi / ωF))) :=
    mul_pos (mul_pos Real.pi_pos (Real.exp_pos _))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have : 0 < lam * (Real.pi / ωF) := by positivity
                                                linarith)))
  intro heq
  rw [heq, sub_self] at hdiff
  linarith

/-- `periodFixedPlus lam ωF t` is the unique fixed point of `periodMapPlus lam ωF t` whenever
`lam ≠ 0` and `ωF ≠ 0`. -/
theorem periodMapPlus_fixed_iff {N : ℕ} {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0)
    (t : Fin N → ℝ) (ω : ℝ) :
    periodMapPlus lam ωF t ω = ω ↔ ω = periodFixedPlus lam ωF t :=
  period_affine_fixed_iff (by simp [hlam, hωF, Real.pi_ne_zero]) ω

/-- `periodFixedMinus lam ωF t` is the unique fixed point of `periodMapMinus lam ωF t` whenever
`lam ≠ 0` and `ωF ≠ 0`. -/
theorem periodMapMinus_fixed_iff {N : ℕ} {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0)
    (t : Fin N → ℝ) (ω : ℝ) :
    periodMapMinus lam ωF t ω = ω ↔ ω = periodFixedMinus lam ωF t :=
  period_affine_fixed_iff (by simp [hlam, hωF, Real.pi_ne_zero]) ω

/-- Closed-form expression for the `n`-th iterate of `periodMapPlus`. -/
theorem periodMapPlus_iterate {N : ℕ} {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0)
    (t : Fin N → ℝ) (ω₀ : ℝ) (n : ℕ) :
    (periodMapPlus lam ωF t)^[n] ω₀ =
      (ω₀ - periodFixedPlus lam ωF t) * Real.exp (-lam * (2 * Real.pi / ωF)) ^ n +
        periodFixedPlus lam ωF t :=
  affine_iterate ((periodMapPlus_fixed_iff hlam hωF t (periodFixedPlus lam ωF t)).mpr rfl) n

/-- Closed-form expression for the `n`-th iterate of `periodMapMinus`. -/
theorem periodMapMinus_iterate {N : ℕ} {lam ωF : ℝ} (hlam : lam ≠ 0) (hωF : ωF ≠ 0)
    (t : Fin N → ℝ) (ω₀ : ℝ) (n : ℕ) :
    (periodMapMinus lam ωF t)^[n] ω₀ =
      (ω₀ - periodFixedMinus lam ωF t) * Real.exp (-lam * (2 * Real.pi / ωF)) ^ n +
        periodFixedMinus lam ωF t :=
  affine_iterate ((periodMapMinus_fixed_iff hlam hωF t (periodFixedMinus lam ωF t)).mpr rfl) n

/-- Global exponential convergence of `periodMapPlus` and `periodMapMinus` to their unique fixed
points for all `lam > 0` and `ωF > 0`. -/
theorem periodFixed_globally_asymptotically_stable {N : ℕ} {lam ωF : ℝ} (hlam : 0 < lam)
    (hωF : 0 < ωF) (t : Fin N → ℝ) (ω₀ : ℝ) :
    Tendsto (fun n ↦ (periodMapPlus lam ωF t)^[n] ω₀) atTop (𝓝 (periodFixedPlus lam ωF t)) ∧
      Tendsto (fun n ↦ (periodMapMinus lam ωF t)^[n] ω₀)
        atTop (𝓝 (periodFixedMinus lam ωF t)) := by
  have hr_pos : 0 < Real.exp (-lam * (2 * Real.pi / ωF)) := Real.exp_pos _
  have hr_lt : Real.exp (-lam * (2 * Real.pi / ωF)) < 1 := by
    rw [Real.exp_lt_one_iff, neg_mul]
    exact neg_lt_zero.mpr (by positivity)
  have hfixP := (periodMapPlus_fixed_iff hlam.ne' hωF.ne' t (periodFixedPlus lam ωF t)).mpr rfl
  have hfixM := (periodMapMinus_fixed_iff hlam.ne' hωF.ne' t (periodFixedMinus lam ωF t)).mpr rfl
  exact ⟨(affine_global_stability hfixP hr_pos hr_lt ω₀).2.2,
    (affine_global_stability hfixM hr_pos hr_lt ω₀).2.2⟩

private lemma sum_exp_split {N : ℕ} (hN : 0 < N) (lam : ℝ) (t : Fin N → ℝ) :
    ∑ i : Fin N, Real.exp (lam * t i) =
      (∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i))) +
        Real.exp (lam * t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) := by
  cases N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ m => exact Fin.sum_univ_castSucc _

/-- The difference between the upper and lower period-return fixed points equals `π`. -/
theorem periodFixedPlus_sub_periodFixedMinus {N : ℕ} (hN : 0 < N) {lam ωF : ℝ}
    (hlam : lam ≠ 0) (hωF : ωF ≠ 0) (t : Fin N → ℝ)
    (htN : t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 2 * Real.pi / ωF) :
    periodFixedPlus lam ωF t - periodFixedMinus lam ωF t = Real.pi := by
  have hden : Real.exp (lam * (2 * Real.pi / ωF)) - 1 ≠ 0 :=
    sub_ne_zero.mpr (exp_ne_one_of_ne_zero (by simp [hlam, hωF, Real.pi_ne_zero]))
  rw [periodFixedPlus_apply, periodFixedMinus_apply, sum_exp_split hN, htN]
  calc
    Real.pi / (Real.exp (lam * (2 * Real.pi / ωF)) - 1) *
        ((∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i))) +
          Real.exp (lam * (2 * Real.pi / ωF))) -
      Real.pi / (Real.exp (lam * (2 * Real.pi / ωF)) - 1) *
        (1 + ∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i)))
        = Real.pi * ((Real.exp (lam * (2 * Real.pi / ωF)) - 1) /
            (Real.exp (lam * (2 * Real.pi / ωF)) - 1)) := by ring
    _ = Real.pi := by rw [div_self hden, mul_one]

/-- Explicit formula for the average period-return fixed point. -/
theorem periodFixedAvg_eq {N : ℕ} (hN : 0 < N) (lam ωF : ℝ) (t : Fin N → ℝ)
    (htN : t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 2 * Real.pi / ωF) :
    periodFixedAvg lam ωF t =
      (Real.pi / (2 * (Real.exp (lam * (2 * Real.pi / ωF)) - 1))) *
        (1 + Real.exp (lam * (2 * Real.pi / ωF)) +
          2 * ∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i))) := by
  rw [periodFixedAvg_apply, periodFixedPlus_apply, periodFixedMinus_apply, sum_exp_split hN, htN]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ### Small-`lam` limit and parity of non-extremum zero crossings -/

/-- In the small-`lam` limit (`lam → 0, lam ≠ 0`), `lam * periodFixedAvg lam ωF t` converges to
`ωF * N / 2`. -/
theorem lemma_general_periodic_avg_limit {N : ℕ} (hN : 0 < N) {ωF : ℝ} (hωF : 0 < ωF)
    (t : Fin N → ℝ) (htN : t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 2 * Real.pi / ωF) :
    Tendsto (fun lam : ℝ ↦ lam * periodFixedAvg lam ωF t) (𝓝[≠] 0)
      (𝓝 (ωF * (N : ℝ) / 2)) := by
  set T : ℝ := 2 * Real.pi / ωF
  have hT_pos : 0 < T := by positivity
  have hderiv : HasDerivAt (fun lam : ℝ ↦ Real.exp (lam * T)) T 0 := by
    have hlin : HasDerivAt (fun lam : ℝ ↦ lam * T) T 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const T
    simpa [zero_mul, Real.exp_zero] using hlin.exp
  have hslope : Tendsto (fun lam : ℝ ↦ (Real.exp (lam * T) - 1) / lam) (𝓝[≠] 0) (𝓝 T) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).congr fun lam ↦ by
      simp [smul_eq_mul, div_eq_inv_mul]
  have hinv : Tendsto (fun lam : ℝ ↦ lam / (Real.exp (lam * T) - 1)) (𝓝[≠] 0) (𝓝 T⁻¹) :=
    (hslope.inv₀ hT_pos.ne').congr fun lam ↦ inv_div _ _
  let S : ℝ → ℝ := fun lam ↦
    1 + Real.exp (lam * T) +
      2 * ∑ i : Fin (N - 1), Real.exp (lam * t (Fin.castLE (Nat.sub_le N 1) i))
  have hS_cont : Continuous S :=
    (continuous_const.add (Real.continuous_exp.comp (continuous_id.mul continuous_const))).add
      (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        Real.continuous_exp.comp (continuous_id.mul continuous_const)))
  have hS0 : S 0 = 2 * (N : ℝ) := by
    simp only [S, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hN1 : 1 ≤ N := hN
    rw [Nat.cast_sub hN1, Nat.cast_one]
    ring
  have hS_lim : Tendsto S (𝓝[≠] 0) (𝓝 (2 * (N : ℝ))) :=
    hS0 ▸ hS_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod :
      Tendsto (fun lam : ℝ ↦ (Real.pi / 2) * (lam / (Real.exp (lam * T) - 1)) * S lam)
        (𝓝[≠] 0) (𝓝 ((Real.pi / 2) * T⁻¹ * (2 * (N : ℝ)))) :=
    (hinv.const_mul (Real.pi / 2)).mul hS_lim
  have htarget : (Real.pi / 2) * T⁻¹ * (2 * (N : ℝ)) = ωF * (N : ℝ) / 2 := by
    simp only [T]; field_simp [hωF.ne', Real.pi_ne_zero]
  rw [htarget] at hprod
  refine hprod.congr fun lam ↦ ?_
  rw [periodFixedAvg_eq hN lam ωF t htN]
  change (Real.pi / 2) * (lam / (Real.exp (lam * T) - 1)) * S lam =
    lam * (Real.pi / (2 * (Real.exp (lam * T) - 1)) * S lam)
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Right-hand small-`lam` limit `lam → 0⁺` of `lam * periodFixedAvg lam ωF t`. -/
theorem lemma_general_periodic_avg_limit_right {N : ℕ} (hN : 0 < N) {ωF : ℝ} (hωF : 0 < ωF)
    (t : Fin N → ℝ) (htN : t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 2 * Real.pi / ωF) :
    Tendsto (fun lam : ℝ ↦ lam * periodFixedAvg lam ωF t) (𝓝[>] 0)
      (𝓝 (ωF * (N : ℝ) / 2)) :=
  (lemma_general_periodic_avg_limit hN hωF t htN).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

private lemma constant_sign_on_Ioo {F : ℝ → ℝ} {a b : ℝ} (hF_cont : Continuous F)
    (hnez : ∀ x ∈ Set.Ioo a b, F x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < F x) ∨ (∀ x ∈ Set.Ioo a b, F x < 0) := by
  by_contra h
  rw [not_or] at h
  have h1 : ∃ x₁ ∈ Set.Ioo a b, F x₁ < 0 := by
    by_contra hneg
    exact h.1 fun x hx ↦ lt_of_le_of_ne
      (by by_contra hlt; exact hneg ⟨x, hx, lt_of_not_ge hlt⟩) (hnez x hx).symm
  have h2 : ∃ x₂ ∈ Set.Ioo a b, 0 < F x₂ := by
    by_contra hpos
    exact h.2 fun x hx ↦ lt_of_le_of_ne
      (by by_contra hgt; exact hpos ⟨x, hx, lt_of_not_ge hgt⟩) (hnez x hx)
  obtain ⟨x₁, hx₁, hFx₁⟩ := h1
  obtain ⟨x₂, hx₂, hFx₂⟩ := h2
  rcases le_total x₁ x₂ with hle | hle
  · obtain ⟨c, hc, hFc⟩ := intermediate_value_Ioo hle hF_cont.continuousOn ⟨hFx₁, hFx₂⟩
    exact hnez c ⟨lt_trans hx₁.1 hc.1, lt_trans hc.2 hx₂.2⟩ hFc
  · obtain ⟨c, hc, hFc⟩ := intermediate_value_Ioo' hle hF_cont.continuousOn ⟨hFx₁, hFx₂⟩
    exact hnez c ⟨lt_trans hx₂.1 hc.1, lt_trans hc.2 hx₁.2⟩ hFc

private lemma sign_flip_at_zero {F : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hFc : F c = 0) (hno : ¬ IsLocalExtr F c)
    (hL : (∀ x ∈ Set.Ioo a c, 0 < F x) ∨ (∀ x ∈ Set.Ioo a c, F x < 0))
    (hR : (∀ x ∈ Set.Ioo c b, 0 < F x) ∨ (∀ x ∈ Set.Ioo c b, F x < 0)) :
    (∀ x ∈ Set.Ioo c b, 0 < F x) ↔ ¬ (∀ x ∈ Set.Ioo a c, 0 < F x) := by
  have hnhds : Set.Ioo a b ∈ 𝓝 c := Ioo_mem_nhds hac hcb
  have hnot_pos : ¬ ((∀ x ∈ Set.Ioo a c, 0 < F x) ∧ (∀ x ∈ Set.Ioo c b, 0 < F x)) := by
    rintro ⟨hLp, hRp⟩
    refine hno (Or.inl (Filter.mem_of_superset hnhds fun x hx ↦ ?_))
    rw [hFc]
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · exact (hLp x ⟨hx.1, hlt⟩).le
    · exact hFc.ge
    · exact (hRp x ⟨hgt, hx.2⟩).le
  have hnot_neg : ¬ ((∀ x ∈ Set.Ioo a c, F x < 0) ∧ (∀ x ∈ Set.Ioo c b, F x < 0)) := by
    rintro ⟨hLn, hRn⟩
    refine hno (Or.inr (Filter.mem_of_superset hnhds fun x hx ↦ ?_))
    rw [hFc]
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · exact (hLn x ⟨hx.1, hlt⟩).le
    · exact hFc.le
    · exact (hRn x ⟨hgt, hx.2⟩).le
  refine ⟨fun hRp hLp ↦ hnot_pos ⟨hLp, hRp⟩, fun hnotLp ↦ ?_⟩
  exact hR.resolve_right fun hRn ↦ hnot_neg ⟨hL.resolve_left hnotLp, hRn⟩

/-- A continuous `T`-periodic function (`T > 0`) with `F 0 = 0` whose zeros in `(0, T]` are
exactly `t 0 < t 1 < ... < t (N - 1)` and none of which is a local extremum has an even number
`N` of zeros per period. -/
theorem even_signChanges_of_periodic_continuous {F : ℝ → ℝ} {T : ℝ} {N : ℕ}
    (hF_cont : Continuous F) (hF_per : Function.Periodic F T) (hT : 0 < T)
    (hF0 : F 0 = 0) (t : Fin N → ℝ) (ht_mono : StrictMono t)
    (ht_mem : ∀ i : Fin N, t i ∈ Set.Ioc 0 T)
    (ht_zeros : ∀ x ∈ Set.Ioc 0 T, F x = 0 ↔ ∃ i : Fin N, t i = x)
    (h_no_extr : ∀ x ∈ Set.Ioc 0 T, F x = 0 → ¬ IsLocalExtr F x) :
    Even N := by
  have hFT : F T = 0 := by simpa [zero_add] using (hF_per 0).trans hF0
  have hT_mem : T ∈ Set.Ioc 0 T := ⟨hT, le_rfl⟩
  obtain ⟨iT, hiT⟩ := (ht_zeros T hT_mem).mp hFT
  have hN : 0 < N := Fin.pos iT
  have ht_last : t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = T :=
    le_antisymm (ht_mem _).2
      (hiT ▸ ht_mono.monotone (show iT ≤ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ from by
        change iT.1 ≤ N - 1; omega))
  let s : Fin (N + 1) → ℝ := Fin.cons 0 t
  have hs0 : s 0 = 0 := rfl
  have hs_succ : ∀ i : Fin N, s i.succ = t i := fun _ ↦ rfl
  have hs_last : s (Fin.last N) = T := by
    have hfl : Fin.last N = (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ := by
      ext; simp [Fin.last]; omega
    rw [hfl, hs_succ, ht_last]
  have hs_mono : StrictMono s := by
    intro i j
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun l _ ↦ ?_) j
      simpa [hs0, hs_succ] using (ht_mem l).1
    · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun l h ↦ ?_) j
      exact ht_mono (Fin.succ_lt_succ_iff.mp h)
  have hnez : ∀ k : Fin N, ∀ x ∈ Set.Ioo (s k.castSucc) (s k.succ), F x ≠ 0 := by
    intro k x hx hFx
    have hx_mem : x ∈ Set.Ioc 0 T :=
      ⟨lt_of_le_of_lt (hs0 ▸ hs_mono.monotone (Fin.zero_le _)) hx.1,
       le_trans hx.2.le (hs_last ▸ hs_mono.monotone (Fin.le_last _))⟩
    obtain ⟨j, hj⟩ := (ht_zeros x hx_mem).mp hFx
    rw [← hj, ← hs_succ j] at hx
    have hk1 : k.1 < j.1 + 1 := hs_mono.lt_iff_lt.mp hx.1
    have hk2 : j.1 + 1 < k.1 + 1 := hs_mono.lt_iff_lt.mp hx.2
    omega
  have hsign : ∀ k : Fin N,
      (∀ x ∈ Set.Ioo (s k.castSucc) (s k.succ), 0 < F x) ∨
        (∀ x ∈ Set.Ioo (s k.castSucc) (s k.succ), F x < 0) :=
    fun k ↦ constant_sign_on_Ioo hF_cont (hnez k)
  let P : Fin N → Prop := fun k ↦ ∀ x ∈ Set.Ioo (s k.castSucc) (s k.succ), 0 < F x
  have hstep : ∀ (k : ℕ) (hk : k + 1 < N), P ⟨k + 1, hk⟩ ↔ ¬ P ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    intro k hk
    let i : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let i' : Fin N := ⟨k + 1, hk⟩
    have hmid : i'.castSucc = i.succ := rfl
    have hac : s i.castSucc < s i.succ := hs_mono Fin.castSucc_lt_succ
    have hcb : s i.succ < s i'.succ := hmid ▸ hs_mono Fin.castSucc_lt_succ
    have hFi : F (s i.succ) = 0 := hs_succ i ▸ (ht_zeros (t i) (ht_mem i)).mpr ⟨i, rfl⟩
    have hR : (∀ x ∈ Set.Ioo (s i.succ) (s i'.succ), 0 < F x) ∨
        (∀ x ∈ Set.Ioo (s i.succ) (s i'.succ), F x < 0) := hmid ▸ hsign i'
    exact sign_flip_at_zero hac hcb hFi (h_no_extr (t i) (ht_mem i) hFi) (hsign i) hR
  have hpar : ∀ (k : ℕ) (hk : k < N),
      P ⟨k, hk⟩ ↔ (if Even k then P ⟨0, hN⟩ else ¬ P ⟨0, hN⟩) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have h1 := hstep k hk
      have h2 := ih (Nat.lt_of_succ_lt hk)
      by_cases he : Even k
      · have hne : ¬ Even (k + 1) := by obtain ⟨m, rfl⟩ := he; intro ⟨r, hr⟩; omega
        simp only [he, hne, ↓reduceIte] at h2 ⊢
        exact h1.trans (not_congr h2)
      · have he' : Even (k + 1) := by
          rcases Nat.even_or_odd k with h | ⟨m, rfl⟩
          · exact absurd h he
          · exact ⟨m + 1, by omega⟩
        simp only [he, he', ↓reduceIte] at h2 ⊢
        exact h1.trans ((not_congr h2).trans not_not)
  have hwrap : P ⟨0, hN⟩ ↔ ¬ P ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
    let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    have hlast_succ : s lastIdx.succ = T := by
      have : lastIdx.succ = Fin.last N := by ext; simp [lastIdx, Fin.last]; omega
      rw [this, hs_last]
    have h0_cast : s (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
    have h0_succ : s (⟨0, hN⟩ : Fin N).succ = t ⟨0, hN⟩ := rfl
    have hshift : ∀ Q : ℝ → Prop,
        (∀ x ∈ Set.Ioo T (T + t ⟨0, hN⟩), Q (F x)) ↔
          (∀ x ∈ Set.Ioo (s (⟨0, hN⟩ : Fin N).castSucc) (s (⟨0, hN⟩ : Fin N).succ), Q (F x)) := by
      intro Q
      rw [h0_cast, h0_succ]
      constructor
      · intro h x hx
        have := h (x + T) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rwa [hF_per x] at this
      · intro h x hx
        have := h (x - T) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rwa [hF_per.sub_eq x] at this
    have hac : s lastIdx.castSucc < T := hlast_succ ▸ hs_mono Fin.castSucc_lt_succ
    have hcb : T < T + t ⟨0, hN⟩ := by linarith [(ht_mem ⟨0, hN⟩).1]
    have hL : (∀ x ∈ Set.Ioo (s lastIdx.castSucc) T, 0 < F x) ∨
        (∀ x ∈ Set.Ioo (s lastIdx.castSucc) T, F x < 0) := hlast_succ ▸ hsign lastIdx
    have hR : (∀ x ∈ Set.Ioo T (T + t ⟨0, hN⟩), 0 < F x) ∨
        (∀ x ∈ Set.Ioo T (T + t ⟨0, hN⟩), F x < 0) :=
      (hsign ⟨0, hN⟩).imp (hshift (0 < ·)).mpr (hshift (· < 0)).mpr
    have hflip := sign_flip_at_zero hac hcb hFT (h_no_extr T hT_mem hFT) hL hR
    rw [hshift (0 < ·), ← hlast_succ] at hflip
    exact hflip
  have hlast_par := hpar (N - 1) (Nat.sub_lt hN Nat.one_pos)
  by_cases he : Even (N - 1)
  · simp only [he, ↓reduceIte] at hlast_par
    have hcontra : P ⟨0, hN⟩ ↔ ¬ P ⟨0, hN⟩ := hwrap.trans (not_congr hlast_par)
    exact absurd (hcontra.mpr fun hp ↦ (hcontra.mp hp) hp)
      (hcontra.mp (hcontra.mpr fun hp ↦ (hcontra.mp hp) hp))
  · rcases Nat.even_or_odd (N - 1) with h | ⟨m, hm⟩
    · exact absurd h he
    · exact ⟨m + 1, by omega⟩

/-! ### Strictly positive inputs -/

/-- If `F` is strictly positive everywhere, `lam > 0`, and `k` is an even integer, then the
transverse eigenvalue `(-1)^(k + 1) * F θ` is strictly negative everywhere (so the critical
manifold `ω + Ω = kπ` is globally attracting) and every solution of the critical slow flow
`Ω' = lam * (kπ - Ω)`, `ω = kπ - Ω` decays exponentially to `0`. -/
theorem strictly_positive_input_slow_decay {F : ℝ → ℝ} {lam : ℝ} {k : ℤ} {Ω ω : ℝ → ℝ}
    (hF : ∀ θ : ℝ, 0 < F θ) (hlam : 0 < lam) (hk : Even k)
    (hΩ : ∀ t : ℝ, HasDerivAt Ω (lam * ((k : ℝ) * Real.pi - Ω t)) t)
    (hω : ∀ t : ℝ, ω t = (k : ℝ) * Real.pi - Ω t) :
    (∀ θ : ℝ, (-1 : ℝ) ^ (k + 1) * F θ < 0) ∧
    (∀ t : ℝ, ω t = ω 0 * Real.exp (-lam * t)) ∧
    Tendsto ω atTop (𝓝 0) := by
  have heig : ∀ θ : ℝ, (-1 : ℝ) ^ (k + 1) * F θ < 0 := by
    intro θ
    obtain ⟨m, rfl⟩ := hk
    have hpow : (-1 : ℝ) ^ (m + m + 1) = -1 := by
      rw [show m + m + 1 = 2 * m + 1 by ring, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
        zpow_one]
      norm_num
    rw [hpow]
    linarith [hF θ]
  have hω_deriv : ∀ t : ℝ, HasDerivAt ω (-lam * ω t) t := by
    intro t
    have h1 := (hasDerivAt_const t ((k : ℝ) * Real.pi)).fun_sub (hΩ t)
    rw [show ω = fun s ↦ (k : ℝ) * Real.pi - Ω s from funext hω]
    convert h1 using 1
    ring
  have hdecay : ∀ t : ℝ, ω t = ω 0 * Real.exp (-lam * t) := by
    let g : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * ω t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      have hmul := hlin.exp.fun_mul (hω_deriv t)
      convert hmul using 1
      ring
    have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
        (fun s ↦ (hg_deriv s).deriv) t 0
    intro t
    have hgt := hg_const t
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hgt
    have hcancel : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      ω t = (Real.exp (lam * t) * Real.exp (-lam * t)) * ω t := by rw [hcancel, one_mul]
      _ = (Real.exp (lam * t) * ω t) * Real.exp (-lam * t) := by ring
      _ = ω 0 * Real.exp (-lam * t) := congrArg (· * Real.exp (-lam * t)) hgt
  have hlim : Tendsto ω atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -lam * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    have hmul : Tendsto (fun t : ℝ ↦ ω 0 * Real.exp (-lam * t)) atTop (𝓝 (ω 0 * 0)) :=
      (Real.tendsto_exp_atBot.comp hneg).const_mul (ω 0)
    simp only [mul_zero] at hmul
    exact hmul.congr fun t ↦ (hdecay t).symm
  exact ⟨heig, hdecay, hlim⟩

end

end Papers.arxiv_2108_07423
