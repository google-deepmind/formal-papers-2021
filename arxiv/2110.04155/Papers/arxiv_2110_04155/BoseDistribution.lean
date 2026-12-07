module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q. H. Liu, "Asynchronous finite differences
   in most probable distribution with finite numbers of particles", arXiv:2110.04155 (v2),
   https://arxiv.org/abs/2110.04155, DOI: https://doi.org/10.1016/j.aop.2022.168884. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2110_04155.DiscreteCalculus

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asynchronous Finite Differences and the Bose Distribution

This module formalizes Section III of Q. H. Liu, "Asynchronous finite differences in most
probable distribution with finite numbers of particles" (`arXiv:2110.04155v2`), deriving the
exact Bose-Einstein distribution without Stirling's approximation under standard Lean axioms.

## Main declarations

* `boseSingleOmega`, `boseOmega`, `bosePsi1`, `boseFunctional`, `boseSingleLagrangian`: Bose
  microstate count `Ω`, variational functional `f`, and single-level Lagrangian.
* `fwdDiff_bosePsi1`, `backwardDiff_bosePsi1`, `fwdDiff_iter_two_bosePsi1`,
  `backwardDiff_iter_two_bosePsi1`: first- and second-order differences of `Ψ₁(g, n)` (Table I).
* `pairDiffFF_bose`–`pairDiffBB_bose`, `*_stationary_iff`, `boseDistribution_eq_of_oneFtwoB`,
  `bose_ratios_tendsto_one`, `bose_solutions_ratio_tendsto_one`: Tables II–III, `BED`, and
  large-`n` convergence.
* `boseSecondArgFF`–`boseSecondArgBB`, `pairDiff2FF_bose`–`pairDiff2BB_bose`,
  `bose1_identity`–`bose3_pos`, `bose_secondOrder_selection_ge_two`,
  `bose_secondOrder_selection_deg_one`: Table IV, Eqs. `Bose1`–`Bose3`, and unique second-order
  selection of `1f2b` for `n ≥ 2`.
* `nonvacuity_boseDistribution_selection`: concrete non-vacuity witness at `g = 2, n = 2`.

## Source correspondence (`main.tex:353-493`)

* Eqs. `BOSE`, `BOSE-2`: `boseSingleOmega`, `boseOmega`, `boseFunctional`,
  `boseFunctional_eq_log_boseOmega`.
* Table I: `fwdDiff_bosePsi1`, `backwardDiff_bosePsi1`, `fwdDiff_iter_two_bosePsi1`,
  `backwardDiff_iter_two_bosePsi1`.
* Tables II–III & Eqs. `BOSE-3`–`BOSE-4`, `BED`, large-`n` limit:
  `pairDiffFF_bose`–`pairDiffBB_bose`, `*_stationary_iff`, `boseDistribution_eq_of_oneFtwoB`,
  `bose_ratios_tendsto_one`, `bose_solutions_ratio_tendsto_one`.
* Table IV & Eqs. `Bose1`–`Bose3`: `boseSecondArgFF`–`boseSecondArgBB`,
  `pairDiff2FF_bose`–`pairDiff2BB_bose`, `bose1_identity`–`bose3_pos`,
  `bose_secondOrder_selection_ge_two`, `bose_secondOrder_selection_deg_one`.
-/

public section

namespace Papers.arxiv_2110_04155

open Filter
open scoped fwdDiff Topology

section MicrostatesAndFunctional

/-- Single-level Bose-Einstein microstate count `(n + g - 1).choose n`. -/
def boseSingleOmega (g n : ℕ) : ℕ := (n + g - 1).choose n

/-- Unfolded definition of `boseSingleOmega`. -/
theorem boseSingleOmega_def (g : ℕ) :
    boseSingleOmega g = fun n ↦ (n + g - 1).choose n := by rfl

/-- Evaluation of `boseSingleOmega`. -/
@[simp, grind =]
theorem boseSingleOmega_apply (g n : ℕ) :
    boseSingleOmega g n = (n + g - 1).choose n := by rfl

/-- For positive degeneracy `1 ≤ g`, the single-level Bose microstate count is positive. -/
theorem boseSingleOmega_pos {g : ℕ} (hg : 1 ≤ g) (n : ℕ) : 0 < boseSingleOmega g n :=
  Nat.choose_pos (by omega)

/-- Factorial-ratio formula for `boseSingleOmega` when `1 ≤ g`. -/
theorem boseSingleOmega_eq_factorial_div {g : ℕ} (hg : 1 ≤ g) (n : ℕ) :
    (boseSingleOmega g n : ℝ) =
      ((n + g - 1).factorial : ℝ) / ((n.factorial : ℝ) * ((g - 1).factorial : ℝ)) := by
  rw [boseSingleOmega_apply, Nat.cast_choose (K := ℝ) (by omega)]
  have hsub : n + g - 1 - n = g - 1 := by omega
  rw [hsub]

/-- Total Bose-Einstein microstate count `∏ i ∈ s, (n i + g i - 1).choose (n i)` over energy
levels in `s`. -/
def boseOmega {ι : Type*} (s : Finset ι) (g n : ι → ℕ) : ℕ :=
  ∏ i ∈ s, boseSingleOmega (g i) (n i)

/-- Unfolded definition of `boseOmega`. -/
theorem boseOmega_def {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    boseOmega s g = fun n ↦ ∏ i ∈ s, boseSingleOmega (g i) (n i) := by rfl

/-- Evaluation of `boseOmega`. -/
@[simp, grind =]
theorem boseOmega_apply {ι : Type*} (s : Finset ι) (g n : ι → ℕ) :
    boseOmega s g n = ∏ i ∈ s, (n i + g i - 1).choose (n i) := by rfl

/-- When every level in `s` has degeneracy `1 ≤ g i`, `boseOmega` is strictly positive. -/
theorem boseOmega_pos {ι : Type*} (s : Finset ι) {g : ι → ℕ} (hg : ∀ i ∈ s, 1 ≤ g i)
    (n : ι → ℕ) : 0 < boseOmega s g n :=
  Finset.prod_pos fun i hi ↦ Nat.choose_pos (by have := hg i hi; omega)

/-- Product of factorial ratios for `boseOmega` when `∀ i ∈ s, 1 ≤ g i`. -/
theorem boseOmega_eq_prod_factorial_div {ι : Type*} (s : Finset ι) {g : ι → ℕ}
    (hg : ∀ i ∈ s, 1 ≤ g i) (n : ι → ℕ) :
    (boseOmega s g n : ℝ) =
      ∏ i ∈ s, ((n i + g i - 1).factorial : ℝ) /
        (((n i).factorial : ℝ) * ((g i - 1).factorial : ℝ)) := by
  rw [boseOmega_apply, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simpa only [boseSingleOmega_apply] using boseSingleOmega_eq_factorial_div (hg i hi) (n i)

/-- First log-factorial Bose function `Ψ₁(g, n) = logFactorial (n + g - 1)`. -/
noncomputable def bosePsi1 (g : ℕ) (n : ℤ) : ℝ := logFactorial (n + (g : ℤ) - 1)

/-- Unfolded definition of `bosePsi1`. -/
theorem bosePsi1_def (g : ℕ) :
    bosePsi1 g = fun n ↦ logFactorial (n + (g : ℤ) - 1) := by rfl

/-- Evaluation of `bosePsi1`. -/
@[simp, grind =]
theorem bosePsi1_apply (g : ℕ) (n : ℤ) :
    bosePsi1 g n = logFactorial (n + (g : ℤ) - 1) := by rfl

/-- Bose variational functional `f` with Lagrange multipliers `α` and `β` for total particle
number `N` and energy `E`. -/
noncomputable def boseFunctional {ι : Type*} (s : Finset ι) (g n : ι → ℕ) (ε : ι → ℝ)
    (α β N E : ℝ) : ℝ :=
  (∑ i ∈ s,
    (bosePsi1 (g i) (n i) - logFactorial (n i) - logFactorial ((g i - 1 : ℕ) : ℤ))) -
    α * ((∑ i ∈ s, (n i : ℝ)) - N) - β * ((∑ i ∈ s, (n i : ℝ) * ε i) - E)

/-- Unfolded definition of `boseFunctional`. -/
theorem boseFunctional_def {ι : Type*} (s : Finset ι) (g n : ι → ℕ) (ε : ι → ℝ)
    (α β N : ℝ) :
    boseFunctional s g n ε α β N = fun E ↦
      (∑ i ∈ s,
        (bosePsi1 (g i) (n i) - logFactorial (n i) - logFactorial ((g i - 1 : ℕ) : ℤ))) -
        α * ((∑ i ∈ s, (n i : ℝ)) - N) - β * ((∑ i ∈ s, (n i : ℝ) * ε i) - E) := by rfl

/-- Evaluation of `boseFunctional`. -/
@[simp, grind =]
theorem boseFunctional_apply {ι : Type*} (s : Finset ι) (g n : ι → ℕ) (ε : ι → ℝ)
    (α β N E : ℝ) :
    boseFunctional s g n ε α β N E =
      (∑ i ∈ s,
        (logFactorial ((n i : ℤ) + (g i : ℤ) - 1) - logFactorial (n i) -
          logFactorial ((g i - 1 : ℕ) : ℤ))) -
        α * ((∑ i ∈ s, (n i : ℝ)) - N) - β * ((∑ i ∈ s, (n i : ℝ) * ε i) - E) := by rfl

/-- Logarithm of `boseSingleOmega` in terms of `bosePsi1` and `logFactorial`. -/
theorem log_boseSingleOmega {g : ℕ} (hg : 1 ≤ g) (n : ℕ) :
    Real.log (boseSingleOmega g n : ℝ) =
      bosePsi1 g n - logFactorial n - logFactorial ((g - 1 : ℕ) : ℤ) := by
  rw [boseSingleOmega_eq_factorial_div hg n]
  rw [Real.log_div (by positivity) (mul_ne_zero (by positivity) (by positivity)),
    Real.log_mul (by positivity) (by positivity), bosePsi1_apply]
  have hcast : ((n : ℤ) + (g : ℤ) - 1) = ((n + g - 1 : ℕ) : ℤ) := by omega
  rw [hcast, logFactorial_natCast, logFactorial_natCast, logFactorial_natCast]; ring

/-- Logarithm of `boseOmega` decomposes as the sum of single-level log-factorial terms when
`∀ i ∈ s, 1 ≤ g i`. -/
theorem log_boseOmega_eq_sum {ι : Type*} (s : Finset ι) (g n : ι → ℕ)
    (hg : ∀ i ∈ s, 1 ≤ g i) :
    Real.log (boseOmega s g n : ℝ) =
      ∑ i ∈ s,
        (bosePsi1 (g i) (n i) - logFactorial (n i) - logFactorial ((g i - 1 : ℕ) : ℤ)) := by
  rw [boseOmega_apply, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simpa only [boseSingleOmega_apply] using log_boseSingleOmega (hg i hi) (n i)
  · intro i hi
    exact_mod_cast (Nat.choose_pos (by have := hg i hi; omega)).ne'

/-- Equivalence of `boseFunctional` with `Real.log (boseOmega s g n)` plus Lagrange multiplier
constraint terms when `∀ i ∈ s, 1 ≤ g i`. -/
theorem boseFunctional_eq_log_boseOmega {ι : Type*} (s : Finset ι) (g n : ι → ℕ)
    (ε : ι → ℝ) (α β N E : ℝ) (hg : ∀ i ∈ s, 1 ≤ g i) :
    boseFunctional s g n ε α β N E =
      Real.log (boseOmega s g n : ℝ) -
        α * ((∑ i ∈ s, (n i : ℝ)) - N) - β * ((∑ i ∈ s, (n i : ℝ) * ε i) - E) := by
  rw [boseFunctional_def, log_boseOmega_eq_sum s g n hg]

/-- Single-level Bose Lagrangian `Ψ₁(g, n) - logFactorial n - (α + β * ε) * n`. -/
noncomputable def boseSingleLagrangian (g : ℕ) (α β ε : ℝ) (n : ℤ) : ℝ :=
  bosePsi1 g n - logFactorial n - (α + β * ε) * (n : ℝ)

/-- Unfolded definition of `boseSingleLagrangian`. -/
theorem boseSingleLagrangian_def (g : ℕ) (α β ε : ℝ) :
    boseSingleLagrangian g α β ε = fun n ↦
      bosePsi1 g n - logFactorial n - (α + β * ε) * (n : ℝ) := by rfl

/-- Evaluation of `boseSingleLagrangian`. -/
@[simp, grind =]
theorem boseSingleLagrangian_apply (g : ℕ) (α β ε : ℝ) (n : ℤ) :
    boseSingleLagrangian g α β ε n =
      logFactorial (n + (g : ℤ) - 1) - logFactorial n - (α + β * ε) * (n : ℝ) := by rfl

/-- Decomposition of `boseFunctional` into a sum of single-level Lagrangians plus terms
independent of `n`. -/
theorem boseFunctional_eq_sum_boseSingleLagrangian {ι : Type*} (s : Finset ι) (g n : ι → ℕ)
    (ε : ι → ℝ) (α β N E : ℝ) :
    boseFunctional s g n ε α β N E =
      (∑ i ∈ s,
        (boseSingleLagrangian (g i) α β (ε i) (n i) - logFactorial ((g i - 1 : ℕ) : ℤ))) +
        α * N + β * E := by
  simp only [boseFunctional_apply, boseSingleLagrangian_apply, Int.cast_natCast]
  rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have hsum : (∑ i ∈ s, (logFactorial ((n i : ℤ) + (g i : ℤ) - 1) - logFactorial (n i) -
      (α + β * ε i) * (n i : ℝ) - logFactorial ((g i - 1 : ℕ) : ℤ))) =
      (∑ i ∈ s, (logFactorial ((n i : ℤ) + (g i : ℤ) - 1) - logFactorial (n i) -
        logFactorial ((g i - 1 : ℕ) : ℤ))) -
        (∑ i ∈ s, α * (n i : ℝ)) - ∑ i ∈ s, β * ((n i : ℝ) * ε i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

end MicrostatesAndFunctional

section TableOneDifferences

private theorem fwdDiff_neg_at (f : ℤ → ℝ) (n : ℤ) :
    fwdDiff (1 : ℤ) (-f) n = -fwdDiff (1 : ℤ) f n := by
  simp only [fwdDiff, Pi.neg_apply]; ring

private theorem fwdDiff_iter_two_neg_at (f : ℤ → ℝ) (n : ℤ) :
    (fwdDiff (1 : ℤ))^[2] (-f) n = -(fwdDiff (1 : ℤ))^[2] f n := by
  simp only [fwdDiff_iter_two_real_apply, Pi.neg_apply]; ring

/-- First-order forward difference of `bosePsi1 g`: `Δ_[1] (bosePsi1 g) n = Real.log (n + g)`
for `1 ≤ g` and `0 ≤ n`. -/
theorem fwdDiff_bosePsi1 {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 0 ≤ n) :
    fwdDiff (1 : ℤ) (bosePsi1 g) n = Real.log ((n : ℝ) + g) := by
  have hshift :
      fwdDiff (1 : ℤ) (bosePsi1 g) n = fwdDiff (1 : ℤ) logFactorial (n + (g : ℤ) - 1) := by
    simp only [fwdDiff, bosePsi1_apply]; ring_nf
  have hcast : (((n + (g : ℤ) - 1 : ℤ) : ℝ) + 1) = (n : ℝ) + g := by push_cast; ring
  rw [hshift, fwdDiff_logFactorial (by omega), hcast]

/-- First-order backward difference of `bosePsi1 g`:
`backwardDiff 1 (bosePsi1 g) n = Real.log (n + g - 1)` for `2 ≤ n + g`. -/
theorem backwardDiff_bosePsi1 {g : ℕ} {n : ℤ} (hng : 2 ≤ n + (g : ℤ)) :
    backwardDiff (1 : ℤ) (bosePsi1 g) n = Real.log ((n : ℝ) + g - 1) := by
  have hshift :
      backwardDiff (1 : ℤ) (bosePsi1 g) n =
        backwardDiff (1 : ℤ) logFactorial (n + (g : ℤ) - 1) := by
    simp only [backwardDiff_apply, bosePsi1_apply]; ring_nf
  have hcast : ((n + (g : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) + g - 1 := by push_cast; ring
  rw [hshift, backwardDiff_logFactorial (by omega), hcast]

/-- Second-order forward difference of `bosePsi1 g`:
`(fwdDiff 1)^[2] (bosePsi1 g) n = Real.log ((n + g + 1) / (n + g))` for `1 ≤ g` and `0 ≤ n`. -/
theorem fwdDiff_iter_two_bosePsi1 {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 0 ≤ n) :
    (fwdDiff (1 : ℤ))^[2] (bosePsi1 g) n = Real.log (((n : ℝ) + g + 1) / ((n : ℝ) + g)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, fwdDiff,
    fwdDiff_bosePsi1 hg (by omega), fwdDiff_bosePsi1 hg hn]
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hcast : ((n + 1 : ℤ) : ℝ) + g = (n : ℝ) + g + 1 := by push_cast; ring
  rw [hcast, Real.log_div (by linarith) (by linarith)]

/-- Second-order backward difference of `bosePsi1 g`:
`(backwardDiff 1)^[2] (bosePsi1 g) n = Real.log ((n + g - 1) / (n + g - 2))` for
`3 ≤ n + g`. -/
theorem backwardDiff_iter_two_bosePsi1 {g : ℕ} {n : ℤ} (hng : 3 ≤ n + (g : ℤ)) :
    (backwardDiff (1 : ℤ))^[2] (bosePsi1 g) n =
      Real.log (((n : ℝ) + g - 1) / ((n : ℝ) + g - 2)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, backwardDiff_apply,
    backwardDiff_bosePsi1 (by omega), backwardDiff_bosePsi1 (by omega)]
  have hng' : (3 : ℝ) ≤ (n : ℝ) + g := by exact_mod_cast hng
  have hcast : ((n - 1 : ℤ) : ℝ) + g - 1 = (n : ℝ) + g - 2 := by push_cast; ring
  rw [hcast, Real.log_div (by linarith) (by linarith)]

end TableOneDifferences

section TablesTwoThreeAndAsymptotics

/-- The Lagrange multiplier linear term `n ↦ -(α + β * ε) * n` belongs to `IsDiscreteLinear 1`. -/
theorem boseMultiplier_isDiscreteLinear (α β ε : ℝ) :
    IsDiscreteLinear (1 : ℤ) (fun n : ℤ ↦ -(α + β * ε) * (n : ℝ)) :=
  (isDiscreteLinear_int_real_iff_affine _).mpr ⟨-(α + β * ε), 0, fun n ↦ by ring⟩

private theorem fwdDiff_boseMultiplier (α β ε : ℝ) (n : ℤ) :
    fwdDiff (1 : ℤ) (fun k : ℤ ↦ -(α + β * ε) * (k : ℝ)) n = -(α + β * ε) := by
  simp only [fwdDiff, Int.cast_add, Int.cast_one]; ring

/-- Absorbing the linear multiplier term into `bosePsi1 g` shifts all four first-order pair
differences by `-(α + β * ε)`. -/
theorem bose_pairDiff_linear_absorb (g : ℕ) (α β ε : ℝ) :
    (pairDiffFF (1 : ℤ) (bosePsi1 g + fun k : ℤ ↦ -(α + β * ε) * (k : ℝ)) (-logFactorial) =
        fun n ↦ pairDiffFF (1 : ℤ) (bosePsi1 g) (-logFactorial) n - (α + β * ε)) ∧
      (pairDiffFB (1 : ℤ) (bosePsi1 g + fun k : ℤ ↦ -(α + β * ε) * (k : ℝ)) (-logFactorial) =
        fun n ↦ pairDiffFB (1 : ℤ) (bosePsi1 g) (-logFactorial) n - (α + β * ε)) ∧
      (pairDiffBF (1 : ℤ) (bosePsi1 g + fun k : ℤ ↦ -(α + β * ε) * (k : ℝ)) (-logFactorial) =
        fun n ↦ pairDiffBF (1 : ℤ) (bosePsi1 g) (-logFactorial) n - (α + β * ε)) ∧
      (pairDiffBB (1 : ℤ) (bosePsi1 g + fun k : ℤ ↦ -(α + β * ε) * (k : ℝ)) (-logFactorial) =
        fun n ↦ pairDiffBB (1 : ℤ) (bosePsi1 g) (-logFactorial) n - (α + β * ε)) := by
  have hl := boseMultiplier_isDiscreteLinear α β ε
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext n
  · rw [pairDiffFF_add_left, Pi.add_apply, fwdDiff_boseMultiplier]; ring
  · rw [pairDiffFB_add_left, Pi.add_apply, fwdDiff_boseMultiplier]; ring
  · rw [pairDiffBF_add_linear_left hl, Pi.add_apply, fwdDiff_boseMultiplier]; ring
  · rw [pairDiffBB_add_linear_left hl, Pi.add_apply, fwdDiff_boseMultiplier]; ring

/-- Absorbing the linear multiplier term into `bosePsi1 g` leaves all four second-order pair
differences invariant. -/
theorem bose_pairDiff2_linear_absorb (g : ℕ) (α β ε : ℝ) :
    (pairDiff2FF (1 : ℤ) (bosePsi1 g + fun k : ℤ ↦ -(α + β * ε) * (k : ℝ)) (-logFactorial) =
        pairDiff2FF (1 : ℤ) (bosePsi1 g) (-logFactorial)) ∧
      (pairDiff2FB (1 : ℤ) (bosePsi1 g + fun k : ℤ ↦ -(α + β * ε) * (k : ℝ)) (-logFactorial) =
        pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial)) ∧
      (pairDiff2BF (1 : ℤ) (bosePsi1 g + fun k : ℤ ↦ -(α + β * ε) * (k : ℝ)) (-logFactorial) =
        pairDiff2BF (1 : ℤ) (bosePsi1 g) (-logFactorial)) ∧
      (pairDiff2BB (1 : ℤ) (bosePsi1 g + fun k : ℤ ↦ -(α + β * ε) * (k : ℝ)) (-logFactorial) =
        pairDiff2BB (1 : ℤ) (bosePsi1 g) (-logFactorial)) := by
  have hl := boseMultiplier_isDiscreteLinear α β ε
  exact ⟨pairDiff2FF_add_linear_left hl, pairDiff2FB_add_linear_left hl,
    pairDiff2BF_add_linear_left hl, pairDiff2BB_add_linear_left hl⟩

/-- Table II (`1f2f`): `pairDiffFF 1 (bosePsi1 g) (-logFactorial) n = log (n + g) - log (n + 1)`
for `1 ≤ g` and `0 ≤ n`. -/
theorem pairDiffFF_bose {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 0 ≤ n) :
    pairDiffFF (1 : ℤ) (bosePsi1 g) (-logFactorial) n =
      Real.log ((n : ℝ) + g) - Real.log ((n : ℝ) + 1) := by
  rw [pairDiffFF_apply, fwdDiff_bosePsi1 hg hn, fwdDiff_neg_at,
    fwdDiff_logFactorial hn, ← sub_eq_add_neg]

/-- Table II (`1f2b`): `pairDiffFB 1 (bosePsi1 g) (-logFactorial) n = log (n + g) - log n`
for `1 ≤ g` and `1 ≤ n`. -/
theorem pairDiffFB_bose {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 1 ≤ n) :
    pairDiffFB (1 : ℤ) (bosePsi1 g) (-logFactorial) n =
      Real.log ((n : ℝ) + g) - Real.log (n : ℝ) := by
  rw [pairDiffFB_apply, fwdDiff_bosePsi1 hg (by omega), backwardDiff_neg, Pi.neg_apply,
    backwardDiff_logFactorial hn, ← sub_eq_add_neg]

/-- Table II (`1b2f`):
`pairDiffBF 1 (bosePsi1 g) (-logFactorial) n = log (n + g - 1) - log (n + 1)` for `2 ≤ n + g`
and `0 ≤ n`. -/
theorem pairDiffBF_bose {g : ℕ} {n : ℤ} (hng : 2 ≤ n + (g : ℤ)) (hn : 0 ≤ n) :
    pairDiffBF (1 : ℤ) (bosePsi1 g) (-logFactorial) n =
      Real.log ((n : ℝ) + g - 1) - Real.log ((n : ℝ) + 1) := by
  rw [pairDiffBF_apply, backwardDiff_bosePsi1 hng, fwdDiff_neg_at,
    fwdDiff_logFactorial hn, ← sub_eq_add_neg]

/-- Table II (`1b2b`):
`pairDiffBB 1 (bosePsi1 g) (-logFactorial) n = log (n + g - 1) - log n` for `2 ≤ n + g` and
`1 ≤ n`. -/
theorem pairDiffBB_bose {g : ℕ} {n : ℤ} (hng : 2 ≤ n + (g : ℤ)) (hn : 1 ≤ n) :
    pairDiffBB (1 : ℤ) (bosePsi1 g) (-logFactorial) n =
      Real.log ((n : ℝ) + g - 1) - Real.log (n : ℝ) := by
  rw [pairDiffBB_apply, backwardDiff_bosePsi1 hng, backwardDiff_neg, Pi.neg_apply,
    backwardDiff_logFactorial hn, ← sub_eq_add_neg]

private theorem log_sub_log_sub_eq_zero_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b - c = 0 ↔ a / b = Real.exp c := by
  rw [← Real.log_div ha.ne' hb.ne', sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h, Real.exp_log (div_pos ha hb)], fun h ↦ by rw [h, Real.log_exp]⟩

/-- Table III (`1f2f`): stationarity is equivalent to `(n + g) / (n + 1) = exp (α + β * ε)`. -/
theorem pairDiffFF_bose_stationary_iff {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 0 ≤ n)
    (α β ε : ℝ) :
    pairDiffFF (1 : ℤ) (bosePsi1 g) (-logFactorial) n - (α + β * ε) = 0 ↔
      ((n : ℝ) + g) / ((n : ℝ) + 1) = Real.exp (α + β * ε) := by
  rw [pairDiffFF_bose hg hn]
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  exact log_sub_log_sub_eq_zero_iff (by linarith) (by linarith)

/-- Table III (`1f2b`): stationarity is equivalent to `(n + g) / n = exp (α + β * ε)`. -/
theorem pairDiffFB_bose_stationary_iff {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 1 ≤ n)
    (α β ε : ℝ) :
    pairDiffFB (1 : ℤ) (bosePsi1 g) (-logFactorial) n - (α + β * ε) = 0 ↔
      ((n : ℝ) + g) / (n : ℝ) = Real.exp (α + β * ε) := by
  rw [pairDiffFB_bose hg hn]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  exact log_sub_log_sub_eq_zero_iff (by linarith) (by linarith)

/-- Table III (`1b2f`): stationarity is equivalent to
`(n + g - 1) / (n + 1) = exp (α + β * ε)`. -/
theorem pairDiffBF_bose_stationary_iff {g : ℕ} {n : ℤ} (hng : 2 ≤ n + (g : ℤ)) (hn : 0 ≤ n)
    (α β ε : ℝ) :
    pairDiffBF (1 : ℤ) (bosePsi1 g) (-logFactorial) n - (α + β * ε) = 0 ↔
      ((n : ℝ) + g - 1) / ((n : ℝ) + 1) = Real.exp (α + β * ε) := by
  rw [pairDiffBF_bose hng hn]
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hng' : (2 : ℝ) ≤ (n : ℝ) + g := by exact_mod_cast hng
  exact log_sub_log_sub_eq_zero_iff (by linarith) (by linarith)

/-- Table III (`1b2b`): stationarity is equivalent to `(n + g - 1) / n = exp (α + β * ε)`. -/
theorem pairDiffBB_bose_stationary_iff {g : ℕ} {n : ℤ} (hng : 2 ≤ n + (g : ℤ)) (hn : 1 ≤ n)
    (α β ε : ℝ) :
    pairDiffBB (1 : ℤ) (bosePsi1 g) (-logFactorial) n - (α + β * ε) = 0 ↔
      ((n : ℝ) + g - 1) / (n : ℝ) = Real.exp (α + β * ε) := by
  rw [pairDiffBB_bose hng hn]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hng' : (2 : ℝ) ≤ (n : ℝ) + g := by exact_mod_cast hng
  exact log_sub_log_sub_eq_zero_iff (by linarith) (by linarith)

/-- Exact equivalence between the `1f2b` ratio equation and the Bose-Einstein occupation
formula `n = g / (exp (α + β * ε) - 1)` with `1 < exp (α + β * ε)`, for `1 ≤ g` and
`1 ≤ n`. -/
theorem bose_oneFtwoB_ratio_iff_bed {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 1 ≤ n) (α β ε : ℝ) :
    ((n : ℝ) + g) / (n : ℝ) = Real.exp (α + β * ε) ↔
      1 < Real.exp (α + β * ε) ∧ (n : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) - 1) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < n)
  have hg' : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  set u : ℝ := Real.exp (α + β * ε)
  constructor
  · intro h
    have hu : 1 < u := by
      have hdiv : ((n : ℝ) + g) / (n : ℝ) = 1 + (g : ℝ) / (n : ℝ) := by field_simp
      rw [← h, hdiv]; linarith [div_pos hg' hn']
    have hmul : (n : ℝ) + g = u * (n : ℝ) := (div_eq_iff hn'.ne').mp h
    exact ⟨hu, eq_div_of_mul_eq (sub_ne_zero.mpr hu.ne') (by linarith)⟩
  · rintro ⟨hu, hbed⟩
    have hmul : (n : ℝ) * (u - 1) = (g : ℝ) := by
      rw [hbed, div_mul_cancel₀ _ (sub_ne_zero.mpr hu.ne')]
    exact (div_eq_iff hn'.ne').mpr (by linarith)

/-- Exact Bose-Einstein distribution derived from the `1f2b` first-order variational
equation. -/
theorem boseDistribution_eq_of_oneFtwoB {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 1 ≤ n)
    (α β ε : ℝ) :
    pairDiffFB (1 : ℤ) (bosePsi1 g) (-logFactorial) n - (α + β * ε) = 0 ↔
      1 < Real.exp (α + β * ε) ∧ (n : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) - 1) :=
  (pairDiffFB_bose_stationary_iff hg hn α β ε).trans (bose_oneFtwoB_ratio_iff_bed hg hn α β ε)

/-- Forward implication from the `1f2b` stationary equation directly to the Bose-Einstein
distribution formula. -/
theorem boseDistribution_of_oneFtwoB {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 1 ≤ n) {α β ε : ℝ}
    (hstat : pairDiffFB (1 : ℤ) (bosePsi1 g) (-logFactorial) n - (α + β * ε) = 0) :
    (n : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) - 1) :=
  ((boseDistribution_eq_of_oneFtwoB hg hn α β ε).mp hstat).2

/-- Explicit occupation solution for the `1f2f` stationary equation when `exp (α + β * ε) ≠ 1`. -/
theorem bose_oneFtwoF_eq_of_ratio {g : ℕ} {n : ℤ} (hn : 0 ≤ n) {α β ε : ℝ}
    (hne : Real.exp (α + β * ε) ≠ 1)
    (h : ((n : ℝ) + g) / ((n : ℝ) + 1) = Real.exp (α + β * ε)) :
    (n : ℝ) = ((g : ℝ) - Real.exp (α + β * ε)) / (Real.exp (α + β * ε) - 1) := by
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : (n : ℝ) + g = Real.exp (α + β * ε) * ((n : ℝ) + 1) :=
    (div_eq_iff (by linarith)).mp h
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hne) (by linarith)

/-- Explicit occupation solution for the `1b2f` stationary equation when `exp (α + β * ε) ≠ 1`. -/
theorem bose_oneBtwoF_eq_of_ratio {g : ℕ} {n : ℤ} (hn : 0 ≤ n) {α β ε : ℝ}
    (hne : Real.exp (α + β * ε) ≠ 1)
    (h : ((n : ℝ) + g - 1) / ((n : ℝ) + 1) = Real.exp (α + β * ε)) :
    (n : ℝ) = ((g : ℝ) - 1 - Real.exp (α + β * ε)) / (Real.exp (α + β * ε) - 1) := by
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : (n : ℝ) + g - 1 = Real.exp (α + β * ε) * ((n : ℝ) + 1) :=
    (div_eq_iff (by linarith)).mp h
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hne) (by linarith)

/-- Explicit occupation solution for the `1b2b` stationary equation when `exp (α + β * ε) ≠ 1`. -/
theorem bose_oneBtwoB_eq_of_ratio {g : ℕ} {n : ℤ} (hn : 1 ≤ n) {α β ε : ℝ}
    (hne : Real.exp (α + β * ε) ≠ 1)
    (h : ((n : ℝ) + g - 1) / (n : ℝ) = Real.exp (α + β * ε)) :
    (n : ℝ) = ((g : ℝ) - 1) / (Real.exp (α + β * ε) - 1) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : (n : ℝ) + g - 1 = Real.exp (α + β * ε) * (n : ℝ) :=
    (div_eq_iff (by linarith)).mp h
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hne) (by linarith)

private theorem tendsto_natCast_add_div_add_atTop (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + a) / ((n : ℝ) + b)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + b)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop b
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + b)⁻¹) atTop (𝓝 0) :=
    Tendsto.inv_tendsto_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsum : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + b) + a * ((n : ℝ) + b)⁻¹)
      atTop (𝓝 (1 + a * 0)) := h1.add (tendsto_const_nhds.mul hinv)
  rw [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  ring

/-- For any fixed `g : ℕ`, all four stationary RHS ratios `(n + g) / (n + 1)`, `(n + g) / n`,
`(n + g - 1) / (n + 1)`, and `(n + g - 1) / n` converge to `1` as `n → ∞`. -/
theorem bose_ratios_tendsto_one (g : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + g) / ((n : ℝ) + 1)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + g) / (n : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + g - 1) / ((n : ℝ) + 1)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + g - 1) / (n : ℝ)) atTop (𝓝 1) := by
  refine ⟨tendsto_natCast_add_div_add_atTop (g : ℝ) 1, ?_, ?_, ?_⟩
  · simpa using tendsto_natCast_add_div_add_atTop (g : ℝ) 0
  · simpa only [add_sub_assoc] using tendsto_natCast_add_div_add_atTop ((g : ℝ) - 1) 1
  · simpa only [add_sub_assoc, add_zero] using tendsto_natCast_add_div_add_atTop ((g : ℝ) - 1) 0

/-- For any fixed `u > 1`, the explicit `1f2f`, `1b2f`, and `1b2b` occupations are
asymptotically equivalent to the Bose-Einstein occupation `g / (u - 1)` as `g → ∞`. -/
theorem bose_solutions_ratio_tendsto_one {u : ℝ} (hu : 1 < u) :
    Tendsto (fun g : ℕ ↦ (((g : ℝ) - u) / (u - 1)) / ((g : ℝ) / (u - 1))) atTop (𝓝 1) ∧
      Tendsto (fun g : ℕ ↦ (((g : ℝ) - 1 - u) / (u - 1)) / ((g : ℝ) / (u - 1))) atTop (𝓝 1) ∧
      Tendsto (fun g : ℕ ↦ (((g : ℝ) - 1) / (u - 1)) / ((g : ℝ) / (u - 1))) atTop (𝓝 1) := by
  have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu.ne'
  refine ⟨?_, ?_, ?_⟩
  · refine (tendsto_natCast_add_div_add_atTop (-u) 0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with g hg
    have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    field_simp; ring
  · refine (tendsto_natCast_add_div_add_atTop (-1 - u) 0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with g hg
    have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    field_simp; ring
  · refine (tendsto_natCast_add_div_add_atTop (-1) 0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with g hg
    have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    field_simp; ring

end TablesTwoThreeAndAsymptotics

section SecondOrderAndSelection

/-- Argument inside `-Real.log` for the `1f2f` second-order Bose variation. -/
noncomputable def boseSecondArgFF (g : ℕ) (n : ℝ) : ℝ :=
  ((n + 2) / (n + 1)) * ((n + g) / (n + g + 1))

/-- Unfolded definition of `boseSecondArgFF`. -/
theorem boseSecondArgFF_def (g : ℕ) :
    boseSecondArgFF g = fun n : ℝ ↦ ((n + 2) / (n + 1)) * ((n + g) / (n + g + 1)) := by rfl

/-- Evaluation of `boseSecondArgFF`. -/
@[simp, grind =]
theorem boseSecondArgFF_apply (g : ℕ) (n : ℝ) :
    boseSecondArgFF g n = ((n + 2) / (n + 1)) * ((n + g) / (n + g + 1)) := by rfl

/-- Argument inside `-Real.log` for the `1f2b` second-order Bose variation. -/
noncomputable def boseSecondArgFB (g : ℕ) (n : ℝ) : ℝ :=
  (n / (n - 1)) * ((n + g) / (n + g + 1))

/-- Unfolded definition of `boseSecondArgFB`. -/
theorem boseSecondArgFB_def (g : ℕ) :
    boseSecondArgFB g = fun n : ℝ ↦ (n / (n - 1)) * ((n + g) / (n + g + 1)) := by rfl

/-- Evaluation of `boseSecondArgFB`. -/
@[simp, grind =]
theorem boseSecondArgFB_apply (g : ℕ) (n : ℝ) :
    boseSecondArgFB g n = (n / (n - 1)) * ((n + g) / (n + g + 1)) := by rfl

/-- Argument inside `-Real.log` for the `1b2f` second-order Bose variation. -/
noncomputable def boseSecondArgBF (g : ℕ) (n : ℝ) : ℝ :=
  ((n + 2) / (n + 1)) * ((n + g - 2) / (n + g - 1))

/-- Unfolded definition of `boseSecondArgBF`. -/
theorem boseSecondArgBF_def (g : ℕ) :
    boseSecondArgBF g = fun n : ℝ ↦ ((n + 2) / (n + 1)) * ((n + g - 2) / (n + g - 1)) := by
  rfl

/-- Evaluation of `boseSecondArgBF`. -/
@[simp, grind =]
theorem boseSecondArgBF_apply (g : ℕ) (n : ℝ) :
    boseSecondArgBF g n = ((n + 2) / (n + 1)) * ((n + g - 2) / (n + g - 1)) := by rfl

/-- Argument inside `-Real.log` for the `1b2b` second-order Bose variation. -/
noncomputable def boseSecondArgBB (g : ℕ) (n : ℝ) : ℝ :=
  (n / (n - 1)) * ((n + g - 2) / (n + g - 1))

/-- Unfolded definition of `boseSecondArgBB`. -/
theorem boseSecondArgBB_def (g : ℕ) :
    boseSecondArgBB g = fun n : ℝ ↦ (n / (n - 1)) * ((n + g - 2) / (n + g - 1)) := by rfl

/-- Evaluation of `boseSecondArgBB`. -/
@[simp, grind =]
theorem boseSecondArgBB_apply (g : ℕ) (n : ℝ) :
    boseSecondArgBB g n = (n / (n - 1)) * ((n + g - 2) / (n + g - 1)) := by rfl

/-- Positivity of `boseSecondArgFF g n` for `1 ≤ g` and `0 ≤ n`. -/
theorem boseSecondArgFF_pos {g : ℕ} {n : ℝ} (hg : 1 ≤ g) (hn : 0 ≤ n) :
    0 < boseSecondArgFF g n := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [boseSecondArgFF_apply]; positivity

/-- Positivity of `boseSecondArgFB g n` for `1 ≤ g` and `1 < n`. -/
theorem boseSecondArgFB_pos {g : ℕ} {n : ℝ} (hg : 1 ≤ g) (hn : 1 < n) :
    0 < boseSecondArgFB g n := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [boseSecondArgFB_apply]
  exact mul_pos (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))

/-- Positivity of `boseSecondArgBF g n` for `0 ≤ n` and `2 < n + g`. -/
theorem boseSecondArgBF_pos {g : ℕ} {n : ℝ} (hn : 0 ≤ n) (hng : 2 < n + g) :
    0 < boseSecondArgBF g n := by
  rw [boseSecondArgBF_apply]
  exact mul_pos (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))

/-- Positivity of `boseSecondArgBB g n` for `1 < n` and `2 < n + g`. -/
theorem boseSecondArgBB_pos {g : ℕ} {n : ℝ} (hn : 1 < n) (hng : 2 < n + g) :
    0 < boseSecondArgBB g n := by
  rw [boseSecondArgBB_apply]
  exact mul_pos (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))

/-- Strict lower bound `1 < boseSecondArgFB g n` for all `1 ≤ g` and `1 < n`. -/
theorem one_lt_boseSecondArgFB {g : ℕ} {n : ℝ} (hg : 1 ≤ g) (hn : 1 < n) :
    1 < boseSecondArgFB g n := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [boseSecondArgFB_apply, div_mul_div_comm, one_lt_div (by nlinarith)]; nlinarith

/-- Strict lower bound `1 < boseSecondArgFF g n` for `2 ≤ g` and `0 ≤ n`. -/
theorem one_lt_boseSecondArgFF {g : ℕ} {n : ℝ} (hg : 2 ≤ g) (hn : 0 ≤ n) :
    1 < boseSecondArgFF g n := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  rw [boseSecondArgFF_apply, div_mul_div_comm, one_lt_div (by nlinarith)]; nlinarith

/-- Strict lower bound `1 < boseSecondArgBB g n` for `2 ≤ g` and `1 < n`. -/
theorem one_lt_boseSecondArgBB {g : ℕ} {n : ℝ} (hg : 2 ≤ g) (hn : 1 < n) :
    1 < boseSecondArgBB g n := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  rw [boseSecondArgBB_apply, div_mul_div_comm, one_lt_div (by nlinarith)]; nlinarith

/-- Degeneracy-1 collapse: `boseSecondArgFF 1 n = 1` when `n + 1 ≠ 0` and `n + 2 ≠ 0`. -/
theorem boseSecondArgFF_one (n : ℝ) (hn1 : n + 1 ≠ 0) (hn2 : n + 2 ≠ 0) :
    boseSecondArgFF 1 n = 1 := by
  rw [boseSecondArgFF_apply, Nat.cast_one]
  have h : n + 1 + 1 = n + 2 := by ring
  rw [h]; field_simp

/-- Degeneracy-1 collapse: `boseSecondArgBB 1 n = 1` when `n ≠ 0` and `n - 1 ≠ 0`. -/
theorem boseSecondArgBB_one (n : ℝ) (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0) :
    boseSecondArgBB 1 n = 1 := by
  rw [boseSecondArgBB_apply, Nat.cast_one]
  have h1 : n + 1 - 2 = n - 1 := by ring
  have h2 : n + 1 - 1 = n := by ring
  rw [h1, h2]; field_simp

/-- Degeneracy-1 reciprocity: `boseSecondArgFB 1 n * boseSecondArgBF 1 n = 1`. -/
theorem boseSecondArgFB_mul_boseSecondArgBF_one (n : ℝ) (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0)
    (hn1' : n + 1 ≠ 0) (hn2 : n + 2 ≠ 0) :
    boseSecondArgFB 1 n * boseSecondArgBF 1 n = 1 := by
  rw [boseSecondArgFB_apply, boseSecondArgBF_apply, Nat.cast_one]
  have h1 : n + 1 + 1 = n + 2 := by ring
  have h2 : n + 1 - 2 = n - 1 := by ring
  have h3 : n + 1 - 1 = n := by ring
  rw [h1, h2, h3]; field_simp

/-- For `2 ≤ g` and `1 < n`, `1 < boseSecondArgFB g n * boseSecondArgBF g n`. -/
theorem one_lt_boseSecondArgFB_mul_boseSecondArgBF {g : ℕ} {n : ℝ} (hg : 2 ≤ g) (hn : 1 < n) :
    1 < boseSecondArgFB g n * boseSecondArgBF g n := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  rw [boseSecondArgFB_apply, boseSecondArgBF_apply, div_mul_div_comm, div_mul_div_comm,
    div_mul_div_comm]
  have hden : 0 < (n - 1) * (n + g + 1) * ((n + 1) * (n + g - 1)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  rw [one_lt_div hden]
  have hdiff : n * (n + g) * ((n + 2) * (n + g - 2)) -
      (n - 1) * (n + g + 1) * ((n + 1) * (n + g - 1)) =
      2 * ((g : ℝ) - 2) * n * (n + g) + n ^ 2 + (n + g) ^ 2 - 1 := by ring
  have hterm1 : 0 ≤ 2 * ((g : ℝ) - 2) * n * (n + g) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
  have hsq1 : 1 < n ^ 2 := by nlinarith
  have hsq2 : 0 < (n + g) ^ 2 := by positivity
  linarith

private theorem neg_log_div_add_log_div {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    Real.log (a / b) - Real.log (c / d) = -Real.log ((c / d) * (b / a)) := by
  rw [Real.log_mul (div_pos hc hd).ne' (div_pos hb ha).ne',
    Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring

/-- Table IV (`1f2f`): second-order difference formula for `1 ≤ g` and `0 ≤ n`. -/
theorem pairDiff2FF_bose {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 0 ≤ n) :
    pairDiff2FF (1 : ℤ) (bosePsi1 g) (-logFactorial) n =
      -Real.log (boseSecondArgFF g n) := by
  rw [pairDiff2FF_apply, fwdDiff_iter_two_bosePsi1 hg hn, fwdDiff_iter_two_neg_at,
    fwdDiff_iter_two_logFactorial hn, ← sub_eq_add_neg, boseSecondArgFF_apply]
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  exact neg_log_div_add_log_div (by linarith) (by linarith) (by linarith) (by linarith)

/-- Table IV (`1f2b`): second-order difference formula for `1 ≤ g` and `2 ≤ n`. -/
theorem pairDiff2FB_bose {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 2 ≤ n) :
    pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) n =
      -Real.log (boseSecondArgFB g n) := by
  rw [pairDiff2FB_apply, fwdDiff_iter_two_bosePsi1 hg (by omega), backwardDiff_iter_neg,
    Pi.neg_apply, backwardDiff_iter_two_logFactorial hn, ← sub_eq_add_neg,
    boseSecondArgFB_apply]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  exact neg_log_div_add_log_div (by linarith) (by linarith) (by linarith) (by linarith)

/-- Table IV (`1b2f`): second-order difference formula for `0 ≤ n` and `3 ≤ n + g`. -/
theorem pairDiff2BF_bose {g : ℕ} {n : ℤ} (hn : 0 ≤ n) (hng : 3 ≤ n + (g : ℤ)) :
    pairDiff2BF (1 : ℤ) (bosePsi1 g) (-logFactorial) n =
      -Real.log (boseSecondArgBF g n) := by
  rw [pairDiff2BF_apply, backwardDiff_iter_two_bosePsi1 hng, fwdDiff_iter_two_neg_at,
    fwdDiff_iter_two_logFactorial hn, ← sub_eq_add_neg, boseSecondArgBF_apply]
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hng' : (3 : ℝ) ≤ (n : ℝ) + g := by exact_mod_cast hng
  exact neg_log_div_add_log_div (by linarith) (by linarith) (by linarith) (by linarith)

/-- Table IV (`1b2b`): second-order difference formula for `1 ≤ g` and `2 ≤ n`. -/
theorem pairDiff2BB_bose {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 2 ≤ n) :
    pairDiff2BB (1 : ℤ) (bosePsi1 g) (-logFactorial) n =
      -Real.log (boseSecondArgBB g n) := by
  rw [pairDiff2BB_apply, backwardDiff_iter_two_bosePsi1 (by omega), backwardDiff_iter_neg,
    Pi.neg_apply, backwardDiff_iter_two_logFactorial hn, ← sub_eq_add_neg,
    boseSecondArgBB_apply]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  exact neg_log_div_add_log_div (by linarith) (by linarith) (by linarith) (by linarith)

/-- Exact identity comparing `1f2b` against `1b2b` second-order log arguments. -/
theorem bose1_identity {g : ℕ} {n : ℝ} (hn1 : n - 1 ≠ 0) (hng1 : n + g - 1 ≠ 0)
    (hng2 : n + g + 1 ≠ 0) :
    boseSecondArgFB g n - boseSecondArgBB g n =
      (n / (n - 1)) * (2 / ((n + g) ^ 2 - 1)) := by
  have hsq : (n + g) ^ 2 - 1 = (n + g - 1) * (n + g + 1) := by ring
  rw [boseSecondArgFB_apply, boseSecondArgBB_apply, hsq]; field_simp; ring

/-- Strict positivity of `boseSecondArgFB g n - boseSecondArgBB g n` for `1 ≤ g` and `1 < n`. -/
theorem bose1_pos {g : ℕ} {n : ℝ} (hg : 1 ≤ g) (hn : 1 < n) :
    0 < boseSecondArgFB g n - boseSecondArgBB g n := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [bose1_identity (by linarith) (by linarith) (by linarith)]
  exact mul_pos (div_pos (by linarith) (by linarith)) (div_pos (by norm_num) (by nlinarith))

/-- Exact identity comparing `1f2b` against `1f2f` second-order log arguments. -/
theorem bose2_identity {g : ℕ} {n : ℝ} (hn1 : n - 1 ≠ 0) (hn2 : n + 1 ≠ 0)
    (hng2 : n + g + 1 ≠ 0) :
    boseSecondArgFB g n - boseSecondArgFF g n =
      ((n + g) / (n + g + 1)) * (2 / (n ^ 2 - 1)) := by
  have hsq : n ^ 2 - 1 = (n - 1) * (n + 1) := by ring
  rw [boseSecondArgFB_apply, boseSecondArgFF_apply, hsq]; field_simp; ring

/-- Strict positivity of `boseSecondArgFB g n - boseSecondArgFF g n` for `1 ≤ g` and `1 < n`. -/
theorem bose2_pos {g : ℕ} {n : ℝ} (hg : 1 ≤ g) (hn : 1 < n) :
    0 < boseSecondArgFB g n - boseSecondArgFF g n := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [bose2_identity (by linarith) (by linarith) (by linarith)]
  exact mul_pos (div_pos (by linarith) (by linarith)) (div_pos (by norm_num) (by nlinarith))

/-- Exact identity comparing `1f2b` against `1b2f` second-order log arguments. -/
theorem bose3_identity {g : ℕ} {n : ℝ} (hn1 : n - 1 ≠ 0) (hn2 : n + 1 ≠ 0)
    (hng1 : n + g - 1 ≠ 0) (hng2 : n + g + 1 ≠ 0) :
    boseSecondArgFB g n - boseSecondArgBF g n =
      2 * (2 * n ^ 2 + 2 * g * n - 2 - g + (g : ℝ) ^ 2) /
        (((n + g) ^ 2 - 1) * (n ^ 2 - 1)) := by
  have hsq1 : (n + g) ^ 2 - 1 = (n + g - 1) * (n + g + 1) := by ring
  have hsq2 : n ^ 2 - 1 = (n - 1) * (n + 1) := by ring
  rw [boseSecondArgFB_apply, boseSecondArgBF_apply, hsq1, hsq2]; field_simp; ring

/-- Strict positivity of `boseSecondArgFB g n - boseSecondArgBF g n` for `1 ≤ g` and `1 < n`. -/
theorem bose3_pos {g : ℕ} {n : ℝ} (hg : 1 ≤ g) (hn : 1 < n) :
    0 < boseSecondArgFB g n - boseSecondArgBF g n := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [bose3_identity (by linarith) (by linarith) (by linarith) (by linarith)]
  have hnum1 : 0 < 2 * n ^ 2 - 2 := by nlinarith
  have hnum2 : 0 < (g : ℝ) * (2 * n - 1) + (g : ℝ) ^ 2 := by nlinarith
  exact div_pos (by linarith) (mul_pos (by nlinarith) (by nlinarith))

/-- Strict concavity of the `1f2b` second-order variation for all `1 ≤ g` and `2 ≤ n`. -/
theorem pairDiff2FB_bose_neg {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 2 ≤ n) :
    pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) n < 0 := by
  rw [pairDiff2FB_bose hg hn, neg_lt_zero]
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < n)
  exact Real.log_pos (one_lt_boseSecondArgFB hg hn')

/-- For all `1 ≤ g` and `2 ≤ n`, `|pairDiff2FF|` is strictly dominated by `|pairDiff2FB|`. -/
theorem abs_pairDiff2FF_lt_abs_pairDiff2FB_bose {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 2 ≤ n) :
    |pairDiff2FF (1 : ℤ) (bosePsi1 g) (-logFactorial) n| <
      |pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) n| := by
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < n)
  have hfb_pos : 0 < Real.log (boseSecondArgFB g n) :=
    Real.log_pos (one_lt_boseSecondArgFB hg hn')
  rw [pairDiff2FF_bose hg (by omega), pairDiff2FB_bose hg hn, abs_neg, abs_neg,
    abs_of_pos hfb_pos]
  rcases eq_or_lt_of_le hg with rfl | hg2
  · rw [boseSecondArgFF_one (n : ℝ) (by linarith) (by linarith), Real.log_one, abs_zero]
    exact hfb_pos
  · have hff_gt : 1 < boseSecondArgFF g n := one_lt_boseSecondArgFF hg2 (by linarith)
    rw [abs_of_pos (Real.log_pos hff_gt)]
    exact Real.log_lt_log (by linarith) (sub_pos.mp (bose2_pos hg hn'))

/-- For all `1 ≤ g` and `2 ≤ n`, `|pairDiff2BB|` is strictly dominated by `|pairDiff2FB|`. -/
theorem abs_pairDiff2BB_lt_abs_pairDiff2FB_bose {g : ℕ} {n : ℤ} (hg : 1 ≤ g) (hn : 2 ≤ n) :
    |pairDiff2BB (1 : ℤ) (bosePsi1 g) (-logFactorial) n| <
      |pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) n| := by
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < n)
  have hfb_pos : 0 < Real.log (boseSecondArgFB g n) :=
    Real.log_pos (one_lt_boseSecondArgFB hg hn')
  rw [pairDiff2BB_bose hg hn, pairDiff2FB_bose hg hn, abs_neg, abs_neg, abs_of_pos hfb_pos]
  rcases eq_or_lt_of_le hg with rfl | hg2
  · rw [boseSecondArgBB_one (n : ℝ) (by linarith) (by linarith), Real.log_one, abs_zero]
    exact hfb_pos
  · have hbb_gt : 1 < boseSecondArgBB g n := one_lt_boseSecondArgBB hg2 hn'
    rw [abs_of_pos (Real.log_pos hbb_gt)]
    exact Real.log_lt_log (by linarith) (sub_pos.mp (bose1_pos hg hn'))

/-- For `2 ≤ g` and `2 ≤ n`, `|pairDiff2BF|` is strictly dominated by `|pairDiff2FB|`. -/
theorem abs_pairDiff2BF_lt_abs_pairDiff2FB_bose {g : ℕ} {n : ℤ} (hg : 2 ≤ g) (hn : 2 ≤ n) :
    |pairDiff2BF (1 : ℤ) (bosePsi1 g) (-logFactorial) n| <
      |pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) n| := by
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < n)
  have hg' : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hfb_pos : 0 < boseSecondArgFB g n := boseSecondArgFB_pos (by omega) hn'
  have hbf_pos : 0 < boseSecondArgBF g n := boseSecondArgBF_pos (by linarith) (by linarith)
  rw [pairDiff2BF_bose (by omega) (by omega), pairDiff2FB_bose (by omega) hn, abs_neg, abs_neg,
    abs_of_pos (Real.log_pos (one_lt_boseSecondArgFB (by omega) hn')), abs_lt]
  constructor
  · have hmul : 1 < boseSecondArgBF g n * boseSecondArgFB g n := by
      rw [mul_comm]; exact one_lt_boseSecondArgFB_mul_boseSecondArgBF hg hn'
    rw [← Real.log_inv]
    exact Real.log_lt_log (inv_pos.mpr hfb_pos) ((inv_lt_iff_one_lt_mul₀ hfb_pos).mpr hmul)
  · exact Real.log_lt_log hbf_pos (sub_pos.mp (bose3_pos (by omega) hn'))

/-- Strict second-order selection of `1f2b` for `2 ≤ g` and `2 ≤ n`: `1f2b` is negative and has
strictly larger magnitude than all three competing modes (`1f2f`, `1b2f`, `1b2b`). -/
theorem bose_secondOrder_selection_ge_two {g : ℕ} {n : ℤ} (hg : 2 ≤ g) (hn : 2 ≤ n) :
    pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) n < 0 ∧
      |pairDiff2FF (1 : ℤ) (bosePsi1 g) (-logFactorial) n| <
        |pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) n| ∧
      |pairDiff2BF (1 : ℤ) (bosePsi1 g) (-logFactorial) n| <
        |pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) n| ∧
      |pairDiff2BB (1 : ℤ) (bosePsi1 g) (-logFactorial) n| <
        |pairDiff2FB (1 : ℤ) (bosePsi1 g) (-logFactorial) n| :=
  ⟨pairDiff2FB_bose_neg (by omega) hn, abs_pairDiff2FF_lt_abs_pairDiff2FB_bose (by omega) hn,
    abs_pairDiff2BF_lt_abs_pairDiff2FB_bose hg hn,
    abs_pairDiff2BB_lt_abs_pairDiff2FB_bose (by omega) hn⟩

/-- Degeneracy `g = 1` second-order selection for `2 ≤ n`: `1f2f` and `1b2b` vanish, `1b2f` is
strictly positive (not a local maximum), and `1f2b` is the unique strictly negative mode. -/
theorem bose_secondOrder_selection_deg_one {n : ℤ} (hn : 2 ≤ n) :
    pairDiff2FF (1 : ℤ) (bosePsi1 1) (-logFactorial) n = 0 ∧
      pairDiff2BB (1 : ℤ) (bosePsi1 1) (-logFactorial) n = 0 ∧
      0 < pairDiff2BF (1 : ℤ) (bosePsi1 1) (-logFactorial) n ∧
      pairDiff2FB (1 : ℤ) (bosePsi1 1) (-logFactorial) n < 0 ∧
      pairDiff2BF (1 : ℤ) (bosePsi1 1) (-logFactorial) n =
        -pairDiff2FB (1 : ℤ) (bosePsi1 1) (-logFactorial) n := by
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < n)
  have hff : pairDiff2FF (1 : ℤ) (bosePsi1 1) (-logFactorial) n = 0 := by
    rw [pairDiff2FF_bose le_rfl (by omega),
      boseSecondArgFF_one (n : ℝ) (by linarith) (by linarith), Real.log_one, neg_zero]
  have hbb : pairDiff2BB (1 : ℤ) (bosePsi1 1) (-logFactorial) n = 0 := by
    rw [pairDiff2BB_bose le_rfl hn,
      boseSecondArgBB_one (n : ℝ) (by linarith) (by linarith), Real.log_one, neg_zero]
  have hfb : pairDiff2FB (1 : ℤ) (bosePsi1 1) (-logFactorial) n < 0 :=
    pairDiff2FB_bose_neg le_rfl hn
  have hrecip : pairDiff2BF (1 : ℤ) (bosePsi1 1) (-logFactorial) n =
      -pairDiff2FB (1 : ℤ) (bosePsi1 1) (-logFactorial) n := by
    rw [pairDiff2BF_bose (by omega) (by omega), pairDiff2FB_bose le_rfl hn]
    have hfb_pos : 0 < boseSecondArgFB 1 n := boseSecondArgFB_pos le_rfl hn'
    have hbf_pos : 0 < boseSecondArgBF 1 n :=
      boseSecondArgBF_pos (by linarith) (by push_cast; linarith)
    have hmul : boseSecondArgFB 1 n * boseSecondArgBF 1 n = 1 :=
      boseSecondArgFB_mul_boseSecondArgBF_one (n : ℝ) (by linarith) (by linarith) (by linarith)
        (by linarith)
    have hlog : Real.log (boseSecondArgFB 1 n) + Real.log (boseSecondArgBF 1 n) = 0 := by
      rw [← Real.log_mul hfb_pos.ne' hbf_pos.ne', hmul, Real.log_one]
    linarith
  exact ⟨hff, hbb, by linarith, hfb, hrecip⟩

end SecondOrderAndSelection

section NonVacuity

/-- Concrete non-vacuity witness at `g = 2`, `n = 2`, `α = 0`, `β = 1`, `ε = Real.log 2`
establishing joint satisfiability of the `1f2b` stationary equation, the Bose-Einstein
distribution `BED`, strict concavity `pairDiff2FB < 0`, and strict second-order dominance. -/
theorem nonvacuity_boseDistribution_selection :
    boseSingleOmega 2 2 = 3 ∧
      pairDiffFB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2 - (0 + 1 * Real.log 2) = 0 ∧
      1 < Real.exp (0 + 1 * Real.log 2) ∧
      ((2 : ℤ) : ℝ) = (2 : ℝ) / (Real.exp (0 + 1 * Real.log 2) - 1) ∧
      pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2 < 0 ∧
      |pairDiff2FF (1 : ℤ) (bosePsi1 2) (-logFactorial) 2| <
        |pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2| ∧
      |pairDiff2BF (1 : ℤ) (bosePsi1 2) (-logFactorial) 2| <
        |pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2| ∧
      |pairDiff2BB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2| <
        |pairDiff2FB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2| := by
  have hstat : pairDiffFB (1 : ℤ) (bosePsi1 2) (-logFactorial) 2 - (0 + 1 * Real.log 2) = 0 := by
    rw [pairDiffFB_bose_stationary_iff (by omega) (by omega)]
    norm_num [Real.exp_log]
  have hbed := (boseDistribution_eq_of_oneFtwoB (g := 2) (n := 2) (by omega) (by omega)
    0 1 (Real.log 2)).mp hstat
  have hsel := bose_secondOrder_selection_ge_two (g := 2) (n := 2) (by omega) (by omega)
  exact ⟨by decide, hstat, hbed.1, hbed.2, hsel.1, hsel.2.1, hsel.2.2.1, hsel.2.2.2⟩

end NonVacuity

end Papers.arxiv_2110_04155

end
