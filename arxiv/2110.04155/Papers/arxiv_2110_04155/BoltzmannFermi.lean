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
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic
public import Papers.arxiv_2110_04155.DiscreteCalculus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boltzmann and Fermi-Dirac Distributions via Asynchronous Finite Differences

This module formalizes the Boltzmann and Fermi-Dirac portions of Section III of Q. H. Liu,
"Asynchronous finite differences in most probable distribution with finite numbers of particles"
(`arXiv:2110.04155v2`), reusing the synchronous and asynchronous finite-difference operators
`pairDiffFF`, `pairDiffFB`, `pairDiffBF`, `pairDiffBB`, `pairDiff2FF`, `pairDiff2FB`,
`pairDiff2BF`, `pairDiff2BB`, and `logFactorial` from `DiscreteCalculus`.

## Main declarations

* `boltzSingleOmega`, `boltzOmega`, `boltzFunctional`: Boltzmann microstate multiplicity and
  constrained entropy functional, with `boltzFunctional_eq_log_boltzOmega`.
* `boltz_fwd_firstOrder_iff`, `boltz_bwd_firstOrder_iff`: first-order forward and backward
  Boltzmann variational equations, yielding the exact Boltzmann distribution (Eq. (17)).
* `boltz_fwd_secondOrder`, `boltz_bwd_secondOrder`, `boltz_bwd_secondOrder_abs_gt_fwd`,
  `boltz_branch_dominance`, `boltz_solution_pair_dominance`,
  `boltz_bwd_secondOrder_tendsto_atBot`: second-order magnitude dominance of the backward branch
  at common `n ≥ 2` and across solution branches `A > 2`, plus the `n = 1` divergence as `x → 1⁺`.
* `fermiSingleOmega`, `fermiOmega`, `fermiPsi1`, `fermiFunctional`: Fermi-Dirac microstate
  multiplicity, complementary log-factorial `fermiPsi1 g n = logFactorial (g - n)`, and
  constrained entropy functional, with `fermiFunctional_eq_log_fermiOmega`.
* `fwdDiff_fermiPsi1`, `backwardDiff_fermiPsi1`, `fwdDiff_iter_two_fermiPsi1`,
  `backwardDiff_iter_two_fermiPsi1`: exact first- and second-order differences of `fermiPsi1 g`.
* `pairDiffFF_fermi_eq_zero_iff`, `pairDiffFB_fermi_eq_zero_iff`,
  `pairDiffBF_fermi_eq_zero_iff`, `pairDiffBB_fermi_eq_zero_iff`,
  `fermiDistribution_eq_of_oneFtwoB`: the four Fermi first-order equations and the exact
  Fermi-Dirac distribution (Eq. (21)) from `1f2b`.
* `pairDiff2FF_fermi_eq`, `pairDiff2FB_fermi_eq`, `pairDiff2BF_fermi_eq`,
  `pairDiff2BB_fermi_eq`, `pairDiff2FB_fermi_strict_max`: strict negativity of all four
  second-order Fermi variations on `2 ≤ n ≤ g - 2` and strict magnitude dominance of `1f2b`.
* `nonvacuity_boltzmann_g4_n2`, `nonvacuity_fermi_g6_n2`: concrete non-vacuity witnesses.

## Source correspondence

* `main.tex` (Section III, `arXiv:2110.04155v2`, lines 495–570):
  - Boltzmann microstates and functional (`main.tex:495-509`): `boltzSingleOmega`, `boltzOmega`,
    `boltzFunctional`, `boltzFunctional_eq_log_boltzOmega`.
  - First-order Boltzmann equation and distribution (Eqs. (16)–(17),
    `main.tex:510-529`): `boltz_fwd_firstOrder_iff`, `boltz_bwd_firstOrder_iff`.
  - Second-order Boltzmann comparison (`main.tex:520-529`): `boltz_fwd_secondOrder`,
    `boltz_bwd_secondOrder`, `boltz_common_ratio_diff`, `boltz_bwd_secondOrder_abs_gt_fwd`,
    `boltz_branch_dominance`, `boltz_solution_pair_dominance`,
    `boltz_bwd_secondOrder_tendsto_atBot`.
  - Fermi microstates and functional (`main.tex:531-542`): `fermiSingleOmega`, `fermiOmega`,
    `fermiPsi1`, `fermiFunctional`, `fermiFunctional_eq_log_fermiOmega`.
  - First-order Fermi equations and distribution (Eqs. (20)–(21), `main.tex:543-563`):
    `pairDiffFF_fermi_eq_zero_iff`, `pairDiffFB_fermi_eq_zero_iff`,
    `pairDiffBF_fermi_eq_zero_iff`, `pairDiffBB_fermi_eq_zero_iff`,
    `fermiDistribution_eq_of_oneFtwoB`.
  - Second-order Fermi comparison (`main.tex:554-558`): `pairDiff2FF_fermi_eq`,
    `pairDiff2FB_fermi_eq`, `pairDiff2BF_fermi_eq`, `pairDiff2BB_fermi_eq`,
    `pairDiff2FB_fermi_abs_gt_FF`, `pairDiff2FB_fermi_abs_gt_BF`,
    `pairDiff2FB_fermi_abs_gt_BB`, `pairDiff2FB_fermi_strict_max`.

## Notation notes

`main.tex:539-541` omits outer parentheses around the multiplier term
`+\delta n_i (\alpha + \beta \varepsilon_i)`, while Eq. (20) (`main.tex:546-549`) uses
`- \alpha (\sum n_i - N) - \beta (\sum n_i \varepsilon_i - E)` as in `fermiFunctional`.
-/

public section

namespace Papers.arxiv_2110_04155

open scoped fwdDiff

private theorem fwdDiff_neg_apply (h : ℤ) (f : ℤ → ℝ) (n : ℤ) :
    fwdDiff h (-f) n = -fwdDiff h f n := by
  simp only [fwdDiff, Pi.neg_apply]; ring

private theorem fwdDiff_iter_two_neg_apply (h : ℤ) (f : ℤ → ℝ) (n : ℤ) :
    (fwdDiff h)^[2] (-f) n = -(fwdDiff h)^[2] f n := by
  simp only [fwdDiff_iter_two_real_apply, Pi.neg_apply]; ring

private theorem ratio_bwd_sub_fwd_eq {r : ℝ} (hr : 1 < r) :
    r / (r - 1) - (r + 2) / (r + 1) = 2 / (r ^ 2 - 1) := by
  have h1 : r - 1 ≠ 0 := by linarith
  have h2 : r + 1 ≠ 0 := by linarith
  have h3 : r ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [h1, h2, h3]; ring

private theorem ratio_fwd_lt_bwd {r : ℝ} (hr : 1 < r) :
    (r + 2) / (r + 1) < r / (r - 1) := by
  have hdiff : 0 < r / (r - 1) - (r + 2) / (r + 1) := by
    rw [ratio_bwd_sub_fwd_eq hr]
    have hden : 0 < r ^ 2 - 1 := by nlinarith
    positivity
  linarith

private theorem sub_pos_of_add_one_le {g : ℕ} {n : ℤ} (hng : n + 1 ≤ (g : ℤ)) :
    0 < (g : ℝ) - (n : ℝ) := by
  have : ((n + 1 : ℤ) : ℝ) ≤ ((g : ℤ) : ℝ) := by exact_mod_cast hng
  push_cast at this; linarith

private theorem two_le_sub_of_add_two_le {g : ℕ} {n : ℤ} (hng : n + 2 ≤ (g : ℤ)) :
    2 ≤ (g : ℝ) - (n : ℝ) := by
  have : ((n + 2 : ℤ) : ℝ) ≤ ((g : ℤ) : ℝ) := by exact_mod_cast hng
  push_cast at this; linarith

private theorem sub_nonneg_of_le {g : ℕ} {n : ℤ} (hng : n ≤ (g : ℤ)) :
    0 ≤ (g : ℝ) - (n : ℝ) := by
  have : ((n : ℤ) : ℝ) ≤ ((g : ℤ) : ℝ) := by exact_mod_cast hng
  push_cast at this; linarith

private theorem boltz_firstOrder_core {g : ℕ} (hg : 1 ≤ g) {x : ℝ} (hx : 0 < x)
    (α β ε : ℝ) :
    Real.log (g : ℝ) - (α + β * ε) - Real.log x = 0 ↔
      x = (g : ℝ) * Real.exp (-(α + β * ε)) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hg)
  constructor
  · intro h
    have hexp := congrArg Real.exp (show Real.log x = Real.log (g : ℝ) - (α + β * ε) by linarith)
    rw [Real.exp_log hx, Real.exp_sub, Real.exp_log hg_pos] at hexp
    rw [hexp, Real.exp_neg, div_eq_mul_inv]
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_mul hg_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith

private theorem neg_log_add_neg_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -Real.log a + -Real.log b = -Real.log (a * b) := by
  rw [← neg_add, Real.log_mul ha.ne' hb.ne']

section BoltzmannSystem

/-- Single-level Boltzmann microstate multiplicity `g ^ n / n!`. -/
noncomputable def boltzSingleOmega (g n : ℕ) : ℝ :=
  (g : ℝ) ^ n / (n.factorial : ℝ)

/-- Unfolded definition of `boltzSingleOmega`. -/
theorem boltzSingleOmega_def :
    boltzSingleOmega = fun g n : ℕ ↦ (g : ℝ) ^ n / (n.factorial : ℝ) := by rfl

/-- Evaluation of `boltzSingleOmega`. -/
@[simp, grind =]
theorem boltzSingleOmega_apply (g n : ℕ) :
    boltzSingleOmega g n = (g : ℝ) ^ n / (n.factorial : ℝ) := by rfl

/-- Positivity of `boltzSingleOmega g n` whenever `1 ≤ g`. -/
theorem boltzSingleOmega_pos {g : ℕ} (hg : 1 ≤ g) (n : ℕ) :
    0 < boltzSingleOmega g n := by
  rw [boltzSingleOmega_apply]
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hg)
  positivity

/-- Logarithm of `boltzSingleOmega g n` when `1 ≤ g`. -/
theorem log_boltzSingleOmega {g : ℕ} (hg : 1 ≤ g) (n : ℕ) :
    Real.log (boltzSingleOmega g n) = (n : ℝ) * Real.log (g : ℝ) - logFactorial (n : ℤ) := by
  rw [boltzSingleOmega_apply, logFactorial_natCast]
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hg)
  have hpow : (g : ℝ) ^ n ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [Real.log_div hpow hfac, Real.log_pow]

/-- Total Boltzmann microstate multiplicity `∏ i ∈ s, g i ^ (n i) / (n i)!`. -/
noncomputable def boltzOmega {ι : Type*} (s : Finset ι) (g n : ι → ℕ) : ℝ :=
  ∏ i ∈ s, boltzSingleOmega (g i) (n i)

/-- Unfolded definition of `boltzOmega`. -/
theorem boltzOmega_def {ι : Type*} (s : Finset ι) :
    boltzOmega s = fun g n ↦ ∏ i ∈ s, boltzSingleOmega (g i) (n i) := by rfl

/-- Evaluation of `boltzOmega`. -/
@[simp, grind =]
theorem boltzOmega_apply {ι : Type*} (s : Finset ι) (g n : ι → ℕ) :
    boltzOmega s g n = ∏ i ∈ s, boltzSingleOmega (g i) (n i) := by rfl

/-- Positivity of `boltzOmega s g n` whenever `∀ i ∈ s, 1 ≤ g i`. -/
theorem boltzOmega_pos {ι : Type*} {s : Finset ι} {g : ι → ℕ}
    (hg : ∀ i ∈ s, 1 ≤ g i) (n : ι → ℕ) :
    0 < boltzOmega s g n := by
  rw [boltzOmega_apply]
  exact Finset.prod_pos fun i hi ↦ boltzSingleOmega_pos (hg i hi) (n i)

/-- Boltzmann constrained Lagrange functional
`∑ i ∈ s, (n i * log (g i) - log (n i)!) - α * (∑ n_i - N) - β * (∑ n_i * ε_i - E)`. -/
noncomputable def boltzFunctional {ι : Type*} (s : Finset ι) (g n : ι → ℕ)
    (ε : ι → ℝ) (α β N E : ℝ) : ℝ :=
  (∑ i ∈ s, ((n i : ℝ) * Real.log (g i : ℝ) - logFactorial (n i))) -
    α * (∑ i ∈ s, (n i : ℝ) - N) - β * (∑ i ∈ s, (n i : ℝ) * ε i - E)

/-- Unfolded definition of `boltzFunctional`. -/
theorem boltzFunctional_def {ι : Type*} (s : Finset ι) :
    boltzFunctional s = fun g n ε α β N E ↦
      (∑ i ∈ s, ((n i : ℝ) * Real.log (g i : ℝ) - logFactorial (n i))) -
        α * (∑ i ∈ s, (n i : ℝ) - N) - β * (∑ i ∈ s, (n i : ℝ) * ε i - E) := by rfl

/-- Evaluation of `boltzFunctional`. -/
@[simp, grind =]
theorem boltzFunctional_apply {ι : Type*} (s : Finset ι) (g n : ι → ℕ)
    (ε : ι → ℝ) (α β N E : ℝ) :
    boltzFunctional s g n ε α β N E =
      (∑ i ∈ s, ((n i : ℝ) * Real.log (g i : ℝ) - logFactorial (n i))) -
        α * (∑ i ∈ s, (n i : ℝ) - N) - β * (∑ i ∈ s, (n i : ℝ) * ε i - E) := by rfl

/-- Identification of `boltzFunctional` with `Real.log (boltzOmega s g n)` plus Lagrange
constraints whenever `∀ i ∈ s, 1 ≤ g i`. -/
theorem boltzFunctional_eq_log_boltzOmega {ι : Type*} {s : Finset ι} {g : ι → ℕ}
    (hg : ∀ i ∈ s, 1 ≤ g i) (n : ι → ℕ) (ε : ι → ℝ) (α β N E : ℝ) :
    boltzFunctional s g n ε α β N E =
      Real.log (boltzOmega s g n) - α * (∑ i ∈ s, (n i : ℝ) - N) -
        β * (∑ i ∈ s, (n i : ℝ) * ε i - E) := by
  rw [boltzFunctional_apply, boltzOmega_apply, Real.log_prod]
  · congr 2
    exact Finset.sum_congr rfl fun i hi ↦ (log_boltzSingleOmega (hg i hi) (n i)).symm
  · intro i hi
    exact (boltzSingleOmega_pos (hg i hi) (n i)).ne'

/-- First-order forward-difference Boltzmann equation (`0 ≤ n`, `1 ≤ g`):
`log g - (α + β ε) - Δ_[1] logFactorial n = 0` iff `n + 1 = g * exp (-(α + β ε))`. -/
theorem boltz_fwd_firstOrder_iff {g : ℕ} (hg : 1 ≤ g) {n : ℤ} (hn : 0 ≤ n) (α β ε : ℝ) :
    Real.log (g : ℝ) - (α + β * ε) - fwdDiff (1 : ℤ) logFactorial n = 0 ↔
      (n : ℝ) + 1 = (g : ℝ) * Real.exp (-(α + β * ε)) := by
  rw [fwdDiff_logFactorial hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact boltz_firstOrder_core hg hn_pos α β ε

/-- First-order backward-difference Boltzmann equation (`1 ≤ n`, `1 ≤ g`, Eq. (17)):
`log g - (α + β ε) - backwardDiff 1 logFactorial n = 0` iff `n = g * exp (-(α + β ε))`. -/
theorem boltz_bwd_firstOrder_iff {g : ℕ} (hg : 1 ≤ g) {n : ℤ} (hn : 1 ≤ n) (α β ε : ℝ) :
    Real.log (g : ℝ) - (α + β * ε) - backwardDiff (1 : ℤ) logFactorial n = 0 ↔
      (n : ℝ) = (g : ℝ) * Real.exp (-(α + β * ε)) := by
  rw [backwardDiff_logFactorial hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Int.zero_lt_one hn)
  exact boltz_firstOrder_core hg hn_pos α β ε

/-- Exact formula for the second-order forward Boltzmann variation (`0 ≤ n`). -/
theorem boltz_fwd_secondOrder {n : ℤ} (hn : 0 ≤ n) :
    -(fwdDiff (1 : ℤ))^[2] logFactorial n = -Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
  rw [fwdDiff_iter_two_logFactorial hn]

/-- Strict negativity of the second-order forward Boltzmann variation (`0 ≤ n`). -/
theorem boltz_fwd_secondOrder_neg {n : ℤ} (hn : 0 ≤ n) :
    -(fwdDiff (1 : ℤ))^[2] logFactorial n < 0 := by
  linarith [fwdDiff_iter_two_logFactorial_pos hn]

/-- Exact formula for the second-order backward Boltzmann variation (`2 ≤ n`). -/
theorem boltz_bwd_secondOrder {n : ℤ} (hn : 2 ≤ n) :
    -(backwardDiff (1 : ℤ))^[2] logFactorial n = -Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by
  rw [backwardDiff_iter_two_logFactorial hn]

/-- Strict negativity of the second-order backward Boltzmann variation (`2 ≤ n`). -/
theorem boltz_bwd_secondOrder_neg {n : ℤ} (hn : 2 ≤ n) :
    -(backwardDiff (1 : ℤ))^[2] logFactorial n < 0 := by
  linarith [backwardDiff_iter_two_logFactorial_pos hn]

/-- Exact rational difference `(n / (n - 1)) - (n + 2) / (n + 1) = 2 / (n ^ 2 - 1) > 0` for
`2 ≤ n`. -/
theorem boltz_common_ratio_diff {n : ℤ} (hn : 2 ≤ n) :
    (n : ℝ) / ((n : ℝ) - 1) - ((n : ℝ) + 2) / ((n : ℝ) + 1) = 2 / ((n : ℝ) ^ 2 - 1) ∧
      0 < 2 / ((n : ℝ) ^ 2 - 1) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨ratio_bwd_sub_fwd_eq (by linarith), ?_⟩
  have hden : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
  positivity

/-- Common-`n` second-order dominance for Boltzmann (`2 ≤ n`): the backward variation has
strictly greater magnitude than the forward variation. -/
theorem boltz_bwd_secondOrder_abs_gt_fwd {n : ℤ} (hn : 2 ≤ n) :
    |-(fwdDiff (1 : ℤ))^[2] logFactorial n| < |-(backwardDiff (1 : ℤ))^[2] logFactorial n| := by
  rw [abs_of_neg (boltz_fwd_secondOrder_neg (by omega)),
    abs_of_neg (boltz_bwd_secondOrder_neg hn), neg_neg, neg_neg,
    fwdDiff_iter_two_logFactorial (by omega), backwardDiff_iter_two_logFactorial hn]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.log_lt_log (by positivity) (ratio_fwd_lt_bwd (by linarith))

/-- Solution-branch ratio and magnitude dominance for `A > 2`: comparing forward branch
`n₁ = A - 1` against backward branch `n₂ = A`, we have `A / (A - 1) > (A + 1) / A` and
`|-log ((n₁ + 2) / (n₁ + 1))| < |-log (n₂ / (n₂ - 1))|`. -/
theorem boltz_branch_dominance {A : ℝ} (hA : 2 < A) :
    (A - 1 + 2) / (A - 1 + 1) < A / (A - 1) ∧
      |-Real.log ((A - 1 + 2) / (A - 1 + 1))| < |-Real.log (A / (A - 1))| := by
  have hA1 : 0 < A - 1 := by linarith
  have hA0 : 0 < A := by linarith
  have hdiff : A / (A - 1) - (A + 1) / A = 1 / (A * (A - 1)) := by
    field_simp [hA1.ne', hA0.ne']; ring
  have hlt : (A + 1) / A < A / (A - 1) := by
    have : 0 < 1 / (A * (A - 1)) := by positivity
    linarith
  have hlog1_pos : 0 < Real.log ((A + 1) / A) := by
    refine Real.log_pos ?_; rw [one_lt_div hA0]; linarith
  have hlog2_pos : 0 < Real.log (A / (A - 1)) := by
    refine Real.log_pos ?_; rw [one_lt_div hA1]; linarith
  rw [show A - 1 + 2 = A + 1 by ring, show A - 1 + 1 = A by ring]
  refine ⟨hlt, ?_⟩
  rw [abs_neg, abs_neg, abs_of_pos hlog1_pos, abs_of_pos hlog2_pos]
  exact Real.log_lt_log (by positivity) hlt

/-- If integer occupations `n₁ ≥ 0` and `n₂ ≥ 2` solve the forward and backward Boltzmann
first-order equations at the same `(g, α, β, ε)` (`1 ≤ g`), then the backward solution has
strictly larger second-order variation magnitude. -/
theorem boltz_solution_pair_dominance {g : ℕ} (hg : 1 ≤ g) {n₁ n₂ : ℤ} (hn₁ : 0 ≤ n₁)
    (hn₂ : 2 ≤ n₂) {α β ε : ℝ}
    (hfwd : Real.log (g : ℝ) - (α + β * ε) - fwdDiff (1 : ℤ) logFactorial n₁ = 0)
    (hbwd : Real.log (g : ℝ) - (α + β * ε) - backwardDiff (1 : ℤ) logFactorial n₂ = 0) :
    |-(fwdDiff (1 : ℤ))^[2] logFactorial n₁| < |-(backwardDiff (1 : ℤ))^[2] logFactorial n₂| := by
  have heq : (n₁ : ℝ) + 1 = (n₂ : ℝ) :=
    ((boltz_fwd_firstOrder_iff hg hn₁ α β ε).mp hfwd).trans
      ((boltz_bwd_firstOrder_iff hg (by omega) α β ε).mp hbwd).symm
  rw [abs_of_neg (boltz_fwd_secondOrder_neg hn₁), abs_of_neg (boltz_bwd_secondOrder_neg hn₂),
    neg_neg, neg_neg, fwdDiff_iter_two_logFactorial hn₁, backwardDiff_iter_two_logFactorial hn₂]
  have hn₂_real : (2 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by linarith
  have hn₂_sub : (0 : ℝ) < (n₂ : ℝ) - 1 := by linarith
  rw [heq, show (n₁ : ℝ) + 2 = (n₂ : ℝ) + 1 by linarith]
  have hsub : (n₂ : ℝ) / ((n₂ : ℝ) - 1) - ((n₂ : ℝ) + 1) / (n₂ : ℝ) =
      1 / ((n₂ : ℝ) * ((n₂ : ℝ) - 1)) := by
    field_simp [hn₂_sub.ne', hn₂_pos.ne']; ring
  have hpos : 0 < 1 / ((n₂ : ℝ) * ((n₂ : ℝ) - 1)) := by positivity
  exact Real.log_lt_log (by positivity) (by linarith)

/-- Divergence of the second-order backward variation as `n → 1⁺`:
`-Real.log (x / (x - 1)) → -∞` along `nhdsWithin 1 (Set.Ioi 1)`. -/
theorem boltz_bwd_secondOrder_tendsto_atBot :
    Filter.Tendsto (fun x : ℝ ↦ -Real.log (x / (x - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) Filter.atBot := by
  have hid : Filter.Tendsto (fun x : ℝ ↦ x) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    (Filter.tendsto_id : Filter.Tendsto id (nhds (1 : ℝ)) (nhds 1)).mono_left nhdsWithin_le_nhds
  have hnum : Filter.Tendsto (fun x : ℝ ↦ x - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    simpa using hid.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hdiv0 : Filter.Tendsto (fun x : ℝ ↦ (x - 1) / x)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h := hnum.div hid one_ne_zero
    rw [zero_div] at h
    exact h.congr fun x ↦ Pi.div_apply _ _ x
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ (x - 1) / x) (nhdsWithin 1 (Set.Ioi 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv0 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxgt : (1 : ℝ) < x := hx
    exact div_pos (by linarith) (by linarith)
  refine (Real.tendsto_log_nhdsGT_zero.comp hdiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxgt : (1 : ℝ) < x := hx
  simp only [Function.comp_apply]
  rw [← Real.log_inv, inv_div]

end BoltzmannSystem

section FermiSystem

/-- Single-level Fermi-Dirac microstate multiplicity `C(g, n)`. -/
def fermiSingleOmega (g n : ℕ) : ℕ :=
  g.choose n

/-- Unfolded definition of `fermiSingleOmega`. -/
theorem fermiSingleOmega_def :
    fermiSingleOmega = fun g n : ℕ ↦ g.choose n := by rfl

/-- Evaluation of `fermiSingleOmega`. -/
@[simp, grind =]
theorem fermiSingleOmega_apply (g n : ℕ) :
    fermiSingleOmega g n = g.choose n := by rfl

/-- Factorial quotient formula for `fermiSingleOmega g n` when `n ≤ g`. -/
theorem fermiSingleOmega_eq_factorial_div {g n : ℕ} (hng : n ≤ g) :
    fermiSingleOmega g n = g.factorial / (n.factorial * (g - n).factorial) := by
  rw [fermiSingleOmega_apply, Nat.choose_eq_factorial_div_factorial hng]

/-- Real-valued factorial quotient formula for `(fermiSingleOmega g n : ℝ)` when `n ≤ g`. -/
theorem fermiSingleOmega_cast_eq_factorial_div {g n : ℕ} (hng : n ≤ g) :
    (fermiSingleOmega g n : ℝ) =
      (g.factorial : ℝ) / ((n.factorial : ℝ) * ((g - n).factorial : ℝ)) := by
  rw [fermiSingleOmega_apply]
  have hmul : g.choose n * (n.factorial * (g - n).factorial) = g.factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hng
  have hmul_real : (g.choose n : ℝ) * ((n.factorial : ℝ) * ((g - n).factorial : ℝ)) =
      (g.factorial : ℝ) := by exact_mod_cast hmul
  have hden : (n.factorial : ℝ) * ((g - n).factorial : ℝ) ≠ 0 := by positivity
  exact eq_div_of_mul_eq hden hmul_real

/-- Positivity of `fermiSingleOmega g n` when `n ≤ g`. -/
theorem fermiSingleOmega_pos {g n : ℕ} (hng : n ≤ g) :
    0 < fermiSingleOmega g n := by
  rw [fermiSingleOmega_apply]
  exact Nat.choose_pos hng

/-- Total Fermi-Dirac microstate multiplicity `∏ i ∈ s, C(g i, n i)`. -/
def fermiOmega {ι : Type*} (s : Finset ι) (g n : ι → ℕ) : ℕ :=
  ∏ i ∈ s, fermiSingleOmega (g i) (n i)

/-- Unfolded definition of `fermiOmega`. -/
theorem fermiOmega_def {ι : Type*} (s : Finset ι) :
    fermiOmega s = fun g n ↦ ∏ i ∈ s, fermiSingleOmega (g i) (n i) := by rfl

/-- Evaluation of `fermiOmega`. -/
@[simp, grind =]
theorem fermiOmega_apply {ι : Type*} (s : Finset ι) (g n : ι → ℕ) :
    fermiOmega s g n = ∏ i ∈ s, fermiSingleOmega (g i) (n i) := by rfl

/-- Positivity of `fermiOmega s g n` whenever `∀ i ∈ s, n i ≤ g i`. -/
theorem fermiOmega_pos {ι : Type*} {s : Finset ι} {g n : ι → ℕ}
    (hng : ∀ i ∈ s, n i ≤ g i) :
    0 < fermiOmega s g n := by
  rw [fermiOmega_apply]
  exact Finset.prod_pos fun i hi ↦ fermiSingleOmega_pos (hng i hi)

/-- Complementary Fermi log-factorial function `n ↦ logFactorial (g - n)` (`Ψ₁` in
`main.tex:551`). -/
noncomputable def fermiPsi1 (g : ℕ) (n : ℤ) : ℝ :=
  logFactorial ((g : ℤ) - n)

/-- Unfolded definition of `fermiPsi1`. -/
theorem fermiPsi1_def (g : ℕ) :
    fermiPsi1 g = fun n : ℤ ↦ logFactorial ((g : ℤ) - n) := by rfl

/-- Evaluation of `fermiPsi1`. -/
@[simp, grind =]
theorem fermiPsi1_apply (g : ℕ) (n : ℤ) :
    fermiPsi1 g n = logFactorial ((g : ℤ) - n) := by rfl

/-- Logarithm of `fermiSingleOmega g n` in terms of `logFactorial` and `fermiPsi1` (`n ≤ g`). -/
theorem log_fermiSingleOmega {g n : ℕ} (hng : n ≤ g) :
    Real.log (fermiSingleOmega g n : ℝ) =
      logFactorial (g : ℤ) - logFactorial (n : ℤ) - fermiPsi1 g (n : ℤ) := by
  rw [fermiSingleOmega_cast_eq_factorial_div hng, fermiPsi1_apply, logFactorial_natCast,
    logFactorial_natCast]
  have hcast : ((g : ℤ) - (n : ℤ)) = ((g - n : ℕ) : ℤ) := by
    exact_mod_cast (Int.ofNat_sub hng).symm
  rw [hcast, logFactorial_natCast]
  have hg : (g.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hgn : ((g - n).factorial : ℝ) ≠ 0 := by positivity
  rw [Real.log_div hg (mul_ne_zero hn hgn), Real.log_mul hn hgn]; ring

/-- Fermi-Dirac constrained Lagrange functional
`∑ (log g_i! - log n_i! - fermiPsi1 g_i n_i) - α (∑ n_i - N) - β (∑ n_i ε_i - E)`. -/
noncomputable def fermiFunctional {ι : Type*} (s : Finset ι) (g n : ι → ℕ)
    (ε : ι → ℝ) (α β N E : ℝ) : ℝ :=
  (∑ i ∈ s, (logFactorial (g i : ℤ) - logFactorial (n i : ℤ) - fermiPsi1 (g i) (n i : ℤ))) -
    α * (∑ i ∈ s, (n i : ℝ) - N) - β * (∑ i ∈ s, (n i : ℝ) * ε i - E)

/-- Unfolded definition of `fermiFunctional`. -/
theorem fermiFunctional_def {ι : Type*} (s : Finset ι) :
    fermiFunctional s = fun g n ε α β N E ↦
      (∑ i ∈ s, (logFactorial (g i : ℤ) - logFactorial (n i : ℤ) - fermiPsi1 (g i) (n i : ℤ))) -
        α * (∑ i ∈ s, (n i : ℝ) - N) - β * (∑ i ∈ s, (n i : ℝ) * ε i - E) := by rfl

/-- Evaluation of `fermiFunctional`. -/
@[simp, grind =]
theorem fermiFunctional_apply {ι : Type*} (s : Finset ι) (g n : ι → ℕ)
    (ε : ι → ℝ) (α β N E : ℝ) :
    fermiFunctional s g n ε α β N E =
      (∑ i ∈ s, (logFactorial (g i : ℤ) - logFactorial (n i : ℤ) - fermiPsi1 (g i) (n i : ℤ))) -
        α * (∑ i ∈ s, (n i : ℝ) - N) - β * (∑ i ∈ s, (n i : ℝ) * ε i - E) := by rfl

/-- Identification of `fermiFunctional` with `Real.log (fermiOmega s g n)` plus Lagrange
constraints whenever `∀ i ∈ s, n i ≤ g i`. -/
theorem fermiFunctional_eq_log_fermiOmega {ι : Type*} {s : Finset ι} {g n : ι → ℕ}
    (hng : ∀ i ∈ s, n i ≤ g i) (ε : ι → ℝ) (α β N E : ℝ) :
    fermiFunctional s g n ε α β N E =
      Real.log (fermiOmega s g n : ℝ) - α * (∑ i ∈ s, (n i : ℝ) - N) -
        β * (∑ i ∈ s, (n i : ℝ) * ε i - E) := by
  rw [fermiFunctional_apply, fermiOmega_apply, Nat.cast_prod, Real.log_prod]
  · congr 2
    exact Finset.sum_congr rfl fun i hi ↦ (log_fermiSingleOmega (hng i hi)).symm
  · intro i hi
    exact_mod_cast (fermiSingleOmega_pos (hng i hi)).ne'

/-- First-order forward difference of `fermiPsi1 g` (`n + 1 ≤ g`). -/
theorem fwdDiff_fermiPsi1 {g : ℕ} {n : ℤ} (hng : n + 1 ≤ (g : ℤ)) :
    fwdDiff (1 : ℤ) (fermiPsi1 g) n = -Real.log ((g : ℝ) - (n : ℝ)) := by
  rw [fwdDiff, fermiPsi1_apply, fermiPsi1_apply]
  have hfwd := fwdDiff_logFactorial (show 0 ≤ (g : ℤ) - n - 1 by omega)
  rw [fwdDiff] at hfwd
  have h1 : (g : ℤ) - (n + 1) = (g : ℤ) - n - 1 := by omega
  have h2 : (g : ℤ) - n - 1 + 1 = (g : ℤ) - n := by omega
  have hreal : (((g : ℤ) - n - 1 : ℤ) : ℝ) + 1 = (g : ℝ) - (n : ℝ) := by push_cast; ring
  rw [h1, ← h2, ← hreal, ← hfwd]; ring

/-- First-order backward difference of `fermiPsi1 g` (`n ≤ g`). -/
theorem backwardDiff_fermiPsi1 {g : ℕ} {n : ℤ} (hng : n ≤ (g : ℤ)) :
    backwardDiff (1 : ℤ) (fermiPsi1 g) n = -Real.log ((g : ℝ) - (n : ℝ) + 1) := by
  rw [backwardDiff_apply, fermiPsi1_apply, fermiPsi1_apply]
  have hfwd := fwdDiff_logFactorial (show 0 ≤ (g : ℤ) - n by omega)
  rw [fwdDiff] at hfwd
  have h1 : (g : ℤ) - (n - 1) = (g : ℤ) - n + 1 := by omega
  have hreal : (((g : ℤ) - n : ℤ) : ℝ) + 1 = (g : ℝ) - (n : ℝ) + 1 := by push_cast; ring
  rw [h1, ← hreal, ← hfwd]; ring

/-- Second-order forward difference of `fermiPsi1 g` (`n + 2 ≤ g`). -/
theorem fwdDiff_iter_two_fermiPsi1 {g : ℕ} {n : ℤ} (hng : n + 2 ≤ (g : ℤ)) :
    (fwdDiff (1 : ℤ))^[2] (fermiPsi1 g) n =
      Real.log (((g : ℝ) - (n : ℝ)) / ((g : ℝ) - (n : ℝ) - 1)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, fwdDiff,
    fwdDiff_fermiPsi1 (by omega), fwdDiff_fermiPsi1 (by omega)]
  have hgn := two_le_sub_of_add_two_le hng
  have hcast : (g : ℝ) - ((n + 1 : ℤ) : ℝ) = (g : ℝ) - (n : ℝ) - 1 := by push_cast; ring
  rw [hcast, neg_sub_neg, Real.log_div (by linarith) (by linarith)]

/-- Second-order backward difference of `fermiPsi1 g` (`n ≤ g`). -/
theorem backwardDiff_iter_two_fermiPsi1 {g : ℕ} {n : ℤ} (hng : n ≤ (g : ℤ)) :
    (backwardDiff (1 : ℤ))^[2] (fermiPsi1 g) n =
      Real.log (((g : ℝ) - (n : ℝ) + 2) / ((g : ℝ) - (n : ℝ) + 1)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, backwardDiff_apply,
    backwardDiff_fermiPsi1 hng, backwardDiff_fermiPsi1 (by omega)]
  have hgn := sub_nonneg_of_le hng
  have hcast : (g : ℝ) - ((n - 1 : ℤ) : ℝ) + 1 = (g : ℝ) - (n : ℝ) + 2 := by push_cast; ring
  rw [hcast, neg_sub_neg, Real.log_div (by linarith) (by linarith)]

private theorem log_ratio_eq_exp_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -(-Real.log a) + -Real.log b - c = 0 ↔ a / b = Real.exp c := by
  rw [neg_neg, ← sub_eq_add_neg, ← Real.log_div ha.ne' hb.ne']
  constructor
  · intro h
    have hexp := congrArg Real.exp (show Real.log (a / b) = c by linarith)
    rwa [Real.exp_log (div_pos ha hb)] at hexp
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_exp] at hlog
    linarith

/-- Evaluation of the `1f2f` first-order Fermi variational term (`0 ≤ n`, `n + 1 ≤ g`). -/
theorem pairDiffFF_fermi_eq {g : ℕ} {n : ℤ} (hn : 0 ≤ n) (hng : n + 1 ≤ (g : ℤ)) :
    pairDiffFF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n =
      Real.log (((g : ℝ) - (n : ℝ)) / ((n : ℝ) + 1)) := by
  rw [pairDiffFF_apply, fwdDiff_neg_apply, fwdDiff_neg_apply,
    fwdDiff_fermiPsi1 hng, fwdDiff_logFactorial hn]
  have hgn := sub_pos_of_add_one_le hng
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [neg_neg, ← sub_eq_add_neg, Real.log_div hgn.ne' hn1.ne']

/-- First-order Fermi `1f2f` variational equation (`0 ≤ n`, `n + 1 ≤ g`). -/
theorem pairDiffFF_fermi_eq_zero_iff {g : ℕ} {n : ℤ} (hn : 0 ≤ n) (hng : n + 1 ≤ (g : ℤ))
    (α β ε : ℝ) :
    pairDiffFF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n - (α + β * ε) = 0 ↔
      ((g : ℝ) - (n : ℝ)) / ((n : ℝ) + 1) = Real.exp (α + β * ε) := by
  rw [pairDiffFF_apply, fwdDiff_neg_apply, fwdDiff_neg_apply,
    fwdDiff_fermiPsi1 hng, fwdDiff_logFactorial hn]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact log_ratio_eq_exp_iff (sub_pos_of_add_one_le hng) hn1

/-- Sign-flipped `1f2f` equation matching Eq. (20) (`main.tex:546`). -/
theorem pairDiffFF_fermi_add_eq_zero_iff {g : ℕ} {n : ℤ} (hn : 0 ≤ n) (hng : n + 1 ≤ (g : ℤ))
    (α β ε : ℝ) :
    pairDiffFF (1 : ℤ) (fermiPsi1 g) logFactorial n + (α + β * ε) = 0 ↔
      ((g : ℝ) - (n : ℝ)) / ((n : ℝ) + 1) = Real.exp (α + β * ε) := by
  have hneg : pairDiffFF (1 : ℤ) (fermiPsi1 g) logFactorial n + (α + β * ε) =
      -(pairDiffFF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n - (α + β * ε)) := by
    rw [pairDiffFF_apply, pairDiffFF_apply, fwdDiff_neg_apply, fwdDiff_neg_apply]; ring
  rw [hneg, neg_eq_zero]
  exact pairDiffFF_fermi_eq_zero_iff hn hng α β ε

/-- First-order Fermi `1f2b` variational equation (`1 ≤ n`, `n + 1 ≤ g`). -/
theorem pairDiffFB_fermi_eq_zero_iff {g : ℕ} {n : ℤ} (hn : 1 ≤ n) (hng : n + 1 ≤ (g : ℤ))
    (α β ε : ℝ) :
    pairDiffFB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n - (α + β * ε) = 0 ↔
      ((g : ℝ) - (n : ℝ)) / (n : ℝ) = Real.exp (α + β * ε) := by
  rw [pairDiffFB_apply, fwdDiff_neg_apply, backwardDiff_neg, Pi.neg_apply,
    fwdDiff_fermiPsi1 hng, backwardDiff_logFactorial hn]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Int.zero_lt_one hn)
  exact log_ratio_eq_exp_iff (sub_pos_of_add_one_le hng) hn0

/-- Sign-flipped `1f2b` equation matching Eq. (20) (`main.tex:546`). -/
theorem pairDiffFB_fermi_add_eq_zero_iff {g : ℕ} {n : ℤ} (hn : 1 ≤ n) (hng : n + 1 ≤ (g : ℤ))
    (α β ε : ℝ) :
    pairDiffFB (1 : ℤ) (fermiPsi1 g) logFactorial n + (α + β * ε) = 0 ↔
      ((g : ℝ) - (n : ℝ)) / (n : ℝ) = Real.exp (α + β * ε) := by
  have hneg : pairDiffFB (1 : ℤ) (fermiPsi1 g) logFactorial n + (α + β * ε) =
      -(pairDiffFB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n - (α + β * ε)) := by
    rw [pairDiffFB_apply, pairDiffFB_apply, fwdDiff_neg_apply, backwardDiff_neg, Pi.neg_apply]
    ring
  rw [hneg, neg_eq_zero]
  exact pairDiffFB_fermi_eq_zero_iff hn hng α β ε

/-- First-order Fermi `1b2f` variational equation (`0 ≤ n`, `n ≤ g`). -/
theorem pairDiffBF_fermi_eq_zero_iff {g : ℕ} {n : ℤ} (hn : 0 ≤ n) (hng : n ≤ (g : ℤ))
    (α β ε : ℝ) :
    pairDiffBF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n - (α + β * ε) = 0 ↔
      ((g : ℝ) - (n : ℝ) + 1) / ((n : ℝ) + 1) = Real.exp (α + β * ε) := by
  rw [pairDiffBF_apply, backwardDiff_neg, Pi.neg_apply, fwdDiff_neg_apply,
    backwardDiff_fermiPsi1 hng, fwdDiff_logFactorial hn]
  have hgn : (0 : ℝ) < (g : ℝ) - (n : ℝ) + 1 := by linarith [sub_nonneg_of_le hng]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact log_ratio_eq_exp_iff hgn hn1

/-- Sign-flipped `1b2f` equation matching Eq. (20) (`main.tex:546`). -/
theorem pairDiffBF_fermi_add_eq_zero_iff {g : ℕ} {n : ℤ} (hn : 0 ≤ n) (hng : n ≤ (g : ℤ))
    (α β ε : ℝ) :
    pairDiffBF (1 : ℤ) (fermiPsi1 g) logFactorial n + (α + β * ε) = 0 ↔
      ((g : ℝ) - (n : ℝ) + 1) / ((n : ℝ) + 1) = Real.exp (α + β * ε) := by
  have hneg : pairDiffBF (1 : ℤ) (fermiPsi1 g) logFactorial n + (α + β * ε) =
      -(pairDiffBF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n - (α + β * ε)) := by
    rw [pairDiffBF_apply, pairDiffBF_apply, backwardDiff_neg, Pi.neg_apply, fwdDiff_neg_apply]
    ring
  rw [hneg, neg_eq_zero]
  exact pairDiffBF_fermi_eq_zero_iff hn hng α β ε

/-- First-order Fermi `1b2b` variational equation (`1 ≤ n`, `n ≤ g`). -/
theorem pairDiffBB_fermi_eq_zero_iff {g : ℕ} {n : ℤ} (hn : 1 ≤ n) (hng : n ≤ (g : ℤ))
    (α β ε : ℝ) :
    pairDiffBB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n - (α + β * ε) = 0 ↔
      ((g : ℝ) - (n : ℝ) + 1) / (n : ℝ) = Real.exp (α + β * ε) := by
  rw [pairDiffBB_apply, backwardDiff_neg, backwardDiff_neg, Pi.neg_apply, Pi.neg_apply,
    backwardDiff_fermiPsi1 hng, backwardDiff_logFactorial hn]
  have hgn : (0 : ℝ) < (g : ℝ) - (n : ℝ) + 1 := by linarith [sub_nonneg_of_le hng]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Int.zero_lt_one hn)
  exact log_ratio_eq_exp_iff hgn hn0

/-- Sign-flipped `1b2b` equation matching Eq. (20) (`main.tex:546`). -/
theorem pairDiffBB_fermi_add_eq_zero_iff {g : ℕ} {n : ℤ} (hn : 1 ≤ n) (hng : n ≤ (g : ℤ))
    (α β ε : ℝ) :
    pairDiffBB (1 : ℤ) (fermiPsi1 g) logFactorial n + (α + β * ε) = 0 ↔
      ((g : ℝ) - (n : ℝ) + 1) / (n : ℝ) = Real.exp (α + β * ε) := by
  have hneg : pairDiffBB (1 : ℤ) (fermiPsi1 g) logFactorial n + (α + β * ε) =
      -(pairDiffBB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n - (α + β * ε)) := by
    simp only [pairDiffBB_apply, backwardDiff_neg, Pi.neg_apply]; ring
  rw [hneg, neg_eq_zero]
  exact pairDiffBB_fermi_eq_zero_iff hn hng α β ε

/-- Algebraic equivalence behind the Fermi-Dirac distribution (Eq. (21), `main.tex:560`). -/
theorem fermiRatio_eq_exp_iff {g : ℕ} {n : ℤ} (hn : 1 ≤ n) (α β ε : ℝ) :
    ((g : ℝ) - (n : ℝ)) / (n : ℝ) = Real.exp (α + β * ε) ↔
      (n : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden : Real.exp (α + β * ε) + 1 ≠ 0 := by positivity
  rw [div_eq_iff hn0, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Exact Fermi-Dirac distribution (Eq. (21), `main.tex:560`) from the `1f2b` first-order
equation (`1 ≤ n`, `n + 1 ≤ g`). -/
theorem fermiDistribution_eq_of_oneFtwoB {g : ℕ} {n : ℤ} (hn : 1 ≤ n) (hng : n + 1 ≤ (g : ℤ))
    (α β ε : ℝ) :
    pairDiffFB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n - (α + β * ε) = 0 ↔
      (n : ℝ) = (g : ℝ) / (Real.exp (α + β * ε) + 1) :=
  (pairDiffFB_fermi_eq_zero_iff hn hng α β ε).trans (fermiRatio_eq_exp_iff hn α β ε)

/-- Second-order Fermi `1f2f` variation (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2FF_fermi_eq {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    pairDiff2FF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n =
      -Real.log ((((g : ℝ) - (n : ℝ)) / ((g : ℝ) - (n : ℝ) - 1)) *
        (((n : ℝ) + 2) / ((n : ℝ) + 1))) := by
  rw [pairDiff2FF_apply, fwdDiff_iter_two_neg_apply, fwdDiff_iter_two_neg_apply,
    fwdDiff_iter_two_fermiPsi1 hng, fwdDiff_iter_two_logFactorial (by omega)]
  have hgn := two_le_sub_of_add_two_le hng
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact neg_log_add_neg_log (div_pos (by linarith) (by linarith)) (by positivity)

/-- Second-order Fermi `1f2b` variation (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2FB_fermi_eq {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n =
      -Real.log ((((g : ℝ) - (n : ℝ)) / ((g : ℝ) - (n : ℝ) - 1)) *
        ((n : ℝ) / ((n : ℝ) - 1))) := by
  rw [pairDiff2FB_apply, fwdDiff_iter_two_neg_apply, backwardDiff_iter_neg, Pi.neg_apply,
    fwdDiff_iter_two_fermiPsi1 hng, backwardDiff_iter_two_logFactorial hn]
  have hgn := two_le_sub_of_add_two_le hng
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact neg_log_add_neg_log (div_pos (by linarith) (by linarith))
    (div_pos (by linarith) (by linarith))

/-- Second-order Fermi `1b2f` variation (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2BF_fermi_eq {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    pairDiff2BF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n =
      -Real.log ((((g : ℝ) - (n : ℝ) + 2) / ((g : ℝ) - (n : ℝ) + 1)) *
        (((n : ℝ) + 2) / ((n : ℝ) + 1))) := by
  rw [pairDiff2BF_apply, backwardDiff_iter_neg, Pi.neg_apply, fwdDiff_iter_two_neg_apply,
    backwardDiff_iter_two_fermiPsi1 (by omega), fwdDiff_iter_two_logFactorial (by omega)]
  have hgn := two_le_sub_of_add_two_le hng
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact neg_log_add_neg_log (div_pos (by linarith) (by linarith)) (by positivity)

/-- Second-order Fermi `1b2b` variation (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2BB_fermi_eq {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    pairDiff2BB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n =
      -Real.log ((((g : ℝ) - (n : ℝ) + 2) / ((g : ℝ) - (n : ℝ) + 1)) *
        ((n : ℝ) / ((n : ℝ) - 1))) := by
  rw [pairDiff2BB_apply, backwardDiff_iter_neg, backwardDiff_iter_neg, Pi.neg_apply,
    Pi.neg_apply, backwardDiff_iter_two_fermiPsi1 (by omega),
    backwardDiff_iter_two_logFactorial hn]
  have hgn := two_le_sub_of_add_two_le hng
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact neg_log_add_neg_log (div_pos (by linarith) (by linarith))
    (div_pos (by linarith) (by linarith))

private theorem log_fwdDiff_iter_two_fermiPsi1_pos {g : ℕ} {n : ℤ} (hng : n + 2 ≤ (g : ℤ)) :
    0 < (fwdDiff (1 : ℤ))^[2] (fermiPsi1 g) n := by
  rw [fwdDiff_iter_two_fermiPsi1 hng]
  have hgn := two_le_sub_of_add_two_le hng
  refine Real.log_pos ?_; rw [one_lt_div (by linarith)]; linarith

private theorem log_backwardDiff_iter_two_fermiPsi1_pos {g : ℕ} {n : ℤ} (hng : n ≤ (g : ℤ)) :
    0 < (backwardDiff (1 : ℤ))^[2] (fermiPsi1 g) n := by
  rw [backwardDiff_iter_two_fermiPsi1 hng]
  have hgn := sub_nonneg_of_le hng
  refine Real.log_pos ?_; rw [one_lt_div (by linarith)]; linarith

/-- Strict negativity of the second-order Fermi `1f2f` variation (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2FF_fermi_neg {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    pairDiff2FF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n < 0 := by
  rw [pairDiff2FF_apply, fwdDiff_iter_two_neg_apply, fwdDiff_iter_two_neg_apply]
  linarith [log_fwdDiff_iter_two_fermiPsi1_pos hng,
    fwdDiff_iter_two_logFactorial_pos (n := n) (by omega)]

/-- Strict negativity of the second-order Fermi `1f2b` variation (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2FB_fermi_neg {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n < 0 := by
  rw [pairDiff2FB_apply, fwdDiff_iter_two_neg_apply, backwardDiff_iter_neg, Pi.neg_apply]
  linarith [log_fwdDiff_iter_two_fermiPsi1_pos hng, backwardDiff_iter_two_logFactorial_pos hn]

/-- Strict negativity of the second-order Fermi `1b2f` variation (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2BF_fermi_neg {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    pairDiff2BF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n < 0 := by
  rw [pairDiff2BF_apply, backwardDiff_iter_neg, Pi.neg_apply, fwdDiff_iter_two_neg_apply]
  linarith [log_backwardDiff_iter_two_fermiPsi1_pos (g := g) (n := n) (by omega),
    fwdDiff_iter_two_logFactorial_pos (n := n) (by omega)]

/-- Strict negativity of the second-order Fermi `1b2b` variation (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2BB_fermi_neg {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    pairDiff2BB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n < 0 := by
  rw [pairDiff2BB_apply, backwardDiff_iter_neg, backwardDiff_iter_neg, Pi.neg_apply,
    Pi.neg_apply]
  linarith [log_backwardDiff_iter_two_fermiPsi1_pos (g := g) (n := n) (by omega),
    backwardDiff_iter_two_logFactorial_pos hn]

private theorem fermiPsi1_bwd_lt_fwd {g : ℕ} {n : ℤ} (hng : n + 2 ≤ (g : ℤ)) :
    (backwardDiff (1 : ℤ))^[2] (fermiPsi1 g) n < (fwdDiff (1 : ℤ))^[2] (fermiPsi1 g) n := by
  rw [backwardDiff_iter_two_fermiPsi1 (by omega), fwdDiff_iter_two_fermiPsi1 hng]
  have hgn := two_le_sub_of_add_two_le hng
  exact Real.log_lt_log (div_pos (by linarith) (by linarith)) (ratio_fwd_lt_bwd (by linarith))

private theorem logFactorial_fwd_lt_bwd {n : ℤ} (hn : 2 ≤ n) :
    (fwdDiff (1 : ℤ))^[2] logFactorial n < (backwardDiff (1 : ℤ))^[2] logFactorial n := by
  rw [fwdDiff_iter_two_logFactorial (by omega), backwardDiff_iter_two_logFactorial hn]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.log_lt_log (by positivity) (ratio_fwd_lt_bwd (by linarith))

/-- Strict second-order dominance of Fermi `1f2b` over `1f2f` (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2FB_fermi_abs_gt_FF {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    |pairDiff2FF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| <
      |pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| := by
  rw [abs_of_neg (pairDiff2FF_fermi_neg hn hng), abs_of_neg (pairDiff2FB_fermi_neg hn hng),
    pairDiff2FF_apply, pairDiff2FB_apply, fwdDiff_iter_two_neg_apply,
    fwdDiff_iter_two_neg_apply, backwardDiff_iter_neg, Pi.neg_apply]
  linarith [logFactorial_fwd_lt_bwd hn]

/-- Strict second-order dominance of Fermi `1f2b` over `1b2f` (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2FB_fermi_abs_gt_BF {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    |pairDiff2BF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| <
      |pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| := by
  rw [abs_of_neg (pairDiff2BF_fermi_neg hn hng), abs_of_neg (pairDiff2FB_fermi_neg hn hng),
    pairDiff2BF_apply, pairDiff2FB_apply, backwardDiff_iter_neg, backwardDiff_iter_neg,
    Pi.neg_apply, Pi.neg_apply, fwdDiff_iter_two_neg_apply, fwdDiff_iter_two_neg_apply]
  linarith [fermiPsi1_bwd_lt_fwd hng, logFactorial_fwd_lt_bwd hn]

/-- Strict second-order dominance of Fermi `1f2b` over `1b2b` (`2 ≤ n`, `n + 2 ≤ g`). -/
theorem pairDiff2FB_fermi_abs_gt_BB {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    |pairDiff2BB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| <
      |pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| := by
  rw [abs_of_neg (pairDiff2BB_fermi_neg hn hng), abs_of_neg (pairDiff2FB_fermi_neg hn hng),
    pairDiff2BB_apply, pairDiff2FB_apply, fwdDiff_iter_two_neg_apply,
    backwardDiff_iter_neg, backwardDiff_iter_neg, Pi.neg_apply, Pi.neg_apply]
  linarith [fermiPsi1_bwd_lt_fwd hng]

/-- Combined strict second-order selection theorem for Fermi (`2 ≤ n`, `n + 2 ≤ g`): `1f2b`
attains the unique strict maximum magnitude among all four combinations (Eq. (6)). -/
theorem pairDiff2FB_fermi_strict_max {g : ℕ} {n : ℤ} (hn : 2 ≤ n) (hng : n + 2 ≤ (g : ℤ)) :
    |pairDiff2FF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| <
        |pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| ∧
      |pairDiff2BF (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| <
        |pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| ∧
      |pairDiff2BB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| <
        |pairDiff2FB (1 : ℤ) (-fermiPsi1 g) (-logFactorial) n| :=
  ⟨pairDiff2FB_fermi_abs_gt_FF hn hng,
    pairDiff2FB_fermi_abs_gt_BF hn hng,
    pairDiff2FB_fermi_abs_gt_BB hn hng⟩

end FermiSystem

section NonVacuity

/-- Concrete non-vacuity witness for the Boltzmann system at `g = 4, n = 2`: microstate count
`boltzSingleOmega 4 2 = 8`, exact backward-difference Boltzmann solution at `α = log 2, β = 0`,
and strict second-order magnitude dominance `|-(fwdDiff 1)^[2]| < |-(backwardDiff 1)^[2]|`. -/
theorem nonvacuity_boltzmann_g4_n2 :
    boltzSingleOmega 4 2 = 8 ∧
      (Real.log (4 : ℝ) - (Real.log 2 + 0 * 0) - backwardDiff (1 : ℤ) logFactorial 2 = 0) ∧
      ((2 : ℤ) : ℝ) = (4 : ℝ) * Real.exp (-(Real.log 2 + 0 * 0)) ∧
      -(fwdDiff (1 : ℤ))^[2] logFactorial 2 < 0 ∧
      -(backwardDiff (1 : ℤ))^[2] logFactorial 2 < 0 ∧
      |-(fwdDiff (1 : ℤ))^[2] logFactorial 2| < |-(backwardDiff (1 : ℤ))^[2] logFactorial 2| := by
  have homega : boltzSingleOmega 4 2 = 8 := by
    rw [boltzSingleOmega_apply]; norm_num [Nat.factorial]
  have hsol : ((2 : ℤ) : ℝ) = (4 : ℝ) * Real.exp (-(Real.log 2 + 0 * 0)) := by
    rw [mul_zero, add_zero, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hstat : Real.log (4 : ℝ) - (Real.log 2 + 0 * 0) -
      backwardDiff (1 : ℤ) logFactorial 2 = 0 :=
    (boltz_bwd_firstOrder_iff (by omega : 1 ≤ 4) (by omega : 1 ≤ (2 : ℤ))
      (Real.log 2) 0 0).mpr hsol
  exact ⟨homega, hstat, hsol, boltz_fwd_secondOrder_neg (by omega),
    boltz_bwd_secondOrder_neg (by omega), boltz_bwd_secondOrder_abs_gt_fwd (by omega)⟩

/-- Concrete non-vacuity witness for the Fermi-Dirac system at `g = 6, n = 2`: microstate count
`fermiSingleOmega 6 2 = 15`, exact `1f2b` Fermi solution at `α = log 2, β = 0`, strict
negativity of all four second-order variations, and strict magnitude dominance of `1f2b`. -/
theorem nonvacuity_fermi_g6_n2 :
    fermiSingleOmega 6 2 = 15 ∧
      (pairDiffFB (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2 - (Real.log 2 + 0 * 0) = 0) ∧
      ((2 : ℤ) : ℝ) = (6 : ℝ) / (Real.exp (Real.log 2 + 0 * 0) + 1) ∧
      pairDiff2FF (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2 < 0 ∧
      pairDiff2FB (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2 < 0 ∧
      pairDiff2BF (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2 < 0 ∧
      pairDiff2BB (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2 < 0 ∧
      |pairDiff2FF (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2| <
        |pairDiff2FB (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2| ∧
      |pairDiff2BF (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2| <
        |pairDiff2FB (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2| ∧
      |pairDiff2BB (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2| <
        |pairDiff2FB (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2| := by
  have homega : fermiSingleOmega 6 2 = 15 := by rw [fermiSingleOmega_apply]; decide
  have hsol : ((2 : ℤ) : ℝ) = (6 : ℝ) / (Real.exp (Real.log 2 + 0 * 0) + 1) := by
    rw [mul_zero, add_zero, Real.exp_log (by norm_num)]; norm_num
  have hstat : pairDiffFB (1 : ℤ) (-fermiPsi1 6) (-logFactorial) 2 -
      (Real.log 2 + 0 * 0) = 0 :=
    (fermiDistribution_eq_of_oneFtwoB (by omega : 1 ≤ (2 : ℤ))
      (by omega : (2 : ℤ) + 1 ≤ (6 : ℤ)) (Real.log 2) 0 0).mpr hsol
  have hmax := pairDiff2FB_fermi_strict_max (g := 6) (n := 2) (by omega) (by omega)
  exact ⟨homega, hstat, hsol,
    pairDiff2FF_fermi_neg (by omega) (by omega), pairDiff2FB_fermi_neg (by omega) (by omega),
    pairDiff2BF_fermi_neg (by omega) (by omega), pairDiff2BB_fermi_neg (by omega) (by omega),
    hmax.1, hmax.2.1, hmax.2.2⟩

end NonVacuity

end Papers.arxiv_2110_04155

end
