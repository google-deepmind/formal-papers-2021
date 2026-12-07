module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl A. Wesolowski, Jane Alcorn, Geoffrey
   T. Tucker, "A series acceleration algorithm for the gamma-Pareto (type I) convolution and
   related functions of interest for pharmacokinetics", arXiv:2109.04038,
   https://arxiv.org/abs/2109.04038, DOI: https://doi.org/10.1007/s10928-021-09779-4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04038.LongTimeSuperCDF

import Mathlib.Analysis.Calculus.SmoothSeries
import Papers.arxiv_2109_04038.ShortTime

/-!
# Long-Time Accelerated Derivative and Combined Evaluation for GPC Integrals and Derivative

Long-time accelerated series expansion for the time derivative `deriv (gammaParetoConv a b α β)`
(`GPC'`) and combined short- and long-time evaluation routines for `gammaParetoCDF` (`GPC_F`),
`gammaParetoSuperCDF` (`GPC_ℱ`), and `deriv (gammaParetoConv a b α β)` (`GPC'`) from Carl A.
Wesolowski, Jane Alcorn, and Geoffrey T. Tucker, *A series acceleration algorithm for the
gamma-Pareto (type I) convolution and related functions of interest for pharmacokinetics*
(`arXiv:2109.04038v2`), proved in Lean with standard Lean axioms.

## Main declarations

* **Long-time accelerated density derivative `deriv (gammaParetoConv a b α β)`**:
  - `gpcDerivLongTerm`, `gpcDerivLongTerm_def`, `gpcDerivLongTermReg`, `gpcDerivLongTermReg_def`,
    `gpcDerivLongTermReg_eq_gpcDerivLongTerm`.
  - `hasDerivAt_gammaParetoConv_longSeries_regularized`,
    `deriv_gammaParetoConv_eq_longSeries_regularized`, `deriv_gammaParetoConv_eq_longSeries`,
    `deriv_gammaParetoConv_one_ne_unregularized_longSeries`.
* **Combined short- and long-time evaluation for the integrals and derivative**:
  - `gpcCDFCombined`, `gpcCDFCombined_def`, `gpcCDFCombined_of_le`,
    `gpcCDFCombined_eq_gammaParetoCDF`.
  - `gpcSuperCDFCombined`, `gpcSuperCDFCombined_def`, `gpcSuperCDFCombined_of_le`,
    `gpcSuperCDFCombined_eq_gammaParetoSuperCDF`.
  - `gpcDerivCombined`, `gpcDerivCombined_def`, `gpcDerivCombined_of_le`,
    `gpcDerivCombined_eq_deriv_gammaParetoConv_of_lt`, `gpcDerivCombined_eq_deriv_gammaParetoConv`.

## Source correspondence

* `arXiv:2109.04038v2` (`New_GPC_algorithm_accepted_pdflatex.tex`):
  * Subsection `Other long-t functions; the integrals and derivative`:
    `gpcDerivLongTerm`, `gpcDerivLongTermReg`,
    `hasDerivAt_gammaParetoConv_longSeries_regularized`,
    `deriv_gammaParetoConv_eq_longSeries_regularized`, `deriv_gammaParetoConv_eq_longSeries`,
    `deriv_gammaParetoConv_one_ne_unregularized_longSeries`.
  * Subsection `The combined short- and long-t algorithm for GPC series acceleration`:
    `gpcCDFCombined`, `gpcCDFCombined_eq_gammaParetoCDF`, `gpcSuperCDFCombined`,
    `gpcSuperCDFCombined_eq_gammaParetoSuperCDF`, `gpcDerivCombined`,
    `gpcDerivCombined_eq_deriv_gammaParetoConv`.

## Formalization Notes

* **Positive-integer shape parameters `a ∈ ℕ_{≥ 1}` in the long-time derivative series**: writing
  the `k`-th long-time derivative summand with unregularized rising factorials and Kummer factors
  `(1 - a)_k * (b * t * ₁F₁(a, a - k; -b * t) - (a - k - 1) * ₁F₁(a - 1, a - k - 1; -b * t))`
  encounters nonpositive integer lower-parameter poles `a - k ≤ 0` and `a - k - 1 ≤ 0` together
  with `(1 - a)_k = 0` for `k ≥ a`. At `a = 1`, `(1 - 1)_k = 0` for every `k ≥ 1`, annihilating
  the entire infinite series (`deriv_gammaParetoConv_one_ne_unregularized_longSeries`). Formulating
  the summand via `Real.regularizedKummerM` holds unconditionally across all `0 < a` and agrees
  with the literal `Real.kummerM` series whenever `∀ m : ℕ, a ≠ m + 1`.
-/

public section

noncomputable section

open Filter Finset Polynomial ProbabilityTheory Real Set
open scoped Interval Nat Topology

namespace Papers.arxiv_2109_04038

/-! ### Private Pochhammer, Contiguous-Kummer, and Positivity Helpers -/

private lemma exists_pos_le_abs_nat_sub_deriv {α : ℝ} (hα_int : ∀ m : ℕ, α ≠ m) :
    ∃ δ > 0, ∀ k : ℕ, δ ≤ |(k : ℝ) - α| := by
  let M : ℕ := ⌈|α|⌉₊ + 1
  have hM_nonempty : (range M).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  let δ : ℝ := (range M).inf' hM_nonempty fun k ↦ min 1 |(k : ℝ) - α|
  have hδ_pos : 0 < δ := by
    rw [lt_inf'_iff]
    intro k _
    exact lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr (hα_int k).symm))
  have hδ_le_one : δ ≤ 1 :=
    (inf'_le _ (mem_range.mpr (Nat.succ_pos _))).trans (min_le_left _ _)
  refine ⟨δ, hδ_pos, fun k ↦ ?_⟩
  rcases lt_or_ge k M with hk | hk
  · exact (inf'_le _ (mem_range.mpr hk)).trans (min_le_right _ _)
  · have hkR : (⌈|α|⌉₊ : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have hα_le : α ≤ |α| := le_abs_self α
    have hceil : |α| ≤ (⌈|α|⌉₊ : ℝ) := Nat.le_ceil |α|
    have hsub : 1 ≤ (k : ℝ) - α := by linarith
    exact hδ_le_one.trans (hsub.trans (le_abs_self _))

private lemma sub_nat_ne_zero_deriv {a : ℝ} (ha : 0 < a) (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ))
    (k n : ℕ) : (a - (k : ℝ)) + n ≠ 0 := by
  intro h
  have hlt : (n : ℝ) < (k : ℝ) := by linarith
  have hnat : n < k := by exact_mod_cast hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnat
  apply ha_int m
  push_cast at h
  linarith

private lemma sub_nat_sub_one_ne_zero_deriv {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (k n : ℕ) : (a - (k : ℝ) - 1) + n ≠ 0 := by
  intro h0
  apply sub_nat_ne_zero_deriv ha ha_int (k + 1) n
  push_cast at h0 ⊢
  linarith

private lemma neg_one_pow_mul_gamma_eq_deriv {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (k : ℕ) :
    (-1 : ℝ) ^ k * Real.Gamma a =
      (ascPochhammer ℝ k).eval (1 - a) * Real.Gamma (a - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : a - ((k + 1 : ℕ) : ℝ) ≠ 0 := by
      simpa using sub_nat_ne_zero_deriv ha ha_int (k + 1) 0
    have hstep : a - k = (a - ((k + 1 : ℕ) : ℝ)) + 1 := by
      rw [Nat.cast_succ]
      ring
    rw [pow_succ, mul_assoc, mul_comm (-1 : ℝ), ← mul_assoc, ih, hstep,
      Real.Gamma_add_one h0, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma regularizedKummerM_deriv_bracket_eq (a : ℝ) (m : ℕ) (u : ℝ) :
    u * Real.regularizedKummerM a (a - m) (-u) -
        Real.regularizedKummerM (a - 1) (a - m - 1) (-u) =
      ((m : ℝ) + 1) * Real.regularizedKummerM a (a - m) (-u) -
        a * Real.regularizedKummerM (a + 1) (a - m) (-u) := by
  have h1 := Real.mul_regularizedKummerM_add_one (a - 1) (a - m - 1) (-u)
  rw [sub_add_cancel, sub_add_cancel] at h1
  have h2 := Real.sub_mul_regularizedKummerM_add_mul a (a - m) (-u)
  have hcoeff : (a - (m : ℝ)) - a - 1 = -((m : ℝ) + 1) := by ring
  rw [hcoeff] at h2
  linarith

private lemma regularizedKummerM_zero_neg_natCast (m : ℕ) (x : ℝ) :
    Real.regularizedKummerM 0 (-((m + 1 : ℕ) : ℝ)) x = 0 := by
  rw [Real.regularizedKummerM_zero_left, Real.Gamma_neg_nat_eq_zero (m + 1), inv_zero]

private lemma regularizedKummerM_one_neg_nat_pos_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < (-1 : ℝ) ^ k * Real.regularizedKummerM 1 (1 - (k : ℝ)) (-u) := by
  have hfin := Real.neg_one_pow_mul_gamma_div_factorial_mul_regularizedKummerM_neg zero_lt_one k u
  rw [Real.Gamma_one, mul_one] at hfin
  have hsum_pos : 0 < Real.exp (-u) *
      ∑ j ∈ range (k + 1), u ^ j / (j ! : ℝ) *
        ((ascPochhammer ℝ (k - j)).eval (1 - (1 : ℝ)) / ((k - j)! : ℝ)) := by
    refine mul_pos (Real.exp_pos (-u)) ?_
    refine sum_pos' (fun j _ ↦ ?_) ⟨k, mem_range.mpr (Nat.lt_succ_self k), ?_⟩
    · have hp_nn : 0 ≤ (ascPochhammer ℝ (k - j)).eval (1 - (1 : ℝ)) := by
        rw [sub_self]
        rcases eq_or_ne (k - j) 0 with hkj | hkj
        · simp [hkj]
        · rw [ascPochhammer_ne_zero_eval_zero ℝ hkj]
      positivity
    · simp only [Nat.sub_self, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one,
        div_one, mul_one]
      positivity
  rw [← hfin] at hsum_pos
  have hfac_pos : 0 < (k ! : ℝ) := by positivity
  have hmul := mul_pos hsum_pos hfac_pos
  have heq : ((-1 : ℝ) ^ k / (k ! : ℝ) * Real.regularizedKummerM 1 (1 - (k : ℝ)) (-u)) *
      (k ! : ℝ) = (-1 : ℝ) ^ k * Real.regularizedKummerM 1 (1 - (k : ℝ)) (-u) := by
    field_simp [hfac_pos.ne']
  rwa [heq] at hmul

/-! ### 1. Long-Time Accelerated Density Derivative `deriv (gammaParetoConv a b α β)` -/

/-- The `k`-th unregularized long-time series summand of the GPC density derivative `GPC'`. -/
def gpcDerivLongTerm (a b α β t : ℝ) (k : ℕ) : ℝ :=
  b ^ a * t ^ (a - 2) *
    (α / Real.Gamma a *
      ((ascPochhammer ℝ k).eval (1 - a) * (β / t) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
        (b * t * Real.kummerM a (a - k) (-b * t) -
          (a - k - 1) * Real.kummerM (a - 1) (a - k - 1) (-b * t))))

/-- Defining formula for `gpcDerivLongTerm`. -/
theorem gpcDerivLongTerm_def (a b α β t : ℝ) (k : ℕ) :
    gpcDerivLongTerm a b α β t k =
      b ^ a * t ^ (a - 2) *
        (α / Real.Gamma a *
          ((ascPochhammer ℝ k).eval (1 - a) * (β / t) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
            (b * t * Real.kummerM a (a - k) (-b * t) -
              (a - k - 1) * Real.kummerM (a - 1) (a - k - 1) (-b * t)))) := by
  rfl

/-- Regularized `k`-th long-time series summand of `deriv (gammaParetoConv a b α β)`, removing
the nonpositive integer lower-parameter poles at `a ∈ ℕ_{≥ 1}`. -/
def gpcDerivLongTermReg (a b α β t : ℝ) (k : ℕ) : ℝ :=
  b ^ a * t ^ (a - 2) *
    (α *
      ((-1 : ℝ) ^ k * (β / t) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
        (b * t * Real.regularizedKummerM a (a - k) (-b * t) -
          Real.regularizedKummerM (a - 1) (a - k - 1) (-b * t))))

/-- Defining formula for `gpcDerivLongTermReg`. -/
theorem gpcDerivLongTermReg_def (a b α β t : ℝ) (k : ℕ) :
    gpcDerivLongTermReg a b α β t k =
      b ^ a * t ^ (a - 2) *
        (α *
          ((-1 : ℝ) ^ k * (β / t) ^ k / ((k ! : ℝ) * ((k : ℝ) - α)) *
            (b * t * Real.regularizedKummerM a (a - k) (-b * t) -
              Real.regularizedKummerM (a - 1) (a - k - 1) (-b * t)))) := by
  rfl

/-- Agreement between the regularized and literal `k`-th long-time derivative summands whenever
`0 < a` and `a ∉ ℕ_{≥ 1}`. -/
theorem gpcDerivLongTermReg_eq_gpcDerivLongTerm {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (b α β t : ℝ) (k : ℕ) :
    gpcDerivLongTermReg a b α β t k = gpcDerivLongTerm a b α β t k := by
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hak1_ne : a - (k : ℝ) - 1 ≠ 0 := by
    simpa using sub_nat_sub_one_ne_zero_deriv ha ha_int k 0
  have hGamma_step : Real.Gamma (a - (k : ℝ)) =
      (a - (k : ℝ) - 1) * Real.Gamma (a - (k : ℝ) - 1) := by
    conv_lhs => rw [show a - (k : ℝ) = (a - (k : ℝ) - 1) + 1 by ring, Real.Gamma_add_one hak1_ne]
  have hpoch := neg_one_pow_mul_gamma_eq_deriv ha ha_int k
  have h1 : (-1 : ℝ) ^ k =
      (ascPochhammer ℝ k).eval (1 - a) * Real.Gamma (a - k) / Real.Gamma a :=
    eq_div_of_mul_eq hGa_ne hpoch
  have hkum1 := Real.kummerM_eq_Gamma_mul_regularizedKummerM a
    (sub_nat_ne_zero_deriv ha ha_int k) (-b * t)
  have hkum2 := Real.kummerM_eq_Gamma_mul_regularizedKummerM (a - 1)
    (sub_nat_sub_one_ne_zero_deriv ha ha_int k) (-b * t)
  rw [gpcDerivLongTermReg_def, gpcDerivLongTerm_def, hkum1, hkum2, h1, hGamma_step]
  set G1 := Real.Gamma (a - (k : ℝ) - 1)
  set K1 := Real.regularizedKummerM a (a - (k : ℝ)) (-b * t)
  set K2 := Real.regularizedKummerM (a - 1) (a - (k : ℝ) - 1) (-b * t)
  field_simp [hGa_ne]

private lemma hasDerivAt_gpcLongTermReg_succ {a b α β y : ℝ} (hy : 0 < y) (k : ℕ) :
    HasDerivAt (fun w : ℝ ↦ gpcLongTermReg a b α β w (k + 1))
      (gpcDerivLongTermReg a b α β y (k + 1)) y := by
  let m : ℕ := k + 1
  let c : ℝ := -(α * b ^ a * β ^ m * (-1 : ℝ) ^ m / ((m ! : ℝ) * ((m : ℝ) - α)))
  let h : ℝ → ℝ := fun w ↦
    c * (w ^ ((a - (m : ℝ)) - 1) * Real.regularizedKummerM a (a - (m : ℝ)) (-b * w))
  have hd_base := Real.hasDerivAt_rpow_sub_one_mul_regularizedKummerM a (a - (m : ℝ)) b hy
  have hd_mul := hd_base.const_mul c
  have hev : (fun w : ℝ ↦ gpcLongTermReg a b α β w m) =ᶠ[𝓝 y] h := by
    filter_upwards [eventually_gt_nhds hy] with w hw
    have hbw : (β / w) ^ m = β ^ m * w ^ (-(m : ℝ)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast w m, ← Real.rpow_neg hw.le]
    have hwpow : w ^ (a - 1) * w ^ (-(m : ℝ)) = w ^ ((a - (m : ℝ)) - 1) := by
      rw [← Real.rpow_add hw]
      congr 1
      ring
    dsimp only [h, c]
    rw [gpcLongTermReg_def, hbw]
    calc -(α * b ^ a) * w ^ (a - 1) *
          (β ^ m * w ^ (-(m : ℝ)) * (-1 : ℝ) ^ m / ((m ! : ℝ) * ((m : ℝ) - α)) *
            Real.regularizedKummerM a (a - (m : ℝ)) (-b * w))
        = -(α * b ^ a * β ^ m * (-1 : ℝ) ^ m / ((m ! : ℝ) * ((m : ℝ) - α))) *
            ((w ^ (a - 1) * w ^ (-(m : ℝ))) *
              Real.regularizedKummerM a (a - (m : ℝ)) (-b * w)) := by ring
      _ = -(α * b ^ a * β ^ m * (-1 : ℝ) ^ m / ((m ! : ℝ) * ((m : ℝ) - α))) *
            (w ^ ((a - (m : ℝ)) - 1) *
              Real.regularizedKummerM a (a - (m : ℝ)) (-b * w)) := by rw [hwpow]
  refine (hd_mul.congr_of_eventuallyEq hev).congr_deriv ?_
  have hby : (β / y) ^ m = β ^ m * y ^ (-(m : ℝ)) := by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast y m, ← Real.rpow_neg hy.le]
  have hypow : y ^ (a - 2) * y ^ (-(m : ℝ)) = y ^ ((a - (m : ℝ)) - 2) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  dsimp only [c]
  rw [gpcDerivLongTermReg_def, hby]
  calc -(α * b ^ a * β ^ m * (-1 : ℝ) ^ m / ((m ! : ℝ) * ((m : ℝ) - α))) *
        (y ^ ((a - (m : ℝ)) - 2) *
          (Real.regularizedKummerM (a - 1) (a - (m : ℝ) - 1) (-b * y) -
            b * y * Real.regularizedKummerM a (a - (m : ℝ)) (-b * y)))
      = (α * b ^ a * β ^ m * (-1 : ℝ) ^ m / ((m ! : ℝ) * ((m : ℝ) - α))) *
          ((y ^ (a - 2) * y ^ (-(m : ℝ))) *
            (b * y * Real.regularizedKummerM a (a - (m : ℝ)) (-b * y) -
              Real.regularizedKummerM (a - 1) (a - (m : ℝ) - 1) (-b * y))) := by
        rw [hypow]; ring
    _ = b ^ a * y ^ (a - 2) *
          (α * ((-1 : ℝ) ^ m * (β ^ m * y ^ (-(m : ℝ))) / ((m ! : ℝ) * ((m : ℝ) - α)) *
            (b * y * Real.regularizedKummerM a (a - (m : ℝ)) (-b * y) -
              Real.regularizedKummerM (a - 1) (a - (m : ℝ) - 1) (-b * y)))) := by ring

private lemma hasDerivAt_gpcLongTerm_asymptote {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    HasDerivAt
      (fun w : ℝ ↦
        b ^ a / Real.Gamma a * Real.exp (-b * w) * w ^ (a - 1) -
          Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
            w ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * w))
      (b ^ a * t ^ (a - 2) *
        ((a - b * t - 1) / Real.Gamma a * Real.exp (-b * t) +
          Real.pi * α / Real.sin (Real.pi * α) * (β / t) ^ α / Real.Gamma (α + 1) *
            ((α + 1) * Real.regularizedKummerM a (a - α) (-b * t) -
              a * Real.regularizedKummerM (a + 1) (a - α) (-b * t)))) t := by
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hd_exp : HasDerivAt (fun w : ℝ ↦ Real.exp (-b * w)) (Real.exp (-b * t) * (-b)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-b)).exp
  have hd_pow1 : HasDerivAt (fun w : ℝ ↦ w ^ (a - 1)) ((a - 1) * t ^ (a - 1 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd_gamma : HasDerivAt
      (fun w : ℝ ↦ b ^ a / Real.Gamma a * Real.exp (-b * w) * w ^ (a - 1))
      (b ^ a * t ^ (a - 2) * ((a - b * t - 1) / Real.Gamma a * Real.exp (-b * t))) t := by
    refine ((hd_exp.const_mul (b ^ a / Real.Gamma a)).mul hd_pow1).congr_deriv ?_
    have ht1 : t ^ (a - 1) = t ^ (a - 2) * t := by
      conv_lhs => rw [show a - 1 = (a - 2) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
    rw [show a - 1 - 1 = a - 2 by ring, ht1]
    field_simp [hGa_ne]
    ring
  have hd_kum_base := Real.hasDerivAt_rpow_sub_one_mul_regularizedKummerM a (a - α) b ht
  have hd_kum : HasDerivAt
      (fun w : ℝ ↦
        Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
          w ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * w))
      (-(b ^ a * t ^ (a - 2) *
        (Real.pi * α / Real.sin (Real.pi * α) * (β / t) ^ α / Real.Gamma (α + 1) *
          ((α + 1) * Real.regularizedKummerM a (a - α) (-b * t) -
            a * Real.regularizedKummerM (a + 1) (a - α) (-b * t))))) t := by
    have heq_fn : (fun w : ℝ ↦
        Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
          w ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * w)) =
        fun w : ℝ ↦ (Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α)) *
          (w ^ ((a - α) - 1) * Real.regularizedKummerM a (a - α) (-b * w)) := by
      ext w
      ring
    rw [heq_fn]
    refine (hd_kum_base.const_mul _).congr_deriv ?_
    have hrec1 := Real.mul_regularizedKummerM_add_one (a - 1) (a - α - 1) (-b * t)
    rw [sub_add_cancel, sub_add_cancel] at hrec1
    have hrec2 := Real.sub_mul_regularizedKummerM_add_mul a (a - α) (-b * t)
    have hcoeff : (a - α) - a - 1 = -(α + 1) := by ring
    rw [hcoeff] at hrec2
    have hbracket :
        Real.regularizedKummerM (a - 1) (a - α - 1) (-b * t) -
            b * t * Real.regularizedKummerM a (a - α) (-b * t) =
          a * Real.regularizedKummerM (a + 1) (a - α) (-b * t) -
            (α + 1) * Real.regularizedKummerM a (a - α) (-b * t) := by
      linarith
    have hGα1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα.ne'
    have hβt : (β / t) ^ α = β ^ α * t ^ (-α) := by
      rw [Real.div_rpow hβ.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    have htpow : t ^ (a - 2) * t ^ (-α) = t ^ ((a - α) - 2) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    rw [hbracket, hGα1, hβt, ← htpow]
    field_simp [hα.ne', hGα_ne]
    ring
  refine (hd_gamma.sub hd_kum).congr_deriv ?_
  ring

/-- Termwise differentiability and `HasDerivAt` formula for `gammaParetoConv a b α β` on `(β, ∞)`
in terms of the regularized long-time derivative series, valid for all `0 < a` (including
`a ∈ ℕ_{≥ 1}`), `0 < b`, `0 < α` (`α ∉ ℕ`), and `0 < β < t`. -/
theorem hasDerivAt_gammaParetoConv_longSeries_regularized {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β < t) :
    HasDerivAt (gammaParetoConv a b α β)
      (b ^ a * t ^ (a - 2) *
        ((a - b * t - 1) / Real.Gamma a * Real.exp (-b * t) +
          Real.pi * α / Real.sin (Real.pi * α) * (β / t) ^ α / Real.Gamma (α + 1) *
            ((α + 1) * Real.regularizedKummerM a (a - α) (-b * t) -
              a * Real.regularizedKummerM (a + 1) (a - α) (-b * t)) +
          α * ∑' k : ℕ,
            (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              (b * t * Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t) -
                Real.regularizedKummerM (a - 1) (a - (k + 1 : ℕ) - 1) (-b * t)))) t := by
  have ht_pos : 0 < t := hβ.trans ht
  have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGa1_pos : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_abs_nat_sub_deriv hα_int
  let r : ℝ := (t - β) / 2
  have hr_pos : 0 < r := half_pos (sub_pos.mpr ht)
  let r₁ : ℝ := t - r
  let r₂ : ℝ := t + r
  have hr₁_gt : β < r₁ := by dsimp only [r₁, r]; linarith
  have hr₁_pos : 0 < r₁ := hβ.trans hr₁_gt
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    Real.exists_abs_regularizedKummerM_neg_le_rpow ha (U := b * r₂) (by positivity)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := Real.exists_abs_regularizedKummerM_neg_le_rpow
    (by positivity : 0 < a + 1) (U := b * r₂) (by positivity)
  let q : ℝ := β / r₁
  have hq_nn : 0 ≤ q := div_nonneg hβ.le hr₁_pos.le
  have hq_lt : q < 1 := (div_lt_one hr₁_pos).mpr hr₁_gt
  let K_t : ℝ := max (r₁ ^ (a - 2)) (r₂ ^ (a - 2))
  have hKt_pos : 0 < K_t := lt_of_lt_of_le (Real.rpow_pos_of_pos hr₁_pos (a - 2)) (le_max_left _ _)
  let M : ℝ := b ^ a * K_t * |α| / δ * (C₀ / Real.Gamma a + a * C₁ / Real.Gamma (a + 1))
  let u_maj : ℕ → ℝ := fun k ↦ M * (((k + 2 : ℕ) : ℝ) * q ^ (k + 1))
  have hu_maj_sum : Summable u_maj := by
    have hgeom : Summable fun k : ℕ ↦ ((k : ℝ) + 2) * q ^ (k + 1) := by
      have h1 : Summable fun k : ℕ ↦ ((k : ℝ) * q ^ k) * q := by
        have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq_nn]
        simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm).mul_right q
      have h2 : Summable fun k : ℕ ↦ (2 * q) * q ^ k :=
        (summable_geometric_of_lt_one hq_nn hq_lt).mul_left (2 * q)
      refine (h1.add h2).congr fun k ↦ ?_
      rw [pow_succ]
      ring
    exact (hgeom.mul_left M).congr fun k ↦ by dsimp only [u_maj]; push_cast; ring
  have hd_term : ∀ k : ℕ, ∀ y ∈ Metric.ball t r,
      HasDerivAt (fun w : ℝ ↦ gpcLongTermReg a b α β w (k + 1))
        (gpcDerivLongTermReg a b α β y (k + 1)) y := by
    intro k y hy
    have hy_gt : β < y := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      dsimp only [r] at hy
      linarith
    exact hasDerivAt_gpcLongTermReg_succ (hβ.trans hy_gt) k
  have hbound : ∀ k : ℕ, ∀ y ∈ Metric.ball t r,
      ‖gpcDerivLongTermReg a b α β y (k + 1)‖ ≤ u_maj k := by
    intro k y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hy_r₁ : r₁ ≤ y := by dsimp only [r₁]; linarith
    have hy_r₂ : y ≤ r₂ := by dsimp only [r₂]; linarith
    have hy_pos : 0 < y := hr₁_pos.trans_le hy_r₁
    have hy_pow : y ^ (a - 2) ≤ K_t := by
      rcases le_or_gt 0 (a - 2) with hp | hp
      · exact (Real.rpow_le_rpow hy_pos.le hy_r₂ hp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hr₁_pos hy_r₁ hp.le).trans (le_max_left _ _)
    have hratio_le : β / y ≤ q := div_le_div_of_nonneg_left hβ.le hr₁_pos hy_r₁
    have hby_mem : b * y ∈ Icc (0 : ℝ) (b * r₂) :=
      ⟨mul_nonneg hb.le hy_pos.le, mul_le_mul_of_nonneg_left hy_r₂ hb.le⟩
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hk2_ge1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (k + 1)
    have hd0 : 0 ≤ min a (1 / 2) := (lt_min ha (by norm_num)).le
    have hkd_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ min a (1 / 2) :=
      Real.one_le_rpow hk1_ge1 hd0
    have hkd2_ge1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ min (a + 1) (1 / 2) :=
      Real.one_le_rpow hk2_ge1 (lt_min (by positivity) (by norm_num)).le
    have hK0_bound :
        |Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-b * y)| / (((k + 1)! : ℝ)) ≤
          C₀ / Real.Gamma a := by
      have hraw := hC₀ (k + 1) (Nat.le_add_left 1 k) (b * y) hby_mem
      rw [show -(b * y) = -b * y by ring, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_pos hGa_pos,
        abs_of_pos (by positivity : 0 < ((k + 1)! : ℝ)), div_mul_eq_mul_div] at hraw
      have hdiv :
          Real.Gamma a * |Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-b * y)| /
              (((k + 1)! : ℝ)) ≤ C₀ :=
        hraw.trans (div_le_self hC₀_pos.le hkd_ge1)
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 1)! : ℝ))).mp hdiv
      rw [div_le_div_iff₀ (by positivity) hGa_pos]
      linarith
    have hK1_bound :
        |Real.regularizedKummerM (a + 1) (a - ((k + 1 : ℕ) : ℝ)) (-b * y)| / (((k + 1)! : ℝ)) ≤
          ((k + 2 : ℕ) : ℝ) * (C₁ / Real.Gamma (a + 1)) := by
      have hshift : a + 1 - ((k + 2 : ℕ) : ℝ) = a - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hraw := hC₁ (k + 2) (Nat.le_add_left 1 (k + 1)) (b * y) hby_mem
      rw [show -(b * y) = -b * y by ring, hshift, abs_mul, abs_div, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, abs_of_pos hGa1_pos,
        abs_of_pos (by positivity : 0 < ((k + 2)! : ℝ)), div_mul_eq_mul_div] at hraw
      have hdiv :
          Real.Gamma (a + 1) *
              |Real.regularizedKummerM (a + 1) (a - ((k + 1 : ℕ) : ℝ)) (-b * y)| /
              (((k + 2)! : ℝ)) ≤ C₁ :=
        hraw.trans (div_le_self hC₁_pos.le hkd2_ge1)
      have hfact : (((k + 2)! : ℝ)) = ((k + 2 : ℕ) : ℝ) * ((k + 1)! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfact] at hdiv
      have hmul := (div_le_iff₀ (by positivity :
        (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * ((k + 1)! : ℝ))).mp hdiv
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hGa1_pos]
      nlinarith
    have hbr := regularizedKummerM_deriv_bracket_eq a (k + 1) (b * y)
    have hbr_bound :
        |b * y * Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-b * y) -
            Real.regularizedKummerM (a - 1) (a - ((k + 1 : ℕ) : ℝ) - 1) (-b * y)| /
          (((k + 1)! : ℝ)) ≤
        ((k + 2 : ℕ) : ℝ) * (C₀ / Real.Gamma a + a * C₁ / Real.Gamma (a + 1)) := by
      rw [show -b * y = -(b * y) by ring, hbr]
      have htri :
          |((k + 1 : ℕ) + 1 : ℝ) * Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-(b * y)) -
              a * Real.regularizedKummerM (a + 1) (a - ((k + 1 : ℕ) : ℝ)) (-(b * y))| ≤
            ((k + 2 : ℕ) : ℝ) * |Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-(b * y))| +
              a * |Real.regularizedKummerM (a + 1) (a - ((k + 1 : ℕ) : ℝ)) (-(b * y))| := by
        have hk2_eq : ((k + 1 : ℕ) + 1 : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hk2_eq]
        calc |((k + 2 : ℕ) : ℝ) *
                  Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-(b * y)) -
                a * Real.regularizedKummerM (a + 1) (a - ((k + 1 : ℕ) : ℝ)) (-(b * y))|
            ≤ |((k + 2 : ℕ) : ℝ) *
                  Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-(b * y))| +
                |a * Real.regularizedKummerM (a + 1) (a - ((k + 1 : ℕ) : ℝ)) (-(b * y))| :=
              abs_sub _ _
          _ = ((k + 2 : ℕ) : ℝ) *
                  |Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-(b * y))| +
                a * |Real.regularizedKummerM (a + 1) (a - ((k + 1 : ℕ) : ℝ)) (-(b * y))| := by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ)),
                abs_of_pos ha]
      rw [show -(b * y) = -b * y by ring] at htri ⊢
      calc |((k + 1 : ℕ) + 1 : ℝ) * Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-b * y) -
              a * Real.regularizedKummerM (a + 1) (a - ((k + 1 : ℕ) : ℝ)) (-b * y)| /
            (((k + 1)! : ℝ))
          ≤ (((k + 2 : ℕ) : ℝ) * |Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-b * y)| +
              a * |Real.regularizedKummerM (a + 1) (a - ((k + 1 : ℕ) : ℝ)) (-b * y)|) /
            (((k + 1)! : ℝ)) :=
              div_le_div_of_nonneg_right htri (by positivity)
        _ = ((k + 2 : ℕ) : ℝ) *
              (|Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-b * y)| / (((k + 1)! : ℝ))) +
            a * (|Real.regularizedKummerM (a + 1) (a - ((k + 1 : ℕ) : ℝ)) (-b * y)| /
              (((k + 1)! : ℝ))) := by
              ring
        _ ≤ ((k + 2 : ℕ) : ℝ) * (C₀ / Real.Gamma a) +
              a * (((k + 2 : ℕ) : ℝ) * (C₁ / Real.Gamma (a + 1))) := by
              gcongr
        _ = ((k + 2 : ℕ) : ℝ) * (C₀ / Real.Gamma a + a * C₁ / Real.Gamma (a + 1)) := by ring
    have hk1_α : δ ≤ |((k + 1 : ℕ) : ℝ) - α| := hδ (k + 1)
    rw [Real.norm_eq_abs, gpcDerivLongTermReg_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_div,
      abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hb a), abs_of_pos (Real.rpow_pos_of_pos hy_pos (a - 2)),
      abs_of_pos (div_pos hβ hy_pos), abs_of_pos (by positivity : 0 < ((k + 1)! : ℝ))]
    dsimp only [u_maj, M]
    have hrearr :
        b ^ a * y ^ (a - 2) *
            (|α| * ((β / y) ^ (k + 1) / (((k + 1)! : ℝ) * |((k + 1 : ℕ) : ℝ) - α|) *
              |b * y * Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-b * y) -
                Real.regularizedKummerM (a - 1) (a - ((k + 1 : ℕ) : ℝ) - 1) (-b * y)|)) =
          (b ^ a * y ^ (a - 2) * |α| / |((k + 1 : ℕ) : ℝ) - α|) *
            ((β / y) ^ (k + 1) *
              (|b * y * Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-b * y) -
                  Real.regularizedKummerM (a - 1) (a - ((k + 1 : ℕ) : ℝ) - 1) (-b * y)| /
                (((k + 1)! : ℝ)))) := by ring
    rw [hrearr]
    calc (b ^ a * y ^ (a - 2) * |α| / |((k + 1 : ℕ) : ℝ) - α|) *
          ((β / y) ^ (k + 1) *
            (|b * y * Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-b * y) -
                Real.regularizedKummerM (a - 1) (a - ((k + 1 : ℕ) : ℝ) - 1) (-b * y)| /
              (((k + 1)! : ℝ))))
        ≤ (b ^ a * K_t * |α| / δ) *
            (q ^ (k + 1) *
              (((k + 2 : ℕ) : ℝ) * (C₀ / Real.Gamma a + a * C₁ / Real.Gamma (a + 1)))) := by
          refine mul_le_mul
            (div_le_div₀ (by positivity) (by gcongr) hδ_pos hk1_α)
            (mul_le_mul (pow_le_pow_left₀ (div_nonneg hβ.le hy_pos.le) hratio_le (k + 1))
              hbr_bound (by positivity) (pow_nonneg hq_nn (k + 1)))
            (by positivity) (by positivity)
      _ = b ^ a * K_t * |α| / δ * (C₀ / Real.Gamma a + a * C₁ / Real.Gamma (a + 1)) *
            (((k + 2 : ℕ) : ℝ) * q ^ (k + 1)) := by ring
  have hsum_t : Summable fun k : ℕ ↦ gpcLongTermReg a b α β t (k + 1) :=
    (summable_norm_gpcLongTermReg ha hb.le hα_int hβ ht.le).of_norm
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu_maj_sum Metric.isOpen_ball
    (convex_ball t r).isPreconnected hd_term hbound (Metric.mem_ball_self hr_pos) hsum_t
    (Metric.mem_ball_self hr_pos)
  have hd_asymp := hasDerivAt_gpcLongTerm_asymptote ha hb hα hβ ht_pos
  have hev_gpc :
      gammaParetoConv a b α β =ᶠ[𝓝 t]
        (fun w : ℝ ↦ ∑' k : ℕ, gpcLongTermReg a b α β w (k + 1)) +
          fun w : ℝ ↦
            b ^ a / Real.Gamma a * Real.exp (-b * w) * w ^ (a - 1) -
              Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
                w ^ (a - α - 1) * Real.regularizedKummerM a (a - α) (-b * w) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with w hw
    rw [gammaParetoConv_eq_longSeries_regularized ha hb hα hα_int hβ w,
      unitStep_of_nonneg (sub_nonneg.mpr hw.le), one_mul]
    have htsum : -(α * b ^ a) * w ^ (a - 1) *
          ∑' k : ℕ, (β / w) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
            (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
            Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * w) =
        ∑' k : ℕ, gpcLongTermReg a b α β w (k + 1) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ (gpcLongTermReg_def a b α β w (k + 1)).symm
    dsimp only [Pi.add_apply]
    rw [← htsum]
    ring
  refine ((hd_tsum.add hd_asymp).congr_of_eventuallyEq hev_gpc).congr_deriv ?_
  have htsum_factor :
      (∑' k : ℕ, gpcDerivLongTermReg a b α β t (k + 1)) =
        b ^ a * t ^ (a - 2) *
          (α * ∑' k : ℕ,
            (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              (b * t * Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t) -
                Real.regularizedKummerM (a - 1) (a - (k + 1 : ℕ) - 1) (-b * t))) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by dsimp only [gpcDerivLongTermReg]
  rw [htsum_factor]
  ring

/-- **Long-time accelerated series for `deriv (gammaParetoConv a b α β)` (regularized form)**:
for `0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`), and `0 < β < t`, `deriv (gammaParetoConv a b α β) t`
equals the regularized Kummer `₁F̃₁` long-time derivative series, holding unconditionally across
positive integer shapes `a ∈ ℕ_{≥ 1}`. -/
theorem deriv_gammaParetoConv_eq_longSeries_regularized {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β < t) :
    deriv (gammaParetoConv a b α β) t =
      b ^ a * t ^ (a - 2) *
        ((a - b * t - 1) / Real.Gamma a * Real.exp (-b * t) +
          Real.pi * α / Real.sin (Real.pi * α) * (β / t) ^ α / Real.Gamma (α + 1) *
            ((α + 1) * Real.regularizedKummerM a (a - α) (-b * t) -
              a * Real.regularizedKummerM (a + 1) (a - α) (-b * t)) +
          α * ∑' k : ℕ,
            (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              (b * t * Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t) -
                Real.regularizedKummerM (a - 1) (a - (k + 1 : ℕ) - 1) (-b * t))) :=
  (hasDerivAt_gammaParetoConv_longSeries_regularized ha hb hα hα_int hβ ht).deriv

/-- **Literal unregularized long-time accelerated series for `deriv (gammaParetoConv a b α β)`**:
valid on `(β, ∞)` when `0 < a` avoids positive integers (`∀ m : ℕ, a ≠ m + 1`), `0 < b`,
`0 < α` (`α ∉ ℕ`), and `0 < β`. -/
theorem deriv_gammaParetoConv_eq_longSeries {a b α β t : ℝ}
    (ha : 0 < a) (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (hb : 0 < b)
    (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (ht : β < t) :
    deriv (gammaParetoConv a b α β) t =
      b ^ a * t ^ (a - 2) *
        ((a - b * t - 1) / Real.Gamma a * Real.exp (-b * t) +
          Real.pi * α / Real.sin (Real.pi * α) * (β / t) ^ α / Real.Gamma (α + 1) *
            ((α + 1) * Real.regularizedKummerM a (a - α) (-b * t) -
              a * Real.regularizedKummerM (a + 1) (a - α) (-b * t)) +
          α / Real.Gamma a * ∑' k : ℕ,
            (ascPochhammer ℝ (k + 1)).eval (1 - a) * (β / t) ^ (k + 1) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              (b * t * Real.kummerM a (a - (k + 1 : ℕ)) (-b * t) -
                (a - (k + 1 : ℕ) - 1) *
                  Real.kummerM (a - 1) (a - (k + 1 : ℕ) - 1) (-b * t))) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [deriv_gammaParetoConv_eq_longSeries_regularized ha hb hα hα_int hβ ht]
  congr 2
  have htsum :
      (∑' k : ℕ,
        (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
          (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
          (b * t * Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t) -
            Real.regularizedKummerM (a - 1) (a - (k + 1 : ℕ) - 1) (-b * t))) =
      (Real.Gamma a)⁻¹ *
        (∑' k : ℕ,
          (ascPochhammer ℝ (k + 1)).eval (1 - a) * (β / t) ^ (k + 1) /
            (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
            (b * t * Real.kummerM a (a - (k + 1 : ℕ)) (-b * t) -
              (a - (k + 1 : ℕ) - 1) *
                Real.kummerM (a - 1) (a - (k + 1 : ℕ) - 1) (-b * t))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hak1_ne : a - ((k + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
      simpa using sub_nat_sub_one_ne_zero_deriv ha ha_int (k + 1) 0
    have hGamma_step : Real.Gamma (a - ((k + 1 : ℕ) : ℝ)) =
        (a - ((k + 1 : ℕ) : ℝ) - 1) * Real.Gamma (a - ((k + 1 : ℕ) : ℝ) - 1) := by
      conv_lhs =>
        rw [show a - ((k + 1 : ℕ) : ℝ) = (a - ((k + 1 : ℕ) : ℝ) - 1) + 1 by ring,
          Real.Gamma_add_one hak1_ne]
    have hpoch := neg_one_pow_mul_gamma_eq_deriv ha ha_int (k + 1)
    have h1 : (-1 : ℝ) ^ (k + 1) =
        (ascPochhammer ℝ (k + 1)).eval (1 - a) * Real.Gamma (a - ((k + 1 : ℕ) : ℝ)) /
          Real.Gamma a :=
      eq_div_of_mul_eq hGa_ne hpoch
    have hkum1 := Real.kummerM_eq_Gamma_mul_regularizedKummerM a
      (sub_nat_ne_zero_deriv ha ha_int (k + 1)) (-b * t)
    have hkum2 := Real.kummerM_eq_Gamma_mul_regularizedKummerM (a - 1)
      (sub_nat_sub_one_ne_zero_deriv ha ha_int (k + 1)) (-b * t)
    rw [hkum1, hkum2, h1, hGamma_step]
    set G1 := Real.Gamma (a - ((k + 1 : ℕ) : ℝ) - 1)
    set K1 := Real.regularizedKummerM a (a - ((k + 1 : ℕ) : ℝ)) (-b * t)
    set K2 := Real.regularizedKummerM (a - 1) (a - ((k + 1 : ℕ) : ℝ) - 1) (-b * t)
    field_simp [hGa_ne]
  rw [htsum]
  ring

/-- **Source erratum disproof at unit shape `a = 1` for the long-time derivative**: for `a = 1`,
`0 < α < 1`, and `β < t`, every `k ≥ 1` rising factorial `(1 - 1)_k` vanishes, so for any real
sequence `F : ℕ → ℝ` substituting `F k` for the unregularized Kummer bracket annihilates the
entire infinite sum and fails to equal `deriv (gammaParetoConv 1 b α β) t`. -/
theorem deriv_gammaParetoConv_one_ne_unregularized_longSeries {b α β t : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ht : β < t) (F : ℕ → ℝ) :
    deriv (gammaParetoConv 1 b α β) t ≠
      b ^ (1 : ℝ) * t ^ ((1 : ℝ) - 2) *
        (((1 : ℝ) - b * t - 1) / Real.Gamma 1 * Real.exp (-b * t) +
          Real.pi * α / Real.sin (Real.pi * α) * (β / t) ^ α / Real.Gamma (α + 1) *
            ((α + 1) * Real.regularizedKummerM 1 ((1 : ℝ) - α) (-b * t) -
              1 * Real.regularizedKummerM (1 + 1) ((1 : ℝ) - α) (-b * t)) +
          α / Real.Gamma 1 * ∑' k : ℕ,
            (ascPochhammer ℝ (k + 1)).eval (1 - (1 : ℝ)) * (β / t) ^ (k + 1) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) * F k) := by
  have ht_pos : 0 < t := hβ.trans ht
  have hα_int : ∀ m : ℕ, α ≠ m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using hα0.ne'
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      linarith
  have hzero_sum :
      (∑' k : ℕ,
        (ascPochhammer ℝ (k + 1)).eval (1 - (1 : ℝ)) * (β / t) ^ (k + 1) /
          (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) * F k) = 0 := by
    have hterm0 : ∀ k : ℕ,
        (ascPochhammer ℝ (k + 1)).eval (1 - (1 : ℝ)) * (β / t) ^ (k + 1) /
          (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) * F k = 0 := by
      intro k
      rw [sub_self, ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero k)]
      simp
    simp only [hterm0, tsum_zero]
  rw [deriv_gammaParetoConv_eq_longSeries_regularized zero_lt_one hb hα0 hα_int hβ ht,
    hzero_sum, mul_zero, add_zero]
  have hsum_reg : Summable fun k : ℕ ↦
      (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
        (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
        (b * t * Real.regularizedKummerM 1 (1 - ((k + 1 : ℕ) : ℝ)) (-b * t) -
          Real.regularizedKummerM (1 - 1) (1 - ((k + 1 : ℕ) : ℝ) - 1) (-b * t)) := by
    have hbase := (summable_norm_gpcLongTermReg zero_lt_one hb.le hα_int hβ ht.le).of_norm
    have hcongr :
        (fun k : ℕ ↦
          (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
            (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
            (b * t * Real.regularizedKummerM 1 (1 - ((k + 1 : ℕ) : ℝ)) (-b * t) -
              Real.regularizedKummerM (1 - 1) (1 - ((k + 1 : ℕ) : ℝ) - 1) (-b * t))) =
        fun k : ℕ ↦
          (-b * t / (α * b ^ (1 : ℝ) * t ^ ((1 : ℝ) - 1))) *
            gpcLongTermReg 1 b α β t (k + 1) := by
      ext k
      have hpole : Real.regularizedKummerM (1 - 1) (1 - ((k + 1 : ℕ) : ℝ) - 1) (-b * t) = 0 := by
        rw [sub_self, show (1 : ℝ) - ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ) by ring]
        exact regularizedKummerM_zero_neg_natCast k (-b * t)
      rw [hpole, sub_zero, gpcLongTermReg_def]
      have hpref_ne : α * b ^ (1 : ℝ) * t ^ ((1 : ℝ) - 1) ≠ 0 := by
        have := Real.rpow_pos_of_pos ht_pos ((1 : ℝ) - 1)
        positivity
      field_simp [hpref_ne]
    rw [hcongr]
    exact hbase.mul_left _
  have hterm_pos : ∀ k : ℕ, 0 <
      (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
        (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
        (b * t * Real.regularizedKummerM 1 (1 - ((k + 1 : ℕ) : ℝ)) (-b * t) -
          Real.regularizedKummerM (1 - 1) (1 - ((k + 1 : ℕ) : ℝ) - 1) (-b * t)) := by
    intro k
    have hpole : Real.regularizedKummerM (1 - 1) (1 - ((k + 1 : ℕ) : ℝ) - 1) (-b * t) = 0 := by
      rw [sub_self, show (1 : ℝ) - ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ) by ring]
      exact regularizedKummerM_zero_neg_natCast k (-b * t)
    rw [hpole, sub_zero]
    have hk1_sub : 0 < ((k + 1 : ℕ) : ℝ) - α := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hkum_pos : 0 < (-1 : ℝ) ^ (k + 1) *
        Real.regularizedKummerM 1 (1 - ((k + 1 : ℕ) : ℝ)) (-b * t) := by
      have h := regularizedKummerM_one_neg_nat_pos_deriv (k + 1) (mul_pos hb ht_pos)
      rwa [show -(b * t) = -b * t by ring] at h
    have hrew :
        (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
            (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
            (b * t * Real.regularizedKummerM 1 (1 - ((k + 1 : ℕ) : ℝ)) (-b * t)) =
          (β / t) ^ (k + 1) * (b * t) / (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
            ((-1 : ℝ) ^ (k + 1) *
              Real.regularizedKummerM 1 (1 - ((k + 1 : ℕ) : ℝ)) (-b * t)) := by ring
    rw [hrew]
    have hβt_pos : 0 < β / t := div_pos hβ ht_pos
    positivity
  have hsum_pos : 0 <
      ∑' k : ℕ,
        (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
          (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
          (b * t * Real.regularizedKummerM 1 (1 - ((k + 1 : ℕ) : ℝ)) (-b * t) -
            Real.regularizedKummerM (1 - 1) (1 - ((k + 1 : ℕ) : ℝ) - 1) (-b * t)) :=
    hsum_reg.tsum_pos (fun k ↦ (hterm_pos k).le) 0 (hterm_pos 0)
  have hpref_pos : 0 < b ^ (1 : ℝ) * t ^ ((1 : ℝ) - 2) := by
    have := Real.rpow_pos_of_pos ht_pos ((1 : ℝ) - 2)
    positivity
  intro heq
  have hcancel := mul_left_cancel₀ hpref_pos.ne' heq
  linarith [mul_pos hα0 hsum_pos]

/-! ### 2. Combined Short- and Long-Time Evaluation for Integrals and Derivative -/

/-- Combined short- and long-time evaluation for the GPC cumulative distribution `gammaParetoCDF`
at the transition cutoff `4 * β`. -/
def gpcCDFCombined (a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else if t < 4 * β then
    (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α) *
      ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ)) *
        Real.meromorphicIncompleteBeta (1 + a + n) (-α) (1 - β / t)
  else
    (∑' k : ℕ, gpcCDFLongTermReg a b α β t (k + 1)) +
      (1 - Real.regularizedUpperGamma a (b * t) -
        Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
          t ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * t))

/-- Defining formula for `gpcCDFCombined`. -/
theorem gpcCDFCombined_def (a b α β t : ℝ) :
    gpcCDFCombined a b α β t =
      if t ≤ β then 0
      else if t < 4 * β then
        (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α) *
          ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (n ! : ℝ)) *
            Real.meromorphicIncompleteBeta (1 + a + n) (-α) (1 - β / t)
      else
        (∑' k : ℕ, gpcCDFLongTermReg a b α β t (k + 1)) +
          (1 - Real.regularizedUpperGamma a (b * t) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α) * Real.regularizedKummerM a (a - α + 1) (-b * t)) := by
  rfl

@[simp, grind =]
theorem gpcCDFCombined_of_le (a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcCDFCombined a b α β t = 0 := by
  rw [gpcCDFCombined_def, ite_eq_left ht]

/-- Exactness of `gpcCDFCombined` across all `t : ℝ` for `0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`),
and `0 < β`. -/
theorem gpcCDFCombined_eq_gammaParetoCDF {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gpcCDFCombined a b α β t = gammaParetoCDF a b α β t := by
  rw [gpcCDFCombined_def]
  split_ifs with htβ htc
  · exact (gammaParetoCDF_eq_zero_of_le a b α hβ.le htβ).symm
  · have ht : β < t := lt_of_not_ge htβ
    rw [gammaParetoCDF_eq_shortSeries ha hb hα hβ t,
      unitStep_of_nonneg (sub_nonneg.mpr ht.le), one_mul]
  · rw [gammaParetoCDF_eq_longSeries_regularized ha hb hα hα_int hβ t,
      unitStep_of_nonneg (sub_nonneg.mpr (le_of_not_ge htβ)), one_mul]
    have htsum : (∑' k : ℕ, gpcCDFLongTermReg a b α β t (k + 1)) =
        -(α * b ^ a) * t ^ a *
          (∑' k : ℕ,
            (β / t) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) /
              (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
              Real.regularizedKummerM a (a - (k + 1 : ℕ) + 1) (-b * t)) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [gpcCDFLongTermReg_def]; ring
    rw [htsum]
    ring

/-- Combined short- and long-time evaluation for the GPC super-cumulative distribution
`gammaParetoSuperCDF` at the transition cutoff `4 * β`. -/
def gpcSuperCDFCombined (a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else if t < 4 * β then
    (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α + 1) *
      ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ)) *
        Real.meromorphicIncompleteBeta (2 + a + n) (-α) (1 - β / t)
  else
    (∑' k : ℕ, gpcSuperCDFLongTermReg a b α β t (k + 2)) +
      (t * Real.exp (-b * t) * (b * t) ^ a / Real.Gamma (a + 1) -
        α * β / (α - 1) * (1 - Real.regularizedUpperGamma a (b * t)) +
        (t - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * t)) -
        Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
          t ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * t))

/-- Defining formula for `gpcSuperCDFCombined`. -/
theorem gpcSuperCDFCombined_def (a b α β t : ℝ) :
    gpcSuperCDFCombined a b α β t =
      if t ≤ β then 0
      else if t < 4 * β then
        (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α + 1) *
          ∑' n : ℕ, (-b * t) ^ n / ((a + n) * (1 + a + n) * (n ! : ℝ)) *
            Real.meromorphicIncompleteBeta (2 + a + n) (-α) (1 - β / t)
      else
        (∑' k : ℕ, gpcSuperCDFLongTermReg a b α β t (k + 2)) +
          (t * Real.exp (-b * t) * (b * t) ^ a / Real.Gamma (a + 1) -
            α * β / (α - 1) * (1 - Real.regularizedUpperGamma a (b * t)) +
            (t - a / b) * (1 - Real.regularizedUpperGamma (a + 1) (b * t)) -
            Real.pi / Real.sin (Real.pi * α) * (b ^ a * β ^ α / Real.Gamma α) *
              t ^ (a - α + 1) * Real.regularizedKummerM a (a - α + 2) (-b * t)) := by
  rfl

@[simp, grind =]
theorem gpcSuperCDFCombined_of_le (a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcSuperCDFCombined a b α β t = 0 := by
  rw [gpcSuperCDFCombined_def, ite_eq_left ht]

/-- Exactness of `gpcSuperCDFCombined` across all `t : ℝ` for `0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`),
and `0 < β`. -/
theorem gpcSuperCDFCombined_eq_gammaParetoSuperCDF {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m) (hβ : 0 < β) (t : ℝ) :
    gpcSuperCDFCombined a b α β t = gammaParetoSuperCDF a b α β t := by
  rw [gpcSuperCDFCombined_def]
  split_ifs with htβ htc
  · exact (gammaParetoSuperCDF_eq_zero_of_le a b α hβ.le htβ).symm
  · have ht : β < t := lt_of_not_ge htβ
    rw [gammaParetoSuperCDF_eq_shortSeries ha hb hα hβ t,
      unitStep_of_nonneg (sub_nonneg.mpr ht.le), one_mul]
  · rw [gammaParetoSuperCDF_eq_longSeries_regularized ha hb hα hα_int hβ t,
      unitStep_of_nonneg (sub_nonneg.mpr (le_of_not_ge htβ)), one_mul]
    have htsum : (∑' k : ℕ, gpcSuperCDFLongTermReg a b α β t (k + 2)) =
        -(α * b ^ a * t ^ (a + 1)) *
          (∑' k : ℕ,
            (β / t) ^ (k + 2) * (-1 : ℝ) ^ (k + 2) /
              (((k + 2)! : ℝ) * (((k + 2 : ℕ) : ℝ) - α)) *
              Real.regularizedKummerM a (a - (k + 2 : ℕ) + 2) (-b * t)) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [gpcSuperCDFLongTermReg_def]; ring
    rw [htsum]
    ring

/-- Combined short- and long-time evaluation for the GPC density derivative `GPC'` at the
transition cutoff `4 * β`. -/
def gpcDerivCombined (a b α β t : ℝ) : ℝ :=
  if t ≤ β then 0
  else if t < 4 * β then
    (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 2) *
      ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) *
        Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / t)
  else
    b ^ a * t ^ (a - 2) *
      ((a - b * t - 1) / Real.Gamma a * Real.exp (-b * t) +
        Real.pi * α / Real.sin (Real.pi * α) * (β / t) ^ α / Real.Gamma (α + 1) *
          ((α + 1) * Real.regularizedKummerM a (a - α) (-b * t) -
            a * Real.regularizedKummerM (a + 1) (a - α) (-b * t)) +
        α * ∑' k : ℕ,
          (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
            (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
            (b * t * Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t) -
              Real.regularizedKummerM (a - 1) (a - (k + 1 : ℕ) - 1) (-b * t)))

/-- Defining formula for `gpcDerivCombined`. -/
theorem gpcDerivCombined_def (a b α β t : ℝ) :
    gpcDerivCombined a b α β t =
      if t ≤ β then 0
      else if t < 4 * β then
        (b ^ a * α * β ^ α / Real.Gamma a) * t ^ (a - α - 2) *
          ∑' n : ℕ, (-b * t) ^ n / (n ! : ℝ) *
            Real.scaledIncompleteBeta (a + n - 1) (-α) (1 - β / t)
      else
        b ^ a * t ^ (a - 2) *
          ((a - b * t - 1) / Real.Gamma a * Real.exp (-b * t) +
            Real.pi * α / Real.sin (Real.pi * α) * (β / t) ^ α / Real.Gamma (α + 1) *
              ((α + 1) * Real.regularizedKummerM a (a - α) (-b * t) -
                a * Real.regularizedKummerM (a + 1) (a - α) (-b * t)) +
            α * ∑' k : ℕ,
              (-1 : ℝ) ^ (k + 1) * (β / t) ^ (k + 1) /
                (((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) - α)) *
                (b * t * Real.regularizedKummerM a (a - (k + 1 : ℕ)) (-b * t) -
                  Real.regularizedKummerM (a - 1) (a - (k + 1 : ℕ) - 1) (-b * t))) := by
  rfl

@[simp, grind =]
theorem gpcDerivCombined_of_le (a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gpcDerivCombined a b α β t = 0 := by
  rw [gpcDerivCombined_def, ite_eq_left ht]

/-- On `(-∞, β)`, both `gpcDerivCombined a b α β t` and `deriv (gammaParetoConv a b α β) t` vanish.
-/
theorem gpcDerivCombined_eq_deriv_gammaParetoConv_of_lt (a b α : ℝ) {β t : ℝ} (ht : t < β) :
    gpcDerivCombined a b α β t = deriv (gammaParetoConv a b α β) t := by
  rw [gpcDerivCombined_of_le a b α ht.le]
  have hev : gammaParetoConv a b α β =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [eventually_lt_nhds ht] with u hu
    exact gammaParetoConv_eq_zero_of_le a b α hu.le
  rw [hev.deriv_eq, deriv_const]

/-- Exactness of `gpcDerivCombined` across all `t > β` for `0 < a`, `0 < b`, `0 < α` (`α ∉ ℕ`),
and `0 < β`. -/
theorem gpcDerivCombined_eq_deriv_gammaParetoConv {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα_int : ∀ m : ℕ, α ≠ m)
    (hβ : 0 < β) (ht : β < t) :
    gpcDerivCombined a b α β t = deriv (gammaParetoConv a b α β) t := by
  rw [gpcDerivCombined_def, ite_eq_right (not_le.mpr ht)]
  split_ifs with htc
  · exact (deriv_gammaParetoConv_eq_shortSeries_scaled ha hb hα hβ ht).symm
  · exact (deriv_gammaParetoConv_eq_longSeries_regularized ha hb hα hα_int hβ ht).symm

end Papers.arxiv_2109_04038

end
