module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Díaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105v2, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_10105.DiscreteFractionalCalculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discrete Mittag-Leffler Sequences

This module formalizes the first part of Section 4 (Eq. (4.1)) of
Abadias, Alvarez, and Díaz (`arXiv:2102.10105v2`, `main.tex`,
lines 610–677), defining the complex and real discrete Mittag-Leffler sequences and proving
Proposition 4.1 (Caputo fractional eigen-sequences) under standard Lean axioms.

## Main Declarations

* `Papers.«arxiv-2102.10105».discreteMittagLeffler` and
  `Papers.«arxiv-2102.10105».discreteMittagLefflerReal`: complex and real discrete Mittag-Leffler
  sequences `\mathcal{E}^h_{α,β}(λ, n)`.
* `Papers.«arxiv-2102.10105».discreteMittagLefflerSeq` and
  `Papers.«arxiv-2102.10105».discreteMittagLefflerRawSeq`: Proposition 4.1 Caputo eigen-sequences.
* `Papers.«arxiv-2102.10105».caputoFracDiff_discreteMittagLefflerSeq`: proof of Proposition 4.1.

## Formalization Notes

* In `main.tex:625` and Proposition 4.1 (`main.tex:638–651`), the factor `h` from `h^{α j + 1}` at
  `β = 1` is omitted for `h ≠ 1`: `h⁻¹ \mathcal{E}^h_{1,1}(λ, n) = h^{-n} (h⁻¹ - λ)^{-n}`, and
  the unit-initial Caputo eigen-sequence requires `h⁻¹ \mathcal{E}^h_{α,1}(λ, n)` for `n ≥ 1`
  (`erratum_mittagLeffler_one_one_missing_h`, `erratum_prop4_1_missing_inv_h`).
-/

public section

namespace Papers.arxiv_2102_10105

open Filter Topology
open scoped Real

/-! ### Discrete Mittag-Leffler Sequences (Eq. (4.1)) -/

/-- Complex discrete Mittag-Leffler sequence
`\mathcal{E}^h_{α,β}(λ, n) = ∑_{j=0}^∞ h^{α j + β} k^{α j + β}(n - 1) λ^j`. -/
noncomputable def discreteMittagLeffler (h α β : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  ∑' j : ℕ, ((h ^ (α * (j : ℝ) + β) : ℝ) : ℂ) *
    cesaroNumber (((α * (j : ℝ) + β : ℝ) : ℂ)) (n - 1) * lam ^ j

/-- Real discrete Mittag-Leffler sequence
`\mathcal{E}^h_{α,β}(λ, n) = ∑_{j=0}^∞ h^{α j + β} k^{α j + β}(n - 1) λ^j`. -/
noncomputable def discreteMittagLefflerReal (h α β lam : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, h ^ (α * (j : ℝ) + β) * cesaroNumberReal (α * (j : ℝ) + β) (n - 1) * lam ^ j

/-- Unapplied definitional equality for `discreteMittagLeffler`. -/
theorem discreteMittagLeffler_def (h α β : ℝ) (lam : ℂ) :
    discreteMittagLeffler h α β lam = fun n =>
      ∑' j : ℕ, ((h ^ (α * (j : ℝ) + β) : ℝ) : ℂ) *
        cesaroNumber (((α * (j : ℝ) + β : ℝ) : ℂ)) (n - 1) * lam ^ j := by rfl

/-- Evaluation formula for `discreteMittagLeffler`. -/
theorem discreteMittagLeffler_apply (h α β : ℝ) (lam : ℂ) (n : ℕ) :
    discreteMittagLeffler h α β lam n =
      ∑' j : ℕ, ((h ^ (α * (j : ℝ) + β) : ℝ) : ℂ) *
        cesaroNumber (((α * (j : ℝ) + β : ℝ) : ℂ)) (n - 1) * lam ^ j := by rfl

/-- Unapplied definitional equality for `discreteMittagLefflerReal`. -/
theorem discreteMittagLefflerReal_def (h α β lam : ℝ) :
    discreteMittagLefflerReal h α β lam = fun n => ∑' j : ℕ,
      h ^ (α * (j : ℝ) + β) * cesaroNumberReal (α * (j : ℝ) + β) (n - 1) * lam ^ j := by rfl

/-- Evaluation formula for `discreteMittagLefflerReal`. -/
theorem discreteMittagLefflerReal_apply (h α β lam : ℝ) (n : ℕ) :
    discreteMittagLefflerReal h α β lam n = ∑' j : ℕ,
      h ^ (α * (j : ℝ) + β) * cesaroNumberReal (α * (j : ℝ) + β) (n - 1) * lam ^ j := by rfl

/-- Casting `discreteMittagLefflerReal` to `ℂ` agrees with `discreteMittagLeffler`. -/
@[simp, norm_cast]
theorem ofReal_discreteMittagLeffler (h α β lam : ℝ) (n : ℕ) :
    (discreteMittagLefflerReal h α β lam n : ℂ) = discreteMittagLeffler h α β (lam : ℂ) n := by
  rw [discreteMittagLefflerReal_apply, discreteMittagLeffler_apply, Complex.ofReal_tsum]
  congr 1; ext j
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ofReal_cesaroNumber, Complex.ofReal_pow]

private lemma exists_abs_cesaroNumber_linear_le (α β : ℂ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ‖cesaroNumber (α * (j : ℂ) + β) m‖ ≤ C * ((j : ℝ) + 1) ^ m := by
  induction m with
  | zero => exact ⟨1, one_pos, fun j => by simp⟩
  | succ m ih =>
    obtain ⟨C, _, hC⟩ := ih
    refine ⟨(‖α‖ + ‖β‖ + (m : ℝ) + 1) * C, by positivity, fun j => ?_⟩
    rw [cesaroNumber_succ, norm_mul, norm_div, show ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]]
    have htri : ‖α * (j : ℂ) + β + (m : ℂ)‖ ≤ ‖α‖ * (j : ℝ) + ‖β‖ + (m : ℝ) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq
        (by rw [norm_mul, Complex.norm_natCast])) (Complex.norm_natCast m).le)
    have hdiv : ‖α * (j : ℂ) + β + (m : ℂ)‖ / ((m : ℝ) + 1) ≤
        (‖α‖ + ‖β‖ + (m : ℝ) + 1) * ((j : ℝ) + 1) :=
      (div_le_self (norm_nonneg _) (by linarith)).trans (htri.trans (by
        have := Nat.cast_nonneg (α := ℝ) j; nlinarith [norm_nonneg α, norm_nonneg β]))
    calc ‖α * (j : ℂ) + β + (m : ℂ)‖ / ((m : ℝ) + 1) * ‖cesaroNumber (α * (j : ℂ) + β) m‖
        ≤ ((‖α‖ + ‖β‖ + (m : ℝ) + 1) * ((j : ℝ) + 1)) * (C * ((j : ℝ) + 1) ^ m) := by
          gcongr; exact hC j
      _ = ((‖α‖ + ‖β‖ + (m : ℝ) + 1) * C) * ((j : ℝ) + 1) ^ (m + 1) := by rw [pow_succ]; ring

/-- Absolute summability of the series defining `discreteMittagLeffler h α β lam n` on the disk
`‖lam‖ < h ^ (-α)` (`main.tex:619–622`). -/
theorem summable_norm_discreteMittagLeffler_term {h : ℝ} (hh : 0 < h) (α β : ℝ) {lam : ℂ}
    (hlam : ‖lam‖ < h ^ (-α)) (n : ℕ) :
    Summable (fun j : ℕ => ‖((h ^ (α * (j : ℝ) + β) : ℝ) : ℂ) *
      cesaroNumber (((α * (j : ℝ) + β : ℝ) : ℂ)) (n - 1) * lam ^ j‖) := by
  obtain ⟨C, _, hC⟩ := exists_abs_cesaroNumber_linear_le (α : ℂ) (β : ℂ) (n - 1)
  set r : ℝ := h ^ α * ‖lam‖
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hα_pos : 0 < h ^ α := Real.rpow_pos_of_pos hh α
    calc h ^ α * ‖lam‖ < h ^ α * h ^ (-α) := by gcongr
      _ = 1 := by rw [← Real.rpow_add hh]; simp
  have hpoly : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (n - 1) * r ^ j) := by
    refine (summable_sum (s := Finset.range (n - 1 + 1)) fun k _ =>
      (summable_pow_mul_geometric_of_norm_lt_one k hr_norm).mul_left
        ((n - 1).choose k : ℝ)).congr fun j => ?_
    rw [add_pow]; simp_rw [one_pow, mul_one, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine (hpoly.mul_left (h ^ β * C)).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
  have hrpow : h ^ (α * (j : ℝ) + β) = h ^ β * (h ^ α) ^ j := by
    rw [add_comm, Real.rpow_add hh, Real.rpow_mul hh.le, Real.rpow_natCast]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hh.le _),
    norm_pow, hrpow]
  have hCj := hC j; push_cast at hCj ⊢
  calc h ^ β * (h ^ α) ^ j * ‖cesaroNumber ((α : ℂ) * (j : ℂ) + (β : ℂ)) (n - 1)‖ * ‖lam‖ ^ j
      ≤ h ^ β * (h ^ α) ^ j * (C * ((j : ℝ) + 1) ^ (n - 1)) * ‖lam‖ ^ j := by gcongr
    _ = (h ^ β * C) * (((j : ℝ) + 1) ^ (n - 1) * r ^ j) := by simp only [r, mul_pow]; ring

/-- Summability of `discreteMittagLeffler` terms for `0 < h` and `‖lam‖ < h ^ (-α)`. -/
theorem summable_discreteMittagLeffler_term {h : ℝ} (hh : 0 < h) (α β : ℝ) {lam : ℂ}
    (hlam : ‖lam‖ < h ^ (-α)) (n : ℕ) :
    Summable (fun j : ℕ => ((h ^ (α * (j : ℝ) + β) : ℝ) : ℂ) *
      cesaroNumber (((α * (j : ℝ) + β : ℝ) : ℂ)) (n - 1) * lam ^ j) :=
  (summable_norm_discreteMittagLeffler_term hh α β hlam n).of_norm

/-- `HasSum` expansion of `discreteMittagLeffler` for `0 < h` and `‖lam‖ < h ^ (-α)`. -/
theorem hasSum_discreteMittagLeffler {h : ℝ} (hh : 0 < h) (α β : ℝ) {lam : ℂ}
    (hlam : ‖lam‖ < h ^ (-α)) (n : ℕ) :
    HasSum (fun j : ℕ => ((h ^ (α * (j : ℝ) + β) : ℝ) : ℂ) *
      cesaroNumber (((α * (j : ℝ) + β : ℝ) : ℂ)) (n - 1) * lam ^ j)
      (discreteMittagLeffler h α β lam n) :=
  (summable_discreteMittagLeffler_term hh α β hlam n).hasSum

/-- Summability of `discreteMittagLefflerReal` terms for `0 < h` and `|lam| < h ^ (-α)`. -/
theorem summable_discreteMittagLefflerReal_term {h : ℝ} (hh : 0 < h) (α β : ℝ) {lam : ℝ}
    (hlam : |lam| < h ^ (-α)) (n : ℕ) :
    Summable (fun j : ℕ =>
      h ^ (α * (j : ℝ) + β) * cesaroNumberReal (α * (j : ℝ) + β) (n - 1) * lam ^ j) := by
  have hlam' : ‖(lam : ℂ)‖ < h ^ (-α) := by simpa [Complex.norm_real] using hlam
  refine Summable.of_norm ((summable_norm_discreteMittagLeffler_term hh α β hlam' n).congr
    fun j => ?_)
  rw [← Complex.ofReal_pow, ← ofReal_cesaroNumber, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.norm_real]

/-- Gamma-ratio series representation of `discreteMittagLeffler` (`Eq. (4.1)`, `main.tex:619`). -/
theorem discreteMittagLeffler_eq_gamma_tsum {h α β : ℝ} (hh : 0 < h) (hα : 0 < α) (hβ : 0 < β)
    (lam : ℂ) {n : ℕ} (_hn : 1 ≤ n) :
    discreteMittagLeffler h α β lam n =
      (((h ^ β / ((n - 1).factorial : ℝ)) : ℝ) : ℂ) *
        ∑' j : ℕ, (Complex.Gamma (((α * (j : ℝ) + β + ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ)) /
          Complex.Gamma (((α * (j : ℝ) + β : ℝ) : ℂ))) * (((h ^ α : ℝ) : ℂ) * lam) ^ j := by
  rw [discreteMittagLeffler_apply, ← tsum_mul_left]; congr 1; ext j
  have hpos : 0 < α * (j : ℝ) + β := by positivity
  have hrpow : h ^ (α * (j : ℝ) + β) = h ^ β * (h ^ α) ^ j := by
    rw [add_comm, Real.rpow_add hh, Real.rpow_mul hh.le, Real.rpow_natCast]
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← ofReal_cesaroNumber,
    cesaroNumberReal_eq_gamma_div hpos (n - 1), Real.Gamma_nat_eq_factorial (n - 1), hrpow,
    show ((n - 1 : ℕ) : ℝ) + (α * (j : ℝ) + β) = α * (j : ℝ) + β + ((n - 1 : ℕ) : ℝ) by ring]
  have hGne : (Real.Gamma (α * (j : ℝ) + β) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hpos).ne'
  have hfac_ne : (((n - 1).factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  push_cast; rw [mul_pow]; field_simp

/-- Evaluation of `discreteMittagLeffler` at `lam = 0`. -/
theorem discreteMittagLeffler_zero_lam (h α β : ℝ) (n : ℕ) :
    discreteMittagLeffler h α β 0 n = ((h ^ β * cesaroNumberReal β (n - 1) : ℝ) : ℂ) := by
  rw [discreteMittagLeffler_apply, tsum_eq_single 0]
  · simp [← ofReal_cesaroNumber]
  · intro j hj; simp [zero_pow hj]

/-- Evaluation `\mathcal{E}^h_{α,1}(0, n) = h` at `β = 1` and `lam = 0`. -/
theorem discreteMittagLeffler_one_zero_lam (h α : ℝ) (n : ℕ) :
    discreteMittagLeffler h α 1 0 n = (h : ℂ) := by
  rw [discreteMittagLeffler_zero_lam]; simp

/-- Closed form of `discreteMittagLeffler` at `(α, β) = (1, 1)` (`main.tex:625`, retaining the
factor `h` from `h^{j + 1} = h \cdot h^j`): for `0 < h`, `1 ≤ n`, and `‖lam‖ < h⁻¹`,
`\mathcal{E}^h_{1,1}(λ, n) = h^{-(n - 1)} (h⁻¹ - λ)^{-n}`. -/
theorem discreteMittagLeffler_one_one {h : ℝ} (hh : 0 < h) {lam : ℂ} (hlam : ‖lam‖ < h⁻¹)
    {n : ℕ} (hn : 1 ≤ n) :
    discreteMittagLeffler h 1 1 lam n = ((h : ℂ) ^ (n - 1))⁻¹ * (((h : ℂ)⁻¹ - lam) ^ n)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [discreteMittagLeffler_apply, Nat.succ_sub_one]
  have hnorm : ‖(h : ℂ) * lam‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact (mul_lt_mul_of_pos_left hlam hh).trans_eq (mul_inv_cancel₀ hh.ne')
  have hsum := (hasSum_cesaroNumber_mul_pow (α := ((m + 1 : ℕ) : ℂ)) hnorm).mul_left (h : ℂ)
  have hsymm : ∀ j : ℕ,
      cesaroNumber (((j : ℝ) + 1 : ℝ) : ℂ) m = cesaroNumber ((m + 1 : ℕ) : ℂ) j := fun j => by
    rw [cesaroNumber_def, cesaroNumber_def, Ring.multichoose_eq, Ring.multichoose_eq,
      show (((j : ℝ) + 1 : ℝ) : ℂ) + (m : ℂ) - 1 = ((j + m : ℕ) : ℂ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℂ) + (j : ℂ) - 1 = ((m + j : ℕ) : ℂ) by push_cast; ring,
      Ring.choose_natCast, Ring.choose_natCast, add_comm j m, Nat.choose_symm_add]
  have hterm : (fun j : ℕ => ((h ^ ((1 : ℝ) * (j : ℝ) + 1) : ℝ) : ℂ) *
      cesaroNumber (((1 : ℝ) * (j : ℝ) + 1 : ℝ) : ℂ) m * lam ^ j) =
      (fun j : ℕ => (h : ℂ) * (cesaroNumber ((m + 1 : ℕ) : ℂ) j * ((h : ℂ) * lam) ^ j)) := by
    ext j; rw [one_mul, Real.rpow_add hh, Real.rpow_one, Real.rpow_natCast, mul_comm (h ^ j),
      hsymm j]; push_cast; rw [mul_pow]; ring
  rw [hterm, hsum.tsum_eq, Complex.cpow_natCast,
    show 1 - (h : ℂ) * lam = (h : ℂ) * ((h : ℂ)⁻¹ - lam) by
      rw [mul_sub, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne')],
    mul_pow, pow_succ (h : ℂ) m]
  have : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp

/-- Normalized `(α, β) = (1, 1)` closed form (`main.tex:625`):
`h⁻¹ \mathcal{E}^h_{1,1}(λ, n) = h^{-n} (h⁻¹ - λ)^{-n}` for `0 < h`, `1 ≤ n`, `‖lam‖ < h⁻¹`. -/
theorem inv_mul_discreteMittagLeffler_one_one {h : ℝ} (hh : 0 < h) {lam : ℂ} (hlam : ‖lam‖ < h⁻¹)
    {n : ℕ} (hn : 1 ≤ n) :
    (h : ℂ)⁻¹ * discreteMittagLeffler h 1 1 lam n =
      ((h : ℂ) ^ n)⁻¹ * (((h : ℂ)⁻¹ - lam) ^ n)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [discreteMittagLeffler_one_one hh hlam hn, Nat.succ_sub_one, pow_succ (h : ℂ) m, mul_inv]
  ring

/-- Counterexample to the unnormalized `h ≠ 1` formula in `main.tex:625`: at `h = 2, λ = 0, n = 1`,
`\mathcal{E}^2_{1,1}(0, 1) = 2 ≠ 1 = 2⁻¹ (2⁻¹ - 0)⁻¹`. -/
theorem erratum_mittagLeffler_one_one_missing_h :
    (0 : ℝ) < 2 ∧ ‖(0 : ℂ)‖ < (2 : ℝ)⁻¹ ∧
      discreteMittagLeffler 2 1 1 0 1 ≠ ((2 : ℂ) ^ 1)⁻¹ * (((2 : ℂ)⁻¹ - 0) ^ 1)⁻¹ := by
  refine ⟨by norm_num, by norm_num, ?_⟩; rw [discreteMittagLeffler_one_zero_lam]; norm_num

/-! ### Proposition 4.1: Caputo Eigen-Sequence (`main.tex:638–677`) -/

/-- Normalized discrete Mittag-Leffler eigen-sequence `ε(0) = 1`,
`ε(n) = h⁻¹ \mathcal{E}^h_{α,1}(λ, n)` for `n ≥ 1` (`main.tex:640–650`, repaired for `h ≠ 1`). -/
noncomputable def discreteMittagLefflerSeq (h α : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 1 else (h : ℂ)⁻¹ * discreteMittagLeffler h α 1 lam n

/-- Unnormalized discrete Mittag-Leffler eigen-sequence `ε_raw(0) = h`,
`ε_raw(n) = \mathcal{E}^h_{α,1}(λ, n)` for `n ≥ 1`. -/
noncomputable def discreteMittagLefflerRawSeq (h α : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then (h : ℂ) else discreteMittagLeffler h α 1 lam n

/-- Unapplied definitional equality for `discreteMittagLefflerSeq`. -/
theorem discreteMittagLefflerSeq_def (h α : ℝ) (lam : ℂ) :
    discreteMittagLefflerSeq h α lam =
      fun n => if n = 0 then 1 else (h : ℂ)⁻¹ * discreteMittagLeffler h α 1 lam n := by rfl

/-- Evaluation formula for `discreteMittagLefflerSeq`. -/
@[simp] theorem discreteMittagLefflerSeq_apply (h α : ℝ) (lam : ℂ) (n : ℕ) :
    discreteMittagLefflerSeq h α lam n =
      if n = 0 then 1 else (h : ℂ)⁻¹ * discreteMittagLeffler h α 1 lam n := by rfl

/-- Unapplied definitional equality for `discreteMittagLefflerRawSeq`. -/
theorem discreteMittagLefflerRawSeq_def (h α : ℝ) (lam : ℂ) :
    discreteMittagLefflerRawSeq h α lam =
      fun n => if n = 0 then (h : ℂ) else discreteMittagLeffler h α 1 lam n := by rfl

/-- Evaluation formula for `discreteMittagLefflerRawSeq`. -/
@[simp] theorem discreteMittagLefflerRawSeq_apply (h α : ℝ) (lam : ℂ) (n : ℕ) :
    discreteMittagLefflerRawSeq h α lam n =
      if n = 0 then (h : ℂ) else discreteMittagLeffler h α 1 lam n := by rfl

private lemma sum_Icc_one_succ_cesaro {α β : ℝ} (p : ℕ) :
    ∑ j ∈ Finset.Icc 1 (p + 1), cesaroNumberReal α (p + 1 - j) * cesaroNumberReal β (j - 1) =
      cesaroNumberReal (α + β) p := by
  rw [← cesaroNumberReal_add α β p]
  exact Finset.sum_nbij' (· - 1) (· + 1)
    (fun j hj => by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
    (fun r hr => by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
    (fun j hj => by rw [Finset.mem_Icc] at hj; omega) (fun _ _ => by omega)
    (fun j hj => by rw [Finset.mem_Icc] at hj; congr 2; omega)

private lemma fracSum_discreteMittagLefflerRawSeq {h α : ℝ} (hh : 0 < h) {lam : ℂ}
    (hlam : ‖lam‖ < h ^ (-α)) {k : ℕ} (hk : 1 ≤ k) :
    fracSum h (1 - α) (discreteMittagLefflerRawSeq h α lam) k =
      discreteMittagLeffler h α (2 - α) lam k := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [fracSum_def, Complex.real_smul, Finset.mul_sum]
  have hj_sum : ∀ j ∈ Finset.Icc 1 (p + 1), HasSum (fun w : ℕ =>
      ((h ^ (1 - α) : ℝ) : ℂ) * ((cesaroNumberReal (1 - α) (p + 1 - j) : ℂ) *
        (((h ^ (α * (w : ℝ) + 1) : ℝ) : ℂ) *
          cesaroNumber (((α * (w : ℝ) + 1 : ℝ) : ℂ)) (j - 1) * lam ^ w)))
      (((h ^ (1 - α) : ℝ) : ℂ) *
        (cesaroNumberReal (1 - α) (p + 1 - j) • discreteMittagLefflerRawSeq h α lam j)) := by
    intro j hj
    have hj0 : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1
    simp only [discreteMittagLefflerRawSeq_apply, hj0, ite_false, Complex.real_smul]
    exact ((hasSum_discreteMittagLeffler hh α 1 hlam j).mul_left _).mul_left _
  rw [← (hasSum_sum hj_sum).tsum_eq, discreteMittagLeffler_apply, Nat.succ_sub_one]
  congr 1; ext w
  have hrpow : h ^ (1 - α) * h ^ (α * (w : ℝ) + 1) = h ^ (α * (w : ℝ) + (2 - α)) := by
    rw [← Real.rpow_add hh]; congr 1; ring
  have hconv := congrArg (fun x : ℝ => (x : ℂ))
    (sum_Icc_one_succ_cesaro (α := 1 - α) (β := α * (w : ℝ) + 1) p)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, ofReal_cesaroNumber,
    show 1 - α + (α * (w : ℝ) + 1) = α * (w : ℝ) + (2 - α) by ring] at hconv
  rw [← hrpow, ← hconv, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by push_cast; ring

private lemma rlFracDiff_const_seq {h : ℝ} (hh : 0 < h) (α : ℝ) (c : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    rlFracDiff h α (fun _ : ℕ => c) n =
      ((h ^ (-α) * cesaroNumberReal (1 - α) (n - 1) : ℝ) : ℂ) * c := by
  have hfs : ∀ k : ℕ, 1 ≤ k → fracSum h (1 - α) (fun _ : ℕ => c) k =
      ((h ^ (1 - α) * cesaroNumberReal (2 - α) (k - 1) : ℝ) : ℂ) * c := fun k hk => by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    rw [fracSum_def, Nat.succ_sub_one, ← Finset.sum_smul, smul_smul, Complex.real_smul]
    have hsum := sum_Icc_one_succ_cesaro (α := 1 - α) (β := 1) q
    simp only [cesaroNumberReal_one_left, mul_one, show 1 - α + 1 = 2 - α by ring] at hsum
    rw [hsum]
  have hrpow : h⁻¹ * h ^ (1 - α) = h ^ (-α) := by
    conv_rhs => rw [show -α = (1 - α) - 1 by ring, Real.rpow_sub hh, Real.rpow_one, div_eq_inv_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [rlFracDiff_def, backwardDiff_def, Nat.succ_sub_one, Complex.real_smul]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [hfs 1 le_rfl, fracSum_zero_time, sub_zero]
    simp only [Nat.sub_self, cesaroNumberReal_zero_right, mul_one]
    rw [← mul_assoc, ← Complex.ofReal_mul, hrpow]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [hfs (r + 2) (by omega), hfs (r + 1) (by omega)]
    have hp := Ring.multichoose_succ_succ (1 - α) r
    rw [show 1 - α + 1 = 2 - α by ring, ← cesaroNumberReal_def, ← cesaroNumberReal_def,
      ← cesaroNumberReal_def] at hp
    simp only [Nat.succ_sub_one]
    rw [← sub_mul, ← mul_assoc, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← mul_sub,
      sub_eq_of_eq_add hp, ← mul_assoc, hrpow]

/-- **Proposition 4.1** (unnormalized form, `main.tex:638–677`): for `0 < α < 1`, `0 < h`,
`‖lam‖ < h ^ (-α)`, and `1 ≤ n`, `discreteMittagLefflerRawSeq h α lam` solves
`_{C}δ^α ε_raw(n h) = λ ε_raw(n h)`. -/
theorem caputoFracDiff_discreteMittagLefflerRawSeq {h α : ℝ} (hh : 0 < h) (_hα0 : 0 < α)
    (_hα1 : α < 1) {lam : ℂ} (hlam : ‖lam‖ < h ^ (-α)) {n : ℕ} (hn : 1 ≤ n) :
    caputoFracDiff h α (discreteMittagLefflerRawSeq h α lam) n =
      lam * discreteMittagLefflerRawSeq h α lam n := by
  have hrl : rlFracDiff h α (discreteMittagLefflerRawSeq h α lam) n =
      lam * discreteMittagLefflerRawSeq h α lam n +
        ((h ^ (1 - α) * cesaroNumberReal (1 - α) (n - 1) : ℝ) : ℂ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    rw [rlFracDiff_def, backwardDiff_def, Nat.succ_sub_one, Complex.real_smul]
    have hshift_eq : ∀ k : ℕ, lam * discreteMittagLeffler h α 1 lam (k + 1) +
          ((h ^ (1 - α) * cesaroNumberReal (1 - α) k : ℝ) : ℂ) =
        discreteMittagLeffler h α (1 - α) lam (k + 1) := fun k => by
      have hs1 := (hasSum_nat_add_iff' 1).mpr
        (hasSum_discreteMittagLeffler hh α (1 - α) hlam (k + 1))
      have hs2 := (hasSum_discreteMittagLeffler hh α 1 hlam (k + 1)).mul_left lam
      simp only [Nat.succ_sub_one, Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add,
        pow_zero, mul_one, ← ofReal_cesaroNumber, ← Complex.ofReal_mul] at hs1 hs2
      have hcongr : (fun j : ℕ => ((h ^ (α * ((j + 1 : ℕ) : ℝ) + (1 - α)) *
            cesaroNumberReal (α * ((j + 1 : ℕ) : ℝ) + (1 - α)) k : ℝ) : ℂ) * lam ^ (j + 1)) =
          (fun j : ℕ => lam * (((h ^ (α * (j : ℝ) + 1) *
            cesaroNumberReal (α * (j : ℝ) + 1) k : ℝ) : ℂ) * lam ^ j)) := by
        ext j
        rw [show α * ((j + 1 : ℕ) : ℝ) + (1 - α) = α * (j : ℝ) + 1 by push_cast; ring, pow_succ]
        push_cast; ring
      rw [hcongr] at hs1; linear_combination hs2.unique hs1
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [fracSum_discreteMittagLefflerRawSeq hh hlam le_rfl, fracSum_zero_time, sub_zero]
      simp only [discreteMittagLefflerRawSeq_apply, Nat.succ_ne_zero, ite_false]
      rw [hshift_eq 0, ← (hasSum_discreteMittagLeffler hh α (1 - α) hlam 1).tsum_eq,
        ← ((hasSum_discreteMittagLeffler hh α (2 - α) hlam 1).mul_left ((h⁻¹ : ℝ) : ℂ)).tsum_eq]
      congr 1; ext j; simp only [Nat.sub_self, cesaroNumber_zero_right, mul_one]
      have hrpow : h⁻¹ * h ^ (α * (j : ℝ) + (2 - α)) = h ^ (α * (j : ℝ) + (1 - α)) := by
        conv_rhs => rw [show α * (j : ℝ) + (1 - α) = (α * (j : ℝ) + (2 - α)) - 1 by ring,
          Real.rpow_sub hh, Real.rpow_one, div_eq_inv_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul, hrpow]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [fracSum_discreteMittagLefflerRawSeq hh hlam (by omega),
        fracSum_discreteMittagLefflerRawSeq hh hlam (by omega)]
      simp only [discreteMittagLefflerRawSeq_apply, Nat.succ_ne_zero, ite_false]
      rw [hshift_eq (r + 1), ← (((hasSum_discreteMittagLeffler hh α (2 - α) hlam (r + 2)).sub
          (hasSum_discreteMittagLeffler hh α (2 - α) hlam (r + 1))).mul_left
            ((h⁻¹ : ℝ) : ℂ)).tsum_eq,
        ← (hasSum_discreteMittagLeffler hh α (1 - α) hlam (r + 2)).tsum_eq]
      congr 1; ext j; simp only [Nat.succ_sub_one, ← ofReal_cesaroNumber]
      have hbd := backwardDiff_rpow_mul_cesaroNumberReal hh.ne' (α * (j : ℝ) + (2 - α))
        (Nat.succ_le_succ (Nat.zero_le r))
      rw [backwardDiff_def, Nat.succ_sub_one, smul_eq_mul,
        show α * (j : ℝ) + (2 - α) - 1 = α * (j : ℝ) + (1 - α) by ring] at hbd
      rw [← sub_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul, hbd]; push_cast; ring
  have hlin : rlFracDiff h α
      (fun k => discreteMittagLefflerRawSeq h α lam k - discreteMittagLefflerRawSeq h α lam 0) n =
      rlFracDiff h α (discreteMittagLefflerRawSeq h α lam) n -
        rlFracDiff h α (fun _ => discreteMittagLefflerRawSeq h α lam 0) n := by
    simp only [rlFracDiff_def, backwardDiff_def, fracSum_def, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [caputoFracDiff_eq_rlFracDiff_sub hh α _ hn, hlin, hrl, rlFracDiff_const_seq hh α _ hn]
  simp only [discreteMittagLefflerRawSeq_apply, ↓reduceIte]
  rw [← Complex.ofReal_mul (h ^ (-α) * cesaroNumberReal (1 - α) (n - 1)) h, mul_right_comm,
    show h ^ (-α) * h = h ^ (1 - α) by
      rw [show 1 - α = -α + 1 by ring, Real.rpow_add hh, Real.rpow_one]]
  ring

/-- **Proposition 4.1** (normalized form, `main.tex:638–677`): for `0 < α < 1`, `0 < h`,
`‖lam‖ < h ^ (-α)`, and `1 ≤ n`, `discreteMittagLefflerSeq h α lam` solves
`_{C}δ^α ε(n h) = λ ε(n h)` with `ε(0) = 1`. -/
theorem caputoFracDiff_discreteMittagLefflerSeq {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) {lam : ℂ} (hlam : ‖lam‖ < h ^ (-α)) {n : ℕ} (hn : 1 ≤ n) :
    caputoFracDiff h α (discreteMittagLefflerSeq h α lam) n =
      lam * discreteMittagLefflerSeq h α lam n := by
  have hscale : discreteMittagLefflerSeq h α lam =
      fun k => (h : ℂ)⁻¹ * discreteMittagLefflerRawSeq h α lam k := by
    ext k; rcases eq_or_ne k 0 with rfl | hk0
    · simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne')]
    · simp [hk0]
  have hlin : ∀ f : ℕ → ℂ, caputoFracDiff h α (fun k => (h : ℂ)⁻¹ * f k) n =
      (h : ℂ)⁻¹ * caputoFracDiff h α f n := fun f => by
    simp only [caputoFracDiff_def, fracSum_def, backwardDiff_def, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hscale, hlin, caputoFracDiff_discreteMittagLefflerRawSeq hh hα0 hα1 hlam hn]; ring

/-- Counterexample to the literal `h ≠ 1` formula in Proposition 4.1 (`main.tex:640–650`): for
`ε_lit(0) = 1`, `ε_lit(n + 1) = \mathcal{E}^h_{α,1}(λ, n + 1)` at `h = 2, α = 1 / 2, λ = 0, n = 1`,
`_{C}δ^{1/2} ε_lit(2) ≠ 0 * ε_lit(2)`. -/
theorem erratum_prop4_1_missing_inv_h :
    let epsLit : ℕ → ℂ := fun n => if n = 0 then 1 else discreteMittagLeffler 2 (1 / 2) 1 0 n
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ ‖(0 : ℂ)‖ < (2 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      caputoFracDiff 2 (1 / 2) epsLit 1 ≠ (0 : ℂ) * epsLit 1 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num,
    by rw [norm_zero]; exact Real.rpow_pos_of_pos two_pos _, fun h0 => ?_⟩
  rw [zero_mul, caputoFracDiff_def, fracSum_def, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, cesaroNumberReal_zero_right, one_smul, backwardDiff_def, Nat.sub_self] at h0
  simp only [Nat.one_ne_zero, ↓reduceIte, discreteMittagLeffler_one_zero_lam,
    Complex.real_smul] at h0
  have hre := congrArg Complex.re h0
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.zero_re] at hre
  norm_num at hre

end Papers.arxiv_2102_10105

end
