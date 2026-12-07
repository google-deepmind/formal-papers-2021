module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Zeckendorf expansion, Dirichlet
   series and infinite series involving the infinite Fibonacci word", arXiv:2106.05672 (v2),
   https://arxiv.org/abs/2106.05672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05672.ZeckendorfDelta
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Meromorphic.NormalForm

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import TauCeti.Analysis.Meromorphic.Order

/-!
# Golden-Ratio Dirichlet Series, Functional Relations, and Characteristic Multiplier

This module defines the golden-ratio Dirichlet series `F(s)`, `G(s)`, `H(s)`, `I(s)`, `J(s)`,
and parametric difference series `K_{a,b}^{(i)}(s)` (`i = 0, 1, 2, 3`) from `arXiv:2106.05672v2`,
proves their absolute convergence and analyticity on `{s | 1 < \mathrm{Re}(s)}`, analyzes the
characteristic multiplier `1 - 2 β^{-s} + β^{-3s}`, and establishes the exact functional equations
connecting `F`, `G`, `H`, `I`, and `J` on `{s | 1 < \mathrm{Re}(s)}` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2106_05672.denomF`: characteristic multiplier `1 - 2 β^{-s} + β^{-3s}`
  (`denomF_eq_mul`, `re_mem_of_denomF_eq_zero`, `denomF_ne_zero_of_one_lt_re`, `denomF_one`,
  `analyticOnNhd_denomF`).
* `Papers.arxiv_2106_05672.dirichletF`, `Papers.arxiv_2106_05672.dirichletG`,
  `Papers.arxiv_2106_05672.dirichletH`, `Papers.arxiv_2106_05672.dirichletI`,
  `Papers.arxiv_2106_05672.dirichletJ`: Dirichlet series over `n ≥ 1` (`1 < \mathrm{Re}(s)`).
* `Papers.arxiv_2106_05672.dirichletK`: parametric difference series `K_{a,b}^{(i)}(s)`
  (`i = 0, 1, 2, 3`).
* `Papers.arxiv_2106_05672.dirichletF_eq_beta_cpow_neg_mul_add_dirichletG`,
  `Papers.arxiv_2106_05672.dirichletI_eq_mul_dirichletG`,
  `Papers.arxiv_2106_05672.dirichletJ_eq_mul_dirichletG`,
  `Papers.arxiv_2106_05672.dirichletH_eq_dirichletJ_add_dirichletG_sub`,
  `Papers.arxiv_2106_05672.denomF_mul_dirichletF_eq`: functional relations on
  `{s | 1 < \mathrm{Re}(s)}`.

## Source correspondence

* Section 1 & Section 4 (`g0_5_.tex`, lines 78–81, 282–330):
  `dirichletF`, `dirichletG`, `dirichletH`, `dirichletI`, `dirichletJ`, `denomF`, and Equations
  (3)–(7).
* Section 4, Proposition 7 (lines 357–358): `dirichletK`, `dirichletK_three`.

## Formalization Notes

* In Section 4, Eq. (3) (`arXiv:2106.05672v2`, lines 295–297) writes
  `F(s) = β^{-s} F(s) + G(s) + δ(1)^{-s}` by summing over `{n ≥ 1 | d(n) = 0}` together with a
  separate `n = 1` term even though `d(1) = 0`, and Eq. (4) (line 303) omits `- δ(1)^{-s}` when
  equating `H(s) - J(s)` with `G(s)`. Consequently Eq. (5) (line 312) and Eq. (7) (line 328) carry
  `+ δ(1)^{-s}` instead of `+ (1 - β^{-2s}) δ(1)^{-s}`. The exact identities
  `(1 - β^{-s}) F(s) = G(s)`, `H(s) = J(s) + G(s) - δ(1)^{-s}`, and the corrected Eq. (5)/(7)
  are proved here.
-/

public section

namespace Papers.arxiv_2106_05672

open scoped Topology Real
open Complex Filter Set

/-! ### 1. Elementary golden-ratio, `cpow`, and binomial coefficient helpers -/

private lemma sqrt_five_pos' : (0 : ℝ) < √5 := by positivity

lemma beta_div_sqrt_five_pos : 0 < beta / √5 := div_pos beta_pos sqrt_five_pos'

lemma beta_div_sqrt_five_lt_one : beta / √5 < 1 := by
  rw [div_lt_one sqrt_five_pos', beta_def]
  have h1 : (1 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

lemma inv_beta_mul_sqrt_five_pos : 0 < 1 / (beta * √5) := by
  have := beta_pos; have := sqrt_five_pos'; positivity

lemma inv_beta_mul_sqrt_five_lt_one : 1 / (beta * √5) < 1 := by
  rw [div_lt_one (mul_pos beta_pos sqrt_five_pos')]
  have h5 : (1 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith [one_lt_beta]

lemma inv_delta_one_pos : 0 < (delta 1)⁻¹ := inv_pos.mpr (delta_pos le_rfl)

lemma inv_delta_one_lt_one : (delta 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_delta_one

private lemma one_div_ofReal_cpow_eq_cpow_neg (r : ℝ) (s : ℂ) :
    1 / (r : ℂ) ^ s = (r : ℂ) ^ (-s) := by rw [one_div, Complex.cpow_neg]

private lemma norm_one_div_ofReal_cpow_of_pos {r : ℝ} (hr : 0 < r) (s : ℂ) :
    ‖1 / (r : ℂ) ^ s‖ = r ^ (-s.re) := by
  rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hr, one_div, Real.rpow_neg hr.le]

lemma beta_cpow_neg_mul_nat (k : ℕ) (s : ℂ) :
    (beta : ℂ) ^ (-(k : ℂ) * s) = ((beta : ℂ) ^ (-s)) ^ k := by
  rw [show (-(k : ℂ) * s) = (k : ℂ) * (-s) by ring, Complex.cpow_nat_mul]

lemma beta_cpow_neg_two_mul (s : ℂ) :
    (beta : ℂ) ^ (-2 * s) = ((beta : ℂ) ^ (-s)) ^ 2 := by simpa using beta_cpow_neg_mul_nat 2 s

lemma beta_cpow_neg_three_mul (s : ℂ) :
    (beta : ℂ) ^ (-3 * s) = ((beta : ℂ) ^ (-s)) ^ 3 := by simpa using beta_cpow_neg_mul_nat 3 s

lemma beta_cpow_neg_add (a b : ℂ) :
    (beta : ℂ) ^ (-(a + b)) = (beta : ℂ) ^ (-a) * (beta : ℂ) ^ (-b) := by
  rw [neg_add, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr beta_ne_zero)]

lemma norm_beta_cpow_neg (s : ℂ) :
    ‖(beta : ℂ) ^ (-s)‖ = beta ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos beta_pos, Complex.neg_re]

lemma one_sub_beta_cpow_neg_ne_zero {s : ℂ} (hs : 0 < s.re) :
    1 - (beta : ℂ) ^ (-s) ≠ 0 := fun h ↦ by
  have hnorm : ‖(beta : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_beta_cpow_neg] at hnorm
  linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_beta (by linarith : -s.re < 0)]

lemma one_sub_beta_cpow_neg_two_mul_ne_zero {s : ℂ} (hs : 0 < s.re) :
    1 - (beta : ℂ) ^ (-2 * s) ≠ 0 := by
  simpa [neg_mul] using one_sub_beta_cpow_neg_ne_zero (s := 2 * s) (by simp; linarith)

/-- The characteristic multiplier `1 - 2 β^{-s} + β^{-3s}` of the golden-ratio functional
equation. -/
noncomputable def denomF (s : ℂ) : ℂ :=
  1 - 2 * (beta : ℂ) ^ (-s) + (beta : ℂ) ^ (-3 * s)

/-- Explicit unfolding of `denomF`. -/
theorem denomF_def (s : ℂ) :
    denomF s = 1 - 2 * (beta : ℂ) ^ (-s) + (beta : ℂ) ^ (-3 * s) := by rfl

/-- Factorization of `denomF s` in terms of `z = β^{-s}`:
`denomF s = -(1 - z) * (z - β⁻¹) * (z + β)`. -/
theorem denomF_eq_mul (s : ℂ) :
    denomF s = -(1 - (beta : ℂ) ^ (-s)) * ((beta : ℂ) ^ (-s) - (beta : ℂ)⁻¹) *
      ((beta : ℂ) ^ (-s) + (beta : ℂ)) := by
  rw [denomF, beta_cpow_neg_three_mul]
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
  generalize (beta : ℂ) ^ (-s) = z
  field_simp; linear_combination (1 - z) * z * hbsq

/-- Any zero of `denomF` lies on one of the three vertical lines `\mathrm{Re}(s) ∈ {1, 0, -1}`. -/
theorem re_mem_of_denomF_eq_zero {s : ℂ} (hs : denomF s = 0) :
    s.re = 1 ∨ s.re = 0 ∨ s.re = -1 := by
  rw [denomF_eq_mul, mul_eq_zero, mul_eq_zero] at hs
  have hlog : Real.log beta ≠ 0 := (Real.log_pos one_lt_beta).ne'
  rcases hs with (h1 | h2) | h3
  · have hz : (beta : ℂ) ^ (-s) = 1 := by linear_combination h1
    have hnorm : ‖(beta : ℂ) ^ (-s)‖ = 1 := by rw [hz, norm_one]
    rw [norm_beta_cpow_neg, Real.rpow_def_of_pos beta_pos, Real.exp_eq_one_iff,
      mul_eq_zero] at hnorm
    exact Or.inr (Or.inl (by linarith [hnorm.resolve_left hlog]))
  · have hnorm : ‖(beta : ℂ) ^ (-s)‖ = beta⁻¹ := by
      rw [sub_eq_zero.mp h2, norm_inv, Complex.norm_of_nonneg beta_pos.le]
    rw [norm_beta_cpow_neg, Real.rpow_def_of_pos beta_pos, ← Real.rpow_neg_one beta,
      Real.rpow_def_of_pos beta_pos, Real.exp_eq_exp] at hnorm
    exact Or.inl (by linarith [mul_left_cancel₀ hlog hnorm])
  · have hnorm : ‖(beta : ℂ) ^ (-s)‖ = beta := by
      rw [eq_neg_of_add_eq_zero_left h3, norm_neg, Complex.norm_of_nonneg beta_pos.le]
    rw [norm_beta_cpow_neg, Real.rpow_def_of_pos beta_pos, ← Real.exp_log beta_pos] at hnorm
    have hmul : Real.log beta * (-s.re) = Real.log beta * 1 := by
      simpa [mul_one] using Real.exp_injective hnorm
    exact Or.inr (Or.inr (by linarith [mul_left_cancel₀ hlog hmul]))

/-- `denomF` never vanishes on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem denomF_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : denomF s ≠ 0 := fun h ↦ by
  rcases re_mem_of_denomF_eq_zero h with h' | h' | h' <;> linarith

/-- `denomF 1 = 0`. -/
theorem denomF_one : denomF 1 = 0 := by
  rw [denomF_eq_mul, show (-(1 : ℂ)) = -1 by ring, Complex.cpow_neg_one, sub_self,
    mul_zero, zero_mul]

lemma differentiable_beta_cpow_neg_mul (c : ℂ) :
    Differentiable ℂ (fun s : ℂ ↦ (beta : ℂ) ^ (c * s)) :=
  (differentiable_id.const_mul c).const_cpow (.inl (Complex.ofReal_ne_zero.mpr beta_ne_zero))

/-- `denomF` is entire on `ℂ`. -/
theorem analyticOnNhd_denomF : AnalyticOnNhd ℂ denomF univ := by
  refine DifferentiableOn.analyticOnNhd (Differentiable.differentiableOn ?_) isOpen_univ
  have h1 : Differentiable ℂ (fun s : ℂ ↦ (beta : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr beta_ne_zero))
  exact ((differentiable_const 1).sub (h1.const_mul 2)).add (differentiable_beta_cpow_neg_mul (-3))

private lemma hasDerivAt_denomF (s : ℂ) :
    HasDerivAt denomF
      ((Real.log beta : ℂ) * (2 * (beta : ℂ) ^ (-s) - 3 * (beta : ℂ) ^ (-3 * s))) s := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hlog : Complex.log (beta : ℂ) = (Real.log beta : ℂ) :=
    (Complex.ofReal_log beta_pos.le).symm
  have h1 : HasDerivAt (fun w : ℂ ↦ (beta : ℂ) ^ (-w))
      (-(beta : ℂ) ^ (-s) * (Real.log beta : ℂ)) s := by
    have := (hasDerivAt_id s).neg.const_cpow (c := (beta : ℂ)) (.inl hb0)
    rw [hlog] at this; simpa [mul_assoc] using this
  have h3 : HasDerivAt (fun w : ℂ ↦ (beta : ℂ) ^ (-3 * w))
      (-3 * (beta : ℂ) ^ (-3 * s) * (Real.log beta : ℂ)) s := by
    have := ((hasDerivAt_id s).const_mul (-3 : ℂ)).const_cpow (c := (beta : ℂ)) (.inl hb0)
    rw [hlog] at this
    exact this.congr_deriv (by simp only [id_eq]; ring)
  refine (((hasDerivAt_const s (1 : ℂ)).sub (h1.const_mul (2 : ℂ))).add h3).congr_deriv (by ring)

private lemma deriv_denomF_ne_zero_of_eq_zero {s : ℂ} (hs : denomF s = 0) :
    deriv denomF s ≠ 0 := by
  rw [(hasDerivAt_denomF s).deriv, mul_ne_zero_iff]
  refine ⟨Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_beta).ne', ?_⟩
  rw [denomF_eq_mul, mul_eq_zero, mul_eq_zero] at hs
  rw [beta_cpow_neg_three_mul]
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
  rcases hs with (h1 | h2) | h3
  · rw [(by linear_combination h1 : (beta : ℂ) ^ (-s) = 1)]; norm_num
  · rw [sub_eq_zero.mp h2]; intro hzero
    have hpoly : 2 * (beta : ℂ) ^ 2 - 3 = 0 := by
      have : (beta : ℂ) ^ 3 * (2 * (beta : ℂ)⁻¹ - 3 * (beta : ℂ)⁻¹ ^ 3) = 0 := by
        rw [hzero, mul_zero]
      field_simp at this; linear_combination this
    have hreal : (2 * beta - 1 : ℝ) = 0 := by
      exact_mod_cast (show 2 * (beta : ℂ) - 1 = 0 by linear_combination hpoly - 2 * hbsq)
    linarith [one_lt_beta]
  · rw [eq_neg_of_add_eq_zero_left h3]; intro hzero
    have hreal : (4 * beta + 3 : ℝ) = 0 := by
      exact_mod_cast (show (4 * (beta : ℂ) + 3 : ℂ) = 0 by
        linear_combination hzero - 3 * (beta : ℂ) * hbsq - 3 * hbsq)
    linarith [beta_pos]

lemma one_le_meromorphicOrderAt_of_analyticAt_eq_zero {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (h0 : f x = 0) : 1 ≤ meromorphicOrderAt f x := by
  rw [hf.meromorphicOrderAt_eq]
  cases h : analyticOrderAt f x with
  | top => simp
  | coe n =>
    have hn : n ≠ 0 := fun hz ↦ (hf.analyticOrderAt_ne_zero.mpr h0) (by rw [h, hz]; rfl)
    simpa [WithTop.coe_le_coe] using Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)

/-- At every root `s` of `denomF`, `denomF` has a simple zero (`meromorphicOrderAt = 1`). -/
theorem meromorphicOrderAt_denomF_of_eq_zero {s : ℂ} (hs : denomF s = 0) :
    meromorphicOrderAt denomF s = 1 := by
  have ha : AnalyticAt ℂ denomF s := analyticOnNhd_denomF s (mem_univ s)
  have h1 := ha.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (deriv_denomF_ne_zero_of_eq_zero hs)
  simp only [hs, sub_zero] at h1
  rw [ha.meromorphicOrderAt_eq, h1, ENat.map_one]; rfl

/-- Away from the zero locus of `denomF`, `denomF` has meromorphic order `0`. -/
theorem meromorphicOrderAt_denomF_of_ne_zero {s : ℂ} (hs : denomF s ≠ 0) :
    meromorphicOrderAt denomF s = 0 := by
  have ha : AnalyticAt ℂ denomF s := analyticOnNhd_denomF s (mem_univ s)
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hs]; simp

lemma choose_succ (a : ℂ) (m : ℕ) :
    Ring.choose a (m + 1) = Ring.choose a m * (a - m) / (m + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, smul_eq_mul, smul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, pow_one, pow_zero, mul_one]
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp

lemma analyticOnNhd_choose_neg (m : ℕ) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ Ring.choose (-s) m) univ := by
  refine DifferentiableOn.analyticOnNhd (Differentiable.differentiableOn ?_) isOpen_univ
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [choose_succ]
    exact (ih.mul (differentiable_neg.sub (differentiable_const _))).div_const _

lemma norm_choose_neg_succ_le (s : ℂ) (m : ℕ) :
    ‖Ring.choose (-s) (m + 1)‖ ≤ ‖Ring.choose (-s) m‖ * (‖s‖ + m) / (m + 1) := by
  rw [choose_succ, norm_div, norm_mul]
  have hm1 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
    rw [show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  rw [hm1]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
  calc ‖-s - (m : ℂ)‖ = ‖(-s) + (-(m : ℂ))‖ := by ring_nf
    _ ≤ ‖-s‖ + ‖-(m : ℂ)‖ := norm_add_le _ _
    _ = ‖s‖ + m := by simp

lemma exists_geom_bound_choose_neg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (R : ℝ) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ s : ℂ, ‖s‖ ≤ R → ∀ m : ℕ,
      ‖Ring.choose (-s) m‖ * r ^ m ≤ C * q ^ m := by
  let θ : ℝ := (1 + r⁻¹) / 2
  have hθ1 : 1 < θ := by
    have hr_inv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
    dsimp [θ]; linarith
  have hq0 : 0 < r * θ := mul_pos hr0 (by linarith)
  have hq1 : r * θ < 1 := by
    have : r * θ = (r + 1) / 2 := by dsimp [θ]; field_simp [hr0.ne']
    linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (max R 1 / (θ - 1))
  have hM_le : ∀ m : ℕ, M ≤ m → (max R 1 + m) / ((m : ℝ) + 1) ≤ θ := fun m hm ↦ by
    rw [div_le_iff₀ (by positivity)]
    have hMR : max R 1 ≤ (M : ℝ) * (θ - 1) := (div_le_iff₀ (by linarith)).mp hM
    have hMm : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
    nlinarith [hθ1]
  let u : ℕ → ℝ := Nat.rec 1 (fun m val ↦ val * (max R 1 + m) / (m + 1))
  have hu_pos : ∀ m : ℕ, 0 < u m := fun m ↦ by
    induction m with
    | zero => exact one_pos
    | succ m ih =>
      have hpos : (0 : ℝ) < max R 1 + m := by
        linarith [le_max_right R 1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      exact div_pos (mul_pos ih hpos) (by positivity)
  have hchoose_le : ∀ (s : ℂ), ‖s‖ ≤ R → ∀ m : ℕ, ‖Ring.choose (-s) m‖ ≤ u m := fun s hs m ↦ by
    induction m with
    | zero => simp [u]
    | succ m ih =>
      refine (norm_choose_neg_succ_le s m).trans ?_
      change ‖Ring.choose (-s) m‖ * (‖s‖ + m) / (m + 1) ≤ u m * (max R 1 + m) / (m + 1)
      exact div_le_div_of_nonneg_right
        (mul_le_mul ih (add_le_add (hs.trans (le_max_left R 1)) le_rfl) (by positivity)
          (hu_pos m).le) (by positivity)
  have hu_tail : ∀ k : ℕ, u (M + k) ≤ u M * θ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc]
      have hstep : u (M + k + 1) = u (M + k) * ((max R 1 + (M + k : ℕ)) / ((M + k : ℕ) + 1)) := by
        change u (M + k) * (max R 1 + (M + k : ℕ)) / ((M + k : ℕ) + 1) = _; ring
      rw [hstep, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (hM_le (M + k) (Nat.le_add_right M k)) (by positivity)
        (mul_nonneg (hu_pos M).le (pow_nonneg (by linarith) _))
  let C : ℝ := Finset.sum (Finset.range (M + 1)) (fun m ↦ u m / θ ^ m)
  have hC_pos : 0 < C := Finset.sum_pos
    (fun m _ ↦ div_pos (hu_pos m) (pow_pos (by linarith) m))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
  have hu_all : ∀ m : ℕ, u m ≤ C * θ ^ m := fun m ↦ by
    by_cases hm : m < M + 1
    · exact (div_le_iff₀ (pow_pos (by linarith) m)).mp (Finset.single_le_sum
        (fun j _ ↦ (div_pos (hu_pos j) (pow_pos (by linarith) j)).le) (Finset.mem_range.mpr hm))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ m by omega)
      have h1 : u M ≤ C * θ ^ M := (div_le_iff₀ (pow_pos (by linarith) M)).mp
        (Finset.single_le_sum (fun j _ ↦ (div_pos (hu_pos j) (pow_pos (by linarith) j)).le)
          (Finset.mem_range.mpr (Nat.lt_succ_self M)))
      calc u (M + k) ≤ u M * θ ^ k := hu_tail k
        _ ≤ (C * θ ^ M) * θ ^ k := by gcongr
        _ = C * θ ^ (M + k) := by rw [pow_add]; ring
  refine ⟨r * θ, ⟨hq0, hq1⟩, C, hC_pos, fun s hs m ↦ ?_⟩
  calc ‖Ring.choose (-s) m‖ * r ^ m ≤ u m * r ^ m := by gcongr; exact hchoose_le s hs m
    _ ≤ (C * θ ^ m) * r ^ m := by gcongr; exact hu_all m
    _ = C * (r * θ) ^ m := by rw [mul_pow]; ring

lemma summable_choose_neg_mul_pow (s : ℂ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ ‖Ring.choose (-s) m‖ * r ^ m) := by
  obtain ⟨q, ⟨hq0, hq1⟩, C, _, hC⟩ := exists_geom_bound_choose_neg hr0 hr1 ‖s‖
  exact .of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ hC s le_rfl m)
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left C)

lemma one_add_ofReal_cpow_neg_sub_one_eq_tsum (s : ℂ) {u : ℝ} (hu : |u| < 1) :
    (1 + (u : ℂ)) ^ (-s) - 1 = ∑' m : ℕ, Ring.choose (-s) (m + 1) * (u : ℂ) ^ (m + 1) := by
  have heball : (u : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
    exact hu
  have hsum := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum heball
  simp only [zero_add, binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
    Finset.card_fin] at hsum
  have htsum := hsum.tsum_eq.symm
  rw [hsum.summable.tsum_eq_zero_add, Ring.choose_zero_right, pow_zero, mul_one] at htsum
  linear_combination htsum

private lemma choose_neg_natCast_eq_zero {m k : ℕ} (hk : k < m) :
    Ring.choose (-(-(k : ℂ))) m = 0 := by
  rw [neg_neg, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero]

/-! ### 2. Dirichlet series definitions and convergence on `{s | 1 < \mathrm{Re}(s)}` -/

/-- The golden-ratio Dirichlet series `F(s) = ∑_{n ≥ 1} δ(n)^{-s}`. -/
noncomputable def dirichletF (s : ℂ) : ℂ :=
  ∑' n : ℕ, 1 / (delta (n + 1) : ℂ) ^ s

/-- Explicit unfolding of `dirichletF`. -/
theorem dirichletF_def (s : ℂ) :
    dirichletF s = ∑' n : ℕ, 1 / (delta (n + 1) : ℂ) ^ s := by rfl

/-- The suffix-class-0 Dirichlet series `G(s) = ∑_{n ≥ 1, d(n) = 0} δ(n)^{-s}`. -/
noncomputable def dirichletG (s : ℂ) : ℂ :=
  ∑' n : ℕ, if zeckSuffixClass (n + 1) = 0 then 1 / (delta (n + 1) : ℂ) ^ s else 0

/-- Explicit unfolding of `dirichletG`. -/
theorem dirichletG_def (s : ℂ) :
    dirichletG s =
      ∑' n : ℕ, if zeckSuffixClass (n + 1) = 0 then 1 / (delta (n + 1) : ℂ) ^ s else 0 := by rfl

/-- The shifted Dirichlet series `H(s) = ∑_{n ≥ 1} (β δ(n) + β² / √5)^{-s}`. -/
noncomputable def dirichletH (s : ℂ) : ℂ :=
  ∑' n : ℕ, 1 / ((beta * delta (n + 1) + beta ^ 2 / √5 : ℝ) : ℂ) ^ s

/-- Explicit unfolding of `dirichletH`. -/
theorem dirichletH_def (s : ℂ) :
    dirichletH s = ∑' n : ℕ, 1 / ((beta * delta (n + 1) + beta ^ 2 / √5 : ℝ) : ℂ) ^ s := by rfl

/-- The suffix-class-1 Dirichlet series `I(s) = ∑_{n ≥ 1, d(n) = 1} δ(n)^{-s}`. -/
noncomputable def dirichletI (s : ℂ) : ℂ :=
  ∑' n : ℕ, if zeckSuffixClass (n + 1) = 1 then 1 / (delta (n + 1) : ℂ) ^ s else 0

/-- Explicit unfolding of `dirichletI`. -/
theorem dirichletI_def (s : ℂ) :
    dirichletI s =
      ∑' n : ℕ, if zeckSuffixClass (n + 1) = 1 then 1 / (delta (n + 1) : ℂ) ^ s else 0 := by rfl

/-- The suffix-class-2 Dirichlet series `J(s) = ∑_{n ≥ 1, d(n) = 2} δ(n)^{-s}`. -/
noncomputable def dirichletJ (s : ℂ) : ℂ :=
  ∑' n : ℕ, if zeckSuffixClass (n + 1) = 2 then 1 / (delta (n + 1) : ℂ) ^ s else 0

/-- Explicit unfolding of `dirichletJ`. -/
theorem dirichletJ_def (s : ℂ) :
    dirichletJ s =
      ∑' n : ℕ, if zeckSuffixClass (n + 1) = 2 then 1 / (delta (n + 1) : ℂ) ^ s else 0 := by rfl

/-- The parametric difference series
`K_{a,b}^{(i)}(s) = ∑_{n ≥ 1, d(n) = i} ((a δ(n))^{-s} - (a δ(n) + b)^{-s})` for `i < 3`,
with `K_{a,b}^{(3)}(s) = ∑_{i = 0}^2 K_{a,b}^{(i)}(s)`. -/
noncomputable def dirichletK (a b : ℝ) (i : ℕ) (s : ℂ) : ℂ :=
  if i < 3 then
    ∑' n : ℕ, if zeckSuffixClass (n + 1) = i then
      1 / ((a * delta (n + 1) : ℝ) : ℂ) ^ s - 1 / ((a * delta (n + 1) + b : ℝ) : ℂ) ^ s
    else 0
  else if i = 3 then
    dirichletK a b 0 s + dirichletK a b 1 s + dirichletK a b 2 s
  else 0

/-- Explicit unfolding of `dirichletK`. -/
theorem dirichletK_def (a b : ℝ) (i : ℕ) (s : ℂ) :
    dirichletK a b i s =
      if i < 3 then
        ∑' n : ℕ, if zeckSuffixClass (n + 1) = i then
          1 / ((a * delta (n + 1) : ℝ) : ℂ) ^ s - 1 / ((a * delta (n + 1) + b : ℝ) : ℂ) ^ s
        else 0
      else if i = 3 then
        dirichletK a b 0 s + dirichletK a b 1 s + dirichletK a b 2 s
      else 0 := by rw [dirichletK]

/-- By definition, `dirichletK a b 3 s` is the sum of the `i = 0, 1, 2` components. -/
theorem dirichletK_three (a b : ℝ) (s : ℂ) :
    dirichletK a b 3 s = dirichletK a b 0 s + dirichletK a b 1 s + dirichletK a b 2 s := by
  rw [dirichletK_def]; simp

lemma one_lt_delta_succ (n : ℕ) : 1 < delta (n + 1) :=
  one_lt_delta_one.trans_le (strictMono_delta.monotone (Nat.succ_pos n))

lemma delta_succ_pos (n : ℕ) : 0 < delta (n + 1) := delta_pos (Nat.succ_pos n)

private lemma mul_beta_div_sqrt_five_le_delta_succ (n : ℕ) :
    (n + 1 : ℝ) * (beta / √5) ≤ delta (n + 1) := by
  have h := one_add_mul_beta_div_sqrt_five_le_delta (n := n + 1) (Nat.succ_pos n)
  have hle : (n + 1 : ℝ) * (beta / √5) ≤ (1 + ((n + 1 : ℕ) : ℝ) * beta) / √5 := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right sqrt_five_pos']; push_cast; linarith
  exact hle.trans h

lemma summable_delta_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ delta (n + 1) ^ (-σ)) := by
  have hp : Summable (fun n : ℕ ↦ (beta / √5) ^ (-σ) * (1 / ((n + 1 : ℕ) : ℝ) ^ σ)) := by
    refine Summable.mul_left _ ?_
    have h1 := (summable_nat_add_iff 1 (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ σ)).mpr
      (Real.summable_one_div_nat_rpow.mpr hσ)
    simpa [Nat.cast_add, Nat.cast_one] using h1
  refine .of_nonneg_of_le (fun n ↦ (Real.rpow_pos_of_pos (delta_succ_pos n) _).le)
    (fun n ↦ ?_) hp
  have hpos : 0 < (n + 1 : ℝ) * (beta / √5) := mul_pos (by positivity) beta_div_sqrt_five_pos
  have h1 : delta (n + 1) ^ (-σ) ≤ ((n + 1 : ℝ) * (beta / √5)) ^ (-σ) := by
    rw [Real.rpow_neg (delta_succ_pos n).le, Real.rpow_neg hpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos _)
      (Real.rpow_le_rpow hpos.le (mul_beta_div_sqrt_five_le_delta_succ n) (by linarith))
  refine h1.trans_eq ?_
  rw [Real.mul_rpow (by positivity) beta_div_sqrt_five_pos.le,
    Real.rpow_neg (by positivity), one_div, mul_comm, Nat.cast_add, Nat.cast_one]

lemma norm_one_div_delta_cpow_le {σ₀ : ℝ} {n : ℕ} {w : ℂ} (hw : σ₀ ≤ w.re) :
    ‖1 / (delta (n + 1) : ℂ) ^ w‖ ≤ delta (n + 1) ^ (-σ₀) := by
  rw [norm_one_div_ofReal_cpow_of_pos (delta_succ_pos n), Real.rpow_neg (delta_succ_pos n).le,
    Real.rpow_neg (delta_succ_pos n).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos (delta_succ_pos n) _)
    (Real.rpow_le_rpow_of_exponent_le (one_lt_delta_succ n).le hw)

/-- `dirichletF s` converges absolutely whenever `1 < \mathrm{Re}(s)`. -/
theorem summable_norm_dirichletF {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖1 / (delta (n + 1) : ℂ) ^ s‖) := by
  simpa only [norm_one_div_ofReal_cpow_of_pos (delta_succ_pos _)] using summable_delta_rpow_neg hs

/-- `dirichletF s` is summable whenever `1 < \mathrm{Re}(s)`. -/
theorem summable_dirichletF {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ 1 / (delta (n + 1) : ℂ) ^ s) :=
  (summable_norm_dirichletF hs).of_norm

lemma norm_dirichletF_le_of_re_ge {σ₀ : ℝ} (hσ₀ : 1 < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖dirichletF s‖ ≤ ∑' n : ℕ, delta (n + 1) ^ (-σ₀) :=
  tsum_of_norm_bounded (summable_delta_rpow_neg hσ₀).hasSum fun _ ↦ norm_one_div_delta_cpow_le hs

private lemma summable_norm_dirichlet_ite (c : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦
      ‖if zeckSuffixClass (n + 1) = c then 1 / (delta (n + 1) : ℂ) ^ s else 0‖) := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (summable_norm_dirichletF hs)
  split_ifs <;> simp

/-- `dirichletG s` converges absolutely whenever `1 < \mathrm{Re}(s)`. -/
theorem summable_norm_dirichletG {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦
      ‖if zeckSuffixClass (n + 1) = 0 then 1 / (delta (n + 1) : ℂ) ^ s else 0‖) :=
  summable_norm_dirichlet_ite 0 hs

/-- `dirichletG s` is summable whenever `1 < \mathrm{Re}(s)`. -/
theorem summable_dirichletG {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦
      if zeckSuffixClass (n + 1) = 0 then 1 / (delta (n + 1) : ℂ) ^ s else 0) :=
  (summable_norm_dirichletG hs).of_norm

/-- `dirichletI s` converges absolutely whenever `1 < \mathrm{Re}(s)`. -/
theorem summable_norm_dirichletI {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦
      ‖if zeckSuffixClass (n + 1) = 1 then 1 / (delta (n + 1) : ℂ) ^ s else 0‖) :=
  summable_norm_dirichlet_ite 1 hs

/-- `dirichletI s` is summable whenever `1 < \mathrm{Re}(s)`. -/
theorem summable_dirichletI {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦
      if zeckSuffixClass (n + 1) = 1 then 1 / (delta (n + 1) : ℂ) ^ s else 0) :=
  (summable_norm_dirichletI hs).of_norm

/-- `dirichletJ s` converges absolutely whenever `1 < \mathrm{Re}(s)`. -/
theorem summable_norm_dirichletJ {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦
      ‖if zeckSuffixClass (n + 1) = 2 then 1 / (delta (n + 1) : ℂ) ^ s else 0‖) :=
  summable_norm_dirichlet_ite 2 hs

/-- `dirichletJ s` is summable whenever `1 < \mathrm{Re}(s)`. -/
theorem summable_dirichletJ {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦
      if zeckSuffixClass (n + 1) = 2 then 1 / (delta (n + 1) : ℂ) ^ s else 0) :=
  (summable_norm_dirichletJ hs).of_norm

private lemma norm_dirichletH_term_le {n : ℕ} {w : ℂ} (hw : 0 ≤ w.re) :
    ‖1 / ((beta * delta (n + 1) + beta ^ 2 / √5 : ℝ) : ℂ) ^ w‖ ≤
      ‖1 / (delta (n + 1) : ℂ) ^ w‖ := by
  have hpos : 0 < beta * delta (n + 1) + beta ^ 2 / √5 := by
    have := delta_succ_pos n; have := beta_pos; positivity
  have hge : delta (n + 1) ≤ beta * delta (n + 1) + beta ^ 2 / √5 := by
    have := mul_le_mul_of_nonneg_right one_lt_beta.le (delta_succ_pos n).le
    have : 0 ≤ beta ^ 2 / √5 := by positivity
    linarith
  rw [norm_one_div_ofReal_cpow_of_pos hpos, norm_one_div_ofReal_cpow_of_pos (delta_succ_pos n),
    Real.rpow_neg hpos.le, Real.rpow_neg (delta_succ_pos n).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos (delta_succ_pos n) _)
    (Real.rpow_le_rpow (delta_succ_pos n).le hge hw)

/-- `dirichletH s` converges absolutely whenever `1 < \mathrm{Re}(s)`. -/
theorem summable_norm_dirichletH {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖1 / ((beta * delta (n + 1) + beta ^ 2 / √5 : ℝ) : ℂ) ^ s‖) :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_dirichletH_term_le (by linarith))
    (summable_norm_dirichletF hs)

/-- `dirichletH s` is summable whenever `1 < \mathrm{Re}(s)`. -/
theorem summable_dirichletH {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ 1 / ((beta * delta (n + 1) + beta ^ 2 / √5 : ℝ) : ℂ) ^ s) :=
  (summable_norm_dirichletH hs).of_norm

private lemma differentiable_one_div_ofReal_cpow {r : ℝ} (hr : 0 < r) :
    Differentiable ℂ (fun s : ℂ ↦ 1 / (r : ℂ) ^ s) := by
  simpa only [one_div, Complex.cpow_neg] using
    differentiable_neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hr.ne'))

private lemma analyticOnNhd_dirichlet_halfPlane {F : ℕ → ℂ → ℂ} {u : ℝ → ℕ → ℝ}
    (hu : ∀ σ₀ : ℝ, 1 < σ₀ → Summable (u σ₀))
    (hFdiff : ∀ n : ℕ, Differentiable ℂ (F n))
    (hFle : ∀ σ₀ : ℝ, 1 < σ₀ → ∀ (n : ℕ) (w : ℂ), σ₀ < w.re → ‖F n w‖ ≤ u σ₀ n) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∑' n : ℕ, F n s) {s : ℂ | 1 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  let σ₀ : ℝ := (1 + s.re) / 2
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith [show (1 : ℝ) < s.re from hs]
  let U : Set ℂ := {w : ℂ | σ₀ < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm (hu σ₀ hσ₀)
    (fun n ↦ (hFdiff n).differentiableOn) hU (hFle σ₀ hσ₀)
  exact (hdiff.differentiableAt (hU.mem_nhds
    (by dsimp [U, σ₀]; linarith [show (1 : ℝ) < s.re from hs]))).differentiableWithinAt

/-- `dirichletF` is analytic on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem analyticOnNhd_dirichletF : AnalyticOnNhd ℂ dirichletF {s : ℂ | 1 < s.re} :=
  analyticOnNhd_dirichlet_halfPlane (u := fun σ₀ n ↦ delta (n + 1) ^ (-σ₀))
    (fun _ hσ₀ ↦ summable_delta_rpow_neg hσ₀)
    (fun n ↦ differentiable_one_div_ofReal_cpow (delta_succ_pos n))
    (fun _ _ _ _ hw ↦ norm_one_div_delta_cpow_le hw.le)

private lemma analyticOnNhd_dirichlet_ite (c : ℕ) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∑' n : ℕ,
        if zeckSuffixClass (n + 1) = c then 1 / (delta (n + 1) : ℂ) ^ s else 0)
      {s : ℂ | 1 < s.re} := by
  refine analyticOnNhd_dirichlet_halfPlane (u := fun σ₀ n ↦ delta (n + 1) ^ (-σ₀))
    (fun _ hσ₀ ↦ summable_delta_rpow_neg hσ₀) (fun n ↦ ?_) (fun _ _ n w hw ↦ ?_)
  · by_cases h : zeckSuffixClass (n + 1) = c
    · simp only [h, ↓reduceIte]; exact differentiable_one_div_ofReal_cpow (delta_succ_pos n)
    · simp only [h, ↓reduceIte]; exact differentiable_const 0
  · split_ifs
    · exact norm_one_div_delta_cpow_le hw.le
    · rw [norm_zero]; exact (Real.rpow_pos_of_pos (delta_succ_pos n) _).le

/-- `dirichletG` is analytic on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem analyticOnNhd_dirichletG : AnalyticOnNhd ℂ dirichletG {s : ℂ | 1 < s.re} :=
  analyticOnNhd_dirichlet_ite 0

/-- `dirichletI` is analytic on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem analyticOnNhd_dirichletI : AnalyticOnNhd ℂ dirichletI {s : ℂ | 1 < s.re} :=
  analyticOnNhd_dirichlet_ite 1

/-- `dirichletJ` is analytic on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem analyticOnNhd_dirichletJ : AnalyticOnNhd ℂ dirichletJ {s : ℂ | 1 < s.re} :=
  analyticOnNhd_dirichlet_ite 2

/-- `dirichletH` is analytic on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem analyticOnNhd_dirichletH : AnalyticOnNhd ℂ dirichletH {s : ℂ | 1 < s.re} :=
  analyticOnNhd_dirichlet_halfPlane (u := fun σ₀ n ↦ delta (n + 1) ^ (-σ₀))
    (fun _ hσ₀ ↦ summable_delta_rpow_neg hσ₀)
    (fun n ↦ differentiable_one_div_ofReal_cpow
      (by have := delta_succ_pos n; have := beta_pos; positivity))
    (fun _ hσ₀ _ _ hw ↦ (norm_dirichletH_term_le (by linarith)).trans
      (norm_one_div_delta_cpow_le hw.le))

/-! ### 3. Dirichlet series identities on `{s | 1 < \mathrm{Re}(s)}` -/

private lemma pnatEquiv_tsum {f : ℕ → ℂ} :
    (∑' n : ℕ, f (n + 1)) = ∑' n : {n : ℕ // 1 ≤ n}, f n.1 := by
  let e : ℕ ≃ {n : ℕ // 1 ≤ n} :=
    ⟨fun n ↦ ⟨n + 1, Nat.succ_pos n⟩, fun n ↦ n.1 - 1, fun _ ↦ by simp,
      fun n ↦ Subtype.ext (Nat.sub_add_cancel n.2)⟩
  exact e.tsum_eq (fun x ↦ f x.1)

private lemma tsum_ite_zeckSuffixClass_eq (c : ℕ) (f : ℕ → ℂ) :
    (∑' n : ℕ, if zeckSuffixClass (n + 1) = c then f (n + 1) else 0) =
      ∑' n : {n : ℕ // 1 ≤ n ∧ zeckSuffixClass n = c}, f n.1 := by
  rw [pnatEquiv_tsum (f := fun n ↦ if zeckSuffixClass n = c then f n else 0)]
  let S : Set {n : ℕ // 1 ≤ n} := {n | zeckSuffixClass n.1 = c}
  let e : {n : ℕ // 1 ≤ n ∧ zeckSuffixClass n = c} ≃ S :=
    ⟨fun n ↦ ⟨⟨n.1, n.2.1⟩, n.2.2⟩, fun n ↦ ⟨n.1.1, n.1.2, n.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have he_tsum : (∑' n : {n : ℕ // 1 ≤ n ∧ zeckSuffixClass n = c}, f n.1) = ∑' x : S, f x.1.1 :=
    e.tsum_eq (fun x : S ↦ f x.1.1)
  rw [he_tsum, tsum_subtype S (fun x : {n : ℕ // 1 ≤ n} ↦ f x.1)]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n ∈ S
  · have hn' : zeckSuffixClass n.1 = c := hn
    simp [hn, hn', Set.indicator_of_mem]
  · have hn' : zeckSuffixClass n.1 ≠ c := hn
    simp [hn, hn', Set.indicator_of_notMem]

private lemma tsum_image_eq_tsum_pred (g : ℕ → ℕ) {p : ℕ → Prop} [DecidablePred p] (f : ℕ → ℂ)
    (hg_inj : Function.Injective g) (hg_img : g '' {n : ℕ | 1 ≤ n} = {n | p n})
    (hp_pos : ∀ m, p m → 1 ≤ m) :
    (∑' n : ℕ, f (g (n + 1))) = ∑' n : ℕ, if p (n + 1) then f (n + 1) else 0 := by
  rw [pnatEquiv_tsum (f := fun n ↦ f (g n)),
    pnatEquiv_tsum (f := fun n ↦ if p n then f n else 0)]
  let e1 : {n : ℕ // 1 ≤ n} ≃ {m : ℕ // p m} :=
    Equiv.ofBijective
      (fun n ↦ ⟨g n.1, by
        have hmem : g n.1 ∈ {k | p k} := by rw [← hg_img]; exact ⟨n.1, n.2, rfl⟩
        exact hmem⟩)
      ⟨fun _ _ h ↦ Subtype.ext (hg_inj (Subtype.ext_iff.mp h)),
       fun ⟨m, hm⟩ ↦ by
         have hmem : m ∈ g '' {n : ℕ | 1 ≤ n} := by rw [hg_img]; exact hm
         rcases hmem with ⟨n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩⟩
  have he1 : (∑' n : {n : ℕ // 1 ≤ n}, f (g n.1)) = ∑' m : {m : ℕ // p m}, f m.1 :=
    e1.tsum_eq (fun m : {m : ℕ // p m} ↦ f m.1)
  let S' : Set {k : ℕ // 1 ≤ k} := {k | p k.1}
  let e2 : {m : ℕ // p m} ≃ S' :=
    ⟨fun m ↦ ⟨⟨m.1, hp_pos m.1 m.2⟩, m.2⟩, fun m ↦ ⟨m.1.1, m.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have he2 : (∑' m : {m : ℕ // p m}, f m.1) = ∑' m : S', f m.1.1 :=
    e2.tsum_eq (fun m : S' ↦ f m.1.1)
  rw [he1, he2, tsum_subtype S' (fun x : {k : ℕ // 1 ≤ k} ↦ f x.1)]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m ∈ S'
  · have hm' : p m.1 := hm; simp [hm, hm', Set.indicator_of_mem]
  · have hm' : ¬ p m.1 := hm; simp [hm, hm', Set.indicator_of_notMem]

/-- Partition identity `F(s) = G(s) + I(s) + J(s)` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem dirichletF_eq_dirichletG_add_dirichletI_add_dirichletJ {s : ℂ} (hs : 1 < s.re) :
    dirichletF s = dirichletG s + dirichletI s + dirichletJ s := by
  rw [dirichletF, dirichletG, dirichletI, dirichletJ,
    ← (summable_dirichletG hs).tsum_add (summable_dirichletI hs),
    ← ((summable_dirichletG hs).add (summable_dirichletI hs)).tsum_add (summable_dirichletJ hs)]
  refine tsum_congr fun n ↦ ?_
  have hlt := zeckSuffixClass_lt_three (n + 1)
  rcases Nat.lt_trichotomy (zeckSuffixClass (n + 1)) 1 with h0 | h1 | h2
  · simp [show zeckSuffixClass (n + 1) = 0 by omega]
  · simp [h1]
  · simp [show zeckSuffixClass (n + 1) = 2 by omega]

/-- Functional relation `F(s) = β^{-s} F(s) + G(s)` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem dirichletF_eq_beta_cpow_neg_mul_add_dirichletG {s : ℂ} (hs : 1 < s.re) :
    dirichletF s = (beta : ℂ) ^ (-s) * dirichletF s + dirichletG s := by
  have hIJ : dirichletI s + dirichletJ s = (beta : ℂ) ^ (-s) * dirichletF s := by
    rw [dirichletI, dirichletJ, ← (summable_dirichletI hs).tsum_add (summable_dirichletJ hs)]
    have htau0_sum : (beta : ℂ) ^ (-s) * dirichletF s =
        ∑' n : ℕ, 1 / (delta (tau0 (n + 1)) : ℂ) ^ s := by
      rw [dirichletF, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [delta_tau0, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg beta_pos.le
        (delta_succ_pos n).le, one_div, one_div, mul_inv, ← Complex.cpow_neg, ← Complex.cpow_neg]
    rw [htau0_sum, tsum_image_eq_tsum_pred tau0
      (p := fun k ↦ 1 ≤ k ∧ (zeckSuffixClass k = 1 ∨ zeckSuffixClass k = 2))
      (fun k ↦ 1 / (delta k : ℂ) ^ s)
      Nat.fibSuccShift_injective tau0_image_pos (fun _ hm ↦ hm.1)]
    refine tsum_congr fun n ↦ ?_
    have hlt := zeckSuffixClass_lt_three (n + 1)
    rcases Nat.lt_trichotomy (zeckSuffixClass (n + 1)) 1 with h0 | h1 | h2
    · simp [show zeckSuffixClass (n + 1) = 0 by omega]
    · simp [h1]
    · simp [show zeckSuffixClass (n + 1) = 2 by omega]
  conv_lhs => rw [dirichletF_eq_dirichletG_add_dirichletI_add_dirichletJ hs]
  rw [add_assoc, hIJ, add_comm]

/-- Rewritten relation `(1 - β^{-s}) F(s) = G(s)` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem one_sub_beta_cpow_neg_mul_dirichletF {s : ℂ} (hs : 1 < s.re) :
    (1 - (beta : ℂ) ^ (-s)) * dirichletF s = dirichletG s := by
  linear_combination dirichletF_eq_beta_cpow_neg_mul_add_dirichletG hs

private lemma dirichlet_tau0_iter_sum {s : ℂ} (hs : 1 < s.re) (a c : ℕ)
    (e : (ℕ × {k : ℕ // 1 ≤ k ∧ zeckSuffixClass k = 0}) ≃
      {n : ℕ // 1 ≤ n ∧ zeckSuffixClass n = c})
    (he : ∀ m k, (e (m, k)).1 = (tau0^[2 * m + a]) k.1) :
    (∑' n : ℕ, if zeckSuffixClass (n + 1) = c then 1 / (delta (n + 1) : ℂ) ^ s else 0) =
      ((beta : ℂ) ^ (-(a : ℂ) * s) / (1 - (beta : ℂ) ^ (-2 * s))) * dirichletG s := by
  have hr_norm : ‖(beta : ℂ) ^ (-2 * s)‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos beta_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_beta (by simp; linarith)
  have hgeom : Summable (fun m : ℕ ↦
      ‖(beta : ℂ) ^ (-(a : ℂ) * s) * ((beta : ℂ) ^ (-2 * s)) ^ m‖) := by
    simp only [norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hr_norm).mul_left _
  have hG_sub : Summable (fun k : {k : ℕ // 1 ≤ k ∧ zeckSuffixClass k = 0} ↦
      ‖1 / (delta k.1 : ℂ) ^ s‖) := by
    refine ((summable_norm_dirichletG hs).comp_injective
      (i := fun k : {k : ℕ // 1 ≤ k ∧ zeckSuffixClass k = 0} ↦ k.1 - 1)
      (hi := fun a b h ↦ Subtype.ext (by
        have ha := a.2.1; have hb := b.2.1; dsimp at h; omega))).congr fun k ↦ ?_
    have hk1 : k.1 - 1 + 1 = k.1 := Nat.sub_add_cancel k.2.1
    have hkd : zeckSuffixClass k.1 = 0 := k.2.2
    simp [hk1, hkd]
  rw [tsum_ite_zeckSuffixClass_eq c (fun n ↦ 1 / (delta n : ℂ) ^ s),
    ← e.tsum_eq (fun x : {n : ℕ // 1 ≤ n ∧ zeckSuffixClass n = c} ↦ 1 / (delta x.1 : ℂ) ^ s)]
  have hterm : ∀ p : ℕ × {k : ℕ // 1 ≤ k ∧ zeckSuffixClass k = 0},
      1 / (delta (e p).1 : ℂ) ^ s =
        ((beta : ℂ) ^ (-(a : ℂ) * s) * ((beta : ℂ) ^ (-2 * s)) ^ p.1) *
          (1 / (delta p.2.1 : ℂ) ^ s) := by
    rintro ⟨m, ⟨k, hk, hkd⟩⟩
    have hmul_im : (Complex.log (beta : ℂ) * ((2 * m + a : ℕ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_log beta_pos.le]; norm_cast
    rw [he m ⟨k, hk, hkd⟩, delta_iterate_tau0, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (pow_pos beta_pos _).le (delta_pos hk).le,
      one_div, one_div, mul_inv, Complex.ofReal_pow, ← Complex.cpow_natCast (beta : ℂ),
      ← Complex.cpow_mul (x := (beta : ℂ)) (y := ((2 * m + a : ℕ) : ℂ)) (z := s)
        (by rw [hmul_im]; linarith [Real.pi_pos]) (by rw [hmul_im]; exact Real.pi_pos.le),
      ← Complex.cpow_neg, ← Complex.cpow_neg]
    have hpow : (beta : ℂ) ^ (-(((2 * m + a : ℕ) : ℂ) * s)) =
        (beta : ℂ) ^ (-(a : ℂ) * s) * ((beta : ℂ) ^ (-2 * s)) ^ m := by
      rw [show (-2 * s : ℂ) = -(2 * s) by ring, ← beta_cpow_neg_mul_nat m (2 * s),
        show (-(a : ℂ) * s) = -((a : ℂ) * s) by ring,
        show (-(m : ℂ) * (2 * s)) = -((m : ℂ) * (2 * s)) by ring, ← beta_cpow_neg_add]
      congr 1; push_cast; ring
    rw [hpow]
  simp_rw [hterm]
  rw [← tsum_mul_tsum_of_summable_norm hgeom hG_sub, tsum_mul_left,
    tsum_geometric_of_norm_lt_one hr_norm, dirichletG,
    tsum_ite_zeckSuffixClass_eq 0 (fun n ↦ 1 / (delta n : ℂ) ^ s)]
  ring

/-- Geometric-series relation `I(s) = (β^{-s} / (1 - β^{-2s})) G(s)`
on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem dirichletI_eq_mul_dirichletG {s : ℂ} (hs : 1 < s.re) :
    dirichletI s = ((beta : ℂ) ^ (-s) / (1 - (beta : ℂ) ^ (-2 * s))) * dirichletG s := by
  rw [dirichletI]
  simpa using dirichlet_tau0_iter_sum hs 1 1 equivZeckSuffixClassOne
    (fun m k ↦ equivZeckSuffixClassOne_apply (m, k))

/-- Geometric-series relation `J(s) = (β^{-2s} / (1 - β^{-2s})) G(s)`
on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem dirichletJ_eq_mul_dirichletG {s : ℂ} (hs : 1 < s.re) :
    dirichletJ s = ((beta : ℂ) ^ (-2 * s) / (1 - (beta : ℂ) ^ (-2 * s))) * dirichletG s := by
  rw [dirichletJ]
  simpa [show (-(2 : ℂ) * s) = -2 * s by ring] using
    dirichlet_tau0_iter_sum hs 2 2 equivZeckSuffixClassTwo
      (fun m k ↦ (equivZeckSuffixClassTwo_apply (m, k)).trans (by ring_nf))

private lemma tau1_image_pos_eq' :
    tau1 '' {n : ℕ | 1 ≤ n} =
      {n : ℕ | (1 ≤ n ∧ zeckSuffixClass n = 2) ∨ (2 ≤ n ∧ zeckSuffixClass n = 0)} := by
  have hsplit : {n : ℕ | 1 ≤ n} = {n : ℕ | 1 ≤ n ∧ zeckSuffixClass n = 0} ∪
      {n : ℕ | 1 ≤ n ∧ (zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2)} := by
    ext n; have := zeckSuffixClass_lt_three n; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
  rw [hsplit, Set.image_union, tau1_image_zero, tau1_image_one_or_two]
  ext n; simp only [Set.mem_union, Set.mem_ofPred_eq]

/-- Relation `H(s) = J(s) + G(s) - δ(1)^{-s}` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem dirichletH_eq_dirichletJ_add_dirichletG_sub {s : ℂ} (hs : 1 < s.re) :
    dirichletH s = dirichletJ s + dirichletG s - (delta 1 : ℂ) ^ (-s) := by
  have hG_split : dirichletG s - (delta 1 : ℂ) ^ (-s) =
      ∑' n : ℕ, if 2 ≤ n + 1 ∧ zeckSuffixClass (n + 1) = 0 then
        1 / (delta (n + 1) : ℂ) ^ s else 0 := by
    have hsum2 : Summable (fun n : ℕ ↦
        if 2 ≤ n + 1 ∧ zeckSuffixClass (n + 1) = 0 then
          1 / (delta (n + 1) : ℂ) ^ s else 0) :=
      .of_norm_bounded (summable_norm_dirichletG hs) fun n ↦ by
        by_cases h0 : zeckSuffixClass (n + 1) = 0
        · simp only [h0, and_true, ↓reduceIte]; split_ifs <;> simp
        · simp [h0]
    rw [dirichletG, (summable_dirichletG hs).tsum_eq_zero_add, hsum2.tsum_eq_zero_add]
    simp only [zero_add, zeckSuffixClass_one, ↓reduceIte, one_div_ofReal_cpow_eq_cpow_neg,
      add_sub_cancel_left]
    have hfalse : ¬ (2 ≤ 1) := by omega
    simp only [hfalse, false_and, ↓reduceIte, zero_add]
    refine tsum_congr fun n ↦ ?_
    have h2 : 2 ≤ n + 1 + 1 := by omega
    simp [h2]
  have hH_tau1 : dirichletH s = ∑' n : ℕ, 1 / (delta (tau1 (n + 1)) : ℂ) ^ s := by
    rw [dirichletH]; refine tsum_congr fun n ↦ by rw [delta_tau1]
  rw [hH_tau1, tsum_image_eq_tsum_pred tau1
    (p := fun k ↦ (1 ≤ k ∧ zeckSuffixClass k = 2) ∨ (2 ≤ k ∧ zeckSuffixClass k = 0))
    (fun k ↦ 1 / (delta k : ℂ) ^ s)
    tau1_injective tau1_image_pos_eq' (fun _ hm ↦ by rcases hm with h | h <;> omega),
    add_sub_assoc, hG_split, dirichletJ, ← (summable_dirichletJ hs).tsum_add ?_]
  · refine tsum_congr fun n ↦ ?_
    have hlt := zeckSuffixClass_lt_three (n + 1)
    by_cases h2 : 2 ≤ n + 1
    · rcases Nat.lt_trichotomy (zeckSuffixClass (n + 1)) 1 with h0 | h1 | h2'
      · simp [show zeckSuffixClass (n + 1) = 0 by omega, h2]
      · simp [h1]
      · simp [show zeckSuffixClass (n + 1) = 2 by omega]
    · have hn0 : n = 0 := by omega
      subst hn0; simp [zeckSuffixClass_one]
  · refine .of_norm_bounded (summable_norm_dirichletG hs) fun n ↦ ?_
    by_cases h0 : zeckSuffixClass (n + 1) = 0
    · simp only [h0, and_true, ↓reduceIte]; split_ifs <;> simp
    · simp [h0]

/-- Relation `(1 - β^{-s}) F(s) = (1 - β^{-2s}) (H(s) + δ(1)^{-s})` on
`{s | 1 < \mathrm{Re}(s)}`. -/
theorem one_sub_beta_cpow_neg_mul_dirichletF_eq_dirichletH {s : ℂ} (hs : 1 < s.re) :
    (1 - (beta : ℂ) ^ (-s)) * dirichletF s =
      (1 - (beta : ℂ) ^ (-2 * s)) * dirichletH s +
        (1 - (beta : ℂ) ^ (-2 * s)) * (delta 1 : ℂ) ^ (-s) := by
  have h1 := one_sub_beta_cpow_neg_mul_dirichletF hs
  have h2 := dirichletJ_eq_mul_dirichletG hs
  have h3 := dirichletH_eq_dirichletJ_add_dirichletG_sub hs
  have hne : 1 - (beta : ℂ) ^ (-2 * s) ≠ 0 := one_sub_beta_cpow_neg_two_mul_ne_zero (by linarith)
  set z := (beta : ℂ) ^ (-2 * s)
  set G := dirichletG s
  set H := dirichletH s
  set D := (delta 1 : ℂ) ^ (-s)
  rw [h2] at h3
  have hG : G = (1 - z) * (H + D) := by
    have h4 : H + D = (z / (1 - z) + 1) * G := by linear_combination h3
    rw [h4]; field_simp; ring
  rw [h1, hG]; ring

/-- Expansion of `H(s)` as `β^{-s} F(s) + β^{-s} ∑_{m ≥ 1} (β/√5)^m choose(-s, m) F(s + m)` on
`{s | 1 < \mathrm{Re}(s)}`. -/
theorem dirichletH_eq_beta_cpow_neg_mul_dirichletF_add_tsum {s : ℂ} (hs : 1 < s.re) :
    dirichletH s = (beta : ℂ) ^ (-s) * dirichletF s +
      (beta : ℂ) ^ (-s) * ∑' m : ℕ, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1) *
        dirichletF (s + (m + 1 : ℕ)) := by
  let r₀ : ℝ := beta / √5
  let F : ℕ → ℕ → ℂ := fun n m ↦
    ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1) /
      (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ))
  have hF_summable : Summable (Function.uncurry F) := by
    have hm_sum : Summable (fun m : ℕ ↦ ‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1)) :=
      (summable_choose_neg_mul_pow s beta_div_sqrt_five_pos
        beta_div_sqrt_five_lt_one).comp_injective Nat.succ_injective
    refine .of_norm_bounded ((summable_delta_rpow_neg hs).mul_of_nonneg hm_sum
      (fun n ↦ (Real.rpow_pos_of_pos (delta_succ_pos n) _).le)
      (fun _ ↦ by positivity)) fun p ↦ ?_
    dsimp [Function.uncurry, F]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos beta_div_sqrt_five_pos, Complex.norm_cpow_eq_rpow_re_of_pos (delta_succ_pos p.1),
      div_eq_mul_inv, ← Real.rpow_neg (delta_succ_pos p.1).le]
    have hre : s.re ≤ (s + (p.2 + 1 : ℕ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith
    have hpow : delta (p.1 + 1) ^ (-(s + (p.2 + 1 : ℕ)).re) ≤ delta (p.1 + 1) ^ (-s.re) := by
      rw [Real.rpow_neg (delta_succ_pos p.1).le, Real.rpow_neg (delta_succ_pos p.1).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (delta_succ_pos p.1) _)
        (Real.rpow_le_rpow_of_exponent_le (one_lt_delta_succ p.1).le hre)
    have hnn : 0 ≤ delta (p.1 + 1) ^ (-(s + (p.2 + 1 : ℕ)).re) :=
      (Real.rpow_pos_of_pos (delta_succ_pos p.1) _).le
    calc r₀ ^ (p.2 + 1) * ‖Ring.choose (-s) (p.2 + 1)‖ *
          delta (p.1 + 1) ^ (-(s + (p.2 + 1 : ℕ)).re)
        ≤ (‖Ring.choose (-s) (p.2 + 1)‖ * r₀ ^ (p.2 + 1)) * delta (p.1 + 1) ^ (-s.re) := by
          rw [mul_comm (r₀ ^ _)]; gcongr
      _ = delta (p.1 + 1) ^ (-s.re) * (‖Ring.choose (-s) (p.2 + 1)‖ * r₀ ^ (p.2 + 1)) := by ring
  have hterm : ∀ n : ℕ, 1 / ((beta * delta (n + 1) + beta ^ 2 / √5 : ℝ) : ℂ) ^ s =
      (beta : ℂ) ^ (-s) * (1 / (delta (n + 1) : ℂ) ^ s + ∑' m : ℕ, F n m) := fun n ↦ by
    let u : ℝ := (beta / √5) / delta (n + 1)
    have hu_lt : |u| < 1 := by
      rw [abs_of_pos (div_pos beta_div_sqrt_five_pos (delta_succ_pos n)),
        div_lt_one (delta_succ_pos n)]
      exact beta_div_sqrt_five_lt_one.trans (one_lt_delta_succ n)
    have h1u_pos : 0 < 1 + u := by linarith [(abs_lt.mp hu_lt).1]
    have hsplit : beta * delta (n + 1) + beta ^ 2 / √5 = beta * delta (n + 1) * (1 + u) := by
      have hd0 := (delta_succ_pos n).ne'; dsimp [u]; field_simp
    have hpow : 1 / ((beta * delta (n + 1) + beta ^ 2 / √5 : ℝ) : ℂ) ^ s =
        (beta : ℂ) ^ (-s) * (1 / (delta (n + 1) : ℂ) ^ s * (1 + (u : ℂ)) ^ (-s)) := by
      rw [hsplit, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
        (mul_pos beta_pos (delta_succ_pos n)).le h1u_pos.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg beta_pos.le (delta_succ_pos n).le,
        Complex.ofReal_add, Complex.ofReal_one, one_div, one_div, mul_inv, mul_inv,
        ← Complex.cpow_neg (beta : ℂ) s, ← Complex.cpow_neg (delta (n + 1) : ℂ) s,
        ← Complex.cpow_neg (1 + (u : ℂ)) s]
      ring
    rw [hpow]
    congr 1
    have h1u : (1 + (u : ℂ)) ^ (-s) =
        1 + ∑' m : ℕ, Ring.choose (-s) (m + 1) * (u : ℂ) ^ (m + 1) := by
      linear_combination one_add_ofReal_cpow_neg_sub_one_eq_tsum s hu_lt
    rw [h1u, mul_add, mul_one, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have hd0 : (delta (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (delta_succ_pos n).ne'
    have hpow_add : (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ)) =
        (delta (n + 1) : ℂ) ^ s * (delta (n + 1) : ℂ) ^ (m + 1) := by
      rw [Complex.cpow_add _ _ hd0, Complex.cpow_natCast]
    have hu_cast : (u : ℂ) = ((beta / √5 : ℝ) : ℂ) / (delta (n + 1) : ℂ) := by
      dsimp [u]; push_cast; rfl
    dsimp [F]; rw [hu_cast, div_pow, hpow_add]; ring
  have hadd_tsum := (summable_dirichletF hs).tsum_add hF_summable.prod
  have hcomm := hF_summable.tsum_comm
  dsimp [Function.uncurry] at hadd_tsum hcomm
  rw [dirichletH]
  simp_rw [hterm]
  rw [tsum_mul_left, hadd_tsum, mul_add, dirichletF, add_right_inj]
  congr 1
  rw [← hcomm]
  refine tsum_congr fun m ↦ ?_
  dsimp [F]
  simp_rw [div_eq_mul_inv, tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ (one_div _).symm

/-- Functional equation of `dirichletF` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem denomF_mul_dirichletF_eq {s : ℂ} (hs : 1 < s.re) :
    denomF s * dirichletF s =
      ((beta : ℂ) ^ (-s) - (beta : ℂ) ^ (-3 * s)) *
        (∑' m : ℕ, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1) *
          dirichletF (s + (m + 1 : ℕ))) +
      (1 - (beta : ℂ) ^ (-2 * s)) * (delta 1 : ℂ) ^ (-s) := by
  have h5 := one_sub_beta_cpow_neg_mul_dirichletF_eq_dirichletH hs
  have h6 := dirichletH_eq_beta_cpow_neg_mul_dirichletF_add_tsum hs
  have h3mul : (1 - (beta : ℂ) ^ (-2 * s)) * (beta : ℂ) ^ (-s) =
      (beta : ℂ) ^ (-s) - (beta : ℂ) ^ (-3 * s) := by
    rw [beta_cpow_neg_two_mul, beta_cpow_neg_three_mul]; ring
  rw [h6] at h5
  set S := ∑' m : ℕ, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1) *
    dirichletF (s + (m + 1 : ℕ))
  set F := dirichletF s
  have h5' : (1 - (beta : ℂ) ^ (-s)) * F =
      ((beta : ℂ) ^ (-s) - (beta : ℂ) ^ (-3 * s)) * F +
      ((beta : ℂ) ^ (-s) - (beta : ℂ) ^ (-3 * s)) * S +
      (1 - (beta : ℂ) ^ (-2 * s)) * (delta 1 : ℂ) ^ (-s) := by
    linear_combination h5 + h3mul * F + h3mul * S
  rw [denomF]
  linear_combination h5'

end Papers.arxiv_2106_05672
