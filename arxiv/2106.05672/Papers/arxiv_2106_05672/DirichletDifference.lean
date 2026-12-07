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

public import Papers.arxiv_2106_05672.DirichletContinuation

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Meromorphic.Order

/-!
# Parametric Difference Dirichlet Series `K_{a,b}^{(i)}(s)` (Proposition 7)

This module proves Proposition 7 of `arXiv:2106.05672v2`: for real parameters `a, b` with `a ≠ 0`
and `|b| ≤ |a|`, and `i ∈ {0, 1, 2, 3}`, the parametric difference Dirichlet series
`K_{a,b}^{(i)}(s) = ∑_{n ≥ 1, d(n) = i} ((a δ(n))^{-s} - (a δ(n) + b)^{-s})` (with
`K_{a,b}^{(3)} = ∑_{i=0}^2 K_{a,b}^{(i)}`) converges absolutely and is analytic on
`{s | 0 < \mathrm{Re}(s)}`, admits a global meromorphic continuation `meroK a b i` to `ℂ`, and
satisfies the exact `s → 0` limits `(b / a) (1 - β⁻¹)`, `(b / a) (1 - β⁻¹)`,
`(b / a) (β⁻¹ - β⁻²)`, and `b / a` for `i = 0, 1, 2, 3`.

## Main declarations

* `Papers.arxiv_2106_05672.meroK`: global meromorphic continuation of `dirichletK a b i`.
* `Papers.arxiv_2106_05672.summable_norm_dirichletK_pos_re`,
  `Papers.arxiv_2106_05672.analyticOnNhd_dirichletK_pos_re`: absolute convergence and analyticity
  of `dirichletK a b i` on `{s | 0 < \mathrm{Re}(s)}`.
* `Papers.arxiv_2106_05672.dirichletK_eq_neg_cpow_mul_tsum`: binomial expansion (Eq. (10))
  expressing `dirichletK a b i s` in terms of `dirichletG/I/J(s + m)` on
  `{s | 0 < \mathrm{Re}(s)}`.
* `Papers.arxiv_2106_05672.meromorphicNFOn_meroK`,
  `Papers.arxiv_2106_05672.meroK_eqOn_dirichletK`: global meromorphic continuation of
  `K_{a,b}^{(i)}` to `ℂ` agreeing with `dirichletK a b i` on `{s | 0 < \mathrm{Re}(s)}`.
* `Papers.arxiv_2106_05672.tendsto_meroK_zero_zero`,
  `Papers.arxiv_2106_05672.tendsto_meroK_one_zero`,
  `Papers.arxiv_2106_05672.tendsto_meroK_two_zero`,
  `Papers.arxiv_2106_05672.tendsto_meroK_three_zero`: limits as `s → 0` (Equations (11)–(13)
  and Proposition 7), together with analyticity and exact values at `s = 0`.

## Source correspondence

* Section 4, Proposition 7 and Equations (10)–(13)
  (`g0_5_.tex`, lines 356–405).
-/

public section

namespace Papers.arxiv_2106_05672

open scoped Topology Real
open Complex Filter Set

/-! ### 1. Component selectors and elementary `cpow` helpers for `a * δ(n)` -/

/-- Auxiliary Dirichlet series `X^{(i)}` equal to `G`, `I`, `J` for `i = 0, 1, 2`. -/
noncomputable def dirichletX (i : ℕ) : ℂ → ℂ :=
  match i with
  | 0 => dirichletG
  | 1 => dirichletI
  | 2 => dirichletJ
  | _ => 0

/-- Global meromorphic continuation `meroX i` of `dirichletX i`. -/
noncomputable def meroX (i : ℕ) : ℂ → ℂ :=
  match i with
  | 0 => meroG
  | 1 => meroI
  | 2 => meroJ
  | _ => 0

/-- Canonical global meromorphic continuation of `dirichletK a b i` from
`{s | 1 < \mathrm{Re}(s)}`. -/
noncomputable def meroK (a b : ℝ) (i : ℕ) : ℂ → ℂ :=
  TauCeti.meromorphicContinuation 1 (dirichletK a b i)

private lemma delta_one_pos : 0 < delta 1 := by
  simpa using delta_succ_pos 0

private lemma delta_one_le_delta_succ (n : ℕ) : delta 1 ≤ delta (n + 1) :=
  strictMono_delta.monotone (Nat.succ_pos n)

private lemma dirichletX_eq_tsum {i : ℕ} (hi : i < 3) (s : ℂ) :
    dirichletX i s =
      ∑' n : ℕ, if zeckSuffixClass (n + 1) = i then 1 / (delta (n + 1) : ℂ) ^ s else 0 := by
  rcases Nat.lt_trichotomy i 1 with h0 | h1 | h2
  · have hi0 : i = 0 := by omega
    subst hi0; exact dirichletG_def s
  · subst h1; exact dirichletI_def s
  · have hi2 : i = 2 := by omega
    subst hi2; exact dirichletJ_def s

private lemma summable_norm_dirichletX {s : ℂ} (hs : 1 < s.re) (i : ℕ) :
    Summable (fun n : ℕ ↦
      ‖if zeckSuffixClass (n + 1) = i then 1 / (delta (n + 1) : ℂ) ^ s else 0‖) := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (summable_norm_dirichletF hs)
  split_ifs <;> simp

private lemma norm_dirichletX_shift_le {i : ℕ} (hi : i < 3) {σ₀ : ℝ} (hσ₀ : 1 < σ₀)
    (m : ℕ) {w : ℂ} (hw : σ₀ + (m : ℝ) ≤ w.re) :
    ‖dirichletX i w‖ ≤ (∑' n : ℕ, delta (n + 1) ^ (-σ₀)) * ((delta 1)⁻¹) ^ m := by
  have hre1 : 1 < w.re := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
  rw [dirichletX_eq_tsum hi, ← tsum_mul_right]
  calc ‖∑' n : ℕ, if zeckSuffixClass (n + 1) = i then 1 / (delta (n + 1) : ℂ) ^ w else 0‖
      ≤ ∑' n : ℕ, ‖if zeckSuffixClass (n + 1) = i then 1 / (delta (n + 1) : ℂ) ^ w else 0‖ :=
        norm_tsum_le_tsum_norm (summable_norm_dirichletX hre1 i)
    _ ≤ ∑' n : ℕ, delta (n + 1) ^ (-σ₀) * ((delta 1)⁻¹) ^ m := by
        refine (summable_norm_dirichletX hre1 i).tsum_le_tsum (fun n ↦ ?_)
          ((summable_delta_rpow_neg hσ₀).mul_right _)
        split_ifs
        · calc ‖1 / (delta (n + 1) : ℂ) ^ w‖
              ≤ delta (n + 1) ^ (-(σ₀ + (m : ℝ))) := norm_one_div_delta_cpow_le hw
            _ = delta (n + 1) ^ (-σ₀) * delta (n + 1) ^ (-(m : ℝ)) := by
                rw [show -(σ₀ + (m : ℝ)) = -σ₀ + -(m : ℝ) by ring,
                  Real.rpow_add (delta_succ_pos n)]
            _ ≤ delta (n + 1) ^ (-σ₀) * ((delta 1)⁻¹) ^ m := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos (delta_succ_pos n) _).le
                rw [Real.rpow_neg (delta_succ_pos n).le, Real.rpow_natCast, ← inv_pow]
                exact pow_le_pow_left₀ (inv_nonneg.mpr (delta_succ_pos n).le)
                  ((inv_le_inv₀ (delta_succ_pos n) delta_one_pos).mpr (delta_one_le_delta_succ n)) m
        · rw [norm_zero]
          exact mul_nonneg (Real.rpow_pos_of_pos (delta_succ_pos n) _).le
            (pow_nonneg inv_delta_one_pos.le _)

private lemma meromorphicNFOn_meroX {i : ℕ} (hi : i < 3) : MeromorphicNFOn (meroX i) univ := by
  rcases Nat.lt_trichotomy i 1 with h0 | h1 | h2
  · have hi0 : i = 0 := by omega
    subst hi0; exact meromorphicNFOn_meroG
  · subst h1; exact meromorphicNFOn_meroI
  · have hi2 : i = 2 := by omega
    subst hi2; exact meromorphicNFOn_meroJ

private lemma meroX_eqOn_dirichletX {i : ℕ} (hi : i < 3) :
    EqOn (meroX i) (dirichletX i) {s : ℂ | 1 < s.re} := by
  rcases Nat.lt_trichotomy i 1 with h0 | h1 | h2
  · have hi0 : i = 0 := by omega
    subst hi0; exact meroG_eqOn_dirichletG
  · subst h1; exact meroI_eqOn_dirichletI
  · have hi2 : i = 2 := by omega
    subst hi2; exact meroJ_eqOn_dirichletJ

private lemma analyticOnNhd_meroX_pos_re {i : ℕ} (hi : i < 3) :
    AnalyticOnNhd ℂ (meroX i) ({s : ℂ | 0 < s.re} \ {1}) := by
  rcases Nat.lt_trichotomy i 1 with h0 | h1 | h2
  · have hi0 : i = 0 := by omega
    subst hi0; exact analyticOnNhd_meroG_pos_re
  · subst h1; exact analyticOnNhd_meroI_pos_re
  · have hi2 : i = 2 := by omega
    subst hi2; exact analyticOnNhd_meroJ_pos_re

private lemma tendsto_sub_one_mul_meroX_one {i : ℕ} (hi : i < 3) :
    Tendsto (fun s : ℂ ↦ (s - 1) * meroX i s) (𝓝[≠] 1)
      (𝓝 (TauCeti.Contour.residue (meroX i) 1)) := by
  rcases Nat.lt_trichotomy i 1 with h0 | h1 | h2
  · have hi0 : i = 0 := by omega
    subst hi0
    change Tendsto (fun s : ℂ ↦ (s - 1) * meroG s) (𝓝[≠] 1)
      (𝓝 (TauCeti.Contour.residue meroG 1))
    rw [residue_meroG_one]; exact tendsto_sub_one_mul_meroG_one
  · subst h1
    change Tendsto (fun s : ℂ ↦ (s - 1) * meroI s) (𝓝[≠] 1)
      (𝓝 (TauCeti.Contour.residue meroI 1))
    rw [residue_meroI_one]; exact tendsto_sub_one_mul_meroI_one
  · have hi2 : i = 2 := by omega
    subst hi2
    change Tendsto (fun s : ℂ ↦ (s - 1) * meroJ s) (𝓝[≠] 1)
      (𝓝 (TauCeti.Contour.residue meroJ 1))
    rw [residue_meroJ_one]; exact tendsto_sub_one_mul_meroJ_one

private lemma abs_div_mul_delta_lt_one {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) (n : ℕ) :
    |b / (a * delta (n + 1))| < 1 := by
  have hd : 1 < delta (n + 1) := one_lt_delta_succ n
  have hd0 : 0 < delta (n + 1) := delta_succ_pos n
  rw [abs_div, abs_mul, abs_of_pos hd0, div_lt_one (mul_pos (abs_pos.mpr ha) hd0)]
  nlinarith [abs_pos.mpr ha]

private lemma abs_div_le_one {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) :
    |b / a| ≤ 1 := by
  rw [abs_div, div_le_one (abs_pos.mpr ha)]; exact hab

private lemma ofReal_mul_pos_cpow {x y : ℝ} (hx : x ≠ 0) (hy : 0 < y) (w : ℂ) :
    ((x * y : ℝ) : ℂ) ^ w = (x : ℂ) ^ w * (y : ℂ) ^ w := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxy0 : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hx hy.ne')
  have harg : -Real.pi < (x : ℂ).arg + (y : ℂ).arg ∧ (x : ℂ).arg + (y : ℂ).arg ≤ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy.le, add_zero]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  rw [Complex.cpow_def_of_ne_zero hxy0, Complex.cpow_def_of_ne_zero hx0,
    Complex.cpow_def_of_ne_zero hy0, ← Complex.exp_add, ← add_mul,
    Complex.ofReal_mul, Complex.log_mul hx0 hy0 harg]

private lemma term_dirichletK_eq_neg_mul_tsum {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    (n : ℕ) (s : ℂ) :
    1 / ((a * delta (n + 1) : ℝ) : ℂ) ^ s - 1 / ((a * delta (n + 1) + b : ℝ) : ℂ) ^ s =
      -(a : ℂ) ^ (-s) * ∑' m : ℕ, Ring.choose (-s) (m + 1) * ((b / a : ℝ) : ℂ) ^ (m + 1) /
        (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ)) := by
  let u : ℝ := b / (a * delta (n + 1))
  have hu_lt : |u| < 1 := abs_div_mul_delta_lt_one ha hab n
  have h1u_pos : 0 < 1 + u := by linarith [(abs_lt.mp hu_lt).1]
  have hd0 : (delta (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (delta_succ_pos n).ne'
  have hsplit : a * delta (n + 1) + b = (a * delta (n + 1)) * (1 + u) := by
    have hd_ne := (delta_succ_pos n).ne'
    dsimp [u]; field_simp
  have h1 : 1 / ((a * delta (n + 1) : ℝ) : ℂ) ^ s =
      (a : ℂ) ^ (-s) * (1 / (delta (n + 1) : ℂ) ^ s) := by
    rw [ofReal_mul_pos_cpow ha (delta_succ_pos n), one_div, one_div, mul_inv, ← Complex.cpow_neg]
  have h2 : 1 / ((a * delta (n + 1) + b : ℝ) : ℂ) ^ s =
      (a : ℂ) ^ (-s) * (1 / (delta (n + 1) : ℂ) ^ s) * (1 + (u : ℂ)) ^ (-s) := by
    rw [hsplit, ofReal_mul_pos_cpow (mul_ne_zero ha (delta_succ_pos n).ne') h1u_pos,
      one_div, mul_inv, ← one_div, h1, ← Complex.cpow_neg,
      Complex.ofReal_add, Complex.ofReal_one]
  rw [h1, h2]
  have h1u : (1 + (u : ℂ)) ^ (-s) =
      1 + ∑' m : ℕ, Ring.choose (-s) (m + 1) * (u : ℂ) ^ (m + 1) := by
    linear_combination one_add_ofReal_cpow_neg_sub_one_eq_tsum s hu_lt
  rw [h1u]
  have hdiff : (a : ℂ) ^ (-s) * (1 / (delta (n + 1) : ℂ) ^ s) -
      (a : ℂ) ^ (-s) * (1 / (delta (n + 1) : ℂ) ^ s) *
        (1 + ∑' m : ℕ, Ring.choose (-s) (m + 1) * (u : ℂ) ^ (m + 1)) =
      -(a : ℂ) ^ (-s) * ((1 / (delta (n + 1) : ℂ) ^ s) *
        ∑' m : ℕ, Ring.choose (-s) (m + 1) * (u : ℂ) ^ (m + 1)) := by ring
  rw [hdiff, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hu_cast : (u : ℂ) = ((b / a : ℝ) : ℂ) / (delta (n + 1) : ℂ) := by
    dsimp [u]; rw [div_mul_eq_div_div]; push_cast; rfl
  have hpow_add : (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ)) =
      (delta (n + 1) : ℂ) ^ s * (delta (n + 1) : ℂ) ^ (m + 1) := by
    rw [Complex.cpow_add _ _ hd0, Complex.cpow_natCast]
  rw [hu_cast, div_pow, hpow_add]
  field_simp

/-! ### 2. Binomial expansion, convergence, and analyticity on `{s | 0 < \mathrm{Re}(s)}` -/

private lemma summable_choose_neg_mul_pow_le_one (s : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun m : ℕ ↦ ‖Ring.choose (-s) (m + 1)‖ * r ^ (m + 1) * q ^ (m + 1)) := by
  have hprod : 0 < r * q ∨ r = 0 := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · exact Or.inr rfl
    · exact Or.inl (mul_pos hr_pos hq0)
  rcases hprod with hrq0 | rfl
  · have hrq1 : r * q < 1 := by nlinarith
    refine ((summable_choose_neg_mul_pow s hrq0 hrq1).comp_injective Nat.succ_injective).congr
      fun m ↦ ?_
    dsimp; rw [mul_pow]; ring
  · refine (summable_zero (α := ℝ)).congr fun m ↦ by simp

/-- Binomial series expansion expressing `dirichletK a b i s` on `{s | 0 < \mathrm{Re}(s)}` in
terms of `dirichletX i (s + m + 1)`. -/
theorem dirichletK_eq_neg_cpow_mul_tsum {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    {i : ℕ} (hi : i < 3) {s : ℂ} (hs : 0 < s.re) :
    dirichletK a b i s =
      -(a : ℂ) ^ (-s) * ∑' m : ℕ, Ring.choose (-s) (m + 1) * ((b / a : ℝ) : ℂ) ^ (m + 1) *
        dirichletX i (s + (m + 1 : ℕ)) := by
  let r₀ : ℝ := |b / a|
  let q₀ : ℝ := (delta 1)⁻¹
  have hq_nn : ∀ m : ℕ, 0 ≤ q₀ ^ (m + 1) := fun m ↦ pow_nonneg inv_delta_one_pos.le _
  have hr_nn : ∀ m : ℕ, 0 ≤ r₀ ^ (m + 1) := fun m ↦ pow_nonneg (abs_nonneg _) _
  let F : ℕ → ℕ → ℂ := fun n m ↦
    if zeckSuffixClass (n + 1) = i then
      Ring.choose (-s) (m + 1) * ((b / a : ℝ) : ℂ) ^ (m + 1) /
        (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ))
    else 0
  have hF_summable : Summable (Function.uncurry F) := by
    have hm_sum : Summable (fun m : ℕ ↦
        delta 1 * (‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1) * q₀ ^ (m + 1))) :=
      (summable_choose_neg_mul_pow_le_one s (abs_nonneg _) (abs_div_le_one ha hab)
        inv_delta_one_pos inv_delta_one_lt_one).mul_left (delta 1)
    refine .of_norm_bounded ((summable_delta_rpow_neg (by linarith : 1 < s.re + 1)).mul_of_nonneg
      hm_sum (fun n ↦ (Real.rpow_pos_of_pos (delta_succ_pos n) _).le)
      (fun m ↦ mul_nonneg delta_one_pos.le
        (mul_nonneg (mul_nonneg (norm_nonneg _) (hr_nn m)) (hq_nn m)))) fun p ↦ ?_
    dsimp [Function.uncurry, F]
    have := hr_nn p.2; have := hq_nn p.2
    split_ifs
    · rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (delta_succ_pos p.1), div_eq_mul_inv,
        ← Real.rpow_neg (delta_succ_pos p.1).le]
      have hpow1 : delta (p.1 + 1) ^ (-(s + (p.2 + 1 : ℕ)).re) =
          delta (p.1 + 1) ^ (-(s.re + 1)) * delta (p.1 + 1) ^ (-(p.2 : ℝ)) := by
        rw [← Real.rpow_add (delta_succ_pos p.1)]
        congr 1
        simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
        ring
      have hpow2 : delta (p.1 + 1) ^ (-(p.2 : ℝ)) ≤ q₀ ^ p.2 := by
        rw [Real.rpow_neg (delta_succ_pos p.1).le, Real.rpow_natCast, ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (delta_succ_pos p.1).le)
          ((inv_le_inv₀ (delta_succ_pos p.1) delta_one_pos).mpr (delta_one_le_delta_succ p.1)) _
      have hq_eq : q₀ ^ p.2 = delta 1 * q₀ ^ (p.2 + 1) := by
        have hd1 : delta 1 ≠ 0 := delta_one_pos.ne'
        dsimp [q₀]; rw [pow_succ]; field_simp
      calc ‖Ring.choose (-s) (p.2 + 1)‖ * r₀ ^ (p.2 + 1) *
            delta (p.1 + 1) ^ (-(s + (p.2 + 1 : ℕ)).re)
          ≤ ‖Ring.choose (-s) (p.2 + 1)‖ * r₀ ^ (p.2 + 1) *
              (delta (p.1 + 1) ^ (-(s.re + 1)) * q₀ ^ p.2) := by
            gcongr
            rw [hpow1]
            exact mul_le_mul_of_nonneg_left hpow2
              (Real.rpow_pos_of_pos (delta_succ_pos p.1) _).le
        _ = delta (p.1 + 1) ^ (-(s.re + 1)) *
              (delta 1 * (‖Ring.choose (-s) (p.2 + 1)‖ * r₀ ^ (p.2 + 1) * q₀ ^ (p.2 + 1))) := by
            rw [hq_eq]; ring
    · simp only [norm_zero]
      exact mul_nonneg (Real.rpow_pos_of_pos (delta_succ_pos p.1) _).le
        (mul_nonneg delta_one_pos.le
          (mul_nonneg (mul_nonneg (norm_nonneg _) (hr_nn p.2)) (hq_nn p.2)))
  have hterm : ∀ n : ℕ, (if zeckSuffixClass (n + 1) = i then
      1 / ((a * delta (n + 1) : ℝ) : ℂ) ^ s - 1 / ((a * delta (n + 1) + b : ℝ) : ℂ) ^ s else 0) =
      -(a : ℂ) ^ (-s) * ∑' m : ℕ, F n m := fun n ↦ by
    dsimp [F]
    split_ifs
    · exact term_dirichletK_eq_neg_mul_tsum ha hab n s
    · simp
  rw [dirichletK_def]
  simp only [hi, ↓reduceIte]
  simp_rw [hterm]
  rw [tsum_mul_left, ← hF_summable.tsum_comm]
  congr 1
  refine tsum_congr fun m ↦ ?_
  dsimp [Function.uncurry, F]
  rw [dirichletX_eq_tsum hi, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  split_ifs <;> simp [div_eq_mul_inv]

/-- Absolute convergence of `dirichletK a b i s` on the half-plane `{s | 0 < \mathrm{Re}(s)}`. -/
theorem summable_norm_dirichletK_pos_re {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    (i : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ ‖if zeckSuffixClass (n + 1) = i then
      1 / ((a * delta (n + 1) : ℝ) : ℂ) ^ s - 1 / ((a * delta (n + 1) + b : ℝ) : ℂ) ^ s
    else 0‖) := by
  let r₀ : ℝ := |b / a|
  let q₀ : ℝ := (delta 1)⁻¹
  let C_m : ℝ :=
    ∑' m : ℕ, delta 1 * (‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1) * q₀ ^ (m + 1))
  have hm_sum : Summable (fun m : ℕ ↦
      delta 1 * (‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1) * q₀ ^ (m + 1))) :=
    (summable_choose_neg_mul_pow_le_one s (abs_nonneg _) (abs_div_le_one ha hab)
      inv_delta_one_pos inv_delta_one_lt_one).mul_left (delta 1)
  have hq_nn : ∀ m : ℕ, 0 ≤ q₀ ^ (m + 1) := fun m ↦ pow_nonneg inv_delta_one_pos.le _
  have hr_nn : ∀ m : ℕ, 0 ≤ r₀ ^ (m + 1) := fun m ↦ pow_nonneg (abs_nonneg _) _
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_delta_rpow_neg (by linarith : 1 < s.re + 1)).mul_left (‖(a : ℂ) ^ (-s)‖ * C_m))
  split_ifs
  · rw [term_dirichletK_eq_neg_mul_tsum ha hab n s, norm_mul, norm_neg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hbound_m : ∀ m : ℕ,
        ‖Ring.choose (-s) (m + 1) * ((b / a : ℝ) : ℂ) ^ (m + 1) /
          (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ))‖ ≤
        delta (n + 1) ^ (-(s.re + 1)) *
          (delta 1 * (‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1) * q₀ ^ (m + 1))) := fun m ↦ by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (delta_succ_pos n), div_eq_mul_inv,
        ← Real.rpow_neg (delta_succ_pos n).le]
      have hpow1 : delta (n + 1) ^ (-(s + (m + 1 : ℕ)).re) =
          delta (n + 1) ^ (-(s.re + 1)) * delta (n + 1) ^ (-(m : ℝ)) := by
        rw [← Real.rpow_add (delta_succ_pos n)]
        congr 1
        simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
        ring
      have hpow2 : delta (n + 1) ^ (-(m : ℝ)) ≤ q₀ ^ m := by
        rw [Real.rpow_neg (delta_succ_pos n).le, Real.rpow_natCast, ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (delta_succ_pos n).le)
          ((inv_le_inv₀ (delta_succ_pos n) delta_one_pos).mpr (delta_one_le_delta_succ n)) _
      have hq_eq : q₀ ^ m = delta 1 * q₀ ^ (m + 1) := by
        have hd1 : delta 1 ≠ 0 := delta_one_pos.ne'
        dsimp [q₀]; rw [pow_succ]; field_simp
      have := hr_nn m; have := hq_nn m
      calc ‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1) * delta (n + 1) ^ (-(s + (m + 1 : ℕ)).re)
          ≤ ‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1) *
              (delta (n + 1) ^ (-(s.re + 1)) * q₀ ^ m) := by
            gcongr
            rw [hpow1]
            exact mul_le_mul_of_nonneg_left hpow2
              (Real.rpow_pos_of_pos (delta_succ_pos n) _).le
        _ = delta (n + 1) ^ (-(s.re + 1)) *
              (delta 1 * (‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1) * q₀ ^ (m + 1))) := by
            rw [hq_eq]; ring
    have hsum_n : Summable (fun m : ℕ ↦
        ‖Ring.choose (-s) (m + 1) * ((b / a : ℝ) : ℂ) ^ (m + 1) /
          (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ))‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_m
        (hm_sum.mul_left (delta (n + 1) ^ (-(s.re + 1))))
    have hts_m : (∑' m : ℕ, delta (n + 1) ^ (-(s.re + 1)) *
        (delta 1 * (‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1) * q₀ ^ (m + 1)))) =
        delta (n + 1) ^ (-(s.re + 1)) * C_m :=
      tsum_mul_left
        (f := fun m : ℕ ↦ delta 1 * (‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1) * q₀ ^ (m + 1)))
    calc ‖∑' m : ℕ, Ring.choose (-s) (m + 1) * ((b / a : ℝ) : ℂ) ^ (m + 1) /
            (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ))‖
        ≤ ∑' m : ℕ, ‖Ring.choose (-s) (m + 1) * ((b / a : ℝ) : ℂ) ^ (m + 1) /
            (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ))‖ := norm_tsum_le_tsum_norm hsum_n
      _ ≤ ∑' m : ℕ, delta (n + 1) ^ (-(s.re + 1)) *
            (delta 1 * (‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1) * q₀ ^ (m + 1))) :=
          hsum_n.tsum_le_tsum hbound_m (hm_sum.mul_left _)
      _ = C_m * delta (n + 1) ^ (-(s.re + 1)) := by rw [hts_m]; ring
  · rw [norm_zero]
    have hCm_nn : 0 ≤ C_m := tsum_nonneg fun m ↦
      mul_nonneg delta_one_pos.le
        (mul_nonneg (mul_nonneg (norm_nonneg _) (hr_nn m)) (hq_nn m))
    exact mul_nonneg (mul_nonneg (norm_nonneg _) hCm_nn)
      (Real.rpow_pos_of_pos (delta_succ_pos n) _).le

/-- Absolute convergence of the full difference series
`∑_{n ≥ 1} ((a δ(n))^{-s} - (a δ(n) + b)^{-s})` on `{s | 0 < \mathrm{Re}(s)}`. -/
theorem summable_norm_dirichletK_three_terms_pos_re {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦
      ‖1 / ((a * delta (n + 1) : ℝ) : ℂ) ^ s - 1 / ((a * delta (n + 1) + b : ℝ) : ℂ) ^ s‖) := by
  have h0 := summable_norm_dirichletK_pos_re ha hab 0 hs
  have h1 := summable_norm_dirichletK_pos_re ha hab 1 hs
  have h2 := summable_norm_dirichletK_pos_re ha hab 2 hs
  refine ((h0.add h1).add h2).congr fun n ↦ ?_
  have hlt := zeckSuffixClass_lt_three (n + 1)
  rcases Nat.lt_trichotomy (zeckSuffixClass (n + 1)) 1 with hc0 | hc1 | hc2
  · simp [show zeckSuffixClass (n + 1) = 0 by omega]
  · simp [hc1]
  · simp [show zeckSuffixClass (n + 1) = 2 by omega]

/-- Series representation of `dirichletK a b 3 s` over all `n ≥ 1` on `{s | 0 < \mathrm{Re}(s)}`. -/
theorem dirichletK_three_eq_tsum {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    {s : ℂ} (hs : 0 < s.re) :
    dirichletK a b 3 s =
      ∑' n : ℕ, (1 / ((a * delta (n + 1) : ℝ) : ℂ) ^ s -
        1 / ((a * delta (n + 1) + b : ℝ) : ℂ) ^ s) := by
  have h0 := (summable_norm_dirichletK_pos_re ha hab 0 hs).of_norm
  have h1 := (summable_norm_dirichletK_pos_re ha hab 1 hs).of_norm
  have h2 := (summable_norm_dirichletK_pos_re ha hab 2 hs).of_norm
  rw [dirichletK_three, dirichletK_def a b 0 s, dirichletK_def a b 1 s, dirichletK_def a b 2 s]
  simp only [show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega, ↓reduceIte]
  rw [← h0.tsum_add h1, ← (h0.add h1).tsum_add h2]
  refine tsum_congr fun n ↦ ?_
  have hlt := zeckSuffixClass_lt_three (n + 1)
  rcases Nat.lt_trichotomy (zeckSuffixClass (n + 1)) 1 with hc0 | hc1 | hc2
  · simp [show zeckSuffixClass (n + 1) = 0 by omega]
  · simp [hc1]
  · simp [show zeckSuffixClass (n + 1) = 2 by omega]

/-! ### 3. Global meromorphic continuation of `K_{a,b}^{(i)}` and `s → 0` limits -/

/-- Analytic tail of the shifted binomial expansion for `K_{a,b}^{(i)}` at depth `N`. -/
noncomputable def tailShiftK (a b : ℝ) (i N : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, Ring.choose (-s) (N + k + 1) * ((b / a : ℝ) : ℂ) ^ (N + k + 1) *
    dirichletX i (s + (N + k + 1 : ℕ))

private lemma summable_shiftK_terms {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    {i : ℕ} (hi : i < 3) {s : ℂ} (hs : 1 < s.re + 1) :
    Summable (fun m : ℕ ↦ Ring.choose (-s) (m + 1) * ((b / a : ℝ) : ℂ) ^ (m + 1) *
      dirichletX i (s + (m + 1 : ℕ))) := by
  let σ₀ : ℝ := (1 + (s.re + 1)) / 2
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  let M_d : ℝ := ∑' n : ℕ, delta (n + 1) ^ (-σ₀)
  let q₀ : ℝ := (delta 1)⁻¹
  refine .of_norm_bounded (((summable_choose_neg_mul_pow s inv_delta_one_pos
    inv_delta_one_lt_one).comp_injective Nat.succ_injective).mul_left (M_d * delta 1)) fun m ↦ ?_
  have hre : σ₀ + (m : ℝ) ≤ (s + (m + 1 : ℕ)).re := by
    simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
    dsimp [σ₀]; linarith
  have hpow : |b / a| ^ (m + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_div_le_one ha hab)
  have hq_eq : q₀ ^ m = delta 1 * q₀ ^ (m + 1) := by
    have hd1 : delta 1 ≠ 0 := delta_one_pos.ne'
    dsimp [q₀]; rw [pow_succ]; field_simp
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc ‖Ring.choose (-s) (m + 1)‖ * |b / a| ^ (m + 1) * ‖dirichletX i (s + (m + 1 : ℕ))‖
      ≤ ‖Ring.choose (-s) (m + 1)‖ * 1 * (M_d * q₀ ^ m) := by
        gcongr; exact norm_dirichletX_shift_le hi hσ₀ m hre
    _ = (M_d * delta 1) * (‖Ring.choose (-s) (m + 1)‖ * q₀ ^ (m + 1)) := by rw [hq_eq]; ring

/-- `tailShiftK a b i N` is analytic on `{s | -(N : ℝ) < \mathrm{Re}(s)}`. -/
theorem analyticOnNhd_tailShiftK {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    {i : ℕ} (hi : i < 3) (N : ℕ) :
    AnalyticOnNhd ℂ (tailShiftK a b i N) {s : ℂ | -(N : ℝ) < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  have hs' : -(N : ℝ) < s.re := hs
  let ε : ℝ := (s.re + N) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let σ₀ : ℝ := 1 + ε
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  let U : Set ℂ := {w : ℂ | -(N : ℝ) + ε < w.re} ∩ Metric.ball 0 (‖s‖ + 1)
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U :=
    ⟨by dsimp [ε]; linarith, by simp only [Metric.mem_ball, dist_zero_right]; linarith⟩
  let M_d : ℝ := ∑' n : ℕ, delta (n + 1) ^ (-σ₀)
  have hM_d_nn : 0 ≤ M_d := tsum_nonneg fun n ↦ (Real.rpow_pos_of_pos (delta_succ_pos n) _).le
  let q₀ : ℝ := (delta 1)⁻¹
  obtain ⟨q, ⟨hq0, hq1⟩, C, _, hC⟩ :=
    exists_geom_bound_choose_neg inv_delta_one_pos inv_delta_one_lt_one (‖s‖ + 1)
  have hu : Summable (fun k : ℕ ↦ (C * (M_d * delta 1 ^ (N + 1))) * q ^ (N + k + 1)) :=
    ((summable_geometric_of_lt_one hq0.le hq1).comp_injective
      (fun a b h ↦ by dsimp at h; omega : Function.Injective (fun k ↦ N + k + 1))).mul_left
      (C * (M_d * delta 1 ^ (N + 1)))
  have hdiff : DifferentiableOn ℂ (tailShiftK a b i N) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun k ↦ ?_) hU (fun k w hw ↦ ?_)
    · have hc : DifferentiableOn ℂ (fun w : ℂ ↦ Ring.choose (-w) (N + k + 1) *
          ((b / a : ℝ) : ℂ) ^ (N + k + 1)) U :=
        DifferentiableOn.mul_const
          ((analyticOnNhd_choose_neg (N + k + 1)).differentiableOn.mono (subset_univ U)) _
      have hf : DifferentiableOn ℂ (fun w : ℂ ↦ dirichletX i (w + (N + k + 1 : ℕ))) U :=
        fun w hw ↦ by
          have hre : 1 < (w + (N + k + 1 : ℕ)).re := by
            simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one,
              Complex.one_re]
            have h1 : -(N : ℝ) + ε < w.re := hw.1
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            linarith
          have hanX : AnalyticOnNhd ℂ (dirichletX i) {z : ℂ | 1 < z.re} := by
            rcases Nat.lt_trichotomy i 1 with h0 | h1 | h2
            · have hi0 : i = 0 := by omega
              subst hi0; exact analyticOnNhd_dirichletG
            · subst h1; exact analyticOnNhd_dirichletI
            · have hi2 : i = 2 := by omega
              subst hi2; exact analyticOnNhd_dirichletJ
          exact ((hanX _ hre).comp (f := fun z : ℂ ↦ z + (N + k + 1 : ℕ))
            (analyticAt_id.add analyticAt_const)).differentiableAt.differentiableWithinAt
      exact hc.mul hf
    · have hw_norm : ‖w‖ ≤ ‖s‖ + 1 := by
        simpa only [dist_zero_right] using (Metric.mem_ball.mp hw.2).le
      have hre : σ₀ + (k : ℝ) ≤ (w + (N + k + 1 : ℕ)).re := by
        simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
        have hw1 : -(N : ℝ) + ε < w.re := hw.1
        dsimp [σ₀]; linarith
      have hpow : |b / a| ^ (N + k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_div_le_one ha hab)
      have hq_eq : q₀ ^ k = delta 1 ^ (N + 1) * q₀ ^ (N + k + 1) := by
        have hd1 : delta 1 ≠ 0 := delta_one_pos.ne'
        dsimp [q₀]; rw [show N + k + 1 = (N + 1) + k by omega, inv_pow, inv_pow, pow_add]
        field_simp; ring
      have hd1_nn : 0 ≤ M_d * delta 1 ^ (N + 1) :=
        mul_nonneg hM_d_nn (pow_nonneg delta_one_pos.le _)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc ‖Ring.choose (-w) (N + k + 1)‖ * |b / a| ^ (N + k + 1) *
            ‖dirichletX i (w + (N + k + 1 : ℕ))‖
          ≤ ‖Ring.choose (-w) (N + k + 1)‖ * 1 * (M_d * q₀ ^ k) := by
            gcongr; exact norm_dirichletX_shift_le hi hσ₀ k hre
        _ = (‖Ring.choose (-w) (N + k + 1)‖ * q₀ ^ (N + k + 1)) * (M_d * delta 1 ^ (N + 1)) := by
            rw [mul_one, hq_eq]; ring
        _ ≤ (C * q ^ (N + k + 1)) * (M_d * delta 1 ^ (N + 1)) :=
            mul_le_mul_of_nonneg_right (hC w hw_norm (N + k + 1)) hd1_nn
        _ = (C * (M_d * delta 1 ^ (N + 1))) * q ^ (N + k + 1) := by ring
  exact (hdiff.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

/-- Analyticity of `dirichletK a b i` on `{s | 0 < \mathrm{Re}(s)}` for `a ≠ 0`, `|b| ≤ |a|`,
`i ≤ 3`. -/
theorem analyticOnNhd_dirichletK_pos_re {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    {i : ℕ} (hi : i ≤ 3) :
    AnalyticOnNhd ℂ (dirichletK a b i) {s : ℂ | 0 < s.re} := by
  have han_lt : ∀ {j : ℕ}, j < 3 → AnalyticOnNhd ℂ (dirichletK a b j) {s : ℂ | 0 < s.re} := by
    intro j hj s hs
    have hd : Differentiable ℂ (fun w : ℂ ↦ -(a : ℂ) ^ (-w)) :=
      (differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ha))).neg
    have han0 : AnalyticOnNhd ℂ (fun w : ℂ ↦ -(a : ℂ) ^ (-w) * tailShiftK a b j 0 w)
        {w : ℂ | 0 < w.re} := fun w hw ↦
      (DifferentiableOn.analyticOnNhd hd.differentiableOn isOpen_univ w (mem_univ w)).mul
        (analyticOnNhd_tailShiftK ha hab hj 0 w (by simpa using hw))
    refine (han0 s hs).congr ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
    rw [dirichletK_eq_neg_cpow_mul_tsum ha hab hj hw]
    dsimp [tailShiftK]; simp
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · exact han_lt hlt
  · intro s hs
    have heq : dirichletK a b 3 =
        fun w ↦ dirichletK a b 0 w + dirichletK a b 1 w + dirichletK a b 2 w := by
      ext w; exact dirichletK_three a b w
    rw [heq]
    exact ((han_lt (by omega) s hs).add (han_lt (by omega) s hs)).add (han_lt (by omega) s hs)

private lemma exists_meromorphicOn_halfPlane_K {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    {i : ℕ} (hi : i < 3) (N : ℕ) :
    ∃ f : ℂ → ℂ, MeromorphicOn f {s : ℂ | -(N : ℝ) < s.re} ∧
      EqOn f (dirichletK a b i) {s : ℂ | 0 < s.re} := by
  let fN : ℂ → ℂ := fun s ↦
    -(a : ℂ) ^ (-s) * (∑ m ∈ Finset.range N, Ring.choose (-s) (m + 1) *
      ((b / a : ℝ) : ℂ) ^ (m + 1) * meroX i (s + (m + 1 : ℕ)) + tailShiftK a b i N s)
  have hd : Differentiable ℂ (fun w : ℂ ↦ -(a : ℂ) ^ (-w)) :=
    (differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ha))).neg
  refine ⟨fN, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hsum_mero : MeromorphicOn
        (fun w : ℂ ↦ ∑ m ∈ Finset.range N, Ring.choose (-w) (m + 1) *
          ((b / a : ℝ) : ℂ) ^ (m + 1) * meroX i (w + (m + 1 : ℕ)))
        {w : ℂ | -(N : ℝ) < w.re} := by
      refine MeromorphicOn.fun_sum fun m _ ↦ ?_
      have hcomp : MeromorphicOn (fun w : ℂ ↦ meroX i (w + (m + 1 : ℕ)))
          {w : ℂ | -(N : ℝ) < w.re} :=
        (meromorphicOn_univ.mpr fun _ ↦
          ((meromorphicNFOn_meroX hi) (mem_univ _)).meromorphicAt).comp_analyticOnNhd
          (fun _ _ ↦ analyticAt_id.add analyticAt_const) (fun _ _ ↦ mem_univ _)
      exact (((analyticOnNhd_choose_neg (m + 1)).meromorphicOn.mono_set (subset_univ _)).mul
        (fun _ _ ↦ analyticAt_const.meromorphicAt)).mul hcomp
    have hprod : MeromorphicOn fN {w : ℂ | -(N : ℝ) < w.re} :=
      ((DifferentiableOn.analyticOnNhd hd.differentiableOn
        isOpen_univ).meromorphicOn.mono_set (subset_univ _)).mul
        (hsum_mero.add (analyticOnNhd_tailShiftK ha hab hi N).meromorphicOn)
    exact hprod s hs
  · have hs' : 0 < s.re := hs
    have hsum_eq : ∑ m ∈ Finset.range N, Ring.choose (-s) (m + 1) *
        ((b / a : ℝ) : ℂ) ^ (m + 1) * meroX i (s + (m + 1 : ℕ)) =
        ∑ m ∈ Finset.range N, Ring.choose (-s) (m + 1) *
          ((b / a : ℝ) : ℂ) ^ (m + 1) * dirichletX i (s + (m + 1 : ℕ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hre : 1 < (s + (m + 1 : ℕ)).re := by
        simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      rw [meroX_eqOn_dirichletX hi hre]
    dsimp only [fN]
    rw [hsum_eq, tailShiftK, dirichletK_eq_neg_cpow_mul_tsum ha hab hi hs']
    congr 1
    have hts :=
      (summable_shiftK_terms ha hab hi (by linarith : 1 < s.re + 1)).sum_add_tsum_nat_add N
    refine Eq.trans ?_ hts
    congr 1; refine tsum_congr fun k ↦ ?_
    have hk : N + k + 1 = k + N + 1 := by omega
    simp only [hk]

/-- Global meromorphic continuation of `K_{a,b}^{(i)}` to `ℂ` (`MeromorphicNFOn`) and agreement
with `dirichletK a b i` on `{s | 0 < \mathrm{Re}(s)}`. -/
theorem continuation_meroK {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) {i : ℕ} (hi : i ≤ 3) :
    MeromorphicNFOn (meroK a b i) univ ∧
    EqOn (meroK a b i) (dirichletK a b i) {s : ℂ | 0 < s.re} := by
  have hcont_lt : ∀ {j : ℕ}, j < 3 →
      MeromorphicNFOn (meroK a b j) univ ∧
      EqOn (meroK a b j) (dirichletK a b j) {s : ℂ | 0 < s.re} := by
    intro j hj
    choose fN hfN_mero hfN_eq using exists_meromorphicOn_halfPlane_K ha hab hj
    let gN (N : ℕ) : ℂ → ℂ := toMeromorphicNFOn (fN N) {s : ℂ | -(N : ℝ) < s.re}
    have hgN_nf (N : ℕ) : MeromorphicNFOn (gN N) {s : ℂ | -(N : ℝ) < s.re} :=
      meromorphicNFOn_toMeromorphicNFOn _ _
    have hgN_dir (N : ℕ) : EqOn (gN N) (dirichletK a b j) {s : ℂ | 0 < s.re} := fun s hs ↦ by
      have hmem : s ∈ {w : ℂ | -(N : ℝ) < w.re} := by
        simp only [Set.mem_ofPred_eq]
        linarith [show (0 : ℝ) ≤ N by positivity, show 0 < s.re from hs]
      have hf_nhds : fN N =ᶠ[𝓝 s] dirichletK a b j := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
        exact hfN_eq N hw
      have ha_s : AnalyticAt ℂ (fN N) s :=
        (analyticOnNhd_dirichletK_pos_re ha hab (by omega) s hs).congr hf_nhds.symm
      dsimp only [gN]
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (hfN_mero N) hmem,
        toMeromorphicNFAt_eq_self.mpr ha_s.meromorphicNFAt]
      exact hfN_eq N hs
    have hgN_compat : ∀ {N M : ℕ}, N ≤ M → EqOn (gN N) (gN M) {s : ℂ | -(N : ℝ) < s.re} := by
      intro N M hNM
      have hsub : {s : ℂ | -(N : ℝ) < s.re} ⊆ {s : ℂ | -(M : ℝ) < s.re} := fun s hs ↦ by
        simp only [Set.mem_ofPred_eq] at hs ⊢
        linarith [show (N : ℝ) ≤ M from Nat.cast_le.mpr hNM]
      have hconv : Convex ℝ {s : ℂ | -(N : ℝ) < s.re} := by
        refine convex_iff_forall_pos.mpr fun x hx y hy a' b' ha' hb' _ ↦ ?_
        simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.ofReal_re,
          mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢; nlinarith
      have hp1_mem : (1 : ℂ) ∈ {s : ℂ | -(N : ℝ) < s.re} := by
        simp only [Set.mem_ofPred_eq, Complex.one_re]; linarith [show (0 : ℝ) ≤ N by positivity]
      have hev1 : gN N =ᶠ[𝓝[≠] (1 : ℂ)] gN M := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by simp : (0 : ℝ) < (1 : ℂ).re))] with w hw
        rw [hgN_dir N hw, hgN_dir M hw]
      exact (hgN_nf N).eqOn_of_isPreconnected (fun z hz ↦ hgN_nf M (hsub hz))
        hconv.isPreconnected hp1_mem hev1
    let g : ℂ → ℂ := fun z ↦ gN (Nat.ceil (max 0 (-z.re)) + 1) z
    have hg_nf : MeromorphicNFOn g univ := fun z _ ↦ by
      let M : ℕ := Nat.ceil (max 0 (-z.re)) + 1
      have hzM : z ∈ {s : ℂ | -(M : ℝ) < s.re} := by
        have h1 : -z.re ≤ (Nat.ceil (max 0 (-z.re)) : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
        simp only [Set.mem_ofPred_eq, M, Nat.cast_add, Nat.cast_one]; linarith
      have hev : g =ᶠ[𝓝 z] gN M := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzM] with w hw
        let Mw : ℕ := Nat.ceil (max 0 (-w.re)) + 1
        have hwMw : w ∈ {s : ℂ | -(Mw : ℝ) < s.re} := by
          have h1 : -w.re ≤ (Nat.ceil (max 0 (-w.re)) : ℝ) :=
            (le_max_right 0 _).trans (Nat.le_ceil _)
          simp only [Set.mem_ofPred_eq, Mw, Nat.cast_add, Nat.cast_one]; linarith
        rcases le_total Mw M with hle | hge
        · exact hgN_compat hle hwMw
        · exact (hgN_compat hge hw).symm
      exact (meromorphicNFAt_congr hev).mpr (hgN_nf M hzM)
    have hg_dir : EqOn g (dirichletK a b j) {s : ℂ | 0 < s.re} := fun s hs ↦ hgN_dir _ hs
    have hcont : meroK a b j = g := by
      have ha1 : AnalyticOnNhd ℂ g {s : ℂ | 1 < s.re} := fun s hs ↦ by
        have hs' : 1 < s.re := hs
        have hs0 : 0 < s.re := by linarith [(zero_lt_one : (0 : ℝ) < 1)]
        have heq : g =ᶠ[𝓝 s] dirichletK a b j := by
          filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0]
            with w hw
          exact hg_dir hw
        exact (analyticOnNhd_dirichletK_pos_re ha hab (by omega) s hs0).congr heq.symm
      have heq1 : EqOn g (dirichletK a b j) {s : ℂ | 1 < s.re} := fun s hs ↦ by
        have hs' : 1 < s.re := hs
        exact hg_dir (by change 0 < s.re; linarith [(zero_lt_one : (0 : ℝ) < 1)])
      dsimp only [meroK]
      rw [TauCeti.meromorphicContinuation_eq_toMeromorphicNFOn
        (meromorphicOn_univ.mp hg_nf.meromorphicOn) ha1 heq1]
      ext z
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hg_nf.meromorphicOn (mem_univ z)]
      exact congr_fun (toMeromorphicNFAt_eq_self.mpr (hg_nf (mem_univ z))) z
    exact ⟨hcont ▸ hg_nf, hcont ▸ hg_dir⟩
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · exact hcont_lt hlt
  · have h0 := hcont_lt (by omega : 0 < 3)
    have h1 := hcont_lt (by omega : 1 < 3)
    have h2 := hcont_lt (by omega : 2 < 3)
    let g3 : ℂ → ℂ := fun s ↦ meroK a b 0 s + meroK a b 1 s + meroK a b 2 s
    have hm3 : Meromorphic g3 :=
      ((meromorphicOn_univ.mp h0.1.meromorphicOn).add
        (meromorphicOn_univ.mp h1.1.meromorphicOn)).add
        (meromorphicOn_univ.mp h2.1.meromorphicOn)
    have ha3 : AnalyticOnNhd ℂ g3 {s : ℂ | 1 < s.re} := fun s hs ↦ by
      have hs' : 1 < s.re := hs
      have hs0 : 0 < s.re := by linarith [(zero_lt_one : (0 : ℝ) < 1)]
      have heq : g3 =ᶠ[𝓝 s] dirichletK a b 3 := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0] with w hw
        dsimp [g3]; rw [h0.2 hw, h1.2 hw, h2.2 hw, dirichletK_three]
      exact (analyticOnNhd_dirichletK_pos_re ha hab (by omega) s hs0).congr heq.symm
    have heq3 : EqOn g3 (dirichletK a b 3) {s : ℂ | 1 < s.re} := fun s hs ↦ by
      have hs' : 1 < s.re := hs
      have hs0 : 0 < s.re := by linarith [(zero_lt_one : (0 : ℝ) < 1)]
      dsimp [g3]; rw [h0.2 hs0, h1.2 hs0, h2.2 hs0, dirichletK_three]
    have hev := TauCeti.meromorphicContinuation_eventuallyEq hm3 ha3 heq3
    have hnf3 := TauCeti.meromorphicNFOn_meromorphicContinuation 1 (dirichletK a b 3)
    refine ⟨hnf3, fun s hs ↦ ?_⟩
    have ha0 : AnalyticAt ℂ g3 s := by
      have heq : g3 =ᶠ[𝓝 s] dirichletK a b 3 := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
        dsimp [g3]; rw [h0.2 hw, h1.2 hw, h2.2 hw, dirichletK_three]
      exact (analyticOnNhd_dirichletK_pos_re ha hab (by omega) s hs).congr heq.symm
    have hev_s : meroK a b 3 =ᶠ[𝓝[≠] s] g3 := hev s
    have hord : 0 ≤ meromorphicOrderAt (meroK a b 3) s := by
      rw [meromorphicOrderAt_congr hev_s]
      exact ha0.meromorphicOrderAt_nonneg
    have han_s : AnalyticAt ℂ (meroK a b 3) s :=
      (hnf3 (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
    have hnhds : meroK a b 3 =ᶠ[𝓝 s] g3 :=
      (han_s.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ha0.continuousAt).mp hev_s
    rw [hnhds.eq_of_nhds]; dsimp [g3]; rw [h0.2 hs, h1.2 hs, h2.2 hs, dirichletK_three]

/-- `meroK a b i` is meromorphic in normal form on `ℂ`. -/
theorem meromorphicNFOn_meroK (a b : ℝ) (i : ℕ) : MeromorphicNFOn (meroK a b i) univ :=
  TauCeti.meromorphicNFOn_meromorphicContinuation 1 (dirichletK a b i)

/-- `meroK a b i` agrees with `dirichletK a b i` on `{s | 0 < \mathrm{Re}(s)}`. -/
theorem meroK_eqOn_dirichletK {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) {i : ℕ} (hi : i ≤ 3) :
    EqOn (meroK a b i) (dirichletK a b i) {s : ℂ | 0 < s.re} :=
  (continuation_meroK ha hab hi).2

/-- Additivity `meroK a b 3 s = meroK a b 0 s + meroK a b 1 s + meroK a b 2 s` at any point `s`
where `meroK a b 0`, `1`, `2` are analytic. -/
theorem meroK_three_eq_of_analyticAt {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) {s : ℂ}
    (ha0 : AnalyticAt ℂ (meroK a b 0) s) (ha1 : AnalyticAt ℂ (meroK a b 1) s)
    (ha2 : AnalyticAt ℂ (meroK a b 2) s) :
    meroK a b 3 s = meroK a b 0 s + meroK a b 1 s + meroK a b 2 s := by
  let g3 : ℂ → ℂ := fun w ↦ meroK a b 0 w + meroK a b 1 w + meroK a b 2 w
  have hm3 : Meromorphic g3 :=
    ((meromorphicOn_univ.mp (meromorphicNFOn_meroK a b 0).meromorphicOn).add
      (meromorphicOn_univ.mp (meromorphicNFOn_meroK a b 1).meromorphicOn)).add
      (meromorphicOn_univ.mp (meromorphicNFOn_meroK a b 2).meromorphicOn)
  have ha3 : AnalyticOnNhd ℂ g3 {w : ℂ | 1 < w.re} := fun w hw ↦ by
    have hw' : 1 < w.re := hw
    have hw0 : 0 < w.re := by linarith [(zero_lt_one : (0 : ℝ) < 1)]
    have heq : g3 =ᶠ[𝓝 w] dirichletK a b 3 := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw0] with z hz
      dsimp [g3]
      rw [meroK_eqOn_dirichletK ha hab (by omega) hz, meroK_eqOn_dirichletK ha hab (by omega) hz,
        meroK_eqOn_dirichletK ha hab (by omega) hz, dirichletK_three]
    exact (analyticOnNhd_dirichletK_pos_re ha hab (by omega) w hw0).congr heq.symm
  have heq3 : EqOn g3 (dirichletK a b 3) {w : ℂ | 1 < w.re} := fun w hw ↦ by
    have hw' : 1 < w.re := hw
    have hw0 : 0 < w.re := by linarith [(zero_lt_one : (0 : ℝ) < 1)]
    dsimp [g3]
    rw [meroK_eqOn_dirichletK ha hab (by omega) hw0, meroK_eqOn_dirichletK ha hab (by omega) hw0,
      meroK_eqOn_dirichletK ha hab (by omega) hw0, dirichletK_three]
  change TauCeti.meromorphicContinuation 1 (dirichletK a b 3) s = g3 s
  rw [TauCeti.meromorphicContinuation_eq_toMeromorphicNFOn hm3 ha3 heq3,
    toMeromorphicNFOn_eq_toMeromorphicNFAt (meromorphicOn_univ.mpr hm3) (mem_univ s)]
  exact congr_fun (toMeromorphicNFAt_eq_self.mpr ((ha0.add ha1).add ha2).meromorphicNFAt) s

private lemma meroK_eventuallyEq_shift1 {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    {i : ℕ} (hi : i < 3) :
    meroK a b i =ᶠ[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦
      (a : ℂ) ^ (-s) * ((b / a : ℝ) : ℂ) * (s * meroX i (s + 1)) -
        (a : ℂ) ^ (-s) * tailShiftK a b i 1 s := by
  let g1 : ℂ → ℂ := fun s ↦
    (a : ℂ) ^ (-s) * ((b / a : ℝ) : ℂ) * (s * meroX i (s + 1)) -
      (a : ℂ) ^ (-s) * tailShiftK a b i 1 s
  let U : Set ℂ := {s : ℂ | -1 < s.re}
  have hd : Differentiable ℂ (fun w : ℂ ↦ (a : ℂ) ^ (-w)) :=
    differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ha))
  have hm_lhs : MeromorphicOn (meroK a b i) U :=
    (meromorphicNFOn_meroK a b i).meromorphicOn.mono_set (subset_univ U)
  have hm_rhs : MeromorphicOn g1 U := by
    have hmX : MeromorphicOn (fun w : ℂ ↦ meroX i (w + 1)) U :=
      (meromorphicOn_univ.mpr fun _ ↦
        ((meromorphicNFOn_meroX hi) (mem_univ _)).meromorphicAt).comp_analyticOnNhd
        (fun _ _ ↦ analyticAt_id.add analyticAt_const) (fun _ _ ↦ mem_univ _)
    have han_a : MeromorphicOn (fun w : ℂ ↦ (a : ℂ) ^ (-w)) U :=
      (DifferentiableOn.analyticOnNhd hd.differentiableOn
        isOpen_univ).meromorphicOn.mono_set (subset_univ U)
    have han_id : MeromorphicOn (fun w : ℂ ↦ w) U :=
      (DifferentiableOn.analyticOnNhd differentiable_id.differentiableOn
        isOpen_univ).meromorphicOn.mono_set (subset_univ U)
    have hm_tail : MeromorphicOn (tailShiftK a b i 1) U := by
      have hU : U = {s : ℂ | -((1 : ℕ) : ℝ) < s.re} := by simp [U]
      rw [hU]; exact (analyticOnNhd_tailShiftK ha hab hi 1).meromorphicOn
    exact ((han_a.mul (fun _ _ ↦ analyticAt_const.meromorphicAt)).mul (han_id.mul hmX)).sub
      (han_a.mul hm_tail)
  have hconv : Convex ℝ U := by
    refine convex_iff_forall_pos.mpr fun x hx y hy a' b' ha' hb' _ ↦ ?_
    simp only [U, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.ofReal_re,
      mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢; nlinarith
  have h0U : (0 : ℂ) ∈ U := by simp [U]
  have h2U : (2 : ℂ) ∈ U := by simp [U]; norm_num
  have hev2 : meroK a b i =ᶠ[𝓝[≠] (2 : ℂ)] g1 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with s hs
    have hs0 : 0 < s.re := by linarith [(zero_lt_one : (0 : ℝ) < 1)]
    rw [meroK_eqOn_dirichletK ha hab (by omega) hs0, dirichletK_eq_neg_cpow_mul_tsum ha hab hi hs0]
    dsimp [g1, tailShiftK]
    have hts :=
      (summable_shiftK_terms ha hab hi (by linarith : 1 < s.re + 1)).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, Ring.choose_one_right, pow_one, zero_add] at hts
    rw [← hts]
    have hs1_re : 1 < (s + 1).re := by simp; linarith
    have hX1 : dirichletX i (s + (1 : ℕ)) = meroX i (s + 1) := by
      simpa using (meroX_eqOn_dirichletX hi hs1_re).symm
    rw [hX1]
    have hk : ∀ k : ℕ, k + 1 + 1 = 1 + k + 1 := fun k ↦ by omega
    simp_rw [hk]
    ring
  exact hm_lhs.eventuallyEq_of_isPreconnected hm_rhs hconv.isPreconnected h2U h0U hev2

private lemma tailShiftK_one_zero (a b : ℝ) (i : ℕ) : tailShiftK a b i 1 0 = 0 := by
  dsimp [tailShiftK]
  have h0 : ∀ k : ℕ, Ring.choose (-(0 : ℂ)) (1 + k + 1) * ((b / a : ℝ) : ℂ) ^ (1 + k + 1) *
      dirichletX i (0 + (1 + k + 1 : ℕ)) = 0 := fun k ↦ by
    have hc : Ring.choose (-(0 : ℂ)) (1 + k + 1) = 0 := by
      simp [Ring.choose_zero_succ]
    rw [hc, zero_mul, zero_mul]
  simp_rw [h0, tsum_zero]

private lemma tendsto_meroK_lt_three_zero {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|)
    {i : ℕ} (hi : i < 3) :
    Tendsto (meroK a b i) (𝓝[≠] (0 : ℂ))
      (𝓝 (((b / a : ℝ) : ℂ) * TauCeti.Contour.residue (meroX i) 1)) := by
  have hd : Differentiable ℂ (fun w : ℂ ↦ (a : ℂ) ^ (-w)) :=
    differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ha))
  have ha_lim : Tendsto (fun s : ℂ ↦ (a : ℂ) ^ (-s)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hc : Tendsto (fun s : ℂ ↦ (a : ℂ) ^ (-s)) (𝓝[≠] (0 : ℂ))
        (𝓝 ((a : ℂ) ^ (-(0 : ℂ)))) :=
      ((DifferentiableOn.analyticOnNhd hd.differentiableOn isOpen_univ 0
        (mem_univ 0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [Complex.cpow_zero] using hc
  have hX_lim : Tendsto (fun s : ℂ ↦ s * meroX i (s + 1)) (𝓝[≠] (0 : ℂ))
      (𝓝 (TauCeti.Contour.residue (meroX i) 1)) := by
    have hadd_lim : Tendsto (fun s : ℂ ↦ s + 1) (𝓝[≠] (0 : ℂ)) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) ↦ ?_)
      · have h0 : ContinuousAt (fun s : ℂ ↦ s + 1) 0 := continuousAt_id.add continuousAt_const
        simpa [zero_add] using h0.tendsto.mono_left nhdsWithin_le_nhds
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h1; apply hs; linear_combination h1
    have hcomp := (tendsto_sub_one_mul_meroX_one hi).comp hadd_lim
    refine hcomp.congr fun s ↦ by dsimp; ring
  have ht_lim : Tendsto (tailShiftK a b i 1) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hc : Tendsto (tailShiftK a b i 1) (𝓝[≠] (0 : ℂ)) (𝓝 (tailShiftK a b i 1 0)) :=
      (analyticOnNhd_tailShiftK ha hab hi 1 0 (by simp)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [tailShiftK_one_zero] at hc
  have hlim : Tendsto (fun s : ℂ ↦
      (a : ℂ) ^ (-s) * ((b / a : ℝ) : ℂ) * (s * meroX i (s + 1)) -
        (a : ℂ) ^ (-s) * tailShiftK a b i 1 s) (𝓝[≠] (0 : ℂ))
      (𝓝 (1 * ((b / a : ℝ) : ℂ) * TauCeti.Contour.residue (meroX i) 1 - 1 * 0)) :=
    ((ha_lim.mul tendsto_const_nhds).mul hX_lim).sub (ha_lim.mul ht_lim)
  rw [one_mul, mul_zero, sub_zero] at hlim
  exact hlim.congr' (meroK_eventuallyEq_shift1 ha hab hi).symm

/-- `meroK a b i` is analytic at `s = 0` for all `a ≠ 0`, `|b| ≤ |a|`, `i ≤ 3`. -/
theorem analyticAt_meroK_zero {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) {i : ℕ} (hi : i ≤ 3) :
    AnalyticAt ℂ (meroK a b i) 0 := by
  have han_lt : ∀ {j : ℕ}, j < 3 → AnalyticAt ℂ (meroK a b j) 0 := by
    intro j hj
    have hnf := meromorphicNFOn_meroK a b j (mem_univ (0 : ℂ))
    have hord : 0 ≤ meromorphicOrderAt (meroK a b j) 0 :=
      (tendsto_nhds_iff_meromorphicOrderAt_nonneg hnf.meromorphicAt).mp
        ⟨_, tendsto_meroK_lt_three_zero ha hab hj⟩
    exact hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · exact han_lt hlt
  · have ha0 := han_lt (by omega : 0 < 3)
    have ha1 := han_lt (by omega : 1 < 3)
    have ha2 := han_lt (by omega : 2 < 3)
    have hev : meroK a b 3 =ᶠ[𝓝 (0 : ℂ)] fun w ↦ meroK a b 0 w + meroK a b 1 w + meroK a b 2 w := by
      filter_upwards [ha0.eventually_analyticAt, ha1.eventually_analyticAt,
        ha2.eventually_analyticAt] with w hw0 hw1 hw2
      exact meroK_three_eq_of_analyticAt ha hab hw0 hw1 hw2
    exact ((ha0.add ha1).add ha2).congr hev.symm

/-- Limit of `K_{a,b}^{(0)}(s)` as `s → 0`: `(b / a) (1 - β⁻¹)`. -/
theorem tendsto_meroK_zero_zero {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) :
    Tendsto (meroK a b 0) (𝓝[≠] (0 : ℂ)) (𝓝 (((b / a : ℝ) : ℂ) * (1 - (beta : ℂ)⁻¹))) := by
  have h := tendsto_meroK_lt_three_zero ha hab (by omega : 0 < 3)
  change Tendsto (meroK a b 0) (𝓝[≠] (0 : ℂ))
    (𝓝 (((b / a : ℝ) : ℂ) * TauCeti.Contour.residue meroG 1)) at h
  rwa [residue_meroG_one] at h

/-- Value of `meroK a b 0` at `s = 0`. -/
theorem meroK_zero_apply_zero {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) :
    meroK a b 0 0 = ((b / a : ℝ) : ℂ) * (1 - (beta : ℂ)⁻¹) :=
  tendsto_nhds_unique
    ((analyticAt_meroK_zero ha hab (by omega)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_meroK_zero_zero ha hab)

/-- Limit of `K_{a,b}^{(1)}(s)` as `s → 0`: `(b / a) (1 - β⁻¹)`. -/
theorem tendsto_meroK_one_zero {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) :
    Tendsto (meroK a b 1) (𝓝[≠] (0 : ℂ)) (𝓝 (((b / a : ℝ) : ℂ) * (1 - (beta : ℂ)⁻¹))) := by
  have h := tendsto_meroK_lt_three_zero ha hab (by omega : 1 < 3)
  change Tendsto (meroK a b 1) (𝓝[≠] (0 : ℂ))
    (𝓝 (((b / a : ℝ) : ℂ) * TauCeti.Contour.residue meroI 1)) at h
  rwa [residue_meroI_one] at h

/-- Value of `meroK a b 1` at `s = 0`. -/
theorem meroK_one_apply_zero {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) :
    meroK a b 1 0 = ((b / a : ℝ) : ℂ) * (1 - (beta : ℂ)⁻¹) :=
  tendsto_nhds_unique
    ((analyticAt_meroK_zero ha hab (by omega)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_meroK_one_zero ha hab)

/-- Limit of `K_{a,b}^{(2)}(s)` as `s → 0`: `(b / a) (β⁻¹ - β⁻²)`. -/
theorem tendsto_meroK_two_zero {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) :
    Tendsto (meroK a b 2) (𝓝[≠] (0 : ℂ))
      (𝓝 (((b / a : ℝ) : ℂ) * ((beta : ℂ)⁻¹ - ((beta : ℂ)⁻¹) ^ 2))) := by
  have h := tendsto_meroK_lt_three_zero ha hab (by omega : 2 < 3)
  change Tendsto (meroK a b 2) (𝓝[≠] (0 : ℂ))
    (𝓝 (((b / a : ℝ) : ℂ) * TauCeti.Contour.residue meroJ 1)) at h
  rwa [residue_meroJ_one] at h

/-- Value of `meroK a b 2` at `s = 0`. -/
theorem meroK_two_apply_zero {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) :
    meroK a b 2 0 = ((b / a : ℝ) : ℂ) * ((beta : ℂ)⁻¹ - ((beta : ℂ)⁻¹) ^ 2) :=
  tendsto_nhds_unique
    ((analyticAt_meroK_zero ha hab (by omega)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_meroK_two_zero ha hab)

/-- Value of `meroK a b 3` at `s = 0`: `b / a`. -/
theorem meroK_three_apply_zero {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) :
    meroK a b 3 0 = ((b / a : ℝ) : ℂ) := by
  rw [meroK_three_eq_of_analyticAt ha hab (analyticAt_meroK_zero ha hab (by omega))
      (analyticAt_meroK_zero ha hab (by omega)) (analyticAt_meroK_zero ha hab (by omega)),
    meroK_zero_apply_zero ha hab, meroK_one_apply_zero ha hab, meroK_two_apply_zero ha hab]
  have hb : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
  field_simp [hb]
  linear_combination ((b / a : ℝ) : ℂ) * hbsq

/-- Limit of `K_{a,b}^{(3)}(s)` as `s → 0`: `b / a`. -/
theorem tendsto_meroK_three_zero {a b : ℝ} (ha : a ≠ 0) (hab : |b| ≤ |a|) :
    Tendsto (meroK a b 3) (𝓝[≠] (0 : ℂ)) (𝓝 ((b / a : ℝ) : ℂ)) := by
  rw [← meroK_three_apply_zero ha hab]
  exact (analyticAt_meroK_zero ha hab (by omega)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

end Papers.arxiv_2106_05672
