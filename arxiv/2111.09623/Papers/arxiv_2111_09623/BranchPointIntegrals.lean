module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.PoincareScale
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2111_09623.Coefficients
public import Papers.arxiv_2111_09623.CoefficientsPlus
public import Papers.arxiv_2111_09623.Defs

import PaperLib.Analysis.Asymptotics.SectorCauchy
import PaperLib.Analysis.Prestarlike.Basic
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Large-$a$ Sectorial Poincaré Asymptotics of the Branch-Point Integrals

This module formalizes in Lean with standard axioms the large-$a$ all-orders Poincaré asymptotic
expansions of the branch-point integrals $H_\mu^-(a; \lambda)$ (``) and
$H_\mu^+(a; \lambda)$ (``) on their respective Stokes subsectors
$|\arg a| \le \arctan(\pi / \lambda) - \delta$ and $|\arg a| \le \arctan(2\pi / \lambda) - \delta$,
including ray and positive-real specializations.

## Main declarations

* `Papers.arxiv_2111_09623.isAsymptoticScale_cpow_neg_two_mul_add`: the power sequence
  $\varphi_k(a) = a^{-(2\mu + 2k)}$ forms an asymptotic scale along `Filter.comap norm atTop ⊓ 𝓟 S`.
* `Papers.arxiv_2111_09623.branchMinusAsympCoeff`,
  `Papers.arxiv_2111_09623.branchMinusAsympTerm`,
  `Papers.arxiv_2111_09623.hasAllOrdersPoincareExpansion_branchIntegralMinus`,
  `Papers.arxiv_2111_09623.hasAllOrdersPoincareExpansion_branchIntegralMinus_ray`,
  `Papers.arxiv_2111_09623.hasAllOrdersPoincareExpansion_branchIntegralMinus_real`: large-$a$
  Poincaré expansion of $H_\mu^-(a; \lambda)$ on $|\arg a| \le \arctan(\pi / \lambda) - \delta$.
* `Papers.arxiv_2111_09623.branchPlusAsympCoeff`,
  `Papers.arxiv_2111_09623.branchPlusAsympTerm`,
  `Papers.arxiv_2111_09623.hasAllOrdersPoincareExpansion_branchIntegralPlus`,
  `Papers.arxiv_2111_09623.hasAllOrdersPoincareExpansion_branchIntegralPlus_ray`,
  `Papers.arxiv_2111_09623.hasAllOrdersPoincareExpansion_branchIntegralPlus_real`: large-$a$
  Poincaré expansion of $H_\mu^+(a; \lambda)$ on $|\arg a| \le \arctan(2\pi / \lambda) - \delta$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`):
  - Section 2.1, lines 223–246 (``): `isAsymptoticScale_cpow_neg_two_mul_add`,
    `branchMinusAsympCoeff`, `branchMinusAsympTerm`,
    `hasAllOrdersPoincareExpansion_branchIntegralMinus`,
    `hasAllOrdersPoincareExpansion_branchIntegralMinus_ray`,
    `hasAllOrdersPoincareExpansion_branchIntegralMinus_real`.
  - Section 3, lines 309–334 (``): `branchPlusAsympCoeff`, `branchPlusAsympTerm`,
    `hasAllOrdersPoincareExpansion_branchIntegralPlus`,
    `hasAllOrdersPoincareExpansion_branchIntegralPlus_ray`,
    `hasAllOrdersPoincareExpansion_branchIntegralPlus_real`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set Asymptotics
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### 1. Sectorial Coercivity, Binomial Remainder, and Complex Ray Scaling -/

private lemma norm_cpow_neg_ofReal (a : ℂ) (x : ℝ) :
    ‖a ^ (-(x : ℂ))‖ = ‖a‖ ^ (-x) := by
  rw [← Complex.ofReal_neg, Complex.norm_cpow_real]

private lemma ofReal_mul_mem_closedSector {θ r : ℝ} (hr : 0 ≤ r) {w : ℂ}
    (hw : w ∈ Complex.closedSector θ) :
    (r : ℂ) * w ∈ Complex.closedSector θ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · rcases Complex.mem_closedSector_iff.mp hw with rfl | harg
    · simp
    · refine Complex.mem_closedSector_iff.mpr (Or.inr ?_)
      rwa [Complex.arg_real_mul w hr_pos]

/-- The complex power sequence $\varphi_k(a) = a^{-(2\mu + 2k)}$ forms an asymptotic scale along
`Filter.comap norm atTop ⊓ 𝓟 S` for any $\mu \in \mathbb{R}$ and $S \subseteq \mathbb{C}$. -/
theorem isAsymptoticScale_cpow_neg_two_mul_add (μ : ℝ) (S : Set ℂ) :
    IsAsymptoticScale (Filter.comap norm atTop ⊓ 𝓟 S)
      (fun (k : ℕ) (a : ℂ) ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ)) := by
  intro k
  rw [isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ a : ℂ in Filter.comap norm atTop ⊓ 𝓟 S, 1 ≤ ‖a‖ :=
    mem_inf_of_left (mem_comap.mpr ⟨Set.Ici 1, mem_atTop 1, fun _ h ↦ h⟩)
  have h2 : ∀ᶠ a : ℂ in Filter.comap norm atTop ⊓ 𝓟 S, c⁻¹ ≤ ‖a‖ ^ 2 := by
    refine mem_inf_of_left (mem_comap.mpr ⟨Set.Ici (Real.sqrt c⁻¹ + 1),
      mem_atTop _, fun a (hr : Real.sqrt c⁻¹ + 1 ≤ ‖a‖) ↦ ?_⟩)
    have hsq : Real.sqrt c⁻¹ ≤ ‖a‖ := by linarith
    calc c⁻¹ = Real.sqrt c⁻¹ ^ 2 := (Real.sq_sqrt (inv_nonneg.mpr hc.le)).symm
      _ ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  filter_upwards [h1, h2] with a ha1 ha2
  have ha_pos : 0 < ‖a‖ := by linarith
  rw [norm_cpow_neg_ofReal, norm_cpow_neg_ofReal,
    show -(2 * μ + 2 * ((k + 1 : ℕ) : ℝ)) =
      -(2 * μ + 2 * (k : ℝ)) + (-2 : ℝ) by push_cast; ring,
    Real.rpow_add ha_pos, mul_comm (‖a‖ ^ (-(2 * μ + 2 * (k : ℝ)))),
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha_pos.le,
    Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha_pos.le _)
  rw [inv_le_comm₀ (pow_pos ha_pos 2) hc]
  exact ha2

private lemma exists_sector_coercivity_consts {c lam δ : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (c / lam)) :
    ∃ σ γ : ℝ, 0 < σ ∧ 0 < γ ∧ Real.arctan (c / lam) - δ < Real.pi / 2 ∧
      ∀ a ∈ Complex.closedSector (Real.arctan (c / lam) - δ),
        σ * ‖a‖ ≤ a.re ∧ γ * ‖a‖ ≤ c * a.re - lam * |a.im| := by
  let θ : ℝ := Real.arctan (c / lam) - δ
  have hatan_pos : 0 < Real.arctan (c / lam) := Real.arctan_pos.mpr (div_pos hc hlam)
  have hatan_lt : Real.arctan (c / lam) < Real.pi / 2 := Real.arctan_lt_pi_div_two (c / lam)
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt_atan : θ < Real.arctan (c / lam) := by dsimp [θ]; linarith
  have hθ_lt_pi2 : θ < Real.pi / 2 := hθ_lt_atan.trans hatan_lt
  have hθ_mem : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hθ_lt_pi2⟩
  have hatan_mem : Real.arctan (c / lam) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hatan_lt⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_mem
  have htan_lt : Real.tan θ < Real.tan (Real.arctan (c / lam)) :=
    Real.strictMonoOn_tan hθ_mem hatan_mem hθ_lt_atan
  rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos_pos hlam] at htan_lt
  refine ⟨Real.cos θ, c * Real.cos θ - lam * Real.sin θ, hcos_pos, by linarith,
    hθ_lt_pi2, fun a ha ↦ ?_⟩
  rcases Complex.mem_closedSector_iff.mp ha with rfl | harg
  · simp
  · have hcos_le : Real.cos θ ≤ Real.cos a.arg := by
      rw [← Real.cos_abs a.arg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
    have hsin_le : |Real.sin a.arg| ≤ Real.sin θ := by
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi a)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg a.arg, Real.pi_pos])
        hθ_lt_pi2.le harg
    have hare : a.re = ‖a‖ * Real.cos a.arg := (Complex.norm_mul_cos_arg a).symm
    have haim : |a.im| = ‖a‖ * |Real.sin a.arg| := by
      rw [← Complex.norm_mul_sin_arg a, abs_mul, abs_of_nonneg (norm_nonneg a)]
    refine ⟨?_, ?_⟩
    · rw [hare, mul_comm]
      exact mul_le_mul_of_nonneg_left hcos_le (norm_nonneg a)
    · rw [hare, haim]
      calc (c * Real.cos θ - lam * Real.sin θ) * ‖a‖
          = c * (‖a‖ * Real.cos θ) - lam * (‖a‖ * Real.sin θ) := by ring
        _ ≤ c * (‖a‖ * Real.cos a.arg) - lam * (‖a‖ * |Real.sin a.arg|) := by
            gcongr

private lemma norm_sin_mul_div_sinh_mul_le_exp_div_sinh {lam : ℝ} {a : ℂ} {t : ℝ}
    (hlam : 0 < lam) (ha : 0 < a.re) (ht : 0 < t) :
    ‖Complex.sin ((lam : ℂ) * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ ≤
      Real.exp (lam * |a.im| * t) / Real.sinh (Real.pi * a.re * t) := by
  have h2_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hsin_bd : ‖Complex.sin ((lam : ℂ) * a * (t : ℂ))‖ ≤ Real.exp (lam * |a.im| * t) := by
    rw [Complex.sin, norm_div, norm_mul, h2_norm, Complex.norm_I, mul_one]
    have h1 : ‖Complex.exp ((lam : ℂ) * a * (t : ℂ) * Complex.I)‖ ≤
        Real.exp (lam * |a.im| * t) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : ((lam : ℂ) * a * (t : ℂ) * Complex.I).re = -(lam * a.im * t) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      calc -(lam * a.im * t) ≤ |-(lam * a.im * t)| := le_abs_self _
        _ = lam * |a.im| * t := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos ht]
    have h2 : ‖Complex.exp (-((lam : ℂ) * a * (t : ℂ) * Complex.I))‖ ≤
        Real.exp (lam * |a.im| * t) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (-((lam : ℂ) * a * (t : ℂ) * Complex.I)).re = lam * a.im * t := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      calc lam * a.im * t ≤ |lam * a.im * t| := le_abs_self _
        _ = lam * |a.im| * t := by
            rw [abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos ht]
    have h2' : ‖Complex.exp (-((lam : ℂ) * a * (t : ℂ)) * Complex.I)‖ ≤
        Real.exp (lam * |a.im| * t) := by
      rwa [neg_mul]
    calc ‖Complex.exp (-((lam : ℂ) * a * (t : ℂ)) * Complex.I) -
            Complex.exp ((lam : ℂ) * a * (t : ℂ) * Complex.I)‖ / 2
        ≤ (‖Complex.exp (-((lam : ℂ) * a * (t : ℂ)) * Complex.I)‖ +
            ‖Complex.exp ((lam : ℂ) * a * (t : ℂ) * Complex.I)‖) / 2 := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (Real.exp (lam * |a.im| * t) + Real.exp (lam * |a.im| * t)) / 2 := by gcongr
      _ = Real.exp (lam * |a.im| * t) := by ring
  have hsinh_bd : Real.sinh (Real.pi * a.re * t) ≤
      ‖Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ := by
    have hre : ((Real.pi : ℂ) * a * (t : ℂ)).re = Real.pi * a.re * t := by
      simp [Complex.mul_re]
    rw [Complex.sinh, norm_div, h2_norm, Real.sinh_eq]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    calc Real.exp (Real.pi * a.re * t) - Real.exp (-(Real.pi * a.re * t))
        = ‖Complex.exp ((Real.pi : ℂ) * a * (t : ℂ))‖ -
            ‖Complex.exp (-((Real.pi : ℂ) * a * (t : ℂ)))‖ := by
          rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, hre]
      _ ≤ ‖Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) -
            Complex.exp (-((Real.pi : ℂ) * a * (t : ℂ)))‖ := norm_sub_norm_le _ _
  rw [norm_div]
  exact div_le_div₀ (by positivity) hsin_bd
    (Real.sinh_pos_iff.mpr (by positivity)) hsinh_bd

private lemma exp_div_sinh_le_of_half_le {u : ℝ} (hu : 1 / 2 ≤ u) :
    Real.exp u / Real.sinh u ≤ 2 / (1 - Real.exp (-1)) := by
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hsh_ge : Real.exp u * (1 - Real.exp (-1)) / 2 ≤ Real.sinh u := by
    rw [Real.sinh_eq]
    have hexp2 : Real.exp (-2 * u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hid : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos u).le
    rw [hid] at hmul; linarith
  calc Real.exp u / Real.sinh u
      ≤ Real.exp u / (Real.exp u * (1 - Real.exp (-1)) / 2) :=
        div_le_div_of_nonneg_left (Real.exp_pos u).le
          (div_pos (mul_pos (Real.exp_pos u) h1e) two_pos) hsh_ge
    _ = 2 / (1 - Real.exp (-1)) := by
        field_simp [(Real.exp_pos u).ne', h1e.ne']

private lemma exp_div_sinh_le_of_pos_lt_half {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 2) :
    Real.exp u / Real.sinh u ≤ Real.exp (1 / 2) / u :=
  div_le_div₀ (Real.exp_pos (1 / 2)).le (Real.exp_le_exp.mpr hu.le) hu0
    (Real.self_le_sinh_iff.mpr hu0.le)

private lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

private lemma abs_ascPochhammer_eval_le (μ : ℝ) (n : ℕ) :
    |(ascPochhammer ℝ n).eval μ| ≤ (ascPochhammer ℝ n).eval |μ| := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have h1 : |μ + (k : ℝ)| ≤ |μ| + (k : ℝ) := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using abs_add_le μ (k : ℝ)
    exact mul_le_mul ih h1 (abs_nonneg _) (ascPochhammer_eval_nonneg (abs_nonneg μ) k)

private lemma hasSum_ascPochhammer_rpow_of_mem_Icc {μ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval μ / (n.factorial : ℝ)) * x ^ n)
      ((1 - x) ^ (-μ)) := by
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx0]
    linarith
  have hs := Complex.hasSum_re (Complex.hasSum_one_sub_cpow_neg μ hx_ball)
  have h1x : 0 < 1 - x := by linarith
  have hsum_re : ((1 - (x : ℂ)) ^ (-(μ : ℂ))).re = (1 - x) ^ (-μ) := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      show -(μ : ℂ) = ((-μ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h1x.le, Complex.ofReal_re]
  rw [hsum_re] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma abs_one_sub_sq_rpow_neg_sub_sum_le (μ : ℝ) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |(1 - t ^ 2) ^ (-μ) -
        ∑ k ∈ Finset.range N, ((ascPochhammer ℝ k).eval μ / (k.factorial : ℝ)) * t ^ (2 * k)| ≤
      K * t ^ (2 * N) := by
  let K : ℝ := (4 : ℝ) ^ N * (3 / 4 : ℝ) ^ (-|μ|)
  refine ⟨K, by positivity, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hx0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hx1 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hs_tail :=
    (hasSum_nat_add_iff' N).mpr (hasSum_ascPochhammer_rpow_of_mem_Icc (μ := μ) hx0 hx1)
  have hs_maj := hasSum_ascPochhammer_rpow_of_mem_Icc (μ := |μ|) (x := 1 / 4) (by norm_num) le_rfl
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hs_maj
  have hdiff : (1 - t ^ 2) ^ (-μ) -
      ∑ k ∈ Finset.range N, ((ascPochhammer ℝ k).eval μ / (k.factorial : ℝ)) * t ^ (2 * k) =
      ∑' n : ℕ, ((ascPochhammer ℝ (n + N)).eval μ / ((n + N).factorial : ℝ)) *
        (t ^ 2) ^ (n + N) := by
    rw [hs_tail.tsum_eq]; congr 1; simp_rw [pow_mul]
  rw [hdiff, ← Real.norm_eq_abs]
  have hK_def : ((4 : ℝ) ^ N * t ^ (2 * N)) * (3 / 4 : ℝ) ^ (-|μ|) = K * t ^ (2 * N) := by
    dsimp [K]; ring
  have hterm_le : ∀ n : ℕ,
      ‖((ascPochhammer ℝ (n + N)).eval μ / ((n + N).factorial : ℝ)) * (t ^ 2) ^ (n + N)‖ ≤
        ((4 : ℝ) ^ N * t ^ (2 * N)) *
          (((ascPochhammer ℝ (n + N)).eval |μ| / ((n + N).factorial : ℝ)) *
            (1 / 4 : ℝ) ^ (n + N)) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (a := ((n + N).factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos (n + N))),
      abs_of_nonneg (pow_nonneg hx0 (n + N))]
    have hp_le : |(ascPochhammer ℝ (n + N)).eval μ| / ((n + N).factorial : ℝ) ≤
        (ascPochhammer ℝ (n + N)).eval |μ| / ((n + N).factorial : ℝ) :=
      div_le_div_of_nonneg_right (abs_ascPochhammer_eval_le μ (n + N)) (Nat.cast_nonneg _)
    have hx_pow : (t ^ 2) ^ (n + N) ≤ t ^ (2 * N) * ((4 : ℝ) ^ N * (1 / 4 : ℝ) ^ (n + N)) := by
      rw [pow_add, pow_mul, mul_comm ((t ^ 2) ^ n)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx0 N)
      rw [pow_add, ← mul_assoc, mul_right_comm ((4 : ℝ) ^ N), ← mul_pow,
        show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_pow, one_mul]
      exact pow_le_pow_left₀ hx0 hx1 n
    calc |(ascPochhammer ℝ (n + N)).eval μ| / ((n + N).factorial : ℝ) * (t ^ 2) ^ (n + N)
        ≤ ((ascPochhammer ℝ (n + N)).eval |μ| / ((n + N).factorial : ℝ)) *
            (t ^ (2 * N) * ((4 : ℝ) ^ N * (1 / 4 : ℝ) ^ (n + N))) :=
          mul_le_mul hp_le hx_pow (pow_nonneg hx0 _)
            (div_nonneg (ascPochhammer_eval_nonneg (abs_nonneg μ) _) (Nat.cast_nonneg _))
      _ = ((4 : ℝ) ^ N * t ^ (2 * N)) *
            (((ascPochhammer ℝ (n + N)).eval |μ| / ((n + N).factorial : ℝ)) *
              (1 / 4 : ℝ) ^ (n + N)) := by ring
  calc ‖∑' n : ℕ, ((ascPochhammer ℝ (n + N)).eval μ / ((n + N).factorial : ℝ)) *
          (t ^ 2) ^ (n + N)‖
      ≤ ∑' n : ℕ, ‖((ascPochhammer ℝ (n + N)).eval μ / ((n + N).factorial : ℝ)) *
          (t ^ 2) ^ (n + N)‖ := norm_tsum_le_tsum_norm hs_tail.summable.norm
    _ ≤ ∑' n : ℕ, ((4 : ℝ) ^ N * t ^ (2 * N)) *
          (((ascPochhammer ℝ (n + N)).eval |μ| / ((n + N).factorial : ℝ)) *
            (1 / 4 : ℝ) ^ (n + N)) :=
        Summable.tsum_le_tsum hterm_le hs_tail.summable.norm
          (((summable_nat_add_iff N).mpr hs_maj.summable).mul_left _)
    _ = ((4 : ℝ) ^ N * t ^ (2 * N)) * ∑' n : ℕ,
          (((ascPochhammer ℝ (n + N)).eval |μ| / ((n + N).factorial : ℝ)) *
            (1 / 4 : ℝ) ^ (n + N)) := tsum_mul_left
    _ ≤ ((4 : ℝ) ^ N * t ^ (2 * N)) * ∑' m : ℕ,
          (((ascPochhammer ℝ m).eval |μ| / (m.factorial : ℝ)) * (1 / 4 : ℝ) ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Summable.sum_add_tsum_nat_add N hs_maj.summable]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (div_nonneg (ascPochhammer_eval_nonneg (abs_nonneg μ) j)
            (Nat.cast_nonneg _)) (by positivity))
    _ = K * t ^ (2 * N) := by rw [hs_maj.tsum_eq, hK_def]

private lemma norm_sin_le_two_mul_norm_of_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.sin z‖ ≤ 2 * ‖z‖ := by
  have hzI : ‖z * Complex.I‖ ≤ 1 := by rwa [norm_mul, Complex.norm_I, mul_one]
  have h1 := Complex.norm_exp_sub_one_le hzI
  have h2 := Complex.norm_exp_sub_one_le (by rwa [norm_neg] : ‖-(z * Complex.I)‖ ≤ 1)
  rw [norm_neg] at h2
  rw [norm_mul, Complex.norm_I, mul_one] at h1 h2
  have h2_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [Complex.sin, norm_div, norm_mul, h2_norm, Complex.norm_I, mul_one]
  calc ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2
      = ‖(Complex.exp (-(z * Complex.I)) - 1) - (Complex.exp (z * Complex.I) - 1)‖ / 2 := by
        congr 2; rw [neg_mul]; ring
    _ ≤ (‖Complex.exp (-(z * Complex.I)) - 1‖ + ‖Complex.exp (z * Complex.I) - 1‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (2 * ‖z‖ + 2 * ‖z‖) / 2 := by gcongr
    _ = 2 * ‖z‖ := by ring

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
  (Finset.single_le_sum (f := fun j ↦ x ^ j / (j.factorial : ℝ))
    (fun j _ ↦ by positivity) (Finset.self_mem_range_succ m)).trans
    (Real.sum_le_exp_of_nonneg hx (m + 1))

private lemma exists_quadratic_sector_bound_sin_div_sinh {lam δ b : ℝ}
    (hlam : 0 < lam) (hb0 : 0 ≤ b) (hδ0 : 0 < δ)
    (hδ : δ < Real.arctan ((b + Real.pi) / lam)) (k : ℕ) :
    ∃ C : ℝ, ∀ w ∈ Complex.openSector (Real.arctan ((b + Real.pi) / lam) - δ),
      ‖w ^ (2 * k) * Complex.exp (-((b : ℂ) * w)) *
        (Complex.sin ((lam : ℂ) * w) / Complex.sinh ((Real.pi : ℂ) * w))‖ ≤
      C / (1 + ‖w‖) ^ 2 := by
  have hc : 0 < b + Real.pi := by linarith [Real.pi_pos]
  obtain ⟨σ, γ, hσ, hγ, hθ_lt, hcoerc⟩ := exists_sector_coercivity_consts hc hlam hδ0 hδ
  let r₁ : ℝ := min 1 (1 / lam)
  have hr₁ : 0 < r₁ := lt_min zero_lt_one (one_div_pos.mpr hlam)
  let c₀ : ℝ := 1 - Real.exp (-(Real.pi * σ * r₁))
  have hc₀ : 0 < c₀ :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos (mul_pos Real.pi_pos hσ) hr₁]))
  let M_poly : ℝ := ((2 * k + 2).factorial : ℝ) / γ ^ (2 * k + 2)
  let C_small : ℝ := (2 * lam / (Real.pi * σ)) * 4
  let C_large : ℝ := (2 / c₀) * ((1 + 1 / r₁) ^ 2 * M_poly)
  refine ⟨max C_small C_large, fun w hw ↦ ?_⟩
  have hw_cl : w ∈ Complex.closedSector (Real.arctan ((b + Real.pi) / lam) - δ) :=
    Complex.openSector_subset_closedSector _ hw
  have hw0 : w ≠ 0 := (Complex.mem_openSector_iff.mp hw).1
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  obtain ⟨hw_re, hw_coerc⟩ := hcoerc w hw_cl
  have hw_re_pos : 0 < w.re := lt_of_lt_of_le (mul_pos hσ hwn_pos) hw_re
  have hexp_b : ‖Complex.exp (-((b : ℂ) * w))‖ = Real.exp (-b * w.re) := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  rcases le_or_gt ‖w‖ r₁ with hwn1 | hwn1
  · have hwn_le1 : ‖w‖ ≤ 1 := hwn1.trans (min_le_left _ _)
    have hlamw_le1 : ‖(lam : ℂ) * w‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      have hle : ‖w‖ ≤ 1 / lam := hwn1.trans (min_le_right _ _)
      rwa [le_div_iff₀' hlam] at hle
    have hexp_le1 : Real.exp (-b * w.re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hsin_sm : ‖Complex.sin ((lam : ℂ) * w)‖ ≤ 2 * lam * ‖w‖ := by
      have h1 := norm_sin_le_two_mul_norm_of_le_one hlamw_le1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le] at h1
      linarith
    have hsinh_ge : Real.pi * σ * ‖w‖ ≤ ‖Complex.sinh ((Real.pi : ℂ) * w)‖ := by
      have h2_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hre : ((Real.pi : ℂ) * w).re = Real.pi * w.re := by simp [Complex.mul_re]
      have hsh_re : Real.sinh (Real.pi * w.re) ≤ ‖Complex.sinh ((Real.pi : ℂ) * w)‖ := by
        rw [Complex.sinh, norm_div, h2_norm, Real.sinh_eq]
        refine div_le_div_of_nonneg_right ?_ zero_le_two
        calc Real.exp (Real.pi * w.re) - Real.exp (-(Real.pi * w.re))
            = ‖Complex.exp ((Real.pi : ℂ) * w)‖ - ‖Complex.exp (-((Real.pi : ℂ) * w))‖ := by
              rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, hre]
          _ ≤ ‖Complex.exp ((Real.pi : ℂ) * w) - Complex.exp (-((Real.pi : ℂ) * w))‖ :=
              norm_sub_norm_le _ _
      calc Real.pi * σ * ‖w‖ = Real.pi * (σ * ‖w‖) := by ring
        _ ≤ Real.pi * w.re := mul_le_mul_of_nonneg_left hw_re Real.pi_pos.le
        _ ≤ Real.sinh (Real.pi * w.re) :=
              Real.self_le_sinh_iff.mpr (mul_nonneg Real.pi_pos.le hw_re_pos.le)
        _ ≤ ‖Complex.sinh ((Real.pi : ℂ) * w)‖ := hsh_re
    have hquot_sm : ‖Complex.sin ((lam : ℂ) * w) / Complex.sinh ((Real.pi : ℂ) * w)‖ ≤
        2 * lam / (Real.pi * σ) := by
      rw [norm_div]
      calc ‖Complex.sin ((lam : ℂ) * w)‖ / ‖Complex.sinh ((Real.pi : ℂ) * w)‖
          ≤ (2 * lam * ‖w‖) / (Real.pi * σ * ‖w‖) :=
            div_le_div₀ (by positivity) hsin_sm (by positivity) hsinh_ge
        _ = 2 * lam / (Real.pi * σ) := by
            field_simp [hwn_pos.ne', Real.pi_ne_zero, hσ.ne']
    have hnum_le : ‖w ^ (2 * k) * Complex.exp (-((b : ℂ) * w)) *
          (Complex.sin ((lam : ℂ) * w) / Complex.sinh ((Real.pi : ℂ) * w))‖ ≤
        2 * lam / (Real.pi * σ) := by
      rw [norm_mul, norm_mul, norm_pow, hexp_b]
      have hprod1 : ‖w‖ ^ (2 * k) * Real.exp (-b * w.re) ≤ 1 := by
        simpa using mul_le_mul (pow_le_one₀ hwn_pos.le hwn_le1) hexp_le1
          (Real.exp_pos _).le zero_le_one
      calc ‖w‖ ^ (2 * k) * Real.exp (-b * w.re) *
              ‖Complex.sin ((lam : ℂ) * w) / Complex.sinh ((Real.pi : ℂ) * w)‖
          ≤ 1 * (2 * lam / (Real.pi * σ)) :=
            mul_le_mul hprod1 hquot_sm (norm_nonneg _) zero_le_one
        _ = 2 * lam / (Real.pi * σ) := one_mul _
    have hden_le : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith
    refine hnum_le.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc (2 * lam / (Real.pi * σ)) * (1 + ‖w‖) ^ 2
        ≤ (2 * lam / (Real.pi * σ)) * 4 :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = C_small := rfl
      _ ≤ max C_small C_large := le_max_left _ _
  · have hsin_sinh : ‖Complex.sin ((lam : ℂ) * w) / Complex.sinh ((Real.pi : ℂ) * w)‖ ≤
        Real.exp (lam * |w.im|) / Real.sinh (Real.pi * w.re) := by
      simpa [mul_one] using norm_sin_mul_div_sinh_mul_le_exp_div_sinh (t := 1) hlam hw_re_pos
        zero_lt_one
    have hmain_le : ‖w ^ (2 * k) * Complex.exp (-((b : ℂ) * w)) *
          (Complex.sin ((lam : ℂ) * w) / Complex.sinh ((Real.pi : ℂ) * w))‖ ≤
        ‖w‖ ^ (2 * k) * Real.exp (-b * w.re) *
          (Real.exp (lam * |w.im|) / Real.sinh (Real.pi * w.re)) := by
      rw [norm_mul, norm_mul, norm_pow, hexp_b]
      exact mul_le_mul_of_nonneg_left hsin_sinh (by positivity)
    have hpi_w_ge : Real.pi * σ * r₁ ≤ Real.pi * w.re := by
      calc Real.pi * σ * r₁ ≤ Real.pi * σ * ‖w‖ :=
            mul_le_mul_of_nonneg_left hwn1.le (by positivity)
        _ = Real.pi * (σ * ‖w‖) := by ring
        _ ≤ Real.pi * w.re := mul_le_mul_of_nonneg_left hw_re Real.pi_pos.le
    have hsh_ge : Real.exp (Real.pi * w.re) * c₀ / 2 ≤ Real.sinh (Real.pi * w.re) := by
      rw [Real.sinh_eq]
      have hexp2 : Real.exp (-2 * (Real.pi * w.re)) ≤ Real.exp (-(Real.pi * σ * r₁)) :=
        Real.exp_le_exp.mpr (by linarith [mul_pos (mul_pos Real.pi_pos hσ) hr₁])
      have hid : Real.exp (Real.pi * w.re) * Real.exp (-2 * (Real.pi * w.re)) =
          Real.exp (-(Real.pi * w.re)) := by rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos (Real.pi * w.re)).le
      rw [hid] at hmul; dsimp [c₀]; linarith
    have hexp_decay : Real.exp (-b * w.re) *
        (Real.exp (lam * |w.im|) / Real.sinh (Real.pi * w.re)) ≤
        (2 / c₀) * Real.exp (-γ * ‖w‖) := by
      have hexp_comb : Real.exp (-b * w.re) * Real.exp (lam * |w.im|) /
          Real.exp (Real.pi * w.re) ≤ Real.exp (-γ * ‖w‖) := by
        rw [← Real.exp_add, ← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (-b * w.re) * (Real.exp (lam * |w.im|) / Real.sinh (Real.pi * w.re))
          ≤ Real.exp (-b * w.re) * (Real.exp (lam * |w.im|) /
              (Real.exp (Real.pi * w.re) * c₀ / 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le
              (div_pos (mul_pos (Real.exp_pos _) hc₀) two_pos) hsh_ge) (Real.exp_pos _).le
        _ = (2 / c₀) * (Real.exp (-b * w.re) * Real.exp (lam * |w.im|) /
              Real.exp (Real.pi * w.re)) := by
            field_simp [(Real.exp_pos (Real.pi * w.re)).ne', hc₀.ne']
        _ ≤ (2 / c₀) * Real.exp (-γ * ‖w‖) :=
            mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    have hpoly_exp : ‖w‖ ^ (2 * k) * (1 + ‖w‖) ^ 2 * Real.exp (-γ * ‖w‖) ≤
        (1 + 1 / r₁) ^ 2 * M_poly := by
      have h1w : 1 + ‖w‖ ≤ (1 + 1 / r₁) * ‖w‖ := by
        have h1 : 1 ≤ (1 / r₁) * ‖w‖ := by
          rw [one_div_mul_eq_div, one_le_div hr₁]; exact hwn1.le
        linarith
      have hpow_bound : ‖w‖ ^ (2 * k) * (1 + ‖w‖) ^ 2 ≤
          (1 + 1 / r₁) ^ 2 * ‖w‖ ^ (2 * k + 2) := by
        calc ‖w‖ ^ (2 * k) * (1 + ‖w‖) ^ 2
            ≤ ‖w‖ ^ (2 * k) * ((1 + 1 / r₁) * ‖w‖) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1w 2) (by positivity)
          _ = (1 + 1 / r₁) ^ 2 * ‖w‖ ^ (2 * k + 2) := by rw [pow_add]; ring
      have hexp_ge := pow_div_factorial_le_exp (mul_nonneg hγ.le hwn_pos.le) (2 * k + 2)
      have hpow_exp_le : ‖w‖ ^ (2 * k + 2) * Real.exp (-γ * ‖w‖) ≤ M_poly := by
        dsimp [M_poly]
        rw [show -γ * ‖w‖ = -(γ * ‖w‖) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_pow] at hexp_ge
        linarith
      calc ‖w‖ ^ (2 * k) * (1 + ‖w‖) ^ 2 * Real.exp (-γ * ‖w‖)
          ≤ ((1 + 1 / r₁) ^ 2 * ‖w‖ ^ (2 * k + 2)) * Real.exp (-γ * ‖w‖) :=
            mul_le_mul_of_nonneg_right hpow_bound (Real.exp_pos _).le
        _ = (1 + 1 / r₁) ^ 2 * (‖w‖ ^ (2 * k + 2) * Real.exp (-γ * ‖w‖)) := by ring
        _ ≤ (1 + 1 / r₁) ^ 2 * M_poly :=
            mul_le_mul_of_nonneg_left hpow_exp_le (by positivity)
    refine hmain_le.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc ‖w‖ ^ (2 * k) * Real.exp (-b * w.re) *
            (Real.exp (lam * |w.im|) / Real.sinh (Real.pi * w.re)) * (1 + ‖w‖) ^ 2
        = ‖w‖ ^ (2 * k) * (1 + ‖w‖) ^ 2 *
            (Real.exp (-b * w.re) * (Real.exp (lam * |w.im|) / Real.sinh (Real.pi * w.re))) := by
          ring
      _ ≤ ‖w‖ ^ (2 * k) * (1 + ‖w‖) ^ 2 * ((2 / c₀) * Real.exp (-γ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hexp_decay (by positivity)
      _ = (2 / c₀) * (‖w‖ ^ (2 * k) * (1 + ‖w‖) ^ 2 * Real.exp (-γ * ‖w‖)) := by ring
      _ ≤ (2 / c₀) * ((1 + 1 / r₁) ^ 2 * M_poly) :=
          mul_le_mul_of_nonneg_left hpoly_exp (by positivity)
      _ = C_large := rfl
      _ ≤ max C_small C_large := le_max_right _ _

private def weightedBranchIntegral (μ lam b : ℝ) (a : ℂ) : ℂ :=
  a ^ ((1 - 2 * μ : ℝ) : ℂ) *
    ∫ t in Set.Ioo (0 : ℝ) 1,
      Complex.exp (-((b : ℂ) * a * (t : ℂ))) *
        (Complex.sin ((lam : ℂ) * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
        (((1 - t ^ 2) ^ μ : ℝ) : ℂ)

private lemma weightedBranchIntegral_zero_eq (μ lam : ℝ) (a : ℂ) :
    weightedBranchIntegral μ lam 0 a = branchIntegralMinus μ a lam := by
  simp [weightedBranchIntegral, branchIntegralMinus_def]

private lemma weightedBranchIntegral_pi_eq (μ lam : ℝ) (a : ℂ) :
    weightedBranchIntegral μ lam Real.pi a = branchIntegralPlus μ a lam := by
  rw [weightedBranchIntegral, branchIntegralPlus_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [neg_mul, neg_mul]

private lemma integrableOn_weightedBranchIntegral_integrand {μ lam b : ℝ} (hb0 : 0 ≤ b)
    (hμ : μ < 1) {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    IntegrableOn
      (fun t : ℝ ↦
        Complex.exp (-((b : ℂ) * a * (t : ℂ))) *
          (Complex.sin ((lam : ℂ) * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
          (((1 - t ^ 2) ^ μ : ℝ) : ℂ))
      (Set.Ioo 0 1) := by
  have hint := integrableOn_branchIntegralMinus_integrand (μ := μ) lam hμ ha
  have hcont_exp : ContinuousOn (fun t : ℝ ↦ Complex.exp (-((b : ℂ) * a * (t : ℂ))))
      (Set.Ioo 0 1) :=
    Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).neg)
  refine Integrable.mono' hint.norm ?_ ?_
  · refine ((hcont_exp.aestronglyMeasurable measurableSet_Ioo).mul
      hint.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun t ↦ (mul_div_assoc _ _ _).symm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [mul_div_assoc, norm_mul]
    have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
    have hexp_le : ‖Complex.exp (-((b : ℂ) * a * (t : ℂ)))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.mpr ?_
      have hrew : (-((b : ℂ) * a * (t : ℂ))).re = -(b * a.re * t) := by
        simp [Complex.mul_re]
      rw [hrew]
      nlinarith [mul_pos hre ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le

private lemma differentiableOn_sector_monomial_sin_div_sinh {θ lam b : ℝ}
    (hθ : θ < Real.pi / 2) (k : ℕ) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ w ^ (2 * k) * Complex.exp (-((b : ℂ) * w)) *
        (Complex.sin ((lam : ℂ) * w) / Complex.sinh ((Real.pi : ℂ) * w)))
      (Complex.openSector θ) := by
  intro w hw
  have hw_pi2 : w ∈ Complex.openSector (Real.pi / 2) := Complex.openSector_mono hθ.le hw
  have hsh : Complex.sinh ((Real.pi : ℂ) * w) ≠ 0 := by
    simpa using sinh_pi_mul_ofReal_ne_zero hw_pi2 zero_lt_one
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ (2 * k)) w := differentiableAt_id.pow (2 * k)
  have hd_exp : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (-((b : ℂ) * z))) w :=
    ((differentiableAt_id.const_mul (b : ℂ)).neg).cexp
  have hd_sin : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sin ((lam : ℂ) * z)) w :=
    (differentiableAt_id.const_mul (lam : ℂ)).csin
  have hd_sinh : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * z)) w :=
    (differentiableAt_id.const_mul (Real.pi : ℂ)).csinh
  exact ((hd_pow.mul hd_exp).mul (hd_sin.div hd_sinh hsh)).differentiableWithinAt

private lemma setIntegral_Ioi_pow_mul_exp_mul_sin_div_sinh_eq {lam δ b : ℝ}
    (hlam : 0 < lam) (hb0 : 0 ≤ b) (hδ0 : 0 < δ)
    (hδ : δ < Real.arctan ((b + Real.pi) / lam))
    {a : ℂ} (ha : a ∈ Complex.closedSector (Real.arctan ((b + Real.pi) / lam) - δ))
    (ha0 : a ≠ 0) (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (2 * k) * Complex.exp (-((b : ℂ) * a * (t : ℂ))) *
        (Complex.sin ((lam : ℂ) * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) =
      a ^ (-(2 * k + 1 : ℤ)) *
        ((∫ τ in Set.Ioi (0 : ℝ),
          τ ^ (2 * k) * Real.exp (-(b * τ)) *
            (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)) : ℝ) : ℂ) := by
  have hc : 0 < b + Real.pi := by linarith [Real.pi_pos]
  let θ' : ℝ := Real.arctan ((b + Real.pi) / lam) - δ / 2
  have hθ'0 : 0 < θ' := by
    have := Real.arctan_pos.mpr (div_pos hc hlam)
    dsimp [θ']; linarith
  have hθ'_lt_pi2 : θ' < Real.pi / 2 := by
    have := Real.arctan_lt_pi_div_two ((b + Real.pi) / lam)
    dsimp [θ']; linarith
  have ha_open : a ∈ Complex.openSector θ' := by
    rcases Complex.mem_closedSector_iff.mp ha with rfl | harg
    · exact absurd rfl ha0
    · exact Complex.mem_openSector_iff.mpr ⟨ha0, by dsimp [θ']; linarith⟩
  let f : ℂ → ℂ := fun w ↦ w ^ (2 * k) * Complex.exp (-((b : ℂ) * w)) *
    (Complex.sin ((lam : ℂ) * w) / Complex.sinh ((Real.pi : ℂ) * w))
  have hf_diff : DifferentiableOn ℂ f (Complex.openSector θ') :=
    differentiableOn_sector_monomial_sin_div_sinh hθ'_lt_pi2 k
  have hf_bd : ∃ C : ℝ, ∀ w ∈ Complex.openSector θ', ‖f w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
    obtain ⟨C, hC⟩ := exists_quadratic_sector_bound_sin_div_sinh hlam hb0 (by linarith)
      (by linarith : δ / 2 < Real.arctan ((b + Real.pi) / lam)) k
    exact ⟨C, fun w hw ↦ by simpa [f] using hC w hw⟩
  have hrot := Complex.setIntegral_Ioi_mul_eq_inv_mul hθ'0 hf_diff hf_bd ha_open
  have hlhs : ∫ t in Set.Ioi (0 : ℝ), f (a * (t : ℂ)) =
      a ^ (2 * k) * ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (2 * k) * Complex.exp (-((b : ℂ) * a * (t : ℂ))) *
          (Complex.sin ((lam : ℂ) * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [f]
    rw [mul_pow, ← mul_assoc ((lam : ℂ)), ← mul_assoc ((Real.pi : ℂ)),
      show -((b : ℂ) * (a * (t : ℂ))) = -((b : ℂ) * a * (t : ℂ)) by ring]
    ring
  have hrhs : ∫ τ in Set.Ioi (0 : ℝ), f (τ : ℂ) =
      ((∫ τ in Set.Ioi (0 : ℝ),
        τ ^ (2 * k) * Real.exp (-(b * τ)) *
          (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    dsimp only [f]
    push_cast; ring
  rw [hlhs, hrhs] at hrot
  have hpow_ne : a ^ (2 * k) ≠ 0 := pow_ne_zero _ ha0
  apply mul_left_cancel₀ hpow_ne
  rw [hrot, ← mul_assoc, show (-(2 * k + 1 : ℤ)) = -(((2 * k + 1 : ℕ) : ℤ)) by push_cast; ring,
    zpow_neg, zpow_natCast, pow_succ, mul_inv, mul_inv_cancel_left₀ hpow_ne]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(α * t))) (Set.Ioi 0) := by
  have hg := Real.GammaIntegral_convergent hp
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(α * t)) * (α * t) ^ (p - 1)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (p - 1)) (c := 0) hα).mpr (by simpa using hg)
  refine IntegrableOn.congr_fun (hcomp.const_mul (α ^ (-(p - 1))))
    (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hα.le (Set.mem_Ioi.mp ht).le]
  have hp_id : α ^ (-(p - 1)) * α ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero]
  linear_combination t ^ (p - 1) * Real.exp (-(α * t)) * hp_id

private lemma setIntegral_Ioo_split_half {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1)) :
    ∫ t in Set.Ioo (0 : ℝ) 1, f t =
      (∫ t in Set.Ioo (0 : ℝ) (1 / 2), f t) + ∫ t in Set.Ioo (1 / 2 : ℝ) 1, f t := by
  have hf_Ioc : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hf
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf_Ioc.mono_set (Set.Ioc_subset_Ioc_right (by norm_num)))
      (hf_Ioc.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))),
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

private lemma exp_div_sinh_ge_bound {lam b γ c : ℝ} {a : ℂ} {t : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (ha_re_pos : 0 < a.re) (ht0 : 0 < t)
    (hsh_ge : Real.exp (Real.pi * a.re * t) * c / 2 ≤ Real.sinh (Real.pi * a.re * t))
    (hcoerc : γ * ‖a‖ ≤ (b + Real.pi) * a.re - lam * |a.im|) :
    ‖Complex.exp (-((b : ℂ) * a * (t : ℂ))) *
      (Complex.sin ((lam : ℂ) * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))‖ ≤
      (2 / c) * Real.exp (-γ * ‖a‖ * t) := by
  have hexp_b : ‖Complex.exp (-((b : ℂ) * a * (t : ℂ)))‖ = Real.exp (-b * a.re * t) := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hexp_comb : Real.exp (-b * a.re * t) * Real.exp (lam * |a.im| * t) /
      Real.exp (Real.pi * a.re * t) ≤ Real.exp (-γ * ‖a‖ * t) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    refine Real.exp_le_exp.mpr ?_
    have h1 : lam * |a.im| - (b + Real.pi) * a.re ≤ -γ * ‖a‖ := by linarith
    nlinarith
  rw [norm_mul, hexp_b]
  calc Real.exp (-b * a.re * t) *
          ‖Complex.sin ((lam : ℂ) * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖
      ≤ Real.exp (-b * a.re * t) *
          (Real.exp (lam * |a.im| * t) / Real.sinh (Real.pi * a.re * t)) :=
        mul_le_mul_of_nonneg_left
          (norm_sin_mul_div_sinh_mul_le_exp_div_sinh hlam ha_re_pos ht0) (Real.exp_pos _).le
    _ ≤ Real.exp (-b * a.re * t) *
          (Real.exp (lam * |a.im| * t) / (Real.exp (Real.pi * a.re * t) * c / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le
          (div_pos (mul_pos (Real.exp_pos _) hc) two_pos) hsh_ge) (Real.exp_pos _).le
    _ = (2 / c) * (Real.exp (-b * a.re * t) * Real.exp (lam * |a.im| * t) /
          Real.exp (Real.pi * a.re * t)) := by
        field_simp [(Real.exp_pos (Real.pi * a.re * t)).ne', hc.ne']
    _ ≤ (2 / c) * Real.exp (-γ * ‖a‖ * t) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)

private lemma exists_norm_weightedBranchIntegral_sub_sum_le {μ lam δ b : ℝ}
    (hμ : μ < 1) (hlam : 0 < lam) (hb0 : 0 ≤ b) (hδ0 : 0 < δ)
    (hδ : δ < Real.arctan ((b + Real.pi) / lam)) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : ℂ}, a ∈ Complex.closedSector (Real.arctan ((b + Real.pi) / lam) - δ) → 1 ≤ ‖a‖ →
        ‖weightedBranchIntegral μ lam b a -
          ∑ k ∈ Finset.range N,
            (((ascPochhammer ℝ k).eval μ / (k.factorial : ℝ) : ℝ) : ℂ) *
              a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) *
              ((∫ τ in Set.Ioi (0 : ℝ),
                τ ^ (2 * k) * Real.exp (-(b * τ)) *
                  (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)) : ℝ) : ℂ)‖ ≤
        C * ‖a‖ ^ (-(2 * μ + 2 * (N : ℝ))) := by
  have hc : 0 < b + Real.pi := by linarith [Real.pi_pos]
  obtain ⟨σ, γ, hσ, hγ, _, hcoerc⟩ := exists_sector_coercivity_consts hc hlam hδ0 hδ
  obtain ⟨K_rem, hK_rem0, hK_rem⟩ := abs_one_sub_sq_rpow_neg_sub_sum_le μ N
  let c₁ : ℝ := 1 - Real.exp (-1)
  have hc₁ : 0 < c₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let c₀ : ℝ := 1 - Real.exp (-(Real.pi * σ))
  have hc₀ : 0 < c₀ :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos hσ]))
  let I_tail_poly : ℝ := ∫ t in Set.Ioo (1 / 2 : ℝ) 1,
    |(1 - t ^ 2) ^ (-μ) -
      ∑ k ∈ Finset.range N, ((ascPochhammer ℝ k).eval μ / (k.factorial : ℝ)) * t ^ (2 * k)|
  have hI_tail_poly0 : 0 ≤ I_tail_poly :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
  let M_exp : ℝ := ((2 * N + 1).factorial : ℝ) / (γ / 2) ^ (2 * N + 1)
  let C_mid : ℝ := K_rem * (2 * (1 / c₁ + Real.exp (1 / 2)) *
    (1 / (2 * Real.pi * σ)) ^ (2 * N + 1) +
    (2 / c₁) * Real.Gamma ((2 * N : ℕ) + 1) * γ ^ (-((2 * N : ℕ) + 1 : ℝ)))
  let C_right : ℝ := I_tail_poly * (2 / c₀) * M_exp
  let C_inf (k : ℕ) : ℝ := (|(ascPochhammer ℝ k).eval μ| / (k.factorial : ℝ)) *
    (2 / c₀) * (Real.Gamma ((2 * k : ℕ) + 1) * (γ / 2) ^ (-((2 * k : ℕ) + 1 : ℝ))) * M_exp
  let C_tot : ℝ := C_mid + C_right + ∑ k ∈ Finset.range N, C_inf k
  refine ⟨C_tot, by positivity, fun {a} ha_sec ha1 ↦ ?_⟩
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hwn_pos : 0 < ‖a‖ := by linarith
  obtain ⟨ha_re, ha_coerc⟩ := hcoerc a ha_sec
  have ha_re_ge_σ : σ ≤ a.re := (le_mul_of_one_le_right hσ.le ha1).trans ha_re
  have ha_re_pos : 0 < a.re := lt_of_lt_of_le hσ ha_re_ge_σ
  have ha_open_pi2 : a ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr ha_re_pos
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-((b : ℂ) * a * (t : ℂ))) *
      (Complex.sin ((lam : ℂ) * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))
  let c_k : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ k).eval μ / (k.factorial : ℝ)
  have htot_g : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (2 * k) * g t) (Set.Ioi 0) := by
    intro k
    let θ' : ℝ := Real.arctan ((b + Real.pi) / lam) - δ / 2
    have hθ'_lt_pi2 : θ' < Real.pi / 2 := by
      have := Real.arctan_lt_pi_div_two ((b + Real.pi) / lam); dsimp [θ']; linarith
    have ha' : a ∈ Complex.openSector θ' := by
      rcases Complex.mem_closedSector_iff.mp ha_sec with rfl | harg
      · exact absurd rfl ha0
      · exact Complex.mem_openSector_iff.mpr ⟨ha0, by dsimp [θ']; linarith⟩
    obtain ⟨C, hC⟩ := exists_quadratic_sector_bound_sin_div_sinh hlam hb0 (by linarith)
      (by linarith : δ / 2 < Real.arctan ((b + Real.pi) / lam)) k
    have hint_mul : IntegrableOn
        (fun t : ℝ ↦ (a ^ (2 * k))⁻¹ *
          ((a * (t : ℂ)) ^ (2 * k) * Complex.exp (-((b : ℂ) * (a * (t : ℂ)))) *
            (Complex.sin ((lam : ℂ) * (a * (t : ℂ))) /
              Complex.sinh ((Real.pi : ℂ) * (a * (t : ℂ))))))
        (Set.Ioi 0) :=
      (Complex.integrableOn_Ioi_mul_of_openSector_bound
        (differentiableOn_sector_monomial_sin_div_sinh hθ'_lt_pi2 k)
        ⟨C, fun w hw ↦ by simpa using hC w hw⟩ ha').const_mul (a ^ (2 * k))⁻¹
    refine hint_mul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    have hpow_ne : a ^ (2 * k) ≠ 0 := pow_ne_zero _ ha0
    rw [mul_pow, ← mul_assoc ((lam : ℂ)), ← mul_assoc ((Real.pi : ℂ)),
      show -((b : ℂ) * (a * (t : ℂ))) = -((b : ℂ) * a * (t : ℂ)) by ring]
    field_simp [hpow_ne]
  have hterm_rew : ∀ k : ℕ,
      (((ascPochhammer ℝ k).eval μ / (k.factorial : ℝ) : ℝ) : ℂ) *
        a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) *
        ((∫ τ in Set.Ioi (0 : ℝ),
          τ ^ (2 * k) * Real.exp (-(b * τ)) *
            (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)) : ℝ) : ℂ) =
      a ^ ((1 - 2 * μ : ℝ) : ℂ) * ((c_k k : ℂ) *
        ((∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (2 * k) * g t) +
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t)) := by
    intro k
    have hsplit_Ioi : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (2 * k) * g t) =
        (∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (2 * k) * g t) +
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((htot_g k).mono_set Set.Ioc_subset_Ioi_self)
          ((htot_g k).mono_set (Set.Ioi_subset_Ioi zero_le_one)),
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hscale : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (2 * k) * g t) =
        a ^ (-(2 * k + 1 : ℤ)) *
          ((∫ τ in Set.Ioi (0 : ℝ),
            τ ^ (2 * k) * Real.exp (-(b * τ)) *
              (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)) : ℝ) : ℂ) := by
      simpa only [g, mul_assoc] using
        setIntegral_Ioi_pow_mul_exp_mul_sin_div_sinh_eq hlam hb0 hδ0 hδ ha_sec ha0 k
    rw [← hsplit_Ioi, hscale]
    have hcpow : a ^ ((1 - 2 * μ : ℝ) : ℂ) * a ^ (-(2 * k + 1 : ℤ)) =
        a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ ha0]
      congr 1; push_cast; ring
    dsimp only [c_k]
    rw [← hcpow]; ring
  have hint_g_Ioo : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (2 * k) * g t) (Set.Ioo 0 1) :=
    fun k ↦ (htot_g k).mono_set Set.Ioo_subset_Ioi_self
  let rem : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (-μ) - ∑ k ∈ Finset.range N, c_k k * t ^ (2 * k)
  have hdecomp : weightedBranchIntegral μ lam b a -
      ∑ k ∈ Finset.range N,
        (((ascPochhammer ℝ k).eval μ / (k.factorial : ℝ) : ℝ) : ℂ) *
          a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) *
          ((∫ τ in Set.Ioi (0 : ℝ),
            τ ^ (2 * k) * Real.exp (-(b * τ)) *
              (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)) : ℝ) : ℂ) =
      a ^ ((1 - 2 * μ : ℝ) : ℂ) *
        ((∫ t in Set.Ioo (0 : ℝ) 1, (rem t : ℂ) * g t) -
        ∑ k ∈ Finset.range N, (c_k k : ℂ) *
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t) := by
    simp_rw [hterm_rew]
    rw [← Finset.mul_sum, weightedBranchIntegral, ← mul_sub]
    congr 1
    have hsum_add : ∑ k ∈ Finset.range N, (c_k k : ℂ) *
        ((∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (2 * k) * g t) +
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t) =
        (∑ k ∈ Finset.range N, (c_k k : ℂ) *
          ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (2 * k) * g t) +
        ∑ k ∈ Finset.range N, (c_k k : ℂ) *
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsum_add]
    have hsum_int : (∑ k ∈ Finset.range N, (c_k k : ℂ) *
        ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (2 * k) * g t) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          ∑ k ∈ Finset.range N, (c_k k : ℂ) * ((t : ℂ) ^ (2 * k) * g t) := by
      simp_rw [← integral_const_mul]
      exact (integral_finsetSum (Finset.range N) fun k _ ↦
        (hint_g_Ioo k).const_mul _).symm
    rw [hsum_int, ← sub_sub,
      ← integral_sub (integrableOn_weightedBranchIntegral_integrand hb0 hμ ha_open_pi2)
        (integrable_finsetSum (Finset.range N) fun k _ ↦ (hint_g_Ioo k).const_mul _)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    dsimp only [rem, g, c_k]
    rw [div_eq_mul_inv, mul_comm (Complex.exp _ * _), ← Complex.ofReal_inv,
      ← Real.rpow_neg h1t.le]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [Complex.ofReal_sub, Complex.ofReal_sum]
    push_cast; ring
  have hpi_sigma_a : Real.pi * σ * ‖a‖ ≤ Real.pi * a.re := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ha_re Real.pi_pos.le
  have hg_bd_small : ∀ {t : ℝ}, 0 < t → t ≤ 1 / 2 →
      ‖g t‖ ≤ 2 / c₁ + Real.exp (1 / 2) / (Real.pi * σ * ‖a‖ * t) := by
    intro t ht0 _
    have hpi_at_pos : 0 < Real.pi * a.re * t := mul_pos (mul_pos Real.pi_pos ha_re_pos) ht0
    have hexp_b : ‖Complex.exp (-((b : ℂ) * a * (t : ℂ)))‖ = Real.exp (-b * a.re * t) := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hsin_sinh := norm_sin_mul_div_sinh_mul_le_exp_div_sinh hlam ha_re_pos ht0
    have hexp_ub : Real.exp (-b * a.re * t) * Real.exp (lam * |a.im| * t) ≤
        Real.exp (Real.pi * a.re * t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlam_im : lam * |a.im| ≤ (b + Real.pi) * a.re := by
        linarith [mul_nonneg hγ.le (norm_nonneg a)]
      nlinarith
    have hquot : Real.exp (Real.pi * a.re * t) / Real.sinh (Real.pi * a.re * t) ≤
        2 / c₁ + Real.exp (1 / 2) / (Real.pi * σ * ‖a‖ * t) := by
      rcases le_or_gt (1 / 2 : ℝ) (Real.pi * a.re * t) with hu | hu
      · exact (exp_div_sinh_le_of_half_le hu).trans (le_add_of_nonneg_right (by positivity))
      · refine (exp_div_sinh_le_of_pos_lt_half hpi_at_pos hu).trans
          ((div_le_div_of_nonneg_left (Real.exp_pos (1 / 2)).le (by positivity)
            (mul_le_mul_of_nonneg_right hpi_sigma_a ht0.le)).trans ?_)
        exact le_add_of_nonneg_left (by positivity)
    dsimp only [g]
    rw [norm_mul, hexp_b]
    calc Real.exp (-b * a.re * t) *
            ‖Complex.sin ((lam : ℂ) * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖
        ≤ Real.exp (-b * a.re * t) *
            (Real.exp (lam * |a.im| * t) / Real.sinh (Real.pi * a.re * t)) :=
          mul_le_mul_of_nonneg_left hsin_sinh (Real.exp_pos _).le
      _ = (Real.exp (-b * a.re * t) * Real.exp (lam * |a.im| * t)) /
            Real.sinh (Real.pi * a.re * t) := by ring
      _ ≤ Real.exp (Real.pi * a.re * t) / Real.sinh (Real.pi * a.re * t) :=
          div_le_div_of_nonneg_right hexp_ub (Real.sinh_pos_iff.mpr hpi_at_pos).le
      _ ≤ 2 / c₁ + Real.exp (1 / 2) / (Real.pi * σ * ‖a‖ * t) := hquot
  have hg_bd_r₀ : ∀ {t : ℝ}, 1 / (2 * Real.pi * σ * ‖a‖) < t →
      ‖g t‖ ≤ (2 / c₁) * Real.exp (-γ * ‖a‖ * t) := by
    intro t ht_low
    have ht0 : 0 < t := lt_trans (by positivity) ht_low
    have hpi_at_ge : 1 / 2 ≤ Real.pi * a.re * t := by
      have h1 : 1 / 2 < Real.pi * σ * ‖a‖ * t := by
        rw [div_lt_iff₀ (by positivity)] at ht_low; linarith
      have h2 : Real.pi * σ * ‖a‖ * t ≤ Real.pi * a.re * t :=
        mul_le_mul_of_nonneg_right hpi_sigma_a ht0.le
      linarith
    have hsh_ge : Real.exp (Real.pi * a.re * t) * c₁ / 2 ≤ Real.sinh (Real.pi * a.re * t) := by
      rw [Real.sinh_eq]
      have hexp2 : Real.exp (-2 * (Real.pi * a.re * t)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have hid : Real.exp (Real.pi * a.re * t) * Real.exp (-2 * (Real.pi * a.re * t)) =
          Real.exp (-(Real.pi * a.re * t)) := by rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos (Real.pi * a.re * t)).le
      rw [hid] at hmul; dsimp [c₁]; linarith
    exact exp_div_sinh_ge_bound hlam hc₁ ha_re_pos ht0 hsh_ge ha_coerc
  have hg_bd_half : ∀ {t : ℝ}, 1 / 2 ≤ t →
      ‖g t‖ ≤ (2 / c₀) * Real.exp (-γ * ‖a‖ * t) := by
    intro t ht1
    have hpi_at_ge : Real.pi * σ / 2 ≤ Real.pi * a.re * t := by
      calc Real.pi * σ / 2 = (Real.pi * σ) * (1 / 2) := by ring
        _ ≤ (Real.pi * a.re) * t :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_re_ge_σ Real.pi_pos.le) ht1
              (by norm_num) (by positivity)
    have hsh_ge : Real.exp (Real.pi * a.re * t) * c₀ / 2 ≤ Real.sinh (Real.pi * a.re * t) := by
      rw [Real.sinh_eq]
      have hexp2 : Real.exp (-2 * (Real.pi * a.re * t)) ≤ Real.exp (-(Real.pi * σ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hid : Real.exp (Real.pi * a.re * t) * Real.exp (-2 * (Real.pi * a.re * t)) =
          Real.exp (-(Real.pi * a.re * t)) := by rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos (Real.pi * a.re * t)).le
      rw [hid] at hmul; dsimp [c₀]; linarith
    exact exp_div_sinh_ge_bound hlam hc₀ ha_re_pos (by linarith) hsh_ge ha_coerc
  have hexp_half_le_M : Real.exp (-(γ / 2) * ‖a‖) ≤ M_exp * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
    have hexp_ge := pow_div_factorial_le_exp (by positivity : 0 ≤ (γ / 2) * ‖a‖) (2 * N + 1)
    dsimp only [M_exp]
    rw [show -(γ / 2) * ‖a‖ = -((γ / 2) * ‖a‖) by ring, Real.exp_neg, inv_eq_one_div,
      show -(2 * (N : ℝ) + 1) = -(((2 * N + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hwn_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, div_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_pow] at hexp_ge
    linarith
  have hrem_int : IntegrableOn (fun t : ℝ ↦ (rem t : ℂ) * g t) (Set.Ioo 0 1) := by
    have h1 := integrableOn_weightedBranchIntegral_integrand (lam := lam) hb0 hμ ha_open_pi2
    have h2 := integrable_finsetSum (Finset.range N) fun k _ ↦
      (hint_g_Ioo k).const_mul (c_k k : ℂ)
    refine (h1.sub h2).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    dsimp only [Pi.sub_apply, rem, g]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.rpow_neg h1t.le]
    push_cast
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · exact mul_comm _ _
    · refine Finset.sum_congr (M := ℂ) rfl fun k _ ↦ ?_
      ring
  have h_Ioo_mid :
      ‖∫ t in Set.Ioo (0 : ℝ) (1 / 2), (rem t : ℂ) * g t‖ ≤
        C_mid * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
    let r₀ : ℝ := 1 / (2 * Real.pi * σ * ‖a‖)
    have hr₀ : 0 < r₀ := by positivity
    let B₀ : ℝ := 2 * (1 / c₁ + Real.exp (1 / 2)) * r₀ ^ (2 * N)
    let f_sm : ℝ → ℝ := (Set.Iic r₀).indicator (fun _ ↦ B₀)
    let f_lg : ℝ → ℝ := fun t ↦
      (2 / c₁) * (t ^ (2 * N) * Real.exp (-((γ * ‖a‖) * t)))
    have hf_sm_int : IntegrableOn f_sm (Set.Ioo (0 : ℝ) (1 / 2)) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Iic
    have hf_lg_Ioi : IntegrableOn f_lg (Set.Ioi 0) := by
      have hbase : IntegrableOn
          (fun t : ℝ ↦
            (2 / c₁) * (t ^ (((2 * N : ℕ) + 1 : ℝ) - 1) * Real.exp (-((γ * ‖a‖) * t))))
          (Set.Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_Ioi
          (p := (2 * N : ℕ) + 1) (α := γ * ‖a‖) (by positivity) (by positivity)).const_mul
          (2 / c₁)
      refine hbase.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [f_lg]; rw [add_sub_cancel_right, Real.rpow_natCast]
    have hf_lg_int : IntegrableOn f_lg (Set.Ioo (0 : ℝ) (1 / 2)) :=
      hf_lg_Ioi.mono_set Set.Ioo_subset_Ioi_self
    have hpt_bd : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ‖(rem t : ℂ) * g t‖ ≤ K_rem * (f_sm t + f_lg t) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hrem_bd := hK_rem t ⟨ht0.le, ht.2.le⟩
      have hf_sm_nonneg : 0 ≤ f_sm t :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) t
      have hf_lg_nonneg : 0 ≤ f_lg t := by dsimp [f_lg]; positivity
      calc |rem t| * ‖g t‖ ≤ (K_rem * t ^ (2 * N)) * ‖g t‖ :=
            mul_le_mul_of_nonneg_right hrem_bd (norm_nonneg _)
        _ = K_rem * (t ^ (2 * N) * ‖g t‖) := by ring
        _ ≤ K_rem * (f_sm t + f_lg t) := by
            refine mul_le_mul_of_nonneg_left ?_ hK_rem0
            rcases le_or_gt t r₀ with htr | htr
            · have hgt := hg_bd_small ht0 ht.2.le
              have h2N1 : 1 ≤ 2 * N := by omega
              have hpow_split : t ^ (2 * N) = t * t ^ (2 * N - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel h2N1]
              have h1_le : 2 / c₁ ≤ (1 / c₁) / (Real.pi * σ * ‖a‖ * t) := by
                have hpi_at_pos : 0 < Real.pi * σ * ‖a‖ * t :=
                  mul_pos (mul_pos (mul_pos Real.pi_pos hσ) hwn_pos) ht0
                have hpi_at : Real.pi * σ * ‖a‖ * t ≤ 1 / 2 := by
                  have htr' : t ≤ 1 / (2 * Real.pi * σ * ‖a‖) := htr
                  rw [le_div_iff₀ (by positivity)] at htr'; linarith
                calc 2 / c₁ = (1 / c₁) / (1 / 2) := by ring
                  _ ≤ (1 / c₁) / (Real.pi * σ * ‖a‖ * t) :=
                      div_le_div_of_nonneg_left (by positivity) hpi_at_pos hpi_at
              have hg_r₀ : ‖g t‖ ≤ 2 * (1 / c₁ + Real.exp (1 / 2)) * r₀ / t := by
                calc ‖g t‖ ≤ 2 / c₁ + Real.exp (1 / 2) / (Real.pi * σ * ‖a‖ * t) := hgt
                  _ ≤ (1 / c₁) / (Real.pi * σ * ‖a‖ * t) +
                        Real.exp (1 / 2) / (Real.pi * σ * ‖a‖ * t) := by gcongr
                  _ = 2 * (1 / c₁ + Real.exp (1 / 2)) * r₀ / t := by
                      dsimp [r₀]; field_simp [Real.pi_ne_zero, hσ.ne', hwn_pos.ne', ht0.ne']
              have hsm_val : f_sm t = B₀ := Set.indicator_of_mem htr _
              have ht_pow_le : t ^ (2 * N - 1) * r₀ ≤ r₀ ^ (2 * N) := by
                calc t ^ (2 * N - 1) * r₀ ≤ r₀ ^ (2 * N - 1) * r₀ :=
                      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le htr _) hr₀.le
                  _ = r₀ ^ (2 * N) := by rw [← pow_succ, Nat.sub_add_cancel h2N1]
              calc t ^ (2 * N) * ‖g t‖
                  ≤ (t * t ^ (2 * N - 1)) * (2 * (1 / c₁ + Real.exp (1 / 2)) * r₀ / t) := by
                    rw [← hpow_split]; exact mul_le_mul_of_nonneg_left hg_r₀ (by positivity)
                _ = 2 * (1 / c₁ + Real.exp (1 / 2)) * (t ^ (2 * N - 1) * r₀) := by
                    field_simp [ht0.ne']
                _ ≤ B₀ := by
                    dsimp [B₀]; exact mul_le_mul_of_nonneg_left ht_pow_le (by positivity)
                _ ≤ f_sm t + f_lg t := by rw [hsm_val]; linarith
            · have hgt := hg_bd_r₀ htr
              have hlg_eq : t ^ (2 * N) * ((2 / c₁) * Real.exp (-γ * ‖a‖ * t)) = f_lg t := by
                dsimp [f_lg]; rw [show -γ * ‖a‖ * t = -((γ * ‖a‖) * t) by ring]; ring
              calc t ^ (2 * N) * ‖g t‖
                  ≤ t ^ (2 * N) * ((2 / c₁) * Real.exp (-γ * ‖a‖ * t)) :=
                    mul_le_mul_of_nonneg_left hgt (by positivity)
                _ = f_lg t := hlg_eq
                _ ≤ f_sm t + f_lg t := le_add_of_nonneg_left hf_sm_nonneg
    have hint_sm : ∫ t in Set.Ioo (0 : ℝ) (1 / 2), f_sm t ≤
        2 * (1 / c₁ + Real.exp (1 / 2)) *
          (1 / (2 * Real.pi * σ)) ^ (2 * N + 1) * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
      have hsub : Set.Ioo (0 : ℝ) (1 / 2) ∩ Set.Iic r₀ ⊆ Set.Ioc (0 : ℝ) r₀ :=
        fun t ⟨ht, htr⟩ ↦ ⟨ht.1, htr⟩
      have hmeas_le : volume.real (Set.Ioo (0 : ℝ) (1 / 2) ∩ Set.Iic r₀) ≤ r₀ := by
        calc volume.real (Set.Ioo (0 : ℝ) (1 / 2) ∩ Set.Iic r₀)
            ≤ volume.real (Set.Ioc (0 : ℝ) r₀) :=
              measureReal_mono hsub (by simp)
          _ = r₀ := by simp [Real.volume_real_Ioc_of_le hr₀.le]
      rw [setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
      calc volume.real (Set.Ioo (0 : ℝ) (1 / 2) ∩ Set.Iic r₀) * B₀
          ≤ r₀ * B₀ := mul_le_mul_of_nonneg_right hmeas_le (by positivity)
        _ = 2 * (1 / c₁ + Real.exp (1 / 2)) * r₀ ^ (2 * N + 1) := by
            dsimp [B₀]; rw [pow_succ']; ring
        _ = 2 * (1 / c₁ + Real.exp (1 / 2)) *
              (1 / (2 * Real.pi * σ)) ^ (2 * N + 1) * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
            have hr₀_pow : r₀ ^ (2 * N + 1) =
                (1 / (2 * Real.pi * σ)) ^ (2 * N + 1) * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
              rw [show -(2 * (N : ℝ) + 1) = -(((2 * N + 1 : ℕ) : ℝ)) by push_cast; ring,
                Real.rpow_neg hwn_pos.le, Real.rpow_natCast, ← inv_pow, ← mul_pow]
              congr 1; dsimp [r₀]; ring
            rw [hr₀_pow]; ring
    have hint_lg : ∫ t in Set.Ioo (0 : ℝ) (1 / 2), f_lg t ≤
        (2 / c₁) * Real.Gamma ((2 * N : ℕ) + 1) * γ ^ (-((2 * N : ℕ) + 1 : ℝ)) *
          ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
      have hmono : ∫ t in Set.Ioo (0 : ℝ) (1 / 2), f_lg t ≤ ∫ t in Set.Ioi (0 : ℝ), f_lg t :=
        setIntegral_mono_set hf_lg_Ioi
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
            dsimp [f_lg]; positivity)
          Set.Ioo_subset_Ioi_self.eventuallySubset
      have heval : ∫ t in Set.Ioi (0 : ℝ), f_lg t =
          (2 / c₁) * (Real.Gamma ((2 * N : ℕ) + 1) * (γ * ‖a‖) ^ (-((2 * N : ℕ) + 1 : ℝ))) := by
        dsimp only [f_lg]
        rw [integral_const_mul]
        congr 1
        have hcongr : ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * N) * Real.exp (-((γ * ‖a‖) * t)) =
            ∫ t in Set.Ioi (0 : ℝ),
              t ^ (((2 * N : ℕ) + 1 : ℝ) - 1) * Real.exp (-((γ * ‖a‖) * t)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [add_sub_cancel_right, Real.rpow_natCast]
        rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity),
          mul_comm, one_div, Real.inv_rpow (mul_pos hγ hwn_pos).le,
          Real.rpow_neg (mul_pos hγ hwn_pos).le]
      refine hmono.trans ?_
      rw [heval, Real.mul_rpow hγ.le hwn_pos.le,
        show -((2 * N : ℕ) + 1 : ℝ) = -(2 * (N : ℝ) + 1) by push_cast; ring]
      ring_nf; exact le_rfl
    calc ‖∫ t in Set.Ioo (0 : ℝ) (1 / 2), (rem t : ℂ) * g t‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) (1 / 2), ‖(rem t : ℂ) * g t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioo (0 : ℝ) (1 / 2), K_rem * (f_sm t + f_lg t) :=
          setIntegral_mono_on (hrem_int.mono_set (Set.Ioo_subset_Ioo_right (by norm_num))).norm
            ((hf_sm_int.add hf_lg_int).const_mul K_rem) measurableSet_Ioo hpt_bd
      _ = K_rem * ((∫ t in Set.Ioo (0 : ℝ) (1 / 2), f_sm t) +
            ∫ t in Set.Ioo (0 : ℝ) (1 / 2), f_lg t) := by
          rw [integral_const_mul, integral_add hf_sm_int hf_lg_int]
      _ ≤ C_mid * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
          have hsum_le := add_le_add hint_sm hint_lg
          have hmul := mul_le_mul_of_nonneg_left hsum_le hK_rem0
          refine hmul.trans_eq ?_
          dsimp [C_mid]
          rw [show -((2 * N : ℕ) + 1 : ℝ) = -(2 * (N : ℝ) + 1) by push_cast; ring]
          ring
  have h_Ioo_right :
      ‖∫ t in Set.Ioo (1 / 2 : ℝ) 1, (rem t : ℂ) * g t‖ ≤
        C_right * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
    have hrem_abs_int : IntegrableOn (fun t : ℝ ↦ |rem t|) (Set.Ioo (1 / 2 : ℝ) 1) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-μ)) (Set.Ioo (0 : ℝ) 1) := by
        have hint_sub : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-μ)) (Set.Ioo (0 : ℝ) 1) := by
          have hi := (intervalIntegral.intervalIntegrable_rpow'
            (a := (0 : ℝ)) (b := 1) (r := -μ) (by linarith)).comp_sub_left 1
          rw [sub_self, sub_zero] at hi
          exact hi.2.mono_set Set.Ioo_subset_Ioc_self
        have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 - t ^ 2) ^ (-μ))
            (volume.restrict (Set.Ioo 0 1)) := by
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
          refine (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun t ht ↦ ?_
          dsimp only [Pi.sub_apply]
          exact Or.inl (by nlinarith [ht.1, ht.2])
        refine (hint_sub.const_mul (max 1 (2 ^ (-μ)))).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hsub_pos : 0 < 1 - t := sub_pos.mpr ht.2
        have hadd_pos : 0 < 1 + t := by linarith [ht.1]
        have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hsq_pos.le _),
          show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.mul_rpow hadd_pos.le hsub_pos.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hsub_pos.le _)
        rcases le_or_gt 0 (-μ) with hneg | hneg
        · exact (Real.rpow_le_rpow hadd_pos.le (by linarith [ht.2]) hneg).trans (le_max_right _ _)
        · exact ((Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) hneg.le).trans_eq
            (Real.rpow_zero _)).trans (le_max_left _ _)
      have h2 : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range N, c_k k * t ^ (2 * k))
          (Set.Ioo (0 : ℝ) 1) :=
        integrable_finsetSum (Finset.range N) fun k _ ↦
          ((continuous_const.mul (continuous_pow (2 * k))).integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self)
      exact ((h1.sub h2).mono_set (Set.Ioo_subset_Ioo_left (by norm_num))).norm
    have hpt_right : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
        ‖(rem t : ℂ) * g t‖ ≤ |rem t| * ((2 / c₀) * Real.exp (-(γ / 2) * ‖a‖)) := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((hg_bd_half ht.1.le).trans ?_) (abs_nonneg _)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hga : 0 < γ * ‖a‖ := mul_pos hγ hwn_pos
      nlinarith [ht.1]
    calc ‖∫ t in Set.Ioo (1 / 2 : ℝ) 1, (rem t : ℂ) * g t‖
        ≤ ∫ t in Set.Ioo (1 / 2 : ℝ) 1, ‖(rem t : ℂ) * g t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioo (1 / 2 : ℝ) 1, |rem t| * ((2 / c₀) * Real.exp (-(γ / 2) * ‖a‖)) :=
          setIntegral_mono_on (hrem_int.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))).norm
            (hrem_abs_int.mul_const _) measurableSet_Ioo hpt_right
      _ = I_tail_poly * ((2 / c₀) * Real.exp (-(γ / 2) * ‖a‖)) := integral_mul_const _ _
      _ ≤ I_tail_poly * ((2 / c₀) * (M_exp * ‖a‖ ^ (-(2 * (N : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_half_le_M (by positivity)) hI_tail_poly0
      _ = C_right * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by dsimp [C_right]; ring
  have h_Ioi_tail : ∀ k ∈ Finset.range N,
      ‖(c_k k : ℂ) * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t‖ ≤
        C_inf k * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
    intro k _
    let f_tail : ℝ → ℝ := fun t ↦ t ^ (2 * k) * Real.exp (-((γ / 2) * t))
    have hf_tail_Ioi0 : IntegrableOn f_tail (Set.Ioi (0 : ℝ)) := by
      refine (integrableOn_rpow_mul_exp_neg_mul_Ioi
        (p := (2 * k : ℕ) + 1) (α := γ / 2) (by positivity) (by positivity)).congr_fun
        (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [f_tail]; rw [add_sub_cancel_right, Real.rpow_natCast]
    have hf_tail_Ioi1 : IntegrableOn f_tail (Set.Ioi (1 : ℝ)) :=
      hf_tail_Ioi0.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hpt_tail : ∀ t ∈ Set.Ioi (1 : ℝ),
        ‖(t : ℂ) ^ (2 * k) * g t‖ ≤
          ((2 / c₀) * Real.exp (-(γ / 2) * ‖a‖)) * f_tail t := by
      intro t (ht1 : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hg_le := hg_bd_half (by linarith : (1 / 2 : ℝ) ≤ t)
      have hexp_split : Real.exp (-γ * ‖a‖ * t) ≤
          Real.exp (-(γ / 2) * ‖a‖) * Real.exp (-((γ / 2) * t)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hgt_a : t ≤ ‖a‖ * t := le_mul_of_one_le_left ht0.le ha1
        have hga_t : ‖a‖ ≤ ‖a‖ * t := le_mul_of_one_le_right hwn_pos.le ht1.le
        nlinarith [hγ]
      calc t ^ (2 * k) * ‖g t‖
          ≤ t ^ (2 * k) * ((2 / c₀) * Real.exp (-γ * ‖a‖ * t)) :=
            mul_le_mul_of_nonneg_left hg_le (by positivity)
        _ ≤ t ^ (2 * k) *
              ((2 / c₀) * (Real.exp (-(γ / 2) * ‖a‖) * Real.exp (-((γ / 2) * t)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_split (by positivity)) (by positivity)
        _ = ((2 / c₀) * Real.exp (-(γ / 2) * ‖a‖)) * f_tail t := by dsimp [f_tail]; ring
    have hint_tail_le : ∫ t in Set.Ioi (1 : ℝ), f_tail t ≤
        Real.Gamma ((2 * k : ℕ) + 1) * (γ / 2) ^ (-((2 * k : ℕ) + 1 : ℝ)) := by
      have hmono : ∫ t in Set.Ioi (1 : ℝ), f_tail t ≤ ∫ t in Set.Ioi (0 : ℝ), f_tail t :=
        setIntegral_mono_set hf_tail_Ioi0
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
            dsimp [f_tail]; positivity)
          (Set.Ioi_subset_Ioi zero_le_one).eventuallySubset
      have heval : ∫ t in Set.Ioi (0 : ℝ), f_tail t =
          Real.Gamma ((2 * k : ℕ) + 1) * (γ / 2) ^ (-((2 * k : ℕ) + 1 : ℝ)) := by
        have hcongr : ∫ t in Set.Ioi (0 : ℝ), f_tail t =
            ∫ t in Set.Ioi (0 : ℝ),
              t ^ (((2 * k : ℕ) + 1 : ℝ) - 1) * Real.exp (-((γ / 2) * t)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          dsimp only [f_tail]; rw [add_sub_cancel_right, Real.rpow_natCast]
        rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity),
          mul_comm, one_div, Real.inv_rpow (half_pos hγ).le, Real.rpow_neg (half_pos hγ).le]
      exact hmono.trans_eq heval
    have hint_norm_le : ‖∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t‖ ≤
        ((2 / c₀) * (M_exp * ‖a‖ ^ (-(2 * (N : ℝ) + 1)))) *
          (Real.Gamma ((2 * k : ℕ) + 1) * (γ / 2) ^ (-((2 * k : ℕ) + 1 : ℝ))) := by
      calc ‖∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t‖
          ≤ ∫ t in Set.Ioi (1 : ℝ), ‖(t : ℂ) ^ (2 * k) * g t‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi (1 : ℝ), ((2 / c₀) * Real.exp (-(γ / 2) * ‖a‖)) * f_tail t :=
            setIntegral_mono_on ((htot_g k).mono_set (Set.Ioi_subset_Ioi zero_le_one)).norm
              (hf_tail_Ioi1.const_mul _) measurableSet_Ioi hpt_tail
        _ = ((2 / c₀) * Real.exp (-(γ / 2) * ‖a‖)) * ∫ t in Set.Ioi (1 : ℝ), f_tail t :=
            integral_const_mul _ _
        _ ≤ ((2 / c₀) * (M_exp * ‖a‖ ^ (-(2 * (N : ℝ) + 1)))) *
              (Real.Gamma ((2 * k : ℕ) + 1) * (γ / 2) ^ (-((2 * k : ℕ) + 1 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_half_le_M (by positivity)) hint_tail_le
              (setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) ↦
                mul_nonneg (pow_nonneg (zero_lt_one.trans ht).le _) (Real.exp_pos _).le)
              (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hck_abs : |c_k k| = |(ascPochhammer ℝ k).eval μ| / (k.factorial : ℝ) := by
      dsimp [c_k]
      rw [abs_div, abs_of_pos (a := (k.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    calc |c_k k| * ‖∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t‖
        ≤ (|(ascPochhammer ℝ k).eval μ| / (k.factorial : ℝ)) *
            (((2 / c₀) * (M_exp * ‖a‖ ^ (-(2 * (N : ℝ) + 1)))) *
              (Real.Gamma ((2 * k : ℕ) + 1) * (γ / 2) ^ (-((2 * k : ℕ) + 1 : ℝ)))) := by
          rw [← hck_abs]; exact mul_le_mul_of_nonneg_left hint_norm_le (abs_nonneg _)
      _ = C_inf k * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by dsimp [C_inf]; ring
  rw [hdecomp, norm_mul, Complex.norm_cpow_real, setIntegral_Ioo_split_half hrem_int]
  have hinner_bd :
      ‖((∫ t in Set.Ioo (0 : ℝ) (1 / 2), (rem t : ℂ) * g t) +
          ∫ t in Set.Ioo (1 / 2 : ℝ) 1, (rem t : ℂ) * g t) -
        ∑ k ∈ Finset.range N, (c_k k : ℂ) *
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t‖ ≤
      C_tot * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
    calc ‖((∫ t in Set.Ioo (0 : ℝ) (1 / 2), (rem t : ℂ) * g t) +
            ∫ t in Set.Ioo (1 / 2 : ℝ) 1, (rem t : ℂ) * g t) -
          ∑ k ∈ Finset.range N, (c_k k : ℂ) *
            ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t‖
        ≤ ‖(∫ t in Set.Ioo (0 : ℝ) (1 / 2), (rem t : ℂ) * g t) +
            ∫ t in Set.Ioo (1 / 2 : ℝ) 1, (rem t : ℂ) * g t‖ +
          ‖∑ k ∈ Finset.range N, (c_k k : ℂ) *
            ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t‖ := norm_sub_le _ _
      _ ≤ (‖∫ t in Set.Ioo (0 : ℝ) (1 / 2), (rem t : ℂ) * g t‖ +
            ‖∫ t in Set.Ioo (1 / 2 : ℝ) 1, (rem t : ℂ) * g t‖) +
          ∑ k ∈ Finset.range N, ‖(c_k k : ℂ) *
            ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t‖ :=
          add_le_add (norm_add_le _ _) (norm_sum_le _ _)
      _ ≤ (C_mid * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) + C_right * ‖a‖ ^ (-(2 * (N : ℝ) + 1))) +
          ∑ k ∈ Finset.range N, C_inf k * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) :=
          add_le_add (add_le_add h_Ioo_mid h_Ioo_right) (Finset.sum_le_sum h_Ioi_tail)
      _ = C_tot * ‖a‖ ^ (-(2 * (N : ℝ) + 1)) := by
          rw [← Finset.sum_mul]; dsimp [C_tot]; ring
  calc ‖a‖ ^ (1 - 2 * μ) *
          ‖((∫ t in Set.Ioo (0 : ℝ) (1 / 2), (rem t : ℂ) * g t) +
              ∫ t in Set.Ioo (1 / 2 : ℝ) 1, (rem t : ℂ) * g t) -
            ∑ k ∈ Finset.range N, (c_k k : ℂ) *
              ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (2 * k) * g t‖
      ≤ ‖a‖ ^ (1 - 2 * μ) * (C_tot * ‖a‖ ^ (-(2 * (N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hinner_bd (Real.rpow_nonneg hwn_pos.le _)
    _ = C_tot * (‖a‖ ^ (1 - 2 * μ) * ‖a‖ ^ (-(2 * (N : ℝ) + 1))) := by ring
    _ = C_tot * ‖a‖ ^ (-(2 * μ + 2 * (N : ℝ))) := by
        rw [← Real.rpow_add hwn_pos]; congr 2; ring

/-! ### 2. Large-$a$ Poincaré Expansion of $H_\mu^-(a; \lambda)$ (``) -/

/-- The $k$-th Poincaré asymptotic coefficient $\frac{(\mu)_k B_k(\lambda)}{k!}$ of
$H_\mu^-(a; \lambda)$ (``). -/
def branchMinusAsympCoeff (μ lam : ℝ) (k : ℕ) : ℝ :=
  ((ascPochhammer ℝ k).eval μ * asympCoeffMinus lam k) / (k.factorial : ℝ)

/-- Definitional unfolding of `branchMinusAsympCoeff`. -/
theorem branchMinusAsympCoeff_def (μ lam : ℝ) (k : ℕ) :
    branchMinusAsympCoeff μ lam k =
      ((ascPochhammer ℝ k).eval μ * asympCoeffMinus lam k) / (k.factorial : ℝ) := by
  unfold branchMinusAsympCoeff; rfl

/-- The $k$-th formal asymptotic term $\frac{(\mu)_k B_k(\lambda)}{k!}\,a^{-(2\mu + 2k)}$ of
$H_\mu^-(a; \lambda)$ (``). -/
def branchMinusAsympTerm (μ lam : ℝ) (a : ℂ) (k : ℕ) : ℂ :=
  (branchMinusAsympCoeff μ lam k : ℂ) * a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ)

/-- Definitional unfolding of `branchMinusAsympTerm`. -/
theorem branchMinusAsympTerm_def (μ lam : ℝ) (a : ℂ) (k : ℕ) :
    branchMinusAsympTerm μ lam a k =
      (branchMinusAsympCoeff μ lam k : ℂ) * a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
  unfold branchMinusAsympTerm; rfl

/-- Uniform all-orders Poincaré asymptotic expansion (``) of $H_\mu^-(a; \lambda)$ as
$\|a\| \to \infty$ on the Stokes subsector
$|\arg a| \le \arctan(\pi / \lambda) - \delta$ for $\mu < 1$, $\lambda > 0$, and
$0 < \delta < \arctan(\pi / \lambda)$:
$$H_\mu^-(a; \lambda) \sim \sum_{k=0}^\infty \frac{(\mu)_k B_k(\lambda)}{k!}\,a^{-(2\mu + 2k)}.$$
-/
theorem hasAllOrdersPoincareExpansion_branchIntegralMinus {μ lam δ : ℝ}
    (hμ : μ < 1) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (Real.pi / lam)) :
    HasAllOrdersPoincareExpansion
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.arctan (Real.pi / lam) - δ)))
      (fun (k : ℕ) (a : ℂ) ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun a : ℂ ↦ branchIntegralMinus μ a lam)
      (fun k : ℕ ↦ (branchMinusAsympCoeff μ lam k : ℂ)) := by
  let S := Complex.closedSector (Real.arctan (Real.pi / lam) - δ)
  let l := Filter.comap norm atTop ⊓ 𝓟 S
  have hpos : ∀ {N : ℕ}, 1 ≤ N →
      HasPoincareExpansion l
        (fun (k : ℕ) (a : ℂ) ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
        (fun a : ℂ ↦ branchIntegralMinus μ a lam)
        (fun k : ℕ ↦ (branchMinusAsympCoeff μ lam k : ℂ)) N := by
    intro N hN
    have hδ' : δ < Real.arctan ((0 + Real.pi) / lam) := by simpa using hδ
    obtain ⟨C, _, hC⟩ := exists_norm_weightedBranchIntegral_sub_sum_le hμ hlam le_rfl hδ0 hδ' hN
    rw [hasPoincareExpansion_iff, isBigO_iff]
    refine ⟨C, ?_⟩
    have h1 : ∀ᶠ a : ℂ in l, 1 ≤ ‖a‖ :=
      mem_inf_of_left (mem_comap.mpr ⟨Set.Ici 1, mem_atTop 1, fun _ h ↦ h⟩)
    have h2 : ∀ᶠ a : ℂ in l, a ∈ S := mem_inf_of_right (mem_principal_self S)
    filter_upwards [h1, h2] with a ha1 ha_sec
    have ha_sec' : a ∈ Complex.closedSector (Real.arctan ((0 + Real.pi) / lam) - δ) := by
      simpa [S] using ha_sec
    have hbd := hC ha_sec' ha1
    rw [weightedBranchIntegral_zero_eq] at hbd
    rw [norm_cpow_neg_ofReal]
    refine le_trans (le_of_eq ?_) hbd
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, branchMinusAsympCoeff_def, asympCoeffMinus_def]
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
    push_cast; ring
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (hpos (le_refl 1)).mono (isAsymptoticScale_cpow_neg_two_mul_add μ S) (Nat.zero_le 1)
  · exact hpos hN

/-- Ray Poincaré asymptotic expansion of $H_\mu^-(r w; \lambda)$ as $r \to +\infty$ for any
unit-or-nonzero ray direction $w \ne 0$ strictly inside the Stokes sector
$|\arg w| < \arctan(\pi / \lambda)$. -/
theorem hasAllOrdersPoincareExpansion_branchIntegralMinus_ray {μ lam : ℝ} {w : ℂ}
    (hμ : μ < 1) (hlam : 0 < lam) (hw0 : w ≠ 0) (hw : |w.arg| < Real.arctan (Real.pi / lam)) :
    HasAllOrdersPoincareExpansion atTop
      (fun (k : ℕ) (r : ℝ) ↦ ((r : ℂ) * w) ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun r : ℝ ↦ branchIntegralMinus μ ((r : ℂ) * w) lam)
      (fun k : ℕ ↦ (branchMinusAsympCoeff μ lam k : ℂ)) := by
  let δ : ℝ := (Real.arctan (Real.pi / lam) - |w.arg|) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ : δ < Real.arctan (Real.pi / lam) := by
    have := abs_nonneg w.arg; dsimp [δ]; linarith
  have hw_sec : w ∈ Complex.closedSector (Real.arctan (Real.pi / lam) - δ) :=
    Complex.mem_closedSector_iff.mpr (Or.inr (by dsimp [δ]; linarith))
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) atTop
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.arctan (Real.pi / lam) - δ))) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine (tendsto_id.atTop_mul_const hnorm_pos).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      dsimp only [Function.comp_apply, id_eq]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact ofReal_mul_mem_closedSector hr hw_sec
  intro N
  rw [hasPoincareExpansion_iff]
  exact ((hasPoincareExpansion_iff.mp
    (hasAllOrdersPoincareExpansion_branchIntegralMinus hμ hlam hδ0 hδ N)).comp_tendsto htend)

/-- Positive-real-axis Poincaré asymptotic expansion (``) of $H_\mu^-(r; \lambda)$ as
$r \to +\infty$ for all $\mu < 1$ and $\lambda > 0$. -/
theorem hasAllOrdersPoincareExpansion_branchIntegralMinus_real {μ lam : ℝ}
    (hμ : μ < 1) (hlam : 0 < lam) :
    HasAllOrdersPoincareExpansion atTop
      (fun (k : ℕ) (r : ℝ) ↦ (r : ℂ) ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun r : ℝ ↦ branchIntegralMinus μ (r : ℂ) lam)
      (fun k : ℕ ↦ (branchMinusAsympCoeff μ lam k : ℂ)) := by
  have hatan : 0 < Real.arctan (Real.pi / lam) :=
    Real.arctan_pos.mpr (div_pos Real.pi_pos hlam)
  have hray := hasAllOrdersPoincareExpansion_branchIntegralMinus_ray (w := 1) hμ hlam one_ne_zero
    (by simpa [Complex.arg_one] using hatan)
  simpa [mul_one] using hray

/-! ### 3. Large-$a$ Poincaré Expansion of $H_\mu^+(a; \lambda)$ (``) -/

/-- The $k$-th Poincaré asymptotic coefficient $\frac{(-1)^k (\mu)_k \hat{B}_k(\lambda)}{k!}$ of
$H_\mu^+(a; \lambda)$ (``). -/
def branchPlusAsympCoeff (μ lam : ℝ) (k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval μ * asympCoeffPlus lam k) / (k.factorial : ℝ)

/-- Definitional unfolding of `branchPlusAsympCoeff`. -/
theorem branchPlusAsympCoeff_def (μ lam : ℝ) (k : ℕ) :
    branchPlusAsympCoeff μ lam k =
      ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval μ * asympCoeffPlus lam k) / (k.factorial : ℝ) := by
  unfold branchPlusAsympCoeff; rfl

/-- The $k$-th formal asymptotic term
$\frac{(-1)^k (\mu)_k \hat{B}_k(\lambda)}{k!}\,a^{-(2\mu + 2k)}$ of $H_\mu^+(a; \lambda)$
(``). -/
def branchPlusAsympTerm (μ lam : ℝ) (a : ℂ) (k : ℕ) : ℂ :=
  (branchPlusAsympCoeff μ lam k : ℂ) * a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ)

/-- Definitional unfolding of `branchPlusAsympTerm`. -/
theorem branchPlusAsympTerm_def (μ lam : ℝ) (a : ℂ) (k : ℕ) :
    branchPlusAsympTerm μ lam a k =
      (branchPlusAsympCoeff μ lam k : ℂ) * a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
  unfold branchPlusAsympTerm; rfl

/-- Uniform all-orders Poincaré asymptotic expansion (``) of $H_\mu^+(a; \lambda)$ as
$\|a\| \to \infty$ on the Stokes subsector
$|\arg a| \le \arctan(2\pi / \lambda) - \delta$ for $\mu < 1$, $\lambda > 0$, and
$0 < \delta < \arctan(2\pi / \lambda)$:
$$H_\mu^+(a; \lambda) \sim
\sum_{k=0}^\infty \frac{(-1)^k (\mu)_k \hat{B}_k(\lambda)}{k!}\,a^{-(2\mu + 2k)}.$$
-/
theorem hasAllOrdersPoincareExpansion_branchIntegralPlus {μ lam δ : ℝ}
    (hμ : μ < 1) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (2 * Real.pi / lam)) :
    HasAllOrdersPoincareExpansion
      (Filter.comap norm atTop ⊓
        𝓟 (Complex.closedSector (Real.arctan (2 * Real.pi / lam) - δ)))
      (fun (k : ℕ) (a : ℂ) ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun a : ℂ ↦ branchIntegralPlus μ a lam)
      (fun k : ℕ ↦ (branchPlusAsympCoeff μ lam k : ℂ)) := by
  let S := Complex.closedSector (Real.arctan (2 * Real.pi / lam) - δ)
  let l := Filter.comap norm atTop ⊓ 𝓟 S
  have h2pi : Real.pi + Real.pi = 2 * Real.pi := (two_mul Real.pi).symm
  have hpos : ∀ {N : ℕ}, 1 ≤ N →
      HasPoincareExpansion l
        (fun (k : ℕ) (a : ℂ) ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
        (fun a : ℂ ↦ branchIntegralPlus μ a lam)
        (fun k : ℕ ↦ (branchPlusAsympCoeff μ lam k : ℂ)) N := by
    intro N hN
    have hδ' : δ < Real.arctan ((Real.pi + Real.pi) / lam) := by rwa [h2pi]
    obtain ⟨C, _, hC⟩ := exists_norm_weightedBranchIntegral_sub_sum_le
      hμ hlam Real.pi_pos.le hδ0 hδ' hN
    rw [hasPoincareExpansion_iff, isBigO_iff]
    refine ⟨C, ?_⟩
    have h1 : ∀ᶠ a : ℂ in l, 1 ≤ ‖a‖ :=
      mem_inf_of_left (mem_comap.mpr ⟨Set.Ici 1, mem_atTop 1, fun _ h ↦ h⟩)
    have h2 : ∀ᶠ a : ℂ in l, a ∈ S := mem_inf_of_right (mem_principal_self S)
    filter_upwards [h1, h2] with a ha1 ha_sec
    have ha_sec' : a ∈ Complex.closedSector (Real.arctan ((Real.pi + Real.pi) / lam) - δ) := by
      rwa [h2pi]
    have hbd := hC ha_sec' ha1
    rw [weightedBranchIntegral_pi_eq] at hbd
    rw [norm_cpow_neg_ofReal]
    refine le_trans (le_of_eq ?_) hbd
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, branchPlusAsympCoeff_def, ← asympCoeffPlus_eq_integral lam k]
    push_cast; ring
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (hpos (le_refl 1)).mono (isAsymptoticScale_cpow_neg_two_mul_add μ S) (Nat.zero_le 1)
  · exact hpos hN

/-- Ray Poincaré asymptotic expansion of $H_\mu^+(r w; \lambda)$ as $r \to +\infty$ for any
$w \ne 0$ strictly inside the Stokes sector $|\arg w| < \arctan(2\pi / \lambda)$. -/
theorem hasAllOrdersPoincareExpansion_branchIntegralPlus_ray {μ lam : ℝ} {w : ℂ}
    (hμ : μ < 1) (hlam : 0 < lam) (hw0 : w ≠ 0) (hw : |w.arg| < Real.arctan (2 * Real.pi / lam)) :
    HasAllOrdersPoincareExpansion atTop
      (fun (k : ℕ) (r : ℝ) ↦ ((r : ℂ) * w) ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun r : ℝ ↦ branchIntegralPlus μ ((r : ℂ) * w) lam)
      (fun k : ℕ ↦ (branchPlusAsympCoeff μ lam k : ℂ)) := by
  let δ : ℝ := (Real.arctan (2 * Real.pi / lam) - |w.arg|) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ : δ < Real.arctan (2 * Real.pi / lam) := by
    have := abs_nonneg w.arg; dsimp [δ]; linarith
  have hw_sec : w ∈ Complex.closedSector (Real.arctan (2 * Real.pi / lam) - δ) :=
    Complex.mem_closedSector_iff.mpr (Or.inr (by dsimp [δ]; linarith))
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) atTop
      (Filter.comap norm atTop ⊓
        𝓟 (Complex.closedSector (Real.arctan (2 * Real.pi / lam) - δ))) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine (tendsto_id.atTop_mul_const hnorm_pos).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      dsimp only [Function.comp_apply, id_eq]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact ofReal_mul_mem_closedSector hr hw_sec
  intro N
  rw [hasPoincareExpansion_iff]
  exact ((hasPoincareExpansion_iff.mp
    (hasAllOrdersPoincareExpansion_branchIntegralPlus hμ hlam hδ0 hδ N)).comp_tendsto htend)

/-- Positive-real-axis Poincaré asymptotic expansion (``) of $H_\mu^+(r; \lambda)$ as
$r \to +\infty$ for all $\mu < 1$ and $\lambda > 0$. -/
theorem hasAllOrdersPoincareExpansion_branchIntegralPlus_real {μ lam : ℝ}
    (hμ : μ < 1) (hlam : 0 < lam) :
    HasAllOrdersPoincareExpansion atTop
      (fun (k : ℕ) (r : ℝ) ↦ (r : ℂ) ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun r : ℝ ↦ branchIntegralPlus μ (r : ℂ) lam)
      (fun k : ℕ ↦ (branchPlusAsympCoeff μ lam k : ℂ)) := by
  have hatan : 0 < Real.arctan (2 * Real.pi / lam) :=
    Real.arctan_pos.mpr (div_pos (mul_pos two_pos Real.pi_pos) hlam)
  have hray := hasAllOrdersPoincareExpansion_branchIntegralPlus_ray (w := 1) hμ hlam one_ne_zero
    (by simpa [Complex.arg_one] using hatan)
  simpa [mul_one] using hray

end Papers.arxiv_2111_09623
