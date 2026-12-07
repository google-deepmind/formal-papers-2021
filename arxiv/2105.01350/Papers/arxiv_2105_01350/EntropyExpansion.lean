module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Günlü, Ueli Maurer, João Ribeiro,
   "Effects of Quantization on the Multiple-Round Secret-Key Capacity", arXiv:2105.01350 (v3),
   https://arxiv.org/abs/2105.01350. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01350.ClosedFormMI
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Series Expansions and Quadratic Scaling Limit

This module proves the series expansions for the Gaussian-to-BSC crossover probabilities and
binary entropy (Eqs. (10)–(14)) and derives the exact `Q → ∞` quadratic scaling limit
`lim_{Q → ∞} Q^2 · I(X_q; Y_q | Z_q) = 2 w^4 (1 - erf(w / √2)^2)^2 / (π^2 ln 2)` uniformly on
bounded intervals `w ∈ (0, M]` (Eq. (9)) for Günlü, Maurer, and Ribeiro (`arXiv:2105.01350v3`,
Section III), proved under standard Lean axioms.

## Main declarations

- `erf_sub_linear_bounds`, `aliceCrossover_sub_isBigO`, `abs_binEntropy_half_add_sub_le`,
  `binEntropyBits_sub_quartic_isBigO`, `crossoverSameProb_eq_sub`,
  `crossoverCondDiff_sub_isBigO`, `crossoverCondSame_sub_isBigO`: Asymptotic and Taylor
  expansions (Eqs. (10)–(14)).
- `uniform_mul_sq_condMutualInfoBits_approx`, `tendsto_mul_sq_condMutualInfoBits`: Uniform
  `Q^2 · I(X_q; Y_q | Z_q)` approximation on `(0, M]` and exact limit as `Q → ∞` (Eq. (9)).

## Source correspondence

- `arXiv:2105.01350v3`, Section III (``), Eqs. (9)–(14)
  (``, ``, ``,
  ``–``).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2105_01350

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-! ### 1. Series Expansions (Eqs. (10)–(14)) -/

private lemma nonneg_of_hasDerivAt_nonneg_Icc {b : ℝ} {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ f' x) {u : ℝ} (hu0 : 0 ≤ u) (hub : u ≤ b) :
    0 ≤ f u := by
  have hm : MonotoneOn f (Set.Icc 0 b) := monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (fun x hx ↦ (hd x hx).differentiableAt.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hpos x (interior_subset hx)
  simpa [hf0] using hm ⟨le_rfl, le_trans hu0 hub⟩ ⟨hu0, hub⟩ hu0

/-- Elementary two-sided error-function linear approximation bounds on `[0, ∞)`:
`0 ≤ (2 / √π) z - erf(z) ≤ (2 / (3 √π)) z^3`. -/
theorem erf_sub_linear_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (2 / Real.sqrt Real.pi) * z - TauCeti.Real.erf z ∧
      (2 / Real.sqrt Real.pi) * z - TauCeti.Real.erf z ≤
        (2 / (3 * Real.sqrt Real.pi)) * z ^ 3 := by
  have hc : 0 ≤ 2 / Real.sqrt Real.pi := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  let f₁ : ℝ → ℝ := fun x ↦ (2 / Real.sqrt Real.pi) * x - TauCeti.Real.erf x
  have hd₁ : ∀ x : ℝ, HasDerivAt f₁ ((2 / Real.sqrt Real.pi) * (1 - Real.exp (-x ^ 2))) x :=
    fun x ↦ (((hasDerivAt_id' x).const_mul (2 / Real.sqrt Real.pi)).sub
      (TauCeti.Real.hasDerivAt_erf x)).congr_deriv (by ring)
  let f₂ : ℝ → ℝ := fun x ↦ (2 / (3 * Real.sqrt Real.pi)) * x ^ 3 - f₁ x
  have hd₂ : ∀ x : ℝ, HasDerivAt f₂
      ((2 / Real.sqrt Real.pi) * (Real.exp (-x ^ 2) - (1 - x ^ 2))) x := fun x ↦
    (((hasDerivAt_pow 3 x).const_mul (2 / (3 * Real.sqrt Real.pi))).sub (hd₁ x)).congr_deriv
      (by push_cast; field_simp; ring)
  have h1 : 0 ≤ f₁ z := nonneg_of_hasDerivAt_nonneg_Icc
    (by simp [f₁, TauCeti.Real.erf_zero]) (fun x _ ↦ hd₁ x)
    (fun x _ ↦ mul_nonneg hc (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))) hz le_rfl
  have h2 : 0 ≤ f₂ z := nonneg_of_hasDerivAt_nonneg_Icc
    (by simp [f₂, f₁, TauCeti.Real.erf_zero]) (fun x _ ↦ hd₂ x)
    (fun x _ ↦ mul_nonneg hc (by linarith [Real.add_one_le_exp (-x ^ 2)])) hz le_rfl
  exact ⟨h1, by linarith⟩

private lemma abs_erf_sub_linear_le (z : ℝ) :
    |(2 / Real.sqrt Real.pi) * z - TauCeti.Real.erf z| ≤
      (2 / (3 * Real.sqrt Real.pi)) * |z| ^ 3 := by
  rcases le_or_gt 0 z with hz | hz
  · obtain ⟨h0, hup⟩ := erf_sub_linear_bounds hz
    rwa [abs_of_nonneg h0, abs_of_nonneg hz]
  · obtain ⟨h0, hup⟩ := erf_sub_linear_bounds (by linarith : 0 ≤ -z)
    rw [show (2 / Real.sqrt Real.pi) * z - TauCeti.Real.erf z =
        -((2 / Real.sqrt Real.pi) * (-z) - TauCeti.Real.erf (-z)) by
      rw [TauCeti.Real.erf_neg]; ring, abs_neg, abs_of_nonneg h0, abs_of_neg hz]
    exact hup

/-- Asymptotic expansion `ε = 1/2 - w / √(2 π Q) + O(1 / Q^{3/2})` as `Q → ∞`. -/
theorem aliceCrossover_sub_isBigO (w : ℝ) :
    (fun Q : ℝ ↦ aliceCrossover w Q - (1 / 2 - w / Real.sqrt (2 * Real.pi * Q)))
      =O[Filter.atTop] (fun Q : ℝ ↦ 1 / Q ^ ((3 : ℝ) / 2)) := by
  refine Asymptotics.IsBigO.of_bound
    (|w| ^ 3 / (3 * Real.sqrt Real.pi * Real.sqrt 2 ^ 3)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with Q hQ
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hsqrt_piQ : Real.sqrt (2 * Real.pi * Q) = Real.sqrt Real.pi * Real.sqrt (2 * Q) := by
    rw [show 2 * Real.pi * Q = Real.pi * (2 * Q) by ring, Real.sqrt_mul Real.pi_pos.le]
  have hsqrt_pow : Real.sqrt Q ^ 3 = Q ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; norm_num
  have hdiff : aliceCrossover w Q - (1 / 2 - w / Real.sqrt (2 * Real.pi * Q)) =
      (1 / 2) * ((2 / Real.sqrt Real.pi) * (w / Real.sqrt (2 * Q)) -
        TauCeti.Real.erf (w / Real.sqrt (2 * Q))) := by
    rw [aliceCrossover_def, hsqrt_piQ]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul,
    show |(1 / 2 : ℝ)| = 1 / 2 by norm_num,
    abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos hQ0 _))]
  have hb := abs_erf_sub_linear_le (w / Real.sqrt (2 * Q))
  have hrhs : |w / Real.sqrt (2 * Q)| ^ 3 = |w| ^ 3 / (Real.sqrt 2 ^ 3 * Q ^ ((3 : ℝ) / 2)) := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith)), div_pow,
      Real.sqrt_mul (by norm_num) Q, mul_pow, hsqrt_pow]
  rw [hrhs] at hb
  linarith [show (1 / 2 : ℝ) * ((2 / (3 * Real.sqrt Real.pi)) *
      (|w| ^ 3 / (Real.sqrt 2 ^ 3 * Q ^ ((3 : ℝ) / 2)))) =
      (|w| ^ 3 / (3 * Real.sqrt Real.pi * Real.sqrt 2 ^ 3)) *
        (1 / Q ^ ((3 : ℝ) / 2)) by ring]

/-- Explicit sixth-order Taylor remainder bound for natural-log binary entropy around `1 / 2`
on `|t| ≤ 1 / 4`. -/
theorem abs_binEntropy_half_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 4) :
    |Real.binEntropy (1 / 2 + t) - (Real.log 2 - 2 * t ^ 2 - (4 / 3) * t ^ 4)| ≤ 4 * t ^ 6 := by
  have huniv : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 →
      |Real.binEntropy (1 / 2 + u) - (Real.log 2 - 2 * u ^ 2 - (4 / 3) * u ^ 4)| ≤
        4 * u ^ 6 := by
    intro u hu0 hu1
    let R : ℝ → ℝ := fun x ↦
      Real.binEntropy (1 / 2 + x) - (Real.log 2 - 2 * x ^ 2 - (4 / 3) * x ^ 4)
    let R₁ : ℝ → ℝ := fun x ↦
      Real.log (1 / 2 - x) - Real.log (1 / 2 + x) + 4 * x + (16 / 3) * x ^ 3
    let R₂ : ℝ → ℝ := fun x ↦ -64 * x ^ 4 / (1 - 4 * x ^ 2)
    have hdR : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt R (R₁ x) x := fun x ⟨hx0, hx1⟩ ↦ by
      have hp0 : (1 / 2 : ℝ) + x ≠ 0 := by linarith
      have hp1 : (1 / 2 : ℝ) + x ≠ 1 := by linarith
      have hb := (Real.hasDerivAt_binEntropy hp0 hp1).comp x
        ((hasDerivAt_id' x).const_add (1 / 2))
      have hpoly := ((hasDerivAt_const x (Real.log 2)).sub ((hasDerivAt_pow 2 x).const_mul 2)).sub
        ((hasDerivAt_pow 4 x).const_mul (4 / 3))
      refine (hb.sub hpoly : HasDerivAt R _ x).congr_deriv ?_
      simp only [R₁]; rw [show (1 : ℝ) - (1 / 2 + x) = 1 / 2 - x by ring]; push_cast; ring
    have hdR₁ : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt R₁ (R₂ x) x := fun x ⟨hx0, hx1⟩ ↦ by
      have hm_ne : (1 / 2 : ℝ) - x ≠ 0 := by linarith
      have hp_ne : (1 / 2 : ℝ) + x ≠ 0 := by linarith
      have h1m_ne : (1 : ℝ) - 2 * x ≠ 0 := by linarith
      have h1p_ne : (1 : ℝ) + 2 * x ≠ 0 := by linarith
      have hd_ne : (1 : ℝ) - 4 * x ^ 2 ≠ 0 := by nlinarith
      have hl1 := (Real.hasDerivAt_log hm_ne).comp x
        ((hasDerivAt_const x (1 / 2)).sub (hasDerivAt_id' x))
      have hl2 := (Real.hasDerivAt_log hp_ne).comp x ((hasDerivAt_id' x).const_add (1 / 2))
      have hsum : HasDerivAt R₁ _ x := (((hl1.sub hl2).add ((hasDerivAt_id' x).const_mul 4)).add
        ((hasDerivAt_pow 3 x).const_mul (16 / 3)))
      refine hsum.congr_deriv ?_
      simp only [R₂]; push_cast; rw [eq_div_iff hd_ne]; field_simp; ring
    have hR₁_le : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), R₁ x ≤ 0 := fun x ⟨hx0, hx1⟩ ↦ by
      have h := nonneg_of_hasDerivAt_nonneg_Icc (f := fun y ↦ -R₁ y) (f' := fun y ↦ -R₂ y)
        (by simp [R₁]) (fun y hy ↦ (hdR₁ y hy).neg) (fun y ⟨hy0, hy1⟩ ↦ by
          have hy4 : 0 ≤ y ^ 4 := by positivity
          have hd_pos : 0 ≤ (1 : ℝ) - 4 * y ^ 2 := by nlinarith
          simp only [R₂]; rw [show -(-64 * y ^ 4 / (1 - 4 * y ^ 2)) =
            (64 * y ^ 4) / (1 - 4 * y ^ 2) by ring]
          exact div_nonneg (by linarith) hd_pos) hx0 hx1
      linarith
    have hR₁_ge : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ R₁ x + (256 / 15) * x ^ 5 :=
      fun x ⟨hx0, hx1⟩ ↦ nonneg_of_hasDerivAt_nonneg_Icc
        (f := fun y ↦ R₁ y + (256 / 15) * y ^ 5) (f' := fun y ↦ R₂ y + (256 / 3) * y ^ 4)
        (by simp [R₁])
        (fun y hy ↦ ((hdR₁ y hy).add ((hasDerivAt_pow 5 y).const_mul (256 / 15)) :
          HasDerivAt (fun z ↦ R₁ z + (256 / 15) * z ^ 5) _ y).congr_deriv (by push_cast; ring))
        (fun y ⟨hy0, hy1⟩ ↦ by
          have hd_pos : 0 < (1 : ℝ) - 4 * y ^ 2 := by nlinarith
          simp only [R₂]; rw [div_add' _ _ _ (ne_of_gt hd_pos)]
          have hy4 : 0 ≤ y ^ 4 := by positivity
          have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith
          exact div_nonneg (by nlinarith) hd_pos.le) hx0 hx1
    have hR0 : R 0 = 0 := by simp only [R, add_zero, one_div, Real.binEntropy_two_inv]; ring
    have hR_le : 0 ≤ -R u := nonneg_of_hasDerivAt_nonneg_Icc
      (f := fun y ↦ -R y) (f' := fun y ↦ -R₁ y) (by simp [hR0])
      (fun y hy ↦ (hdR y hy).neg) (fun y hy ↦ by linarith [hR₁_le y hy]) hu0 hu1
    have hR_ge : 0 ≤ R u + (256 / 90) * u ^ 6 := nonneg_of_hasDerivAt_nonneg_Icc
      (f := fun y ↦ R y + (256 / 90) * y ^ 6)
      (f' := fun y ↦ R₁ y + (256 / 15) * y ^ 5) (by simp [hR0])
      (fun y hy ↦ ((hdR y hy).add ((hasDerivAt_pow 6 y).const_mul (256 / 90)) :
        HasDerivAt (fun z ↦ R z + (256 / 90) * z ^ 6) _ y).congr_deriv (by push_cast; ring))
      hR₁_ge hu0 hu1
    change |R u| ≤ 4 * u ^ 6
    have hu6 : 0 ≤ u ^ 6 := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht; exact huniv t h0 ht
  · rw [abs_of_neg h0] at ht
    rw [show Real.binEntropy (1 / 2 + t) = Real.binEntropy (1 / 2 + (-t)) by
      rw [one_div, ← sub_eq_add_neg, Real.binEntropy_two_inv_add]]
    simpa only [even_two.neg_pow, (by decide : Even 4).neg_pow,
      (by decide : Even 6).neg_pow] using huniv (-t) (by linarith) ht

/-- Quartic Taylor expansion of base-2 binary entropy around `p = 1 / 2`:
`H_b(p) = 1 - (2 / ln 2)(p - 1/2)^2 - (4 / (3 ln 2))(p - 1/2)^4 + O((p - 1/2)^6)`. -/
theorem binEntropyBits_sub_quartic_isBigO :
    (fun p : ℝ ↦ binEntropyBits p -
        (1 - (2 / Real.log 2) * (p - 1 / 2) ^ 2 - (4 / (3 * Real.log 2)) * (p - 1 / 2) ^ 4))
      =O[nhds (1 / 2)] (fun p : ℝ ↦ (p - 1 / 2) ^ 6) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound (4 / Real.log 2) ?_
  filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with p hp
  rw [Metric.mem_ball, Real.dist_eq] at hp
  set t := p - 1 / 2
  have hrew : binEntropyBits p -
      (1 - (2 / Real.log 2) * t ^ 2 - (4 / (3 * Real.log 2)) * t ^ 4) =
      (Real.binEntropy (1 / 2 + t) - (Real.log 2 - 2 * t ^ 2 - (4 / 3) * t ^ 4)) /
        Real.log 2 := by
    rw [binEntropyBits_def, show p = 1 / 2 + t by ring]
    have hne : Real.log 2 ≠ 0 := ne_of_gt hlog
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrew, abs_div, abs_of_pos hlog,
    abs_of_nonneg (by positivity : 0 ≤ t ^ 6), div_le_iff₀ hlog,
    show (4 / Real.log 2) * t ^ 6 * Real.log 2 = 4 * t ^ 6 by field_simp]
  exact abs_binEntropy_half_add_sub_le (le_of_lt hp)

/-- Exact linear expansion of `crossoverSameProb ε γ` around `ε = 1 / 2`. -/
theorem crossoverSameProb_eq_sub (ε γ : ℝ) :
    crossoverSameProb ε γ = 1 / 2 - (1 - 2 * γ) * (ε - 1 / 2) := by
  rw [crossoverSameProb_def]; ring

/-- Quadratic Taylor expansion of `crossoverCondDiff ε γ` around `ε = 1 / 2`. -/
theorem crossoverCondDiff_sub_isBigO {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (fun ε : ℝ ↦ crossoverCondDiff ε γ -
        (1 / 2 - (1 - 2 * γ) * (ε - 1 / 2) - 8 * γ * (1 - γ) * (ε - 1 / 2) ^ 2))
      =O[nhds (1 / 2)] (fun ε : ℝ ↦ (ε - 1 / 2) ^ 3) := by
  have hc_abs : |1 - 2 * γ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine Asymptotics.IsBigO.of_bound (32 * |γ * (1 - γ) * (1 - 2 * γ)|) ?_
  filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
  rw [Metric.mem_ball, Real.dist_eq] at hε
  have hprod : |(1 - 2 * γ) * (ε - 1 / 2)| ≤ 1 / 4 := by
    rw [abs_mul]; linarith [mul_le_mul hc_abs (le_of_lt hε) (abs_nonneg _) zero_le_one]
  have hden_ge : 1 / 4 ≤ crossoverDiffProb ε γ := by
    linarith [show crossoverDiffProb ε γ = 1 / 2 + (1 - 2 * γ) * (ε - 1 / 2) by
      rw [crossoverDiffProb_def]; ring, (abs_le.mp hprod).1]
  have hden_pos : 0 < crossoverDiffProb ε γ := by linarith
  have hid : crossoverCondDiff ε γ -
      (1 / 2 - (1 - 2 * γ) * (ε - 1 / 2) - 8 * γ * (1 - γ) * (ε - 1 / 2) ^ 2) =
      8 * (γ * (1 - γ) * (1 - 2 * γ)) * (ε - 1 / 2) ^ 3 / crossoverDiffProb ε γ := by
    rw [crossoverCondDiff_def]; have := ne_of_gt hden_pos; field_simp
    rw [crossoverDiffProb_def]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hid, abs_div, abs_of_pos hden_pos,
    abs_mul, abs_mul, show |(8 : ℝ)| = 8 by norm_num, div_le_iff₀ hden_pos]
  set M := |γ * (1 - γ) * (1 - 2 * γ)| * |(ε - 1 / 2) ^ 3|
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 32 * M),
    show 8 * |γ * (1 - γ) * (1 - 2 * γ)| * |(ε - 1 / 2) ^ 3| = 32 * M * (1 / 4) by
      simp only [M]; ring,
    show 32 * |γ * (1 - γ) * (1 - 2 * γ)| * |(ε - 1 / 2) ^ 3| * crossoverDiffProb ε γ =
      32 * M * crossoverDiffProb ε γ by simp only [M]; ring]

/-- Quadratic Taylor expansion of `crossoverCondSame ε γ` around `ε = 1 / 2`. -/
theorem crossoverCondSame_sub_isBigO {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (fun ε : ℝ ↦ crossoverCondSame ε γ -
        (1 / 2 - (1 - 2 * γ) * (ε - 1 / 2) + 8 * γ * (1 - γ) * (ε - 1 / 2) ^ 2))
      =O[nhds (1 / 2)] (fun ε : ℝ ↦ (ε - 1 / 2) ^ 3) := by
  have hc_abs : |1 - 2 * γ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine Asymptotics.IsBigO.of_bound (32 * |γ * (1 - γ) * (1 - 2 * γ)|) ?_
  filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
  rw [Metric.mem_ball, Real.dist_eq] at hε
  have hprod : |(1 - 2 * γ) * (ε - 1 / 2)| ≤ 1 / 4 := by
    rw [abs_mul]; linarith [mul_le_mul hc_abs (le_of_lt hε) (abs_nonneg _) zero_le_one]
  have hden_ge : 1 / 4 ≤ crossoverSameProb ε γ := by
    linarith [crossoverSameProb_eq_sub ε γ, (abs_le.mp hprod).2]
  have hden_pos : 0 < crossoverSameProb ε γ := by linarith
  have hid : crossoverCondSame ε γ -
      (1 / 2 - (1 - 2 * γ) * (ε - 1 / 2) + 8 * γ * (1 - γ) * (ε - 1 / 2) ^ 2) =
      8 * (γ * (1 - γ) * (1 - 2 * γ)) * (ε - 1 / 2) ^ 3 / crossoverSameProb ε γ := by
    rw [crossoverCondSame_def]; have := ne_of_gt hden_pos; field_simp
    rw [crossoverSameProb_def]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hid, abs_div, abs_of_pos hden_pos,
    abs_mul, abs_mul, show |(8 : ℝ)| = 8 by norm_num, div_le_iff₀ hden_pos]
  set M := |γ * (1 - γ) * (1 - 2 * γ)| * |(ε - 1 / 2) ^ 3|
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 32 * M),
    show 8 * |γ * (1 - γ) * (1 - 2 * γ)| * |(ε - 1 / 2) ^ 3| = 32 * M * (1 / 4) by
      simp only [M]; ring,
    show 32 * |γ * (1 - γ) * (1 - 2 * γ)| * |(ε - 1 / 2) ^ 3| * crossoverSameProb ε γ =
      32 * M * crossoverSameProb ε γ by simp only [M]; ring]

/-! ### 4. Exact Asymptotic Limit (Eq. (9)) and Uniform Convergence on `(0, M]` -/

private lemma mul_le_one_of_nonneg_le_one {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
    u * v ≤ 1 := by nlinarith

private lemma pow_even_bounds {u : ℝ} (hu : u ^ 2 ≤ 1) (k : ℕ) :
    0 ≤ u ^ (2 * k) ∧ u ^ (2 * k) ≤ 1 := by
  rw [pow_mul]
  exact ⟨pow_nonneg (sq_nonneg u) k, pow_le_one₀ (sq_nonneg u) hu⟩

private lemma abs_quartic_poly_le {c δ : ℝ} (hc2 : c ^ 2 ≤ 1) (hδ2 : δ ^ 2 ≤ 1) :
    |(-(3 / 8) * c ^ 2 + (3 / 4) * c ^ 4 - (3 / 8) * c ^ 6) +
      ((3 / 4) * c ^ 8 - 1 / 4 + 3 * c ^ 2 - (9 / 2) * c ^ 4 + c ^ 6) * δ ^ 2 +
      (-c ^ 10 - 3 * c ^ 2 + 4 * c ^ 4) * δ ^ 4| ≤ 20 := by
  have hc2' := pow_even_bounds hc2 1; have hc4 := pow_even_bounds hc2 2
  have hc6 := pow_even_bounds hc2 3; have hc8 := pow_even_bounds hc2 4
  have hc10 := pow_even_bounds hc2 5
  have hδ2' := pow_even_bounds hδ2 1; have hδ4 := pow_even_bounds hδ2 2
  simp only [Nat.reduceMul] at hc2' hc4 hc6 hc8 hc10 hδ2' hδ4
  have hm1 : 0 ≤ c ^ 8 * δ ^ 2 ∧ c ^ 8 * δ ^ 2 ≤ 1 :=
    ⟨by positivity, mul_le_one_of_nonneg_le_one hc8.1 hc8.2 hδ2⟩
  have hm2 : 0 ≤ c ^ 2 * δ ^ 2 ∧ c ^ 2 * δ ^ 2 ≤ 1 :=
    ⟨by positivity, mul_le_one_of_nonneg_le_one hc2'.1 hc2 hδ2⟩
  have hm3 : 0 ≤ c ^ 4 * δ ^ 2 ∧ c ^ 4 * δ ^ 2 ≤ 1 :=
    ⟨by positivity, mul_le_one_of_nonneg_le_one hc4.1 hc4.2 hδ2⟩
  have hm4 : 0 ≤ c ^ 6 * δ ^ 2 ∧ c ^ 6 * δ ^ 2 ≤ 1 :=
    ⟨by positivity, mul_le_one_of_nonneg_le_one hc6.1 hc6.2 hδ2⟩
  have hm5 : 0 ≤ c ^ 10 * δ ^ 4 ∧ c ^ 10 * δ ^ 4 ≤ 1 :=
    ⟨by positivity, mul_le_one_of_nonneg_le_one hc10.1 hc10.2 hδ4.2⟩
  have hm6 : 0 ≤ c ^ 2 * δ ^ 4 ∧ c ^ 2 * δ ^ 4 ≤ 1 :=
    ⟨by positivity, mul_le_one_of_nonneg_le_one hc2'.1 hc2 hδ4.2⟩
  have hm7 : 0 ≤ c ^ 4 * δ ^ 4 ∧ c ^ 4 * δ ^ 4 ≤ 1 :=
    ⟨by positivity, mul_le_one_of_nonneg_le_one hc4.1 hc4.2 hδ4.2⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma crossoverCondSame_sub_half_eq {ε γ : ℝ} (ha : crossoverSameProb ε γ ≠ 0) :
    crossoverCondSame ε γ - 1 / 2 =
      (-((1 - 2 * γ) / 2) * (ε - 1 / 2) + (ε - 1 / 2) ^ 2) / crossoverSameProb ε γ := by
  rw [crossoverCondSame_def]; field_simp [ha]; rw [crossoverSameProb_def]; ring

private lemma crossoverCondDiff_sub_half_eq {ε γ : ℝ} (hb : crossoverDiffProb ε γ ≠ 0) :
    crossoverCondDiff ε γ - 1 / 2 =
      (-((1 - 2 * γ) / 2) * (ε - 1 / 2) - (ε - 1 / 2) ^ 2) / crossoverDiffProb ε γ := by
  rw [crossoverCondDiff_def]; field_simp [hb]; rw [crossoverDiffProb_def]; ring

private lemma abs_quantized_core {c δ a b t₁ t₂ : ℝ}
    (hγ : |c| ≤ 1) (hε : |δ| ≤ 1 / 8)
    (ha_eq : a = 1 / 2 - c * δ) (hb_eq : b = 1 / 2 + c * δ)
    (ht₁_eq : t₁ = (-(c / 2) * δ + δ ^ 2) / a)
    (ht₂_eq : t₂ = (-(c / 2) * δ - δ ^ 2) / b) :
    |(Real.binEntropy a - a * Real.binEntropy (1 / 2 + t₁) -
          b * Real.binEntropy (1 / 2 + t₂)) -
        8 * (1 - c ^ 2) ^ 2 * δ ^ 4| ≤ 10000 * δ ^ 6 := by
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [abs_le.mp hγ]
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hε]
  have hδ6 : 0 ≤ δ ^ 6 := by positivity
  have hcδ : |c * δ| ≤ 1 / 8 := by
    rw [abs_mul]; linarith [mul_le_mul hγ hε (abs_nonneg _) zero_le_one]
  have ha_ge : 3 / 8 ≤ a := by linarith [(abs_le.mp hcδ).2]
  have hb_ge : 3 / 8 ≤ b := by linarith [(abs_le.mp hcδ).1]
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hab_ge : 9 / 64 ≤ a * b := by
    linarith [mul_le_mul ha_ge hb_ge (by norm_num) ha_pos.le]
  have hab_pos : 0 < a * b := by linarith
  have hδ_abs2 : |δ| ^ 2 ≤ (1 / 8) * |δ| := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hε (abs_nonneg _)
  have hc_δ : |c| / 2 * |δ| ≤ (1 / 2) * |δ| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have ht₁_le_two : |t₁| ≤ 2 * |δ| := by
    rw [ht₁_eq, abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
    calc |-(c / 2) * δ + δ ^ 2| ≤ |-(c / 2) * δ| + |δ ^ 2| := abs_add_le _ _
      _ = |c| / 2 * |δ| + |δ| ^ 2 := by
          rw [neg_mul, abs_neg, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_pow]
      _ ≤ 2 * |δ| * (3 / 8) := by linarith [abs_nonneg δ]
      _ ≤ 2 * |δ| * a := mul_le_mul_of_nonneg_left ha_ge (by positivity)
  have ht₂_le_two : |t₂| ≤ 2 * |δ| := by
    rw [ht₂_eq, abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos]
    calc |-(c / 2) * δ - δ ^ 2| ≤ |-(c / 2) * δ| + |δ ^ 2| := abs_sub _ _
      _ = |c| / 2 * |δ| + |δ| ^ 2 := by
          rw [neg_mul, abs_neg, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_pow]
      _ ≤ 2 * |δ| * (3 / 8) := by linarith [abs_nonneg δ]
      _ ≤ 2 * |δ| * b := mul_le_mul_of_nonneg_left hb_ge (by positivity)
  have ha_sub_quarter : |a - 1 / 2| ≤ 1 / 4 := by
    rw [show a - 1 / 2 = -(c * δ) by linarith, abs_neg]; linarith
  have hquad_le : |-2 * ((a - 1 / 2) ^ 2 - a * t₁ ^ 2 - b * t₂ ^ 2) -
      8 * (1 - c ^ 2) ^ 2 * δ ^ 4| ≤ (512 / 9) * δ ^ 6 := by
    have hquad_id : -2 * ((a - 1 / 2) ^ 2 - a * t₁ ^ 2 - b * t₂ ^ 2) -
        8 * (1 - c ^ 2) ^ 2 * δ ^ 4 = 8 * c ^ 2 * (1 - c ^ 2) ^ 2 * δ ^ 6 / (a * b) := by
      rw [ht₁_eq, ht₂_eq]; field_simp [ha_ne, hb_ne]; rw [ha_eq, hb_eq]; ring
    rw [hquad_id, abs_div, abs_of_pos hab_pos, div_le_iff₀ hab_pos,
      abs_of_nonneg (by positivity : 0 ≤ 8 * c ^ 2 * (1 - c ^ 2) ^ 2 * δ ^ 6)]
    have hc_1mc : c ^ 2 * (1 - c ^ 2) ^ 2 ≤ 1 :=
      mul_le_one_of_nonneg_le_one (sq_nonneg c) hc2 (by nlinarith [sq_nonneg c])
    calc 8 * c ^ 2 * (1 - c ^ 2) ^ 2 * δ ^ 6 = 8 * (c ^ 2 * (1 - c ^ 2) ^ 2) * δ ^ 6 := by ring
      _ ≤ 8 * 1 * δ ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_1mc (by norm_num)) hδ6
      _ = (512 / 9) * δ ^ 6 * (9 / 64) := by ring
      _ ≤ (512 / 9) * δ ^ 6 * (a * b) := mul_le_mul_of_nonneg_left hab_ge (by positivity)
  have hquart_le : |(a - 1 / 2) ^ 4 - a * t₁ ^ 4 - b * t₂ ^ 4| ≤ 7200 * δ ^ 6 := by
    have hquart_id : ((a - 1 / 2) ^ 4 - a * t₁ ^ 4 - b * t₂ ^ 4) * (a * b) ^ 3 =
        δ ^ 6 * ((-(3 / 8) * c ^ 2 + (3 / 4) * c ^ 4 - (3 / 8) * c ^ 6) +
          ((3 / 4) * c ^ 8 - 1 / 4 + 3 * c ^ 2 - (9 / 2) * c ^ 4 + c ^ 6) * δ ^ 2 +
          (-c ^ 10 - 3 * c ^ 2 + 4 * c ^ 4) * δ ^ 4) := by
      rw [ht₁_eq, ht₂_eq]; field_simp [ha_ne, hb_ne]; rw [ha_eq, hb_eq]; ring
    have hab3_pos : 0 < (a * b) ^ 3 := pow_pos hab_pos 3
    have hab3_ge : (9 / 64 : ℝ) ^ 3 ≤ (a * b) ^ 3 := pow_le_pow_left₀ (by norm_num) hab_ge 3
    have hmul_le : |(a - 1 / 2) ^ 4 - a * t₁ ^ 4 - b * t₂ ^ 4| * (a * b) ^ 3 ≤ 20 * δ ^ 6 := by
      rw [← abs_of_pos hab3_pos, ← abs_mul, hquart_id, abs_mul, abs_of_nonneg hδ6, mul_comm 20]
      exact mul_le_mul_of_nonneg_left (abs_quartic_poly_le hc2 hδ2) hδ6
    calc |(a - 1 / 2) ^ 4 - a * t₁ ^ 4 - b * t₂ ^ 4|
        ≤ (20 * δ ^ 6) / (a * b) ^ 3 := (le_div_iff₀ hab3_pos).mpr hmul_le
      _ ≤ (20 * δ ^ 6) / (9 / 64 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hab3_ge
      _ ≤ 7200 * δ ^ 6 := by
          rw [show (9 / 64 : ℝ) ^ 3 = 729 / 262144 by norm_num, div_le_iff₀ (by norm_num)]
          linarith
  have hE0 := abs_binEntropy_half_add_sub_le ha_sub_quarter
  have hE1 := abs_binEntropy_half_add_sub_le (by linarith : |t₁| ≤ 1 / 4)
  have hE2 := abs_binEntropy_half_add_sub_le (by linarith : |t₂| ≤ 1 / 4)
  rw [show (1 / 2 : ℝ) + (a - 1 / 2) = a by ring] at hE0
  generalize he0 :
      Real.binEntropy a - (Real.log 2 - 2 * (a - 1 / 2) ^ 2 - (4 / 3) * (a - 1 / 2) ^ 4) =
      E₀ at hE0
  generalize he1 :
      Real.binEntropy (1 / 2 + t₁) - (Real.log 2 - 2 * t₁ ^ 2 - (4 / 3) * t₁ ^ 4) = E₁ at hE1
  generalize he2 :
      Real.binEntropy (1 / 2 + t₂) - (Real.log 2 - 2 * t₂ ^ 2 - (4 / 3) * t₂ ^ 4) = E₂ at hE2
  have hrem_le : |E₀ - a * E₁ - b * E₂| ≤ 260 * δ ^ 6 := by
    have ha6 : (a - 1 / 2) ^ 6 ≤ δ ^ 6 := by
      have habs : |a - 1 / 2| ≤ |δ| := by
        rw [show a - 1 / 2 = -(c * δ) by linarith, abs_neg, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg δ) hγ
      simpa only [(by decide : Even 6).pow_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 6
    have ht₁6 : t₁ ^ 6 ≤ 64 * δ ^ 6 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) ht₁_le_two 6
      rwa [mul_pow, show (2 : ℝ) ^ 6 = 64 by norm_num,
        (by decide : Even 6).pow_abs, (by decide : Even 6).pow_abs] at hp
    have ht₂6 : t₂ ^ 6 ≤ 64 * δ ^ 6 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) ht₂_le_two 6
      rwa [mul_pow, show (2 : ℝ) ^ 6 = 64 by norm_num,
        (by decide : Even 6).pow_abs, (by decide : Even 6).pow_abs] at hp
    have htri1 := abs_sub (E₀ - a * E₁) (b * E₂); have htri2 := abs_sub E₀ (a * E₁)
    rw [abs_mul, abs_of_pos ha_pos] at htri2; rw [abs_mul, abs_of_pos hb_pos] at htri1
    have hab1 : a + b = 1 := by linarith
    linarith [mul_le_mul_of_nonneg_left (by linarith : |E₁| ≤ 256 * δ ^ 6) ha_pos.le,
      mul_le_mul_of_nonneg_left (by linarith : |E₂| ≤ 256 * δ ^ 6) hb_pos.le,
      show a * (256 * δ ^ 6) + b * (256 * δ ^ 6) = 256 * δ ^ 6 by
        linear_combination 256 * δ ^ 6 * hab1]
  have hab1 : a + b = 1 := by linarith
  rw [show (Real.binEntropy a - a * Real.binEntropy (1 / 2 + t₁) -
        b * Real.binEntropy (1 / 2 + t₂)) - 8 * (1 - c ^ 2) ^ 2 * δ ^ 4 =
      (-2 * ((a - 1 / 2) ^ 2 - a * t₁ ^ 2 - b * t₂ ^ 2) - 8 * (1 - c ^ 2) ^ 2 * δ ^ 4) -
        (4 / 3) * ((a - 1 / 2) ^ 4 - a * t₁ ^ 4 - b * t₂ ^ 4) + (E₀ - a * E₁ - b * E₂) by
    linear_combination he0 - a * he1 - b * he2 - Real.log 2 * hab1]
  generalize -2 * ((a - 1 / 2) ^ 2 - a * t₁ ^ 2 - b * t₂ ^ 2) - 8 * (1 - c ^ 2) ^ 2 * δ ^ 4 =
      X₁ at hquad_le ⊢
  generalize (a - 1 / 2) ^ 4 - a * t₁ ^ 4 - b * t₂ ^ 4 = X₂ at hquart_le ⊢
  generalize E₀ - a * E₁ - b * E₂ = X₃ at hrem_le ⊢
  have ht1 := abs_add_le (X₁ - (4 / 3) * X₂) X₃
  have ht2 := abs_sub X₁ ((4 / 3) * X₂)
  rw [abs_mul, show |(4 / 3 : ℝ)| = 4 / 3 by norm_num] at ht2
  linarith

private lemma abs_quantizedMIBitsFormula_sub_le {ε γ : ℝ}
    (hγ : |1 - 2 * γ| ≤ 1) (hε : |ε - 1 / 2| ≤ 1 / 8) :
    |quantizedMIBitsFormula ε γ -
        8 * (1 - (1 - 2 * γ) ^ 2) ^ 2 * (ε - 1 / 2) ^ 4 / Real.log 2| ≤
      (10000 / Real.log 2) * (ε - 1 / 2) ^ 6 := by
  have hcδ : |(1 - 2 * γ) * (ε - 1 / 2)| ≤ 1 / 8 := by
    rw [abs_mul]; linarith [mul_le_mul hγ hε (abs_nonneg _) zero_le_one]
  have ha_eq := crossoverSameProb_eq_sub ε γ
  have hb_eq : crossoverDiffProb ε γ = 1 / 2 + (1 - 2 * γ) * (ε - 1 / 2) := by
    linarith [crossoverSameProb_add_crossoverDiffProb ε γ, ha_eq]
  have ha_ne : crossoverSameProb ε γ ≠ 0 := by linarith [(abs_le.mp hcδ).2]
  have hb_ne : crossoverDiffProb ε γ ≠ 0 := by linarith [(abs_le.mp hcδ).1]
  have hcore := abs_quantized_core hγ hε ha_eq hb_eq
    (crossoverCondSame_sub_half_eq ha_ne) (crossoverCondDiff_sub_half_eq hb_ne)
  rw [show (1 / 2 : ℝ) + (crossoverCondSame ε γ - 1 / 2) = crossoverCondSame ε γ by ring,
    show (1 / 2 : ℝ) + (crossoverCondDiff ε γ - 1 / 2) = crossoverCondDiff ε γ by ring] at hcore
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne : Real.log 2 ≠ 0 := ne_of_gt hlog
  rw [show quantizedMIBitsFormula ε γ -
        8 * (1 - (1 - 2 * γ) ^ 2) ^ 2 * (ε - 1 / 2) ^ 4 / Real.log 2 =
      ((Real.binEntropy (crossoverSameProb ε γ) -
          crossoverSameProb ε γ * Real.binEntropy (crossoverCondSame ε γ) -
          crossoverDiffProb ε γ * Real.binEntropy (crossoverCondDiff ε γ)) -
        8 * (1 - (1 - 2 * γ) ^ 2) ^ 2 * (ε - 1 / 2) ^ 4) / Real.log 2 by
      rw [quantizedMIBitsFormula_def, binEntropyBits_def, binEntropyBits_def, binEntropyBits_def]
      field_simp,
    abs_div, abs_of_pos hlog, div_le_iff₀ hlog,
    show (10000 / Real.log 2) * (ε - 1 / 2) ^ 6 * Real.log 2 = 10000 * (ε - 1 / 2) ^ 6 by
      field_simp]
  exact hcore

/-- Uniform `Q → ∞` approximation of `Q^2 · I(X_q; Y_q | Z_q)` across all `w ∈ (0, M]`. -/
theorem uniform_mul_sq_condMutualInfoBits_approx {M η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ Q : ℝ in Filter.atTop, ∀ w : ℝ, 0 < w → w ≤ M →
      |Q ^ 2 * condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) -
        2 * w ^ 4 * (1 - TauCeti.Real.erf (w / Real.sqrt 2) ^ 2) ^ 2 /
          (Real.pi ^ 2 * Real.log 2)| ≤ η := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 1254 * M ^ 6 / Real.log 2
  refine Filter.eventually_atTop.mpr ⟨max 1 (max (32 * M ^ 2) (K / η)), fun Q hQ w hw hwM ↦ ?_⟩
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hQ)
  have hQM : 32 * M ^ 2 ≤ Q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hQ)
  have hQK : K / η ≤ Q := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hQ)
  set ε := aliceCrossover w Q; set γ := eveCrossover w
  set c := TauCeti.Real.erf (w / Real.sqrt 2); set z := w / Real.sqrt (2 * Q)
  have hc_eq : 1 - 2 * γ = c := by simp only [γ, c, eveCrossover_def]; ring
  have hc_abs : |c| ≤ 1 := le_of_lt (TauCeti.Real.abs_erf_lt_one _)
  have hz_pos : 0 < z := div_pos hw (Real.sqrt_pos.mpr (by linarith))
  have hz_le_eighth : z ≤ 1 / 8 := by
    have hsqrt_2Q_ge : 8 * M ≤ Real.sqrt (2 * Q) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * M)]; exact Real.sqrt_le_sqrt (by nlinarith)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]; linarith
  have hsqrt_pi_ge_one : 1 ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  obtain ⟨herf_lo, herf_hi⟩ := erf_sub_linear_bounds hz_pos.le
  set u := (1 / 2 : ℝ) * TauCeti.Real.erf z; set v := (1 / Real.sqrt Real.pi) * z
  have hu_nonneg : 0 ≤ u := mul_nonneg (by norm_num) (TauCeti.Real.erf_nonneg hz_pos.le)
  have hvu_nonneg : 0 ≤ v - u := by
    linarith [show v - u = (1 / 2) * ((2 / Real.sqrt Real.pi) * z - TauCeti.Real.erf z) by ring]
  have hvu_le : v - u ≤ z ^ 3 := by
    have hcoeff : (1 / 2 : ℝ) * (2 / (3 * Real.sqrt Real.pi)) ≤ 1 := by
      rw [show (1 / 2 : ℝ) * (2 / (3 * Real.sqrt Real.pi)) = 1 / (3 * Real.sqrt Real.pi) by ring]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    calc v - u ≤ (1 / 2) * ((2 / (3 * Real.sqrt Real.pi)) * z ^ 3) := by
            linarith [show v - u = (1 / 2) * ((2 / Real.sqrt Real.pi) * z - TauCeti.Real.erf z) by
              ring]
      _ = ((1 / 2) * (2 / (3 * Real.sqrt Real.pi))) * z ^ 3 := by ring
      _ ≤ 1 * z ^ 3 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = z ^ 3 := one_mul _
  have hv_le_z : v ≤ z := by
    calc v ≤ 1 * z := mul_le_mul_of_nonneg_right
            (div_le_one_of_le₀ hsqrt_pi_ge_one (Real.sqrt_nonneg _)) hz_pos.le
      _ = z := one_mul _
  have hδ_eq : ε - 1 / 2 = -u := by simp only [ε, u, aliceCrossover_def]; ring
  have h1 := abs_quantizedMIBitsFormula_sub_le (by rwa [hc_eq] : |1 - 2 * γ| ≤ 1)
    (by rw [hδ_eq, abs_neg, abs_of_nonneg hu_nonneg]; linarith)
  rw [hc_eq, hδ_eq, (by decide : Even 4).neg_pow, (by decide : Even 6).neg_pow] at h1
  have hv4_sub_u4 : 0 ≤ v ^ 4 - u ^ 4 ∧ v ^ 4 - u ^ 4 ≤ 4 * z ^ 6 := by
    have hv_nonneg : 0 ≤ v := by linarith
    refine ⟨by rw [show v ^ 4 - u ^ 4 = (v - u) * (v + u) * (v ^ 2 + u ^ 2) by ring]; positivity,
      ?_⟩
    have hsum2 : v ^ 2 + u ^ 2 ≤ 2 * z ^ 2 := by
      linarith [pow_le_pow_left₀ hv_nonneg hv_le_z 2,
        pow_le_pow_left₀ hu_nonneg (by linarith : u ≤ z) 2]
    calc v ^ 4 - u ^ 4 = (v - u) * ((v + u) * (v ^ 2 + u ^ 2)) := by ring
      _ ≤ z ^ 3 * ((2 * z) * (2 * z ^ 2)) := mul_le_mul hvu_le
          (mul_le_mul (by linarith) hsum2 (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = 4 * z ^ 6 := by ring
  have hv4_eq : 8 * (1 - c ^ 2) ^ 2 * v ^ 4 / Real.log 2 =
      2 * w ^ 4 * (1 - c ^ 2) ^ 2 / (Real.pi ^ 2 * Q ^ 2 * Real.log 2) := by
    simp only [v, z]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have h2Q_ne : Real.sqrt (2 * Q) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hpi_pos : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hQ_ne : Q ≠ 0 := ne_of_gt hQ0
    have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt hlog
    field_simp
    rw [show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
      Real.sq_sqrt Real.pi_pos.le,
      show Real.sqrt (2 * Q) ^ 4 = (Real.sqrt (2 * Q) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by linarith)]
    ring
  have h2 : |8 * (1 - c ^ 2) ^ 2 * u ^ 4 / Real.log 2 -
      2 * w ^ 4 * (1 - c ^ 2) ^ 2 / (Real.pi ^ 2 * Q ^ 2 * Real.log 2)| ≤
      (32 / Real.log 2) * z ^ 6 := by
    rw [← hv4_eq, ← sub_div, abs_div, abs_of_pos hlog, div_le_iff₀ hlog,
      show (32 / Real.log 2) * z ^ 6 * Real.log 2 = 32 * z ^ 6 by field_simp,
      show |8 * (1 - c ^ 2) ^ 2 * u ^ 4 - 8 * (1 - c ^ 2) ^ 2 * v ^ 4| =
        8 * (1 - c ^ 2) ^ 2 * (v ^ 4 - u ^ 4) by
        rw [← abs_neg, show -(8 * (1 - c ^ 2) ^ 2 * u ^ 4 - 8 * (1 - c ^ 2) ^ 2 * v ^ 4) =
            8 * (1 - c ^ 2) ^ 2 * (v ^ 4 - u ^ 4) by ring]
        exact abs_of_nonneg (mul_nonneg (by positivity) hv4_sub_u4.1)]
    have h1mc : (1 - c ^ 2) ^ 2 ≤ 1 := by
      have hc2 : c ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc_abs]
      nlinarith [sq_nonneg c]
    nlinarith [hv4_sub_u4.1, hv4_sub_u4.2, (by positivity : 0 ≤ z ^ 6)]
  have hcomb : |quantizedMIBitsFormula ε γ -
      2 * w ^ 4 * (1 - c ^ 2) ^ 2 / (Real.pi ^ 2 * Q ^ 2 * Real.log 2)| ≤
      (10032 / Real.log 2) * z ^ 6 := by
    have htri := abs_sub_le (quantizedMIBitsFormula ε γ)
      (8 * (1 - c ^ 2) ^ 2 * u ^ 4 / Real.log 2)
      (2 * w ^ 4 * (1 - c ^ 2) ^ 2 / (Real.pi ^ 2 * Q ^ 2 * Real.log 2))
    have hu6_div : (10000 / Real.log 2) * u ^ 6 ≤ (10000 / Real.log 2) * z ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_nonneg (by linarith) 6) (by positivity)
    linarith [show (10000 / Real.log 2) * z ^ 6 + (32 / Real.log 2) * z ^ 6 =
      (10032 / Real.log 2) * z ^ 6 by ring]
  have hz6_eq : z ^ 6 ≤ M ^ 6 / (8 * Q ^ 3) := by
    simp only [z]; rw [div_pow, show Real.sqrt (2 * Q) ^ 6 = (Real.sqrt (2 * Q) ^ 2) ^ 3 by ring,
      Real.sq_sqrt (by linarith), show (2 * Q) ^ 3 = 8 * Q ^ 3 by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hw.le hwM 6) (by positivity)
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ0
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt hlog
  rw [condMutualInfoBits_single_eq hQ0, show Q ^ 2 * quantizedMIBitsFormula ε γ -
        2 * w ^ 4 * (1 - c ^ 2) ^ 2 / (Real.pi ^ 2 * Real.log 2) =
      Q ^ 2 * (quantizedMIBitsFormula ε γ -
        2 * w ^ 4 * (1 - c ^ 2) ^ 2 / (Real.pi ^ 2 * Q ^ 2 * Real.log 2)) by field_simp,
    abs_mul, abs_of_pos (pow_pos hQ0 2)]
  calc Q ^ 2 * |quantizedMIBitsFormula ε γ -
        2 * w ^ 4 * (1 - c ^ 2) ^ 2 / (Real.pi ^ 2 * Q ^ 2 * Real.log 2)|
      ≤ Q ^ 2 * ((10032 / Real.log 2) * (M ^ 6 / (8 * Q ^ 3))) :=
          mul_le_mul_of_nonneg_left
            (le_trans hcomb (mul_le_mul_of_nonneg_left hz6_eq (by positivity))) (by positivity)
    _ = K / Q := by simp only [K]; field_simp; ring
    _ ≤ η := by rw [div_le_iff₀ hQ0]; linarith [(div_le_iff₀ hη).mp hQK]

/-- Exact `Q → ∞` asymptotic limit of `Q^2 · I(X_q; Y_q | Z_q)` for fixed `w > 0`. -/
theorem tendsto_mul_sq_condMutualInfoBits {w : ℝ} (hw : 0 < w) :
    Filter.Tendsto
      (fun Q : ℝ ↦
        Q ^ 2 * condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q))
      Filter.atTop
      (nhds (2 * w ^ 4 * (1 - TauCeti.Real.erf (w / Real.sqrt 2) ^ 2) ^ 2 /
        (Real.pi ^ 2 * Real.log 2))) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [uniform_mul_sq_condMutualInfoBits_approx hw (half_pos hη)] with Q hQ
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hQ w hw le_rfl) (half_lt_self hη)

end

end Papers.arxiv_2105_01350
