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

public import Papers.arxiv_2111_09623.BranchContZeroLimit
public import Papers.arxiv_2111_09623.BesselSums
public import Papers.arxiv_2111_09623.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The $\lambda \to 0^+$ Limit and Olver's Formula ``

Formalizes the $\lambda \to 0^+$ limit of the continued decomposition for $S_\mu^-(a; \lambda)$
across $\Sigma_{\pi / 2}$ (`main.tex`, `arXiv:2111.09623v2`,
Section 1 `` lines 109–112, Section 4 lines 467–475).

## Main declarations
* `besselSumMinusHol_zero_right_of_nonint`, `tendsto_besselSumMinusHol_zero_right`
* `summable_pairedAltMinus`, `tendsto_sum_mathieuExpTermMinus_zero_atTop`,
  `tendsto_mathieuExpSeriesMinus_zero_right`
* `summable_mathieuExpTermMinus_zero_of_half_lt`, `tendsto_sum_olversExpansion`,
  `hasSum_olversExpansion`, `not_summable_mathieuExpTermMinus_zero_of_le_half`

## Formalization Notes
None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### 1. Non-Integer $\lambda = 0$ Reduction and Continuity of `besselSumMinusHol` -/

private lemma sin_pi_mul_ne_zero_of_nonint {μ : ℝ} (hμ0 : 0 < μ)
    (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1) : Real.sin (Real.pi * μ) ≠ 0 := fun hs ↦ by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hμk : μ = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hk_pos : (0 : ℤ) < k := Int.cast_pos.mp (hμk ▸ hμ0)
  refine hμ_ni (k.natAbs - 1) (hμk.trans ?_)
  exact_mod_cast (by omega : k = ((k.natAbs - 1 : ℕ) : ℤ) + 1)

private lemma olvers_prefactor_eq_of_nonint {μ : ℝ} (hμ0 : 0 < μ)
    (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1) {a : ℂ} : (Real.Gamma (1 - μ) : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) * a ^ ((1 - 2 * μ : ℝ) : ℂ) *
      (2 * (Real.sin (Real.pi * μ) : ℂ)) = (2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) *
      (Real.sqrt Real.pi : ℂ) / (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) := by
  have hsin := sin_pi_mul_ne_zero_of_nonint hμ0 hμ_ni
  have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ0).ne'
  have hG1 : Real.Gamma (1 - μ) * Real.sin (Real.pi * μ) = Real.sqrt Real.pi * Real.sqrt Real.pi /
      Real.Gamma μ := by
    rw [Real.mul_self_sqrt Real.pi_pos.le, eq_div_iff hGμ, mul_right_comm,
      mul_comm (Real.Gamma (1 - μ)), Real.Gamma_mul_Gamma_one_sub μ, div_mul_cancel₀ _ hsin]
  have hreal : Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) *
      (2 * Real.sin (Real.pi * μ)) = (2 : ℝ) ^ (3 / 2 - μ) * Real.sqrt Real.pi / Real.Gamma μ := by
    rw [show (2 : ℝ) ^ (3 / 2 - μ) = 2 * ((2 : ℝ) ^ (μ - 1 / 2))⁻¹ by
        rw [show (3 / 2 - μ : ℝ) = 1 + (-(μ - 1 / 2)) by ring, Real.rpow_add two_pos,
          Real.rpow_one, Real.rpow_neg zero_le_two],
      show Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) *
        (2 * Real.sin (Real.pi * μ)) = Real.Gamma (1 - μ) * Real.sin (Real.pi * μ) * 2 /
        (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) by ring, hG1]
    field_simp [hGμ, (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.rpow_pos_of_pos two_pos _).ne']
  have hc := congrArg Complex.ofReal hreal
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_cpow zero_le_two] at hc
  rw [show ((1 - 2 * μ : ℝ) : ℂ) = -((2 * μ - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.cpow_neg, mul_right_comm _ (a ^ ((2 * μ - 1 : ℝ) : ℂ))⁻¹, hc]; ring

/-- $\lambda = 0$ reduction of `besselSumMinusHol` to Olver's modified Bessel series (``)
for all non-integer $\mu > 0$ and $a \in \Sigma_{\pi / 2}$. -/
theorem besselSumMinusHol_zero_right_of_nonint {μ : ℝ} (hμ0 : 0 < μ)
    (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1) {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    besselSumMinusHol μ a 0 =
      ((2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ))) *
        ∑' k : ℕ,
          Complex.besselK (1 / 2 - μ) (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
            (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ) := by
  have hI : Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) =
      2 * (Real.sin (Real.pi * μ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.ofReal_mul, Complex.sin,
      show -Complex.I * (Real.pi : ℂ) * (μ : ℂ) = -((Real.pi : ℂ) * (μ : ℂ)) * Complex.I by ring,
      show Complex.I * (Real.pi : ℂ) * (μ : ℂ) = (Real.pi : ℂ) * (μ : ℂ) * Complex.I by ring]; ring
  rw [besselSumMinusHol_def, show (∑' k : ℕ, besselSumMinusHolTerm μ a 0 k) = ∑' k : ℕ,
      (2 * (Real.sin (Real.pi * μ) : ℂ)) *
        (Complex.besselK (1 / 2 - μ) (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
          (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)) from
      tsum_congr fun k ↦ by
        have hpos := re_besselArgMinusPlus_zero_pos ha k
        simp only [besselSumMinusHolTerm_def, besselArgMinusPlus_def, besselArgMinusMinus_def,
          Complex.ofReal_zero, zero_mul, mul_zero, add_zero, sub_zero] at hpos ⊢
        rw [besselKSlit_eq_besselK (1 / 2 - μ) hpos, ← sub_mul, hI],
    tsum_mul_left, ← mul_assoc, olvers_prefactor_eq_of_nonint hμ0 hμ_ni]

private lemma summable_rpow_add_one_mul_exp_neg {B c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ B * Real.exp (-c * (k : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt B; rw [← summable_nat_add_iff 1]
  have hr : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (((summable_pow_mul_geometric_of_norm_lt_one N hr).mul_left ((2 : ℝ) ^ N)).comp_injective
      (add_left_injective 1))
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
  have h1 : (((k + 1 : ℕ) : ℝ) + 1) ^ B ≤ (2 : ℝ) ^ N * ((k + 1 : ℕ) : ℝ) ^ N :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hN.le).trans (by
      rw [Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) N)
  simpa [Function.comp_apply, ← Real.exp_nat_mul, mul_comm (-c), mul_assoc] using
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private lemma norm_besselK_div_cpow_uniform_le {ν B c₀ C₁ : ℝ} {k : ℕ} {X : ℂ}
    (hν : |ν| ≤ B) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hre : c₀ * ((k : ℝ) + 1) ≤ X.re) (hnorm : ‖X‖ ≤ C₁ * ((k : ℝ) + 1)) :
    ‖Complex.besselK ν X / X ^ (ν : ℂ)‖ ≤
      Real.sqrt (2 * Real.pi / c₀) * Real.exp (B ^ 2 / (2 * c₀)) *
        max (C₁ ^ B) ((min 1 c₀) ^ (-B)) * (((k : ℝ) + 1) ^ B * Real.exp (-c₀ * (k : ℝ))) := by
  have hB0 : 0 ≤ B := (abs_nonneg ν).trans hν; have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by simp
  have hX_re : c₀ ≤ X.re := by nlinarith
  set m₀ := min 1 c₀; have hm₀ : 0 < m₀ := lt_min zero_lt_one hc₀
  have hK : ‖Complex.besselK ν X‖ ≤ Real.sqrt (2 * Real.pi / c₀) *
      Real.exp (B ^ 2 / (2 * c₀)) * Real.exp (-c₀ * (k : ℝ)) := by
    have hdiv : ν ^ 2 / (2 * X.re) ≤ B ^ 2 / (2 * c₀) := div_le_div₀ (by positivity)
      (sq_le_sq.mpr (by rwa [abs_of_nonneg hB0])) (by positivity) (by linarith)
    have hexp : Real.exp (-X.re + ν ^ 2 / (2 * X.re)) ≤ Real.exp (B ^ 2 / (2 * c₀)) *
        Real.exp (-c₀ * (k : ℝ)) := (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_add _ _)
    exact ((Complex.norm_besselK_le ν X).trans (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp ν
      (hc₀.trans_le hX_re))).trans ((mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
      (by positivity) hc₀ hX_re)) hexp (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans_eq
      (by ring))
  have hpow : ‖X‖ ^ (-ν) ≤ max (C₁ ^ B) (m₀ ^ (-B)) * ((k : ℝ) + 1) ^ B := by
    rcases le_or_gt 1 ‖X‖ with hX1 | hX1
    · exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [(abs_le.mp hν).1])).trans
        (((Real.rpow_le_rpow (norm_nonneg X) hnorm hB0).trans_eq (Real.mul_rpow hC₁.le
          (by positivity))).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · have hmX : m₀ ≤ ‖X‖ := (min_le_right 1 c₀).trans (hX_re.trans (Complex.re_le_norm X))
      have h1 : ‖X‖ ^ (-ν) ≤ m₀ ^ (-B) := (Real.rpow_le_rpow_of_exponent_ge (hm₀.trans_le hmX)
        hX1.le (by linarith [(abs_le.mp hν).2] : -B ≤ -ν)).trans
        (Real.rpow_le_rpow_of_nonpos hm₀ hmX (by linarith : -B ≤ 0))
      exact h1.trans ((mul_le_mul (le_max_right (C₁ ^ B) (m₀ ^ (-B))) (Real.one_le_rpow hk1 hB0)
        zero_le_one (by positivity)).trans_eq' (mul_one _))
  rw [norm_div, Complex.norm_cpow_real, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg X)]
  exact (mul_le_mul hK hpow (by positivity) (by positivity)).trans_eq (by ring)

private lemma besselArg_strip_bounds {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    {s : ℝ} (hs : s = 1 ∨ s = -1) {lam : ℝ}
    (hlam : |lam| ≤ Real.pi * a.re / (2 * (|a.im| + 1))) (k : ℕ) :
    (1 / 2 * Real.pi * a.re) * ((k : ℝ) + 1) ≤ (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a +
        (s : ℂ) * (Complex.I * (lam : ℂ) * a)).re ∧ ‖((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a +
        (s : ℂ) * (Complex.I * (lam : ℂ) * a)‖ ≤ ((2 * Real.pi + Real.pi * a.re /
        (2 * (|a.im| + 1))) * ‖a‖) * ((k : ℝ) + 1) := by
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  set lam₀ := Real.pi * a.re / (2 * (|a.im| + 1))
  have him_bd : |lam * a.im| ≤ 1 / 2 * Real.pi * a.re := by
    rw [abs_mul]; refine (mul_le_mul_of_nonneg_right hlam (abs_nonneg a.im)).trans ?_
    dsimp [lam₀]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos Real.pi_pos ha_re]
  refine ⟨?_, ?_⟩
  · have hre : (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a + (s : ℂ) * (Complex.I * (lam : ℂ) *
        a)).re = ((2 * k + 1 : ℕ) : ℝ) * Real.pi * a.re - s * (lam * a.im) := by
      rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]
    have hle_s : s * (lam * a.im) ≤ 1 / 2 * Real.pi * a.re :=
      (le_abs_self _).trans (by rw [abs_mul]; rcases hs with rfl | rfl <;> simpa using him_bd)
    have hk : (1 / 2 : ℝ) * ((k : ℝ) + 1) ≤ ((2 * k + 1 : ℕ) : ℝ) - 1 / 2 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [mul_le_mul_of_nonneg_right hk (mul_pos Real.pi_pos ha_re).le]
  · have hsn : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
    have h1 : ((2 * k + 1 : ℕ) : ℝ) * Real.pi + |lam| ≤ (2 * Real.pi + lam₀) * ((k : ℝ) + 1) := by
      push_cast; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k, show 0 ≤ lam₀ by positivity]
    exact (norm_add_le _ _).trans (((mul_le_mul_of_nonneg_right h1 (norm_nonneg a)).trans_eq
      (by ring)).trans_eq' (by simp only [norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, hsn, one_mul, Complex.norm_I, Real.norm_eq_abs]; ring))

/-- Right-continuity of `besselSumMinusHol μ a ·` at $\lambda = 0$ for all $\mu \in \mathbb{R}$
and $a \in \Sigma_{\pi / 2}$. -/
theorem tendsto_besselSumMinusHol_zero_right (μ : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Tendsto (fun lam : ℝ ↦ besselSumMinusHol μ a lam) (𝓝[>] 0)
      (𝓝 (besselSumMinusHol μ a 0)) := by
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at ha_re
  let lam₀ := Real.pi * a.re / (2 * (|a.im| + 1)); let c₀ := 1 / 2 * Real.pi * a.re
  let C₁ := (2 * Real.pi + lam₀) * ‖a‖; let B := |1 / 2 - μ|
  let K := Real.sqrt (2 * Real.pi / c₀) * Real.exp (B ^ 2 / (2 * c₀)) *
    max (C₁ ^ B) ((min 1 c₀) ^ (-B))
  have ⟨hlam₀, hc₀, hC₁⟩ : 0 < lam₀ ∧ 0 < c₀ ∧ 0 < C₁ :=
    ⟨by positivity, by positivity, by positivity⟩
  let X (k : ℕ) (s lam : ℝ) := ((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a +
    (s : ℂ) * (Complex.I * (lam : ℂ) * a)
  have hcont_term (k : ℕ) : ContinuousOn (fun lam : ℝ ↦ besselSumMinusHolTerm μ a lam k)
      (Icc (-lam₀) lam₀) := by
    have hbr (s : ℝ) (hs : s = 1 ∨ s = -1) : Continuous fun lam ↦ besselKSlit (1 / 2 - μ)
        (X k s lam) / (X k s lam) ^ ((1 / 2 - μ : ℝ) : ℂ) := continuous_iff_continuousAt.mpr
      fun lam ↦ by
        have hsp : X k s lam ∈ Complex.slitPlane := by
          rcases hs with rfl | rfl
          · simpa [X, besselArgMinusPlus_def] using besselArgMinusPlus_mem_slitPlane ha lam k
          · simpa [X, besselArgMinusMinus_def, sub_eq_add_neg] using
              besselArgMinusMinus_mem_slitPlane ha lam k
        have hc : ContinuousAt (X k s) lam := (by fun_prop : Continuous (X k s)).continuousAt
        exact (((analyticOnNhd_besselKSlit (1 / 2 - μ) _ hsp).continuousAt).comp hc).div
          (hc.cpow continuousAt_const hsp)
          (by simp [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp)])
    simp_rw [besselSumMinusHolTerm_def, besselArgMinusPlus_def, besselArgMinusMinus_def]
    exact Continuous.continuousOn ((continuous_const.mul ((hbr 1 (Or.inl rfl)).congr fun lam ↦ by
      simp [X])).sub (continuous_const.mul ((hbr (-1) (Or.inr rfl)).congr fun lam ↦ by
        simp [X, sub_eq_add_neg])))
  have hbd (k : ℕ) (lam : ℝ) (hlam : lam ∈ Icc (-lam₀) lam₀) : ‖besselSumMinusHolTerm μ a lam k‖ ≤
      (2 * K) * (((k : ℝ) + 1) ^ B * Real.exp (-c₀ * (k : ℝ))) := by
    have harg (s : ℝ) (hs : s = 1 ∨ s = -1) := besselArg_strip_bounds ha hs (abs_le.mpr hlam) k
    have hbr (s : ℝ) (hs : s = 1 ∨ s = -1) := norm_besselK_div_cpow_uniform_le (le_refl B) hc₀ hC₁
      (harg s hs).1 (harg s hs).2
    rw [besselSumMinusHolTerm_def,
      show besselArgMinusPlus a lam k = X k 1 lam by simp [X, besselArgMinusPlus_def],
      show besselArgMinusMinus a lam k = X k (-1) lam by
        simp [X, besselArgMinusMinus_def, sub_eq_add_neg]]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, Complex.norm_exp, one_mul, Complex.mul_re, Complex.neg_re,
      Complex.I_re, neg_zero, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_mul, Real.exp_zero]
    rw [besselKSlit_eq_besselK _ (lt_of_lt_of_le (by positivity) (harg 1 (Or.inl rfl)).1),
      besselKSlit_eq_besselK _ (lt_of_lt_of_le (by positivity) (harg (-1) (Or.inr rfl)).1)]
    exact (add_le_add (hbr 1 (Or.inl rfl)) (hbr (-1) (Or.inr rfl))).trans_eq (by dsimp [K]; ring)
  have hcont_at : ContinuousAt (fun lam : ℝ ↦ ∑' k : ℕ, besselSumMinusHolTerm μ a lam k) 0 :=
    (continuousOn_tsum hcont_term ((summable_rpow_add_one_mul_exp_neg hc₀).mul_left (2 * K))
      hbd).continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hlam₀) hlam₀)
  simp_rw [besselSumMinusHol_def]
  exact (hcont_at.tendsto.mono_left nhdsWithin_le_nhds).const_mul _

/-! ### 2. Paired Alternating Convergence and Abel Limit for $\mu > 0$ -/

private lemma mathieuExpTermMinus_zero_eq (μ : ℝ) (a : ℂ) (n : ℕ) :
    mathieuExpTermMinus μ a 0 n = (-1 : ℂ) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ) := by
  simp [mathieuExpTermMinus_def]

private lemma norm_natCast_sq_add_sq_ge {t : ℝ} (a : ℂ) (ht : max 1 (2 * ‖a‖) ≤ t) :
    t ^ 2 / 2 ≤ ‖(t : ℂ) ^ 2 + a ^ 2‖ := by
  have h1 : ‖a ^ 2‖ ≤ t ^ 2 / 4 := (norm_pow a 2).trans_le ((pow_le_pow_left₀ (norm_nonneg a)
    (by linarith [le_max_right 1 (2 * ‖a‖)] : ‖a‖ ≤ t / 2) 2).trans_eq (by ring))
  have h2 := norm_sub_le ((t : ℂ) ^ 2 + a ^ 2) (a ^ 2)
  rw [add_sub_cancel_right, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (le_trans (by positivity) ht)] at h2
  linarith [sq_nonneg t]

private lemma rpow_sq_div_two_neg {t ν : ℝ} (ht : 0 < t) :
    (t ^ 2 / 2) ^ (-ν) = (2 : ℝ) ^ ν * t ^ (-(2 * ν)) := by
  rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg t) (by positivity), Real.inv_rpow zero_le_two,
    ← Real.rpow_neg zero_le_two, neg_neg, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
    show ((2 : ℕ) : ℝ) * -ν = -(2 * ν) by push_cast; ring, mul_comm]

private lemma norm_mathieuExpTermMinus_zero_le {μ : ℝ} (hμ : 0 ≤ μ) {a : ℂ} {n : ℕ}
    (hnT : max 1 (2 * ‖a‖) ≤ (n : ℝ)) :
    ‖mathieuExpTermMinus μ a 0 n‖ ≤ (2 : ℝ) ^ μ * (n : ℝ) ^ (-(2 * μ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hnT)
  rw [norm_mathieuExpTermMinus, norm_mathieuExpTermPlus, neg_zero, zero_mul, Real.exp_zero,
    div_eq_mul_inv, one_mul, ← Real.rpow_neg (norm_nonneg _)]
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) (norm_natCast_sq_add_sq_ge a hnT)
    (by linarith)).trans_eq (rpow_sq_div_two_neg hn0)

/-- Summability of adjacent pairs $u_{2p} + u_{2p+1}$ of the alternating $\lambda = 0$ Mathieu
series for all $\mu > 0$ and $a \in \Sigma_{\pi / 2}$, proved via FTC bounds $O(p^{-(2\mu+1)})$. -/
theorem summable_pairedAltMinus {μ : ℝ} (hμ : 0 < μ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Summable (fun p : ℕ ↦
      mathieuExpTermMinus μ a 0 (2 * p) + mathieuExpTermMinus μ a 0 (2 * p + 1)) := by
  let f : ℝ → ℂ := fun t ↦ ((t : ℂ) ^ 2 + a ^ 2) ^ (-(μ : ℂ))
  let f' : ℝ → ℂ := fun t ↦ -(μ : ℂ) * ((t : ℂ) ^ 2 + a ^ 2) ^ (-(μ : ℂ) - 1) * (2 * (t : ℂ))
  have hdf (t : ℝ) : HasDerivAt f (f' t) t :=
    ((by simpa [pow_one] using (hasDerivAt_pow 2 (t : ℂ)).add_const (a ^ 2) :
      HasDerivAt (fun z : ℂ ↦ z ^ 2 + a ^ 2) (2 * (t : ℂ)) (t : ℂ)).cpow_const
        (ofReal_sq_add_sq_mem_slitPlane ha t)).comp_ofReal
  have hcont_f' : Continuous f' := (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦
    ((Complex.continuous_ofReal.pow 2).add continuous_const).continuousAt.cpow
      continuousAt_const (ofReal_sq_add_sq_mem_slitPlane ha t))).mul (by fun_prop)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max 1 (2 * ‖a‖))
  let K := max K₀ 1; let C := 2 * μ * (2 : ℝ) ^ (μ + 1)
  have hpair_bd (p : ℕ) (hp : K ≤ p) : ‖mathieuExpTermMinus μ a 0 (2 * p) +
      mathieuExpTermMinus μ a 0 (2 * p + 1)‖ ≤ C * ((p : ℝ) ^ (2 * μ + 1))⁻¹ := by
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpT : max 1 (2 * ‖a‖) ≤ 2 * (p : ℝ) := by
      have : (K₀ : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (by omega); linarith [hK₀]
    have heq : mathieuExpTermMinus μ a 0 (2 * p) + mathieuExpTermMinus μ a 0 (2 * p + 1) =
        f (2 * p : ℝ) - f (2 * p + 1 : ℝ) := by
      rw [mathieuExpTermMinus_zero_eq, mathieuExpTermMinus_zero_eq,
        show (-1 : ℂ) ^ (2 * p) = 1 by simp [pow_mul],
        show (-1 : ℂ) ^ (2 * p + 1) = -1 by simp [pow_add, pow_mul]]
      simp only [one_div, neg_div, ← Complex.cpow_neg, f]; push_cast; ring
    have hi := hcont_f'.intervalIntegrable (μ := volume) (2 * p : ℝ) (2 * p + 1 : ℝ)
    have hpt (t : ℝ) (ht : t ∈ Icc (2 * p : ℝ) (2 * p + 1 : ℝ)) :
        ‖f' t‖ ≤ C * ((p : ℝ) ^ (2 * μ + 1))⁻¹ := by
      have htT : max 1 (2 * ‖a‖) ≤ t := hpT.trans ht.1
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans htT)
      have hpow : ‖((t : ℂ) ^ 2 + a ^ 2) ^ (-(μ : ℂ) - 1)‖ ≤
          (2 : ℝ) ^ (μ + 1) * t ^ (-2 * μ - 2) := by
        rw [show -(μ : ℂ) - 1 = ((-(μ + 1) : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
        exact (Real.rpow_le_rpow_of_nonpos (by positivity) (norm_natCast_sq_add_sq_ge a htT)
          (by linarith)).trans_eq (by
            rw [rpow_sq_div_two_neg ht0, show -(2 * (μ + 1)) = -2 * μ - 2 by ring])
      have hnf' : ‖f' t‖ = 2 * μ * t * ‖((t : ℂ) ^ 2 + a ^ 2) ^ (-(μ : ℂ) - 1)‖ := by
        dsimp only [f']; simp [Real.norm_of_nonneg hμ.le, Real.norm_of_nonneg ht0.le]; ring
      calc ‖f' t‖ ≤ 2 * μ * t * ((2 : ℝ) ^ (μ + 1) * t ^ (-2 * μ - 2)) :=
            hnf' ▸ mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = C * t ^ (-(2 * μ + 1)) := by
            rw [show t ^ (-(2 * μ + 1)) = t ^ (1 : ℝ) * t ^ (-2 * μ - 2) by
              rw [← Real.rpow_add ht0]; congr 1; ring, Real.rpow_one]; dsimp [C]; ring
        _ ≤ C * ((p : ℝ) ^ (2 * μ + 1))⁻¹ := mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_of_nonpos hp0 (by linarith [ht.1]) (by linarith)).trans_eq
              (Real.rpow_neg hp0.le _)) (by positivity)
    rw [heq, ← norm_neg, neg_sub, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hdf t) hi]
    exact (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
      ((intervalIntegral.integral_mono_on (by linarith) hi.norm
        intervalIntegrable_const hpt).trans_eq (by simp))
  refine Summable.of_norm ((summable_nat_add_iff K).mp (Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun p ↦ hpair_bd (p + K) (Nat.le_add_left K p))
    (((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * μ + 1)).mul_left
      C).comp_injective (add_left_injective K))))

private lemma sum_range_eq_pair_sum (u : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, u n =
      (∑ p ∈ Finset.range (N / 2), (u (2 * p) + u (2 * p + 1))) +
        if N % 2 = 0 then 0 else u (N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [show (m + m) / 2 = m by omega, show (m + m + 1) / 2 = m by omega,
        show (m + m) % 2 = 0 by omega, show (m + m + 1) % 2 ≠ 0 by omega, two_mul]
    · simp only [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1) % 2 ≠ 0 by omega, show (2 * m + 1 + 1) % 2 = 0 by omega, ↓reduceIte,
        add_tsub_cancel_right, Finset.sum_range_succ, add_zero]; ring

/-- Sequential convergence of the alternating $\lambda = 0$ Mathieu series for all $\mu > 0$
and $a \in \Sigma_{\pi / 2}$. -/
theorem tendsto_sum_mathieuExpTermMinus_zero_atTop {μ : ℝ} (hμ : 0 < μ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) : ∃ S : ℂ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, mathieuExpTermMinus μ a 0 n) atTop (𝓝 S) := by
  let u := mathieuExpTermMinus μ a 0
  refine ⟨∑' p : ℕ, (u (2 * p) + u (2 * p + 1)), ?_⟩
  have hpair : Tendsto (fun N : ℕ ↦ ∑ p ∈ Finset.range (N / 2), (u (2 * p) + u (2 * p + 1)))
      atTop (𝓝 (∑' p : ℕ, (u (2 * p) + u (2 * p + 1)))) :=
    (summable_pairedAltMinus hμ ha).hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)
  have hu0 : Tendsto (fun n : ℕ ↦ ‖u n‖) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (2 * ‖a‖))
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_ge_atTop K |>.mono
      fun n hn ↦ norm_mathieuExpTermMinus_zero_le hμ.le (hK.le.trans (Nat.cast_le.mpr hn)))
      (by simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * μ)).comp
        tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ μ))
  have hrem : Tendsto (fun N : ℕ ↦ if N % 2 = 0 then (0 : ℂ) else u (N - 1)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by split_ifs <;> simp) (hu0.comp (f := fun N : ℕ ↦ N - 1)
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)))
  simpa only [add_zero] using (hpair.add hrem).congr fun N ↦ (sum_range_eq_pair_sum u N).symm

/-- Abel limit as $\lambda \to 0^+$ of $S_\mu^-(a; \lambda)$ to the sequential sum for all
$\mu > 0$ and $a \in \Sigma_{\pi / 2}$. -/
theorem tendsto_mathieuExpSeriesMinus_zero_right {μ : ℝ} (_hμ : 0 < μ) {a : ℂ}
    (_ha : a ∈ Complex.openSector (Real.pi / 2)) {S : ℂ} (hS : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, mathieuExpTermMinus μ a 0 n) atTop (𝓝 S)) :
    Tendsto (fun lam : ℝ ↦ mathieuExpSeriesMinus μ a lam) (𝓝[>] 0) (𝓝 S) := by
  have habel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hS; rw [tendsto_map'_iff] at habel
  have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-lam)) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((by fun_prop : Continuous fun lam : ℝ ↦
      Real.exp (-lam)).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h ↦ Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp h])⟩
  refine (habel.comp hexp).congr fun lam ↦ tsum_congr fun n ↦ ?_
  have hc : (Real.exp (-lam) : ℂ) ^ n = Complex.exp (-(lam : ℂ) * (n : ℂ)) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp]; push_cast; ring_nf
  rw [mathieuExpTermMinus_def, mathieuExpTermMinus_def, hc]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]; ring

/-! ### 3. Olver's Formula `` for All $\mu > 0$ -/

private lemma summable_norm_mathieuExpTermMinus_zero_of_half_lt {μ : ℝ} (hμ : 1 / 2 < μ)
    {a : ℂ} : Summable (fun n : ℕ ↦ ‖mathieuExpTermMinus μ a 0 n‖) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (2 * ‖a‖)); rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * μ)).mul_left
      ((2 : ℝ) ^ μ)).comp_injective (add_left_injective K))
  exact (norm_mathieuExpTermMinus_zero_le (by linarith)
    (hK.le.trans (Nat.cast_le.mpr (Nat.le_add_left K n)))).trans_eq
    (by rw [Function.comp_apply, Real.rpow_neg (by positivity)])

/-- Unconditional summability of `mathieuExpTermMinus μ a 0` for $\mu > 1 / 2$ and
$a \in \Sigma_{\pi / 2}$. -/
theorem summable_mathieuExpTermMinus_zero_of_half_lt {μ : ℝ} (hμ : 1 / 2 < μ) {a : ℂ}
    (_ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Summable (fun n : ℕ ↦ mathieuExpTermMinus μ a 0 n) :=
  Summable.of_norm (summable_norm_mathieuExpTermMinus_zero_of_half_lt hμ)

private lemma continuous_besselK_order {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun ν : ℝ ↦ Complex.besselK ν z) := by
  simp_rw [Complex.besselK_def]; rw [continuous_iff_continuousAt]; intro ν₀
  let F : ℝ → ℝ → ℂ := fun ν t ↦ Complex.exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)
  refine continuousAt_of_dominated
    (bound := fun t ↦ Real.exp (-z.re * Real.cosh t) * Real.cosh ((|ν₀| + 1) * t))
    (Eventually.of_forall fun ν ↦ (by fun_prop : Continuous (F ν)).aestronglyMeasurable) ?_
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (|ν₀| + 1) hz)
    (Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun ν ↦ F ν t).continuousAt)
  filter_upwards [Metric.ball_mem_nhds ν₀ zero_lt_one] with ν hν
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hν_le : |ν| ≤ |ν₀| + 1 := by
    linarith [abs_sub_abs_le_abs_sub ν ν₀, show |ν - ν₀| < 1 by simpa [Real.dist_eq] using hν]
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _), show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp]
  refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (Real.exp_pos _).le
  rw [abs_mul, abs_of_pos ht]; exact (mul_le_mul_of_nonneg_right hν_le ht.le).trans (le_abs_self _)

private noncomputable def olverRHS (μ : ℝ) (a : ℂ) : ℂ :=
  1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) +
    ((2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
      (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ))) *
    ∑' k : ℕ,
      Complex.besselK (1 / 2 - μ) (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
        (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)

private lemma tendsto_sum_olversExpansion_of_nonint {μ : ℝ} (hμ : 0 < μ)
    (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1) {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ))
      atTop (𝓝 (olverRHS μ a)) := by
  obtain ⟨S, hS⟩ := tendsto_sum_mathieuExpTermMinus_zero_atTop hμ ha
  have hdecomp : Tendsto (fun lam : ℝ ↦ mathieuExpSeriesMinus μ a lam) (𝓝[>] 0)
      (𝓝 (1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) + 0 + besselSumMinusHol μ a 0)) :=
    (((tendsto_const_nhds.add (tendsto_branchContMinus_zero_right (Or.inr hμ_ni) ha)).add
      (tendsto_besselSumMinusHol_zero_right μ ha)).congr' (eventually_mem_nhdsWithin.mono
      fun _ h ↦ (mathieuExpSeriesMinus_eq_cont hμ hμ_ni h ha).symm))
  have hS_eq : S = olverRHS μ a := by
    rw [tendsto_nhds_unique (tendsto_mathieuExpSeriesMinus_zero_right hμ ha hS) hdecomp, add_zero,
      besselSumMinusHol_zero_right_of_nonint hμ hμ_ni ha]; rfl
  simpa only [← hS_eq, ← mathieuExpTermMinus_zero_eq] using hS

private lemma tendsto_tsum_mathieu_order {m : ℕ} (hm : 1 ≤ m) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) {μs : ℕ → ℝ}
    (hge : ∀ j, (m : ℝ) ≤ μs j) (hle : ∀ j, μs j ≤ (m : ℝ) + 1 / 2)
    (hlim : Tendsto μs atTop (𝓝 (m : ℝ))) :
    Tendsto (fun j : ℕ ↦ ∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ (μs j : ℂ))
      atTop (𝓝 (∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ ((m : ℝ) : ℂ))) := by
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at ha_re
  let c := min 1 (a.re * ‖a‖); have hc0 : 0 < c := lt_min zero_lt_one (mul_pos ha_re ha_norm)
  have hm_half : (1 / 2 : ℝ) < m := by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_norm_mathieuExpTermMinus_zero_of_half_lt hm_half (a := a)).mul_left
      (max 1 (c ^ (-1 / 2 : ℝ)))) (fun n ↦ ?_) (Eventually.of_forall fun j n ↦ ?_)
  · have hsp := natCast_sq_add_sq_mem_slitPlane ha n
    have hne : ((n : ℂ) ^ 2 + a ^ 2) ^ ((m : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp)]; exact Complex.exp_ne_zero _
    exact tendsto_const_nhds.div (((continuous_const.cpow Complex.continuous_ofReal
      fun _ ↦ hsp).tendsto (m : ℝ)).comp hlim) hne
  · set w := ‖(n : ℂ) ^ 2 + a ^ 2‖
    have hlow : c ≤ w := (min_le_right 1 _).trans (by
      simpa using re_mul_norm_le_norm_sq_add_sq a (n : ℝ))
    have hn_pos : 0 < w := hc0.trans_le hlow
    rw [mathieuExpTermMinus_zero_eq]
    simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_cpow_real, one_div]
    change (w ^ μs j)⁻¹ ≤ max 1 (c ^ (-1 / 2 : ℝ)) * (w ^ (m : ℝ))⁻¹
    rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hn_pos.le]
    rcases le_or_gt 1 w with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hge j])).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) (le_max_left _ _))
    · rw [show w ^ (-(μs j)) = w ^ ((m : ℝ) - μs j) * w ^ (-(m : ℝ)) by
        rw [← Real.rpow_add hn_pos]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right (((Real.rpow_le_rpow_of_nonpos hc0 hlow
        (by linarith [hge j])).trans (Real.rpow_le_rpow_of_exponent_ge hc0 (min_le_left _ _)
        (by linarith [hle j]))).trans (le_max_right _ _)) (Real.rpow_nonneg hn_pos.le _)

/-- Olver's identity `` as a sequential limit of partial sums across $\Sigma_{\pi / 2}$
for all real orders $\mu > 0$. -/
theorem tendsto_sum_olversExpansion {μ : ℝ} (hμ : 0 < μ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ))
      atTop
      (𝓝 (1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) +
        ((2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ))) *
        ∑' k : ℕ,
          Complex.besselK (1 / 2 - μ) (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
            (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ))) := by
  change Tendsto _ atTop (𝓝 (olverRHS μ a))
  by_cases hni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1
  · exact tendsto_sum_olversExpansion_of_nonint hμ hni ha
  · push Not at hni; obtain ⟨k, rfl⟩ := hni
    let m := k + 1; rw [show (k : ℝ) + 1 = (m : ℝ) by push_cast [m]; ring]
    have hm_pos : 1 ≤ m := Nat.succ_pos k; have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hm_half : (1 / 2 : ℝ) < (m : ℝ) := by linarith
    let μs : ℕ → ℝ := fun j ↦ (m : ℝ) + 1 / ((j : ℝ) + 2)
    have hμs_ge (j : ℕ) : (m : ℝ) ≤ μs j := le_add_of_nonneg_right (by positivity)
    have hμs_le (j : ℕ) : μs j ≤ (m : ℝ) + 1 / 2 := by
      dsimp [μs]; linarith [one_div_le_one_div_of_le two_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) j] : (2 : ℝ) ≤ (j : ℝ) + 2)]
    have hμs_ni (j l : ℕ) : μs j ≠ (l : ℝ) + 1 := fun h ↦ by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
      have : 1 / ((j : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have h1 : m < l + 1 := Nat.cast_lt (α := ℝ).mp (by push_cast; rw [← h]; dsimp [μs]; linarith)
      have h2 : l + 1 < m + 1 :=
        Nat.cast_lt (α := ℝ).mp (by push_cast; rw [← h]; dsimp [μs]; linarith)
      omega
    have h0 : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by
        dsimp only [Function.comp_apply]; push_cast; ring_nf
    have hμs_lim : Tendsto μs atTop (𝓝 (m : ℝ)) := by simpa [μs] using tendsto_const_nhds.add h0
    have heq_j (j : ℕ) : (∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ (μs j : ℂ)) =
        olverRHS (μs j) a := tendsto_nhds_unique (((summable_mathieuExpTermMinus_zero_of_half_lt
      (lt_of_lt_of_le hm_half (hμs_ge j)) ha).congr fun n ↦
        mathieuExpTermMinus_zero_eq (μs j) a n).hasSum.tendsto_sum_nat)
      (tendsto_sum_olversExpansion_of_nonint (by positivity) (hμs_ni j) ha)
    have hlhs_lim := tendsto_tsum_mathieu_order hm_pos ha hμs_ge hμs_le hμs_lim
    have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
    have ha_sp := Complex.openSector_subset_slitPlane (by linarith [Real.pi_pos]) ha
    have ha0 := Complex.slitPlane_ne_zero ha_sp; have ha_norm := norm_pos_iff.mpr ha0
    have hrhs_lim : Tendsto (fun j : ℕ ↦ olverRHS (μs j) a) atTop (𝓝 (olverRHS (m : ℝ) a)) := by
      have hc_a (f : ℝ → ℝ) (hf : Continuous f) : Continuous (fun ν ↦ a ^ ((f ν : ℝ) : ℂ)) :=
        continuous_const.cpow (Complex.continuous_ofReal.comp hf) (fun _ ↦ ha_sp)
      have hne_a (x : ℝ) : a ^ (x : ℂ) ≠ 0 := by simp [Complex.cpow_def_of_ne_zero ha0]
      have hterm1 : ContinuousAt (fun ν : ℝ ↦ 1 / (2 * a ^ ((2 * ν : ℝ) : ℂ))) (m : ℝ) :=
        continuousAt_const.div (continuousAt_const.mul (hc_a _ (by fun_prop)).continuousAt)
          (mul_ne_zero two_ne_zero (hne_a _))
      have hpref : ContinuousAt (fun ν : ℝ ↦ (2 : ℂ) ^ ((3 / 2 - ν : ℝ) : ℂ) *
          (Real.sqrt Real.pi : ℂ) / (a ^ ((2 * ν - 1 : ℝ) : ℂ) * (Real.Gamma ν : ℂ))) (m : ℝ) :=
        ((continuous_const.cpow (Complex.continuous_ofReal.comp (by fun_prop)) (fun _ ↦
          Complex.ofReal_mem_slitPlane.mpr two_pos)).continuousAt.mul continuousAt_const).div
          ((hc_a _ (by fun_prop)).continuousAt.mul (Complex.continuous_ofReal.continuousAt.comp
            (Real.hasDerivAt_Gamma_of_pos (by positivity : 0 < (m : ℝ))).continuousAt))
          (mul_ne_zero (hne_a _) (Complex.ofReal_ne_zero.mpr
            (Real.Gamma_pos_of_pos (by linarith)).ne'))
      let Z (k : ℕ) := ((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a; let c₀ := 1 / 2 * Real.pi * a.re
      let C₁ := (2 * Real.pi + Real.pi * a.re / (2 * (|a.im| + 1))) * ‖a‖; let B := (m : ℝ) + 1
      let K₀ := Real.sqrt (2 * Real.pi / c₀) * Real.exp (B ^ 2 / (2 * c₀)) *
        max (C₁ ^ B) ((min 1 c₀) ^ (-B))
      have hbes_lim : Tendsto (fun j : ℕ ↦ ∑' k : ℕ, Complex.besselK (1 / 2 - μs j) (Z k) /
          (Z k) ^ ((1 / 2 - μs j : ℝ) : ℂ)) atTop (𝓝 (∑' k : ℕ,
            Complex.besselK (1 / 2 - (m : ℝ)) (Z k) / (Z k) ^ ((1 / 2 - (m : ℝ) : ℝ) : ℂ))) := by
        refine tendsto_tsum_of_dominated_convergence
          ((summable_rpow_add_one_mul_exp_neg (B := B) (by positivity : 0 < c₀)).mul_left K₀)
          (fun k ↦ ?_) (Eventually.of_forall fun j k ↦ ?_)
        · have hZ_re : 0 < (Z k).re := by
            simpa [Z, besselArgMinusPlus_def] using re_besselArgMinusPlus_zero_pos ha k
          have hne : (Z k) ^ ((1 / 2 - (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
            rw [Complex.cpow_def_of_ne_zero (fun h ↦ by simp [h] at hZ_re)]
            exact Complex.exp_ne_zero _
          exact (((((continuous_besselK_order hZ_re).comp
            (continuous_const.sub continuous_id)).continuousAt).div ((continuous_const.cpow
            (Complex.continuous_ofReal.comp (by fun_prop)) (fun _ ↦ Complex.mem_slitPlane_iff.mpr
            (Or.inl hZ_re))).continuousAt) hne).tendsto).comp hμs_lim
        · have hb := besselArg_strip_bounds ha (s := 1) (Or.inl rfl)
            (by rw [abs_zero]; positivity) k
          simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at hb
          exact norm_besselK_div_cpow_uniform_le (abs_le.mpr ⟨by linarith [hμs_le j],
            by linarith [hμs_ge j, hm1]⟩) (by positivity) (by positivity) hb.1 hb.2
      exact (hterm1.tendsto.comp hμs_lim).add ((hpref.tendsto.comp hμs_lim).mul hbes_lim)
    rw [← tendsto_nhds_unique (hlhs_lim.congr fun j ↦ heq_j j) hrhs_lim]
    exact ((summable_mathieuExpTermMinus_zero_of_half_lt hm_half ha).congr fun n ↦
      mathieuExpTermMinus_zero_eq (m : ℝ) a n).hasSum.tendsto_sum_nat

/-! ### 4. Sharp Convergence Threshold $\mu > 1 / 2$ vs. $\mu \le 1 / 2$ -/

/-- `HasSum` (unconditional) form of Olver's transformation `` for $\mu > 1 / 2$
and $a \in \Sigma_{\pi / 2}$. -/
theorem hasSum_olversExpansion {μ : ℝ} (hμ : 1 / 2 < μ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ))
      (1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) +
        ((2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ))) *
        ∑' k : ℕ,
          Complex.besselK (1 / 2 - μ) (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
            (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)) := by
  change HasSum _ (olverRHS μ a)
  have hs : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)) :=
    (summable_mathieuExpTermMinus_zero_of_half_lt hμ ha).congr fun n ↦
      mathieuExpTermMinus_zero_eq μ a n
  have heq : (∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)) = olverRHS μ a :=
    tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
      (tendsto_sum_olversExpansion (by linarith : 0 < μ) ha)
  rw [← heq]; exact hs.hasSum

/-- Failure of unconditional summability of `mathieuExpTermMinus μ a 0` for $\mu \le 1 / 2$
and $a \in \Sigma_{\pi / 2}$. -/
theorem not_summable_mathieuExpTermMinus_zero_of_le_half {μ : ℝ} (hμ : μ ≤ 1 / 2) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    ¬ Summable (fun n : ℕ ↦ mathieuExpTermMinus μ a 0 n) := by
  intro hs
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at ha_re
  rcases le_or_gt μ 0 with hμ0 | hμ0
  · have htend := hs.tendsto_atTop_zero.norm; rw [norm_zero] at htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds
      (Real.rpow_pos_of_pos (mul_pos ha_re ha_norm) (-μ))))
    have hlow : (a.re * ‖a‖) ^ (-μ) ≤ ‖mathieuExpTermMinus μ a 0 N‖ := by
      rw [norm_mathieuExpTermMinus, norm_mathieuExpTermPlus, neg_zero, zero_mul, Real.exp_zero,
        div_eq_mul_inv, one_mul, ← Real.rpow_neg (norm_nonneg _)]
      exact Real.rpow_le_rpow (mul_pos ha_re ha_norm).le
        (by simpa using re_mul_norm_le_norm_sq_add_sq a (N : ℝ)) (by linarith)
    linarith [hN N le_rfl]
  · obtain ⟨K, hK⟩ := exists_nat_gt (max 1 ‖a‖)
    have hs_norm := (summable_nat_add_iff K).mpr (summable_norm_iff.mpr hs)
    have hcomp : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-μ) * ((k + K : ℕ) : ℝ)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs_norm
      let m := k + K
      have hm1 : (1 : ℝ) ≤ m :=
        (le_max_left 1 ‖a‖).trans (hK.le.trans (by exact_mod_cast Nat.le_add_left K k))
      have hm_a : ‖a‖ ≤ m :=
        ((le_max_right 1 ‖a‖).trans hK.le).trans (by exact_mod_cast Nat.le_add_left K k)
      have hw0 : (m : ℂ) ^ 2 + a ^ 2 ≠ 0 :=
        Complex.slitPlane_ne_zero (natCast_sq_add_sq_mem_slitPlane ha m)
      have hw_norm : ‖(m : ℂ) ^ 2 + a ^ 2‖ ≤ 2 * (m : ℝ) ^ 2 := by
        have h1 := norm_add_le ((m : ℂ) ^ 2) (a ^ 2)
        rw [norm_pow, norm_pow, Complex.norm_natCast] at h1; nlinarith [sq_nonneg ‖a‖]
      rw [norm_mathieuExpTermMinus, norm_mathieuExpTermPlus, neg_zero, zero_mul, Real.exp_zero,
        div_eq_mul_inv, one_mul, ← Real.rpow_neg (norm_nonneg _)]
      have h1 := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hw0) hw_norm (by linarith : -μ ≤ 0)
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (m : ℝ) 2,
        ← Real.rpow_mul (zero_lt_one.trans_le hm1).le,
        show ((2 : ℕ) : ℝ) * -μ = -(2 * μ) by push_cast; ring] at h1
      exact (mul_le_mul_of_nonneg_left ((Real.rpow_neg_one (m : ℝ)).symm ▸
        Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : -1 ≤ -(2 * μ)))
        (by positivity)).trans h1
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff K).mp ((hcomp.mul_left
      ((2 : ℝ) ^ (-μ))⁻¹).congr fun k ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]))

end Papers.arxiv_2111_09623

end
