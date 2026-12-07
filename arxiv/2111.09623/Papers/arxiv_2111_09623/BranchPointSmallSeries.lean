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

public import Papers.arxiv_2111_09623.BranchPointSeries
public import Papers.arxiv_2111_09623.HigherMuContinuation

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Continuation of the Small-$a$ Series `` to Higher Non-Integer Orders $\mu > 0$

This module formalizes in Lean with standard axioms the analytic continuation of the small-$a$
Maclaurin-Beta series expansion `` (`main.tex` Section 2.1, lines 218–220; Section 4,
lines 470–471) to `branchContMinus μ a lam` for all non-integer $\mu > 0$, $\lambda \in \mathbb{R}$,
$a \in \Sigma_{\pi / 2}$, and $\|a\| < 1$:
$$H_{\mu,\mathrm{cont}}^-(a; \lambda) = \frac{\lambda a^{1 - 2\mu}}{2\pi}\Gamma(1 - \mu)
\sum_{k=0}^\infty \frac{(-1)^k A_k(\lambda)\Gamma(k + 1/2)}{\Gamma(k + 3/2 - \mu)}\,a^{2k}.$$

## Main declarations

* `Papers.arxiv_2111_09623.branchSmallTermMinus`,
  `Papers.arxiv_2111_09623.branchSmallTermMinus_def`.
* `Papers.arxiv_2111_09623.summable_branchSmallTermMinus`: absolute convergence on
  $a \in \Sigma_{\pi / 2}$, $\|a\| < 1$ for every $\mu \in \mathbb{R}$.
* `Papers.arxiv_2111_09623.hasDerivAt_tsum_branchSmallTermMinus`: termwise parameter-shift
  differentiation recurrence with respect to $a$.
* `Papers.arxiv_2111_09623.hasSum_branchContMinus_small`: exact series identity
  `HasSum (branchSmallTermMinus μ a lam) (branchContMinus μ a lam)` for all non-integer $\mu > 0$,
  $\lambda \in \mathbb{R}$, $a \in \Sigma_{\pi / 2}$, and $\|a\| < 1$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 2.1 (``,
  lines 218–220) and Section 4 (lines 470–471).

## Formalization Notes

None (see `BranchPointSeries` for the $\|a\| < 1$ convergence radius and $A_3$ errata).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-- The $k$-th summand of the small-$a$ Maclaurin-Beta series `` for
$H_{\mu,\mathrm{cont}}^-(a; \lambda)$. -/
@[expose] def branchSmallTermMinus (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) : ℂ :=
  ((lam : ℂ) * a ^ ((1 - 2 * μ : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
    (Real.Gamma (1 - μ) : ℂ) *
    ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
      (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
      (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) * a ^ (2 * k))

/-- Unfolding formula for `branchSmallTermMinus`. -/
theorem branchSmallTermMinus_def (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) :
    branchSmallTermMinus μ a lam k =
      ((lam : ℂ) * a ^ ((1 - 2 * μ : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
        (Real.Gamma (1 - μ) : ℂ) *
        ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
          (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
          (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) * a ^ (2 * k)) := rfl

private lemma real_div_gamma_add_one (s : ℝ) :
    s / Real.Gamma (s + 1) = 1 / Real.Gamma s := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hs0]
    rcases eq_or_ne (Real.Gamma s) 0 with hGs | hGs
    · simp [hGs]
    · field_simp [hs0, hGs]

private lemma exists_uniform_sinSinhCoeff_bound {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, |sinSinhCoeff lam k| ≤ B := by
  have hev_ball := (tendsto_sinSinhCoeff_atTop hlam).eventually
    (Metric.ball_mem_nhds (2 * Real.sinh lam / lam) zero_lt_one)
  rw [Filter.eventually_atTop] at hev_ball
  obtain ⟨N₀, hN₀⟩ := hev_ball
  let B : ℝ := max (|2 * Real.sinh lam / lam| + 1)
    ((∑ j ∈ Finset.range N₀, |sinSinhCoeff lam j|) + 1)
  refine ⟨B, by positivity, fun k ↦ ?_⟩
  rcases le_or_gt N₀ k with hkN | hkN
  · have hd : |sinSinhCoeff lam k - 2 * Real.sinh lam / lam| < 1 := by
      simpa [Real.dist_eq] using hN₀ k hkN
    have htri : |sinSinhCoeff lam k| ≤
        |sinSinhCoeff lam k - 2 * Real.sinh lam / lam| + |2 * Real.sinh lam / lam| := by
      simpa using abs_add_le (sinSinhCoeff lam k - 2 * Real.sinh lam / lam)
        (2 * Real.sinh lam / lam)
    exact (by linarith : |sinSinhCoeff lam k| ≤ |2 * Real.sinh lam / lam| + 1).trans
      (le_max_left _ _)
  · have hmem : k ∈ Finset.range N₀ := Finset.mem_range.mpr hkN
    have hle_sum : |sinSinhCoeff lam k| ≤ ∑ j ∈ Finset.range N₀, |sinSinhCoeff lam j| :=
      Finset.single_le_sum (f := fun j ↦ |sinSinhCoeff lam j|) (fun j _ ↦ abs_nonneg _) hmem
    exact (by linarith [hle_sum] :
      |sinSinhCoeff lam k| ≤ (∑ j ∈ Finset.range N₀, |sinSinhCoeff lam j|) + 1).trans
      (le_max_right _ _)

private lemma abs_gamma_half_div_gamma_sub_le (μ : ℝ) :
    ∃ (K₀ M : ℕ), ∀ k : ℕ, K₀ ≤ k →
      |Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2 - μ)| ≤
        ((k : ℝ) + 2 + (M : ℝ)) ^ M := by
  let K₀ : ℕ := ⌈max 0 μ⌉₊ + 3
  let M : ℕ := ⌈max 0 μ⌉₊
  refine ⟨K₀, M, fun k hk ↦ ?_⟩
  have hM_ge : max 0 μ ≤ (M : ℝ) := Nat.le_ceil _
  have hK_ge : (M : ℝ) + 3 ≤ (k : ℝ) := by
    have hk' : ((M + 3 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    push_cast at hk'; exact hk'
  have hy_ge2 : (2 : ℝ) ≤ (k : ℝ) + 3 / 2 - μ := by
    linarith [le_max_right 0 μ]
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) + 1 / 2 := by
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    linarith
  have hy_pos : 0 < (k : ℝ) + 3 / 2 - μ := by linarith
  have hgk_pos : 0 < Real.Gamma ((k : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hgy_pos : 0 < Real.Gamma ((k : ℝ) + 3 / 2 - μ) := Real.Gamma_pos_of_pos hy_pos
  rw [abs_of_pos (div_pos hgk_pos hgy_pos)]
  rcases le_or_gt μ 1 with hμ1 | hμ1
  · have hle_arg : (k : ℝ) + 1 / 2 ≤ (k : ℝ) + 3 / 2 - μ := by linarith
    have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr hk_ge2)
      (Set.mem_Ici.mpr (hk_ge2.trans hle_arg)) hle_arg
    have hrat : Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2 - μ) ≤ 1 :=
      (div_le_one hgy_pos).mpr hmono
    have h1pow : (1 : ℝ) ≤ ((k : ℝ) + 2 + (M : ℝ)) ^ M :=
      one_le_pow₀ (by have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _; linarith)
    exact hrat.trans h1pow
  · have hstep : ∀ m : ℕ,
        Real.Gamma (((k : ℝ) + 3 / 2 - μ) + (m : ℝ)) =
          (∏ j ∈ Finset.range m, ((k : ℝ) + 3 / 2 - μ + (j : ℝ))) *
            Real.Gamma ((k : ℝ) + 3 / 2 - μ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, mul_right_comm, ← ih,
          show ((k : ℝ) + 3 / 2 - μ) + ((m + 1 : ℕ) : ℝ) =
            (((k : ℝ) + 3 / 2 - μ) + (m : ℝ)) + 1 by push_cast; ring,
          Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m])]
        ring
    have hmu_le : μ ≤ (M : ℝ) := (le_max_right 0 μ).trans hM_ge
    have harg_le : (k : ℝ) + 1 / 2 ≤ ((k : ℝ) + 3 / 2 - μ) + (M : ℝ) := by linarith
    have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr hk_ge2)
      (Set.mem_Ici.mpr (hk_ge2.trans harg_le)) harg_le
    have hprod_le : ∏ j ∈ Finset.range M, ((k : ℝ) + 3 / 2 - μ + (j : ℝ)) ≤
        ((k : ℝ) + 2 + (M : ℝ)) ^ M := by
      calc ∏ j ∈ Finset.range M, ((k : ℝ) + 3 / 2 - μ + (j : ℝ))
          ≤ ∏ _ ∈ Finset.range M, ((k : ℝ) + 2 + (M : ℝ)) := by
            gcongr with j hj
            · linarith [Nat.cast_nonneg (α := ℝ) j]
            · exact (Finset.mem_range.mp hj).le
        _ = ((k : ℝ) + 2 + (M : ℝ)) ^ M := by simp
    rw [div_le_iff₀ hgy_pos]
    calc Real.Gamma ((k : ℝ) + 1 / 2)
        ≤ Real.Gamma (((k : ℝ) + 3 / 2 - μ) + (M : ℝ)) := hmono
      _ = (∏ j ∈ Finset.range M, ((k : ℝ) + 3 / 2 - μ + (j : ℝ))) *
            Real.Gamma ((k : ℝ) + 3 / 2 - μ) := hstep M
      _ ≤ ((k : ℝ) + 2 + (M : ℝ)) ^ M * Real.Gamma ((k : ℝ) + 3 / 2 - μ) :=
          mul_le_mul_of_nonneg_right hprod_le hgy_pos.le

private lemma exists_summable_bound_ball_branchSmallTermMinus (μ : ℝ) {a : ℂ} (lam : ℝ)
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (ha1 : ‖a‖ < 1) :
    ∃ (r : ℝ) (u : ℕ → ℝ), 0 < r ∧ Summable u ∧
      (∀ w ∈ Metric.ball a r, w ∈ Complex.openSector (Real.pi / 2) ∧ ‖w‖ < 1) ∧
      ∀ (k : ℕ), ∀ w ∈ Metric.ball a r, ‖branchSmallTermMinus μ w lam k‖ ≤ u k := by
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  let r : ℝ := min (a.re / 2) ((1 - ‖a‖) / 2)
  have hr : 0 < r := lt_min (half_pos ha_re) (half_pos (sub_pos.mpr ha1))
  let R₁ : ℝ := ‖a‖ + r
  have hR₁_lt : R₁ < 1 := by
    have h2 : r ≤ (1 - ‖a‖) / 2 := min_le_right _ _
    dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := lt_of_le_of_lt (norm_nonneg a) (by dsimp [R₁]; linarith)
  have hball_props : ∀ w ∈ Metric.ball a r,
      w ∈ Complex.openSector (Real.pi / 2) ∧ ‖w‖ < 1 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hdre : |w.re - a.re| < r := (Complex.abs_re_le_norm (w - a)).trans_lt hw
    have hw_re : 0 < w.re := by
      have h1 := (abs_lt.mp hdre).1
      linarith [min_le_left (a.re / 2) ((1 - ‖a‖) / 2)]
    have hw_norm : ‖w‖ < 1 := by
      have ht := norm_add_le (w - a) a
      rw [sub_add_cancel] at ht
      linarith [min_le_right (a.re / 2) ((1 - ‖a‖) / 2)]
    exact ⟨Complex.mem_openSector_pi_div_two_iff.mpr hw_re, hw_norm⟩
  rcases eq_or_ne lam 0 with rfl | hlam0
  · refine ⟨r, fun _ ↦ 0, hr, summable_zero, hball_props, fun k w _ ↦ ?_⟩
    simp [branchSmallTermMinus_def]
  obtain ⟨B, hB, hcoeff_bd⟩ := exists_uniform_sinSinhCoeff_bound hlam0
  obtain ⟨K₀, M, hgam_bd⟩ := abs_gamma_half_div_gamma_sub_le μ
  have hlow_r : ∀ w ∈ Metric.ball a r, a.re / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ R₁ := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hdre : |w.re - a.re| < r := (Complex.abs_re_le_norm (w - a)).trans_lt hw
    have h1 := (abs_lt.mp hdre).1
    have hw_re : a.re / 2 ≤ w.re := by
      linarith [min_le_left (a.re / 2) ((1 - ‖a‖) / 2)]
    have hw_norm : ‖w‖ ≤ R₁ := by
      have ht := norm_add_le (w - a) a
      rw [sub_add_cancel] at ht
      dsimp [R₁]; linarith
    exact ⟨hw_re.trans (Complex.re_le_norm w), hw_norm⟩
  let P_pow : ℝ := max ((a.re / 2) ^ (1 - 2 * μ)) (R₁ ^ (1 - 2 * μ))
  let C_pref : ℝ := (|lam| * P_pow / (2 * Real.pi)) * |Real.Gamma (1 - μ)| * B
  let C_fin : ℕ → ℝ := fun k ↦ C_pref * |Real.Gamma ((k : ℝ) + 1 / 2) /
    Real.Gamma ((k : ℝ) + 3 / 2 - μ)| * (R₁ ^ 2) ^ k
  let tail : ℕ → ℝ := fun k ↦ C_pref * (((k : ℝ) + 2 + (M : ℝ)) ^ M * (R₁ ^ 2) ^ k)
  let u : ℕ → ℝ := fun k ↦ if k < K₀ then C_fin k else tail k
  have htail_sum : Summable tail := by
    have hR2_nn : 0 ≤ R₁ ^ 2 := sq_nonneg _
    have hR2_lt : R₁ ^ 2 < 1 := pow_lt_one₀ hR₁_pos.le hR₁_lt two_ne_zero
    have hadd' : Summable (fun k : ℕ ↦ ((k : ℝ) + (2 + (M : ℝ))) ^ M * (R₁ ^ 2) ^ k) := by
      have hsub : Summable (fun j : ℕ ↦ (j : ℝ) ^ M * (R₁ ^ 2) ^ j) :=
        summable_pow_mul_geometric_of_norm_lt_one M (r := R₁ ^ 2)
          (by rwa [Real.norm_of_nonneg hR2_nn])
      have hshift := (summable_nat_add_iff (2 + M)).mpr hsub
      refine (hshift.mul_left ((R₁ ^ 2) ^ (2 + M))⁻¹).congr fun k ↦ ?_
      have hk_eq : ((k + (2 + M) : ℕ) : ℝ) = (k : ℝ) + (2 + (M : ℝ)) := by push_cast; ring
      have hne : (R₁ ^ 2) ^ (2 + M) ≠ 0 := pow_ne_zero _ (sq_pos_of_pos hR₁_pos).ne'
      rw [hk_eq, pow_add (R₁ ^ 2) k (2 + M)]
      calc ((R₁ ^ 2) ^ (2 + M))⁻¹ *
            (((k : ℝ) + (2 + (M : ℝ))) ^ M * ((R₁ ^ 2) ^ k * (R₁ ^ 2) ^ (2 + M)))
          = (((k : ℝ) + (2 + (M : ℝ))) ^ M * (R₁ ^ 2) ^ k) *
              (((R₁ ^ 2) ^ (2 + M))⁻¹ * (R₁ ^ 2) ^ (2 + M)) := by ring
        _ = ((k : ℝ) + (2 + (M : ℝ))) ^ M * (R₁ ^ 2) ^ k := by
            rw [inv_mul_cancel₀ hne, mul_one]
    refine (hadd'.mul_left C_pref).congr fun k ↦ ?_
    dsimp [tail]; ring
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff K₀]
    refine (htail_sum.comp_injective (add_left_injective K₀)).congr fun k ↦ ?_
    dsimp [u]; simp [Nat.not_lt.mpr (Nat.le_add_left K₀ k)]
  refine ⟨r, u, hr, hu_sum, hball_props, fun k w hw ↦ ?_⟩
  obtain ⟨hw_ge, hw_le⟩ := hlow_r w hw
  have hpow_bd : ‖w ^ ((1 - 2 * μ : ℝ) : ℂ)‖ ≤ P_pow := by
    rw [Complex.norm_cpow_real]
    rcases le_or_gt 0 (1 - 2 * μ) with h12 | h12
    · exact (Real.rpow_le_rpow (norm_nonneg w) hw_le h12).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (half_pos ha_re) hw_ge h12.le).trans (le_max_left _ _)
  have hw2k : ‖w‖ ^ (2 * k) ≤ (R₁ ^ 2) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg w) hw_le 2) k
  have hterm_bd : ‖branchSmallTermMinus μ w lam k‖ ≤ C_fin k := by
    simp only [branchSmallTermMinus_def, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have hgam_eq : |Real.Gamma ((k : ℝ) + 1 / 2)| / |Real.Gamma ((k : ℝ) + 3 / 2 - μ)| =
        |Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2 - μ)| := (abs_div _ _).symm
    have hcoeff := hcoeff_bd k
    have h2 : |lam| * ‖w ^ ((1 - 2 * μ : ℝ) : ℂ)‖ / (2 * Real.pi) * |Real.Gamma (1 - μ)| *
        (|sinSinhCoeff lam k| * |Real.Gamma ((k : ℝ) + 1 / 2)| /
          |Real.Gamma ((k : ℝ) + 3 / 2 - μ)| * ‖w‖ ^ (2 * k)) ≤
        (|lam| * P_pow / (2 * Real.pi)) * |Real.Gamma (1 - μ)| *
          (B * |Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2 - μ)| *
            (R₁ ^ 2) ^ k) := by
      rw [mul_div_assoc (|sinSinhCoeff lam k|), hgam_eq]
      gcongr
    exact h2.trans_eq (by dsimp [C_fin, C_pref]; ring)
  by_cases hk : k < K₀
  · simp only [u, hk, ↓reduceIte]; exact hterm_bd
  · simp only [u, hk, ↓reduceIte]
    have hgb := hgam_bd k (Nat.not_lt.mp hk)
    refine hterm_bd.trans ?_
    dsimp only [C_fin, tail]
    rw [← mul_assoc C_pref]
    have hC0 : 0 ≤ C_pref := by dsimp [C_pref]; positivity
    gcongr

/-- Absolute convergence of `branchSmallTermMinus μ a lam` for every $\mu, \lambda \in \mathbb{R}$,
$a \in \Sigma_{\pi / 2}$, and $\|a\| < 1$. -/
theorem summable_branchSmallTermMinus (μ : ℝ) {a : ℂ} (lam : ℝ)
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (ha1 : ‖a‖ < 1) :
    Summable (branchSmallTermMinus μ a lam) := by
  obtain ⟨r, u, hr, hu_sum, _, hu_bd⟩ :=
    exists_summable_bound_ball_branchSmallTermMinus μ lam ha ha1
  exact Summable.of_norm (hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ hu_bd k a (Metric.mem_ball_self hr))

private lemma hasDerivAt_branchSmallTermMinus {μ : ℝ} (hμ0 : μ ≠ 0) (lam : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (k : ℕ) :
    HasDerivAt (fun z : ℂ ↦ branchSmallTermMinus μ z lam k)
      (-(2 * (μ : ℂ) * a) * branchSmallTermMinus (μ + 1) a lam k) a := by
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have ha_sp : a ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane (by linarith [Real.pi_pos]) ha
  let p : ℝ := 1 - 2 * μ + 2 * (k : ℝ)
  have hd_pow : HasDerivAt (fun z : ℂ ↦ z ^ (p : ℂ))
      ((p : ℂ) * a ^ ((p : ℂ) - 1)) a := by
    simpa using (hasDerivAt_id a).cpow_const (c := (p : ℂ)) ha_sp
  let c : ℂ := ((lam : ℂ) / (2 * (Real.pi : ℂ))) * (Real.Gamma (1 - μ) : ℂ) *
    ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
      (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) / (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ))
  have hev : (fun z : ℂ ↦ branchSmallTermMinus μ z lam k) =ᶠ[𝓝 a]
      fun z : ℂ ↦ c * z ^ (p : ℂ) := by
    filter_upwards [(Complex.isOpen_openSector (Real.pi / 2)).mem_nhds ha] with z hz
    have hz0 : z ≠ 0 := (Complex.mem_openSector_iff.mp hz).1
    rw [branchSmallTermMinus_def]
    have hpow : z ^ ((1 - 2 * μ : ℝ) : ℂ) * z ^ (2 * k) = z ^ (p : ℂ) := by
      rw [← Complex.cpow_natCast z (2 * k), ← Complex.cpow_add _ _ hz0]
      congr 1; dsimp [p]; push_cast; ring
    calc ((lam : ℂ) * z ^ ((1 - 2 * μ : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
          (Real.Gamma (1 - μ) : ℂ) *
          ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) *
            (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
            (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) * z ^ (2 * k))
        = c * (z ^ ((1 - 2 * μ : ℝ) : ℂ) * z ^ (2 * k)) := by dsimp [c]; ring
      _ = c * z ^ (p : ℂ) := by rw [hpow]
  have hd_mul := (hd_pow.const_mul c).congr_of_eventuallyEq hev
  refine hd_mul.congr_deriv ?_
  have hpow_shift : a ^ ((p : ℂ) - 1) =
      a * (a ^ ((1 - 2 * (μ + 1) : ℝ) : ℂ) * a ^ (2 * k)) := by
    have h1 : a * (a ^ ((1 - 2 * (μ + 1) : ℝ) : ℂ) * a ^ (2 * k)) =
        a ^ ((1 : ℝ) : ℂ) * (a ^ ((1 - 2 * (μ + 1) : ℝ) : ℂ) * a ^ ((2 * k : ℕ) : ℂ)) := by
      simp only [Complex.ofReal_one, Complex.cpow_one, Complex.cpow_natCast]
    rw [h1, ← Complex.cpow_add _ _ ha0, ← Complex.cpow_add _ _ ha0]
    congr 1; dsimp [p]; push_cast; ring
  have hG1 : Real.Gamma (1 - μ) = (-μ) * Real.Gamma (1 - (μ + 1)) := by
    have h := Real.Gamma_add_one (neg_ne_zero.mpr hμ0)
    simpa [show -μ + 1 = 1 - μ by ring, show 1 - (μ + 1) = -μ by ring] using h
  have hs : ((k : ℝ) + 1 / 2 - μ) / Real.Gamma ((k : ℝ) + 3 / 2 - μ) =
      1 / Real.Gamma ((k : ℝ) + 3 / 2 - (μ + 1)) := by
    have h1 : (k : ℝ) + 1 / 2 - μ + 1 = (k : ℝ) + 3 / 2 - μ := by ring
    have h2 : (k : ℝ) + 3 / 2 - (μ + 1) = (k : ℝ) + 1 / 2 - μ := by ring
    rw [← h1, h2]
    exact real_div_gamma_add_one ((k : ℝ) + 1 / 2 - μ)
  have hG1c : (Real.Gamma (1 - μ) : ℂ) = -(μ : ℂ) * (Real.Gamma (1 - (μ + 1)) : ℂ) := by
    simpa using congrArg Complex.ofReal hG1
  have hsc : (((k : ℝ) + 1 / 2 - μ : ℝ) : ℂ) / (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ) =
      1 / (Real.Gamma ((k : ℝ) + 3 / 2 - (μ + 1)) : ℂ) := by
    simpa using congrArg Complex.ofReal hs
  have hp_eq : (p : ℂ) = 2 * (((k : ℝ) + 1 / 2 - μ : ℝ) : ℂ) := by
    dsimp [p]; push_cast; ring
  rw [hpow_shift, branchSmallTermMinus_def]
  dsimp [c]
  rw [hp_eq, hG1c]
  calc (lam : ℂ) / (2 * (Real.pi : ℂ)) * (-(μ : ℂ) * (Real.Gamma (1 - (μ + 1)) : ℂ)) *
        ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) * (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
          (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ)) *
        (2 * (((k : ℝ) + 1 / 2 - μ : ℝ) : ℂ) *
          (a * (a ^ ((1 - 2 * (μ + 1) : ℝ) : ℂ) * a ^ (2 * k))))
      = -(2 * (μ : ℂ) * a) *
          (((lam : ℂ) * a ^ ((1 - 2 * (μ + 1) : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
            (Real.Gamma (1 - (μ + 1)) : ℂ) *
            ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) * (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) *
              ((((k : ℝ) + 1 / 2 - μ : ℝ) : ℂ) /
                (Real.Gamma ((k : ℝ) + 3 / 2 - μ) : ℂ)) * a ^ (2 * k))) := by ring
    _ = -(2 * (μ : ℂ) * a) *
          (((lam : ℂ) * a ^ ((1 - 2 * (μ + 1) : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
            (Real.Gamma (1 - (μ + 1)) : ℂ) *
            ((-1 : ℂ) ^ k * (sinSinhCoeff lam k : ℂ) * (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) /
              (Real.Gamma ((k : ℝ) + 3 / 2 - (μ + 1)) : ℂ) * a ^ (2 * k))) := by
        rw [hsc, one_div]; ring

/-- Termwise parameter-shift differentiation formula for the small-$a$ series `` on
$a \in \Sigma_{\pi / 2}$, $\|a\| < 1$:
$$\frac{\partial}{\partial a} \sum_{k=0}^\infty \mathrm{term}_\mu(a; \lambda, k)
= -(2\mu a) \sum_{k=0}^\infty \mathrm{term}_{\mu + 1}(a; \lambda, k).$$
-/
theorem hasDerivAt_tsum_branchSmallTermMinus {μ : ℝ} (hμ0 : μ ≠ 0) (lam : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (ha1 : ‖a‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ ∑' k : ℕ, branchSmallTermMinus μ z lam k)
      (-(2 * (μ : ℂ) * a) * ∑' k : ℕ, branchSmallTermMinus (μ + 1) a lam k) a := by
  obtain ⟨r, u, hr, hu_sum, hball_props, hu_bd⟩ :=
    exists_summable_bound_ball_branchSmallTermMinus μ lam ha ha1
  have hdiff_ball : ∀ (k : ℕ), ∀ w ∈ Metric.ball a r,
      DifferentiableWithinAt ℂ (fun z : ℂ ↦ branchSmallTermMinus μ z lam k)
        (Metric.ball a r) w := fun k w hw ↦
    (hasDerivAt_branchSmallTermMinus hμ0 lam (hball_props w hw).1 k
      |>.differentiableAt).differentiableWithinAt
  have hdiff_tsum := Complex.differentiableOn_tsum_of_summable_norm hu_sum hdiff_ball
    Metric.isOpen_ball hu_bd
  have hdiff_a : DifferentiableAt ℂ (fun z : ℂ ↦ ∑' k : ℕ, branchSmallTermMinus μ z lam k) a :=
    hdiff_tsum.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hsum_deriv := Complex.hasSum_deriv_of_summable_norm hu_sum hdiff_ball
    Metric.isOpen_ball hu_bd (Metric.mem_ball_self hr)
  have hsum_rhs : HasSum (fun k : ℕ ↦ deriv (fun z : ℂ ↦ branchSmallTermMinus μ z lam k) a)
      (-(2 * (μ : ℂ) * a) * ∑' k : ℕ, branchSmallTermMinus (μ + 1) a lam k) :=
    ((summable_branchSmallTermMinus (μ + 1) lam ha ha1).hasSum.mul_left
      (-(2 * (μ : ℂ) * a))).congr_fun fun k ↦
      (hasDerivAt_branchSmallTermMinus hμ0 lam ha k).deriv
  rw [← hsum_deriv.unique hsum_rhs]
  exact hdiff_a.hasDerivAt

private lemma branchContMinus_zero_right_aux :
    ∀ (n : ℕ) {μ : ℝ}, ⌊max μ 0⌋₊ = n → ∀ {a : ℂ},
      a ∈ Complex.openSector (Real.pi / 2) → branchContMinus μ a 0 = 0 := by
  intro n
  induction n with
  | zero =>
    intro μ hn a ha
    have hlt : μ < 1 := lt_of_le_of_lt (le_max_left _ _) (Nat.floor_eq_zero.mp hn)
    rw [branchContMinus_of_lt_one hlt, branchIntegralMinus_zero_right]
  | succ m ih =>
    intro μ hn a ha
    have hge1 : 1 ≤ μ := by
      by_contra hlt
      push Not at hlt
      have : ⌊max μ 0⌋₊ = 0 := Nat.floor_eq_zero.mpr (max_lt hlt zero_lt_one)
      omega
    have hfl0 : ⌊max (μ - 1) 0⌋₊ = m := by
      rw [max_eq_left (by linarith)]
      rw [max_eq_left (by linarith)] at hn
      rw [Nat.floor_sub_one, hn, Nat.add_sub_cancel]
    have hev : (fun z : ℂ ↦ branchContMinus (μ - 1) z 0) =ᶠ[𝓝 a] fun _ ↦ (0 : ℂ) := by
      filter_upwards [(Complex.isOpen_openSector (Real.pi / 2)).mem_nhds ha] with z hz
      exact ih hfl0 hz
    have hd : deriv (fun z : ℂ ↦ branchContMinus (μ - 1) z 0) a = 0 := by
      rw [hev.deriv_eq, deriv_const]
    have hstep := branchContMinus_add_one (by linarith : 0 ≤ μ - 1) a 0
    rw [sub_add_cancel] at hstep
    rw [hstep, hd, mul_zero]

/-- Vanishing of `branchContMinus μ a 0` on $\Sigma_{\pi / 2}$ for all $\mu \in \mathbb{R}$. -/
theorem branchContMinus_zero_right (μ : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    branchContMinus μ a 0 = 0 :=
  branchContMinus_zero_right_aux ⌊max μ 0⌋₊ rfl ha

private lemma hasSum_branchContMinus_small_aux (lam : ℝ) :
    ∀ (n : ℕ) {μ : ℝ}, ⌊μ⌋₊ = n → 0 < μ → (∀ k : ℕ, μ ≠ (k : ℝ) + 1) →
      ∀ {a : ℂ}, a ∈ Complex.openSector (Real.pi / 2) → ‖a‖ < 1 →
        HasSum (branchSmallTermMinus μ a lam) (branchContMinus μ a lam) := by
  intro n
  induction n with
  | zero =>
    intro μ hn _ _ a ha ha1
    have hμ1 : μ < 1 := Nat.floor_eq_zero.mp hn
    rw [branchContMinus_of_lt_one hμ1]
    exact hasSum_branchIntegralMinus_small lam hμ1 ha ha1
  | succ m ih =>
    intro μ hn hμ0 hμ_ni a ha ha1
    have h1 : 1 ≤ μ := not_lt.mp fun hlt ↦ by
      have h0 : ⌊μ⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
      omega
    let μ₀ : ℝ := μ - 1
    have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne (by linarith) fun h ↦
      hμ_ni 0 (by dsimp [μ₀] at h; simp; linarith)
    have hμ₀_fl : ⌊μ₀⌋₊ = m := by dsimp [μ₀]; rw [Nat.floor_sub_one, hn, Nat.add_sub_cancel]
    have hμ₀_ni : ∀ k : ℕ, μ₀ ≠ (k : ℝ) + 1 := fun k hk ↦
      hμ_ni (k + 1) (by dsimp [μ₀] at hk; push_cast; linarith)
    have hμ_eq : μ = μ₀ + 1 := by dsimp [μ₀]; ring
    have hev : (fun z : ℂ ↦ branchContMinus μ₀ z lam) =ᶠ[𝓝 a]
        fun z : ℂ ↦ ∑' k : ℕ, branchSmallTermMinus μ₀ z lam k := by
      have hU : IsOpen (Complex.openSector (Real.pi / 2) ∩ Metric.ball (0 : ℂ) 1) :=
        (Complex.isOpen_openSector (Real.pi / 2)).inter Metric.isOpen_ball
      have haU : a ∈ Complex.openSector (Real.pi / 2) ∩ Metric.ball (0 : ℂ) 1 :=
        ⟨ha, by simpa [Metric.mem_ball, dist_zero_right] using ha1⟩
      filter_upwards [hU.mem_nhds haU] with z hz
      exact (ih hμ₀_fl hμ₀_pos hμ₀_ni hz.1
        (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)).tsum_eq.symm
    have hderiv_eq : deriv (fun z : ℂ ↦ branchContMinus μ₀ z lam) a =
        -(2 * (μ₀ : ℂ) * a) * ∑' k : ℕ, branchSmallTermMinus (μ₀ + 1) a lam k := by
      rw [hev.deriv_eq, (hasDerivAt_tsum_branchSmallTermMinus hμ₀_pos.ne' lam ha ha1).deriv]
    have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
    have hμ₀_ne : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀_pos.ne'
    have hval : branchContMinus μ a lam = ∑' k : ℕ, branchSmallTermMinus μ a lam k := by
      rw [hμ_eq, branchContMinus_add_one hμ₀_pos.le a lam, hderiv_eq]
      field_simp [ha0, hμ₀_ne]
    rw [hval]
    exact (summable_branchSmallTermMinus μ lam ha ha1).hasSum

/-- Small-$a$ convergent series expansion (`` extended via Section 4 lines 470–471)
of `branchContMinus μ a lam` for all non-integer $\mu > 0$, $\lambda \in \mathbb{R}$,
$a \in \Sigma_{\pi / 2}$, and $\|a\| < 1$. -/
theorem hasSum_branchContMinus_small {μ : ℝ} (hμ0 : 0 < μ)
    (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1) (lam : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (ha1 : ‖a‖ < 1) :
    HasSum (branchSmallTermMinus μ a lam) (branchContMinus μ a lam) :=
  hasSum_branchContMinus_small_aux lam ⌊μ⌋₊ rfl hμ0 hμ_ni ha ha1

end Papers.arxiv_2111_09623

end
