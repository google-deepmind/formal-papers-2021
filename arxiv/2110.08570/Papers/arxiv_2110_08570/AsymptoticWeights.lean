module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ocran, R. Minkah, K. Doku-Amponsah, "A
   Reduced-Bias Weighted least square estimation of the Extreme Value Index", arXiv:2110.08570
   (v1), https://arxiv.org/abs/2110.08570. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08570.Estimator
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Reduced-Bias WLS EVI Estimator: Asymptotic Weights and Design Moments

This module establishes the asymptotic behavior of the WLS design moments, slope weights, and
intercept weights from Section 2.1 of Ocran, Minkah, and Doku-Amponsah, *A Reduced-bias weighted
least squares estimation of the Extreme Value Index* (`arXiv:2110.08570v2`).

## Main declarations

- `Papers.arxiv_2110_08570.wlsS1Lim_pos`, `Papers.arxiv_2110_08570.wlsS2Lim_pos`,
  `Papers.arxiv_2110_08570.wlsAsympS_pos`, `Papers.arxiv_2110_08570.wlsAsympS_mul_wlsS2Lim`,
  `Papers.arxiv_2110_08570.wlsAsympVar_gt_four_thirds`,
  `Papers.arxiv_2110_08570.wlsAsympVar_pos`:
  strict positivity and algebraic identities for the limiting design constants when $\rho < 0$.
- `Papers.arxiv_2110_08570.tendsto_wlsS1`, `Papers.arxiv_2110_08570.tendsto_wlsS2`,
  `Papers.arxiv_2110_08570.tendsto_wlsDotS`, `Papers.arxiv_2110_08570.tendsto_wlsDDotS`,
  and their convergence-in-measure counterparts `tendstoInMeasure_wlsS1`,
  `tendstoInMeasure_wlsS2`, `tendstoInMeasure_wlsDotS`, `tendstoInMeasure_wlsDDotS`:
  asymptotic convergence of $S_1$, $S_2$, $\dot{S}$, and $\ddot{S}$ for any consistent estimator
  $\hat{\rho}$ of $\rho < 0$ (Lemma ``).
- `Papers.arxiv_2110_08570.wlsSlopeWeight_isBigO_inv`: sharp $O(1/k)$ uniform bound on the
  WLS slope weights $\mathscr{M}_k(C_j)$ for $\rho < 0$ (repairing Lemma ``).
- `Papers.arxiv_2110_08570.tendsto_k_mul_wlsDotS`,
  `Papers.arxiv_2110_08570.tendsto_k_mul_wlsDDotS`,
  `Papers.arxiv_2110_08570.tendsto_k_mul_sum_wlsInterceptWeight_sq`,
  `Papers.arxiv_2110_08570.tendsto_k_mul_sum_wlsInterceptWeight_sub_sq`:
  exact $k$-scaled limits for $\dot{S}$, $\ddot{S}$, and the squared intercept weights entering
  the asymptotic normality of $\hat{\gamma}_{wls}^+$ (Theorem ``).

## Source correspondence

- `WLS-April9-2022.tex`, Section 2.1 (``, ``, ``).

## Formalization Notes

- In ``, the paper states $\mathscr{M}_k(C_j) = O(1/k^{1+\omega})$ for $0 < \omega < 0.1$,
  which contradicts $\sum_{j=1}^k \mathscr{M}_k(C_j) C_j = 1$; `wlsSlopeWeight_isBigO_inv` proves
  the sharp $O(1/k)$ bound.
- In ``, the paper drops the $O(1/k)$ terms
  $2 S_1 \dot{S} / S_2 + S_1^2 \ddot{S} / S_2^2$ and reports asymptotic variance factor $4/3$;
  `wlsAsympVar_gt_four_thirds` and `tendsto_k_mul_sum_wlsInterceptWeight_sq` establish the exact
  factor $\sigma_{wls}^2(\rho) > 4/3$. See `Papers/arxiv_2110_08570/README.md`
  (`## Formalization Notes`).
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Real Set Filter Topology

namespace Papers.arxiv_2110_08570

/-! ### Positivity and Identities for Limiting Constants -/

/-- For $\rho < 0$, the limiting weighted covariate mean $2 / ((1 - \rho)(2 - \rho))$ is strictly
positive. -/
theorem wlsS1Lim_pos {ρ : ℝ} (hρ : ρ < 0) : 0 < wlsS1Lim ρ := by
  rw [wlsS1Lim_def]
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 2 - ρ := by linarith
  positivity

/-- For $\rho < 0$, the limiting weighted covariate variance
$\rho^2(5 - \rho) / ((1 - 2\rho)(1 - \rho)^2(2 - \rho)^2)$ is strictly positive. -/
theorem wlsS2Lim_pos {ρ : ℝ} (hρ : ρ < 0) : 0 < wlsS2Lim ρ := by
  rw [wlsS2Lim_def]
  have h0 : 0 < ρ ^ 2 := sq_pos_of_neg hρ
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 2 - ρ := by linarith
  have h5 : 0 < 5 - ρ := by linarith
  have h12 : 0 < 1 - 2 * ρ := by linarith
  positivity

/-- For $\rho < 0$, the reciprocal limiting design variance $S(\rho)$ is strictly positive. -/
theorem wlsAsympS_pos {ρ : ℝ} (hρ : ρ < 0) : 0 < wlsAsympS ρ := by
  rw [wlsAsympS_def]
  have h0 : 0 < ρ ^ 2 := sq_pos_of_neg hρ
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 2 - ρ := by linarith
  have h5 : 0 < 5 - ρ := by linarith
  have h12 : 0 < 1 - 2 * ρ := by linarith
  positivity

/-- Product identity $S(\rho) \cdot \lim_{k \to \infty} S_2(k, \rho) = 1$ for $\rho < 0$. -/
theorem wlsAsympS_mul_wlsS2Lim {ρ : ℝ} (hρ : ρ < 0) : wlsAsympS ρ * wlsS2Lim ρ = 1 := by
  rw [wlsAsympS_def, wlsS2Lim_def]
  have h0 : ρ ≠ 0 := hρ.ne
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 2 - ρ ≠ 0 := by linarith
  have h5 : 5 - ρ ≠ 0 := by linarith
  have h12 : 1 - 2 * ρ ≠ 0 := by linarith
  field_simp

/-- Exact closed-form excess of $\sigma_{wls}^2(\rho)$ over the Hill baseline $4/3$ for
$\rho < 0$. -/
private theorem wlsAsympVar_sub_four_thirds {ρ : ℝ} (hρ : ρ < 0) :
    wlsAsympVar ρ - 4 / 3 =
      16 * (1 - 2 * ρ) * (53 - 70 * ρ + 29 * ρ ^ 2 - 4 * ρ ^ 3) /
        (3 * ρ ^ 2 * (3 - ρ) * (3 - 2 * ρ) * (5 - ρ) ^ 2) := by
  rw [wlsAsympVar_def, wlsDDotSLim_def, wlsDotSLim_def, wlsS2Lim_def, wlsS1Lim_def]
  have h0 : ρ ≠ 0 := hρ.ne
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 2 - ρ ≠ 0 := by linarith
  have h3 : 3 - ρ ≠ 0 := by linarith
  have h5 : 5 - ρ ≠ 0 := by linarith
  have h12 : 1 - 2 * ρ ≠ 0 := by linarith
  have h32 : 3 - 2 * ρ ≠ 0 := by linarith
  field_simp
  ring

/-- For every $\rho < 0$, the exact asymptotic variance factor satisfies
$\sigma_{wls}^2(\rho) > 4 / 3$. -/
theorem wlsAsympVar_gt_four_thirds {ρ : ℝ} (hρ : ρ < 0) : 4 / 3 < wlsAsympVar ρ := by
  have hdiff := wlsAsympVar_sub_four_thirds hρ
  have h0 : 0 < ρ ^ 2 := sq_pos_of_neg hρ
  have hneg : 0 < -ρ := neg_pos.mpr hρ
  have h12 : 0 < 1 - 2 * ρ := by linarith
  have h3 : 0 < 3 - ρ := by linarith
  have h32 : 0 < 3 - 2 * ρ := by linarith
  have h5 : 0 < 5 - ρ := by linarith
  have hpoly : 0 < 53 - 70 * ρ + 29 * ρ ^ 2 - 4 * ρ ^ 3 := by
    have hcub : 0 < -ρ ^ 3 := by
      have : -ρ ^ 3 = (-ρ) ^ 3 := by ring
      rw [this]
      positivity
    nlinarith [sq_nonneg ρ]
  have hpos :
      0 < 16 * (1 - 2 * ρ) * (53 - 70 * ρ + 29 * ρ ^ 2 - 4 * ρ ^ 3) /
        (3 * ρ ^ 2 * (3 - ρ) * (3 - 2 * ρ) * (5 - ρ) ^ 2) := by
    positivity
  linarith

/-- For every $\rho < 0$, the exact asymptotic variance factor $\sigma_{wls}^2(\rho)$ is strictly
positive. -/
theorem wlsAsympVar_pos {ρ : ℝ} (hρ : ρ < 0) : 0 < wlsAsympVar ρ := by
  linarith [wlsAsympVar_gt_four_thirds hρ]

/-! ### Uniform Riemann-Sum Bounds for Monomials on $[0, 1]$ -/

private noncomputable def monoRiemannSum (k : ℕ) (p : ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j : Fin k, (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ p

private theorem monoRiemannSum_nonneg (k : ℕ) (p : ℝ) : 0 ≤ monoRiemannSum k p := by
  unfold monoRiemannSum
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact Real.rpow_nonneg (by positivity) p

private theorem monoRiemannSum_le_one {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 0 ≤ p) :
    monoRiemannSum k p ≤ 1 := by
  unfold monoRiemannSum
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hsum : (∑ j : Fin k, (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) ≤ (k : ℝ) := by
    calc
      (∑ j : Fin k, (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ p)
          ≤ ∑ _j : Fin k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            refine Real.rpow_le_one (by positivity) ?_ hp
            rw [div_le_one (by positivity)]
            have hj : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr j.isLt
            linarith
      _ = (k : ℝ) := by simp
  rw [inv_mul_eq_div, div_le_one (by positivity)]
  exact hsum

private theorem subinterval_rpow_bounds (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (i : Fin (k + 1)) :
    (((i : ℝ) / ((k : ℝ) + 1)) ^ p) / ((k : ℝ) + 1) ≤
      (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ (p + 1) / (p + 1) -
        ((i : ℝ) / ((k : ℝ) + 1)) ^ (p + 1) / (p + 1) ∧
    (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ (p + 1) / (p + 1) -
        ((i : ℝ) / ((k : ℝ) + 1)) ^ (p + 1) / (p + 1) ≤
      ((((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) / ((k : ℝ) + 1) := by
  set a : ℝ := (i : ℝ) / ((k : ℝ) + 1)
  set b : ℝ := ((i : ℝ) + 1) / ((k : ℝ) + 1)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ha_nonneg : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hk1.le
  have hab : a < b := by
    dsimp only [a, b]
    exact div_lt_div_of_pos_right (by linarith) hk1
  have hba : b - a = 1 / ((k : ℝ) + 1) := by
    dsimp only [a, b]
    ring
  have hp1 : (0 : ℝ) < p + 1 := by linarith
  let F : ℝ → ℝ := fun u ↦ u ^ (p + 1) / (p + 1)
  have hF_deriv : ∀ x ∈ Ioo a b, HasDerivAt F (x ^ p) x := by
    intro x _
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := p + 1) (Or.inr (by linarith))).div_const
      (p + 1)
    have hsimp : (p + 1) * x ^ (p + 1 - 1) / (p + 1) = x ^ p := by
      have hp1_ne : p + 1 ≠ 0 := hp1.ne'
      have hsub : p + 1 - 1 = p := by ring
      rw [hsub]
      field_simp
    rw [← hsimp]
    exact hd
  have hF_cont : ContinuousOn F (Icc a b) :=
    ((Real.continuous_rpow_const (by linarith)).div_const (p + 1)).continuousOn
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ x ^ p) hab hF_cont hF_deriv
  have hdiff : F b - F a = c ^ p / ((k : ℝ) + 1) := by
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne'), hba] at hc_eq
    linarith [show c ^ p * (1 / ((k : ℝ) + 1)) = c ^ p / ((k : ℝ) + 1) by ring]
  have hlow : a ^ p ≤ c ^ p := Real.rpow_le_rpow ha_nonneg hc_mem.1.le hp
  have hhigh : c ^ p ≤ b ^ p := Real.rpow_le_rpow (ha_nonneg.trans hc_mem.1.le) hc_mem.2.le hp
  refine ⟨?_, ?_⟩
  · change a ^ p / ((k : ℝ) + 1) ≤ F b - F a
    rw [hdiff]
    exact div_le_div_of_nonneg_right hlow hk1.le
  · change F b - F a ≤ b ^ p / ((k : ℝ) + 1)
    rw [hdiff]
    exact div_le_div_of_nonneg_right hhigh hk1.le

private theorem abs_monoRiemannSum_sub_le {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 0 ≤ p) :
    |monoRiemannSum k p - 1 / (p + 1)| ≤ 1 / ((k : ℝ) + 1) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hp1 : (0 : ℝ) < p + 1 := by linarith
  let F : ℝ → ℝ := fun u ↦ u ^ (p + 1) / (p + 1)
  have htele :
      (∑ i : Fin (k + 1), (F (((i : ℝ) + 1) / ((k : ℝ) + 1)) - F ((i : ℝ) / ((k : ℝ) + 1)))) =
        1 / (p + 1) := by
    have haux : ∀ m : ℕ,
        (∑ i : Fin m, (F (((i : ℝ) + 1) / ((k : ℝ) + 1)) - F ((i : ℝ) / ((k : ℝ) + 1)))) =
          F ((m : ℝ) / ((k : ℝ) + 1)) - F 0 := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
        rw [ih]
        ring
    rw [haux (k + 1)]
    have hdiv1 : ((k + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) = 1 := by
      push_cast
      exact div_self hk1.ne'
    rw [hdiv1]
    simp [F, Real.zero_rpow hp1.ne']
  have hlow_sum :
      (∑ i : Fin (k + 1), (((i : ℝ) / ((k : ℝ) + 1)) ^ p) / ((k : ℝ) + 1)) ≤ 1 / (p + 1) := by
    rw [← htele]
    exact Finset.sum_le_sum fun i _ ↦ (subinterval_rpow_bounds k hp i).1
  have hhigh_sum :
      1 / (p + 1) ≤
        ∑ i : Fin (k + 1), ((((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) / ((k : ℝ) + 1) := by
    rw [← htele]
    exact Finset.sum_le_sum fun i _ ↦ (subinterval_rpow_bounds k hp i).2
  set S : ℝ := ∑ j : Fin k, (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ p
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (by positivity) p
  have hS_le_k : S ≤ (k : ℝ) := by
    have h1 := monoRiemannSum_le_one hk hp
    unfold monoRiemannSum at h1
    rw [inv_mul_eq_div, div_le_one hk0] at h1
    exact h1
  have hS_div_k1_le : S / ((k : ℝ) + 1) ≤ 1 / (p + 1) := by
    have hsplit :
        (∑ i : Fin (k + 1), (((i : ℝ) / ((k : ℝ) + 1)) ^ p) / ((k : ℝ) + 1)) =
          ((0 : ℝ) / ((k : ℝ) + 1)) ^ p / ((k : ℝ) + 1) + S / ((k : ℝ) + 1) := by
      rw [← Finset.sum_div, Fin.sum_univ_succ]
      simp only [Fin.val_zero, CharP.cast_eq_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
        add_div, S]
    have h0_nonneg : 0 ≤ ((0 : ℝ) / ((k : ℝ) + 1)) ^ p / ((k : ℝ) + 1) :=
      div_nonneg (Real.rpow_nonneg (by positivity) p) hk1.le
    linarith
  have hle_S1_div_k1 : 1 / (p + 1) ≤ (S + 1) / ((k : ℝ) + 1) := by
    have hsplit :
        (∑ i : Fin (k + 1), ((((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) / ((k : ℝ) + 1)) =
          (S + 1) / ((k : ℝ) + 1) := by
      rw [← Finset.sum_div, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 : (((k : ℝ) + 1) / ((k : ℝ) + 1)) ^ p = 1 := by
        rw [div_self hk1.ne', Real.one_rpow]
      rw [h1]
    linarith
  have hmono_eq : monoRiemannSum k p = S / (k : ℝ) := by
    unfold monoRiemannSum
    rw [inv_mul_eq_div]
  rw [hmono_eq, abs_le]
  refine ⟨?_, ?_⟩
  · have hstep : 1 / (p + 1) - S / (k : ℝ) ≤ (S + 1) / ((k : ℝ) + 1) - S / (k : ℝ) := by linarith
    have hdiff_eq :
        (S + 1) / ((k : ℝ) + 1) - S / (k : ℝ) = ((k : ℝ) - S) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk0.ne'
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1.ne'
      field_simp
      ring
    have hub : ((k : ℝ) - S) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) hk1]
      nlinarith
    linarith
  · have hstep : S / (k : ℝ) - 1 / (p + 1) ≤ S / (k : ℝ) - S / ((k : ℝ) + 1) := by linarith
    have hdiff_eq :
        S / (k : ℝ) - S / ((k : ℝ) + 1) = S / ((k : ℝ) * ((k : ℝ) + 1)) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk0.ne'
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1.ne'
      field_simp
      ring
    have hub : S / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) hk1]
      nlinarith
    linarith

private theorem tendsto_monoRiemannSum_zero :
    Tendsto (fun k ↦ monoRiemannSum k 0) atTop (𝓝 1) := by
  have hinv_k1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hinv_k1
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  rw [Real.norm_eq_abs]
  simpa using abs_monoRiemannSum_sub_le (by omega) le_rfl

private theorem tendsto_monoRiemannSum {p : ℝ} (hp : 0 < p) {pseq : ℕ → ℝ}
    (hpseq : Tendsto pseq atTop (𝓝 p)) :
    Tendsto (fun k ↦ monoRiemannSum k (pseq k)) atTop (𝓝 (1 / (p + 1))) := by
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have hlim_seq : Tendsto (fun k ↦ 1 / (pseq k + 1)) atTop (𝓝 (1 / (p + 1))) :=
    tendsto_const_nhds.div (hpseq.add tendsto_const_nhds) hp1_ne
  have hinv_k1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiff : Tendsto (fun k ↦ monoRiemannSum k (pseq k) - 1 / (pseq k + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ hinv_k1
    filter_upwards [eventually_ge_atTop (1 : ℕ), hpseq.eventually (Ici_mem_nhds hp)] with
      k hk hpk
    rw [norm_norm, Real.norm_eq_abs]
    exact abs_monoRiemannSum_sub_le (Nat.succ_le_iff.mp hk) hpk
  simpa using hdiff.add hlim_seq

/-! ### Exact Decomposition of Design Moments and Uniform Error Bounds -/

private theorem k_mul_normWlsWeight_sq_eq {k : ℕ} (hk : 0 < k) (j : Fin k) :
    (k : ℝ) * normWlsWeight k j ^ 2 = 4 * (k : ℝ)⁻¹ * (1 - ((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2 := by
  rw [normWlsWeight_eq hk j]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem wlsS1_eq_monoRiemannSum {k : ℕ} (hk : 0 < k) (r : ℝ) :
    wlsS1 k r = 2 * (monoRiemannSum k (-r) - monoRiemannSum k (1 - r)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [wlsS1_def]
  unfold monoRiemannSum
  rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc 2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set u : ℝ := ((j : ℝ) + 1) / ((k : ℝ) + 1)
  have hu : 0 < u := by dsimp only [u]; positivity
  have hW : normWlsWeight k j = 2 * (k : ℝ)⁻¹ * (1 - u) := by
    rw [normWlsWeight_eq hk j]
    dsimp only [u]
    rw [one_sub_div hk1]
    field_simp
    ring
  have hC : wlsCovariate k r j = u ^ (-r) := by rw [wlsCovariate_def]
  have hu1 : u ^ (1 - r) = u * u ^ (-r) := by
    have h1r : 1 - r = 1 + (-r) := by ring
    rw [h1r, Real.rpow_add hu, Real.rpow_one]
  rw [hW, hC, hu1]
  ring

private theorem wlsS2_eq_wlsS1 (k : ℕ) (r : ℝ) :
    wlsS2 k r = wlsS1 k (2 * r) - wlsS1 k r ^ 2 := by
  rw [wlsS2_def, wlsS1_def (ρ := 2 * r)]
  refine congrArg (· - wlsS1 k r ^ 2) (Finset.sum_congr rfl fun j _ ↦ ?_)
  set u : ℝ := ((j : ℝ) + 1) / ((k : ℝ) + 1)
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  rw [wlsCovariate_def, wlsCovariate_def]
  change normWlsWeight k j * (u ^ (-r)) ^ 2 = normWlsWeight k j * u ^ (-(2 * r))
  rw [← Real.rpow_two, ← Real.rpow_mul hu, show -r * 2 = -(2 * r) by ring]

private theorem k_mul_wlsDotS_eq {k : ℕ} (hk : 0 < k) (r : ℝ) :
    (k : ℝ) * wlsDotS k r =
      4 * (wlsS1 k r * (monoRiemannSum k 0 - 2 * monoRiemannSum k 1 + monoRiemannSum k 2) -
        (monoRiemannSum k (-r) - 2 * monoRiemannSum k (1 - r) + monoRiemannSum k (2 - r))) := by
  rw [wlsDotS_def]
  unfold monoRiemannSum
  have hterm : ∀ j : Fin k,
      (k : ℝ) * (normWlsWeight k j ^ 2 * (wlsS1 k r - wlsCovariate k r j)) =
        4 * (k : ℝ)⁻¹ *
          (wlsS1 k r *
              ((((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (0 : ℝ) -
                2 * (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (1 : ℝ) +
                (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 : ℝ)) -
            ((((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (-r) -
              2 * (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (1 - r) +
              (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 - r))) := by
    intro j
    set u : ℝ := ((j : ℝ) + 1) / ((k : ℝ) + 1)
    have hu : 0 < u := by dsimp only [u]; positivity
    have hu1r : u ^ (1 - r) = u * u ^ (-r) := by
      have : 1 - r = 1 + (-r) := by ring
      rw [this, Real.rpow_add hu, Real.rpow_one]
    have hu2r : u ^ (2 - r) = u ^ 2 * u ^ (-r) := by
      have : 2 - r = 2 + (-r) := by ring
      rw [this, Real.rpow_add hu, Real.rpow_two]
    rw [← mul_assoc, k_mul_normWlsWeight_sq_eq hk j, wlsCovariate_def]
    change 4 * (k : ℝ)⁻¹ * (1 - u) ^ 2 * (wlsS1 k r - u ^ (-r)) = _
    rw [Real.rpow_zero, Real.rpow_one, Real.rpow_two, hu1r, hu2r]
    ring
  rw [Finset.mul_sum]
  simp_rw [hterm, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem k_mul_wlsDDotS_eq {k : ℕ} (hk : 0 < k) (r : ℝ) :
    (k : ℝ) * wlsDDotS k r =
      4 * (wlsS1 k r ^ 2 * (monoRiemannSum k 0 - 2 * monoRiemannSum k 1 + monoRiemannSum k 2) -
        2 * wlsS1 k r *
          (monoRiemannSum k (-r) - 2 * monoRiemannSum k (1 - r) + monoRiemannSum k (2 - r)) +
        (monoRiemannSum k (-2 * r) - 2 * monoRiemannSum k (1 - 2 * r) +
          monoRiemannSum k (2 - 2 * r))) := by
  rw [wlsDDotS_def]
  unfold monoRiemannSum
  have hterm : ∀ j : Fin k,
      (k : ℝ) * (normWlsWeight k j ^ 2 * (wlsS1 k r - wlsCovariate k r j) ^ 2) =
        4 * (k : ℝ)⁻¹ *
          (wlsS1 k r ^ 2 *
              ((((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (0 : ℝ) -
                2 * (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (1 : ℝ) +
                (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 : ℝ)) -
            2 * wlsS1 k r *
              ((((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (-r) -
                2 * (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (1 - r) +
                (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 - r)) +
            ((((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (-2 * r) -
              2 * (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (1 - 2 * r) +
              (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 - 2 * r))) := by
    intro j
    set u : ℝ := ((j : ℝ) + 1) / ((k : ℝ) + 1)
    have hu : 0 < u := by dsimp only [u]; positivity
    have hu1r : u ^ (1 - r) = u * u ^ (-r) := by
      have : 1 - r = 1 + (-r) := by ring
      rw [this, Real.rpow_add hu, Real.rpow_one]
    have hu2r : u ^ (2 - r) = u ^ 2 * u ^ (-r) := by
      have : 2 - r = 2 + (-r) := by ring
      rw [this, Real.rpow_add hu, Real.rpow_two]
    have hu2r0 : u ^ (-2 * r) = (u ^ (-r)) ^ 2 := by
      rw [show -2 * r = (-r) * 2 by ring, Real.rpow_mul hu.le, Real.rpow_two]
    have hu1_2r : u ^ (1 - 2 * r) = u * (u ^ (-r)) ^ 2 := by
      have : 1 - 2 * r = 1 + (-2 * r) := by ring
      rw [this, Real.rpow_add hu, Real.rpow_one, hu2r0]
    have hu2_2r : u ^ (2 - 2 * r) = u ^ 2 * (u ^ (-r)) ^ 2 := by
      have : 2 - 2 * r = 2 + (-2 * r) := by ring
      rw [this, Real.rpow_add hu, Real.rpow_two, hu2r0]
    rw [← mul_assoc, k_mul_normWlsWeight_sq_eq hk j, wlsCovariate_def]
    change 4 * (k : ℝ)⁻¹ * (1 - u) ^ 2 * (wlsS1 k r - u ^ (-r)) ^ 2 = _
    rw [Real.rpow_zero, Real.rpow_one, Real.rpow_two, hu1r, hu2r, hu2r0, hu1_2r, hu2_2r]
    ring
  rw [Finset.mul_sum]
  simp_rw [hterm, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem abs_wlsS1_sub_wlsS1Lim_le {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : r ≤ 0) :
    |wlsS1 k r - wlsS1Lim r| ≤ 6 / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1r : 1 - r ≠ 0 := by linarith
  have h2r : 2 - r ≠ 0 := by linarith
  have h1r' : -r + 1 ≠ 0 := by linarith
  have h2r' : 1 - r + 1 ≠ 0 := by linarith
  have hlim_eq : wlsS1Lim r = 2 * (1 / (-r + 1) - 1 / (1 - r + 1)) := by
    rw [wlsS1Lim_def]
    field_simp
    ring
  rw [wlsS1_eq_monoRiemannSum hk r, hlim_eq]
  set A : ℝ := monoRiemannSum k (-r) - monoRiemannSum k (1 - r)
  set B : ℝ := 1 / (-r + 1) - 1 / (1 - r + 1)
  have hAB : |A - B| ≤ 2 / ((k : ℝ) + 1) := by
    have h1 := abs_monoRiemannSum_sub_le hk (p := -r) (by linarith)
    have h2 := abs_monoRiemannSum_sub_le hk (p := 1 - r) (by linarith)
    have htri : |A - B| ≤ |monoRiemannSum k (-r) - 1 / (-r + 1)| +
        |monoRiemannSum k (1 - r) - 1 / (1 - r + 1)| := by
      have : A - B = (monoRiemannSum k (-r) - 1 / (-r + 1)) -
          (monoRiemannSum k (1 - r) - 1 / (1 - r + 1)) := by ring
      rw [this]
      exact abs_sub _ _
    linarith [show 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) by ring]
  calc
    |2 * A - 2 * B| = 2 * |A - B| := by
      rw [← mul_sub, abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (2 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hAB two_pos.le
    _ ≤ 6 / ((k : ℝ) + 1) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hk1.le

private theorem abs_wlsS2_sub_wlsS2Lim_le {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : r ≤ 0) :
    |wlsS2 k r - wlsS2Lim r| ≤ 24 / ((k : ℝ) + 1) := by
  have h1 : 1 - r ≠ 0 := by linarith
  have h2 : 2 - r ≠ 0 := by linarith
  have h12 : 1 - 2 * r ≠ 0 := by linarith
  have hlim_eq : wlsS2Lim r = wlsS1Lim (2 * r) - wlsS1Lim r ^ 2 := by
    rw [wlsS2Lim_def, wlsS1Lim_def, wlsS1Lim_def, show 2 - 2 * r = 2 * (1 - r) by ring, div_pow,
      div_sub_div _ _ (mul_ne_zero h12 (mul_ne_zero two_ne_zero h1))
        (pow_ne_zero 2 (mul_ne_zero h1 h2))]
    have hnum :
        2 * ((1 - r) * (2 - r)) ^ 2 - (1 - 2 * r) * (2 * (1 - r)) * 2 ^ 2 =
          2 * (1 - r) * (r ^ 2 * (5 - r)) := by ring
    have hden :
        (1 - 2 * r) * (2 * (1 - r)) * ((1 - r) * (2 - r)) ^ 2 =
          2 * (1 - r) * ((1 - 2 * r) * (1 - r) ^ 2 * (2 - r) ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero h1)]
  rw [wlsS2_eq_wlsS1 k r, hlim_eq]
  have h2r : |wlsS1 k (2 * r) - wlsS1Lim (2 * r)| ≤ 6 / ((k : ℝ) + 1) :=
    abs_wlsS1_sub_wlsS1Lim_le hk (by linarith)
  have hr1 : |wlsS1 k r - wlsS1Lim r| ≤ 6 / ((k : ℝ) + 1) :=
    abs_wlsS1_sub_wlsS1Lim_le hk hr
  have hs1_nonneg : 0 ≤ wlsS1 k r := wlsS1_nonneg hk r
  have hs1_le_one : wlsS1 k r ≤ 1 := wlsS1_le_one hk hr
  have h1_pos : 0 < 1 - r := by linarith
  have h2_pos : 0 < 2 - r := by linarith
  have hs1L_nonneg : 0 ≤ wlsS1Lim r := by rw [wlsS1Lim_def]; positivity
  have hs1L_le_two : wlsS1Lim r ≤ 2 := by
    rw [wlsS1Lim_def, div_le_iff₀ (by positivity)]
    nlinarith
  have hsq : |wlsS1 k r ^ 2 - wlsS1Lim r ^ 2| ≤ 18 / ((k : ℝ) + 1) := by
    have hfac : wlsS1 k r ^ 2 - wlsS1Lim r ^ 2 =
        (wlsS1 k r + wlsS1Lim r) * (wlsS1 k r - wlsS1Lim r) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by linarith)]
    linarith [show (wlsS1 k r + wlsS1Lim r) * |wlsS1 k r - wlsS1Lim r| ≤ 3 * (6 / ((k : ℝ) + 1)) by
      nlinarith [abs_nonneg (wlsS1 k r - wlsS1Lim r)],
      show 3 * (6 / ((k : ℝ) + 1)) = 18 / ((k : ℝ) + 1) by ring]
  have htri : |(wlsS1 k (2 * r) - wlsS1 k r ^ 2) - (wlsS1Lim (2 * r) - wlsS1Lim r ^ 2)| ≤
      |wlsS1 k (2 * r) - wlsS1Lim (2 * r)| + |wlsS1 k r ^ 2 - wlsS1Lim r ^ 2| := by
    have : (wlsS1 k (2 * r) - wlsS1 k r ^ 2) - (wlsS1Lim (2 * r) - wlsS1Lim r ^ 2) =
        (wlsS1 k (2 * r) - wlsS1Lim (2 * r)) - (wlsS1 k r ^ 2 - wlsS1Lim r ^ 2) := by ring
    rw [this]
    exact abs_sub _ _
  linarith [show 6 / ((k : ℝ) + 1) + 18 / ((k : ℝ) + 1) = 24 / ((k : ℝ) + 1) by ring]

private theorem abs_wlsDotS_le {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : r ≤ 0) :
    |wlsDotS k r| ≤ 2 / (k : ℝ) := by
  rw [wlsDotS_def]
  calc
    |∑ j : Fin k, normWlsWeight k j ^ 2 * (wlsS1 k r - wlsCovariate k r j)|
        ≤ ∑ j : Fin k, |normWlsWeight k j ^ 2 * (wlsS1 k r - wlsCovariate k r j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, normWlsWeight k j * (2 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg _), sq]
          have hw_pos : 0 ≤ normWlsWeight k j := (normWlsWeight_pos hk j).le
          have hw_ub : normWlsWeight k j ≤ 2 / (k : ℝ) := normWlsWeight_le_two_div hk j
          have hc_pos : 0 ≤ wlsCovariate k r j := (wlsCovariate_pos k r j).le
          have hc_ub : wlsCovariate k r j ≤ 1 := wlsCovariate_le_one hr j
          have hs_pos : 0 ≤ wlsS1 k r := wlsS1_nonneg hk r
          have hs_ub : wlsS1 k r ≤ 1 := wlsS1_le_one hk hr
          have hdiff : |wlsS1 k r - wlsCovariate k r j| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith
          nlinarith [abs_nonneg (wlsS1 k r - wlsCovariate k r j)]
    _ = 2 / (k : ℝ) := by
          rw [← Finset.sum_mul, sum_normWlsWeight hk, one_mul]

private theorem abs_wlsDDotS_le {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : r ≤ 0) :
    |wlsDDotS k r| ≤ 2 / (k : ℝ) := by
  rw [wlsDDotS_def]
  have hnonneg : 0 ≤ ∑ j : Fin k, normWlsWeight k j ^ 2 * (wlsS1 k r - wlsCovariate k r j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [abs_of_nonneg hnonneg]
  calc
    (∑ j : Fin k, normWlsWeight k j ^ 2 * (wlsS1 k r - wlsCovariate k r j) ^ 2)
        ≤ ∑ j : Fin k, normWlsWeight k j * (2 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [sq]
          have hw_pos : 0 ≤ normWlsWeight k j := (normWlsWeight_pos hk j).le
          have hw_ub : normWlsWeight k j ≤ 2 / (k : ℝ) := normWlsWeight_le_two_div hk j
          have hc_pos : 0 ≤ wlsCovariate k r j := (wlsCovariate_pos k r j).le
          have hc_ub : wlsCovariate k r j ≤ 1 := wlsCovariate_le_one hr j
          have hs_pos : 0 ≤ wlsS1 k r := wlsS1_nonneg hk r
          have hs_ub : wlsS1 k r ≤ 1 := wlsS1_le_one hk hr
          have hdiff_sq : (wlsS1 k r - wlsCovariate k r j) ^ 2 ≤ 1 := by nlinarith
          nlinarith
    _ = 2 / (k : ℝ) := by
          rw [← Finset.sum_mul, sum_normWlsWeight hk, one_mul]

/-! ### Lemma 1: Deterministic and In-Measure Consistency of Design Moments -/

private theorem exists_delta_of_uniform_bound {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : ℝ}
    (hρ : ρ < 0) (hG_cont : ContinuousAt G ρ)
    (hunif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ r : ℝ, r ≤ 0 → |g k r - G r| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ r : ℝ, |r - ρ| < δ → |g k r - G ρ| < ε := by
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hG_cont (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (-ρ / 2), lt_min hδ₁_pos (by linarith), ?_⟩
  filter_upwards [hunif (ε / 2) (half_pos hε)] with k hk r hr
  have hr_δ₁ : dist r ρ < δ₁ := by
    rw [Real.dist_eq]
    exact lt_of_lt_of_le hr (min_le_left _ _)
  have hr_neg : r ≤ 0 := by
    have hr_half : |r - ρ| < -ρ / 2 := lt_of_lt_of_le hr (min_le_right _ _)
    rw [abs_lt] at hr_half
    linarith
  have h1 : |g k r - G r| < ε / 2 := hk r hr_neg
  have h2 : |G r - G ρ| < ε / 2 := by simpa [Real.dist_eq] using hδ₁ hr_δ₁
  have htri : |g k r - G ρ| ≤ |g k r - G r| + |G r - G ρ| := abs_sub_le _ _ _
  linarith

private theorem tendsto_of_exists_delta {g : ℕ → ℝ → ℝ} {L ρ : ℝ}
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ r : ℝ, |r - ρ| < δ → |g k r - L| < ε)
    {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ)) :
    Tendsto (fun k ↦ g k (ρhat k)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hk_ev⟩ := hmod ε hε
  have hball : ∀ᶠ k in atTop, |ρhat k - ρ| < δ := by
    simpa [Real.dist_eq] using hρhat.eventually (Metric.ball_mem_nhds ρ hδ_pos)
  rw [eventually_atTop] at hk_ev hball
  obtain ⟨K₁, hK₁⟩ := hk_ev
  obtain ⟨K₂, hK₂⟩ := hball
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  exact hK₁ k (le_of_max_le_left hk) (ρhat k) (hK₂ k (le_of_max_le_right hk))

private theorem tendstoInMeasure_of_exists_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℕ → ℝ → ℝ} {L ρ : ℝ}
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ r : ℝ, |r - ρ| < δ → |g k r - L| < ε)
    {ρhat : ℕ → Ω → ℝ} (hρhat : TendstoInMeasure P ρhat atTop (fun _ ↦ ρ)) :
    TendstoInMeasure P (fun k ω ↦ g k (ρhat k ω)) atTop (fun _ ↦ L) := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm] at hρhat ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hk_ev⟩ := hmod ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hρhat δ hδ_pos) ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦ by positivity
  · filter_upwards [hk_ev] with k hk
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    by_contra! hlt
    exact not_lt_of_ge hω (hk (ρhat k ω) hlt)

private theorem wlsS1_modulus {ρ : ℝ} (hρ : ρ < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ r : ℝ, |r - ρ| < δ → |wlsS1 k r - wlsS1Lim ρ| < ε := by
  refine exists_delta_of_uniform_bound hρ ?_ ?_
  · have hfn : wlsS1Lim = fun x ↦ 2 / ((1 - x) * (2 - x)) := funext wlsS1Lim_def
    rw [hfn]
    have h1 : 1 - ρ ≠ 0 := by linarith
    have h2 : 2 - ρ ≠ 0 := by linarith
    exact continuousAt_const.div
      ((continuousAt_const.sub continuousAt_id).mul (continuousAt_const.sub continuousAt_id))
      (mul_ne_zero h1 h2)
  · intro ε hε
    have hlim : Tendsto (fun k : ℕ ↦ (6 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (6 : ℝ)
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually (Iio_mem_nhds hε)] with
      k hk hkε r hr
    exact lt_of_le_of_lt (abs_wlsS1_sub_wlsS1Lim_le (by omega) hr) hkε

private theorem wlsS2_modulus {ρ : ℝ} (hρ : ρ < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ r : ℝ, |r - ρ| < δ → |wlsS2 k r - wlsS2Lim ρ| < ε := by
  refine exists_delta_of_uniform_bound hρ ?_ ?_
  · have hfn : wlsS2Lim = fun x ↦ x ^ 2 * (5 - x) / ((1 - 2 * x) * (1 - x) ^ 2 * (2 - x) ^ 2) :=
      funext wlsS2Lim_def
    rw [hfn]
    have h0 : ρ ≠ 0 := hρ.ne
    have h1 : 1 - ρ ≠ 0 := by linarith
    have h2 : 2 - ρ ≠ 0 := by linarith
    have h5 : 5 - ρ ≠ 0 := by linarith
    have h12 : 1 - 2 * ρ ≠ 0 := by linarith
    have hden : (1 - 2 * ρ) * (1 - ρ) ^ 2 * (2 - ρ) ^ 2 ≠ 0 := by positivity
    refine ContinuousAt.div ?_ ?_ hden
    · exact (continuousAt_id.pow 2).mul (continuousAt_const.sub continuousAt_id)
    · exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
        ((continuousAt_const.sub continuousAt_id).pow 2)).mul
        ((continuousAt_const.sub continuousAt_id).pow 2)
  · intro ε hε
    have hlim : Tendsto (fun k : ℕ ↦ (24 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (24 : ℝ)
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds hε)] with k hk hkε r hr
    exact lt_of_le_of_lt (abs_wlsS2_sub_wlsS2Lim_le (by omega) hr) hkε

private theorem wlsDotS_modulus {ρ : ℝ} (hρ : ρ < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ r : ℝ, |r - ρ| < δ → |wlsDotS k r - 0| < ε := by
  refine exists_delta_of_uniform_bound hρ continuousAt_const ?_
  intro ε hε
  have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds hε)] with k hk hkε r hr
  rw [sub_zero]
  exact lt_of_le_of_lt (abs_wlsDotS_le (by omega) hr) hkε

private theorem wlsDDotS_modulus {ρ : ℝ} (hρ : ρ < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ r : ℝ, |r - ρ| < δ → |wlsDDotS k r - 0| < ε := by
  refine exists_delta_of_uniform_bound hρ continuousAt_const ?_
  intro ε hε
  have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds hε)] with k hk hkε r hr
  rw [sub_zero]
  exact lt_of_le_of_lt (abs_wlsDDotS_le (by omega) hr) hkε

/-- **Lemma 1 (i)** (``): for $\rho < 0$ and any sequence $\hat{\rho}_k \to \rho$,
$S_1(k, \hat{\rho}_k) \to 2 / ((1 - \rho)(2 - \rho))$ as $k \to \infty$. -/
theorem tendsto_wlsS1 {ρ : ℝ} (hρ : ρ < 0) {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ)) :
    Tendsto (fun k ↦ wlsS1 k (ρhat k)) atTop (𝓝 (wlsS1Lim ρ)) :=
  tendsto_of_exists_delta (wlsS1_modulus hρ) hρhat

/-- **Lemma 1 (ii)** (``): for $\rho < 0$ and any sequence $\hat{\rho}_k \to \rho$,
$S_2(k, \hat{\rho}_k) \to \rho^2 (5 - \rho) / ((1 - 2\rho)(1 - \rho)^2(2 - \rho)^2)$ as
$k \to \infty$. -/
theorem tendsto_wlsS2 {ρ : ℝ} (hρ : ρ < 0) {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ)) :
    Tendsto (fun k ↦ wlsS2 k (ρhat k)) atTop (𝓝 (wlsS2Lim ρ)) :=
  tendsto_of_exists_delta (wlsS2_modulus hρ) hρhat

/-- **Lemma 1 (iii)** (``): for $\rho < 0$ and any sequence $\hat{\rho}_k \to \rho$,
$\dot{S}(k, \hat{\rho}_k) \to 0$ as $k \to \infty$. -/
theorem tendsto_wlsDotS {ρ : ℝ} (hρ : ρ < 0) {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ)) :
    Tendsto (fun k ↦ wlsDotS k (ρhat k)) atTop (𝓝 0) :=
  tendsto_of_exists_delta (wlsDotS_modulus hρ) hρhat

/-- **Lemma 1 (iv)** (``): for $\rho < 0$ and any sequence $\hat{\rho}_k \to \rho$,
$\ddot{S}(k, \hat{\rho}_k) \to 0$ as $k \to \infty$. -/
theorem tendsto_wlsDDotS {ρ : ℝ} (hρ : ρ < 0) {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ)) :
    Tendsto (fun k ↦ wlsDDotS k (ρhat k)) atTop (𝓝 0) :=
  tendsto_of_exists_delta (wlsDDotS_modulus hρ) hρhat

/-- **Lemma 1 (i), in-measure version**: if $\hat{\rho}_k \to_P \rho < 0$, then
$S_1(k, \hat{\rho}_k) \to_P 2 / ((1 - \rho)(2 - \rho))$. -/
theorem tendstoInMeasure_wlsS1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ρ : ℝ}
    (hρ : ρ < 0) {ρhat : ℕ → Ω → ℝ} (hρhat : TendstoInMeasure P ρhat atTop (fun _ ↦ ρ)) :
    TendstoInMeasure P (fun k ω ↦ wlsS1 k (ρhat k ω)) atTop (fun _ ↦ wlsS1Lim ρ) :=
  tendstoInMeasure_of_exists_delta (wlsS1_modulus hρ) hρhat

/-- **Lemma 1 (ii), in-measure version**: if $\hat{\rho}_k \to_P \rho < 0$, then
$S_2(k, \hat{\rho}_k) \to_P \rho^2 (5 - \rho) / ((1 - 2\rho)(1 - \rho)^2(2 - \rho)^2)$. -/
theorem tendstoInMeasure_wlsS2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ρ : ℝ}
    (hρ : ρ < 0) {ρhat : ℕ → Ω → ℝ} (hρhat : TendstoInMeasure P ρhat atTop (fun _ ↦ ρ)) :
    TendstoInMeasure P (fun k ω ↦ wlsS2 k (ρhat k ω)) atTop (fun _ ↦ wlsS2Lim ρ) :=
  tendstoInMeasure_of_exists_delta (wlsS2_modulus hρ) hρhat

/-- **Lemma 1 (iii), in-measure version**: if $\hat{\rho}_k \to_P \rho < 0$, then
$\dot{S}(k, \hat{\rho}_k) \to_P 0$. -/
theorem tendstoInMeasure_wlsDotS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ρ : ℝ}
    (hρ : ρ < 0) {ρhat : ℕ → Ω → ℝ} (hρhat : TendstoInMeasure P ρhat atTop (fun _ ↦ ρ)) :
    TendstoInMeasure P (fun k ω ↦ wlsDotS k (ρhat k ω)) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_of_exists_delta (wlsDotS_modulus hρ) hρhat

/-- **Lemma 1 (iv), in-measure version**: if $\hat{\rho}_k \to_P \rho < 0$, then
$\ddot{S}(k, \hat{\rho}_k) \to_P 0$. -/
theorem tendstoInMeasure_wlsDDotS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ρ : ℝ}
    (hρ : ρ < 0) {ρhat : ℕ → Ω → ℝ} (hρhat : TendstoInMeasure P ρhat atTop (fun _ ↦ ρ)) :
    TendstoInMeasure P (fun k ω ↦ wlsDDotS k (ρhat k ω)) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_of_exists_delta (wlsDDotS_modulus hρ) hρhat

/-! ### Sharp Repair of Lemma 2: Uniform $O(1/k)$ Bound on Slope Weights -/

/-- **Sharp repair of Lemma 2** (``): for $\rho < 0$, there exists $C > 0$ such that
for all sufficiently large $k$ and all $j \in \mathrm{Fin}\,k$,
$|\mathscr{M}_k(C_{j+1})| \le C / k$. -/
theorem wlsSlopeWeight_isBigO_inv {ρ : ℝ} (hρ : ρ < 0) :
    ∃ C > 0, ∀ᶠ k in atTop, ∀ j : Fin k, |wlsSlopeWeight k ρ j| ≤ C / (k : ℝ) := by
  have hs2_lim_pos : 0 < wlsS2Lim ρ := wlsS2Lim_pos hρ
  refine ⟨4 / wlsS2Lim ρ, by positivity, ?_⟩
  have hs2_tendsto : Tendsto (fun k ↦ wlsS2 k ρ) atTop (𝓝 (wlsS2Lim ρ)) :=
    tendsto_wlsS2 hρ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 2,
    hs2_tendsto.eventually (Ici_mem_nhds (half_lt_self hs2_lim_pos))] with k hk hs2_lb j
  have hk1 : 0 < k := by omega
  have hs2_pos : 0 < wlsS2 k ρ := lt_of_lt_of_le (half_pos hs2_lim_pos) hs2_lb
  rw [wlsSlopeWeight_def, abs_div, abs_mul, abs_of_pos (normWlsWeight_pos hk1 j),
    abs_of_pos hs2_pos]
  have hw_ub : normWlsWeight k j ≤ 2 / (k : ℝ) := normWlsWeight_le_two_div hk1 j
  have hc_pos : 0 ≤ wlsCovariate k ρ j := (wlsCovariate_pos k ρ j).le
  have hc_ub : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
  have hs1_pos : 0 ≤ wlsS1 k ρ := wlsS1_nonneg hk1 ρ
  have hs1_ub : wlsS1 k ρ ≤ 1 := wlsS1_le_one hk1 hρ.le
  have hdiff : |wlsCovariate k ρ j - wlsS1 k ρ| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hnum : normWlsWeight k j * |wlsCovariate k ρ j - wlsS1 k ρ| ≤ 2 / (k : ℝ) := by
    nlinarith [normWlsWeight_pos hk1 j, abs_nonneg (wlsCovariate k ρ j - wlsS1 k ρ)]
  calc
    normWlsWeight k j * |wlsCovariate k ρ j - wlsS1 k ρ| / wlsS2 k ρ
        ≤ (2 / (k : ℝ)) / (wlsS2Lim ρ / 2) :=
          div_le_div₀ (by positivity) hnum (half_pos hs2_lim_pos) hs2_lb
    _ = (4 / wlsS2Lim ρ) / (k : ℝ) := by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk1.ne'
          have hs2L_ne : wlsS2Lim ρ ≠ 0 := hs2_lim_pos.ne'
          field_simp
          ring

/-! ### Exact $k$-Scaled Limits for Theorem 1 -/

private theorem tendsto_monoRiemannSum_const {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun k ↦ monoRiemannSum k p) atTop (𝓝 (1 / (p + 1))) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simpa using tendsto_monoRiemannSum_zero
  · exact tendsto_monoRiemannSum hp_pos tendsto_const_nhds

private theorem tendsto_squaredWeightMoment_zero :
    Tendsto (fun k ↦ monoRiemannSum k 0 - 2 * monoRiemannSum k 1 + monoRiemannSum k 2)
      atTop (𝓝 (1 / 3)) := by
  have h0 := tendsto_monoRiemannSum_const (p := 0) le_rfl
  have h1 := tendsto_monoRiemannSum_const (p := 1) zero_le_one
  have h2 := tendsto_monoRiemannSum_const (p := 2) zero_le_two
  convert (h0.sub (h1.const_mul 2)).add h2 using 1
  norm_num

private theorem tendsto_squaredWeightMoment_rpow {r : ℝ} (hr : r ≤ 0) :
    Tendsto (fun k ↦ monoRiemannSum k (-r) - 2 * monoRiemannSum k (1 - r) +
        monoRiemannSum k (2 - r))
      atTop (𝓝 (2 / ((1 - r) * (2 - r) * (3 - r)))) := by
  have h0 := tendsto_monoRiemannSum_const (p := -r) (by linarith)
  have h1 := tendsto_monoRiemannSum_const (p := 1 - r) (by linarith)
  have h2 := tendsto_monoRiemannSum_const (p := 2 - r) (by linarith)
  convert (h0.sub (h1.const_mul 2)).add h2 using 1
  congr 1
  have hr1 : 1 - r ≠ 0 := by linarith
  have hr2 : 2 - r ≠ 0 := by linarith
  have hr3 : 3 - r ≠ 0 := by linarith
  have hr01 : -r + 1 ≠ 0 := by linarith
  have hr11 : 1 - r + 1 ≠ 0 := by linarith
  have hr21 : 2 - r + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Exact $k$-scaled limit of $\dot{S}(k, \rho)$ for $\rho < 0$:
$\lim_{k \to \infty} k \dot{S}(k, \rho) = -8\rho / (3(1 - \rho)(2 - \rho)(3 - \rho))$. -/
theorem tendsto_k_mul_wlsDotS {ρ : ℝ} (hρ : ρ < 0) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * wlsDotS k ρ) atTop (𝓝 (wlsDotSLim ρ)) := by
  have hs1 : Tendsto (fun k : ℕ ↦ wlsS1 k ρ) atTop (𝓝 (wlsS1Lim ρ)) :=
    tendsto_wlsS1 hρ tendsto_const_nhds
  have hm0 := tendsto_squaredWeightMoment_zero
  have hmr := tendsto_squaredWeightMoment_rpow hρ.le
  have hcomb := ((hs1.mul hm0).sub hmr).const_mul 4
  have hev :
      (fun k : ℕ ↦ 4 * (wlsS1 k ρ *
          (monoRiemannSum k 0 - 2 * monoRiemannSum k 1 + monoRiemannSum k 2) -
        (monoRiemannSum k (-ρ) - 2 * monoRiemannSum k (1 - ρ) +
          monoRiemannSum k (2 - ρ)))) =ᶠ[atTop]
      fun k : ℕ ↦ (k : ℝ) * wlsDotS k ρ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact (k_mul_wlsDotS_eq (by omega) ρ).symm
  rw [tendsto_congr' hev] at hcomb
  convert hcomb using 1
  congr 1
  rw [wlsDotSLim_def, wlsS1Lim_def]
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 2 - ρ ≠ 0 := by linarith
  have h3 : 3 - ρ ≠ 0 := by linarith
  field_simp
  ring

/-- Exact $k$-scaled limit of $\ddot{S}(k, \rho)$ for $\rho < 0$. -/
theorem tendsto_k_mul_wlsDDotS {ρ : ℝ} (hρ : ρ < 0) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * wlsDDotS k ρ) atTop (𝓝 (wlsDDotSLim ρ)) := by
  have hs1 : Tendsto (fun k : ℕ ↦ wlsS1 k ρ) atTop (𝓝 (wlsS1Lim ρ)) :=
    tendsto_wlsS1 hρ tendsto_const_nhds
  have hm0 := tendsto_squaredWeightMoment_zero
  have hmr := tendsto_squaredWeightMoment_rpow hρ.le
  have hm2r := tendsto_squaredWeightMoment_rpow (show 2 * ρ ≤ 0 by linarith)
  rw [show -(2 * ρ) = -2 * ρ by ring] at hm2r
  have hcomb := (((hs1.pow 2).mul hm0).sub ((hs1.const_mul 2).mul hmr)).add hm2r |>.const_mul 4
  have hev :
      (fun k : ℕ ↦ 4 * (wlsS1 k ρ ^ 2 *
          (monoRiemannSum k 0 - 2 * monoRiemannSum k 1 + monoRiemannSum k 2) -
        2 * wlsS1 k ρ *
          (monoRiemannSum k (-ρ) - 2 * monoRiemannSum k (1 - ρ) + monoRiemannSum k (2 - ρ)) +
        (monoRiemannSum k (-2 * ρ) - 2 * monoRiemannSum k (1 - 2 * ρ) +
          monoRiemannSum k (2 - 2 * ρ)))) =ᶠ[atTop]
      fun k : ℕ ↦ (k : ℝ) * wlsDDotS k ρ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact (k_mul_wlsDDotS_eq (by omega) ρ).symm
  rw [tendsto_congr' hev] at hcomb
  convert hcomb using 1
  congr 1
  rw [wlsDDotSLim_def, wlsS1Lim_def]
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 2 - ρ ≠ 0 := by linarith
  have h3 : 3 - ρ ≠ 0 := by linarith
  have h12 : 1 - 2 * ρ ≠ 0 := by linarith
  have h32 : 3 - 2 * ρ ≠ 0 := by linarith
  field_simp
  ring

private theorem tendsto_k_mul_sum_normWlsWeight_sq :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ∑ j : Fin k, normWlsWeight k j ^ 2) atTop (𝓝 (4 / 3)) := by
  have hev :
      (fun k : ℕ ↦ (2 * (2 * (k : ℝ) + 1)) / (3 * ((k : ℝ) + 1))) =ᶠ[atTop]
      fun k : ℕ ↦ (k : ℝ) * ∑ j : Fin k, normWlsWeight k j ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    rw [sum_normWlsWeight_sq (by omega)]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [← tendsto_congr' hev]
  have hrew :
      (fun k : ℕ ↦ (2 * (2 * (k : ℝ) + 1)) / (3 * ((k : ℝ) + 1))) =
        fun k : ℕ ↦ 4 / 3 - 2 / (3 * ((k : ℝ) + 1)) := by
    ext k
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hrew]
  have hinv : Tendsto (fun k : ℕ ↦ 2 / (3 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul ((2 : ℝ) / 3)
  simpa using tendsto_const_nhds.sub hinv

/-- Exact $k$-scaled limit of the sum of squared intercept weights for $\rho < 0$:
$\lim_{k \to \infty} k \sum_{j=0}^{k-1} \tilde{W}_{j+1}^2 (1 + (S_1^2 - S_1 C_{j+1}) / S_2)^2 =
\sigma_{wls}^2(\rho)$. -/
theorem tendsto_k_mul_sum_wlsInterceptWeight_sq {ρ : ℝ} (hρ : ρ < 0) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2)
      atTop (𝓝 (wlsAsympVar ρ)) := by
  have hs1 : Tendsto (fun k : ℕ ↦ wlsS1 k ρ) atTop (𝓝 (wlsS1Lim ρ)) :=
    tendsto_wlsS1 hρ tendsto_const_nhds
  have hs2 : Tendsto (fun k : ℕ ↦ wlsS2 k ρ) atTop (𝓝 (wlsS2Lim ρ)) :=
    tendsto_wlsS2 hρ tendsto_const_nhds
  have hdot : Tendsto (fun k : ℕ ↦ (k : ℝ) * wlsDotS k ρ) atTop (𝓝 (wlsDotSLim ρ)) :=
    tendsto_k_mul_wlsDotS hρ
  have hddot : Tendsto (fun k : ℕ ↦ (k : ℝ) * wlsDDotS k ρ) atTop (𝓝 (wlsDDotSLim ρ)) :=
    tendsto_k_mul_wlsDDotS hρ
  have hw2 := tendsto_k_mul_sum_normWlsWeight_sq
  have hs2_ne : wlsS2Lim ρ ≠ 0 := (wlsS2Lim_pos hρ).ne'
  have hterm1 : Tendsto (fun k : ℕ ↦ 2 * wlsS1 k ρ * ((k : ℝ) * wlsDotS k ρ) / wlsS2 k ρ)
      atTop (𝓝 (2 * wlsS1Lim ρ * wlsDotSLim ρ / wlsS2Lim ρ)) :=
    ((hs1.const_mul 2).mul hdot).div hs2 hs2_ne
  have hterm2 : Tendsto (fun k : ℕ ↦ wlsS1 k ρ ^ 2 * ((k : ℝ) * wlsDDotS k ρ) / wlsS2 k ρ ^ 2)
      atTop (𝓝 (wlsS1Lim ρ ^ 2 * wlsDDotSLim ρ / wlsS2Lim ρ ^ 2)) :=
    ((hs1.pow 2).mul hddot).div (hs2.pow 2) (pow_ne_zero 2 hs2_ne)
  have htot := (hw2.add hterm1).add hterm2
  have heq :
      (fun k : ℕ ↦ (k : ℝ) * ∑ j : Fin k, normWlsWeight k j ^ 2 +
        2 * wlsS1 k ρ * ((k : ℝ) * wlsDotS k ρ) / wlsS2 k ρ +
        wlsS1 k ρ ^ 2 * ((k : ℝ) * wlsDDotS k ρ) / wlsS2 k ρ ^ 2) =
      fun k : ℕ ↦ (k : ℝ) * ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 := by
    ext k
    rw [sum_wlsInterceptWeight_sq]
    ring
  rw [heq, ← wlsAsympVar_def] at htot
  exact htot

private theorem tendsto_k_mul_sum_normWlsWeight_sq_covariate_sub_sq {ρ : ℝ} (hρ : ρ < 0)
    {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ)) :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ) * ∑ j : Fin k,
        normWlsWeight k j ^ 2 * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2)
      atTop (𝓝 0) := by
  have hp1 : Tendsto (fun k : ℕ ↦ -2 * ρhat k) atTop (𝓝 (-2 * ρ)) :=
    hρhat.const_mul (-2)
  have hp2 : Tendsto (fun k : ℕ ↦ -(ρhat k + ρ)) atTop (𝓝 (-2 * ρ)) := by
    have hsum : Tendsto (fun k : ℕ ↦ -(ρhat k + ρ)) atTop (𝓝 (-(ρ + ρ))) :=
      (hρhat.add (tendsto_const_nhds (x := ρ))).neg
    rwa [show -(ρ + ρ) = -2 * ρ by ring] at hsum
  have hr1 := tendsto_monoRiemannSum (p := -2 * ρ) (by linarith) hp1
  have hr2 := tendsto_monoRiemannSum (p := -2 * ρ) (by linarith) hp2
  have hr3 := tendsto_monoRiemannSum_const (p := -2 * ρ) (by linarith)
  have hmean_diff :
      Tendsto (fun k : ℕ ↦ 4 * (monoRiemannSum k (-2 * ρhat k) -
        2 * monoRiemannSum k (-(ρhat k + ρ)) + monoRiemannSum k (-2 * ρ))) atTop (𝓝 0) := by
    have hcomb := ((hr1.sub (hr2.const_mul 2)).add hr3).const_mul 4
    rwa [show 4 * (1 / (-2 * ρ + 1) - 2 * (1 / (-2 * ρ + 1)) + 1 / (-2 * ρ + 1)) = 0 by ring] at
      hcomb
  refine squeeze_zero_norm' ?_ hmean_diff
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk1 : 0 < k := by omega
  have hnonneg :
      0 ≤ (k : ℝ) * ∑ j : Fin k,
        normWlsWeight k j ^ 2 * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg k)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  unfold monoRiemannSum
  have hmul2 :
      2 * ((k : ℝ)⁻¹ * ∑ j : Fin k, (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (-(ρhat k + ρ))) =
        (k : ℝ)⁻¹ * (∑ j : Fin k, 2 * (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (-(ρhat k + ρ))) := by
    rw [← mul_assoc 2, mul_comm 2, mul_assoc (k : ℝ)⁻¹, Finset.mul_sum]
  rw [hmul2, ← mul_sub (k : ℝ)⁻¹, ← mul_add (k : ℝ)⁻¹, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← mul_assoc 4, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set u : ℝ := ((j : ℝ) + 1) / ((k : ℝ) + 1)
  have hu : 0 < u := by dsimp only [u]; positivity
  have hW2 : (k : ℝ) * normWlsWeight k j ^ 2 ≤ 4 * (k : ℝ)⁻¹ := by
    have hw_pos : 0 ≤ normWlsWeight k j := (normWlsWeight_pos hk1 j).le
    have hw_ub : normWlsWeight k j ≤ 2 / (k : ℝ) := normWlsWeight_le_two_div hk1 j
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk1.ne'
    have hsq : normWlsWeight k j ^ 2 ≤ (2 / (k : ℝ)) ^ 2 := by nlinarith
    calc
      (k : ℝ) * normWlsWeight k j ^ 2 ≤ (k : ℝ) * (2 / (k : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k)
      _ = 4 * (k : ℝ)⁻¹ := by field_simp; norm_num
  have hc_sq :
      (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2 =
        u ^ (-2 * ρhat k) - 2 * u ^ (-(ρhat k + ρ)) + u ^ (-2 * ρ) := by
    rw [wlsCovariate_def, wlsCovariate_def]
    change (u ^ (-ρhat k) - u ^ (-ρ)) ^ 2 = _
    have ha : u ^ (-2 * ρhat k) = (u ^ (-ρhat k)) ^ 2 := by
      rw [show -2 * ρhat k = (-ρhat k) * 2 by ring, Real.rpow_mul hu.le, Real.rpow_two]
    have hb : u ^ (-2 * ρ) = (u ^ (-ρ)) ^ 2 := by
      rw [show -2 * ρ = (-ρ) * 2 by ring, Real.rpow_mul hu.le, Real.rpow_two]
    have hab : u ^ (-(ρhat k + ρ)) = u ^ (-ρhat k) * u ^ (-ρ) := by
      have : -(ρhat k + ρ) = (-ρhat k) + (-ρ) := by ring
      rw [this, Real.rpow_add hu]
    rw [ha, hb, hab]
    ring
  rw [← mul_assoc]
  calc
    ((k : ℝ) * normWlsWeight k j ^ 2) * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2
        ≤ (4 * (k : ℝ)⁻¹) * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2 :=
          mul_le_mul_of_nonneg_right hW2 (sq_nonneg _)
    _ = 4 * (k : ℝ)⁻¹ * (u ^ (-2 * ρhat k) - 2 * u ^ (-(ρhat k + ρ)) + u ^ (-2 * ρ)) := by
          rw [hc_sq]

/-- Stability of the $L^2$ intercept weight norm under consistent estimation
$\hat{\rho}_k \to \rho$:
$\lim_{k \to \infty} k \sum_{j=0}^{k-1} (w_{j+1}(\hat{\rho}_k) - w_{j+1}(\rho))^2 = 0$. -/
theorem tendsto_k_mul_sum_wlsInterceptWeight_sub_sq {ρ : ℝ} (hρ : ρ < 0) {ρhat : ℕ → ℝ}
    (hρhat : Tendsto ρhat atTop (𝓝 ρ)) :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ) * ∑ j : Fin k,
        (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) ^ 2)
      atTop (𝓝 0) := by
  let α : ℕ → ℝ → ℝ := fun k r ↦ wlsS1 k r ^ 2 / wlsS2 k r
  let β : ℕ → ℝ → ℝ := fun k r ↦ wlsS1 k r / wlsS2 k r
  have hs1_hat : Tendsto (fun k ↦ wlsS1 k (ρhat k)) atTop (𝓝 (wlsS1Lim ρ)) :=
    tendsto_wlsS1 hρ hρhat
  have hs2_hat : Tendsto (fun k ↦ wlsS2 k (ρhat k)) atTop (𝓝 (wlsS2Lim ρ)) :=
    tendsto_wlsS2 hρ hρhat
  have hs1_const : Tendsto (fun k ↦ wlsS1 k ρ) atTop (𝓝 (wlsS1Lim ρ)) :=
    tendsto_wlsS1 hρ tendsto_const_nhds
  have hs2_const : Tendsto (fun k ↦ wlsS2 k ρ) atTop (𝓝 (wlsS2Lim ρ)) :=
    tendsto_wlsS2 hρ tendsto_const_nhds
  have hs2_ne : wlsS2Lim ρ ≠ 0 := (wlsS2Lim_pos hρ).ne'
  have hα_diff : Tendsto (fun k ↦ (α k (ρhat k) - α k ρ) ^ 2) atTop (𝓝 0) := by
    have hα_hat : Tendsto (fun k ↦ α k (ρhat k)) atTop (𝓝 (wlsS1Lim ρ ^ 2 / wlsS2Lim ρ)) :=
      (hs1_hat.pow 2).div hs2_hat hs2_ne
    have hα_const : Tendsto (fun k ↦ α k ρ) atTop (𝓝 (wlsS1Lim ρ ^ 2 / wlsS2Lim ρ)) :=
      (hs1_const.pow 2).div hs2_const hs2_ne
    simpa using (hα_hat.sub hα_const).pow 2
  have hβ_diff : Tendsto (fun k ↦ (β k (ρhat k) - β k ρ) ^ 2) atTop (𝓝 0) := by
    have hβ_hat : Tendsto (fun k ↦ β k (ρhat k)) atTop (𝓝 (wlsS1Lim ρ / wlsS2Lim ρ)) :=
      hs1_hat.div hs2_hat hs2_ne
    have hβ_const : Tendsto (fun k ↦ β k ρ) atTop (𝓝 (wlsS1Lim ρ / wlsS2Lim ρ)) :=
      hs1_const.div hs2_const hs2_ne
    simpa using (hβ_hat.sub hβ_const).pow 2
  have hβ_sq : Tendsto (fun k ↦ β k ρ ^ 2) atTop (𝓝 ((wlsS1Lim ρ / wlsS2Lim ρ) ^ 2)) :=
    (hs1_const.div hs2_const hs2_ne).pow 2
  have hw2 := tendsto_k_mul_sum_normWlsWeight_sq
  have hcov_diff := tendsto_k_mul_sum_normWlsWeight_sq_covariate_sub_sq hρ hρhat
  have hub_lim :
      Tendsto (fun k : ℕ ↦
        3 * (α k (ρhat k) - α k ρ) ^ 2 * ((k : ℝ) * ∑ j : Fin k, normWlsWeight k j ^ 2) +
        3 * (β k (ρhat k) - β k ρ) ^ 2 * ((k : ℝ) * ∑ j : Fin k, normWlsWeight k j ^ 2) +
        3 * β k ρ ^ 2 *
          ((k : ℝ) * ∑ j : Fin k,
            normWlsWeight k j ^ 2 * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2))
        atTop (𝓝 0) := by
    convert (((hα_diff.const_mul 3).mul hw2).add ((hβ_diff.const_mul 3).mul hw2)).add
      ((hβ_sq.const_mul 3).mul hcov_diff) using 1
    congr 1
    ring
  refine squeeze_zero_norm' ?_ hub_lim
  filter_upwards [eventually_ge_atTop (1 : ℕ), hρhat.eventually (Iic_mem_nhds hρ)] with k hk hρk
  have hk1 : 0 < k := by omega
  have hnonneg :
      0 ≤ (k : ℝ) * ∑ j : Fin k,
        (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg k) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hterm_le : ∀ j : Fin k,
      (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) ^ 2 ≤
        3 * (α k (ρhat k) - α k ρ) ^ 2 * normWlsWeight k j ^ 2 +
        3 * (β k (ρhat k) - β k ρ) ^ 2 * normWlsWeight k j ^ 2 +
        3 * β k ρ ^ 2 *
          (normWlsWeight k j ^ 2 * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2) := by
    intro j
    have hsplit :
        wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j =
          normWlsWeight k j *
            ((α k (ρhat k) - α k ρ) +
              (-(β k (ρhat k) - β k ρ) * wlsCovariate k (ρhat k) j) +
              (-β k ρ * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j))) := by
      rw [wlsInterceptWeight_def, wlsInterceptWeight_def]
      dsimp only [α, β]
      ring
    set x1 : ℝ := α k (ρhat k) - α k ρ
    set x2 : ℝ := -(β k (ρhat k) - β k ρ) * wlsCovariate k (ρhat k) j
    set x3 : ℝ := -β k ρ * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j)
    have h3sq : (x1 + x2 + x3) ^ 2 ≤ 3 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
      nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x2 - x3), sq_nonneg (x3 - x1)]
    have hc_pos : 0 ≤ wlsCovariate k (ρhat k) j := (wlsCovariate_pos k (ρhat k) j).le
    have hc_ub : wlsCovariate k (ρhat k) j ≤ 1 := wlsCovariate_le_one hρk j
    have hc_sq_le : wlsCovariate k (ρhat k) j ^ 2 ≤ 1 := by nlinarith
    have hx2_sq : x2 ^ 2 ≤ (β k (ρhat k) - β k ρ) ^ 2 := by
      dsimp only [x2]
      have : (-(β k (ρhat k) - β k ρ) * wlsCovariate k (ρhat k) j) ^ 2 =
          (β k (ρhat k) - β k ρ) ^ 2 * wlsCovariate k (ρhat k) j ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (β k (ρhat k) - β k ρ)]
    have hx3_sq : x3 ^ 2 = β k ρ ^ 2 * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2 := by
      dsimp only [x3]
      ring
    rw [hsplit, mul_pow]
    calc
      normWlsWeight k j ^ 2 * (x1 + x2 + x3) ^ 2
          ≤ normWlsWeight k j ^ 2 * (3 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) :=
            mul_le_mul_of_nonneg_left h3sq (sq_nonneg _)
      _ ≤ normWlsWeight k j ^ 2 *
            (3 * (x1 ^ 2 + (β k (ρhat k) - β k ρ) ^ 2 +
              β k ρ ^ 2 * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2)) := by
            gcongr
            exact hx3_sq.le
      _ = 3 * (α k (ρhat k) - α k ρ) ^ 2 * normWlsWeight k j ^ 2 +
            3 * (β k (ρhat k) - β k ρ) ^ 2 * normWlsWeight k j ^ 2 +
            3 * β k ρ ^ 2 *
              (normWlsWeight k j ^ 2 * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2) := by
            dsimp only [x1]
            ring
  calc
    (k : ℝ) * ∑ j : Fin k, (wlsInterceptWeight k (ρhat k) j - wlsInterceptWeight k ρ j) ^ 2
        ≤ (k : ℝ) * ∑ j : Fin k,
            (3 * (α k (ρhat k) - α k ρ) ^ 2 * normWlsWeight k j ^ 2 +
              3 * (β k (ρhat k) - β k ρ) ^ 2 * normWlsWeight k j ^ 2 +
              3 * β k ρ ^ 2 *
                (normWlsWeight k j ^ 2 *
                  (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_le j) (Nat.cast_nonneg k)
    _ = 3 * (α k (ρhat k) - α k ρ) ^ 2 * ((k : ℝ) * ∑ j : Fin k, normWlsWeight k j ^ 2) +
          3 * (β k (ρhat k) - β k ρ) ^ 2 * ((k : ℝ) * ∑ j : Fin k, normWlsWeight k j ^ 2) +
          3 * β k ρ ^ 2 *
            ((k : ℝ) * ∑ j : Fin k,
              normWlsWeight k j ^ 2 * (wlsCovariate k (ρhat k) j - wlsCovariate k ρ j) ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring

end Papers.arxiv_2110_08570
