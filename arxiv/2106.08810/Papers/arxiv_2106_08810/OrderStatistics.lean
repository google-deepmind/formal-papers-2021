module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. S. Shahriyer, A. S. M. Badrudduza, S.
   Shabab, M. K. Kundu, H. Yu, "Opportunistic Relay in Multicast Channels with Generalized
   Shadowed Fading Effects: A Physical Layer Security Perspective", arXiv:2106.08810 (v2),
   https://arxiv.org/abs/2106.08810. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08810.ChannelDistributions
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finsupp.Encodable

/-!
# Algebraic SNR Selection, Rician-$K$ Limit, and Order-Statistic Multinomial Expansions

This module formalizes:
1. End-to-end dual-hop SNR combinators (`dualHopSNR`, `bestRelaySNR`, `minReceiverSNR`,
   `maxEavesdropperSNR`), their identification with `TauCeti.orderStatistic`, and multicast
   secrecy capacity $\mathcal{C}_{s,m}$ together with its positivity and outage threshold
   equivalences (Eqs. (19), (24), (42), (45)).
2. The large-shadowing limit $m \to \infty$ of the $\kappa$-$\mu$ shadowed fading PDF at
   $(\kappa, \mu) = (K, 1)$ to the Rician-$K$ PDF (Table 1).
3. The multinomial Erlang series expansions `minReceiverPDFOrderStat_eq_series` and
   `maxEavesdropperPDFOrderStat_eq_series` for the worst-case multicast receiver SNR PDF and
   best-case eavesdropper SNR PDF (Eqs. (28)–(41)).
4. A concrete counterexample `receiverBranch2CoeffRaw_ne_receiverBranch2Coeff` for the index
   discrepancy $\Gamma(e_5 + \mu_a)$ vs $\Gamma(s_3 + \mu_a)$ in Eq. (31) (line 397).

## Main declarations

* `dualHopSNR`, `bestRelaySNR`, `minReceiverSNR`, `maxEavesdropperSNR`,
  `bestRelaySNR_eq_orderStatistic`, `minReceiverSNR_eq_orderStatistic`,
  `maxEavesdropperSNR_eq_orderStatistic`, `multicastSecrecyCapacity`,
  `multicastSecrecyCapacity_pos_iff`, `targetSecrecyRate_le_multicastSecrecyCapacity_iff`: SNR
  combinators, order-statistic identifications, and secrecy capacity.
* `tendsto_kappaMuShadowedPDFHypergeom_atTop_ricianSnrPDF`: Table 1 Rician-$K$ limit as
  $m \to \infty$.
* `dualHopBranch1Term`, `dualHopBranch2Term`, `dualHopPartitionSeries`,
  `dualHopPartitionSeries_eq_mul_pow`: per-order-statistic dual-hop Erlang-multinomial series.
* `minReceiverPDFOrderStat_eq_series`, `maxEavesdropperPDFOrderStat_eq_series`: exact
  order-statistic series expansions (Eqs. (28)–(41)).
* `receiverBranch2CoeffRaw_ne_receiverBranch2Coeff`: counterexample witness for Eq. (31), line 397.

## Source correspondence

* `main.tex` (`arXiv:2106.08810v2`, Section II and Section III):
  - Table 1: `tendsto_kappaMuShadowedPDFHypergeom_atTop_ricianSnrPDF`.
  - Eqs. (19) and (24): `dualHopSNR`, `bestRelaySNR`.
  - Eqs. (28)–(35): `minReceiverSNR`, `minReceiverPDFOrderStat_eq_series`.
  - Eqs. (36)–(41): `maxEavesdropperSNR`,
    `maxEavesdropperPDFOrderStat_eq_series`.
  - Eqs. (42) and (45): `multicastSecrecyCapacity`,
    `multicastSecrecyCapacity_pos_iff`, `targetSecrecyRate_le_multicastSecrecyCapacity_iff`.

## Formalization notes

* In `main.tex` (`arXiv:2106.08810v2`), Eq. (31)
  (line 397) writes $\Gamma(e_5 + \mu_a)$ instead of $\Gamma(s_3 + \mu_a)$ in $\lambda_{e_{11}}$;
  `receiverBranch2CoeffRaw_ne_receiverBranch2Coeff` proves that `receiverBranch2CoeffRaw` and
  `receiverBranch2Coeff` disagree at unit fading parameters when $s_3 = 2, e_5 = 0, e_{11} = 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2106_08810

/-! ### End-to-End SNR Combinators and Multicast Secrecy Capacity -/

/-- Dual-hop end-to-end SNR $\min(\lambda_{s,a}, \lambda_{a,\bullet})$ through relay $a$. -/
def dualHopSNR (lam_sa lam_ab : ℝ) : ℝ :=
  min lam_sa lam_ab

/-- Evaluation lemma for `dualHopSNR`. -/
@[simp, grind =]
theorem dualHopSNR_apply (lam_sa lam_ab : ℝ) :
    dualHopSNR lam_sa lam_ab = min lam_sa lam_ab := by
  simp only [dualHopSNR]

/-- Best-relay selection SNR $\lambda^* = \max_{a \in \{1,\dots,P\}} \min(\lambda_{s,a},
\lambda_{a,\bullet})$ across $P \ge 1$ relays (Eqs. (19), (24)). -/
def bestRelaySNR {P : ℕ} [NeZero P] (lam_sa lam_ab : Fin P → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦ dualHopSNR (lam_sa a) (lam_ab a)

/-- Evaluation lemma for `bestRelaySNR`. -/
@[simp, grind =]
theorem bestRelaySNR_apply {P : ℕ} [NeZero P] (lam_sa lam_ab : Fin P → ℝ) :
    bestRelaySNR lam_sa lam_ab =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦ dualHopSNR (lam_sa a) (lam_ab a) := by
  simp only [bestRelaySNR]

/-- Identification of `bestRelaySNR` with the top order statistic `TauCeti.orderStatistic`. -/
theorem bestRelaySNR_eq_orderStatistic {P : ℕ} (lam_sa lam_ab : Fin (P + 1) → ℝ) :
    bestRelaySNR lam_sa lam_ab =
      TauCeti.orderStatistic (Fin.last P) (fun a ↦ dualHopSNR (lam_sa a) (lam_ab a)) := by
  rw [bestRelaySNR_apply, TauCeti.orderStatistic_last]

/-- Worst-case multicast receiver SNR $\lambda_{\min} = \min_{1 \le b \le Q} \lambda_b^*$
across $Q \ge 1$ destination receivers. -/
def minReceiverSNR {Q : ℕ} [NeZero Q] (lam_star : Fin Q → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty lam_star

/-- Evaluation lemma for `minReceiverSNR`. -/
@[simp, grind =]
theorem minReceiverSNR_apply {Q : ℕ} [NeZero Q] (lam_star : Fin Q → ℝ) :
    minReceiverSNR lam_star = Finset.univ.inf' Finset.univ_nonempty lam_star := by
  simp only [minReceiverSNR]

/-- Identification of `minReceiverSNR` with the minimum order statistic
`TauCeti.orderStatistic 0`. -/
theorem minReceiverSNR_eq_orderStatistic {Q : ℕ} [NeZero Q] (lam_star : Fin Q → ℝ) :
    minReceiverSNR lam_star = TauCeti.orderStatistic 0 lam_star := by
  rw [minReceiverSNR_apply, TauCeti.orderStatistic_zero]

/-- Best-case eavesdropper SNR $\lambda_{\max} = \max_{1 \le c \le W} \lambda_c^*$
across $W \ge 1$ eavesdroppers. -/
def maxEavesdropperSNR {W : ℕ} [NeZero W] (lam_star : Fin W → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty lam_star

/-- Evaluation lemma for `maxEavesdropperSNR`. -/
@[simp, grind =]
theorem maxEavesdropperSNR_apply {W : ℕ} [NeZero W] (lam_star : Fin W → ℝ) :
    maxEavesdropperSNR lam_star = Finset.univ.sup' Finset.univ_nonempty lam_star := by
  simp only [maxEavesdropperSNR]

/-- Identification of `maxEavesdropperSNR` with the maximum order statistic
`TauCeti.orderStatistic (Fin.last W)`. -/
theorem maxEavesdropperSNR_eq_orderStatistic {W : ℕ} (lam_star : Fin (W + 1) → ℝ) :
    maxEavesdropperSNR lam_star = TauCeti.orderStatistic (Fin.last W) lam_star := by
  rw [maxEavesdropperSNR_apply, TauCeti.orderStatistic_last]

/-- Instantaneous multicast secrecy capacity
$\mathcal{C}_{s,m} = \max(\log_2(1 + \lambda_{\min}) - \log_2(1 + \lambda_{\max}), 0)$. -/
def multicastSecrecyCapacity (lam_min lam_max : ℝ) : ℝ :=
  max (Real.logb 2 (1 + lam_min) - Real.logb 2 (1 + lam_max)) 0

/-- Evaluation lemma for `multicastSecrecyCapacity`. -/
@[simp, grind =]
theorem multicastSecrecyCapacity_apply (lam_min lam_max : ℝ) :
    multicastSecrecyCapacity lam_min lam_max =
      max (Real.logb 2 (1 + lam_min) - Real.logb 2 (1 + lam_max)) 0 := by
  simp only [multicastSecrecyCapacity]

/-- Positivity equivalence $\mathcal{C}_{s,m} > 0 \iff \lambda_{\min} > \lambda_{\max}$ for
nonnegative SNRs (Eq. (45)). -/
theorem multicastSecrecyCapacity_pos_iff {lam_min lam_max : ℝ}
    (hmin : 0 ≤ lam_min) (hmax : 0 ≤ lam_max) :
    0 < multicastSecrecyCapacity lam_min lam_max ↔ lam_max < lam_min := by
  rw [multicastSecrecyCapacity_apply, lt_max_iff]
  simp only [lt_self_iff_false, or_false, sub_pos]
  exact (Real.logb_lt_logb_iff one_lt_two
    (by linarith : (0 : ℝ) < 1 + lam_max) (by linarith : (0 : ℝ) < 1 + lam_min)).trans
    (add_lt_add_iff_left 1)

/-- Secrecy outage threshold equivalence $\xi_s \le \mathcal{C}_{s,m} \iff
\psi_s(\xi_s, \lambda_{\max}) \le \lambda_{\min}$ for $\xi_s > 0$ and nonnegative SNRs
(Eq. (42)). -/
theorem targetSecrecyRate_le_multicastSecrecyCapacity_iff {lam_min lam_max ξ_s : ℝ}
    (hmin : 0 ≤ lam_min) (hmax : 0 ≤ lam_max) (hξ : 0 < ξ_s) :
    ξ_s ≤ multicastSecrecyCapacity lam_min lam_max ↔
      sopmThreshold ξ_s lam_max ≤ lam_min := by
  rw [multicastSecrecyCapacity_apply, sopmThreshold_apply, le_max_iff]
  have hnot : ¬ ξ_s ≤ 0 := not_le.2 hξ
  simp only [hnot, or_false]
  have h1 : 0 < 1 + lam_min := by linarith
  have h2 : 0 < 1 + lam_max := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, Real.logb, ← sub_div, le_div_iff₀ hlog2, ← Real.log_div h1.ne' h2.ne',
    Real.le_log_iff_exp_le (div_pos h1 h2)]
  rw [le_div_iff₀ h2, mul_comm ξ_s (Real.log 2), ← Real.rpow_def_of_pos zero_lt_two]
  constructor <;> intro h <;> linarith

/-! ### Table 1 Large-Shadowing Limit (`m → ∞`) to Rician-$K$ Fading -/

private lemma tendsto_rpow_div_add_self_atTop {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun m : ℝ ↦ (m / (K + m)) ^ m) atTop (𝓝 (Real.exp (-K))) := by
  rcases hK.eq_or_lt with rfl | hKpos
  · simp only [neg_zero, Real.exp_zero, zero_add]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m (hm : 0 < m)
    rw [div_self hm.ne', Real.one_rpow]
  · have hd0 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hlog1 : HasDerivAt Real.log 1⁻¹ (1 + 0) := by
      rw [add_zero]; exact Real.hasDerivAt_log one_ne_zero
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
      simpa [Function.comp_def] using hlog1.comp (0 : ℝ) hd0
    have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
      have h := hd.tendsto_slope_zero
      refine h.congr fun t ↦ ?_
      simp [smul_eq_mul, inv_mul_eq_div]
    let u : ℝ → ℝ := fun m ↦ -K / (K + m)
    have hu_lim : Tendsto u atTop (𝓝 0) :=
      tendsto_const_nhds (x := -K).div_atTop
        (tendsto_atTop_add_const_left atTop K tendsto_id)
    have hu_ne : ∀ᶠ m : ℝ in atTop, u m ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      exact div_ne_zero (neg_ne_zero.2 hKpos.ne') (by linarith)
    have hlog_comp : Tendsto (fun m : ℝ ↦ Real.log (1 + u m) / u m) atTop (𝓝 1) :=
      hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim hu_ne)
    have hmu_lim : Tendsto (fun m : ℝ ↦ m * u m) atTop (𝓝 (-K)) := by
      have h := (tendsto_const_nhds (x := -K)).add
        ((tendsto_const_nhds (x := K ^ 2)).div_atTop
          (tendsto_atTop_add_const_left atTop K tendsto_id))
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      have hKm : K + m ≠ 0 := by linarith
      dsimp only [u, id]
      field_simp [hKm]
      ring
    have hmul_lim := hmu_lim.mul hlog_comp
    rw [mul_one] at hmul_lim
    have hexp_lim := (Real.continuous_exp.tendsto (-K)).comp hmul_lim
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hKm : 0 < K + m := by linarith
    have hu_ne_m : u m ≠ 0 := div_ne_zero (neg_ne_zero.2 hKpos.ne') hKm.ne'
    have h1u : 1 + u m = m / (K + m) := by
      dsimp only [u]; field_simp [hKm.ne']; ring
    dsimp only [Function.comp_def]
    rw [Real.rpow_def_of_pos (div_pos hm hKm), ← h1u]
    congr 1
    calc m * u m * (Real.log (1 + u m) / u m)
      _ = Real.log (1 + u m) * m * (u m / u m) := by ring
      _ = Real.log (1 + u m) * m := by rw [div_self hu_ne_m, mul_one]

private lemma tendsto_confluentHypergeometric_shadowedRician_atTop {K : ℝ} (hK : 0 ≤ K) (z : ℝ) :
    Tendsto (fun m : ℝ ↦ SpecialFunctions.confluentHypergeometric m 1 (z / (K + m))) atTop
      (𝓝 (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ ^ 2) * z ^ n)) := by
  let f : ℝ → ℕ → ℝ := fun m n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval m *
      ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹) * (z / (K + m)) ^ n
  let g : ℕ → ℝ := fun n ↦ ((n.factorial : ℝ)⁻¹) * |z| ^ n
  have hsum_g : Summable g :=
    (Real.summable_pow_div_factorial |z|).congr fun n ↦ by
      dsimp only [g]; rw [div_eq_mul_inv, mul_comm]
  have h_lim : ∀ n : ℕ, Tendsto (fun m : ℝ ↦ f m n) atTop
      (𝓝 (((n.factorial : ℝ)⁻¹ * ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹) * z ^ n)) := by
    intro n
    induction n with
    | zero =>
      simp [f]
    | succ n ih =>
      have hratio : Tendsto (fun m : ℝ ↦ (m + (n : ℝ)) / (K + m)) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (n : ℝ) - K)).div_atTop
            (tendsto_atTop_add_const_left atTop K tendsto_id))
        rw [add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
        have hKm : K + m ≠ 0 := by linarith
        dsimp only [id]
        field_simp [hKm]
        ring
      have hmul := ih.mul (hratio.mul_const (z / (((n : ℝ) + 1) * (1 + (n : ℝ)))))
      have hlim_eq :
          (((n.factorial : ℝ)⁻¹ * ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹) * z ^ n) *
            (1 * (z / (((n : ℝ) + 1) * (1 + (n : ℝ))))) =
          ((((n + 1).factorial : ℝ)⁻¹ *
              ((ascPochhammer ℝ (n + 1)).eval (1 : ℝ))⁻¹) * z ^ (n + 1)) := by
        have hP1 : (ascPochhammer ℝ n).eval (1 : ℝ) ≠ 0 := (ascPochhammer_pos n 1 zero_lt_one).ne'
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hn1' : (1 + (n : ℝ)) ≠ 0 := by positivity
        rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, pow_succ]
        push_cast
        field_simp [hP1, hn1, hn1']
      rw [hlim_eq] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (-K)] with m (hm : -K < m)
      have hKm : K + m ≠ 0 := by linarith
      dsimp only [f]
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
        mul_inv_rev, pow_succ]
      push_cast
      have hP1 : (ascPochhammer ℝ n).eval (1 : ℝ) ≠ 0 := (ascPochhammer_pos n 1 zero_lt_one).ne'
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hn1' : (1 + (n : ℝ)) ≠ 0 := by positivity
      field_simp [hP1, hn1, hn1', hKm]
  have hP1 : ∀ n : ℕ, (ascPochhammer ℝ n).eval (1 : ℝ) = (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ihk =>
      rw [ascPochhammer_succ_eval, ihk, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
  have h_bound : ∀ᶠ m : ℝ in atTop, ∀ n : ℕ, ‖f m n‖ ≤ g n := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with m (hm1 : 1 < m) n
    have hKm : 0 < K + m := by linarith
    have hpoch_le : (ascPochhammer ℝ n).eval m / (K + m) ^ n ≤ (n.factorial : ℝ) := by
      induction n with
      | zero => simp
      | succ k ihk =>
        have h2 : (m + (k : ℝ)) / (K + m) ≤ ((k + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hKm]
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        rw [ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ, Nat.cast_mul,
          mul_comm ((k + 1 : ℕ) : ℝ) (k.factorial : ℝ), mul_div_mul_comm]
        exact mul_le_mul ihk h2 (by positivity) (by positivity)
    dsimp only [f, g]
    have hfac_inv : 0 < (n.factorial : ℝ)⁻¹ :=
      inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos n))
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    rw [hP1 n, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_div,
      abs_of_pos hfac_inv, abs_of_pos (ascPochhammer_pos n m (by linarith)), abs_of_pos hKm]
    have hrew : (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval m * (n.factorial : ℝ)⁻¹ *
          (|z| / (K + m)) ^ n =
        (n.factorial : ℝ)⁻¹ * (((ascPochhammer ℝ n).eval m / (K + m) ^ n) *
          ((n.factorial : ℝ)⁻¹ * |z| ^ n)) := by
      rw [div_pow]; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((ascPochhammer ℝ n).eval m / (K + m) ^ n) * ((n.factorial : ℝ)⁻¹ * |z| ^ n)
      _ ≤ (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * |z| ^ n) :=
        mul_le_mul_of_nonneg_right hpoch_le (by positivity)
      _ = ((n.factorial : ℝ) * (n.factorial : ℝ)⁻¹) * |z| ^ n := by ring
      _ = |z| ^ n := by rw [mul_inv_cancel₀ hfac_ne, one_mul]
  have htsum := tendsto_tsum_of_dominated_convergence hsum_g h_lim h_bound
  have hbessel_eq :
      (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹) * z ^ n) =
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ ^ 2) * z ^ n := by
    refine tsum_congr fun n ↦ ?_
    rw [hP1 n, sq]
  rw [hbessel_eq] at htsum
  refine htsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m _
  rw [SpecialFunctions.confluentHypergeometric_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [f]
  have hcoeff : SpecialFunctions.confluentHypergeometricCoefficient m (1 : ℝ) n =
      (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval m *
        ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹ := rfl
  rw [hcoeff, smul_eq_mul]

/-- Large-shadowing limit (`m → ∞`) of the $\kappa$-$\mu$ shadowed fading SNR PDF at
`κ = K, μ = 1` to the classical Rician-$K$ SNR PDF (Table 1). -/
theorem tendsto_kappaMuShadowedPDFHypergeom_atTop_ricianSnrPDF {K avgSnr : ℝ}
    (hK : 0 ≤ K) (hsnr : 0 < avgSnr) (lam : ℝ) :
    Tendsto (fun m : ℝ ↦ kappaMuShadowedPDFHypergeom K 1 m avgSnr lam) atTop
      (𝓝 (ricianSnrPDF K avgSnr lam)) := by
  rcases le_or_gt lam 0 with hlam | hlam
  · have h1 : (fun m : ℝ ↦ kappaMuShadowedPDFHypergeom K 1 m avgSnr lam) = fun _ ↦ 0 :=
      funext fun m ↦ kappaMuShadowedPDFHypergeom_of_nonpos hlam
    rw [h1, ricianSnrPDF_of_nonpos hlam]
    exact tendsto_const_nhds
  · have h_pow := tendsto_rpow_div_add_self_atTop hK
    have h_chf := tendsto_confluentHypergeometric_shadowedRician_atTop hK
      (K * (1 + K) * lam / avgSnr)
    have h_prod := (h_pow.const_mul (((1 + K) / avgSnr) *
      Real.exp (-((1 + K) * lam / avgSnr)))).mul h_chf
    have h_rhs :
        (((1 + K) / avgSnr) * Real.exp (-((1 + K) * lam / avgSnr))) * Real.exp (-K) *
          (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ ^ 2) * (K * (1 + K) * lam / avgSnr) ^ n) =
        ricianSnrPDF K avgSnr lam := by
      rw [ricianSnrPDF_of_pos hlam, show -K - (1 + K) * lam / avgSnr =
        -((1 + K) * lam / avgSnr) + (-K) by ring, Real.exp_add]
      ring
    rw [h_rhs] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m (hm : 0 < m)
    rw [kappaMuShadowedPDFHypergeom_shadowedRician, ite_eq_left hlam,
      Real.div_rpow hm.le (by linarith : 0 ≤ K + m)]
    have hKm : K + m ≠ 0 := by linarith
    have hrew : K * (1 + K) * lam / avgSnr / (K + m) =
        K * (1 + K) * lam / ((K + m) * avgSnr) := by field_simp [hsnr.ne', hKm]
    rw [hrew]
    ring

/-! ### Dual-Hop Multinomial-Erlang Series Representation -/

/-- First-branch dual-hop multinomial-Erlang term indexed by partition `g` and series indices
`(s_2, e_4)`. -/
def dualHopBranch1Term (μ_1 μ_2 : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ)
    (k : ℕ) (g : multinomialPartitionSet μ_1 μ_2 k) (s_2 e_4 : ℕ) (lam : ℝ) : ℝ :=
  ∑ e_10 ∈ Finset.range (μ_2 + e_4),
    multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
      receiverBranch1Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_2 e_4 e_10 *
      lam ^ (μ_1 + multinomialPowerSum g.1 + s_2 + e_10 - 1) *
      Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 + kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
        multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
          (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam))

/-- Evaluation lemma for `dualHopBranch1Term`. -/
@[simp, grind =]
theorem dualHopBranch1Term_apply (μ_1 μ_2 : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ)
    (k : ℕ) (g : multinomialPartitionSet μ_1 μ_2 k) (s_2 e_4 : ℕ) (lam : ℝ) :
    dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g s_2 e_4 lam =
      ∑ e_10 ∈ Finset.range (μ_2 + e_4),
        multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
          receiverBranch1Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_2 e_4 e_10 *
          lam ^ (μ_1 + multinomialPowerSum g.1 + s_2 + e_10 - 1) *
          Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 + kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
            multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
              (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam)) := by
  simp only [dualHopBranch1Term]

/-- Second-branch dual-hop multinomial-Erlang term indexed by partition `g` and series indices
`(s_3, e_5)`. -/
def dualHopBranch2Term (μ_1 μ_2 : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ)
    (k : ℕ) (g : multinomialPartitionSet μ_1 μ_2 k) (s_3 e_5 : ℕ) (lam : ℝ) : ℝ :=
  ∑ e_11 ∈ Finset.range (μ_1 + s_3),
    multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
      receiverBranch2Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_3 e_5 e_11 *
      lam ^ (μ_2 + multinomialPowerSum g.1 + e_5 + e_11 - 1) *
      Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 + kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
        multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
          (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam))

/-- Evaluation lemma for `dualHopBranch2Term`. -/
@[simp, grind =]
theorem dualHopBranch2Term_apply (μ_1 μ_2 : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ)
    (k : ℕ) (g : multinomialPartitionSet μ_1 μ_2 k) (s_3 e_5 : ℕ) (lam : ℝ) :
    dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g s_3 e_5 lam =
      ∑ e_11 ∈ Finset.range (μ_1 + s_3),
        multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
          receiverBranch2Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_3 e_5 e_11 *
          lam ^ (μ_2 + multinomialPowerSum g.1 + e_5 + e_11 - 1) *
          Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 + kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
            multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
              (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam)) := by
  simp only [dualHopBranch2Term]

/-- Total $k$-th order dual-hop multinomial-Erlang series
$f_{s,\bullet}(\lambda) [1 - F_{s,\bullet}(\lambda)]^k$. -/
def dualHopPartitionSeries (μ_1 μ_2 k : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ) : ℝ :=
  (∑' x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ,
    dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam) +
  (∑' x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ,
    dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam)

/-- Evaluation lemma for `dualHopPartitionSeries`. -/
@[simp, grind =]
theorem dualHopPartitionSeries_apply (μ_1 μ_2 k : ℕ)
    (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ) :
    dualHopPartitionSeries μ_1 μ_2 k κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam =
      (∑' x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ,
        dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam) +
      (∑' x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ,
        dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam) := by
  simp only [dualHopPartitionSeries]

/-- Nonnegativity of `multinomialTupleWeight` for positive integer cluster counts. -/
theorem multinomialTupleWeight_nonneg {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (g : OrderStatTupleIndex μ_1 μ_2 →₀ ℕ) :
    0 ≤ multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g := by
  rw [multinomialTupleWeight_apply]
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun idx _ ↦ pow_nonneg ?_ _)
  rw [tupleErlangCoeff_apply]
  have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 idx.1.1
  have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 idx.1.2.1
  have := kappaMuRate_pos (Nat.cast_pos.2 hμ_1) hsnr_1 hκ_1
  have := kappaMuRate_pos (Nat.cast_pos.2 hμ_2) hsnr_2 hκ_2
  positivity

/-- Nonnegativity of `receiverBranch1Coeff`. -/
theorem receiverBranch1Coeff_nonneg {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (s_2 e_4 e_10 : ℕ) :
    0 ≤ receiverBranch1Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_2 e_4 e_10 := by
  rw [receiverBranch1Coeff_apply]
  have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 s_2
  have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 e_4
  have := kappaMuRate_pos (Nat.cast_pos.2 hμ_1) hsnr_1 hκ_1
  have := kappaMuRate_pos (Nat.cast_pos.2 hμ_2) hsnr_2 hκ_2
  positivity

/-- Nonnegativity of `receiverBranch2Coeff`. -/
theorem receiverBranch2Coeff_nonneg {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (s_3 e_5 e_11 : ℕ) :
    0 ≤ receiverBranch2Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_3 e_5 e_11 := by
  rw [receiverBranch2Coeff_apply]
  have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 s_3
  have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 e_5
  have := kappaMuRate_pos (Nat.cast_pos.2 hμ_1) hsnr_1 hκ_1
  have := kappaMuRate_pos (Nat.cast_pos.2 hμ_2) hsnr_2 hκ_2
  positivity

/-- Nonnegativity of `dualHopBranch1Term`. -/
theorem dualHopBranch1Term_nonneg {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (hlam : 0 ≤ lam) (k : ℕ) (g : multinomialPartitionSet μ_1 μ_2 k) (s_2 e_4 : ℕ) :
    0 ≤ dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g s_2 e_4 lam := by
  refine Finset.sum_nonneg fun e_10 _ ↦ ?_
  have hw := multinomialTupleWeight_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 g.1
  have hc := receiverBranch1Coeff_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 s_2 e_4 e_10
  positivity

/-- Nonnegativity of `dualHopBranch2Term`. -/
theorem dualHopBranch2Term_nonneg {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (hlam : 0 ≤ lam) (k : ℕ) (g : multinomialPartitionSet μ_1 μ_2 k) (s_3 e_5 : ℕ) :
    0 ≤ dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g s_3 e_5 lam := by
  refine Finset.sum_nonneg fun e_11 _ ↦ ?_
  have hw := multinomialTupleWeight_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 g.1
  have hc := receiverBranch2Coeff_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 s_3 e_5 e_11
  positivity

/-- Measurability of `dualHopBranch1Term` in `lam`. -/
theorem measurable_dualHopBranch1Term (μ_1 μ_2 : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ)
    (k : ℕ) (g : multinomialPartitionSet μ_1 μ_2 k) (s_2 e_4 : ℕ) :
    Measurable (dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g s_2 e_4) := by
  unfold dualHopBranch1Term
  fun_prop

/-- Measurability of `dualHopBranch2Term` in `lam`. -/
theorem measurable_dualHopBranch2Term (μ_1 μ_2 : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ)
    (k : ℕ) (g : multinomialPartitionSet μ_1 μ_2 k) (s_3 e_5 : ℕ) :
    Measurable (dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g s_3 e_5) := by
  unfold dualHopBranch2Term
  fun_prop

private lemma branch1_term_alg (w c1 c2 f1 f2 rB1 rB2 l1 l2 l3 e1 e2 e3 : ℝ)
    (hrB1 : rB1 ≠ 0) :
    w * (c1 * c2 * f1 * rB1 / (f2 * (rB1 * rB2))) * (l1 * l2 * l3) * (e1 * e2 * e3) =
    (w * l1 * e1) * ((c1 * e2 * l2) * (c2 * f1 / (f2 * rB2) * l3 * e3)) := by
  have hinv : (f2 * (rB1 * rB2))⁻¹ = f2⁻¹ * rB1⁻¹ * rB2⁻¹ := by
    rw [mul_inv, mul_inv]; ring
  have hinv2 : (f2 * rB2)⁻¹ = f2⁻¹ * rB2⁻¹ := mul_inv f2 rB2
  simp only [div_eq_mul_inv, hinv, hinv2]
  calc w * (c1 * c2 * f1 * rB1 * (f2⁻¹ * rB1⁻¹ * rB2⁻¹)) * (l1 * l2 * l3) * (e1 * e2 * e3)
    _ = (rB1 * rB1⁻¹) *
          ((w * l1 * e1) * ((c1 * e2 * l2) * (c2 * f1 * (f2⁻¹ * rB2⁻¹) * l3 * e3))) := by ring
    _ = 1 * ((w * l1 * e1) * ((c1 * e2 * l2) * (c2 * f1 * (f2⁻¹ * rB2⁻¹) * l3 * e3))) := by
          rw [mul_inv_cancel₀ hrB1]
    _ = (w * l1 * e1) * ((c1 * e2 * l2) * (c2 * f1 * (f2⁻¹ * rB2⁻¹) * l3 * e3)) := one_mul _

private lemma branch2_term_alg (w c1 c2 f1 f2 rA1 rA2 l1 l2 l3 e1 e2 e3 : ℝ)
    (hrA1 : rA1 ≠ 0) :
    w * (c1 * c2 * f1 * rA1 / (f2 * (rA1 * rA2))) * (l1 * l2 * l3) * (e1 * e2 * e3) =
    (w * l1 * e1) * ((c1 * f1 / (f2 * rA2) * l3 * e2) * (c2 * e3 * l2)) := by
  have hinv : (f2 * (rA1 * rA2))⁻¹ = f2⁻¹ * rA1⁻¹ * rA2⁻¹ := by
    rw [mul_inv, mul_inv]; ring
  have hinv2 : (f2 * rA2)⁻¹ = f2⁻¹ * rA2⁻¹ := mul_inv f2 rA2
  simp only [div_eq_mul_inv, hinv, hinv2]
  calc w * (c1 * c2 * f1 * rA1 * (f2⁻¹ * rA1⁻¹ * rA2⁻¹)) * (l1 * l2 * l3) * (e1 * e2 * e3)
    _ = (rA1 * rA1⁻¹) *
          ((w * l1 * e1) * ((c1 * f1 * (f2⁻¹ * rA2⁻¹) * l3 * e2) * (c2 * e3 * l2))) := by ring
    _ = 1 * ((w * l1 * e1) * ((c1 * f1 * (f2⁻¹ * rA2⁻¹) * l3 * e2) * (c2 * e3 * l2))) := by
          rw [mul_inv_cancel₀ hrA1]
    _ = (w * l1 * e1) * ((c1 * f1 * (f2⁻¹ * rA2⁻¹) * l3 * e2) * (c2 * e3 * l2)) := one_mul _

private lemma dualHopBranch1Term_eq_mul {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hsnr_2 : 0 < avgSnr_2)
    (hlam : 0 < lam) (k : ℕ) (g : multinomialPartitionSet μ_1 μ_2 k) (s_2 e_4 : ℕ) :
    dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g s_2 e_4 lam =
      (multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
        lam ^ multinomialPowerSum g.1 *
        Real.exp (-(multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
          (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1 * lam))) *
      ((kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 s_2 *
        Real.exp (-(kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 * lam)) *
        lam ^ ((μ_1 : ℝ) - 1 + (s_2 : ℝ))) *
      (∑ e_10 ∈ Finset.range (μ_2 + e_4),
        kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 e_4 * ((μ_2 + e_4 - 1).factorial : ℝ) /
          ((e_10.factorial : ℝ) *
            kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 ^ (μ_2 + e_4 - e_10)) *
          lam ^ e_10 * Real.exp (-(kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 * lam)))) := by
  have hrB : 0 < kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 :=
    kappaMuRate_pos (Nat.cast_pos.2 hμ_2) hsnr_2 hκ_2
  dsimp only [dualHopBranch1Term]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e_10 he_10 ↦ ?_
  have he10_le : e_10 ≤ μ_2 + e_4 :=
    Nat.le_of_lt_succ (Nat.le_trans (Finset.mem_range.1 he_10) (Nat.le_succ _))
  have hpow_lam : lam ^ (μ_1 + multinomialPowerSum g.1 + s_2 + e_10 - 1) =
      lam ^ multinomialPowerSum g.1 * lam ^ ((μ_1 : ℝ) - 1 + (s_2 : ℝ)) * lam ^ e_10 := by
    have h1 : 1 ≤ μ_1 + multinomialPowerSum g.1 + s_2 + e_10 := by
      have := hμ_1; omega
    rw [← Real.rpow_natCast lam (μ_1 + multinomialPowerSum g.1 + s_2 + e_10 - 1),
      ← Real.rpow_natCast lam (multinomialPowerSum g.1),
      ← Real.rpow_natCast lam e_10, ← Real.rpow_add hlam, ← Real.rpow_add hlam,
      Nat.cast_sub h1]
    congr 1; push_cast; ring
  have hexp :
      Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 + kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
        multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
          (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam)) =
      Real.exp (-(multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
        (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1 * lam)) *
        Real.exp (-(kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 * lam)) *
        Real.exp (-(kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 * lam)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hrB_split :
      kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 ^ (μ_2 + e_4) =
        kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 ^ e_10 *
          kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 ^ (μ_2 + e_4 - e_10) := by
    rw [← pow_add, Nat.add_sub_cancel' he10_le]
  rw [receiverBranch1Coeff_apply, hpow_lam, hexp, hrB_split]
  exact branch1_term_alg _ _ _ _ _ _ _ _ _ _ _ _ _ (pow_pos hrB _).ne'

private lemma dualHopBranch2Term_eq_mul {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hμ_2 : 1 ≤ μ_2) (hκ_1 : 0 ≤ κ_1) (hsnr_1 : 0 < avgSnr_1)
    (hlam : 0 < lam) (k : ℕ) (g : multinomialPartitionSet μ_1 μ_2 k) (s_3 e_5 : ℕ) :
    dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g s_3 e_5 lam =
      (multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
        lam ^ multinomialPowerSum g.1 *
        Real.exp (-(multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
          (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1 * lam))) *
      ((∑ e_11 ∈ Finset.range (μ_1 + s_3),
        kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 s_3 * ((μ_1 + s_3 - 1).factorial : ℝ) /
          ((e_11.factorial : ℝ) *
            kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 ^ (μ_1 + s_3 - e_11)) *
          lam ^ e_11 * Real.exp (-(kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 * lam))) *
      (kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 e_5 *
        Real.exp (-(kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 * lam)) *
        lam ^ ((μ_2 : ℝ) - 1 + (e_5 : ℝ)))) := by
  have hrA : 0 < kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 :=
    kappaMuRate_pos (Nat.cast_pos.2 hμ_1) hsnr_1 hκ_1
  dsimp only [dualHopBranch2Term]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e_11 he_11 ↦ ?_
  have he11_le : e_11 ≤ μ_1 + s_3 :=
    Nat.le_of_lt_succ (Nat.le_trans (Finset.mem_range.1 he_11) (Nat.le_succ _))
  have hpow_lam : lam ^ (μ_2 + multinomialPowerSum g.1 + e_5 + e_11 - 1) =
      lam ^ multinomialPowerSum g.1 * lam ^ ((μ_2 : ℝ) - 1 + (e_5 : ℝ)) * lam ^ e_11 := by
    have h1 : 1 ≤ μ_2 + multinomialPowerSum g.1 + e_5 + e_11 := by
      have := hμ_2; omega
    rw [← Real.rpow_natCast lam (μ_2 + multinomialPowerSum g.1 + e_5 + e_11 - 1),
      ← Real.rpow_natCast lam (multinomialPowerSum g.1),
      ← Real.rpow_natCast lam e_11, ← Real.rpow_add hlam, ← Real.rpow_add hlam,
      Nat.cast_sub h1]
    congr 1; push_cast; ring
  have hexp :
      Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 + kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
        multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
          (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam)) =
      Real.exp (-(multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
        (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1 * lam)) *
        Real.exp (-(kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 * lam)) *
        Real.exp (-(kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 * lam)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hrA_split :
      kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 ^ (μ_1 + s_3) =
        kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 ^ e_11 *
          kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 ^ (μ_1 + s_3 - e_11) := by
    rw [← pow_add, Nat.add_sub_cancel' he11_le]
  rw [receiverBranch2Coeff_apply, hpow_lam, hexp, hrA_split]
  exact branch2_term_alg _ _ _ _ _ _ _ _ _ _ _ _ _ (pow_pos hrA _).ne'

private lemma sum_multinomialPartition_le_one {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (hlam : 0 ≤ lam) (k : ℕ) (ug : Finset (multinomialPartitionSet μ_1 μ_2 k)) :
    ∑ g ∈ ug,
      multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
        lam ^ multinomialPowerSum g.1 *
        Real.exp (-(multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
          (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1 * lam)) ≤ 1 := by
  have hM_sum := hasSum_multinomialPartition hμ_1 hm_1 hsnr_1 hκ_1 hμ_2 hm_2 hsnr_2 hκ_2 hlam k
  refine (hM_sum.summable.sum_le_tsum ug fun g _ ↦ ?_).trans ?_
  · have := multinomialTupleWeight_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 g.1
    positivity
  · rw [hM_sum.tsum_eq]
    have hc1 := kappaMuCCDFSeries_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 lam
    have hc2 := kappaMuCCDFSeries_nonneg (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 lam
    have hl1 := kappaMuCCDFSeries_le_one (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 lam
    have hl2 := kappaMuCCDFSeries_le_one (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 lam
    exact pow_le_one₀ (mul_nonneg hc1 hc2) (by nlinarith)

private lemma hasSum_erlangTail_hop {μ : ℕ} {κ m avgSnr lam : ℝ}
    (hμ : 1 ≤ μ) (hm : 0 < m) (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) :
    HasSum
      (fun j : ℕ ↦
        ∑ e ∈ Finset.range (μ + j),
          kappaMuSeriesCoeff κ (μ : ℝ) m avgSnr j * ((μ + j - 1).factorial : ℝ) /
            ((e.factorial : ℝ) * kappaMuRate κ (μ : ℝ) avgSnr ^ (μ + j - e)) *
            lam ^ e * Real.exp (-(kappaMuRate κ (μ : ℝ) avgSnr * lam)))
      (kappaMuCCDFSeries κ (μ : ℝ) m avgSnr lam) := by
  rw [kappaMuCCDFSeries_apply]
  exact (summable_kappaMuCCDFTerm (Nat.cast_pos.2 hμ) hm hsnr hκ lam).hasSum.congr_fun
    (fun j ↦ (kappaMuCCDFTerm_eq_erlang hμ hsnr hκ hlam j).symm)

private lemma sum_erlangTail_le_one {μ : ℕ} {κ m avgSnr lam : ℝ}
    (hμ : 1 ≤ μ) (hm : 0 < m) (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (hlam : 0 ≤ lam)
    (ue : Finset ℕ) :
    ∑ e ∈ ue,
      ∑ r ∈ Finset.range (μ + e),
        kappaMuSeriesCoeff κ (μ : ℝ) m avgSnr e * ((μ + e - 1).factorial : ℝ) /
          ((r.factorial : ℝ) * kappaMuRate κ (μ : ℝ) avgSnr ^ (μ + e - r)) *
          lam ^ r * Real.exp (-(kappaMuRate κ (μ : ℝ) avgSnr * lam)) ≤ 1 := by
  have hsum := hasSum_erlangTail_hop hμ hm hsnr hκ hlam
  refine (hsum.summable.sum_le_tsum ue fun e _ ↦ Finset.sum_nonneg fun r _ ↦ ?_).trans
    (hsum.tsum_eq ▸ kappaMuCCDFSeries_le_one (Nat.cast_pos.2 hμ) hm hsnr hκ lam)
  have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ) hm hsnr hκ e
  have := kappaMuRate_pos (Nat.cast_pos.2 hμ) hsnr hκ
  positivity

private lemma sum_kappaMuPdf_le {μ : ℕ} {κ m avgSnr lam : ℝ}
    (hμ : 1 ≤ μ) (hm : 0 < m) (hsnr : 0 < avgSnr) (hκ : 0 ≤ κ) (hlam : 0 < lam)
    (us : Finset ℕ) :
    ∑ s ∈ us,
      kappaMuSeriesCoeff κ (μ : ℝ) m avgSnr s *
        Real.exp (-(kappaMuRate κ (μ : ℝ) avgSnr * lam)) *
        lam ^ ((μ : ℝ) - 1 + (s : ℝ)) ≤
      kappaMuShadowedPDF κ (μ : ℝ) m avgSnr lam := by
  rw [kappaMuShadowedPDF_of_pos hlam]
  refine (summable_kappaMuPDFTerm hμ hm hsnr hκ hlam).sum_le_tsum us fun s _ ↦ ?_
  have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ) hm hsnr hκ s
  positivity

/-- Finite-sum bound for `dualHopBranch1Term` bounded by `kappaMuShadowedPDF` of the first hop. -/
theorem branch1_fin_sum_le {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (hlam : 0 < lam) (k : ℕ) (u : Finset (multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ)) :
    ∑ x ∈ u, dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam ≤
      kappaMuShadowedPDF κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam := by
  classical
  have hu_sub : u ⊆ (u.image Prod.fst) ×ˢ ((u.image fun x ↦ x.2.1) ×ˢ (u.image fun x ↦ x.2.2)) :=
    fun x hx ↦ Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx,
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩⟩
  have hsum_le : ∑ x ∈ u, dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1
      x.2.2 lam ≤
      (∑ g ∈ u.image Prod.fst,
        multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
          lam ^ multinomialPowerSum g.1 *
          Real.exp (-(multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
            (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1 * lam))) *
      (∑ s_2 ∈ u.image fun x ↦ x.2.1,
        kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 s_2 *
          Real.exp (-(kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 * lam)) *
          lam ^ ((μ_1 : ℝ) - 1 + (s_2 : ℝ))) *
      (∑ e_4 ∈ u.image fun x ↦ x.2.2,
        ∑ e_10 ∈ Finset.range (μ_2 + e_4),
          kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 e_4 * ((μ_2 + e_4 - 1).factorial : ℝ) /
            ((e_10.factorial : ℝ) * kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 ^ (μ_2 + e_4 - e_10)) *
            lam ^ e_10 * Real.exp (-(kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 * lam))) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun x _ _ ↦
      dualHopBranch1Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 hlam.le k x.1 x.2.1
        x.2.2).trans_eq ?_
    simp_rw [dualHopBranch1Term_eq_mul hμ_1 hμ_2 hκ_2 hsnr_2 hlam,
      Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hM_le := sum_multinomialPartition_le_one hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2
    hlam.le k (u.image Prod.fst)
  have hP1_le := sum_kappaMuPdf_le hμ_1 hm_1 hsnr_1 hκ_1 hlam (u.image fun x ↦ x.2.1)
  have hE2_le := sum_erlangTail_le_one hμ_2 hm_2 hsnr_2 hκ_2 hlam.le (u.image fun x ↦ x.2.2)
  have hP1_nn : 0 ≤ ∑ s_2 ∈ u.image fun x ↦ x.2.1,
      kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 s_2 *
        Real.exp (-(kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 * lam)) *
        lam ^ ((μ_1 : ℝ) - 1 + (s_2 : ℝ)) :=
    Finset.sum_nonneg fun s_2 _ ↦ by
      have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 s_2; positivity
  have hE2_nn : 0 ≤ ∑ e_4 ∈ u.image fun x ↦ x.2.2,
      ∑ e_10 ∈ Finset.range (μ_2 + e_4),
        kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 e_4 * ((μ_2 + e_4 - 1).factorial : ℝ) /
          ((e_10.factorial : ℝ) * kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 ^ (μ_2 + e_4 - e_10)) *
          lam ^ e_10 * Real.exp (-(kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 * lam)) :=
    Finset.sum_nonneg fun e_4 _ ↦ Finset.sum_nonneg fun e_10 _ ↦ by
      have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 e_4
      have := kappaMuRate_pos (Nat.cast_pos.2 hμ_2) hsnr_2 hκ_2
      positivity
  calc
    ∑ x ∈ u,
        dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam
    _ ≤ _ := hsum_le
    _ ≤ 1 * kappaMuShadowedPDF κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam * 1 :=
      mul_le_mul (mul_le_mul hM_le hP1_le hP1_nn zero_le_one) hE2_le hE2_nn
        (mul_nonneg zero_le_one
          (kappaMuShadowedPDF_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 lam))
    _ = kappaMuShadowedPDF κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam := by ring

/-- Finite-sum bound for `dualHopBranch2Term` bounded by `kappaMuShadowedPDF` of the second hop. -/
theorem branch2_fin_sum_le {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (hlam : 0 < lam) (k : ℕ) (u : Finset (multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ)) :
    ∑ x ∈ u, dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam ≤
      kappaMuShadowedPDF κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam := by
  classical
  have hu_sub : u ⊆ (u.image Prod.fst) ×ˢ ((u.image fun x ↦ x.2.1) ×ˢ (u.image fun x ↦ x.2.2)) :=
    fun x hx ↦ Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx,
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩⟩
  have hsum_le : ∑ x ∈ u, dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1
      x.2.2 lam ≤
      (∑ g ∈ u.image Prod.fst,
        multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
          lam ^ multinomialPowerSum g.1 *
          Real.exp (-(multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
            (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1 * lam))) *
      (∑ s_3 ∈ u.image fun x ↦ x.2.1,
        ∑ e_11 ∈ Finset.range (μ_1 + s_3),
          kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 s_3 * ((μ_1 + s_3 - 1).factorial : ℝ) /
            ((e_11.factorial : ℝ) * kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 ^ (μ_1 + s_3 - e_11)) *
            lam ^ e_11 * Real.exp (-(kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 * lam))) *
      (∑ e_5 ∈ u.image fun x ↦ x.2.2,
        kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 e_5 *
          Real.exp (-(kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 * lam)) *
          lam ^ ((μ_2 : ℝ) - 1 + (e_5 : ℝ))) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun x _ _ ↦
      dualHopBranch2Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 hlam.le k x.1 x.2.1
        x.2.2).trans_eq ?_
    simp_rw [dualHopBranch2Term_eq_mul hμ_1 hμ_2 hκ_1 hsnr_1 hlam,
      Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hM_le := sum_multinomialPartition_le_one hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2
    hlam.le k (u.image Prod.fst)
  have hE1_le := sum_erlangTail_le_one hμ_1 hm_1 hsnr_1 hκ_1 hlam.le (u.image fun x ↦ x.2.1)
  have hP2_le := sum_kappaMuPdf_le hμ_2 hm_2 hsnr_2 hκ_2 hlam (u.image fun x ↦ x.2.2)
  have hE1_nn : 0 ≤ ∑ s_3 ∈ u.image fun x ↦ x.2.1,
      ∑ e_11 ∈ Finset.range (μ_1 + s_3),
        kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 s_3 * ((μ_1 + s_3 - 1).factorial : ℝ) /
          ((e_11.factorial : ℝ) * kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 ^ (μ_1 + s_3 - e_11)) *
          lam ^ e_11 * Real.exp (-(kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 * lam)) :=
    Finset.sum_nonneg fun s_3 _ ↦ Finset.sum_nonneg fun e_11 _ ↦ by
      have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 s_3
      have := kappaMuRate_pos (Nat.cast_pos.2 hμ_1) hsnr_1 hκ_1
      positivity
  have hP2_nn : 0 ≤ ∑ e_5 ∈ u.image fun x ↦ x.2.2,
      kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 e_5 *
        Real.exp (-(kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 * lam)) *
        lam ^ ((μ_2 : ℝ) - 1 + (e_5 : ℝ)) :=
    Finset.sum_nonneg fun e_5 _ ↦ by
      have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 e_5; positivity
  calc
    ∑ x ∈ u,
        dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam
    _ ≤ _ := hsum_le
    _ ≤ 1 * 1 * kappaMuShadowedPDF κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam :=
      mul_le_mul (mul_le_mul hM_le hE1_le hE1_nn zero_le_one) hP2_le hP2_nn
        (mul_nonneg zero_le_one zero_le_one)
    _ = kappaMuShadowedPDF κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam := by ring

/-- Nonnegativity of `dualHopPartitionSeries`. -/
theorem dualHopPartitionSeries_nonneg {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ dualHopPartitionSeries μ_1 μ_2 k κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam :=
  add_nonneg
    (tsum_nonneg fun x ↦ dualHopBranch1Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2
      hlam k x.1 x.2.1 x.2.2)
    (tsum_nonneg fun x ↦ dualHopBranch2Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2
      hlam k x.1 x.2.1 x.2.2)

/-- Uniform upper bound of `dualHopPartitionSeries` by the sum of single-hop PDFs. -/
theorem dualHopPartitionSeries_le {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (hlam : 0 < lam) (k : ℕ) :
    dualHopPartitionSeries μ_1 μ_2 k κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam ≤
      kappaMuShadowedPDF κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam +
        kappaMuShadowedPDF κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam := by
  refine add_le_add ?_ ?_
  · exact Real.tsum_le_of_sum_le
      (fun x ↦ dualHopBranch1Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2
        hlam.le k x.1 x.2.1 x.2.2)
      (fun u ↦ branch1_fin_sum_le hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 hlam k u)
  · exact Real.tsum_le_of_sum_le
      (fun x ↦ dualHopBranch2Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2
        hlam.le k x.1 x.2.1 x.2.2)
      (fun u ↦ branch2_fin_sum_le hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 hlam k u)

private lemma tsum_partition_nested_eq {G : Type*} (c : ℝ)
    (f1 f2 : G × ℕ × ℕ → ℝ) (a1 a2 : G → ℕ → ℕ → ℝ)
    (hf1_nn : ∀ x, 0 ≤ f1 x) (hf2_nn : ∀ x, 0 ≤ f2 x)
    (hs1 : Summable f1) (hs2 : Summable f2)
    (ha1 : ∀ g s e, c * f1 (g, s, e) = a1 g s e)
    (ha2 : ∀ g s e, c * f2 (g, s, e) = a2 g s e) :
    (∑' g : G, ((∑' s : ℕ, ∑' e : ℕ, a1 g s e) + (∑' s : ℕ, ∑' e : ℕ, a2 g s e))) =
      c * ((∑' x : G × ℕ × ℕ, f1 x) + (∑' x : G × ℕ × ℕ, f2 x)) := by
  obtain ⟨hs1_in, hs1_out⟩ := (summable_prod_of_nonneg hf1_nn).1 hs1
  obtain ⟨hs2_in, hs2_out⟩ := (summable_prod_of_nonneg hf2_nn).1 hs2
  have hg : ∀ g : G,
      ((∑' s : ℕ, ∑' e : ℕ, a1 g s e) + (∑' s : ℕ, ∑' e : ℕ, a2 g s e)) =
        c * ((∑' p : ℕ × ℕ, f1 (g, p)) + (∑' p : ℕ × ℕ, f2 (g, p))) := by
    intro g
    have hs1_g := ((summable_prod_of_nonneg fun p : ℕ × ℕ ↦ hf1_nn (g, p)).1 (hs1_in g)).1
    have hs2_g := ((summable_prod_of_nonneg fun p : ℕ × ℕ ↦ hf2_nn (g, p)).1 (hs2_in g)).1
    rw [(hs1_in g).tsum_prod' hs1_g, (hs2_in g).tsum_prod' hs2_g,
      mul_add, ← tsum_mul_left, ← tsum_mul_left]
    congr 1
    · refine tsum_congr fun s ↦ ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun e ↦ (ha1 g s e).symm
    · refine tsum_congr fun s ↦ ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun e ↦ (ha2 g s e).symm
  rw [tsum_congr hg, tsum_mul_left, hs1_out.tsum_add hs2_out,
    hs1.tsum_prod' hs1_in, hs2.tsum_prod' hs2_in]

/-- Rewriting the nested partition-and-index series for weight `c` as
`c * dualHopPartitionSeries`. -/
theorem dualHopSeries_eq_partition {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (hlam : 0 < lam) (c : ℝ) (k : ℕ) :
    (∑' g : multinomialPartitionSet μ_1 μ_2 k,
      let w := c * multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1
      let rate := kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 + kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
        multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
          (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1
      let branch1 := ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑ e_10 ∈ Finset.range (μ_2 + e_4),
        w * receiverBranch1Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_2 e_4 e_10 *
          lam ^ (μ_1 + multinomialPowerSum g.1 + s_2 + e_10 - 1)
      let branch2 := ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑ e_11 ∈ Finset.range (μ_1 + s_3),
        w * receiverBranch2Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_3 e_5 e_11 *
          lam ^ (μ_2 + multinomialPowerSum g.1 + e_5 + e_11 - 1)
      (branch1 + branch2) * Real.exp (-(rate * lam))) =
    c * dualHopPartitionSeries μ_1 μ_2 k κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam := by
  have hs1 : Summable fun x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ ↦
      dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam :=
    summable_of_sum_le
      (fun x ↦ dualHopBranch1Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2
        hlam.le k x.1 x.2.1 x.2.2)
      (fun u ↦ branch1_fin_sum_le hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 hlam k u)
  have hs2 : Summable fun x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ ↦
      dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam :=
    summable_of_sum_le
      (fun x ↦ dualHopBranch2Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2
        hlam.le k x.1 x.2.1 x.2.2)
      (fun u ↦ branch2_fin_sum_le hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 hlam k u)
  have hpush : ∀ g : multinomialPartitionSet μ_1 μ_2 k,
      (((∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑ e_10 ∈ Finset.range (μ_2 + e_4),
            c * multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
              receiverBranch1Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_2 e_4 e_10 *
              lam ^ (μ_1 + multinomialPowerSum g.1 + s_2 + e_10 - 1)) +
          (∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑ e_11 ∈ Finset.range (μ_1 + s_3),
            c * multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
              receiverBranch2Coeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 s_3 e_5 e_11 *
              lam ^ (μ_2 + multinomialPowerSum g.1 + e_5 + e_11 - 1))) *
        Real.exp (-((kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 +
          kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 +
          multinomialRateSum (kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1)
            (kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2) g.1) * lam))) =
      (∑' s_2 : ℕ, ∑' e_4 : ℕ,
        c * dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g s_2 e_4 lam) +
      (∑' s_3 : ℕ, ∑' e_5 : ℕ,
        c * dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k g s_3 e_5 lam) := by
    intro g
    rw [add_mul, ← tsum_mul_right, ← tsum_mul_right]
    congr 1
    · refine tsum_congr fun s_2 ↦ ?_
      rw [← tsum_mul_right]
      refine tsum_congr fun e_4 ↦ ?_
      dsimp only [dualHopBranch1Term]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_10 _ ↦ ?_
      ring
    · refine tsum_congr fun s_3 ↦ ?_
      rw [← tsum_mul_right]
      refine tsum_congr fun e_5 ↦ ?_
      dsimp only [dualHopBranch2Term]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_11 _ ↦ ?_
      ring
  dsimp only
  simp_rw [hpush]
  rw [dualHopPartitionSeries]
  exact tsum_partition_nested_eq c _ _ _ _
    (fun x ↦ dualHopBranch1Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2
      hlam.le k x.1 x.2.1 x.2.2)
    (fun x ↦ dualHopBranch2Term_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2
      hlam.le k x.1 x.2.1 x.2.2)
    hs1 hs2 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma tsum_triple_factor_eq {G : Type*} (M : G → ℝ) (A B : ℕ → ℝ)
    (hM : ∀ g, 0 ≤ M g) (hA : ∀ s, 0 ≤ A s) (hB : ∀ e, 0 ≤ B e)
    (hsM : Summable M) (hsA : Summable A) (hsB : Summable B) :
    (∑' x : G × ℕ × ℕ, M x.1 * (A x.2.1 * B x.2.2)) =
      (∑' g : G, M g) * ((∑' s : ℕ, A s) * (∑' e : ℕ, B e)) := by
  have hsM_n : Summable fun g ↦ ‖M g‖ := hsM.congr fun g ↦ (Real.norm_of_nonneg (hM g)).symm
  have hsA_n : Summable fun s ↦ ‖A s‖ := hsA.congr fun s ↦ (Real.norm_of_nonneg (hA s)).symm
  have hsB_n : Summable fun e ↦ ‖B e‖ := hsB.congr fun e ↦ (Real.norm_of_nonneg (hB e)).symm
  have hsAB_n : Summable fun p : ℕ × ℕ ↦ ‖A p.1 * B p.2‖ :=
    (summable_mul_of_summable_norm hsA_n hsB_n).norm
  rw [← tsum_mul_tsum_of_summable_norm hsM_n hsAB_n,
    ← tsum_mul_tsum_of_summable_norm hsA_n hsB_n]

/-- Product identity `dualHopPartitionSeries μ_1 μ_2 k ... lam = dualHopPDF ... lam *
(kappaMuCCDFSeries ... lam * kappaMuCCDFSeries ... lam) ^ k` for `0 < lam`. -/
theorem dualHopPartitionSeries_eq_mul_pow {μ_1 μ_2 : ℕ}
    {κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam : ℝ}
    (hμ_1 : 1 ≤ μ_1) (hκ_1 : 0 ≤ κ_1) (hm_1 : 0 < m_1) (hsnr_1 : 0 < avgSnr_1)
    (hμ_2 : 1 ≤ μ_2) (hκ_2 : 0 ≤ κ_2) (hm_2 : 0 < m_2) (hsnr_2 : 0 < avgSnr_2)
    (hlam : 0 < lam) (k : ℕ) :
    dualHopPartitionSeries μ_1 μ_2 k κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 lam =
      dualHopPDF κ_1 (μ_1 : ℝ) m_1 avgSnr_1 κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam *
        (kappaMuCCDFSeries κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam *
          kappaMuCCDFSeries κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam) ^ k := by
  let rA : ℝ := kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1
  let rB : ℝ := kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2
  let M : multinomialPartitionSet μ_1 μ_2 k → ℝ := fun g ↦
    multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g.1 *
      lam ^ multinomialPowerSum g.1 * Real.exp (-(multinomialRateSum rA rB g.1 * lam))
  let P1 : ℕ → ℝ := fun s_2 ↦
    kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 s_2 * Real.exp (-(rA * lam)) *
      lam ^ ((μ_1 : ℝ) - 1 + (s_2 : ℝ))
  let E2 : ℕ → ℝ := fun e_4 ↦
    ∑ e_10 ∈ Finset.range (μ_2 + e_4),
      kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 e_4 * ((μ_2 + e_4 - 1).factorial : ℝ) /
        ((e_10.factorial : ℝ) * rB ^ (μ_2 + e_4 - e_10)) * lam ^ e_10 * Real.exp (-(rB * lam))
  let P2 : ℕ → ℝ := fun e_5 ↦
    kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 e_5 * Real.exp (-(rB * lam)) *
      lam ^ ((μ_2 : ℝ) - 1 + (e_5 : ℝ))
  let E1 : ℕ → ℝ := fun s_3 ↦
    ∑ e_11 ∈ Finset.range (μ_1 + s_3),
      kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 s_3 * ((μ_1 + s_3 - 1).factorial : ℝ) /
        ((e_11.factorial : ℝ) * rA ^ (μ_1 + s_3 - e_11)) * lam ^ e_11 * Real.exp (-(rA * lam))
  have hM_nn : ∀ g, 0 ≤ M g := fun g ↦ by
    have := multinomialTupleWeight_nonneg hμ_1 hκ_1 hm_1 hsnr_1 hμ_2 hκ_2 hm_2 hsnr_2 g.1
    positivity
  have hP1_nn : ∀ s, 0 ≤ P1 s := fun s ↦ by
    have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 s; positivity
  have hE2_nn : ∀ e, 0 ≤ E2 e := fun e ↦ Finset.sum_nonneg fun _ _ ↦ by
    have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 e
    have := kappaMuRate_pos (Nat.cast_pos.2 hμ_2) hsnr_2 hκ_2
    positivity
  have hP2_nn : ∀ e, 0 ≤ P2 e := fun e ↦ by
    have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_2) hm_2 hsnr_2 hκ_2 e; positivity
  have hE1_nn : ∀ s, 0 ≤ E1 s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ by
    have := kappaMuSeriesCoeff_nonneg (Nat.cast_pos.2 hμ_1) hm_1 hsnr_1 hκ_1 s
    have := kappaMuRate_pos (Nat.cast_pos.2 hμ_1) hsnr_1 hκ_1
    positivity
  have hM_sum := hasSum_multinomialPartition hμ_1 hm_1 hsnr_1 hκ_1 hμ_2 hm_2 hsnr_2 hκ_2 hlam.le k
  have hP1_sum : HasSum P1 (kappaMuShadowedPDF κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam) := by
    rw [kappaMuShadowedPDF_of_pos hlam]
    exact (summable_kappaMuPDFTerm hμ_1 hm_1 hsnr_1 hκ_1 hlam).hasSum
  have hP2_sum : HasSum P2 (kappaMuShadowedPDF κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam) := by
    rw [kappaMuShadowedPDF_of_pos hlam]
    exact (summable_kappaMuPDFTerm hμ_2 hm_2 hsnr_2 hκ_2 hlam).hasSum
  have hE2_sum := hasSum_erlangTail_hop hμ_2 hm_2 hsnr_2 hκ_2 hlam.le
  have hE1_sum := hasSum_erlangTail_hop hμ_1 hm_1 hsnr_1 hκ_1 hlam.le
  have hb1_eq : (∑' x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ,
        dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam) =
      (kappaMuCCDFSeries κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam *
          kappaMuCCDFSeries κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam) ^ k *
        (kappaMuShadowedPDF κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam *
          kappaMuCCDFSeries κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam) := by
    have hcongr :
        (∑' x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ,
          dualHopBranch1Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam) =
        ∑' x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ, M x.1 * (P1 x.2.1 * E2 x.2.2) :=
      tsum_congr fun x ↦ dualHopBranch1Term_eq_mul hμ_1 hμ_2 hκ_2 hsnr_2 hlam k x.1 x.2.1 x.2.2
    rw [hcongr, tsum_triple_factor_eq M P1 E2 hM_nn hP1_nn hE2_nn
      hM_sum.summable hP1_sum.summable hE2_sum.summable,
      hM_sum.tsum_eq, hP1_sum.tsum_eq, hE2_sum.tsum_eq]
  have hb2_eq : (∑' x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ,
        dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam) =
      (kappaMuCCDFSeries κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam *
          kappaMuCCDFSeries κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam) ^ k *
        (kappaMuShadowedPDF κ_2 (μ_2 : ℝ) m_2 avgSnr_2 lam *
          kappaMuCCDFSeries κ_1 (μ_1 : ℝ) m_1 avgSnr_1 lam) := by
    have hcongr :
        (∑' x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ,
          dualHopBranch2Term μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 k x.1 x.2.1 x.2.2 lam) =
        ∑' x : multinomialPartitionSet μ_1 μ_2 k × ℕ × ℕ, M x.1 * (E1 x.2.1 * P2 x.2.2) :=
      tsum_congr fun x ↦ dualHopBranch2Term_eq_mul hμ_1 hμ_2 hκ_1 hsnr_1 hlam k x.1 x.2.1 x.2.2
    rw [hcongr, tsum_triple_factor_eq M E1 P2 hM_nn hE1_nn hP2_nn
      hM_sum.summable hE1_sum.summable hP2_sum.summable,
      hM_sum.tsum_eq, hE1_sum.tsum_eq, hP2_sum.tsum_eq]
    ring
  rw [dualHopPartitionSeries, hb1_eq, hb2_eq, dualHopPDF_apply]
  ring

/-- Expansion of `minReceiverPDFSeries` as a finite double sum over `dualHopPartitionSeries`. -/
theorem minReceiverPDFSeries_eq_sum {P Q G_Q μ_a μ_b : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam : ℝ}
    (hGQ : 1 ≤ G_Q) (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hm_a : 0 < m_a) (hm_b : 0 < m_b)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hlam : 0 < lam) :
    minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam =
      ∑ e_8 ∈ Finset.range Q, ∑ e_9 ∈ Finset.range (P + P * e_8),
        ((P : ℝ) * (Q : ℝ) * multicastBinomCoeff P Q e_8 e_9) *
          dualHopPartitionSeries μ_a (G_Q * μ_b) e_9 κ_a m_a avgSnr_sa
            κ_b ((G_Q : ℝ) * m_b) avgSnr_ab lam := by
  have hμ_btot : 1 ≤ G_Q * μ_b := Nat.mul_pos hGQ hμ_b
  have hm_btot : 0 < (G_Q : ℝ) * m_b := mul_pos (Nat.cast_pos.2 hGQ) hm_b
  rw [minReceiverPDFSeries_of_pos _ _ _ _ _ _ _ _ _ _ _ hlam]
  refine Finset.sum_congr rfl fun e_8 _ ↦ Finset.sum_congr rfl fun e_9 _ ↦ ?_
  exact dualHopSeries_eq_partition hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b hm_btot hsnr_ab hlam
    ((P : ℝ) * (Q : ℝ) * multicastBinomCoeff P Q e_8 e_9) e_9

/-- Expansion of `maxEavesdropperPDFSeries` as a finite sum over `dualHopPartitionSeries`. -/
theorem maxEavesdropperPDFSeries_eq_sum {P W G_W μ_a μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam : ℝ}
    (hGW : 1 ≤ G_W) (hμ_a : 1 ≤ μ_a) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_c : 0 ≤ κ_c) (hm_a : 0 < m_a) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ac : 0 < avgSnr_ac) (hlam : 0 < lam) :
    maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam =
      ∑ e_14 ∈ Finset.range (P * W),
        ((P : ℝ) * (W : ℝ) * eavesdropperBinomCoeff P W e_14) *
          dualHopPartitionSeries μ_a (G_W * μ_c) e_14 κ_a m_a avgSnr_sa
            κ_c ((G_W : ℝ) * m_c) avgSnr_ac lam := by
  have hμ_ctot : 1 ≤ G_W * μ_c := Nat.mul_pos hGW hμ_c
  have hm_ctot : 0 < (G_W : ℝ) * m_c := mul_pos (Nat.cast_pos.2 hGW) hm_c
  rw [maxEavesdropperPDFSeries_of_pos _ _ _ _ _ _ _ _ _ _ _ hlam]
  refine Finset.sum_congr rfl fun e_14 _ ↦ ?_
  exact dualHopSeries_eq_partition hμ_a hκ_a hm_a hsnr_sa hμ_ctot hκ_c hm_ctot hsnr_ac hlam
    ((P : ℝ) * (W : ℝ) * eavesdropperBinomCoeff P W e_14) e_14

/-! ### Exact Order-Statistic Series Expansions (Eqs. (28)–(41)) -/

private lemma one_sub_pow_eq_sum (x : ℝ) (n : ℕ) :
    (1 - x) ^ n = ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * x ^ k := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow, one_pow, mul_one]
  ring

/-- Exact binomial-multinomial Erlang series expansion of the worst-case multicast receiver
order-statistic PDF `minReceiverPDFOrderStat` (Eqs. (28)–(35)) for `1 ≤ P, Q, G_Q`,
positive integer cluster counts `μ_a, μ_b ≥ 1`, and `0 < lam`. -/
theorem minReceiverPDFOrderStat_eq_series {P Q G_Q μ_a μ_b : ℕ}
    {κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hGQ : 1 ≤ G_Q) (hμ_a : 1 ≤ μ_a) (hμ_b : 1 ≤ μ_b)
    (hκ_a : 0 ≤ κ_a) (hκ_b : 0 ≤ κ_b) (hm_a : 0 < m_a) (hm_b : 0 < m_b)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ab : 0 < avgSnr_ab) (hlam : 0 < lam) :
    minReceiverPDFOrderStat P Q G_Q κ_a (μ_a : ℝ) m_a avgSnr_sa κ_b (μ_b : ℝ) m_b avgSnr_ab lam =
      minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam := by
  have hμ_btot : 1 ≤ G_Q * μ_b := Nat.mul_pos hGQ hμ_b
  have hm_btot : 0 < (G_Q : ℝ) * m_b := mul_pos (Nat.cast_pos.2 hGQ) hm_b
  set x : ℝ :=
    kappaMuCCDFSeries κ_a (μ_a : ℝ) m_a avgSnr_sa lam *
      kappaMuCCDFSeries κ_b ((G_Q * μ_b : ℕ) : ℝ) ((G_Q : ℝ) * m_b) avgSnr_ab lam
  have hcast_b : ((G_Q : ℝ) * (μ_b : ℝ)) = ((G_Q * μ_b : ℕ) : ℝ) := by push_cast; ring
  have h1 :
      minReceiverPDFOrderStat P Q G_Q κ_a (μ_a : ℝ) m_a avgSnr_sa κ_b (μ_b : ℝ) m_b avgSnr_ab lam =
        (P : ℝ) * (Q : ℝ) *
          dualHopPDF κ_a (μ_a : ℝ) m_a avgSnr_sa κ_b ((G_Q * μ_b : ℕ) : ℝ) ((G_Q : ℝ) * m_b)
            avgSnr_ab lam *
          ((1 - x) ^ (P - 1) * (1 - (1 - x) ^ P) ^ (Q - 1)) := by
    rw [minReceiverPDFOrderStat_apply, bestRelayPDF_apply, bestRelayCDF_apply, dualHopCDF_apply]
    dsimp only [x]
    rw [hcast_b]
    ring
  have hQsub : (Q - 1) + 1 = Q := Nat.sub_add_cancel hQ
  have hbinom :
      (1 - x) ^ (P - 1) * (1 - (1 - x) ^ P) ^ (Q - 1) =
        ∑ e_8 ∈ Finset.range Q, ∑ e_9 ∈ Finset.range (P + P * e_8),
          multicastBinomCoeff P Q e_8 e_9 * x ^ e_9 := by
    rw [one_sub_pow_eq_sum ((1 - x) ^ P) (Q - 1), hQsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_8 _ ↦ ?_
    have hexp : P - 1 + P * e_8 = P + P * e_8 - 1 := by omega
    have hPsub : (P + P * e_8 - 1) + 1 = P + P * e_8 := by omega
    calc (1 - x) ^ (P - 1) *
          ((-1 : ℝ) ^ e_8 * ((Q - 1).choose e_8 : ℝ) * ((1 - x) ^ P) ^ e_8)
      _ = (-1 : ℝ) ^ e_8 * ((Q - 1).choose e_8 : ℝ) * (1 - x) ^ (P - 1 + P * e_8) := by
          rw [← pow_mul, pow_add]; ring
      _ = (-1 : ℝ) ^ e_8 * ((Q - 1).choose e_8 : ℝ) *
            ∑ e_9 ∈ Finset.range (P + P * e_8),
              (-1 : ℝ) ^ e_9 * ((P + P * e_8 - 1).choose e_9 : ℝ) * x ^ e_9 := by
          rw [hexp, one_sub_pow_eq_sum x (P + P * e_8 - 1), hPsub]
      _ = ∑ e_9 ∈ Finset.range (P + P * e_8), multicastBinomCoeff P Q e_8 e_9 * x ^ e_9 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e_9 _ ↦ ?_
          rw [multicastBinomCoeff_apply, pow_add]
          ring
  rw [h1, hbinom,
    minReceiverPDFSeries_eq_sum hGQ hμ_a hμ_b hκ_a hκ_b hm_a hm_b hsnr_sa hsnr_ab hlam,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e_8 _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e_9 _ ↦ ?_
  rw [dualHopPartitionSeries_eq_mul_pow hμ_a hκ_a hm_a hsnr_sa hμ_btot hκ_b hm_btot
    hsnr_ab hlam e_9]
  dsimp only [x]
  ring

/-- Exact binomial-multinomial Erlang series expansion of the best-case eavesdropper
order-statistic PDF `maxEavesdropperPDFOrderStat` (Eqs. (36)–(41)) for
`1 ≤ P, W, G_W`, positive integer cluster counts `μ_a, μ_c ≥ 1`, and `0 < lam`. -/
theorem maxEavesdropperPDFOrderStat_eq_series {P W G_W μ_a μ_c : ℕ}
    {κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam : ℝ}
    (hP : 1 ≤ P) (hW : 1 ≤ W) (hGW : 1 ≤ G_W) (hμ_a : 1 ≤ μ_a) (hμ_c : 1 ≤ μ_c)
    (hκ_a : 0 ≤ κ_a) (hκ_c : 0 ≤ κ_c) (hm_a : 0 < m_a) (hm_c : 0 < m_c)
    (hsnr_sa : 0 < avgSnr_sa) (hsnr_ac : 0 < avgSnr_ac) (hlam : 0 < lam) :
    maxEavesdropperPDFOrderStat P W G_W κ_a (μ_a : ℝ) m_a avgSnr_sa κ_c (μ_c : ℝ) m_c
        avgSnr_ac lam =
      maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam := by
  have hμ_ctot : 1 ≤ G_W * μ_c := Nat.mul_pos hGW hμ_c
  have hm_ctot : 0 < (G_W : ℝ) * m_c := mul_pos (Nat.cast_pos.2 hGW) hm_c
  set x : ℝ :=
    kappaMuCCDFSeries κ_a (μ_a : ℝ) m_a avgSnr_sa lam *
      kappaMuCCDFSeries κ_c ((G_W * μ_c : ℕ) : ℝ) ((G_W : ℝ) * m_c) avgSnr_ac lam
  have hcast_c : ((G_W : ℝ) * (μ_c : ℝ)) = ((G_W * μ_c : ℕ) : ℝ) := by push_cast; ring
  have hexp : P - 1 + P * (W - 1) = P * W - 1 := by
    have h1 : P * (W - 1) = P * W - P * 1 := Nat.mul_sub_left_distrib P W 1
    have hP_le : P ≤ P * W := Nat.le_mul_of_pos_right P (Nat.pos_of_ne_zero (by omega))
    omega
  have hPWsub : (P * W - 1) + 1 = P * W := Nat.sub_add_cancel (Nat.mul_pos hP hW)
  have h1 :
      maxEavesdropperPDFOrderStat P W G_W κ_a (μ_a : ℝ) m_a avgSnr_sa κ_c (μ_c : ℝ) m_c
          avgSnr_ac lam =
        (P : ℝ) * (W : ℝ) *
          dualHopPDF κ_a (μ_a : ℝ) m_a avgSnr_sa κ_c ((G_W * μ_c : ℕ) : ℝ) ((G_W : ℝ) * m_c)
            avgSnr_ac lam *
          (1 - x) ^ (P * W - 1) := by
    rw [maxEavesdropperPDFOrderStat_apply, bestRelayPDF_apply, bestRelayCDF_apply, dualHopCDF_apply]
    dsimp only [x]
    rw [hcast_c, ← hexp, pow_add, pow_mul]
    ring
  rw [h1, one_sub_pow_eq_sum x (P * W - 1), hPWsub,
    maxEavesdropperPDFSeries_eq_sum hGW hμ_a hμ_c hκ_a hκ_c hm_a hm_c hsnr_sa hsnr_ac hlam,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e_14 _ ↦ ?_
  rw [dualHopPartitionSeries_eq_mul_pow hμ_a hκ_a hm_a hsnr_sa hμ_ctot hκ_c hm_ctot
    hsnr_ac hlam e_14, eavesdropperBinomCoeff_apply]
  dsimp only [x]
  ring

/-! ### Counterexample for Eq. (31), Line 397 -/

/-- Concrete unit-parameter counterexample showing that the un-repaired second-branch coefficient
`receiverBranch2CoeffRaw` (Eq. (31), line 397 of `main.tex`, which writes
$\Gamma(e_5 + \mu_a)$ instead of $\Gamma(s_3 + \mu_a)$ in $\lambda_{e_{11}}$) disagrees with
`receiverBranch2Coeff` at
$(\mu_a, \mu_{b,\mathrm{tot}}, \kappa_a, m_a, \bar{\lambda}_{sa}, \kappa_b, m_b, \bar{\lambda}_{ab})
= (1, 1, 1, 1, 1, 0, 1, 1)$ and $(s_3, e_5, e_{11}) = (2, 0, 0)$. -/
theorem receiverBranch2CoeffRaw_ne_receiverBranch2Coeff :
    receiverBranch2CoeffRaw 1 1 1 1 1 0 1 1 2 0 0 ≠
      receiverBranch2Coeff 1 1 1 1 1 0 1 1 2 0 0 := by
  have hG3 : Real.Gamma (1 + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG1 : Real.Gamma (1 + (0 : ℕ)) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [receiverBranch2CoeffRaw_apply, receiverBranch2Coeff_apply]
  simp only [kappaMuSeriesCoeff_apply, kappaMuAlpha1_apply, kappaMuRate_apply, kappaMuAlpha3_apply,
    Nat.cast_one, Real.rpow_one, Real.Gamma_one, mul_one, one_mul, div_one, add_zero,
    Nat.factorial_zero, Nat.factorial_two, Nat.cast_ofNat, pow_zero,
    mul_zero, zero_add, mul_div_mul_left _ _ hG3, div_self hG1]
  norm_num

end Papers.arxiv_2106_08810

end
