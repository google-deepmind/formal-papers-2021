module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Julian Sahasrabudhe,
   "Anti-concentration of random variables from zero-free regions", arXiv:2102.07699,
   https://arxiv.org/abs/2102.07699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07699.CumulantSeries
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantitative Bergweiler--Eremenko--Sokal Cumulant Domination

This module proves the quantitative cumulant domination theorem bounding all normalized cumulants
$|a_j|$ ($j \geq 2$) in terms of $|a_2|$ at scale $s_* > s \cdot 2^{-6(L+1)}$ whenever a potential
$u$ is weakly positive, conjugate-symmetric, and harmonic on $B(1, 2s)$ ($s > 0$) and satisfies
the finite-cutoff tail bound $\sum_{j > L} |a_j| s^j \leq \sum_{j = 2}^L |a_j| s^j$ for $L > 2$,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_07699.lem_BES` — quantitative domination of $|a_j|$ by $|a_2|$ at scale
  $s_* > s \cdot 2^{-6(L+1)}$ from weak positivity, symmetry, harmonicity on $B(1, 2s)$, and
  cutoff tail control in `ℝ≥0∞`.
* `Papers.arxiv_2102_07699.lem_BES_of_summable` — real-`tsum` specialization of `lem_BES` under
  explicit absolute summability.

## Source correspondence

Formalizes the quantitative cumulant domination lemma (Lemma 9) in Section 3 of Michelen and
Sahasrabudhe, *Anti-concentration of random variables from zero-free regions*, `arXiv:2102.07699`
(*Discrete Analysis* 2022:13, `DOI: 10.19086/da.38590`).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2102_07699

private lemma analyticOnNhd_iteratedDeriv {U : Set ℂ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (j : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv j F) U := by
  rw [iteratedDeriv_eq_iterate]
  exact hF.iterated_deriv j

/-! ### Small-$s$ Cumulant Domination ($0 < s \leq 1$) -/

private lemma lem_BES_small {s : ℝ} {L : ℕ} {u : ℂ → ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hL : 2 < L)
    (hwp : IsWeaklyPositiveOnSet u (Metric.ball (1 : ℂ) (2 * s)))
    (hsym : IsSymmetricOnSet u (Metric.ball (1 : ℂ) (2 * s)))
    (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.ball (1 : ℂ) (2 * s)))
    (hsumm : Summable (fun j : ℕ ↦ |normalizedCumulant u (j + (L + 1))| * s ^ (j + (L + 1))))
    (hcut : (∑' j : ℕ, |normalizedCumulant u (j + (L + 1))| * s ^ (j + (L + 1))) ≤
      ∑ m ∈ Finset.Icc 2 L, |normalizedCumulant u m| * s ^ m)
    (hne_zero : ∃ m ∈ Finset.Icc 2 L, normalizedCumulant u m ≠ 0) :
    ∃ rStar : ℝ,
      (s / (64 * (L : ℝ))) * (49 : ℝ) ^ (-(L - 2 : ℤ)) ≤ rStar ∧
      rStar ≤ s / (64 * (L : ℝ)) ∧
      ∀ j : ℕ, 2 ≤ j → rStar ^ (j - 2) * |normalizedCumulant u j| ≤ |normalizedCumulant u 2| := by
  set a : ℕ → ℝ := normalizedCumulant u
  have hexp_ball : ∀ w ∈ Metric.ball (0 : ℂ) s, Complex.exp w ∈ Metric.ball (1 : ℂ) (2 * s) :=
    fun w hw ↦ by
      have hw_lt : ‖w‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (Complex.norm_exp_sub_one_le (le_trans hw_lt.le hs1)) (by linarith)
  have hharm_exp :
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ ↦ u (Complex.exp w)) (Metric.ball 0 s) := by
    obtain ⟨F, hF_ana, hF_re⟩ :=
      InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hharm
    refine fun w hw ↦ (InnerProductSpace.harmonicAt_congr_nhds
      (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hw) fun ζ hζ ↦
        (hF_re (hexp_ball ζ hζ)).symm)).mpr
      ((hF_ana _ (hexp_ball w hw)).comp (Complex.differentiable_exp.analyticAt w)).harmonicAt_re
  have hsym_exp : ∀ w ∈ Metric.ball (0 : ℂ) s,
      u (Complex.exp (starRingEnd ℂ w)) = u (Complex.exp w) := fun w hw ↦ by
    have hw' : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) s := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hw
    rw [Complex.exp_conj]
    exact (isSymmetricOnSet_iff.mp hsym (Complex.exp w) (hexp_ball w hw)
      (by rw [← Complex.exp_conj]; exact hexp_ball _ hw')).symm
  obtain ⟨_, _, _, _, _, _, _, hre_hasSum, habs_summ⟩ :=
    exists_analytic_cumulant_series hs hharm_exp hsym_exp
  set P : ℝ → ℝ → ℝ := fun r θ ↦
    u (Complex.exp ((r * Real.cos θ : ℝ) : ℂ)) -
      u (Complex.exp ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
  have havg_series : ∀ {r : ℝ}, 0 < r → r < s → ∀ {ψ : ℝ → ℝ}, Continuous ψ →
      (∀ θ : ℝ, 0 ≤ ψ θ) → (∃ B : ℝ, 0 ≤ B ∧ ∀ θ : ℝ, ψ θ ≤ B) →
      0 ≤ ∑' j : ℕ, a (j + 2) * r ^ (j + 2) *
        trigAvg (fun θ : ℝ ↦
          (Real.cos θ ^ (j + 2) - Real.cos (((j + 2 : ℕ) : ℝ) * θ)) * ψ θ) := by
    intro r hr0 hrs ψ hψ_cont hψ_nn ⟨B, hB0, hψB⟩
    have hw_exp : ∀ θ : ℝ, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) s :=
      fun θ ↦ by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr0, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hrs
    have hP_nn : ∀ θ : ℝ, 0 ≤ P r θ := fun θ ↦ by
      have hre : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = r * Real.cos θ := by
        rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul, Complex.add_re,
          Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
      have hle := isWeaklyPositiveOnSet_iff.mp hwp _ (hexp_ball _ (hw_exp θ))
      rw [Complex.norm_exp, hre, Complex.ofReal_exp] at hle
      exact sub_nonneg.mpr hle
    have hP_sum : ∀ θ : ℝ, HasSum (fun j : ℕ ↦ a (j + 2) * r ^ (j + 2) *
        (Real.cos θ ^ (j + 2) - Real.cos (((j + 2 : ℕ) : ℝ) * θ))) (P r θ) := fun θ ↦ by
      have hw1 : ((r * Real.cos θ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) s := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos hr0]
        exact lt_of_le_of_lt (mul_le_of_le_one_right hr0.le (Real.abs_cos_le_one θ)) hrs
      have hdiff := (hre_hasSum _ hw1).sub (hre_hasSum _ (hw_exp θ))
      rw [show (u (Complex.exp ((r * Real.cos θ : ℝ) : ℂ)) - u 1) -
          (u (Complex.exp ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - u 1) = P r θ by
        simp only [P]; ring] at hdiff
      have hcongr : ∀ m : ℕ,
          normalizedCumulant u (m + 1) * ((((r * Real.cos θ : ℝ) : ℂ) ^ (m + 1)).re) -
            normalizedCumulant u (m + 1) *
              (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (m + 1)).re =
          a (m + 1) * r ^ (m + 1) *
            (Real.cos θ ^ (m + 1) - Real.cos (((m + 1 : ℕ) : ℝ) * θ)) := fun m ↦ by
        have hre1 : ((((r * Real.cos θ : ℝ) : ℂ) ^ (m + 1)).re) =
            r ^ (m + 1) * Real.cos θ ^ (m + 1) := by
          rw [← Complex.ofReal_pow, Complex.ofReal_re, mul_pow]
        have hre2 : (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (m + 1)).re =
            r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
          rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
            show ((m + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
              ((((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul, Complex.add_re,
            Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
        rw [hre1, hre2]
        simp only [a]
        ring
      have hshift := (hasSum_nat_add_iff' 1).mpr (hdiff.congr_fun fun m ↦ (hcongr m).symm)
      simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul, pow_one, sub_self,
        mul_zero, sub_zero] at hshift
      simpa [Nat.add_assoc] using hshift
    have hsumm_r : Summable (fun j : ℕ ↦ |a (j + 2)| * r ^ (j + 2)) := by
      simpa [a, Nat.add_assoc] using (summable_nat_add_iff 1).mpr (habs_summ r hr0.le hrs)
    set F_n : ℕ → C(ℝ, ℝ) := fun j ↦
      ⟨fun θ : ℝ ↦ a (j + 2) * r ^ (j + 2) *
        (Real.cos θ ^ (j + 2) - Real.cos (((j + 2 : ℕ) : ℝ) * θ)) * ψ θ, by fun_prop⟩
    let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩
    have hsumm_norm : Summable (fun j : ℕ ↦ ‖(F_n j).restrict K‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦
        (ContinuousMap.norm_le _ (by positivity)).mpr fun θ ↦ by
          simp only [ContinuousMap.restrict_apply, F_n, ContinuousMap.coe_mk, Real.norm_eq_abs,
            abs_mul, abs_of_pos (pow_pos hr0 _), abs_of_nonneg (hψ_nn _)]
          have htri : |Real.cos (θ : ℝ) ^ (j + 2) - Real.cos (((j + 2 : ℕ) : ℝ) * (θ : ℝ))| ≤ 2 :=
            (abs_sub _ _).trans (by
              rw [abs_pow]
              linarith [pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one (θ : ℝ)) (n := j + 2),
                Real.abs_cos_le_one (((j + 2 : ℕ) : ℝ) * (θ : ℝ))])
          calc |a (j + 2)| * r ^ (j + 2) *
                |Real.cos (θ : ℝ) ^ (j + 2) - Real.cos (((j + 2 : ℕ) : ℝ) * (θ : ℝ))| * ψ θ
              ≤ |a (j + 2)| * r ^ (j + 2) * 2 * B := mul_le_mul (mul_le_mul_of_nonneg_left htri
                  (by positivity)) (hψB _) (hψ_nn _) (by positivity)
            _ = 2 * B * (|a (j + 2)| * r ^ (j + 2)) := by ring) (hsumm_r.mul_left (2 * B))
    have hval_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' j : ℕ, F_n j θ := by
      refine mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) ?_
      have hcongr : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          (∑' j : ℕ, F_n j θ) = P r θ * ψ θ := fun θ _ ↦
        ((hP_sum θ).mul_right (ψ θ)).tsum_eq
      rw [intervalIntegral.integral_congr hcongr]
      exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
        mul_nonneg (hP_nn θ) (hψ_nn θ)
    rw [← ((intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsumm_norm).mul_left
      (2 * Real.pi)⁻¹).tsum_eq] at hval_nn
    refine hval_nn.trans_eq (tsum_congr fun j ↦ ?_)
    simp only [trigAvg_def, F_n, ContinuousMap.coe_mk]
    rw [show (fun θ : ℝ ↦ a (j + 2) * r ^ (j + 2) *
        (Real.cos θ ^ (j + 2) - Real.cos (((j + 2 : ℕ) : ℝ) * θ)) * ψ θ) =
      fun θ : ℝ ↦ (a (j + 2) * r ^ (j + 2)) *
        ((Real.cos θ ^ (j + 2) - Real.cos (((j + 2 : ℕ) : ℝ) * θ)) * ψ θ) by ext θ; ring,
      intervalIntegral.integral_const_mul]
    ring
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  set r₀ : ℝ := s / (64 * (L : ℝ))
  have hr₀_pos : 0 < r₀ := div_pos hs (by positivity)
  have hr₀_lt_s : r₀ < s := div_lt_self hs (by
    have : (3 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
    linarith)
  set rad : ℕ → ℝ := fun m ↦ r₀ * (7 : ℝ) ^ (-(m : ℤ))
  have hrad_pos : ∀ m : ℕ, 0 < rad m := fun _ ↦ mul_pos hr₀_pos (by positivity)
  have hrad_le_r₀ : ∀ m : ℕ, rad m ≤ r₀ := fun _ ↦ mul_le_of_le_one_right hr₀_pos.le (by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have hIcc_ne : (Finset.Icc 2 L).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  let F_sup : ℝ → ℝ := fun r ↦ (Finset.Icc 2 L).sup' hIcc_ne (fun j ↦ |a j| * r ^ j)
  let k_max : ℝ → ℕ := fun r ↦
    let S := (Finset.Icc 2 L).filter (fun j ↦ |a j| * r ^ j = F_sup r)
    have hS : S.Nonempty := by
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hIcc_ne (fun j ↦ |a j| * r ^ j)
      exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hj₀_eq.symm⟩⟩
    S.max' hS
  have hk_spec : ∀ r : ℝ, k_max r ∈ Finset.Icc 2 L ∧ |a (k_max r)| * r ^ (k_max r) = F_sup r :=
    fun r ↦ Finset.mem_filter.mp (Finset.max'_mem _ _)
  by_cases hex_two : ∃ i : Fin (L - 1), k_max (rad (2 * i.val)) = 2
  · obtain ⟨i, hi_eq⟩ := hex_two
    set rStar : ℝ := rad (2 * i.val)
    have hrStar_pos : 0 < rStar := hrad_pos (2 * i.val)
    refine ⟨rStar, ?_, hrad_le_r₀ _, ?_⟩
    · simp only [rStar, rad]
      refine mul_le_mul_of_nonneg_left ?_ hr₀_pos.le
      have h49 : (49 : ℝ) ^ (-(L - 2 : ℤ)) = (7 : ℝ) ^ (-(2 * (L - 2) : ℤ)) := by
        rw [show (49 : ℝ) = (7 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast (7 : ℝ) 2, ← zpow_mul]
        congr 1
        push_cast
        ring
      rw [h49]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · refine tail_domination_from_head hs hL hrStar_pos (hrad_le_r₀ _) hsumm hcut fun m hm ↦ ?_
      obtain ⟨hm2, _⟩ := Finset.mem_Icc.mp hm
      have hle_F : |a m| * rStar ^ m ≤ |a 2| * rStar ^ 2 :=
        (Finset.le_sup' (fun j ↦ |a j| * rStar ^ j) hm).trans_eq
          (by simpa [hi_eq] using (hk_spec rStar).2.symm)
      rw [show rStar ^ m = rStar ^ (m - 2) * rStar ^ 2 by
        rw [← pow_add, Nat.sub_add_cancel hm2]] at hle_F
      exact le_of_mul_le_mul_right
        (show (rStar ^ (m - 2) * |a m|) * rStar ^ 2 ≤ |a 2| * rStar ^ 2 by linarith)
        (sq_pos_of_pos hrStar_pos)
  · push Not at hex_two
    have hmaps : Set.MapsTo (fun i : Fin (L - 1) ↦ k_max (rad (2 * i.val)))
        (Finset.univ : Finset (Fin (L - 1))) (Finset.Icc 3 L) := fun i _ ↦ by
      obtain ⟨h2, hL_le⟩ := Finset.mem_Icc.mp (hk_spec (rad (2 * i.val))).1
      have hne2 := hex_two i
      dsimp only
      exact Finset.mem_Icc.mpr ⟨by omega, hL_le⟩
    have hcard_lt : (Finset.Icc 3 L).card < (Finset.univ : Finset (Fin (L - 1))).card := by
      rw [Nat.card_Icc, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i₁, _, i₂, _, hne_i, heq_k⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
    obtain ⟨p, q, hpq, hk_eq⟩ : ∃ p q : Fin (L - 1), p.val < q.val ∧
        k_max (rad (2 * p.val)) = k_max (rad (2 * q.val)) := by
      rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
      · exact ⟨i₁, i₂, hlt, heq_k⟩
      · exact False.elim (hne_i (Fin.ext heq))
      · exact ⟨i₂, i₁, hgt, heq_k.symm⟩
    set k : ℕ := k_max (rad (2 * p.val))
    obtain ⟨hk3, hkL⟩ := Finset.mem_Icc.mp (hmaps (Finset.mem_univ p))
    dsimp only at hk3 hkL
    set r : ℝ := rad (p.val + q.val)
    have hr_pos : 0 < r := hrad_pos _
    have hr_le_r₀ : r ≤ r₀ := hrad_le_r₀ _
    have hr_lt_s : r < s := lt_of_le_of_lt hr_le_r₀ hr₀_lt_s
    set d : ℕ := q.val - p.val
    have hrad_p : rad (2 * p.val) = r * (7 : ℝ) ^ d := by
      simp only [rad, r, mul_assoc, ← zpow_natCast (7 : ℝ) d,
        ← zpow_add₀ (by norm_num : (7 : ℝ) ≠ 0)]
      congr 2
      simp only [d]
      omega
    have hrad_q : rad (2 * q.val) = r * ((7 : ℝ) ^ d)⁻¹ := by
      simp only [rad, r, mul_assoc, ← zpow_natCast (7 : ℝ) d, ← zpow_neg,
        ← zpow_add₀ (by norm_num : (7 : ℝ) ≠ 0)]
      congr 2
      simp only [d]
      omega
    have hak_pos : 0 < |a k| * r ^ k := by
      obtain ⟨m₀, hm₀, hm₀_ne⟩ := hne_zero
      have hFp := lt_of_lt_of_le (mul_pos (abs_pos.mpr hm₀_ne) (pow_pos (hrad_pos _) m₀))
        (Finset.le_sup' (fun j ↦ |a j| * (rad (2 * p.val)) ^ j) hm₀)
      have hp_spec := (hk_spec (rad (2 * p.val))).2
      have hak_ne : |a k| ≠ 0 := fun h0 ↦ by simp [k, h0] at hp_spec; linarith
      exact mul_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hak_ne)) (pow_pos hr_pos k)
    have hdom_lt : ∀ m ∈ Finset.Icc 2 L, m < k →
        |a m| * r ^ m ≤ (1 / 7 : ℝ) ^ (k - m) * (|a k| * r ^ k) := fun m hm hmk ↦ by
      have hq_le : |a m| * (rad (2 * q.val)) ^ m ≤ |a k| * (rad (2 * q.val)) ^ k :=
        (Finset.le_sup' (fun j ↦ |a j| * (rad (2 * q.val)) ^ j) hm).trans_eq
          (by simpa [k, hk_eq] using (hk_spec (rad (2 * q.val))).2.symm)
      have hq_le' : |a m| * (r ^ m * (((7 : ℝ) ^ d)⁻¹) ^ m) ≤
          |a k| * (r ^ k * (((7 : ℝ) ^ d)⁻¹) ^ k) := by
        simpa [hrad_q, mul_pow] using hq_le
      have h1 : |a m| * r ^ m * ((7 : ℝ) ^ d) ^ (k - m) ≤ |a k| * r ^ k := by
        have hmul := mul_le_mul_of_nonneg_right hq_le'
          (pow_nonneg (by positivity : (0 : ℝ) ≤ (7 : ℝ) ^ d) k)
        have hc1 : (((7 : ℝ) ^ d)⁻¹) ^ k * ((7 : ℝ) ^ d) ^ k = 1 := by
          rw [inv_pow, inv_mul_cancel₀ (by positivity)]
        have hc2 : (((7 : ℝ) ^ d)⁻¹) ^ m * ((7 : ℝ) ^ d) ^ k = ((7 : ℝ) ^ d) ^ (k - m) := by
          conv_lhs => rw [show k = m + (k - m) by omega, pow_add, ← mul_assoc, inv_pow,
            inv_mul_cancel₀ (by positivity), one_mul]
        calc |a m| * r ^ m * ((7 : ℝ) ^ d) ^ (k - m)
            = |a m| * (r ^ m * (((7 : ℝ) ^ d)⁻¹) ^ m) * ((7 : ℝ) ^ d) ^ k := by rw [← hc2]; ring
          _ ≤ |a k| * (r ^ k * (((7 : ℝ) ^ d)⁻¹) ^ k) * ((7 : ℝ) ^ d) ^ k := hmul
          _ = |a k| * r ^ k * ((((7 : ℝ) ^ d)⁻¹) ^ k * ((7 : ℝ) ^ d) ^ k) := by ring
          _ = |a k| * r ^ k := by rw [hc1, mul_one]
      have h3 : (7 : ℝ) ^ (k - m) ≤ ((7 : ℝ) ^ d) ^ (k - m) :=
        pow_le_pow_left₀ (by norm_num)
          (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 7) (by simp only [d]; omega)) _
      have h4 := le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) h1
      rw [one_div, inv_pow]
      exact (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)
    have hdom_gt : ∀ m ∈ Finset.Icc 2 L, k < m →
        |a m| * r ^ m ≤ (1 / 7 : ℝ) ^ (m - k) * (|a k| * r ^ k) := fun m hm hkm ↦ by
      have hp_le : |a m| * (rad (2 * p.val)) ^ m ≤ |a k| * (rad (2 * p.val)) ^ k :=
        (Finset.le_sup' (fun j ↦ |a j| * (rad (2 * p.val)) ^ j) hm).trans_eq
          (hk_spec (rad (2 * p.val))).2.symm
      have hp_le' :
          |a m| * (r ^ m * ((7 : ℝ) ^ d) ^ m) ≤ |a k| * (r ^ k * ((7 : ℝ) ^ d) ^ k) := by
        simpa [hrad_p, mul_pow] using hp_le
      have h1 : |a m| * r ^ m * ((7 : ℝ) ^ d) ^ (m - k) ≤ |a k| * r ^ k :=
        le_of_mul_le_mul_right (by
          have hexp : ((7 : ℝ) ^ d) ^ (m - k) * ((7 : ℝ) ^ d) ^ k = ((7 : ℝ) ^ d) ^ m := by
            rw [← pow_add, show m - k + k = m by omega]
          calc |a m| * r ^ m * ((7 : ℝ) ^ d) ^ (m - k) * ((7 : ℝ) ^ d) ^ k
              = |a m| * r ^ m * (((7 : ℝ) ^ d) ^ (m - k) * ((7 : ℝ) ^ d) ^ k) := by ring
            _ = |a m| * (r ^ m * ((7 : ℝ) ^ d) ^ m) := by rw [hexp]; ring
            _ ≤ |a k| * (r ^ k * ((7 : ℝ) ^ d) ^ k) := hp_le'
            _ = |a k| * r ^ k * ((7 : ℝ) ^ d) ^ k := by ring) (by positivity)
      have h2 : (7 : ℝ) ^ (m - k) ≤ ((7 : ℝ) ^ d) ^ (m - k) :=
        pow_le_pow_left₀ (by norm_num)
          (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 7) (by simp only [d]; omega)) _
      have h3 := le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
      rw [one_div, inv_pow]
      exact (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)
    set σ : ℝ := if 0 ≤ a k then 1 else -1
    have hσ_abs : |σ| ≤ 1 := by simp only [σ]; split_ifs <;> norm_num
    have hker_cont := continuous_besTestKernel k σ
    have h0_avg := havg_series hr_pos hr_lt_s hker_cont (besTestKernel_nonneg k hσ_abs)
      ⟨4, by norm_num, besTestKernel_le_four k hσ_abs⟩
    set term : ℕ → ℝ := fun j ↦ a (j + 2) * r ^ (j + 2) *
      trigAvg (fun θ : ℝ ↦
        (Real.cos θ ^ (j + 2) - Real.cos (((j + 2 : ℕ) : ℝ) * θ)) * besTestKernel k σ θ)
    have hsumm_abs_r : Summable (fun j : ℕ ↦ |a (j + 2)| * r ^ (j + 2)) := by
      simpa [a, Nat.add_assoc] using (summable_nat_add_iff 1).mpr (habs_summ r hr_pos.le hr_lt_s)
    have hsumm_term : Summable term :=
      Summable.of_norm_bounded (hsumm_abs_r.mul_left 2) fun j ↦ by
        simp only [term, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr_pos _)]
        have hc : Continuous (fun θ : ℝ ↦
            (Real.cos θ ^ (j + 2) - Real.cos (((j + 2 : ℕ) : ℝ) * θ)) * besTestKernel k σ θ) :=
          ((Real.continuous_cos.pow _).sub
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hker_cont
        have hbd : |trigAvg (fun θ : ℝ ↦
            (Real.cos θ ^ (j + 2) - Real.cos (((j + 2 : ℕ) : ℝ) * θ)) * besTestKernel k σ θ)| ≤
            2 :=
          (trigAvg_abs_le hc (g := fun θ : ℝ ↦ 2 * besTestKernel k σ θ)
            (continuous_const.mul hker_cont) fun θ ↦ by
            rw [abs_mul, abs_of_nonneg (besTestKernel_nonneg k hσ_abs θ)]
            refine mul_le_mul_of_nonneg_right ?_ (besTestKernel_nonneg k hσ_abs θ)
            exact (abs_sub _ _).trans (by
              rw [abs_pow]
              linarith [pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ) (n := j + 2),
                Real.abs_cos_le_one (((j + 2 : ℕ) : ℝ) * θ)])).trans_eq
            (by rw [trigAvg_const_mul, trigAvg_besTestKernel hk3 σ, mul_one])
        nlinarith [mul_nonneg (abs_nonneg (a (j + 2))) (pow_nonneg hr_pos.le (j + 2))]
    rw [← hsumm_term.sum_add_tsum_nat_add (L - 1)] at h0_avg
    let g : ℕ → ℝ := fun m ↦ a m * r ^ m * trigAvg (fun θ : ℝ ↦
      (Real.cos θ ^ m - Real.cos ((m : ℝ) * θ)) * besTestKernel k σ θ)
    have hhead_bij : (∑ j ∈ Finset.range (L - 1), term j) =
        term 0 + (∑ m ∈ Finset.Ico 3 k, g m) + g k + (∑ m ∈ Finset.Ioc k L, g m) := by
      have h1 : (∑ j ∈ Finset.range (L - 1), term j) = ∑ m ∈ Finset.Ico 2 (L + 1), g m := by
        rw [Finset.sum_Ico_eq_sum_range, show L + 1 - 2 = L - 1 by omega]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [term, g, add_comm 2 j]
      have h2 : Finset.Ico 2 (L + 1) = insert 2 (Finset.Icc 3 L) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      have h3 : Finset.Icc 3 L = Finset.Ico 3 k ∪ (insert k (Finset.Ioc k L)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
          Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ico 3 k) (insert k (Finset.Ioc k L)) :=
        Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc] at hm1 hm2; omega
      rw [h1, h2, Finset.sum_insert (by simp [Finset.mem_Icc]), h3, Finset.sum_union hdisj,
        Finset.sum_insert (by simp [Finset.mem_Ioc]), show g 2 = term 0 by simp [g, term]]
      ring
    have hb_t0 : term 0 ≤ (7 / 8) * (1 / 7) * (|a k| * r ^ k) := by
      have ha2_r : |a 2| * r ^ 2 ≤ (1 / 7) * (|a k| * r ^ k) :=
        le_trans (hdom_lt 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (by omega))
          (mul_le_mul_of_nonneg_right (by
            simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num)
              (show 1 ≤ k - 2 by omega)) hak_pos.le)
      obtain ⟨hnn, hle⟩ := bes_term_two_avg_bounds hk3 hσ_abs
      simp only [term, zero_add, Nat.cast_ofNat]
      calc a 2 * r ^ 2 * trigAvg _ ≤ |a 2 * r ^ 2 * trigAvg _| := le_abs_self _
        _ = |a 2| * r ^ 2 * trigAvg _ := by
              rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hr_pos), abs_of_nonneg hnn]
        _ ≤ ((1 / 7) * (|a k| * r ^ k)) * (7 / 8) := mul_le_mul ha2_r hle hnn (by positivity)
        _ = (7 / 8) * (1 / 7) * (|a k| * r ^ k) := by ring
    have hgeom : ∀ N : ℕ, (∑ q ∈ Finset.range N, (1 / 7 : ℝ) ^ (q + 1)) ≤ 1 / 6 := fun N ↦ by
      have hsumm7 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num)
      calc (∑ q ∈ Finset.range N, (1 / 7 : ℝ) ^ (q + 1))
          = (1 / 7) * ∑ q ∈ Finset.range N, (1 / 7 : ℝ) ^ q := by
              simp only [pow_succ', ← Finset.mul_sum]
        _ ≤ (1 / 7) * ∑' q : ℕ, (1 / 7 : ℝ) ^ q := mul_le_mul_of_nonneg_left
              (hsumm7.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity) (by norm_num)
        _ = 1 / 6 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hg_ne : ∀ m : ℕ, 3 ≤ m → m ≠ k → g m ≤ (5 / 8) * (|a m| * r ^ m) := fun m hm3 hmk ↦ by
      calc g m ≤ |g m| := le_abs_self _
        _ = (|a m| * r ^ m) * |trigAvg (fun θ : ℝ ↦
              (Real.cos θ ^ m - Real.cos ((m : ℝ) * θ)) * besTestKernel k σ θ)| := by
              simp only [g, abs_mul, abs_of_pos (pow_pos hr_pos _)]
        _ ≤ (|a m| * r ^ m) * (5 / 8) := mul_le_mul_of_nonneg_left
              (bes_term_ne_avg_abs_le hm3 hk3 hmk hσ_abs) (by positivity)
        _ = (5 / 8) * (|a m| * r ^ m) := by ring
    have hb_lt : (∑ m ∈ Finset.Ico 3 k, g m) ≤ (5 / 8) * (1 / 6) * (|a k| * r ^ k) := by
      calc (∑ m ∈ Finset.Ico 3 k, g m)
          ≤ ∑ m ∈ Finset.Ico 3 k, (5 / 8) * ((1 / 7 : ℝ) ^ (k - m) * (|a k| * r ^ k)) :=
            Finset.sum_le_sum fun m hm ↦ by
              obtain ⟨hm3, hmk⟩ := Finset.mem_Ico.mp hm
              exact (hg_ne m hm3 hmk.ne).trans (mul_le_mul_of_nonneg_left
                (hdom_lt m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmk) (by norm_num))
        _ = (5 / 8) * (|a k| * r ^ k) * ∑ m ∈ Finset.Ico 3 k, (1 / 7 : ℝ) ^ (k - m) := by
              rw [← Finset.mul_sum]; simp only [← Finset.sum_mul]; ring
        _ ≤ (5 / 8) * (|a k| * r ^ k) * (1 / 6) := mul_le_mul_of_nonneg_left (by
              rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
              exact (Finset.sum_congr rfl fun q hq ↦ by
                have := Finset.mem_range.mp hq; congr 1; omega).trans_le (hgeom (k - 3)))
              (by positivity)
        _ = (5 / 8) * (1 / 6) * (|a k| * r ^ k) := by ring
    have hb_eq : g k ≤ -(11 / 32) * (|a k| * r ^ k) := by
      have hmul := mul_le_mul_of_nonneg_right (bes_term_diag_avg_le hk3 (a k))
        (pow_nonneg hr_pos.le k)
      simp only [g]
      linarith
    have hb_gt : (∑ m ∈ Finset.Ioc k L, g m) ≤ (5 / 8) * (1 / 6) * (|a k| * r ^ k) := by
      calc (∑ m ∈ Finset.Ioc k L, g m)
          ≤ ∑ m ∈ Finset.Ioc k L, (5 / 8) * ((1 / 7 : ℝ) ^ (m - k) * (|a k| * r ^ k)) :=
            Finset.sum_le_sum fun m hm ↦ by
              obtain ⟨hkm, hmL⟩ := Finset.mem_Ioc.mp hm
              exact (hg_ne m (by omega) hkm.ne').trans (mul_le_mul_of_nonneg_left
                (hdom_gt m (Finset.mem_Icc.mpr ⟨by omega, hmL⟩) hkm) (by norm_num))
        _ = (5 / 8) * (|a k| * r ^ k) * ∑ m ∈ Finset.Ioc k L, (1 / 7 : ℝ) ^ (m - k) := by
              rw [← Finset.mul_sum]; simp only [← Finset.sum_mul]; ring
        _ ≤ (5 / 8) * (|a k| * r ^ k) * (1 / 6) := mul_le_mul_of_nonneg_left (by
              have hIoc : Finset.Ioc k L = Finset.Ico (k + 1) (L + 1) := by
                ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
              rw [hIoc, Finset.sum_Ico_eq_sum_range, show L + 1 - (k + 1) = L - k by omega]
              exact (Finset.sum_congr rfl fun q _ ↦ by congr 1; omega).trans_le (hgeom (L - k)))
              (by positivity)
        _ = (5 / 8) * (1 / 6) * (|a k| * r ^ k) := by ring
    have hb_tail : (∑' j : ℕ, term (j + (L - 1))) ≤ (5 / 8) * (1 / 64) * (|a k| * r ^ k) := by
      have hsumm_tail_r : Summable (fun j : ℕ ↦ |a (j + (L + 1))| * r ^ (j + (L + 1))) := by
        have hidx : ∀ j : ℕ, j + (L - 1) + 2 = j + (L + 1) := fun j ↦ by omega
        simpa [hidx] using (summable_nat_add_iff (L - 1)).mpr hsumm_abs_r
      have hdom_all : ∀ m ∈ Finset.Icc 2 L, |a m| * r ^ m ≤ |a k| * r ^ k := fun m hm ↦ by
        rcases lt_trichotomy m k with hmk | rfl | hkm
        · exact (hdom_lt m hm hmk).trans
            (mul_le_of_le_one_left hak_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
        · exact le_rfl
        · exact (hdom_gt m hm hkm).trans
            (mul_le_of_le_one_left hak_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
      have htail_r_le : (∑' j : ℕ, |a (j + (L + 1))| * r ^ (j + (L + 1))) ≤
          (1 / 64) * (|a k| * r ^ k) := by
        have h1 : (∑' j : ℕ, |a (j + (L + 1))| * r ^ (j + (L + 1))) ≤
            (r / s) ^ (L + 1) * ∑' j : ℕ, |a (j + (L + 1))| * s ^ (j + (L + 1)) := by
          rw [← tsum_mul_left]
          refine hsumm_tail_r.tsum_le_tsum (fun j ↦ ?_) (hsumm.mul_left _)
          have hpow : r ^ (j + (L + 1)) ≤ (r / s) ^ (L + 1) * s ^ (j + (L + 1)) := by
            have hm := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
              ((div_le_one hs).mpr hr_lt_s.le) (show L + 1 ≤ j + (L + 1) by omega))
              (pow_nonneg hs.le (j + (L + 1)))
            rwa [div_pow, div_mul_cancel₀ _ (pow_pos hs _).ne'] at hm
          nlinarith [abs_nonneg (a (j + (L + 1)))]
        have h2 : (∑ m ∈ Finset.Icc 2 L, |a m| * s ^ m) ≤
            (L : ℝ) * (s / r) ^ L * (|a k| * r ^ k) :=
          calc (∑ m ∈ Finset.Icc 2 L, |a m| * s ^ m)
              ≤ ∑ _ ∈ Finset.Icc 2 L, (s / r) ^ L * (|a k| * r ^ k) :=
                Finset.sum_le_sum fun m hm ↦ by
                  calc |a m| * s ^ m = (|a m| * r ^ m) * (s / r) ^ m := by
                          rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hr_pos m).ne']
                    _ ≤ (|a k| * r ^ k) * (s / r) ^ L := mul_le_mul (hdom_all m hm)
                          (pow_le_pow_right₀ ((one_le_div hr_pos).mpr hr_lt_s.le)
                            (Finset.mem_Icc.mp hm).2) (by positivity) hak_pos.le
                    _ = (s / r) ^ L * (|a k| * r ^ k) := by ring
            _ = ((Finset.Icc 2 L).card : ℝ) * ((s / r) ^ L * (|a k| * r ^ k)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (L : ℝ) * ((s / r) ^ L * (|a k| * r ^ k)) := mul_le_mul_of_nonneg_right
                  (by rw [Nat.card_Icc]; exact Nat.cast_le.mpr (by omega)) (by positivity)
            _ = (L : ℝ) * (s / r) ^ L * (|a k| * r ^ k) := by ring
        have h3 : (r / s) ^ (L + 1) * ((L : ℝ) * (s / r) ^ L * (|a k| * r ^ k)) ≤
            (1 / 64) * (|a k| * r ^ k) := by
          have hcancel : (r / s) ^ (L + 1) * (s / r) ^ L = r / s := by
            rw [pow_succ', div_pow, div_pow, mul_assoc]
            field_simp [hs.ne', hr_pos.ne']
          have hr_div_s : (L : ℝ) * (r / s) ≤ 1 / 64 := by
            have := (le_div_iff₀ (by positivity)).mp hr_le_r₀
            rw [mul_div_assoc', div_le_iff₀ hs]
            linarith
          calc (r / s) ^ (L + 1) * ((L : ℝ) * (s / r) ^ L * (|a k| * r ^ k))
              = ((L : ℝ) * ((r / s) ^ (L + 1) * (s / r) ^ L)) * (|a k| * r ^ k) := by ring
            _ = ((L : ℝ) * (r / s)) * (|a k| * r ^ k) := by rw [hcancel]
            _ ≤ (1 / 64) * (|a k| * r ^ k) := mul_le_mul_of_nonneg_right hr_div_s hak_pos.le
        exact h1.trans ((mul_le_mul_of_nonneg_left hcut (by positivity)).trans
          ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3))
      have hterm_tail : (∑' j : ℕ, term (j + (L - 1))) ≤
          (5 / 8) * ∑' j : ℕ, |a (j + (L + 1))| * r ^ (j + (L + 1)) := by
        rw [← tsum_mul_left]
        refine ((summable_nat_add_iff (L - 1)).mpr hsumm_term).tsum_le_tsum (fun j ↦ ?_)
          (hsumm_tail_r.mul_left _)
        have hidx : j + (L - 1) + 2 = j + (L + 1) := by omega
        have heq : term (j + (L - 1)) = g (j + (L + 1)) := by simp only [term, g, hidx]
        rw [heq]
        exact hg_ne (j + (L + 1)) (by omega) (by omega)
      linarith
    rw [hhead_bij] at h0_avg
    linarith

/-! ### Large-$s$ Vanishing via Periodicity and Cauchy--Goursat Shift -/

private lemma large_s_cutoff_ge_sq {L : ℕ} (hL : 2 < L) :
    16 * (L : ℝ) ^ 2 ≤ (2048 / (L : ℝ)) * (64 / 49 : ℝ) ^ (L - 2) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices hcube : (L : ℝ) ^ 3 ≤ 128 * (64 / 49 : ℝ) ^ (L - 2) by
    rw [show (2048 / (L : ℝ)) * (64 / 49 : ℝ) ^ (L - 2) =
        (16 * (128 * (64 / 49 : ℝ) ^ (L - 2))) / (L : ℝ) by ring, le_div_iff₀ hL_pos]
    nlinarith
  by_cases hL11 : L ≤ 11
  · interval_cases L <;> norm_num
  · have hL12 : 12 ≤ L := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL12
    clear hL hL_pos hL11 hL12
    induction m with
    | zero => norm_num
    | succ m ih =>
        set x : ℝ := ((12 + m : ℕ) : ℝ)
        have hx12 : (12 : ℝ) ≤ x := by simp only [x]; exact_mod_cast Nat.le_add_right 12 m
        have hstep : (((12 + (m + 1) : ℕ) : ℝ)) ^ 3 ≤ (64 / 49 : ℝ) * x ^ 3 := by
          rw [show ((12 + (m + 1) : ℕ) : ℝ) = x + 1 by simp [x]; ring]
          have h1 : (x + 1) ^ 3 ≤ ((12 / 11 : ℝ) * x) ^ 3 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 3
          rw [mul_pow] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        calc (((12 + (m + 1) : ℕ) : ℝ)) ^ 3
            ≤ (64 / 49 : ℝ) * x ^ 3 := hstep
          _ ≤ (64 / 49 : ℝ) * (128 * (64 / 49 : ℝ) ^ (12 + m - 2)) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 128 * (64 / 49 : ℝ) ^ (12 + (m + 1) - 2) := by
              rw [show 12 + (m + 1) - 2 = (12 + m - 2) + 1 by omega, pow_succ']
              ring

private lemma large_s_exp_dominates {s : ℝ} {L : ℕ} (hL : 2 < L)
    (hs_sq : 16 * (L : ℝ) ^ 2 ≤ s) :
    256 * (L : ℝ) * s ^ (L - 2) * Real.exp (1 - s / 2) < 1 := by
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
  have hs144 : 144 ≤ s := by nlinarith
  set v : ℝ := (s / 2 - 1) / (3 * (L : ℝ))
  have hv_ge : s / (7 * (L : ℝ)) ≤ v := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexp_pow : (s / (7 * (L : ℝ))) ^ (3 * L) < Real.exp (s / 2 - 1) := by
    have hmul : ((3 * L : ℕ) : ℝ) * v = s / 2 - 1 := by
      simp only [v, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [(show (L : ℝ) ≠ 0 by positivity)]
    rw [← hmul, Real.exp_nat_mul]
    exact pow_lt_pow_left₀
      (lt_of_le_of_lt hv_ge ((lt_add_one v).trans_le (Real.add_one_le_exp v)))
      (by positivity) (by omega)
  have hcube_ge : 2 * s ≤ (s / (7 * (L : ℝ))) ^ 3 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h1 : (256 : ℝ) * (L : ℝ) ^ 4 ≤ s ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hs_sq 2
      linarith
    have h2 : 2 * (7 * (L : ℝ)) ^ 3 ≤ 256 * (L : ℝ) ^ 4 := by
      rw [show 2 * (7 * (L : ℝ)) ^ 3 = 686 * (L : ℝ) ^ 3 by ring]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (L : ℝ) by positivity) 3]
    nlinarith
  have h256_le : 256 * (L : ℝ) * s ^ (L - 2) ≤ (2 * s) ^ L := by
    have hsL : s ^ L = s ^ 2 * s ^ (L - 2) := by rw [← pow_add, show 2 + (L - 2) = L by omega]
    rw [mul_pow, hsL]
    have h2L : (8 : ℝ) ≤ (2 : ℝ) ^ L := by
      have h3 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ one_le_two hL
      norm_num at h3 ⊢
      exact h3
    calc 256 * (L : ℝ) * s ^ (L - 2) ≤ ((2 : ℝ) ^ L * s ^ 2) * s ^ (L - 2) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (2 : ℝ) ^ L * (s ^ 2 * s ^ (L - 2)) := by ring
  rw [show Real.exp (1 - s / 2) = (Real.exp (s / 2 - 1))⁻¹ by
    rw [← Real.exp_neg, show -(s / 2 - 1) = 1 - s / 2 by ring],
    ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have hpow : (2 * s) ^ L ≤ (s / (7 * (L : ℝ))) ^ (3 * L) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hcube_ge L
  exact lt_of_le_of_lt (h256_le.trans hpow) hexp_pow

private lemma integral_cexp_int_mul_I_neg_pi_pi (k : ℤ) :
    (∫ y in (-Real.pi)..Real.pi, Complex.exp (((k : ℂ) * Complex.I) * (y : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one, ↓reduceIte]
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk h),
      integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)]
    have hEq : Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((k : ℂ) * Complex.I * (-Real.pi : ℂ)) := by
      rw [show (k : ℂ) * Complex.I * (Real.pi : ℂ) =
          (k : ℂ) * Complex.I * (-Real.pi : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [hEq]

private lemma lem_BES_large_eq_zero {s : ℝ} {L : ℕ} {u : ℂ → ℝ}
    (hL : 2 < L) (hs_sq : 16 * (L : ℝ) ^ 2 ≤ s)
    (hsym : IsSymmetricOnSet u (Metric.ball (1 : ℂ) (2 * s)))
    (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.ball (1 : ℂ) (2 * s)))
    (hsumm2 : Summable (fun j : ℕ ↦ |normalizedCumulant u (j + 2)| * s ^ (j + 2)))
    (hcut : (∑' j : ℕ, |normalizedCumulant u (j + (L + 1))| * s ^ (j + (L + 1))) ≤
      ∑ m ∈ Finset.Icc 2 L, |normalizedCumulant u m| * s ^ m) :
    (∑ m ∈ Finset.Icc 2 L, |normalizedCumulant u m| * s ^ m) = 0 := by
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
  have hs144 : 144 ≤ s := by nlinarith
  have hs_pos : 0 < s := by linarith
  set a : ℕ → ℝ := normalizedCumulant u
  set S_head : ℝ := ∑ m ∈ Finset.Icc 2 L, |a m| * s ^ m
  have hS_head_nn : 0 ≤ S_head := Finset.sum_nonneg fun _ _ ↦ by positivity
  set G₂ : ℂ → ℂ := fun w ↦ ∑' j : ℕ, ((a (j + 2) : ℝ) : ℂ) * w ^ (j + 2)
  have hG₂_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) s, ‖G₂ w‖ ≤ 2 * S_head := fun w hw ↦ by
    have hw_le : ‖w‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have htm : ∀ j : ℕ, ‖((a (j + 2) : ℝ) : ℂ) * w ^ (j + 2)‖ ≤ |a (j + 2)| * s ^ (j + 2) :=
      fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le _) (abs_nonneg _)
    have hsw := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htm hsumm2
    have hsp := hsumm2.sum_add_tsum_nat_add (L - 1)
    have hhd : (∑ j ∈ Finset.range (L - 1), |a (j + 2)| * s ^ (j + 2)) = S_head := by
      have hIcc : Finset.Icc 2 L = Finset.Ico 2 (L + 1) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [show S_head = ∑ m ∈ Finset.Icc 2 L, |a m| * s ^ m from rfl, hIcc,
        Finset.sum_Ico_eq_sum_range, show L + 1 - 2 = L - 1 by omega]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [add_comm 2 j]
    have hidx : ∀ j : ℕ, j + (L - 1) + 2 = j + (L + 1) := fun j ↦ by omega
    simp only [hidx] at hsp
    exact (norm_tsum_le_tsum_norm hsw).trans ((hsw.tsum_le_tsum htm hsumm2).trans
      (by rw [← hsp, hhd]; linarith))
  have hG₂_ana : AnalyticOnNhd ℂ G₂ (Metric.ball 0 s) := by
    have hunif : TendstoUniformlyOn
        (fun N (w : ℂ) ↦ ∑ j ∈ Finset.range N, ((a (j + 2) : ℝ) : ℂ) * w ^ (j + 2))
        G₂ atTop (Metric.ball 0 s) :=
      tendstoUniformlyOn_tsum_nat hsumm2 fun j w hw ↦ by
        have hw_le : ‖w‖ ≤ s := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le _) (abs_nonneg _)
    exact (hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun _ ↦
        DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_pow (j + 2)).const_mul _)
      Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball
  obtain ⟨F, hF_ana, hF_one, hF_conj, hF_re⟩ := exists_symm_holomorphic_ball (c := 1) (map_one _)
    (by positivity) hharm fun z hz ↦ by
      have hz' : starRingEnd ℂ z ∈ Metric.ball (1 : ℂ) (2 * s) := by
        rw [Metric.mem_ball, dist_eq_norm, ← map_one (starRingEnd ℂ), ← map_sub]
        rw [Complex.norm_conj]
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (isSymmetricOnSet_iff.mp hsym z hz hz').symm
  set Ψ₁ : ℂ → ℂ := fun ζ ↦ ζ * deriv F ζ
  have hΨ₁_ana : AnalyticOnNhd ℂ Ψ₁ (Metric.ball 1 (2 * s)) :=
    fun ζ hζ ↦ analyticAt_id.mul (hF_ana.deriv ζ hζ)
  set Φ : ℂ → ℂ := fun z ↦ z * deriv Ψ₁ z
  have hΦ_ana : AnalyticOnNhd ℂ Φ (Metric.ball 1 (2 * s)) :=
    fun z hz ↦ analyticAt_id.mul (hΨ₁_ana.deriv z hz)
  have hΦ_ball4 : AnalyticOnNhd ℂ Φ (Metric.ball 0 4) := hΦ_ana.mono fun z hz ↦ by
    have hz4 : ‖z‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_sub_le z 1).trans_lt (by rw [norm_one]; linarith)
  set G_loc : ℂ → ℂ := fun w ↦ F (Complex.exp w)
  have hexp_half : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      Complex.exp w ∈ Metric.ball (1 : ℂ) (2 * s) := fun w hw ↦ by
    have hw_lt : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (Complex.norm_exp_sub_one_le (by linarith)) (by linarith)
  have hGloc_ana : AnalyticOnNhd ℂ G_loc (Metric.ball 0 (1 / 2)) :=
    fun w hw ↦ (hF_ana _ (hexp_half w hw)).comp (Complex.differentiable_exp.analyticAt w)
  have hGloc_coeff : ∀ j : ℕ, 1 ≤ j →
      iteratedDeriv j G_loc 0 / (j.factorial : ℂ) = ((a j : ℝ) : ℂ) := fun _ hj ↦
    iteratedDeriv_eq_normalizedCumulant (by norm_num) hGloc_ana
      (fun w ↦ by simp only [G_loc, Complex.exp_conj, hF_conj])
      (fun w hw ↦ hF_re _ (hexp_half w hw)) hj
  have hG₂_eq_loc : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      G₂ w = G_loc w - ((a 1 : ℝ) : ℂ) * w := fun w hw ↦ by
    have hshift := (hasSum_nat_add_iff' 2).mpr (analyticOnNhd_hasSum_taylor hGloc_ana hw)
    have h0 : (iteratedDeriv 0 G_loc 0 / ((0 : ℕ).factorial : ℂ)) * w ^ 0 = 0 := by
      simp [G_loc, hF_one]
    have h1 : (iteratedDeriv 1 G_loc 0 / ((1 : ℕ).factorial : ℂ)) * w ^ 1 =
        ((a 1 : ℝ) : ℂ) * w := by rw [hGloc_coeff 1 le_rfl, pow_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1] at hshift
    exact (hshift.congr_fun fun j ↦ by rw [hGloc_coeff (j + 2) (by omega)]).tsum_eq
  have hd2_loc : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      iteratedDeriv 2 G₂ w = iteratedDeriv 2 G_loc w := fun w hw ↦ by
    have hd1 : ∀ ζ ∈ Metric.ball (0 : ℂ) (1 / 2), deriv G₂ ζ = deriv G_loc ζ - ((a 1 : ℝ) : ℂ) :=
      fun ζ hζ ↦ by
        have heq_ζ : G₂ =ᶠ[𝓝 ζ] fun z ↦ G_loc z - ((a 1 : ℝ) : ℂ) * z :=
          Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hζ) hG₂_eq_loc
        rw [heq_ζ.deriv_eq]
        exact ((hGloc_ana ζ hζ).differentiableAt.hasDerivAt.sub
          ((hasDerivAt_id ζ).const_mul ((a 1 : ℝ) : ℂ))).deriv.trans (by simp)
    have heq_w : deriv G₂ =ᶠ[𝓝 w] fun ζ ↦ deriv G_loc ζ - ((a 1 : ℝ) : ℂ) :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hw) hd1
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      heq_w.deriv_eq, deriv_sub_const]
  have hiter_comp : ∀ (k : ℕ) (f : ℂ → ℂ),
      iteratedDeriv k (iteratedDeriv 2 f) = iteratedDeriv (k + 2) f := fun _ _ ↦ by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  have hd2_eq_Φ_half : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      iteratedDeriv 2 G₂ w = Φ (Complex.exp w) := fun w hw ↦ by
    rw [hd2_loc w hw, iteratedDeriv_succ, iteratedDeriv_one]
    have heq_d : deriv G_loc =ᶠ[𝓝 w] fun ζ ↦ Ψ₁ (Complex.exp ζ) :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hw) fun ζ hζ ↦ by
        have hd := (hF_ana _ (hexp_half ζ hζ)).differentiableAt.hasDerivAt.comp ζ
          (Complex.hasDerivAt_exp ζ)
        dsimp only
        rw [show G_loc = F ∘ Complex.exp from rfl, hd.deriv]
        simp only [Ψ₁, mul_comm]
    rw [heq_d.deriv_eq]
    have hd2 := (hΨ₁_ana _ (hexp_half w hw)).differentiableAt.hasDerivAt.comp w
      (Complex.hasDerivAt_exp w)
    rw [show (fun ζ ↦ Ψ₁ (Complex.exp ζ)) = Ψ₁ ∘ Complex.exp from rfl, hd2.deriv]
    simp only [Φ, mul_comm]
  set W : Set ℂ := (Complex.re ⁻¹' Set.Ioo (-2) 2) ∩ (Complex.im ⁻¹' Set.Ioo (-4) 4)
  have hd2_eq_Φ_W : ∀ w ∈ W, iteratedDeriv 2 G₂ w = Φ (Complex.exp w) := by
    have hW_sub_s : W ⊆ Metric.ball (0 : ℂ) s := fun w ⟨hw_re, hw_im⟩ ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have hre2 : w.re ^ 2 < 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← sq_abs]
        exact pow_lt_pow_left₀ (abs_lt.mpr hw_re) (abs_nonneg _) two_ne_zero
      have him2 : w.im ^ 2 < 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← sq_abs]
        exact pow_lt_pow_left₀ (abs_lt.mpr hw_im) (abs_nonneg _) two_ne_zero
      have hsq : ‖w‖ ^ 2 < s ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hs_pos.le hsq
    have hW_exp : ∀ w ∈ W, Complex.exp w ∈ Metric.ball (1 : ℂ) (2 * s) := fun w ⟨hw_re, _⟩ ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : Real.exp w.re < 9 := (Real.exp_lt_exp.mpr hw_re.2).trans (by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_one_lt_three, Real.exp_pos 1])
      exact (norm_sub_le _ _).trans_lt (by rw [Complex.norm_exp, norm_one]; linarith)
    have h1 : AnalyticOnNhd ℂ (iteratedDeriv 2 G₂) W :=
      (analyticOnNhd_iteratedDeriv hG₂_ana 2).mono hW_sub_s
    refine h1.eqOn_of_preconnected_of_eventuallyEq
      (fun w hw ↦ (hΦ_ana _ (hW_exp w hw)).comp (Complex.differentiable_exp.analyticAt w))
      (((convex_Ioo (-2) 2).linear_preimage Complex.reLm).inter
        ((convex_Ioo (-4) 4).linear_preimage Complex.imLm)).isPreconnected (by simp [W])
      (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
        hd2_eq_Φ_half)
  set W_per : Set ℂ :=
    Metric.ball (Complex.I * (Real.pi : ℂ)) s ∩ Metric.ball (-(Complex.I * (Real.pi : ℂ))) s
  have hd2_per : ∀ z ∈ W_per,
      iteratedDeriv 2 G₂ (z + Complex.I * (Real.pi : ℂ)) =
        iteratedDeriv 2 G₂ (z - Complex.I * (Real.pi : ℂ)) := by
    have hana_p : AnalyticOnNhd ℂ
        (fun z : ℂ ↦ iteratedDeriv 2 G₂ (z + Complex.I * (Real.pi : ℂ))) W_per := fun z hz ↦ by
      let sh : ℂ → ℂ := fun ζ ↦ ζ + Complex.I * (Real.pi : ℂ)
      have hmem : sh z ∈ Metric.ball (0 : ℂ) s := by
        have h2 := hz.2
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at h2
        simpa [sh, Metric.mem_ball, dist_zero_right] using h2
      have hadd : AnalyticAt ℂ sh z := analyticAt_id.add analyticAt_const
      exact (analyticOnNhd_iteratedDeriv hG₂_ana 2 (sh z) hmem).comp hadd
    have hana_m : AnalyticOnNhd ℂ
        (fun z : ℂ ↦ iteratedDeriv 2 G₂ (z - Complex.I * (Real.pi : ℂ))) W_per := fun z hz ↦ by
      let sh : ℂ → ℂ := fun ζ ↦ ζ - Complex.I * (Real.pi : ℂ)
      have hmem : sh z ∈ Metric.ball (0 : ℂ) s := by
        simpa [sh, Metric.mem_ball, dist_eq_norm] using hz.1
      have hsub : AnalyticAt ℂ sh z := analyticAt_id.sub analyticAt_const
      exact (analyticOnNhd_iteratedDeriv hG₂_ana 2 (sh z) hmem).comp hsub
    have h0_W : (0 : ℂ) ∈ W_per := by
      have hpi : Real.pi < s := Real.pi_lt_four.trans_le (by linarith)
      simp [W_per, Metric.mem_ball, abs_of_pos Real.pi_pos, hpi]
    refine hana_p.eqOn_of_preconnected_of_eventuallyEq hana_m
      (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected) h0_W
      (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
        fun z hz ↦ ?_)
    dsimp only
    have hz_lt : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz_lt.le)
    have him := abs_le.mp ((Complex.abs_im_le_norm z).trans hz_lt.le)
    have hpi_hi := Real.pi_lt_d2
    have hp_W : z + Complex.I * (Real.pi : ℂ) ∈ W := by
      refine ⟨⟨by simp; linarith, by simp; linarith⟩,
        ⟨by simp; linarith [Real.pi_pos], by simp; linarith⟩⟩
    have hm_W : z - Complex.I * (Real.pi : ℂ) ∈ W := by
      refine ⟨⟨by simp; linarith, by simp; linarith⟩,
        ⟨by simp; linarith, by simp; linarith [Real.pi_pos]⟩⟩
    rw [hd2_eq_Φ_W _ hp_W, hd2_eq_Φ_W _ hm_W]
    congr 1
    rw [show z + Complex.I * (Real.pi : ℂ) =
        (z - Complex.I * (Real.pi : ℂ)) + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        simp; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set M_G : ℝ := (256 / s ^ 2) * S_head
  have hd2_bd34 : ∀ w : ℂ, ‖w‖ ≤ (3 / 4) * s → ‖iteratedDeriv 2 G₂ w‖ ≤ M_G := fun w hw34 ↦ by
    have hsub : Metric.closedBall w (s / 8) ⊆ Metric.ball 0 s := fun ζ hζ ↦ by
      have hd : ‖ζ - w‖ ≤ s / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
      rw [Metric.mem_ball, dist_zero_right]
      exact (show ‖ζ‖ ≤ ‖ζ - w‖ + ‖w‖ by simpa using norm_add_le (ζ - w) w).trans_lt (by linarith)
    have hcl : DiffContOnCl ℂ G₂ (Metric.ball w (s / 8)) :=
      hG₂_ana.differentiableOn.diffContOnCl_ball hsub
    exact (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by positivity) hcl
      fun ζ hζ ↦ hG₂_bd ζ (Metric.ball_subset_closedBall
        (hsub (Metric.sphere_subset_closedBall hζ)))).trans_eq
      (by simp only [M_G, Nat.factorial_two, Nat.cast_ofNat]; field_simp [hs_pos.ne']; ring)
  set c : ℕ → ℂ := fun n ↦ iteratedDeriv n Φ 0 / (n.factorial : ℂ)
  have hc_bd : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ M_G * Real.exp (-((n : ℝ) * (s / 2))) := fun n _ ↦ by
    have hnorm_rect : ∀ w ∈ Set.uIcc (0 : ℝ) (s / 2) ×ℂ Set.uIcc (-Real.pi) Real.pi,
        ‖w‖ ≤ (3 / 4) * s := fun w ⟨hre, him⟩ ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hre
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at him
      have hsq : ‖w‖ ^ 2 ≤ ((3 / 4) * s) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hpi4 := Real.pi_lt_four
        nlinarith [hre.1, hre.2, him.1, him.2]
      nlinarith [norm_nonneg w]
    set f_n : ℂ → ℂ := fun w ↦ iteratedDeriv 2 G₂ w * Complex.exp (-((n : ℂ) * w))
    have hfn_diff : DifferentiableOn ℂ f_n
        (Set.uIcc (0 : ℝ) (s / 2) ×ℂ Set.uIcc (-Real.pi) Real.pi) :=
      ((analyticOnNhd_iteratedDeriv hG₂_ana 2).differentiableOn.mono fun w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right]; exact (hnorm_rect w hw).trans_lt (by linarith)).mul
        ((Complex.differentiable_exp.comp
          (differentiable_id.const_mul (n : ℂ)).neg).differentiableOn)
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f_n
      ⟨0, -Real.pi⟩ ⟨s / 2, Real.pi⟩ hfn_diff
    dsimp only at hrect
    have hhoriz : ∀ x ∈ Set.uIcc (0 : ℝ) (s / 2),
        f_n ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) =
          f_n ((x : ℂ) + (Real.pi : ℂ) * Complex.I) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hx_W : (x : ℂ) ∈ W_per := by
        have hsq : ∀ sign : ℝ, sign ^ 2 = 1 →
            ‖(x : ℂ) - ((sign : ℂ) * (Complex.I * (Real.pi : ℂ)))‖ ^ 2 < s ^ 2 :=
          fun sign hsg ↦ by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have hre : ((x : ℂ) - ((sign : ℂ) * (Complex.I * (Real.pi : ℂ)))).re = x := by simp
            have him : ((x : ℂ) - ((sign : ℂ) * (Complex.I * (Real.pi : ℂ)))).im =
                -(sign * Real.pi) := by simp
            rw [hre, him]
            have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
            nlinarith [hx.1, hx.2]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_pow_lt_pow_left₀ 2 hs_pos.le (by simpa using hsq 1 (by norm_num))
        · rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_pow_lt_pow_left₀ 2 hs_pos.le
            (by simpa [neg_mul] using hsq (-1) (by norm_num))
      simp only [f_n, Complex.ofReal_neg]
      rw [show (x : ℂ) + -(Real.pi : ℂ) * Complex.I = (x : ℂ) - Complex.I * (Real.pi : ℂ) by ring,
        show (x : ℂ) + (Real.pi : ℂ) * Complex.I = (x : ℂ) + Complex.I * (Real.pi : ℂ) by ring,
        ← hd2_per (x : ℂ) hx_W]
      congr 1
      rw [show -((n : ℂ) * ((x : ℂ) - Complex.I * (Real.pi : ℂ))) =
          -((n : ℂ) * ((x : ℂ) + Complex.I * (Real.pi : ℂ))) +
            ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [intervalIntegral.integral_congr hhoriz, sub_self, zero_add, sub_eq_zero] at hrect
    have hshift : (∫ y : ℝ in (-Real.pi)..Real.pi, f_n ((0 : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (-Real.pi)..Real.pi, f_n (((s / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
      simpa [smul_eq_mul, ← mul_assoc, Complex.I_ne_zero] using
        congrArg (fun z : ℂ ↦ Complex.I⁻¹ * z) hrect.symm
    have hcn_eq : (2 * Real.pi : ℂ) * c n =
        ∫ y : ℝ in (-Real.pi)..Real.pi, f_n ((0 : ℂ) + (y : ℂ) * Complex.I) := by
      set T_m : ℕ → C(ℝ, ℂ) := fun m ↦
        ⟨fun y : ℝ ↦ c m * Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (y : ℂ)),
          by fun_prop⟩
      let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc (-Real.pi) Real.pi, isCompact_uIcc⟩
      have hsc : Summable (fun m : ℕ ↦ ‖c m‖) := by
        simpa [c] using analyticOnNhd_summable_taylor_norm hΦ_ball4 zero_le_one (by norm_num)
      have hsumm_T : Summable (fun m : ℕ ↦ ‖(T_m m).restrict K‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ by
            simp only [ContinuousMap.restrict_apply, T_m, ContinuousMap.coe_mk, norm_mul]
            rw [show (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * ((y : ℝ) : ℂ) =
                  (((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (y : ℝ) : ℝ) : ℂ) * Complex.I by
                    push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]) hsc
      have hpt : ∀ y ∈ Set.uIcc (-Real.pi) Real.pi,
          (∑' m : ℕ, T_m m y) = f_n ((0 : ℂ) + (y : ℂ) * Complex.I) := fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hy
        have hy_W : (0 : ℂ) + (y : ℂ) * Complex.I ∈ W :=
          ⟨⟨by simp, by simp⟩, ⟨by simp; linarith [hy.1, Real.pi_lt_four],
            by simp; linarith [hy.2, Real.pi_lt_four]⟩⟩
        have hexp_mem : Complex.exp ((0 : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 4 := by
          rw [Metric.mem_ball, dist_zero_right, zero_add, Complex.norm_exp_ofReal_mul_I]
          norm_num
        have hhs := (analyticOnNhd_hasSum_taylor hΦ_ball4 hexp_mem).mul_right
          (Complex.exp (-((n : ℂ) * ((0 : ℂ) + (y : ℂ) * Complex.I))))
        rw [← hd2_eq_Φ_W _ hy_W] at hhs
        refine (hhs.congr_fun fun m ↦ ?_).tsum_eq
        simp only [T_m, ContinuousMap.coe_mk, c, zero_add, mul_assoc]
        congr 1
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [← intervalIntegral.integral_congr hpt,
        ← (intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsumm_T).tsum_eq]
      have hterm : ∀ m : ℕ, (∫ y : ℝ in (-Real.pi)..Real.pi, T_m m y) =
          if m = n then (2 * Real.pi : ℂ) * c n else 0 := fun m ↦ by
        simp only [T_m, ContinuousMap.coe_mk, intervalIntegral.integral_const_mul,
          integral_cexp_int_mul_I_neg_pi_pi]
        by_cases hmn : m = n
        · subst hmn; simp [mul_comm]
        · simp [hmn, show (m : ℤ) - (n : ℤ) ≠ 0 by omega]
      simp only [hterm, tsum_ite_eq]
    have hbd_right := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M_G * Real.exp (-((n : ℝ) * (s / 2))))
      (f := fun y : ℝ ↦ f_n (((s / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      (a := -Real.pi) (b := Real.pi) fun y hy ↦ by
        have hy_u : y ∈ Set.uIcc (-Real.pi) Real.pi := by
          rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy
          rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
          exact ⟨hy.1.le, hy.2⟩
        have hw_mem : ((s / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈
            Set.uIcc (0 : ℝ) (s / 2) ×ℂ Set.uIcc (-Real.pi) Real.pi :=
          ⟨by rw [Set.uIcc_of_le (by linarith)]; simp; linarith, by simpa using hy_u⟩
        simp only [f_n, norm_mul, Complex.norm_exp,
          show (-((n : ℂ) * (((s / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))).re =
            -((n : ℝ) * (s / 2)) by simp]
        exact mul_le_mul_of_nonneg_right (hd2_bd34 _ (hnorm_rect _ hw_mem)) (Real.exp_pos _).le
    have habs_pi : |Real.pi - -Real.pi| = 2 * Real.pi := by
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos Real.two_pi_pos]
    rw [← hshift, ← hcn_eq, norm_mul,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos],
      habs_pi] at hbd_right
    exact le_of_mul_le_mul_left (by linarith) Real.two_pi_pos
  have hd2_sph : ∀ w ∈ Metric.sphere (0 : ℂ) 1,
      ‖iteratedDeriv 2 G₂ w‖ ≤ (2 * M_G) * Real.exp (1 - s / 2) := fun w hw_sph ↦ by
    have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    have hre := abs_le.mp (by simpa [hw_norm] using Complex.abs_re_le_norm w)
    have him := abs_le.mp (by simpa [hw_norm] using Complex.abs_im_le_norm w)
    have hw_W : w ∈ W := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hexp_e : ‖Complex.exp w‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr hre.2
    have hexp_4 : Complex.exp w ∈ Metric.ball (0 : ℂ) 4 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hexp_e.trans_lt (Real.exp_one_lt_three.trans (by norm_num))
    have hsh := (hasSum_nat_add_iff' 1).mpr (analyticOnNhd_hasSum_taylor hΦ_ball4 hexp_4)
    have h0 : (iteratedDeriv 0 Φ 0 / ((0 : ℕ).factorial : ℂ)) * Complex.exp w ^ 0 = 0 := by
      simp [Φ]
    simp only [Finset.sum_range_one, h0, sub_zero] at hsh
    set q : ℝ := Real.exp (1 - s / 2)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_half : q ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, show q = (Real.exp (s / 2 - 1))⁻¹ by
        simp only [q, ← Real.exp_neg]; congr 1; ring]
      exact inv_anti₀ zero_lt_two (le_trans (by linarith) (Real.add_one_le_exp (s / 2 - 1)))
    have hgeom : Summable (fun k : ℕ ↦ M_G * q ^ (k + 1)) :=
      ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one hq_pos.le (by linarith))).mul_left M_G
    have htm : ∀ k : ℕ, ‖c (k + 1) * Complex.exp w ^ (k + 1)‖ ≤ M_G * q ^ (k + 1) := fun k ↦ by
      rw [norm_mul, norm_pow]
      have hqp :
          Real.exp (-(((k + 1 : ℕ) : ℝ) * (s / 2))) * Real.exp 1 ^ (k + 1) = q ^ (k + 1) := by
        simp only [q]
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        ring
      calc ‖c (k + 1)‖ * ‖Complex.exp w‖ ^ (k + 1)
          ≤ (M_G * Real.exp (-(((k + 1 : ℕ) : ℝ) * (s / 2)))) * Real.exp 1 ^ (k + 1) :=
            mul_le_mul (hc_bd (k + 1) (by omega)) (pow_le_pow_left₀ (norm_nonneg _) hexp_e _)
              (by positivity) (by positivity)
        _ = M_G * q ^ (k + 1) := by rw [mul_assoc, hqp]
    have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htm hgeom
    rw [hd2_eq_Φ_W w hw_W, ← hsh.tsum_eq]
    calc ‖∑' k : ℕ, c (k + 1) * Complex.exp w ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖c (k + 1) * Complex.exp w ^ (k + 1)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k : ℕ, M_G * q ^ (k + 1) := hsn.tsum_le_tsum htm hgeom
      _ = M_G * (q * (1 - q)⁻¹) := by
            simp only [pow_succ', ← mul_assoc, tsum_mul_left,
              tsum_geometric_of_lt_one hq_pos.le (by linarith)]
      _ ≤ (2 * M_G) * q := by
            have hinv : (1 - q)⁻¹ ≤ 2 := by
              rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
              exact inv_anti₀ (by norm_num) (by linarith)
            have hM : 0 ≤ M_G := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hinv hq_pos.le]
  have hd2_cl : DiffContOnCl ℂ (iteratedDeriv 2 G₂) (Metric.ball 0 1) :=
    (analyticOnNhd_iteratedDeriv hG₂_ana 2).differentiableOn.diffContOnCl_ball
      (Metric.closedBall_subset_ball (by linarith))
  have hsum_le : S_head ≤ (256 * (L : ℝ) * s ^ (L - 2) * Real.exp (1 - s / 2)) * S_head := by
    have haj : ∀ j ∈ Finset.Icc 2 L,
        |a j| * s ^ j ≤ 256 * s ^ (L - 2) * Real.exp (1 - s / 2) * S_head := fun j hj ↦ by
      obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (j - 2)
        zero_lt_one hd2_cl hd2_sph
      have hG₂_j : iteratedDeriv j G₂ 0 = (j.factorial : ℂ) * ((a j : ℝ) : ℂ) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj2
        have heq0 : iteratedDeriv 2 G₂ =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 2 G_loc :=
          Filter.Eventually.mono
            (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)) hd2_loc
        rw [← congrFun (hiter_comp k G₂) 0, heq0.iteratedDeriv_eq k,
          congrFun (hiter_comp k G_loc) 0]
        exact ((div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mp
          (hGloc_coeff (k + 2) (by omega))).trans (mul_comm _ _)
      rw [congrFun (hiter_comp (j - 2) G₂) 0, show j - 2 + 2 = j by omega, hG₂_j,
        norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, one_pow,
        div_one] at hcauchy
      have hfac2 : 2 * ((j - 2).factorial : ℝ) ≤ (j.factorial : ℝ) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj2
        exact_mod_cast (by
          simp only [Nat.factorial_succ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by nlinarith) : 2 * k.factorial ≤ (k + 2).factorial)
      have haj_le : |a j| ≤ M_G * Real.exp (1 - s / 2) :=
        le_of_mul_le_mul_left (by
          have := le_trans (mul_le_mul_of_nonneg_right hfac2 (abs_nonneg _)) hcauchy
          linarith)
          (mul_pos two_pos (Nat.cast_pos.mpr (Nat.factorial_pos (j - 2))))
      rw [show s ^ j = s ^ 2 * s ^ (j - 2) by rw [← pow_add, show 2 + (j - 2) = j by omega]]
      calc |a j| * (s ^ 2 * s ^ (j - 2)) = (|a j| * s ^ 2) * s ^ (j - 2) := by ring
        _ ≤ (256 * Real.exp (1 - s / 2) * S_head) * s ^ (L - 2) := by
              refine mul_le_mul ?_ (pow_le_pow_right₀ (by linarith) (by omega))
                (by positivity) (by positivity)
              have hMG : M_G * s ^ 2 = 256 * S_head := by simp only [M_G]; field_simp [hs_pos.ne']
              have := mul_le_mul_of_nonneg_right haj_le (sq_nonneg s)
              nlinarith [Real.exp_pos (1 - s / 2)]
        _ = 256 * s ^ (L - 2) * Real.exp (1 - s / 2) * S_head := by ring
    calc S_head ≤ ∑ _ ∈ Finset.Icc 2 L, 256 * s ^ (L - 2) * Real.exp (1 - s / 2) * S_head :=
            Finset.sum_le_sum haj
      _ = ((Finset.Icc 2 L).card : ℝ) * (256 * s ^ (L - 2) * Real.exp (1 - s / 2) * S_head) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (256 * s ^ (L - 2) * Real.exp (1 - s / 2) * S_head) :=
            mul_le_mul_of_nonneg_right (by rw [Nat.card_Icc]; exact Nat.cast_le.mpr (by omega))
              (by positivity)
      _ = (256 * (L : ℝ) * s ^ (L - 2) * Real.exp (1 - s / 2)) * S_head := by ring
  by_contra hne0
  have := mul_lt_mul_of_pos_right (large_s_exp_dominates hL hs_sq)
    (lt_of_le_of_ne hS_head_nn (Ne.symm hne0))
  linarith

/-! ### Quantitative Cumulant Domination (`lem_BES`) -/

/-- Lemma 9 (Section 3): quantitative cumulant domination. If $u$ is weakly
positive, conjugate-symmetric, and harmonic on $B(1, 2s)$ ($s > 0$) and its normalized cumulants
satisfy the tail bound $\sum_{j > L} |a_j| s^j \leq \sum_{j = 2}^L |a_j| s^j$ for $L > 2$
(with `tsum` guarded in `ℝ≥0∞`), then there exists $s_* > s \cdot 2^{-6(L+1)}$ such that
$s_*^{j-2} |a_j| \leq |a_2|$ for all $j \geq 2$. -/
theorem lem_BES {s : ℝ} {L : ℕ} {u : ℂ → ℝ}
    (hs : 0 < s) (hL : 2 < L)
    (hwp : IsWeaklyPositiveOnSet u (Metric.ball (1 : ℂ) (2 * s)))
    (hsym : IsSymmetricOnSet u (Metric.ball (1 : ℂ) (2 * s)))
    (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.ball (1 : ℂ) (2 * s)))
    (hcut :
      (∑' j : ℕ,
        ENNReal.ofReal (|normalizedCumulant u (j + (L + 1))| * s ^ (j + (L + 1)))) ≤
      ∑ j ∈ Finset.Icc 2 L, ENNReal.ofReal (|normalizedCumulant u j| * s ^ j)) :
    ∃ sStar : ℝ, s * (2 : ℝ) ^ (-(6 * ((L + 1 : ℕ) : ℝ))) < sStar ∧
      ∀ j : ℕ, 2 ≤ j → sStar ^ (j - 2) * |normalizedCumulant u j| ≤ |normalizedCumulant u 2| := by
  set a : ℕ → ℝ := normalizedCumulant u
  have hrhs : (∑ j ∈ Finset.Icc 2 L, ENNReal.ofReal (|a j| * s ^ j)) =
      ENNReal.ofReal (∑ j ∈ Finset.Icc 2 L, |a j| * s ^ j) :=
    (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
  have hlt_top : (∑' j : ℕ, ENNReal.ofReal (|a (j + (L + 1))| * s ^ (j + (L + 1)))) < ⊤ :=
    lt_of_le_of_lt (hcut.trans_eq hrhs) ENNReal.ofReal_lt_top
  have hsumm_tail : Summable (fun j : ℕ ↦ |a (j + (L + 1))| * s ^ (j + (L + 1))) :=
    (ENNReal.summable_toReal hlt_top.ne).congr fun _ ↦ ENNReal.toReal_ofReal (by positivity)
  have hcut_real : (∑' j : ℕ, |a (j + (L + 1))| * s ^ (j + (L + 1))) ≤
      ∑ j ∈ Finset.Icc 2 L, |a j| * s ^ j := by
    refine (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ by positivity)).mp ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_tail, ← hrhs]
    exact hcut
  by_cases hsum0 : (∑ j ∈ Finset.Icc 2 L, |a j| * s ^ j) = 0
  · have hhead0 : ∀ j ∈ Finset.Icc 2 L, a j = 0 := fun j hj ↦
      abs_eq_zero.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ by positivity).mp hsum0 j hj)).resolve_right (pow_pos hs j).ne')
    have htail0 : ∀ k : ℕ, a (k + (L + 1)) = 0 := fun k ↦
      abs_eq_zero.mp ((mul_eq_zero.mp (le_antisymm
        ((hsumm_tail.le_tsum k fun _ _ ↦ by positivity).trans (hcut_real.trans_eq hsum0))
        (by positivity))).resolve_right (pow_pos hs _).ne')
    refine ⟨s, mul_lt_of_lt_one_right hs
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
        have : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith)), ?_⟩
    intro j hj2
    by_cases hjL : j ≤ L
    · simp [hhead0 j (Finset.mem_Icc.mpr ⟨hj2, hjL⟩)]
    · push Not at hjL
      rw [show j = (j - (L + 1)) + (L + 1) by omega, htail0 (j - (L + 1))]
      simp
  have hne_zero : ∃ m ∈ Finset.Icc 2 L, a m ≠ 0 := by
    by_contra! hall
    exact hsum0 (Finset.sum_eq_zero fun m hm ↦ by simp [hall m hm])
  set S_cut : ℝ := (2048 / (L : ℝ)) * (64 / 49 : ℝ) ^ (L - 2)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : (1 / (64 * (L : ℝ))) * (49 : ℝ) ^ (-(L - 2 : ℤ)) =
      (2 * S_cut) * (2 : ℝ) ^ (-(6 * ((L + 1 : ℕ) : ℝ))) := by
    have h49 : (49 : ℝ) ^ (-(L - 2 : ℤ)) = ((49 : ℝ) ^ (L - 2))⁻¹ := by
      rw [show -(L - 2 : ℤ) = -(((L - 2 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast]
    have h2p : (2 : ℝ) ^ (-(6 * ((L + 1 : ℕ) : ℝ))) =
        ((2 : ℝ) ^ (18 : ℕ))⁻¹ * ((64 : ℝ) ^ (L - 2))⁻¹ := by
      rw [show -(6 * ((L + 1 : ℕ) : ℝ)) = -((18 + 6 * (L - 2) : ℕ) : ℝ) by
            rw [show 18 + 6 * (L - 2) = 6 * (L + 1) by omega]; push_cast; ring,
        Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_add, mul_inv, pow_mul]
      norm_num
    rw [h49, h2p]
    simp only [S_cut, div_pow]
    field_simp [hL_pos.ne']
    norm_num
  have hp : 0 < (2 : ℝ) ^ (-(6 * ((L + 1 : ℕ) : ℝ))) := Real.rpow_pos_of_pos zero_lt_two _
  by_cases hs1 : s ≤ 1
  · obtain ⟨rStar, hr_lo, _, hr_dom⟩ :=
      lem_BES_small hs hs1 hL hwp hsym hharm hsumm_tail hcut_real hne_zero
    refine ⟨rStar, lt_of_lt_of_le ?_ hr_lo, hr_dom⟩
    have hsq := large_s_cutoff_ge_sq hL
    have hL3 : (3 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
    have hS_gt : 1 < 2 * S_cut := by simp only [S_cut] at hsq ⊢; nlinarith
    have h2 : s * ((2 * S_cut) * (2 : ℝ) ^ (-(6 * ((L + 1 : ℕ) : ℝ)))) =
        (s / (64 * (L : ℝ))) * (49 : ℝ) ^ (-(L - 2 : ℤ)) := by rw [← hratio]; ring
    rw [← h2]
    exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left hp hS_gt) hs
  · push Not at hs1
    by_cases hs_med : s ≤ S_cut
    · have hsub : Metric.ball (1 : ℂ) (2 * 1) ⊆ Metric.ball (1 : ℂ) (2 * s) :=
        Metric.ball_subset_ball (by linarith)
      have hsumm1 : Summable (fun j : ℕ ↦ |a (j + (L + 1))| * (1 : ℝ) ^ (j + (L + 1))) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ by
          simp only [one_pow, mul_one]
          exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hs1.le)) hsumm_tail
      have hcut1 : (∑' j : ℕ, |a (j + (L + 1))| * (1 : ℝ) ^ (j + (L + 1))) ≤
          ∑ m ∈ Finset.Icc 2 L, |a m| * (1 : ℝ) ^ m := by
        have h1 : (∑' j : ℕ, |a (j + (L + 1))| * (1 : ℝ) ^ (j + (L + 1))) * s ^ L ≤
            ∑' j : ℕ, |a (j + (L + 1))| * s ^ (j + (L + 1)) := by
          rw [← tsum_mul_right]
          exact (hsumm1.mul_right (s ^ L)).tsum_le_tsum (fun _ ↦ by
            simp only [one_pow, mul_one]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1.le (by omega)) (abs_nonneg _))
            hsumm_tail
        have h2 : (∑ m ∈ Finset.Icc 2 L, |a m| * s ^ m) ≤
            (∑ m ∈ Finset.Icc 2 L, |a m| * (1 : ℝ) ^ m) * s ^ L := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun m hm ↦ by
            simp only [one_pow, mul_one]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1.le (Finset.mem_Icc.mp hm).2)
              (abs_nonneg _)
        exact le_of_mul_le_mul_right (h1.trans (hcut_real.trans h2)) (pow_pos hs L)
      obtain ⟨rStar, hr_lo, _, hr_dom⟩ :=
        lem_BES_small zero_lt_one le_rfl hL (hwp.mono hsub) (hsym.mono hsub) (hharm.mono hsub)
          hsumm1 hcut1 hne_zero
      rw [hratio] at hr_lo
      exact ⟨rStar, lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) hp) hr_lo, hr_dom⟩
    · push Not at hs_med
      have hsumm2 : Summable (fun j : ℕ ↦ |a (j + 2)| * s ^ (j + 2)) :=
        (summable_nat_add_iff (L - 1)).mp (hsumm_tail.congr fun j ↦ by
          simp only [show j + (L - 1) + 2 = j + (L + 1) by omega])
      exact False.elim (hsum0 (lem_BES_large_eq_zero hL
        ((large_s_cutoff_ge_sq hL).trans hs_med.le) hsym hharm hsumm2 hcut_real))

/-- Real-`tsum` specialization of `lem_BES` when the cumulant series at scale $s$ is already known
to be absolutely summable. -/
theorem lem_BES_of_summable {s : ℝ} {L : ℕ} {u : ℂ → ℝ}
    (hs : 0 < s) (hL : 2 < L)
    (hwp : IsWeaklyPositiveOnSet u (Metric.ball (1 : ℂ) (2 * s)))
    (hsym : IsSymmetricOnSet u (Metric.ball (1 : ℂ) (2 * s)))
    (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.ball (1 : ℂ) (2 * s)))
    (hsumm : Summable (fun j : ℕ ↦ |normalizedCumulant u (j + 2)| * s ^ (j + 2)))
    (hcut :
      (∑' j : ℕ, |normalizedCumulant u (j + (L + 1))| * s ^ (j + (L + 1))) ≤
      ∑ j ∈ Finset.Icc 2 L, |normalizedCumulant u j| * s ^ j) :
    ∃ sStar : ℝ, s * (2 : ℝ) ^ (-(6 * ((L + 1 : ℕ) : ℝ))) < sStar ∧
      ∀ j : ℕ, 2 ≤ j → sStar ^ (j - 2) * |normalizedCumulant u j| ≤ |normalizedCumulant u 2| := by
  have hsumm_tail :
      Summable (fun j : ℕ ↦ |normalizedCumulant u (j + (L + 1))| * s ^ (j + (L + 1))) := by
    have hidx : ∀ j : ℕ, j + (L - 1) + 2 = j + (L + 1) := fun j ↦ by omega
    simpa [hidx] using (summable_nat_add_iff (L - 1)).mpr hsumm
  refine lem_BES hs hL hwp hsym hharm ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_tail,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact ENNReal.ofReal_le_ofReal hcut

end Papers.arxiv_2102_07699

end

end
