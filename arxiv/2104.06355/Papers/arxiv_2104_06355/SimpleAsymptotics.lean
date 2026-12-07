module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06355.SimpleHypotheses

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Asymptotic Stein Bounds and Chernoff LRT Inequalities for `arXiv:2104.06355v1`

This module continues Section 2 and Section 3 of M. V. Burnashev,
*"On Minimax Detection of Gaussian Stochastic Sequences and Gaussian Stationary Signals"*
(`arXiv:2104.06355v1`):

* Uniform `O(n^{1/p})` control of `μ₀(α, M)` under Assumption II (`assumptionII_mu0_bound`,
  `assumptionII_mu0_div_n_tendsto_zero`).
* Non-asymptotic strong-converse lower bound (`simpleMissProb_ge_strong_converse`) and uniform
  fixed-`α` Stein limit (`uniform_tendsto_log_simpleMissProb_div_n`, Eq. (20)).
* General and diagonal Chernoff upper bounds for likelihood-ratio acceptance regions
  (`missProbMatrix_acceptRegion_le_chernoff`, `missProbMatrix_acceptRegion_le_chernoff_diagonal`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

private lemma assumptionII_moment_bound {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {δ C p : ℝ} (hp0 : 0 < p) (hp_le : p ≤ 1 + δ)
    (hbound : (n : ℝ)⁻¹ * eigInvSubOnePowerSum (1 + δ) M ≤ C) :
    (n : ℝ)⁻¹ * eigInvSubOnePowerSum p M ≤ C + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [eigInvSubOnePowerSum_eq hM]
  rw [eigInvSubOnePowerSum_eq hM] at hbound
  have hpt (i : Fin n) :
      |(hM.1.eigenvalues i)⁻¹ - 1| ^ p ≤ |(hM.1.eigenvalues i)⁻¹ - 1| ^ (1 + δ) + 1 := by
    by_cases hle1 : |(hM.1.eigenvalues i)⁻¹ - 1| ≤ 1
    · calc |(hM.1.eigenvalues i)⁻¹ - 1| ^ p
          ≤ 1 := Real.rpow_le_one (abs_nonneg _) hle1 hp0.le
        _ ≤ |(hM.1.eigenvalues i)⁻¹ - 1| ^ (1 + δ) + 1 :=
            le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    · calc |(hM.1.eigenvalues i)⁻¹ - 1| ^ p
          ≤ |(hM.1.eigenvalues i)⁻¹ - 1| ^ (1 + δ) :=
            Real.rpow_le_rpow_of_exponent_le (not_le.mp hle1).le hp_le
        _ ≤ |(hM.1.eigenvalues i)⁻¹ - 1| ^ (1 + δ) + 1 := le_add_of_nonneg_right zero_le_one
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, |(hM.1.eigenvalues i)⁻¹ - 1| ^ p
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (|(hM.1.eigenvalues i)⁻¹ - 1| ^ (1 + δ) + 1) := by
        gcongr with i _; exact hpt i
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, |(hM.1.eigenvalues i)⁻¹ - 1| ^ (1 + δ) +
          (n : ℝ)⁻¹ * (n : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, mul_add]
    _ ≤ C + 1 := by rw [inv_mul_cancel₀ hn_pos.ne']; linarith

/-- Uniform `O(n^{1/p})` moment bound on `μ₀(α, M)` under `AssumptionII`. -/
theorem assumptionII_mu0_bound {ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hII : AssumptionII ℳ) (hpos : ∀ n, ∀ M ∈ ℳ n, M.PosDef)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ p : ℝ, 1 < p ∧ p ≤ 2 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ M ∈ ℳ n, mu0 α M ≤ (3 * C * (n : ℝ) / α) ^ (1 / p) := by
  rw [assumptionII_def] at hII
  rcases hII with ⟨δ, hδ, C, hC0, N, hN⟩
  let p : ℝ := min (1 + δ) 2
  have hp1 : 1 < p := lt_min (by linarith) (by norm_num)
  have hp2 : p ≤ 2 := min_le_right _ _
  have hp_le : p ≤ 1 + δ := min_le_left _ _
  have hp0 : 0 < p := zero_lt_one.trans hp1
  refine ⟨p, hp1, hp2, C + 1, by linarith, max N 1, fun n hn M hMmem ↦ ?_⟩
  have hM := hpos n M hMmem
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hbound_raw := hN n (le_trans (le_max_left N 1) hn) M hMmem
  have hsum_le := assumptionII_moment_bound hn1 hM hp0 hp_le hbound_raw
  exact corollary_1 hα0 hα1 hM hp1 hp2 hsum_le

/-- Uniform vanishing of `n⁻¹ μ₀(α, M)` under `AssumptionII`. -/
theorem assumptionII_mu0_div_n_tendsto_zero {ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hII : AssumptionII ℳ) (hpos : ∀ n, ∀ M ∈ ℳ n, M.PosDef)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ M ∈ ℳ n, (n : ℝ)⁻¹ * mu0 α M ≤ ε := by
  obtain ⟨p, hp1, _, C, hC0, N0, hN0⟩ := assumptionII_mu0_bound hII hpos hα0 hα1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let K : ℝ := (3 * C / α) ^ (1 / p)
  have ht : Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (1 / p - 1)) atTop (𝓝 0) := by
    have hneg : 1 / p - 1 < 0 := sub_neg.mpr ((div_lt_one hp0).mpr hp1)
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 / p - 1))).comp
      tendsto_natCast_atTop_atTop |>.const_mul K
  intro ε hε
  obtain ⟨N1, hN1⟩ := (eventually_atTop.mp (ht.eventually (gt_mem_nhds hε)))
  refine ⟨max (max N0 N1) 1, fun n hn M hMmem ↦ ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_trans (le_max_left N0 N1) (le_max_left _ 1)) hn
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_right N0 N1) (le_max_left _ 1)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ 1) hn)
  have hmu := hN0 n hn0 M hMmem
  have hpow_eq : (3 * C * (n : ℝ) / α) ^ (1 / p) = K * (n : ℝ) ^ (1 / p) := by
    dsimp [K]
    rw [show 3 * C * (n : ℝ) / α = (3 * C / α) * (n : ℝ) by ring,
      Real.mul_rpow (by positivity) hn_pos.le]
  have hmul_eq : (n : ℝ)⁻¹ * (K * (n : ℝ) ^ (1 / p)) = K * (n : ℝ) ^ (1 / p - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one]
    ring
  calc (n : ℝ)⁻¹ * mu0 α M
      ≤ (n : ℝ)⁻¹ * (3 * C * (n : ℝ) / α) ^ (1 / p) :=
        mul_le_mul_of_nonneg_left hmu (inv_nonneg.mpr hn_pos.le)
    _ = K * (n : ℝ) ^ (1 / p - 1) := by rw [hpow_eq, hmul_eq]
    _ ≤ ε := (hN1 n hn1).le

/-- Non-asymptotic strong-converse lower bound for `simpleMissProb α M`:
if `P_{I_n}(|f_M - D(I_n || M)| ≥ ν) ≤ (1 - α) / 2`, then
`((1 - α) / 2) * exp(-(D(I_n || M) + ν)) ≤ β(α, M)`. -/
theorem simpleMissProb_ge_strong_converse {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {ν : ℝ}
    (hconc : (noiseLaw n).real { y | ν ≤ |llrFun M y - klDivOne M| } ≤ (1 - α) / 2) :
    ((1 - α) / 2) * Real.exp (-(klDivOne M + ν)) ≤ simpleMissProb α M := by
  rw [simpleMissProb_def]
  refine le_csInf ?_ ?_
  · refine ⟨missProbMatrix Set.univ M, Set.univ, MeasurableSet.univ, ?_, rfl⟩
    simp [falseAlarmProb_def, hα0]
  · rintro _ ⟨D, hDm, hDα, rfl⟩
    let E : Set (EuclideanSpace ℝ (Fin n)) := { y | |llrFun M y - klDivOne M| < ν }
    have hEm : MeasurableSet E :=
      (continuous_abs.measurable.comp ((measurable_llrFun M).sub_const _)) measurableSet_Iio
    have hEc : Eᶜ = { y | ν ≤ |llrFun M y - klDivOne M| } := by
      ext y; simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_lt]
    have hD_ge : 1 - α ≤ (noiseLaw n).real D := by
      have hsum : (noiseLaw n).real D + (noiseLaw n).real Dᶜ = 1 := by
        simpa using measureReal_add_measureReal_compl hDm (μ := noiseLaw n)
      rw [falseAlarmProb_def] at hDα
      linarith
    have hDE_ge : (1 - α) / 2 ≤ (noiseLaw n).real (D ∩ E) := by
      have hpart : (noiseLaw n).real D =
          (noiseLaw n).real (D ∩ E) + (noiseLaw n).real (D \ E) := by
        rw [← measureReal_inter_add_sdiff (s := D) hEm (μ := noiseLaw n)]
      have hdiff_le : (noiseLaw n).real (D \ E) ≤ (noiseLaw n).real Eᶜ :=
        measureReal_mono (fun y hy ↦ hy.2) (measure_ne_top _ _)
      rw [hEc] at hdiff_le
      linarith
    have hnoise_eq : noiseLaw n = volume.withDensity (multivariateGaussianPDF 0 1) := by
      rw [noiseLaw_def, multivariateGaussian_eq_withDensity Matrix.PosDef.one]
    have halt_eq : altLaw M = volume.withDensity (multivariateGaussianPDF 0 M) := by
      rw [altLaw_def, multivariateGaussian_eq_withDensity hM]
    have hle_lint : ENNReal.ofReal (Real.exp (-(klDivOne M + ν))) *
        ∫⁻ y in D ∩ E, multivariateGaussianPDF 0 1 y ∂volume ≤
        ∫⁻ y in D ∩ E, multivariateGaussianPDF 0 M y ∂volume := by
      rw [← lintegral_const_mul _ (measurable_multivariateGaussianPDF 0 1)]
      refine setLIntegral_mono_ae (measurable_multivariateGaussianPDF 0 M).aemeasurable ?_
      filter_upwards with y hy
      have hyE : |llrFun M y - klDivOne M| < ν := hy.2
      have hllr_le : llrFun M y ≤ klDivOne M + ν := by
        linarith [(abs_lt.mp hyE).2]
      rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [multivariateGaussianPDFReal_eq_noise_mul_exp hM y,
        mul_comm (Real.exp (-(klDivOne M + ν)))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (multivariateGaussianPDFReal_nonneg 0 1 y)
    have hns_DE : (noiseLaw n) (D ∩ E) =
        ∫⁻ y in D ∩ E, multivariateGaussianPDF 0 1 y ∂volume := by
      rw [hnoise_eq, withDensity_apply _ (hDm.inter hEm)]
    have halt_DE : (altLaw M) (D ∩ E) =
        ∫⁻ y in D ∩ E, multivariateGaussianPDF 0 M y ∂volume := by
      rw [halt_eq, withDensity_apply _ (hDm.inter hEm)]
    rw [← hns_DE, ← halt_DE] at hle_lint
    have hreal_DE : Real.exp (-(klDivOne M + ν)) * (noiseLaw n).real (D ∩ E) ≤
        (altLaw M).real (D ∩ E) := by
      have htoReal := ENNReal.toReal_mono (measure_ne_top (altLaw M) _) hle_lint
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ← measureReal_def, ← measureReal_def] at htoReal
    have hmono_D : (altLaw M).real (D ∩ E) ≤ missProbMatrix D M := by
      rw [missProbMatrix_def]
      exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
    calc ((1 - α) / 2) * Real.exp (-(klDivOne M + ν))
        = Real.exp (-(klDivOne M + ν)) * ((1 - α) / 2) := mul_comm _ _
      _ ≤ Real.exp (-(klDivOne M + ν)) * (noiseLaw n).real (D ∩ E) :=
          mul_le_mul_of_nonneg_left hDE_ge (Real.exp_pos _).le
      _ ≤ (altLaw M).real (D ∩ E) := hreal_DE
      _ ≤ missProbMatrix D M := hmono_D

/-- Uniform strong-converse Stein limit for simple hypotheses under Assumptions I and II:
`n⁻¹ ln β(α, M_n(θ)) → -L θ / 2` uniformly over `θ : Θ` for every fixed `0 < α < 1`. -/
theorem uniform_tendsto_log_simpleMissProb_div_n
    {Θ : Type*} {M : Θ → ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : Θ → ℝ}
    (hI : AssumptionI M L)
    (hII : AssumptionII (fun n ↦ Set.range (fun θ ↦ M θ n)))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ,
      |(n : ℝ)⁻¹ * Real.log (simpleMissProb α (M θ n)) - (-L θ / 2)| < ε := by
  have hI' := hI
  rw [assumptionI_iff] at hI'
  rcases hI' with ⟨_, hpos, hkl_unif⟩
  have hpos_set : ∀ n, ∀ A ∈ Set.range (fun θ ↦ M θ n), A.PosDef := by
    rintro n _ ⟨θ, rfl⟩
    exact hpos θ n
  have hII' := hII
  rw [assumptionII_def] at hII'
  rcases hII' with ⟨δ, hδ, C, hC0, N_II, hN_II⟩
  let p : ℝ := min (1 + δ) 2
  have hp1 : 1 < p := lt_min (by linarith) (by norm_num)
  have hp2 : p ≤ 2 := min_le_right _ _
  have hp_le : p ≤ 1 + δ := min_le_left _ _
  have hp0 : 0 < p := zero_lt_one.trans hp1
  intro ε hε
  obtain ⟨N_kl, hN_kl⟩ := hkl_unif (ε / 2) (by linarith)
  obtain ⟨N_mu, hN_mu⟩ :=
    assumptionII_mu0_div_n_tendsto_zero hII hpos_set hα0 hα1 (ε / 2) (by linarith)
  have hc_pos : 0 < (1 - α) / 2 := by linarith
  have hlog_tend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((1 - α) / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (Real.log ((1 - α) / 2))
  obtain ⟨N_c, hN_c⟩ := (eventually_atTop.mp (hlog_tend.eventually
    (Metric.ball_mem_nhds 0 (by linarith : 0 < ε / 4))))
  let K_conc : ℝ := 3 * (C + 1) * (ε / 4) ^ (-p)
  have ht_conc : Tendsto (fun n : ℕ ↦ K_conc * (n : ℝ) ^ (1 - p)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - p))).comp
      tendsto_natCast_atTop_atTop |>.const_mul K_conc
  obtain ⟨N_conc, hN_conc⟩ := (eventually_atTop.mp (ht_conc.eventually
    (gt_mem_nhds (by linarith : 0 < (1 - α) / 2))))
  refine ⟨max (max (max N_kl N_mu) (max N_II N_c)) (max N_conc 1), fun n hn θ ↦ ?_⟩
  have hM := hpos θ n
  have hMmem : M θ n ∈ Set.range (fun θ' ↦ M θ' n) := ⟨θ, rfl⟩
  have hn_kl : N_kl ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hn_mu : N_mu ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hn_II : N_II ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
  have hn_c : N_c ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
  have hn_conc : N_conc ≤ n := le_trans (le_trans (le_max_left _ 1) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ 1) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hkl_close : |(n : ℝ)⁻¹ * (2 * klDivOne (M θ n)) - L θ| < ε / 2 := by
    have hsum := hN_kl n hn_kl θ hM
    rwa [← (by rw [klDivOne_eq_sum_eigenvalues hM]; ring :
      2 * klDivOne (M θ n) = ∑ i : Fin n, klScalarDiv (hM.1.eigenvalues i))] at hsum
  have hkl_close_b := abs_lt.mp hkl_close
  have hkl_div_u : (n : ℝ)⁻¹ * klDivOne (M θ n) < L θ / 2 + ε / 4 := by
    have hmul : (n : ℝ)⁻¹ * (2 * klDivOne (M θ n)) < L θ + ε / 2 := by linarith [hkl_close_b.2]
    linarith [show (n : ℝ)⁻¹ * (2 * klDivOne (M θ n)) = 2 * ((n : ℝ)⁻¹ * klDivOne (M θ n)) by ring]
  have hkl_div_l : L θ / 2 - ε / 4 < (n : ℝ)⁻¹ * klDivOne (M θ n) := by
    have hmul : L θ - ε / 2 < (n : ℝ)⁻¹ * (2 * klDivOne (M θ n)) := by linarith [hkl_close_b.1]
    linarith [show (n : ℝ)⁻¹ * (2 * klDivOne (M θ n)) = 2 * ((n : ℝ)⁻¹ * klDivOne (M θ n)) by ring]
  have hupper : (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M θ n)) < -L θ / 2 + ε := by
    have hth3 := theorem_3_upper hα0 hα1 hM
    have hmu := hN_mu n hn_mu (M θ n) hMmem
    calc (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M θ n))
        ≤ (n : ℝ)⁻¹ * (-klDivOne (M θ n) + mu0 α (M θ n)) :=
          mul_le_mul_of_nonneg_left hth3 (inv_nonneg.mpr hn_pos.le)
      _ = -((n : ℝ)⁻¹ * klDivOne (M θ n)) + (n : ℝ)⁻¹ * mu0 α (M θ n) := by ring
      _ < -(L θ / 2 - ε / 4) + ε / 2 := add_lt_add_of_lt_of_le (by linarith) hmu
      _ < -L θ / 2 + ε := by linarith
  have hconc_n : (noiseLaw n).real
      { y | (ε / 4) * (n : ℝ) ≤ |llrFun (M θ n) y - klDivOne (M θ n)| } ≤ (1 - α) / 2 := by
    have hdiv_le := assumptionII_moment_bound hn1 hM hp0 hp_le (hN_II n hn_II (M θ n) hMmem)
    have hsum_le : eigInvSubOnePowerSum p (M θ n) ≤ (C + 1) * (n : ℝ) := by
      calc eigInvSubOnePowerSum p (M θ n)
          = (n : ℝ) * ((n : ℝ)⁻¹ * eigInvSubOnePowerSum p (M θ n)) := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * (C + 1) := mul_le_mul_of_nonneg_left hdiv_le hn_pos.le
        _ = (C + 1) * (n : ℝ) := mul_comm _ _
    have hsplit_rpow : ((ε / 4) * (n : ℝ)) ^ (-p) = (ε / 4) ^ (-p) * (n : ℝ) ^ (-p) := by
      rw [Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) hn_pos.le, mul_inv,
        ← Real.rpow_neg (by positivity), ← Real.rpow_neg hn_pos.le]
    have hrpow_n : (n : ℝ) * (n : ℝ) ^ (-p) = (n : ℝ) ^ (1 - p) := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
    calc (noiseLaw n).real { y | (ε / 4) * (n : ℝ) ≤ |llrFun (M θ n) y - klDivOne (M θ n)| }
        ≤ 3 * eigInvSubOnePowerSum p (M θ n) * ((ε / 4) * (n : ℝ)) ^ (-p) :=
          noiseLaw_abs_llrFun_sub_klDivOne_le hM hp1 hp2 (by positivity)
      _ ≤ 3 * ((C + 1) * (n : ℝ)) * ((ε / 4) * (n : ℝ)) ^ (-p) := by gcongr
      _ = K_conc * (n : ℝ) ^ (1 - p) := by dsimp [K_conc]; rw [hsplit_rpow, ← hrpow_n]; ring
      _ ≤ (1 - α) / 2 := (hN_conc n hn_conc).le
  have hlower : -L θ / 2 - ε < (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M θ n)) := by
    have hsc := simpleMissProb_ge_strong_converse hα0.le hM hconc_n
    have hlog_sc := Real.log_le_log (by positivity) hsc
    rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_sc
    have hc_close : -(ε / 4) < (n : ℝ)⁻¹ * Real.log ((1 - α) / 2) := by
      have hm := hN_c n hn_c
      rw [Real.dist_eq, sub_zero, abs_lt] at hm
      exact hm.1
    have hsc_div : (n : ℝ)⁻¹ * (Real.log ((1 - α) / 2) + -(klDivOne (M θ n) + (ε / 4) * (n : ℝ))) ≤
        (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M θ n)) :=
      mul_le_mul_of_nonneg_left hlog_sc (inv_nonneg.mpr hn_pos.le)
    have hsimp : (n : ℝ)⁻¹ * (Real.log ((1 - α) / 2) + -(klDivOne (M θ n) + (ε / 4) * (n : ℝ))) =
        (n : ℝ)⁻¹ * Real.log ((1 - α) / 2) - (n : ℝ)⁻¹ * klDivOne (M θ n) - ε / 4 := by
      field_simp [hn_pos.ne']; ring
    rw [hsimp] at hsc_div
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Fixed-`α` strong-converse Stein limit (Eq. (20) at `main.tex:372-378` for any fixed
`0 < α < 1`) for a single sequence `M_n` satisfying Assumptions I and II. -/
theorem tendsto_log_simpleMissProb_div_n
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L))
    (hII : AssumptionII (fun n ↦ {M n}))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M n))) atTop (𝓝 (-L / 2)) := by
  have hII' : AssumptionII (fun n ↦ Set.range (fun (_ : Unit) ↦ M n)) := by
    simpa [Set.range_const] using hII
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_tendsto_log_simpleMissProb_div_n hI hII' hα0 hα1 ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact hN n hn ()

/-- Iterated Stein limit (Eq. (20) at `main.tex:372-378`):
`lim_{α → 0⁺} lim_{n → ∞} n⁻¹ ln β(α, M_n) = -lim_{n → ∞} n⁻¹ D(I_n || M_n) = -L / 2`. -/
theorem tendsto_stein_limit
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L))
    (hII : AssumptionII (fun n ↦ {M n})) :
    Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹ * klDivOne (M n)) atTop (𝓝 (-L / 2)) ∧
    Tendsto (fun α : ℝ ↦ limUnder atTop fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M n)))
      (𝓝[>] 0) (𝓝 (-L / 2)) := by
  have hI_copy := hI
  rw [assumptionI_iff] at hI_copy
  rcases hI_copy with ⟨_, hpos, hkl_unif⟩
  have hkl_tend : Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹ * klDivOne (M n)) atTop (𝓝 (-L / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hkl_unif (2 * ε) (by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hMn := hpos () n
    have hsum := hN n hn () hMn
    rw [← (by rw [klDivOne_eq_sum_eigenvalues hMn]; ring :
      2 * klDivOne (M n) = ∑ i : Fin n, klScalarDiv (hMn.1.eigenvalues i))] at hsum
    rw [Real.dist_eq]
    have heq : -(n : ℝ)⁻¹ * klDivOne (M n) - (-L / 2) =
        -((n : ℝ)⁻¹ * (2 * klDivOne (M n)) - L) / 2 := by ring
    rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨hkl_tend, ?_⟩
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α hα
  exact (tendsto_log_simpleMissProb_div_n hI hII hα.1 hα.2).limUnder_eq

/-- Iterated Stein limit (Eq. (20) at `main.tex:372-378`) for any composite minimax class
satisfying `MinimaxRateClass α M ℳ` across `α ∈ (0, 1)`. -/
theorem tendsto_minimaxMissProb_stein_limit
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L))
    (hII : AssumptionII (fun n ↦ {M n}))
    {ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hMM : ∀ α ∈ Set.Ioo (0 : ℝ) 1, MinimaxRateClass α M ℳ) :
    Tendsto (fun α : ℝ ↦ limUnder atTop fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (ℳ n)))
      (𝓝[>] 0) (𝓝 (-L / 2)) := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α hα
  have h := (minimaxRateClass_def α M ℳ).mp (hMM α hα)
  rcases h with ⟨_, _, d, hsimple, hminimax⟩
  have hd : d = -L / 2 :=
    tendsto_nhds_unique hsimple (tendsto_log_simpleMissProb_div_n hI hII hα.1 hα.2)
  exact (hd ▸ hminimax).limUnder_eq

/-- Iterated Stein limit (Eq. (20) at `main.tex:372-378`) for any LRT family satisfying
`LRTRateClass α M ℳ (D α)` across `α ∈ (0, 1)`. -/
theorem tendsto_lrt_missProb_stein_limit
    {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L))
    (hII : AssumptionII (fun n ↦ {M n}))
    {ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    {D : ℝ → ∀ n, Set (EuclideanSpace ℝ (Fin n))}
    (hLRT : ∀ α ∈ Set.Ioo (0 : ℝ) 1, LRTRateClass α M ℳ (D α)) :
    Tendsto (fun α : ℝ ↦ limUnder atTop fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log (missProb (D α n) (ℳ n)))
      (𝓝[>] 0) (𝓝 (-L / 2)) := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α hα
  have h := (lrtRateClass_def α M ℳ (D α)).mp (hLRT α hα)
  rcases h with ⟨_, _, _, d, hsimple, hlrt⟩
  have hd : d = -L / 2 :=
    tendsto_nhds_unique hsimple (tendsto_log_simpleMissProb_div_n hI hII hα.1 hα.2)
  exact (hd ▸ hlrt).limUnder_eq

/-! ### 5. General and diagonal Chernoff upper bounds for LRT miss probability -/

/-- General Chernoff upper bound on `Q_V({ γ ≤ f_M(y) })` for any `r ≥ 0` such that
`V⁻¹ - r (M⁻¹ - I_n) > 0`. -/
theorem missProbMatrix_acceptRegion_le_chernoff {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hV : V.PosDef) (γ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hpos : (V⁻¹ - r • (M⁻¹ - 1)).PosDef) :
    missProbMatrix (acceptRegion M γ) V ≤
      Real.exp (-r * γ) * M.det ^ (r / 2) * (1 - r • ((M⁻¹ - 1) * V)).det ^ (-1 / 2 : ℝ) := by
  have hΘ : (M⁻¹ - 1).IsHermitian := hM.inv.1.sub Matrix.isHermitian_one
  have hsqrt : (1 - (2 * (r / 2)) • (CFC.sqrt V * (M⁻¹ - 1) * CFC.sqrt V)).PosDef := by
    rw [show 2 * (r / 2) = r by ring]
    exact (Matrix.PosDef.posDef_inv_sub_smul_iff hV (M⁻¹ - 1) r).mp hpos
  have hmem : r / 2 ∈ integrableExpSet (fun y ↦ ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫)
      (multivariateGaussian 0 V) :=
    (mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff V hΘ (r / 2)).mpr hsqrt
  have hint_quad : Integrable
      (fun y ↦ Real.exp ((r / 2) * ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫)) (altLaw V) := by
    rw [altLaw_def]
    exact hmem
  have hint_full : Integrable
      (fun y ↦ Real.exp (-r * γ) * Real.exp (r * llrFun M y)) (altLaw V) := by
    have heq : (fun y ↦ Real.exp (-r * γ) * Real.exp (r * llrFun M y)) =
        fun y ↦ (Real.exp (-r * γ) * M.det ^ (r / 2)) *
          Real.exp ((r / 2) * ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫) := by
      ext y
      rw [llrFun_def]
      have hexp_det : Real.exp (Real.log M.det * (r / 2)) = M.det ^ (r / 2) :=
        (Real.rpow_def_of_pos hM.det_pos (r / 2)).symm
      rw [show r * (2⁻¹ * (Real.log M.det + ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫)) =
          Real.log M.det * (r / 2) + (r / 2) * ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫ by ring,
        Real.exp_add, hexp_det, mul_assoc]
    rw [heq]
    exact hint_quad.const_mul _
  have hmgf := mgf_inner_toEuclideanLin_multivariateGaussian hV.posSemidef hΘ hsqrt
  rw [show 2 * (r / 2) = r by ring] at hmgf
  calc missProbMatrix (acceptRegion M γ) V
      = (altLaw V).real (acceptRegion M γ) := by rw [missProbMatrix_def]
    _ = ∫ _y in acceptRegion M γ, (1 : ℝ) ∂(altLaw V) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ y in acceptRegion M γ, Real.exp (-r * γ) * Real.exp (r * llrFun M y) ∂(altLaw V) := by
        refine setIntegral_mono_on integrableOn_const hint_full.integrableOn
          (measurableSet_acceptRegion M γ) fun y hy ↦ ?_
        rw [acceptRegion_def, Set.mem_ofPred_eq] at hy
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
    _ ≤ ∫ y, Real.exp (-r * γ) * Real.exp (r * llrFun M y) ∂(altLaw V) :=
        setIntegral_le_integral hint_full (Eventually.of_forall fun _ ↦ by positivity)
    _ = Real.exp (-r * γ) * M.det ^ (r / 2) *
          mgf (fun y ↦ ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫) (multivariateGaussian 0 V) (r / 2) := by
        have heq : (fun y ↦ Real.exp (-r * γ) * Real.exp (r * llrFun M y)) =
            fun y ↦ (Real.exp (-r * γ) * M.det ^ (r / 2)) *
              Real.exp ((r / 2) * ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫) := by
          ext y
          rw [llrFun_def]
          have hexp_det : Real.exp (Real.log M.det * (r / 2)) = M.det ^ (r / 2) :=
            (Real.rpow_def_of_pos hM.det_pos (r / 2)).symm
          rw [show r * (2⁻¹ * (Real.log M.det + ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫)) =
              Real.log M.det * (r / 2) + (r / 2) * ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫ by ring,
            Real.exp_add, hexp_det, mul_assoc]
        rw [heq, integral_const_mul, altLaw_def, mgf, mul_assoc]
    _ = Real.exp (-r * γ) * M.det ^ (r / 2) *
          (1 - r • ((M⁻¹ - 1) * V)).det ^ (-1 / 2 : ℝ) := by
        rw [hmgf]

private lemma finset_prod_rpow_nonneg_asymp {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hf_s : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Real.mul_rpow hf_a hf_s,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.prod_insert ha]

/-- Diagonal specialization of `missProbMatrix_acceptRegion_le_chernoff`. -/
theorem missProbMatrix_acceptRegion_le_chernoff_diagonal {n : ℕ} {lam nu : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hnu : ∀ i, 0 < nu i) (γ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hpos : ∀ i, 0 < (nu i)⁻¹ - r * ((lam i)⁻¹ - 1)) :
    missProbMatrix (acceptRegion (Matrix.diagonal lam) γ) (Matrix.diagonal nu) ≤
      Real.exp (-r * γ) *
        ∏ i : Fin n, lam i ^ (r / 2) * (1 - r * ((lam i)⁻¹ - 1) * nu i) ^ (-1 / 2 : ℝ) := by
  have hM : (Matrix.diagonal lam).PosDef := Matrix.posDef_diagonal_iff.mpr hlam
  have hV : (Matrix.diagonal nu).PosDef := Matrix.posDef_diagonal_iff.mpr hnu
  have hMinv : (Matrix.diagonal lam)⁻¹ = Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, (hlam _).ne', Matrix.one_apply]
  have hVinv : (Matrix.diagonal nu)⁻¹ = Matrix.diagonal (fun i ↦ (nu i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, (hnu _).ne', Matrix.one_apply]
  have hmat_pos : ((Matrix.diagonal nu)⁻¹ - r • ((Matrix.diagonal lam)⁻¹ - 1)).PosDef := by
    rw [hVinv, hMinv]
    have heq : Matrix.diagonal (fun i ↦ (nu i)⁻¹) - r • (Matrix.diagonal (fun i ↦ (lam i)⁻¹) - 1) =
        Matrix.diagonal (fun i ↦ (nu i)⁻¹ - r * ((lam i)⁻¹ - 1)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [heq, Matrix.posDef_diagonal_iff]
    exact hpos
  have hchern := missProbMatrix_acceptRegion_le_chernoff hM hV γ hr hmat_pos
  have hfactor : 1 - r • (((Matrix.diagonal lam)⁻¹ - 1) * Matrix.diagonal nu) =
      Matrix.diagonal (fun i ↦ 1 - r * ((lam i)⁻¹ - 1) * nu i) := by
    rw [hMinv]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_assoc]
    · simp [hij]
  have hdet_pos (i : Fin n) : 0 ≤ 1 - r * ((lam i)⁻¹ - 1) * nu i := by
    have h1 : 1 - r * ((lam i)⁻¹ - 1) * nu i = nu i * ((nu i)⁻¹ - r * ((lam i)⁻¹ - 1)) := by
      field_simp [(hnu i).ne']
    rw [h1]
    exact mul_nonneg (hnu i).le (hpos i).le
  rw [hfactor, Matrix.det_diagonal, Matrix.det_diagonal,
    finset_prod_rpow_nonneg_asymp _ _ (fun i _ ↦ (hlam i).le) _,
    finset_prod_rpow_nonneg_asymp _ _ (fun i _ ↦ hdet_pos i) _,
    mul_assoc, ← Finset.prod_mul_distrib] at hchern
  exact hchern

end Papers.arxiv_2104_06355

end
