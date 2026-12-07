module

/- Source paper attribution (adapted work):
   Adapted from Yue Ju, Tianshi Chen, Biqiang Mu, Lennart Ljung
   (https://arxiv.org/abs/2112.10319); copyright (c) 2021 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, and
Lennart Ljung, "A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator
for Finite Impulse Response Model", arXiv:2112.10319 (v2), https://arxiv.org/abs/2112.10319.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2112_10319.ConvergenceTools
public import Papers.arxiv_2112_10319.FilteredWhiteNoise
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2112_10319.FilteredNoiseMoments
import Papers.arxiv_2112_10319.InputNoiseCoupling
import Papers.arxiv_2112_10319.StochasticBounds

/-!
# Ergodic Sample-Autocovariance Limits and Higher-Order Moment Bounds

This module formalizes the ergodic strong law for sample autocovariances and sample cross-means
of causal filtered fourth-moment innovation processes together with the fourth- and eighth-moment
decay bounds for normalized cross-products, sample Gram matrices, and sample noise variances in
`arXiv:2112.10319v2`.

## Main declarations

- `FIRLeastSquares.tendstoAE_sample_cross_mean_ergodic`:
  almost sure convergence to zero of centered sample cross-means
  `N⁻¹ ∑_{t=1}^N (s(t) m(t - τ) - 𝔼[s(t) m(t - τ)])`.
- `FIRLeastSquares.tendstoAE_sample_autocovariance_ergodic`:
  almost sure convergence of sample lag products `N⁻¹ ∑_{t=1}^N s(t) s(t - τ)` to `R_s(τ)`.
- `FIRLeastSquares.exists_fourthMoment_cross_div_N_bound_stationary`,
  `FIRLeastSquares.exists_fourthMoment_cross_div_N_bound`:
  `O(N⁻²)` fourth-moment bound for `N⁻¹ Φᵀ V` (stationary and pre-windowed design matrices).
- `FIRLeastSquares.exists_eighthMoment_cross_and_fourthMoment_gram_noise_bound_stationary`,
  `FIRLeastSquares.exists_eighthMoment_cross_and_fourthMoment_gram_noise_bound`:
  joint `O(N⁻⁴)` eighth-moment bound for `N⁻¹ Φᵀ V` and `O(N⁻²)` fourth-moment bounds for
  `N⁻¹ Φᵀ Φ - Σ` and `N⁻¹ Vᵀ V - σ²` under bounded eighth innovation and noise moments.
- `FIRLeastSquares.exists_eighthMoment_gram_and_noise_bound_stationary`,
  `FIRLeastSquares.exists_eighthMoment_gram_and_noise_bound`:
  joint `O(N⁻⁴)` eighth-moment bounds for `N⁻¹ Φᵀ Φ - Σ` and `N⁻¹ Vᵀ V - σ²` under bounded
  sixteenth innovation and noise moments.

## Source correspondence

- Appendix B, Lemma B.2 (`\label{lemma:ergodic theory}`, `Tutorial_ls_estimator.tex`
  lines 1314–1330): `tendstoAE_sample_autocovariance_ergodic`,
  `tendstoAE_sample_cross_mean_ergodic`.
- Section III, Theorem 4 (`\label{thm:boundedness of 4th moments of PVN}`, lines 406–412;
  Appendix A.5, lines 951–961): `exists_fourthMoment_cross_div_N_bound_stationary`,
  `exists_fourthMoment_cross_div_N_bound`.
- Section III, Theorem 5 (`\label{thm:boundedness of 8th moment of PVN and 4th moment of VVN}`,
  lines 414–421; Appendix A.5, lines 951–992):
  `exists_eighthMoment_cross_and_fourthMoment_gram_noise_bound_stationary`,
  `exists_eighthMoment_cross_and_fourthMoment_gram_noise_bound`.
- Section III, Theorem 6 (`\label{thm:boundedness of 8th moment of PPN and VVN}`,
  lines 423–430; Appendix A.5, lines 963–998):
  `exists_eighthMoment_gram_and_noise_bound_stationary`,
  `exists_eighthMoment_gram_and_noise_bound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Ergodic Strong Laws for Causal Filtered Processes with Deterministic Mean -/

section ErgodicSampleAutocovariance

private lemma eLpNorm_even_le_of_integral_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} {m : ℕ} (hm_pos : 0 < m) (hm_even : Even m)
    {C : ℝ} (hf : MemLp f (m : ℝ≥0∞) P) (hint : ∫ ω, (f ω) ^ m ∂P ≤ C) :
    eLpNorm f (m : ℝ≥0∞) P ≤ ENNReal.ofReal (C ^ (1 / (m : ℝ))) := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hmtop : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmtop hf.aestronglyMeasurable,
    ENNReal.toReal_natCast]
  have hpt : ∀ ω : Ω, ‖f ω‖ₑ ^ (m : ℝ) = ENNReal.ofReal ((f ω) ^ m) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), hm_even.pow_abs]
  simp_rw [hpt]
  have hint_m : Integrable (fun ω ↦ (f ω) ^ m) P := by
    simpa only [Real.norm_eq_abs, hm_even.pow_abs] using hf.integrable_norm_pow hm_pos.ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ fun _ ↦ hm_even.pow_nonneg _)]
  have hint_nn : 0 ≤ ∫ ω, (f ω) ^ m ∂P := integral_nonneg fun _ ↦ hm_even.pow_nonneg _
  rw [ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hint_nn hint (by positivity))

private lemma identDistrib_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : Type*} [MeasurableSpace γ] {f : Ω → γ}
    (hf : AEMeasurable f P) :
    IdentDistrib (fun p : Ω × Ω ↦ f p.1) f (P.prod P) P := by
  have hπ : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hf' : AEMeasurable f (Measure.map Prod.fst (P.prod P)) := by
    rw [hπ.map_eq]; exact hf
  refine ⟨hf'.comp_measurable measurable_fst, hf, ?_⟩
  rw [← Function.comp_def, ← AEMeasurable.map_map_of_aemeasurable hf'
    measurable_fst.aemeasurable, hπ.map_eq]

private lemma identDistrib_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : Type*} [MeasurableSpace γ] {f : Ω → γ}
    (hf : AEMeasurable f P) :
    IdentDistrib (fun p : Ω × Ω ↦ f p.2) f (P.prod P) P := by
  have hπ : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  have hf' : AEMeasurable f (Measure.map Prod.snd (P.prod P)) := by
    rw [hπ.map_eq]; exact hf
  refine ⟨hf'.comp_measurable measurable_snd, hf, ?_⟩
  rw [← Function.comp_def, ← AEMeasurable.map_map_of_aemeasurable hf'
    measurable_snd.aemeasurable, hπ.map_eq]

private lemma tendsto_eLpNorm_trunc_sub_causalLinearProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : ℕ → ℝ} {e : ℤ → Ω → ℝ} {Me : ℝ≥0∞}
    (hMe : Me ≠ ⊤) (hh : Summable (fun k : ℕ ↦ |h k|))
    (he_meas : ∀ t : ℤ, AEStronglyMeasurable (e t) P)
    (he_bound : ∀ t : ℤ, eLpNorm (e t) 2 P ≤ Me) (s : ℤ) :
    Tendsto (fun M : ℕ ↦ eLpNorm
      ((fun ω ↦ ∑ k ∈ Finset.range M, h k * e (s - (k : ℤ)) ω) - causalLinearProcess h e s) 2 P)
      atTop (𝓝 0) := by
  let hTail : ℕ → ℕ → ℝ := fun M k ↦ if M ≤ k then h k else 0
  have hhTail : ∀ M : ℕ, Summable (fun k : ℕ ↦ |hTail M k|) := fun M ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun k ↦ by dsimp [hTail]; split_ifs <;> simp) hh
  have hae_eq : ∀ M : ℕ,
      ((fun ω ↦ ∑ k ∈ Finset.range M, h k * e (s - (k : ℤ)) ω) - causalLinearProcess h e s) =ᵐ[P]
        -causalLinearProcess (hTail M) e s := fun M ↦ by
    filter_upwards [ae_summable_abs_mul_lag_of_eLpNorm_le one_le_two hMe hh he_meas he_bound s]
      with ω hω
    let f₁ : ℕ → ℝ := fun k ↦ if k < M then h k * e (s - (k : ℤ)) ω else 0
    let f₂ : ℕ → ℝ := fun k ↦ hTail M k * e (s - (k : ℤ)) ω
    have hf₁ : Summable f₁ := Summable.of_norm_bounded hω fun k ↦ by
      dsimp only [f₁, Real.norm_eq_abs]
      split_ifs <;> [exact le_rfl; (simp only [abs_zero]; exact abs_nonneg _)]
    have hf₂ : Summable f₂ := Summable.of_norm_bounded hω fun k ↦ by
      dsimp only [f₂, hTail, Real.norm_eq_abs]
      split_ifs <;> [exact le_rfl; (simp only [zero_mul, abs_zero]; exact abs_nonneg _)]
    have hadd : ∀ k : ℕ, f₁ k + f₂ k = h k * e (s - (k : ℤ)) ω := fun k ↦ by
      dsimp only [f₁, f₂, hTail]; by_cases hk : k < M <;> simp [hk, Nat.not_le.mpr, not_lt.mp]
    have hsum_f₁ : ∑' k : ℕ, f₁ k = ∑ k ∈ Finset.range M, h k * e (s - (k : ℤ)) ω := by
      rw [tsum_eq_sum (s := Finset.range M) fun k hk ↦ by
        simp [f₁, Finset.mem_range.not.mp hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [f₁, Finset.mem_range.mp hk]
    have htot := hf₁.tsum_add hf₂
    simp_rw [hadd] at htot
    dsimp only [Pi.sub_apply, Pi.neg_apply]
    rw [causalLinearProcess_apply, causalLinearProcess_apply, htot, hsum_f₁]
    dsimp only [f₂]; ring
  have hbound : ∀ M : ℕ,
      eLpNorm ((fun ω ↦ ∑ k ∈ Finset.range M, h k * e (s - (k : ℤ)) ω) -
        causalLinearProcess h e s) 2 P ≤
      ENNReal.ofReal ((∑' k : ℕ, |h k|) - ∑ k ∈ Finset.range M, |h k|) * Me := fun M ↦ by
    rw [eLpNorm_congr_ae (hae_eq M), eLpNorm_neg]
    refine (eLpNorm_causalLinearProcess_le one_le_two (hhTail M) he_meas he_bound s).trans ?_
    gcongr
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (hhTail M)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htail_eq : (∑' k : ℕ, |hTail M k|) = ∑' k : ℕ, |h (k + M)| := by
      refine (Function.Injective.tsum_eq (add_left_injective M) fun k hk ↦ ?_).symm.trans
        (tsum_congr fun k ↦ by simp [hTail])
      have hk_ge : M ≤ k := by by_contra hlt; exact hk (by simp [hTail, hlt])
      exact ⟨k - M, Nat.sub_add_cancel hk_ge⟩
    linarith [hh.sum_add_tsum_nat_add M, htail_eq]
  have hrhs : Tendsto (fun M : ℕ ↦
      ENNReal.ofReal ((∑' k : ℕ, |h k|) - ∑ k ∈ Finset.range M, |h k|) * Me) atTop (𝓝 0) := by
    have hreal : Tendsto (fun M : ℕ ↦ (∑' k : ℕ, |h k|) - ∑ k ∈ Finset.range M, |h k|)
        atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' k : ℕ, |h k|)).sub hh.hasSum.tendsto_sum_nat
    rw [← show ENNReal.ofReal 0 * Me = 0 by simp]
    exact ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0 |>.comp hreal)
      (Or.inr hMe)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ by positivity) hbound

private lemma abs_cov_causalLinearProcess_indep_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {lam : ℤ → ℝ} {h : ℕ → ℝ}
    {Ce4 : ℝ} (hCe4_pos : 0 < Ce4) (he_ind : iIndepFun e P)
    (he_mean : ∀ t : ℤ, ∫ ω, e t ω ∂P = 0) (he_sq : ∀ t : ℤ, ∫ ω, (e t ω) ^ 2 ∂P = lam t)
    (he_mem4 : ∀ t : ℤ, MemLp (e t) 4 P) (he_int4 : ∀ t : ℤ, ∫ ω, (e t ω) ^ 4 ∂P ≤ Ce4)
    (hh : Summable (fun k : ℕ ↦ |h k|)) :
    (∀ t : ℤ, MemLp (causalLinearProcess h e t) 4 P) ∧
    (∀ t : ℤ, ∫ ω, causalLinearProcess h e t ω ∂P = 0) ∧
    (∀ t u : ℤ, |∫ ω, causalLinearProcess h e t ω * causalLinearProcess h e u ω ∂P| ≤
      inputAutocovariance (Ce4 + 1) (fun k ↦ |h k|) (t - u)) := by
  have he_mem2 : ∀ t : ℤ, MemLp (e t) 2 P := fun t ↦ (he_mem4 t).mono_exponent (by norm_num)
  have hlam_bdd : ∀ t : ℤ, 0 ≤ lam t ∧ lam t ≤ Ce4 + 1 := fun t ↦ by
    rw [← he_sq t]
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
    have hint4 : Integrable (fun ω ↦ (e t ω) ^ 4) P := by
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
        (he_mem4 t).integrable_norm_pow (by norm_num)
    have hle : ∫ ω, (e t ω) ^ 2 ∂P ≤ ∫ ω, ((e t ω) ^ 4 + 1) ∂P :=
      integral_mono (he_mem2 t).integrable_sq (hint4.add (integrable_const 1)) fun ω ↦ by
        dsimp only; nlinarith [sq_nonneg ((e t ω) ^ 2 - 1)]
    rw [integral_add hint4 (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hle
    linarith [he_int4 t]
  have he_norm4 : ∀ t : ℤ, eLpNorm (e t) 4 P ≤ ENNReal.ofReal (Ce4 ^ (1 / (4 : ℝ))) := fun t ↦
    eLpNorm_even_le_of_integral_pow_le (m := 4) (by omega) (by decide) (he_mem4 t) (he_int4 t)
  have he_meas : ∀ t : ℤ, AEStronglyMeasurable (e t) P := fun t ↦
    (he_mem4 t).aestronglyMeasurable
  have hx_mem4 : ∀ t : ℤ, MemLp (causalLinearProcess h e t) 4 P := fun t ↦
    memLp_causalLinearProcess_of_eLpNorm_le (by norm_num) ENNReal.ofReal_ne_top hh he_meas
      he_norm4 t
  have hx_mem2 : ∀ t : ℤ, MemLp (causalLinearProcess h e t) 2 P := fun t ↦
    (hx_mem4 t).mono_exponent (by norm_num)
  have he_norm2 : ∀ t : ℤ, eLpNorm (e t) 2 P ≤ ENNReal.ofReal ((Ce4 + 1) ^ (1 / (2 : ℝ))) :=
    fun t ↦ eLpNorm_even_le_of_integral_pow_le (m := 2) (by omega) (by decide) (he_mem2 t)
      (by rw [he_sq t]; exact (hlam_bdd t).2)
  let S : ℤ → ℕ → Ω → ℝ := fun s M ω ↦ ∑ k ∈ Finset.range M, h k * e (s - (k : ℤ)) ω
  have hS_mem : ∀ s M, MemLp (S s M) 2 P := fun s M ↦ by
    have heq : S s M = ∑ k ∈ Finset.range M, fun ω ↦ h k * e (s - (k : ℤ)) ω := by
      ext ω; simp [S]
    rw [heq]; exact memLp_finsetSum' _ fun k _ ↦ (he_mem2 (s - (k : ℤ))).const_mul (h k)
  have hLp_lim : ∀ s : ℤ, Tendsto (fun M ↦ (hS_mem s M).toLp (S s M)) atTop
      (𝓝 ((hx_mem2 s).toLp (causalLinearProcess h e s))) := fun s ↦ by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using
      tendsto_eLpNorm_trunc_sub_causalLinearProcess ENNReal.ofReal_ne_top hh he_meas he_norm2 s
  have hx_mean : ∀ s : ℤ, ∫ ω, causalLinearProcess h e s ω ∂P = 0 := fun s ↦ by
    have hc1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
    have hlim := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hc1.toLp _)) (hLp_lim s)
    have heqM : ∀ M : ℕ, inner ℝ (hc1.toLp _) ((hS_mem s M).toLp (S s M)) = 0 := fun M ↦ by
      rw [L2.inner_def]
      have hint_eq : ∫ ω, inner ℝ ((hc1.toLp _) ω) (((hS_mem s M).toLp (S s M)) ω) ∂P =
          ∫ ω, S s M ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hc1.coeFn_toLp, (hS_mem s M).coeFn_toLp] with ω h1 h2; rw [h1, h2]; simp
      rw [hint_eq]; simp only [S]
      rw [integral_finsetSum _ fun (k : ℕ) _ ↦
        ((he_mem2 (s - (k : ℤ))).const_mul (h k)).integrable one_le_two]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [integral_const_mul, he_mean (s - (k : ℤ)), mul_zero]
    have heqX : inner ℝ (hc1.toLp _) ((hx_mem2 s).toLp (causalLinearProcess h e s)) =
        ∫ ω, causalLinearProcess h e s ω ∂P := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hc1.coeFn_toLp, (hx_mem2 s).coeFn_toLp] with ω h1 h2; rw [h1, h2]; simp
    simp_rw [heqM, heqX] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hnonneg : ∀ (s : ℤ) (d : ℕ),
      |∫ ω, causalLinearProcess h e s ω * causalLinearProcess h e (s + (d : ℤ)) ω ∂P| ≤
        inputAutocovariance (Ce4 + 1) (fun k ↦ |h k|) (d : ℤ) := fun s d ↦ by
    have hLp2 : Tendsto (fun M ↦ (hS_mem (s + (d : ℤ)) (M + d)).toLp (S (s + (d : ℤ)) (M + d)))
        atTop (𝓝 ((hx_mem2 (s + (d : ℤ))).toLp (causalLinearProcess h e (s + (d : ℤ))))) :=
      (hLp_lim (s + (d : ℤ))).comp (tendsto_add_atTop_nat d)
    have hinner_lim : Tendsto (fun M ↦ ∫ ω, S s M ω * S (s + (d : ℤ)) (M + d) ω ∂P) atTop
        (𝓝 (∫ ω, causalLinearProcess h e s ω * causalLinearProcess h e (s + (d : ℤ)) ω ∂P)) := by
      have heqM : ∀ M, inner ℝ ((hS_mem s M).toLp (S s M))
          ((hS_mem (s + (d : ℤ)) (M + d)).toLp (S (s + (d : ℤ)) (M + d))) =
          ∫ ω, S s M ω * S (s + (d : ℤ)) (M + d) ω ∂P := fun M ↦ by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(hS_mem s M).coeFn_toLp, (hS_mem (s + (d : ℤ)) (M + d)).coeFn_toLp]
          with ω h1 h2
        simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
      have heqX : inner ℝ ((hx_mem2 s).toLp (causalLinearProcess h e s))
          ((hx_mem2 (s + (d : ℤ))).toLp (causalLinearProcess h e (s + (d : ℤ)))) =
          ∫ ω, causalLinearProcess h e s ω * causalLinearProcess h e (s + (d : ℤ)) ω ∂P := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(hx_mem2 s).coeFn_toLp, (hx_mem2 (s + (d : ℤ))).coeFn_toLp] with ω h1 h2
        simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
      simpa only [heqM, heqX] using Filter.Tendsto.inner (𝕜 := ℝ) (hLp_lim s) hLp2
    have hM_le : ∀ M : ℕ, |∫ ω, S s M ω * S (s + (d : ℤ)) (M + d) ω ∂P| ≤
        inputAutocovariance (Ce4 + 1) (fun k ↦ |h k|) (d : ℤ) := fun M ↦ by
      have hprod_eq : (fun ω ↦ S s M ω * S (s + (d : ℤ)) (M + d) ω) =
          fun ω ↦ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M + d),
            (h i * e (s - (i : ℤ)) ω) * (h j * e (s + (d : ℤ) - (j : ℤ)) ω) := by
        ext ω; simp only [S, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
      have hint_ij : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range (M + d),
          Integrable (fun ω ↦ (h i * e (s - (i : ℤ)) ω) *
            (h j * e (s + (d : ℤ) - (j : ℤ)) ω)) P :=
        fun i _ j _ ↦ ((he_mem2 _).const_mul _).integrable_mul ((he_mem2 _).const_mul _)
      have heval : ∫ ω, S s M ω * S (s + (d : ℤ)) (M + d) ω ∂P =
          ∑ i ∈ Finset.range M, h i * h (i + d) * lam (s - (i : ℤ)) := by
        rw [hprod_eq, integral_finsetSum _ fun i hi ↦
          integrable_finsetSum _ fun j hj ↦ hint_ij i hi j hj]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [integral_finsetSum _ fun j hj ↦ hint_ij i hi j hj, Finset.sum_eq_single (i + d)]
        · have heq_idx : s + (d : ℤ) - ((i + d : ℕ) : ℤ) = s - (i : ℤ) := by push_cast; ring
          rw [heq_idx, show (fun ω ↦ (h i * e (s - (i : ℤ)) ω) * (h (i + d) * e (s - (i : ℤ)) ω)) =
            fun ω ↦ (h i * h (i + d)) * (e (s - (i : ℤ)) ω) ^ 2 by ext ω; ring,
            integral_const_mul, he_sq (s - (i : ℤ))]
        · intro j _ hj_ne
          have hidx_ne : s - (i : ℤ) ≠ s + (d : ℤ) - (j : ℤ) := by omega
          rw [show (fun ω ↦ (h i * e (s - (i : ℤ)) ω) * (h j * e (s + (d : ℤ) - (j : ℤ)) ω)) =
            fun ω ↦ (h i * h j) * (e (s - (i : ℤ)) ω * e (s + (d : ℤ) - (j : ℤ)) ω) by ext ω; ring,
            integral_const_mul,
            (he_ind.indepFun hidx_ne).integral_fun_mul_eq_mul_integral (he_meas _) (he_meas _),
            he_mean (s - (i : ℤ)), zero_mul, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)) hnot
      rw [heval, inputAutocovariance_apply, Int.natAbs_natCast]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∑ i ∈ Finset.range M, |h i * h (i + d) * lam (s - (i : ℤ))| ≤
          (Ce4 + 1) * ∑ i ∈ Finset.range M, |h i| * |h (i + d)| := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hlam_bdd (s - (i : ℤ))).1, mul_comm (Ce4 + 1)]
        exact mul_le_mul_of_nonneg_left (hlam_bdd (s - (i : ℤ))).2 (by positivity)
      refine hterm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hh_abs : Summable (fun k : ℕ ↦ |(|h k|)|) := hh.congr fun k ↦ (abs_abs (h k)).symm
      exact (summable_mul_shift hh_abs d).sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity
    exact le_of_tendsto' (continuous_abs.tendsto _ |>.comp hinner_lim) hM_le
  refine ⟨hx_mem4, hx_mean, fun t u ↦ ?_⟩
  rcases le_or_gt t u with htu | htu
  · have hu_eq : u = t + ((u - t).natAbs : ℤ) := by omega
    have hnat : (t - u).natAbs = (u - t).natAbs := by omega
    have hcov := hnonneg t (u - t).natAbs
    rw [← hu_eq] at hcov
    refine hcov.trans_eq ?_
    rw [inputAutocovariance_apply, inputAutocovariance_apply, Int.natAbs_natCast, hnat]
  · have ht_eq : t = u + ((t - u).natAbs : ℤ) := by omega
    have hcomm : (fun ω ↦ causalLinearProcess h e t ω * causalLinearProcess h e u ω) =
        fun ω ↦ causalLinearProcess h e u ω *
          causalLinearProcess h e (u + ((t - u).natAbs : ℤ)) ω := by
      ext ω; rw [← ht_eq, mul_comm]
    rw [integral_congr_ae (ae_of_all _ fun ω ↦ congrFun hcomm ω)]
    refine (hnonneg u (t - u).natAbs).trans_eq ?_
    rw [inputAutocovariance_apply, inputAutocovariance_apply, Int.natAbs_natCast]

private lemma tendstoAE_avg_bounded_mul_causalLinearProcess_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {lam c : ℤ → ℝ} {h : ℕ → ℝ}
    {Ce4 Bc : ℝ} (hCe4_pos : 0 < Ce4) (hBc_nn : 0 ≤ Bc) (hc : ∀ t : ℤ, |c t| ≤ Bc)
    (he_ind : iIndepFun e P) (he_mean : ∀ t : ℤ, ∫ ω, e t ω ∂P = 0)
    (he_sq : ∀ t : ℤ, ∫ ω, (e t ω) ^ 2 ∂P = lam t) (he_mem4 : ∀ t : ℤ, MemLp (e t) 4 P)
    (he_int4 : ∀ t : ℤ, ∫ ω, (e t ω) ^ 4 ∂P ≤ Ce4) (hh : Summable (fun k : ℕ ↦ |h k|))
    (δ : ℤ) :
    TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), c t * causalLinearProcess h e (t - δ) ω)
      (fun _ ↦ 0) P := by
  obtain ⟨hx_mem4, _, hcov_le⟩ :=
    abs_cov_causalLinearProcess_indep_le hCe4_pos he_ind he_mean he_sq he_mem4 he_int4 hh
  have hx_mem2 : ∀ t : ℤ, MemLp (causalLinearProcess h e t) 2 P := fun t ↦
    (hx_mem4 t).mono_exponent (by norm_num)
  let γ_abs : ℤ → ℝ := inputAutocovariance (Ce4 + 1) (fun k ↦ |h k|)
  have hh_abs : Summable (fun k : ℕ ↦ |(|h k|)|) := hh.congr fun k ↦ (abs_abs (h k)).symm
  have hγ_sum : Summable (fun d : ℤ ↦ |γ_abs d|) :=
    summable_abs_inputAutocovariance hh_abs (Ce4 + 1)
  refine tendstoAE_avg_zero_of_shifted_sum_sq_le_int
    (C_s := Bc ^ 2 * ∑' d : ℤ, |γ_abs d|)
    (fun t ↦ (hx_mem2 (t - δ)).const_mul (c t)) fun M N hN ↦ ?_
  let T : Finset ℤ := Finset.Icc (M + 1) (M + (N : ℤ))
  have hT_card : (T.card : ℝ) = (N : ℝ) := by
    have : T.card = N := by simp only [T, Int.card_Icc]; omega
    exact mod_cast this
  have hexp : (fun ω : Ω ↦ (∑ t ∈ T, c t * causalLinearProcess h e (t - δ) ω) ^ 2) =
      fun ω ↦ ∑ p ∈ T ×ˢ T, (c p.1 * c p.2) *
        (causalLinearProcess h e (p.1 - δ) ω * causalLinearProcess h e (p.2 - δ) ω) := by
    ext ω
    rw [sq, Finset.sum_mul, Finset.sum_product' T T
      (fun t u ↦ (c t * c u) *
        (causalLinearProcess h e (t - δ) ω * causalLinearProcess h e (u - δ) ω))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hexp]
  have hint_p : ∀ p ∈ T ×ˢ T, Integrable
      (fun ω ↦ (c p.1 * c p.2) *
        (causalLinearProcess h e (p.1 - δ) ω * causalLinearProcess h e (p.2 - δ) ω)) P :=
    fun p _ ↦ ((hx_mem2 (p.1 - δ)).integrable_mul (hx_mem2 (p.2 - δ))).const_mul _
  rw [integral_finsetSum (T ×ˢ T) hint_p]
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  have hpt : ∑ p ∈ T ×ˢ T,
      |∫ ω, (c p.1 * c p.2) *
        (causalLinearProcess h e (p.1 - δ) ω * causalLinearProcess h e (p.2 - δ) ω) ∂P| ≤
      ∑ p ∈ T ×ˢ T, Bc ^ 2 * |γ_abs (p.1 - p.2)| := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [integral_const_mul, abs_mul, abs_mul]
    have hc12 : |c p.1| * |c p.2| ≤ Bc ^ 2 := by
      rw [sq]; exact mul_le_mul (hc p.1) (hc p.2) (abs_nonneg _) hBc_nn
    have hcov := hcov_le (p.1 - δ) (p.2 - δ)
    rw [show (p.1 - δ) - (p.2 - δ) = p.1 - p.2 by ring] at hcov
    exact mul_le_mul hc12 (hcov.trans (le_abs_self _)) (abs_nonneg _) (sq_nonneg _)
  refine hpt.trans ?_
  rw [Finset.sum_product' T T (fun t u ↦ Bc ^ 2 * |γ_abs (t - u)|)]
  simp_rw [← Finset.mul_sum]
  have hinner : ∀ t ∈ T, (∑ u ∈ T, |γ_abs (t - u)|) ≤ ∑' d : ℤ, |γ_abs d| := fun t _ ↦ by
    have hmap : (∑ u ∈ T, |γ_abs (t - u)|) =
        ∑ d ∈ T.map (Equiv.subLeft t).toEmbedding, |γ_abs d| := by rw [Finset.sum_map]; rfl
    rw [hmap]; exact hγ_sum.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
  calc
    Bc ^ 2 * ∑ t ∈ T, ∑ u ∈ T, |γ_abs (t - u)|
        ≤ Bc ^ 2 * ∑ _t ∈ T, ∑' d : ℤ, |γ_abs d| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (sq_nonneg _)
    _ = Bc ^ 2 * (∑' d : ℤ, |γ_abs d|) * (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hT_card]; ring

private lemma abs_mean_le_sqrt_zero_lag {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s x : ℤ → Ω → ℝ} {m R_s : ℤ → ℝ}
    (hRs : ∀ t τ : ℤ, ∫ ω, s t ω * s (t - τ) ω ∂P = R_s τ)
    (hs_decomp : ∀ t : ℤ, ∀ ω : Ω, s t ω - m t = x t ω)
    (hx_mem2 : ∀ t : ℤ, MemLp (x t) 2 P)
    (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (t : ℤ) :
    |m t| ≤ Real.sqrt (R_s 0) := by
  have hs_eq : ∀ ω : Ω, s t ω = m t + x t ω := fun ω ↦ by linarith [hs_decomp t ω]
  have h0 := hRs t 0
  rw [sub_zero] at h0
  have hexp : (fun ω ↦ s t ω * s t ω) =
      fun ω ↦ ((m t) ^ 2 + 2 * m t * x t ω) + (x t ω) ^ 2 := by ext ω; rw [hs_eq ω]; ring
  have hint_lin : Integrable (fun ω ↦ 2 * m t * x t ω) P :=
    ((hx_mem2 t).integrable one_le_two).const_mul (2 * m t)
  have hint_left : Integrable (fun ω ↦ (m t) ^ 2 + 2 * m t * x t ω) P :=
    (integrable_const ((m t) ^ 2)).add hint_lin
  rw [hexp, integral_add hint_left (hx_mem2 t).integrable_sq,
    integral_add (integrable_const _) hint_lin, integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_const_mul, hx_mean t, mul_zero, add_zero] at h0
  have hx_sq_nn : 0 ≤ ∫ ω, (x t ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.sqrt_sq_eq_abs (m t)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Almost sure convergence to zero of the centered sample cross-mean
`N⁻¹ ∑_{t=1}^N (s(t) m(t - τ) - 𝔼[s(t) m(t - τ)])` for a stochastic process
`s(t) = m(t) + ∑_{k=0}^∞ h(k) e(t - k)` with `𝔼[s(t)] = m(t)`, time-invariant lag second moment
`𝔼[s(t) s(t - τ)] = R_s(τ)`, independent zero-mean innovations `e(t)` with second moments
`λ_t` and uniformly bounded fourth moments, and absolutely summable filter `h`. -/
theorem tendstoAE_sample_cross_mean_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s e : ℤ → Ω → ℝ} {m R_s lam : ℤ → ℝ} {h : ℕ → ℝ}
    (hs_mean : ∀ t : ℤ, ∫ ω, s t ω ∂P = m t)
    (hRs : ∀ t τ : ℤ, ∫ ω, s t ω * s (t - τ) ω ∂P = R_s τ)
    (hs_decomp : ∀ t : ℤ, ∀ ω : Ω, s t ω - m t = causalLinearProcess h e t ω)
    (he_ind : iIndepFun e P)
    (he_mean : ∀ t : ℤ, ∫ ω, e t ω ∂P = 0)
    (he_sq : ∀ t : ℤ, ∫ ω, (e t ω) ^ 2 ∂P = lam t)
    (he_fourth : ∃ Ce4 > 0, ∀ t : ℤ, MemLp (e t) 4 P ∧ ∫ ω, (e t ω) ^ 4 ∂P ≤ Ce4)
    (hh : Summable (fun k : ℕ ↦ |h k|))
    (τ : ℤ) :
    TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (s t ω * m (t - τ) - ∫ ω', s t ω' * m (t - τ) ∂P))
      (fun _ ↦ 0) P := by
  obtain ⟨Ce4, hCe4_pos, he4⟩ := he_fourth
  obtain ⟨hx_mem4, hx_mean, _⟩ := abs_cov_causalLinearProcess_indep_le hCe4_pos he_ind he_mean
    he_sq (fun t ↦ (he4 t).1) (fun t ↦ (he4 t).2) hh
  have hm_bdd := abs_mean_le_sqrt_zero_lag hRs hs_decomp
    (fun t ↦ (hx_mem4 t).mono_exponent (by norm_num)) hx_mean
  refine (tendstoAE_avg_bounded_mul_causalLinearProcess_zero hCe4_pos (Real.sqrt_nonneg _)
    (c := fun t ↦ m (t - τ)) (fun t ↦ hm_bdd (t - τ)) he_ind he_mean he_sq
    (fun t ↦ (he4 t).1) (fun t ↦ (he4 t).2) hh 0).congr_eventually
    (ae_of_all _ fun ω ↦ Filter.Eventually.of_forall fun N ↦ ?_) Filter.EventuallyEq.rfl
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sub_zero, integral_mul_const, hs_mean t, ← sub_mul, hs_decomp t ω, mul_comm]

/-- Almost sure convergence of the sample lag product `N⁻¹ ∑_{t=1}^N s(t) s(t - τ)` to `R_s(τ)`
for a stochastic process `s(t) = m(t) + ∑_{k=0}^∞ h(k) e(t - k)` with `𝔼[s(t)] = m(t)`,
time-invariant lag second moment `𝔼[s(t) s(t - τ)] = R_s(τ)`, independent zero-mean innovations
`e(t)` with second moments `λ_t` and uniformly bounded fourth moments, and absolutely summable
filter `h`. -/
theorem tendstoAE_sample_autocovariance_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s e : ℤ → Ω → ℝ} {m R_s lam : ℤ → ℝ} {h : ℕ → ℝ}
    (hs_mean : ∀ t : ℤ, ∫ ω, s t ω ∂P = m t)
    (hRs : ∀ t τ : ℤ, ∫ ω, s t ω * s (t - τ) ω ∂P = R_s τ)
    (hs_decomp : ∀ t : ℤ, ∀ ω : Ω, s t ω - m t = causalLinearProcess h e t ω)
    (he_ind : iIndepFun e P)
    (he_mean : ∀ t : ℤ, ∫ ω, e t ω ∂P = 0)
    (he_sq : ∀ t : ℤ, ∫ ω, (e t ω) ^ 2 ∂P = lam t)
    (he_fourth : ∃ Ce4 > 0, ∀ t : ℤ, MemLp (e t) 4 P ∧ ∫ ω, (e t ω) ^ 4 ∂P ≤ Ce4)
    (hh : Summable (fun k : ℕ ↦ |h k|))
    (τ : ℤ) :
    TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), s t ω * s (t - τ) ω)
      (fun _ ↦ R_s τ) P := by
  obtain ⟨Ce4, hCe4_pos, he4⟩ := he_fourth
  let x : ℤ → Ω → ℝ := causalLinearProcess h e
  obtain ⟨hx_mem4, hx_mean, _⟩ := abs_cov_causalLinearProcess_indep_le hCe4_pos he_ind he_mean
    he_sq (fun t ↦ (he4 t).1) (fun t ↦ (he4 t).2) hh
  have hx_mem2 : ∀ t : ℤ, MemLp (x t) 2 P := fun t ↦ (hx_mem4 t).mono_exponent (by norm_num)
  have hm_bdd := abs_mean_le_sqrt_zero_lag hRs hs_decomp hx_mem2 hx_mean
  have hRs_eq : ∀ t : ℤ,
      R_s τ = m t * m (t - τ) + ∫ ω', x t ω' * x (t - τ) ω' ∂P := fun t ↦ by
    rw [← hRs t τ]
    have hs1 : ∀ ω', s t ω' = m t + x t ω' := fun ω' ↦ by dsimp only [x]; linarith [hs_decomp t ω']
    have hs2 : ∀ ω', s (t - τ) ω' = m (t - τ) + x (t - τ) ω' := fun ω' ↦ by
      dsimp only [x]; linarith [hs_decomp (t - τ) ω']
    have hexp : (fun ω' ↦ s t ω' * s (t - τ) ω') =
        fun ω' ↦ (s t ω' * m (t - τ) + m t * x (t - τ) ω') + x t ω' * x (t - τ) ω' := by
      ext ω'; rw [hs2 ω', hs1 ω']; ring
    have hint1 : Integrable (fun ω' ↦ s t ω' * m (t - τ)) P := by
      have hs_int : Integrable (s t) P := by
        rw [show s t = fun ω' ↦ m t + x t ω' from funext hs1]
        exact (integrable_const (m t)).add ((hx_mem2 t).integrable one_le_two)
      exact hs_int.mul_const _
    have hint2 : Integrable (fun ω' ↦ m t * x (t - τ) ω') P :=
      ((hx_mem2 (t - τ)).integrable one_le_two).const_mul (m t)
    have hint12 : Integrable (fun ω' ↦ s t ω' * m (t - τ) + m t * x (t - τ) ω') P :=
      hint1.add hint2
    have hint_xx : Integrable (fun ω' ↦ x t ω' * x (t - τ) ω') P :=
      (hx_mem2 t).integrable_mul (hx_mem2 (t - τ))
    rw [hexp, integral_add hint12 hint_xx, integral_add hint1 hint2, integral_mul_const,
      hs_mean t, integral_const_mul, hx_mean (t - τ), mul_zero, add_zero]
  have hprod_mem2 : ∀ t : ℤ,
      MemLp (fun ω ↦ x t ω * x (t - τ) ω - ∫ ω', x t ω' * x (t - τ) ω' ∂P) 2 P := fun t ↦ by
    have haesm : AEStronglyMeasurable (fun ω ↦ x t ω * x (t - τ) ω) P :=
      (hx_mem4 t).aestronglyMeasurable.mul (hx_mem4 (t - τ)).aestronglyMeasurable
    have h4 : ∀ u : ℤ, Integrable (fun ω ↦ (x u ω) ^ 4) P := fun u ↦ by
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
        (hx_mem4 u).integrable_norm_pow (by norm_num)
    refine ((memLp_two_iff_integrable_sq haesm).mpr ?_).sub (memLp_const _)
    refine ((h4 t).add (h4 (t - τ))).mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((x t ω) ^ 2 - (x (t - τ) ω) ^ 2)]
  have hterm1 : TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (x t ω * x (t - τ) ω - ∫ ω', x t ω' * x (t - τ) ω' ∂P)) (fun _ ↦ 0) P :=
    tendstoAE_avg_zero_of_shifted_sum_sq_le_int hprod_mem2 fun M N _ ↦ by
      simpa only [x, sub_zero] using integral_sum_Icc_shift_linearProcess_mul_sub_sq_le
        he_ind he_mean (fun t ↦ (he4 t).1) (fun t ↦ (he4 t).2) hh M N 0 τ
  have hterm2 : TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), m (t - τ) * x t ω) (fun _ ↦ 0) P := by
    simpa only [x, sub_zero] using tendstoAE_avg_bounded_mul_causalLinearProcess_zero
      hCe4_pos (Real.sqrt_nonneg _) (c := fun t ↦ m (t - τ)) (fun t ↦ hm_bdd (t - τ))
      he_ind he_mean he_sq (fun t ↦ (he4 t).1) (fun t ↦ (he4 t).2) hh 0
  have hterm3 : TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), m t * x (t - τ) ω) (fun _ ↦ 0) P :=
    tendstoAE_avg_bounded_mul_causalLinearProcess_zero hCe4_pos (Real.sqrt_nonneg _)
      (c := m) hm_bdd he_ind he_mean he_sq (fun t ↦ (he4 t).1) (fun t ↦ (he4 t).2) hh τ
  refine (((hterm1.add hterm2).add hterm3).add
    (TendstoAE.const (fun _ ↦ R_s τ) P)).congr_eventually ?_ (ae_of_all _ fun _ ↦ by ring)
  refine ae_of_all _ fun ω ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let T : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
  have hT_card : (T.card : ℝ) = (N : ℝ) := by
    have : T.card = N := by simp only [T, Int.card_Icc]; omega
    exact mod_cast this
  have hpt : ∀ t : ℤ, s t ω * s (t - τ) ω - R_s τ =
      (x t ω * x (t - τ) ω - ∫ ω', x t ω' * x (t - τ) ω' ∂P) +
        m (t - τ) * x t ω + m t * x (t - τ) ω := fun t ↦ by
    have hs1 : s t ω = m t + x t ω := by dsimp only [x]; linarith [hs_decomp t ω]
    have hs2 : s (t - τ) ω = m (t - τ) + x (t - τ) ω := by
      dsimp only [x]; linarith [hs_decomp (t - τ) ω]
    rw [hs1, hs2, hRs_eq t]; ring
  change ((N : ℝ)⁻¹ * ∑ t ∈ T, (x t ω * x (t - τ) ω - ∫ ω', x t ω' * x (t - τ) ω' ∂P)) +
      ((N : ℝ)⁻¹ * ∑ t ∈ T, m (t - τ) * x t ω) +
      ((N : ℝ)⁻¹ * ∑ t ∈ T, m t * x (t - τ) ω) + R_s τ =
    (N : ℝ)⁻¹ * ∑ t ∈ T, s t ω * s (t - τ) ω
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [← hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hT_card]; field_simp [hN0]; ring

end ErgodicSampleAutocovariance

/-! ### 2. Fourth- and Eighth-Moment Decay Bounds for Regression Building Blocks -/

section HigherMomentBounds

private lemma pow_four_or_eight_add_le {m : ℕ} (hm : m = 4 ∨ m = 8) (a b : ℝ) :
    (a + b) ^ m ≤ (2 ^ (m - 1) : ℝ) * (a ^ m + b ^ m) := by
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h4 : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    have hsq : (a + b) ^ 4 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by
      rw [show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) h2 2
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  rcases hm with rfl | rfl
  · norm_num; exact h4
  · have hsq : (a + b) ^ 8 ≤ (8 * (a ^ 4 + b ^ 4)) ^ 2 := by
      rw [show (a + b) ^ 8 = ((a + b) ^ 4) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) h4 2
    norm_num; nlinarith [sq_nonneg (a ^ 4 - b ^ 4)]

private lemma euclidean_norm_eq_sqrt_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma frobenius_norm_eq_sqrt_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1; simp [Real.norm_eq_abs, sq_abs]

private lemma integrable_and_integral_euclidean_norm_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hm : m = 4 ∨ m = 8) {z : Ω → Fin n → ℝ}
    (hz : ∀ i : Fin n, MemLp (fun ω ↦ z ω i) (m : ℝ≥0∞) P) :
    AEStronglyMeasurable (fun ω ↦ ‖WithLp.toLp 2 (z ω)‖) P ∧
    Integrable (fun ω ↦ ‖WithLp.toLp 2 (z ω)‖ ^ m) P ∧
    ∫ ω, ‖WithLp.toLp 2 (z ω)‖ ^ m ∂P ≤
      (n : ℝ) ^ (m / 2 - 1) * ∑ i : Fin n, ∫ ω, (z ω i) ^ m ∂P := by
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm_even : Even m := by rcases hm with rfl | rfl <;> decide
  have hk1 : 1 ≤ m / 2 := by rcases hm with rfl | rfl <;> omega
  have h2k : 2 * (m / 2) = m := by rcases hm with rfl | rfl <;> omega
  have hmeas_norm : AEStronglyMeasurable (fun ω ↦ ‖WithLp.toLp 2 (z ω)‖) P := by
    rw [show (fun ω ↦ ‖WithLp.toLp 2 (z ω)‖) = fun ω ↦ Real.sqrt (∑ i : Fin n, (z ω i) ^ 2)
      from funext fun ω ↦ euclidean_norm_eq_sqrt_sum_sq (z ω)]
    have hsum_meas : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin n, (z ω i) ^ 2) P :=
      (Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        (hz i).aestronglyMeasurable.pow 2).congr (ae_of_all _ fun ω ↦ by simp)
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum_meas
  have hint_i : ∀ i : Fin n, Integrable (fun ω ↦ (z ω i) ^ m) P := fun i ↦ by
    simpa only [Real.norm_eq_abs, hm_even.pow_abs] using (hz i).integrable_norm_pow hm_pos.ne'
  have hdom : Integrable (fun ω ↦ (n : ℝ) ^ (m / 2 - 1) * ∑ i : Fin n, (z ω i) ^ m) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _
  have hpt : ∀ ω : Ω, ‖WithLp.toLp 2 (z ω)‖ ^ m ≤
      (n : ℝ) ^ (m / 2 - 1) * ∑ i : Fin n, (z ω i) ^ m := fun ω ↦ by
    have hsq : ‖WithLp.toLp 2 (z ω)‖ ^ 2 = ∑ i : Fin n, (z ω i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    have hj := finset_sum_rpow_le (Finset.univ : Finset (Fin n)) (fun i ↦ (z ω i) ^ 2)
      (r := ((m / 2 : ℕ) : ℝ)) (by exact_mod_cast hk1)
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.rpow_natCast,
      Finset.card_univ, Fintype.card_fin,
      show ((m / 2 : ℕ) : ℝ) - 1 = ((m / 2 - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk1, Nat.cast_one],
      Real.rpow_natCast] at hj
    conv_lhs => rw [← h2k, pow_mul, hsq]
    refine hj.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), Real.rpow_natCast, ← pow_mul, h2k]
  have hint_norm : Integrable (fun ω ↦ ‖WithLp.toLp 2 (z ω)‖ ^ m) P :=
    hdom.mono' (hmeas_norm.pow m) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]; exact hpt ω)
  refine ⟨hmeas_norm, hint_norm, (integral_mono hint_norm hdom hpt).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]

private lemma integrable_and_integral_frobenius_norm_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hm : m = 4 ∨ m = 8) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, MemLp (fun ω ↦ A ω i j) (m : ℝ≥0∞) P) :
    AEStronglyMeasurable (fun ω ↦ ‖A ω‖) P ∧
    Integrable (fun ω ↦ ‖A ω‖ ^ m) P ∧
    ∫ ω, ‖A ω‖ ^ m ∂P ≤
      ((n * n : ℕ) : ℝ) ^ (m / 2 - 1) * ∑ p : Fin n × Fin n, ∫ ω, (A ω p.1 p.2) ^ m ∂P := by
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm_even : Even m := by rcases hm with rfl | rfl <;> decide
  have hk1 : 1 ≤ m / 2 := by rcases hm with rfl | rfl <;> omega
  have h2k : 2 * (m / 2) = m := by rcases hm with rfl | rfl <;> omega
  have hmeas_norm : AEStronglyMeasurable (fun ω ↦ ‖A ω‖) P := by
    rw [show (fun ω ↦ ‖A ω‖) = fun ω ↦ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A ω i j) ^ 2)
      from funext fun ω ↦ frobenius_norm_eq_sqrt_sum_sq (A ω)]
    have hsum_meas : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (A ω i j) ^ 2) P :=
      (Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin n)) fun j _ ↦
          (hA i j).aestronglyMeasurable.pow 2).congr (ae_of_all _ fun ω ↦ by simp)
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum_meas
  have hint_p : ∀ p : Fin n × Fin n, Integrable (fun ω ↦ (A ω p.1 p.2) ^ m) P := fun p ↦ by
    simpa only [Real.norm_eq_abs, hm_even.pow_abs] using
      (hA p.1 p.2).integrable_norm_pow hm_pos.ne'
  have hdom : Integrable
      (fun ω ↦ ((n * n : ℕ) : ℝ) ^ (m / 2 - 1) * ∑ p : Fin n × Fin n, (A ω p.1 p.2) ^ m) P :=
    (integrable_finsetSum Finset.univ fun p _ ↦ hint_p p).const_mul _
  have hpt : ∀ ω : Ω, ‖A ω‖ ^ m ≤
      ((n * n : ℕ) : ℝ) ^ (m / 2 - 1) * ∑ p : Fin n × Fin n, (A ω p.1 p.2) ^ m := fun ω ↦ by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A ω i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : ‖A ω‖ ^ 2 = ∑ p : Fin n × Fin n, (A ω p.1 p.2) ^ 2 := by
      rw [frobenius_norm_eq_sqrt_sum_sq (A ω), Real.sq_sqrt hnn, Fintype.sum_prod_type]
    have hj := finset_sum_rpow_le (Finset.univ : Finset (Fin n × Fin n))
      (fun p ↦ (A ω p.1 p.2) ^ 2) (r := ((m / 2 : ℕ) : ℝ)) (by exact_mod_cast hk1)
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.rpow_natCast,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      show ((m / 2 : ℕ) : ℝ) - 1 = ((m / 2 - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk1, Nat.cast_one],
      Real.rpow_natCast] at hj
    conv_lhs => rw [← h2k, pow_mul, hsq]
    refine hj.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), Real.rpow_natCast, ← pow_mul, h2k]
  have hint_norm : Integrable (fun ω ↦ ‖A ω‖ ^ m) P :=
    hdom.mono' (hmeas_norm.pow m) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]; exact hpt ω)
  refine ⟨hmeas_norm, hint_norm, (integral_mono hint_norm hdom hpt).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ hint_p p]

private lemma integral_norm_add_pow_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {X Y : Ω → E} {m : ℕ} (hm : m = 4 ∨ m = 8)
    (hXY_meas : AEStronglyMeasurable (fun ω ↦ ‖X ω + Y ω‖) P)
    (hX_int : Integrable (fun ω ↦ ‖X ω‖ ^ m) P)
    (hY_int : Integrable (fun ω ↦ ‖Y ω‖ ^ m) P) :
    ∫ ω, ‖X ω + Y ω‖ ^ m ∂P ≤
      (2 ^ (m - 1) : ℝ) * ((∫ ω, ‖X ω‖ ^ m ∂P) + ∫ ω, ‖Y ω‖ ^ m ∂P) := by
  have hpt : ∀ ω : Ω, ‖X ω + Y ω‖ ^ m ≤ (2 ^ (m - 1) : ℝ) * (‖X ω‖ ^ m + ‖Y ω‖ ^ m) := fun ω ↦
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (X ω) (Y ω)) m).trans
      (pow_four_or_eight_add_le hm ‖X ω‖ ‖Y ω‖)
  have hdom : Integrable (fun ω ↦ (2 ^ (m - 1) : ℝ) * (‖X ω‖ ^ m + ‖Y ω‖ ^ m)) P :=
    (hX_int.add hY_int).const_mul _
  have hint : Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ m) P :=
    hdom.mono' (hXY_meas.pow m) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]; exact hpt ω)
  exact (integral_mono hint hdom hpt).trans_eq
    (by rw [integral_const_mul, integral_add hX_int hY_int])

private lemma memLp_and_integral_pow_le_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} {m : ℕ} (hm_pos : 0 < m) (hm_even : Even m)
    {B : ℝ} (hB_nn : 0 ≤ B) (hbound : eLpNorm f (m : ℝ≥0∞) P ≤ ENNReal.ofReal B) :
    MemLp f (m : ℝ≥0∞) P ∧ ∫ ω, (f ω) ^ m ∂P ≤ B ^ m := by
  have hf_mem : MemLp f (m : ℝ≥0∞) P := memLp_iff.mpr (hbound.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hf_mem, ?_⟩
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hmtop : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hint_m : Integrable (fun ω ↦ (f ω) ^ m) P := by
    simpa only [Real.norm_eq_abs, hm_even.pow_abs] using hf_mem.integrable_norm_pow hm_pos.ne'
  have hpt : ∀ ω : Ω, ‖f ω‖ₑ ^ (m : ℝ) = ENNReal.ofReal ((f ω) ^ m) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), hm_even.pow_abs]
  have heq : (ENNReal.ofReal (∫ ω, (f ω) ^ m ∂P)) ^ (1 / (m : ℝ)) = eLpNorm f (m : ℝ≥0∞) P := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmtop hf_mem.aestronglyMeasurable,
      ENNReal.toReal_natCast,
      ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ fun _ ↦ hm_even.pow_nonneg _)]
    simp_rw [hpt]
  have hpow := ENNReal.rpow_le_rpow (heq.trans_le hbound) (Nat.cast_nonneg (α := ℝ) m)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hm_pos.ne'), ENNReal.rpow_one,
    ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hB_nn] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hB_nn m)).mp hpow

private lemma exists_fourth_moment_bound_of_four_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℤ → Ω → ℝ}
    (hw : ∃ δ > 0, ∃ C > 0, ∀ t : ℤ,
      MemLp (w t) (ENNReal.ofReal (4 + δ)) P ∧ ∫ ω, |w t ω| ^ (4 + δ) ∂P ≤ C) :
    ∃ C4 > 0, ∀ t : ℤ, MemLp (w t) 4 P ∧ ∫ ω, (w t ω) ^ 4 ∂P ≤ C4 := by
  obtain ⟨δ, hδ, C, hC, hmom⟩ := hw
  refine ⟨C + 1, by positivity, fun t ↦ ?_⟩
  have hmem4 : MemLp (w t) 4 P := (hmom t).1.mono_exponent <| by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨hmem4, ?_⟩
  have hint4 : Integrable (fun ω ↦ (w t ω) ^ 4) P := by
    simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
      hmem4.integrable_norm_pow (by norm_num)
  have hint_add : Integrable (fun ω ↦ |w t ω| ^ (4 + δ)) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ 4 + δ)] using
      (hmom t).1.integrable_norm_rpow (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith)))
        ENNReal.ofReal_ne_top
  have hle : ∫ ω, (w t ω) ^ 4 ∂P ≤ ∫ ω, (|w t ω| ^ (4 + δ) + 1) ∂P := by
    refine integral_mono hint4 (hint_add.add (integrable_const 1)) fun ω ↦ ?_
    dsimp only; rcases le_or_gt |w t ω| 1 with h1 | h1
    · have hp4 : (w t ω) ^ 4 ≤ 1 := by
        rw [← (by decide : Even 4).pow_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) h1 4
      linarith [Real.rpow_nonneg (abs_nonneg (w t ω)) (4 + δ)]
    · have hp4 : (w t ω) ^ 4 ≤ |w t ω| ^ (4 + δ) := by
        rw [← (by decide : Even 4).pow_abs, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num; linarith)
      linarith
  rw [integral_add hint_add (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hle
  linarith [(hmom t).2]

private lemma sum_fin_eq_sum_Icc_one {N : ℕ} (g : ℤ → ℝ) :
    (∑ t : Fin N, g ((t : ℤ) + 1)) = ∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ), g s := by
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ g ((t : ℤ) + 1))]
  exact Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ℤ) + 1)
    (fun t ht ↦ by have := Finset.mem_range.mp ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun s hs ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hs
      exact ⟨(s - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

private lemma eLpNorm_prod_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm_pos : 0 < m) {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    eLpNorm (fun q : Ω × Ω ↦ f q.1 * g q.2) (m : ℝ≥0∞) (P.prod P) =
      eLpNorm f (m : ℝ≥0∞) P * eLpNorm g (m : ℝ≥0∞) P := by
  have hprod_meas : AEStronglyMeasurable (fun q : Ω × Ω ↦ f q.1 * g q.2) (P.prod P) :=
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hmtop : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmtop hprod_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmtop hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmtop hg, ENNReal.toReal_natCast]
  have hpt : ∀ q : Ω × Ω, ‖f q.1 * g q.2‖ₑ ^ (m : ℝ) =
      (‖f q.1‖ₑ ^ (m : ℝ)) * (‖g q.2‖ₑ ^ (m : ℝ)) := fun q ↦ by
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) m)]
  simp_rw [hpt]
  rw [lintegral_prod_mul (hf.eNorm.pow_const (m : ℝ)) (hg.eNorm.pow_const (m : ℝ)),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

private lemma eLpNorm_firCrossBoundaryDiff_prod_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) (n N : ℕ)
    {u v : ℤ → Ω → ℝ} {Mu Mv : ℝ≥0∞}
    (hu_meas : ∀ t : ℤ, AEStronglyMeasurable (u t) P)
    (hv_meas : ∀ t : ℤ, AEStronglyMeasurable (v t) P)
    (hu_bound : ∀ t : ℤ, eLpNorm (u t) (m : ℝ≥0∞) P ≤ Mu)
    (hv_bound : ∀ t : ℤ, eLpNorm (v t) (m : ℝ≥0∞) P ≤ Mv) (i : Fin n) :
    eLpNorm (fun q : Ω × Ω ↦ firCrossBoundaryDiff n N (prodInputLift u) (prodNoiseLift v) q i)
      (m : ℝ≥0∞) (P.prod P) ≤ 2 * ((n - 1 : ℕ) : ℝ≥0∞) * Mu * Mv := by
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hm1 : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := mod_cast hm
  have hpre_meas : ∀ t : ℤ, AEStronglyMeasurable (prewindowedInput u t) P := fun t ↦ by
    by_cases ht : t < 0 <;> simp [prewindowedInput_def, ht, aestronglyMeasurable_const, hu_meas]
  have hpre_bound : ∀ t : ℤ, eLpNorm (prewindowedInput u t) (m : ℝ≥0∞) P ≤ Mu := fun t ↦
    le_trans (eLpNorm_mono (hpre_meas t) fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_prewindowedInput_le u t ω) (hu_bound t)
  have hterm : ∀ t : ℕ, eLpNorm (fun q : Ω × Ω ↦
      (prewindowedInput u ((t : ℤ) - (i : ℤ)) q.1 - u ((t : ℤ) - (i : ℤ)) q.1) *
        v ((t : ℤ) + 1) q.2) (m : ℝ≥0∞) (P.prod P) ≤ 2 * Mu * Mv := fun t ↦ by
    have hdiff_bound : eLpNorm
        (fun ω ↦ prewindowedInput u ((t : ℤ) - (i : ℤ)) ω - u ((t : ℤ) - (i : ℤ)) ω)
        (m : ℝ≥0∞) P ≤ 2 * Mu := by
      refine le_trans (eLpNorm_sub_le (p := (m : ℝ≥0∞)) hm1) ?_
      have hadd := add_le_add (hpre_bound ((t : ℤ) - (i : ℤ))) (hu_bound ((t : ℤ) - (i : ℤ)))
      rwa [← two_mul] at hadd
    exact (eLpNorm_prod_mul_eq hm_pos ((hpre_meas _).sub (hu_meas _))
      (hv_meas ((t : ℤ) + 1))).trans_le (mul_le_mul' hdiff_bound (hv_bound _))
  have hsum_eq : (fun q : Ω × Ω ↦
      firCrossBoundaryDiff n N (prodInputLift u) (prodNoiseLift v) q i) =
      ∑ t ∈ Finset.range (min N (n - 1)), fun q : Ω × Ω ↦
        (prewindowedInput u ((t : ℤ) - (i : ℤ)) q.1 - u ((t : ℤ) - (i : ℤ)) q.1) *
          v ((t : ℤ) + 1) q.2 := by
    ext q; simp only [firCrossBoundaryDiff_apply, Finset.sum_apply, prodInputLift_apply,
      prodNoiseLift_apply, prewindowedInput_apply]
  rw [hsum_eq]
  refine (eLpNorm_sum_le hm1).trans ?_
  calc
    (∑ t ∈ Finset.range (min N (n - 1)), eLpNorm _ (m : ℝ≥0∞) (P.prod P))
        ≤ ∑ _t ∈ Finset.range (min N (n - 1)), (2 * Mu * Mv) :=
          Finset.sum_le_sum fun t _ ↦ hterm t
    _ = ((min N (n - 1) : ℕ) : ℝ≥0∞) * (2 * Mu * Mv) := by simp
    _ ≤ ((n - 1 : ℕ) : ℝ≥0∞) * (2 * Mu * Mv) := by gcongr; exact min_le_right N (n - 1)
    _ = 2 * ((n - 1 : ℕ) : ℝ≥0∞) * Mu * Mv := by ring

private lemma identDistrib_designNoise_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {u v : ℤ → Ω → ℝ}
    (hu_meas : ∀ t : ℤ, AEMeasurable (u t) P) (hv_meas : ∀ t : ℤ, AEMeasurable (v t) P)
    (hind : IsIndependentFIRInputNoise n u v P) (N : ℕ) :
    IdentDistrib
      (fun ω : Ω ↦ ((fun t j ↦ stationaryDesignMatrix n N u ω t j),
        (fun t j ↦ firDesignMatrix n N u ω t j), firNoiseVec N v ω))
      (fun q : Ω × Ω ↦ ((fun t j ↦ stationaryDesignMatrix n N (prodInputLift u) q t j),
        (fun t j ↦ firDesignMatrix n N (prodInputLift u) q t j),
        firNoiseVec N (prodNoiseLift v) q))
      P (P.prod P) := by
  let Ψ : ((Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) → ℝ) × (Set.Icc (1 : ℤ) (N : ℤ) → ℝ)) →
      (Fin N → Fin n → ℝ) × (Fin N → Fin n → ℝ) × (Fin N → ℝ) := fun pair ↦
    ((fun (t : Fin N) (j : Fin n) ↦
        pair.1 ⟨(t : ℤ) - (j : ℤ), ⟨by have := j.isLt; omega, by have := t.isLt; omega⟩⟩),
     (fun (t : Fin N) (j : Fin n) ↦
        if (t : ℤ) - (j : ℤ) < 0 then 0
        else pair.1 ⟨(t : ℤ) - (j : ℤ), ⟨by have := j.isLt; omega, by have := t.isLt; omega⟩⟩),
     (fun (t : Fin N) ↦ pair.2 ⟨(t : ℤ) + 1, ⟨by omega, by have := t.isLt; omega⟩⟩))
  have hΨ_cont : Continuous Ψ := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact continuous_pi fun t ↦ continuous_pi fun j ↦ (continuous_apply _).comp continuous_fst
    · refine continuous_pi fun t ↦ continuous_pi fun j ↦ ?_
      by_cases hneg : (t : ℤ) - (j : ℤ) < 0
      · simp [hneg, continuous_const]
      · simp only [hneg, ↓reduceIte]
        exact (continuous_apply _).comp continuous_fst
    · exact continuous_pi fun t ↦ (continuous_apply _).comp continuous_snd
  have hcomp := (identDistrib_firWindow_prod hu_meas hv_meas hind N).comp hΨ_cont.measurable
  have hleft : (fun ω : Ω ↦ ((fun t j ↦ stationaryDesignMatrix n N u ω t j),
      (fun t j ↦ firDesignMatrix n N u ω t j), firNoiseVec N v ω)) =
      Ψ ∘ fun ω : Ω ↦ (fun i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) ↦ u i ω,
        fun j : Set.Icc (1 : ℤ) (N : ℤ) ↦ v j ω) := by
    ext ω <;> simp [Ψ, stationaryDesignMatrix_apply, firDesignMatrix_apply, prewindowedInput_apply,
      firNoiseVec_apply]
  have hright : (fun q : Ω × Ω ↦ ((fun t j ↦ stationaryDesignMatrix n N (prodInputLift u) q t j),
      (fun t j ↦ firDesignMatrix n N (prodInputLift u) q t j),
      firNoiseVec N (prodNoiseLift v) q)) =
      Ψ ∘ fun q : Ω × Ω ↦ (fun i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) ↦ prodInputLift u i q,
        fun j : Set.Icc (1 : ℤ) (N : ℤ) ↦ prodNoiseLift v j q) := by
    ext q <;> simp [Ψ, stationaryDesignMatrix_apply, firDesignMatrix_apply, prewindowedInput_apply,
      firNoiseVec_apply]
  rw [hleft, hright]; exact hcomp

private lemma integral_cross_prod_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N m : ℕ} {u v : ℤ → Ω → ℝ}
    (hu_meas : ∀ t : ℤ, AEMeasurable (u t) P) (hv_meas : ∀ t : ℤ, AEMeasurable (v t) P)
    (hind : IsIndependentFIRInputNoise n u v P)
    (sel : ((Fin N → Fin n → ℝ) × (Fin N → Fin n → ℝ) × (Fin N → ℝ)) → Fin N → Fin n → ℝ)
    (hsel : Continuous sel) :
    ∫ ω, ‖WithLp.toLp 2 ((N : ℝ)⁻¹ •
      ((Matrix.of (sel ((fun t j ↦ stationaryDesignMatrix n N u ω t j),
        (fun t j ↦ firDesignMatrix n N u ω t j), firNoiseVec N v ω)))ᵀ *ᵥ
        firNoiseVec N v ω))‖ ^ m ∂P =
    ∫ q, ‖WithLp.toLp 2 ((N : ℝ)⁻¹ •
      ((Matrix.of (sel ((fun t j ↦ stationaryDesignMatrix n N (prodInputLift u) q t j),
        (fun t j ↦ firDesignMatrix n N (prodInputLift u) q t j),
        firNoiseVec N (prodNoiseLift v) q)))ᵀ *ᵥ
        firNoiseVec N (prodNoiseLift v) q))‖ ^ m ∂(P.prod P) := by
  let F : ((Fin N → Fin n → ℝ) × (Fin N → Fin n → ℝ) × (Fin N → ℝ)) → ℝ :=
    fun tup ↦ (Real.sqrt (∑ i : Fin n,
      ((N : ℝ)⁻¹ * ∑ t : Fin N, sel tup t i * tup.2.2 t) ^ 2)) ^ m
  have hF : Continuous F := by
    refine (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦ ?_)).pow m
    refine (continuous_const.mul (continuous_finsetSum _ fun t _ ↦ ?_)).pow 2
    exact ((continuous_apply i).comp ((continuous_apply t).comp hsel)).mul
      ((continuous_apply t).comp (continuous_snd.comp continuous_snd))
  have hid := (identDistrib_designNoise_prod hu_meas hv_meas hind N).comp hF.measurable
  have hL : ∀ ω : Ω, ‖WithLp.toLp 2 ((N : ℝ)⁻¹ •
      ((Matrix.of (sel ((fun t j ↦ stationaryDesignMatrix n N u ω t j),
        (fun t j ↦ firDesignMatrix n N u ω t j), firNoiseVec N v ω)))ᵀ *ᵥ
        firNoiseVec N v ω))‖ ^ m =
      F ((fun t j ↦ stationaryDesignMatrix n N u ω t j),
        (fun t j ↦ firDesignMatrix n N u ω t j), firNoiseVec N v ω) := fun ω ↦ by
    rw [euclidean_norm_eq_sqrt_sum_sq]; dsimp only [F]; congr 2
  have hR : ∀ q : Ω × Ω, ‖WithLp.toLp 2 ((N : ℝ)⁻¹ •
      ((Matrix.of (sel ((fun t j ↦ stationaryDesignMatrix n N (prodInputLift u) q t j),
        (fun t j ↦ firDesignMatrix n N (prodInputLift u) q t j),
        firNoiseVec N (prodNoiseLift v) q)))ᵀ *ᵥ
        firNoiseVec N (prodNoiseLift v) q))‖ ^ m =
      F ((fun t j ↦ stationaryDesignMatrix n N (prodInputLift u) q t j),
        (fun t j ↦ firDesignMatrix n N (prodInputLift u) q t j),
        firNoiseVec N (prodNoiseLift v) q) := fun q ↦ by
    rw [euclidean_norm_eq_sqrt_sum_sq]; dsimp only [F]; congr 2
  rw [integral_congr_ae (ae_of_all P hL)]
  exact hid.integral_eq.trans (integral_congr_ae (ae_of_all (P.prod P) fun q ↦ (hR q).symm))

private lemma exists_cross_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (hm : m = 4 ∨ m = 8)
    {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P)
    (he_m : ∃ Ce > 0, ∀ t : ℤ, MemLp (e t) (m : ℝ≥0∞) P ∧ ∫ ω, (e t ω) ^ m ∂P ≤ Ce)
    (hv_m : ∃ Cv > 0, ∀ t : ℤ, MemLp (v t) (m : ℝ≥0∞) P ∧ ∫ ω, (v t ω) ^ m ∂P ≤ Cv) :
    (∃ M_stat > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖WithLp.toLp 2
        ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω))‖ ^ m ∂P ≤
        (1 / (N : ℝ) ^ (m / 2)) * M_stat) ∧
    (∃ M_pre > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖WithLp.toLp 2
        ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω))‖ ^ m ∂P ≤
        (1 / (N : ℝ) ^ (m / 2)) * M_pre) := by
  classical
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> omega
  have hm1_enn : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := mod_cast hm1
  have hm_even : Even m := by rcases hm with rfl | rfl <;> decide
  obtain ⟨Ce, _, he_bdd⟩ := he_m; obtain ⟨Cv, _, hv_bdd⟩ := hv_m
  let Me_r : ℝ := Ce ^ (1 / (m : ℝ)); let Mv_r : ℝ := Cv ^ (1 / (m : ℝ))
  have hMe_nn : 0 ≤ Me_r := by dsimp only [Me_r]; positivity
  have hMv_nn : 0 ≤ Mv_r := by dsimp only [Mv_r]; positivity
  have he_norm : ∀ t : ℤ, eLpNorm (e t) (m : ℝ≥0∞) P ≤ ENNReal.ofReal Me_r := fun t ↦
    eLpNorm_even_le_of_integral_pow_le hm_pos hm_even (he_bdd t).1 (he_bdd t).2
  have hv_norm : ∀ t : ℤ, eLpNorm (v t) (m : ℝ≥0∞) P ≤ ENNReal.ofReal Mv_r := fun t ↦
    eLpNorm_even_le_of_integral_pow_le hm_pos hm_even (hv_bdd t).1 (hv_bdd t).2
  let Mu_r : ℝ := (∑' k : ℕ, |h k|) * Me_r
  have hts_nn : 0 ≤ ∑' k : ℕ, |h k| := tsum_nonneg fun _ ↦ abs_nonneg _
  have hMu_nn : 0 ≤ Mu_r := mul_nonneg hts_nn hMe_nn
  have hu_mem : ∀ t : ℤ, MemLp (u t) (m : ℝ≥0∞) P := fun t ↦ by
    rw [show u t = causalLinearProcess h e t from funext (hu.input_eq t)]
    exact memLp_causalLinearProcess_of_eLpNorm_le hm1_enn ENNReal.ofReal_ne_top
      hu.summable_abs_filter (fun s ↦ (he_bdd s).1.aestronglyMeasurable) he_norm t
  have hu_norm : ∀ t : ℤ, eLpNorm (u t) (m : ℝ≥0∞) P ≤ ENNReal.ofReal Mu_r := fun t ↦ by
    rw [show u t = causalLinearProcess h e t from funext (hu.input_eq t)]
    refine (eLpNorm_causalLinearProcess_le hm1_enn hu.summable_abs_filter
      (fun s ↦ (he_bdd s).1.aestronglyMeasurable) he_norm t).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hu.summable_abs_filter,
      ← ENNReal.ofReal_mul hts_nn]
  let P2 : Measure (Ω × Ω) := P.prod P
  let uL : ℤ → Ω × Ω → ℝ := prodInputLift u; let vL : ℤ → Ω × Ω → ℝ := prodNoiseLift v
  have hvL_proc : IsFIRNoiseProcess vL σ_sq P2 := hv.prodLift
  have hvL_bdd : ∀ t : ℤ, MemLp (vL t) (m : ℝ≥0∞) P2 ∧ ∫ q, (vL t q) ^ m ∂P2 ≤ Cv := fun t ↦ by
    have hid := identDistrib_snd (P := P) (hv_bdd t).1.aemeasurable
    exact ⟨hid.symm.memLp_snd (hv_bdd t).1,
      (hid.comp (continuous_pow m).measurable).integral_eq.trans_le (hv_bdd t).2⟩
  have hcoord_stat : ∀ i : Fin n, ∃ Ci > 0, ∀ N : ℕ,
      ∫ q, (∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        uL (s - (1 + (i : ℤ))) q * vL s q) ^ m ∂P2 ≤ Ci * (N : ℝ) ^ (m / 2) := fun i ↦ by
    let di : ℤ := 1 + (i : ℤ); let xi : ℤ → Ω × Ω → ℝ := fun r q ↦ e (r - di) q.1
    have hxi_bdd : ∀ t : ℤ, MemLp (xi t) (m : ℝ≥0∞) P2 ∧ ∫ q, (xi t q) ^ m ∂P2 ≤ Ce := fun t ↦ by
      have hid := identDistrib_fst (P := P) (he_bdd (t - di)).1.aemeasurable
      exact ⟨hid.symm.memLp_snd (he_bdd (t - di)).1,
        (hid.comp (continuous_pow m).measurable).integral_eq.trans_le (he_bdd (t - di)).2⟩
    have hind_xi : IndepFun (fun q (t : ℤ) ↦ xi t q) (fun q (t : ℤ) ↦ vL t q) P2 :=
      indepFun_prod₀ (AEMeasurable.of_eval fun t ↦ (he_bdd (t - di)).1.aemeasurable)
        (AEMeasurable.of_eval hv.aemeasurable_noise)
    obtain ⟨Ci, hCi_pos, hCi⟩ := integral_sum_Icc_linearProcess_mul_noise_pow_le hm
      hvL_proc.indep_noise hvL_proc.mean_zero_noise (fun t ↦ (hxi_bdd t).1)
      (fun t ↦ (hvL_bdd t).1) (fun t ↦ (hxi_bdd t).2) (fun t ↦ (hvL_bdd t).2)
      hind_xi hu.summable_abs_filter
    refine ⟨Ci, hCi_pos, fun N ↦ ?_⟩
    have huL_eq : ∀ (s : ℤ) (q : Ω × Ω),
        uL (s - di) q = causalLinearProcess h xi s q := fun s q ↦ by
      dsimp only [uL]
      rw [prodInputLift_apply, hu.input_eq, causalLinearProcess_apply, causalLinearProcess_apply]
      exact tsum_congr fun k ↦ by dsimp only [xi]; congr 2; ring
    simpa only [di, huL_eq] using hCi N
  let C_coord : Fin n → ℝ := fun i ↦ (hcoord_stat i).choose
  have hC_pos : ∀ i : Fin n, 0 < C_coord i := fun i ↦ (hcoord_stat i).choose_spec.1
  have hC_le : ∀ (i : Fin n) (N : ℕ),
      ∫ q, (∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        uL (s - (1 + (i : ℤ))) q * vL s q) ^ m ∂P2 ≤ C_coord i * (N : ℝ) ^ (m / 2) :=
    fun i ↦ (hcoord_stat i).choose_spec.2
  let M_stat : ℝ := 1 + (n : ℝ) ^ (m / 2 - 1) * ∑ i : Fin n, C_coord i
  have hM_stat_pos : 0 < M_stat := by
    have : 0 ≤ ∑ i : Fin n, C_coord i := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
    dsimp only [M_stat]; positivity
  let B_bd : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * Mu_r * Mv_r
  have hB_bd_nn : 0 ≤ B_bd := by dsimp only [B_bd]; positivity
  let M_bd : ℝ := 1 + (n : ℝ) ^ (m / 2 - 1) * ((n : ℝ) * B_bd ^ m)
  have hM_bd_pos : 0 < M_bd := by dsimp only [M_bd]; positivity
  let M_pre : ℝ := (2 ^ (m - 1) : ℝ) * (M_stat + M_bd)
  have hM_pre_pos : 0 < M_pre := by dsimp only [M_pre]; positivity
  have hprod_bounds : ∀ N : ℕ, 1 ≤ N →
      (∫ q, ‖WithLp.toLp 2
          ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N uL q)ᵀ *ᵥ firNoiseVec N vL q))‖ ^ m ∂P2 ≤
        (1 / (N : ℝ) ^ (m / 2)) * M_stat) ∧
      (∫ q, ‖WithLp.toLp 2
          ((N : ℝ)⁻¹ • ((firDesignMatrix n N uL q)ᵀ *ᵥ firNoiseVec N vL q))‖ ^ m ∂P2 ≤
        (1 / (N : ℝ) ^ (m / 2)) * M_pre) := fun N hN ↦ by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let z_stat : Ω × Ω → Fin n → ℝ :=
      fun q ↦ (N : ℝ)⁻¹ • ((stationaryDesignMatrix n N uL q)ᵀ *ᵥ firNoiseVec N vL q)
    let z_bd : Ω × Ω → Fin n → ℝ := fun q ↦ (N : ℝ)⁻¹ • firCrossBoundaryDiff n N uL vL q
    let z_pre : Ω × Ω → Fin n → ℝ :=
      fun q ↦ (N : ℝ)⁻¹ • ((firDesignMatrix n N uL q)ᵀ *ᵥ firNoiseVec N vL q)
    have hz_stat_eq : ∀ (q : Ω × Ω) (i : Fin n),
        z_stat q i = (N : ℝ)⁻¹ * ∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          uL (s - (1 + (i : ℤ))) q * vL s q := fun q i ↦ by
      dsimp only [z_stat, Pi.smul_apply, smul_eq_mul]; rw [Matrix.mulVec, dotProduct]; congr 1
      have hfin : (∑ t : Fin N, (stationaryDesignMatrix n N uL q)ᵀ i t * firNoiseVec N vL q t) =
          ∑ t : Fin N, uL (((t : ℤ) + 1) - (1 + (i : ℤ))) q * vL ((t : ℤ) + 1) q :=
        Finset.sum_congr rfl fun t _ ↦ by
          rw [Matrix.transpose_apply, stationaryDesignMatrix_apply, firNoiseVec_apply]
          congr 2; ring
      exact hfin.trans (sum_fin_eq_sum_Icc_one (fun s ↦ uL (s - (1 + (i : ℤ))) q * vL s q))
    have hz_stat_mem : ∀ i : Fin n, MemLp (fun q ↦ z_stat q i) (m : ℝ≥0∞) P2 := fun i ↦ by
      have heq : (fun q ↦ z_stat q i) = (N : ℝ)⁻¹ • ∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          fun q : Ω × Ω ↦ u (s - (1 + (i : ℤ))) q.1 * v s q.2 := by
        ext q; rw [hz_stat_eq q i]
        simp [uL, vL, prodInputLift_apply, prodNoiseLift_apply, Finset.mul_sum]
      rw [heq]; refine (memLp_finsetSum' _ fun s _ ↦ ?_).const_smul (N : ℝ)⁻¹
      have hpeq := eLpNorm_prod_mul_eq hm_pos
        (hu_mem (s - (1 + (i : ℤ)))).aestronglyMeasurable (hv_bdd s).1.aestronglyMeasurable
      exact memLp_iff.mpr (hpeq.trans_lt (ENNReal.mul_lt_top
        (hu_mem _).eLpNorm_lt_top (hv_bdd s).1.eLpNorm_lt_top))
    have hz_stat_int_le : ∀ i : Fin n,
        ∫ q, (z_stat q i) ^ m ∂P2 ≤ (1 / (N : ℝ) ^ (m / 2)) * C_coord i := fun i ↦ by
      have hpt : (fun q ↦ (z_stat q i) ^ m) = fun q ↦ ((N : ℝ)⁻¹) ^ m *
          (∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ), uL (s - (1 + (i : ℤ))) q * vL s q) ^ m := by
        ext q; rw [hz_stat_eq q i, mul_pow]
      rw [hpt, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hC_le i N) (by positivity)).trans_eq ?_
      rcases hm with rfl | rfl <;> { norm_num; field_simp [hN0] }
    obtain ⟨_, hstat_int, hstat_le⟩ := integrable_and_integral_euclidean_norm_pow_le hm hz_stat_mem
    have hstat_bound : ∫ q, ‖WithLp.toLp 2 (z_stat q)‖ ^ m ∂P2 ≤
        (1 / (N : ℝ) ^ (m / 2)) * M_stat := by
      refine hstat_le.trans ?_
      have hsum : ∑ i : Fin n, ∫ q, (z_stat q i) ^ m ∂P2 ≤
          (1 / (N : ℝ) ^ (m / 2)) * ∑ i : Fin n, C_coord i := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hz_stat_int_le i
      have hm1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (n : ℝ) ^ (m / 2 - 1))
      have hm2 : (n : ℝ) ^ (m / 2 - 1) * ((1 / (N : ℝ) ^ (m / 2)) * ∑ i : Fin n, C_coord i) ≤
          (1 / (N : ℝ) ^ (m / 2)) * M_stat := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by dsimp only [M_stat]; linarith)
          (by positivity)
      exact hm1.trans hm2
    have hbd_coord : ∀ i : Fin n,
        MemLp (fun q ↦ z_bd q i) (m : ℝ≥0∞) P2 ∧
          ∫ q, (z_bd q i) ^ m ∂P2 ≤ (1 / (N : ℝ) ^ (m / 2)) * B_bd ^ m := fun i ↦ by
      have hble := eLpNorm_firCrossBoundaryDiff_prod_le hm1 n N
        (fun s ↦ (hu_mem s).aestronglyMeasurable) (fun s ↦ (hv_bdd s).1.aestronglyMeasurable)
        hu_norm hv_norm i
      have hB_enn : ENNReal.ofReal B_bd =
          2 * ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mu_r * ENNReal.ofReal Mv_r := by
        dsimp only [B_bd]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      obtain ⟨hmem_i, hint_i⟩ :=
        memLp_and_integral_pow_le_of_eLpNorm_le hm_pos hm_even hB_bd_nn (hble.trans_eq hB_enn.symm)
      refine ⟨hmem_i.const_smul (N : ℝ)⁻¹, ?_⟩
      have hpt : (fun q ↦ (z_bd q i) ^ m) =
          fun q ↦ ((N : ℝ)⁻¹) ^ m * (firCrossBoundaryDiff n N uL vL q i) ^ m := by
        ext q; dsimp only [z_bd, Pi.smul_apply, smul_eq_mul]; rw [mul_pow]
      rw [hpt, integral_const_mul]
      have hN_pow : ((N : ℝ)⁻¹) ^ m ≤ 1 / (N : ℝ) ^ (m / 2) := by
        rw [inv_pow, ← one_div]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (Nat.one_le_cast.mpr hN) (by omega))
      exact mul_le_mul hN_pow hint_i (integral_nonneg fun _ ↦ hm_even.pow_nonneg _)
        (by positivity)
    obtain ⟨_, hbd_int, hbd_le⟩ :=
      integrable_and_integral_euclidean_norm_pow_le hm (fun i ↦ (hbd_coord i).1)
    have hbd_bound : ∫ q, ‖WithLp.toLp 2 (z_bd q)‖ ^ m ∂P2 ≤
        (1 / (N : ℝ) ^ (m / 2)) * M_bd := by
      have hsum : ∑ i : Fin n, ∫ q, (z_bd q i) ^ m ∂P2 ≤
          (1 / (N : ℝ) ^ (m / 2)) * ((n : ℝ) * B_bd ^ m) := by
        refine (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
          fun i _ ↦ (hbd_coord i).2).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      refine hbd_le.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by dsimp only [M_bd]; linarith) (by positivity)
    have hz_pre_coord : ∀ (q : Ω × Ω) (i : Fin n), z_pre q i = z_stat q i + z_bd q i := fun q i ↦ by
      have hsub := congrFun (transpose_firDesignMatrix_mulVec_sub_stationary n N uL vL q) i
      change ((N : ℝ)⁻¹ • ((firDesignMatrix n N uL q)ᵀ *ᵥ firNoiseVec N vL q)) i =
        ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N uL q)ᵀ *ᵥ firNoiseVec N vL q)) i +
          ((N : ℝ)⁻¹ • firCrossBoundaryDiff n N uL vL q) i
      rw [Pi.sub_apply] at hsub; simp only [Pi.smul_apply, smul_eq_mul]; rw [← hsub]; ring
    have hz_pre_eq : ∀ q : Ω × Ω,
        WithLp.toLp 2 (z_pre q) = WithLp.toLp 2 (z_stat q) + WithLp.toLp 2 (z_bd q) := fun q ↦ by
      ext i; rw [WithLp.ofLp_add]; exact hz_pre_coord q i
    have hz_pre_mem : ∀ i : Fin n, MemLp (fun q ↦ z_pre q i) (m : ℝ≥0∞) P2 := fun i ↦ by
      rw [show (fun q ↦ z_pre q i) = (fun q ↦ z_stat q i) + fun q ↦ z_bd q i from funext fun q ↦
        hz_pre_coord q i]
      exact (hz_stat_mem i).add (hbd_coord i).1
    obtain ⟨hpre_meas, _, _⟩ := integrable_and_integral_euclidean_norm_pow_le hm hz_pre_mem
    have hpre_add := integral_norm_add_pow_le hm
      (by simpa only [← hz_pre_eq] using hpre_meas) hstat_int hbd_int
    simp_rw [← hz_pre_eq] at hpre_add
    refine ⟨hstat_bound, hpre_add.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (add_le_add hstat_bound hbd_bound)
      (by positivity)).trans_eq ?_
    dsimp only [M_pre]; ring
  have hu_aem : ∀ t : ℤ, AEMeasurable (u t) P := fun t ↦ (hu_mem t).aemeasurable
  refine ⟨⟨M_stat, hM_stat_pos, fun N hN ↦ ?_⟩, ⟨M_pre, hM_pre_pos, fun N hN ↦ ?_⟩⟩
  · exact (integral_cross_prod_eq (m := m) hu_aem hv.aemeasurable_noise hind
      (fun tup ↦ tup.1) continuous_fst).trans_le (hprod_bounds N hN).1
  · exact (integral_cross_prod_eq (m := m) hu_aem hv.aemeasurable_noise hind
      (fun tup ↦ tup.2.1) (continuous_fst.comp continuous_snd)).trans_le (hprod_bounds N hN).2

private lemma exists_gram_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (hm : m = 4 ∨ m = 8)
    {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (he_2m : ∃ Ce > 0, ∀ t : ℤ,
      MemLp (e t) ((2 * m : ℕ) : ℝ≥0∞) P ∧ ∫ ω, (e t ω) ^ (2 * m) ∂P ≤ Ce) :
    (∃ M_stat > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖(N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h‖ ^ m ∂P ≤ (1 / (N : ℝ) ^ (m / 2)) * M_stat) ∧
    (∃ M_pre > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖(N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h‖ ^ m ∂P ≤ (1 / (N : ℝ) ^ (m / 2)) * M_pre) := by
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm1_enn : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by rcases hm with rfl | rfl <;> norm_num
  have h2m_pos : 0 < 2 * m := by omega
  have h2m1_enn : (1 : ℝ≥0∞) ≤ ((2 * m : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_le_of_lt h2m_pos
  have hm_even : Even m := by rcases hm with rfl | rfl <;> decide
  have h2m_even : Even (2 * m) := even_two_mul m
  obtain ⟨Ce, _, he_bdd⟩ := he_2m
  let Me_r : ℝ := Ce ^ (1 / ((2 * m : ℕ) : ℝ))
  have hMe_nn : 0 ≤ Me_r := by dsimp only [Me_r]; positivity
  have he_norm : ∀ t : ℤ, eLpNorm (e t) ((2 * m : ℕ) : ℝ≥0∞) P ≤ ENNReal.ofReal Me_r := fun t ↦
    eLpNorm_even_le_of_integral_pow_le h2m_pos h2m_even (he_bdd t).1 (he_bdd t).2
  let Mu_r : ℝ := (∑' k : ℕ, |h k|) * Me_r
  have hts_nn : 0 ≤ ∑' k : ℕ, |h k| := tsum_nonneg fun _ ↦ abs_nonneg _
  have hMu_nn : 0 ≤ Mu_r := mul_nonneg hts_nn hMe_nn
  have hu_mem2m : ∀ t : ℤ, MemLp (u t) ((2 * m : ℕ) : ℝ≥0∞) P := fun t ↦ by
    rw [show u t = causalLinearProcess h e t from funext (hu.input_eq t)]
    exact memLp_causalLinearProcess_of_eLpNorm_le h2m1_enn ENNReal.ofReal_ne_top
      hu.summable_abs_filter (fun s ↦ (he_bdd s).1.aestronglyMeasurable) he_norm t
  have hu_norm2m : ∀ t : ℤ,
      eLpNorm (u t) (2 * (m : ℝ≥0∞)) P ≤ ENNReal.ofReal Mu_r := fun t ↦ by
    rw [show u t = causalLinearProcess h e t from funext (hu.input_eq t),
      show (2 * (m : ℝ≥0∞)) = ((2 * m : ℕ) : ℝ≥0∞) by push_cast; rfl]
    refine (eLpNorm_causalLinearProcess_le h2m1_enn hu.summable_abs_filter
      (fun s ↦ (he_bdd s).1.aestronglyMeasurable) he_norm t).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hu.summable_abs_filter,
      ← ENNReal.ofReal_mul hts_nn]
  have htriple : ENNReal.HolderTriple (2 * (m : ℝ≥0∞)) (2 * (m : ℝ≥0∞)) (m : ℝ≥0∞) := ⟨by
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have hu_prod_mem : ∀ r₁ r₂ : ℤ, MemLp (fun ω ↦ u r₁ ω * u r₂ ω) (m : ℝ≥0∞) P := fun r₁ r₂ ↦ by
    have hle := (eLpNorm_smul_le_mul_eLpNorm (p := 2 * (m : ℝ≥0∞)) (q := 2 * (m : ℝ≥0∞))
      (r := (m : ℝ≥0∞)) (hu_mem2m r₁).aestronglyMeasurable
      (hu_mem2m r₂).aestronglyMeasurable).trans (mul_le_mul' (hu_norm2m r₁) (hu_norm2m r₂))
    exact memLp_iff.mpr
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  obtain ⟨C₁, _, hC₁⟩ := integral_sum_Icc_linearProcess_mul_sub_pow_le hm
    hu.indep_innov hu.mean_zero_innov (fun t ↦ (he_bdd t).1) (fun t ↦ (he_bdd t).2)
    hu.summable_abs_filter
  let M_stat : ℝ := 1 + ((n * n : ℕ) : ℝ) ^ (m / 2 - 1) * (((n * n : ℕ) : ℝ) * C₁)
  have hM_stat_pos : 0 < M_stat := by dsimp only [M_stat]; positivity
  let B_bd : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * Mu_r ^ 2
  have hB_bd_nn : 0 ≤ B_bd := by dsimp only [B_bd]; positivity
  let M_bd : ℝ := 1 + ((n * n : ℕ) : ℝ) ^ (m / 2 - 1) * (((n * n : ℕ) : ℝ) * B_bd ^ m)
  have hM_bd_pos : 0 < M_bd := by dsimp only [M_bd]; positivity
  let M_pre : ℝ := (2 ^ (m - 1) : ℝ) * (M_stat + M_bd)
  have hM_pre_pos : 0 < M_pre := by dsimp only [M_pre]; positivity
  have hboth : ∀ N : ℕ, 1 ≤ N →
      (∫ ω, ‖(N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h‖ ^ m ∂P ≤ (1 / (N : ℝ) ^ (m / 2)) * M_stat) ∧
      (∫ ω, ‖(N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h‖ ^ m ∂P ≤ (1 / (N : ℝ) ^ (m / 2)) * M_pre) := fun N hN ↦ by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let A_stat : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦
      (N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h
    let A_bd : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ (N : ℝ)⁻¹ • firGramBoundaryDiff n N u ω
    let A_pre : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦
      (N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h
    have hA_stat_eq : ∀ (ω : Ω) (i j : Fin n),
        A_stat ω i j = (N : ℝ)⁻¹ * ∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (causalLinearProcess h e (s - (1 + (i : ℤ))) ω *
              causalLinearProcess h e (s - (1 + (j : ℤ))) ω -
            ∫ ω', causalLinearProcess h e (s - (1 + (i : ℤ))) ω' *
              causalLinearProcess h e (s - (1 + (j : ℤ))) ω' ∂P) := fun ω i j ↦ by
      change ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h) i j = _
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      have hfin : (∑ t : Fin N, (stationaryDesignMatrix n N u ω)ᵀ i t *
            stationaryDesignMatrix n N u ω t j) =
          ∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            causalLinearProcess h e (s - (1 + (i : ℤ))) ω *
              causalLinearProcess h e (s - (1 + (j : ℤ))) ω := by
        have h1 : (∑ t : Fin N, (stationaryDesignMatrix n N u ω)ᵀ i t *
              stationaryDesignMatrix n N u ω t j) =
            ∑ t : Fin N, causalLinearProcess h e (((t : ℤ) + 1) - (1 + (i : ℤ))) ω *
              causalLinearProcess h e (((t : ℤ) + 1) - (1 + (j : ℤ))) ω :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [Matrix.transpose_apply, stationaryDesignMatrix_apply, stationaryDesignMatrix_apply,
              hu.input_eq, hu.input_eq]; congr 2 <;> ring
        exact h1.trans (sum_fin_eq_sum_Icc_one (fun s ↦
          causalLinearProcess h e (s - (1 + (i : ℤ))) ω *
            causalLinearProcess h e (s - (1 + (j : ℤ))) ω))
      have hcov_ij : ∀ s : ℤ,
          ∫ ω', causalLinearProcess h e (s - (1 + (i : ℤ))) ω' *
              causalLinearProcess h e (s - (1 + (j : ℤ))) ω' ∂P =
            inputCovMatrix n σ_e_sq h i j := fun s ↦ by
        rw [show s - (1 + (j : ℤ)) = (s - (1 + (i : ℤ))) + ((i : ℤ) - (j : ℤ)) by ring,
          integral_causalLinearProcess_mul_add_eq hu.isWhiteNoise_innov hu.summable_abs_filter,
          inputCovMatrix_apply]
      simp_rw [hcov_ij]
      have hcard : ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) = (N : ℝ) := by
        have : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by simp only [Int.card_Icc]; omega
        exact mod_cast this
      rw [hfin, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hN0]
    have hA_stat_mem : ∀ i j : Fin n, MemLp (fun ω ↦ A_stat ω i j) (m : ℝ≥0∞) P := fun i j ↦ by
      have heq : (fun ω ↦ A_stat ω i j) = (N : ℝ)⁻¹ •
          ∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ), fun ω ↦
            (u (s - (1 + (i : ℤ))) ω * u (s - (1 + (j : ℤ))) ω -
              inputCovMatrix n σ_e_sq h i j) := by
        ext ω; rw [hA_stat_eq ω i j, Finset.smul_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_; congr 1
        rw [← hu.input_eq, ← hu.input_eq,
          show s - (1 + (j : ℤ)) = (s - (1 + (i : ℤ))) + ((i : ℤ) - (j : ℤ)) by ring,
          integral_causalLinearProcess_mul_add_eq hu.isWhiteNoise_innov hu.summable_abs_filter,
          inputCovMatrix_apply]
      rw [heq]; exact (memLp_finsetSum' _ fun s _ ↦
        (hu_prod_mem _ _).sub (memLp_const _)).const_smul (N : ℝ)⁻¹
    have hA_stat_int_le : ∀ p : Fin n × Fin n,
        ∫ ω, (A_stat ω p.1 p.2) ^ m ∂P ≤ (1 / (N : ℝ) ^ (m / 2)) * C₁ := fun p ↦ by
      have hpt : (fun ω ↦ (A_stat ω p.1 p.2) ^ m) = fun ω ↦ ((N : ℝ)⁻¹) ^ m *
          (∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (causalLinearProcess h e (s - (1 + (p.1 : ℤ))) ω *
                causalLinearProcess h e (s - (1 + (p.2 : ℤ))) ω -
              ∫ ω', causalLinearProcess h e (s - (1 + (p.1 : ℤ))) ω' *
                causalLinearProcess h e (s - (1 + (p.2 : ℤ))) ω' ∂P)) ^ m := by
        ext ω; rw [hA_stat_eq ω p.1 p.2, mul_pow]
      rw [hpt, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hC₁ N (1 + (p.1 : ℤ)) (1 + (p.2 : ℤ)))
        (by positivity)).trans_eq ?_
      rcases hm with rfl | rfl <;> { norm_num; field_simp [hN0] }
    obtain ⟨_, hstat_int, hstat_le⟩ := integrable_and_integral_frobenius_norm_pow_le hm hA_stat_mem
    have hstat_bound : ∫ ω, ‖A_stat ω‖ ^ m ∂P ≤ (1 / (N : ℝ) ^ (m / 2)) * M_stat := by
      have hsum : ∑ p : Fin n × Fin n, ∫ ω, (A_stat ω p.1 p.2) ^ m ∂P ≤
          (1 / (N : ℝ) ^ (m / 2)) * (((n * n : ℕ) : ℝ) * C₁) := by
        refine (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n × Fin n)))
          fun p _ ↦ hA_stat_int_le p).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring
      refine hstat_le.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by dsimp only [M_stat]; linarith) (by positivity)
    have hbd_entry : ∀ i j : Fin n,
        MemLp (fun ω ↦ A_bd ω i j) (m : ℝ≥0∞) P ∧
          ∫ ω, (A_bd ω i j) ^ m ∂P ≤ (1 / (N : ℝ) ^ (m / 2)) * B_bd ^ m := fun i j ↦ by
      have hble := eLpNorm_firGramBoundaryDiff_le hm1_enn n N
        (fun s ↦ (hu_mem2m s).aestronglyMeasurable) hu_norm2m i j
      have hB_enn : ENNReal.ofReal B_bd =
          2 * ((n - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal Mu_r) ^ 2 := by
        dsimp only [B_bd]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.ofReal_pow hMu_nn 2]
      obtain ⟨hmem_ij, hint_ij⟩ :=
        memLp_and_integral_pow_le_of_eLpNorm_le hm_pos hm_even hB_bd_nn (hble.trans_eq hB_enn.symm)
      refine ⟨hmem_ij.const_smul (N : ℝ)⁻¹, ?_⟩
      have hpt : (fun ω ↦ (A_bd ω i j) ^ m) =
          fun ω ↦ ((N : ℝ)⁻¹) ^ m * (firGramBoundaryDiff n N u ω i j) ^ m := by
        ext ω; change (((N : ℝ)⁻¹ • firGramBoundaryDiff n N u ω) i j) ^ m = _
        rw [Matrix.smul_apply, smul_eq_mul, mul_pow]
      rw [hpt, integral_const_mul]
      have hN_pow : ((N : ℝ)⁻¹) ^ m ≤ 1 / (N : ℝ) ^ (m / 2) := by
        rw [inv_pow, ← one_div]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (Nat.one_le_cast.mpr hN) (by omega))
      exact mul_le_mul hN_pow hint_ij (integral_nonneg fun _ ↦ hm_even.pow_nonneg _)
        (by positivity)
    obtain ⟨_, hbd_int, hbd_le⟩ :=
      integrable_and_integral_frobenius_norm_pow_le hm (fun i j ↦ (hbd_entry i j).1)
    have hbd_bound : ∫ ω, ‖A_bd ω‖ ^ m ∂P ≤ (1 / (N : ℝ) ^ (m / 2)) * M_bd := by
      have hsum : ∑ p : Fin n × Fin n, ∫ ω, (A_bd ω p.1 p.2) ^ m ∂P ≤
          (1 / (N : ℝ) ^ (m / 2)) * (((n * n : ℕ) : ℝ) * B_bd ^ m) := by
        refine (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n × Fin n)))
          fun p _ ↦ (hbd_entry p.1 p.2).2).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring
      refine hbd_le.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by dsimp only [M_bd]; linarith) (by positivity)
    have hA_pre_eq : ∀ ω : Ω, A_pre ω = A_stat ω + A_bd ω := fun ω ↦ by
      ext i j
      have hsub := congrFun (congrFun (transpose_mul_firDesignMatrix_sub_stationary n N u ω) i) j
      change ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h) i j =
        (((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h) + (N : ℝ)⁻¹ • firGramBoundaryDiff n N u ω) i j
      rw [Matrix.sub_apply] at hsub
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← hsub]; ring
    have hA_pre_mem : ∀ i j : Fin n, MemLp (fun ω ↦ A_pre ω i j) (m : ℝ≥0∞) P := fun i j ↦ by
      rw [show (fun ω ↦ A_pre ω i j) = (fun ω ↦ A_stat ω i j) + fun ω ↦ A_bd ω i j from
        funext fun ω ↦ by rw [hA_pre_eq ω, Matrix.add_apply]; rfl]
      exact (hA_stat_mem i j).add (hbd_entry i j).1
    obtain ⟨hpre_meas, _, _⟩ := integrable_and_integral_frobenius_norm_pow_le hm hA_pre_mem
    have hpre_add := integral_norm_add_pow_le hm
      (by simpa only [← hA_pre_eq] using hpre_meas) hstat_int hbd_int
    simp_rw [← hA_pre_eq] at hpre_add
    refine ⟨hstat_bound, hpre_add.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (add_le_add hstat_bound hbd_bound)
      (by positivity)).trans_eq ?_
    dsimp only [M_pre]; ring
  exact ⟨⟨M_stat, hM_stat_pos, fun N hN ↦ (hboth N hN).1⟩,
    ⟨M_pre, hM_pre_pos, fun N hN ↦ (hboth N hN).2⟩⟩

private lemma exists_noise_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : m = 4 ∨ m = 8)
    {v : ℤ → Ω → ℝ} {σ_sq : ℝ} (hv : IsFIRNoiseProcess v σ_sq P)
    (hv_2m : ∃ Cv > 0, ∀ t : ℤ,
      MemLp (v t) ((2 * m : ℕ) : ℝ≥0∞) P ∧ ∫ ω, (v t ω) ^ (2 * m) ∂P ≤ Cv) :
    ∃ M_v > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, |dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq| ^ m ∂P ≤
        (1 / (N : ℝ) ^ (m / 2)) * M_v := by
  have hm_even : Even m := by rcases hm with rfl | rfl <;> decide
  obtain ⟨Cv, _, hv_bdd⟩ := hv_2m
  let α₀ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hα₀ : Summable (fun k : ℕ ↦ |α₀ k|) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [α₀, Finset.mem_singleton.not.mp hk]
  have hv_lp : ∀ (t : ℤ) (ω : Ω), causalLinearProcess α₀ v t ω = v t ω := fun t ω ↦ by
    rw [causalLinearProcess_apply, tsum_eq_single 0]
    · simp [α₀]
    · intro k hk; simp [α₀, hk]
  obtain ⟨C_v, hCv_pos, hCv⟩ := integral_sum_Icc_linearProcess_mul_sub_pow_le hm
    hv.indep_noise hv.mean_zero_noise (fun t ↦ (hv_bdd t).1) (fun t ↦ (hv_bdd t).2) hα₀
  refine ⟨C_v, hCv_pos, fun N hN ↦ ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) = (N : ℝ) := by
    have : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by simp only [Int.card_Icc]; omega
    exact mod_cast this
  have hpt : (fun ω ↦ |dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq| ^ m) =
      fun ω ↦ ((N : ℝ)⁻¹) ^ m *
        (∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (causalLinearProcess α₀ v (s - 0) ω * causalLinearProcess α₀ v (s - 0) ω -
            ∫ ω', causalLinearProcess α₀ v (s - 0) ω' *
              causalLinearProcess α₀ v (s - 0) ω' ∂P)) ^ m := by
    ext ω; rw [hm_even.pow_abs, ← mul_pow]; congr 1; simp only [sub_zero, hv_lp]
    have hsq_int : ∀ s : ℤ, ∫ ω', v s ω' * v s ω' ∂P = σ_sq := fun s ↦ by
      simpa only [sq] using hv.sq_integral_noise s
    have hdot : dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) =
        ∑ s ∈ Finset.Icc (1 : ℤ) (N : ℤ), v s ω * v s ω := by
      simp only [dotProduct, firNoiseVec_apply]
      exact sum_fin_eq_sum_Icc_one (fun s ↦ v s ω * v s ω)
    simp_rw [hsq_int]
    rw [hdot, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hN0]
  rw [hpt, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hCv N 0 0) (by positivity)).trans_eq ?_
  rcases hm with rfl | rfl <;> { norm_num; field_simp [hN0] }

/-- Uniform `O(N⁻²)` fourth-moment bound for the normalized stationary design-noise cross-product
`N⁻¹ Φ_statᵀ V` under the standing filtered input, measurement-noise, and finite-horizon
mutual-independence conditions. -/
theorem exists_fourthMoment_cross_div_N_bound_stationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P) :
    ∃ M_tilde > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖WithLp.toLp 2
        ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω))‖ ^ 4 ∂P ≤
        (1 / (N : ℝ) ^ 2) * M_tilde :=
  (exists_cross_moment_bound (Or.inl rfl) hu hv hind
    (exists_fourth_moment_bound_of_four_add hu.bounded_moment_four_add)
    (exists_fourth_moment_bound_of_four_add hv.bounded_moment_four_add)).1

/-- Uniform `O(N⁻²)` fourth-moment bound for the normalized pre-windowed design-noise cross-product
`N⁻¹ Φᵀ V` under the standing filtered input, measurement-noise, and finite-horizon
mutual-independence conditions. -/
theorem exists_fourthMoment_cross_div_N_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P) :
    ∃ M_tilde > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖WithLp.toLp 2
        ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω))‖ ^ 4 ∂P ≤
        (1 / (N : ℝ) ^ 2) * M_tilde :=
  (exists_cross_moment_bound (Or.inl rfl) hu hv hind
    (exists_fourth_moment_bound_of_four_add hu.bounded_moment_four_add)
    (exists_fourth_moment_bound_of_four_add hv.bounded_moment_four_add)).2

/-- Joint `O(N⁻⁴)` eighth-moment bound for `N⁻¹ Φ_statᵀ V` and `O(N⁻²)` fourth-moment bounds for
`N⁻¹ Φ_statᵀ Φ_stat - Σ` and `N⁻¹ Vᵀ V - σ²` under bounded eighth innovation and noise moments. -/
theorem exists_eighthMoment_cross_and_fourthMoment_gram_noise_bound_stationary
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) (h8 : HasBoundedEighthMoments e v P) :
    ∃ M_tilde > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖WithLp.toLp 2
          ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω))‖ ^ 8 ∂P ≤
        (1 / (N : ℝ) ^ 4) * M_tilde ∧
      ∫ ω, ‖(N : ℝ)⁻¹ •
          ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h‖ ^ 4 ∂P ≤
        (1 / (N : ℝ) ^ 2) * M_tilde ∧
      ∫ ω, |dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq| ^ 4 ∂P ≤
        (1 / (N : ℝ) ^ 2) * M_tilde := by
  obtain ⟨M₁, hM₁, hb₁⟩ := (exists_cross_moment_bound (Or.inr rfl) hu hv hind
    h8.bounded_innov h8.bounded_noise).1
  obtain ⟨M₂, _, hb₂⟩ := (exists_gram_moment_bound (Or.inl rfl) hu h8.bounded_innov).1
  obtain ⟨M₃, _, hb₃⟩ := exists_noise_moment_bound (Or.inl rfl) hv h8.bounded_noise
  refine ⟨max M₁ (max M₂ M₃), lt_of_lt_of_le hM₁ (le_max_left _ _), fun N hN ↦
    ⟨(hb₁ N hN).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)),
     (hb₂ N hN).trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)),
     (hb₃ N hN).trans
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))⟩⟩

/-- Joint `O(N⁻⁴)` eighth-moment bound for `N⁻¹ Φᵀ V` and `O(N⁻²)` fourth-moment bounds for
`N⁻¹ Φᵀ Φ - Σ` and `N⁻¹ Vᵀ V - σ²` under bounded eighth innovation and noise moments. -/
theorem exists_eighthMoment_cross_and_fourthMoment_gram_noise_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) (h8 : HasBoundedEighthMoments e v P) :
    ∃ M_tilde > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖WithLp.toLp 2
          ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω))‖ ^ 8 ∂P ≤
        (1 / (N : ℝ) ^ 4) * M_tilde ∧
      ∫ ω, ‖(N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h‖ ^ 4 ∂P ≤
        (1 / (N : ℝ) ^ 2) * M_tilde ∧
      ∫ ω, |dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq| ^ 4 ∂P ≤
        (1 / (N : ℝ) ^ 2) * M_tilde := by
  obtain ⟨M₁, hM₁, hb₁⟩ := (exists_cross_moment_bound (Or.inr rfl) hu hv hind
    h8.bounded_innov h8.bounded_noise).2
  obtain ⟨M₂, _, hb₂⟩ := (exists_gram_moment_bound (Or.inl rfl) hu h8.bounded_innov).2
  obtain ⟨M₃, _, hb₃⟩ := exists_noise_moment_bound (Or.inl rfl) hv h8.bounded_noise
  refine ⟨max M₁ (max M₂ M₃), lt_of_lt_of_le hM₁ (le_max_left _ _), fun N hN ↦
    ⟨(hb₁ N hN).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)),
     (hb₂ N hN).trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)),
     (hb₃ N hN).trans
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))⟩⟩

/-- Joint `O(N⁻⁴)` eighth-moment bounds for `N⁻¹ Φ_statᵀ Φ_stat - Σ` and `N⁻¹ Vᵀ V - σ²` under
bounded sixteenth innovation and noise moments. -/
theorem exists_eighthMoment_gram_and_noise_bound_stationary
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (_hind : IsIndependentFIRInputNoise n u v P) (h16 : HasBoundedSixteenthMoments e v P) :
    ∃ M_tilde > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖(N : ℝ)⁻¹ •
          ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h‖ ^ 8 ∂P ≤
        (1 / (N : ℝ) ^ 4) * M_tilde ∧
      ∫ ω, |dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq| ^ 8 ∂P ≤
        (1 / (N : ℝ) ^ 4) * M_tilde := by
  obtain ⟨M₁, hM₁, hb₁⟩ := (exists_gram_moment_bound (Or.inr rfl) hu h16.bounded_innov).1
  obtain ⟨M₂, _, hb₂⟩ := exists_noise_moment_bound (Or.inr rfl) hv h16.bounded_noise
  refine ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left _ _), fun N hN ↦
    ⟨(hb₁ N hN).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)),
     (hb₂ N hN).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))⟩⟩

/-- Joint `O(N⁻⁴)` eighth-moment bounds for `N⁻¹ Φᵀ Φ - Σ` and `N⁻¹ Vᵀ V - σ²` under bounded
sixteenth innovation and noise moments. -/
theorem exists_eighthMoment_gram_and_noise_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (_hind : IsIndependentFIRInputNoise n u v P) (h16 : HasBoundedSixteenthMoments e v P) :
    ∃ M_tilde > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖(N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h‖ ^ 8 ∂P ≤
        (1 / (N : ℝ) ^ 4) * M_tilde ∧
      ∫ ω, |dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq| ^ 8 ∂P ≤
        (1 / (N : ℝ) ^ 4) * M_tilde := by
  obtain ⟨M₁, hM₁, hb₁⟩ := (exists_gram_moment_bound (Or.inr rfl) hu h16.bounded_innov).2
  obtain ⟨M₂, _, hb₂⟩ := exists_noise_moment_bound (Or.inr rfl) hv h16.bounded_noise
  refine ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left _ _), fun N hN ↦
    ⟨(hb₁ N hN).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)),
     (hb₂ N hN).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))⟩⟩

end HigherMomentBounds

end Papers.arxiv_2112_10319.FIRLeastSquares
