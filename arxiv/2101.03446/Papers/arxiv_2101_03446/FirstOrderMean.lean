module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.FirstOrderEstimates

import TauCeti.Analysis.ODE.Gronwall
import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Conditional-Mean First-Order Estimates (Appendix C)

Formalizes the conditional expectation helpers, conditional Minkowski interval-integral inequality,
weighted iterated-integral identities (`iterated2_eq_weighted_integral`,
`iterated3_eq_weighted_integral`), and the **conditional-mean inside estimate**
(`thm:inside_mean_estimate`, `lpNorm_condExp_inside_estimate`) of Foster–Lyons–Oberhauser
(`arXiv:2101.03446`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section MeanZeroCondExpAndIntegral

private lemma integrable_finset_sum_fun {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} (s : Finset ι) (X : ι → Ω → E)
    (hX : ∀ i ∈ s, Integrable (X i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) =
          fun ω ↦ X a ω + ∑ i ∈ s, X i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hX a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

private lemma memLp_finset_sum_fun {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} (s : Finset ι) (X : ι → Ω → E)
    (hX : ∀ i ∈ s, MemLp (X i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, X i ω) p P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) =
          fun ω ↦ X a ω + ∑ i ∈ s, X i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hX a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

private lemma condExp_finset_sum {Ω E ι : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} (s : Finset ι) (X : ι → Ω → E)
    (hX : ∀ i ∈ s, Integrable (X i) P) :
    P[fun ω ↦ ∑ i ∈ s, X i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[X i | m] ω := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact Filter.EventuallyEq.of_eq condExp_zero
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) = X a + fun ω ↦ ∑ i ∈ s, X i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
        integrable_finset_sum_fun s X fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
      have hadd := condExp_add (hX a (Finset.mem_insert_self a s)) hsum_int m
      have ih' := ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
      filter_upwards [hadd, ih'] with ω h1 h2
      rw [Pi.add_apply] at h1
      rw [h1, h2, Finset.sum_insert ha]

/-- Centered isotropic Gaussian increments have zero integral under `P`. -/
lemma integral_eq_zero_of_hasLaw_centered_gaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Euc d} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    ∫ ω, X ω ∂P = 0 := by
  have hpsd : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hv
  have hmap : ∫ ω, X ω ∂P = ∫ x : Euc d, x ∂(P.map X) :=
    (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
  rw [hmap, hX.map_eq]
  simp

private lemma measurable_brownianH_step {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t : ℝ} (hlt : s < t) :
    Measurable (fun ω ↦ brownianH (fun τ ↦ W τ ω) s t) := by
  let rPt : ℕ → ℕ → ℝ := fun N k ↦ s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))
  let S : ℕ → Ω → Euc d := fun N ω ↦ (1 / (t - s)) •
    (((t - s) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1),
      ((W (rPt N k) ω - W s ω) - ((rPt N k - s) / (t - s)) • (W t ω - W s ω)))
  have hwb : Measurable (fun ω ↦ W t ω - W s ω) :=
    (hW.measurable_eval t).sub (hW.measurable_eval s)
  have hSm : ∀ N, Measurable (S N) := fun N ↦ by
    have hterm : ∀ k ∈ Finset.range (N + 1), Measurable (fun ω ↦
        (W (rPt N k) ω - W s ω) - ((rPt N k - s) / (t - s)) • (W t ω - W s ω)) := fun k _ ↦
      ((hW.measurable_eval (rPt N k)).sub (hW.measurable_eval s)).sub
        (hwb.const_smul ((rPt N k - s) / (t - s)))
    exact ((Finset.measurable_sum (Finset.range (N + 1)) hterm).const_smul
      ((t - s) / (N + 1 : ℝ))).const_smul (1 / (t - s))
  exact measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.2 fun ω ↦ by
    have hc : ContinuousOn (fun r ↦ (W r ω - W s ω) -
        ((r - s) / (t - s)) • (W t ω - W s ω)) (Icc s t) :=
      (((hW.continuous_path ω).sub continuous_const).sub
        (((continuous_id.sub continuous_const).div_const _).smul continuous_const)).continuousOn
    simpa only [S, brownianH_def, rPt] using
      (tendsto_riemannSum_integral hlt hc).const_smul (1 / (t - s)))

private lemma measurable_brownianK_step {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t : ℝ} (hlt : s < t) :
    Measurable (fun ω ↦ brownianK (fun τ ↦ W τ ω) s t) := by
  let rPt : ℕ → ℕ → ℝ := fun N k ↦ s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))
  let S : ℕ → Ω → Euc d := fun N ω ↦ (1 / (t - s) ^ 2) •
    (((t - s) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1),
      ((1 / 2 : ℝ) * (t - s) - (rPt N k - s)) •
        ((W (rPt N k) ω - W s ω) - ((rPt N k - s) / (t - s)) • (W t ω - W s ω)))
  have hwb : Measurable (fun ω ↦ W t ω - W s ω) :=
    (hW.measurable_eval t).sub (hW.measurable_eval s)
  have hSm : ∀ N, Measurable (S N) := fun N ↦ by
    have hterm : ∀ k ∈ Finset.range (N + 1), Measurable (fun ω ↦
        ((1 / 2 : ℝ) * (t - s) - (rPt N k - s)) •
          ((W (rPt N k) ω - W s ω) -
            ((rPt N k - s) / (t - s)) • (W t ω - W s ω))) := by
      intro k _
      have hm1 : Measurable (fun ω ↦
          (W (rPt N k) ω - W s ω) - ((rPt N k - s) / (t - s)) • (W t ω - W s ω)) :=
        ((hW.measurable_eval (rPt N k)).sub (hW.measurable_eval s)).sub
          (hwb.const_smul ((rPt N k - s) / (t - s)))
      exact hm1.const_smul ((1 / 2 : ℝ) * (t - s) - (rPt N k - s))
    exact ((Finset.measurable_sum (Finset.range (N + 1)) hterm).const_smul
      ((t - s) / (N + 1 : ℝ))).const_smul (1 / (t - s) ^ 2)
  exact measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.2 fun ω ↦ by
    have hc : ContinuousOn (fun r ↦ ((1 / 2 : ℝ) * (t - s) - (r - s)) •
        ((W r ω - W s ω) - ((r - s) / (t - s)) • (W t ω - W s ω))) (Icc s t) :=
      ((continuous_const.sub (continuous_id.sub continuous_const)).smul
        (((hW.continuous_path ω).sub continuous_const).sub
          (((continuous_id.sub continuous_const).div_const _).smul continuous_const))).continuousOn
    simpa only [S, brownianK_def, rPt] using
      (tendsto_riemannSum_integral hlt hc).const_smul (1 / (t - s) ^ 2))

/-- `𝔼_n[H_n] =ᵐ[P] 0`, `𝔼_n[K_n] =ᵐ[P] 0`, `𝔼_n[H_n + 6 K_n] =ᵐ[P] 0`, and
`𝔼_n[\widetilde{B}_{t_n, r}] =ᵐ[P] 0` for `r ∈ [t_n, t_{n+1}]`. -/
lemma condExp_brownian_increments_zero {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {t : ℕ → ℝ} (ht : IsTimeGrid t) (n : ℕ) :
    (P[fun ω ↦ brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) | ℱ (t n).toNNReal] =ᵐ[P] 0) ∧
    (P[fun ω ↦ brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1)) | ℱ (t n).toNNReal] =ᵐ[P] 0) ∧
    (P[fun ω ↦ brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
        (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1)) | ℱ (t n).toNNReal] =ᵐ[P] 0) ∧
    (∀ r ∈ Icc (t n) (t (n + 1)),
      P[fun ω ↦ shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) r |
        ℱ (t n).toNNReal] =ᵐ[P] 0) := by
  have hP := hW.isProbabilityMeasure
  have hs0 : 0 ≤ t n := ht.nonneg n
  have hab : t n ≤ t (n + 1) := ht.le_succ n
  have hlt : t n < t (n + 1) := ht.strictMono n
  have hlen : 0 < t (n + 1) - t n := sub_pos.mpr hlt
  obtain ⟨_, hH_law, hK_law, _⟩ := hk_st_laws_and_indep hW.toIsStandardBrownianVec hs0 hab
  let H : Ω → Euc d := fun ω ↦ brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1))
  let K : Ω → Euc d := fun ω ↦ brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))
  have hHm : Measurable H := measurable_brownianH_step hW hlt
  have hKm : Measurable K := measurable_brownianK_step hW hlt
  have hH_int : Integrable H P := hH_law.hasGaussianLaw.integrable
  have hK_int : Integrable K P := hK_law.hasGaussianLaw.integrable
  have hH_zero : ∫ ω, H ω ∂P = 0 :=
    integral_eq_zero_of_hasLaw_centered_gaussian (by positivity) hH_law
  have hK_zero : ∫ ω, K ω ∂P = 0 :=
    integral_eq_zero_of_hasLaw_centered_gaussian (by positivity) hK_law
  have hH_ce : P[H | ℱ (t n).toNNReal] =ᵐ[P] 0 :=
    (condExp_indep_eq hHm.comap_le (ℱ.le _) (comap_measurable H).stronglyMeasurable
      (hW.indep_brownianH hs0 hab)).trans (ae_of_all P fun _ ↦ hH_zero)
  have hK_ce : P[K | ℱ (t n).toNNReal] =ᵐ[P] 0 :=
    (condExp_indep_eq hKm.comap_le (ℱ.le _) (comap_measurable K).stronglyMeasurable
      (hW.indep_brownianK hs0 hab)).trans (ae_of_all P fun _ ↦ hK_zero)
  have hHK_ce : P[fun ω ↦ H ω + (6 : ℝ) • K ω | ℱ (t n).toNNReal] =ᵐ[P] 0 := by
    have hadd := condExp_add hH_int (hK_int.smul (6 : ℝ)) (ℱ (t n).toNNReal)
    have hsm := condExp_smul (μ := P) (m₀ := mΩ) (6 : ℝ) K (ℱ (t n).toNNReal)
    filter_upwards [hadd, hsm, hH_ce, hK_ce] with ω h1 h2 h3 h4
    change P[H + (6 : ℝ) • K | ℱ (t n).toNNReal] ω = 0
    rw [Pi.add_apply] at h1
    rw [h1, h2, Pi.smul_apply, h3, Pi.zero_apply, h4, Pi.zero_apply, smul_zero, add_zero]
  refine ⟨hH_ce, hK_ce, hHK_ce, fun r hr ↦ ?_⟩
  let SB : Ω → Euc d := fun ω ↦ shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) r
  have hB_law := hasLaw_brownianBridgePiecewise hW.toIsStandardBrownianVec hs0 hlt hr.1 hr.2
  have hvB : 0 ≤ (r - t n) * (1 - (r - t n) / (t (n + 1) - t n)) :=
    mul_nonneg (sub_nonneg.mpr hr.1)
      (sub_nonneg.mpr (div_le_one_of_le₀ (sub_le_sub_right hr.2 (t n)) hlen.le))
  have hB_zero : ∫ ω, brownianBridgePiecewise (fun τ ↦ W τ ω) (t n) (t (n + 1)) r ∂P = 0 :=
    integral_eq_zero_of_hasLaw_centered_gaussian hvB hB_law
  have hB_int : Integrable (fun ω ↦
      brownianBridgePiecewise (fun τ ↦ W τ ω) (t n) (t (n + 1)) r) P :=
    hB_law.hasGaussianLaw.integrable
  have hSB_zero : ∫ ω, SB ω ∂P = 0 := by
    let cr : ℝ := 12 * ((r - t n) / (t (n + 1) - t n))
    have hK_sm_int : Integrable (fun ω ↦ cr • K ω) P := hK_int.smul cr
    have hadd := integral_add hB_int hK_sm_int
    have heq : ∫ ω, SB ω ∂P =
        (∫ ω, brownianBridgePiecewise (fun τ ↦ W τ ω) (t n) (t (n + 1)) r ∂P) +
          ∫ ω, cr • K ω ∂P := hadd
    rw [heq, integral_smul, hB_zero, hK_zero, smul_zero, add_zero]
  have hSBm : Measurable SB := by
    have hm1 : Measurable (fun ω ↦ (W r ω - W (t n) ω) -
        ((r - t n) / (t (n + 1) - t n)) • (W (t (n + 1)) ω - W (t n) ω)) :=
      ((hW.measurable_eval r).sub (hW.measurable_eval (t n))).sub
        (((hW.measurable_eval (t (n + 1))).sub (hW.measurable_eval (t n))).const_smul
          ((r - t n) / (t (n + 1) - t n)))
    have heq : SB = fun ω ↦ ((W r ω - W (t n) ω) -
        ((r - t n) / (t (n + 1) - t n)) • (W (t (n + 1)) ω - W (t n) ω)) +
        ((12 : ℝ) * ((r - t n) / (t (n + 1) - t n))) • K ω := funext fun ω ↦ by
      simp only [SB, K, shiftedBrownianBridge_def, brownianBridgePiecewise_def]
      abel
    rw [heq]
    exact hm1.add (hKm.const_smul ((12 : ℝ) * ((r - t n) / (t (n + 1) - t n))))
  exact (condExp_indep_eq hSBm.comap_le (ℱ.le _) (comap_measurable SB).stronglyMeasurable
    (hW.indep_shiftedBrownianBridge hs0 hr.1 hr.2)).trans (ae_of_all P fun _ ↦ hSB_zero)

/-- Conditional expectation + Minkowski integral bound in `L_p(P)` (`p ≥ 1`). -/
lemma lpNorm_condExp_intervalIntegral_le {Ω E : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {a b r p : ℝ} (hab : a ≤ b)
    (hr : r ∈ Icc a b) (hp : 1 ≤ p) {g : ℝ → Ω → E}
    (hg_unc : StronglyMeasurable (Function.uncurry g))
    (hg_cont : ∀ ω, ContinuousOn (fun s ↦ g s ω) (Icc a b))
    (hg_mem : ∀ s ∈ Icc a b, MemLp (g s) (ENNReal.ofReal p) P)
    {Bg : Ω → ℝ} (hBg : MemLp Bg (ENNReal.ofReal p) P)
    (hg_bd : ∀ s ∈ Icc a b, ∀ ω, ‖g s ω‖ ≤ Bg ω)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc a r))
    (hψ_bd : ∀ s ∈ Icc a r, lpNorm P p (P[g s | m]) ≤ ψ s) :
    lpNorm P p (P[fun ω ↦ ∫ s in a..r, g s ω | m]) ≤ ∫ s in a..r, ψ s := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  rcases eq_or_lt_of_le hr.1 with rfl | hlt
  · simp only [intervalIntegral.integral_same]
    have hzero : P[fun _ : Ω ↦ (0 : E) | m] = 0 := condExp_zero
    rw [hzero]
    change lpNorm P p (fun _ : Ω ↦ (0 : E)) ≤ 0
    rw [lpNorm_zero P hp_pos]
  have hlen : 0 < r - a := sub_pos.mpr hlt
  have hBg_nn : ∀ ω, 0 ≤ Bg ω := fun ω ↦ (norm_nonneg (g a ω)).trans (hg_bd a ⟨le_rfl, hab⟩ ω)
  let rPt : ℕ → ℕ → ℝ := fun N k ↦ a + (k : ℝ) * ((r - a) / (N + 1 : ℝ))
  have hrPt_ar : ∀ N, ∀ k ∈ Finset.range (N + 1), rPt N k ∈ Icc a r := fun N k hk ↦ by
    have hk_le : (k : ℝ) ≤ N + 1 := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) (by positivity)), ?_⟩
    have hmul : (k : ℝ) * ((r - a) / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * ((r - a) / (N + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_le (by positivity)
    have htop : (N + 1 : ℝ) * ((r - a) / (N + 1 : ℝ)) = r - a := by field_simp
    linarith
  have hrPt_ab : ∀ N, ∀ k ∈ Finset.range (N + 1), rPt N k ∈ Icc a b := fun N k hk ↦
    ⟨(hrPt_ar N k hk).1, (hrPt_ar N k hk).2.trans hr.2⟩
  let S : ℕ → Ω → E := fun N ω ↦
    ((r - a) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1), g (rPt N k) ω
  let Z : Ω → E := fun ω ↦ ∫ s in a..r, g s ω
  obtain ⟨hZ_mem, _⟩ := memLp_and_lpNorm_intervalIntegral_le hab hr hp hg_unc hg_cont hg_mem hBg
    hg_bd
  have hS_mem : ∀ N, MemLp (S N) (ENNReal.ofReal p) P := fun N ↦
    (memLp_finset_sum_fun (Finset.range (N + 1)) (fun k ω ↦ g (rPt N k) ω)
      fun k hk ↦ hg_mem _ (hrPt_ab N k hk)).const_smul _
  have hS_bd : ∀ N ω, ‖S N ω‖ ≤ (r - a) * Bg ω := fun N ω ↦ by
    dsimp [S]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (r - a) / (N + 1 : ℝ) * ‖∑ k ∈ Finset.range (N + 1), g (rPt N k) ω‖
        ≤ (r - a) / (N + 1 : ℝ) * ∑ k ∈ Finset.range (N + 1), ‖g (rPt N k) ω‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (r - a) / (N + 1 : ℝ) * ∑ _k ∈ Finset.range (N + 1), Bg ω :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k hk ↦ hg_bd _ (hrPt_ab N k hk) ω) (by positivity)
      _ = (r - a) * Bg ω := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hZ_bd : ∀ ω, ‖Z ω‖ ≤ (r - a) * Bg ω := fun ω ↦ by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm hlt.le (f := fun s ↦ g s ω)
      (μ := volume)
    have hgi : IntervalIntegrable (fun s ↦ g s ω) volume a r :=
      ((hg_cont ω).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hlt.le
    have hle : ∫ s in a..r, ‖g s ω‖ ≤ ∫ _ in a..r, Bg ω :=
      intervalIntegral.integral_mono_on hlt.le hgi.norm (intervalIntegrable_const (μ := volume))
        fun s hs ↦ hg_bd s ⟨hs.1, hs.2.trans hr.2⟩ ω
    simpa [Z, intervalIntegral.integral_const, smul_eq_mul] using hnorm.trans hle
  have hSZ_tend : Tendsto (fun N ↦ lpNorm P p (fun ω ↦ Z ω - S N ω)) atTop (𝓝 0) := by
    have hdom_mem : MemLp (fun ω ↦ 2 * ((r - a) * Bg ω)) (ENNReal.ofReal p) P :=
      (hBg.const_mul (r - a)).const_mul 2
    have hdom_int : Integrable (fun ω ↦ (2 * ((r - a) * Bg ω)) ^ p) P := by
      have hi : Integrable (fun ω ↦ ‖2 * ((r - a) * Bg ω)‖ ^ p) P := by
        simpa [ENNReal.toReal_ofReal hp_pos.le] using
          hdom_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
      exact hi.congr (ae_of_all P fun ω ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (mul_nonneg hlen.le (hBg_nn ω)))])
    have hint_lim : Tendsto (fun N ↦ ∫ ω, ‖Z ω - S N ω‖ ^ p ∂P) atTop
        (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ (2 * ((r - a) * Bg ω)) ^ p)
        (fun N ↦ (((hZ_mem.sub (hS_mem N)).aestronglyMeasurable.norm).aemeasurable.pow_const
          p).aestronglyMeasurable) hdom_int
        (fun N ↦ ae_of_all P fun ω ↦ ?_) (ae_of_all P fun ω ↦ ?_)
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
        calc ‖Z ω - S N ω‖ ≤ ‖Z ω‖ + ‖S N ω‖ := norm_sub_le _ _
          _ ≤ 2 * ((r - a) * Bg ω) := by linarith [hZ_bd ω, hS_bd N ω]
      · have hc_ar : ContinuousOn (fun s ↦ g s ω) (Icc a r) :=
          (hg_cont ω).mono (Icc_subset_Icc_right hr.2)
        have hS_lim := tendsto_riemannSum_integral hlt hc_ar
        have hdiff_lim : Tendsto (fun N ↦ ‖Z ω - S N ω‖) atTop (𝓝 0) := by
          simpa [Z, S, rPt] using ((tendsto_const_nhds (x := Z ω)).sub hS_lim).norm
        simpa [Real.zero_rpow hp_pos.ne'] using hdiff_lim.rpow_const (Or.inr hp_pos.le)
    simp only [integral_zero] at hint_lim
    have h1p : p⁻¹ ≠ 0 := inv_ne_zero hp_pos.ne'
    have h1p_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr hp_pos.le
    simpa [lpNorm_def, one_div, Real.zero_rpow h1p] using hint_lim.rpow_const (Or.inr h1p_nn)
  have hS_ce_le : ∀ N, lpNorm P p (P[S N | m]) ≤
      ((r - a) / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1), ψ (rPt N k) := fun N ↦ by
    let cN : ℝ := (r - a) / (N + 1 : ℝ)
    have hcN : 0 ≤ cN := by dsimp [cN]; positivity
    have hsm := condExp_smul (μ := P) (m₀ := m₀) cN
      (fun ω ↦ ∑ k ∈ Finset.range (N + 1), g (rPt N k) ω) m
    have hsum_ce := condExp_finset_sum (m := m) (P := P) (Finset.range (N + 1))
      (fun k ω ↦ g (rPt N k) ω)
      fun k hk ↦ (hg_mem _ (hrPt_ab N k hk)).integrable hp_enn
    have hae : P[S N | m] =ᵐ[P]
        fun ω ↦ cN • ∑ k ∈ Finset.range (N + 1), P[g (rPt N k) | m] ω := by
      filter_upwards [hsm, hsum_ce] with ω h1 h2
      change P[cN • fun ω' ↦ ∑ k ∈ Finset.range (N + 1), g (rPt N k) ω' | m] ω = _
      rw [h1, Pi.smul_apply, h2]
    rw [lpNorm_congr_ae p hae, lpNorm_smul P hp_pos, abs_of_nonneg hcN]
    have hsum_le := lpNorm_sum_le hp (Finset.range (N + 1))
      (fun k ω ↦ P[g (rPt N k) | m] ω)
      fun k hk ↦ (hg_mem _ (hrPt_ab N k hk)).condExp hp_enn
    have hbd_sum : ∑ k ∈ Finset.range (N + 1), lpNorm P p (P[g (rPt N k) | m]) ≤
        ∑ k ∈ Finset.range (N + 1), ψ (rPt N k) :=
      Finset.sum_le_sum fun k hk ↦ hψ_bd _ (hrPt_ar N k hk)
    exact mul_le_mul_of_nonneg_left (hsum_le.trans hbd_sum) hcN
  have hZ_le_N : ∀ N, lpNorm P p (P[Z | m]) ≤
      lpNorm P p (fun ω ↦ Z ω - S N ω) +
        ((r - a) / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1), ψ (rPt N k) := fun N ↦ by
    let diffN : Ω → E := fun ω ↦ Z ω - S N ω
    have hdiff_mem : MemLp diffN (ENNReal.ofReal p) P := hZ_mem.sub (hS_mem N)
    have hZ_eq : P[Z | m] =ᵐ[P] fun ω ↦ P[diffN | m] ω + P[S N | m] ω := by
      have hadd := condExp_add (hdiff_mem.integrable hp_enn) ((hS_mem N).integrable hp_enn) m
      have hz_id : Z = diffN + S N := funext fun ω ↦ by simp [diffN]
      conv_lhs => rw [hz_id]
      exact hadd
    have hdiff_ce : MemLp (P[diffN | m]) (ENNReal.ofReal p) P := hdiff_mem.condExp hp_enn
    have hS_ce : MemLp (P[S N | m]) (ENNReal.ofReal p) P := (hS_mem N).condExp hp_enn
    calc lpNorm P p (P[Z | m])
        = lpNorm P p (fun ω ↦ P[diffN | m] ω + P[S N | m] ω) := lpNorm_congr_ae p hZ_eq
      _ ≤ lpNorm P p (P[diffN | m]) + lpNorm P p (P[S N | m]) := lpNorm_add_le hp hdiff_ce hS_ce
      _ ≤ lpNorm P p (fun ω ↦ Z ω - S N ω) +
            ((r - a) / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1), ψ (rPt N k) :=
          add_le_add (lpNorm_condExp_le hm hp hdiff_mem) (hS_ce_le N)
  have hR_tend : Tendsto
      (fun N ↦ lpNorm P p (fun ω ↦ Z ω - S N ω) +
        ((r - a) / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1), ψ (rPt N k))
      atTop (𝓝 (∫ s in a..r, ψ s)) := by
    have hriem := tendsto_riemannSum_integral hlt hψ_cont
    simpa [rPt, smul_eq_mul] using hSZ_tend.add hriem
  exact ge_of_tendsto hR_tend (Eventually.of_forall hZ_le_N)

/-- Double-integral rewrite `∫ r₁ in a..b, ∫ r₂ in a..r₁, g r₂ = ∫ s in a..b, (b - s) • g s`. -/
lemma iterated2_eq_weighted_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) :
    (∫ r₁ in a..b, ∫ r₂ in a..r₁, g r₂) = ∫ s in a..b, (b - s) • g s := by
  rw [intervalIntegral_iterated_eq_sub hab hg]
  have hhi : IntervalIntegrable (fun s ↦ (b - a) • g s) volume a b :=
    (hg.const_smul (b - a)).intervalIntegrable_of_Icc hab
  have hsi : IntervalIntegrable (fun s ↦ (s - a) • g s) volume a b :=
    ((continuousOn_id.sub continuousOn_const).smul hg).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub hhi hsi]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← sub_smul]; congr 1; ring

/-- Triple-integral rewrite
`∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g r₃ = ∫ s in a..b, (1/2 * (b - s)^2) • g s`. -/
lemma iterated3_eq_weighted_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) :
    (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g r₃) =
      ∫ s in a..b, ((1 / 2 : ℝ) * (b - s) ^ 2) • g s := by
  let gExt : ℝ → E := fun r ↦ g (projIcc a b hab r)
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (projIcc a b hab r).2
  have hgExt_eq : EqOn gExt g (Icc a b) := fun r hr ↦ by simp [gExt, projIcc_of_mem hab hr]
  have hL : (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g r₃) =
      ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, gExt r₃ := by
    refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
    rw [uIcc_of_le hab] at hr₁
    refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
    rw [uIcc_of_le hr₁.1] at hr₂
    refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
    rw [uIcc_of_le hr₂.1] at hr₃
    exact (hgExt_eq ⟨hr₃.1, (hr₃.2.trans hr₂.2).trans hr₁.2⟩).symm
  have hR : ∫ s in a..b, ((1 / 2 : ℝ) * (b - s) ^ 2) • g s =
      ∫ s in a..b, ((1 / 2 : ℝ) * (b - s) ^ 2) • gExt s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    rw [hgExt_eq hs]
  let G₁ : ℝ → E := fun r₁ ↦ ∫ r₂ in a..r₁, gExt r₂
  let G₂ : ℝ → E := fun r₁ ↦ ∫ r₂ in a..r₁, G₁ r₂
  let G₃ : ℝ → E := fun r₁ ↦ ∫ s in a..r₁, ((1 / 2 : ℝ) * (b - s) ^ 2) • gExt s
  have hG₁_c : Continuous G₁ := continuous_iterated_one hgExt_cont a
  have hG₂_c : Continuous G₂ := continuous_iterated_one hG₁_c a
  have hG₁_d : ∀ x, HasDerivAt G₁ (gExt x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable _ _)
      (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt
  have hG₂_d : ∀ x, HasDerivAt G₂ (G₁ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hG₁_c.intervalIntegrable _ _)
      (hG₁_c.stronglyMeasurableAtFilter _ _) hG₁_c.continuousAt
  have hG₃_d : ∀ x, HasDerivAt G₃ (((1 / 2 : ℝ) * (b - x) ^ 2) • gExt x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      ((((continuous_const.sub continuous_id).pow 2).const_mul (1 / 2 : ℝ) |>.smul
        hgExt_cont).intervalIntegrable _ _)
      ((((continuous_const.sub continuous_id).pow 2).const_mul (1 / 2 : ℝ) |>.smul
        hgExt_cont).stronglyMeasurableAtFilter _ _)
      (((continuous_const.sub continuous_id).pow 2).const_mul (1 / 2 : ℝ) |>.smul
        hgExt_cont).continuousAt
  let F : ℝ → E := fun x ↦ (b - x) • G₂ x + ((1 / 2 : ℝ) * (b - x) ^ 2) • G₁ x - G₃ x
  have hF_d : ∀ x ∈ uIcc a b, HasDerivAt F (-G₂ x) x := fun x _ ↦ by
    have hb_d : HasDerivAt (fun z ↦ b - z) (-1) x :=
      (hasDerivAt_id x).const_sub b
    have hb2_d : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (b - z) ^ 2) (-(b - x)) x := by
      convert (hb_d.pow 2).const_mul (1 / 2 : ℝ) using 1
      ring
    have h1 := hb_d.smul (hG₂_d x)
    have h2 := hb2_d.smul (hG₁_d x)
    have h3 := hG₃_d x
    convert (h1.add h2).sub h3 using 1
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d
    (hG₂_c.neg.intervalIntegrable a b)
  rw [intervalIntegral.integral_neg] at hftc
  have hFa : F a = 0 := by simp [F, G₁, G₂, G₃]
  have hFb : F b = -G₃ b := by simp [F]
  rw [hFb, hFa, sub_zero, neg_inj] at hftc
  have hFub : (∫ r₁ in a..b, G₂ r₁) = G₃ b := hftc
  rw [hL, hR]
  exact hFub

/-- Iterated double-integral `L_p` bound. -/
lemma memLp_and_lpNorm_iterated2_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b p : ℝ} (hab : a ≤ b) (hp : 1 ≤ p)
    {g : ℝ → Ω → E} (hg_unc : StronglyMeasurable (Function.uncurry g))
    (hg_cont : ∀ ω, ContinuousOn (fun s ↦ g s ω) (Icc a b))
    (hg_mem : ∀ s ∈ Icc a b, MemLp (g s) (ENNReal.ofReal p) P)
    {Bg : Ω → ℝ} (hBg : MemLp Bg (ENNReal.ofReal p) P)
    (hg_bd : ∀ s ∈ Icc a b, ∀ ω, ‖g s ω‖ ≤ Bg ω) :
    MemLp (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, g r₂ ω) (ENNReal.ofReal p) P ∧
    lpNorm P p (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, g r₂ ω) ≤
      ∫ r₁ in a..b, ∫ r₂ in a..r₁, lpNorm P p (g r₂) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let k : ℝ → Ω → E := fun s ω ↦ (b - s) • g s ω
  have hk_unc : StronglyMeasurable (Function.uncurry k) :=
    ((continuous_const.sub continuous_id).stronglyMeasurable.comp_measurable measurable_fst).smul
      hg_unc
  have hk_cont : ∀ ω, ContinuousOn (fun s ↦ k s ω) (Icc a b) := fun ω ↦
    (continuousOn_const.sub continuousOn_id).smul (hg_cont ω)
  have hk_mem : ∀ s ∈ Icc a b, MemLp (k s) (ENNReal.ofReal p) P := fun s hs ↦
    (hg_mem s hs).const_smul (b - s)
  have hk_bd : ∀ s ∈ Icc a b, ∀ ω, ‖k s ω‖ ≤ (b - a) * Bg ω := fun s hs ω ↦ by
    dsimp [k]; rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    exact mul_le_mul (sub_le_sub_left hs.1 b) (hg_bd s hs ω) (norm_nonneg _) (sub_nonneg.mpr hab)
  obtain ⟨hIk_mem, hIk_le⟩ := memLp_and_lpNorm_intervalIntegral_le hab ⟨hab, le_rfl⟩ hp hk_unc
    hk_cont hk_mem (hBg.const_mul (b - a)) hk_bd
  have hid_ω : ∀ ω, (∫ r₁ in a..b, ∫ r₂ in a..r₁, g r₂ ω) = ∫ s in a..b, k s ω := fun ω ↦
    iterated2_eq_weighted_integral hab (hg_cont ω)
  have hlp_cont : ContinuousOn (fun s ↦ lpNorm P p (g s)) (Icc a b) :=
    continuousOn_lpNorm_of_dominated hab hp hg_cont
      (fun s hs ↦ (hg_mem s hs).aestronglyMeasurable) hBg hg_bd
  have hid_lp : (∫ r₁ in a..b, ∫ r₂ in a..r₁, lpNorm P p (g r₂)) =
      ∫ s in a..b, lpNorm P p (k s) := by
    rw [iterated2_eq_weighted_integral hab hlp_cont]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    dsimp [k]
    rw [lpNorm_smul P hp_pos (b - s) (g s), abs_of_nonneg (sub_nonneg.mpr hs.2)]
  refine ⟨hIk_mem.ae_eq (ae_of_all P fun ω ↦ (hid_ω ω).symm), ?_⟩
  rw [lpNorm_congr_ae p (ae_of_all P hid_ω), hid_lp]
  exact hIk_le

/-- Iterated triple-integral `L_p` bound. -/
lemma memLp_and_lpNorm_iterated3_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b p : ℝ} (hab : a ≤ b) (hp : 1 ≤ p)
    {g : ℝ → Ω → E} (hg_unc : StronglyMeasurable (Function.uncurry g))
    (hg_cont : ∀ ω, ContinuousOn (fun s ↦ g s ω) (Icc a b))
    (hg_mem : ∀ s ∈ Icc a b, MemLp (g s) (ENNReal.ofReal p) P)
    {Bg : Ω → ℝ} (hBg : MemLp Bg (ENNReal.ofReal p) P)
    (hg_bd : ∀ s ∈ Icc a b, ∀ ω, ‖g s ω‖ ≤ Bg ω) :
    MemLp (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g r₃ ω)
      (ENNReal.ofReal p) P ∧
    lpNorm P p (fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g r₃ ω) ≤
      ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, lpNorm P p (g r₃) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let k : ℝ → Ω → E := fun s ω ↦ ((1 / 2 : ℝ) * (b - s) ^ 2) • g s ω
  have hk_unc : StronglyMeasurable (Function.uncurry k) :=
    (((((continuous_const.sub continuous_id).pow 2).const_mul (1 / 2 : ℝ)).stronglyMeasurable
      ).comp_measurable measurable_fst).smul hg_unc
  have hk_cont : ∀ ω, ContinuousOn (fun s ↦ k s ω) (Icc a b) := fun ω ↦
    (((continuousOn_const.sub continuousOn_id).pow 2).const_mul (1 / 2 : ℝ)).smul (hg_cont ω)
  have hk_mem : ∀ s ∈ Icc a b, MemLp (k s) (ENNReal.ofReal p) P := fun s hs ↦
    (hg_mem s hs).const_smul _
  have hk_bd : ∀ s ∈ Icc a b, ∀ ω, ‖k s ω‖ ≤ ((1 / 2 : ℝ) * (b - a) ^ 2) * Bg ω :=
    fun s hs ω ↦ by
      dsimp [k]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsq : (b - s) ^ 2 ≤ (b - a) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (sub_le_sub_left hs.1 b) 2
      have hle : (1 / 2 : ℝ) * (b - s) ^ 2 ≤ (1 / 2 : ℝ) * (b - a) ^ 2 := by linarith
      exact mul_le_mul hle (hg_bd s hs ω) (norm_nonneg _) (by positivity)
  obtain ⟨hIk_mem, hIk_le⟩ := memLp_and_lpNorm_intervalIntegral_le hab ⟨hab, le_rfl⟩ hp hk_unc
    hk_cont hk_mem (hBg.const_mul ((1 / 2 : ℝ) * (b - a) ^ 2)) hk_bd
  have hid_ω : ∀ ω, (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g r₃ ω) =
      ∫ s in a..b, k s ω := fun ω ↦ iterated3_eq_weighted_integral hab (hg_cont ω)
  have hlp_cont : ContinuousOn (fun s ↦ lpNorm P p (g s)) (Icc a b) :=
    continuousOn_lpNorm_of_dominated hab hp hg_cont
      (fun s hs ↦ (hg_mem s hs).aestronglyMeasurable) hBg hg_bd
  have hid_lp : (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, lpNorm P p (g r₃)) =
      ∫ s in a..b, lpNorm P p (k s) := by
    rw [iterated3_eq_weighted_integral hab hlp_cont]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [k]
    rw [lpNorm_smul P hp_pos ((1 / 2 : ℝ) * (b - s) ^ 2) (g s),
      abs_of_nonneg (by positivity)]
  refine ⟨hIk_mem.ae_eq (ae_of_all P fun ω ↦ (hid_ω ω).symm), ?_⟩
  rw [lpNorm_congr_ae p (ae_of_all P hid_ω), hid_lp]
  exact hIk_le

end MeanZeroCondExpAndIntegral

section InsideMeanEstimate

private lemma continuousOn_lpNorm_condExp {Ω E : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {a b p : ℝ} (hab : a ≤ b)
    (hp : 1 ≤ p) {z : ℝ → Ω → E}
    (hz_cont : ∀ ω, ContinuousOn (fun s ↦ z s ω) (Icc a b))
    (hz_mem : ∀ s ∈ Icc a b, MemLp (z s) (ENNReal.ofReal p) P)
    {Bz : Ω → ℝ} (hBz : MemLp Bz (ENNReal.ofReal p) P)
    (hz_bd : ∀ s ∈ Icc a b, ∀ ω, ‖z s ω‖ ≤ Bz ω) :
    ContinuousOn (fun r ↦ lpNorm P p (P[z r | m])) (Icc a b) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hBz_nn : ∀ ω, 0 ≤ Bz ω := fun ω ↦ (norm_nonneg (z a ω)).trans (hz_bd a ⟨le_rfl, hab⟩ ω)
  have hBz2_int : Integrable (fun ω ↦ (2 * Bz ω) ^ p) P := by
    have hi : Integrable (fun ω ↦ ‖2 * Bz ω‖ ^ p) P := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using
        (hBz.const_mul 2).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    exact hi.congr (ae_of_all P fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (hBz_nn ω))])
  intro r hr
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hz_uc : ∀ ω, Tendsto (fun s ↦ ‖z s ω - z r ω‖ ^ p) (𝓝[Icc a b] r) (𝓝 0) := fun ω ↦ by
    have hc : ContinuousWithinAt (fun s ↦ z s ω - z r ω) (Icc a b) r :=
      (hz_cont ω r hr).sub continuousWithinAt_const
    have hnorm : ContinuousWithinAt (fun s ↦ ‖z s ω - z r ω‖) (Icc a b) r := hc.norm
    have hrpow : ContinuousWithinAt (fun s ↦ ‖z s ω - z r ω‖ ^ p) (Icc a b) r :=
      hnorm.rpow_const (Or.inr hp_pos.le)
    simpa [ContinuousWithinAt, sub_self, norm_zero, Real.zero_rpow hp_pos.ne'] using hrpow
  have hdiff_tend : Tendsto (fun s ↦ lpNorm P p (fun ω ↦ z s ω - z r ω))
      (𝓝[Icc a b] r) (𝓝 0) := by
    have hint_t : Tendsto (fun s ↦ ∫ ω, ‖z s ω - z r ω‖ ^ p ∂P)
        (𝓝[Icc a b] r) (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
      tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (2 * Bz ω) ^ p)
        (eventually_nhdsWithin_of_forall fun s hs ↦
          ((((hz_mem s hs).sub (hz_mem r hr)).aestronglyMeasurable.norm).aemeasurable.pow_const
            p).aestronglyMeasurable)
        (eventually_nhdsWithin_of_forall fun s hs ↦ ae_of_all P fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
          calc ‖z s ω - z r ω‖ ≤ ‖z s ω‖ + ‖z r ω‖ := norm_sub_le _ _
            _ ≤ 2 * Bz ω := by linarith [hz_bd s hs ω, hz_bd r hr ω])
        hBz2_int (ae_of_all P hz_uc)
    simp only [integral_zero] at hint_t
    have h1p : p⁻¹ ≠ 0 := inv_ne_zero hp_pos.ne'
    have h1p_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr hp_pos.le
    simpa [lpNorm_def, one_div, Real.zero_rpow h1p] using hint_t.rpow_const (Or.inr h1p_nn)
  rw [Metric.tendsto_nhdsWithin_nhds] at hdiff_tend
  obtain ⟨δ, hδ_pos, hδ⟩ := hdiff_tend ε hε
  refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
  have hd_lt : lpNorm P p (fun ω ↦ z s ω - z r ω) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (lpNorm_nonneg P p _)] using hδ hs hdist
  have h1 : lpNorm P p (P[z s | m]) ≤
      lpNorm P p (P[z r | m]) + lpNorm P p (fun ω ↦ z s ω - z r ω) := by
    have hae : P[z s | m] =ᵐ[P] fun ω ↦ P[z r | m] ω + P[fun ω' ↦ z s ω' - z r ω' | m] ω := by
      have hadd := condExp_add ((hz_mem r hr).integrable hp_enn)
        (((hz_mem s hs).sub (hz_mem r hr)).integrable hp_enn) m
      have hid : z s = z r + fun ω ↦ z s ω - z r ω := funext fun ω ↦ by simp
      conv_lhs => rw [hid]
      exact hadd
    have hce1 : MemLp (P[z r | m]) (ENNReal.ofReal p) P := (hz_mem r hr).condExp hp_enn
    have hce2 : MemLp (P[fun ω' ↦ z s ω' - z r ω' | m]) (ENNReal.ofReal p) P :=
      ((hz_mem s hs).sub (hz_mem r hr)).condExp hp_enn
    exact (lpNorm_congr_ae p hae).trans_le
      ((lpNorm_add_le hp hce1 hce2).trans
        (add_le_add le_rfl (lpNorm_condExp_le hm hp ((hz_mem s hs).sub (hz_mem r hr)))))
  have h2 : lpNorm P p (P[z r | m]) ≤
      lpNorm P p (P[z s | m]) + lpNorm P p (fun ω ↦ z s ω - z r ω) := by
    have hae : P[z r | m] =ᵐ[P] fun ω ↦ P[z s | m] ω + P[fun ω' ↦ z r ω' - z s ω' | m] ω := by
      have hadd := condExp_add ((hz_mem s hs).integrable hp_enn)
        (((hz_mem r hr).sub (hz_mem s hs)).integrable hp_enn) m
      have hid : z r = z s + fun ω ↦ z r ω - z s ω := funext fun ω ↦ by simp
      conv_lhs => rw [hid]
      exact hadd
    have hce1 : MemLp (P[z s | m]) (ENNReal.ofReal p) P := (hz_mem s hs).condExp hp_enn
    have hce2 : MemLp (P[fun ω' ↦ z r ω' - z s ω' | m]) (ENNReal.ofReal p) P :=
      ((hz_mem r hr).sub (hz_mem s hs)).condExp hp_enn
    have hce : lpNorm P p (P[fun ω' ↦ z r ω' - z s ω' | m]) ≤
        lpNorm P p (fun ω ↦ z s ω - z r ω) := by
      have h1 := lpNorm_condExp_le hm hp ((hz_mem r hr).sub (hz_mem s hs))
      have hsymm : lpNorm P p (fun ω ↦ z r ω - z s ω) =
          lpNorm P p (fun ω ↦ z s ω - z r ω) := by
        rw [← lpNorm_neg]
        exact lpNorm_congr_ae p (ae_of_all P fun ω ↦ by simp)
      exact h1.trans_eq hsymm
    exact (lpNorm_congr_ae p hae).trans_le
      ((lpNorm_add_le hp hce1 hce2).trans (add_le_add le_rfl hce))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma condExp_zg_intervalIntegral_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u : ℝ} {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℕ}
    (hp : p = 2 ∨ p = 4 ∨ p = 8) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ)
    {B : Ω → ℝ} (hB_mem : MemLp B (ENNReal.ofReal p) P)
    (hB_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω,
      ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ ≤ B ω ∧
      ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ ≤ B ω)
    (hzx_Bound : ∀ r ∈ Icc (t n) (t (n + 1)),
      lpNorm P p (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
        constC3 d p γ u M (stepSize t n) * √(d : ℝ) * √(stepSize t n) * (r - t n))
    {r : ℝ} (hr : r ∈ Icc (t n) (t (n + 1))) :
    let zg : ℝ → Ω → Euc d := fun s ω ↦
      gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
        gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s))
    MemLp (fun ω ↦ ∫ s in (t n)..r, zg s ω) (ENNReal.ofReal p) P ∧
    lpNorm P p (P[fun ω ↦ ∫ s in (t n)..r, zg s ω | ℱ (t n).toNNReal]) ≤
      (1 / 2) * (M * constC3 d p γ u M (stepSize t n) * √(d : ℝ) * √(stepSize t n)) *
        (r - t n) ^ 2 := by
  have hP := hW.isProbabilityMeasure
  have hM : 0 ≤ M := hf.hM
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp_ge
  have hab : t n ≤ t (n + 1) := ht.le_succ n
  have hmn : ℱ (t n).toNNReal ≤ mΩ := ℱ.le (t n).toNNReal
  let h_n := stepSize t n
  let zg : ℝ → Ω → Euc d := fun s ω ↦
    gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
      gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s))
  have hzg_unc : StronglyMeasurable (Function.uncurry zg) := by
    have hu_uldX := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uncurry_uldFlow hW hf γ u hz₀)
    have hu_arcX := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uncurry_arcFlow hW hf γ u ht hz₀ n)
    exact (hf.lipschitzWith_gradient.continuous.comp_stronglyMeasurable hu_arcX).sub
      (hf.lipschitzWith_gradient.continuous.comp_stronglyMeasurable hu_uldX)
  have hzg_cont : ∀ ω, ContinuousOn (fun s ↦ zg s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    ((hf.lipschitzWith_gradient.continuous.comp
      (continuous_arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).sub
      (hf.lipschitzWith_gradient.continuous.comp
        ((continuous_uldX hf γ u (hW.continuous_path ω) (z₀ ω)).comp
          (continuous_const.max continuous_id)))).continuousOn
  have hzg_bd : ∀ s ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zg s ω‖ ≤ 2 * M * B ω := fun s hs ω ↦ by
    have ⟨h1, h2⟩ := hB_bd s hs ω
    dsimp [zg]
    rw [max_eq_right ((ht.nonneg n).trans hs.1)]
    calc ‖gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
            gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s)‖
        ≤ M * ‖arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s -
            uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s‖ := hf.norm_gradient_sub_le _ _
      _ ≤ M * (2 * B ω) := mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans
            ((add_le_add (norm_fst_le_vec2 _) (norm_fst_le_vec2 _)).trans (by linarith))) hM
      _ = 2 * M * B ω := by ring
  have hzg_mem : ∀ s ∈ Icc (t n) (t (n + 1)), MemLp (zg s) (ENNReal.ofReal p) P := fun s hs ↦
    (hB_mem.const_mul (2 * M)).mono'
      (hzg_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzg_bd s hs ω)
  obtain ⟨hIg_mem, _⟩ := memLp_and_lpNorm_intervalIntegral_le hab hr hp_ge hzg_unc hzg_cont
    hzg_mem (hB_mem.const_mul (2 * M)) hzg_bd
  refine ⟨hIg_mem, ?_⟩
  let Cg_coef : ℝ := M * constC3 d p γ u M h_n * √(d : ℝ) * √h_n
  have h2 := lpNorm_condExp_intervalIntegral_le hmn hab hr hp_ge hzg_unc hzg_cont hzg_mem
    (hB_mem.const_mul (2 * M)) hzg_bd
    (ψ := fun s ↦ Cg_coef * (s - t n))
    (((continuous_id.sub continuous_const).const_mul Cg_coef).continuousOn)
    (fun s hs ↦ by
      have hs_ab : s ∈ Icc (t n) (t (n + 1)) := ⟨hs.1, hs.2.trans hr.2⟩
      have hce_le := lpNorm_condExp_le hmn hp_ge (hzg_mem s hs_ab)
      let zx_s : Ω → Euc d := fun ω ↦
        uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s - arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s
      have hzx_m : MemLp zx_s (ENNReal.ofReal p) P :=
        (memLp_uldX_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
          ⟨(ht.nonneg n).trans hs_ab.1, hs_ab.2⟩ hz₀_mem).sub
          (memLp_arcX hW hf γ u ht hz₀ hp_ge hz₀_mem n s)
      have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      have hYi : Integrable (fun ω ↦ ‖M • zx_s ω‖ ^ (p : ℝ)) P := by
        simpa [ENNReal.toReal_ofReal hp_pos.le] using
          (hzx_m.const_smul M).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
      have hlip_le : lpNorm P p (zg s) ≤ M * lpNorm P p zx_s := by
        have hle := lpNorm_le_of_norm_le_ae hp_pos (Y := fun ω ↦ M • zx_s ω)
          (ae_of_all P fun ω ↦ by
            dsimp [zg, zx_s]
            rw [max_eq_right ((ht.nonneg n).trans hs_ab.1), norm_smul, Real.norm_of_nonneg hM,
              norm_sub_rev]
            exact hf.norm_gradient_sub_le _ _)
          hYi (hzg_mem s hs_ab).aestronglyMeasurable
        rwa [lpNorm_smul P hp_pos, abs_of_nonneg hM] at hle
      have hbx := hzx_Bound s hs_ab
      calc lpNorm P p (P[zg s | ℱ (t n).toNNReal])
          ≤ M * (constC3 d p γ u M h_n * √(d : ℝ) * √h_n * (s - t n)) :=
            hce_le.trans (hlip_le.trans (mul_le_mul_of_nonneg_left hbx hM))
        _ = Cg_coef * (s - t n) := by dsimp [Cg_coef]; ring)
  rw [intervalIntegral.integral_const_mul, integral_sub_const_one] at h2
  exact h2.trans_eq (by dsimp [Cg_coef, h_n]; ring)

private lemma zv_eq_split {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    (z₀ : Ω → Euc2 d) (n : ℕ) {r : ℝ} (hr : r ∈ Icc (t n) (t (n + 1))) :
    (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 r) -
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) =
      fun ω ↦ ((-γ) • ∫ s in (t n)..r,
          (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) -
            arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s)) +
        (u • ∫ s in (t n)..r,
          (gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
            gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)))) +
        ((γ * sigmaVal γ u * (r - t n)) •
          (brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
            (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))) +
          sigmaVal γ u • shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) r) := by
  funext ω
  have hr_nn : 0 ≤ r := (ht.nonneg n).trans hr.1
  have hvsub := uldV_sub_arcV_eq_integral hf γ u ht (hW.continuous_path ω) (z₀ ω) n hr
  rw [max_eq_right hr_nn, hvsub, shiftedBrownianBridge_sub_left]
  let Hn := brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1))
  let Kn := brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))
  let Iv := ∫ s in (t n)..r,
    (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s)
  let Ig := ∫ s in (t n)..r,
    (gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
      gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)))
  have hsplit : ∫ s in (t n)..r, (arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s -
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s + sigmaVal γ u • (Hn + (6 : ℝ) • Kn)) =
      -Iv + ((r - t n) * sigmaVal γ u) • (Hn + (6 : ℝ) • Kn) := by
    have hi : IntervalIntegrable (fun s ↦
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s -
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) volume (t n) r :=
      ((continuous_arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n).sub
        (continuous_uldV hf γ u (hW.continuous_path ω) (z₀ ω))).intervalIntegrable
          (μ := volume) (t n) r
    rw [intervalIntegral.integral_add hi (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, smul_smul, ← intervalIntegral.integral_neg]
    refine congrArg (fun X ↦ X + ((r - t n) * sigmaVal γ u) • (Hn + (6 : ℝ) • Kn)) ?_
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    rw [max_eq_right ((ht.nonneg n).trans hs.1)]
    abel
  have hg_c : ∫ s in (t n)..r,
      (gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
        gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s)) = Ig := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    rw [max_eq_right ((ht.nonneg n).trans hs.1)]
  rw [hsplit, hg_c]
  dsimp only [Iv, Ig, Hn, Kn]
  module

private lemma condExp_zv_ineq {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) {t : ℕ → ℝ}
    (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℕ}
    (hp : p = 2 ∨ p = 4 ∨ p = 8) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ)
    {B : Ω → ℝ} (hB_mem : MemLp B (ENNReal.ofReal p) P)
    (hB_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω,
      ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ ≤ B ω ∧
      ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ ≤ B ω)
    (hzx_Bound : ∀ r ∈ Icc (t n) (t (n + 1)),
      lpNorm P p (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
        constC3 d p γ u M (stepSize t n) * √(d : ℝ) * √(stepSize t n) * (r - t n))
    (hHK_ce0 : P[fun ω ↦ brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
        (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1)) | ℱ (t n).toNNReal] =ᵐ[P] 0)
    (hSB_ce0 : ∀ r ∈ Icc (t n) (t (n + 1)),
      P[fun ω ↦ shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) r |
        ℱ (t n).toNNReal] =ᵐ[P] 0) :
    let zv : ℝ → Ω → Euc d := fun s ω ↦
      uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s
    let g : ℝ → ℝ := fun r ↦ lpNorm P p (P[zv r | ℱ (t n).toNNReal])
    ContinuousOn g (Icc (t n) (t (n + 1))) ∧
    ∀ r ∈ Icc (t n) (t (n + 1)),
      g r ≤ (1 / 2) * (u * M * constC3 d p γ u M (stepSize t n) * √(d : ℝ) *
          √(stepSize t n)) * (r - t n) ^ 2 +
        γ * ∫ s in (t n)..r, g s := by
  intro zv g
  have hP := hW.isProbabilityMeasure
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp_ge
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_ge
  have hab : t n ≤ t (n + 1) := ht.le_succ n
  have hmn : ℱ (t n).toNNReal ≤ mΩ := ℱ.le (t n).toNNReal
  let σ := sigmaVal γ u
  obtain ⟨hzv_unc, _⟩ := stronglyMeasurable_uncurry_uld_sub_arc hW hf γ u ht hz₀ n
  let HK : Ω → Euc d := fun ω ↦
    brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
      (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))
  have hHK_law := hasLaw_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
  have hHK_int : Integrable HK P := hHK_law.hasGaussianLaw.integrable
  let zg : ℝ → Ω → Euc d := fun s ω ↦
    gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
      gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s))
  have hzv_bd : ∀ s ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zv s ω‖ ≤ 2 * B ω := fun s hs ω ↦ by
    have ⟨h1, h2⟩ := hB_bd s hs ω
    dsimp [zv]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
    calc ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s‖
        ≤ ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) s‖ +
            ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_snd_le_vec2 _) (norm_snd_le_vec2 _))
      _ ≤ 2 * B ω := by linarith
  have hzv_cont : ∀ ω, ContinuousOn (fun s ↦ zv s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    (((continuous_uldV hf γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id)).sub
      (continuous_arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).continuousOn
  have hzv_mem : ∀ s ∈ Icc (t n) (t (n + 1)), MemLp (zv s) (ENNReal.ofReal p) P := fun s hs ↦
    (hB_mem.const_mul 2).mono'
      (hzv_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzv_bd s hs ω)
  have hg_cont : ContinuousOn g (Icc (t n) (t (n + 1))) :=
    continuousOn_lpNorm_condExp hmn hab hp_ge hzv_cont hzv_mem (hB_mem.const_mul 2) hzv_bd
  refine ⟨hg_cont, fun r hr ↦ ?_⟩
  obtain ⟨hIv_mem, _⟩ := memLp_and_lpNorm_intervalIntegral_le hab hr hp_ge hzv_unc hzv_cont
    hzv_mem (hB_mem.const_mul 2) hzv_bd
  obtain ⟨hIg_mem, h2⟩ := condExp_zg_intervalIntegral_le hW hf ht hz₀ hp hz₀_mem n hB_mem hB_bd
    hzx_Bound hr
  let SB_r : Ω → Euc d := fun ω ↦ shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) r
  have hSB_int : Integrable SB_r P := by
    have hB_l := hasLaw_brownianBridgePiecewise hW.toIsStandardBrownianVec (ht.nonneg n)
      (ht.strictMono n) hr.1 hr.2
    obtain ⟨_, _, hK_l, _⟩ := hk_st_laws_and_indep hW.toIsStandardBrownianVec (ht.nonneg n) hab
    exact hB_l.hasGaussianLaw.integrable.add
      (hK_l.hasGaussianLaw.integrable.smul (12 * ((r - t n) / (t (n + 1) - t n))))
  have hv_id : zv r = fun ω ↦ ((-γ) • ∫ s in (t n)..r, zv s ω) +
      (u • ∫ s in (t n)..r, zg s ω) + ((γ * σ * (r - t n)) • HK ω + σ • SB_r ω) :=
    zv_eq_split hW hf γ u ht z₀ n hr
  let Iv_fn : Ω → Euc d := fun ω ↦ ∫ s in (t n)..r, zv s ω
  let Ig_fn : Ω → Euc d := fun ω ↦ ∫ s in (t n)..r, zg s ω
  let U1 : Ω → Euc d := (-γ) • Iv_fn
  let U2 : Ω → Euc d := u • Ig_fn
  let U3a : Ω → Euc d := (γ * σ * (r - t n)) • HK
  let U3b : Ω → Euc d := σ • SB_r
  let U3 : Ω → Euc d := U3a + U3b
  have hU1_i : Integrable U1 P := (hIv_mem.integrable hp_enn).smul (-γ)
  have hU2_i : Integrable U2 P := (hIg_mem.integrable hp_enn).smul u
  have hU3a_i : Integrable U3a P := hHK_int.smul _
  have hU3b_i : Integrable U3b P := hSB_int.smul σ
  have hU3_i : Integrable U3 P := hU3a_i.add hU3b_i
  have hU3_ce : P[U3 | ℱ (t n).toNNReal] =ᵐ[P] 0 := by
    have ha := condExp_add hU3a_i hU3b_i (ℱ (t n).toNNReal)
    have hs1 := condExp_smul (μ := P) (m₀ := mΩ) (γ * σ * (r - t n)) HK (ℱ (t n).toNNReal)
    have hs2 := condExp_smul (μ := P) (m₀ := mΩ) σ SB_r (ℱ (t n).toNNReal)
    filter_upwards [ha, hs1, hs2, hHK_ce0, hSB_ce0 r hr] with ω h1 h2 h3 h4 h5
    change P[U3a + U3b | ℱ (t n).toNNReal] ω = 0
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, Pi.zero_apply, h5,
      Pi.zero_apply, smul_zero, smul_zero, add_zero]
  have hce_sum : P[zv r | ℱ (t n).toNNReal] =ᵐ[P]
      fun ω ↦ (-γ) • P[Iv_fn | ℱ (t n).toNNReal] ω + u • P[Ig_fn | ℱ (t n).toNNReal] ω := by
    have hid : zv r = (U1 + U2) + U3 := hv_id
    rw [hid]
    have ha1 := condExp_add (hU1_i.add hU2_i) hU3_i (ℱ (t n).toNNReal)
    have ha2 := condExp_add hU1_i hU2_i (ℱ (t n).toNNReal)
    have hs1 := condExp_smul (μ := P) (m₀ := mΩ) (-γ) Iv_fn (ℱ (t n).toNNReal)
    have hs2 := condExp_smul (μ := P) (m₀ := mΩ) u Ig_fn (ℱ (t n).toNNReal)
    filter_upwards [ha1, ha2, hs1, hs2, hU3_ce] with ω h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h5, Pi.zero_apply, add_zero, h2, Pi.add_apply, h3, h4,
      Pi.smul_apply, Pi.smul_apply]
  have hce1 : MemLp (P[Iv_fn | ℱ (t n).toNNReal]) (ENNReal.ofReal p) P := hIv_mem.condExp hp_enn
  have hce2 : MemLp (P[Ig_fn | ℱ (t n).toNNReal]) (ENNReal.ofReal p) P := hIg_mem.condExp hp_enn
  have htri : lpNorm P p (P[zv r | ℱ (t n).toNNReal]) ≤
      γ * lpNorm P p (P[Iv_fn | ℱ (t n).toNNReal]) +
        u * lpNorm P p (P[Ig_fn | ℱ (t n).toNNReal]) := by
    have hadd := lpNorm_add_le hp_ge (hce1.const_smul (-γ)) (hce2.const_smul u)
    have hs1 : lpNorm P p ((-γ) • P[Iv_fn | ℱ (t n).toNNReal]) =
        γ * lpNorm P p (P[Iv_fn | ℱ (t n).toNNReal]) := by
      have h := lpNorm_smul P hp_pos (-γ) P[Iv_fn | ℱ (t n).toNNReal]
      rwa [abs_neg, abs_of_nonneg hγ] at h
    have hs2 : lpNorm P p (u • P[Ig_fn | ℱ (t n).toNNReal]) =
        u * lpNorm P p (P[Ig_fn | ℱ (t n).toNNReal]) := by
      have h := lpNorm_smul P hp_pos u P[Ig_fn | ℱ (t n).toNNReal]
      rwa [abs_of_nonneg hu] at h
    rw [hs1, hs2] at hadd
    exact (lpNorm_congr_ae p hce_sum).trans_le hadd
  have h1 := lpNorm_condExp_intervalIntegral_le hmn hab hr hp_ge hzv_unc hzv_cont hzv_mem
    (hB_mem.const_mul 2) hzv_bd (hg_cont.mono (Icc_subset_Icc_right hr.2)) (fun _ _ ↦ le_rfl)
  have hm1 := mul_le_mul_of_nonneg_left h1 hγ
  have hm2 := mul_le_mul_of_nonneg_left h2 hu
  have hcomb : γ * lpNorm P p P[Iv_fn | ℱ (t n).toNNReal] +
      u * lpNorm P p P[Ig_fn | ℱ (t n).toNNReal] ≤
      (1 / 2) * (u * M * constC3 d p γ u M (stepSize t n) * √(d : ℝ) * √(stepSize t n)) *
        (r - t n) ^ 2 + γ * ∫ s in t n..r, g s := by
    calc γ * lpNorm P p P[Iv_fn | ℱ (t n).toNNReal] +
          u * lpNorm P p P[Ig_fn | ℱ (t n).toNNReal]
        ≤ γ * (∫ s in t n..r, g s) +
            u * ((1 / 2) * (M * constC3 d p γ u M (stepSize t n) * √(d : ℝ) *
              √(stepSize t n)) * (r - t n) ^ 2) := add_le_add hm1 hm2
      _ = (1 / 2) * (u * M * constC3 d p γ u M (stepSize t n) * √(d : ℝ) * √(stepSize t n)) *
            (r - t n) ^ 2 + γ * (∫ s in t n..r, g s) := by ring
  exact htri.trans hcomb

/-- **Conditional-mean inside estimate (`thm:inside_mean_estimate`)**: for `p ∈ {2, 4, 8}`, step
`n ≥ 0`, and `r ∈ [t_n, t_{n+1}]`,
1. `‖𝔼_n[v_r - \wv_r]‖_{L_p} ≤ constC5 d p γ u M h_n * √d * √h_n * (r - t_n)^2`,
2. `‖𝔼_n[x_r - \wx_r]‖_{L_p} ≤ (1 / 3) * constC5 d p γ u M h_n * √d * √h_n * (r - t_n)^3`. -/
theorem lpNorm_condExp_inside_estimate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) {t : ℕ → ℝ}
    (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℕ}
    (hp : p = 2 ∨ p = 4 ∨ p = 8) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) :
    let h_n := stepSize t n
    (∀ r ∈ Icc (t n) (t (n + 1)),
      lpNorm P p (P[fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r | ℱ (t n).toNNReal]) ≤
        constC5 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n) ^ 2) ∧
    (∀ r ∈ Icc (t n) (t (n + 1)),
      lpNorm P p (P[fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r | ℱ (t n).toNNReal]) ≤
        (1 / 3) * constC5 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n) ^ 3) := by
  intro h_n
  have hP := hW.isProbabilityMeasure
  have hM : 0 ≤ M := hf.hM
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_ge
  have hab : t n ≤ t (n + 1) := ht.le_succ n
  have hh_pos : 0 < h_n := ht.stepSize_pos n
  have hmn : ℱ (t n).toNNReal ≤ mΩ := ℱ.le (t n).toNNReal
  let σ := sigmaVal γ u
  obtain ⟨_, hzx_Bound, _⟩ := lpNorm_inside_estimate hW hf hγ hu ht hz₀ hp hz₀_mem n
  obtain ⟨B, hB_mem, hB_bd⟩ := exists_step_lp_envelope hW hf γ u ht hz₀ hp_ge hz₀_mem n
  obtain ⟨hzv_unc, _⟩ := stronglyMeasurable_uncurry_uld_sub_arc hW hf γ u ht hz₀ n
  obtain ⟨_, _, hHK_ce0, hSB_ce0⟩ := condExp_brownian_increments_zero hW ht n
  let HK : Ω → Euc d := fun ω ↦
    brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
      (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))
  have hHK_law := hasLaw_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
  have hHK_int : Integrable HK P := hHK_law.hasGaussianLaw.integrable
  let zv : ℝ → Ω → Euc d := fun s ω ↦
    uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s
  have hzv_eq : ∀ s ∈ Icc (t n) (t (n + 1)), ∀ ω,
      zv s ω = uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s := fun s hs ω ↦ by
    dsimp [zv]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
  have hzv_bd : ∀ s ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zv s ω‖ ≤ 2 * B ω := fun s hs ω ↦ by
    have ⟨h1, h2⟩ := hB_bd s hs ω
    rw [hzv_eq s hs ω]
    calc ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s‖
        ≤ ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) s‖ +
            ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_snd_le_vec2 _) (norm_snd_le_vec2 _))
      _ ≤ 2 * B ω := by linarith
  have hzv_cont : ∀ ω, ContinuousOn (fun s ↦ zv s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    (((continuous_uldV hf γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id)).sub
      (continuous_arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).continuousOn
  have hzv_mem : ∀ s ∈ Icc (t n) (t (n + 1)), MemLp (zv s) (ENNReal.ofReal p) P := fun s hs ↦
    (hB_mem.const_mul 2).mono'
      (hzv_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzv_bd s hs ω)
  obtain ⟨hg_cont, hg_ineq⟩ := condExp_zv_ineq hW hf hγ hu ht hz₀ hp hz₀_mem n hB_mem hB_bd
    hzx_Bound hHK_ce0 hSB_ce0
  let g : ℝ → ℝ := fun r ↦ lpNorm P p (P[zv r | ℱ (t n).toNNReal])
  let K_c3 : ℝ := u * M * constC3 d p γ u M h_n * √(d : ℝ) * √h_n
  have hKc3_nn : 0 ≤ K_c3 := by
    dsimp [K_c3]; have := constC3_nonneg d p hγ hu hM hh_pos.le; positivity
  have hg_bound : ∀ r ∈ Icc (t n) (t (n + 1)),
      g r ≤ constC5 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n) ^ 2 := by
    intro r hr
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (a := t n) (b := r)
      (c := (1 / 2) * K_c3 * (r - t n) ^ 2) (K := γ)
      (hg_cont.mono (Icc_subset_Icc_right hr.2)) hγ
      (fun s hs ↦ by
        have hs_ab : s ∈ Icc (t n) (t (n + 1)) := ⟨hs.1, hs.2.trans hr.2⟩
        have hsq : (s - t n) ^ 2 ≤ (r - t n) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr hs.1) (sub_le_sub_right hs.2 (t n)) 2
        have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / 2) * K_c3)
        linarith [hg_ineq s hs_ab])
      r ⟨hr.1, le_rfl⟩
    have hexp_le : Real.exp (γ * (r - t n)) ≤ Real.exp (γ * h_n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 (t n)) hγ)
    have hhalf : (1 / 2 : ℝ) * K_c3 * (r - t n) ^ 2 * Real.exp (γ * (r - t n)) ≤
        K_c3 * (r - t n) ^ 2 * Real.exp (γ * h_n) := by
      have h1 : (1 / 2 : ℝ) * K_c3 * (r - t n) ^ 2 ≤ K_c3 * (r - t n) ^ 2 := by nlinarith
      exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    calc g r ≤ (1 / 2) * K_c3 * (r - t n) ^ 2 * Real.exp (γ * (r - t n)) := hgr
      _ ≤ K_c3 * (r - t n) ^ 2 * Real.exp (γ * h_n) := hhalf
      _ = constC5 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n) ^ 2 := by
          simp only [K_c3, constC5_def]; ring
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hcongr : (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) = zv r :=
      funext fun ω ↦ (hzv_eq r hr ω).symm
    rw [hcongr]
    exact hg_bound r hr
  · have hx_id : (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
        arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) =
        fun ω ↦ (∫ s in (t n)..r, zv s ω) - ((r - t n) * σ) • HK ω := by
      ext ω
      have h1 := uldX_sub_eq_integral hf γ u (hW.continuous_path ω) (z₀ ω) (t n) r
      have h2 := arcX_sub_eq_integral hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n (t n) r
      have hstart : uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n) =
          arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n (t n) := (arcX_start hf γ u t _ _ n).symm
      have hsub : uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r =
          (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r - uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) -
          (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
            arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n (t n)) := by
        rw [hstart]; abel
      rw [hsub, h1, h2]
      have hi1 : IntervalIntegrable
          (fun s ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) volume (t n) r :=
        (continuous_uldV hf γ u (hW.continuous_path ω) (z₀ ω)).intervalIntegrable (μ := volume) _ _
      have hi2 : IntervalIntegrable
          (fun s ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) volume (t n) r :=
        (continuous_arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n).intervalIntegrable (μ := volume) _ _
      have heq_iv : (∫ s in (t n)..r, uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) -
          (∫ s in (t n)..r, arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) =
          ∫ s in (t n)..r, zv s ω := by
        rw [← intervalIntegral.integral_sub (f := fun s ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s)
          (g := fun s ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) hi1 hi2]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.1] at hs
        exact (hzv_eq s ⟨hs.1, hs.2.trans hr.2⟩ ω).symm
      rw [intervalIntegral.integral_add hi2 (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const, smul_smul, sub_add_eq_sub_sub]
      dsimp only [σ, HK]
      rw [heq_iv]
    obtain ⟨hIv_mem, _⟩ := memLp_and_lpNorm_intervalIntegral_le hab hr hp_ge hzv_unc hzv_cont
      hzv_mem (hB_mem.const_mul 2) hzv_bd
    have hce_eq : P[fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r | ℱ (t n).toNNReal] =ᵐ[P]
        P[fun ω ↦ ∫ s in (t n)..r, zv s ω | ℱ (t n).toNNReal] := by
      rw [hx_id]
      have hsub_ce := condExp_sub (hIv_mem.integrable hp_enn)
        (hHK_int.smul ((r - t n) * σ)) (ℱ (t n).toNNReal)
      have hsm_ce := condExp_smul (μ := P) (m₀ := mΩ) ((r - t n) * σ) HK (ℱ (t n).toNNReal)
      filter_upwards [hsub_ce, hsm_ce, hHK_ce0] with ω h1 h2 h3
      change P[(fun ω' ↦ ∫ s in (t n)..r, zv s ω') - ((r - t n) * σ) • HK |
        ℱ (t n).toNNReal] ω = _
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.zero_apply, smul_zero, sub_zero]
    rw [lpNorm_congr_ae p hce_eq]
    let C5_coef : ℝ := constC5 d p γ u M h_n * √(d : ℝ) * √h_n
    have hbd := lpNorm_condExp_intervalIntegral_le hmn hab hr hp_ge hzv_unc hzv_cont hzv_mem
      (hB_mem.const_mul 2) hzv_bd
      (ψ := fun s ↦ C5_coef * (s - t n) ^ 2)
      ((((continuous_id.sub continuous_const).pow 2).const_mul C5_coef).continuousOn)
      (fun s hs ↦ hg_bound s ⟨hs.1, hs.2.trans hr.2⟩)
    rw [intervalIntegral.integral_const_mul, integral_sub_const_two] at hbd
    exact hbd.trans_eq (by dsimp [C5_coef]; ring)

end InsideMeanEstimate

end Papers.arxiv_2101_03446
