module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Huillet, Martin Möhle, "Asymptotic
   genealogies for a class of generalized Wright-Fisher models", arXiv:2106.10939,
   https://arxiv.org/abs/2106.10939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Coalescent.DomainOfAttraction
public import Papers.arxiv_2106_10939.WeightMoments

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Beta(2 - α, α) Regime (Theorem 1(iii))

This module formalizes Schweinsberg's weight-moment method for $1 \le \alpha < 2$ with
$\mathbb{E}[X_0] < \infty$ and Theorem 1(iii) ($1 < \alpha < 2$) of Thierry Huillet and
Martin Möhle, *Asymptotic genealogies for a class of generalized Wright–Fisher models*
(`arXiv:2106.10939v2`).

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2106_10939`:

* `IsIIDPosSeq.tendsto_integral_simplicialWeight_pow_of_hasRegularTail_Ioo`,
  `IsIIDPosSeq.isEquivalent_modelPhi_one_of_hasRegularTail_Ioo`,
  `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_Ioo`,
  `IsIIDPosSeq.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_Ioo`,
  `IsIIDPosSeq.tendsto_modelPhi_div_of_hasRegularTail_Ioo`,
  `IsIIDPosSeq.tendsto_modelPhi_two_two_div_of_hasRegularTail_Ioo`,
  `IsIIDPosSeq.inContinuousDomainOfAttraction_beta_of_hasRegularTail`.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 2
  (`\label{main}`(iii), lines 433–440, 460–461) and Section 4 (lines 961–1061).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-! ### 1. Strong Law Helpers and Schweinsberg's Method (1 ≤ α < 2, Finite Mean) -/

section Schweinsberg

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma tendsto_prob_abs_partialSum_ge_zero [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (hint : Integrable (X 0) μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ μ.real {ω | ε ≤ |(N : ℝ)⁻¹ * partialSum X N ω - meanX μ X|})
      atTop (𝓝 0) := by
  have hin : TendstoInMeasure μ (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ • partialSum X N ω) atTop
      (fun _ ↦ meanX μ X) := tendstoInMeasure_of_tendsto_ae (fun N ↦
    ((hX.measurable_partialSum N).const_mul (N : ℝ)⁻¹).aestronglyMeasurable)
    ((strong_law_ae X hint (fun _ _ hne ↦ hX.iIndep.indepFun hne) hX.ident).mono fun ω hω ↦ by
      simpa only [partialSum_def, meanX_def] using hω)
  have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hin (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
  rw [ENNReal.toReal_zero] at hto
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_) hto
  simpa only [Set.mem_ofPred_eq, smul_eq_mul, edist_dist, Real.dist_eq] using
    ENNReal.ofReal_le_ofReal hω

private lemma prob_sum_Ico_one_eq [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    μ.real {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ≤ t} = μ.real {ω | partialSum X (N - 1) ω ≤ t} := by
  have hid := hX.identDistrib_sum_Ico 1 (N - 1); rw [Nat.add_sub_cancel' hN] at hid
  have hm := congrArg (fun ν : Measure ℝ ↦ ν.real (Iic t)) hid.map_eq
  rwa [Measure.real_def, Measure.map_apply (Finset.measurable_sum _ fun i _ ↦ hX.measurable i)
      measurableSet_Iic, Measure.real_def,
    Measure.map_apply (hX.measurable_partialSum (N - 1)) measurableSet_Iic] at hm

private lemma tendsto_prob_sum_Ico_one_le_one [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (hint : Integrable (X 0) μ) {lam : ℝ} (hlam : meanX μ X < lam) :
    Tendsto (fun N : ℕ ↦ μ.real {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ≤ lam * (N : ℝ)}) atTop
      (𝓝 1) := by
  have hzero : Tendsto (fun N : ℕ ↦ μ.real {ω | lam * (N : ℝ) < partialSum X (N - 1) ω})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      ((tendsto_prob_abs_partialSum_ge_zero hX hint (half_pos (sub_pos.mpr hlam))).comp
        (tendsto_sub_atTop_nat 1))
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 := lt_of_le_of_lt (mul_le_mul (by linarith : meanX μ X + (lam - meanX μ X) / 2 ≤ lam)
      (Nat.cast_le.mpr (Nat.sub_le N 1)) (Nat.cast_nonneg _) (by linarith [hX.meanX_pos hint])) hω
    have h2 : meanX μ X + (lam - meanX μ X) / 2 <
        ((N - 1 : ℕ) : ℝ)⁻¹ * partialSum X (N - 1) ω := by rwa [← div_eq_inv_mul, lt_div_iff₀ hN1]
    exact le_trans (by linarith) (le_abs_self _)
  refine (by simpa using tendsto_const_nhds.sub hzero : Tendsto
    (fun N : ℕ ↦ 1 - μ.real {ω | lam * (N : ℝ) < partialSum X (N - 1) ω}) atTop (𝓝 1)).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  dsimp only; rw [prob_sum_Ico_one_eq hX hN, show {ω | partialSum X (N - 1) ω ≤ lam * (N : ℝ)} =
    {ω | lam * (N : ℝ) < partialSum X (N - 1) ω}ᶜ by ext ω; simp,
    measureReal_compl (measurableSet_lt measurable_const (hX.measurable_partialSum (N - 1))),
    probReal_univ]

private lemma tendsto_prob_sum_Ico_one_le_zero [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (hint : Integrable (X 0) μ) {lam : ℝ} (hlam : lam < meanX μ X) :
    Tendsto (fun N : ℕ ↦ μ.real {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ≤ lam * (N : ℝ)}) atTop
      (𝓝 0) := by
  let ε : ℝ := (meanX μ X - lam) / 2; let lam' : ℝ := lam + ε
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (lam' / ε)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    ((tendsto_prob_abs_partialSum_ge_zero hX hint (ε := ε)
      (half_pos (sub_pos.mpr hlam))).comp (tendsto_sub_atTop_nat 1))
  filter_upwards [eventually_ge_atTop (max 2 N₀)] with N hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := (div_le_iff₀ (half_pos (sub_pos.mpr hlam) : 0 < ε)).mp
    (hN₀.trans (Nat.cast_le (α := ℝ).mpr ((le_max_right 2 N₀).trans hN)))
  dsimp only [Function.comp_apply]; rw [prob_sum_Ico_one_eq hX hN1]
  refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
  have hle : ((N - 1 : ℕ) : ℝ)⁻¹ * partialSum X (N - 1) ω ≤ lam' := by
    rw [← div_eq_inv_mul, div_le_iff₀ hNpos, Nat.cast_sub hN1, Nat.cast_one]
    dsimp [lam', ε] at h1 ⊢; linarith
  rw [abs_sub_comm]; exact le_trans (by dsimp [lam', ε] at hle ⊢; linarith) (le_abs_self _)

private lemma tendsto_rpow_mul_inv_ell_mul_geom_zero {α : ℝ} {ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hℓ : IsSlowlyVarying ℓ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ α / ℓ (N : ℝ) * q ^ N) atTop (𝓝 0) := by
  have hNℓ := tendsto_natCast_atTop_atTop.eventually
    (((hℓ.tendsto_rpow_mul_atTop hmeas zero_lt_one).eventually_gt_atTop 1).and hℓ.1)
  let m : ℕ := Nat.ceil (max 0 (α + 1))
  refine squeeze_zero' (hNℓ.mono fun N ⟨_, hℓN⟩ ↦ mul_nonneg
    (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hℓN.le) (pow_nonneg hq0 _))
    ?_ (tendsto_pow_const_mul_const_pow_of_abs_lt_one m (by rwa [abs_of_nonneg hq0]))
  filter_upwards [eventually_ge_atTop 1, hNℓ] with N hN ⟨h1N, hℓN⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [Real.rpow_one] at h1N
  have hinv_le : (ℓ (N : ℝ))⁻¹ ≤ (N : ℝ) := by rw [inv_eq_one_div, div_le_iff₀ hℓN]; linarith
  have hpow_le : (N : ℝ) ^ α * (ℓ (N : ℝ))⁻¹ ≤ (N : ℝ) ^ m :=
    (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hN0.le _)).trans <| by
      rw [← Real.rpow_add_one hN0.ne', ← Real.rpow_natCast (N : ℝ) m]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
        ((le_max_right 0 (α + 1)).trans (Nat.le_ceil _))
  rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hq0 _)

private lemma tendsto_rpow_div_ell_mul_of_isEquivalent {α C c : ℝ} {ℓ f : ℝ → ℝ}
    (hℓ : IsSlowlyVarying ℓ) (hC : 0 < C) (hc : 0 < c)
    (hf : f ~[atTop] fun x : ℝ ↦ C * (x ^ (-α) * ℓ x)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ α / ℓ (N : ℝ) * f (c * (N : ℝ)))
      atTop (𝓝 (C * c ^ (-α))) := by
  have hcn := tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hA := (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).and hℓ.1 |>.mono
    fun x ⟨hx, hℓx⟩ ↦ mul_ne_zero hC.ne'
      (mul_ne_zero (Real.rpow_pos_of_pos hx _).ne' hℓx.ne'))).mp hf
  have h1 := ((hA.comp hcn).mul ((hℓ.tendsto_div hc).comp tendsto_natCast_atTop_atTop)).mul_const
    (C * c ^ (-α))
  rw [one_mul, one_mul] at h1
  refine h1.congr' ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually hℓ.1)
    |>.and (hcn.eventually hℓ.1) |>.mono fun N ⟨⟨hN, hℓN⟩, hℓcN⟩ ↦ ?_)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; dsimp only [Function.comp_apply, Pi.div_apply]
  rw [Real.mul_rpow hc.le hN0.le, Real.rpow_neg hN0.le]
  field_simp [hC.ne', hℓN.ne', hℓcN.ne', (Real.rpow_pos_of_pos hc (-α)).ne',
    (Real.rpow_pos_of_pos hN0 α).ne']

private lemma tendsto_integral_div_add_scale [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {α : ℝ} (hα : 0 ≤ α) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ) {k : ℕ} (hkα : α < (k : ℝ))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ α / ℓ (N : ℝ)) *
        ∫ ω, (X 0 ω / (X 0 ω + c * (N : ℝ))) ^ k ∂μ)
      atTop (𝓝 ((Real.Gamma (α + 1) * Real.Gamma ((k : ℝ) - α) / Real.Gamma (k : ℝ)) *
        c ^ (-α))) :=
  tendsto_rpow_div_ell_mul_of_isEquivalent (α := α)
    (C := Real.Gamma (α + 1) * Real.Gamma ((k : ℝ) - α) / Real.Gamma (k : ℝ)) ht.slowlyVarying
    (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith [hα] : 0 < α + 1))
      (Real.Gamma_pos_of_pos (sub_pos.mpr hkα))) (Real.Gamma_pos_of_pos (hα.trans_lt hkα))) hc
    (by simpa only [Real.rpow_natCast] using hX.isEquivalent_integral_div_add_rpow hα ht hkα)

private lemma alpha_mul_beta_eq_gamma {α : ℝ} (hα : 0 < α) (k : ℕ) :
    α * beta ((k : ℝ) - α) α =
      Real.Gamma (α + 1) * Real.Gamma ((k : ℝ) - α) / Real.Gamma (k : ℝ) := by
  rw [beta, show ((k : ℝ) - α) + α = (k : ℝ) by ring, Real.Gamma_add_one hα.ne']; ring

private lemma integrable_div_add_pow [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (k : ℕ) {c : ℝ} (hc : 0 < c) : Integrable (fun ω ↦ (X 0 ω / (X 0 ω + c)) ^ k) μ :=
  Integrable.of_bound (((hX.measurable 0).div
    ((hX.measurable 0).add measurable_const)).pow_const k).aestronglyMeasurable 1
    ((hX.nonneg_ae_all 0).mono fun ω hω ↦ by
      have hden : 0 < X 0 ω + c := by positivity
      rw [Real.norm_of_nonneg (pow_nonneg (div_nonneg hω hden.le) _)]
      exact pow_le_one₀ (div_nonneg hω hden.le) ((div_le_one hden).mpr (by linarith)))

private lemma integral_div_add_pow_mul_indicator [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {c : ℝ} (hc : 0 < c) {A : Set ℝ} (hA : MeasurableSet A) :
    Integrable (fun ω ↦ (X 0 ω / (X 0 ω + c)) ^ k *
      A.indicator (fun _ ↦ (1 : ℝ)) (∑ i ∈ Finset.Ico 1 N, X i ω)) μ ∧
    ∫ ω, (X 0 ω / (X 0 ω + c)) ^ k *
      A.indicator (fun _ ↦ (1 : ℝ)) (∑ i ∈ Finset.Ico 1 N, X i ω) ∂μ =
      (∫ ω, (X 0 ω / (X 0 ω + c)) ^ k ∂μ) * μ.real {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ∈ A} := by
  let S' : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Ico 1 N, X i ω
  have hS'_m : Measurable S' := Finset.measurable_sum _ fun i _ ↦ hX.measurable i
  have hind : IndepFun (X 0) S' μ := by
    simpa only [Nat.add_sub_cancel' hN] using hX.indepFun_zero_sum_Ico (N - 1)
  have hf_m : Measurable (fun x : ℝ ↦ (x / (x + c)) ^ k) :=
    (measurable_id.div (measurable_id.add measurable_const)).pow_const k
  have hg_m : Measurable (A.indicator (fun _ : ℝ ↦ (1 : ℝ))) := measurable_const.indicator hA
  have hind_fg := hind.comp hf_m hg_m
  have hint1 := integrable_div_add_pow hX k hc
  have hint2 : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (S' ω)) μ :=
    (integrable_const (1 : ℝ)).indicator (hS'_m hA)
  refine ⟨hind_fg.integrable_mul hint1 hint2, ?_⟩
  change ∫ ω, ((fun x ↦ (x / (x + c)) ^ k) ∘ X 0) ω *
      ((fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x) ∘ S') ω ∂μ = _
  rw [hind_fg.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable
    hint2.aestronglyMeasurable]
  congr 1; change ∫ ω, (S' ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (S' ⁻¹' A)
  rw [integral_indicator (hS'_m hA), setIntegral_const, smul_eq_mul, mul_one]

private lemma tendsto_integral_simplicialWeight_pow_of_integrable [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} (hα1 : 1 ≤ α) (hint : Integrable (X 0) μ)
    {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ) {k : ℕ} (hkα : α < (k : ℝ)) :
    Tendsto (fun N : ℕ ↦ (meanX μ X * (N : ℝ)) ^ α / ℓ (N : ℝ) *
        (if h : 1 ≤ N then ∫ ω, (simplicialWeight X N ⟨0, h⟩ ω) ^ k ∂μ else 0))
      atTop (𝓝 (α * beta ((k : ℝ) - α) α)) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1; have hμ_pos : 0 < meanX μ X := hX.meanX_pos hint
  let C : ℝ := α * beta ((k : ℝ) - α) α; have hC_eq := alpha_mul_beta_eq_gamma hα0 k
  have hgoal : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ α / ℓ (N : ℝ)) *
      (if h : 1 ≤ N then ∫ ω, (simplicialWeight X N ⟨0, h⟩ ω) ^ k ∂μ else 0))
      atTop (𝓝 (C * (meanX μ X) ^ (-α))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (continuousAt_const.mul (Real.continuousAt_rpow_const (meanX μ X) (-α)
        (Or.inl hμ_pos.ne')) : ContinuousAt (fun t : ℝ ↦ C * t ^ (-α)) (meanX μ X))
      (ε / 4) (by linarith)
    let lam_hi := meanX μ X + δ / 2; let lam_lo := max (meanX μ X / 2) (meanX μ X - δ / 2)
    have hlam_hi : meanX μ X < lam_hi := by dsimp [lam_hi]; linarith
    have hlam_lo0 : 0 < lam_lo := lt_max_iff.mpr (Or.inl (half_pos hμ_pos))
    have hlam_lo : lam_lo < meanX μ X := max_lt (half_lt_self hμ_pos) (by linarith)
    let a := lam_lo / 2; have ha_pos : 0 < a := half_pos hlam_lo0
    obtain ⟨N₀, q, hq0, hq1, hdec⟩ := hX.exists_prob_sum_Ico_one_le_pow ha_pos (by
      rw [hX.ennrealMean_eq_ofReal_meanX hint]
      exact (ENNReal.ofReal_lt_ofReal_iff hμ_pos).mpr ((half_lt_self hlam_lo0).trans hlam_lo))
    have hC_hi : -(ε / 4) < C * lam_hi ^ (-α) - C * (meanX μ X) ^ (-α) := by
      have h1 := (abs_lt.mp (hδ (by
        rw [Real.dist_eq, show lam_hi - meanX μ X = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
        linarith))).1
      simpa only [Pi.mul_apply] using h1
    have hC_lo : C * lam_lo ^ (-α) - C * (meanX μ X) ^ (-α) < ε / 4 := by
      have h1 := (abs_lt.mp (hδ (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlam_lo)]
        linarith [le_max_right (meanX μ X / 2) (meanX μ X - δ / 2)]))).2
      simpa only [Pi.mul_apply] using h1
    have hlim_hi : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ α / ℓ (N : ℝ)) *
        ((∫ ω, (X 0 ω / (X 0 ω + lam_hi * (N : ℝ))) ^ k ∂μ) *
          μ.real {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ≤ lam_hi * (N : ℝ)}))
        atTop (𝓝 (C * lam_hi ^ (-α))) := by
      have h := (tendsto_integral_div_add_scale hX hα0.le ht hkα (hμ_pos.trans hlam_hi)).mul
        (tendsto_prob_sum_Ico_one_le_one hX hint hlam_hi)
      rw [mul_one, ← hC_eq] at h; exact h.congr fun N ↦ mul_assoc _ _ _
    have hlim_lo : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ α / ℓ (N : ℝ)) *
        ∫ ω, (X 0 ω / (X 0 ω + lam_lo * (N : ℝ))) ^ k ∂μ) atTop (𝓝 (C * lam_lo ^ (-α))) := by
      simpa only [← hC_eq] using tendsto_integral_div_add_scale hX hα0.le ht hkα hlam_lo0
    have hlim_a := (tendsto_integral_div_add_scale hX hα0.le ht hkα ha_pos).mul
      (tendsto_prob_sum_Ico_one_le_zero hX hint hlam_lo); rw [mul_zero] at hlim_a
    have hlim_q := @tendsto_rpow_mul_inv_ell_mul_geom_zero α ℓ ht.measurable ht.slowlyVarying
      q hq0.le hq1
    obtain ⟨M, hM⟩ := eventually_atTop.mp <| (eventually_ge_atTop (max 2 (N₀ + 1))).and <|
      (tendsto_natCast_atTop_atTop.eventually ht.slowlyVarying.1).and <|
      (hlim_hi.eventually (Ioi_mem_nhds
        (by linarith : C * lam_hi ^ (-α) - ε / 4 < C * lam_hi ^ (-α)))).and <|
      (hlim_q.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).and <|
      (hlim_a.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).and <|
      (hlim_lo.eventually (Iio_mem_nhds
        (by linarith : C * lam_lo ^ (-α) < C * lam_lo ^ (-α) + ε / 4)))
    refine ⟨M, fun N hN ↦ ?_⟩
    obtain ⟨hN2, hℓN, hlow_ev, hq_ev, ha_ev, hhi_ev⟩ := hM N hN
    have hN1 : 1 ≤ N := by omega
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    let S' : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Ico 1 N, X i ω
    have hS'_m : Measurable S' := Finset.measurable_sum _ fun i _ ↦ hX.measurable i
    have hae_pos : ∀ᵐ ω ∂μ, 0 < X 0 ω ∧ ∀ i ∈ Finset.Ico 1 N, 0 ≤ X i ω :=
      hX.pos_ae.and ((eventually_all_finset (Finset.Ico 1 N)).mpr fun i _ ↦ hX.nonneg_ae_all i)
    have hS_split : ∀ ω, partialSum X N ω = X 0 ω + S' ω := fun ω ↦ by
      rw [partialSum_apply, ← Finset.sum_range_add_sum_Ico (fun i ↦ X i ω) hN1,
        Finset.sum_range_one]
    have hW_int : Integrable (fun ω ↦ (simplicialWeight X N ⟨0, hN1⟩ ω) ^ k) μ := by
      simpa only [Fin.prod_univ_one, Matrix.cons_val_zero] using
        (isExchangeableSimplexWeights_simplicialWeight hX hN1).integrable_prod_pow (j := 1)
          (fun _ ↦ ⟨0, hN1⟩) ![k]
    obtain ⟨hint_hi, h_hi⟩ := integral_div_add_pow_mul_indicator hX hN1 k
      (mul_pos (hμ_pos.trans hlam_hi) hN0) measurableSet_Iic (A := Iic (lam_hi * (N : ℝ)))
    have hlow_W : (∫ ω, (X 0 ω / (X 0 ω + lam_hi * (N : ℝ))) ^ k ∂μ) *
          μ.real {ω | S' ω ≤ lam_hi * (N : ℝ)} ≤
        ∫ ω, (simplicialWeight X N ⟨0, hN1⟩ ω) ^ k ∂μ := by
      change (∫ ω, _ ∂μ) * μ.real {ω | S' ω ∈ Iic (lam_hi * (N : ℝ))} ≤ _; rw [← h_hi]
      refine integral_mono_ae hint_hi hW_int (hae_pos.mono fun ω ⟨h0, hall⟩ ↦ ?_)
      have hS_pos : 0 < X 0 ω + S' ω := by linarith [Finset.sum_nonneg hall]
      dsimp only; rw [simplicialWeight_apply, Fin.val_mk, hS_split]
      by_cases hm : S' ω ≤ lam_hi * (N : ℝ)
      · rw [Set.indicator_of_mem hm, mul_one]
        exact pow_le_pow_left₀
          (div_nonneg h0.le (add_pos h0 (mul_pos (hμ_pos.trans hlam_hi) hN0)).le)
          (div_le_div_of_nonneg_left h0.le hS_pos (by linarith)) k
      · rw [Set.indicator_of_notMem hm, mul_zero]
        exact pow_nonneg (div_nonneg h0.le hS_pos.le) k
    have hup_W : ∫ ω, (simplicialWeight X N ⟨0, hN1⟩ ω) ^ k ∂μ ≤ q ^ N +
        (∫ ω, (X 0 ω / (X 0 ω + a * (N : ℝ))) ^ k ∂μ) * μ.real {ω | S' ω ≤ lam_lo * (N : ℝ)} +
        ∫ ω, (X 0 ω / (X 0 ω + lam_lo * (N : ℝ))) ^ k ∂μ := by
      let A₁ := Iic (a * (N : ℝ)); let A₂ := Iic (lam_lo * (N : ℝ))
      have hint_1 : Integrable (fun ω ↦ A₁.indicator (fun _ ↦ (1 : ℝ)) (S' ω)) μ :=
        (integrable_const (1 : ℝ)).indicator (hS'_m measurableSet_Iic)
      obtain ⟨hint_2, h_2⟩ := integral_div_add_pow_mul_indicator hX hN1 k
        (mul_pos ha_pos hN0) measurableSet_Iic (A := A₂)
      have hint_3 := integrable_div_add_pow hX k (mul_pos hlam_lo0 hN0)
      have hint_12 : Integrable (fun ω ↦ A₁.indicator (fun _ ↦ (1 : ℝ)) (S' ω) +
          (X 0 ω / (X 0 ω + a * (N : ℝ))) ^ k * A₂.indicator (fun _ ↦ (1 : ℝ)) (S' ω)) μ :=
        hint_1.add hint_2
      have hmono := integral_mono_ae hW_int (hint_12.add hint_3)
        (hae_pos.mono fun ω ⟨h0, hall⟩ ↦ ?_)
      · have hI1 : ∫ ω, A₁.indicator (fun _ ↦ (1 : ℝ)) (S' ω) ∂μ ≤ q ^ N := by
          change ∫ ω, (S' ⁻¹' A₁).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤ q ^ N
          rw [integral_indicator (hS'_m measurableSet_Iic), setIntegral_const, smul_eq_mul,
            mul_one]; exact hdec N (by omega)
        dsimp only [Pi.add_apply] at hmono
        rw [integral_add hint_12 hint_3, integral_add hint_1 hint_2, h_2] at hmono
        exact hmono.trans (add_le_add (add_le_add hI1 le_rfl) le_rfl)
      · have hS'_nn := Finset.sum_nonneg hall; have hS_pos : 0 < X 0 ω + S' ω := by linarith
        have hd : ∀ {d : ℝ}, 0 < d → d ≤ S' ω →
            (X 0 ω / (X 0 ω + S' ω)) ^ k ≤ (X 0 ω / (X 0 ω + d)) ^ k := fun _ hd_le ↦
          pow_le_pow_left₀ (div_nonneg h0.le hS_pos.le)
            (div_le_div_of_nonneg_left h0.le (by linarith) (by linarith)) k
        have ht2_nn : 0 ≤ (X 0 ω / (X 0 ω + a * (N : ℝ))) ^ k *
            A₂.indicator (fun _ ↦ (1 : ℝ)) (S' ω) :=
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        have ht3_nn : 0 ≤ (X 0 ω / (X 0 ω + lam_lo * (N : ℝ))) ^ k := by positivity
        dsimp only [Pi.add_apply]; rw [simplicialWeight_apply, Fin.val_mk, hS_split]
        rcases le_or_gt (S' ω) (a * (N : ℝ)) with h1 | h1
        · rw [Set.indicator_of_mem (show S' ω ∈ A₁ from h1)]
          linarith [pow_le_one₀ (n := k) (div_nonneg h0.le hS_pos.le)
            ((div_le_one hS_pos).mpr (by linarith))]
        · rw [Set.indicator_of_notMem (show S' ω ∉ A₁ from not_le.mpr h1), zero_add]
          rcases le_or_gt (S' ω) (lam_lo * (N : ℝ)) with h2 | h2
          · rw [Set.indicator_of_mem (show S' ω ∈ A₂ from h2), mul_one]
            linarith [hd (mul_pos ha_pos hN0) h1.le]
          · rw [Set.indicator_of_notMem (show S' ω ∉ A₂ from not_le.mpr h2), mul_zero, zero_add]
            exact hd (mul_pos hlam_lo0 hN0) h2.le
    have hfac_nn : 0 ≤ (N : ℝ) ^ α / ℓ (N : ℝ) := div_nonneg (Real.rpow_nonneg hN0.le _) hℓN.le
    have hlow_sc := mul_le_mul_of_nonneg_left hlow_W hfac_nn
    have hup_sc := mul_le_mul_of_nonneg_left hup_W hfac_nn
    rw [dite_eq_left hN1, Real.dist_eq, abs_lt]
    refine ⟨by linarith [hlow_ev, hlow_sc, hC_hi], ?_⟩
    rw [mul_add, mul_add, ← mul_assoc] at hup_sc; linarith [hhi_ev, hup_sc, hC_lo, hq_ev, ha_ev]
  have hmul := hgoal.const_mul ((meanX μ X) ^ α)
  rw [show (meanX μ X) ^ α * (C * (meanX μ X) ^ (-α)) = C by
    rw [mul_left_comm, ← Real.rpow_add hμ_pos, add_neg_cancel, Real.rpow_zero, mul_one]] at hmul
  refine hmul.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  dsimp only; rw [Real.mul_rpow hμ_pos.le (Nat.cast_pos.mpr hN).le]; ring

/-- Single-merger asymptotic for integrable $X_0$ when $1 \le \alpha < k$. -/
lemma isEquivalent_modelPhi_one_of_integrable [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} (hα1 : 1 ≤ α) (hint : Integrable (X 0) μ)
    {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ) {k : ℕ} (hkα : α < (k : ℝ)) :
    (fun N : ℕ ↦ modelPhi μ X N 1 ![k]) ~[atTop]
      (fun N ↦ α * beta ((k : ℝ) - α) α * (meanX μ X) ^ (-α) *
        ℓ (N : ℝ) / (N : ℝ) ^ (α - 1)) := by
  have hμ_pos : 0 < meanX μ X := hX.meanX_pos hint
  have hC_pos : 0 < α * beta ((k : ℝ) - α) α := mul_pos (zero_lt_one.trans_le hα1)
    (ProbabilityTheory.beta_pos (sub_pos.mpr hkα) (zero_lt_one.trans_le hα1))
  have hdiv := (tendsto_integral_simplicialWeight_pow_of_integrable hX hα1 hint ht hkα).div_const
    (α * beta ((k : ℝ) - α) α)
  rw [div_self hC_pos.ne'] at hdiv
  refine isEquivalent_of_tendsto_one <| hdiv.congr' ((eventually_ge_atTop 1).and
    (tendsto_natCast_atTop_atTop.eventually ht.slowlyVarying.1) |>.mono fun N ⟨hN, hℓN⟩ ↦ ?_)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; dsimp only [Pi.div_apply]
  rw [dite_eq_left hN, modelPhi_of_le μ X hN ![k], Nat.descFactorial_one,
    show (fun ω ↦ ∏ i : Fin 1, (simplicialWeight X N (Fin.castLE hN i) ω) ^ (![k] i)) =
      fun ω ↦ (simplicialWeight X N ⟨0, hN⟩ ω) ^ k from funext fun ω ↦ by simp,
    Real.mul_rpow hμ_pos.le hN0.le, Real.rpow_neg hμ_pos.le,
    show (N : ℝ) ^ (α - 1) = (N : ℝ) ^ α / (N : ℝ) by rw [Real.rpow_sub hN0, Real.rpow_one]]
  field_simp [hN0.ne', hℓN.ne', hC_pos.ne', (Real.rpow_pos_of_pos hμ_pos α).ne',
    (Real.rpow_pos_of_pos hN0 α).ne']

private lemma integrable_div_max_sq [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (i : ℕ) {c : ℝ} (hc : 0 < c) : Integrable (fun ω ↦ (X i ω / max (X i ω) c) ^ 2) μ :=
  Integrable.of_bound (((hX.measurable i).div
    ((hX.measurable i).max measurable_const)).pow_const 2).aestronglyMeasurable 1
    ((hX.nonneg_ae_all i).mono fun ω hω ↦ by
      have hden : 0 < max (X i ω) c := lt_max_of_lt_right hc
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (div_nonneg hω hden.le) ((div_le_one hden).mpr (le_max_left _ _)))

/-- Vanishing simultaneous-collision ratio $\Phi_2^{(N)}(2,2)/c_N \to 0$ when $1 \le \alpha < 2$. -/
lemma tendsto_modelPhi_two_two_div_of_integrable [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) (hint : Integrable (X 0) μ)
    {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ)
    (hvanish : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - α) * ℓ (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ modelPhi μ X N 2 ![2, 2] / modelCoalescenceProb μ X N) atTop (𝓝 0) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1; have hμ_pos : 0 < meanX μ X := hX.meanX_pos hint
  let a := meanX μ X / 2; have ha_pos : 0 < a := half_pos hμ_pos
  obtain ⟨q, hq0, hq1, hdec⟩ :=
    hX.exists_prob_partialSum_le_pow_of_lt_mean hint ha_pos (half_lt_self hμ_pos)
  have hmax_lim := tendsto_rpow_div_ell_mul_of_isEquivalent (α := α) ht.slowlyVarying
    (div_pos two_pos (sub_pos.mpr hα2)) ha_pos
    (by simpa only [Real.rpow_two, Nat.cast_ofNat] using
      hX.isEquivalent_integral_div_max_rpow hα0.le ht (p := 2) (by exact_mod_cast hα2))
  let K₀ := α * beta (2 - α) α * (meanX μ X) ^ (-α)
  have hK₀ : 0 < K₀ := mul_pos (mul_pos hα0 (ProbabilityTheory.beta_pos (sub_pos.mpr hα2) hα0))
    (Real.rpow_pos_of_pos hμ_pos (-α))
  have hc_ratio := (isEquivalent_iff_tendsto_one <| (eventually_ge_atTop 1).and
    (tendsto_natCast_atTop_atTop.eventually ht.slowlyVarying.1) |>.mono fun N ⟨hN, hℓN⟩ ↦
      div_ne_zero (mul_ne_zero hK₀.ne' hℓN.ne')
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne').mp
    ((isEquivalent_modelPhi_one_of_integrable hX hα1 hint ht (k := 2)
      (by exact_mod_cast hα2)).congr_left
      (Eventually.of_forall fun N ↦ (modelCoalescenceProb_eq_modelPhi μ X N).symm))
  let Bmax := 2 * ((2 / (2 - α)) * a ^ (-α))
  let U : ℕ → ℝ := fun N ↦ (2 / K₀) * ((N : ℝ) ^ (α + 1) / ℓ (N : ℝ) * q ^ N) +
    (2 * Bmax ^ 2 / K₀) * ((N : ℝ) ^ (1 - α) * ℓ (N : ℝ))
  have hU_zero : Tendsto U atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_rpow_mul_inv_ell_mul_geom_zero (α := α + 1) ht.measurable ht.slowlyVarying hq0.le
        hq1).const_mul (2 / K₀)).add (hvanish.const_mul (2 * Bmax ^ 2 / K₀))
  refine squeeze_zero' ((eventually_ge_atTop 2).mono fun N hN ↦ div_nonneg
      ((isCoalescentProbFamily_modelPhi hX (by omega)).nonneg 2 ![2, 2]
        (fun i ↦ by fin_cases i <;> norm_num)) (modelCoalescenceProb_pos hX (by omega)).le)
    ?_ hU_zero
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually ht.slowlyVarying.1,
    hc_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hmax_lim.eventually (Iio_mem_nhds (by
      have := mul_pos (div_pos two_pos (sub_pos.mpr hα2)) (Real.rpow_pos_of_pos ha_pos (-α))
      linarith : (2 / (2 - α)) * a ^ (-α) < Bmax))] with N hN hℓN hc_low hmax_up
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let i0 : Fin N := Fin.castLE hN 0; let i1 : Fin N := Fin.castLE hN 1
  have hW22_int : Integrable (fun ω ↦
      (simplicialWeight X N i0 ω) ^ 2 * (simplicialWeight X N i1 ω) ^ 2) μ := by
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      (isExchangeableSimplexWeights_simplicialWeight hX hN1).integrable_prod_pow (j := 2)
        (fun i ↦ Fin.castLE hN i) ![2, 2]
  have hmax0_int := integrable_div_max_sq hX 0 (mul_pos ha_pos hN0)
  have hmax1_int := integrable_div_max_sq hX 1 (mul_pos ha_pos hN0)
  have hA_meas : MeasurableSet {ω | partialSum X N ω ≤ a * (N : ℝ)} :=
    measurableSet_le (hX.measurable_partialSum N) measurable_const
  have hf01_m : Measurable (fun x : ℝ ↦ (x / max x (a * (N : ℝ))) ^ 2) :=
    (measurable_id.div (measurable_id.max measurable_const)).pow_const 2
  have hind01 := (hX.iIndep.indepFun zero_ne_one).comp hf01_m hf01_m
  have hprod_eq : ∫ ω, (X 0 ω / max (X 0 ω) (a * (N : ℝ))) ^ 2 *
      (X 1 ω / max (X 1 ω) (a * (N : ℝ))) ^ 2 ∂μ =
      (∫ ω, (X 0 ω / max (X 0 ω) (a * (N : ℝ))) ^ 2 ∂μ) ^ 2 := by
    have hpe := hind01.integral_fun_mul_eq_mul_integral
      hmax0_int.aestronglyMeasurable hmax1_int.aestronglyMeasurable
    have h10 := ((hX.ident 1).comp hf01_m).integral_eq
    simp only [Function.comp_def] at hpe h10; rw [hpe, h10, ← sq]
  have hint_prod : Integrable (fun ω ↦ (X 0 ω / max (X 0 ω) (a * (N : ℝ))) ^ 2 *
      (X 1 ω / max (X 1 ω) (a * (N : ℝ))) ^ 2) μ := hind01.integrable_mul hmax0_int hmax1_int
  have hint_ind : Integrable (fun ω ↦
      {ω' | partialSum X N ω' ≤ a * (N : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have hW_bound : ∫ ω, (simplicialWeight X N i0 ω) ^ 2 * (simplicialWeight X N i1 ω) ^ 2 ∂μ ≤
      q ^ N + (∫ ω, (X 0 ω / max (X 0 ω) (a * (N : ℝ))) ^ 2 ∂μ) ^ 2 := by
    have hmono := integral_mono_ae hW22_int (hint_ind.add hint_prod)
      (((eventually_all_finset (Finset.range N)).mpr fun i _ ↦ hX.pos_ae_all i).mono fun ω hω ↦
        ?_)
    · dsimp only [Pi.add_apply] at hmono
      rw [integral_add hint_ind hint_prod, integral_indicator hA_meas, setIntegral_const,
        smul_eq_mul, mul_one, hprod_eq] at hmono
      exact hmono.trans (add_le_add (hdec N) le_rfl)
    · have h0 := hω 0 (Finset.mem_range.mpr hN1); have h1 := hω 1 (Finset.mem_range.mpr hN)
      have hX0_le : X 0 ω ≤ partialSum X N ω := partialSum_apply X N ω ▸
        Finset.single_le_sum (fun m hm ↦ (hω m hm).le) (Finset.mem_range.mpr hN1)
      have hX1_le : X 1 ω ≤ partialSum X N ω := partialSum_apply X N ω ▸
        Finset.single_le_sum (fun m hm ↦ (hω m hm).le) (Finset.mem_range.mpr hN)
      have hS_pos : 0 < partialSum X N ω := lt_of_lt_of_le h0 hX0_le
      dsimp only [Pi.add_apply]; rw [simplicialWeight_apply, simplicialWeight_apply,
        Fin.val_castLE, Fin.val_castLE, Fin.val_zero, Fin.val_one]
      by_cases hm : ω ∈ {ω' | partialSum X N ω' ≤ a * (N : ℝ)}
      · rw [Set.indicator_of_mem hm]
        have hw0 : (X 0 ω / partialSum X N ω) ^ 2 ≤ 1 :=
          pow_le_one₀ (div_nonneg h0.le hS_pos.le) ((div_le_one hS_pos).mpr hX0_le)
        have hw1 : (X 1 ω / partialSum X N ω) ^ 2 ≤ 1 :=
          pow_le_one₀ (div_nonneg h1.le hS_pos.le) ((div_le_one hS_pos).mpr hX1_le)
        linarith [mul_le_mul hw0 hw1 (sq_nonneg _) zero_le_one,
          show 0 ≤ (X 0 ω / max (X 0 ω) (a * (N : ℝ))) ^ 2 *
            (X 1 ω / max (X 1 ω) (a * (N : ℝ))) ^ 2 by positivity]
      · rw [Set.indicator_of_notMem hm, zero_add]
        have haN_lt : a * (N : ℝ) < partialSum X N ω := lt_of_not_ge hm
        exact mul_le_mul
          (pow_le_pow_left₀ (div_nonneg h0.le hS_pos.le)
            (div_le_div_of_nonneg_left h0.le (lt_max_of_lt_left h0) (max_le hX0_le haN_lt.le)) 2)
          (pow_le_pow_left₀ (div_nonneg h1.le hS_pos.le)
            (div_le_div_of_nonneg_left h1.le (lt_max_of_lt_left h1) (max_le hX1_le haN_lt.le)) 2)
          (sq_nonneg _) (sq_nonneg _)
  have hΦ22 : modelPhi μ X N 2 ![2, 2] ≤
      (N : ℝ) ^ 2 * (q ^ N + (∫ ω, (X 0 ω / max (X 0 ω) (a * (N : ℝ))) ^ 2 ∂μ) ^ 2) := by
    rw [modelPhi_of_le μ X hN ![2, 2], show (fun ω ↦
        ∏ i : Fin 2, (simplicialWeight X N (Fin.castLE hN i) ω) ^ (![2, 2] i)) =
        fun ω ↦ (simplicialWeight X N i0 ω) ^ 2 * (simplicialWeight X N i1 ω) ^ 2 from
        funext fun ω ↦ by rw [Fin.prod_univ_two]; rfl]
    have hdesc : (Nat.descFactorial N 2 : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hN1,
        Nat.cast_one]; nlinarith
    exact mul_le_mul hdesc hW_bound (integral_nonneg fun _ ↦ by positivity) (by positivity)
  have hmax_le : ∫ ω, (X 0 ω / max (X 0 ω) (a * (N : ℝ))) ^ 2 ∂μ ≤
      Bmax * (ℓ (N : ℝ) / (N : ℝ) ^ α) := by
    have h1 := mul_lt_mul_of_pos_right hmax_up (div_pos hℓN (Real.rpow_pos_of_pos hN0 α))
    have hcancel : (N : ℝ) ^ α / ℓ (N : ℝ) *
        (∫ ω, (X 0 ω / max (X 0 ω) (a * (N : ℝ))) ^ 2 ∂μ) * (ℓ (N : ℝ) / (N : ℝ) ^ α) =
        ∫ ω, (X 0 ω / max (X 0 ω) (a * (N : ℝ))) ^ 2 ∂μ := by
      field_simp [hℓN.ne', (Real.rpow_pos_of_pos hN0 α).ne']
    linarith
  have hc_ge : (K₀ / 2) * (ℓ (N : ℝ) / (N : ℝ) ^ (α - 1)) ≤ modelCoalescenceProb μ X N := by
    have h1 := (lt_div_iff₀ (div_pos (mul_pos hK₀ hℓN) (Real.rpow_pos_of_pos hN0 _))).mp hc_low
    linarith [show (1 / 2 : ℝ) * (K₀ * ℓ (N : ℝ) / (N : ℝ) ^ (α - 1)) =
      (K₀ / 2) * (ℓ (N : ℝ) / (N : ℝ) ^ (α - 1)) by ring]
  have hnum_le := mul_le_mul_of_nonneg_left (add_le_add (le_rfl (a := q ^ N))
    (pow_le_pow_left₀ (integral_nonneg fun _ ↦ by positivity) hmax_le 2)) (sq_nonneg (N : ℝ))
  refine (div_le_div₀ (by positivity) (hΦ22.trans hnum_le) (mul_pos (half_pos hK₀)
    (div_pos hℓN (Real.rpow_pos_of_pos hN0 _))) hc_ge).trans_eq ?_
  have hpow1 : (N : ℝ) ^ 2 * (N : ℝ) ^ (α - 1) = (N : ℝ) ^ (α + 1) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN0]; congr 1; ring
  have hpow2 : (N : ℝ) ^ 2 * (N : ℝ) ^ (α - 1) / ((N : ℝ) ^ α) ^ 2 = (N : ℝ) ^ (1 - α) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN0,
      ← Real.rpow_natCast ((N : ℝ) ^ α) 2, ← Real.rpow_mul hN0.le, ← Real.rpow_sub hN0]
    congr 1; norm_num; ring
  dsimp only [U]; rw [← hpow2, ← hpow1]
  field_simp [hK₀.ne', hℓN.ne', (Real.rpow_pos_of_pos hN0 α).ne',
    (Real.rpow_pos_of_pos hN0 (α - 1)).ne']

end Schweinsberg

/-! ### 2. Theorem 1(iii): Intermediate Regime 1 < α < 2 (Beta(2 - α, α)-Coalescent) -/

section BetaRegime

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Theorem 1(iii) moment limit**: for $1 < \alpha < 2$ and every
$k \ge 2$, $\frac{(\mu N)^\alpha}{\ell(N)} \mathbb{E}[W_1^k] \to
\alpha \mathrm{B}(k - \alpha, \alpha)$ as $N \to \infty$, where $\mu = \mathbb{E}[X_0]$. -/
theorem IsIIDPosSeq.tendsto_integral_simplicialWeight_pow_of_hasRegularTail_Ioo
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) (hα1 : 1 < α) (hα2 : α < 2) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ ↦ (meanX μ X * (N : ℝ)) ^ α / ℓ (N : ℝ) *
        (if h : 1 ≤ N then ∫ ω, (simplicialWeight X N ⟨0, h⟩ ω) ^ k ∂μ else 0))
      atTop (𝓝 (α * beta ((k : ℝ) - α) α)) :=
  tendsto_integral_simplicialWeight_pow_of_integrable hX hα1.le
    (integrable_of_hasRegularTail_gt_one hX ht hα1).1 ht (hα2.trans_le (by exact_mod_cast hk))

/-- **Theorem 1(iii) single-merger asymptotics**: for $1 < \alpha < 2$ and every $k \ge 2$,
$\Phi_1^{(N)}(k) \sim \alpha \mathrm{B}(k - \alpha, \alpha) \mu^{-\alpha} \ell(N) / N^{\alpha - 1}$
as $N \to \infty$. -/
theorem IsIIDPosSeq.isEquivalent_modelPhi_one_of_hasRegularTail_Ioo [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ)
    (hα1 : 1 < α) (hα2 : α < 2) {k : ℕ} (hk : 2 ≤ k) :
    (fun N : ℕ ↦ modelPhi μ X N 1 ![k]) ~[atTop]
      (fun N ↦ α * beta ((k : ℝ) - α) α * (meanX μ X) ^ (-α) *
        ℓ (N : ℝ) / (N : ℝ) ^ (α - 1)) :=
  isEquivalent_modelPhi_one_of_integrable hX hα1.le
    (integrable_of_hasRegularTail_gt_one hX ht hα1).1 ht (hα2.trans_le (by exact_mod_cast hk))

/-- **Theorem 1(iii) coalescence-probability asymptotics (`\label{main}`(iii))**: for
$1 < \alpha < 2$,
$c_N \sim \Gamma(2 - \alpha) \Gamma(\alpha + 1) \mu^{-\alpha} \ell(N) / N^{\alpha - 1}$
as $N \to \infty$. -/
theorem IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_Ioo
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) (hα1 : 1 < α) (hα2 : α < 2) :
    (fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
      (fun N ↦ Real.Gamma (2 - α) * Real.Gamma (α + 1) * (meanX μ X) ^ (-α) *
        ℓ (N : ℝ) / (N : ℝ) ^ (α - 1)) := by
  have hconst : α * beta (((2 : ℕ) : ℝ) - α) α = Real.Gamma (2 - α) * Real.Gamma (α + 1) := by
    rw [alpha_mul_beta_eq_gamma (zero_lt_one.trans hα1) 2]
    simp only [Nat.cast_ofNat, Real.Gamma_two, div_one, mul_comm]
  exact ((hX.isEquivalent_modelPhi_one_of_hasRegularTail_Ioo ht hα1 hα2 (k := 2) le_rfl).congr_left
    (Eventually.of_forall fun N ↦ (modelCoalescenceProb_eq_modelPhi μ X N).symm)).congr_right
    (Eventually.of_forall fun _ ↦ by rw [hconst])

/-- **Theorem 1(iii) vanishing time scale**: for $1 < \alpha < 2$, $c_N \to 0$ as $N \to \infty$. -/
theorem IsIIDPosSeq.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_Ioo
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) (hα1 : 1 < α) (hα2 : α < 2) :
    Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) := by
  have hvan := (ht.slowlyVarying.tendsto_rpow_neg_mul_nhds_zero ht.measurable
    (sub_pos.mpr hα1)).comp tendsto_natCast_atTop_atTop
  have hR_zero : Tendsto (fun N : ℕ ↦ Real.Gamma (2 - α) * Real.Gamma (α + 1) *
      (meanX μ X) ^ (-α) * ℓ (N : ℝ) / (N : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
    have hmul := hvan.const_mul (Real.Gamma (2 - α) * Real.Gamma (α + 1) * (meanX μ X) ^ (-α))
    rw [mul_zero] at hmul
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun N _ ↦ ?_)
    dsimp only [Function.comp_apply]; rw [Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]; ring
  exact (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_Ioo ht hα1 hα2).symm.tendsto_nhds
    hR_zero

/-- **Theorem 1(iii) merger-rate ratio limit**: for $1 < \alpha < 2$ and $k \ge 2$,
$\Phi_1^{(N)}(k) / c_N \to \mathrm{B}(k - \alpha, \alpha) / \mathrm{B}(2 - \alpha, \alpha)$. -/
theorem IsIIDPosSeq.tendsto_modelPhi_div_of_hasRegularTail_Ioo [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ)
    (hα1 : 1 < α) (hα2 : α < 2) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ ↦ modelPhi μ X N 1 ![k] / modelCoalescenceProb μ X N)
      atTop (𝓝 (beta ((k : ℝ) - α) α / beta (2 - α) α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hμ_pos : 0 < meanX μ X := (integrable_of_hasRegularTail_gt_one hX ht hα1).2
  have h2_ne : beta (2 - α) α ≠ 0 := (ProbabilityTheory.beta_pos (sub_pos.mpr hα2) hα0).ne'
  have hk_ne : beta ((k : ℝ) - α) α ≠ 0 :=
    (ProbabilityTheory.beta_pos (sub_pos.mpr (hα2.trans_le (by exact_mod_cast hk))) hα0).ne'
  have hdiv := (hX.isEquivalent_modelPhi_one_of_hasRegularTail_Ioo ht hα1 hα2 hk).div
    ((hX.isEquivalent_modelPhi_one_of_hasRegularTail_Ioo ht hα1 hα2 (k := 2) le_rfl).congr_left
      (Eventually.of_forall fun N ↦ (modelCoalescenceProb_eq_modelPhi μ X N).symm))
  have hconst : (fun N : ℕ ↦ modelPhi μ X N 1 ![k] / modelCoalescenceProb μ X N) ~[atTop]
      (fun _ ↦ beta ((k : ℝ) - α) α / beta (2 - α) α) :=
    hdiv.congr_right ((eventually_ge_atTop 1).and
      (tendsto_natCast_atTop_atTop.eventually ht.slowlyVarying.1) |>.mono fun N ⟨hN, hℓN⟩ ↦ by
      dsimp only [Pi.div_apply]; simp only [Nat.cast_ofNat]
      field_simp [hα0.ne', h2_ne, hℓN.ne', (Real.rpow_pos_of_pos hμ_pos (-α)).ne',
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) (α - 1)).ne'])
  exact (isEquivalent_const_iff_tendsto (div_ne_zero hk_ne h2_ne)).mp hconst

/-- **Theorem 1(iii) simultaneous-collision vanishing**: for $1 < \alpha < 2$,
$\Phi_2^{(N)}(2, 2) / c_N \to 0$ as $N \to \infty$. -/
theorem IsIIDPosSeq.tendsto_modelPhi_two_two_div_of_hasRegularTail_Ioo [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ)
    (hα1 : 1 < α) (hα2 : α < 2) :
    Tendsto (fun N : ℕ ↦ modelPhi μ X N 2 ![2, 2] / modelCoalescenceProb μ X N) atTop (𝓝 0) :=
  tendsto_modelPhi_two_two_div_of_integrable hX hα1.le hα2
    (integrable_of_hasRegularTail_gt_one hX ht hα1).1 ht
    (((ht.slowlyVarying.tendsto_rpow_neg_mul_nhds_zero ht.measurable (sub_pos.mpr hα1)).comp
      tendsto_natCast_atTop_atTop).congr fun N ↦ by
        dsimp only [Function.comp_apply]; rw [neg_sub])

/-- **Theorem 1(iii) (`\label{main}`(iii))**: if `HasRegularTail μ X α ℓ` holds with
$1 < \alpha < 2$, then the model lies in the continuous-time domain of attraction of the
$\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent with time scale $c_N = \Phi_1^{(N)}(2)$. -/
theorem IsIIDPosSeq.inContinuousDomainOfAttraction_beta_of_hasRegularTail
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) (hα1 : 1 < α) (hα2 : α < 2) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
      (fun N ↦ modelCoalescenceProb μ X (N + 1)) (betaCoalescentLaw α) :=
  inContinuousDomainOfAttraction_betaCoalescentLaw (zero_lt_one.trans hα1) hα2
    (Eventually.of_forall fun N ↦ ⟨isCoalescentProbFamily_modelPhi hX (Nat.le_add_left 1 N),
      modelCoalescenceProb_pos hX (Nat.le_add_left 1 N)⟩)
    ((hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_Ioo ht hα1 hα2).comp
      (tendsto_add_atTop_nat 1))
    (fun _ hk ↦ (hX.tendsto_modelPhi_div_of_hasRegularTail_Ioo ht hα1 hα2 hk).comp
      (tendsto_add_atTop_nat 1))
    ((hX.tendsto_modelPhi_two_two_div_of_hasRegularTail_Ioo ht hα1 hα2).comp
      (tendsto_add_atTop_nat 1))

end BetaRegime

end Papers.arxiv_2106_10939
