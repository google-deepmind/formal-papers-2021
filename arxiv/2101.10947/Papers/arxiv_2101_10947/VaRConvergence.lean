module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v2),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10947.GeneralConsistency
public import Papers.arxiv_2101_10947.CondQuantile
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Conditional Value-at-Risk Continuity and Lipschitz Bounds (`arXiv:2101.10947v2`, Section 3.2)

This module formalizes the VaR and $\phi_{t,\alpha}$ regularity results in Section 3.2 of
`arXiv:2101.10947v2`:
- Conditional Value-at-Risk $\mathrm{VaR}_{t,\alpha}(-Y) := F^{-1}_{t,Y}(1-\alpha)$ and the
  associated one-step cost-of-capital valuation operator Eq. (21):
  $$\phi_{t,\alpha}(Y) := \mathrm{VaR}_{t,\alpha}(-Y) -
    \frac{1}{1+\eta_t}\mathbb{E}\big[(\mathrm{VaR}_{t,\alpha}(-Y) - Y)_+ \mid \mathcal{H}_t\big].$$
- Lemma 6: `condVaR_subadditivity_upper`,
  `condVaR_subadditivity_lower`.
- Corollary 1: `condVaR_interval_of_memLp`, `condVaR_inf_lipschitz`.
- Theorem 2: `condCostOfCapitalVaR_interval`,
  `condCostOfCapitalVaR_inf_lipschitz`, `condCostOfCapitalVaR_inf_iff_interval`.
- Corollary 2: `condCostOfCapitalVaR_tendsto_L2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2101_10947

section VaRDefinitions

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [@StandardBorelSpace Ω m0] [Nonempty Ω]

/-- Conditional Value-at-Risk $\mathrm{VaR}_{t,\alpha}(Y) := F^{-1}_{t,-Y}(1-\alpha)$ at
level $\alpha \in (0, 1)$ given $\mathcal{H}_t$ (`arXiv:2101.10947v2`, Section 3.2).
Formula Eq. (21):
$$\phi_{t,\alpha}(Y) := \mathrm{VaR}_{t,\alpha}(-Y) -
  \frac{1}{1+\eta_t}\mathbb{E}\big[(\mathrm{VaR}_{t,\alpha}(-Y) - Y)_+ \mid \mathcal{H}_t\big].$$ -/
@[expose] noncomputable def condVaR (P : Measure Ω) [IsFiniteMeasure P] (mHt : MeasurableSpace Ω)
    (Y : Ω → ℝ) (α : ℝ) (ω : Ω) : ℝ :=
  condQuantile P mHt (-Y) (1 - α) ω

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Definitional equality for `condVaR`. -/
lemma condVaR_def (P : Measure Ω) [IsFiniteMeasure P] (mHt : MeasurableSpace Ω)
    (Y : Ω → ℝ) (α : ℝ) (ω : Ω) :
    condVaR P mHt Y α ω = condQuantile P mHt (-Y) (1 - α) ω := rfl

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- On negated arguments, $\mathrm{VaR}_{t,\alpha}(-Y) = F^{-1}_{t,Y}(1-\alpha)$
(Eq. (21)). -/
lemma condVaR_neg (P : Measure Ω) [IsFiniteMeasure P] (mHt : MeasurableSpace Ω)
    (Y : Ω → ℝ) (α : ℝ) (ω : Ω) :
    condVaR P mHt (-Y) α ω = condQuantile P mHt Y (1 - α) ω := by
  simp [condVaR_def]

/-- One-step cost-of-capital valuation operator $\phi_{t,\alpha}$ instantiated with conditional
Value-at-Risk (Eq. (21)). -/
@[expose] noncomputable def condCostOfCapitalVaR (P : Measure Ω) [IsFiniteMeasure P]
    (mHt : MeasurableSpace Ω) (η α : ℝ) (Y : Ω → ℝ) (ω : Ω) : ℝ :=
  costOfCapitalUtility P mHt (fun Z ↦ condVaR P mHt Z α) η Y ω

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Definitional expansion of `condCostOfCapitalVaR` matching Eq. (21). -/
lemma condCostOfCapitalVaR_def (P : Measure Ω) [IsFiniteMeasure P]
    (mHt : MeasurableSpace Ω) (η α : ℝ) (Y : Ω → ℝ) (ω : Ω) :
    condCostOfCapitalVaR P mHt η α Y ω =
      condVaR P mHt (-Y) α ω -
        (1 / (1 + η)) * P[fun ω' ↦ max (condVaR P mHt (-Y) α ω' - Y ω') 0 | mHt] ω := rfl

end VaRDefinitions

section PrivateVaRHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [@StandardBorelSpace Ω m0] [Nonempty Ω]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma integrable_sq_of_memLp_two' {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ (Z ω) ^ 2) P := by
  simpa [Real.norm_eq_abs, sq_abs] using hZ.integrable_norm_rpow (by norm_num) (by norm_num)

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma condMarkov_quantile_le (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {W : Ω → ℝ} (hW_int : Integrable W P) (hW_nonneg : ∀ ω, 0 ≤ W ω)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ω ↦ condQuantile P mHt W (1 - δ) ω) ≤ᵐ[P]
      fun ω ↦ (1 / δ) * P[W | mHt] ω := by
  let W' : Ω → ℝ := fun ω ↦ max (hW_int.1.mk W ω) 0
  have hW'_meas : @Measurable Ω ℝ m0 Real.measurableSpace W' :=
    hW_int.1.measurable_mk.sup measurable_const
  have hW_ae : W =ᵐ[P] W' := by
    filter_upwards [hW_int.1.ae_eq_mk] with ω hω
    dsimp [W']; rw [← hω, max_eq_left (hW_nonneg ω)]
  have hW_law : condLaw P mHt W = condLaw P mHt W' := condLaw_congr_ae P mHt hW_ae
  have hce_eq : P[W | mHt] =ᵐ[P] P[W' | mHt] := condExp_congr_ae hW_ae
  have hrat : ∀ q : ℚ, 0 < (q : ℝ) → ∀ᵐ ω ∂P,
      (q : ℝ) * (1 - cdf (condLaw P mHt W' ω) (q : ℝ)) ≤ P[W' | mHt] ω := by
    intro q hq
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hW'_meas measurableSet_Iic (s := Set.Iic (q : ℝ))
    have hmono_ce : P[(Set.Ioi (q : ℝ)).indicator (fun _ ↦ (q : ℝ)) ∘ W' | mHt] ≤ᵐ[P]
        P[W' | mHt] := by
      refine condExp_mono (Integrable.of_bound
        ((stronglyMeasurable_const.indicator measurableSet_Ioi).comp_measurable
          hW'_meas).aestronglyMeasurable (q : ℝ) (ae_of_all P fun ω ↦ by
            simp only [Function.comp_apply, Set.indicator, Set.mem_Ioi]
            split_ifs
            · rw [Real.norm_eq_abs, abs_of_pos hq]
            · simp [hq.le]))
        (hW_int.congr hW_ae) (ae_of_all P fun ω ↦ ?_)
      simp only [Function.comp_apply, Set.indicator, Set.mem_Ioi]
      split_ifs with hgt
      · exact hgt.le
      · exact le_max_right _ _
    have hlin : P[(Set.Ioi (q : ℝ)).indicator (fun _ ↦ (q : ℝ)) ∘ W' | mHt] =ᵐ[P]
        fun ω ↦ (q : ℝ) *
          (1 - P[(W' ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] ω) := by
      have heq_fn : (Set.Ioi (q : ℝ)).indicator (fun _ ↦ (q : ℝ)) ∘ W' =
          (q : ℝ) • ((fun _ : Ω ↦ (1 : ℝ)) -
            (W' ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ))) := by
        ext ω
        simp only [Function.comp_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Set.indicator, Set.mem_Ioi, Set.mem_preimage, Set.mem_Iic]
        by_cases hle : W' ω ≤ (q : ℝ)
        · simp [hle, not_lt.mpr hle]
        · simp [hle, not_le.mp hle]
      rw [heq_fn]
      have hInd_int : Integrable ((W' ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ))) P :=
        Integrable.of_bound (stronglyMeasurable_const.indicator
          (hW'_meas measurableSet_Iic)).aestronglyMeasurable 1
          (ae_of_all P fun ω ↦ by simp [Set.indicator]; split_ifs <;> norm_num)
      filter_upwards [condExp_smul (q : ℝ)
          ((fun _ : Ω ↦ (1 : ℝ)) - (W' ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ))) mHt,
        condExp_sub (integrable_const (1 : ℝ)) hInd_int mHt] with ω hsm hsub
      rw [hsm, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, condExp_const hm (1 : ℝ)]
    filter_upwards [h1, hmono_ce, hlin] with ω hω1 hω2 hω3
    rw [cdf_eq_real, condLaw_def]
    simp only [MeasurableSpace.comap_id, id_eq] at hω1
    rw [hω1, ← hω3]
    exact hω2
  have hall_q : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < (q : ℝ) →
      (q : ℝ) * (1 - cdf (condLaw P mHt W' ω) (q : ℝ)) ≤ P[W' | mHt] ω := by
    rw [ae_all_iff]; intro q
    by_cases hq : 0 < (q : ℝ)
    · filter_upwards [hrat q hq] with ω hω _; exact hω
    · exact ae_of_all P fun _ hq' ↦ absurd hq' hq
  have hce_nonneg : ∀ᵐ ω ∂P, 0 ≤ P[W' | mHt] ω :=
    condExp_nonneg (ae_of_all P fun _ ↦ le_max_right _ _)
  filter_upwards [hall_q, hce_nonneg, hce_eq] with ω hω hnonneg hce_ω
  rw [condQuantile_def, hW_law]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hterm_nonneg : 0 ≤ (1 / δ) * P[W' | mHt] ω :=
    mul_nonneg (one_div_nonneg.mpr hδ.1.le) hnonneg
  obtain ⟨q, hq1, hq2⟩ :=
    exists_rat_btwn (show (1 / δ) * P[W' | mHt] ω < (1 / δ) * P[W' | mHt] ω + ε by linarith)
  have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt hterm_nonneg hq1
  have hmarkov := hω q hq_pos
  have hcdf_ge : 1 - δ ≤ cdf (condLaw P mHt W' ω) (q : ℝ) := by
    have hmul : (q : ℝ) * (1 - cdf (condLaw P mHt W' ω) (q : ℝ)) < (q : ℝ) * δ := by
      calc (q : ℝ) * (1 - cdf (condLaw P mHt W' ω) (q : ℝ))
          ≤ P[W' | mHt] ω := hmarkov
        _ = δ * ((1 / δ) * P[W' | mHt] ω) := by field_simp [hδ.1.ne']
        _ < δ * (q : ℝ) := mul_lt_mul_of_pos_left hq1 hδ.1
        _ = (q : ℝ) * δ := mul_comm _ _
    have hlt1 : 1 - cdf (condLaw P mHt W' ω) (q : ℝ) < δ :=
      lt_of_mul_lt_mul_left hmul hq_pos.le
    linarith
  have hq_le : ((condLaw P mHt W') ω).quantile (1 - δ) ≤ (q : ℝ) :=
    (Measure.quantile_le_iff _ (by linarith [hδ.1, hδ.2]) (by linarith [hδ.1, hδ.2])).mpr hcdf_ge
  rw [← hce_ω] at hq2
  exact hq_le.trans_lt hq2

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma condMarkov_neg_quantile_ge (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {W : Ω → ℝ} (hW_int : Integrable W P) (hW_nonneg : ∀ ω, 0 ≤ W ω)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ω ↦ -(1 / δ) * P[W | mHt] ω) ≤ᵐ[P]
      fun ω ↦ condQuantile P mHt (-W) δ ω := by
  let W' : Ω → ℝ := fun ω ↦ max (hW_int.1.mk W ω) 0
  have hW'_meas : @Measurable Ω ℝ m0 Real.measurableSpace W' :=
    hW_int.1.measurable_mk.sup measurable_const
  have hW_ae : W =ᵐ[P] W' := by
    filter_upwards [hW_int.1.ae_eq_mk] with ω hω
    dsimp [W']; rw [← hω, max_eq_left (hW_nonneg ω)]
  have hW_law : condLaw P mHt (-W) = condLaw P mHt (-W') :=
    condLaw_congr_ae P mHt hW_ae.neg
  have hce_eq : P[W | mHt] =ᵐ[P] P[W' | mHt] := condExp_congr_ae hW_ae
  have hrat : ∀ q : ℚ, (q : ℝ) < 0 → ∀ᵐ ω ∂P,
      (-q : ℝ) * cdf (condLaw P mHt (-W') ω) (q : ℝ) ≤ P[W' | mHt] ω := by
    intro q hq
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hW'_meas.neg measurableSet_Iic (s := Set.Iic (q : ℝ))
    have hmono_ce : P[((-W') ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (-q : ℝ)) | mHt] ≤ᵐ[P]
        P[W' | mHt] := by
      refine condExp_mono (Integrable.of_bound
        (stronglyMeasurable_const.indicator
          (hW'_meas.neg measurableSet_Iic)).aestronglyMeasurable (-q : ℝ) (ae_of_all P fun ω ↦ by
            simp only [Set.indicator, Set.mem_preimage, Pi.neg_apply, Set.mem_Iic]
            split_ifs
            · rw [Real.norm_eq_abs, abs_of_pos (neg_pos.mpr hq)]
            · simp [(neg_pos.mpr hq).le]))
        (hW_int.congr hW_ae) (ae_of_all P fun ω ↦ ?_)
      simp only [Set.indicator, Set.mem_preimage, Pi.neg_apply, Set.mem_Iic]
      split_ifs with hle
      · linarith
      · exact le_max_right _ _
    have hsmul : P[((-W') ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (-q : ℝ)) | mHt] =ᵐ[P]
        fun ω ↦ (-q : ℝ) *
          P[((-W') ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] ω := by
      have heq_fn : ((-W') ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (-q : ℝ)) =
          (-q : ℝ) • ((-W') ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Set.indicator]
      rw [heq_fn]
      filter_upwards [condExp_smul (-q : ℝ)
        (((-W') ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ))) mHt] with ω hsm
      rw [hsm, Pi.smul_apply, smul_eq_mul]
    filter_upwards [h1, hmono_ce, hsmul] with ω hω1 hω2 hω3
    rw [cdf_eq_real, condLaw_def]
    simp only [MeasurableSpace.comap_id, id_eq] at hω1
    rw [hω1, ← hω3]
    exact hω2
  have hall_q : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) < 0 →
      (-q : ℝ) * cdf (condLaw P mHt (-W') ω) (q : ℝ) ≤ P[W' | mHt] ω := by
    rw [ae_all_iff]; intro q
    by_cases hq : (q : ℝ) < 0
    · filter_upwards [hrat q hq] with ω hω _; exact hω
    · exact ae_of_all P fun _ hq' ↦ absurd hq' hq
  have hce_nonneg : ∀ᵐ ω ∂P, 0 ≤ P[W' | mHt] ω :=
    condExp_nonneg (ae_of_all P fun _ ↦ le_max_right _ _)
  filter_upwards [hall_q, hce_nonneg, hce_eq] with ω hω hnonneg hce_ω
  rw [condQuantile_def, hW_law]
  refine le_of_forall_sub_le fun ε hε ↦ ?_
  have hterm_nonneg : 0 ≤ (1 / δ) * P[W' | mHt] ω :=
    mul_nonneg (one_div_nonneg.mpr hδ.1.le) hnonneg
  obtain ⟨q, hq1, hq2⟩ :=
    exists_rat_btwn (show -(1 / δ) * P[W' | mHt] ω - ε < -(1 / δ) * P[W' | mHt] ω by linarith)
  have hq_neg : (q : ℝ) < 0 := by linarith
  have hmarkov := hω q hq_neg
  have hcdf_lt : cdf (condLaw P mHt (-W') ω) (q : ℝ) < δ := by
    have hmul : (-q : ℝ) * cdf (condLaw P mHt (-W') ω) (q : ℝ) < (-q : ℝ) * δ := by
      calc (-q : ℝ) * cdf (condLaw P mHt (-W') ω) (q : ℝ)
          ≤ P[W' | mHt] ω := hmarkov
        _ = δ * ((1 / δ) * P[W' | mHt] ω) := by field_simp [hδ.1.ne']
        _ < δ * (-q : ℝ) := mul_lt_mul_of_pos_left (by linarith) hδ.1
        _ = (-q : ℝ) * δ := mul_comm _ _
    exact lt_of_mul_lt_mul_left hmul (neg_pos.mpr hq_neg).le
  have hq_lt : (q : ℝ) < ((condLaw P mHt (-W')) ω).quantile δ := by
    by_contra hle
    rw [not_lt] at hle
    have hge := (Measure.quantile_le_iff _ hδ.1 hδ.2).mp hle
    linarith
  rw [← hce_ω] at hq1
  linarith

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma condExp_norm_memLp_two (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    MemLp (fun ω ↦ P[fun ω' ↦ |Z ω'| | mHt] ω) 2 P := by
  have hZ_int := hZ.integrable one_le_two
  have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
  have hcont : LowerSemicontinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Ici (0 : ℝ)) :=
    (continuous_pow 2).lowerSemicontinuous.lowerSemicontinuousOn _
  have hnonneg : ∀ᵐ ω ∂P, |Z ω| ∈ Set.Ici (0 : ℝ) := ae_of_all P fun _ ↦ abs_nonneg _
  have hjensen :=
    ConvexOn.map_condExp_le (μ := P) hm hcvx hcont hnonneg isClosed_Ici hZ_int.norm
      (by simpa [Function.comp_def, Real.norm_eq_abs, sq_abs] using
        hZ.integrable_norm_rpow (by norm_num) (by norm_num))
  refine (memLp_two_iff_integrable_sq
    (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable).mpr ?_
  refine (integrable_condExp (μ := P) (m := mHt) (f := fun ω' ↦ |Z ω'| ^ 2)).mono'
    ((stronglyMeasurable_condExp.mono hm).pow 2).aestronglyMeasurable ?_
  filter_upwards [hjensen] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa [Function.comp_def] using hω

private noncomputable def l2Norm (P : Measure Ω) (Z : Ω → ℝ) : ℝ :=
  Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P)

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma l2Norm_nonneg (P : Measure Ω) (Z : Ω → ℝ) : 0 ≤ l2Norm P Z :=
  Real.sqrt_nonneg _

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma l2Norm_const_smul (P : Measure Ω) (c : ℝ) (Z : Ω → ℝ) :
    l2Norm P (c • Z) = |c| * l2Norm P Z := by
  simp only [l2Norm, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma l2Norm_add_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    l2Norm P (X + Y) ≤ l2Norm P X + l2Norm P Y := by
  have hmink := condL2Norm_add_le (mH0 := ⊥) hX hY
  obtain ⟨ω, hω⟩ := hmink.exists
  simp only [Pi.add_apply, condL2Norm_apply, condExp_bot] at hω
  exact hω

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma l2Norm_condExp_abs_le (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    l2Norm P (fun ω' ↦ P[fun ω'' ↦ |Z ω''| | mHt] ω') ≤ l2Norm P Z := by
  have hZ_int := hZ.integrable one_le_two
  have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
  have hcont : LowerSemicontinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Ici (0 : ℝ)) :=
    (continuous_pow 2).lowerSemicontinuous.lowerSemicontinuousOn _
  have hnonneg : ∀ᵐ ω ∂P, |Z ω| ∈ Set.Ici (0 : ℝ) := ae_of_all P fun _ ↦ abs_nonneg _
  have hjensen :=
    ConvexOn.map_condExp_le (μ := P) hm hcvx hcont hnonneg isClosed_Ici hZ_int.norm
      (by simpa [Function.comp_def, Real.norm_eq_abs, sq_abs] using
        hZ.integrable_norm_rpow (by norm_num) (by norm_num))
  have hce_int := integral_condExp (μ := P) hm (f := fun ω' ↦ |Z ω'| ^ 2)
  have h_int_le :
      ∫ ω', (P[fun ω'' ↦ |Z ω''| | mHt] ω') ^ 2 ∂P ≤ ∫ ω', (Z ω') ^ 2 ∂P := by
    calc ∫ ω', (P[fun ω'' ↦ |Z ω''| | mHt] ω') ^ 2 ∂P
        ≤ ∫ ω', P[fun ω'' ↦ |Z ω''| ^ 2 | mHt] ω' ∂P :=
          integral_mono_ae
            (integrable_sq_of_memLp_two' (condExp_norm_memLp_two P hm hZ))
            (integrable_condExp (μ := P) (m := mHt))
            (hjensen.mono fun ω hω ↦ by simpa [Function.comp_def] using hω)
      _ = ∫ ω', |Z ω'| ^ 2 ∂P := hce_int
      _ = ∫ ω', (Z ω') ^ 2 ∂P := by simp_rw [sq_abs]
  exact Real.sqrt_le_sqrt h_int_le

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma condVaR_neg_bound_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {Z : Ω → ℝ} (hZ : Integrable Z P) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P,
      ‖condVaR P mHt (-Z) β ω‖ ≤ (1 / min (1 - β) β) * P[fun ω' ↦ |Z ω'| | mHt] ω := by
  let a : ℝ := min (1 - β) β
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith [hβ.1, hβ.2]) hβ.1, (min_le_right _ _).trans_lt hβ.2⟩
  have hmono_hi := condLaw_cdf_mono_ae P hm hZ.aemeasurable hZ.norm.aemeasurable
    (ae_of_all P fun ω ↦ le_abs_self (Z ω))
  have hmono_lo := condLaw_cdf_mono_ae P hm hZ.norm.neg.aemeasurable hZ.aemeasurable
    (ae_of_all P fun ω ↦ by simp only [Pi.neg_apply, Real.norm_eq_abs]; exact neg_abs_le (Z ω))
  filter_upwards [hmono_hi, hmono_lo,
    condMarkov_quantile_le P hm hZ.norm (fun _ ↦ abs_nonneg _) ha,
    condMarkov_neg_quantile_ge P hm hZ.norm (fun _ ↦ abs_nonneg _) ha] with
    ω hhi hlo hm1 hm2
  rw [condVaR_neg, Real.norm_eq_abs, abs_le]
  have h1a : 1 - a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩
  have ha_le1 : a ≤ 1 - β := min_le_left (1 - β) β
  have ha_le2 : a ≤ β := min_le_right (1 - β) β
  have h1ba : 1 - β ≤ 1 - a := by linarith [ha_le1]
  have hq_mono1 : ((condLaw P mHt Z) ω).quantile (1 - β) ≤
      ((condLaw P mHt Z) ω).quantile (1 - a) :=
    (Measure.quantile_le_iff ((condLaw P mHt Z) ω)
      (x := ((condLaw P mHt Z) ω).quantile (1 - a))
      (by linarith [hβ.1, hβ.2]) (by linarith [hβ.1, hβ.2])).mpr
      (h1ba.trans (Measure.le_cdf_quantile ((condLaw P mHt Z) ω) h1a.2))
  have hq_hi : condQuantile P mHt Z (1 - β) ω ≤
      condQuantile P mHt (fun ω' ↦ |Z ω'|) (1 - a) ω := by
    rw [condQuantile_def, condQuantile_def]
    exact hq_mono1.trans ((Measure.cdf_le_iff_quantile_le _ _).mp hhi (1 - a) h1a.1 h1a.2)
  have hq_mono2 : ((condLaw P mHt Z) ω).quantile a ≤
      ((condLaw P mHt Z) ω).quantile (1 - β) :=
    (Measure.quantile_le_iff ((condLaw P mHt Z) ω)
      (x := ((condLaw P mHt Z) ω).quantile (1 - β))
      ha.1 (by linarith [hβ.1, hβ.2])).mpr
      ((by linarith [ha_le2] : a ≤ 1 - β).trans
        (Measure.le_cdf_quantile ((condLaw P mHt Z) ω) (by linarith [hβ.1, hβ.2])))
  have hq_lo : condQuantile P mHt (fun ω' ↦ -|Z ω'|) a ω ≤
      condQuantile P mHt Z (1 - β) ω := by
    rw [condQuantile_def, condQuantile_def]
    exact ((Measure.cdf_le_iff_quantile_le _ _).mp hlo a ha.1 ha.2).trans hq_mono2
  have hm1' : condQuantile P mHt (fun ω' ↦ |Z ω'|) (1 - a) ω ≤
      (1 / a) * P[fun ω' ↦ |Z ω'| | mHt] ω := by
    simpa only [Real.norm_eq_abs] using hm1
  have hm2' : -(1 / a) * P[fun ω' ↦ |Z ω'| | mHt] ω ≤
      condQuantile P mHt (fun ω' ↦ -|Z ω'|) a ω := hm2
  exact ⟨by linarith, by linarith⟩

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma sInf_Ioo_abs_le_of_interval (f : ℝ → ℝ) (v α δ C : ℝ)
    (hδ : 0 < δ) (hC_nonneg : 0 ≤ C)
    (hlo : f (α + δ) - C ≤ v) (hup : v ≤ f (α - δ) + C)
    (hcont : ContinuousOn f (Set.Icc (α - δ) (α + δ))) :
    sInf ((fun ε ↦ |f (α + ε) - v|) '' Set.Ioo (-δ) δ) ≤ C := by
  have hex_icc : ∃ ε ∈ Set.Icc (-δ) δ, |f (α + ε) - v| ≤ C := by
    by_cases hmid : |f α - v| ≤ C
    · refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
      simpa using hmid
    · push Not at hmid
      rcases lt_trichotomy (f α) v with hlt | heq | hgt
      · have hsub_lt : C < v - f α := by rw [abs_of_neg (sub_neg.mpr hlt)] at hmid; linarith
        have hmem : v - C ∈ Set.Icc (f α) (f (α - δ)) :=
          ⟨show f α ≤ v - C by linarith, by linarith⟩
        obtain ⟨u, hu_mem, hu_eq⟩ :=
          intermediate_value_Icc' (by linarith : α - δ ≤ α)
            (hcont.mono (Set.Icc_subset_Icc_right (by linarith))) hmem
        refine ⟨u - α, ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩, ?_⟩
        rw [show α + (u - α) = u by ring, hu_eq, show v - C - v = -C by ring, abs_neg,
          abs_of_nonneg hC_nonneg]
      · rw [heq, sub_self, abs_zero] at hmid; linarith
      · have hsub_gt : C < f α - v := by rwa [abs_of_pos (sub_pos.mpr hgt)] at hmid
        have hmem : v + C ∈ Set.Icc (f (α + δ)) (f α) :=
          ⟨by linarith, show v + C ≤ f α by linarith⟩
        obtain ⟨u, hu_mem, hu_eq⟩ :=
          intermediate_value_Icc' (by linarith : α ≤ α + δ)
            (hcont.mono (Set.Icc_subset_Icc_left (by linarith))) hmem
        refine ⟨u - α, ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩, ?_⟩
        rw [show α + (u - α) = u by ring, hu_eq, show v + C - v = C by ring,
          abs_of_nonneg hC_nonneg]
  obtain ⟨ε₀, hε₀_mem, hε₀_le⟩ := hex_icc
  have hne : ((fun ε ↦ |f (α + ε) - v|) '' Set.Ioo (-δ) δ).Nonempty :=
    ⟨|f (α + 0) - v|, 0, ⟨by linarith, by linarith⟩, rfl⟩
  refine (Real.sInf_le_iff (⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩) hne).mpr ?_
  intro b hb
  have hcont_ε : ContinuousOn (fun ε ↦ |f (α + ε) - v|) (Set.Icc (-δ) δ) :=
    ((hcont.comp (continuous_const.add (continuous_id : Continuous fun ε : ℝ ↦ ε)).continuousOn
      (fun ε hε ↦ ⟨by simp; linarith [hε.1], by simp; linarith [hε.2]⟩)).sub
      continuousOn_const).norm
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousOn_iff.mp hcont_ε ε₀ hε₀_mem b hb
  let d : ℝ := min (δ / 2) (r / 2)
  have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
  let ε₁ : ℝ := if ε₀ ≤ 0 then ε₀ + d else ε₀ - d
  have hε₁_ioo : ε₁ ∈ Set.Ioo (-δ) δ := by
    dsimp [ε₁]
    split_ifs with hle
    · exact ⟨by linarith [hε₀_mem.1], by have : d ≤ δ / 2 := min_le_left _ _; linarith⟩
    · push Not at hle
      exact ⟨by have : d ≤ δ / 2 := min_le_left _ _; linarith, by linarith [hε₀_mem.2]⟩
  have hdist_r : dist ε₁ ε₀ < r := by
    dsimp [ε₁]
    split_ifs
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
  have hval := hr ε₁ ⟨hε₁_ioo.1.le, hε₁_ioo.2.le⟩ hdist_r
  rw [Real.dist_eq] at hval
  have hlt_abs := (abs_lt.mp hval).2
  exact ⟨|f (α + ε₁) - v|, ⟨ε₁, hε₁_ioo, rfl⟩, by linarith⟩

end PrivateVaRHelpers

section VaRBoundsAndContinuity

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Monotonicity of `condVaR`**: if $X \le Y$ a.s., then
$\mathrm{VaR}_{t,\alpha}(-X) \le \mathrm{VaR}_{t,\alpha}(-Y)$ a.s. -/
theorem condVaR_neg_mono_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ≤ᵐ[P] Y) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ω ↦ condVaR P mHt (-X) α ω) ≤ᵐ[P] fun ω ↦ condVaR P mHt (-Y) α ω := by
  filter_upwards [condLaw_cdf_mono_ae P hm hX hY hXY] with ω hcdf
  rw [condVaR_neg, condVaR_neg, condQuantile_def, condQuantile_def]
  exact (Measure.cdf_le_iff_quantile_le _ _).mp hcdf (1 - α)
    (by linarith [hα.1, hα.2]) (by linarith [hα.1, hα.2])

/-- **Antitonicity of $\alpha \mapsto \mathrm{VaR}_{t,\alpha}(-X)$**: for
$0 < \alpha_1 \le \alpha_2 < 1$,
$\mathrm{VaR}_{t,\alpha_2}(-X) \le \mathrm{VaR}_{t,\alpha_1}(-X)$ everywhere. -/
lemma condVaR_neg_antitone_alpha (P : Measure Ω) [IsProbabilityMeasure P]
    (mHt : MeasurableSpace Ω) (X : Ω → ℝ) {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hle : α₁ ≤ α₂) (ω : Ω) :
    condVaR P mHt (-X) α₂ ω ≤ condVaR P mHt (-X) α₁ ω := by
  rw [condVaR_neg, condVaR_neg, condQuantile_def, condQuantile_def]
  exact (Measure.quantile_le_iff ((condLaw P mHt X) ω)
    (by linarith [hα₂.1, hα₂.2]) (by linarith [hα₁.1, hα₁.2])).mpr
    ((by linarith : 1 - α₂ ≤ 1 - α₁).trans
      (Measure.le_cdf_quantile ((condLaw P mHt X) ω) (by linarith [hα₁.1, hα₁.2])))

/-- **$L^1$-integrability of `condVaR`**: for $Z \in L^1$ and $\beta \in (0, 1)$,
$\mathrm{VaR}_{t,\beta}(-Z) \in L^1(\mathbb{P})$. -/
theorem condVaR_neg_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {Z : Ω → ℝ} (hZ : Integrable Z P) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun ω ↦ condVaR P mHt (-Z) β ω) P := by
  have hsm : StronglyMeasurable[mHt] (fun ω ↦ condVaR P mHt (-Z) β ω) := by
    simp_rw [condVaR_neg]
    exact condQuantile_stronglyMeasurable_of_mem_Ioo P mHt Z
      ⟨by linarith [hβ.1, hβ.2], by linarith [hβ.1, hβ.2]⟩
  have hce_int : Integrable (fun ω ↦ (1 / min (1 - β) β) * P[fun ω' ↦ |Z ω'| | mHt] ω) P :=
    (integrable_condExp (μ := P) (m := mHt) (f := fun ω' ↦ |Z ω'|)).const_mul _
  exact hce_int.mono' (hsm.mono hm).aestronglyMeasurable (condVaR_neg_bound_ae P hm hZ hβ)

/-- **$L^2$-stability of `condVaR`**: for $Z \in L^2$ and $\beta \in (0, 1)$,
$\mathrm{VaR}_{t,\beta}(-Z) \in L^2(\mathcal{H}_t)$. -/
theorem condVaR_neg_inCondL2 (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    InCondL2 P mHt (fun ω ↦ condVaR P mHt (-Z) β ω) := by
  have hsm : StronglyMeasurable[mHt] (fun ω ↦ condVaR P mHt (-Z) β ω) := by
    simp_rw [condVaR_neg]
    exact condQuantile_stronglyMeasurable_of_mem_Ioo P mHt Z
      ⟨by linarith [hβ.1, hβ.2], by linarith [hβ.1, hβ.2]⟩
  have hce_L2 := (condExp_norm_memLp_two P hm hZ).const_mul (1 / min (1 - β) β)
  refine ⟨hsm.aestronglyMeasurable,
    hce_L2.of_le_mul (c := 1) (hsm.mono hm).aestronglyMeasurable
      ((condVaR_neg_bound_ae P hm (hZ.integrable one_le_two) hβ).mono fun ω hω ↦ ?_)⟩
  rw [one_mul]
  exact hω.trans (le_abs_self _)

/-- **$L^2$-stability of `condCostOfCapitalVaR`**: for $Z \in L^2$ and $\beta \in (0, 1)$,
$\phi_{t,\beta}(Z) \in L^2(\mathcal{H}_t)$. -/
theorem condCostOfCapitalVaR_inCondL2 (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) (η : ℝ)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    InCondL2 P mHt (condCostOfCapitalVaR P mHt η β Z) := by
  have hR := condVaR_neg_inCondL2 P hm hZ hβ
  have hdiff_L2 : MemLp (fun ω ↦ max (condVaR P mHt (-Z) β ω - Z ω) 0) 2 P := by
    refine ((hR.2.sub hZ).norm).of_le_mul (c := 1)
      ((hR.2.sub hZ).aestronglyMeasurable.sup aestronglyMeasurable_const)
      (ae_of_all P fun ω ↦ ?_)
    have h0 : 0 ≤ max (condVaR P mHt (-Z) β ω - Z ω) 0 := le_max_right _ _
    simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg h0, abs_abs, Pi.sub_apply]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hce_L2 : MemLp (fun ω ↦ P[fun ω' ↦ max (condVaR P mHt (-Z) β ω' - Z ω') 0 | mHt] ω) 2 P := by
    have hnorm := condExp_norm_memLp_two P hm hdiff_L2
    have heq : (fun ω ↦ P[fun ω' ↦ |max (condVaR P mHt (-Z) β ω' - Z ω') 0| | mHt] ω) =
        fun ω ↦ P[fun ω' ↦ max (condVaR P mHt (-Z) β ω' - Z ω') 0 | mHt] ω := by
      ext ω; congr 2; ext ω'; exact abs_of_nonneg (le_max_right _ _)
    rwa [← heq]
  have hsmR : StronglyMeasurable[mHt] (fun ω ↦ condVaR P mHt (-Z) β ω) := by
    simp_rw [condVaR_neg]
    exact condQuantile_stronglyMeasurable_of_mem_Ioo P mHt Z
      ⟨by linarith [hβ.1, hβ.2], by linarith [hβ.1, hβ.2]⟩
  have hsm_total : StronglyMeasurable[mHt] (condCostOfCapitalVaR P mHt η β Z) := by
    have heq : condCostOfCapitalVaR P mHt η β Z =
        (fun ω ↦ condVaR P mHt (-Z) β ω) -
          (1 / (1 + η)) • fun ω ↦ P[fun ω' ↦ max (condVaR P mHt (-Z) β ω' - Z ω') 0 | mHt] ω := by
      ext ω; simp [condCostOfCapitalVaR_def]
    rw [heq]
    exact hsmR.sub (stronglyMeasurable_condExp.const_smul _)
  refine ⟨hsm_total.aestronglyMeasurable, ?_⟩
  have heq : condCostOfCapitalVaR P mHt η β Z =
      (fun ω ↦ condVaR P mHt (-Z) β ω) -
        (1 / (1 + η)) • fun ω ↦ P[fun ω' ↦ max (condVaR P mHt (-Z) β ω' - Z ω') 0 | mHt] ω := by
    ext ω; simp [condCostOfCapitalVaR_def]
  rw [heq]
  exact hR.2.sub (hce_L2.const_smul _)

/-- **Lemma 6, upper bound (sharp repaired form)**:
for $\alpha \in (0, 1)$ and $\delta \in (0, \alpha)$,
$$\mathrm{VaR}_{t,\alpha}(-(X + Z)) \le \mathrm{VaR}_{t,\alpha-\delta}(-X) +
  \mathrm{VaR}_{t,\delta}(-Z) \quad \text{a.s.}$$ -/
theorem condVaR_subadditivity_upper (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {X Z : Ω → ℝ} (hX : AEMeasurable X P) (hZ : AEMeasurable Z P)
    {α δ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) α) :
    (fun ω ↦ condVaR P mHt (-(X + Z)) α ω) ≤ᵐ[P]
      fun ω ↦ condVaR P mHt (-X) (α - δ) ω + condVaR P mHt (-Z) δ ω := by
  let X' : Ω → ℝ := hX.mk X
  let Z' : Ω → ℝ := hZ.mk Z
  have hX'_meas : @Measurable Ω ℝ m0 Real.measurableSpace X' := hX.measurable_mk
  have hZ'_meas : @Measurable Ω ℝ m0 Real.measurableSpace Z' := hZ.measurable_mk
  have hXZ_ae : X + Z =ᵐ[P] X' + Z' := hX.ae_eq_mk.add hZ.ae_eq_mk
  have hlawX : condLaw P mHt X = condLaw P mHt X' := condLaw_congr_ae P mHt hX.ae_eq_mk
  have hlawZ : condLaw P mHt Z = condLaw P mHt Z' := condLaw_congr_ae P mHt hZ.ae_eq_mk
  have hlawXZ : condLaw P mHt (X + Z) = condLaw P mHt (X' + Z') := condLaw_congr_ae P mHt hXZ_ae
  let rX : Ω → ℝ := fun ω ↦ condQuantile P mHt X' (1 - (α - δ)) ω
  let rZ : Ω → ℝ := fun ω ↦ condQuantile P mHt Z' (1 - δ) ω
  have hrX_sm : StronglyMeasurable[mHt] rX :=
    condQuantile_stronglyMeasurable_of_mem_Ioo P mHt X'
      ⟨by linarith [hδ.1, hδ.2, hα.1, hα.2], by linarith [hα.1, hα.2, hδ.1, hδ.2]⟩
  have hrZ_sm : StronglyMeasurable[mHt] rZ :=
    condQuantile_stronglyMeasurable_of_mem_Ioo P mHt Z'
      ⟨by linarith [hδ.1, hδ.2, hα.1, hα.2], by linarith [hδ.1]⟩
  have hrX_meas0 : @Measurable Ω ℝ m0 Real.measurableSpace rX := (hrX_sm.mono hm).measurable
  have hrZ_meas0 : @Measurable Ω ℝ m0 Real.measurableSpace rZ := (hrZ_sm.mono hm).measurable
  let EX : Set Ω := {ω | X' ω ≤ rX ω}
  let EZ : Set Ω := {ω | Z' ω ≤ rZ ω}
  let EXZ : Set Ω := {ω | X' ω + Z' ω ≤ rX ω + rZ ω}
  have hEX_meas : MeasurableSet[m0] EX := measurableSet_le hX'_meas hrX_meas0
  have hEZ_meas : MeasurableSet[m0] EZ := measurableSet_le hZ'_meas hrZ_meas0
  have hEXZ_meas : MeasurableSet[m0] EXZ :=
    measurableSet_le (hX'_meas.add hZ'_meas) (hrX_meas0.add hrZ_meas0)
  have hprobX : ∀ᵐ ω ∂P,
      1 - (α - δ) ≤ P[EX.indicator (fun _ ↦ (1 : ℝ)) | mHt] ω := by
    let fX : Ω × ℝ → ℝ := fun p ↦ if p.2 ≤ rX p.1 then 1 else 0
    have hfX_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ (mHt.prod Real.measurableSpace) fX :=
      stronglyMeasurable_const.ite (measurableSet_le measurable_snd
        (@Measurable.comp (Ω × ℝ) Ω ℝ (mHt.prod Real.measurableSpace) mHt Real.measurableSpace
          rX Prod.fst hrX_sm.measurable measurable_fst)) stronglyMeasurable_const
    have hfX_int : Integrable (fun ω ↦ fX (ω, X' ω)) P :=
      Integrable.of_bound ((hfX_sm.mono (MeasurableSpace.prod_mono hm le_rfl)).comp_measurable
        (measurable_id.prodMk hX'_meas)).aestronglyMeasurable 1
        (ae_of_all P fun _ ↦ by dsimp [fX]; split_ifs <;> norm_num)
    have hdis := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
      (id_measurable_of_le hm) hX'_meas.aemeasurable hfX_sm hfX_int
    have hce_eq : P[EX.indicator (fun _ ↦ (1 : ℝ)) | mHt] =
        P[fun ω ↦ fX (ω, X' ω) | mHt] := by congr 1
    rw [hce_eq]
    filter_upwards [hdis] with ω hω
    simp only [MeasurableSpace.comap_id, id_eq] at hω
    rw [hω]
    have hset : ∀ y : ℝ, fX (ω, y) = (Set.Iic (rX ω)).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y; by_cases hle : y ≤ rX ω <;> simp [fX, Set.indicator, hle]
    simp_rw [hset]
    rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
      ← cdf_eq_real, ← condLaw_def]
    exact Measure.le_cdf_quantile _ (by linarith [hδ.1, hδ.2, hα.1, hα.2])
  have hprobZ : ∀ᵐ ω ∂P,
      1 - δ ≤ P[EZ.indicator (fun _ ↦ (1 : ℝ)) | mHt] ω := by
    let fZ : Ω × ℝ → ℝ := fun p ↦ if p.2 ≤ rZ p.1 then 1 else 0
    have hfZ_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ (mHt.prod Real.measurableSpace) fZ :=
      stronglyMeasurable_const.ite (measurableSet_le measurable_snd
        (@Measurable.comp (Ω × ℝ) Ω ℝ (mHt.prod Real.measurableSpace) mHt Real.measurableSpace
          rZ Prod.fst hrZ_sm.measurable measurable_fst)) stronglyMeasurable_const
    have hfZ_int : Integrable (fun ω ↦ fZ (ω, Z' ω)) P :=
      Integrable.of_bound ((hfZ_sm.mono (MeasurableSpace.prod_mono hm le_rfl)).comp_measurable
        (measurable_id.prodMk hZ'_meas)).aestronglyMeasurable 1
        (ae_of_all P fun _ ↦ by dsimp [fZ]; split_ifs <;> norm_num)
    have hdis := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
      (id_measurable_of_le hm) hZ'_meas.aemeasurable hfZ_sm hfZ_int
    have hce_eq : P[EZ.indicator (fun _ ↦ (1 : ℝ)) | mHt] =
        P[fun ω ↦ fZ (ω, Z' ω) | mHt] := by congr 1
    rw [hce_eq]
    filter_upwards [hdis] with ω hω
    simp only [MeasurableSpace.comap_id, id_eq] at hω
    rw [hω]
    have hset : ∀ y : ℝ, fZ (ω, y) = (Set.Iic (rZ ω)).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y; by_cases hle : y ≤ rZ ω <;> simp [fZ, Set.indicator, hle]
    simp_rw [hset]
    rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
      ← cdf_eq_real, ← condLaw_def]
    exact Measure.le_cdf_quantile _ (by linarith [hδ.1])
  have hprobXZ : ∀ᵐ ω ∂P,
      P[EXZ.indicator (fun _ ↦ (1 : ℝ)) | mHt] ω =
        cdf (condLaw P mHt (X' + Z') ω) (rX ω + rZ ω) := by
    let fXZ : Ω × ℝ → ℝ := fun p ↦ if p.2 ≤ rX p.1 + rZ p.1 then 1 else 0
    have hfXZ_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ (mHt.prod Real.measurableSpace) fXZ :=
      stronglyMeasurable_const.ite (measurableSet_le measurable_snd
        ((@Measurable.comp (Ω × ℝ) Ω ℝ (mHt.prod Real.measurableSpace) mHt Real.measurableSpace
          rX Prod.fst hrX_sm.measurable measurable_fst).add
         (@Measurable.comp (Ω × ℝ) Ω ℝ (mHt.prod Real.measurableSpace) mHt Real.measurableSpace
          rZ Prod.fst hrZ_sm.measurable measurable_fst))) stronglyMeasurable_const
    have hfXZ_int : Integrable (fun ω ↦ fXZ (ω, (X' + Z') ω)) P :=
      Integrable.of_bound ((hfXZ_sm.mono (MeasurableSpace.prod_mono hm le_rfl)).comp_measurable
        (measurable_id.prodMk (hX'_meas.add hZ'_meas))).aestronglyMeasurable 1
        (ae_of_all P fun _ ↦ by dsimp [fXZ]; split_ifs <;> norm_num)
    have hdis := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
      (id_measurable_of_le hm) (hX'_meas.add hZ'_meas).aemeasurable hfXZ_sm hfXZ_int
    have hce_eq : P[EXZ.indicator (fun _ ↦ (1 : ℝ)) | mHt] =
        P[fun ω ↦ fXZ (ω, (X' + Z') ω) | mHt] := by congr 1
    rw [hce_eq]
    filter_upwards [hdis] with ω hω
    simp only [MeasurableSpace.comap_id, id_eq] at hω
    rw [hω]
    have hset : ∀ y : ℝ, fXZ (ω, y) = (Set.Iic (rX ω + rZ ω)).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y; by_cases hle : y ≤ rX ω + rZ ω <;> simp [fXZ, Set.indicator, hle]
    simp_rw [hset]
    rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
      ← cdf_eq_real, ← condLaw_def]
  have hunion :
      P[EX.indicator (fun _ ↦ (1 : ℝ)) | mHt] + P[EZ.indicator (fun _ ↦ (1 : ℝ)) | mHt] ≤ᵐ[P]
        P[EXZ.indicator (fun _ ↦ (1 : ℝ)) | mHt] + fun _ ↦ (1 : ℝ) := by
    have hEX_int : Integrable (EX.indicator (fun _ ↦ (1 : ℝ))) P :=
      Integrable.of_bound (stronglyMeasurable_const.indicator hEX_meas).aestronglyMeasurable
        1 (ae_of_all P fun _ ↦ by simp [Set.indicator]; split_ifs <;> norm_num)
    have hEZ_int : Integrable (EZ.indicator (fun _ ↦ (1 : ℝ))) P :=
      Integrable.of_bound (stronglyMeasurable_const.indicator hEZ_meas).aestronglyMeasurable
        1 (ae_of_all P fun _ ↦ by simp [Set.indicator]; split_ifs <;> norm_num)
    have hEXZ_int : Integrable (EXZ.indicator (fun _ ↦ (1 : ℝ))) P :=
      Integrable.of_bound (stronglyMeasurable_const.indicator hEXZ_meas).aestronglyMeasurable
        1 (ae_of_all P fun _ ↦ by simp [Set.indicator]; split_ifs <;> norm_num)
    have hsum1 :
        P[EX.indicator (fun _ ↦ (1 : ℝ)) | mHt] + P[EZ.indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
          P[EX.indicator (fun _ ↦ (1 : ℝ)) + EZ.indicator (fun _ ↦ (1 : ℝ)) | mHt] :=
      (condExp_add hEX_int hEZ_int mHt).symm
    have hsum2 : P[EXZ.indicator (fun _ ↦ (1 : ℝ)) | mHt] + (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        P[EXZ.indicator (fun _ ↦ (1 : ℝ)) + fun _ ↦ (1 : ℝ) | mHt] := by
      have hadd := (condExp_add hEXZ_int (integrable_const (1 : ℝ)) mHt).symm
      rwa [condExp_const hm (1 : ℝ)] at hadd
    have hmono := condExp_mono (m := mHt) (hEX_int.add hEZ_int)
      (hEXZ_int.add (integrable_const (1 : ℝ)))
      (ae_of_all P fun ω ↦ by
        simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq, EX, EZ, EXZ]
        by_cases hx : X' ω ≤ rX ω <;> by_cases hz : Z' ω ≤ rZ ω
        · have hxz : X' ω + Z' ω ≤ rX ω + rZ ω := add_le_add hx hz
          simp [hx, hz, hxz]
        · simp [hx, hz]; split_ifs <;> norm_num
        · simp [hx, hz]; split_ifs <;> norm_num
        · simp [hx, hz]; split_ifs <;> norm_num)
    filter_upwards [hsum1, hsum2, hmono] with ω h1 h2 h3
    rw [h1, h2]; exact h3
  filter_upwards [hprobX, hprobZ, hprobXZ, hunion] with ω hpX hpZ hpXZ hu
  dsimp only [Pi.add_apply] at hu
  rw [condVaR_neg, condVaR_neg, condVaR_neg, condQuantile_def, condQuantile_def, condQuantile_def,
    hlawXZ, hlawX, hlawZ]
  have hcdf_ge : 1 - α ≤ cdf (condLaw P mHt (X' + Z') ω) (rX ω + rZ ω) := by
    have hsum_le : 1 - (α - δ) + (1 - δ) ≤ cdf (condLaw P mHt (X' + Z') ω) (rX ω + rZ ω) + 1 := by
      linarith [hpX, hpZ, hpXZ, hu]
    linarith [hsum_le]
  have hq_le := (Measure.quantile_le_iff ((condLaw P mHt (X' + Z')) ω)
    (by linarith [hα.1, hα.2]) (by linarith [hα.1, hα.2])).mpr hcdf_ge
  simpa only [rX, rZ, condQuantile_def] using hq_le

/-- **Lemma 6, lower bound (sharp repaired form)**:
for $\alpha \in (0, 1)$ and $\delta \in (0, 1 - \alpha)$,
$$\mathrm{VaR}_{t,\alpha}(-(X + Z)) \ge \mathrm{VaR}_{t,\alpha+\delta}(-X) -
  \mathrm{VaR}_{t,\delta}(Z) \quad \text{a.s.}$$ -/
theorem condVaR_subadditivity_lower (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {X Z : Ω → ℝ} (hX : AEMeasurable X P) (hZ : AEMeasurable Z P)
    {α δ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 - α)) :
    (fun ω ↦ condVaR P mHt (-X) (α + δ) ω - condVaR P mHt Z δ ω) ≤ᵐ[P]
      fun ω ↦ condVaR P mHt (-(X + Z)) α ω := by
  have hup := condVaR_subadditivity_upper P hm (hX.add hZ) hZ.neg
    (α := α + δ) (δ := δ)
    ⟨by linarith [hα.1, hδ.1], by linarith [hδ.2]⟩ ⟨hδ.1, by linarith [hα.1]⟩
  filter_upwards [hup] with ω hω
  have hcancel : (X + Z) + -Z = X := by ext ω'; simp
  rw [hcancel, add_sub_cancel_right] at hω
  have hZ_eq : condVaR P mHt (- -Z) δ ω = condVaR P mHt Z δ ω := by
    simp [condVaR_def]
  rw [hZ_eq] at hω
  linarith

/-- **Corollary 1 (interval form)**: for $\alpha \in (0, 1)$,
$0 < \delta < \min(\alpha, 1 - \alpha)$, and $X, Y \in L^1$,
$$\mathrm{VaR}_{t,\alpha+\delta}(-X) - \frac{1}{\delta}\mathbb{E}[|X - Y| \mid \mathcal{H}_t]
  \le \mathrm{VaR}_{t,\alpha}(-Y)
  \le \mathrm{VaR}_{t,\alpha-\delta}(-X) + \frac{1}{\delta}\mathbb{E}[|X - Y| \mid \mathcal{H}_t]
  \quad \text{a.s.}$$ -/
theorem condVaR_interval_of_memLp (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {α δ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < α) (hδ_lt2 : δ < 1 - α) :
    (∀ᵐ ω ∂P,
      condVaR P mHt (-X) (α + δ) ω - (1 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω ≤
        condVaR P mHt (-Y) α ω) ∧
    (∀ᵐ ω ∂P,
      condVaR P mHt (-Y) α ω ≤
        condVaR P mHt (-X) (α - δ) ω + (1 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω) := by
  let W : Ω → ℝ := fun ω ↦ |X ω - Y ω|
  have hW_int : Integrable W P := (hX.sub hY).norm
  have hY_le : Y ≤ᵐ[P] X + W := ae_of_all P fun ω ↦ by
    dsimp [W]; linarith [neg_le_abs (X ω - Y ω)]
  have hY_ge : X + (-W) ≤ᵐ[P] Y := ae_of_all P fun ω ↦ by
    dsimp [W]; linarith [le_abs_self (X ω - Y ω)]
  have hmono_up := condVaR_neg_mono_ae P hm hY.aemeasurable
    (hX.aemeasurable.add hW_int.aemeasurable) hY_le hα
  have hmono_lo := condVaR_neg_mono_ae P hm
    (hX.aemeasurable.add hW_int.neg.aemeasurable) hY.aemeasurable hY_ge hα
  have hsub_up := condVaR_subadditivity_upper P hm hX.aemeasurable hW_int.aemeasurable
    hα ⟨hδ_pos, hδ_lt1⟩
  have hsub_lo := condVaR_subadditivity_lower P hm hX.aemeasurable hW_int.neg.aemeasurable
    hα ⟨hδ_pos, hδ_lt2⟩
  have hmarkov_up := condMarkov_quantile_le P hm hW_int (fun _ ↦ abs_nonneg _)
    ⟨hδ_pos, by linarith⟩
  constructor
  · filter_upwards [hmono_lo, hsub_lo, hmarkov_up] with ω h1 h2 h3
    have hq_lo : condVaR P mHt (-W) δ ω ≤ (1 / δ) * P[W | mHt] ω := by
      rw [condVaR_neg]
      exact h3
    dsimp [W] at hq_lo
    calc condVaR P mHt (-X) (α + δ) ω - (1 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω
        ≤ condVaR P mHt (-X) (α + δ) ω - condVaR P mHt (-W) δ ω := by
          linarith [hq_lo]
      _ ≤ condVaR P mHt (-(X + -W)) α ω := h2
      _ ≤ condVaR P mHt (-Y) α ω := h1
  · filter_upwards [hmono_up, hsub_up, hmarkov_up] with ω h1 h2 h3
    have hq_up : condVaR P mHt (-W) δ ω ≤ (1 / δ) * P[W | mHt] ω := by
      rw [condVaR_neg]
      exact h3
    dsimp [W] at hq_up
    calc condVaR P mHt (-Y) α ω
        ≤ condVaR P mHt (-(X + W)) α ω := h1
      _ ≤ condVaR P mHt (-X) (α - δ) ω + condVaR P mHt (-W) δ ω := h2
      _ ≤ condVaR P mHt (-X) (α - δ) ω + (1 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω := by
          linarith [hq_up]

/-- **Corollary 1 (infimum form)**: under continuity of
$u \mapsto \mathrm{VaR}_{t,u}(-X)(\omega)$ on $[\alpha - \delta, \alpha + \delta]$,
$$\inf_{|\epsilon| < \delta} |\mathrm{VaR}_{t,\alpha+\epsilon}(-X) - \mathrm{VaR}_{t,\alpha}(-Y)|
  \le \frac{1}{\delta}\mathbb{E}[|X - Y| \mid \mathcal{H}_t] \quad \text{a.s.}$$ -/
theorem condVaR_inf_lipschitz (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {α δ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < α) (hδ_lt2 : δ < 1 - α)
    (hcont_X : ∀ᵐ ω ∂P, ContinuousOn (fun u ↦ condVaR P mHt (-X) u ω) (Set.Icc (α - δ) (α + δ))) :
    ∀ᵐ ω ∂P,
      sInf ((fun ε ↦ |condVaR P mHt (-X) (α + ε) ω - condVaR P mHt (-Y) α ω|) ''
        Set.Ioo (-δ) δ) ≤ (1 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω := by
  obtain ⟨hlo, hup⟩ := condVaR_interval_of_memLp P hm hX hY hα hδ_pos hδ_lt1 hδ_lt2
  have hW_ce_nonneg : 0 ≤ᵐ[P] P[fun ω' ↦ |X ω' - Y ω'| | mHt] :=
    condExp_nonneg (ae_of_all P fun _ ↦ abs_nonneg _)
  filter_upwards [hlo, hup, hcont_X, hW_ce_nonneg] with ω hlo_ω hup_ω hcont_ω hW_ce
  exact sInf_Ioo_abs_le_of_interval (fun u ↦ condVaR P mHt (-X) u ω)
    (condVaR P mHt (-Y) α ω) α δ ((1 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω)
    hδ_pos (mul_nonneg (by positivity) hW_ce) hlo_ω hup_ω hcont_ω

/-- **Corollary 1 (positive-argument infimum form)**: under continuity
of $u \mapsto \mathrm{VaR}_{t,u}(X)(\omega)$ on $[\alpha - \delta, \alpha + \delta]$,
$$\inf_{|\epsilon| < \delta} |\mathrm{VaR}_{t,\alpha+\epsilon}(X) - \mathrm{VaR}_{t,\alpha}(Y)|
  \le \frac{1}{\delta}\mathbb{E}[|X - Y| \mid \mathcal{H}_t] \quad \text{a.s.}$$ -/
theorem condVaR_inf_lipschitz_pos (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {α δ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < α) (hδ_lt2 : δ < 1 - α)
    (hcont_X : ∀ᵐ ω ∂P, ContinuousOn (fun u ↦ condVaR P mHt X u ω) (Set.Icc (α - δ) (α + δ))) :
    ∀ᵐ ω ∂P,
      sInf ((fun ε ↦ |condVaR P mHt X (α + ε) ω - condVaR P mHt Y α ω|) ''
        Set.Ioo (-δ) δ) ≤ (1 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω := by
  have h := condVaR_inf_lipschitz P hm hX.neg hY.neg hα hδ_pos hδ_lt1 hδ_lt2 (by
    simpa [neg_neg] using hcont_X)
  have habs : (fun ω' ↦ |(-X) ω' - (-Y) ω'|) = fun ω' ↦ |X ω' - Y ω'| := by
    ext ω'
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  rw [neg_neg, neg_neg, habs] at h
  exact h

/-- **Antitonicity of $\alpha \mapsto \phi_{t,\alpha}(X)$**: for $0 < \alpha_1 \le \alpha_2 < 1$,
$\eta \ge 0$, and $X \in L^1$, $\phi_{t,\alpha_2}(X) \le \phi_{t,\alpha_1}(X)$ a.s. -/
lemma condCostOfCapitalVaR_antitone_alpha (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) {η : ℝ} (hη : 0 ≤ η)
    {X : Ω → ℝ} (hX : Integrable X P) {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hle : α₁ ≤ α₂) :
    condCostOfCapitalVaR P mHt η α₂ X ≤ᵐ[P] condCostOfCapitalVaR P mHt η α₁ X := by
  have hR_le := condVaR_neg_antitone_alpha P mHt X hα₁ hα₂ hle
  have hsm₂ : StronglyMeasurable[mHt] (fun ω ↦ condVaR P mHt (-X) α₂ ω) := by
    simp_rw [condVaR_neg]
    exact condQuantile_stronglyMeasurable_of_mem_Ioo P mHt X
      ⟨by linarith [hα₂.1, hα₂.2], by linarith [hα₂.1, hα₂.2]⟩
  have hsm₁ : StronglyMeasurable[mHt] (fun ω ↦ condVaR P mHt (-X) α₁ ω) := by
    simp_rw [condVaR_neg]
    exact condQuantile_stronglyMeasurable_of_mem_Ioo P mHt X
      ⟨by linarith [hα₁.1, hα₁.2], by linarith [hα₁.1, hα₁.2]⟩
  exact monotone_costOfCapital_threshold hm hX
    hsm₂.aestronglyMeasurable hsm₁.aestronglyMeasurable
    (condVaR_neg_integrable P hm hX hα₂) (condVaR_neg_integrable P hm hX hα₁) hη
    (ae_of_all P hR_le)

private lemma antitoneOn_condCostOfCapitalVaR_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) {η : ℝ} (hη : 0 ≤ η)
    {X : Ω → ℝ} (hX : Integrable X P) {α δ : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < α) (hδ_lt2 : δ < 1 - α)
    (hcont_X : ∀ᵐ ω ∂P,
      ContinuousOn (fun u ↦ condCostOfCapitalVaR P mHt η u X ω) (Set.Icc (α - δ) (α + δ))) :
    ∀ᵐ ω ∂P,
      AntitoneOn (fun u ↦ condCostOfCapitalVaR P mHt η u X ω) (Set.Icc (α - δ) (α + δ)) := by
  have h_anti_q : ∀ᵐ ω ∂P, ∀ q₁ q₂ : ℚ,
      α - δ ≤ (q₁ : ℝ) → (q₂ : ℝ) ≤ α + δ → (q₁ : ℝ) ≤ (q₂ : ℝ) →
        condCostOfCapitalVaR P mHt η q₂ X ω ≤ condCostOfCapitalVaR P mHt η q₁ X ω := by
    rw [ae_all_iff]; intro q₁
    rw [ae_all_iff]; intro q₂
    by_cases hcond : α - δ ≤ (q₁ : ℝ) ∧ (q₂ : ℝ) ≤ α + δ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ)
    · have hq₁ : (q₁ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hcond.1, hδ_lt1], by linarith [hcond.2.1, hcond.2.2, hδ_lt2]⟩
      have hq₂ : (q₂ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hcond.1, hcond.2.2, hδ_lt1], by linarith [hcond.2.1, hδ_lt2]⟩
      filter_upwards [condCostOfCapitalVaR_antitone_alpha P hm hη hX hq₁ hq₂ hcond.2.2] with
        ω hω _ _ _
      exact hω
    · exact ae_of_all P fun _ h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hcond
  filter_upwards [hcont_X, h_anti_q] with ω hcont_ω hanti_ω
  intro u₁ hu₁ u₂ hu₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · obtain ⟨q₀, hq₀_l, hq₀_r⟩ := exists_rat_btwn hlt
    have hex_seq : ∀ z ∈ Set.Icc (α - δ) (α + δ), ∃ s : ℕ → ℚ,
        Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 z) ∧
        ∀ n, (s n : ℝ) ∈ Set.Icc (α - δ) (α + δ) := by
      intro z hz
      have hmem : ∀ n : ℕ, ∃ q : ℚ,
          max (α - δ) (z - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧
          (q : ℝ) < min (α + δ) (z + 1 / ((n : ℝ) + 1)) := by
        intro n
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        refine exists_rat_btwn (lt_min ?_ ?_)
        · exact max_lt (by linarith [hδ_pos]) (by linarith [hz.2, hn])
        · exact max_lt (by linarith [hz.1, hn]) (by linarith [hn])
      choose s hs1 hs2 using hmem
      refine ⟨s, tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ ((le_max_right _ _).trans_lt (hs1 n)).le)
        (fun n ↦ ((hs2 n).trans_le (min_le_right _ _)).le),
        fun n ↦ ⟨((le_max_left _ _).trans_lt (hs1 n)).le,
          ((hs2 n).trans_le (min_le_left _ _)).le⟩⟩
    obtain ⟨s₁, hs₁_lim, hs₁_mem⟩ := hex_seq u₁ hu₁
    obtain ⟨s₂, hs₂_lim, hs₂_mem⟩ := hex_seq u₂ hu₂
    have h₁_ev : ∀ᶠ n in atTop, (s₁ n : ℝ) < (q₀ : ℝ) :=
      hs₁_lim.eventually (gt_mem_nhds hq₀_l)
    have h₂_ev : ∀ᶠ n in atTop, (q₀ : ℝ) < (s₂ n : ℝ) :=
      hs₂_lim.eventually (lt_mem_nhds hq₀_r)
    have hf₁ : Tendsto (fun n ↦ condCostOfCapitalVaR P mHt η (s₁ n : ℝ) X ω) atTop
        (𝓝 (condCostOfCapitalVaR P mHt η u₁ X ω)) :=
      (hcont_ω.continuousWithinAt hu₁).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hs₁_lim, Eventually.of_forall hs₁_mem⟩)
    have hf₂ : Tendsto (fun n ↦ condCostOfCapitalVaR P mHt η (s₂ n : ℝ) X ω) atTop
        (𝓝 (condCostOfCapitalVaR P mHt η u₂ X ω)) :=
      (hcont_ω.continuousWithinAt hu₂).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hs₂_lim, Eventually.of_forall hs₂_mem⟩)
    have hle_ev : ∀ᶠ n in atTop,
        0 ≤ condCostOfCapitalVaR P mHt η (s₁ n : ℝ) X ω -
          condCostOfCapitalVaR P mHt η (s₂ n : ℝ) X ω := by
      filter_upwards [h₁_ev, h₂_ev] with n hn₁ hn₂
      exact sub_nonneg.mpr
        (hanti_ω (s₁ n) (s₂ n) (hs₁_mem n).1 (hs₂_mem n).2 (by exact_mod_cast (hn₁.trans hn₂).le))
    exact sub_nonneg.mp (ge_of_tendsto (hf₁.sub hf₂) hle_ev)

/-- **Theorem 2 (interval form)**: for $\alpha \in (0, 1)$,
$0 < \delta < \min(\alpha, 1 - \alpha)$, $\eta \ge 0$, and $X, Y \in L^1$,
$$\phi_{t,\alpha+\delta}(X) - \frac{2}{\delta}\mathbb{E}[|X - Y| \mid \mathcal{H}_t]
  \le \phi_{t,\alpha}(Y)
  \le \phi_{t,\alpha-\delta}(X) + \frac{2}{\delta}\mathbb{E}[|X - Y| \mid \mathcal{H}_t]
  \quad \text{a.s.}$$ -/
theorem condCostOfCapitalVaR_interval (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {η : ℝ} (hη : 0 ≤ η)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {α δ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < α) (hδ_lt2 : δ < 1 - α) :
    (∀ᵐ ω ∂P,
      condCostOfCapitalVaR P mHt η (α + δ) X ω -
        (2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω ≤
        condCostOfCapitalVaR P mHt η α Y ω) ∧
    (∀ᵐ ω ∂P,
      condCostOfCapitalVaR P mHt η α Y ω ≤
        condCostOfCapitalVaR P mHt η (α - δ) X ω +
          (2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω) := by
  let W : Ω → ℝ := fun ω ↦ |X ω - Y ω|
  have hW_int : Integrable W P := (hX.sub hY).norm
  have h1pη_pos : 0 < 1 + η := by linarith
  have hinv_le1 : 1 / (1 + η) ≤ 1 := by
    rw [div_le_one h1pη_pos]; linarith
  obtain ⟨hvar_lo, hvar_up⟩ :=
    condVaR_interval_of_memLp P hm hX hY hα hδ_pos hδ_lt1 hδ_lt2
  have hαpδ : α + δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hαmδ : α - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hRm_meas : AEStronglyMeasurable[mHt] (fun ω ↦ condVaR P mHt (-X) (α + δ) ω) P := by
    simp_rw [condVaR_neg]
    exact (condQuantile_stronglyMeasurable_of_mem_Ioo P mHt X
      ⟨by linarith [hαpδ.1, hαpδ.2], by linarith [hαpδ.1, hαpδ.2]⟩).aestronglyMeasurable
  have hRp_meas : AEStronglyMeasurable[mHt] (fun ω ↦ condVaR P mHt (-X) (α - δ) ω) P := by
    simp_rw [condVaR_neg]
    exact (condQuantile_stronglyMeasurable_of_mem_Ioo P mHt X
      ⟨by linarith [hαmδ.1, hαmδ.2], by linarith [hαmδ.1, hαmδ.2]⟩).aestronglyMeasurable
  have hRY_meas : AEStronglyMeasurable[mHt] (fun ω ↦ condVaR P mHt (-Y) α ω) P := by
    simp_rw [condVaR_neg]
    exact (condQuantile_stronglyMeasurable_of_mem_Ioo P mHt Y
      ⟨by linarith [hα.1, hα.2], by linarith [hα.1, hα.2]⟩).aestronglyMeasurable
  have hRm_int := condVaR_neg_integrable P hm hX hαpδ
  have hRp_int := condVaR_neg_integrable P hm hX hαmδ
  have hRY_int := condVaR_neg_integrable P hm hY hα
  have hC_meas : AEStronglyMeasurable[mHt] (fun ω ↦ (1 / δ) * P[W | mHt] ω) P :=
    (stronglyMeasurable_condExp.const_mul (1 / δ)).aestronglyMeasurable
  have hC_int : Integrable (fun ω ↦ (1 / δ) * P[W | mHt] ω) P :=
    (integrable_condExp (μ := P) (m := mHt)).const_mul (1 / δ)
  have hW_ce_nonneg : 0 ≤ᵐ[P] P[W | mHt] :=
    condExp_nonneg (ae_of_all P fun _ ↦ abs_nonneg _)
  have hC_nonneg : ∀ᵐ ω ∂P, 0 ≤ (1 / δ) * P[W | mHt] ω := by
    filter_upwards [hW_ce_nonneg] with ω hω
    exact mul_nonneg (by positivity) hω
  constructor
  · have hmono_R := monotone_costOfCapital_threshold hm hY
      (hRm_meas.sub hC_meas) hRY_meas (hRm_int.sub hC_int) hRY_int hη hvar_lo
    let fY : Ω → ℝ := fun ω ↦
      max (condVaR P mHt (-X) (α + δ) ω - (1 / δ) * P[W | mHt] ω - Y ω) 0
    let fX : Ω → ℝ := fun ω ↦ max (condVaR P mHt (-X) (α + δ) ω - X ω) 0 + W ω
    have hfY_int : Integrable fY P := ((hRm_int.sub hC_int).sub hY).sup (integrable_const 0)
    have hfX_int : Integrable fX P := ((hRm_int.sub hX).sup (integrable_const 0)).add hW_int
    have hf_le : fY ≤ᵐ[P] fX := by
      filter_upwards [hC_nonneg] with ω hC
      dsimp [fY, fX, W]
      have hrew : condVaR P mHt (-X) (α + δ) ω - (1 / δ) * P[W | mHt] ω - Y ω =
          (condVaR P mHt (-X) (α + δ) ω - X ω) +
            (-(1 / δ) * P[W | mHt] ω + (X ω - Y ω)) := by ring
      rw [hrew]
      have hb : -(1 / δ) * P[W | mHt] ω + (X ω - Y ω) ≤ |X ω - Y ω| := by
        linarith [le_abs_self (X ω - Y ω)]
      have hmax1 := max_add_add_le_max_add_max
        (a := condVaR P mHt (-X) (α + δ) ω - X ω)
        (b := -(1 / δ) * P[W | mHt] ω + (X ω - Y ω)) (c := 0) (d := 0)
      rw [add_zero] at hmax1
      exact hmax1.trans (add_le_add_right (max_le hb (abs_nonneg _)) _)
    have hce_le : P[fY | mHt] ≤ᵐ[P]
        fun ω ↦ P[fun ω' ↦ max (condVaR P mHt (-X) (α + δ) ω' - X ω') 0 | mHt] ω +
          P[W | mHt] ω := by
      have hmono_ce := condExp_mono (m := mHt) hfY_int hfX_int hf_le
      have hadd := condExp_add ((hRm_int.sub hX).sup (integrable_const 0)) hW_int mHt
      filter_upwards [hmono_ce, hadd] with ω h1 h2
      exact h1.trans_eq h2
    filter_upwards [hmono_R, hce_le, hC_nonneg] with ω h1 h2 hC
    dsimp only [Pi.sub_apply] at h1
    simp only [condCostOfCapitalVaR_def] at h1 ⊢
    have hscale : (1 / (1 + η)) * P[fY | mHt] ω ≤
        (1 / (1 + η)) *
          (P[fun ω' ↦ max (condVaR P mHt (-X) (α + δ) ω' - X ω') 0 | mHt] ω + P[W | mHt] ω) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hW_nonneg_ce : 0 ≤ P[W | mHt] ω := by
      have hdiv : (1 / δ) * P[W | mHt] ω = P[W | mHt] ω / δ := one_div_mul_eq_div _ _
      rw [hdiv] at hC
      exact (div_nonneg_iff.mp hC).resolve_right (fun h ↦ not_lt.mpr h.2 hδ_pos) |>.1
    have hcoeff : (1 / (1 + η)) * P[W | mHt] ω ≤ (1 / δ) * P[W | mHt] ω := by
      have h1_le_invδ : 1 ≤ 1 / δ := one_le_one_div hδ_pos (by linarith)
      exact mul_le_mul_of_nonneg_right (hinv_le1.trans h1_le_invδ) hW_nonneg_ce
    have htwo : (2 / δ) * P[W | mHt] ω = (1 / δ) * P[W | mHt] ω + (1 / δ) * P[W | mHt] ω := by
      ring
    linarith
  · have hmono_R := monotone_costOfCapital_threshold hm hY
      hRY_meas (hRp_meas.add hC_meas) hRY_int (hRp_int.add hC_int) hη hvar_up
    let gX : Ω → ℝ := fun ω ↦ max (condVaR P mHt (-X) (α - δ) ω - X ω) 0
    let gY : Ω → ℝ := fun ω ↦
      max (condVaR P mHt (-X) (α - δ) ω + (1 / δ) * P[W | mHt] ω - Y ω) 0 + W ω
    have hgX_int : Integrable gX P := (hRp_int.sub hX).sup (integrable_const 0)
    have hgY_int : Integrable gY P :=
      (((hRp_int.add hC_int).sub hY).sup (integrable_const 0)).add hW_int
    have hg_le : gX ≤ᵐ[P] gY := by
      filter_upwards [hC_nonneg] with ω hC
      dsimp [gX, gY, W]
      have hrew : condVaR P mHt (-X) (α - δ) ω - X ω =
          (condVaR P mHt (-X) (α - δ) ω + (1 / δ) * P[W | mHt] ω - Y ω) +
            (-(1 / δ) * P[W | mHt] ω + (Y ω - X ω)) := by ring
      rw [hrew]
      have hb : -(1 / δ) * P[W | mHt] ω + (Y ω - X ω) ≤ |X ω - Y ω| := by
        rw [abs_sub_comm]
        linarith [le_abs_self (Y ω - X ω)]
      have hmax1 := max_add_add_le_max_add_max
        (a := condVaR P mHt (-X) (α - δ) ω + (1 / δ) * P[W | mHt] ω - Y ω)
        (b := -(1 / δ) * P[W | mHt] ω + (Y ω - X ω)) (c := 0) (d := 0)
      rw [add_zero] at hmax1
      exact hmax1.trans (add_le_add_right (max_le hb (abs_nonneg _)) _)
    have hce_le : P[gX | mHt] ≤ᵐ[P]
        fun ω ↦ P[fun ω' ↦ max (condVaR P mHt (-X) (α - δ) ω' +
          (1 / δ) * P[W | mHt] ω' - Y ω') 0 | mHt] ω + P[W | mHt] ω := by
      have hmono_ce := condExp_mono (m := mHt) hgX_int hgY_int hg_le
      have hadd := condExp_add (((hRp_int.add hC_int).sub hY).sup (integrable_const 0)) hW_int mHt
      filter_upwards [hmono_ce, hadd] with ω h1 h2
      exact h1.trans_eq h2
    filter_upwards [hmono_R, hce_le, hC_nonneg] with ω h1 h2 hC
    dsimp only [Pi.add_apply] at h1
    simp only [condCostOfCapitalVaR_def] at h1 ⊢
    have hscale : (1 / (1 + η)) * P[gX | mHt] ω ≤
        (1 / (1 + η)) *
          (P[fun ω' ↦ max (condVaR P mHt (-X) (α - δ) ω' +
            (1 / δ) * P[W | mHt] ω' - Y ω') 0 | mHt] ω + P[W | mHt] ω) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hW_nonneg_ce : 0 ≤ P[W | mHt] ω := by
      have hdiv : (1 / δ) * P[W | mHt] ω = P[W | mHt] ω / δ := one_div_mul_eq_div _ _
      rw [hdiv] at hC
      exact (div_nonneg_iff.mp hC).resolve_right (fun h ↦ not_lt.mpr h.2 hδ_pos) |>.1
    have hcoeff : (1 / (1 + η)) * P[W | mHt] ω ≤ (1 / δ) * P[W | mHt] ω := by
      have h1_le_invδ : 1 ≤ 1 / δ := one_le_one_div hδ_pos (by linarith)
      exact mul_le_mul_of_nonneg_right (hinv_le1.trans h1_le_invδ) hW_nonneg_ce
    have htwo : (2 / δ) * P[W | mHt] ω = (1 / δ) * P[W | mHt] ω + (1 / δ) * P[W | mHt] ω := by
      ring
    linarith

/-- **Theorem 2 (infimum form)**: under continuity of
$u \mapsto \phi_{t,u}(X)(\omega)$ on $[\alpha - \delta, \alpha + \delta]$,
$$\inf_{|\epsilon| < \delta} |\phi_{t,\alpha+\epsilon}(X) - \phi_{t,\alpha}(Y)|
  \le \frac{2}{\delta}\mathbb{E}[|X - Y| \mid \mathcal{H}_t] \quad \text{a.s.}$$ -/
theorem condCostOfCapitalVaR_inf_lipschitz (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {η : ℝ} (hη : 0 ≤ η)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {α δ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < α) (hδ_lt2 : δ < 1 - α)
    (hcont_X : ∀ᵐ ω ∂P,
      ContinuousOn (fun u ↦ condCostOfCapitalVaR P mHt η u X ω) (Set.Icc (α - δ) (α + δ))) :
    ∀ᵐ ω ∂P,
      sInf ((fun ε ↦
        |condCostOfCapitalVaR P mHt η (α + ε) X ω - condCostOfCapitalVaR P mHt η α Y ω|) ''
        Set.Ioo (-δ) δ) ≤ (2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω := by
  obtain ⟨hlo, hup⟩ := condCostOfCapitalVaR_interval P hm hη hX hY hα hδ_pos hδ_lt1 hδ_lt2
  have hW_ce_nonneg : 0 ≤ᵐ[P] P[fun ω' ↦ |X ω' - Y ω'| | mHt] :=
    condExp_nonneg (ae_of_all P fun _ ↦ abs_nonneg _)
  filter_upwards [hlo, hup, hcont_X, hW_ce_nonneg] with ω hlo_ω hup_ω hcont_ω hW_ce
  exact sInf_Ioo_abs_le_of_interval (fun u ↦ condCostOfCapitalVaR P mHt η u X ω)
    (condCostOfCapitalVaR P mHt η α Y ω) α δ ((2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω)
    hδ_pos (mul_nonneg (by positivity) hW_ce) hlo_ω hup_ω hcont_ω

/-- **Theorem 2 (equivalence of Eq. (24) and
Eq. (25), line 430)**: under continuity of $u \mapsto \phi_{t,u}(X)(\omega)$ on
$[\alpha - \delta, \alpha + \delta]$, $\alpha \in (0, 1)$, $0 < \delta < \min(\alpha, 1 - \alpha)$,
$\eta \ge 0$, and $X, Y \in L^1$, the a.s. infimum bound and the a.s. bracketing interval bound are
equivalent. -/
theorem condCostOfCapitalVaR_inf_iff_interval (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {η : ℝ} (hη : 0 ≤ η)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {α δ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < α) (hδ_lt2 : δ < 1 - α)
    (hcont_X : ∀ᵐ ω ∂P,
      ContinuousOn (fun u ↦ condCostOfCapitalVaR P mHt η u X ω) (Set.Icc (α - δ) (α + δ))) :
    (∀ᵐ ω ∂P,
      sInf ((fun ε ↦
        |condCostOfCapitalVaR P mHt η (α + ε) X ω - condCostOfCapitalVaR P mHt η α Y ω|) ''
        Set.Ioo (-δ) δ) ≤ (2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω) ↔
    ((∀ᵐ ω ∂P,
      condCostOfCapitalVaR P mHt η (α + δ) X ω -
        (2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω ≤
        condCostOfCapitalVaR P mHt η α Y ω) ∧
     (∀ᵐ ω ∂P,
      condCostOfCapitalVaR P mHt η α Y ω ≤
        condCostOfCapitalVaR P mHt η (α - δ) X ω +
          (2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω)) := by
  have hanti := antitoneOn_condCostOfCapitalVaR_ae P hm hη hX hα hδ_pos hδ_lt1 hδ_lt2 hcont_X
  have hW_ce_nonneg : 0 ≤ᵐ[P] P[fun ω' ↦ |X ω' - Y ω'| | mHt] := by
    have h0 := condExp_mono (m := mHt) (integrable_zero Ω ℝ P) (hX.sub hY).norm
      (ae_of_all P fun _ ↦ abs_nonneg _)
    rwa [condExp_zero] at h0
  constructor
  · intro hinf
    have hboth : ∀ᵐ ω ∂P,
        condCostOfCapitalVaR P mHt η (α + δ) X ω -
          (2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω ≤
          condCostOfCapitalVaR P mHt η α Y ω ∧
        condCostOfCapitalVaR P mHt η α Y ω ≤
          condCostOfCapitalVaR P mHt η (α - δ) X ω +
            (2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω := by
      filter_upwards [hinf, hanti] with ω hinf_ω hanti_ω
      set C : ℝ := (2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω
      set vY : ℝ := condCostOfCapitalVaR P mHt η α Y ω
      have hne : ((fun ε ↦
          |condCostOfCapitalVaR P mHt η (α + ε) X ω - vY|) '' Set.Ioo (-δ) δ).Nonempty :=
        ⟨|condCostOfCapitalVaR P mHt η (α + 0) X ω - vY|, 0, ⟨by linarith, by linarith⟩, rfl⟩
      have h_le : ∀ {A B : ℝ}, (∀ γ > 0, A < B + γ) → A ≤ B :=
        fun h ↦ le_of_forall_pos_lt_add h
      constructor
      · refine h_le fun γ hγ ↦ ?_
        obtain ⟨_, ⟨ε, hε, rfl⟩, hε_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf _ < C + γ)
        have h1 : condCostOfCapitalVaR P mHt η (α + δ) X ω ≤
            condCostOfCapitalVaR P mHt η (α + ε) X ω :=
          hanti_ω ⟨by linarith [hε.1], by linarith [hε.2]⟩
            ⟨by linarith, le_rfl⟩ (by linarith [hε.2])
        have h2 := (abs_lt.mp hε_lt).2
        linarith
      · refine h_le fun γ hγ ↦ ?_
        obtain ⟨_, ⟨ε, hε, rfl⟩, hε_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf _ < C + γ)
        have h1 : condCostOfCapitalVaR P mHt η (α + ε) X ω ≤
            condCostOfCapitalVaR P mHt η (α - δ) X ω :=
          hanti_ω ⟨le_rfl, by linarith⟩
            ⟨by linarith [hε.1], by linarith [hε.2]⟩ (by linarith [hε.1])
        have h2 := (abs_lt.mp hε_lt).1
        linarith
    exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2⟩
  · rintro ⟨hlo, hup⟩
    filter_upwards [hlo, hup, hcont_X, hW_ce_nonneg] with ω hlo_ω hup_ω hcont_ω hW_ce
    exact sInf_Ioo_abs_le_of_interval (fun u ↦ condCostOfCapitalVaR P mHt η u X ω)
      (condCostOfCapitalVaR P mHt η α Y ω) α δ ((2 / δ) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω)
      hδ_pos (mul_nonneg (by positivity) hW_ce) hlo_ω hup_ω hcont_ω

/-- **Corollary 2**: if $X, X_n \in L^2$ with $\|X_n - X\|_2 \to 0$
and $u \mapsto \mathrm{VaR}_{t,u}(-X)(\omega)$ is a.s. continuous at $u = \alpha$, then
$\|\phi_{t,\alpha}(X_n) - \phi_{t,\alpha}(X)\|_2 \to 0$. -/
theorem condCostOfCapitalVaR_tendsto_L2 (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {η : ℝ} (hη : 0 ≤ η)
    {X : Ω → ℝ} (hX : MemLp X 2 P)
    {Xn : ℕ → Ω → ℝ} (hXn : ∀ n, MemLp (Xn n) 2 P)
    (hconv : Tendsto (fun n ↦ ∫ ω, (Xn n ω - X ω) ^ 2 ∂P) atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ∀ᵐ ω ∂P, ContinuousAt (fun u ↦ condVaR P mHt (-X) u ω) α) :
    Tendsto (fun n ↦
      ∫ ω, (condCostOfCapitalVaR P mHt η α (Xn n) ω -
        condCostOfCapitalVaR P mHt η α X ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have hX_int : Integrable X P := hX.integrable one_le_two
  have hl2_conv : Tendsto (fun n ↦ l2Norm P (fun ω ↦ Xn n ω - X ω)) atTop (𝓝 0) := by
    have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
    rw [← h0]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hconv
  have hband_bound : ∀ {δ : ℝ}, 0 < δ → δ < α → δ < 1 - α →
      ∀ ε > 0, l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δ) X ω -
        condCostOfCapitalVaR P mHt η (α + δ) X ω) < ε →
        ∀ᶠ n in atTop, l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η α (Xn n) ω -
          condCostOfCapitalVaR P mHt η α X ω) < ε := by
    intro δ hδ_pos hδ_lt1 hδ_lt2 ε hε hband_lt
    have hdiff_L2 : MemLp (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δ) X ω -
        condCostOfCapitalVaR P mHt η (α + δ) X ω) 2 P :=
      (condCostOfCapitalVaR_inCondL2 P hm η hX ⟨by linarith, by linarith⟩).2.sub
        (condCostOfCapitalVaR_inCondL2 P hm η hX ⟨by linarith, by linarith⟩).2
    have hrem_pos : 0 < ε - l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δ) X ω -
        condCostOfCapitalVaR P mHt η (α + δ) X ω) := sub_pos.mpr hband_lt
    have hscale_pos : 0 < (δ / 2) * (ε - l2Norm P (fun ω ↦
        condCostOfCapitalVaR P mHt η (α - δ) X ω -
        condCostOfCapitalVaR P mHt η (α + δ) X ω)) := by positivity
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hl2_conv _ hscale_pos)]
      with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (l2Norm_nonneg _ _)] at hn
    obtain ⟨hlo, hup⟩ := condCostOfCapitalVaR_interval P hm hη hX_int
      ((hXn n).integrable one_le_two) hα hδ_pos hδ_lt1 hδ_lt2
    have hanti_lo := condCostOfCapitalVaR_antitone_alpha P hm hη hX_int
      hα ⟨by linarith, by linarith⟩ (by linarith : α ≤ α + δ)
    have hanti_hi := condCostOfCapitalVaR_antitone_alpha P hm hη hX_int
      ⟨by linarith, by linarith⟩ hα (by linarith : α - δ ≤ α)
    have hpt : ∀ᵐ ω ∂P,
        |condCostOfCapitalVaR P mHt η α (Xn n) ω - condCostOfCapitalVaR P mHt η α X ω| ≤
          (condCostOfCapitalVaR P mHt η (α - δ) X ω -
            condCostOfCapitalVaR P mHt η (α + δ) X ω) +
          (2 / δ) * P[fun ω' ↦ |Xn n ω' - X ω'| | mHt] ω := by
      filter_upwards [hlo, hup, hanti_lo, hanti_hi] with ω h1 h2 h3 h4
      have habs_eq : (fun ω' ↦ |X ω' - Xn n ω'|) = fun ω' ↦ |Xn n ω' - X ω'| := by
        ext ω'; exact abs_sub_comm _ _
      rw [habs_eq] at h1 h2
      rw [abs_le]
      constructor <;> linarith
    have hce_L2 : MemLp (fun ω ↦ (2 / δ) * P[fun ω' ↦ |Xn n ω' - X ω'| | mHt] ω) 2 P :=
      (condExp_norm_memLp_two P hm ((hXn n).sub hX)).const_mul (2 / δ)
    have hlhs_L2 : MemLp (fun ω ↦ condCostOfCapitalVaR P mHt η α (Xn n) ω -
        condCostOfCapitalVaR P mHt η α X ω) 2 P :=
      (condCostOfCapitalVaR_inCondL2 P hm η (hXn n) hα).2.sub
        (condCostOfCapitalVaR_inCondL2 P hm η hX hα).2
    have hnorm_le1 : l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η α (Xn n) ω -
        condCostOfCapitalVaR P mHt η α X ω) ≤
        l2Norm P (fun ω ↦ (condCostOfCapitalVaR P mHt η (α - δ) X ω -
          condCostOfCapitalVaR P mHt η (α + δ) X ω) +
          (2 / δ) * P[fun ω' ↦ |Xn n ω' - X ω'| | mHt] ω) := by
      simp only [l2Norm]
      refine Real.sqrt_le_sqrt (integral_mono_ae
        (integrable_sq_of_memLp_two' hlhs_L2)
        (integrable_sq_of_memLp_two' (hdiff_L2.add hce_L2)) ?_)
      filter_upwards [hpt] with ω hω
      rw [← sq_abs (condCostOfCapitalVaR P mHt η α (Xn n) ω -
        condCostOfCapitalVaR P mHt η α X ω)]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (le_trans (abs_nonneg _) hω)]
        exact hω)
    have hnorm_le2 :
        l2Norm P (fun ω ↦ (condCostOfCapitalVaR P mHt η (α - δ) X ω -
          condCostOfCapitalVaR P mHt η (α + δ) X ω) +
          (2 / δ) * P[fun ω' ↦ |Xn n ω' - X ω'| | mHt] ω) ≤
        l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δ) X ω -
          condCostOfCapitalVaR P mHt η (α + δ) X ω) +
        l2Norm P (fun ω ↦ (2 / δ) * P[fun ω' ↦ |Xn n ω' - X ω'| | mHt] ω) :=
      l2Norm_add_le hdiff_L2 hce_L2
    have hnorm_ce : l2Norm P (fun ω ↦ (2 / δ) * P[fun ω' ↦ |Xn n ω' - X ω'| | mHt] ω) =
        |2 / δ| * l2Norm P (fun ω ↦ P[fun ω' ↦ |Xn n ω' - X ω'| | mHt] ω) :=
      l2Norm_const_smul P (2 / δ) (fun ω ↦ P[fun ω' ↦ |Xn n ω' - X ω'| | mHt] ω)
    have hnorm_ce_le : l2Norm P (fun ω ↦ P[fun ω' ↦ |Xn n ω' - X ω'| | mHt] ω) ≤
        l2Norm P (fun ω ↦ Xn n ω - X ω) :=
      l2Norm_condExp_abs_le P hm ((hXn n).sub hX)
    have htwo_pos : (0 : ℝ) < 2 / δ := by positivity
    calc l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η α (Xn n) ω -
          condCostOfCapitalVaR P mHt η α X ω)
        ≤ l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δ) X ω -
            condCostOfCapitalVaR P mHt η (α + δ) X ω) +
          |2 / δ| * l2Norm P (fun ω ↦ Xn n ω - X ω) := by
          linarith [hnorm_le1, hnorm_le2, hnorm_ce,
            mul_le_mul_of_nonneg_left hnorm_ce_le (abs_nonneg (2 / δ))]
      _ = l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δ) X ω -
            condCostOfCapitalVaR P mHt η (α + δ) X ω) +
          (2 / δ) * l2Norm P (fun ω ↦ Xn n ω - X ω) := by
          rw [abs_of_pos htwo_pos]
      _ < ε := by
          have : (2 / δ) * l2Norm P (fun ω ↦ Xn n ω - X ω) <
              ε - l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δ) X ω -
                condCostOfCapitalVaR P mHt η (α + δ) X ω) := by
            calc (2 / δ) * l2Norm P (fun ω ↦ Xn n ω - X ω)
                < (2 / δ) * ((δ / 2) * (ε - l2Norm P (fun ω ↦
                    condCostOfCapitalVaR P mHt η (α - δ) X ω -
                    condCostOfCapitalVaR P mHt η (α + δ) X ω))) :=
                  mul_lt_mul_of_pos_left hn htwo_pos
              _ = ε - l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δ) X ω -
                    condCostOfCapitalVaR P mHt η (α + δ) X ω) := by
                  field_simp [hδ_pos.ne']
          linarith
  let δ₀ : ℝ := min (α / 2) ((1 - α) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hα.1) (half_pos (sub_pos.mpr hα.2))
  have hδ₀_lt1 : δ₀ < α := (min_le_left _ _).trans_lt (half_lt_self hα.1)
  have hδ₀_lt2 : δ₀ < 1 - α := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hα.2))
  let δSeq : ℕ → ℝ := fun k ↦ δ₀ / ((k : ℝ) + 1)
  have hδSeq_pos : ∀ k, 0 < δSeq k := fun k ↦ div_pos hδ₀_pos (by positivity)
  have hδSeq_le_δ₀ : ∀ k, δSeq k ≤ δ₀ := fun k ↦
    div_le_self hδ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hdom_L2 : MemLp (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δ₀) X ω -
      condCostOfCapitalVaR P mHt η (α + δ₀) X ω) 2 P :=
    (condCostOfCapitalVaR_inCondL2 P hm η hX ⟨by linarith, by linarith⟩).2.sub
      (condCostOfCapitalVaR_inCondL2 P hm η hX ⟨by linarith, by linarith⟩).2
  have hband_tendsto : Tendsto (fun k : ℕ ↦
      l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δSeq k) X ω -
        condCostOfCapitalVaR P mHt η (α + δSeq k) X ω)) atTop (𝓝 0) := by
    simp only [l2Norm]
    rw [← Real.sqrt_zero]
    refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    have hdom_zero :
        Tendsto (fun k : ℕ ↦
          ∫ ω, (condCostOfCapitalVaR P mHt η (α - δSeq k) X ω -
            condCostOfCapitalVaR P mHt η (α + δSeq k) X ω) ^ 2 ∂P)
          atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ (condCostOfCapitalVaR P mHt η (α - δ₀) X ω -
          condCostOfCapitalVaR P mHt η (α + δ₀) X ω) ^ 2)
        (fun k ↦ (integrable_sq_of_memLp_two'
          ((condCostOfCapitalVaR_inCondL2 P hm η hX
            ⟨by linarith [hδSeq_pos k, hδSeq_le_δ₀ k],
              by linarith [hδSeq_pos k, hδSeq_le_δ₀ k]⟩).2.sub
           (condCostOfCapitalVaR_inCondL2 P hm η hX
            ⟨by linarith [hδSeq_pos k, hδSeq_le_δ₀ k],
              by linarith [hδSeq_pos k, hδSeq_le_δ₀ k]⟩).2)).aestronglyMeasurable)
        (integrable_sq_of_memLp_two' hdom_L2) ?_ ?_
      · intro k
        have hk_pos := hδSeq_pos k
        have hk_le := hδSeq_le_δ₀ k
        have h1 := condCostOfCapitalVaR_antitone_alpha P hm hη hX_int
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith : α - δ₀ ≤ α - δSeq k)
        have h2 := condCostOfCapitalVaR_antitone_alpha P hm hη hX_int
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith : α - δSeq k ≤ α + δSeq k)
        have h3 := condCostOfCapitalVaR_antitone_alpha P hm hη hX_int
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith : α + δSeq k ≤ α + δ₀)
        filter_upwards [h1, h2, h3] with ω ha hb hc
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith)
      · have h_all_anti : ∀ᵐ ω ∂P, ∀ k : ℕ,
            condCostOfCapitalVaR P mHt η (α + δSeq k) X ω ≤
              condCostOfCapitalVaR P mHt η (α - δSeq k) X ω := by
          rw [ae_all_iff]; intro k
          have hk_pos := hδSeq_pos k
          have hk_le := hδSeq_le_δ₀ k
          exact condCostOfCapitalVaR_antitone_alpha P hm hη hX_int
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have h_all_ce_mono : ∀ᵐ ω ∂P, ∀ k : ℕ,
            P[fun ω' ↦ max (condVaR P mHt (-X) (α + δSeq k) ω' - X ω') 0 | mHt] ω ≤
              P[fun ω' ↦ max (condVaR P mHt (-X) (α - δSeq k) ω' - X ω') 0 | mHt] ω := by
          rw [ae_all_iff]; intro k
          have hk_pos := hδSeq_pos k
          have hk_le := hδSeq_le_δ₀ k
          have hR1 := condVaR_neg_integrable P hm hX_int
            (β := α + δSeq k) ⟨by linarith, by linarith⟩
          have hR2 := condVaR_neg_integrable P hm hX_int
            (β := α - δSeq k) ⟨by linarith, by linarith⟩
          refine condExp_mono
            ((hR1.sub hX_int).sup (integrable_const 0))
            ((hR2.sub hX_int).sup (integrable_const 0))
            (ae_of_all P fun ω' ↦ ?_)
          have hleR := condVaR_neg_antitone_alpha P mHt X
            (α₁ := α - δSeq k) (α₂ := α + δSeq k)
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) ω'
          exact max_le_max_right 0 (sub_le_sub_right hleR _)
        filter_upwards [hcont, h_all_anti, h_all_ce_mono] with ω hcont_ω hanti_ω hce_ω
        have hδSeq_zero : Tendsto δSeq atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlim_plus : Tendsto (fun k ↦ condVaR P mHt (-X) (α + δSeq k) ω) atTop
            (𝓝 (condVaR P mHt (-X) α ω)) :=
          hcont_ω.tendsto.comp (by simpa using tendsto_const_nhds.add hδSeq_zero)
        have hlim_minus : Tendsto (fun k ↦ condVaR P mHt (-X) (α - δSeq k) ω) atTop
            (𝓝 (condVaR P mHt (-X) α ω)) :=
          hcont_ω.tendsto.comp (by simpa using tendsto_const_nhds.sub hδSeq_zero)
        have hvar_diff : Tendsto (fun k ↦
            condVaR P mHt (-X) (α - δSeq k) ω - condVaR P mHt (-X) (α + δSeq k) ω) atTop (𝓝 0) := by
          simpa using hlim_minus.sub hlim_plus
        have hsq_tendsto : Tendsto (fun k ↦
            (condVaR P mHt (-X) (α - δSeq k) ω - condVaR P mHt (-X) (α + δSeq k) ω) ^ 2)
            atTop (𝓝 0) := by
          simpa using hvar_diff.pow 2
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsq_tendsto
        have hk_pos := hδSeq_pos k
        have hk_le := hδSeq_le_δ₀ k
        have hphi_nonneg : 0 ≤ condCostOfCapitalVaR P mHt η (α - δSeq k) X ω -
            condCostOfCapitalVaR P mHt η (α + δSeq k) X ω := sub_nonneg.mpr (hanti_ω k)
        have hphi_le : condCostOfCapitalVaR P mHt η (α - δSeq k) X ω -
            condCostOfCapitalVaR P mHt η (α + δSeq k) X ω ≤
            condVaR P mHt (-X) (α - δSeq k) ω - condVaR P mHt (-X) (α + δSeq k) ω := by
          simp only [condCostOfCapitalVaR_def]
          have hce_diff : 0 ≤ (1 / (1 + η)) *
              (P[fun ω' ↦ max (condVaR P mHt (-X) (α - δSeq k) ω' - X ω') 0 | mHt] ω -
               P[fun ω' ↦ max (condVaR P mHt (-X) (α + δSeq k) ω' - X ω') 0 | mHt] ω) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr (hce_ω k))
          linarith
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg hphi_nonneg, abs_of_nonneg (hphi_nonneg.trans hphi_le)]
          exact hphi_le)
    simpa using hdom_zero
  have hl2_out : Tendsto (fun n ↦
      l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η α (Xn n) ω -
        condCostOfCapitalVaR P mHt η α X ω)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hband_tendsto ε hε
    have hK_lt : l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δSeq K) X ω -
        condCostOfCapitalVaR P mHt η (α + δSeq K) X ω) < ε := by
      have h := hK K le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (l2Norm_nonneg _ _)] at h
    have hk_pos := hδSeq_pos K
    have hk_le := hδSeq_le_δ₀ K
    refine eventually_atTop.mp ?_
    filter_upwards [hband_bound hk_pos (hk_le.trans_lt hδ₀_lt1) (hk_le.trans_lt hδ₀_lt2)
      ε hε hK_lt] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (l2Norm_nonneg _ _)]
    exact hn
  have hsq_eq : (fun n ↦
      ∫ ω, (condCostOfCapitalVaR P mHt η α (Xn n) ω -
        condCostOfCapitalVaR P mHt η α X ω) ^ 2 ∂P) =
      fun n ↦ (l2Norm P (fun ω ↦ condCostOfCapitalVaR P mHt η α (Xn n) ω -
        condCostOfCapitalVaR P mHt η α X ω)) ^ 2 := by
    ext n
    simp only [l2Norm]
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hsq_eq]
  have hpow0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [← hpow0]
  exact (continuous_pow 2).continuousAt.tendsto.comp hl2_out

end VaRBoundsAndContinuity

end Papers.arxiv_2101_10947

