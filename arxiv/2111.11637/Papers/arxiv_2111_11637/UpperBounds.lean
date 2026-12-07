module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.Decomposition

import PaperLib.InformationTheory.KullbackLeibler.Gaussian

/-!
# SISO, MISO, and Maximum-Variance Upper Bounds for Optical Intensity Channels

This module formalizes the SISO/MISO relaxation upper bounds (`BCMC:SISO_Ubd`, `BCMC:MISO_Ubd`)
and the maximum-variance upper bounds (`ecmc:max-var-bnd`, `bcmc:max-var-bnd`) of Section V-B and
Appendix B of:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

It also provides a concrete counterexample disproving the literal unguarded threshold formula
`rawOptThresholdB` in Theorem `bcmc:max-var-bnd` (`disproof_raw_bcmc_max_var_bnd`, logged in
`README.md#formalization-notes`), alongside the repaired bound `bcCapacity_le_maxVarB`.

## Main declarations

* `ecCapacity_le_siso`, `bcCapacity_le_siso`: SISO capacity upper bounds (`BCMC:SISO_Ubd`,
  `eq:56`, `eq:57`)
* `btaCapacity_monotone`, `btaCapacity_eq_half_of_ge_half`, `bcCapacity_le_bta`,
  `ecCapacity_le_bta`: MISO total-average capacity upper bounds (`BCMC:MISO_Ubd`, `eq:50`, `eq:51`)
* `ecCapacity_le_maxVarE`: EC-OIC maximum-variance upper bound (`ecmc:max-var-bnd`,
  `eq:maxvar_ecmc`)
* `branchVarB_eq_maxVarE_min`, `maxVarE_min_le_maxVarB`, `bcCapacity_le_maxVarB`:
  repaired BC-OIC maximum-variance upper bound (`bcmc:max-var-bnd`, `eq:maxvar_bcmc`)
* `disproof_raw_bcmc_max_var_bnd`: disproof of the unguarded literal `rawOptThresholdB` formula
  under all standing hypotheses

## Source correspondence

* Section V-B.1 and V-B.2 (`revisionV3_black.tex:931-1002`)
* Appendix B (`app:max-var-bnd`, `revisionV3_black.tex:1733-1795`)

## Formalization notes

See `README.md#formalization-notes` for the Case-1 discrepancy in Theorem `bcmc:max-var-bnd`
(`eq:maxvar_bcmc`, `eq:opt-beta`).
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal

private lemma measurableSet_unitCube_ub (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : {x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} =
      Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma integrable_coord_ub {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (k : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ x k) μ :=
  Integrable.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 <|
    hsupp.mono fun x hx ↦ by rw [Real.norm_of_nonneg (hx k).1]; exact (hx k).2

private lemma isGainVector_fin1_one : IsGainVector (fun _ : Fin 1 ↦ (1 : ℝ)) :=
  isGainVector_iff.mpr ⟨fun _ ↦ one_pos, by simp⟩

private lemma dot_mem_Icc {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsIntensityVector α) : (∑ i, h i * α i) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh.pos i).le (hα.mem_Icc i).1,
   (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hα.mem_Icc i).2 (hh.pos i).le).trans_eq
     (by simp [hh.sum_eq_one])⟩

/-! ### SISO Upper Bounds (`BCMC:SISO_Ubd`, `revisionV3_black.tex:931-943`) -/

private lemma map_gainDot_fin1_props {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (σ : ℝ) :
    let f : (Fin n → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ ∑ i, h i * x i
    let ν : Measure (Fin 1 → ℝ) := μ.map f
    IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, ∀ j : Fin 1, y j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : Fin 1, ∫ y, y j ∂ν = ∑ i, h i * ∫ x, x i ∂μ) ∧
      channelMutualInfo ν (misoAwgnKernel (fun _ : Fin 1 ↦ 1) σ) =
        channelMutualInfo μ (misoAwgnKernel h σ) := by
  intro f ν
  have hf : Measurable f := measurable_pi_iff.mpr fun _ ↦
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance, ?_, ?_, ?_⟩
  · refine (ae_map_iff hf.aemeasurable (measurableSet_unitCube_ub 1)).mpr ?_
    filter_upwards [hsupp] with x hx _
    exact ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh.pos i).le (hx i).1,
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i).2 (hh.pos i).le).trans_eq
        (by simp [hh.sum_eq_one])⟩
  · intro j
    rw [integral_map hf.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
    change ∫ x, ∑ i, h i * x i ∂μ = _
    rw [integral_finsetSum _ fun i _ ↦ (integrable_coord_ub hsupp i).const_mul (h i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (h i) _
  · rw [channelMutualInfo_misoAwgnKernel_eq, channelMutualInfo_misoAwgnKernel_eq]
    congr 1
    have hm1 : Measurable fun y : Fin 1 → ℝ ↦ ∑ j : Fin 1, (1 : ℝ) * y j :=
      Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    dsimp only [ν]; rw [Measure.map_map hm1 hf]; congr 1; ext x; simp [f]

/-- SISO upper bound for EC-OIC (`BCMC:SISO_Ubd`, `eq:56`, `revisionV3_black.tex:931-935`):
`C_E(h, α, σ) ≤ C_E(1, min (hᵀ α) (1 - hᵀ α), σ)`. -/
theorem ecCapacity_le_siso {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsIntensityVector α) {σ : ℝ} (hσ : 0 < σ) :
    ecCapacity h α σ ≤
      ecCapacity (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ min (∑ i, h i * α i) (1 - ∑ i, h i * α i)) σ := by
  have hh1 := isGainVector_fin1_one
  have hle : ecCapacity h α σ ≤
      ecCapacity (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ ∑ i, h i * α i) σ := by
    rw [ecCapacity_def, ecCapacity_def]
    refine csSup_le_csSup (bddAbove_ecCapacity hh1 _ hσ)
      ⟨_, ⟨prodBernoulliLaw α, isEqualCostLaw_prodBernoulliLaw hα, rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    obtain ⟨hprob, hsupp, hmean, hmi⟩ := map_gainDot_fin1_props hh hμ.ae_mem_Icc σ
    exact ⟨_, isEqualCostLaw_iff.mpr ⟨hprob, hsupp, fun j ↦ (hmean j).trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [hμ.integral_eq i])⟩, congrArg ENNReal.toReal hmi⟩
  rcases le_total (∑ i, h i * α i) (1 - ∑ i, h i * α i) with hmin | hmin
  · rwa [show (fun _ : Fin 1 ↦ min (∑ i, h i * α i) (1 - ∑ i, h i * α i)) =
      fun _ ↦ ∑ i, h i * α i from funext fun _ ↦ min_eq_left hmin]
  · rw [ecCapacity_one_sub hh1 (isIntensityVector_iff.mpr fun _ ↦ dot_mem_Icc hh hα) hσ] at hle
    rwa [show (fun _ : Fin 1 ↦ min (∑ i, h i * α i) (1 - ∑ i, h i * α i)) =
      fun i : Fin 1 ↦ 1 - (fun _ : Fin 1 ↦ ∑ j, h j * α j) i from
      funext fun _ ↦ min_eq_right hmin]

/-- SISO upper bound for BC-OIC (`BCMC:SISO_Ubd`, `eq:57`, `revisionV3_black.tex:936-940`):
`C_B(h, α, σ) ≤ C_B(1, min (hᵀ α) (1 / 2), σ)`. -/
theorem bcCapacity_le_siso {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsIntensityVector α) {σ : ℝ} (hσ : 0 < σ) :
    bcCapacity h α σ ≤
      bcCapacity (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ min (∑ i, h i * α i) (1 / 2)) σ := by
  have hh1 := isGainVector_fin1_one
  have hle : bcCapacity h α σ ≤
      bcCapacity (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ ∑ i, h i * α i) σ := by
    rw [bcCapacity_def, bcCapacity_def]
    refine csSup_le_csSup (bddAbove_bcCapacity hh1 _ hσ)
      ⟨_, ⟨prodBernoulliLaw α,
        isBoundedCostLaw_of_isEqualCostLaw (isEqualCostLaw_prodBernoulliLaw hα), rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    obtain ⟨hprob, hsupp, hmean, hmi⟩ := map_gainDot_fin1_props hh hμ.ae_mem_Icc σ
    exact ⟨_, isBoundedCostLaw_iff.mpr ⟨hprob, hsupp, fun j ↦ (hmean j).symm ▸
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hμ.integral_le i) (hh.pos i).le⟩,
      congrArg ENNReal.toReal hmi⟩
  rcases le_total (∑ i, h i * α i) (1 / 2) with hmin | hmin
  · rwa [show (fun _ : Fin 1 ↦ min (∑ i, h i * α i) (1 / 2)) =
      fun _ ↦ ∑ i, h i * α i from funext fun _ ↦ min_eq_left hmin]
  · rw [bcCapacity_eq_half_of_ge_half hh1
      (isIntensityVector_iff.mpr fun _ ↦ dot_mem_Icc hh hα) (fun _ ↦ hmin) hσ] at hle
    rwa [show (fun _ : Fin 1 ↦ min (∑ i, h i * α i) (1 / 2)) =
      fun _ ↦ 1 / 2 from funext fun _ ↦ min_eq_right hmin]

/-! ### MISO Total-Average Upper Bounds (`BCMC:MISO_Ubd`, `revisionV3_black.tex:950-965`) -/

theorem btaCapacity_nonneg {n : ℕ} (h : Fin n → ℝ) (αTot σ : ℝ) :
    0 ≤ btaCapacity h αTot σ := by
  rw [btaCapacity_def]; exact Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ ENNReal.toReal_nonneg

/-- Deterministic zero-intensity signal satisfies `IsTotalAverageLaw n αTot` whenever
`0 ≤ αTot`. -/
theorem isTotalAverageLaw_dirac_zero (n : ℕ) {αTot : ℝ} (hα : 0 ≤ αTot) :
    IsTotalAverageLaw n αTot (Measure.dirac 0) := by
  rw [isTotalAverageLaw_iff]
  refine ⟨inferInstance, ?_, by simp [hα]⟩
  rw [ae_iff, show {a : Fin n → ℝ | ¬ ∀ k, a k ∈ Set.Icc (0 : ℝ) 1} =
    ({x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1})ᶜ from rfl,
    Measure.dirac_apply' _ (measurableSet_unitCube_ub n).compl]
  simp

/-- Monotonicity of `btaCapacity` in the total average intensity bound `αTot`. -/
theorem btaCapacity_monotone {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {α₁ α₂ σ : ℝ} (hα : α₁ ≤ α₂) (hσ : 0 < σ) :
    btaCapacity h α₁ σ ≤ btaCapacity h α₂ σ := by
  rw [btaCapacity_def, btaCapacity_def]
  by_cases hne : ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
      {μ | IsTotalAverageLaw n α₁ μ}).Nonempty
  · refine csSup_le_csSup (bddAbove_btaCapacity hh α₂ hσ) hne ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨μ, isTotalAverageLaw_iff.mpr
      ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, hμ.integral_sum_le.trans hα⟩, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ ENNReal.toReal_nonneg

private noncomputable def vecOneSubUB {n : ℕ} : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun x i := 1 - x i
  invFun x i := 1 - x i
  left_inv x := by ext i; ring
  right_inv x := by ext i; ring
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)

private noncomputable def scalarOneSubUB : ℝ ≃ᵐ ℝ where
  toFun y := 1 - y
  invFun y := 1 - y
  left_inv y := by ring
  right_inv y := by ring
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

/-- Saturation of `btaCapacity` above `n / 2` (`revisionV3_black.tex:964`):
`C_{B-TA}(h, αTot, σ) = C_{B-TA}(h, n / 2, σ)` whenever `n / 2 ≤ αTot`. -/
theorem btaCapacity_eq_half_of_ge_half {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {αTot σ : ℝ} (hα : (n : ℝ) / 2 ≤ αTot) (hσ : 0 < σ) :
    btaCapacity h αTot σ = btaCapacity h ((n : ℝ) / 2) σ := by
  refine le_antisymm ?_ (btaCapacity_monotone hh hα hσ)
  rw [btaCapacity_def, btaCapacity_def]
  refine csSup_le ⟨_, ⟨Measure.dirac 0,
    isTotalAverageLaw_dirac_zero n (le_trans (by positivity) hα), rfl⟩⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let μr : Measure (Fin n → ℝ) := μ.map vecOneSubUB
  have : IsProbabilityMeasure μr :=
    (Measure.isProbabilityMeasure_map_iff vecOneSubUB.measurable.aemeasurable).mpr inferInstance
  let a : ℝ≥0 := (2⁻¹ : ℝ≥0)
  have ha : a + a = 1 := by ext; norm_num [a]
  let μm : Measure (Fin n → ℝ) := (a : ℝ≥0∞) • μ + (a : ℝ≥0∞) • μr
  have : IsProbabilityMeasure μm := ⟨by
    simp only [μm, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.coe_add, ha, ENNReal.coe_one]⟩
  have hsupp_r : ∀ᵐ x ∂μr, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff vecOneSubUB.measurable.aemeasurable (measurableSet_unitCube_ub n)).mpr <|
      hμ.ae_mem_Icc.mono fun x hx k ↦ ⟨sub_nonneg.mpr (hx k).2, sub_le_self 1 (hx k).1⟩
  have hsupp_m : ∀ᵐ x ∂μm, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; simp only [μm, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero,
      ae_iff.mp hμ.ae_mem_Icc, ae_iff.mp hsupp_r, or_true, and_self]
  have hint1 : Integrable (fun x : Fin n → ℝ ↦ ∑ k, x k) μ :=
    integrable_finsetSum _ fun k _ ↦ integrable_coord_ub hμ.ae_mem_Icc k
  have hint2 : Integrable (fun x : Fin n → ℝ ↦ ∑ k, x k) μr :=
    integrable_finsetSum _ fun k _ ↦ integrable_coord_ub hsupp_r k
  have hsum_r : ∫ x, ∑ k, x k ∂μr = (n : ℝ) - ∫ x, ∑ k, x k ∂μ := by
    rw [integral_map vecOneSubUB.measurable.aemeasurable
      (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).aestronglyMeasurable,
      show (fun x : Fin n → ℝ ↦ ∑ k : Fin n, vecOneSubUB x k) = fun x ↦ (n : ℝ) - ∑ k, x k from
        funext fun x ↦ by simp [vecOneSubUB, Finset.sum_sub_distrib],
      integral_sub (integrable_const _) hint1, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsum_m : ∫ x, ∑ k, x k ∂μm ≤ (n : ℝ) / 2 := by
    simp only [μm]
    rw [integral_add_measure (hint1.smul_measure ENNReal.coe_ne_top)
      (hint2.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure,
      smul_eq_mul, smul_eq_mul, ENNReal.coe_toReal, hsum_r, show (a : ℝ) = 1 / 2 by norm_num [a]]
    linarith
  have hconc := le_channelMutualInfo_smul_add_smul μ μr (misoAwgnKernel h σ) ha
  rw [channelMutualInfo_map_equiv vecOneSubUB scalarOneSubUB μ (misoAwgnKernel h σ)
    (misoAwgnKernel h σ) fun x ↦ by
      rw [misoAwgnKernel_apply, misoAwgnKernel_apply,
        show (scalarOneSubUB : ℝ → ℝ) = fun y ↦ 1 - y from rfl, gaussianReal_map_const_sub]
      congr 1; simp [vecOneSubUB, mul_sub, Finset.sum_sub_distrib, hh.sum_eq_one]] at hconc
  have hle_mi : channelMutualInfo μ (misoAwgnKernel h σ) ≤
      channelMutualInfo μm (misoAwgnKernel h σ) :=
    (calc channelMutualInfo μ (misoAwgnKernel h σ)
        = ((a : ℝ≥0∞) + (a : ℝ≥0∞)) * channelMutualInfo μ (misoAwgnKernel h σ) := by
            rw [← ENNReal.coe_add, ha, ENNReal.coe_one, one_mul]
      _ = _ := add_mul _ _ _).trans_le hconc
  have hfin_m : channelMutualInfo μm (misoAwgnKernel h σ) ≠ ⊤ :=
    ((channelMutualInfo_misoAwgnKernel_le hh hsupp_m hσ).trans_lt ENNReal.ofReal_lt_top).ne
  exact (ENNReal.toReal_mono hfin_m hle_mi).trans (le_csSup
    (bddAbove_btaCapacity hh ((n : ℝ) / 2) hσ)
    ⟨μm, isTotalAverageLaw_iff.mpr ⟨inferInstance, hsupp_m, hsum_m⟩, rfl⟩)

/-- MISO total-average upper bound for BC-OIC (`BCMC:MISO_Ubd`, `eq:51`,
`revisionV3_black.tex:955-958`):
`C_B(h, α, σ) ≤ C_{B-TA}(h, min (∑ i, α_i) (n / 2), σ)`. -/
theorem bcCapacity_le_bta {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsIntensityVector α) {σ : ℝ} (hσ : 0 < σ) :
    bcCapacity h α σ ≤ btaCapacity h (min (∑ i, α i) ((n : ℝ) / 2)) σ := by
  have hle : bcCapacity h α σ ≤ btaCapacity h (∑ i, α i) σ := by
    rw [bcCapacity_def, btaCapacity_def]
    refine csSup_le_csSup (bddAbove_btaCapacity hh _ hσ)
      ⟨_, ⟨prodBernoulliLaw α,
        isBoundedCostLaw_of_isEqualCostLaw (isEqualCostLaw_prodBernoulliLaw hα), rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    refine ⟨μ, isTotalAverageLaw_iff.mpr ⟨inferInstance, hμ.ae_mem_Icc, ?_⟩, rfl⟩
    rw [integral_finsetSum _ fun k _ ↦ integrable_coord_ub hμ.ae_mem_Icc k]
    exact Finset.sum_le_sum fun k _ ↦ hμ.integral_le k
  rcases le_total (∑ i, α i) ((n : ℝ) / 2) with hmin | hmin
  · rwa [min_eq_left hmin]
  · rw [btaCapacity_eq_half_of_ge_half hh hmin hσ] at hle; rwa [min_eq_right hmin]

/-- MISO total-average upper bound for EC-OIC (`BCMC:MISO_Ubd`, `eq:50`,
`revisionV3_black.tex:951-954`):
`C_E(h, α, σ) ≤ C_{B-TA}(h, min (∑ i, α_i) (min (n - ∑ i, α_i) (n / 2)), σ)`. -/
theorem ecCapacity_le_bta {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsIntensityVector α) {σ : ℝ} (hσ : 0 < σ) :
    ecCapacity h α σ ≤
      btaCapacity h (min (∑ i, α i) (min ((n : ℝ) - ∑ i, α i) ((n : ℝ) / 2))) σ := by
  rcases le_total (∑ i, α i) ((n : ℝ) - ∑ i, α i) with hle | hle
  · have hhalf : ∑ i, α i ≤ (n : ℝ) / 2 := by linarith
    rw [min_eq_left (le_min hle hhalf), ← min_eq_left hhalf]
    exact (ecCapacity_le_bcCapacity hh hα hσ).trans (bcCapacity_le_bta hh hα hσ)
  · have hsum_sub : ∑ i : Fin n, (1 - α i) = (n : ℝ) - ∑ i : Fin n, α i := by
      simp [Finset.sum_sub_distrib]
    have hhalf : (n : ℝ) - ∑ i, α i ≤ (n : ℝ) / 2 := by linarith
    have hα' : IsIntensityVector (fun i ↦ 1 - α i) := isIntensityVector_iff.mpr fun i ↦
      ⟨sub_nonneg.mpr (hα.mem_Icc i).2, sub_le_self 1 (hα.mem_Icc i).1⟩
    rw [show min (∑ i, α i) (min ((n : ℝ) - ∑ i, α i) ((n : ℝ) / 2)) =
      min (∑ i, (1 - α i)) ((n : ℝ) / 2) by rw [hsum_sub, min_eq_left hhalf, min_eq_right hle],
      ecCapacity_one_sub hh hα hσ]
    exact (ecCapacity_le_bcCapacity hh hα' hσ).trans (bcCapacity_le_bta hh hα' hσ)

/-! ### Maximum-Variance Upper Bound for EC-OIC (`ecmc:max-var-bnd`) -/

private lemma channelMutualInfo_sisoAwgnKernel_le_log_variance {ν : Measure ℝ}
    (hν : IsUnitSupportLaw ν) {σ : ℝ} (hσ : 0 < σ) :
    (channelMutualInfo ν (sisoAwgnKernel σ)).toReal ≤
      2⁻¹ * Real.log (1 + Var[id; ν] / σ ^ 2) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let m := ∫ s, s ∂ν; let v := Var[id; ν]
  let vσ : ℝ≥0 := (σ ^ 2).toNNReal; let v₀ : ℝ≥0 := (v + σ ^ 2).toNNReal
  have hv_nn : 0 ≤ v := variance_nonneg id ν
  have hvσ_ne : vσ ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hv₀_ne : v₀ ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hvσ_val : (vσ : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hv₀_val : (v₀ : ℝ) = v + σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  let g : ℝ → ℝ := fun s ↦ 2⁻¹ * (Real.log ((v₀ : ℝ) / vσ) + ((vσ : ℝ) + (s - m) ^ 2) / v₀ - 1)
  have hint_sq : Integrable (fun s ↦ (s - m) ^ 2) ν :=
    integrable_sub_sq_of_memLp_two hν.memLp_id_two m
  have hint_frac : Integrable (fun s ↦ ((vσ : ℝ) + (s - m) ^ 2) / v₀) ν :=
    ((integrable_const _).add hint_sq).div_const _
  have hadd_int : Integrable (fun s ↦ Real.log ((v₀ : ℝ) / vσ) +
      ((vσ : ℝ) + (s - m) ^ 2) / v₀) ν := (integrable_const _).add hint_frac
  have hg_integral : ∫ s, g s ∂ν = 2⁻¹ * Real.log (1 + v / σ ^ 2) := by
    have hsq_int : ∫ s, (s - m) ^ 2 ∂ν = v := by
      rw [integral_sub_sq_eq_variance_add_sq hν.memLp_id_two m]; simp [m, v]
    have hfrac : ∫ s, ((vσ : ℝ) + (s - m) ^ 2) / v₀ ∂ν = 1 := by
      rw [integral_div, integral_add (integrable_const _) hint_sq,
        integral_const, probReal_univ, smul_eq_mul, one_mul, hsq_int, hvσ_val, hv₀_val]
      field_simp [(by positivity : σ ^ 2 + v ≠ 0)]; ring
    rw [integral_const_mul, integral_sub hadd_int (integrable_const 1),
      integral_add (integrable_const _) hint_frac, integral_const, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hfrac, smul_eq_mul, mul_one, add_sub_cancel_right]
    congr 2; rw [hv₀_val, hvσ_val]; field_simp [(sq_pos_of_pos hσ).ne']; ring
  have hg_int : Integrable g ν := by
    simpa [g] using (hadd_int.sub (integrable_const 1)).const_mul 2⁻¹
  have hkl_int : ∫⁻ s, ENNReal.ofReal (g s) ∂ν = ENNReal.ofReal (∫ s, g s ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_of_all _ fun s ↦ by
        rw [show g s = (klDiv (gaussianReal s vσ) (gaussianReal m v₀)).toReal from
          (toReal_klDiv_gaussianReal s m hvσ_ne hv₀_ne).symm]; exact ENNReal.toReal_nonneg)).symm
  have hle_kl := channelMutualInfo_le_lintegral_klDiv ν (sisoAwgnKernel σ) (gaussianReal m v₀)
  rw [show (fun s ↦ klDiv (sisoAwgnKernel σ s) (gaussianReal m v₀)) =
      fun s ↦ ENNReal.ofReal (g s) from funext fun s ↦ by
        rw [sisoAwgnKernel_apply, klDiv_gaussianReal s m hvσ_ne hv₀_ne],
    hkl_int, hg_integral] at hle_kl
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))) hle_kl

/-- Maximum-variance upper bound for the EC-OIC (`ecmc:max-var-bnd`, `eq:maxvar_ecmc`,
`revisionV3_black.tex:970-980, 1733-1745`):
`C_E(h, α, σ) ≤ (1 / 2) log (1 + V_max^E(h, α) / σ²)`. -/
theorem ecCapacity_le_maxVarE {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {σ : ℝ} (hσ : 0 < σ) :
    ecCapacity h α σ ≤ 2⁻¹ * Real.log (1 + maxVarE h α / σ ^ 2) := by
  rw [ecCapacity_def]
  refine csSup_le
    ⟨_, ⟨prodBernoulliLaw α, isEqualCostLaw_prodBernoulliLaw hα.isIntensityVector, rfl⟩⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let ν : Measure ℝ := μ.map fun x : Fin n → ℝ ↦ ∑ i, h i * x i
  have hν : IsUnitSupportLaw ν := isUnitSupportLaw_map_gainDot hh hμ.ae_mem_Icc
  have hmean : ∫ s, s ∂ν = ∑ i : Fin n, h i * α i := by
    have hdot_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ i, h i * x i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
    dsimp only [ν]
    rw [integral_map (f := fun s : ℝ ↦ s) hdot_meas.aemeasurable
      measurable_id.aestronglyMeasurable]
    change ∫ x, ∑ i : Fin n, h i * x i ∂μ = ∑ i : Fin n, h i * α i
    rw [integral_finsetSum _ fun i _ ↦ (integrable_coord_ub hμ.ae_mem_Icc i).const_mul (h i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hμ.integral_eq i]
  have hcx := ((thm_main hh hα hν hmean).out 1 3).mp (isDecomposable_iff.mpr ⟨μ, hμ, rfl⟩)
  have hvar_le : Var[id; ν] ≤ maxVarE h α :=
    (variance_le_of_convexOrder hν (isUnitSupportLaw_maxConvexMeasure hh hα) hcx).trans_eq
      (variance_maxConvexMeasure hh hα)
  dsimp only; rw [channelMutualInfo_misoAwgnKernel_eq h σ μ]
  refine (channelMutualInfo_sisoAwgnKernel_le_log_variance hν hσ).trans ?_
  have hpos_arg : 0 < 1 + Var[id; ν] / σ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (variance_nonneg _ _) (sq_nonneg σ))
  gcongr

/-! ### Maximum-Variance Upper Bound for BC-OIC (`bcmc:max-var-bnd`) and Erratum Disproof -/

private lemma thresholdCard_le_dim {n : ℕ} (α : Fin n → ℝ) (β : ℝ) : thresholdCard α β ≤ n := by
  rw [thresholdCard_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

private lemma thresholdCard_lt_iff {n : ℕ} {α : Fin n → ℝ} (hα : Antitone α) (β : ℝ)
    (i : Fin n) : (i : ℕ) < thresholdCard α β ↔ β ≤ α i := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ β ≤ α j
  rw [thresholdCard_def]
  have hlow : ∀ j ∈ S, ∀ m : Fin n, m ≤ j → m ∈ S := fun j hj m hmj ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans (hα hmj)
  constructor
  · intro hi; by_contra hiS
    have hcard := Finset.card_le_card (fun j hj ↦ Finset.mem_Iio.mpr <| by
      by_contra hij; exact hiS (Finset.mem_filter.mp (hlow j hj i (not_lt.mp hij))).2)
    rw [Fin.card_Iio] at hcard; change (i : ℕ) < S.card at hi; omega
  · intro hiS
    have hcard := Finset.card_le_card
      (fun j hj ↦ hlow i (by simp [S, hiS]) j (Finset.mem_Iic.mp hj))
    rw [Fin.card_Iic] at hcard; change (i : ℕ) < S.card; omega

private lemma thresholdCard_pos_of_le {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} {β : ℝ}
    (hβ : β ≤ α ⟨0, hn⟩) : 0 < thresholdCard α β := by
  rw [thresholdCard_def, Finset.card_pos]; exact ⟨⟨0, hn⟩, by simp [hβ]⟩

private lemma thresholdCard_antitone {n : ℕ} (α : Fin n → ℝ) :
    Antitone (thresholdCard α) := fun _ _ h12 ↦ by
  rw [thresholdCard_def, thresholdCard_def]
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact h12.trans hk

private noncomputable def branchQuad {n : ℕ} (h α : Fin n → ℝ) (k : ℕ) (β : ℝ) : ℝ :=
  (partialGainSum h k) ^ 2 * β * (1 - β) +
    2 * partialGainSum h k * (1 - partialGainSum h k) * residualMean h α k * (1 - β) +
    ∑ i : Fin n, ∑ j : Fin n,
      if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then h i * h j * (min (α i) (α j) - α i * α j) else 0

private noncomputable def branchDeriv {n : ℕ} (h α : Fin n → ℝ) (k : ℕ) (β : ℝ) : ℝ :=
  partialGainSum h k * (1 - 2 * β) - 2 * (1 - partialGainSum h k) * residualMean h α k

private lemma maxVarE_min_eq_branchQuad {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    {k : ℕ} {β : ℝ} (h1 : ∀ i : Fin n, (i : ℕ) < k → β ≤ α i)
    (h2 : ∀ i : Fin n, k ≤ (i : ℕ) → α i ≤ β) :
    maxVarE h (fun i ↦ min β (α i)) = branchQuad h α k β := by
  have hterm : ∀ i j : Fin n,
      h i * h j * (min (min β (α i)) (min β (α j)) - min β (α i) * min β (α j)) =
        (if (i : ℕ) < k ∧ (j : ℕ) < k then h i * h j * (β * (1 - β)) else 0) +
        (if (i : ℕ) < k ∧ k ≤ (j : ℕ) then h i * (h j * α j * (1 - β)) else 0) +
        (if k ≤ (i : ℕ) ∧ (j : ℕ) < k then h j * (h i * α i * (1 - β)) else 0) +
        (if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then
          h i * h j * (min (α i) (α j) - α i * α j) else 0) := by
    intro i j; by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
    · simp only [hi, hj, show ¬ k ≤ (i : ℕ) by omega, show ¬ k ≤ (j : ℕ) by omega, and_self,
        and_false, false_and, ↓reduceIte, add_zero, min_eq_left (h1 i hi),
        min_eq_left (h1 j hj), min_self]; ring
    · simp only [hi, hj, show ¬ k ≤ (i : ℕ) by omega, Nat.le_of_not_lt hj, and_self, and_true,
        and_false, ↓reduceIte, zero_add, add_zero, min_eq_left (h1 i hi),
        min_eq_right (h2 j (Nat.le_of_not_lt hj))]; ring
    · simp only [hi, hj, Nat.le_of_not_lt hi, show ¬ k ≤ (j : ℕ) by omega, and_self, and_true,
        and_false, ↓reduceIte, zero_add, add_zero, min_eq_right (h2 i (Nat.le_of_not_lt hi)),
        min_eq_left (h1 j hj), min_eq_left (h2 i (Nat.le_of_not_lt hi))]; ring
    · simp only [hi, hj, Nat.le_of_not_lt hi, Nat.le_of_not_lt hj, and_self, and_false,
        false_and, ↓reduceIte, zero_add, min_eq_right (h2 i (Nat.le_of_not_lt hi)),
        min_eq_right (h2 j (Nat.le_of_not_lt hj))]
  rw [maxVarE_def]; simp_rw [hterm, Finset.sum_add_distrib]
  have hS1 : (∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) < k ∧ (j : ℕ) < k then h i * h j * (β * (1 - β)) else 0) =
      (partialGainSum h k) ^ 2 * β * (1 - β) := by
    rw [show (partialGainSum h k) ^ 2 * β * (1 - β) =
      partialGainSum h k * partialGainSum h k * (β * (1 - β)) by ring,
      partialGainSum_def, Finset.sum_mul_sum, Finset.sum_mul]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k <;> simp [hi, hj]
  have hS2 : (∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) < k ∧ k ≤ (j : ℕ) then h i * (h j * α j * (1 - β)) else 0) =
      partialGainSum h k * ((1 - partialGainSum h k) * residualMean h α k) * (1 - β) := by
    rw [residualMean_mul hh α k, partialGainSum_def, Finset.sum_mul_sum, Finset.sum_mul]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : (i : ℕ) < k <;> by_cases hj : k ≤ (j : ℕ) <;> simp [hi, hj]; ring
  have hS3 : (∑ i : Fin n, ∑ j : Fin n,
      if k ≤ (i : ℕ) ∧ (j : ℕ) < k then h j * (h i * α i * (1 - β)) else 0) =
      partialGainSum h k * ((1 - partialGainSum h k) * residualMean h α k) * (1 - β) := by
    rw [Finset.sum_comm]; simpa [and_comm] using hS2
  rw [hS1, hS2, hS3, branchQuad]; ring

/-- Equality between `branchVarB h α β` and `maxVarE h (fun i ↦ min β (α i))` for ordered
intensities (`revisionV3_black.tex:1774-1776`). -/
theorem branchVarB_eq_maxVarE_min {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) (β : ℝ) :
    branchVarB h α β = maxVarE h (fun i ↦ min β (α i)) := by
  rw [branchVarB_def]; symm
  exact (maxVarE_min_eq_branchQuad hh (fun i hi ↦ (thresholdCard_lt_iff hα.antitone β i).mp hi)
    fun i hi ↦ (lt_of_not_ge ((thresholdCard_lt_iff hα.antitone β i).not.mp
      (not_lt.mpr hi))).le).trans rfl

private noncomputable def thresholdPhi {n : ℕ} (h α : Fin n → ℝ) (β : ℝ) : ℝ :=
  branchDeriv h α (thresholdCard α β) β

private lemma thresholdPhi_strictAntiOn {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) :
    StrictAntiOn (thresholdPhi h α) (Set.Iic (α ⟨0, hh.pos_dim⟩)) := by
  intro β₁ _ β₂ hβ₂ h12
  let k₁ := thresholdCard α β₁; let k₂ := thresholdCard α β₂
  let H₁ := partialGainSum h k₁; let H₂ := partialGainSum h k₂
  have hk21 : k₂ ≤ k₁ := thresholdCard_antitone α h12.le
  have hH2_pos : 0 < H₂ :=
    partialGainSum_pos hh (thresholdCard_pos_of_le hh.pos_dim hβ₂) (thresholdCard_le_dim α β₂)
  have hH_diff : H₁ - H₂ = ∑ j : Fin n, if k₂ ≤ (j : ℕ) ∧ (j : ℕ) < k₁ then h j else 0 := by
    simp only [H₁, H₂, partialGainSum_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj1 : (j : ℕ) < k₁ <;> by_cases hj2 : (j : ℕ) < k₂
    · simp [hj1, hj2, (show ¬ k₂ ≤ (j : ℕ) by omega)]
    · have hge : k₂ ≤ (j : ℕ) := Nat.le_of_not_lt hj2
      simp [hj1, hj2, hge]
    · exact absurd (hj2.trans_le hk21) hj1
    · simp [hj1, hj2]
  have hR_diff : (1 - H₂) * residualMean h α k₂ - (1 - H₁) * residualMean h α k₁ =
      ∑ j : Fin n, if k₂ ≤ (j : ℕ) ∧ (j : ℕ) < k₁ then h j * α j else 0 := by
    rw [residualMean_mul hh α k₂, residualMean_mul hh α k₁, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlo : k₂ ≤ (j : ℕ) <;> by_cases hhi : (j : ℕ) < k₁
    · simp [hlo, hhi, (show ¬ k₁ ≤ (j : ℕ) by omega)]
    · have hge : k₁ ≤ (j : ℕ) := Nat.le_of_not_lt hhi
      simp [hlo, hhi, hge]
    · simp [hlo, (show ¬ k₁ ≤ (j : ℕ) by omega)]
    · exfalso; omega
  have hsplit : thresholdPhi h α β₂ - thresholdPhi h α β₁ =
      -2 * H₂ * (β₂ - β₁) - (H₁ - H₂) * (1 - 2 * β₁) -
        2 * ((1 - H₂) * residualMean h α k₂ - (1 - H₁) * residualMean h α k₁) := by
    simp only [thresholdPhi, branchDeriv]
    change H₂ * (1 - 2 * β₂) - 2 * (1 - H₂) * residualMean h α k₂ -
        (H₁ * (1 - 2 * β₁) - 2 * (1 - H₁) * residualMean h α k₁) = _; ring
  rw [hH_diff, hR_diff, Finset.sum_mul, Finset.mul_sum] at hsplit
  have hdiff : thresholdPhi h α β₂ - thresholdPhi h α β₁ = -2 * H₂ * (β₂ - β₁) + ∑ j : Fin n,
      if k₂ ≤ (j : ℕ) ∧ (j : ℕ) < k₁ then h j * (2 * β₁ - 2 * α j - 1) else 0 := by
    rw [hsplit, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    congr 1; rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hterm2 : (∑ j : Fin n, if k₂ ≤ (j : ℕ) ∧ (j : ℕ) < k₁ then
      h j * (2 * β₁ - 2 * α j - 1) else 0) ≤ 0 := Finset.sum_nonpos fun j _ ↦ by
    split_ifs with hj
    · exact mul_nonpos_of_nonneg_of_nonpos (hh.pos j).le
        (by linarith [(thresholdCard_lt_iff hα.antitone β₁ j).mp hj.2])
    · exact le_rfl
  linarith [show -2 * H₂ * (β₂ - β₁) < 0 by nlinarith]

private lemma maxVarE_min_sgn_of_filter_card {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) (sgn : ℝ) :
    ∀ m : ℕ, ∀ x y : ℝ, x ≤ y →
      (Finset.univ.filter fun i : Fin n ↦ x < α i ∧ α i < y).card ≤ m →
      (∀ β ∈ Set.Ioo x y, 0 ≤ sgn * thresholdPhi h α β) →
      0 ≤ sgn * (maxVarE h (fun i ↦ min y (α i)) - maxVarE h (fun i ↦ min x (α i))) := by
  intro m; induction m with
  | zero =>
    intro x y hxy hcard hsgn
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hno : ∀ i : Fin n, ¬ (x < α i ∧ α i < y) := by
        simpa [Finset.filter_eq_empty_iff] using
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      let mid := (x + y) / 2
      have hmid : mid ∈ Set.Ioo x y := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      let k := thresholdCard α mid
      have hx1 : ∀ i : Fin n, (i : ℕ) < k → x ≤ α i := fun i hi ↦
        hmid.1.le.trans ((thresholdCard_lt_iff hα.antitone mid i).mp hi)
      have hx2 : ∀ i : Fin n, k ≤ (i : ℕ) → α i ≤ x := fun i hi ↦ by
        by_contra hgt
        exact hno i ⟨lt_of_not_ge hgt, (lt_of_not_ge
          ((thresholdCard_lt_iff hα.antitone mid i).not.mp (not_lt.mpr hi))).trans hmid.2⟩
      have hy1 : ∀ i : Fin n, (i : ℕ) < k → y ≤ α i := fun i hi ↦ by
        by_contra hlt_y
        exact hno i ⟨hmid.1.trans_le ((thresholdCard_lt_iff hα.antitone mid i).mp hi),
          lt_of_not_ge hlt_y⟩
      have hy2 : ∀ i : Fin n, k ≤ (i : ℕ) → α i ≤ y := fun i hi ↦
        (lt_of_not_ge ((thresholdCard_lt_iff hα.antitone mid i).not.mp
          (not_lt.mpr hi))).le.trans hmid.2.le
      rw [maxVarE_min_eq_branchQuad hh hx1 hx2, maxVarE_min_eq_branchQuad hh hy1 hy2,
        show sgn * (branchQuad h α k y - branchQuad h α k x) =
          (y - x) * partialGainSum h k * (sgn * thresholdPhi h α mid) by
          simp only [branchQuad, thresholdPhi, branchDeriv, k]; ring]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hlt.le)
        (partialGainSum_nonneg (fun i ↦ (hh.pos i).le) k)) (hsgn mid hmid)
  | succ m ih =>
    intro x y hxy hcard hsgn
    by_cases h0 : (Finset.univ.filter fun i : Fin n ↦ x < α i ∧ α i < y).card ≤ m
    · exact ih x y hxy h0 hsgn
    · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter fun i : Fin n ↦ x < α i ∧ α i < y).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
      have hssub : ∀ p q : ℝ, x ≤ p → q ≤ y → (p = α i₀ ∨ q = α i₀) →
          (Finset.univ.filter fun i : Fin n ↦ p < α i ∧ α i < q) ⊂
            Finset.univ.filter fun i : Fin n ↦ x < α i ∧ α i < y := fun p q hp hq hpq ↦ by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i₀, by simp [hi₀], fun hmem ↦ ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hpq with rfl | rfl <;> exact lt_irrefl _ (by first | exact hmem.1 | exact hmem.2)
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨hp.trans_lt hi.1, hi.2.trans_le hq⟩
      have hleft := ih x (α i₀) hi₀.1.le (Nat.le_of_lt_succ ((Finset.card_lt_card
        (hssub x (α i₀) le_rfl hi₀.2.le (Or.inr rfl))).trans_le hcard))
        fun β hβ ↦ hsgn β ⟨hβ.1, hβ.2.trans hi₀.2⟩
      have hright := ih (α i₀) y hi₀.2.le (Nat.le_of_lt_succ ((Finset.card_lt_card
        (hssub (α i₀) y hi₀.1.le le_rfl (Or.inl rfl))).trans_le hcard))
        fun β hβ ↦ hsgn β ⟨hi₀.1.trans hβ.1, hβ.2⟩
      linarith

/-- The repaired optimal threshold `optThresholdB` lies in `[α_{n - 1}, α₀]`. -/
theorem optThresholdB_mem_Icc {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) :
    optThresholdB hh.pos_dim h α ∈
      Set.Icc (α ⟨n - 1, Nat.sub_lt hh.pos_dim Nat.one_pos⟩) (α ⟨0, hh.pos_dim⟩) := by
  have hn := hh.pos_dim
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let S : Set ℝ := insert (α ⟨0, hn⟩)
    {β : ℝ | α last < β ∧ β ≤ α ⟨0, hn⟩ ∧ thresholdPhi h α β ≤ 0}
  rw [show optThresholdB hn h α = sInf S from optThresholdB_def hn h α]
  have hbdd : BddBelow S := ⟨α last, by
    rintro β (rfl | ⟨h1, _, _⟩)
    · exact hα.antitone (show (⟨0, hn⟩ : Fin n) ≤ last from Nat.zero_le _)
    · exact h1.le⟩
  exact ⟨le_csInf ⟨α ⟨0, hn⟩, Or.inl rfl⟩ fun β hβ ↦ by
    rcases hβ with rfl | ⟨h1, _, _⟩
    · exact hα.antitone (show (⟨0, hn⟩ : Fin n) ≤ last from Nat.zero_le _)
    · exact h1.le, csInf_le hbdd (Or.inl rfl)⟩

/-- On `[0, optThresholdB]` when `α_{n - 1} < 1 / 2`, `β ↦ maxVarE h (fun i ↦ min β (α i))` is
monotone nondecreasing (`app:max-var-bnd`, `revisionV3_black.tex:1778-1793`). -/
theorem maxVarE_min_monotoneOn {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) (hhalf : α ⟨n - 1, Nat.sub_lt hh.pos_dim Nat.one_pos⟩ < 1 / 2) :
    MonotoneOn (fun β ↦ maxVarE h (fun i ↦ min β (α i)))
      (Set.Icc 0 (optThresholdB hh.pos_dim h α)) := by
  have hn := hh.pos_dim
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hβstar_mem := optThresholdB_mem_Icc hh hα
  have hlow : MonotoneOn (fun β ↦ maxVarE h (fun i ↦ min β (α i))) (Set.Icc 0 (α last)) := by
    have hconst : ∀ β ≤ α last, maxVarE h (fun i ↦ min β (α i)) = β * (1 - β) := fun β hβ ↦ by
      rw [show (fun i : Fin n ↦ min β (α i)) = fun _ ↦ β from funext fun i ↦ min_eq_left
        (hβ.trans (hα.antitone (show i ≤ last from by change (i : ℕ) ≤ n - 1; omega))), maxVarE_def]
      calc ∑ i : Fin n, ∑ j : Fin n, h i * h j * (min β β - β * β)
          = (∑ i : Fin n, h i) * (∑ j : Fin n, h j) * (β * (1 - β)) := by
            rw [Finset.sum_mul_sum, Finset.sum_mul]; simp_rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [min_self]; ring
        _ = β * (1 - β) := by rw [hh.sum_eq_one, one_mul, one_mul]
    intro a ha b hb hab; dsimp only; rw [hconst a ha.2, hconst b hb.2, ← sub_nonneg,
      show b * (1 - b) - a * (1 - a) = (b - a) * (1 - a - b) by ring]
    exact mul_nonneg (sub_nonneg.mpr hab) (by linarith [hb.2])
  have hmid : MonotoneOn (fun β ↦ maxVarE h (fun i ↦ min β (α i)))
      (Set.Icc (α last) (optThresholdB hn h α)) := by
    intro a ha b hb hab; dsimp only
    have hres := maxVarE_min_sgn_of_filter_card hh hα 1 n a b hab
      ((Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)) fun β hβ ↦ by
        rw [one_mul]
        let S : Set ℝ := insert (α ⟨0, hn⟩)
          {γ : ℝ | α last < γ ∧ γ ≤ α ⟨0, hn⟩ ∧ thresholdPhi h α γ ≤ 0}
        have hbdd : BddBelow S := ⟨α last, by
          rintro γ (rfl | ⟨h1, _, _⟩)
          · exact hα.antitone (show (⟨0, hn⟩ : Fin n) ≤ last from Nat.zero_le _)
          · exact h1.le⟩
        have hβ_not : β ∉ S :=
          notMem_of_lt_csInf ((optThresholdB_def hn h α) ▸ hβ.2.trans_le hb.2) hbdd
        by_contra hneg
        exact hβ_not (Or.inr ⟨ha.1.trans_lt hβ.1, (hβ.2.trans_le hb.2).le.trans hβstar_mem.2,
          le_of_not_ge hneg⟩)
    linarith
  intro x hx y hy hxy
  rcases le_or_gt y (α last) with hy_le | hy_gt
  · exact hlow ⟨hx.1, hxy.trans hy_le⟩ ⟨hy.1, hy_le⟩ hxy
  · rcases le_or_gt (α last) x with hx_ge | hx_lt
    · exact hmid ⟨hx_ge, hx.2⟩ ⟨hy_gt.le, hy.2⟩ hxy
    · exact (hlow ⟨hx.1, hx_lt.le⟩ ⟨(hα.isIntensityVector.mem_Icc last).1, le_rfl⟩ hx_lt.le).trans
        (hmid ⟨le_rfl, hβstar_mem.1⟩ ⟨hy_gt.le, hy.2⟩ hy_gt.le)

/-- On `[optThresholdB, α₀]`, `β ↦ maxVarE h (fun i ↦ min β (α i))` is antitone nonincreasing
(`app:max-var-bnd`, `revisionV3_black.tex:1783-1793`). -/
theorem maxVarE_min_antitoneOn {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) :
    AntitoneOn (fun β ↦ maxVarE h (fun i ↦ min β (α i)))
      (Set.Icc (optThresholdB hh.pos_dim h α) (α ⟨0, hh.pos_dim⟩)) := by
  have hn := hh.pos_dim
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  intro x hx y hy hxy; dsimp only
  have hres := maxVarE_min_sgn_of_filter_card hh hα (-1) n x y hxy
    ((Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)) fun β hβ ↦ by
      let S : Set ℝ := insert (α ⟨0, hn⟩)
        {γ : ℝ | α last < γ ∧ γ ≤ α ⟨0, hn⟩ ∧ thresholdPhi h α γ ≤ 0}
      obtain ⟨γ, hγS, hγ_lt⟩ := exists_lt_of_csInf_lt ⟨α ⟨0, hn⟩, Or.inl rfl⟩
        ((optThresholdB_def hn h α) ▸ hx.1.trans_lt hβ.1)
      have hβ_le : β ≤ α ⟨0, hn⟩ := hβ.2.le.trans hy.2
      rcases hγS with rfl | ⟨_, hγ_le, hγ_phi⟩
      · exact absurd (hγ_lt.trans_le hβ_le) (lt_irrefl _)
      · linarith [((thresholdPhi_strictAntiOn hh hα).antitoneOn hγ_le hβ_le hγ_lt.le).trans hγ_phi]
  linarith

/-- Global bound `maxVarE h (fun i ↦ min β (α i)) ≤ maxVarB hn h α` for all `β ∈ [0, α₀]`
(`app:max-var-bnd`, `revisionV3_black.tex:1759-1795`). -/
theorem maxVarE_min_le_maxVarB {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (α ⟨0, hh.pos_dim⟩)) :
    maxVarE h (fun i ↦ min β (α i)) ≤ maxVarB hh.pos_dim h α := by
  have hn := hh.pos_dim
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [maxVarB_def]
  split_ifs with hhalf
  · let a : Fin n → ℝ := fun i ↦ min β (α i)
    have ha_ord : IsOrderedIntensity a := isOrderedIntensity_iff.mpr
      ⟨isIntensityVector_iff.mpr fun i ↦
        ⟨le_min hβ.1 (hα.isIntensityVector.mem_Icc i).1,
          (min_le_right _ _).trans (hα.isIntensityVector.mem_Icc i).2⟩,
        fun i j hij ↦ min_le_min le_rfl (hα.antitone hij)⟩
    have hunit := isUnitSupportLaw_maxConvexMeasure hh ha_ord
    have : IsProbabilityMeasure (maxConvexMeasure h a) := hunit.isProbabilityMeasure
    have hid := integral_sub_sq_eq_variance_add_sq hunit.memLp_id_two (1 / 2)
    have hint_le : ∫ s, (s - 1 / 2) ^ 2 ∂(maxConvexMeasure h a) ≤ 1 / 4 := by
      refine (integral_mono_ae (integrable_maxConvexMeasure h ha_ord _) (integrable_const (1 / 4))
        (hunit.ae_mem_Icc.mono fun s hs ↦ by nlinarith [hs.1, hs.2])).trans_eq (by simp)
    rw [← variance_maxConvexMeasure hh ha_ord]
    linarith [sq_nonneg ((∫ s, s ∂(maxConvexMeasure h a)) - 1 / 2)]
  · have hβstar_mem := optThresholdB_mem_Icc hh hα
    rw [branchVarB_eq_maxVarE_min hh hα]
    rcases le_total β (optThresholdB hn h α) with hle | hle
    · exact maxVarE_min_monotoneOn hh hα (lt_of_not_ge hhalf) ⟨hβ.1, hle⟩
        ⟨(hα.isIntensityVector.mem_Icc last).1.trans hβstar_mem.1, le_rfl⟩ hle
    · exact maxVarE_min_antitoneOn hh hα ⟨le_rfl, hβstar_mem.2⟩ ⟨hle, hβ.2⟩ hle

/-- Repaired maximum-variance upper bound for the BC-OIC (`bcmc:max-var-bnd`, `eq:maxvar_bcmc`,
`revisionV3_black.tex:987-1002, 1748-1795`):
`C_B(h, α, σ) ≤ (1 / 2) log (1 + V_max^B(h, α) / σ²)`. -/
theorem bcCapacity_le_maxVarB {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {σ : ℝ} (hσ : 0 < σ) :
    bcCapacity h α σ ≤ 2⁻¹ * Real.log (1 + maxVarB hh.pos_dim h α / σ ^ 2) := by
  rw [bcCapacity_eq_iSup_ecCapacity_min hh hα hσ]
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, (hα.isIntensityVector.mem_Icc ⟨0, hh.pos_dim⟩).1⟩, rfl⟩⟩ ?_
  rintro _ ⟨β, hβ, rfl⟩
  have ha_ord : IsOrderedIntensity (fun k ↦ min β (α k)) := isOrderedIntensity_iff.mpr
    ⟨isIntensityVector_iff.mpr fun k ↦
      ⟨le_min hβ.1 (hα.isIntensityVector.mem_Icc k).1,
        (min_le_right _ _).trans (hα.isIntensityVector.mem_Icc k).2⟩,
      fun i j hij ↦ min_le_min le_rfl (hα.antitone hij)⟩
  have hvar_nonneg : 0 ≤ maxVarE h (fun k ↦ min β (α k)) := by
    rw [← variance_maxConvexMeasure hh ha_ord]; exact variance_nonneg _ _
  have hvar_le := maxVarE_min_le_maxVarB hh hα hβ
  refine (ecCapacity_le_maxVarE hh ha_ord hσ).trans ?_
  have hpos_arg : 0 < 1 + maxVarE h (fun k ↦ min β (α k)) / σ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hvar_nonneg (sq_nonneg σ))
  gcongr

/-- Case-1 disproof of the unguarded literal formula `rawOptThresholdB` in Theorem
`bcmc:max-var-bnd` (`revisionV3_black.tex:995-998`, `README.md#formalization-notes`): under all
standing assumptions
(`2 ≤ n`, `IsGainVector h`, `IsStrictOrderedIntensity α`, `α_{n - 1} < 1 / 2`, `0 < σ`), for
`n = 2`, `h = ![1 / 2, 1 / 2]`, `α = ![1 / 4, 1 / 8]`, `σ = 1`, the literal candidate set in
`eq:opt-beta` is empty, giving `rawOptThresholdB = 0`, `branchVarB h α 0 = 0`, and
`0 = (1 / 2) log (1 + branchVarB h α (rawOptThresholdB h α) / σ²) < bcCapacity h α σ`. -/
theorem disproof_raw_bcmc_max_var_bnd :
    ∃ (n : ℕ) (hn : 2 ≤ n) (h α : Fin n → ℝ) (σ : ℝ),
      IsGainVector h ∧ IsStrictOrderedIntensity α ∧
      α ⟨n - 1, by omega⟩ < 1 / 2 ∧ 0 < σ ∧
      2⁻¹ * Real.log (1 + branchVarB h α (rawOptThresholdB (by omega) h α) / σ ^ 2) <
        bcCapacity h α σ := by
  let h : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let α : Fin 2 → ℝ := ![1 / 4, 1 / 8]
  have hh : IsGainVector h := isGainVector_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [h], by
    simp [h, Fin.sum_univ_two]; norm_num⟩
  have hα_strict : IsStrictOrderedIntensity α := isStrictOrderedIntensity_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> constructor <;> norm_num [α], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [α]⟩
  have hα_ord := hα_strict.isOrderedIntensity
  have hraw : rawOptThresholdB (by omega) h α = 0 := by
    rw [rawOptThresholdB_def, show {β : ℝ | α ⟨2 - 1, by omega⟩ < β ∧ β ≤ α ⟨0, by omega⟩ ∧
        partialGainSum h (thresholdCard α β) * (1 - 2 * β) -
          2 * (1 - partialGainSum h (thresholdCard α β)) *
            residualMean h α (thresholdCard α β) ≤ 0} = ∅ from by
      ext β; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hlo hhi
      have hk1 : thresholdCard α β = 1 := by
        rw [thresholdCard_def, show (Finset.univ.filter fun k : Fin 2 ↦ β ≤ α k) = {0} from by
          ext k; fin_cases k <;> [simpa [α] using hhi; simpa [α] using hlo], Finset.card_singleton]
      have hH1 : partialGainSum h 1 = 1 / 2 := by simp [partialGainSum_def, h]
      have hR1 : residualMean h α 1 = 1 / 8 := by
        simp [residualMean_def, Fin.sum_univ_two, partialGainSum_def, h, α]; norm_num
      rw [hk1, hH1, hR1]
      linarith [show β ≤ 1 / 4 by simpa [α] using hhi], Real.sInf_empty]
  have hvar0 : branchVarB h α 0 = 0 := by
    have hk2 : thresholdCard α 0 = 2 := by
      rw [thresholdCard_def, show (Finset.univ.filter fun k : Fin 2 ↦ (0 : ℝ) ≤ α k) =
        Finset.univ from by ext k; fin_cases k <;> norm_num [α], Finset.card_univ, Fintype.card_fin]
    rw [branchVarB_def, hk2, partialGainSum_n hh]
    simp only [one_pow, mul_zero, sub_self, zero_mul, add_zero, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Nat.not_le.mpr i.isLt]
  have hmc_pos : 0 < bcCapacity h α 1 := by
    let ν := maxConvexMeasure h α
    have hν_unit : IsUnitSupportLaw ν := isUnitSupportLaw_maxConvexMeasure hh hα_ord
    have hmi_pos : 0 < channelMutualInfo ν (sisoAwgnKernel 1) := by
      by_contra hle0
      have : IsProbabilityMeasure ν := hν_unit.isProbabilityMeasure
      have hae := (channelMutualInfo_eq_zero_iff_ae_eq (μ := ν) (κ := sisoAwgnKernel 1)).mp
        (le_antisymm (not_lt.mp hle0) _root_.zero_le)
      have hm_pos : ∀ s : ℝ, ν {s} ≠ 0 → sisoAwgnKernel 1 s = sisoAwgnKernel 1 ∘ₘ ν := fun s hs ↦ by
        by_contra hne
        exact hs (measure_mono_null (fun t ht ↦ by rwa [Set.mem_singleton_iff.mp ht])
          (ae_iff.mp hae))
      have hsum3 : ν = ENNReal.ofReal (maxConvexMass α 0) • Measure.dirac 0 +
          ENNReal.ofReal (maxConvexMass α 1) • Measure.dirac (partialGainSum h 1) +
          ENNReal.ofReal (maxConvexMass α 2) • Measure.dirac 1 := by
        rw [show ν = maxConvexMeasure h α from rfl, maxConvexMeasure_def, Fin.sum_univ_three]
        simp [partialGainSum_zero, partialGainSum_n hh, add_assoc]
      have hm0 : ν {0} ≠ 0 := by
        rw [hsum3]; simp [add_apply, smul_apply, maxConvexMass_def, α]; norm_num
      have hm1 : ν {1} ≠ 0 := by
        rw [hsum3]; simp [add_apply, smul_apply, maxConvexMass_def, α]
      have hint_eq := congrArg (fun ρ : Measure ℝ ↦ ∫ x, x ∂ρ)
        (by simpa [sisoAwgnKernel_apply] using (hm_pos 0 hm0).trans (hm_pos 1 hm1).symm)
      simp only [integral_id_gaussianReal] at hint_eq; linarith
    obtain ⟨μ, hμ, hmap⟩ := isDecomposable_iff.mp
      (((thm_main hh hα_ord hν_unit (integral_id_maxConvexMeasure hh hα_ord)).out 4 1).mp
        (prop_mcd hh hα_ord))
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    refine (ENNReal.toReal_pos hmi_pos.ne'
      (channelMutualInfo_sisoAwgnKernel_ne_top hν_unit one_pos)).trans_le ?_
    rw [← hmap, ← channelMutualInfo_misoAwgnKernel_eq h 1 μ, bcCapacity_def]
    exact le_csSup (bddAbove_bcCapacity hh α one_pos)
      ⟨μ, isBoundedCostLaw_of_isEqualCostLaw hμ, rfl⟩
  refine ⟨2, le_rfl, h, α, 1, hh, hα_strict, by norm_num [α], one_pos, ?_⟩
  rw [hraw, hvar0]; simpa using hmc_pos

end Papers.arxiv_2111_11637

end
