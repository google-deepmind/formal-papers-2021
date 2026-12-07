module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_06542.CameronMartinAlgebra
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Time-Change Isometry `C'_{a,b}[0, T] → L²(0, b(T))` and Haar BV Orthonormal Basis

This module constructs the time-change bijection `b : [0, T] → [0, b(T)]`, its continuous strictly
increasing inverse `b⁻¹`, the induced Hilbert isometry `toTimeLp : C'_{a,b}[0, T] → L²(0, b(T))`,
the step functions `Φ_t = D⁻¹ χ_{[0, t]}` (`main.tex` line 396), and the explicit Haar complete
orthonormal basis `{e_n}_{n=0}^∞` of `C'_{a,b}[0, T]` with bounded-variation derivatives `De_n`
(`main.tex` lines 346--356).

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 1 (lines 346--356)
  and Section 2 (`Φ_t`, line 396).
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace GBMPParams

variable (P : GBMPParams)

/-! ### 1. Time-change bijection `b : [0, T] → [0, b(T)]` and `L²(0, b(T))` isometry -/

/-- Terminal variance `R = b(T) ∈ ℝ≥0` (`b(T) > 0`). -/
noncomputable def bEndNNReal : ℝ≥0 :=
  P.bNNReal P.endTime

@[simp, grind =]
theorem coe_bEndNNReal : (P.bEndNNReal : ℝ) = P.b P.T := by
  rw [bEndNNReal, P.coe_bNNReal, P.coe_endTime]

theorem bEndNNReal_pos : 0 < P.bEndNNReal := by
  rw [← NNReal.coe_pos, coe_bEndNNReal]
  exact P.b_end_pos

/-- Surjectivity of `b` onto `[0, b(T)]`. -/
theorem image_b_Icc : P.b '' Icc 0 P.T = Icc 0 (P.b P.T) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨P.b_nonneg ht, P.monotoneOn_b ht (right_mem_Icc.mpr P.hT.le) ht.2⟩
  · have hivt := intermediate_value_Icc P.hT.le P.continuousOn_b
    simpa [P.hb_zero] using hivt

/-- Surjectivity of `b` onto `(0, b(T))`. -/
theorem image_b_Ioo : P.b '' Ioo 0 P.T = Ioo 0 (P.b P.T) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    have ht_icc : t ∈ Icc 0 P.T := Ioo_subset_Icc_self ht
    refine ⟨?_, ?_⟩
    · simpa [P.hb_zero] using P.strictMonoOn_b (left_mem_Icc.mpr P.hT.le) ht_icc ht.1
    · exact P.strictMonoOn_b ht_icc (right_mem_Icc.mpr P.hT.le) ht.2
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := P.image_b_Icc.ge (Ioo_subset_Icc_self hu)
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · by_contra hle; push Not at hle
      have : P.b t ≤ 0 := by
        have := le_antisymm hle ht.1; simp [this, P.hb_zero]
      linarith [hu.1]
    · by_contra hge; push Not at hge
      have : P.b t = P.b P.T := by
        have := le_antisymm ht.2 hge; simp [this]
      linarith [hu.2]

/-- Inverse `b⁻¹ : ℝ → ℝ` of `b` on `[0, b(T)]`, mapping `[0, b(T)]` into `[0, T]` and `0`
outside. -/
noncomputable def bInv (u : ℝ) : ℝ :=
  if u ∈ Icc 0 (P.b P.T) then Function.invFunOn P.b (Icc 0 P.T) u else 0

theorem bInv_mem_Icc {u : ℝ} (hu : u ∈ Icc 0 (P.b P.T)) : P.bInv u ∈ Icc 0 P.T := by
  simp only [bInv, hu, ↓reduceIte]
  have hu' : u ∈ P.b '' Icc 0 P.T := P.image_b_Icc.symm ▸ hu
  exact Function.invFunOn_mem hu'

theorem b_bInv {u : ℝ} (hu : u ∈ Icc 0 (P.b P.T)) : P.b (P.bInv u) = u := by
  simp only [bInv, hu, ↓reduceIte]
  have hu' : u ∈ P.b '' Icc 0 P.T := P.image_b_Icc.symm ▸ hu
  exact Function.invFunOn_eq hu'

theorem bInv_b {t : ℝ} (ht : t ∈ Icc 0 P.T) : P.bInv (P.b t) = t := by
  have hb : P.b t ∈ Icc 0 (P.b P.T) :=
    ⟨P.b_nonneg ht, P.monotoneOn_b ht (right_mem_Icc.mpr P.hT.le) ht.2⟩
  simp only [bInv, hb, ↓reduceIte]
  exact P.strictMonoOn_b.injOn.leftInvOn_invFunOn ht

/-- `bInv` as an element of `P.TimeInterval` for `u ∈ [0, b(T)]`. -/
noncomputable def bInvTime {u : ℝ} (hu : u ∈ Icc 0 (P.b P.T)) : P.TimeInterval :=
  ⟨P.bInv u, P.bInv_mem_Icc hu⟩

@[simp, grind =]
theorem coe_bInvTime {u : ℝ} (hu : u ∈ Icc 0 (P.b P.T)) : (P.bInvTime hu : ℝ) = P.bInv u := by
  rfl

/-- Strict monotonicity of `bInv` on `[0, b(T)]`. -/
theorem strictMonoOn_bInv : StrictMonoOn P.bInv (Icc 0 (P.b P.T)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hge; push Not at hge
  have hb := P.monotoneOn_b (P.bInv_mem_Icc hu₂) (P.bInv_mem_Icc hu₁) hge
  rw [P.b_bInv hu₂, P.b_bInv hu₁] at hb
  linarith

/-- Preimage identity `(Icc 0 (P.b P.T)) ∩ P.bInv ⁻¹' F = P.b '' (Icc 0 P.T ∩ F)`. -/
theorem inter_Icc_preimage_bInv_eq (F : Set ℝ) :
    Icc 0 (P.b P.T) ∩ P.bInv ⁻¹' F = P.b '' (Icc 0 P.T ∩ F) := by
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hu, hFu⟩
    exact ⟨P.bInv u, ⟨P.bInv_mem_Icc hu, hFu⟩, P.b_bInv hu⟩
  · rintro ⟨t, ⟨ht, hFt⟩, rfl⟩
    refine ⟨⟨P.b_nonneg ht, P.monotoneOn_b ht (right_mem_Icc.mpr P.hT.le) ht.2⟩, ?_⟩
    rwa [P.bInv_b ht]

/-- Continuity of `bInv` on `[0, b(T)]`. -/
theorem continuousOn_bInv : ContinuousOn P.bInv (Icc 0 (P.b P.T)) := by
  rw [continuousOn_iff_isClosed]
  intro F hF
  refine ⟨P.b '' (Icc 0 P.T ∩ F),
    ((isCompact_Icc.inter_right hF).image_of_continuousOn
      (P.continuousOn_b.mono inter_subset_left)).isClosed, ?_⟩
  have hsub : P.b '' (Icc 0 P.T ∩ F) ⊆ Icc 0 (P.b P.T) :=
    (image_mono inter_subset_left).trans P.image_b_Icc.subset
  rw [inter_comm, P.inter_Icc_preimage_bInv_eq F, inter_eq_left.mpr hsub]

/-- Measurability of `bInv : ℝ → ℝ`. -/
theorem measurable_bInv : Measurable P.bInv := by
  have heq : P.bInv =
      Function.extend Subtype.val ((Icc 0 (P.b P.T)).domRestrict P.bInv) (fun _ ↦ (0 : ℝ)) := by
    ext u
    by_cases hu : u ∈ Icc 0 (P.b P.T)
    · have h1 : Function.extend Subtype.val ((Icc 0 (P.b P.T)).domRestrict P.bInv)
          (fun _ ↦ (0 : ℝ)) (Subtype.val (⟨u, hu⟩ : Icc 0 (P.b P.T))) =
          ((Icc 0 (P.b P.T)).domRestrict P.bInv) ⟨u, hu⟩ :=
        Subtype.val_injective.extend_apply _ _ _
      exact h1.symm
    · rw [Function.extend_apply' _ _ _ (by simpa using hu)]
      simp [bInv, hu]
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
    P.continuousOn_bInv.domRestrict.measurable (measurable_const (a := (0 : ℝ)))

/-- Change of variables `∫ u in Ioc 0 (b(T)), g u = ∫ t, g (b t) ∂P.bMeasure`. -/
theorem setIntegral_Ioc_bEnd_eq_bMeasure (g : ℝ → ℝ) :
    ∫ u in Ioc 0 (P.b P.T), g u = ∫ t, g (P.b t) ∂P.bMeasure := by
  have hIoo_u : volume.restrict (Ioo 0 (P.b P.T)) = volume.restrict (Ioc 0 (P.b P.T)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hIoo_t : volume.restrict (Ioo 0 P.T) = volume.restrict (Icc 0 P.T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [← hIoo_u, ← P.image_b_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ (P.hasDerivAt_b ht).hasDerivWithinAt)
      (P.strictMonoOn_b.injOn.mono Ioo_subset_Icc_self) g,
    P.integral_bMeasure, ← hIoo_t]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [abs_of_pos (P.bDeriv_pos (Ioo_subset_Icc_self ht)), smul_eq_mul]

/-- Pushforward of `timeMeasure P.bEndNNReal` along `((↑) : ℝ≥0 → ℝ)` is Lebesgue measure on
`(0, b(T)]`. -/
theorem map_coe_timeMeasure_bEnd :
    (timeMeasure P.bEndNNReal).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc 0 (P.b P.T)) := by
  ext S hS
  rw [Measure.map_apply NNReal.continuous_coe.measurable hS, timeMeasure_def,
    Measure.restrict_apply (NNReal.continuous_coe.measurable hS),
    Measure.comap_apply _ NNReal.coe_injective
      (fun _ hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs) _
      ((NNReal.continuous_coe.measurable hS).inter measurableSet_Ioc),
    Measure.restrict_apply hS]
  congr 1
  ext x
  simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
  constructor
  · rintro ⟨u, ⟨hxS, hu0, huT⟩, rfl⟩
    refine ⟨hxS, NNReal.coe_pos.mpr hu0, ?_⟩
    rw [← coe_bEndNNReal]
    exact NNReal.coe_le_coe.mpr huT
  · rintro ⟨hxS, hx0, hxT⟩
    rw [← coe_bEndNNReal] at hxT
    refine ⟨⟨x, hx0.le⟩, ⟨hxS, NNReal.coe_pos.mp hx0, NNReal.coe_le_coe.mp hxT⟩, rfl⟩

/-- Change of variables `∫ u, g (u : ℝ) ∂timeMeasure P.bEndNNReal = ∫ t, g (P.b t) ∂P.bMeasure`. -/
theorem integral_timeMeasure_bEnd_eq_bMeasure (g : ℝ → ℝ) :
    ∫ u : ℝ≥0, g (u : ℝ) ∂timeMeasure P.bEndNNReal = ∫ t, g (P.b t) ∂P.bMeasure := by
  have hmap := P.map_coe_timeMeasure_bEnd
  rw [← P.setIntegral_Ioc_bEnd_eq_bMeasure, ← hmap]
  by_cases hint : Integrable g ((timeMeasure P.bEndNNReal).map ((↑) : ℝ≥0 → ℝ))
  · exact (integral_map NNReal.continuous_coe.measurable.aemeasurable
      hint.aestronglyMeasurable).symm
  · have hnot_dom : ¬ Integrable (fun u : ℝ≥0 ↦ g (u : ℝ)) (timeMeasure P.bEndNNReal) := fun h ↦
      hint ((NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr h)
    rw [integral_undef hnot_dom, integral_undef hint]

private theorem exists_measurable_derivOp_rep (w : P.CameronMartinSpace) :
    ∃ g : ℝ → ℝ, Measurable g ∧ g =ᵐ[volume.restrict (Icc 0 P.T)] w.derivOp ∧
      MemLp (fun u : ℝ≥0 ↦ g (P.bInv (u : ℝ))) 2 (timeMeasure P.bEndNNReal) := by
  have hw := ((isMemL2ab_iff (P := P)).mp w.isMemL2ab_derivOp).1
  have hb_ac_inv : volume.restrict (Icc 0 P.T) ≪ P.bMeasure := by
    rw [bMeasure_def]
    refine withDensity_absolutelyContinuous' P.aemeasurable_bDeriv.ennreal_ofReal ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (ENNReal.ofReal_pos.mpr (P.bDeriv_pos ht)).ne'
  have hmeas_w : AEStronglyMeasurable w.derivOp (volume.restrict (Icc 0 P.T)) :=
    hw.aestronglyMeasurable.mono_ac hb_ac_inv
  let g := hmeas_w.mk w.derivOp
  have hg_meas : Measurable g := hmeas_w.measurable_mk
  have hg_ae : g =ᵐ[volume.restrict (Icc 0 P.T)] w.derivOp := hmeas_w.ae_eq_mk.symm
  have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) := by
    rw [bMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hg_memLp_b : MemLp g 2 P.bMeasure := hw.ae_eq (hb_ac.ae_eq hg_ae.symm)
  refine ⟨g, hg_meas, hg_ae, ?_⟩
  have hmeas_u : Measurable (fun u : ℝ≥0 ↦ g (P.bInv (u : ℝ))) :=
    hg_meas.comp (P.measurable_bInv.comp NNReal.continuous_coe.measurable)
  refine (memLp_two_iff_integrable_sq hmeas_u.aestronglyMeasurable).mpr ?_
  have hint_b : Integrable (fun t ↦ g (P.bInv (P.b t)) ^ 2) P.bMeasure := by
    refine hg_memLp_b.integrable_sq.congr ?_
    have hae_icc : ∀ᵐ t ∂P.bMeasure, t ∈ Icc 0 P.T :=
      hb_ac (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae_icc] with t ht
    rw [P.bInv_b ht]
  have hint_ioc : IntegrableOn (fun u : ℝ ↦ g (P.bInv u) ^ 2) (Ioc 0 (P.b P.T)) volume := by
    have hIoo_u : volume.restrict (Ioo 0 (P.b P.T)) = volume.restrict (Ioc 0 (P.b P.T)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [IntegrableOn, ← hIoo_u]
    change IntegrableOn (fun u : ℝ ↦ g (P.bInv u) ^ 2) (Ioo 0 (P.b P.T)) volume
    rw [← P.image_b_Ioo,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun t ht ↦ (P.hasDerivAt_b ht).hasDerivWithinAt)
        (P.strictMonoOn_b.injOn.mono Ioo_subset_Icc_self) (fun u ↦ g (P.bInv u) ^ 2)]
    have hIoo_t : volume.restrict (Ioo 0 P.T) = volume.restrict (Icc 0 P.T) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    have hb_nnreal : P.bMeasure =
        (volume.restrict (Icc 0 P.T)).withDensity (fun x ↦ (P.bDeriv x).toNNReal) := by
      rw [bMeasure_def]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [ENNReal.ofReal_eq_coe_nnreal (P.bDeriv_pos ht).le]
      congr 1; ext; exact (max_eq_left (P.bDeriv_pos ht).le).symm
    have hint_icc : Integrable (fun t ↦ P.bDeriv t * g (P.bInv (P.b t)) ^ 2)
        (volume.restrict (Icc 0 P.T)) := by
      have h1 := (integrable_withDensity_iff_integrable_smul₀
        P.aemeasurable_bDeriv.real_toNNReal).mp (hb_nnreal ▸ hint_b)
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [NNReal.smul_def, Real.coe_toNNReal _ (P.bDeriv_pos ht).le, smul_eq_mul]
    rw [IntegrableOn, hIoo_t]
    refine hint_icc.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [abs_of_pos (P.bDeriv_pos ht), smul_eq_mul]
  have hint_map : Integrable (fun u : ℝ ↦ g (P.bInv u) ^ 2)
      ((timeMeasure P.bEndNNReal).map ((↑) : ℝ≥0 → ℝ)) := by
    rw [P.map_coe_timeMeasure_bEnd]; exact hint_ioc
  exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mp hint_map

/-- Image of `w ∈ C'_{a,b}[0, T]` in `Lp ℝ 2 (timeMeasure b(T))` under `u ↦ Dw(b⁻¹(u))`. -/
noncomputable def toTimeLp (w : P.CameronMartinSpace) : Lp ℝ 2 (timeMeasure P.bEndNNReal) :=
  (P.exists_measurable_derivOp_rep w).choose_spec.2.2.toLp
    (fun u : ℝ≥0 ↦ (P.exists_measurable_derivOp_rep w).choose (P.bInv (u : ℝ)))

/-- Almost-everywhere evaluation of `P.toTimeLp w` at `u : ℝ≥0` equals `w.derivOp (P.bInv u)`. -/
theorem coeFn_toTimeLp (w : P.CameronMartinSpace) :
    ⇑(P.toTimeLp w) =ᵐ[timeMeasure P.bEndNNReal] fun u : ℝ≥0 ↦ w.derivOp (P.bInv (u : ℝ)) := by
  let g := (P.exists_measurable_derivOp_rep w).choose
  have hg_ae : g =ᵐ[volume.restrict (Icc 0 P.T)] w.derivOp :=
    (P.exists_measurable_derivOp_rep w).choose_spec.2.1
  have h1 := MemLp.coeFn_toLp (P.exists_measurable_derivOp_rep w).choose_spec.2.2
  let N := toMeasurable volume {t ∈ Icc 0 P.T | g t ≠ w.derivOp t}
  have hN_zero : volume N = 0 := by
    have hset : {t ∈ Icc 0 P.T | g t ≠ w.derivOp t} =
        {t | ¬ (t ∈ Icc 0 P.T → g t = w.derivOp t)} := by ext t; simp [not_imp, and_assoc]
    rw [measure_toMeasurable, hset, ← ae_iff]
    exact (ae_restrict_iff' measurableSet_Icc).mp hg_ae
  let M := toMeasurable volume (P.b '' (N ∩ Icc 0 P.T))
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_zero : volume M = 0 := by
    rw [measure_toMeasurable]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((P.hb_c1.differentiableOn one_ne_zero).mono inter_subset_right)
      (measure_mono_null inter_subset_left hN_zero)
  have hae_u : ∀ᵐ u : ℝ≥0 ∂timeMeasure P.bEndNNReal,
      g (P.bInv (u : ℝ)) = w.derivOp (P.bInv (u : ℝ)) := by
    rw [ae_iff, timeMeasure_def, Measure.restrict_apply' measurableSet_Ioc]
    have hsub : {u : ℝ≥0 | ¬ g (P.bInv (u : ℝ)) = w.derivOp (P.bInv (u : ℝ))} ∩
        Ioc 0 P.bEndNNReal ⊆ ((↑) : ℝ≥0 → ℝ) ⁻¹' M := by
      rintro u ⟨hne, hu_ioc⟩
      have hu_icc : (u : ℝ) ∈ Icc 0 (P.b P.T) := by
        refine ⟨u.coe_nonneg, ?_⟩
        rw [← coe_bEndNNReal]
        exact NNReal.coe_le_coe.mpr hu_ioc.2
      have hmem_N : P.bInv (u : ℝ) ∈ N ∩ Icc 0 P.T :=
        ⟨subset_toMeasurable _ _ ⟨P.bInv_mem_Icc hu_icc, hne⟩, P.bInv_mem_Icc hu_icc⟩
      refine subset_toMeasurable _ _ ⟨P.bInv (u : ℝ), hmem_N, P.b_bInv hu_icc⟩
    refine measure_mono_null hsub ?_
    rw [Measure.comap_apply _ NNReal.coe_injective
      (fun _ hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs)
      _ (NNReal.continuous_coe.measurable hM_meas)]
    exact measure_mono_null (image_preimage_subset _ _) hM_zero
  filter_upwards [h1, hae_u] with u hu1 hu2
  exact hu1.trans hu2

/-- Inner-product preservation `⟪P.toTimeLp w₁, P.toTimeLp w₂⟫ = (w₁, w₂)_{C'_{a,b}}`. -/
theorem inner_toTimeLp (w₁ w₂ : P.CameronMartinSpace) :
    ⟪P.toTimeLp w₁, P.toTimeLp w₂⟫_ℝ = P.cameronMartinInner w₁ w₂ := by
  rw [L2.inner_def, cameronMartinInner_def]
  have hcongr : (∫ u : ℝ≥0, ⟪(P.toTimeLp w₁) u, (P.toTimeLp w₂) u⟫_ℝ ∂timeMeasure P.bEndNNReal) =
      ∫ u : ℝ≥0, w₁.derivOp (P.bInv (u : ℝ)) * w₂.derivOp (P.bInv (u : ℝ))
        ∂timeMeasure P.bEndNNReal := by
    refine integral_congr_ae ?_
    filter_upwards [P.coeFn_toTimeLp w₁, P.coeFn_toTimeLp w₂] with u hu1 hu2
    rw [hu1, hu2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr, P.integral_timeMeasure_bEnd_eq_bMeasure
    (fun u ↦ w₁.derivOp (P.bInv u) * w₂.derivOp (P.bInv u))]
  refine integral_congr_ae ?_
  have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) := by
    rw [bMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hae_icc : ∀ᵐ t ∂P.bMeasure, t ∈ Icc 0 P.T :=
    hb_ac (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hae_icc] with t ht
  rw [P.bInv_b ht]

/-- Norm-squared preservation `‖P.toTimeLp w‖² = ‖w‖²_{C'_{a,b}}`. -/
theorem norm_sq_toTimeLp (w : P.CameronMartinSpace) :
    ‖P.toTimeLp w‖ ^ 2 = P.cameronMartinNormSq w := by
  rw [← real_inner_self_eq_norm_sq, P.inner_toTimeLp, cameronMartinNormSq_def]

/-- Additivity of `toTimeLp`. -/
theorem toTimeLp_add (w₁ w₂ : P.CameronMartinSpace) :
    P.toTimeLp (w₁ + w₂) = P.toTimeLp w₁ + P.toTimeLp w₂ := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hsq : ‖P.toTimeLp (w₁ + w₂) - (P.toTimeLp w₁ + P.toTimeLp w₂)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      P.inner_toTimeLp, P.cameronMartinInner_add_left]
    rw [P.cameronMartinInner_comm w₁ (w₁ + w₂), P.cameronMartinInner_add_left,
      P.cameronMartinInner_comm w₂ (w₁ + w₂), P.cameronMartinInner_add_left,
      P.cameronMartinInner_comm w₂ w₁]
    ring
  exact sq_eq_zero_iff.mp hsq

/-- Scalar homogeneity of `toTimeLp`. -/
theorem toTimeLp_smul (c : ℝ) (w : P.CameronMartinSpace) :
    P.toTimeLp (c • w) = c • P.toTimeLp w := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hsq : ‖P.toTimeLp (c • w) - c • P.toTimeLp w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      P.inner_toTimeLp, P.cameronMartinInner_smul_left]
    rw [P.cameronMartinInner_comm w (c • w), P.cameronMartinInner_smul_left]
    ring
  exact sq_eq_zero_iff.mp hsq

/-- Subtraction of `toTimeLp`. -/
theorem toTimeLp_sub (w₁ w₂ : P.CameronMartinSpace) :
    P.toTimeLp (w₁ - w₂) = P.toTimeLp w₁ - P.toTimeLp w₂ := by
  rw [sub_eq_add_neg, P.toTimeLp_add, show (-w₂ : P.CameronMartinSpace) = (-1 : ℝ) • w₂ by
    ext t; simp,
    P.toTimeLp_smul, neg_one_smul, ← sub_eq_add_neg]

/-! ### 2. Step functions `Φ_t = D⁻¹ χ_{[0, t]}` (`main.tex` line 396) -/

/-- The indicator function `χ_{[0, t]}` is of bounded variation and piecewise continuous on
`[0, T]`. -/
theorem isPiecewiseContBVOn_indicator_Icc (t : P.TimeInterval) :
    P.IsPiecewiseContBVOn ((Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ))) := by
  refine (isPiecewiseContBVOn_iff (P := P)).mpr ⟨?_, ⟨{t.1}, ?_⟩⟩
  · have hanti : AntitoneOn ((Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ))) (Icc 0 P.T) := by
      intro x hx y hy hxy
      by_cases hy_mem : y ∈ Icc 0 t.1
      · have hx_mem : x ∈ Icc 0 t.1 := ⟨hx.1, hxy.trans hy_mem.2⟩
        simp [hx_mem, hy_mem]
      · by_cases hx_mem : x ∈ Icc 0 t.1
        · simp [hx_mem, hy_mem]
        · simp [hx_mem, hy_mem]
    have hbv_neg : BoundedVariationOn (-((Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ))))
        (Icc 0 P.T) :=
      hanti.neg.boundedVariationOn (C := 1) fun s _ ↦ by
        simp only [Pi.neg_apply, abs_neg]
        by_cases hs : s ∈ Icc 0 t.1 <;> simp [hs]
    have hsub : ((Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ))) =
        (fun _ ↦ (0 : ℝ)) - (-((Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)))) := by
      ext s; simp
    rw [hsub]
    exact ((isPiecewiseContBVOn_iff (P := P)).mp (P.isPiecewiseContBVOn_const 0)).1.sub hbv_neg
  · intro s hs
    have hs_ne : s ≠ t.1 := by simpa using hs.2
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have heq : EqOn ((Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ (1 : ℝ))
          ((Icc 0 P.T \ ({t.1} : Finset ℝ)) ∩ Iio t.1) := fun u hu ↦ by
        simp [Set.mem_Icc.mpr ⟨hu.1.1.1, hu.2.le⟩]
      have hopen : ((Icc 0 P.T \ ({t.1} : Finset ℝ)) ∩ Iio t.1) ∈
          𝓝[Icc 0 P.T \ ({t.1} : Finset ℝ)] s :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt))
      exact ((continuousOn_const.congr heq).continuousWithinAt ⟨hs, hlt⟩).mono_of_mem_nhdsWithin
        hopen
    · have heq : EqOn ((Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ (0 : ℝ))
          ((Icc 0 P.T \ ({t.1} : Finset ℝ)) ∩ Ioi t.1) := fun u hu ↦ by
        have hnot : u ∉ Icc (0 : ℝ) t.1 := fun h ↦ not_le.mpr hu.2 h.2
        simp [hnot]
      have hopen : ((Icc 0 P.T \ ({t.1} : Finset ℝ)) ∩ Ioi t.1) ∈
          𝓝[Icc 0 P.T \ ({t.1} : Finset ℝ)] s :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt))
      exact ((continuousOn_const.congr heq).continuousWithinAt ⟨hs, hgt⟩).mono_of_mem_nhdsWithin
        hopen

/-- The step function `Φ_t = D⁻¹ χ_{[0, t]} ∈ C^*_{a,b}[0, T]` (`main.tex` line 396). -/
noncomputable def stepStar (t : P.TimeInterval) : P.CameronMartinStar :=
  CameronMartinStar.ofKernel ((Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)))
    (P.isPiecewiseContBVOn_indicator_Icc t)

theorem stepStar_def (t : P.TimeInterval) :
    P.stepStar t =
      CameronMartinStar.ofKernel ((Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)))
        (P.isPiecewiseContBVOn_indicator_Icc t) := by
  rfl

/-- The step function `Φ_t = D⁻¹ χ_{[0, t]} ∈ C'_{a,b}[0, T]` (`main.tex` line 396). -/
noncomputable def stepCM (t : P.TimeInterval) : P.CameronMartinSpace :=
  (P.stepStar t).toCM

@[simp, grind =]
theorem toCM_stepStar (t : P.TimeInterval) : (P.stepStar t).toCM = P.stepCM t := by
  rfl

@[simp, grind =]
theorem dk_stepStar (t : P.TimeInterval) (s : ℝ) :
    (P.stepStar t).dk s = (Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)) s := by
  rw [stepStar, CameronMartinStar.dk_ofKernel]

/-- Explicit evaluation `Φ_t(τ) = b(min(τ, t))` (`main.tex` line 396). -/
theorem eval_stepCM (t τ : P.TimeInterval) :
    PathSpace.eval τ (P.stepCM t).toPath = P.b (min τ.1 t.1) := by
  have hev := (P.stepStar t).eval_eq τ
  rw [stepCM, hev, stepStar, CameronMartinStar.dk_ofKernel]
  have hint_all : IntegrableOn
      (fun s ↦ (Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s)
      (Icc 0 P.T) volume :=
    P.integrableOn_mul_bDeriv_of_isMemL2ab
      (P.isMemL2ab_of_isPiecewiseContBVOn (P.isPiecewiseContBVOn_indicator_Icc t))
  rcases le_total τ.1 t.1 with hτt | htτ
  · rw [min_eq_left hτt]
    have hcongr : (∫ s in (0 : ℝ)..τ.1,
        (Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) =
        ∫ s in (0 : ℝ)..τ.1, P.bDeriv s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le τ.2.1] at hs
      simp [Set.mem_Icc.mpr ⟨hs.1, hs.2.trans hτt⟩]
    rw [hcongr, P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) τ.2 τ.2.1, P.hb_zero, sub_zero]
  · rw [min_eq_right htτ, ← intervalIntegral.integral_add_adjacent_intervals
        (b := t.1) (c := τ.1)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
          (hint_all.mono_set (Icc_subset_Icc_right t.2.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le htτ).mpr
          (hint_all.mono_set (Icc_subset_Icc t.2.1 τ.2.2)))]
    have h1 : (∫ s in (0 : ℝ)..t.1,
        (Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) = P.b t.1 := by
      have hcongr : (∫ s in (0 : ℝ)..t.1,
          (Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) =
          ∫ s in (0 : ℝ)..t.1, P.bDeriv s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le t.2.1] at hs
        simp [hs]
      rw [hcongr, P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) t.2 t.2.1, P.hb_zero, sub_zero]
    have h2 : (∫ s in t.1..τ.1,
        (Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) = 0 := by
      rw [intervalIntegral.integral_of_le htτ]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hnot : s ∉ Icc (0 : ℝ) t.1 := fun h ↦ not_lt.mpr h.2 hs.1
      simp [hnot]
    rw [h1, h2, add_zero]

/-- `toTimeLp` sends `Φ_t` to the half-open interval indicator `1_{(0, b(t)]}` in
`Lp ℝ 2 (timeMeasure b(T))`. -/
theorem toTimeLp_stepCM (t : P.TimeInterval) :
    P.toTimeLp (P.stepCM t) =
      indicatorConstLp 2 (s := Ioc (0 : ℝ≥0) (P.bNNReal t)) measurableSet_Ioc
        (measure_ne_top _ _) 1 := by
  apply Lp.ext
  let N := toMeasurable volume {s ∈ Icc 0 P.T |
    (Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)) s ≠ (P.stepCM t).derivOp s}
  have hN_zero : volume N = 0 := by
    have hset : {s ∈ Icc 0 P.T |
        (Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)) s ≠ (P.stepCM t).derivOp s} =
        {s | ¬ (s ∈ Icc 0 P.T →
          (Icc (0 : ℝ) t.1).indicator (fun _ ↦ (1 : ℝ)) s = (P.stepCM t).derivOp s)} := by
      ext s; simp [not_imp, and_assoc]
    rw [measure_toMeasurable, hset, ← ae_iff]
    have hae := (P.stepStar t).dk_ae_eq_derivOp
    rw [stepStar, CameronMartinStar.dk_ofKernel] at hae
    exact (ae_restrict_iff' measurableSet_Icc).mp hae
  let M := toMeasurable volume (P.b '' (N ∩ Icc 0 P.T))
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_zero : volume M = 0 := by
    rw [measure_toMeasurable]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((P.hb_c1.differentiableOn one_ne_zero).mono inter_subset_right)
      (measure_mono_null inter_subset_left hN_zero)
  have hae_u : ∀ᵐ u : ℝ≥0 ∂timeMeasure P.bEndNNReal,
      (P.stepCM t).derivOp (P.bInv (u : ℝ)) =
        (Ioc (0 : ℝ≥0) (P.bNNReal t)).indicator (fun _ ↦ (1 : ℝ)) u := by
    rw [ae_iff, timeMeasure_def, Measure.restrict_apply' measurableSet_Ioc]
    have hsub : {u : ℝ≥0 | ¬ (P.stepCM t).derivOp (P.bInv (u : ℝ)) =
        (Ioc (0 : ℝ≥0) (P.bNNReal t)).indicator (fun _ ↦ (1 : ℝ)) u} ∩
        Ioc 0 P.bEndNNReal ⊆ ((↑) : ℝ≥0 → ℝ) ⁻¹' M := by
      rintro u ⟨hne, hu_ioc⟩
      have hu_icc : (u : ℝ) ∈ Icc 0 (P.b P.T) := by
        refine ⟨u.coe_nonneg, ?_⟩
        rw [← coe_bEndNNReal]
        exact NNReal.coe_le_coe.mpr hu_ioc.2
      have hmem_N : P.bInv (u : ℝ) ∈ N ∩ Icc 0 P.T := by
        refine ⟨subset_toMeasurable _ _ ⟨P.bInv_mem_Icc hu_icc, fun heq ↦ hne ?_⟩,
          P.bInv_mem_Icc hu_icc⟩
        rw [← heq]
        by_cases hu_le : u ≤ P.bNNReal t
        · have hbinv_le : P.bInv (u : ℝ) ≤ t.1 := by
            have hu_le' : (u : ℝ) ≤ P.b t.1 := by
              rw [← P.coe_bNNReal t]; exact NNReal.coe_le_coe.mpr hu_le
            have h1 := P.strictMonoOn_bInv.monotoneOn hu_icc
              ⟨P.b_nonneg t.2, P.monotoneOn_b t.2 (right_mem_Icc.mpr P.hT.le) t.2.2⟩ hu_le'
            rwa [P.bInv_b t.2] at h1
          have hmem1 : P.bInv (u : ℝ) ∈ Icc (0 : ℝ) t.1 :=
            ⟨(P.bInv_mem_Icc hu_icc).1, hbinv_le⟩
          have hmem2 : u ∈ Ioc (0 : ℝ≥0) (P.bNNReal t) := ⟨hu_ioc.1, hu_le⟩
          simp [hmem1, hmem2]
        · push Not at hu_le
          have hbinv_gt : t.1 < P.bInv (u : ℝ) := by
            have hu_gt' : P.b t.1 < (u : ℝ) := by
              rw [← P.coe_bNNReal t]; exact NNReal.coe_lt_coe.mpr hu_le
            have h1 := P.strictMonoOn_bInv
              ⟨P.b_nonneg t.2, P.monotoneOn_b t.2 (right_mem_Icc.mpr P.hT.le) t.2.2⟩ hu_icc hu_gt'
            rwa [P.bInv_b t.2] at h1
          have hnot1 : P.bInv (u : ℝ) ∉ Icc (0 : ℝ) t.1 := fun h ↦ not_le.mpr hbinv_gt h.2
          have hnot2 : u ∉ Ioc (0 : ℝ≥0) (P.bNNReal t) := fun h ↦ not_le.mpr hu_le h.2
          simp [hnot1, hnot2]
      refine subset_toMeasurable _ _ ⟨P.bInv (u : ℝ), hmem_N, P.b_bInv hu_icc⟩
    refine measure_mono_null hsub ?_
    rw [Measure.comap_apply _ NNReal.coe_injective
      (fun _ hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs)
      _ (NNReal.continuous_coe.measurable hM_meas)]
    exact measure_mono_null (image_preimage_subset _ _) hM_zero
  filter_upwards [P.coeFn_toTimeLp (P.stepCM t),
    indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)), hae_u]
    with u hu1 hu2 hu3
  rw [hu1, hu2, hu3]

end GBMPParams

end Papers.arxiv_2104_06542
