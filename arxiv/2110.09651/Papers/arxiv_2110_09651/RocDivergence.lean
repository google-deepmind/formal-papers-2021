module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09651.RocArcLength

import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import TauCeti.Probability.Density

/-!
# ROC Divergence Data Processing, Eq. (3)–(4) Ratio Invariance, and Eq. (6) Slope Formula

Formalization of Section 3 (Sections 3.1–3.2, Eq. (3)–(4)) and Eq. (6) of Song Liu, *Estimating
the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`,
`neurips_2022.tex`):

## Main declarations

* `fDiv_rocDivGenerator_map_le`,
  `rocArcLength_map_le_dataRocArcLength`: data-processing inequality for ROC
  divergence and arc length.
* `setIntegral_div_eq_of_injOn`, `rnDeriv_map_optimalScore`,
  `rnDeriv_map_optimalScore_Ioi`,
  `toReal_rnDeriv_eq_div_withDensity`,
  `ae_div_eq_ratio_of_withDensity_map`,
  `ae_div_eq_ratio_of_withDensity_map_Ioi`: Eq. (3) level-set ratio identity and
  pushforward Radon–Nikodym ratio invariance.
* `fDiv_rocDivGenerator_map_eq_of_strictMonoOn`,
  `fDiv_rocDivGenerator_map_eq_of_strictMonoOn_Ioi`,
  `rocArcLength_optimal_eq_dataRocArcLength`: Eq. (4) optimal-score equality in
  ROC divergence and arc length.
* `deriv_rocCurve_optimal_eq_ratio`,
  `ae_deriv_rocCurve_survivalFun_optimal_eq_ratio`: Eq. (6) optimal ROC curve
  slope formula.
* `continuous_piecewise_level_set_ratio`,
  `fin3_optimal_score_dataProcessing_witness`: concrete continuous level-set and
  discrete `Fin 3` non-injective optimal-score / strict data-processing witnesses.

## Source correspondence

Anchored to `neurips_2022.tex` (`arXiv:2110.09651v3`):
* Sections 3.1–3.2 (data processing): `fDiv_rocDivGenerator_map_le`,
  `rocArcLength_map_le_dataRocArcLength`.
* Section 3.2 (`\label{eq.ratiosratioisratio}`): `setIntegral_div_eq_of_injOn`,
  `rnDeriv_map_optimalScore`, `rnDeriv_map_optimalScore_Ioi`,
  `ae_div_eq_ratio_of_withDensity_map`,
  `ae_div_eq_ratio_of_withDensity_map_Ioi`.
* Section 3.2 (`\label{eq.optimal.length}`):
  `fDiv_rocDivGenerator_map_eq_of_strictMonoOn`,
  `fDiv_rocDivGenerator_map_eq_of_strictMonoOn_Ioi`,
  `rocArcLength_optimal_eq_dataRocArcLength`.
* Section 4.1 (`\label{eq.slope.angle}`): `deriv_rocCurve_optimal_eq_ratio`,
  `ae_deriv_rocCurve_survivalFun_optimal_eq_ratio`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_09651

section DataProcessing

/-- **Data-processing inequality for ROC divergence (Sections 3.1–3.2)**: pushing forward two
probability measures along any measurable score `t : 𝒳 → ℝ` cannot increase
`fDiv rocDivGenerator`. -/
theorem fDiv_rocDivGenerator_map_le {𝒳 : Type*} [MeasurableSpace 𝒳] (PPos PNeg : Measure 𝒳)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] {t : 𝒳 → ℝ} (ht : Measurable t) :
    fDiv rocDivGenerator (PPos.map t) (PNeg.map t) ≤ fDiv rocDivGenerator PPos PNeg :=
  fDiv_map_le convexOn_Ioi_rocDivGenerator rocDivGenerator_one PPos PNeg ht

private lemma sqrt_two_le_dataRocArcLength_of_withDensity {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ν PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ} (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) :
    √2 ≤ dataRocArcLength ν pPos pNeg := by
  have hi1 := TauCeti.Probability.integrable_of_eq_withDensity hPPos hpPos_m hpPos_nn
  have hi2 := TauCeti.Probability.integrable_of_eq_withDensity hPNeg hpNeg_m hpNeg_nn
  have ho1 : ∫ x, pPos x ∂ν = 1 := by
    have h := TauCeti.Probability.integral_withDensity_ofReal hpPos_m hpPos_nn (fun _ ↦ (1 : ℝ))
    rw [← hPPos] at h; simpa using h.symm
  have ho2 : ∫ x, pNeg x ∂ν = 1 := by
    have h := TauCeti.Probability.integral_withDensity_ofReal hpNeg_m hpNeg_nn (fun _ ↦ (1 : ℝ))
    rw [← hPNeg] at h; simpa using h.symm
  exact sqrt_two_le_dataRocArcLength hi1 hi2 hpPos_nn hpNeg_nn ho1 ho2

/-- **Data-processing inequality in density form**: if `PPos ≪ PNeg` have `ν`-densities
`pPos, pNeg` and pushforwards under measurable `t` have densities `fPos, fNeg`, then
`rocArcLength fPos fNeg ≤ dataRocArcLength ν pPos pNeg`. -/
theorem rocArcLength_map_le_dataRocArcLength {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ} (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) (hPQ : PPos ≪ PNeg)
    {t : 𝒳 → ℝ} (ht : Measurable t) {fPos fNeg : ℝ → ℝ}
    (hfPos_eq : PPos.map t = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hfNeg_eq : PNeg.map t = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_nn : 0 ≤ᵐ[volume] fNeg) :
    rocArcLength fPos fNeg ≤ dataRocArcLength ν pPos pNeg := by
  have _ : IsProbabilityMeasure (PPos.map t) :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map t) :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have hd_score := fDiv_rocDivGenerator_of_withDensity
    hfPos_eq hfNeg_eq hfPos_m hfNeg_m hfPos_nn hfNeg_nn (hPQ.map ht)
  have hd_data := fDiv_rocDivGenerator_of_withDensity
    hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn hPQ
  have hd_le := fDiv_rocDivGenerator_map_le PPos PNeg ht
  rw [hd_score, hd_data, ← rocArcLength_eq_dataRocArcLength] at hd_le
  have hlo := sqrt_two_le_dataRocArcLength_of_withDensity hPPos hPNeg hpPos_m hpNeg_m
    hpPos_nn hpNeg_nn
  have hsub : rocArcLength fPos fNeg - √2 ≤ dataRocArcLength ν pPos pNeg - √2 := by
    by_cases hnonneg : 0 ≤ rocArcLength fPos fNeg - √2
    · exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hlo)).mp hd_le
    · exact (not_le.mp hnonneg).le.trans (sub_nonneg.mpr hlo)
  linarith

end DataProcessing

/-! ### Eq. (3): Level-set ratio identity and Radon–Nikodym pushforward invariance -/

section EqThree

/-- **Eq. (3), level-set integral ratio identity (`\label{eq.ratiosratioisratio}`)**: if
`a x ≥ 0`, `b x > 0`, and `γ (a x / b x) = C` on a null-measurable set `D` with `γ` injective on
`[0, ∞)` and `0 < ∫ x in D, b x ∂ν`, then `(∫ x in D, a x ∂ν) / (∫ x in D, b x ∂ν) = a x₀ / b x₀`
for every `x₀ ∈ D`. -/
theorem setIntegral_div_eq_of_injOn {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    {D : Set 𝒳} (hD : NullMeasurableSet D ν) {a b : 𝒳 → ℝ} {γ : ℝ → ℝ} {C : ℝ}
    (hγ : Set.InjOn γ (Set.Ici 0)) (hmem : ∀ x ∈ D, 0 ≤ a x ∧ 0 < b x ∧ γ (a x / b x) = C)
    (hpos : 0 < ∫ x in D, b x ∂ν) {x₀ : 𝒳} (hx₀ : x₀ ∈ D) :
    (∫ x in D, a x ∂ν) / (∫ x in D, b x ∂ν) = a x₀ / b x₀ := by
  set r₀ : ℝ := a x₀ / b x₀
  have hr₀_nn : 0 ≤ r₀ := div_nonneg (hmem x₀ hx₀).1 (hmem x₀ hx₀).2.1.le
  have ha_eq : Set.EqOn a (fun x ↦ r₀ * b x) D := fun x hx ↦ by
    have hx_prop := hmem x hx
    exact (div_eq_iff hx_prop.2.1.ne').mp (hγ (div_nonneg hx_prop.1 hx_prop.2.1.le) hr₀_nn
      (hx_prop.2.2.trans (hmem x₀ hx₀).2.2.symm))
  rw [setIntegral_congr_fun₀ hD ha_eq, integral_const_mul, mul_div_cancel_right₀ _ hpos.ne']

private lemma measurable_comp_comap_of_strictMonoOn {𝒳 : Type*} {γ : ℝ → ℝ} {R : 𝒳 → ℝ}
    {s : Set ℝ} (hs : ∀ x, R x ∈ s) (hγ : StrictMonoOn γ s)
    (hs_pred : ∀ a : ℝ, (∀ x, a ≤ R x) ∨ a ∈ s) :
    Measurable[MeasurableSpace.comap (fun x ↦ γ (R x)) inferInstance] R := by
  let _ : MeasurableSpace 𝒳 := MeasurableSpace.comap (fun x ↦ γ (R x)) inferInstance
  refine measurable_of_Ici fun a ↦ ?_
  rcases hs_pred a with hall | ha_s
  · exact MeasurableSpace.measurableSet_comap.mpr
      ⟨Set.univ, MeasurableSet.univ, by ext x; simp [hall x]⟩
  · refine MeasurableSpace.measurableSet_comap.mpr ⟨Set.Ici (γ a), measurableSet_Ici, ?_⟩
    ext x; simp only [Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun hle ↦ by_contra fun hlt ↦ (not_lt.mpr hle) (hγ (hs x) ha_s (not_le.mp hlt)),
      fun hle ↦ hγ.monotoneOn ha_s (hs x) hle⟩

private lemma rnDeriv_map_comp_of_strictMonoOn {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ} (hγ_meas : Measurable γ) {R : 𝒳 → ℝ} (hR_m : Measurable R)
    (hR_ae : R =ᵐ[PNeg] fun x ↦ (PPos.rnDeriv PNeg x).toReal) {s : Set ℝ}
    (hs : ∀ x, R x ∈ s) (hγ : StrictMonoOn γ s) (hs_pred : ∀ a : ℝ, (∀ x, a ≤ R x) ∨ a ∈ s)
    {tStar : 𝒳 → ℝ} (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (R x)) :
    (fun x ↦ (PPos.map tStar).rnDeriv (PNeg.map tStar) (tStar x)) =ᵐ[PNeg] PPos.rnDeriv PNeg := by
  let t₀ : 𝒳 → ℝ := fun x ↦ γ (R x)
  have ht₀_m : Measurable t₀ := hγ_meas.comp hR_m
  have hR_m₀ : Measurable[MeasurableSpace.comap t₀ inferInstance] R :=
    measurable_comp_comap_of_strictMonoOn hs hγ hs_pred
  have hR_int : Integrable R PNeg := Measure.integrable_toReal_rnDeriv.congr hR_ae.symm
  have hce₀ : PNeg[R | MeasurableSpace.comap t₀ inferInstance] =ᵐ[PNeg] R :=
    condExp_of_aestronglyMeasurable' ht₀_m.comap_le hR_m₀.stronglyMeasurable.aestronglyMeasurable
      hR_int
  have hce : PNeg[fun x ↦ (PPos.rnDeriv PNeg x).toReal | MeasurableSpace.comap t₀ inferInstance]
      =ᵐ[PNeg] fun x ↦ (PPos.rnDeriv PNeg x).toReal :=
    (condExp_congr_ae hR_ae.symm).trans (hce₀.trans hR_ae)
  have _ : IsProbabilityMeasure (PNeg.map t₀) :=
    (Measure.isProbabilityMeasure_map_iff ht₀_m.aemeasurable).mpr inferInstance
  have hrn_toReal₀ : (fun x ↦ ((PPos.map t₀).rnDeriv (PNeg.map t₀) (t₀ x)).toReal) =ᵐ[PNeg]
      PNeg[fun x ↦ (PPos.rnDeriv PNeg x).toReal | MeasurableSpace.comap t₀ inferInstance] :=
    toReal_rnDeriv_map hPQ ht₀_m
  have hmap_pos : PPos.map tStar = PPos.map t₀ := Measure.map_congr (hPQ.ae_eq htStar_ae)
  have hmap_neg : PNeg.map tStar = PNeg.map t₀ := Measure.map_congr htStar_ae
  have hne_top_map : ∀ᵐ x ∂PNeg, (PPos.map t₀).rnDeriv (PNeg.map t₀) (t₀ x) ≠ ⊤ :=
    ae_of_ae_map ht₀_m.aemeasurable (Measure.rnDeriv_ne_top (PPos.map t₀) (PNeg.map t₀))
  filter_upwards [hrn_toReal₀, hce, hne_top_map, PPos.rnDeriv_ne_top PNeg, htStar_ae]
    with x hx_map hx_ce hnt1 hnt2 htx
  rw [hmap_pos, hmap_neg, htx]
  exact (ENNReal.toReal_eq_toReal_iff' hnt1 hnt2).mp (hx_map.trans hx_ce)

/-- **Eq. (3), Radon–Nikodym pushforward invariance (`\label{eq.ratiosratioisratio}`)**: if
`PPos ≪ PNeg` and `tStar =ᵐ[PNeg] γ ∘ (PPos.rnDeriv PNeg).toReal` for measurable `γ` strictly
increasing on `[0, ∞)`, then `(PPos.map tStar).rnDeriv (PNeg.map tStar) (tStar x) =ᵐ[PNeg]
PPos.rnDeriv PNeg x`. -/
theorem rnDeriv_map_optimalScore {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0))
    (hγ_meas : Measurable γ) {tStar : 𝒳 → ℝ}
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal)) :
    (fun x ↦ (PPos.map tStar).rnDeriv (PNeg.map tStar) (tStar x)) =ᵐ[PNeg] PPos.rnDeriv PNeg :=
  rnDeriv_map_comp_of_strictMonoOn hPQ hγ_meas ((PPos.measurable_rnDeriv PNeg).ennreal_toReal)
    EventuallyEq.rfl (fun _ ↦ ENNReal.toReal_nonneg) hγ_mono
    (fun a ↦ (le_or_gt 0 a).elim Or.inr fun ha ↦ Or.inl fun _ ↦ ha.le.trans ENNReal.toReal_nonneg)
    htStar_ae

/-- **Eq. (3), `(0, ∞)` Radon–Nikodym pushforward invariance**: variant of
`rnDeriv_map_optimalScore` for `StrictMonoOn γ (Ioi 0)` when `0 < PPos.rnDeriv PNeg x`
`PNeg`-a.e. -/
theorem rnDeriv_map_optimalScore_Ioi {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ioi 0))
    (hγ_meas : Measurable γ) (hpos : ∀ᵐ x ∂PNeg, 0 < PPos.rnDeriv PNeg x) {tStar : 𝒳 → ℝ}
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal)) :
    (fun x ↦ (PPos.map tStar).rnDeriv (PNeg.map tStar) (tStar x)) =ᵐ[PNeg] PPos.rnDeriv PNeg := by
  let R : 𝒳 → ℝ := fun x ↦ (PPos.rnDeriv PNeg x).toReal
  let R' : 𝒳 → ℝ := fun x ↦ if 0 < R x then R x else 1
  have hR_m : Measurable R := (PPos.measurable_rnDeriv PNeg).ennreal_toReal
  have hR'_m : Measurable R' :=
    Measurable.ite (measurableSet_lt measurable_const hR_m) hR_m measurable_const
  have hR'_pos : ∀ x, 0 < R' x := fun x ↦ by
    dsimp [R']; split_ifs with h <;> [exact h; exact zero_lt_one]
  have hR_ae : R' =ᵐ[PNeg] R := by
    filter_upwards [hpos, PPos.rnDeriv_ne_top PNeg] with x hx0 hxt
    have hRpos : 0 < R x := ENNReal.toReal_pos hx0.ne' hxt
    simp [R', hRpos]
  have htStar_ae' : tStar =ᵐ[PNeg] fun x ↦ γ (R' x) := by
    filter_upwards [htStar_ae, hR_ae] with x h1 h2; rw [h1]; dsimp [R] at h2 ⊢; rw [h2]
  exact rnDeriv_map_comp_of_strictMonoOn hPQ hγ_meas hR'_m hR_ae hR'_pos hγ_mono
    (fun a ↦ (le_or_gt a 0).elim (fun ha ↦ Or.inl fun x ↦ ha.trans (hR'_pos x).le) Or.inr)
    htStar_ae'

/-- Real Radon–Nikodym derivative `(PPos.rnDeriv PNeg x).toReal` equals `pPos x / pNeg x`
`PNeg`-a.e. for probability measures presented by `ν`-densities `pPos, pNeg`. -/
theorem toReal_rnDeriv_eq_div_withDensity {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ} (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) :
    (fun x ↦ (PPos.rnDeriv PNeg x).toReal) =ᵐ[PNeg] fun x ↦ pPos x / pNeg x := by
  have hPPos_ac : PPos ≪ ν := hPPos ▸ withDensity_absolutelyContinuous ν _
  have hPNeg_ac : PNeg ≪ ν := hPNeg ▸ withDensity_absolutelyContinuous ν _
  have hrnPos : PPos.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (pPos x) := by
    rw [hPPos]; exact Measure.rnDeriv_withDensity₀ ν hpPos_m.ennreal_ofReal
  have hrnNeg : PNeg.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (pNeg x) := by
    rw [hPNeg]; exact Measure.rnDeriv_withDensity₀ ν hpNeg_m.ennreal_ofReal
  filter_upwards [Measure.rnDeriv_eq_div (ξ := ν) hPPos_ac hPNeg_ac,
    hPNeg_ac.ae_le hrnPos, hPNeg_ac.ae_le hrnNeg, hPNeg_ac.ae_le hpPos_nn,
    hPNeg_ac.ae_le hpNeg_nn] with x hx h1 h2 hnn1 hnn2
  dsimp only [Pi.zero_apply] at hnn1 hnn2
  rw [hx, h1, h2, ENNReal.toReal_div, ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2]

private lemma ae_div_eq_ratio_core {𝒳 : Type*} [MeasurableSpace 𝒳] {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] {tStar : 𝒳 → ℝ}
    (htStar_m : Measurable tStar) {p : 𝒳 → ℝ}
    (hdata : (fun x ↦ (PPos.rnDeriv PNeg x).toReal) =ᵐ[PNeg] p)
    (hrn_inv : (fun x ↦ (PPos.map tStar).rnDeriv (PNeg.map tStar) (tStar x)) =ᵐ[PNeg]
      PPos.rnDeriv PNeg) {fPos fNeg : ℝ → ℝ}
    (hfPos_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hfNeg_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_nn : 0 ≤ᵐ[volume] fNeg) :
    (fun x ↦ fPos (tStar x) / fNeg (tStar x)) =ᵐ[PNeg] p := by
  have _ : IsProbabilityMeasure (PPos.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have hscore := ae_of_ae_map htStar_m.aemeasurable
    (toReal_rnDeriv_eq_div_withDensity hfPos_eq hfNeg_eq hfPos_m hfNeg_m hfPos_nn hfNeg_nn)
  filter_upwards [hscore, hrn_inv, hdata] with x h1 h2 h3; rw [← h1, h2, h3]

/-- **Eq. (3), density-ratio specialization (`\label{eq.ratiosratioisratio}`)**: for `ν`-densities
`pPos, pNeg` (`PPos ≪ PNeg`), `tStar =ᵐ[PNeg] γ ∘ (pPos / pNeg)`, and pushforward densities
`fPos, fNeg`, `(fPos (tStar x) / fNeg (tStar x)) =ᵐ[PNeg] pPos x / pNeg x`. -/
theorem ae_div_eq_ratio_of_withDensity_map {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ} (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0)) (hγ_meas : Measurable γ)
    {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (pPos x / pNeg x)) {fPos fNeg : ℝ → ℝ}
    (hfPos_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hfNeg_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_nn : 0 ≤ᵐ[volume] fNeg) :
    (fun x ↦ fPos (tStar x) / fNeg (tStar x)) =ᵐ[PNeg] fun x ↦ pPos x / pNeg x := by
  have hdata := toReal_rnDeriv_eq_div_withDensity hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn
  have htStar_rn : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal) := by
    filter_upwards [htStar_ae, hdata] with x h1 h2; rw [h1, h2]
  exact ae_div_eq_ratio_core htStar_m hdata
    (rnDeriv_map_optimalScore hPQ hγ_mono hγ_meas htStar_rn)
    hfPos_eq hfNeg_eq hfPos_m hfNeg_m hfPos_nn hfNeg_nn

/-- **Eq. (3), `(0, ∞)` density-ratio specialization**: variant of
`ae_div_eq_ratio_of_withDensity_map` for `StrictMonoOn γ (Ioi 0)` and `ν`-a.e. positive
`pPos, pNeg`. -/
theorem ae_div_eq_ratio_of_withDensity_map_Ioi {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ} (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_pos : ∀ᵐ x ∂ν, 0 < pPos x) (hpNeg_pos : ∀ᵐ x ∂ν, 0 < pNeg x) (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ioi 0)) (hγ_meas : Measurable γ)
    {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (pPos x / pNeg x)) {fPos fNeg : ℝ → ℝ}
    (hfPos_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hfNeg_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_nn : 0 ≤ᵐ[volume] fNeg) :
    (fun x ↦ fPos (tStar x) / fNeg (tStar x)) =ᵐ[PNeg] fun x ↦ pPos x / pNeg x := by
  have hdata := toReal_rnDeriv_eq_div_withDensity hPPos hPNeg hpPos_m hpNeg_m
    (hpPos_pos.mono fun _ h ↦ h.le) (hpNeg_pos.mono fun _ h ↦ h.le)
  have hPNeg_ac : PNeg ≪ ν := hPNeg ▸ withDensity_absolutelyContinuous ν _
  have hrn_pos : ∀ᵐ x ∂PNeg, 0 < PPos.rnDeriv PNeg x := by
    filter_upwards [hdata, hPNeg_ac.ae_le hpPos_pos, hPNeg_ac.ae_le hpNeg_pos] with x hd h1 h2
    exact (ENNReal.toReal_pos_iff.mp (by rw [hd]; exact div_pos h1 h2)).1
  have htStar_rn : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal) := by
    filter_upwards [htStar_ae, hdata] with x h1 h2; rw [h1, h2]
  exact ae_div_eq_ratio_core htStar_m hdata
    (rnDeriv_map_optimalScore_Ioi hPQ hγ_mono hγ_meas hrn_pos htStar_rn)
    hfPos_eq hfNeg_eq hfPos_m hfNeg_m hfPos_nn hfNeg_nn

end EqThree

/-! ### Eq. (4) & Eq. (6): Data-processing equality and slope of the optimal ROC curve -/

section EqFourAndSix

/-- **Eq. (4) (`\label{eq.optimal.length}`)**: any optimal score `tStar =ᵐ[PNeg] γ ∘ rnDeriv`
(`γ` measurable and strictly increasing on `[0, ∞)`) attains equality in ROC divergence data
processing. -/
theorem fDiv_rocDivGenerator_map_eq_of_strictMonoOn {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0))
    (hγ_meas : Measurable γ) {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal)) :
    fDiv rocDivGenerator (PPos.map tStar) (PNeg.map tStar) = fDiv rocDivGenerator PPos PNeg :=
  (fDiv_eq_of_rnDeriv_comp_ae convexOn_Ioi_rocDivGenerator (hPQ.map htStar_m) hPQ htStar_m rfl
    (rnDeriv_map_optimalScore hPQ hγ_mono hγ_meas htStar_ae).symm).symm

/-- **Eq. (4), `(0, ∞)` variant**: equality in ROC divergence data processing for
`StrictMonoOn γ (Ioi 0)` when `0 < PPos.rnDeriv PNeg x` `PNeg`-a.e. -/
theorem fDiv_rocDivGenerator_map_eq_of_strictMonoOn_Ioi {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ioi 0))
    (hγ_meas : Measurable γ) (hpos : ∀ᵐ x ∂PNeg, 0 < PPos.rnDeriv PNeg x) {tStar : 𝒳 → ℝ}
    (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal)) :
    fDiv rocDivGenerator (PPos.map tStar) (PNeg.map tStar) = fDiv rocDivGenerator PPos PNeg :=
  (fDiv_eq_of_rnDeriv_comp_ae convexOn_Ioi_rocDivGenerator (hPQ.map htStar_m) hPQ htStar_m rfl
    (rnDeriv_map_optimalScore_Ioi hPQ hγ_mono hγ_meas hpos htStar_ae).symm).symm

/-- **Eq. (4), arc-length equality (`\label{eq.optimal.length}`)**: for an optimal score `tStar`
matching `γ (pPos / pNeg)` `PNeg`-a.e. (`γ` `StrictMonoOn` on `[0, ∞)` and measurable) whose
pushforwards have densities `fPos, fNeg`,
`rocArcLength fPos fNeg = dataRocArcLength ν pPos pNeg`. -/
theorem rocArcLength_optimal_eq_dataRocArcLength {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ} (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0)) (hγ_meas : Measurable γ)
    {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (pPos x / pNeg x)) {fPos fNeg : ℝ → ℝ}
    (hfPos_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hfNeg_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_nn : 0 ≤ᵐ[volume] fNeg) :
    rocArcLength fPos fNeg = dataRocArcLength ν pPos pNeg := by
  have _ : IsProbabilityMeasure (PPos.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have hdata := toReal_rnDeriv_eq_div_withDensity hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn
  have htStar_rn : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal) := by
    filter_upwards [htStar_ae, hdata] with x h1 h2; rw [h1, h2]
  have hfDiv_eq := fDiv_rocDivGenerator_map_eq_of_strictMonoOn hPQ hγ_mono
    hγ_meas htStar_m htStar_rn
  have hd_score := fDiv_rocDivGenerator_of_withDensity
    hfPos_eq hfNeg_eq hfPos_m hfNeg_m hfPos_nn hfNeg_nn (hPQ.map htStar_m)
  have hd_data := fDiv_rocDivGenerator_of_withDensity
    hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn hPQ
  rw [hd_score, hd_data, ← rocArcLength_eq_dataRocArcLength] at hfDiv_eq
  have hlo1 := sqrt_two_le_dataRocArcLength_of_withDensity hfPos_eq hfNeg_eq hfPos_m hfNeg_m
    hfPos_nn hfNeg_nn
  rw [← rocArcLength_eq_dataRocArcLength] at hlo1
  have hlo2 := sqrt_two_le_dataRocArcLength_of_withDensity hPPos hPNeg hpPos_m hpNeg_m
    hpPos_nn hpNeg_nn
  linarith [(ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr hlo1) (sub_nonneg.mpr hlo2)).mp hfDiv_eq]

/-- **Eq. (6) (`\label{eq.slope.angle}`)**: at `s₀ ∈ (0, 1)` where
`genInvSurvival (survivalFun (PNeg.map tStar)) s₀ = tStar x₀`, the derivative of the optimal ROC
curve equals `pPos x₀ / pNeg x₀` when `fPos, fNeg` are continuous at `tStar x₀` (`fNeg > 0`) and
`fPos (tStar x₀) / fNeg (tStar x₀) = pPos x₀ / pNeg x₀`. -/
theorem deriv_rocCurve_optimal_eq_ratio {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] {fPos fNeg : ℝ → ℝ}
    (hfPos_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hfNeg_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg) (hfPos_nn : 0 ≤ᵐ[volume] fPos)
    (hfNeg_pos : ∀ τ, 0 < fNeg τ) {pPos pNeg : 𝒳 → ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    {x₀ : 𝒳} (hx₀ : genInvSurvival (survivalFun (PNeg.map tStar)) s₀ = tStar x₀)
    (hfPos_c : ContinuousAt fPos (tStar x₀)) (hfNeg_c : ContinuousAt fNeg (tStar x₀))
    (hratio : fPos (tStar x₀) / fNeg (tStar x₀) = pPos x₀ / pNeg x₀) :
    deriv (rocCurve (PPos.map tStar) (PNeg.map tStar)) s₀ = pPos x₀ / pNeg x₀ := by
  have _ : IsProbabilityMeasure (PPos.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  rw [deriv_rocCurve hfPos_eq hfNeg_eq hfPos_m hfNeg_m hfPos_nn hfNeg_pos hs₀
    (by rwa [hx₀]) (by rwa [hx₀]), hx₀, hratio]

/-- **Eq. (6), `PNeg`-a.e. criterion**: for `ν`-densities `pPos, pNeg` (`PPos ≪ PNeg`), optimal
score `tStar`, and continuous pushforward densities `fPos ≥ 0, fNeg > 0`, the slope of the optimal
ROC curve at `tStar x` equals `pPos x / pNeg x` for `PNeg`-a.e. `x`. -/
theorem ae_deriv_rocCurve_survivalFun_optimal_eq_ratio {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ν : Measure 𝒳} [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0)) (hγ_meas : Measurable γ)
    {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (pPos x / pNeg x)) {fPos fNeg : ℝ → ℝ}
    (hfPos_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hfNeg_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_pos : ∀ τ, 0 < fNeg τ) :
    (fun x ↦ deriv (rocCurve (PPos.map tStar) (PNeg.map tStar))
      (survivalFun (PNeg.map tStar) (tStar x))) =ᵐ[PNeg] fun x ↦ pPos x / pNeg x := by
  have _ : IsProbabilityMeasure (PPos.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have hae_ratio := ae_div_eq_ratio_of_withDensity_map hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn
    hPQ hγ_mono hγ_meas htStar_m htStar_ae hfPos_eq hfNeg_eq hfPos_c.aemeasurable
    hfNeg_c.aemeasurable hfPos_nn (ae_of_all _ fun τ ↦ (hfNeg_pos τ).le)
  filter_upwards [hae_ratio] with x hx
  rw [deriv_rocCurve_survivalFun hfPos_eq hfNeg_eq hfPos_c.aemeasurable hfNeg_c.aemeasurable
    hfPos_nn hfNeg_pos hfPos_c.continuousAt hfNeg_c.continuousAt, hx]

end EqFourAndSix

/-! ### Concrete Eq. (3), Eq. (4), and data-processing witnesses -/

section Witnesses

/-- **Continuous level-set ratio witness (Eq. (3))**: on `D = (0, 1]` with constant level-set
densities `a = 1 / 3`, `b = 1 / 2`, `(∫ x in D, a x) / (∫ x in D, b x) = 2 / 3`. -/
theorem continuous_piecewise_level_set_ratio :
    (∫ _x in Set.Ioc (0 : ℝ) 1, (1 / 3 : ℝ)) / (∫ _x in Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ)) =
      2 / 3 := by
  have hpos : 0 < ∫ _x in Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]; norm_num
  have heq := setIntegral_div_eq_of_injOn (ν := volume)
    measurableSet_Ioc.nullMeasurableSet (a := fun _ ↦ (1 / 3 : ℝ)) (b := fun _ ↦ (1 / 2 : ℝ))
    (γ := id) (C := 2 / 3) (fun _ _ _ _ h ↦ h)
    (fun _ _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩) hpos (x₀ := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  exact heq.trans (by norm_num)

/-- **Discrete `Fin 3` witness with non-injective optimal score `tStar` (`tStar 1 = tStar 2`)**:
verifies Eq. (3) level-set pooling on `{1, 2}`, Eq. (3) pushforward Radon–Nikodym invariance,
Eq. (4) equality for `tStar`, and strict data-processing drop for coarse `t_sub`. -/
theorem fin3_optimal_score_dataProcessing_witness :
    let pPos : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 3 / 8
    let pNeg : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 4
    let PPos : Measure (Fin 3) := Measure.count.withDensity fun i ↦ ENNReal.ofReal (pPos i)
    let PNeg : Measure (Fin 3) := Measure.count.withDensity fun i ↦ ENNReal.ofReal (pNeg i)
    let tStar : Fin 3 → ℝ := fun i ↦ pPos i / pNeg i + 1
    let t_sub : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
    IsProbabilityMeasure PPos ∧ IsProbabilityMeasure PNeg ∧ PPos ≪ PNeg ∧ tStar 1 = tStar 2 ∧
      (∫ x in ({1, 2} : Set (Fin 3)), pPos x ∂Measure.count) /
        (∫ x in ({1, 2} : Set (Fin 3)), pNeg x ∂Measure.count) = 3 / 2 ∧
      (fun x ↦ (PPos.map tStar).rnDeriv (PNeg.map tStar) (tStar x)) =ᵐ[PNeg] PPos.rnDeriv PNeg ∧
      InformationTheory.fDiv rocDivGenerator (PPos.map tStar) (PNeg.map tStar) =
        InformationTheory.fDiv rocDivGenerator PPos PNeg ∧
      InformationTheory.fDiv rocDivGenerator (PPos.map t_sub) (PNeg.map t_sub) <
        InformationTheory.fDiv rocDivGenerator PPos PNeg := by
  intro pPos pNeg PPos PNeg tStar t_sub
  have hpPos_pos : ∀ i, 0 < pPos i := fun i ↦ by fin_cases i <;> norm_num [pPos]
  have hpNeg_pos : ∀ i, 0 < pNeg i := fun i ↦ by fin_cases i <;> norm_num [pNeg]
  have hprobPos : IsProbabilityMeasure PPos := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (ae_of_all _ fun i ↦ (hpPos_pos i).le), integral_count]
    norm_num [Fin.sum_univ_three, pPos]⟩
  have hprobNeg : IsProbabilityMeasure PNeg := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (ae_of_all _ fun i ↦ (hpNeg_pos i).le), integral_count]
    norm_num [Fin.sum_univ_three, pNeg]⟩
  have hcount_ac : (Measure.count : Measure (Fin 3)) ≪ PNeg :=
    withDensity_absolutelyContinuous' (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun i ↦ (ENNReal.ofReal_pos.mpr (hpNeg_pos i)).ne')
  have hPQ : PPos ≪ PNeg := (withDensity_absolutelyContinuous _ _).trans hcount_ac
  have hcoll : tStar 1 = tStar 2 := by norm_num [tStar, pPos, pNeg]
  have hD_set : ({1, 2} : Set (Fin 3)) = (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    simp
  have hD_pos : 0 < ∫ x in ({1, 2} : Set (Fin 3)), pNeg x ∂Measure.count := by
    rw [hD_set, setIntegral_finset _ Integrable.of_finite.integrableOn]
    simp [measureReal_def, pNeg]
  have hlevel : (∫ x in ({1, 2} : Set (Fin 3)), pPos x ∂Measure.count) /
      (∫ x in ({1, 2} : Set (Fin 3)), pNeg x ∂Measure.count) = 3 / 2 := by
    have heq := setIntegral_div_eq_of_injOn (ν := Measure.count)
      (MeasurableSet.of_discrete.nullMeasurableSet) (a := pPos) (b := pNeg) (γ := fun r ↦ r + 1)
      (C := 5 / 2) (fun _ _ _ _ h ↦ by linarith)
      (fun x hx ↦ by
        rcases hx with rfl | rfl <;>
          exact ⟨(hpPos_pos _).le, hpNeg_pos _, by norm_num [pPos, pNeg]⟩)
      hD_pos (x₀ := 1) (by simp)
    exact heq.trans (by norm_num [pPos, pNeg])
  have hdata := toReal_rnDeriv_eq_div_withDensity (ν := Measure.count) (pPos := pPos) (pNeg := pNeg)
    rfl rfl (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
    (ae_of_all _ fun i ↦ (hpPos_pos i).le) (ae_of_all _ fun i ↦ (hpNeg_pos i).le)
  have htStar_rn : tStar =ᵐ[PNeg] fun i ↦ (PPos.rnDeriv PNeg i).toReal + 1 := by
    filter_upwards [hdata] with i hi; dsimp [tStar]; rw [hi]
  have hrn_inv := rnDeriv_map_optimalScore hPQ (γ := fun r ↦ r + 1)
    (fun _ _ _ _ h ↦ by dsimp only; linarith) (measurable_id.add measurable_const) htStar_rn
  have hfDiv_eq := fDiv_rocDivGenerator_map_eq_of_strictMonoOn hPQ
    (γ := fun r ↦ r + 1) (fun _ _ _ _ h ↦ by dsimp only; linarith)
    (measurable_id.add measurable_const) (measurable_of_finite _) htStar_rn
  have hfull_arc : dataRocArcLength Measure.count pPos pNeg = (√5 + √13) / 4 := by
    rw [dataRocArcLength_apply, integral_count]
    simp only [Fin.sum_univ_three, Fin.isValue, pPos, pNeg]
    norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hfDiv_full : InformationTheory.fDiv rocDivGenerator PPos PNeg =
      ENNReal.ofReal ((√5 + √13) / 4 - √2) := by
    rw [fDiv_rocDivGenerator_of_withDensity (ν := Measure.count) (pPos := pPos)
        (pNeg := pNeg) rfl rfl (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aemeasurable (ae_of_all _ fun i ↦ (hpPos_pos i).le)
        (ae_of_all _ fun i ↦ (hpNeg_pos i).le) hPQ,
      hfull_arc]
  have _ : IsProbabilityMeasure (PPos.map t_sub) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map t_sub) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  have hsub_mass (P : Measure (Fin 3)) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
      (hP : P = Measure.count.withDensity fun i ↦ ENNReal.ofReal (w i)) (y : ℝ) :
      (P.map t_sub).real {y} = ∑ i : Fin 3, if t_sub i = y then w i else 0 := by
    rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton y), hP,
      TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hw) MeasurableSet.of_discrete
        (measurable_of_finite w).aemeasurable,
      ← integral_indicator MeasurableSet.of_discrete, integral_count]
    classical
    apply Finset.sum_congr rfl; intro i _
    by_cases hiy : t_sub i = y <;> simp [hiy]
  have hsub_rn (y : ℝ) (hy_pos : 0 < (PNeg.map t_sub).real {y}) :
      ((PPos.map t_sub).rnDeriv (PNeg.map t_sub) y).toReal =
        (PPos.map t_sub).real {y} / (PNeg.map t_sub).real {y} := by
    have hset := Measure.setIntegral_toReal_rnDeriv (hPQ.map (measurable_of_finite t_sub)) {y}
    rw [integral_singleton, smul_eq_mul] at hset
    exact (eq_div_iff hy_pos.ne').mpr (by linarith)
  have hpNeg_sub0 : (PNeg.map t_sub).real {0} = 3 / 4 := by
    rw [hsub_mass PNeg pNeg (fun i ↦ (hpNeg_pos i).le) rfl 0, Fin.sum_univ_three]
    norm_num [t_sub, pNeg]
  have hpNeg_sub1 : (PNeg.map t_sub).real {1} = 1 / 4 := by
    rw [hsub_mass PNeg pNeg (fun i ↦ (hpNeg_pos i).le) rfl 1, Fin.sum_univ_three]
    norm_num [t_sub, pNeg]
  have hpPos_sub0 : (PPos.map t_sub).real {0} = 5 / 8 := by
    rw [hsub_mass PPos pPos (fun i ↦ (hpPos_pos i).le) rfl 0, Fin.sum_univ_three]
    norm_num [t_sub, pPos]
  have hpPos_sub1 : (PPos.map t_sub).real {1} = 3 / 8 := by
    rw [hsub_mass PPos pPos (fun i ↦ (hpPos_pos i).le) rfl 1, Fin.sum_univ_three]
    norm_num [t_sub, pPos]
  have hrn_sub0 : ((PPos.map t_sub).rnDeriv (PNeg.map t_sub) 0).toReal = 5 / 6 := by
    rw [hsub_rn 0 (by rw [hpNeg_sub0]; norm_num), hpPos_sub0, hpNeg_sub0]; norm_num
  have hrn_sub1 : ((PPos.map t_sub).rnDeriv (PNeg.map t_sub) 1).toReal = 3 / 2 := by
    rw [hsub_rn 1 (by rw [hpNeg_sub1]; norm_num), hpPos_sub1, hpNeg_sub1]; norm_num
  have hfDiv_sub : InformationTheory.fDiv rocDivGenerator
      (PPos.map t_sub) (PNeg.map t_sub) = ENNReal.ofReal ((√61 + √13) / 8 - √2) := by
    rw [fDiv_rocDivGenerator_eq_of_ac (hPQ.map (measurable_of_finite _))]
    congr 2
    have hm_int : AEStronglyMeasurable
        (fun y ↦ √(((PPos.map t_sub).rnDeriv (PNeg.map t_sub) y).toReal ^ 2 + 1))
        (PNeg.map t_sub) :=
      ((Real.continuous_sqrt.measurable.comp
        (((((PPos.map t_sub).measurable_rnDeriv (PNeg.map t_sub)).ennreal_toReal).pow_const 2).add
          measurable_const)).aestronglyMeasurable)
    rw [integral_map (measurable_of_finite _).aemeasurable hm_int,
      TauCeti.Probability.integral_withDensity_ofReal (measurable_of_finite _).aemeasurable
        (ae_of_all _ fun i ↦ (hpNeg_pos i).le),
      integral_count]
    simp only [Fin.sum_univ_three, Fin.isValue, smul_eq_mul, pNeg]
    have ht0 : t_sub 0 = 0 := by norm_num [t_sub]
    have ht1 : t_sub 1 = 0 := by norm_num [t_sub]
    have ht2 : t_sub 2 = 1 := by norm_num [t_sub]
    rw [ht0, ht1, ht2, hrn_sub0, hrn_sub1]
    norm_num
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hsqrt65 : 8 < √65 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt_real : (√61 + √13) / 8 - √2 < (√5 + √13) / 4 - √2 := by
    have hlt_sq : √61 < 2 * √5 + √13 := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      rw [Real.sq_sqrt (by norm_num), add_sq, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]
      have hmul : √5 * √13 = √65 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
      nlinarith [hmul, hsqrt65]
    linarith
  have hpos_full : 0 < (√5 + √13) / 4 - √2 := by
    have hsq_pos : (4 * √2) ^ 2 < (√5 + √13) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, add_sq, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]
      have hmul : √5 * √13 = √65 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
      nlinarith [hmul, hsqrt65]
    have h42 : 4 * √2 < √5 + √13 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_pos
    linarith
  have hstrict : InformationTheory.fDiv rocDivGenerator
      (PPos.map t_sub) (PNeg.map t_sub) <
      InformationTheory.fDiv rocDivGenerator PPos PNeg := by
    rw [hfDiv_sub, hfDiv_full]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_full).mpr hlt_real
  exact ⟨hprobPos, hprobNeg, hPQ, hcoll, hlevel, hrn_inv, hfDiv_eq, hstrict⟩

end Witnesses

end Papers.arxiv_2110_09651
