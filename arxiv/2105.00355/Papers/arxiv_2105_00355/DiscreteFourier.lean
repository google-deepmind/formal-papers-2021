module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00355.BrillouinZone
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Discrete Fourier Transform Isomorphisms, Plancherel Identity, and Parseval Duality

Analytical properties of the scaled discrete Fourier transform $\mathcal{F}_h$ and inverse
$\mathcal{F}_h^{-1}$ between the spatial lattice $h\mathbb{Z}^n$ and the Brillouin zone
$Q_h = (-\pi/h, \pi/h]^n$ from Section 2.2 of Nelson Faustino, *On fractional semidiscrete Dirac
operators of Lévy-Leblond type* (`arXiv:2105.00355v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.volume_brillouinZone`, `instIsFiniteMeasureRestrictBrillouinZone`,
  `integrableOn_brillouinZone_of_L2`: exact Brillouin-zone volume $(2\pi/h)^n$, finite restricted
  Lebesgue measure, and $L_1(Q_h)$ integrability of $L_2(Q_h)$.
* `Papers.arxiv_2105_00355.qhInner_congr_ae`, `dagConj_qhInner`, `qhInner_mul_right`,
  `qhInner_mul_left_dagConj`: sesquilinearity and $\dagger$-symmetry of
  $\langle \cdot, \cdot \rangle_{Q_h}$.
* `Papers.arxiv_2105_00355.discreteFourierL2Equiv`, `discreteFourierL2Equiv_symm_apply`,
  `coeFn_discreteFourierL2Equiv_of_summable`, `coeFn_discreteFourierL2Equiv_schwartz`: isometric
  $\mathbb{C}$-linear isomorphism $\ell_2(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})
  \simeq L_2(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ and pointwise series agreement.
* `Papers.arxiv_2105_00355.discreteFourierInv_congr_ae`, `discreteFourierInv_discreteFourier`,
  `discreteFourierInv_discreteFourierPeriodic`, `discreteFourierInv_discreteFourier_schwartz`,
  `discreteFourier_discreteFourierInv_ae`: Fourier inversion formulas on $h\mathbb{Z}^n$ and $Q_h$.
* `Papers.arxiv_2105_00355.discreteFourierL2Equiv_compLp_clMulRight`,
  `qhInner_discreteFourierL2Equiv`, `qhInner_discreteFourierL2Equiv_eq_lpInner`,
  `qhInner_discreteFourier_eq_lpInner`, `qhInner_discreteFourier_schwartz_eq_lpInner`:
  Clifford-valued Plancherel and Parseval relations.

## Source correspondence

* Section 2.2, eqs. `BilinearFormQh`, `discreteFh`, `FourierInversion`, `Parseval`
  (`LevyLeblond_Preprint.tex:349-384`): `volume_brillouinZone`, `qhInner_mul_right`,
  `qhInner_mul_left_dagConj`, `discreteFourierL2Equiv`, `discreteFourierInv_discreteFourier`,
  `discreteFourier_discreteFourierInv_ae`, `qhInner_discreteFourierL2Equiv`,
  `qhInner_discreteFourierL2Equiv_eq_lpInner`, `qhInner_discreteFourier_eq_lpInner`,
  `qhInner_discreteFourier_schwartz_eq_lpInner`.

## Formalization Notes

None.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h
private abbrev BladeIdx (n : ℕ) := Finset (Fin (n + n))
private noncomputable abbrev torusHaar (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle
private noncomputable abbrev TorusL2 (n : ℕ) := Lp ℂ 2 (torusHaar n)

/-! ### 1. Blade Coordinates, Brillouin Zone Volume, and Unit-Torus Rescaling -/

private noncomputable def bladeCoordCLM (n : ℕ) (J : BladeIdx n) : ClN n →L[ℂ] ℂ :=
  ((clBladeBasis n n).coord J).toContinuousLinearMap

private theorem bladeCoordCLM_apply (n : ℕ) (J : BladeIdx n) (a : ClN n) :
    bladeCoordCLM n J a = (clBladeBasis n n).repr a J := rfl

private theorem norm_bladeCoordCLM_apply_le (n : ℕ) (J : BladeIdx n) (a : ClN n) :
    ‖bladeCoordCLM n J a‖ ≤ ‖a‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_clComplex_eq, bladeCoordCLM_apply]
    exact Finset.single_le_sum (f := fun K ↦ ‖(clBladeBasis n n).repr a K‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ J)

private noncomputable def bladeSpanCLM (n : ℕ) (J : BladeIdx n) : ℂ →L[ℂ] ClN n :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (clBladeBasis n n J)

private theorem bladeSpanCLM_apply (n : ℕ) (J : BladeIdx n) (z : ℂ) :
    bladeSpanCLM n J z = z • clBladeBasis n n J := rfl

private theorem clComplex_eq_sum_bladeCoord (n : ℕ) (a : ClN n) :
    ∑ J : BladeIdx n, bladeSpanCLM n J (bladeCoordCLM n J a) = a :=
  (clBladeBasis n n).sum_repr a

private theorem norm_clBladeBasis (n : ℕ) (J : BladeIdx n) : ‖clBladeBasis n n J‖ = 1 := by
  have hsq : ‖clBladeBasis n n J‖ ^ 2 = 1 := by
    rw [norm_sq_clComplex_eq, Finset.sum_eq_single J]
    · simp
    · intro K _ hKJ; simp [hKJ]
    · simp
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (clBladeBasis n n J)])

private noncomputable def torusBase (n : ℕ) : Fin n → ℝ := fun _ ↦ -1 / 2

private noncomputable def torusCube (n : ℕ) : Set (Fin n → ℝ) :=
  {u | ∀ j : Fin n, u j ∈ Set.Ioc (torusBase n j) (torusBase n j + 1)}

private noncomputable def torusScaleCLE (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (Fin n → ℝ) ≃L[ℝ] Rn n :=
  (Units.mk0 (2 * Real.pi / h) (by positivity) • ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm

private theorem torusScaleCLE_apply (n : ℕ) {h : ℝ} (hh : 0 < h) (u : Fin n → ℝ) (j : Fin n) :
    (torusScaleCLE n hh u).ofLp j = (2 * Real.pi / h) * u j := rfl

private theorem torusScaleCLE_symm_apply (n : ℕ) {h : ℝ} (hh : 0 < h) (ξ : Rn n) (j : Fin n) :
    (torusScaleCLE n hh).symm ξ j = (h / (2 * Real.pi)) * ξ.ofLp j := by
  have h1 := congrArg (fun y : Rn n ↦ y.ofLp j) ((torusScaleCLE n hh).apply_symm_apply ξ)
  dsimp only [torusScaleCLE_apply] at h1
  calc (torusScaleCLE n hh).symm ξ j
      = (h / (2 * Real.pi)) * ((2 * Real.pi / h) * (torusScaleCLE n hh).symm ξ j) := by
        field_simp [hh.ne']
    _ = (h / (2 * Real.pi)) * ξ.ofLp j := by rw [h1]

private noncomputable def toTorus (n : ℕ) (h : ℝ) (ξ : Rn n) : UnitAddTorus (Fin n) :=
  fun j ↦ (((h / (2 * Real.pi)) * ξ.ofLp j : ℝ) : UnitAddCircle)

private noncomputable def fromTorusQ (n : ℕ) {h : ℝ} (hh : 0 < h)
    (z : UnitAddTorus (Fin n)) : Rn n :=
  torusScaleCLE n hh ((UnitAddTorus.measurableEquivPiIoc (torusBase n) z).1)

private theorem mem_torusCube_iff_scale {n : ℕ} {h : ℝ} (hh : 0 < h) {u : Fin n → ℝ} :
    u ∈ torusCube n ↔ torusScaleCLE n hh u ∈ brillouinZone n h := by
  simp only [torusCube, torusBase, Set.mem_ofPred_eq, mem_brillouinZone_iff, Set.mem_Ioc,
    torusScaleCLE_apply]
  refine forall_congr' fun j ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * Real.pi / h)
    linarith [show (2 * Real.pi / h) * (-1 / 2) = -(Real.pi / h) by field_simp [hh.ne']]
  · have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Real.pi / h)
    linarith [show (2 * Real.pi / h) * (-1 / 2 + 1) = Real.pi / h by field_simp [hh.ne']; ring]
  · have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < h / (2 * Real.pi))
    have heq1 : (h / (2 * Real.pi)) * -(Real.pi / h) = -1 / 2 := by field_simp [hh.ne']
    have heq2 : (h / (2 * Real.pi)) * ((2 * Real.pi / h) * u j) = u j := by field_simp [hh.ne']
    linarith
  · have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ h / (2 * Real.pi))
    have heq1 : (h / (2 * Real.pi)) * (Real.pi / h) = -1 / 2 + 1 := by field_simp [hh.ne']; ring
    have heq2 : (h / (2 * Real.pi)) * ((2 * Real.pi / h) * u j) = u j := by field_simp [hh.ne']
    linarith

private theorem fromTorusQ_mem_brillouinZone (n : ℕ) {h : ℝ} (hh : 0 < h)
    (z : UnitAddTorus (Fin n)) : fromTorusQ n hh z ∈ brillouinZone n h :=
  (mem_torusCube_iff_scale hh).mp (UnitAddTorus.measurableEquivPiIoc (torusBase n) z).2

private theorem toTorus_fromTorusQ (n : ℕ) {h : ℝ} (hh : 0 < h) (z : UnitAddTorus (Fin n)) :
    toTorus n h (fromTorusQ n hh z) = z := by
  have heq : toTorus n h (fromTorusQ n hh z) =
      (UnitAddTorus.measurableEquivPiIoc (torusBase n)).symm
        (UnitAddTorus.measurableEquivPiIoc (torusBase n) z) := by
    ext j
    simp only [toTorus, fromTorusQ, torusScaleCLE_apply,
      UnitAddTorus.coe_symm_measurableEquivPiIoc_apply]
    congr 1; field_simp [hh.ne']
  rw [heq, MeasurableEquiv.symm_apply_apply]

private theorem fromTorusQ_toTorus_of_mem {n : ℕ} {h : ℝ} (hh : 0 < h) {ξ : Rn n}
    (hξ : ξ ∈ brillouinZone n h) : fromTorusQ n hh (toTorus n h ξ) = ξ := by
  have hu : (torusScaleCLE n hh).symm ξ ∈ torusCube n := by
    rw [mem_torusCube_iff_scale hh, ContinuousLinearEquiv.apply_symm_apply]; exact hξ
  let y : {u : Fin n → ℝ // ∀ j, u j ∈ Set.Ioc (torusBase n j) (torusBase n j + 1)} :=
    ⟨(torusScaleCLE n hh).symm ξ, hu⟩
  have hto : toTorus n h ξ = (UnitAddTorus.measurableEquivPiIoc (torusBase n)).symm y := by
    ext j; simp [toTorus, y, torusScaleCLE_symm_apply n hh]
  rw [fromTorusQ, hto, MeasurableEquiv.apply_symm_apply]
  exact (torusScaleCLE n hh).apply_symm_apply ξ

private theorem continuous_toTorus (n : ℕ) (h : ℝ) : Continuous (toTorus n h) :=
  continuous_pi fun j ↦ QuotientAddGroup.continuous_mk.comp
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j))

private theorem measurable_fromTorusQ (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Measurable (fromTorusQ n hh) :=
  (torusScaleCLE n hh).continuous.measurable.comp <|
    measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (torusBase n)).measurable

private theorem map_restrict_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    Measure.map e (μ.restrict s) = (Measure.map e μ).restrict (e.symm ⁻¹' s) :=
  Measure.ext fun t ht ↦ by
    rw [Measure.map_apply e.measurable ht, Measure.restrict_apply (e.measurable ht),
      Measure.restrict_apply ht, Measure.map_apply e.measurable (ht.inter (e.symm.measurable hs))]
    congr 1; ext x; simp

private noncomputable def normalizedBrillouinMeasure (n : ℕ) (h : ℝ) : Measure (Rn n) :=
  ENNReal.ofReal ((h / (2 * Real.pi)) ^ n) • Measure.restrict volume (brillouinZone n h)

private theorem ae_normalizedBrillouinMeasure_iff {n : ℕ} {h : ℝ} (hh : 0 < h)
    {p : Rn n → Prop} :
    (∀ᵐ ξ ∂normalizedBrillouinMeasure n h, p ξ) ↔
      ∀ᵐ ξ ∂Measure.restrict volume (brillouinZone n h), p ξ := by
  have hc : ENNReal.ofReal ((h / (2 * Real.pi)) ^ n) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  simp only [Filter.Eventually, mem_ae_iff, normalizedBrillouinMeasure, smul_apply,
    smul_eq_mul, mul_eq_zero, hc, false_or]

private theorem ae_eq_normalizedBrillouinMeasure_iff {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    {f g : Rn n → E} :
    (f =ᵐ[normalizedBrillouinMeasure n h] g) ↔
      f =ᵐ[Measure.restrict volume (brillouinZone n h)] g :=
  ae_normalizedBrillouinMeasure_iff hh

private theorem memLp_two_normalizedBrillouinMeasure_iff {n : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] {u : Rn n → E} :
    MemLp u 2 (normalizedBrillouinMeasure n h) ↔
      MemLp u 2 (Measure.restrict volume (brillouinZone n h)) := by
  set c := ENNReal.ofReal ((h / (2 * Real.pi)) ^ n)
  have hc0 : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  change eLpNorm u 2 (c • Measure.restrict volume (brillouinZone n h)) < ⊤ ↔
    eLpNorm u 2 (Measure.restrict volume (brillouinZone n h)) < ⊤
  rw [eLpNorm_smul_measure_of_ne_zero hc0]
  rw [smul_eq_mul, ENNReal.mul_lt_top_iff]
  refine ⟨fun hn ↦ ?_, fun hn ↦ Or.inl ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) hctop, hn⟩⟩
  rcases hn with ⟨_, hlt⟩ | h0 | h0
  · exact hlt
  · exact absurd h0 (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hctop).ne'
  · simp [h0]

private theorem measurePreserving_fromTorusQ (n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (fromTorusQ n hh) (torusHaar n) (normalizedBrillouinMeasure n h) := by
  refine ⟨measurable_fromTorusQ n hh, ?_⟩
  have hmp1 : MeasurePreserving (UnitAddTorus.measurableEquivPiIoc (torusBase n))
      (torusHaar n) (Measure.comap Subtype.val (volume : Measure (Fin n → ℝ))) :=
    UnitAddTorus.measurePreserving_equivPiIoc (torusBase n)
  have hms_cube : MeasurableSet (torusCube n) := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have hmap_sub : Measure.map (Subtype.val :
      {x : Fin n → ℝ | ∀ j, x j ∈ Set.Ioc (torusBase n j) (torusBase n j + 1)} → (Fin n → ℝ))
      (Measure.comap Subtype.val (volume : Measure (Fin n → ℝ))) =
      volume.restrict (torusCube n) :=
    map_comap_subtype_coe hms_cube volume
  let c : ℝ := 2 * Real.pi / h
  have hc : 0 < c := by positivity
  let e_scale : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  let e_tot : (Fin n → ℝ) ≃ᵐ Rn n := e_scale.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ))
  have he_tot : ⇑e_tot = ⇑(torusScaleCLE n hh) := by ext u j; rfl
  have hcomp : fromTorusQ n hh =
      e_tot ∘ Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (torusBase n) := by
    ext z j; simp [fromTorusQ, he_tot]
  rw [hcomp, ← Measure.map_map e_tot.measurable
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (torusBase n)).measurable),
    ← Measure.map_map measurable_subtype_coe
      (UnitAddTorus.measurableEquivPiIoc (torusBase n)).measurable,
    hmp1.map_eq]
  erw [hmap_sub]
  have hpre : e_tot.symm ⁻¹' torusCube n = brillouinZone n h := by
    ext ξ; simp only [Set.mem_preimage]
    have h1 := mem_torusCube_iff_scale hh (u := e_tot.symm ξ)
    have h2 : torusScaleCLE n hh (e_tot.symm ξ) = ξ := by
      rw [← he_tot]; exact e_tot.apply_symm_apply ξ
    rwa [h2] at h1
  have hmap_tot : Measure.map e_tot (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal ((h / (2 * Real.pi)) ^ n) • (volume : Measure (Rn n)) := by
    change Measure.map (MeasurableEquiv.toLp 2 (Fin n → ℝ) ∘ e_scale) volume = _
    rw [← Measure.map_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable e_scale.measurable,
      show (⇑e_scale : (Fin n → ℝ) → (Fin n → ℝ)) = fun x ↦ c • x from rfl,
      Measure.map_addHaar_smul volume hc.ne',
      Measure.map_smul _ (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable,
      MeasurableEquiv.coe_toLp, (PiLp.volume_preserving_toLp (Fin n)).map_eq,
      Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hc n)), ← inv_pow, inv_div]
  change Measure.map (⇑e_tot) (volume.restrict (torusCube n)) = normalizedBrillouinMeasure n h
  rw [map_restrict_measurableEquiv e_tot volume hms_cube, hpre, hmap_tot, Measure.restrict_smul]
  rfl

private theorem measurePreserving_toTorus (n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (toTorus n h) (normalizedBrillouinMeasure n h) (torusHaar n) := by
  refine ⟨(continuous_toTorus n h).measurable, ?_⟩
  rw [← (measurePreserving_fromTorusQ n hh).map_eq,
    Measure.map_map (continuous_toTorus n h).measurable (measurable_fromTorusQ n hh),
    show toTorus n h ∘ fromTorusQ n hh = id from funext (toTorus_fromTorusQ n hh), Measure.map_id]

private theorem fromTorusQ_comp_toTorus_ae (n : ℕ) {h : ℝ} (hh : 0 < h) :
    fromTorusQ n hh ∘ toTorus n h =ᵐ[Measure.restrict volume (brillouinZone n h)] id := by
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
  exact fromTorusQ_toTorus_of_mem hh hξ

private theorem fromTorusQ_comp_toTorus_ae_norm (n : ℕ) {h : ℝ} (hh : 0 < h) :
    fromTorusQ n hh ∘ toTorus n h =ᵐ[normalizedBrillouinMeasure n h] id :=
  (ae_eq_normalizedBrillouinMeasure_iff hh).mpr (fromTorusQ_comp_toTorus_ae n hh)

/-- Exact Lebesgue measure $(2\pi / h)^n$ of the Brillouin zone $Q_h$ for $h > 0$. -/
theorem volume_brillouinZone (n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasureTheory.volume (brillouinZone n h) = ENNReal.ofReal ((2 * Real.pi / h) ^ n) := by
  have huniv : normalizedBrillouinMeasure n h Set.univ = 1 := by
    rw [← Set.preimage_univ (f := toTorus n h), ← Measure.map_apply
      (continuous_toTorus n h).measurable MeasurableSet.univ,
      (measurePreserving_toTorus n hh).map_eq]
    change (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) Set.univ = 1
    rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, measure_univ]
  rw [normalizedBrillouinMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at huniv
  have h1 : (2 * Real.pi / h) * (h / (2 * Real.pi)) = 1 := by field_simp [hh.ne']
  calc volume (brillouinZone n h)
      = ENNReal.ofReal ((2 * Real.pi / h) ^ n) *
          (ENNReal.ofReal ((h / (2 * Real.pi)) ^ n) * volume (brillouinZone n h)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, h1, one_pow,
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal ((2 * Real.pi / h) ^ n) := by rw [huniv, mul_one]

/-- Restricted Lebesgue measure on the Brillouin zone $Q_h$ is always a finite measure. -/
scoped instance instIsFiniteMeasureRestrictBrillouinZone (n : ℕ) (h : ℝ) :
    IsFiniteMeasure (MeasureTheory.volume.restrict (brillouinZone n h)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  have hsub : brillouinZone n h ⊆
      WithLp.ofLp ⁻¹' Metric.closedBall (0 : Fin n → ℝ) |Real.pi / h| := fun ξ hξ ↦ by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (abs_nonneg _), Real.norm_eq_abs]
    exact fun j ↦ abs_le.mpr
      ⟨(neg_le_neg (le_abs_self _)).trans (mem_brillouinZone_iff.mp hξ j).1.le,
        (mem_brillouinZone_iff.mp hξ j).2.trans (le_abs_self _)⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [← Measure.map_apply (PiLp.volume_preserving_ofLp (Fin n)).measurable
    Metric.isClosed_closedBall.measurableSet, (PiLp.volume_preserving_ofLp (Fin n)).map_eq]
  exact measure_closedBall_lt_top

/-- Every $L_2(Q_h)$ function is Bochner-integrable on the Brillouin zone $Q_h$. -/
theorem integrableOn_brillouinZone_of_L2 {n : ℕ} {h : ℝ} (g : L2Brillouin n h) :
    IntegrableOn g (brillouinZone n h) :=
  (Lp.memLp g).integrable one_le_two

private theorem setIntegral_brillouinZone_eq_torus {n : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : UnitAddTorus (Fin n) → E) :
    ∫ ξ in brillouinZone n h, F (toTorus n h ξ) =
      ((2 * Real.pi / h) ^ n : ℝ) • ∫ z : UnitAddTorus (Fin n), F z ∂torusHaar n := by
  let c : ℝ := h / (2 * Real.pi)
  have hc : 0 < c := by positivity
  let e_smul : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  let e : Rn n ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.trans e_smul
  have he_apply (ξ : Rn n) : e ξ = (torusScaleCLE n hh).symm ξ := by
    ext j; simp [e, e_smul, c, torusScaleCLE_symm_apply n hh]
  have hpre : e.symm ⁻¹' brillouinZone n h = torusCube n := by
    ext u; simp only [Set.mem_preimage]
    have h2 : e.symm u = torusScaleCLE n hh u :=
      e.injective (by rw [e.apply_symm_apply, he_apply, ContinuousLinearEquiv.symm_apply_apply])
    rw [h2]; exact (mem_torusCube_iff_scale hh).symm
  have hmap : Measure.map e (volume : Measure (Rn n)) =
      ENNReal.ofReal ((2 * Real.pi / h) ^ n) • (volume : Measure (Fin n → ℝ)) := by
    change Measure.map (e_smul ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm) volume = _
    rw [← Measure.map_map e_smul.measurable (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).map_eq,
      show (⇑e_smul : (Fin n → ℝ) → (Fin n → ℝ)) = fun x ↦ c • x from rfl,
      Measure.map_addHaar_smul volume hc.ne', Module.finrank_fin_fun,
      abs_of_pos (inv_pos.mpr (pow_pos hc n)), ← inv_pow, inv_div]
  have hint := (integral_map_equiv e (μ := volume.restrict (brillouinZone n h))
    (fun u : Fin n → ℝ ↦ F (fun j ↦ (u j : UnitAddCircle)))).symm
  have hto : ∀ ξ : Rn n, (fun j ↦ (e ξ j : UnitAddCircle)) = toTorus n h ξ := fun ξ ↦ by
    ext j; simp [e, e_smul, c, toTorus]
  simp_rw [hto] at hint
  rw [hint, map_restrict_measurableEquiv e volume (measurableSet_brillouinZone n h), hpre, hmap,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  exact (UnitAddTorus.integral_preimage F (torusBase n)).symm

private theorem setIntegral_brillouinZone_eq_torus_fromTorusQ {n : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Rn n → E) :
    ∫ ξ in brillouinZone n h, G ξ =
      ((2 * Real.pi / h) ^ n : ℝ) •
        ∫ z : UnitAddTorus (Fin n), G (fromTorusQ n hh z) ∂torusHaar n := by
  rw [setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ hξ ↦
    (congrArg G (fromTorusQ_toTorus_of_mem hh hξ)).symm,
    setIntegral_brillouinZone_eq_torus hh (fun z ↦ G (fromTorusQ n hh z))]

private theorem cexp_inner_eq_mFourier {n : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin n → ℤ) (ξ : Rn n) :
    Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) =
      UnitAddTorus.mFourier k (toTorus n h ξ) := by
  unfold toTorus
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeEquiv_apply, latticePoint_ofLp,
    Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hh0, hpi0]

private theorem cexp_neg_inner_eq_mFourier {n : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin n → ℤ) (ξ : Rn n) :
    Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) =
      UnitAddTorus.mFourier (-k) (toTorus n h ξ) := by
  have hneg : -(latticeEquiv n hh k : Rn n) = (latticeEquiv n hh (-k) : Rn n) := by
    rw [map_neg]; rfl
  rw [show -Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ) =
      Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh (-k) : Rn n) ξ : ℂ) by
    rw [← hneg, inner_neg_left, Complex.ofReal_neg]; ring]
  exact cexp_inner_eq_mFourier hh (-k) ξ

private theorem integral_normedSpace_complexToReal {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] (instR : NormedSpace ℝ E)
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (f : α → E) :
    @MeasureTheory.integral α E _ instR _ μ f =
      @MeasureTheory.integral α E _ NormedSpace.complexToReal _ μ f := by
  have h : instR = NormedSpace.complexToReal :=
    NormedSpace.ext (funext₂ fun r x ↦ by
      change r • x = (r : ℂ) • x
      simpa [Complex.real_smul] using (smul_assoc r (1 : ℂ) x).symm)
  subst h; rfl

private theorem discreteFourierInv_eq_mFourierCoeff {n : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (g : Rn n → E) (k : Fin n → ℤ) :
    discreteFourierInv h g (latticeEquiv n hh k) =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n : ℝ) : ℂ) •
        UnitAddTorus.mFourierCoeff (fun z ↦ g (fromTorusQ n hh z)) k := by
  rw [discreteFourierInv_def, setIntegral_brillouinZone_eq_torus_fromTorusQ hh]
  have hcongr : (∫ z : UnitAddTorus (Fin n),
      Complex.exp (-Complex.I *
        (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) (fromTorusQ n hh z) : ℂ)) •
          g (fromTorusQ n hh z) ∂torusHaar n) =
      UnitAddTorus.mFourierCoeff (fun z ↦ g (fromTorusQ n hh z)) k := by
    simp_rw [cexp_neg_inner_eq_mFourier hh k, toTorus_fromTorusQ n hh]
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact integral_normedSpace_complexToReal _ _
  rw [hcongr, ← algebraMap_smul ℂ ((2 * Real.pi / h) ^ n) _, Complex.coe_algebraMap, smul_smul,
    ← Complex.ofReal_mul]
  congr 2
  rw [div_pow, mul_div_assoc', ← Real.rpow_natCast (2 * Real.pi) n,
    ← Real.rpow_add Real.two_pi_pos]
  congr 2; ring

private theorem continuous_cexp_phase {n : ℕ} (a : Rn n) (s : ℂ) :
    Continuous (fun ξ : Rn n ↦ Complex.exp (s * (@inner ℝ (Rn n) _ a ξ : ℂ))) :=
  Complex.continuous_exp.comp <|
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))

/-! ### 2. `qhInner` Sesquilinearity, $L_2$ Isometric Isomorphism, Inversion, and Parseval -/

/-- Almost-everywhere congruence for `qhInner` on the Brillouin zone $Q_h$. -/
theorem qhInner_congr_ae {n : ℕ} {h : ℝ} {f₁ f₂ g₁ g₂ : EuclideanSpace ℝ (Fin n) → ClComplex n n}
    (hf : f₁ =ᵐ[MeasureTheory.volume.restrict (brillouinZone n h)] f₂)
    (hg : g₁ =ᵐ[MeasureTheory.volume.restrict (brillouinZone n h)] g₂) :
    qhInner h f₁ g₁ = qhInner h f₂ g₂ := by
  rw [qhInner_def, qhInner_def]; refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ξ hξf hξg; rw [hξf, hξg]

@[simp, grind =] theorem dagConj_qhInner {n : ℕ} (h : ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ClComplex n n) :
    dagConj (qhInner h f g) = qhInner h g f := by
  rw [qhInner_def, qhInner_def, ← dagConjRealCLE_apply,
    ← (dagConjRealCLE n n).integral_comp_comm]
  exact setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ by
    simp [dagConj_mul, dagConj_dagConj]

private theorem integrableOn_dagConj_mul_of_L2 {n : ℕ} {h : ℝ} (f g : L2Brillouin n h) :
    IntegrableOn (fun ξ ↦ dagConj (f ξ) * g ξ) (brillouinZone n h) := by
  refine ((memLp_one_iff_integrable.mp ((Lp.memLp f).norm.mul (Lp.memLp g).norm)).const_mul
    (Real.sqrt (2 ^ (n + n)))).mono'
    (by simpa [Pi.mul_def] using
      (((dagConjRealCLE n n).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f)).mul (Lp.aestronglyMeasurable g)))
    (Eventually.of_forall fun ξ ↦ ?_)
  have h1 := norm_mul_le (dagConj (f ξ)) (g ξ); rw [norm_dagConj, mul_assoc] at h1; exact h1

/-- Right Clifford linearity $\langle f, g b \rangle_{Q_h} = \langle f, g \rangle_{Q_h} b$. -/
theorem qhInner_mul_right {n : ℕ} (h : ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ClComplex n n}
    (hint : IntegrableOn (fun ξ ↦ dagConj (f ξ) * g ξ) (brillouinZone n h)) (b : ClComplex n n) :
    qhInner h f (fun ξ ↦ g ξ * b) = qhInner h f g * b := by
  rw [qhInner_def, qhInner_def, ← clMulRightCLM_apply]
  change _ = ((clMulRightCLM b).restrictScalars ℝ) (∫ ξ in brillouinZone n h, dagConj (f ξ) * g ξ)
  rw [← ((clMulRightCLM b).restrictScalars ℝ).integral_comp_comm hint]
  exact setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ by
    rw [ContinuousLinearMap.coe_restrictScalars', clMulRightCLM_apply, mul_assoc]

/-- Left Clifford anti-linearity
$\langle f b, g \rangle_{Q_h} = b^\dagger \langle f, g \rangle_{Q_h}$. -/
theorem qhInner_mul_left_dagConj {n : ℕ} (h : ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ClComplex n n}
    (hint : IntegrableOn (fun ξ ↦ dagConj (f ξ) * g ξ) (brillouinZone n h)) (b : ClComplex n n) :
    qhInner h (fun ξ ↦ f ξ * b) g = dagConj b * qhInner h f g := by
  rw [qhInner_def, qhInner_def, ← clMulLeftCLM_apply]
  change _ = ((clMulLeftCLM (dagConj b)).restrictScalars ℝ)
    (∫ ξ in brillouinZone n h, dagConj (f ξ) * g ξ)
  rw [← ((clMulLeftCLM (dagConj b)).restrictScalars ℝ).integral_comp_comm hint]
  exact setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ by
    rw [ContinuousLinearMap.coe_restrictScalars', clMulLeftCLM_apply, dagConj_mul, mul_assoc]

private theorem norm_sq_L2Brillouin_eq {n : ℕ} {h : ℝ} (g : L2Brillouin n h) :
    ‖g‖ ^ 2 = ∫ ξ in brillouinZone n h, ‖g ξ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦
    (norm_sq_eq_re_inner (𝕜 := ℂ) (g ξ)).symm

private theorem memℓp_bladeCoord_lattice {n : ℕ} {h : ℝ} (hh : 0 < h)
    (f : L2Lattice n h) (J : BladeIdx n) :
    Memℓp (fun k : Fin n → ℤ ↦
      ((h ^ ((n : ℝ) / 2) : ℝ) : ℂ) * bladeCoordCLM n J (f (latticeEquiv n hh k))) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum : Summable (fun k : Fin n → ℤ ↦ ‖(f : Lat n h → ClN n) (latticeEquiv n hh k)‖ ^ 2) :=
    (latticeEquiv n hh).toEquiv.summable_iff.mpr (L2Lattice.summable_norm_sq hh f)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hsum.mul_left (h ^ n))
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hh.le _),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hh.le, show (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) by
      push_cast; ring, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_bladeCoordCLM_apply_le n J _) 2) (pow_nonneg hh.le n)

private noncomputable def latToEll2 (n : ℕ) {h : ℝ} (hh : 0 < h) (J : BladeIdx n) :
    L2Lattice n h →ₗ[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 where
  toFun f := ⟨_, memℓp_bladeCoord_lattice hh f J⟩
  map_add' f₁ f₂ := lp.ext <| funext fun k ↦ by
    simp only [lp.coeFn_add, Pi.add_apply]
    change _ * bladeCoordCLM n J ((f₁ + f₂ : L2Lattice n h) _) = _
    rw [(ae_eq_latticeMeasure_iff hh).mp (Lp.coeFn_add f₁ f₂) (latticeEquiv n hh k),
      Pi.add_apply, map_add, mul_add]
  map_smul' z f := lp.ext <| funext fun k ↦ by
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change _ * bladeCoordCLM n J ((z • f : L2Lattice n h) _) = _
    rw [(ae_eq_latticeMeasure_iff hh).mp (Lp.coeFn_smul z f) (latticeEquiv n hh k),
      Pi.smul_apply, map_smul, smul_eq_mul]; ring

private noncomputable def torusPullbackFun (n : ℕ) {h : ℝ} (hh : 0 < h) (ψ : TorusL2 n) :
    Lp ℂ 2 (Measure.restrict volume (brillouinZone n h)) :=
  let u := Lp.compMeasurePreserving (toTorus n h) (measurePreserving_toTorus n hh) ψ
  let hu := (memLp_two_normalizedBrillouinMeasure_iff hh).mp (Lp.memLp u)
  (((h / (2 * Real.pi)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • hu.toLp u

private theorem coeFn_torusPullbackFun {n : ℕ} {h : ℝ} (hh : 0 < h) (ψ : TorusL2 n) :
    (torusPullbackFun n hh ψ : Rn n → ℂ) =ᵐ[Measure.restrict volume (brillouinZone n h)]
      fun ξ ↦ (((h / (2 * Real.pi)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ψ (toTorus n h ξ) := by
  let u := Lp.compMeasurePreserving (toTorus n h) (measurePreserving_toTorus n hh) ψ
  let hu := (memLp_two_normalizedBrillouinMeasure_iff hh).mp (Lp.memLp u)
  filter_upwards [Lp.coeFn_smul (((h / (2 * Real.pi)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) (hu.toLp u),
    MemLp.coeFn_toLp hu,
    (ae_eq_normalizedBrillouinMeasure_iff hh).mp
      (Lp.coeFn_compMeasurePreserving ψ (measurePreserving_toTorus n hh))]
    with ξ h1 h2 h3
  change ((((h / (2 * Real.pi)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • hu.toLp u : Lp ℂ 2 _) ξ = _
  rw [h1, Pi.smul_apply, h2, h3, Function.comp_apply, smul_eq_mul]

private noncomputable def torusPullbackToL2Brillouin (n : ℕ) {h : ℝ} (hh : 0 < h) :
    TorusL2 n →ₗ[ℂ] Lp ℂ 2 (Measure.restrict volume (brillouinZone n h)) where
  toFun := torusPullbackFun n hh
  map_add' ψ₁ ψ₂ := by
    apply Lp.ext
    have hae_pull := (ae_eq_normalizedBrillouinMeasure_iff hh).mp
      ((measurePreserving_toTorus n hh).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add ψ₁ ψ₂))
    filter_upwards [coeFn_torusPullbackFun hh (ψ₁ + ψ₂),
      Lp.coeFn_add (torusPullbackFun n hh ψ₁) (torusPullbackFun n hh ψ₂),
      coeFn_torusPullbackFun hh ψ₁, coeFn_torusPullbackFun hh ψ₂, hae_pull]
      with ξ h1 hadd h2 h3 hp
    dsimp only [Function.comp_apply] at hp
    rw [h1, hp, Pi.add_apply, mul_add, hadd, Pi.add_apply, h2, h3]
  map_smul' z ψ := by
    rw [RingHom.id_apply]; apply Lp.ext
    have hae_pull := (ae_eq_normalizedBrillouinMeasure_iff hh).mp
      ((measurePreserving_toTorus n hh).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul z ψ))
    filter_upwards [coeFn_torusPullbackFun hh (z • ψ),
      Lp.coeFn_smul z (torusPullbackFun n hh ψ),
      coeFn_torusPullbackFun hh ψ, hae_pull] with ξ h1 hsm h2 hp
    dsimp only [Function.comp_apply] at hp
    rw [h1, hp, Pi.smul_apply, smul_eq_mul, hsm, Pi.smul_apply, h2, smul_eq_mul]; ring

private noncomputable def discreteFourierForwardLin (n : ℕ) {h : ℝ} (hh : 0 < h) :
    L2Lattice n h →ₗ[ℂ] L2Brillouin n h :=
  ∑ J : BladeIdx n,
    (bladeSpanCLM n J).compLpₗ 2 (Measure.restrict volume (brillouinZone n h)) ∘ₗ
      torusPullbackToL2Brillouin n hh ∘ₗ
      (UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm.toLinearMap ∘ₗ
      latToEll2 n hh J

private theorem bladeCoord_memLp_norm {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : L2Brillouin n h) (J : BladeIdx n) :
    MemLp (fun ξ ↦ bladeCoordCLM n J (g ξ)) 2 (normalizedBrillouinMeasure n h) :=
  (memLp_two_normalizedBrillouinMeasure_iff hh).mpr
    (Lp.memLp ((bladeCoordCLM n J).compLp g) |>.ae_eq ((bladeCoordCLM n J).coeFn_compLp' g))

private theorem bladeCoord_discreteFourierInv_eq {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : L2Brillouin n h) (J : BladeIdx n) (k : Fin n → ℤ) :
    bladeCoordCLM n J (discreteFourierInv h g (latticeEquiv n hh k)) =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n : ℝ) : ℂ) *
        (UnitAddTorus.mFourierBasis (d := Fin n)).repr
          (Lp.compMeasurePreserving (fromTorusQ n hh) (measurePreserving_fromTorusQ n hh)
            ((bladeCoord_memLp_norm hh g J).toLp (fun ξ ↦ bladeCoordCLM n J (g ξ)))) k := by
  have hint_exp : IntegrableOn (fun ξ ↦
      Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) • g ξ)
      (brillouinZone n h) :=
    (integrableOn_brillouinZone_of_L2 g).bdd_smul 1
      (continuous_cexp_phase (latticeEquiv n hh k : Rn n) (-Complex.I)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp]; simp)
  rw [ContinuousLinearMap.comp_discreteFourierInv (bladeCoordCLM n J) h g _ hint_exp,
    discreteFourierInv_eq_mFourierCoeff hh, smul_eq_mul, UnitAddTorus.mFourierBasis_repr]
  congr 1
  set hu := bladeCoord_memLp_norm hh g J
  have hae : (fun z ↦ bladeCoordCLM n J (g (fromTorusQ n hh z))) =ᵐ[torusHaar n]
      Lp.compMeasurePreserving (fromTorusQ n hh) (measurePreserving_fromTorusQ n hh)
        (hu.toLp (fun ξ ↦ bladeCoordCLM n J (g ξ))) :=
    ((Lp.coeFn_compMeasurePreserving (hu.toLp (fun ξ ↦ bladeCoordCLM n J (g ξ)))
      (measurePreserving_fromTorusQ n hh)).trans
      ((measurePreserving_fromTorusQ n hh).quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp hu))).symm
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz; rw [hz]

private theorem memLp_discreteFourierInv {n : ℕ} {h : ℝ} (hh : 0 < h) (g : L2Brillouin n h) :
    MemLp (discreteFourierInv h g) 2 (latticeMeasure n h) := by
  rw [memLp_two_latticeMeasure_iff_summable hh, ← (latticeEquiv n hh).toEquiv.summable_iff]
  have hcoord_sum (J : BladeIdx n) :
      Summable (fun k : Fin n → ℤ ↦ ‖bladeCoordCLM n J
        (discreteFourierInv h g (latticeEquiv n hh k))‖ ^ 2) := by
    set ψJ : TorusL2 n :=
      Lp.compMeasurePreserving (fromTorusQ n hh) (measurePreserving_fromTorusQ n hh)
        ((bladeCoord_memLp_norm hh g J).toLp (fun ξ ↦ bladeCoordCLM n J (g ξ)))
    refine (((UnitAddTorus.hasSum_sq_mFourierCoeff ψJ).summable.mul_left
      (((2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n) ^ 2))).congr fun k ↦ ?_
    rw [bladeCoord_discreteFourierInv_eq hh g J k, UnitAddTorus.mFourierBasis_repr,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htot := summable_sum (s := (Finset.univ : Finset (BladeIdx n))) fun J _ ↦ hcoord_sum J
  exact htot.congr fun k ↦ (norm_sq_clComplex_eq _).symm

private noncomputable def discreteFourierBackwardLin (n : ℕ) {h : ℝ} (hh : 0 < h) :
    L2Brillouin n h →ₗ[ℂ] L2Lattice n h where
  toFun g := (memLp_discreteFourierInv hh g).toLp (discreteFourierInv h g)
  map_add' g₁ g₂ := (L2Lattice.ext_iff hh).mpr fun x ↦ by
    rw [L2Lattice.coeFn_toLp_apply hh,
      (ae_eq_latticeMeasure_iff hh).mp (Lp.coeFn_add _ _) x, Pi.add_apply,
      L2Lattice.coeFn_toLp_apply hh, L2Lattice.coeFn_toLp_apply hh,
      discreteFourierInv_def, discreteFourierInv_def, discreteFourierInv_def, ← smul_add]
    congr 1
    have hint (u : L2Brillouin n h) : IntegrableOn (fun ξ ↦
        Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • u ξ)
        (brillouinZone n h) :=
      (integrableOn_brillouinZone_of_L2 u).bdd_smul 1
        (continuous_cexp_phase (x : Rn n) (-Complex.I)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp]; simp)
    rw [← integral_add (hint g₁) (hint g₂)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g₁ g₂] with ξ hξ; rw [hξ, Pi.add_apply, smul_add]
  map_smul' z g := by
    rw [RingHom.id_apply, L2Lattice.ext_iff hh]; intro x
    rw [L2Lattice.coeFn_toLp_apply hh,
      (ae_eq_latticeMeasure_iff hh).mp (Lp.coeFn_smul z _) x, Pi.smul_apply,
      L2Lattice.coeFn_toLp_apply hh, discreteFourierInv_def, discreteFourierInv_def,
      smul_comm z _ (∫ ξ in brillouinZone n h, _)]
    congr 2; rw [← integral_smul z]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul z g] with ξ hξ; rw [hξ, Pi.smul_apply, smul_comm]

private theorem discreteFourierBackwardLin_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (g : L2Brillouin n h) (x : Lat n h) :
    (discreteFourierBackwardLin n hh g : Lat n h → ClN n) x = discreteFourierInv h g x :=
  L2Lattice.coeFn_toLp_apply hh (memLp_discreteFourierInv hh g) x

private theorem bladeCoord_discreteFourierForwardLin_ae {n : ℕ} {h : ℝ} (hh : 0 < h)
    (f : L2Lattice n h) (J : BladeIdx n) :
    (fun ξ ↦ bladeCoordCLM n J (discreteFourierForwardLin n hh f ξ)) =ᵐ[
      Measure.restrict volume (brillouinZone n h)]
      torusPullbackToL2Brillouin n hh
        ((UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm (latToEll2 n hh J f)) := by
  set μQ := Measure.restrict volume (brillouinZone n h)
  set uJ : BladeIdx n → Lp ℂ 2 μQ := fun K ↦
    torusPullbackToL2Brillouin n hh
      ((UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm (latToEll2 n hh K f))
  have hsum_fn : (discreteFourierForwardLin n hh f : Rn n → ClN n) =ᵐ[μQ]
      fun ξ ↦ ∑ K : BladeIdx n, bladeSpanCLM n K (uJ K ξ) := by
    rw [discreteFourierForwardLin, LinearMap.sum_apply]
    have hstep (s : Finset (BladeIdx n)) :
        ((∑ K ∈ s, (bladeSpanCLM n K).compLpₗ 2 μQ (uJ K) : L2Brillouin n h) : Rn n → ClN n) =ᵐ[μQ]
          fun ξ ↦ ∑ K ∈ s, bladeSpanCLM n K (uJ K ξ) := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero (ClN n) 2 μQ] with ξ hξ
        rw [Finset.sum_empty]; exact hξ
      | insert K s hKs ih =>
        rw [Finset.sum_insert hKs]
        filter_upwards [Lp.coeFn_add ((bladeSpanCLM n K).compLpₗ 2 μQ (uJ K))
          (∑ M ∈ s, (bladeSpanCLM n M).compLpₗ 2 μQ (uJ M)),
          (bladeSpanCLM n K).coeFn_compLp' (uJ K), ih] with ξ hadd hcomp hih
        have hcomp' : ((bladeSpanCLM n K).compLpₗ 2 μQ (uJ K) : L2Brillouin n h) ξ =
            bladeSpanCLM n K (uJ K ξ) := hcomp
        rw [hadd, Pi.add_apply, hcomp', hih, Finset.sum_insert hKs]
    exact hstep Finset.univ
  filter_upwards [hsum_fn] with ξ hξ
  rw [hξ, map_sum, Finset.sum_eq_single J]
  · simp [uJ, bladeCoordCLM_apply, bladeSpanCLM_apply]
  · intro K _ hKJ; simp [bladeCoordCLM_apply, bladeSpanCLM_apply, hKJ]
  · simp

private theorem discreteFourierBackward_forward {n : ℕ} {h : ℝ} (hh : 0 < h)
    (f : L2Lattice n h) :
    discreteFourierBackwardLin n hh (discreteFourierForwardLin n hh f) = f := by
  rw [L2Lattice.ext_iff hh]; intro x
  rw [discreteFourierBackwardLin_apply n hh]
  set k := (latticeEquiv n hh).symm x
  conv_lhs => rw [← (latticeEquiv n hh).apply_symm_apply x]
  refine (clBladeBasis n n).repr.injective (Finsupp.ext fun J ↦ ?_)
  rw [← bladeCoordCLM_apply, ← bladeCoordCLM_apply,
    bladeCoord_discreteFourierInv_eq hh (discreteFourierForwardLin n hh f) J k]
  set ψ₀ : TorusL2 n :=
    (UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm (latToEll2 n hh J f)
  set hu_fwd := bladeCoord_memLp_norm hh (discreteFourierForwardLin n hh f) J
  have hcomp_eq :
      Lp.compMeasurePreserving (fromTorusQ n hh) (measurePreserving_fromTorusQ n hh)
        (hu_fwd.toLp (fun ξ ↦ bladeCoordCLM n J (discreteFourierForwardLin n hh f ξ))) =
      (((h / (2 * Real.pi)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • ψ₀ := by
    apply Lp.ext
    have hae_norm := (ae_eq_normalizedBrillouinMeasure_iff hh).mpr
      ((bladeCoord_discreteFourierForwardLin_ae hh f J).trans (coeFn_torusPullbackFun hh ψ₀))
    have h1 := Lp.coeFn_compMeasurePreserving
      (hu_fwd.toLp (fun ξ ↦ bladeCoordCLM n J (discreteFourierForwardLin n hh f ξ)))
      (measurePreserving_fromTorusQ n hh)
    have h2 := (measurePreserving_fromTorusQ n hh).quasiMeasurePreserving.ae_eq_comp
      ((MemLp.coeFn_toLp hu_fwd).trans hae_norm)
    filter_upwards [h1, h2, Lp.coeFn_smul (((h / (2 * Real.pi)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ψ₀]
      with z hz1 hz2 hsm
    rw [hz1, hz2, Function.comp_apply, toTorus_fromTorusQ n hh, hsm, Pi.smul_apply, smul_eq_mul]
  rw [hcomp_eq, map_smul, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  change (((2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n : ℝ) : ℂ) *
      ((((h / (2 * Real.pi)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (((h ^ ((n : ℝ) / 2) : ℝ) : ℂ) * bladeCoordCLM n J (f (latticeEquiv n hh k)))) = _
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  suffices hscalar : ((2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n) *
      (h / (2 * Real.pi)) ^ ((n : ℝ) / 2) * h ^ ((n : ℝ) / 2) = 1 by
    rw [hscalar, Complex.ofReal_one, one_mul, (latticeEquiv n hh).apply_symm_apply x]
  rw [Real.div_rpow hh.le Real.two_pi_pos.le]
  have hpi : (2 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.two_pi_pos _).ne'
  have hhpow : h ^ n ≠ 0 := pow_ne_zero n hh.ne'
  have hmul : h ^ ((n : ℝ) / 2) * h ^ ((n : ℝ) / 2) = h ^ n := by
    rw [← Real.rpow_add hh, add_halves, Real.rpow_natCast]
  calc (2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n *
        (h ^ ((n : ℝ) / 2) / (2 * Real.pi) ^ ((n : ℝ) / 2)) * h ^ ((n : ℝ) / 2)
      = (h ^ ((n : ℝ) / 2) * h ^ ((n : ℝ) / 2)) / h ^ n *
          ((2 * Real.pi) ^ ((n : ℝ) / 2) / (2 * Real.pi) ^ ((n : ℝ) / 2)) := by ring
    _ = 1 := by rw [hmul, div_self hhpow, div_self hpi, mul_one]

private theorem discreteFourierForward_backward {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : L2Brillouin n h) :
    discreteFourierForwardLin n hh (discreteFourierBackwardLin n hh g) = g := by
  set f := discreteFourierBackwardLin n hh g
  set μQ := Measure.restrict volume (brillouinZone n h)
  apply Lp.ext
  have hcoord (J : BladeIdx n) :
      (fun ξ ↦ bladeCoordCLM n J (discreteFourierForwardLin n hh f ξ)) =ᵐ[μQ]
        fun ξ ↦ bladeCoordCLM n J (g ξ) := by
    set uJ := (bladeCoord_memLp_norm hh g J).toLp (fun ξ ↦ bladeCoordCLM n J (g ξ))
    set ψJ : TorusL2 n :=
      Lp.compMeasurePreserving (fromTorusQ n hh) (measurePreserving_fromTorusQ n hh) uJ
    have hlat_eq : latToEll2 n hh J f =
        (((2 * Real.pi / h) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
          (UnitAddTorus.mFourierBasis (d := Fin n)).repr ψJ := by
      refine lp.ext (funext fun k ↦ ?_)
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      change ((h ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        bladeCoordCLM n J ((discreteFourierBackwardLin n hh g : Lat n h → ClN n)
          (latticeEquiv n hh k)) = _
      rw [discreteFourierBackwardLin_apply n hh, bladeCoord_discreteFourierInv_eq hh g J k,
        ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      rw [Real.div_rpow Real.two_pi_pos.le hh.le]
      have hmul : h ^ ((n : ℝ) / 2) * h ^ ((n : ℝ) / 2) = h ^ n := by
        rw [← Real.rpow_add hh, add_halves, Real.rpow_natCast]
      have hhr : h ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
      calc h ^ ((n : ℝ) / 2) * ((2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n)
          = h ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ ((n : ℝ) / 2) /
              (h ^ ((n : ℝ) / 2) * h ^ ((n : ℝ) / 2)) := by rw [hmul]; ring
        _ = (2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ ((n : ℝ) / 2) := mul_div_mul_left _ _ hhr
    have hcomp_inv : Lp.compMeasurePreserving (toTorus n h) (measurePreserving_toTorus n hh) ψJ =
        uJ :=
      Lp.leftInverse_compMeasurePreserving (measurePreserving_fromTorusQ n hh)
        (measurePreserving_toTorus n hh) (fromTorusQ_comp_toTorus_ae_norm n hh) uJ
    have hae_uJ : (uJ : Rn n → ℂ) =ᵐ[μQ] fun ξ ↦ bladeCoordCLM n J (g ξ) :=
      (ae_eq_normalizedBrillouinMeasure_iff hh).mp (MemLp.coeFn_toLp (bladeCoord_memLp_norm hh g J))
    have hae_comp : (Lp.compMeasurePreserving (toTorus n h) (measurePreserving_toTorus n hh) ψJ :
        Rn n → ℂ) =ᵐ[μQ] fun ξ ↦ ψJ (toTorus n h ξ) :=
      (ae_eq_normalizedBrillouinMeasure_iff hh).mp
        (Lp.coeFn_compMeasurePreserving ψJ (measurePreserving_toTorus n hh))
    have hae_psi : (fun ξ ↦ ψJ (toTorus n h ξ)) =ᵐ[μQ] fun ξ ↦ bladeCoordCLM n J (g ξ) :=
      hae_comp.symm.trans (hcomp_inv ▸ hae_uJ)
    have h1 := bladeCoord_discreteFourierForwardLin_ae hh f J
    rw [hlat_eq, map_smul, LinearIsometryEquiv.symm_apply_apply, map_smul] at h1
    filter_upwards [h1,
      Lp.coeFn_smul (((2 * Real.pi / h) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
        (torusPullbackToL2Brillouin n hh ψJ),
      coeFn_torusPullbackFun hh ψJ, hae_psi] with ξ hξ1 hξ2 hξ3 hξ4
    have hξ3' : (torusPullbackToL2Brillouin n hh ψJ : Lp ℂ 2 μQ) ξ =
        (((h / (2 * Real.pi)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ψJ (toTorus n h ξ) := hξ3
    rw [hξ1, hξ2, Pi.smul_apply, hξ3', smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
    have hcancel : (2 * Real.pi / h) ^ ((n : ℝ) / 2) * (h / (2 * Real.pi)) ^ ((n : ℝ) / 2) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show (2 * Real.pi / h) * (h / (2 * Real.pi)) = 1 by field_simp [hh.ne'], Real.one_rpow]
    rw [hcancel, Complex.ofReal_one, one_mul, hξ4]
  filter_upwards [ae_all_iff.mpr hcoord] with ξ hξ
  exact (clBladeBasis n n).repr.injective (Finsupp.ext hξ)

private theorem integral_sum_finset {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hs := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert his]
    exact ⟨hi.add hs.1, (integral_add hi hs.1).trans (by rw [hs.2])⟩

private theorem norm_discreteFourierForwardLin {n : ℕ} {h : ℝ} (hh : 0 < h)
    (f : L2Lattice n h) : ‖discreteFourierForwardLin n hh f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  set g := discreteFourierForwardLin n hh f
  set μQ := Measure.restrict volume (brillouinZone n h)
  rw [norm_sq_L2Brillouin_eq g, norm_sq_L2Lattice_eq hh f]
  have hint_coord (J : BladeIdx n) :
      Integrable (fun ξ ↦ ‖bladeCoordCLM n J (g ξ)‖ ^ 2) μQ := by
    have hm : MemLp (fun ξ ↦ bladeCoordCLM n J (g ξ)) 2 μQ :=
      (Lp.memLp ((bladeCoordCLM n J).compLp g)).ae_eq ((bladeCoordCLM n J).coeFn_compLp' g)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hsplit_int : ∫ ξ in brillouinZone n h, ‖g ξ‖ ^ 2 =
      ∑ J : BladeIdx n, ∫ ξ in brillouinZone n h, ‖bladeCoordCLM n J (g ξ)‖ ^ 2 := by
    simp_rw [norm_sq_clComplex_eq, ← bladeCoordCLM_apply]
    exact integral_sum_finset Finset.univ fun J _ ↦ hint_coord J
  rw [hsplit_int]
  have hterm (J : BladeIdx n) :
      ∫ ξ in brillouinZone n h, ‖bladeCoordCLM n J (g ξ)‖ ^ 2 =
        h ^ n * ∑' x : Lat n h, ‖bladeCoordCLM n J (f x)‖ ^ 2 := by
    set ψJ : TorusL2 n :=
      (UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm (latToEll2 n hh J f)
    have hae := (bladeCoord_discreteFourierForwardLin_ae hh f J).trans
      (coeFn_torusPullbackFun hh ψJ)
    have hcongr : ∫ ξ in brillouinZone n h, ‖bladeCoordCLM n J (g ξ)‖ ^ 2 =
        ∫ ξ in brillouinZone n h,
          ((h / (2 * Real.pi)) ^ n) * ‖ψJ (toTorus n h ξ)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with ξ hξ
      rw [hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hparseval : ∫ z : UnitAddTorus (Fin n), ‖ψJ z‖ ^ 2 ∂torusHaar n =
        ∑' k : Fin n → ℤ, ‖UnitAddTorus.mFourierCoeff ψJ k‖ ^ 2 :=
      (UnitAddTorus.hasSum_sq_mFourierCoeff ψJ).tsum_eq.symm
    have hrepr (k : Fin n → ℤ) : UnitAddTorus.mFourierCoeff ψJ k = latToEll2 n hh J f k := by
      rw [← UnitAddTorus.mFourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
    rw [hcongr, integral_const_mul,
      setIntegral_brillouinZone_eq_torus hh (fun z ↦ ‖ψJ z‖ ^ 2), smul_eq_mul, ← mul_assoc,
      ← mul_pow, show (h / (2 * Real.pi)) * (2 * Real.pi / h) = 1 by field_simp [hh.ne'],
      one_pow, one_mul, hparseval]
    simp_rw [hrepr]
    rw [← (latticeEquiv n hh).toEquiv.tsum_eq (fun x ↦ ‖bladeCoordCLM n J (f x)‖ ^ 2),
      ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hlat : (latToEll2 n hh J f k : ℂ) =
        ((h ^ ((n : ℝ) / 2) : ℝ) : ℂ) * bladeCoordCLM n J (f (latticeEquiv n hh k)) := rfl
    rw [hlat, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hh.le,
      show (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]; rfl
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsum_J (J : BladeIdx n) : Summable (fun x : Lat n h ↦ ‖bladeCoordCLM n J (f x)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_bladeCoordCLM_apply_le n J _) 2)
      (L2Lattice.summable_norm_sq hh f)
  rw [← Summable.tsum_finsetSum fun J _ ↦ hsum_J J]
  exact tsum_congr fun x ↦ (norm_sq_clComplex_eq (f x)).symm

/-- Isometric $\mathbb{C}$-linear isomorphism
$\mathcal{F}_h : \ell_2(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n}) \simeq
L_2(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ for $h > 0$. -/
noncomputable def discreteFourierL2Equiv (n : ℕ) {h : ℝ} (hh : 0 < h) :
    L2Lattice n h ≃ₗᵢ[ℂ] L2Brillouin n h where
  toFun := discreteFourierForwardLin n hh
  map_add' := (discreteFourierForwardLin n hh).map_add
  map_smul' := (discreteFourierForwardLin n hh).map_smul
  invFun := discreteFourierBackwardLin n hh
  left_inv := discreteFourierBackward_forward hh
  right_inv := discreteFourierForward_backward hh
  norm_map' := norm_discreteFourierForwardLin hh

@[simp, grind =] theorem discreteFourierL2Equiv_symm_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (g : L2Brillouin n h) (x : latticeSubgroup n h) :
    ((discreteFourierL2Equiv n hh).symm g : latticeSubgroup n h → ClComplex n n) x =
      discreteFourierInv h g x :=
  L2Lattice.coeFn_toLp_apply hh (memLp_discreteFourierInv hh g) x

/-- For any $\ell_1 \cap \ell_2$ lattice function $\Phi$, `discreteFourierL2Equiv` agrees almost
everywhere on $Q_h$ with the pointwise series `discreteFourier h Φ`. -/
theorem coeFn_discreteFourierL2Equiv_of_summable {n : ℕ} {h : ℝ} (hh : 0 < h)
    {Φ : latticeSubgroup n h → ClComplex n n} (hsum : Summable (fun x ↦ ‖Φ x‖))
    (hΦ2 : MemLp Φ 2 (latticeMeasure n h)) :
    (discreteFourierL2Equiv n hh (hΦ2.toLp Φ) : EuclideanSpace ℝ (Fin n) → ClComplex n n) =ᵐ[
      MeasureTheory.volume.restrict (brillouinZone n h)] discreteFourier h Φ := by
  set f := hΦ2.toLp Φ
  set μQ := Measure.restrict volume (brillouinZone n h)
  have hcoord (J : BladeIdx n) :
      (fun ξ ↦ bladeCoordCLM n J (discreteFourierL2Equiv n hh f ξ)) =ᵐ[μQ]
        fun ξ ↦ bladeCoordCLM n J (discreteFourier h Φ ξ) := by
    let c : (Fin n → ℤ) → ℂ := fun k ↦ latToEll2 n hh J f k
    have hc_def (k : Fin n → ℤ) :
        c k = ((h ^ ((n : ℝ) / 2) : ℝ) : ℂ) * bladeCoordCLM n J (Φ (latticeEquiv n hh k)) := by
      change _ * bladeCoordCLM n J ((hΦ2.toLp Φ : Lat n h → ClN n) _) = _
      rw [L2Lattice.coeFn_toLp_apply hh hΦ2]
    have hc_sum : Summable (fun k : Fin n → ℤ ↦ ‖c k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (((latticeEquiv n hh).toEquiv.summable_iff.mpr hsum).mul_left (h ^ ((n : ℝ) / 2)))
      rw [hc_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_bladeCoordCLM_apply_le n J _) (by positivity)
    have hc_C : Summable (fun k : Fin n → ℤ ↦ c k • UnitAddTorus.mFourier k) :=
      Summable.of_norm_bounded hc_sum fun k ↦ by
        rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
    let F_cont : C(UnitAddTorus (Fin n), ℂ) := ∑' k, c k • UnitAddTorus.mFourier k
    have hpsi_eq : (UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm (latToEll2 n hh J f) =
        ContinuousMap.toLp (E := ℂ) 2 (torusHaar n) ℂ F_cont := by
      have hs1 := (UnitAddTorus.mFourierBasis (d := Fin n)).hasSum_repr_symm (latToEll2 n hh J f)
      rw [UnitAddTorus.coe_mFourierBasis] at hs1
      have hs2 := (ContinuousMap.toLp (E := ℂ) 2 (torusHaar n) ℂ).hasSum hc_C.hasSum
      exact hs1.unique (hs2.congr_fun fun k ↦ by rw [ContinuousLinearMap.map_smul]; rfl)
    have hae_F : ((UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm (latToEll2 n hh J f) :
        UnitAddTorus (Fin n) → ℂ) =ᵐ[torusHaar n] F_cont := by
      rw [hpsi_eq]; exact ContinuousMap.coeFn_toLp (torusHaar n) F_cont
    have hae_pull : (fun ξ ↦ ((UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm
        (latToEll2 n hh J f) : UnitAddTorus (Fin n) → ℂ) (toTorus n h ξ)) =ᵐ[μQ]
        fun ξ ↦ F_cont (toTorus n h ξ) :=
      (ae_eq_normalizedBrillouinMeasure_iff hh).mp
        ((measurePreserving_toTorus n hh).quasiMeasurePreserving.ae_eq_comp hae_F)
    have h1 := (bladeCoord_discreteFourierForwardLin_ae hh f J).trans
      (coeFn_torusPullbackFun hh _)
    filter_upwards [h1, hae_pull, ae_restrict_mem (measurableSet_brillouinZone n h)]
      with ξ hξ1 hξ2 hξmem
    have hξ1' : bladeCoordCLM n J (discreteFourierL2Equiv n hh f ξ) = _ := hξ1
    rw [hξ1', hξ2]
    have heval : F_cont (toTorus n h ξ) =
        ∑' k : Fin n → ℤ, c k * UnitAddTorus.mFourier k (toTorus n h ξ) := by
      simpa [F_cont, smul_eq_mul] using
        (ContinuousMap.evalCLM ℂ (toTorus n h ξ)).map_tsum hc_C
    have hsum_exp : Summable (fun x : Lat n h ↦
        Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • Φ x) :=
      Summable.of_norm_bounded hsum fun x ↦ by rw [norm_smul, Complex.norm_exp]; simp
    rw [heval, ContinuousLinearMap.comp_discreteFourier (bladeCoordCLM n J) h Φ ξ hsum_exp,
      discreteFourier_of_mem _ hξmem, discreteFourierPeriodic_def, smul_eq_mul,
      ← (latticeEquiv n hh).toEquiv.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
    have hmul_const : (((h / (2 * Real.pi)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        ((h ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
        ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.div_rpow hh.le Real.two_pi_pos.le, div_mul_eq_mul_div,
        ← Real.rpow_add hh, add_halves, Real.rpow_natCast]
    refine tsum_congr fun k ↦ ?_
    rw [show (latticeEquiv n hh).toEquiv k = latticeEquiv n hh k from rfl,
      hc_def, cexp_inner_eq_mFourier hh k ξ, smul_eq_mul]
    linear_combination bladeCoordCLM n J (Φ (latticeEquiv n hh k)) *
      UnitAddTorus.mFourier k (toTorus n h ξ) * hmul_const
  filter_upwards [ae_all_iff.mpr hcoord] with ξ hξ
  exact (clBladeBasis n n).repr.injective (Finsupp.ext hξ)

/-- For $\Phi \in \mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$,
`discreteFourierL2Equiv` agrees almost everywhere on $Q_h$ with `discreteFourier h Φ`. -/
theorem coeFn_discreteFourierL2Equiv_schwartz {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) :
    (discreteFourierL2Equiv n hh (schwartzToL2Lattice n hh Φ) :
      EuclideanSpace ℝ (Fin n) → ClComplex n n) =ᵐ[
      MeasureTheory.volume.restrict (brillouinZone n h)] discreteFourier h Φ := by
  have hmem : MemLp (⇑Φ) 2 (latticeMeasure n h) :=
    (memLp_two_latticeMeasure_iff_summable hh).mpr (Φ.2.summable_norm_sq hh)
  have heq : schwartzToL2Lattice n hh Φ = hmem.toLp Φ :=
    (L2Lattice.ext_iff hh).mpr fun x ↦ by
      rw [schwartzToL2Lattice_apply, L2Lattice.coeFn_toLp_apply hh]
  rw [heq]
  exact coeFn_discreteFourierL2Equiv_of_summable hh (Φ.2.summable_norm hh) hmem

/-- Almost-everywhere congruence on $Q_h$ for `discreteFourierInv`. -/
theorem discreteFourierInv_congr_ae {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {g₁ g₂ : EuclideanSpace ℝ (Fin n) → E}
    (hg : g₁ =ᵐ[MeasureTheory.volume.restrict (brillouinZone n h)] g₂)
    (x : latticeSubgroup n h) :
    discreteFourierInv h g₁ x = discreteFourierInv h g₂ x := by
  rw [discreteFourierInv_def, discreteFourierInv_def]; congr 1
  refine integral_congr_ae ?_; filter_upwards [hg] with ξ hξ; rw [hξ]

private theorem memLp_two_of_summable_norm {n : ℕ} {h : ℝ} (hh : 0 < h)
    {Φ : Lat n h → ClN n} (hsum : Summable (fun x ↦ ‖Φ x‖)) :
    MemLp Φ 2 (latticeMeasure n h) := by
  rw [memLp_two_latticeMeasure_iff_summable hh]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    (hsum.mul_left (∑' y, ‖Φ y‖))
  rw [sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hsum.le_tsum x fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

/-- Pointwise Fourier inversion $\mathcal{F}_h^{-1}(\mathcal{F}_h \Phi) = \Phi$ for $\ell_1$
lattice functions when $h > 0$. -/
theorem discreteFourierInv_discreteFourier {n : ℕ} {h : ℝ} (hh : 0 < h)
    {Φ : latticeSubgroup n h → ClComplex n n} (hsum : Summable (fun x ↦ ‖Φ x‖))
    (x : latticeSubgroup n h) :
    discreteFourierInv h (discreteFourier h Φ) x = Φ x := by
  have hΦ2 := memLp_two_of_summable_norm hh hsum
  rw [← discreteFourierInv_congr_ae (coeFn_discreteFourierL2Equiv_of_summable hh hsum hΦ2) x,
    ← discreteFourierL2Equiv_symm_apply n hh, LinearIsometryEquiv.symm_apply_apply,
    L2Lattice.coeFn_toLp_apply hh hΦ2]

/-- Pointwise Fourier inversion $\mathcal{F}_h^{-1}(\mathcal{F}_{h,\mathrm{per}} \Phi) = \Phi$ for
$\ell_1$ lattice functions when $h > 0$. -/
theorem discreteFourierInv_discreteFourierPeriodic {n : ℕ} {h : ℝ} (hh : 0 < h)
    {Φ : latticeSubgroup n h → ClComplex n n} (hsum : Summable (fun x ↦ ‖Φ x‖))
    (x : latticeSubgroup n h) :
    discreteFourierInv h (discreteFourierPeriodic h Φ) x = Φ x := by
  have hae : discreteFourierPeriodic h Φ =ᵐ[Measure.restrict volume (brillouinZone n h)]
      discreteFourier h Φ := by
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
    exact (discreteFourier_of_mem Φ hξ).symm
  rw [discreteFourierInv_congr_ae hae x, discreteFourierInv_discreteFourier hh hsum x]

/-- Pointwise Fourier inversion on discrete Schwartz functions $\Phi \in \mathcal{S}(h\mathbb{Z}^n)$
when $h > 0$. -/
theorem discreteFourierInv_discreteFourier_schwartz {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) (x : latticeSubgroup n h) :
    discreteFourierInv h (discreteFourier h Φ) x = Φ x :=
  discreteFourierInv_discreteFourier hh (Φ.2.summable_norm hh) x

/-- Momentum-side Fourier inversion: if $g \in L_2(Q_h)$ has $\ell_1$-summable Fourier
coefficients $\mathcal{F}_h^{-1} g$, then $\mathcal{F}_h(\mathcal{F}_h^{-1} g) = g$ almost
everywhere on $Q_h$. -/
theorem discreteFourier_discreteFourierInv_ae {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : L2Brillouin n h) (hsum : Summable (fun x ↦ ‖discreteFourierInv h g x‖)) :
    discreteFourier h (discreteFourierInv h g) =ᵐ[
      MeasureTheory.volume.restrict (brillouinZone n h)] g := by
  have hmem := memLp_discreteFourierInv hh g
  have heq : hmem.toLp (discreteFourierInv h g) = (discreteFourierL2Equiv n hh).symm g :=
    (L2Lattice.ext_iff hh).mpr fun x ↦ by
      rw [L2Lattice.coeFn_toLp_apply hh hmem, discreteFourierL2Equiv_symm_apply n hh]
  have hae := (coeFn_discreteFourierL2Equiv_of_summable hh hsum hmem).symm
  rwa [heq, LinearIsometryEquiv.apply_symm_apply] at hae

/-- Right Clifford multiplication commutes with `discreteFourierL2Equiv`. -/
theorem discreteFourierL2Equiv_compLp_clMulRight {n : ℕ} {h : ℝ} (hh : 0 < h)
    (f : L2Lattice n h) (b : ClComplex n n) :
    discreteFourierL2Equiv n hh ((clMulRightCLM b).compLp f) =
      (clMulRightCLM b).compLp (discreteFourierL2Equiv n hh f) := by
  let L₁ : L2Lattice n h →L[ℂ] L2Brillouin n h :=
    (discreteFourierL2Equiv n hh).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (clMulRightCLM b).compLpL 2 (latticeMeasure n h)
  let L₂ : L2Lattice n h →L[ℂ] L2Brillouin n h :=
    (clMulRightCLM b).compLpL 2 (Measure.restrict volume (brillouinZone n h)) ∘L
      (discreteFourierL2Equiv n hh).toContinuousLinearEquiv.toContinuousLinearMap
  change L₁ f = L₂ f
  refine congrFun ((denseRange_schwartzToL2Lattice n hh).equalizer
    L₁.continuous L₂.continuous (funext fun Φ ↦ ?_)) f
  have hmul_eq : (clMulRightCLM b).compLp (schwartzToL2Lattice n hh Φ) =
      schwartzToL2Lattice n hh (schwartzMulRight Φ b) :=
    (L2Lattice.ext_iff hh).mpr fun x ↦ by
      rw [(ae_eq_latticeMeasure_iff hh).mp
        ((clMulRightCLM b).coeFn_compLp' (schwartzToL2Lattice n hh Φ)) x,
        schwartzToL2Lattice_apply, schwartzToL2Lattice_apply, clMulRightCLM_apply,
        schwartzMulRight_apply]
  apply Lp.ext
  change (discreteFourierL2Equiv n hh ((clMulRightCLM b).compLp (schwartzToL2Lattice n hh Φ)) :
    Rn n → ClN n) =ᵐ[Measure.restrict volume (brillouinZone n h)]
    (clMulRightCLM b).compLp (discreteFourierL2Equiv n hh (schwartzToL2Lattice n hh Φ))
  rw [hmul_eq]
  filter_upwards [coeFn_discreteFourierL2Equiv_schwartz hh (schwartzMulRight Φ b),
    (clMulRightCLM b).coeFn_compLp' (discreteFourierL2Equiv n hh (schwartzToL2Lattice n hh Φ)),
    coeFn_discreteFourierL2Equiv_schwartz hh Φ] with ξ h1 h2 h3
  have hsum_exp : Summable (fun x : Lat n h ↦
      Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • Φ x) :=
    Summable.of_norm_bounded (Φ.2.summable_norm hh) fun x ↦ by
      rw [norm_smul, Complex.norm_exp, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
        Real.exp_zero, one_mul]
      exact le_rfl
  rw [h1, h2, h3,
    show (⇑(schwartzMulRight Φ b) : Lat n h → ClN n) = fun x ↦ clMulRightCLM b (Φ x) from
      funext fun x ↦ by simp,
    ← ContinuousLinearMap.comp_discreteFourier (clMulRightCLM b) h Φ ξ hsum_exp]

/-- Clifford-valued Plancherel identity
$\langle \mathcal{F}_h f_1, \mathcal{F}_h f_2 \rangle_{Q_h} = \langle f_1, f_2 \rangle_h$ on
$\ell_2(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ for $h > 0$. -/
theorem qhInner_discreteFourierL2Equiv {n : ℕ} {h : ℝ} (hh : 0 < h)
    (f₁ f₂ : L2Lattice n h) :
    qhInner h (discreteFourierL2Equiv n hh f₁) (discreteFourierL2Equiv n hh f₂) =
      lpInner h f₁ f₂ := by
  refine ext_inner_left ℂ fun b ↦ ?_
  rw [inner_clComplex_eq, inner_clComplex_eq,
    ← qhInner_mul_left_dagConj h
      (integrableOn_dagConj_mul_of_L2 (discreteFourierL2Equiv n hh f₁)
        (discreteFourierL2Equiv n hh f₂)) b,
    ← lpInner_mul_left_dagConj h (summable_dagConj_mul_of_L2 hh f₁ f₂).of_norm b]
  have hae_q : (fun ξ ↦ discreteFourierL2Equiv n hh f₁ ξ * b) =ᵐ[
      Measure.restrict volume (brillouinZone n h)]
      (clMulRightCLM b).compLp (discreteFourierL2Equiv n hh f₁) := by
    simp_rw [← clMulRightCLM_apply]
    exact ((clMulRightCLM b).coeFn_compLp' (discreteFourierL2Equiv n hh f₁)).symm
  have hlat_eq : (fun x ↦ f₁ x * b) = ((clMulRightCLM b).compLp f₁ : Lat n h → ClN n) :=
    funext fun x ↦ by
      rw [← clMulRightCLM_apply]
      exact ((ae_eq_latticeMeasure_iff hh).mp ((clMulRightCLM b).coeFn_compLp' f₁) x).symm
  rw [qhInner_congr_ae hae_q EventuallyEq.rfl, hlat_eq,
    scalarPart_qhInner_eq_inner, scalarPart_lpInner_eq_inner hh,
    ← discreteFourierL2Equiv_compLp_clMulRight hh f₁ b,
    LinearIsometryEquiv.inner_map_map]

/-- Clifford-valued Parseval relation
$\langle \mathcal{F}_h f, g \rangle_{Q_h} = \langle f, \mathcal{F}_h^{-1} g \rangle_h$ for
$f \in \ell_2(h\mathbb{Z}^n)$ and $g \in L_2(Q_h)$ ($h > 0$). -/
theorem qhInner_discreteFourierL2Equiv_eq_lpInner {n : ℕ} {h : ℝ} (hh : 0 < h)
    (f : L2Lattice n h) (g : L2Brillouin n h) :
    qhInner h (discreteFourierL2Equiv n hh f) g = lpInner h f (discreteFourierInv h g) := by
  have h1 := qhInner_discreteFourierL2Equiv hh f ((discreteFourierL2Equiv n hh).symm g)
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  rw [h1]; congr 1; ext x; exact discreteFourierL2Equiv_symm_apply n hh g x

/-- Clifford-valued Parseval relation
$\langle \mathcal{F}_h \Phi, g \rangle_{Q_h} = \langle \Phi, \mathcal{F}_h^{-1} g \rangle_h$ for
any $\ell_1$ lattice function $\Phi$ and any $g$ integrable on $Q_h$. -/
theorem qhInner_discreteFourier_eq_lpInner {n : ℕ} {h : ℝ}
    {Φ : latticeSubgroup n h → ClComplex n n} (hsum : Summable (fun x ↦ ‖Φ x‖))
    {g : EuclideanSpace ℝ (Fin n) → ClComplex n n} (hg : IntegrableOn g (brillouinZone n h)) :
    qhInner h (discreteFourier h Φ) g = lpInner h Φ (discreteFourierInv h g) := by
  let c₁ : ℝ := h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)
  let c₂ : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2))
  have hc_rel : c₁ = h ^ n * c₂ := by
    dsimp [c₁, c₂]; rw [Real.rpow_neg Real.two_pi_pos.le, div_eq_mul_inv]
  let F : Lat n h → Rn n → ClN n := fun x ξ ↦
    dagConj (Φ x) * (Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • g ξ)
  have hF_int (x : Lat n h) : IntegrableOn (F x) (brillouinZone n h) := by
    have hsm : IntegrableOn (fun ξ ↦
        Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • g ξ)
        (brillouinZone n h) :=
      hg.bdd_smul 1 (continuous_cexp_phase (x : Rn n) (-Complex.I)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp]; simp)
    exact (((clMulLeftCLM (dagConj (Φ x))).restrictScalars ℝ).integrable_comp hsm).congr
      (Eventually.of_forall fun ξ ↦ by simp [F])
  have hF_sum : Summable (fun x : Lat n h ↦ ∫ ξ in brillouinZone n h, ‖F x ξ‖) := by
    let Cg : ℝ := Real.sqrt (2 ^ (n + n)) * ∫ ξ in brillouinZone n h, ‖g ξ‖
    refine Summable.of_nonneg_of_le (fun x ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun x ↦ ?_) (hsum.mul_left Cg)
    have hpt : ∀ ξ, ‖F x ξ‖ ≤ (Real.sqrt (2 ^ (n + n)) * ‖Φ x‖) * ‖g ξ‖ := fun ξ ↦ by
      dsimp [F]
      have h1 := norm_mul_le (dagConj (Φ x))
        (Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • g ξ)
      rw [norm_dagConj, norm_smul, Complex.norm_exp] at h1; simpa using h1
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hg.norm.const_mul _) (Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_const_mul]; dsimp [Cg]; ring
  have hpt_eq : ∀ ξ ∈ brillouinZone n h,
      dagConj (discreteFourier h Φ ξ) * g ξ = ((c₁ : ℝ) : ℂ) • ∑' x : Lat n h, F x ξ := by
    intro ξ hξ
    have hsum_exp : Summable (fun x : Lat n h ↦
        Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • Φ x) :=
      Summable.of_norm_bounded hsum fun x ↦ by rw [norm_smul, Complex.norm_exp]; simp
    have hsum_dag : Summable (fun x : Lat n h ↦
        dagConj (Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • Φ x)) :=
      Summable.of_norm_bounded hsum fun x ↦ by
        rw [norm_dagConj, norm_smul, Complex.norm_exp]; simp
    rw [discreteFourier_of_mem Φ hξ, discreteFourierPeriodic_def, dagConj.map_smulₛₗ,
      Complex.conj_ofReal, smul_mul_assoc]
    congr 1
    have hd := (dagConjRealCLE n n).toContinuousLinearMap.map_tsum hsum_exp
    simp only [ContinuousLinearEquiv.coe_coe, dagConjRealCLE_apply] at hd
    rw [hd, ← clMulRightCLM_apply, (clMulRightCLM (g ξ)).map_tsum hsum_dag]
    refine tsum_congr fun x ↦ ?_
    rw [clMulRightCLM_apply, dagConj.map_smulₛₗ, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, smul_mul_assoc, ← mul_smul_comm]
  rw [qhInner_def, setIntegral_congr_fun (measurableSet_brillouinZone n h) hpt_eq,
    integral_smul, (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm,
    hc_rel, Complex.ofReal_mul, mul_smul, lpInner_def, ← tsum_const_smul'' (c₂ : ℂ)]
  congr 1; refine tsum_congr fun x ↦ ?_
  have hsm : IntegrableOn (fun ξ ↦
      Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • g ξ)
      (brillouinZone n h) :=
    hg.bdd_smul 1 (continuous_cexp_phase (x : Rn n) (-Complex.I)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp]; simp)
  have hcomm := ((clMulLeftCLM (dagConj (Φ x))).restrictScalars ℝ).integral_comp_comm hsm
  have hF_eq : ∀ ξ, F x ξ = ((clMulLeftCLM (dagConj (Φ x))).restrictScalars ℝ)
      (Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • g ξ) :=
    fun ξ ↦ by simp [F]
  simp_rw [hF_eq]
  rw [hcomm, ContinuousLinearMap.coe_restrictScalars', clMulLeftCLM_apply,
    discreteFourierInv_def, mul_smul_comm]

/-- Clifford-valued Parseval relation for discrete Schwartz functions $\Phi \in \mathcal{S}$ and
any $g$ integrable on $Q_h$ when $h > 0$. -/
theorem qhInner_discreteFourier_schwartz_eq_lpInner {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n))
    {g : EuclideanSpace ℝ (Fin n) → ClComplex n n} (hg : IntegrableOn g (brillouinZone n h)) :
    qhInner h (discreteFourier h Φ) g = lpInner h Φ (discreteFourierInv h g) :=
  qhInner_discreteFourier_eq_lpInner (Φ.2.summable_norm hh) hg

end Papers.arxiv_2105_00355
