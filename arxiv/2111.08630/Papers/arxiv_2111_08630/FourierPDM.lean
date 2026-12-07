module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Multi-User Continuous-Aperture MIMO", arXiv:2111.08630
   (v1), https://arxiv.org/abs/2111.08630, DOI: https://doi.org/10.1109/JSAC.2023.3288244.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Papers.arxiv_2111_08630.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Three-Dimensional Fourier Pattern-Division Multiplexing Basis and Parseval Transforms

This module establishes the measure-theoretic geometry of the three-dimensional rectangular
transmitter aperture, constructs the orthonormal `L²` Hilbert basis of three-dimensional spatial
Fourier modes on the aperture, proves both `L²` and pointwise Fourier series expansions for
tri-polarization pattern functions, derives the continuous-discrete Parseval transforms for the
radiated electric field, wavenumber channel gain, and transmit power constraint, and proves
finite-mode truncation convergence together with minimality of the wavenumber cutoff rule.

## Main declarations

* `Papers.arxiv_2111_08630.apertureBox_eq_ofLp_preimage`, `volume_apertureBox`,
  `isFiniteMeasure_apertureMeasure`: rectangular product decomposition, Lebesgue volume, and
  finiteness of the restricted aperture measure.
* `Papers.arxiv_2111_08630.integral_fourierBasisFun_mul_conj`, `apertureFourierBasis`,
  `coeFn_apertureFourierBasis`, `apertureFourierBasis_repr_apply`: orthonormality and Hilbert basis
  structure of the three-dimensional Fourier basis on `Lp ℂ 2 (apertureMeasure c L)`.
* `Papers.arxiv_2111_08630.patternCoeff_apply`, `hasSum_patternCoeff_L2_coord`,
  `IsBoxPeriodic`, `hasSum_patternCoeff_pointwise`, `tsum_patternCoeff_pointwise`: componentwise
  projection formula, `L²` series expansion, and pointwise series convergence for continuous
  box-periodic patterns with summable coefficient norms.
* `Papers.arxiv_2111_08630.hasSum_wavenumberChannel_matAct_patternCoeff`,
  `integral_matAct_eq_tsum_wavenumberChannel`, `hasSum_wavenumberChannel_frobenius_sq`,
  `integral_frobenius_sq_eq_tsum_wavenumberChannel`: continuous-discrete Parseval transforms for
  the electric field integral and Frobenius channel gain.
* `Papers.arxiv_2111_08630.hasSum_patternCoeff_norm_sq`, `userPower_eq_tsum_patternCoeff_norm_sq`,
  `memLp_reconstructPattern`, `patternCoeff_reconstructPattern`, `userPower_reconstructPattern`,
  `integral_matAct_reconstructPattern`: continuous-discrete power conservation and finite-mode
  pattern reconstruction identities.
* `Papers.arxiv_2111_08630.tendsto_wavenumberBox_electricField`,
  `tendsto_wavenumberBox_userPower`, `sum_wavenumberBox_patternCoeff_norm_sq_le`,
  `suggestedCutoff_pos`, `wavenumber_le_suggestedCutoff`, `suggestedCutoff_le_iff`,
  `isLeast_suggestedCutoff`: asymptotic convergence of finite wavenumber-box truncations and
  optimality of the suggested cutoff order under standard Lean axioms.

## Source correspondence

* `arXiv:2111.08630v3`, Section III-A:
  - Lemma 2 (`\label{eqn:16}`, `CAP-MIMO-doublecluomn.tex:295-316`): `apertureFourierBasis`,
    `integral_fourierBasisFun_mul_conj`, `hasSum_patternCoeff_L2_coord`,
    `hasSum_patternCoeff_pointwise`, and `tsum_patternCoeff_pointwise`.
  - Corollary 1 and equations `\label{eqn:Green_Four}` and `\label{eqn:G_Omega}`:
    `hasSum_wavenumberChannel_matAct_patternCoeff`, `integral_matAct_eq_tsum_wavenumberChannel`,
    `hasSum_wavenumberChannel_frobenius_sq`, and `integral_frobenius_sq_eq_tsum_wavenumberChannel`.
  - Corollary 2 and equation `\label{eqn:approx_theta}`: `hasSum_patternCoeff_norm_sq` and
    `userPower_eq_tsum_patternCoeff_norm_sq`.
  - Proposition 1 and equations `\label{eqn:truncation}` and `\label{eqn:NxNyNz}`:
    `tendsto_wavenumberBox_electricField`, `tendsto_wavenumberBox_userPower`,
    `suggestedCutoff_pos`, `wavenumber_le_suggestedCutoff`, `suggestedCutoff_le_iff`, and
    `isLeast_suggestedCutoff`.
-/

namespace Papers.arxiv_2111_08630

open MeasureTheory Complex Matrix
open scoped ComplexConjugate ENNReal Matrix.Norms.Frobenius

public section

/-! ### Aperture Box Volume and Measure Finiteness -/

/-- The closed rectangular aperture `apertureBox c L` is the preimage under `WithLp.ofLp` of the
Cartesian product of closed coordinate intervals `[c_i - L_i / 2, c_i + L_i / 2]`. -/
theorem apertureBox_eq_ofLp_preimage (c L : Space3) :
    apertureBox c L =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin 3 ↦ Set.Icc (c i - L i / 2) (c i + L i / 2)) := by
  ext s
  simp only [mem_apertureBox_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, abs_sub_le_iff]
  refine forall_congr' fun i ↦ ?_
  change s.ofLp i - c.ofLp i ≤ L.ofLp i / 2 ∧ c.ofLp i - s.ofLp i ≤ L.ofLp i / 2 ↔
    c.ofLp i - L.ofLp i / 2 ≤ s.ofLp i ∧ s.ofLp i ≤ c.ofLp i + L.ofLp i / 2
  constructor <;> intro h <;> constructor <;> linarith

/-- Measurability of the closed rectangular aperture `apertureBox c L`. -/
theorem measurableSet_apertureBox (c L : Space3) : MeasurableSet (apertureBox c L) := by
  rw [apertureBox_eq_ofLp_preimage]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (PiLp.volume_preserving_ofLp (ι := Fin 3)).measurable

/-- The closed rectangular aperture `apertureBox c L` agrees almost everywhere with the preimage of
the product of half-open intervals `(c_i - L_i / 2, c_i + L_i / 2]`. -/
theorem apertureBox_ae_eq_ofLp_preimage_Ioc (c L : Space3) :
    apertureBox c L =ᵐ[volume]
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin 3 ↦ Set.Ioc (c i - L i / 2) (c i + L i / 2)) := by
  rw [apertureBox_eq_ofLp_preimage]
  exact (PiLp.volume_preserving_ofLp (ι := Fin 3)).quasiMeasurePreserving.preimage_ae_eq
    Measure.pi_Ioc_ae_eq_pi_Icc.symm

/-- Extended-real Lebesgue volume of `apertureBox c L` for positive side lengths `L`. -/
theorem volume_apertureBox_ennreal {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i) :
    volume (apertureBox c L) = ENNReal.ofReal (apertureVolume L) := by
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin 3)
  rw [apertureBox_eq_ofLp_preimage,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    show (volume : Measure (Fin 3 → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
    Measure.pi_pi]
  have hsub : ∀ i : Fin 3, (c i + L i / 2) - (c i - L i / 2) = L i := fun i ↦ by ring
  simp_rw [Real.volume_Icc, hsub, apertureVolume_def]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hL i).le]

/-- Real Lebesgue volume `volume.real (apertureBox c L) = L_x L_y L_z` for positive side lengths. -/
theorem volume_apertureBox {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i) :
    volume.real (apertureBox c L) = apertureVolume L := by
  rw [Measure.real, volume_apertureBox_ennreal hL,
    ENNReal.toReal_ofReal (apertureVolume_pos hL).le]

/-- The restricted Lebesgue measure `apertureMeasure c L` on any rectangular aperture box is a
finite measure. -/
theorem isFiniteMeasure_apertureMeasure (c L : Space3) :
    IsFiniteMeasure (apertureMeasure c L) := by
  rw [apertureMeasure_def]
  refine isFiniteMeasure_restrict.mpr ?_
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin 3)
  rw [apertureBox_eq_ofLp_preimage,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    show (volume : Measure (Fin 3 → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
    Measure.pi_pi]
  exact (ENNReal.prod_lt_top fun i _ ↦ by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top).ne

/-- Typeclass instance witnessing that `apertureMeasure c L` is a finite measure. -/
instance instIsFiniteMeasureApertureMeasure (c L : Space3) :
    IsFiniteMeasure (apertureMeasure c L) :=
  isFiniteMeasure_apertureMeasure c L

/-! ### Measure-Preserving Transport Between the Unit Torus and the Aperture Box -/

private noncomputable abbrev torusHaar : Measure (UnitAddTorus (Fin 3)) :=
  Measure.pi fun _ : Fin 3 ↦ AddCircle.haarAddCircle

private noncomputable def toTorus (L s : Space3) : UnitAddTorus (Fin 3) :=
  fun i : Fin 3 ↦ (((s i - L i / 2) / L i : ℝ) : UnitAddCircle)

private lemma continuous_toTorus (L : Space3) : Continuous (toTorus L) := by
  refine continuous_pi fun i ↦ ?_
  exact continuous_quotient_mk'.comp
    (((EuclideanSpace.proj i).continuous.sub continuous_const).div_const (L i))

private noncomputable def fromTorusCoord (ci Li : ℝ) (t : UnitAddCircle) : ℝ :=
  Li * (AddCircle.equivIoc (1 : ℝ) ((ci - Li) / Li) t).1 + Li / 2

private noncomputable def fromTorus (c L : Space3) (t : UnitAddTorus (Fin 3)) : Space3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦ fromTorusCoord (c i) (L i) (t i)

private lemma fourierBasisFun_eq_mFourier (L : Space3) (n : Fin 3 → ℤ) (s : Space3) :
    fourierBasisFun L n s =
      ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourier n (toTorus L s) := by
  rw [fourierBasisFun_def, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  congr 1
  simp_rw [toTorus, fourier_coe_apply]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

private lemma norm_fourierBasisFun (L : Space3) (n : Fin 3 → ℤ) (s : Space3) :
    ‖fourierBasisFun L n s‖ = |(Real.sqrt (apertureVolume L))⁻¹| := by
  rw [fourierBasisFun_eq_mFourier, norm_mul, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    norm_prod]
  have h1 : (∏ i : Fin 3, ‖fourier (n i) (toTorus L s i)‖) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [fourier_apply, Circle.norm_coe]
  rw [h1, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv]

private lemma continuous_fourierBasisFun (L : Space3) (n : Fin 3 → ℤ) :
    Continuous (fourierBasisFun L n) := by
  have hfun : fourierBasisFun L n =
      fun s ↦ ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ *
        UnitAddTorus.mFourier n (toTorus L s) := by
    funext s
    exact fourierBasisFun_eq_mFourier L n s
  rw [hfun]
  exact continuous_const.mul ((UnitAddTorus.mFourier n).continuous.comp (continuous_toTorus L))

private lemma measurePreserving_restrict_preimage {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {t : Set β} (ht : MeasurableSet t) :
    MeasurePreserving f (μ.restrict (f ⁻¹' t)) (ν.restrict t) where
  measurable := hf.measurable
  map_eq := by
    ext A hA
    rw [Measure.map_apply hf.measurable hA, Measure.restrict_apply (hf.measurable hA),
      ← Set.preimage_inter, hf.measure_preimage (hA.inter ht).nullMeasurableSet,
      Measure.restrict_apply hA]

private lemma preimage_scaleToUnit_Ioc (ci : ℝ) {Li : ℝ} (hLi : 0 < Li) :
    (fun x : ℝ ↦ (x - Li / 2) / Li) ⁻¹' Set.Ioc ((ci - Li) / Li) ((ci - Li) / Li + 1) =
      Set.Ioc (ci - Li / 2) (ci + Li / 2) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioc]
  have hrhs : (ci - Li) / Li + 1 = ci / Li := by field_simp [hLi.ne']; ring
  rw [hrhs, div_lt_div_iff_of_pos_right hLi, div_le_div_iff_of_pos_right hLi]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma preimage_scaleFromUnit_Ioc (ci : ℝ) {Li : ℝ} (hLi : 0 < Li) :
    (fun y : ℝ ↦ Li * y + Li / 2) ⁻¹' Set.Ioc (ci - Li / 2) (ci + Li / 2) =
      Set.Ioc ((ci - Li) / Li) ((ci - Li) / Li + 1) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_Ioc]
  have hrhs : (ci - Li) / Li + 1 = ci / Li := by field_simp [hLi.ne']; ring
  rw [hrhs, div_lt_iff₀ hLi, le_div_iff₀' hLi]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma haarAddCircle_eq_volume_unit :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma measurePreserving_toTorus_coord (ci : ℝ) {Li : ℝ} (hLi : 0 < Li) :
    MeasurePreserving (fun x : ℝ ↦ (((x - Li / 2) / Li : ℝ) : UnitAddCircle))
      (volume.restrict (Set.Icc (ci - Li / 2) (ci + Li / 2)))
      (ENNReal.ofReal Li • AddCircle.haarAddCircle) := by
  let a := (ci - Li) / Li
  have haff : MeasurePreserving (fun x : ℝ ↦ (x - Li / 2) / Li) volume
      (ENNReal.ofReal Li • volume) := by
    have hcomp : (fun x : ℝ ↦ (x - Li / 2) / Li) = (Li⁻¹ * ·) ∘ (· + (-Li / 2)) := by
      ext x; simp [div_eq_inv_mul, sub_eq_add_neg]
    rw [hcomp]
    refine MeasurePreserving.comp ?_ (measurePreserving_add_right volume (-Li / 2))
    refine ⟨measurable_const_mul _, ?_⟩
    rw [Real.map_volume_mul_left (inv_ne_zero hLi.ne'), inv_inv, abs_of_pos hLi]
  have haff_Ioc := measurePreserving_restrict_preimage haff
    (measurableSet_Ioc (a := a) (b := a + 1))
  rw [preimage_scaleToUnit_Ioc ci hLi, Measure.restrict_smul] at haff_Ioc
  have hmk : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (ENNReal.ofReal Li • volume.restrict (Set.Ioc a (a + 1)))
      (ENNReal.ofReal Li • AddCircle.haarAddCircle) := by
    rw [haarAddCircle_eq_volume_unit]
    exact (UnitAddCircle.measurePreserving_mk a).smul_measure (ENNReal.ofReal Li)
  have hIoc := hmk.comp haff_Ioc
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hIoc

private lemma measurePreserving_fromTorus_coord (ci : ℝ) {Li : ℝ} (hLi : 0 < Li) :
    MeasurePreserving (fromTorusCoord ci Li)
      (ENNReal.ofReal Li • AddCircle.haarAddCircle)
      (volume.restrict (Set.Icc (ci - Li / 2) (ci + Li / 2))) := by
  let a := (ci - Li) / Li
  have heq : MeasurePreserving (fun t : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) a t).1)
      AddCircle.haarAddCircle (volume.restrict (Set.Ioc a (a + 1))) := by
    rw [haarAddCircle_eq_volume_unit]
    have h1 := AddCircle.measurePreserving_equivIoc (T := (1 : ℝ)) (a := a)
    have hmap_sub := (MeasurableEmbedding.subtype_coe
      (measurableSet_Ioc (a := a) (b := a + 1))).map_comap volume
    rw [Subtype.range_coe] at hmap_sub
    refine ⟨measurable_subtype_coe.comp h1.measurable, ?_⟩
    change Measure.map (Subtype.val ∘ ⇑(AddCircle.equivIoc (1 : ℝ) a)) volume = _
    rw [← Measure.map_map measurable_subtype_coe h1.measurable, h1.map_eq, hmap_sub]
  have heq_smul := heq.smul_measure (ENNReal.ofReal Li)
  have haff : MeasurePreserving (fun y : ℝ ↦ Li * y + Li / 2)
      (ENNReal.ofReal Li • volume) volume := by
    have hcomp : (fun y : ℝ ↦ Li * y + Li / 2) = (· + Li / 2) ∘ (Li * ·) := rfl
    rw [hcomp]
    refine (measurePreserving_add_right volume (Li / 2)).comp ⟨measurable_const_mul _, ?_⟩
    rw [Measure.map_smul, Real.map_volume_mul_left hLi.ne', abs_of_pos (inv_pos.mpr hLi),
      smul_smul, ← ENNReal.ofReal_mul hLi.le, mul_inv_cancel₀ hLi.ne', ENNReal.ofReal_one,
      one_smul]
    exact (measurable_const_mul Li).aemeasurable
  have haff_Ioc := measurePreserving_restrict_preimage haff
    (measurableSet_Ioc (a := ci - Li / 2) (b := ci + Li / 2))
  rw [preimage_scaleFromUnit_Ioc ci hLi, Measure.restrict_smul] at haff_Ioc
  have hIoc : MeasurePreserving (fromTorusCoord ci Li)
      (ENNReal.ofReal Li • AddCircle.haarAddCircle)
      (volume.restrict (Set.Ioc (ci - Li / 2) (ci + Li / 2))) := haff_Ioc.comp heq_smul
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hIoc

private lemma isFiniteMeasure_smul_haarAddCircle (x : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal x • (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
  ⟨by simp⟩

private lemma pi_smul_torusHaar {L : Space3} (hL : ∀ i : Fin 3, 0 < L i) :
    (Measure.pi fun i : Fin 3 ↦ ENNReal.ofReal (L i) • AddCircle.haarAddCircle) =
      ENNReal.ofReal (apertureVolume L) • torusHaar := by
  have : ∀ i : Fin 3,
      IsFiniteMeasure (ENNReal.ofReal (L i) • (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    fun i ↦ isFiniteMeasure_smul_haarAddCircle (L i)
  symm
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  rw [smul_apply, torusHaar, Measure.pi_pi, smul_eq_mul, apertureVolume_def,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hL i).le, ← Finset.prod_mul_distrib]
  rfl

private lemma apertureMeasure_map_ofLp (c L : Space3) :
    MeasurePreserving (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ))
      (apertureMeasure c L)
      (Measure.pi fun i : Fin 3 ↦ volume.restrict (Set.Icc (c i - L i / 2) (c i + L i / 2))) := by
  have h := measurePreserving_restrict_preimage
    (PiLp.volume_preserving_ofLp (ι := Fin 3))
    (MeasurableSet.univ_pi fun i : Fin 3 ↦ measurableSet_Icc (a := c i - L i / 2)
      (b := c i + L i / 2))
  rw [← apertureBox_eq_ofLp_preimage, ← apertureMeasure_def] at h
  have hpi : (volume : Measure (Fin 3 → ℝ)).restrict
      (Set.univ.pi fun i : Fin 3 ↦ Set.Icc (c i - L i / 2) (c i + L i / 2)) =
      Measure.pi fun i : Fin 3 ↦ volume.restrict (Set.Icc (c i - L i / 2) (c i + L i / 2)) :=
    Measure.restrict_pi_pi (fun _ ↦ volume) _
  rwa [hpi] at h

private lemma apertureMeasure_map_toLp (c L : Space3) :
    MeasurePreserving (WithLp.toLp 2 (V := Fin 3 → ℝ))
      (Measure.pi fun i : Fin 3 ↦ volume.restrict (Set.Icc (c i - L i / 2) (c i + L i / 2)))
      (apertureMeasure c L) := by
  have hpre : (WithLp.toLp 2 (V := Fin 3 → ℝ)) ⁻¹' apertureBox c L =
      Set.univ.pi fun i : Fin 3 ↦ Set.Icc (c i - L i / 2) (c i + L i / 2) := by
    rw [apertureBox_eq_ofLp_preimage]
    rfl
  have h := measurePreserving_restrict_preimage
    (PiLp.volume_preserving_toLp (ι := Fin 3))
    (measurableSet_apertureBox c L)
  rw [hpre, ← apertureMeasure_def] at h
  have hpi : (volume : Measure (Fin 3 → ℝ)).restrict
      (Set.univ.pi fun i : Fin 3 ↦ Set.Icc (c i - L i / 2) (c i + L i / 2)) =
      Measure.pi fun i : Fin 3 ↦ volume.restrict (Set.Icc (c i - L i / 2) (c i + L i / 2)) :=
    Measure.restrict_pi_pi (fun _ ↦ volume) _
  rwa [hpi] at h

private lemma measurePreserving_toTorus (c : Space3) {L : Space3} (hL : ∀ i : Fin 3, 0 < L i) :
    MeasurePreserving (toTorus L) (apertureMeasure c L)
      (ENNReal.ofReal (apertureVolume L) • torusHaar) := by
  have : ∀ i : Fin 3,
      IsFiniteMeasure (ENNReal.ofReal (L i) • (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    fun i ↦ isFiniteMeasure_smul_haarAddCircle (L i)
  have hpi := measurePreserving_pi
    (fun i : Fin 3 ↦ volume.restrict (Set.Icc (c i - L i / 2) (c i + L i / 2)))
    (fun i : Fin 3 ↦ ENNReal.ofReal (L i) • AddCircle.haarAddCircle)
    (fun i : Fin 3 ↦ measurePreserving_toTorus_coord (c i) (hL i))
  rw [pi_smul_torusHaar hL] at hpi
  exact hpi.comp (apertureMeasure_map_ofLp c L)

private lemma measurePreserving_fromTorus (c : Space3) {L : Space3} (hL : ∀ i : Fin 3, 0 < L i) :
    MeasurePreserving (fromTorus c L)
      (ENNReal.ofReal (apertureVolume L) • torusHaar) (apertureMeasure c L) := by
  have : ∀ i : Fin 3,
      IsFiniteMeasure (ENNReal.ofReal (L i) • (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    fun i ↦ isFiniteMeasure_smul_haarAddCircle (L i)
  have hpi := measurePreserving_pi
    (fun i : Fin 3 ↦ ENNReal.ofReal (L i) • AddCircle.haarAddCircle)
    (fun i : Fin 3 ↦ volume.restrict (Set.Icc (c i - L i / 2) (c i + L i / 2)))
    (fun i : Fin 3 ↦ measurePreserving_fromTorus_coord (c i) (hL i))
  rw [pi_smul_torusHaar hL] at hpi
  exact (apertureMeasure_map_toLp c L).comp hpi

private lemma toTorus_comp_fromTorus (c : Space3) {L : Space3} (hL : ∀ i : Fin 3, 0 < L i) :
    toTorus L ∘ fromTorus c L = id := by
  ext t i
  simp only [Function.comp_apply, id_eq, toTorus, fromTorus, fromTorusCoord]
  change (((L i * (AddCircle.equivIoc (1 : ℝ) ((c i - L i) / L i) (t i)).1 + L i / 2 - L i / 2) /
    L i : ℝ) : UnitAddCircle) = t i
  have hmul : (L i * (AddCircle.equivIoc (1 : ℝ) ((c i - L i) / L i) (t i)).1 + L i / 2 -
      L i / 2) / L i = (AddCircle.equivIoc (1 : ℝ) ((c i - L i) / L i) (t i)).1 := by
    field_simp [(hL i).ne']
    ring
  rw [hmul]
  exact (AddCircle.equivIoc (1 : ℝ) ((c i - L i) / L i)).symm_apply_apply (t i)

private lemma integral_apertureMeasure_comp_toTorus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : Space3) {L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {g : UnitAddTorus (Fin 3) → E} (hg : Continuous g) :
    (∫ s, g (toTorus L s) ∂apertureMeasure c L) =
      apertureVolume L • ∫ t, g t ∂torusHaar := by
  have hmp := measurePreserving_toTorus c hL
  have hmeas : AEStronglyMeasurable g (Measure.map (toTorus L) (apertureMeasure c L)) := by
    rw [hmp.map_eq]
    exact hg.aestronglyMeasurable
  rw [← integral_map hmp.measurable.aemeasurable hmeas, hmp.map_eq, integral_smul_measure,
    ENNReal.toReal_ofReal (apertureVolume_pos hL).le]

/-! ### Orthonormal Three-Dimensional Fourier Basis and Series Expansion -/

/-- Orthonormality of the three-dimensional spatial Fourier basis functions `fourierBasisFun L n`
on `apertureBox c L` with positive side lengths `L`. -/
theorem integral_fourierBasisFun_mul_conj (c : Space3) {L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    (n n' : Fin 3 → ℤ) :
    (∫ s in apertureBox c L, fourierBasisFun L n s * conj (fourierBasisFun L n' s)) =
      if n' = n then 1 else 0 := by
  have hA := apertureVolume_pos hL
  rw [← apertureMeasure_def]
  let g : UnitAddTorus (Fin 3) → ℂ := fun t ↦
    (((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourier n t) *
      conj (((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourier n' t)
  have hg_cont : Continuous g :=
    (continuous_const.mul (UnitAddTorus.mFourier n).continuous).mul
      (Complex.continuous_conj.comp
        (continuous_const.mul (UnitAddTorus.mFourier n').continuous))
  have heq : (fun s ↦ fourierBasisFun L n s * conj (fourierBasisFun L n' s)) =
      fun s ↦ g (toTorus L s) := by
    ext s
    simp [g, fourierBasisFun_eq_mFourier]
  rw [heq, integral_apertureMeasure_comp_toTorus c hL hg_cont]
  have hg_simp : ∀ t : UnitAddTorus (Fin 3),
      g t = ((apertureVolume L : ℝ) : ℂ)⁻¹ *
        (UnitAddTorus.mFourier n t * conj (UnitAddTorus.mFourier n' t)) := by
    intro t
    simp only [g, map_mul, map_inv₀, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (apertureVolume L) : ℝ) : ℂ) *
        ((Real.sqrt (apertureVolume L) : ℝ) : ℂ) = (apertureVolume L : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hA.le
    calc
      (((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourier n t) *
          (((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ * conj (UnitAddTorus.mFourier n' t))
        = (((Real.sqrt (apertureVolume L) : ℝ) : ℂ) *
            ((Real.sqrt (apertureVolume L) : ℝ) : ℂ))⁻¹ *
            (UnitAddTorus.mFourier n t * conj (UnitAddTorus.mFourier n' t)) := by
          rw [mul_inv]
          ring
      _ = ((apertureVolume L : ℝ) : ℂ)⁻¹ *
            (UnitAddTorus.mFourier n t * conj (UnitAddTorus.mFourier n' t)) := by
          rw [hsq]
  simp_rw [hg_simp]
  rw [integral_const_mul, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hA.ne', Complex.ofReal_one,
    one_mul]
  have horth := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 3)) n' n
  rw [ContinuousMap.inner_toLp] at horth
  exact horth

private noncomputable def lpSmulFwd {α : Type*} [MeasurableSpace α] (μ : Measure α) (a : ℝ)
    (f : Lp ℂ 2 μ) : Lp ℂ 2 (ENNReal.ofReal a • μ) :=
  (((Real.sqrt a : ℝ) : ℂ)⁻¹) • ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).toLp f

private lemma coeFn_lpSmulFwd {α : Type*} [MeasurableSpace α] (μ : Measure α) (a : ℝ)
    (f : Lp ℂ 2 μ) :
    (lpSmulFwd μ a f : α → ℂ) =ᵐ[ENNReal.ofReal a • μ]
      fun x ↦ ((Real.sqrt a : ℝ) : ℂ)⁻¹ * f x := by
  change ((((Real.sqrt a : ℝ) : ℂ)⁻¹ •
    ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).toLp f : Lp ℂ 2 _) : α → ℂ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (((Real.sqrt a : ℝ) : ℂ)⁻¹)
      (((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).toLp f),
    MemLp.coeFn_toLp ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top)] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

private lemma memLp_of_smul_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : ℝ}
    (ha : 0 < a) (g : Lp ℂ 2 (ENNReal.ofReal a • μ)) : MemLp g 2 μ := by
  have h_fin_inv : (ENNReal.ofReal a)⁻¹ ≠ ⊤ := by
    simp [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le.mpr ha]
  have h := (Lp.memLp g).smul_measure h_fin_inv
  rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
    one_smul] at h

private noncomputable def lpSmulBwd {α : Type*} [MeasurableSpace α] (μ : Measure α) {a : ℝ}
    (ha : 0 < a) (g : Lp ℂ 2 (ENNReal.ofReal a • μ)) : Lp ℂ 2 μ :=
  ((Real.sqrt a : ℝ) : ℂ) • (memLp_of_smul_ofReal ha g).toLp g

private lemma coeFn_lpSmulBwd {α : Type*} [MeasurableSpace α] (μ : Measure α) {a : ℝ}
    (ha : 0 < a) (g : Lp ℂ 2 (ENNReal.ofReal a • μ)) :
    (lpSmulBwd μ ha g : α → ℂ) =ᵐ[μ] fun x ↦ ((Real.sqrt a : ℝ) : ℂ) * g x := by
  change ((((Real.sqrt a : ℝ) : ℂ) •
    (memLp_of_smul_ofReal ha g).toLp g : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul ((Real.sqrt a : ℝ) : ℂ) ((memLp_of_smul_ofReal ha g).toLp g),
    MemLp.coeFn_toLp (memLp_of_smul_ofReal ha g)] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

private lemma ae_of_smul_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : ℝ}
    (ha : 0 < a) {p : α → Prop} (h : ∀ᵐ x ∂(ENNReal.ofReal a • μ), p x) : ∀ᵐ x ∂μ, p x := by
  have h' := h.filter_mono (Measure.ae_smul_measure_le (ENNReal.ofReal a)⁻¹)
  rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
    one_smul] at h'

private noncomputable def lpSmulMeasureL2Equiv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : ℝ} (ha : 0 < a) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (ENNReal.ofReal a • μ) :=
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsqrt_ne : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  let fwd : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (ENNReal.ofReal a • μ) :=
    { toFun := lpSmulFwd μ a
      map_add' f g := by
        refine Lp.ext ?_
        filter_upwards [coeFn_lpSmulFwd μ a (f + g),
          Lp.coeFn_add (lpSmulFwd μ a f) (lpSmulFwd μ a g),
          coeFn_lpSmulFwd μ a f, coeFn_lpSmulFwd μ a g,
          (Lp.coeFn_add f g).filter_mono (Measure.ae_smul_measure_le _)] with x h1 h2 h3 h4 h5
        simp only [h1, h2, Pi.add_apply, h3, h4, h5, mul_add]
      map_smul' r f := by
        refine Lp.ext ?_
        filter_upwards [coeFn_lpSmulFwd μ a (r • f), Lp.coeFn_smul r (lpSmulFwd μ a f),
          coeFn_lpSmulFwd μ a f,
          (Lp.coeFn_smul r f).filter_mono (Measure.ae_smul_measure_le _)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
        ring
      norm_map' f := by
        change ‖lpSmulFwd μ a f‖ = ‖f‖
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        have hcoe : (lpSmulFwd μ a f : α → ℂ) =ᵐ[ENNReal.ofReal a • μ]
            (((Real.sqrt a : ℝ) : ℂ)⁻¹) • (f : α → ℂ) := coeFn_lpSmulFwd μ a f
        rw [eLpNorm_congr_ae hcoe,
          eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
          eLpNorm_const_smul, smul_eq_mul, ← mul_assoc]
        have h1 : ENNReal.ofReal a ^ (1 / (2 : ℝ≥0∞)).toReal *
            ‖(((Real.sqrt a : ℝ) : ℂ)⁻¹)‖ₑ = 1 := by
          have hexp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
          rw [hexp, ENNReal.ofReal_rpow_of_pos ha, ← Real.sqrt_eq_rpow]
          have hnorm : ‖(((Real.sqrt a : ℝ) : ℂ)⁻¹)‖ₑ = ENNReal.ofReal (Real.sqrt a)⁻¹ := by
            rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
          rw [hnorm, ← ENNReal.ofReal_mul hsqrt_pos.le, mul_inv_cancel₀ hsqrt_pos.ne',
            ENNReal.ofReal_one]
        rw [h1, one_mul] }
  let bwd : Lp ℂ 2 (ENNReal.ofReal a • μ) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := lpSmulBwd μ ha
      map_add' g₁ g₂ := by
        refine Lp.ext ?_
        filter_upwards [coeFn_lpSmulBwd μ ha (g₁ + g₂),
          Lp.coeFn_add (lpSmulBwd μ ha g₁) (lpSmulBwd μ ha g₂),
          coeFn_lpSmulBwd μ ha g₁, coeFn_lpSmulBwd μ ha g₂,
          ae_of_smul_ofReal ha (Lp.coeFn_add g₁ g₂)] with x h1 h2 h3 h4 h5
        simp only [h1, h2, Pi.add_apply, h3, h4, h5, mul_add]
      map_smul' r g := by
        refine Lp.ext ?_
        filter_upwards [coeFn_lpSmulBwd μ ha (r • g), Lp.coeFn_smul r (lpSmulBwd μ ha g),
          coeFn_lpSmulBwd μ ha g, ae_of_smul_ofReal ha (Lp.coeFn_smul r g)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
        ring }
  have hleft : Function.LeftInverse bwd fwd := fun f ↦ by
    refine Lp.ext ?_
    change (lpSmulBwd μ ha (lpSmulFwd μ a f) : α → ℂ) =ᵐ[μ] f
    filter_upwards [coeFn_lpSmulBwd μ ha (lpSmulFwd μ a f),
      ae_of_smul_ofReal ha (coeFn_lpSmulFwd μ a f)] with x h1 h2
    rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  have hright : Function.RightInverse bwd fwd := fun g ↦ by
    refine Lp.ext ?_
    change (lpSmulFwd μ a (lpSmulBwd μ ha g) : α → ℂ) =ᵐ[ENNReal.ofReal a • μ] g
    filter_upwards [coeFn_lpSmulFwd μ a (lpSmulBwd μ ha g),
      (coeFn_lpSmulBwd μ ha g).filter_mono (Measure.ae_smul_measure_le _)] with x h1 h2
    rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
  LinearIsometryEquiv.ofLinearIsometry fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)

private noncomputable def torusToApertureL2 (c : Space3) {L : Space3} (hL : ∀ i : Fin 3, 0 < L i) :
    Lp ℂ 2 torusHaar ≃ₗᵢ[ℂ] Lp ℂ 2 (apertureMeasure c L) :=
  (lpSmulMeasureL2Equiv torusHaar (apertureVolume_pos hL)).trans
    (Lp.compMeasurePreservingₗᵢEquiv ℂ
      (measurePreserving_toTorus c hL)
      (measurePreserving_fromTorus c hL)
      (Filter.Eventually.of_forall <| congr_fun (toTorus_comp_fromTorus c hL)))

/-- Orthonormal Hilbert basis of `Lp ℂ 2 (apertureMeasure c L)` indexed by `Fin 3 → ℤ`, obtained by
transporting the three-dimensional torus Fourier basis across the scaled measure-preserving
equivalence onto `apertureBox c L`. -/
noncomputable def apertureFourierBasis (c : Space3) {L : Space3} (hL : ∀ i : Fin 3, 0 < L i) :
    HilbertBasis (Fin 3 → ℤ) ℂ (Lp ℂ 2 (apertureMeasure c L)) :=
  (UnitAddTorus.mFourierBasis (d := Fin 3)).mapₗᵢ (torusToApertureL2 c hL)

/-- Each Hilbert basis vector `apertureFourierBasis c hL n` agrees almost everywhere on the
aperture box with `fourierBasisFun L n`. -/
theorem coeFn_apertureFourierBasis (c : Space3) {L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    (n : Fin 3 → ℤ) :
    (apertureFourierBasis c hL n : Space3 → ℂ) =ᵐ[apertureMeasure c L] fourierBasisFun L n := by
  rw [apertureFourierBasis, HilbertBasis.mapₗᵢ_apply, torusToApertureL2,
    LinearIsometryEquiv.trans_apply]
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_toTorus c hL)
    (measurePreserving_fromTorus c hL)
    (Filter.Eventually.of_forall <| congr_fun (toTorus_comp_fromTorus c hL))
    (lpSmulMeasureL2Equiv torusHaar (apertureVolume_pos hL)
      (UnitAddTorus.mFourierBasis (d := Fin 3) n))
  have h2 : (lpSmulMeasureL2Equiv torusHaar (apertureVolume_pos hL)
      (UnitAddTorus.mFourierBasis (d := Fin 3) n) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[
        ENNReal.ofReal (apertureVolume L) • torusHaar]
      fun x ↦ ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ *
        UnitAddTorus.mFourierBasis (d := Fin 3) n x :=
    coeFn_lpSmulFwd torusHaar (apertureVolume L) (UnitAddTorus.mFourierBasis (d := Fin 3) n)
  have h3 : (UnitAddTorus.mFourierBasis (d := Fin 3) n : UnitAddTorus (Fin 3) → ℂ) =ᵐ[
      ENNReal.ofReal (apertureVolume L) • torusHaar] UnitAddTorus.mFourier n := by
    rw [UnitAddTorus.coe_mFourierBasis]
    exact (UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n).filter_mono
      (Measure.ae_smul_measure_le _)
  have h23 : (lpSmulMeasureL2Equiv torusHaar (apertureVolume_pos hL)
      (UnitAddTorus.mFourierBasis (d := Fin 3) n) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[
        ENNReal.ofReal (apertureVolume L) • torusHaar]
      fun t ↦ ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourier n t := by
    filter_upwards [h2, h3] with t ht2 ht3
    rw [ht2, ht3]
  have hcomp := (measurePreserving_toTorus c hL).quasiMeasurePreserving.ae_eq_comp h23
  filter_upwards [h1, hcomp] with s hs1 hs2
  rw [hs1, hs2, Function.comp_apply, ← fourierBasisFun_eq_mFourier]

/-- Coordinate representation of `f : Lp ℂ 2 (apertureMeasure c L)` with respect to
`apertureFourierBasis c hL` as an integral over `apertureBox c L`. -/
theorem apertureFourierBasis_repr_apply (c : Space3) {L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    (f : Lp ℂ 2 (apertureMeasure c L)) (n : Fin 3 → ℤ) :
    (apertureFourierBasis c hL).repr f n =
      ∫ s in apertureBox c L, conj (fourierBasisFun L n s) * f s := by
  rw [(apertureFourierBasis c hL).repr_apply_apply, L2.inner_def, ← apertureMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_apertureFourierBasis c hL n] with s hs
  rw [RCLike.inner_apply, hs, mul_comm]

/-! ### Componentwise Coefficients, `L²` Expansion, and Pointwise Convergence -/

private lemma fieldVec_eq_sum_single (v : FieldVec) :
    v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  simp [Pi.single_apply]

private lemma integrable_fieldVec_of_coord {μ : Measure Space3} {F : Space3 → FieldVec}
    (h : ∀ i : Fin 3, Integrable (fun s ↦ F s i) μ) : Integrable F μ := by
  have hF : F = fun s ↦ ∑ i : Fin 3, F s i • EuclideanSpace.single i (1 : ℂ) :=
    funext fun s ↦ fieldVec_eq_sum_single (F s)
  rw [hF]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (h i).smul_const _

private lemma integral_fieldVec_apply {μ : Measure Space3} {F : Space3 → FieldVec}
    (hF : Integrable F μ) (i : Fin 3) :
    (∫ s, F s ∂μ) i = ∫ s, F s i ∂μ :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i : FieldVec →L[ℂ] ℂ).integral_comp_comm hF).symm

private lemma integrable_conj_fourierBasisFun_smul {c L : Space3} {θk : Space3 → FieldVec}
    (hθ : Integrable θk (apertureMeasure c L)) (n : Fin 3 → ℤ) :
    Integrable (fun s ↦ conj (fourierBasisFun L n s) • θk s) (apertureMeasure c L) := by
  refine hθ.bdd_smul (|(Real.sqrt (apertureVolume L))⁻¹|)
    (Complex.continuous_conj.comp (continuous_fourierBasisFun L n)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun s ↦ by
    simp only [Function.comp_apply, RCLike.norm_conj, norm_fourierBasisFun, le_rfl]

/-- Coordinate evaluation of `patternCoeff c L θk n` for an integrable pattern `θk`. -/
theorem patternCoeff_apply {c L : Space3} {θk : Space3 → FieldVec}
    (hθ : Integrable θk (apertureMeasure c L)) (n : Fin 3 → ℤ) (i : Fin 3) :
    patternCoeff c L θk n i =
      ∫ s in apertureBox c L, conj (fourierBasisFun L n s) * θk s i := by
  rw [patternCoeff_def, ← apertureMeasure_def,
    integral_fieldVec_apply (integrable_conj_fourierBasisFun_smul hθ n) i]
  rfl

/-- Coordinate evaluation of `patternCoeff c L θk n` for a square-integrable pattern `θk`. -/
theorem patternCoeff_apply_of_memLp {c L : Space3} {θk : Space3 → FieldVec}
    (hθ : MemLp θk 2 (apertureMeasure c L)) (n : Fin 3 → ℤ) (i : Fin 3) :
    patternCoeff c L θk n i =
      ∫ s in apertureBox c L, conj (fourierBasisFun L n s) * θk s i :=
  patternCoeff_apply (hθ.integrable one_le_two) n i

/-- Square-integrability of each polarization component `s ↦ θk s i` of a square-integrable
tri-polarization pattern `θk`. -/
theorem memLp_pattern_coord {c L : Space3} {θk : Space3 → FieldVec}
    (hθ : MemLp θk 2 (apertureMeasure c L)) (i : Fin 3) :
    MemLp (fun s ↦ θk s i) 2 (apertureMeasure c L) :=
  (EuclideanSpace.proj (𝕜 := ℂ) i : FieldVec →L[ℂ] ℂ).comp_memLp' hθ

/-- `L²` convergence of the three-dimensional Fourier series for each polarization component `i` of
a square-integrable pattern `θk`. -/
theorem hasSum_patternCoeff_L2_coord {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {θk : Space3 → FieldVec} (hθ : MemLp θk 2 (apertureMeasure c L)) (i : Fin 3) :
    HasSum (fun n : Fin 3 → ℤ ↦ patternCoeff c L θk n i • apertureFourierBasis c hL n)
      ((memLp_pattern_coord hθ i).toLp fun s ↦ θk s i) := by
  let fi : Lp ℂ 2 (apertureMeasure c L) := (memLp_pattern_coord hθ i).toLp fun s ↦ θk s i
  have hrepr : ∀ n : Fin 3 → ℤ,
      (apertureFourierBasis c hL).repr fi n = patternCoeff c L θk n i := by
    intro n
    rw [apertureFourierBasis_repr_apply c hL fi n, patternCoeff_apply_of_memLp hθ n i,
      ← apertureMeasure_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_pattern_coord hθ i)] with s hs
    rw [hs]
  simpa only [hrepr] using (apertureFourierBasis c hL).hasSum_repr fi

/-- Continuous box-periodicity of a pattern function `θk` on `apertureBox c L`: on the aperture
box, `θk` factors continuously through the three-dimensional torus quotient map. -/
def IsBoxPeriodic (c L : Space3) (θk : Space3 → FieldVec) : Prop :=
  ∃ g : UnitAddTorus (Fin 3) → FieldVec, Continuous g ∧
    ∀ s ∈ apertureBox c L,
      θk s = g fun i : Fin 3 ↦ (((s i - L i / 2) / L i : ℝ) : UnitAddCircle)

@[simp]
lemma isBoxPeriodic_iff (c L : Space3) (θk : Space3 → FieldVec) :
    IsBoxPeriodic c L θk ↔
      ∃ g : UnitAddTorus (Fin 3) → FieldVec, Continuous g ∧
        ∀ s ∈ apertureBox c L,
          θk s = g fun i : Fin 3 ↦ (((s i - L i / 2) / L i : ℝ) : UnitAddCircle) := by
  rfl

private lemma hasSum_fieldVec_of_coord {ι : Type*} {f : ι → FieldVec} {v : FieldVec}
    (h : ∀ i : Fin 3, HasSum (fun n ↦ f n i) (v i)) :
    HasSum f v := by
  rw [fieldVec_eq_sum_single v, show f = fun n ↦ ∑ i : Fin 3,
    f n i • EuclideanSpace.single i (1 : ℂ) from funext fun n ↦ fieldVec_eq_sum_single (f n)]
  exact hasSum_sum fun i _ ↦ (h i).smul_const (EuclideanSpace.single i (1 : ℂ))

/-- Pointwise convergence of the three-dimensional Fourier expansion on `apertureBox c L` for any
continuous box-periodic pattern `θk` whose wavenumber coefficients have summable norms. -/
theorem hasSum_patternCoeff_pointwise {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {θk : Space3 → FieldVec} (hper : IsBoxPeriodic c L θk)
    (hsum : Summable fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L θk n‖)
    {s : Space3} (hs : s ∈ apertureBox c L) :
    HasSum (fun n : Fin 3 → ℤ ↦ fourierBasisFun L n s • patternCoeff c L θk n) (θk s) := by
  have hA := apertureVolume_pos hL
  have hsqrt_pos : 0 < Real.sqrt (apertureVolume L) := Real.sqrt_pos.mpr hA
  obtain ⟨g, hg_cont, hg_eq⟩ := hper
  have hθ_int : Integrable θk (apertureMeasure c L) := by
    have hcomp_cont : Continuous (g ∘ toTorus L) := hg_cont.comp (continuous_toTorus L)
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hg_cont.continuousOn
    have hint_g : Integrable (g ∘ toTorus L) (apertureMeasure c L) :=
      Integrable.of_bound hcomp_cont.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x ↦ hC (toTorus L x) (Set.mem_univ _))
    refine hint_g.congr ?_
    rw [apertureMeasure_def]
    filter_upwards [ae_restrict_mem (measurableSet_apertureBox c L)] with x hx
    exact (hg_eq x hx).symm
  refine hasSum_fieldVec_of_coord fun i ↦ ?_
  let gi : C(UnitAddTorus (Fin 3), ℂ) :=
    ⟨fun t ↦ g t i, (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hg_cont⟩
  have hcoeff : ∀ n : Fin 3 → ℤ,
      patternCoeff c L θk n i =
        ((Real.sqrt (apertureVolume L) : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff gi n := by
    intro n
    rw [patternCoeff_apply hθ_int n i, ← apertureMeasure_def]
    let hfun : UnitAddTorus (Fin 3) → ℂ := fun t ↦
      conj (((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourier n t) * gi t
    have hae : (fun x ↦ conj (fourierBasisFun L n x) * θk x i) =ᵐ[apertureMeasure c L]
        fun x ↦ hfun (toTorus L x) := by
      rw [apertureMeasure_def]
      filter_upwards [ae_restrict_mem (measurableSet_apertureBox c L)] with x hx
      rw [fourierBasisFun_eq_mFourier, hg_eq x hx]
      rfl
    have hcont_fun : Continuous hfun :=
      (Complex.continuous_conj.comp (continuous_const.mul
        (UnitAddTorus.mFourier n).continuous)).mul gi.continuous
    rw [integral_congr_ae hae, integral_apertureMeasure_comp_toTorus c hL hcont_fun]
    have hfun_eq : ∀ t : UnitAddTorus (Fin 3),
        hfun t = ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ *
          (UnitAddTorus.mFourier (-n) t • gi t) := by
      intro t
      simp only [hfun, map_mul, map_inv₀, Complex.conj_ofReal, UnitAddTorus.mFourier_neg,
        smul_eq_mul, mul_assoc]
    simp_rw [hfun_eq]
    rw [integral_const_mul, Complex.real_smul, ← mul_assoc]
    have hmul : ((apertureVolume L : ℝ) : ℂ) * ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ =
        ((Real.sqrt (apertureVolume L) : ℝ) : ℂ) := by
      have hne : ((Real.sqrt (apertureVolume L) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      have hsq : ((apertureVolume L : ℝ) : ℂ) =
          ((Real.sqrt (apertureVolume L) : ℝ) : ℂ) * ((Real.sqrt (apertureVolume L) : ℝ) : ℂ) := by
        norm_cast
        exact (Real.mul_self_sqrt hA.le).symm
      rw [hsq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [hmul]
    rfl
  have hsum_gi : Summable (UnitAddTorus.mFourierCoeff gi) := by
    refine Summable.of_norm_bounded (hsum.mul_left (Real.sqrt (apertureVolume L))⁻¹) fun n ↦ ?_
    have hn := hcoeff n
    have hinv : UnitAddTorus.mFourierCoeff gi n =
        ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ * patternCoeff c L θk n i := by
      have hne : ((Real.sqrt (apertureVolume L) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      rw [hn, inv_mul_cancel_left₀ hne]
    rw [hinv, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (patternCoeff c L θk n) i)
      (inv_nonneg.mpr hsqrt_pos.le)
  have hpt := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_gi (toTorus L s)
  have hterm : (fun n : Fin 3 → ℤ ↦ (fourierBasisFun L n s • patternCoeff c L θk n) i) =
      fun n : Fin 3 → ℤ ↦ UnitAddTorus.mFourierCoeff gi n •
        UnitAddTorus.mFourier n (toTorus L s) := by
    ext n
    have hne : ((Real.sqrt (apertureVolume L) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    simp only [PiLp.smul_apply, smul_eq_mul, fourierBasisFun_eq_mFourier, hcoeff n]
    calc
      (((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourier n (toTorus L s)) *
          (((Real.sqrt (apertureVolume L) : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff gi n)
        = (((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)) *
            (UnitAddTorus.mFourierCoeff gi n * UnitAddTorus.mFourier n (toTorus L s)) := by ring
      _ = UnitAddTorus.mFourierCoeff gi n * UnitAddTorus.mFourier n (toTorus L s) := by
          rw [inv_mul_cancel₀ hne, one_mul]
  rw [hterm, hg_eq s hs]
  exact hpt

/-- Pointwise Fourier series identity `∑' n, Ψ_n(s) • w_{k,n} = θ_k(s)` on `apertureBox c L` for
continuous box-periodic patterns with summable coefficient norms. -/
theorem tsum_patternCoeff_pointwise {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {θk : Space3 → FieldVec} (hper : IsBoxPeriodic c L θk)
    (hsum : Summable fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L θk n‖)
    {s : Space3} (hs : s ∈ apertureBox c L) :
    (∑' n : Fin 3 → ℤ, fourierBasisFun L n s • patternCoeff c L θk n) = θk s :=
  (hasSum_patternCoeff_pointwise hL hper hsum hs).tsum_eq

/-! ### Continuous-Discrete Transform for Electric Field and Channel Gain -/

private lemma memLp_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun s ↦ conj (f s)) 2 μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma repr_conj_channelEntry {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L))
    (p q : Fin 3) (n : Fin 3 → ℤ) :
    inner ℂ ((memLp_conj (hG p q)).toLp fun s ↦ conj (Gk s p q)) (apertureFourierBasis c hL n) =
      wavenumberChannel c L Gk n p q := by
  let u : Lp ℂ 2 (apertureMeasure c L) := (memLp_conj (hG p q)).toLp fun s ↦ conj (Gk s p q)
  calc
    inner ℂ u (apertureFourierBasis c hL n)
      = conj (inner ℂ (apertureFourierBasis c hL n) u) := (inner_conj_symm _ _).symm
    _ = conj ((apertureFourierBasis c hL).repr u n) := by rw [HilbertBasis.repr_apply_apply]
    _ = conj (∫ s in apertureBox c L, conj (fourierBasisFun L n s) * u s) := by
          rw [apertureFourierBasis_repr_apply]
    _ = ∫ s in apertureBox c L, Gk s p q * fourierBasisFun L n s := by
          rw [← apertureMeasure_def, ← integral_conj]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_conj (hG p q))] with s hs
          change conj (conj (fourierBasisFun L n s) * u s) = Gk s p q * fourierBasisFun L n s
          rw [hs]
          simp [mul_comm]
    _ = wavenumberChannel c L Gk n p q := (wavenumberChannel_apply c L Gk n p q).symm

private lemma hasSum_entry_wavenumberChannel_mul_patternCoeff {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L))
    {θj : Space3 → FieldVec} (hθ : MemLp θj 2 (apertureMeasure c L)) (p q : Fin 3) :
    HasSum (fun n : Fin 3 → ℤ ↦ wavenumberChannel c L Gk n p q * patternCoeff c L θj n q)
      (∫ s in apertureBox c L, Gk s p q * θj s q) := by
  let u : Lp ℂ 2 (apertureMeasure c L) := (memLp_conj (hG p q)).toLp fun s ↦ conj (Gk s p q)
  let v : Lp ℂ 2 (apertureMeasure c L) := (memLp_pattern_coord hθ q).toLp fun s ↦ θj s q
  have h1 := (apertureFourierBasis c hL).hasSum_inner_mul_inner u v
  have hterm : (fun n : Fin 3 → ℤ ↦ inner ℂ u (apertureFourierBasis c hL n) *
      inner ℂ (apertureFourierBasis c hL n) v) =
      fun n : Fin 3 → ℤ ↦ wavenumberChannel c L Gk n p q * patternCoeff c L θj n q := by
    ext n
    have hu := repr_conj_channelEntry hL hG p q n
    have hv : inner ℂ (apertureFourierBasis c hL n) v = patternCoeff c L θj n q := by
      rw [← HilbertBasis.repr_apply_apply, apertureFourierBasis_repr_apply,
        patternCoeff_apply_of_memLp hθ n q, ← apertureMeasure_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_pattern_coord hθ q)] with s hs
      rw [hs]
    exact congr_arg₂ (· * ·) hu hv
  have hrhs : inner ℂ u v = ∫ s in apertureBox c L, Gk s p q * θj s q := by
    rw [L2.inner_def, ← apertureMeasure_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_conj (hG p q)),
      MemLp.coeFn_toLp (memLp_pattern_coord hθ q)] with s hu hv
    rw [RCLike.inner_apply, hu, hv, conj_conj, mul_comm]
  rwa [hterm, hrhs] at h1

private lemma hasSum_norm_sq_inner_apertureFourierBasis {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) (w : Lp ℂ 2 (apertureMeasure c L)) :
    HasSum (fun n : Fin 3 → ℤ ↦ ‖inner ℂ (apertureFourierBasis c hL n) w‖ ^ 2)
      (∫ s, ‖w s‖ ^ 2 ∂apertureMeasure c L) := by
  have h1 := Complex.reCLM.hasSum ((apertureFourierBasis c hL).hasSum_inner_mul_inner w w)
  have hterm : (fun n : Fin 3 → ℤ ↦
      Complex.reCLM (inner ℂ w (apertureFourierBasis c hL n) *
        inner ℂ (apertureFourierBasis c hL n) w)) =
      fun n : Fin 3 → ℤ ↦ ‖inner ℂ (apertureFourierBasis c hL n) w‖ ^ 2 := by
    ext n
    change (inner ℂ w (apertureFourierBasis c hL n) *
      inner ℂ (apertureFourierBasis c hL n) w).re = _
    have hc : inner ℂ w (apertureFourierBasis c hL n) =
        conj (inner ℂ (apertureFourierBasis c hL n) w) :=
      (inner_conj_symm _ _).symm
    rw [hc, conj_mul']
    norm_cast
  have hrhs : Complex.reCLM (inner ℂ w w) = ∫ s, ‖w s‖ ^ 2 ∂apertureMeasure c L := by
    have hint : Integrable (fun s ↦ inner ℂ (w s) (w s)) (apertureMeasure c L) :=
      L2.integrable_inner w w
    rw [L2.inner_def]
    change (∫ s, inner ℂ (w s) (w s) ∂apertureMeasure c L).re = _
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    change (inner ℂ (w s) (w s)).re = ‖w s‖ ^ 2
    rw [RCLike.inner_apply, mul_conj]
    norm_cast
    exact Complex.normSq_eq_norm_sq (w s)
  rwa [hterm, hrhs] at h1

private lemma hasSum_entry_wavenumberChannel_norm_sq {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L)) (p q : Fin 3) :
    HasSum (fun n : Fin 3 → ℤ ↦ ‖wavenumberChannel c L Gk n p q‖ ^ 2)
      (∫ s in apertureBox c L, ‖Gk s p q‖ ^ 2) := by
  let u : Lp ℂ 2 (apertureMeasure c L) := (memLp_conj (hG p q)).toLp fun s ↦ conj (Gk s p q)
  have h1 := hasSum_norm_sq_inner_apertureFourierBasis hL u
  have hterm : (fun n : Fin 3 → ℤ ↦ ‖inner ℂ (apertureFourierBasis c hL n) u‖ ^ 2) =
      fun n : Fin 3 → ℤ ↦ ‖wavenumberChannel c L Gk n p q‖ ^ 2 := by
    ext n
    have hconj : inner ℂ (apertureFourierBasis c hL n) u =
        conj (wavenumberChannel c L Gk n p q) := by
      rw [← repr_conj_channelEntry hL hG p q n]
      exact (inner_conj_symm _ _).symm
    rw [hconj, RCLike.norm_conj]
  have hrhs : (∫ s, ‖u s‖ ^ 2 ∂apertureMeasure c L) =
      ∫ s in apertureBox c L, ‖Gk s p q‖ ^ 2 := by
    rw [← apertureMeasure_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_conj (hG p q))] with s hu
    rw [hu, RCLike.norm_conj]
  rwa [hterm, hrhs] at h1

private lemma hasSum_coord_patternCoeff_norm_sq {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {θj : Space3 → FieldVec}
    (hθ : MemLp θj 2 (apertureMeasure c L)) (q : Fin 3) :
    HasSum (fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L θj n q‖ ^ 2)
      (∫ s in apertureBox c L, ‖θj s q‖ ^ 2) := by
  let v : Lp ℂ 2 (apertureMeasure c L) := (memLp_pattern_coord hθ q).toLp fun s ↦ θj s q
  have h1 := hasSum_norm_sq_inner_apertureFourierBasis hL v
  have hterm : (fun n : Fin 3 → ℤ ↦ ‖inner ℂ (apertureFourierBasis c hL n) v‖ ^ 2) =
      fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L θj n q‖ ^ 2 := by
    ext n
    congr 2
    rw [← HilbertBasis.repr_apply_apply, apertureFourierBasis_repr_apply,
      patternCoeff_apply_of_memLp hθ n q, ← apertureMeasure_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_pattern_coord hθ q)] with s hs
    rw [hs]
  have hrhs : (∫ s, ‖v s‖ ^ 2 ∂apertureMeasure c L) =
      ∫ s in apertureBox c L, ‖θj s q‖ ^ 2 := by
    rw [← apertureMeasure_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_pattern_coord hθ q)] with s hv
    rw [hv]
  rwa [hterm, hrhs] at h1

/-- Continuous-discrete Parseval expansion of the electric field integral
`∫_{s ∈ S_T} G_k(s) θ_j(s) ds` as the series `∑_n Ω_{k,n} w_{j,n}`. -/
theorem hasSum_wavenumberChannel_matAct_patternCoeff {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L))
    {θj : Space3 → FieldVec} (hθ : MemLp θj 2 (apertureMeasure c L)) :
    HasSum (fun n : Fin 3 → ℤ ↦ matAct (wavenumberChannel c L Gk n) (patternCoeff c L θj n))
      (∫ s in apertureBox c L, matAct (Gk s) (θj s)) := by
  have hint_prod : ∀ p q : Fin 3,
      Integrable (fun s ↦ Gk s p q * θj s q) (apertureMeasure c L) :=
    fun p q ↦ (hG p q).integrable_mul (memLp_pattern_coord hθ q)
  have hint_matAct : Integrable (fun s ↦ matAct (Gk s) (θj s)) (apertureMeasure c L) := by
    refine integrable_fieldVec_of_coord fun p ↦ ?_
    have heq : (fun s ↦ (matAct (Gk s) (θj s)) p) =
        fun s ↦ ∑ q : Fin 3, Gk s p q * θj s q := by
      ext s
      simp [matAct_def, Matrix.mulVec, dotProduct]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun q _ ↦ hint_prod p q
  refine hasSum_fieldVec_of_coord fun p ↦ ?_
  have hp := hasSum_sum (s := Finset.univ) fun q (_ : q ∈ Finset.univ) ↦
    hasSum_entry_wavenumberChannel_mul_patternCoeff hL hG hθ p q
  have hterm : (fun n : Fin 3 → ℤ ↦
      ∑ q : Fin 3, wavenumberChannel c L Gk n p q * patternCoeff c L θj n q) =
      fun n : Fin 3 → ℤ ↦ (matAct (wavenumberChannel c L Gk n) (patternCoeff c L θj n)) p := by
    ext n
    simp [matAct_def, Matrix.mulVec, dotProduct]
  have hrhs : (∑ q : Fin 3, ∫ s in apertureBox c L, Gk s p q * θj s q) =
      (∫ s in apertureBox c L, matAct (Gk s) (θj s)) p := by
    simp_rw [← apertureMeasure_def]
    rw [← integral_finsetSum Finset.univ fun q _ ↦ hint_prod p q,
      integral_fieldVec_apply hint_matAct p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [matAct_def, Matrix.mulVec, dotProduct]
  rwa [hterm, hrhs] at hp

/-- Absolute summability `∑_n ‖Ω_{k,n} w_{j,n}‖ < ∞` of the wavenumber electric-field terms. -/
theorem summable_norm_wavenumberChannel_matAct_patternCoeff {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L))
    {θj : Space3 → FieldVec} (hθ : MemLp θj 2 (apertureMeasure c L)) :
    Summable fun n : Fin 3 → ℤ ↦ ‖matAct (wavenumberChannel c L Gk n) (patternCoeff c L θj n)‖ := by
  have hsum_pq : ∀ p q : Fin 3,
      Summable fun n : Fin 3 → ℤ ↦
        ‖wavenumberChannel c L Gk n p q * patternCoeff c L θj n q‖ := by
    intro p q
    have h1 := (hasSum_entry_wavenumberChannel_norm_sq hL hG p q).summable
    have h2 := (hasSum_coord_patternCoeff_norm_sq hL hθ q).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h1.add h2)
    rw [norm_mul]
    nlinarith [sq_nonneg (‖wavenumberChannel c L Gk n p q‖ - ‖patternCoeff c L θj n q‖),
      norm_nonneg (wavenumberChannel c L Gk n p q), norm_nonneg (patternCoeff c L θj n q)]
  have hsum_tot : Summable fun n : Fin 3 → ℤ ↦
      ∑ p : Fin 3, ∑ q : Fin 3, ‖wavenumberChannel c L Gk n p q * patternCoeff c L θj n q‖ :=
    summable_sum fun p _ ↦ summable_sum fun q _ ↦ hsum_pq p q
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_tot
  let v := matAct (wavenumberChannel c L Gk n) (patternCoeff c L θj n)
  have hv_le : ‖v‖ ≤ ∑ p : Fin 3, ‖v p‖ := by
    have hsq : ‖v‖ * ‖v‖ ≤ (∑ p : Fin 3, ‖v p‖) * ∑ p : Fin 3, ‖v p‖ := by
      rw [← sq, ← sq, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun p _ ↦ norm_nonneg (v p)
    exact nonneg_le_nonneg_of_sq_le_sq (Finset.sum_nonneg fun p _ ↦ norm_nonneg (v p)) hsq
  refine hv_le.trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hp_eq : v p = ∑ q : Fin 3, wavenumberChannel c L Gk n p q * patternCoeff c L θj n q := by
    simp [v, matAct_def, Matrix.mulVec, dotProduct]
  rw [hp_eq]
  exact norm_sum_le _ _

/-- Continuous-discrete identity `∫_{s ∈ S_T} G_k(s) θ_j(s) ds = ∑' n, Ω_{k,n} w_{j,n}`. -/
theorem integral_matAct_eq_tsum_wavenumberChannel {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L))
    {θj : Space3 → FieldVec} (hθ : MemLp θj 2 (apertureMeasure c L)) :
    (∫ s in apertureBox c L, matAct (Gk s) (θj s)) =
      ∑' n : Fin 3 → ℤ, matAct (wavenumberChannel c L Gk n) (patternCoeff c L θj n) :=
  (hasSum_wavenumberChannel_matAct_patternCoeff hL hG hθ).tsum_eq.symm

private lemma frobenius_norm_sq_eq_sum (A : ChannelMat) :
    ‖A‖ ^ 2 = ∑ p : Fin 3, ∑ q : Fin 3, ‖A p q‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- Parseval identity in Frobenius norm: the series of squared Frobenius norms `‖Ω_{k,n}‖_F²`
sums to the spatial channel gain `∫_{s ∈ S_T} ‖G_k(s)‖_F² ds`. -/
theorem hasSum_wavenumberChannel_frobenius_sq {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L)) :
    HasSum (fun n : Fin 3 → ℤ ↦ ‖wavenumberChannel c L Gk n‖ ^ 2)
      (∫ s in apertureBox c L, ‖Gk s‖ ^ 2) := by
  have hsum := hasSum_sum (s := Finset.univ) fun p (_ : p ∈ Finset.univ) ↦
    hasSum_sum (s := Finset.univ) fun q (_ : q ∈ Finset.univ) ↦
      hasSum_entry_wavenumberChannel_norm_sq hL hG p q
  have hterm : (fun n : Fin 3 → ℤ ↦
      ∑ p : Fin 3, ∑ q : Fin 3, ‖wavenumberChannel c L Gk n p q‖ ^ 2) =
      fun n : Fin 3 → ℤ ↦ ‖wavenumberChannel c L Gk n‖ ^ 2 := by
    ext n
    exact (frobenius_norm_sq_eq_sum _).symm
  have hint : ∀ p q : Fin 3, Integrable (fun s ↦ ‖Gk s p q‖ ^ 2) (apertureMeasure c L) := by
    intro p q
    have h := (hG p q).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa using h
  have hrhs : (∑ p : Fin 3, ∑ q : Fin 3, ∫ s in apertureBox c L, ‖Gk s p q‖ ^ 2) =
      ∫ s in apertureBox c L, ‖Gk s‖ ^ 2 := by
    simp_rw [← apertureMeasure_def]
    have h1 : ∀ p : Fin 3, (∑ q : Fin 3, ∫ s, ‖Gk s p q‖ ^ 2 ∂apertureMeasure c L) =
        ∫ s, (∑ q : Fin 3, ‖Gk s p q‖ ^ 2) ∂apertureMeasure c L :=
      fun p ↦ (integral_finsetSum Finset.univ fun q _ ↦ hint p q).symm
    simp_rw [h1]
    rw [← integral_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    exact (frobenius_norm_sq_eq_sum (Gk s)).symm
  rwa [hterm, hrhs] at hsum

/-- Summability of the wavenumber-domain squared Frobenius channel gains `‖Ω_{k,n}‖_F²`. -/
theorem summable_wavenumberChannel_frobenius_sq {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L)) :
    Summable fun n : Fin 3 → ℤ ↦ ‖wavenumberChannel c L Gk n‖ ^ 2 :=
  (hasSum_wavenumberChannel_frobenius_sq hL hG).summable

/-- Continuous-discrete Frobenius channel gain equality
`∫_{s ∈ S_T} ‖G_k(s)‖_F² ds = ∑' n, ‖Ω_{k,n}‖_F²`. -/
theorem integral_frobenius_sq_eq_tsum_wavenumberChannel {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L)) :
    (∫ s in apertureBox c L, ‖Gk s‖ ^ 2) =
      ∑' n : Fin 3 → ℤ, ‖wavenumberChannel c L Gk n‖ ^ 2 :=
  (hasSum_wavenumberChannel_frobenius_sq hL hG).tsum_eq.symm

/-! ### Continuous-Discrete Power Conservation and Finite Reconstruction -/

/-- Parseval energy conservation for tri-polarization pattern functions: the series of squared
Euclidean norms `‖w_{k,n}‖²` sums to `∫_{s ∈ S_T} ‖θ_k(s)‖² ds`. -/
theorem hasSum_patternCoeff_norm_sq {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {θk : Space3 → FieldVec} (hθ : MemLp θk 2 (apertureMeasure c L)) :
    HasSum (fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L θk n‖ ^ 2)
      (∫ s in apertureBox c L, ‖θk s‖ ^ 2) := by
  have hsum := hasSum_sum (s := Finset.univ) fun q (_ : q ∈ Finset.univ) ↦
    hasSum_coord_patternCoeff_norm_sq hL hθ q
  have hterm : (fun n : Fin 3 → ℤ ↦ ∑ q : Fin 3, ‖patternCoeff c L θk n q‖ ^ 2) =
      fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L θk n‖ ^ 2 := by
    ext n
    exact (PiLp.norm_sq_eq_of_L2 _ _).symm
  have hint : ∀ q : Fin 3, Integrable (fun s ↦ ‖θk s q‖ ^ 2) (apertureMeasure c L) := by
    intro q
    have h := (memLp_pattern_coord hθ q).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa using h
  have hrhs : (∑ q : Fin 3, ∫ s in apertureBox c L, ‖θk s q‖ ^ 2) =
      ∫ s in apertureBox c L, ‖θk s‖ ^ 2 := by
    simp_rw [← apertureMeasure_def]
    rw [← integral_finsetSum Finset.univ fun q _ ↦ hint q]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    exact (PiLp.norm_sq_eq_of_L2 _ _).symm
  rwa [hterm, hrhs] at hsum

/-- Summability of the squared pattern projection norms `‖w_{k,n}‖²`. -/
theorem summable_patternCoeff_norm_sq {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {θk : Space3 → FieldVec} (hθ : MemLp θk 2 (apertureMeasure c L)) :
    Summable fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L θk n‖ ^ 2 :=
  (hasSum_patternCoeff_norm_sq hL hθ).summable

/-- Continuous-discrete power identity `userPower (apertureMeasure c L) θk = ∑' n, ‖w_{k,n}‖²`. -/
theorem userPower_eq_tsum_patternCoeff_norm_sq {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {θk : Space3 → FieldVec} (hθ : MemLp θk 2 (apertureMeasure c L)) :
    userPower (apertureMeasure c L) θk = ∑' n : Fin 3 → ℤ, ‖patternCoeff c L θk n‖ ^ 2 := by
  rw [userPower_def, apertureMeasure_def]
  exact (hasSum_patternCoeff_norm_sq hL hθ).tsum_eq.symm

/-- Every finite-mode reconstructed pattern `reconstructPattern L N wk` is square-integrable on
`apertureMeasure c L`. -/
theorem memLp_reconstructPattern (c L : Space3) (N : Fin 3 → ℕ)
    (wk : (Fin 3 → ℤ) → FieldVec) :
    MemLp (reconstructPattern L N wk) 2 (apertureMeasure c L) := by
  have heq : reconstructPattern L N wk =
      fun s ↦ ∑ n ∈ wavenumberBox N, fourierBasisFun L n s • wk n := by
    ext s i
    simp [reconstructPattern_def]
  rw [heq]
  refine memLp_finsetSum (wavenumberBox N) fun n _ ↦ ?_
  refine MemLp.of_bound
    ((continuous_fourierBasisFun L n).smul continuous_const).aestronglyMeasurable
    (|(Real.sqrt (apertureVolume L))⁻¹| * ‖wk n‖)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [norm_smul, norm_fourierBasisFun]

/-- Projecting a finite-mode reconstructed pattern `reconstructPattern L N wk` onto the `n`-th
Fourier basis mode recovers `wk n` for `n ∈ wavenumberBox N` and `0` otherwise. -/
theorem patternCoeff_reconstructPattern {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    (N : Fin 3 → ℕ) (wk : (Fin 3 → ℤ) → FieldVec) (n : Fin 3 → ℤ) :
    patternCoeff c L (reconstructPattern L N wk) n =
      if n ∈ wavenumberBox N then wk n else 0 := by
  classical
  rw [patternCoeff_def, ← apertureMeasure_def]
  have hfun : (fun s ↦ conj (fourierBasisFun L n s) • reconstructPattern L N wk s) =
      fun s ↦ ∑ m ∈ wavenumberBox N,
        (fourierBasisFun L m s * conj (fourierBasisFun L n s)) • wk m := by
    ext s i
    simp [reconstructPattern_def, Finset.smul_sum, smul_smul, mul_comm]
  have hint : ∀ m ∈ wavenumberBox N,
      Integrable (fun s ↦ (fourierBasisFun L m s * conj (fourierBasisFun L n s)) • wk m)
        (apertureMeasure c L) := by
    intro m _
    refine Integrable.of_bound
      (((continuous_fourierBasisFun L m).mul
        (Complex.continuous_conj.comp (continuous_fourierBasisFun L n))).smul
          continuous_const).aestronglyMeasurable
      (|(Real.sqrt (apertureVolume L))⁻¹| * |(Real.sqrt (apertureVolume L))⁻¹| * ‖wk m‖)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [norm_smul, norm_mul, RCLike.norm_conj, norm_fourierBasisFun, norm_fourierBasisFun]
  rw [hfun, integral_finsetSum (wavenumberBox N) hint]
  have hterm : ∀ m ∈ wavenumberBox N,
      (∫ s, (fourierBasisFun L m s * conj (fourierBasisFun L n s)) • wk m ∂apertureMeasure c L) =
        if n = m then wk m else 0 := by
    intro m _
    rw [integral_smul_const, apertureMeasure_def, integral_fourierBasisFun_mul_conj c hL m n]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

/-- Exact finite-sum formula for the pattern power of `reconstructPattern L N wk`. -/
theorem userPower_reconstructPattern {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    (N : Fin 3 → ℕ) (wk : (Fin 3 → ℤ) → FieldVec) :
    userPower (apertureMeasure c L) (reconstructPattern L N wk) =
      ∑ n ∈ wavenumberBox N, ‖wk n‖ ^ 2 := by
  classical
  rw [userPower_eq_tsum_patternCoeff_norm_sq hL (memLp_reconstructPattern c L N wk)]
  simp_rw [patternCoeff_reconstructPattern hL N wk]
  have hite : (fun n : Fin 3 → ℤ ↦ ‖if n ∈ wavenumberBox N then wk n else 0‖ ^ 2) =
      fun n : Fin 3 → ℤ ↦ if n ∈ wavenumberBox N then ‖wk n‖ ^ 2 else 0 := by
    ext n
    split_ifs <;> simp
  rw [hite, tsum_eq_sum (s := wavenumberBox N) (fun n hn ↦ by simp [hn])]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp [hn]

/-- Exact finite-sum electric field identity for a finite-mode reconstructed pattern
`reconstructPattern L N wj` against any entrywise integrable channel matrix `Gk`. -/
theorem integral_matAct_reconstructPattern {c L : Space3} {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, Integrable (fun s ↦ Gk s p q) (apertureMeasure c L))
    (N : Fin 3 → ℕ) (wj : (Fin 3 → ℤ) → FieldVec) :
    (∫ s in apertureBox c L, matAct (Gk s) (reconstructPattern L N wj s)) =
      ∑ n ∈ wavenumberBox N, matAct (wavenumberChannel c L Gk n) (wj n) := by
  rw [← apertureMeasure_def]
  have hint_prod : ∀ (n : Fin 3 → ℤ) (p q : Fin 3),
      Integrable (fun s ↦ Gk s p q * fourierBasisFun L n s) (apertureMeasure c L) := by
    intro n p q
    simpa only [mul_comm (Gk _ p q)] using
      (hG p q).bdd_mul (continuous_fourierBasisFun L n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ le_of_eq (norm_fourierBasisFun L n s))
  have hint_term : ∀ n ∈ wavenumberBox N,
      Integrable (fun s ↦ fourierBasisFun L n s • matAct (Gk s) (wj n))
        (apertureMeasure c L) := by
    intro n _
    refine integrable_fieldVec_of_coord fun p ↦ ?_
    have heq : (fun s ↦ (fourierBasisFun L n s • matAct (Gk s) (wj n)) p) =
        fun s ↦ ∑ q : Fin 3, (Gk s p q * fourierBasisFun L n s) * wj n q := by
      ext s
      simp [matAct_def, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm, mul_assoc]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun q _ ↦ (hint_prod n p q).mul_const _
  have hlin : (fun s ↦ matAct (Gk s) (reconstructPattern L N wj s)) =
      fun s ↦ ∑ n ∈ wavenumberBox N, fourierBasisFun L n s • matAct (Gk s) (wj n) := by
    ext s p
    simp [reconstructPattern_def, matAct_def, map_sum, Finset.sum_apply]
  rw [hlin, integral_finsetSum (wavenumberBox N) hint_term]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  ext p
  rw [integral_fieldVec_apply (hint_term n hn) p]
  have hp_eq : (fun s ↦ (fourierBasisFun L n s • matAct (Gk s) (wj n)) p) =
      fun s ↦ ∑ q : Fin 3, (Gk s p q * fourierBasisFun L n s) * wj n q := by
    ext s
    simp [matAct_def, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm, mul_assoc]
  rw [hp_eq, integral_finsetSum Finset.univ fun q _ ↦ (hint_prod n p q).mul_const _]
  simp_rw [integral_mul_const, apertureMeasure_def, ← wavenumberChannel_apply]
  simp [matAct_def, Matrix.mulVec, dotProduct]

/-! ### Finite-Item Truncation Convergence and Wavenumber Cutoff Selection -/

/-- The family of symmetric wavenumber boxes `wavenumberBox N` is cofinal in the finite subsets of
`Fin 3 → ℤ` as `N → ∞` in the product order on `Fin 3 → ℕ`. -/
theorem tendsto_wavenumberBox_atTop :
    Filter.Tendsto wavenumberBox Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro S
  refine ⟨fun i : Fin 3 ↦ S.sup fun n ↦ (n i).natAbs, fun N hN n hn ↦ ?_⟩
  rw [mem_wavenumberBox_iff]
  intro i
  have hi : (n i).natAbs ≤ N i :=
    (Finset.le_sup (f := fun m : Fin 3 → ℤ ↦ (m i).natAbs) hn).trans (hN i)
  omega

/-- Convergence of the finite wavenumber-box electric field approximation
`∑_{n ∈ wavenumberBox N} Ω_{k,n} w_{j,n}` to `∫_{s ∈ S_T} G_k(s) θ_j(s) ds` as `N → ∞`. -/
theorem tendsto_wavenumberBox_electricField {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L))
    {θj : Space3 → FieldVec} (hθ : MemLp θj 2 (apertureMeasure c L)) :
    Filter.Tendsto
      (fun N : Fin 3 → ℕ ↦
        ∑ n ∈ wavenumberBox N, matAct (wavenumberChannel c L Gk n) (patternCoeff c L θj n))
      Filter.atTop
      (nhds (∫ s in apertureBox c L, matAct (Gk s) (θj s))) :=
  (hasSum_wavenumberChannel_matAct_patternCoeff hL hG hθ).comp tendsto_wavenumberBox_atTop

/-- Convergence of the finite wavenumber-box power approximation
`∑_{n ∈ wavenumberBox N} ‖w_{k,n}‖²` to `userPower (apertureMeasure c L) θk` as `N → ∞`. -/
theorem tendsto_wavenumberBox_userPower {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {θk : Space3 → FieldVec} (hθ : MemLp θk 2 (apertureMeasure c L)) :
    Filter.Tendsto
      (fun N : Fin 3 → ℕ ↦ ∑ n ∈ wavenumberBox N, ‖patternCoeff c L θk n‖ ^ 2)
      Filter.atTop
      (nhds (userPower (apertureMeasure c L) θk)) := by
  rw [userPower_def, apertureMeasure_def]
  exact (hasSum_patternCoeff_norm_sq hL hθ).comp tendsto_wavenumberBox_atTop

/-- Convergence of the truncated Frobenius channel gain `∑_{n ∈ wavenumberBox N} ‖Ω_{k,n}‖_F²`
to `∫_{s ∈ S_T} ‖G_k(s)‖_F² ds` as `N → ∞`. -/
theorem tendsto_wavenumberBox_frobenius_sq {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L)) :
    Filter.Tendsto
      (fun N : Fin 3 → ℕ ↦ ∑ n ∈ wavenumberBox N, ‖wavenumberChannel c L Gk n‖ ^ 2)
      Filter.atTop
      (nhds (∫ s in apertureBox c L, ‖Gk s‖ ^ 2)) :=
  (hasSum_wavenumberChannel_frobenius_sq hL hG).comp tendsto_wavenumberBox_atTop

private lemma tendsto_const_wavenumberOrder_atTop :
    Filter.Tendsto (fun M : ℕ ↦ (fun _ : Fin 3 ↦ M)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N₀
  exact ⟨Finset.univ.sup N₀, fun M hM i ↦ (Finset.le_sup (Finset.mem_univ i)).trans hM⟩

/-- Uniform-cutoff (`N = (M, M, M)`) convergence of the truncated electric field series as
`M → ∞`. -/
theorem tendsto_uniform_wavenumberBox_electricField {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L))
    {θj : Space3 → FieldVec} (hθ : MemLp θj 2 (apertureMeasure c L)) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ wavenumberBox (fun _ ↦ M),
        matAct (wavenumberChannel c L Gk n) (patternCoeff c L θj n))
      Filter.atTop
      (nhds (∫ s in apertureBox c L, matAct (Gk s) (θj s))) :=
  (tendsto_wavenumberBox_electricField hL hG hθ).comp tendsto_const_wavenumberOrder_atTop

/-- Uniform-cutoff (`N = (M, M, M)`) convergence of the truncated pattern power as `M → ∞`. -/
theorem tendsto_uniform_wavenumberBox_userPower {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {θk : Space3 → FieldVec} (hθ : MemLp θk 2 (apertureMeasure c L)) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ wavenumberBox (fun _ ↦ M), ‖patternCoeff c L θk n‖ ^ 2)
      Filter.atTop
      (nhds (userPower (apertureMeasure c L) θk)) :=
  (tendsto_wavenumberBox_userPower hL hθ).comp tendsto_const_wavenumberOrder_atTop

/-- Any finite wavenumber-box partial sum of squared pattern coefficients is bounded above by the
total pattern power `userPower (apertureMeasure c L) θk`. -/
theorem sum_wavenumberBox_patternCoeff_norm_sq_le {c L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    {θk : Space3 → FieldVec} (hθ : MemLp θk 2 (apertureMeasure c L)) (N : Fin 3 → ℕ) :
    (∑ n ∈ wavenumberBox N, ‖patternCoeff c L θk n‖ ^ 2) ≤
      userPower (apertureMeasure c L) θk := by
  rw [userPower_eq_tsum_patternCoeff_norm_sq hL hθ]
  exact (summable_patternCoeff_norm_sq hL hθ).sum_le_tsum (wavenumberBox N) fun _ _ ↦ sq_nonneg _

/-- Any finite wavenumber-box partial sum of squared Frobenius channel gains is bounded above by
the spatial channel gain `∫_{s ∈ S_T} ‖G_k(s)‖_F² ds`. -/
theorem sum_wavenumberBox_wavenumberChannel_frobenius_sq_le {c L : Space3}
    (hL : ∀ i : Fin 3, 0 < L i) {Gk : Space3 → ChannelMat}
    (hG : ∀ p q : Fin 3, MemLp (fun s ↦ Gk s p q) 2 (apertureMeasure c L)) (N : Fin 3 → ℕ) :
    (∑ n ∈ wavenumberBox N, ‖wavenumberChannel c L Gk n‖ ^ 2) ≤
      ∫ s in apertureBox c L, ‖Gk s‖ ^ 2 := by
  rw [integral_frobenius_sq_eq_tsum_wavenumberChannel hL hG]
  exact (summable_wavenumberChannel_frobenius_sq hL hG).sum_le_tsum (wavenumberBox N)
    fun _ _ ↦ sq_nonneg _

/-- Positivity of `suggestedCutoff κ₀ Li = ⌈κ₀ L_i / (2π)⌉₊` for positive wavenumber `κ₀ > 0`
and positive side length `L_i > 0`. -/
theorem suggestedCutoff_pos {κ₀ Li : ℝ} (hκ : 0 < κ₀) (hL : 0 < Li) :
    0 < suggestedCutoff κ₀ Li := by
  rw [suggestedCutoff_def, Nat.ceil_pos]
  positivity

/-- The suggested cutoff order `N_i = ⌈κ₀ L_i / (2π)⌉₊` covers the propagating wavenumber band
`2π N_i / L_i ≥ κ₀`. -/
theorem wavenumber_le_suggestedCutoff {κ₀ Li : ℝ} (hL : 0 < Li) :
    κ₀ ≤ 2 * Real.pi * (suggestedCutoff κ₀ Li : ℝ) / Li := by
  rw [suggestedCutoff_def, le_div_iff₀ hL]
  have hceil : κ₀ * Li / (2 * Real.pi) ≤ (⌈κ₀ * Li / (2 * Real.pi)⌉₊ : ℝ) := Nat.le_ceil _
  have hpi : 0 < 2 * Real.pi := by positivity
  exact (div_le_iff₀ hpi).mp hceil |> fun h ↦ by linarith

/-- Exact order characterization `suggestedCutoff κ₀ Li ≤ m ↔ κ₀ ≤ 2π m / L_i` for any natural
cutoff `m : ℕ` and positive side length `L_i > 0`. -/
theorem suggestedCutoff_le_iff {κ₀ Li : ℝ} (hL : 0 < Li) (m : ℕ) :
    suggestedCutoff κ₀ Li ≤ m ↔ κ₀ ≤ 2 * Real.pi * (m : ℝ) / Li := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [suggestedCutoff_def, Nat.ceil_le, div_le_iff₀ hpi, le_div_iff₀ hL]
  constructor <;> intro h <;> linarith

/-- For `κ₀ > 0` and `L_i > 0`, `suggestedCutoff κ₀ Li` is the minimum positive integer `m`
satisfying `2π m / L_i ≥ κ₀`. -/
theorem isLeast_suggestedCutoff {κ₀ Li : ℝ} (hκ : 0 < κ₀) (hL : 0 < Li) :
    IsLeast {m : ℕ | 0 < m ∧ κ₀ ≤ 2 * Real.pi * (m : ℝ) / Li} (suggestedCutoff κ₀ Li) :=
  ⟨⟨suggestedCutoff_pos hκ hL, wavenumber_le_suggestedCutoff hL⟩,
    fun m hm ↦ (suggestedCutoff_le_iff hL m).mpr hm.2⟩

end

end Papers.arxiv_2111_08630
