module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai and Wei Huang, "Euclidean Algebras", arXiv:2107.04896v2 (v1, 2021-07-10),
https://arxiv.org/abs/2107.04896. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2107_04896.ZeroDivisors

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar Measure on the Unit Group of a Euclidean Algebra

This module formalizes Section 5 (`\label{ss:haar}`) and Section 8 items 5–6 (`\label{ss:4d}`) of
Xingde Dai and Wei Huang, *Euclidean Algebras* (`arXiv:2107.04896v2`, 2021-07-10): the Haar
measure `euclideanAlgebraHaar n` on the open abelian unit group `UnitGroup n`, its uniqueness up
to positive real scalar multiplication, and the explicit 4-dimensional zero-divisor union and Haar
integral formulas.

## Main declarations

- **Base measure and density**: `EuclideanAlgebra.unitGroupBaseMeasure`,
  `EuclideanAlgebra.unitGroupBaseMeasure_def`, `EuclideanAlgebra.unitGroupBaseMeasure_apply`,
  `EuclideanAlgebra.haarDensity`, `EuclideanAlgebra.haarDensity_def`,
  `EuclideanAlgebra.haarDensity_pos`, `EuclideanAlgebra.haarDensity_lt_top`,
  `EuclideanAlgebra.continuous_haarDensity`, `EuclideanAlgebra.measurable_haarDensity`.
- **Haar measure on `UnitGroup n`**: `EuclideanAlgebra.euclideanAlgebraHaar`,
  `EuclideanAlgebra.euclideanAlgebraHaar_def`, `EuclideanAlgebra.euclideanAlgebraHaar_apply`,
  `EuclideanAlgebra.euclideanAlgebraHaar_real_apply`,
  `EuclideanAlgebra.instIsMulLeftInvariantEuclideanAlgebraHaar`,
  `EuclideanAlgebra.instIsOpenPosMeasureEuclideanAlgebraHaar`,
  `EuclideanAlgebra.instIsFiniteMeasureOnCompactsEuclideanAlgebraHaar`,
  `EuclideanAlgebra.instIsHaarMeasureEuclideanAlgebraHaar`,
  `EuclideanAlgebra.haarMeasure_and_unique`.
- **Four-dimensional specializations (Section 8, items 5–6)**:
  `EuclideanAlgebra.zeroDivisorSet_four_eq_union`,
  `EuclideanAlgebra.euclideanAlgebraHaar_four_real_apply`.

## Source correspondence

All references are to `main.tex` (`arXiv:2107.04896v2`):
- Section 5 (`\label{ss:haar}`): `unitGroupBaseMeasure`, `haarDensity`, `euclideanAlgebraHaar`,
  `euclideanAlgebraHaar_apply`, `euclideanAlgebraHaar_real_apply`, and Theorem `\label{thm:haar}`
  (`haarMeasure_and_unique`).
- Section 8 (`\label{ss:4d}`, items 5–6): `zeroDivisorSet_four_eq_union` and
  `euclideanAlgebraHaar_four_real_apply`.

-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2107_04896

namespace EuclideanAlgebra

/-! ### Base Lebesgue measure and Haar density on `UnitGroup n` -/

section MeasureConstruction

/-- The ambient Lebesgue measure on `EuclideanAlgebra n` restricted to the open unit group
`UnitGroup n`. -/
noncomputable def unitGroupBaseMeasure (n : ℕ) : MeasureTheory.Measure (UnitGroup n) :=
  (MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)).comap Subtype.val

/-- Defining formula for `unitGroupBaseMeasure`. -/
theorem unitGroupBaseMeasure_def (n : ℕ) :
    unitGroupBaseMeasure n =
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)).comap Subtype.val :=
  rfl

/-- Evaluation of `unitGroupBaseMeasure n` on any subset of `UnitGroup n`. -/
theorem unitGroupBaseMeasure_apply {n : ℕ} (E : Set (UnitGroup n)) :
    unitGroupBaseMeasure n E = MeasureTheory.volume (Subtype.val '' E) := by
  rw [unitGroupBaseMeasure_def]
  exact _root_.comap_subtype_coe_apply (measurableSet_unitSet n) MeasureTheory.volume E

/-- The Haar density `x ↦ |det ς(x)|⁻¹` on `UnitGroup n`, valued in `ℝ≥0∞`. -/
noncomputable def haarDensity (n : ℕ) (x : UnitGroup n) : ℝ≥0∞ :=
  ENNReal.ofReal (detNorm (x : EuclideanAlgebra n))⁻¹

/-- Defining formula for `haarDensity`. -/
theorem haarDensity_def (n : ℕ) (x : UnitGroup n) :
    haarDensity n x = ENNReal.ofReal (detNorm (x : EuclideanAlgebra n))⁻¹ :=
  rfl

private theorem detNorm_pos_of_mem_unitGroup {n : ℕ} (x : UnitGroup n) :
    0 < detNorm (x : EuclideanAlgebra n) :=
  lt_of_le_of_ne (detNorm_nonneg x.1) (Ne.symm (mem_unitSet_iff_detNorm_ne_zero.mp x.2))

/-- The density `haarDensity n x` is strictly positive for every unit `x : UnitGroup n`. -/
theorem haarDensity_pos {n : ℕ} (x : UnitGroup n) : 0 < haarDensity n x := by
  rw [haarDensity_def, ENNReal.ofReal_pos, inv_pos]
  exact detNorm_pos_of_mem_unitGroup x

/-- The density `haarDensity n x` is finite for every unit `x : UnitGroup n`. -/
theorem haarDensity_lt_top {n : ℕ} (x : UnitGroup n) : haarDensity n x < ⊤ := by
  rw [haarDensity_def]
  exact ENNReal.ofReal_lt_top

/-- Continuity of the real-valued reciprocal determinant norm on `UnitGroup n`. -/
private theorem continuous_inv_detNorm_coe (n : ℕ) :
    Continuous (fun x : UnitGroup n ↦ (detNorm (x : EuclideanAlgebra n))⁻¹) :=
  ((continuous_detNorm n).comp continuous_subtype_val).inv₀
    (fun x ↦ mem_unitSet_iff_detNorm_ne_zero.mp x.2)

/-- Continuity of `haarDensity n` on `UnitGroup n`. -/
@[fun_prop]
theorem continuous_haarDensity (n : ℕ) : Continuous (haarDensity n) := by
  have h : haarDensity n = fun x : UnitGroup n ↦ ENNReal.ofReal (detNorm x.1)⁻¹ :=
    funext (haarDensity_def n)
  rw [h]
  exact ENNReal.continuous_ofReal.comp (continuous_inv_detNorm_coe n)

/-- Measurability of `haarDensity n` on `UnitGroup n`. -/
@[fun_prop]
theorem measurable_haarDensity (n : ℕ) : Measurable (haarDensity n) :=
  (continuous_haarDensity n).measurable

/-- The canonical Haar measure `ν_n` on `UnitGroup n`, defined by integrating the density
`x ↦ |det ς(x)|⁻¹` against the Lebesgue measure on `UnitGroup n`. -/
noncomputable def euclideanAlgebraHaar (n : ℕ) : MeasureTheory.Measure (UnitGroup n) :=
  (unitGroupBaseMeasure n).withDensity (haarDensity n)

/-- Defining formula for `euclideanAlgebraHaar`. -/
theorem euclideanAlgebraHaar_def (n : ℕ) :
    euclideanAlgebraHaar n = (unitGroupBaseMeasure n).withDensity (haarDensity n) :=
  rfl

/-- Evaluation of `euclideanAlgebraHaar n` on a measurable set `E ⊆ UnitGroup n` as an extended
nonnegative Lebesgue integral over `Subtype.val '' E`. -/
theorem euclideanAlgebraHaar_apply {n : ℕ} {E : Set (UnitGroup n)} (hE : MeasurableSet E) :
    euclideanAlgebraHaar n E =
      ∫⁻ x in Subtype.val '' E,
        ENNReal.ofReal |Matrix.det (varsigMatrix n x.toEuclidean)|⁻¹ ∂MeasureTheory.volume := by
  rw [euclideanAlgebraHaar_def, MeasureTheory.withDensity_apply _ hE, unitGroupBaseMeasure_def]
  have hsub := MeasureTheory.setLIntegral_subtype (μ := MeasureTheory.volume)
    (measurableSet_unitSet n) E (fun x : EuclideanAlgebra n ↦ ENNReal.ofReal (detNorm x)⁻¹)
  simpa only [haarDensity_def, detNorm_def] using hsub

/-- Real-valued Bochner integral formula for `euclideanAlgebraHaar n E` when `E` is measurable and
has finite Haar measure. -/
theorem euclideanAlgebraHaar_real_apply {n : ℕ} {E : Set (UnitGroup n)} (hE : MeasurableSet E)
    (hfin : euclideanAlgebraHaar n E ≠ ⊤) :
    (euclideanAlgebraHaar n E).toReal =
      ∫ x in Subtype.val '' E,
        |Matrix.det (varsigMatrix n x.toEuclidean)|⁻¹ ∂MeasureTheory.volume := by
  let f : EuclideanAlgebra n → ℝ := fun x ↦ |Matrix.det (varsigMatrix n x.toEuclidean)|⁻¹
  have hf_meas : Measurable f := by
    have hdet : Measurable (fun x : EuclideanAlgebra n ↦ detNorm x) :=
      (continuous_detNorm n).measurable
    simpa only [f, detNorm_def, Function.comp_def] using measurable_inv.comp hdet
  have hf_nonneg : ∀ x : EuclideanAlgebra n, 0 ≤ f x := fun x ↦ inv_nonneg.mpr (abs_nonneg _)
  have hS_meas : MeasurableSet (Subtype.val '' E) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_unitSet n)).measurableSet_image.mpr hE
  have hlint : ∫⁻ x in Subtype.val '' E, ENNReal.ofReal (f x) ∂MeasureTheory.volume =
      euclideanAlgebraHaar n E :=
    (euclideanAlgebraHaar_apply hE).symm
  have hfin_int : MeasureTheory.HasFiniteIntegral f
      (MeasureTheory.volume.restrict (Subtype.val '' E)) := by
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (MeasureTheory.ae_of_all _ hf_nonneg), hlint]
    exact lt_top_iff_ne_top.mpr hfin
  have hf_int : MeasureTheory.IntegrableOn f (Subtype.val '' E) MeasureTheory.volume :=
    ⟨hf_meas.aestronglyMeasurable, hfin_int⟩
  have hofReal : ENNReal.ofReal (∫ x in Subtype.val '' E, f x ∂MeasureTheory.volume) =
      euclideanAlgebraHaar n E := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int
      (MeasureTheory.ae_of_all _ hf_nonneg), hlint]
  have hint_nonneg : 0 ≤ ∫ x in Subtype.val '' E, f x ∂MeasureTheory.volume :=
    MeasureTheory.setIntegral_nonneg hS_meas (fun x _ ↦ hf_nonneg x)
  rw [← hofReal, ENNReal.toReal_ofReal hint_nonneg]

end MeasureConstruction

/-! ### Left invariance, Haar properties, and uniqueness (`\label{thm:haar}`) -/

section HaarProperties

private theorem isOpenPosMeasure_unitGroupBaseMeasure (n : ℕ) :
    MeasureTheory.Measure.IsOpenPosMeasure (unitGroupBaseMeasure n) := by
  rw [unitGroupBaseMeasure_def]
  exact MeasureTheory.Measure.IsOpenPosMeasure.comap MeasureTheory.volume
    (isOpen_unitSet n).isOpenEmbedding_subtypeVal

private theorem isFiniteMeasureOnCompacts_unitGroupBaseMeasure (n : ℕ) :
    MeasureTheory.IsFiniteMeasureOnCompacts (unitGroupBaseMeasure n) := by
  rw [unitGroupBaseMeasure_def]
  exact MeasureTheory.IsFiniteMeasureOnCompacts.comap' MeasureTheory.volume
    continuous_subtype_val (MeasurableEmbedding.subtype_coe (measurableSet_unitSet n))

private theorem restrict_volume_image_linearMap {n : ℕ}
    (T : EuclideanAlgebra n →ₗ[ℝ] EuclideanAlgebra n)
    (S : Set (EuclideanAlgebra n)) :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)).restrict (T '' S) =
      ENNReal.ofReal |LinearMap.det T| •
        MeasureTheory.Measure.map T
          ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)).restrict S) := by
  have hT_meas : Measurable T := T.continuous_of_finiteDimensional.measurable
  ext A hA
  rw [MeasureTheory.Measure.restrict_apply hA, _root_.smul_apply,
    MeasureTheory.Measure.map_apply hT_meas hA, MeasureTheory.Measure.restrict_apply
      (hT_meas hA), smul_eq_mul]
  have himg : T '' (T ⁻¹' A ∩ S) = A ∩ T '' S := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyA, hyS⟩, rfl⟩
      exact ⟨hyA, ⟨y, hyS, rfl⟩⟩
    · rintro ⟨hxA, ⟨y, hyS, rfl⟩⟩
      exact ⟨y, ⟨hxA, hyS⟩, rfl⟩
  rw [← himg]
  exact MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume T (T ⁻¹' A ∩ S)

/-- Left multiplication invariance of `euclideanAlgebraHaar n`. -/
instance instIsMulLeftInvariantEuclideanAlgebraHaar (n : ℕ) :
    MeasureTheory.Measure.IsMulLeftInvariant (euclideanAlgebraHaar n) := by
  refine (MeasureTheory.forall_measure_preimage_mul_iff (euclideanAlgebraHaar n)).mp ?_
  intro a E hE
  let T : EuclideanAlgebra n →ₗ[ℝ] EuclideanAlgebra n :=
    LinearMap.mul ℝ (EuclideanAlgebra n) (a : EuclideanAlgebra n)
  have hT_meas : Measurable T := T.continuous_of_finiteDimensional.measurable
  let S : Set (EuclideanAlgebra n) := Subtype.val '' ((fun y : UnitGroup n ↦ a * y) ⁻¹' E)
  have hpre_meas : MeasurableSet ((fun y : UnitGroup n ↦ a * y) ⁻¹' E) :=
    (measurable_const_mul a) hE
  have himg : T '' S = Subtype.val '' E := by
    ext x
    constructor
    · rintro ⟨y, ⟨w, hwE, rfl⟩, rfl⟩
      exact ⟨a * w, hwE, unitGroup_coe_mul a w⟩
    · rintro ⟨z, hzE, rfl⟩
      refine ⟨(a⁻¹ * z : UnitGroup n).1, ⟨a⁻¹ * z, ?_, rfl⟩, ?_⟩
      · simpa only [Set.mem_preimage, mul_inv_cancel_left] using hzE
      · simp only [T, LinearMap.mul_apply', ← unitGroup_coe_mul, mul_inv_cancel_left]
  have hdet_eq : |LinearMap.det T| = detNorm (a : EuclideanAlgebra n) := by
    rw [show T = LinearMap.mul ℝ (EuclideanAlgebra n) (a : EuclideanAlgebra n) from rfl,
      det_mulLeft, detNorm_def]
  have hg_meas : Measurable (fun x : EuclideanAlgebra n ↦ ENNReal.ofReal (detNorm x)⁻¹) := by
    simpa only [Function.comp_def] using
      ENNReal.continuous_ofReal.measurable.comp
        (measurable_inv.comp (continuous_detNorm n).measurable)
  have ha_ne : detNorm (a : EuclideanAlgebra n) ≠ 0 := mem_unitSet_iff_detNorm_ne_zero.mp a.2
  calc
    euclideanAlgebraHaar n ((fun y ↦ a * y) ⁻¹' E)
        = ∫⁻ y in S, ENNReal.ofReal (detNorm y)⁻¹ ∂MeasureTheory.volume := by
          simpa only [detNorm_def] using euclideanAlgebraHaar_apply hpre_meas
    _ = ∫⁻ y in S, ENNReal.ofReal (detNorm (a : EuclideanAlgebra n)) *
          ENNReal.ofReal (detNorm (T y))⁻¹ ∂MeasureTheory.volume := by
          refine MeasureTheory.lintegral_congr (fun y ↦ ?_)
          have hmul : detNorm (T y) = detNorm (a : EuclideanAlgebra n) * detNorm y := by
            simpa only [T, LinearMap.mul_apply'] using detNorm_mul (a : EuclideanAlgebra n) y
          rw [hmul, mul_inv, ← ENNReal.ofReal_mul (detNorm_nonneg _), ← mul_assoc,
            mul_inv_cancel₀ ha_ne, one_mul]
    _ = ENNReal.ofReal (detNorm (a : EuclideanAlgebra n)) *
          ∫⁻ y in S, ENNReal.ofReal (detNorm (T y))⁻¹ ∂MeasureTheory.volume :=
          MeasureTheory.lintegral_const_mul _ (hg_meas.comp hT_meas)
    _ = ENNReal.ofReal |LinearMap.det T| *
          ∫⁻ x, ENNReal.ofReal (detNorm x)⁻¹
            ∂MeasureTheory.Measure.map T (MeasureTheory.volume.restrict S) := by
          rw [hdet_eq, MeasureTheory.lintegral_map hg_meas hT_meas]
    _ = ∫⁻ x in T '' S, ENNReal.ofReal (detNorm x)⁻¹ ∂MeasureTheory.volume := by
          rw [restrict_volume_image_linearMap T S, MeasureTheory.lintegral_smul_measure,
            smul_eq_mul]
    _ = ∫⁻ x in Subtype.val '' E, ENNReal.ofReal (detNorm x)⁻¹ ∂MeasureTheory.volume := by
          rw [himg]
    _ = euclideanAlgebraHaar n E := by
          simpa only [detNorm_def] using (euclideanAlgebraHaar_apply hE).symm

/-- `euclideanAlgebraHaar n` assigns positive measure to every nonempty open subset of
`UnitGroup n`. -/
instance instIsOpenPosMeasureEuclideanAlgebraHaar (n : ℕ) :
    MeasureTheory.Measure.IsOpenPosMeasure (euclideanAlgebraHaar n) := by
  have hbase : MeasureTheory.Measure.IsOpenPosMeasure (unitGroupBaseMeasure n) :=
    isOpenPosMeasure_unitGroupBaseMeasure n
  refine ⟨fun U hU hne hzero ↦ ?_⟩
  rw [euclideanAlgebraHaar_def, MeasureTheory.withDensity_apply_eq_zero (measurable_haarDensity n)]
    at hzero
  have huniv : {x : UnitGroup n | haarDensity n x ≠ 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ (haarDensity_pos x).ne'
  rw [huniv, Set.univ_inter] at hzero
  exact hbase.open_pos U hU hne hzero

/-- `euclideanAlgebraHaar n` assigns finite measure to every compact subset of `UnitGroup n`. -/
instance instIsFiniteMeasureOnCompactsEuclideanAlgebraHaar (n : ℕ) :
    MeasureTheory.IsFiniteMeasureOnCompacts (euclideanAlgebraHaar n) := by
  have hbase : MeasureTheory.IsFiniteMeasureOnCompacts (unitGroupBaseMeasure n) :=
    isFiniteMeasureOnCompacts_unitGroupBaseMeasure n
  refine ⟨fun K hK ↦ ?_⟩
  rw [euclideanAlgebraHaar_def, MeasureTheory.withDensity_apply _ hK.isClosed.measurableSet]
  let φ : UnitGroup n → ℝ := fun x ↦ (detNorm (x : EuclideanAlgebra n))⁻¹
  have hφ_cont : Continuous φ := continuous_inv_detNorm_coe n
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hφ_cont.continuousOn
    have hle : ∫⁻ x in K, haarDensity n x ∂unitGroupBaseMeasure n ≤
        ∫⁻ _ in K, ENNReal.ofReal (φ x₀) ∂unitGroupBaseMeasure n := by
      refine MeasureTheory.setLIntegral_mono' hK.isClosed.measurableSet (fun x hxK ↦ ?_)
      exact ENNReal.ofReal_le_ofReal (hx₀ hxK)
    refine hle.trans_lt ?_
    rw [MeasureTheory.setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- `euclideanAlgebraHaar n` is a Haar measure on `UnitGroup n`. -/
instance instIsHaarMeasureEuclideanAlgebraHaar (n : ℕ) :
    MeasureTheory.Measure.IsHaarMeasure (euclideanAlgebraHaar n) where

/-- Existence and uniqueness of Haar measure on `UnitGroup n`: `euclideanAlgebraHaar n` is a Haar
measure on `UnitGroup n`, and any Haar measure `μ` on `UnitGroup n` equals
`c • euclideanAlgebraHaar n` for some nonzero `c : ℝ≥0`. -/
theorem haarMeasure_and_unique (n : ℕ) :
    (euclideanAlgebraHaar n).IsHaarMeasure ∧
      ∀ μ : MeasureTheory.Measure (UnitGroup n), μ.IsHaarMeasure →
        ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • euclideanAlgebraHaar n := by
  refine ⟨instIsHaarMeasureEuclideanAlgebraHaar n, fun μ hμ ↦ ?_⟩
  refine ⟨MeasureTheory.Measure.haarScalarFactor μ (euclideanAlgebraHaar n), ?_, ?_⟩
  · exact (MeasureTheory.Measure.haarScalarFactor_pos_of_isHaarMeasure μ
      (euclideanAlgebraHaar n)).ne'
  · exact MeasureTheory.Measure.isMulLeftInvariant_eq_smul μ (euclideanAlgebraHaar n)

end HaarProperties

/-! ### Four-dimensional zero-divisor union and Haar measure formula (Section 8 items 5–6) -/

section FourDimensional

/-- The zero-divisor set `zeroDivisorSet 4` equals the union of two 2-dimensional planes in
`EuclideanAlgebra 4`:
`{[s, t, -s + √2 t, -√2 s + t] | s, t ∈ ℝ} ∪ {[s, t, -s - √2 t, √2 s + t] | s, t ∈ ℝ}`. -/
theorem zeroDivisorSet_four_eq_union :
    zeroDivisorSet 4 =
      {u : EuclideanAlgebra 4 | ∃ s t : ℝ,
        u = s • basisVec 4 0 + t • basisVec 4 1 +
          (-s + Real.sqrt 2 * t) • basisVec 4 2 + (-Real.sqrt 2 * s + t) • basisVec 4 3} ∪
      {u : EuclideanAlgebra 4 | ∃ s t : ℝ,
        u = s • basisVec 4 0 + t • basisVec 4 1 +
          (-s - Real.sqrt 2 * t) • basisVec 4 2 + (Real.sqrt 2 * s + t) • basisVec 4 3} := by
  ext u
  rw [mem_zeroDivisorSet_four_iff]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  have hexp : u = coord 0 u • basisVec 4 0 + coord 1 u • basisVec 4 1 +
      coord 2 u • basisVec 4 2 + coord 3 u • basisVec 4 3 := by
    have h := sum_coord_smul_basisVec u
    rw [Fin.sum_univ_four] at h
    simpa only [add_assoc] using h.symm
  refine or_congr ?_ ?_ <;> constructor
  · rintro ⟨hu₂, hu₃⟩
    refine ⟨coord 0 u, coord 1 u, ?_⟩
    conv_lhs => rw [hexp, hu₂, hu₃]
  · rintro ⟨s, t, rfl⟩
    simp [coord_add, coord_smul, coord_basisVec]
  · rintro ⟨hu₂, hu₃⟩
    refine ⟨coord 0 u, coord 1 u, ?_⟩
    conv_lhs => rw [hexp, hu₂, hu₃]
  · rintro ⟨s, t, rfl⟩
    simp [coord_add, coord_smul, coord_basisVec]

/-- Explicit Haar measure integral on `UnitGroup 4` for any measurable set `E ⊆ UnitGroup 4` of
finite Haar measure. -/
theorem euclideanAlgebraHaar_four_real_apply {E : Set (UnitGroup 4)} (hE : MeasurableSet E)
    (hfin : euclideanAlgebraHaar 4 E ≠ ⊤) :
    (euclideanAlgebraHaar 4 E).toReal =
      ∫ u in Subtype.val '' E,
        ((coord 0 u ^ 2 - coord 2 u ^ 2 + 2 * coord 1 u * coord 3 u) ^ 2 +
          (coord 3 u ^ 2 - coord 1 u ^ 2 + 2 * coord 0 u * coord 2 u) ^ 2)⁻¹
        ∂MeasureTheory.volume := by
  rw [euclideanAlgebraHaar_real_apply hE hfin]
  refine MeasureTheory.setIntegral_congr_fun
    ((MeasurableEmbedding.subtype_coe (measurableSet_unitSet 4)).measurableSet_image.mpr hE)
    (fun u _ ↦ ?_)
  rw [det_varsigMatrix_four, abs_of_nonneg (by positivity)]

end FourDimensional

end EuclideanAlgebra

end Papers.arxiv_2107_04896
