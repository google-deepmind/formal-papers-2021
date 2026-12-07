module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Non-existence of
   measurable solutions of certain functional equations via probabilistic approaches",
   arXiv:2105.09804, https://arxiv.org/abs/2105.09804, DOI:
   https://doi.org/10.1007/s00010-021-00811-z. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.Floor

/-!
# Unit-Interval Measure-Preserving Maps and Functional-Equation Kernels

Formalization of the unit-interval measure-preserving examples (the doubling map and mod-`1`
rotations on `(0, 1)`) and the quotient-minimum and fractional-sum kernels from Kazuki Okamura,
*"Non-existence of measurable solutions of certain functional equations via probabilistic
approaches"* (`arXiv:2105.09804v1`).

## Main declarations

- `Papers.arxiv_2105_09804.volume_comap_Ioo_univ`,
  `Papers.arxiv_2105_09804.volume_comap_Ioc_univ`,
  `Papers.arxiv_2105_09804.volume_comap_Ico_univ`,
  `Papers.arxiv_2105_09804.map_coe_comap_Ioo`,
  `Papers.arxiv_2105_09804.map_coe_comap_Ioc`,
  `Papers.arxiv_2105_09804.map_coe_comap_Ico`:
  total mass and pushforward identities for Lebesgue measure pulled back to unit intervals.
- `Papers.arxiv_2105_09804.doublingUnit`, `Papers.arxiv_2105_09804.rotateUnit`:
  the doubling and mod-`1` rotation measure-preserving self-maps of `(0, 1)`.
- `Papers.arxiv_2105_09804.minDivIoc`, `Papers.arxiv_2105_09804.fractAddIco`:
  canonical `(0, 1]`- and `[0, 1)`-valued kernel operators on `(0, 1) × (0, 1)`.

## Source correspondence

- `compare-fe-submit-v2.tex` (`arXiv:2105.09804v1`):
  - Section 1, examples (lines 90–96): `Papers.arxiv_2105_09804.doublingUnit`,
    `Papers.arxiv_2105_09804.rotateUnit`,
    `Papers.arxiv_2105_09804.measurePreserving_doublingUnit`,
    `Papers.arxiv_2105_09804.measurePreserving_rotateUnit`.
  - Section 1, `` and `` (lines 81–106):
    `Papers.arxiv_2105_09804.minDivIoc`, `Papers.arxiv_2105_09804.fractAddIco`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_09804

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open TauCeti.Probability

section MeasuresAndMaps

/-- The Lebesgue measure pulled back to `(0, 1)` has total mass `1`. -/
theorem volume_comap_Ioo_univ :
    Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume univ = 1 := by
  rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo),
    image_univ, Subtype.range_coe, Real.volume_Ioo]
  norm_num

/-- The Lebesgue measure pulled back to `(0, 1]` has total mass `1`. -/
theorem volume_comap_Ioc_univ :
    Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume univ = 1 := by
  rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Ioc),
    image_univ, Subtype.range_coe, Real.volume_Ioc]
  norm_num

/-- The Lebesgue measure pulled back to `[0, 1)` has total mass `1`. -/
theorem volume_comap_Ico_univ :
    Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume univ = 1 := by
  rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Ico),
    image_univ, Subtype.range_coe, Real.volume_Ico]
  norm_num

/-- Pushing forward the pulled-back Lebesgue measure on `(0, 1)` along the subtype coercion
recovers the uniform probability measure on `[0, 1]`. -/
theorem map_coe_comap_Ioo :
    (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).map ((↑) : Ioo (0 : ℝ) 1 → ℝ) =
      uniformMeasure 0 1 := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioo).map_comap, Subtype.range_coe,
    uniformMeasure_eq_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  norm_num

/-- Pushing forward the pulled-back Lebesgue measure on `(0, 1]` along the subtype coercion
recovers the uniform probability measure on `[0, 1]`. -/
theorem map_coe_comap_Ioc :
    (Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume).map ((↑) : Ioc (0 : ℝ) 1 → ℝ) =
      uniformMeasure 0 1 := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioc).map_comap, Subtype.range_coe,
    uniformMeasure_eq_smul]
  norm_num

/-- Pushing forward the pulled-back Lebesgue measure on `[0, 1)` along the subtype coercion
recovers the uniform probability measure on `[0, 1]`. -/
theorem map_coe_comap_Ico :
    (Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume).map ((↑) : Ico (0 : ℝ) 1 → ℝ) =
      uniformMeasure 0 1 := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ico).map_comap, Subtype.range_coe,
    uniformMeasure_eq_smul, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  norm_num

/-- The piecewise doubling map on `(0, 1)`: `2x` on `(0, 1/2)`, `1/2` at `1/2`, and `2x - 1` on
`(1/2, 1)`. -/
noncomputable def doublingUnit (x : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  if hlt : (x : ℝ) < 1 / 2 then ⟨2 * (x : ℝ), by linarith [x.2.1], by linarith⟩
  else if heq : (x : ℝ) = 1 / 2 then ⟨1 / 2, by norm_num, by norm_num⟩
  else ⟨2 * (x : ℝ) - 1, by
    have hgt : 1 / 2 < (x : ℝ) := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    linarith, by linarith [x.2.2]⟩

/-- Explicit real-valued formula for the doubling map `doublingUnit`. -/
theorem doublingUnit_def (x : Ioo (0 : ℝ) 1) :
    (doublingUnit x : ℝ) =
      if (x : ℝ) < 1 / 2 then 2 * (x : ℝ)
      else if (x : ℝ) = 1 / 2 then 1 / 2 else 2 * (x : ℝ) - 1 := by
  dsimp [doublingUnit]
  split_ifs <;> rfl

/-- The doubling map `doublingUnit` is Borel measurable on `(0, 1)`. -/
@[fun_prop]
theorem measurable_doublingUnit : Measurable doublingUnit := by
  refine Measurable.subtype_mk ?_
  have hfun : (fun x : Ioo (0 : ℝ) 1 ↦ (doublingUnit x : ℝ)) =
      fun x : Ioo (0 : ℝ) 1 ↦ if (x : ℝ) < 1 / 2 then 2 * (x : ℝ)
        else if (x : ℝ) = 1 / 2 then 1 / 2 else 2 * (x : ℝ) - 1 := by
    ext x
    exact doublingUnit_def x
  change Measurable (fun x : Ioo (0 : ℝ) 1 ↦ (doublingUnit x : ℝ))
  rw [hfun]
  refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    (measurable_const.mul measurable_subtype_coe) ?_
  have hmeq : MeasurableSet {x : Ioo (0 : ℝ) 1 | (x : ℝ) = 1 / 2} :=
    measurable_subtype_coe (MeasurableSet.singleton (1 / 2))
  exact Measurable.ite hmeq measurable_const
    ((measurable_const.mul measurable_subtype_coe).sub measurable_const)

private theorem volume_inter_Ioo_doubling_preimage (z : ℝ) :
    volume ((fun x : ℝ ↦ if x < 1 / 2 then 2 * x else if x = 1 / 2 then 1 / 2 else 2 * x - 1) ⁻¹'
        Iic z ∩ Ioo 0 1) =
      uniformMeasure 0 1 (Iic z) := by
  let f : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 2 * x else if x = 1 / 2 then 1 / 2 else 2 * x - 1
  have h_Ioo : (Ioo (0 : ℝ) 1) =ᵐ[volume] (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1) := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · refine measure_mono_null (t := {(1 / 2 : ℝ)}) (fun x hx ↦ ?_) Real.volume_singleton
      by_contra hne
      rcases lt_trichotomy x (1 / 2) with h | h | h
      · exact hx.2 (Or.inl ⟨hx.1.1, h⟩)
      · exact hne h
      · exact hx.2 (Or.inr ⟨h, hx.1.2⟩)
    · refine measure_mono_null (t := ∅) (fun x hx ↦ ?_) measure_empty
      rcases hx.1 with h | h
      · exact hx.2 ⟨h.1, lt_trans h.2 (by norm_num)⟩
      · exact hx.2 ⟨lt_trans (by norm_num) h.1, h.2⟩
  have h_ae : f ⁻¹' Iic z ∩ Ioo 0 1 =ᵐ[volume] f ⁻¹' Iic z ∩ (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) :=
    MeasureTheory.ae_eq_set_inter .rfl h_Ioo
  rw [measure_congr h_ae, ← ofReal_cdf (uniformMeasure 0 1) z, cdf_uniformMeasure zero_lt_one z]
  rcases le_or_gt z 0 with hz0 | hz_pos
  · have hemp : f ⁻¹' Iic z ∩ (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_union, mem_Ioo, mem_empty_iff_false,
        iff_false, not_and]
      rintro hle (⟨hx0, hx2⟩ | ⟨hx2, hx1⟩)
      · have hfx : f x = 2 * x := by dsimp [f]; split_ifs <;> linarith
        linarith
      · have hfx : f x = 2 * x - 1 := by dsimp [f]; split_ifs <;> linarith
        linarith
    rw [hemp, measure_empty]
    simp [hz0]
  · have hnot0 : ¬ z ≤ 0 := not_le.mpr hz_pos
    rcases lt_or_ge z 1 with hz1 | hge1
    · have hnot1 : ¬ 1 ≤ z := not_le.mpr hz1
      simp only [hnot0, hnot1, ite_false, sub_zero, div_one]
      have hsplit : f ⁻¹' Iic z ∩ (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) =
          Ioc 0 (z / 2) ∪ Ioc (1 / 2) ((z + 1) / 2) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_union, mem_Ioo, mem_Ioc]
        constructor
        · rintro ⟨hle, ⟨hx0, hx2⟩ | ⟨hx2, hx1⟩⟩
          · have hfx : f x = 2 * x := by dsimp [f]; split_ifs <;> linarith
            exact Or.inl ⟨hx0, by linarith⟩
          · have hfx : f x = 2 * x - 1 := by dsimp [f]; split_ifs <;> linarith
            exact Or.inr ⟨hx2, by linarith⟩
        · rintro (⟨hx0, hxz⟩ | ⟨hx2, hxz⟩)
          · have hx2 : x < 1 / 2 := by linarith
            have hfx : f x = 2 * x := by dsimp [f]; split_ifs; rfl
            exact ⟨by linarith, Or.inl ⟨hx0, hx2⟩⟩
          · have hx1 : x < 1 := by linarith
            have hfx : f x = 2 * x - 1 := by dsimp [f]; split_ifs <;> linarith
            exact ⟨by linarith, Or.inr ⟨hx2, hx1⟩⟩
      have hdisj : Disjoint (Ioc (0 : ℝ) (z / 2)) (Ioc (1 / 2) ((z + 1) / 2)) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.2, hx2.1]
      rw [hsplit, measure_union hdisj measurableSet_Ioc, Real.volume_Ioc, Real.volume_Ioc,
        sub_zero, ← ENNReal.ofReal_add (by positivity) (by linarith)]
      congr 1
      ring
    · have hfull :
          f ⁻¹' Iic z ∩ (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) = Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1 := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_union, mem_Ioo,
          and_iff_right_iff_imp]
        rintro (⟨hx0, hx2⟩ | ⟨hx2, hx1⟩)
        · have hfx : f x = 2 * x := by dsimp [f]; split_ifs <;> linarith
          linarith
        · have hfx : f x = 2 * x - 1 := by dsimp [f]; split_ifs <;> linarith
          linarith
      have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2) 1) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.2, hx2.1]
      rw [hfull, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      simp [hnot0, hge1]

/-- The doubling map `doublingUnit` preserves the standard uniform probability measure on
`(0, 1)`. -/
theorem measurePreserving_doublingUnit :
    MeasurePreserving doublingUnit (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume) := by
  let μ₀ : Measure (Ioo (0 : ℝ) 1) := Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume
  refine ⟨measurable_doublingUnit, ?_⟩
  have hcoe : (μ₀.map doublingUnit).map ((↑) : Ioo (0 : ℝ) 1 → ℝ) = uniformMeasure 0 1 := by
    rw [Measure.map_map measurable_subtype_coe measurable_doublingUnit]
    have : IsFiniteMeasure (μ₀.map (Subtype.val ∘ doublingUnit)) :=
      ⟨by
        rw [Measure.map_apply (measurable_subtype_coe.comp measurable_doublingUnit)
          MeasurableSet.univ, preimage_univ, volume_comap_Ioo_univ]
        exact ENNReal.one_lt_top⟩
    refine Measure.ext_of_Iic _ _ fun z ↦ ?_
    let f : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 2 * x else if x = 1 / 2 then 1 / 2 else 2 * x - 1
    have hf_meas : Measurable f := by
      refine Measurable.ite measurableSet_Iio (measurable_const.mul measurable_id) ?_
      exact Measurable.ite (MeasurableSet.singleton _) measurable_const
        ((measurable_const.mul measurable_id).sub measurable_const)
    have hcomp : Subtype.val ∘ doublingUnit = f ∘ ((↑) : Ioo (0 : ℝ) 1 → ℝ) := by
      ext x
      exact doublingUnit_def x
    rw [hcomp, ← Measure.map_map hf_meas measurable_subtype_coe, map_coe_comap_Ioo,
      Measure.map_apply hf_meas measurableSet_Iic]
    conv_lhs =>
      rw [uniformMeasure_eq_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        show ENNReal.ofReal (1 - 0 : ℝ) = 1 by norm_num, inv_one, one_smul,
        Measure.restrict_apply' measurableSet_Ioo]
    exact volume_inter_Ioo_doubling_preimage z
  have hemb : MeasurableEmbedding ((↑) : Ioo (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  calc
    μ₀.map doublingUnit = ((μ₀.map doublingUnit).map ((↑) : Ioo (0 : ℝ) 1 → ℝ)).comap (↑) :=
      (hemb.comap_map _).symm
    _ = (uniformMeasure 0 1).comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) := by rw [hcoe]
    _ = μ₀ := by
      rw [← map_coe_comap_Ioo]
      exact hemb.comap_map _

/-- The mod-`1` rotation on `(0, 1)` by parameter `a ∈ (0, 1)`: `x + a` on `(0, 1 - a)`, `a` at
`1 - a`, and `x - 1 + a` on `(1 - a, 1)`. -/
noncomputable def rotateUnit {a : ℝ} (ha : a ∈ Ioo 0 1) (x : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  if hlt : (x : ℝ) < 1 - a then ⟨(x : ℝ) + a, by linarith [x.2.1, ha.1], by linarith⟩
  else if heq : (x : ℝ) = 1 - a then ⟨a, ha⟩
  else ⟨(x : ℝ) - 1 + a, by
    have hgt : 1 - a < (x : ℝ) := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    linarith, by linarith [x.2.2, ha.2]⟩

/-- Explicit real-valued formula for the mod-`1` rotation `rotateUnit ha`. -/
theorem rotateUnit_def {a : ℝ} (ha : a ∈ Ioo 0 1) (x : Ioo (0 : ℝ) 1) :
    (rotateUnit ha x : ℝ) =
      if (x : ℝ) < 1 - a then (x : ℝ) + a
      else if (x : ℝ) = 1 - a then a else (x : ℝ) - 1 + a := by
  dsimp [rotateUnit]
  split_ifs <;> rfl

/-- For every `a ∈ (0, 1)`, the mod-`1` rotation `rotateUnit ha` is Borel measurable on
`(0, 1)`. -/
@[fun_prop]
theorem measurable_rotateUnit {a : ℝ} (ha : a ∈ Ioo 0 1) : Measurable (rotateUnit ha) := by
  refine Measurable.subtype_mk ?_
  have hfun : (fun x : Ioo (0 : ℝ) 1 ↦ (rotateUnit ha x : ℝ)) =
      fun x : Ioo (0 : ℝ) 1 ↦ if (x : ℝ) < 1 - a then (x : ℝ) + a
        else if (x : ℝ) = 1 - a then a else (x : ℝ) - 1 + a := by
    ext x
    exact rotateUnit_def ha x
  change Measurable (fun x : Ioo (0 : ℝ) 1 ↦ (rotateUnit ha x : ℝ))
  rw [hfun]
  refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    (measurable_subtype_coe.add measurable_const) ?_
  have hmeq : MeasurableSet {x : Ioo (0 : ℝ) 1 | (x : ℝ) = 1 - a} :=
    measurable_subtype_coe (MeasurableSet.singleton (1 - a))
  exact Measurable.ite hmeq measurable_const
    ((measurable_subtype_coe.sub measurable_const).add measurable_const)

private theorem volume_inter_Ioo_rotate_preimage {a : ℝ} (ha : a ∈ Ioo 0 1) (z : ℝ) :
    volume ((fun x : ℝ ↦ if x < 1 - a then x + a else if x = 1 - a then a else x - 1 + a) ⁻¹'
        Iic z ∩ Ioo 0 1) =
      uniformMeasure 0 1 (Iic z) := by
  let f : ℝ → ℝ := fun x ↦ if x < 1 - a then x + a else if x = 1 - a then a else x - 1 + a
  have h_Ioo : (Ioo (0 : ℝ) 1) =ᵐ[volume] (Ioo (0 : ℝ) (1 - a) ∪ Ioo (1 - a) 1) := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · refine measure_mono_null (t := {1 - a}) (fun x hx ↦ ?_) Real.volume_singleton
      by_contra hne
      rcases lt_trichotomy x (1 - a) with h | h | h
      · exact hx.2 (Or.inl ⟨hx.1.1, h⟩)
      · exact hne h
      · exact hx.2 (Or.inr ⟨h, hx.1.2⟩)
    · refine measure_mono_null (t := ∅) (fun x hx ↦ ?_) measure_empty
      rcases hx.1 with h | h
      · exact hx.2 ⟨h.1, lt_trans h.2 (by linarith [ha.1])⟩
      · exact hx.2 ⟨lt_trans (by linarith [ha.2]) h.1, h.2⟩
  have h_ae : f ⁻¹' Iic z ∩ Ioo 0 1 =ᵐ[volume] f ⁻¹' Iic z ∩ (Ioo 0 (1 - a) ∪ Ioo (1 - a) 1) :=
    MeasureTheory.ae_eq_set_inter .rfl h_Ioo
  rw [measure_congr h_ae, ← ofReal_cdf (uniformMeasure 0 1) z, cdf_uniformMeasure zero_lt_one z]
  rcases le_or_gt z 0 with hz0 | hz_pos
  · have hemp : f ⁻¹' Iic z ∩ (Ioo 0 (1 - a) ∪ Ioo (1 - a) 1) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_union, mem_Ioo, mem_empty_iff_false,
        iff_false, not_and]
      rintro hle (⟨hx0, hx1a⟩ | ⟨hx1a, hx1⟩)
      · have hfx : f x = x + a := by dsimp [f]; split_ifs <;> linarith
        linarith [ha.1]
      · have hfx : f x = x - 1 + a := by dsimp [f]; split_ifs <;> linarith
        linarith
    rw [hemp, measure_empty]
    simp [hz0]
  · have hnot0 : ¬ z ≤ 0 := not_le.mpr hz_pos
    rcases lt_or_ge z 1 with hz1 | hge1
    · have hnot1 : ¬ 1 ≤ z := not_le.mpr hz1
      simp only [hnot0, hnot1, ite_false, sub_zero, div_one]
      rcases lt_trichotomy z a with hlt | rfl | hgt
      · have hsplit : f ⁻¹' Iic z ∩ (Ioo 0 (1 - a) ∪ Ioo (1 - a) 1) =
            Ioc (1 - a) (z + 1 - a) := by
          ext x
          simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_union, mem_Ioo, mem_Ioc]
          constructor
          · rintro ⟨hle, ⟨hx0, hx1a⟩ | ⟨hx1a, hx1⟩⟩
            · have hfx : f x = x + a := by dsimp [f]; split_ifs <;> linarith
              linarith
            · have hfx : f x = x - 1 + a := by dsimp [f]; split_ifs <;> linarith
              exact ⟨hx1a, by linarith⟩
          · rintro ⟨hx1a, hxz⟩
            have hx1 : x < 1 := by linarith
            have hfx : f x = x - 1 + a := by dsimp [f]; split_ifs <;> linarith
            exact ⟨by linarith, Or.inr ⟨hx1a, hx1⟩⟩
        rw [hsplit, Real.volume_Ioc]
        congr 1
        ring
      · have hsplit : f ⁻¹' Iic z ∩ (Ioo 0 (1 - z) ∪ Ioo (1 - z) 1) = Ioo (1 - z) 1 := by
          ext x
          simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_union, mem_Ioo]
          constructor
          · rintro ⟨hle, ⟨hx0, hx1z⟩ | ⟨hx1z, hx1⟩⟩
            · have hfx : f x = x + z := by dsimp [f]; split_ifs <;> linarith
              linarith
            · exact ⟨hx1z, hx1⟩
          · rintro ⟨hx1z, hx1⟩
            have hfx : f x = x - 1 + z := by dsimp [f]; split_ifs <;> linarith
            exact ⟨by linarith, Or.inr ⟨hx1z, hx1⟩⟩
        rw [hsplit, Real.volume_Ioo]
        congr 1
        ring
      · have hsplit : f ⁻¹' Iic z ∩ (Ioo 0 (1 - a) ∪ Ioo (1 - a) 1) =
            Ioc 0 (z - a) ∪ Ioo (1 - a) 1 := by
          ext x
          simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_union, mem_Ioo, mem_Ioc]
          constructor
          · rintro ⟨hle, ⟨hx0, hx1a⟩ | ⟨hx1a, hx1⟩⟩
            · have hfx : f x = x + a := by dsimp [f]; split_ifs <;> linarith
              exact Or.inl ⟨hx0, by linarith⟩
            · exact Or.inr ⟨hx1a, hx1⟩
          · rintro (⟨hx0, hxz⟩ | ⟨hx1a, hx1⟩)
            · have hx1a : x < 1 - a := by linarith
              have hfx : f x = x + a := by dsimp [f]; split_ifs; rfl
              exact ⟨by linarith, Or.inl ⟨hx0, hx1a⟩⟩
            · have hfx : f x = x - 1 + a := by dsimp [f]; split_ifs <;> linarith
              exact ⟨by linarith, Or.inr ⟨hx1a, hx1⟩⟩
        have hdisj : Disjoint (Ioc (0 : ℝ) (z - a)) (Ioo (1 - a) 1) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          linarith [hx1.2, hx2.1]
        rw [hsplit, measure_union hdisj measurableSet_Ioo, Real.volume_Ioc, Real.volume_Ioo,
          sub_zero, ← ENNReal.ofReal_add (by linarith) (by linarith [ha.1])]
        congr 1
        ring
    · have hfull :
          f ⁻¹' Iic z ∩ (Ioo 0 (1 - a) ∪ Ioo (1 - a) 1) = Ioo 0 (1 - a) ∪ Ioo (1 - a) 1 := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_union, mem_Ioo,
          and_iff_right_iff_imp]
        rintro (⟨hx0, hx1a⟩ | ⟨hx1a, hx1⟩)
        · have hfx : f x = x + a := by dsimp [f]; split_ifs <;> linarith
          linarith [ha.2]
        · have hfx : f x = x - 1 + a := by dsimp [f]; split_ifs <;> linarith
          linarith [ha.2]
      have hdisj : Disjoint (Ioo (0 : ℝ) (1 - a)) (Ioo (1 - a) 1) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.2, hx2.1]
      rw [hfull, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_add (by linarith [ha.2]) (by linarith [ha.1])]
      simp [hnot0, hge1]

/-- For every `a ∈ (0, 1)`, the mod-`1` rotation `rotateUnit ha` preserves the standard uniform
probability measure on `(0, 1)`. -/
theorem measurePreserving_rotateUnit {a : ℝ} (ha : a ∈ Ioo 0 1) :
    MeasurePreserving (rotateUnit ha) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume) := by
  let μ₀ : Measure (Ioo (0 : ℝ) 1) := Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume
  refine ⟨measurable_rotateUnit ha, ?_⟩
  have hcoe : (μ₀.map (rotateUnit ha)).map ((↑) : Ioo (0 : ℝ) 1 → ℝ) = uniformMeasure 0 1 := by
    rw [Measure.map_map measurable_subtype_coe (measurable_rotateUnit ha)]
    have : IsFiniteMeasure (μ₀.map (Subtype.val ∘ rotateUnit ha)) :=
      ⟨by
        rw [Measure.map_apply (measurable_subtype_coe.comp (measurable_rotateUnit ha))
          MeasurableSet.univ, preimage_univ, volume_comap_Ioo_univ]
        exact ENNReal.one_lt_top⟩
    refine Measure.ext_of_Iic _ _ fun z ↦ ?_
    let f : ℝ → ℝ := fun x ↦ if x < 1 - a then x + a else if x = 1 - a then a else x - 1 + a
    have hf_meas : Measurable f := by
      refine Measurable.ite measurableSet_Iio (measurable_id.add measurable_const) ?_
      exact Measurable.ite (MeasurableSet.singleton _) measurable_const
        ((measurable_id.sub measurable_const).add measurable_const)
    have hcomp : Subtype.val ∘ rotateUnit ha = f ∘ ((↑) : Ioo (0 : ℝ) 1 → ℝ) := by
      ext x
      exact rotateUnit_def ha x
    rw [hcomp, ← Measure.map_map hf_meas measurable_subtype_coe, map_coe_comap_Ioo,
      Measure.map_apply hf_meas measurableSet_Iic]
    conv_lhs =>
      rw [uniformMeasure_eq_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        show ENNReal.ofReal (1 - 0 : ℝ) = 1 by norm_num, inv_one, one_smul,
        Measure.restrict_apply' measurableSet_Ioo]
    exact volume_inter_Ioo_rotate_preimage ha z
  have hemb : MeasurableEmbedding ((↑) : Ioo (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  calc
    μ₀.map (rotateUnit ha) =
        ((μ₀.map (rotateUnit ha)).map ((↑) : Ioo (0 : ℝ) 1 → ℝ)).comap (↑) :=
      (hemb.comap_map _).symm
    _ = (uniformMeasure 0 1).comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) := by rw [hcoe]
    _ = μ₀ := by
      rw [← map_coe_comap_Ioo]
      exact hemb.comap_map _

end MeasuresAndMaps

section Kernels

/-- Quotient-minimum kernel `min (a / y) ((1 - a) / (1 - y))` mapping `(0, 1) × (0, 1)` into
`(0, 1]`. -/
noncomputable def minDivIoc (a y : Ioo (0 : ℝ) 1) : Ioc (0 : ℝ) 1 :=
  ⟨min ((a : ℝ) / (y : ℝ)) ((1 - (a : ℝ)) / (1 - (y : ℝ))), by
    refine ⟨lt_min (div_pos a.2.1 y.2.1) (div_pos (sub_pos.mpr a.2.2) (sub_pos.mpr y.2.2)), ?_⟩
    rcases le_or_gt (a : ℝ) (y : ℝ) with hay | hya
    · exact (min_le_left _ _).trans ((div_le_one y.2.1).mpr hay)
    · exact (min_le_right _ _).trans
        ((div_le_one (sub_pos.mpr y.2.2)).mpr (sub_le_sub_left hya.le 1))⟩

/-- Definitional unfolding of the quotient-minimum kernel `minDivIoc`. -/
theorem minDivIoc_def (a y : Ioo (0 : ℝ) 1) :
    minDivIoc a y =
      ⟨min ((a : ℝ) / (y : ℝ)) ((1 - (a : ℝ)) / (1 - (y : ℝ))), by
        refine ⟨lt_min (div_pos a.2.1 y.2.1) (div_pos (sub_pos.mpr a.2.2) (sub_pos.mpr y.2.2)), ?_⟩
        rcases le_or_gt (a : ℝ) (y : ℝ) with hay | hya
        · exact (min_le_left _ _).trans ((div_le_one y.2.1).mpr hay)
        · exact (min_le_right _ _).trans
            ((div_le_one (sub_pos.mpr y.2.2)).mpr (sub_le_sub_left hya.le 1))⟩ := by
  rw [minDivIoc]

/-- Coercion to `ℝ` of the quotient-minimum kernel `minDivIoc`. -/
@[simp, grind =]
theorem minDivIoc_val (a y : Ioo (0 : ℝ) 1) :
    (minDivIoc a y : ℝ) = min ((a : ℝ) / (y : ℝ)) ((1 - (a : ℝ)) / (1 - (y : ℝ))) := by
  rw [minDivIoc_def]

/-- The quotient-minimum kernel `minDivIoc` is jointly Borel measurable on `(0, 1) × (0, 1)`. -/
@[fun_prop]
theorem measurable_minDivIoc :
    Measurable (fun p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1 ↦ minDivIoc p.1 p.2) := by
  refine Measurable.subtype_mk ?_
  change Measurable (fun p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1 ↦ (minDivIoc p.1 p.2 : ℝ))
  have hfun : (fun p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1 ↦ (minDivIoc p.1 p.2 : ℝ)) =
      fun p ↦ min ((p.1 : ℝ) / (p.2 : ℝ)) ((1 - (p.1 : ℝ)) / (1 - (p.2 : ℝ))) := by
    ext p
    exact minDivIoc_val p.1 p.2
  rw [hfun]
  exact ((measurable_subtype_coe.comp measurable_fst).div
      (measurable_subtype_coe.comp measurable_snd)).min
    (((measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).div
      (measurable_const.sub (measurable_subtype_coe.comp measurable_snd))))

/-- Fractional-part sum kernel `Int.fract (a + y)` mapping `(0, 1) × (0, 1)` into `[0, 1)`. -/
noncomputable def fractAddIco (a y : Ioo (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨Int.fract ((a : ℝ) + (y : ℝ)), Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Definitional unfolding of the fractional-part sum kernel `fractAddIco`. -/
theorem fractAddIco_def (a y : Ioo (0 : ℝ) 1) :
    fractAddIco a y = ⟨Int.fract ((a : ℝ) + (y : ℝ)), Int.fract_nonneg _, Int.fract_lt_one _⟩ := by
  rw [fractAddIco]

/-- Coercion to `ℝ` of the fractional-part sum kernel `fractAddIco`. -/
@[simp, grind =]
theorem fractAddIco_val (a y : Ioo (0 : ℝ) 1) :
    (fractAddIco a y : ℝ) = Int.fract ((a : ℝ) + (y : ℝ)) := by
  rw [fractAddIco_def]

/-- The fractional-part sum kernel `fractAddIco` is jointly Borel measurable on
`(0, 1) × (0, 1)`. -/
@[fun_prop]
theorem measurable_fractAddIco :
    Measurable (fun p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1 ↦ fractAddIco p.1 p.2) := by
  refine Measurable.subtype_mk ?_
  change Measurable (fun p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1 ↦ (fractAddIco p.1 p.2 : ℝ))
  have hfun : (fun p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1 ↦ (fractAddIco p.1 p.2 : ℝ)) =
      fun p ↦ Int.fract ((p.1 : ℝ) + (p.2 : ℝ)) := by
    ext p
    exact fractAddIco_val p.1 p.2
  rw [hfun]
  fun_prop

end Kernels

end Papers.arxiv_2105_09804
