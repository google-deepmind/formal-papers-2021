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

public import PaperLib.SetTheory.Descriptive.VitaliSet
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

/-!
# Cantor Right Inverse and Non-Measurable Pullbacks

Formalization of Remark 3.1(i) (`compare-fe-submit-v2.tex`, Section 3) of Kazuki Okamura,
*"Non-existence of measurable solutions of certain functional equations via probabilistic
approaches"* (`arXiv:2105.09804v1`): while composing a real-valued random variable `X` with a
Borel measurable function `g : ℝ → ℝ` always yields a Borel measurable random variable `g ∘ X`,
composing the right inverse `X(w) = inf {y ∈ [0, 1] : φ(y) = w}` of the Cantor function `φ` with
a Lebesgue-measurable (even null-set-supported) indicator `f = 1_{X(A)}` for a Lebesgue
non-measurable set `A ⊆ [0, 1]` can fail to be Lebesgue measurable on
`([0, 1], \overline{\mathcal{B}([0, 1])}, \ell)`, even though `f` agrees almost everywhere with the
Borel locally integrable function `g = 0`.

## Main declarations

- `Papers.arxiv_2105_09804.cantorRightInv`: the right inverse
  `w ↦ inf {y ∈ [0, 1] | φ(y) = w}` of the Cantor function `TauCeti.cantorFunction`.
- `Papers.arxiv_2105_09804.cantorRightInv_mem_cantorSet`,
  `Papers.arxiv_2105_09804.strictMonoOn_cantorRightInv`,
  `Papers.arxiv_2105_09804.measurable_cantorRightInv`: range in `cantorSet`, strict
  monotonicity on `[0, 1]`, and Borel measurability.
- `Papers.arxiv_2105_09804.isProbabilityMeasure_comap_Icc`: unit-interval Lebesgue probability
  measure on `Icc (0 : ℝ) 1`.
- `Papers.arxiv_2105_09804.nullMeasurable_indicator_cantorRightInv_image`,
  `Papers.arxiv_2105_09804.not_nullMeasurable_indicator_comp_cantorRightInv`: general indicator
  construction for any non-null-measurable subset `A ⊆ [0, 1]`.
- `Papers.arxiv_2105_09804.cantorCounterexampleFun`,
  `Papers.arxiv_2105_09804.nullMeasurable_cantorCounterexampleFun`,
  `Papers.arxiv_2105_09804.cantorCounterexampleFun_ae_eq_zero`,
  `Papers.arxiv_2105_09804.integrable_cantorCounterexampleFun`,
  `Papers.arxiv_2105_09804.locallyIntegrable_cantorCounterexampleFun`,
  `Papers.arxiv_2105_09804.not_nullMeasurable_cantorCounterexampleFun_comp`,
  `Papers.arxiv_2105_09804.not_measurable_completion_cantorCounterexampleFun_comp`,
  `Papers.arxiv_2105_09804.measurable_comp_cantorRightInv_of_measurable`,
  `Papers.arxiv_2105_09804.joint_nonvacuity_cantorCounterexample`: explicit instantiation using
  `Descriptive.vitaliSetIco` and the contrast between Borel and Lebesgue composition.
- `Papers.arxiv_2105_09804.exists_measurable_ae_eq_of_nullMeasurable_real`,
  `Papers.arxiv_2105_09804.locallyIntegrable_of_ae_eq_measurable`: every Lebesgue-measurable
  function `f : ℝ → ℝ` agrees almost everywhere with a Borel measurable `g : ℝ → ℝ`, and local
  integrability transfers from `g` to `f`.

## Source correspondence

- `compare-fe-submit-v2.tex` (`arXiv:2105.09804v1`):
  - Section 3, Remark 3.1(i) (lines 254–267):
    `Papers.arxiv_2105_09804.cantorRightInv`,
    `Papers.arxiv_2105_09804.cantorRightInv_mem_cantorSet`,
    `Papers.arxiv_2105_09804.measurable_cantorRightInv`,
    `Papers.arxiv_2105_09804.nullMeasurable_indicator_cantorRightInv_image`,
    `Papers.arxiv_2105_09804.not_nullMeasurable_indicator_comp_cantorRightInv`,
    `Papers.arxiv_2105_09804.cantorCounterexampleFun`,
    `Papers.arxiv_2105_09804.cantorCounterexampleFun_ae_eq_zero`,
    `Papers.arxiv_2105_09804.locallyIntegrable_cantorCounterexampleFun`,
    `Papers.arxiv_2105_09804.not_measurable_completion_cantorCounterexampleFun_comp`,
    `Papers.arxiv_2105_09804.measurable_comp_cantorRightInv_of_measurable`,
    `Papers.arxiv_2105_09804.exists_measurable_ae_eq_of_nullMeasurable_real`,
    `Papers.arxiv_2105_09804.locallyIntegrable_of_ae_eq_measurable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_09804

open MeasureTheory Set
open TauCeti

section CantorRightInverse

/-- Right inverse `w ↦ inf {y ∈ [0, 1] | φ(y) = w}` of the Cantor function `TauCeti.cantorFunction`
on `[0, 1]`. -/
noncomputable def cantorRightInv (w : ℝ) : ℝ :=
  sInf {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ cantorFunction y = w}

lemma cantorRightInv_def (w : ℝ) :
    cantorRightInv w = sInf {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ cantorFunction y = w} := by
  rw [cantorRightInv]

private theorem fiber_cantorFunction_nonempty {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ cantorFunction y = w}.Nonempty := by
  have himg : w ∈ cantorFunction '' cantorSet := image_cantorFunction_cantorSet ▸ hw
  obtain ⟨y, hyC, rfl⟩ := himg
  exact ⟨y, cantorSet_subset_unitInterval hyC, rfl⟩

private theorem fiber_cantorFunction_isClosed (w : ℝ) :
    IsClosed {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ cantorFunction y = w} :=
  isClosed_Icc.inter (isClosed_singleton.preimage continuous_cantorFunction)

private theorem fiber_cantorFunction_bddBelow (w : ℝ) :
    BddBelow {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ cantorFunction y = w} :=
  ⟨0, fun _ hy ↦ hy.1.1⟩

/-- For `w ∈ [0, 1]`, `cantorRightInv w` belongs to `[0, 1]`. -/
theorem cantorRightInv_mem_Icc {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    cantorRightInv w ∈ Icc (0 : ℝ) 1 :=
  ((fiber_cantorFunction_isClosed w).csInf_mem
    (fiber_cantorFunction_nonempty hw) (fiber_cantorFunction_bddBelow w)).1

/-- For `w ∈ [0, 1]`, `cantorRightInv` is a genuine right inverse of `TauCeti.cantorFunction`. -/
@[simp]
theorem cantorFunction_cantorRightInv {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    cantorFunction (cantorRightInv w) = w :=
  ((fiber_cantorFunction_isClosed w).csInf_mem
    (fiber_cantorFunction_nonempty hw) (fiber_cantorFunction_bddBelow w)).2

@[simp]
theorem cantorRightInv_zero : cantorRightInv 0 = 0 :=
  le_antisymm
    (csInf_le (fiber_cantorFunction_bddBelow 0) ⟨⟨le_rfl, zero_le_one⟩, cantorFunction_zero⟩)
    (cantorRightInv_mem_Icc ⟨le_rfl, zero_le_one⟩).1

/-- For every `w ∈ [0, 1]`, `cantorRightInv w` lies in the ternary Cantor set `cantorSet`. -/
theorem cantorRightInv_mem_cantorSet {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    cantorRightInv w ∈ cantorSet := by
  by_contra hx
  have hx_Icc : cantorRightInv w ∈ Icc (0 : ℝ) 1 := cantorRightInv_mem_Icc hw
  have hx_eq : cantorFunction (cantorRightInv w) = w := cantorFunction_cantorRightInv hw
  have hx0 : cantorRightInv w ≠ 0 := fun h0 ↦ hx (h0 ▸ zero_mem_cantorSet)
  have hx_pos : 0 < cantorRightInv w := lt_of_le_of_ne hx_Icc.1 hx0.symm
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff.mp (cantorFunction_eventuallyEq_of_notMem hx)
  let x' : ℝ := max (cantorRightInv w / 2) (cantorRightInv w - r / 2)
  have hx'_pos : 0 < x' := lt_of_lt_of_le (half_pos hx_pos) (le_max_left _ _)
  have hx'_lt : x' < cantorRightInv w := max_lt (half_lt_self hx_pos) (by linarith)
  have hx'_Icc : x' ∈ Icc (0 : ℝ) 1 := ⟨hx'_pos.le, hx'_lt.le.trans hx_Icc.2⟩
  have hx'_dist : dist x' (cantorRightInv w) < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx'_lt)]
    have hlo : cantorRightInv w - r / 2 ≤ x' := le_max_right _ _
    linarith
  have hx'_eq : cantorFunction x' = w := (hball hx'_dist).trans hx_eq
  have hle := csInf_le (fiber_cantorFunction_bddBelow w) ⟨hx'_Icc, hx'_eq⟩
  exact not_le_of_gt hx'_lt hle

/-- `cantorRightInv` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_cantorRightInv : StrictMonoOn cantorRightInv (Icc (0 : ℝ) 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  by_contra hnot
  have hle : cantorRightInv w₂ ≤ cantorRightInv w₁ := not_lt.mp hnot
  have hmono := monotone_cantorFunction hle
  rw [cantorFunction_cantorRightInv hw₁, cantorFunction_cantorRightInv hw₂] at hmono
  exact not_le_of_gt hlt hmono

/-- `cantorRightInv` is injective on `[0, 1]`. -/
theorem injOn_cantorRightInv : InjOn cantorRightInv (Icc (0 : ℝ) 1) :=
  strictMonoOn_cantorRightInv.injOn

/-- Outside `[0, 1]`, the defining fiber of `cantorRightInv` is empty so `cantorRightInv w = 0`. -/
theorem cantorRightInv_eq_zero_of_notMem {w : ℝ} (hw : w ∉ Icc (0 : ℝ) 1) :
    cantorRightInv w = 0 := by
  have hemp : {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ cantorFunction y = w} = ∅ := by
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro _ rfl
    exact hw ⟨cantorFunction_nonneg y, cantorFunction_le_one y⟩
  rw [cantorRightInv_def, hemp, Real.sInf_empty]

/-- `cantorRightInv` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_cantorRightInv : Measurable cantorRightInv := by
  let g : Icc (0 : ℝ) 1 → ℝ := fun w ↦ cantorRightInv (w : ℝ)
  have hg_mono : Monotone g :=
    fun w₁ w₂ hle ↦ strictMonoOn_cantorRightInv.monotoneOn w₁.2 w₂.2 hle
  have hg_meas : Measurable g := hg_mono.measurable
  have hemb : MeasurableEmbedding ((↑) : Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  intro U hU
  classical
  have hpre : cantorRightInv ⁻¹' U =
      ((↑) '' (g ⁻¹' U)) ∪ (if (0 : ℝ) ∈ U then (Icc (0 : ℝ) 1)ᶜ else ∅) := by
    ext w
    by_cases hw : w ∈ Icc (0 : ℝ) 1
    · refine ⟨fun h ↦ Or.inl ⟨⟨w, hw⟩, h, rfl⟩, ?_⟩
      rintro (⟨⟨a, _⟩, haU, rfl⟩ | hcomp)
      · exact haU
      · split_ifs at hcomp with h0
        · exact (hcomp hw).elim
        · exact hcomp.elim
    · have hw0 : cantorRightInv w = 0 := cantorRightInv_eq_zero_of_notMem hw
      rw [mem_preimage, hw0]
      by_cases h0 : (0 : ℝ) ∈ U
      · refine ⟨fun _ ↦ Or.inr ?_, fun _ ↦ h0⟩
        simp [h0, hw]
      · refine ⟨fun h ↦ (h0 h).elim, ?_⟩
        rintro (⟨⟨a, ha⟩, -, rfl⟩ | hcomp)
        · exact (hw ha).elim
        · simp [h0] at hcomp
  rw [hpre]
  refine (hemb.measurableSet_image.mpr (hg_meas hU)).union ?_
  split_ifs <;> [exact measurableSet_Icc.compl; exact MeasurableSet.empty]

/-- For every `A ⊆ [0, 1]`, the image `cantorRightInv '' A` lies inside `cantorSet`. -/
theorem cantorRightInv_image_subset_cantorSet {A : Set ℝ} (hA : A ⊆ Icc (0 : ℝ) 1) :
    cantorRightInv '' A ⊆ cantorSet := by
  rintro _ ⟨w, hw, rfl⟩
  exact cantorRightInv_mem_cantorSet (hA hw)

/-- For every `A ⊆ [0, 1]`, `cantorRightInv '' A` has Lebesgue measure zero. -/
theorem volume_cantorRightInv_image_eq_zero {A : Set ℝ} (hA : A ⊆ Icc (0 : ℝ) 1) :
    volume (cantorRightInv '' A) = 0 :=
  measure_mono_null (cantorRightInv_image_subset_cantorSet hA) volume_cantorSet

end CantorRightInverse

section CompletionCounterexample

/-- The unit-interval restriction `Measure.comap ((↑) : Icc (0 : ℝ) 1 → ℝ) volume` of Lebesgue
measure is a probability measure on `[0, 1]`. -/
theorem isProbabilityMeasure_comap_Icc :
    IsProbabilityMeasure (Measure.comap ((↑) : Icc (0 : ℝ) 1 → ℝ) volume) := by
  refine ⟨?_⟩
  rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc),
    image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

private theorem not_nullMeasurableSet_preimage_Icc_of_subset {A : Set ℝ} (hA : A ⊆ Icc (0 : ℝ) 1)
    (hAnull : ¬ NullMeasurableSet A volume) :
    ¬ NullMeasurableSet (((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' A)
      (Measure.comap ((↑) : Icc (0 : ℝ) 1 → ℝ) volume) := by
  intro hnm
  let μIcc : Measure (Icc (0 : ℝ) 1) := Measure.comap ((↑) : Icc (0 : ℝ) 1 → ℝ) volume
  let A_Icc : Set (Icc (0 : ℝ) 1) := ((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' A
  have hemb : MeasurableEmbedding ((↑) : Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  obtain ⟨a, ha_sub, ha_m, ha_ae⟩ :=
    (hnm : NullMeasurableSet A_Icc μIcc).exists_measurable_subset_ae_eq
  obtain ⟨b, hb_sup, hb_m, hb_ae⟩ :=
    (hnm : NullMeasurableSet A_Icc μIcc).exists_measurable_superset_ae_eq
  have hnull_Icc : μIcc (b \ a) = 0 :=
    ae_eq_empty.mp ((hb_ae.diff ha_ae).trans (by simp))
  have hnull_vol : volume ((↑) '' (b \ a) : Set ℝ) = 0 := by
    rwa [← hemb.comap_apply]
  have hdiff_sub : A \ ((↑) '' a : Set ℝ) ⊆ ((↑) '' (b \ a) : Set ℝ) := by
    rintro x ⟨hxA, hxa⟩
    have hx_Icc : x ∈ Icc (0 : ℝ) 1 := hA hxA
    have hx_b : (⟨x, hx_Icc⟩ : Icc (0 : ℝ) 1) ∈ b := hb_sup hxA
    have hx_not_a : (⟨x, hx_Icc⟩ : Icc (0 : ℝ) 1) ∉ a :=
      fun h ↦ hxa ⟨⟨x, hx_Icc⟩, h, rfl⟩
    exact ⟨⟨x, hx_Icc⟩, ⟨hx_b, hx_not_a⟩, rfl⟩
  have hsub_a : ((↑) '' a : Set ℝ) ⊆ A := by
    rintro _ ⟨w, hw, rfl⟩
    exact ha_sub hw
  have ha_real_m : MeasurableSet ((↑) '' a : Set ℝ) := hemb.measurableSet_image.mpr ha_m
  have hvol_diff : volume (A \ ((↑) '' a : Set ℝ)) = 0 :=
    measure_mono_null hdiff_sub hnull_vol
  have ha_ae_real : A =ᵐ[volume] ((↑) '' a : Set ℝ) :=
    ae_eq_set.2 ⟨hvol_diff, measure_mono_null (fun x ⟨h1, h2⟩ ↦ h2 (hsub_a h1)) measure_empty⟩
  exact hAnull ⟨(↑) '' a, ha_real_m, ha_ae_real⟩

/-- For any subset `A ⊆ [0, 1]` (even non-measurable), the indicator function of
`cantorRightInv '' A` is Lebesgue null-measurable on `ℝ`. -/
theorem nullMeasurable_indicator_cantorRightInv_image {A : Set ℝ} (hA : A ⊆ Icc (0 : ℝ) 1) :
    NullMeasurable ((cantorRightInv '' A).indicator (fun _ ↦ (1 : ℝ))) volume := by
  have hnull : NullMeasurableSet (cantorRightInv '' A) volume :=
    NullMeasurableSet.of_null (volume_cantorRightInv_image_eq_zero hA)
  classical
  intro U hU
  by_cases h1 : (1 : ℝ) ∈ U <;> by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : (cantorRightInv '' A).indicator (fun _ ↦ (1 : ℝ)) ⁻¹' U = univ := by
      ext x
      by_cases hx : x ∈ cantorRightInv '' A <;> simp [hx, h1, h0]
    rw [hpre]
    exact nullMeasurableSet_univ
  · have hpre : (cantorRightInv '' A).indicator (fun _ ↦ (1 : ℝ)) ⁻¹' U =
        cantorRightInv '' A := by
      ext x
      by_cases hx : x ∈ cantorRightInv '' A <;> simp [hx, h1, h0]
    rw [hpre]
    exact hnull
  · have hpre : (cantorRightInv '' A).indicator (fun _ ↦ (1 : ℝ)) ⁻¹' U =
        (cantorRightInv '' A)ᶜ := by
      ext x
      by_cases hx : x ∈ cantorRightInv '' A <;> simp [hx, h1, h0]
    rw [hpre]
    exact hnull.compl
  · have hpre : (cantorRightInv '' A).indicator (fun _ ↦ (1 : ℝ)) ⁻¹' U = ∅ := by
      ext x
      by_cases hx : x ∈ cantorRightInv '' A <;> simp [hx, h1, h0]
    rw [hpre]
    exact nullMeasurableSet_empty

/-- For any subset `A ⊆ [0, 1]` that is not Lebesgue null-measurable, pulling back
`1_{cantorRightInv '' A}` along `cantorRightInv : [0, 1] → ℝ` fails to be Lebesgue
null-measurable on `[0, 1]`. -/
theorem not_nullMeasurable_indicator_comp_cantorRightInv {A : Set ℝ} (hA : A ⊆ Icc (0 : ℝ) 1)
    (hAnull : ¬ NullMeasurableSet A volume) :
    ¬ NullMeasurable
      (fun w : Icc (0 : ℝ) 1 ↦
        (cantorRightInv '' A).indicator (fun _ ↦ (1 : ℝ)) (cantorRightInv w))
      (Measure.comap ((↑) : Icc (0 : ℝ) 1 → ℝ) volume) := by
  intro hnm
  have hpre :
      (fun w : Icc (0 : ℝ) 1 ↦
        (cantorRightInv '' A).indicator (fun _ ↦ (1 : ℝ)) (cantorRightInv w)) ⁻¹' {1} =
        ((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' A := by
    ext w
    rw [mem_preimage, mem_singleton_iff]
    constructor
    · intro hind
      by_cases hmem : cantorRightInv (w : ℝ) ∈ cantorRightInv '' A
      · rcases hmem with ⟨a, ha, heq⟩
        rw [mem_preimage]
        rwa [← injOn_cantorRightInv (hA ha) w.2 heq]
      · simp [indicator_of_notMem hmem] at hind
    · intro hw
      have hmem : cantorRightInv (w : ℝ) ∈ cantorRightInv '' A := ⟨(w : ℝ), hw, rfl⟩
      simp [indicator_of_mem hmem]
  have hset : NullMeasurableSet (((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' A)
      (Measure.comap ((↑) : Icc (0 : ℝ) 1 → ℝ) volume) := by
    rw [← hpre]
    exact hnm (MeasurableSet.singleton 1)
  exact not_nullMeasurableSet_preimage_Icc_of_subset hA hAnull hset

/-- Explicit indicator function `(cantorRightInv '' Descriptive.vitaliSetIco).indicator (fun _ ↦ 1)`
supported on the Cantor-right-inverse image of a Vitali set. -/
noncomputable def cantorCounterexampleFun : ℝ → ℝ :=
  (cantorRightInv '' Descriptive.vitaliSetIco).indicator (fun _ ↦ 1)

lemma cantorCounterexampleFun_def :
    cantorCounterexampleFun =
      (cantorRightInv '' Descriptive.vitaliSetIco).indicator (fun _ ↦ 1) := by
  rw [cantorCounterexampleFun]

@[simp]
theorem cantorCounterexampleFun_apply (x : ℝ) :
    cantorCounterexampleFun x =
      (cantorRightInv '' Descriptive.vitaliSetIco).indicator (fun _ ↦ 1) x := by
  rw [cantorCounterexampleFun]

private theorem vitaliSetIco_subset_Icc : Descriptive.vitaliSetIco ⊆ Icc (0 : ℝ) 1 :=
  Descriptive.vitaliSetIco_subset_Ico.trans Ico_subset_Icc_self

/-- `cantorCounterexampleFun` is Lebesgue null-measurable on `ℝ`. -/
theorem nullMeasurable_cantorCounterexampleFun : NullMeasurable cantorCounterexampleFun volume :=
  nullMeasurable_indicator_cantorRightInv_image vitaliSetIco_subset_Icc

/-- Viewed on `NullMeasurableSpace ℝ volume`, `cantorCounterexampleFun` is measurable. -/
theorem measurable_completion_cantorCounterexampleFun :
    @Measurable (NullMeasurableSpace ℝ volume) ℝ _ _ cantorCounterexampleFun :=
  nullMeasurable_cantorCounterexampleFun.measurable'

/-- `cantorCounterexampleFun` agrees almost everywhere with the Borel function `0 : ℝ → ℝ`. -/
theorem cantorCounterexampleFun_ae_eq_zero :
    cantorCounterexampleFun =ᵐ[volume] fun _ : ℝ ↦ (0 : ℝ) := by
  have hnull : volume (cantorRightInv '' Descriptive.vitaliSetIco) = 0 :=
    volume_cantorRightInv_image_eq_zero vitaliSetIco_subset_Icc
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
  simp [hx]

/-- `cantorCounterexampleFun` is Lebesgue integrable on `ℝ`. -/
theorem integrable_cantorCounterexampleFun : Integrable cantorCounterexampleFun volume :=
  (integrable_zero ℝ ℝ volume).congr cantorCounterexampleFun_ae_eq_zero.symm

/-- `cantorCounterexampleFun` is locally integrable on `ℝ`, since almost-everywhere equivalence to
a Borel measurable function preserves local integrability. -/
theorem locallyIntegrable_cantorCounterexampleFun :
    LocallyIntegrable cantorCounterexampleFun volume :=
  integrable_cantorCounterexampleFun.locallyIntegrable

/-- The composition `w ↦ cantorCounterexampleFun (cantorRightInv w)` on `[0, 1]` is not Lebesgue
null-measurable. -/
theorem not_nullMeasurable_cantorCounterexampleFun_comp :
    ¬ NullMeasurable (fun w : Icc (0 : ℝ) 1 ↦ cantorCounterexampleFun (cantorRightInv w))
      (Measure.comap ((↑) : Icc (0 : ℝ) 1 → ℝ) volume) :=
  not_nullMeasurable_indicator_comp_cantorRightInv vitaliSetIco_subset_Icc
    Descriptive.isVitaliSet_vitaliSetIco.not_nullMeasurableSet

/-- On `([0, 1], \overline{\mathcal{B}([0, 1])}, \ell)`, `cantorCounterexampleFun ∘ cantorRightInv`
is not measurable. -/
theorem not_measurable_completion_cantorCounterexampleFun_comp :
    ¬ @Measurable
      (NullMeasurableSpace (Icc (0 : ℝ) 1) (Measure.comap ((↑) : Icc (0 : ℝ) 1 → ℝ) volume))
      ℝ _ _ (fun w : Icc (0 : ℝ) 1 ↦ cantorCounterexampleFun (cantorRightInv w)) :=
  not_nullMeasurable_cantorCounterexampleFun_comp

/-- In contrast, composing `cantorRightInv` on `[0, 1]` with any Borel measurable function
`g : ℝ → ℝ` produces a Borel measurable function. -/
theorem measurable_comp_cantorRightInv_of_measurable {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun w : Icc (0 : ℝ) 1 ↦ g (cantorRightInv w)) :=
  hg.comp (measurable_cantorRightInv.comp measurable_subtype_coe)

/-- On the completion space `([0, 1], \overline{\mathcal{B}([0, 1])}, \ell)`, composing
`cantorRightInv` with any Borel measurable `g : ℝ → ℝ` remains measurable. -/
theorem measurable_completion_comp_cantorRightInv_of_measurable {g : ℝ → ℝ} (hg : Measurable g) :
    @Measurable
      (NullMeasurableSpace (Icc (0 : ℝ) 1) (Measure.comap ((↑) : Icc (0 : ℝ) 1 → ℝ) volume))
      ℝ _ _ (fun w : Icc (0 : ℝ) 1 ↦ g (cantorRightInv w)) :=
  (measurable_comp_cantorRightInv_of_measurable hg).nullMeasurable.measurable'

/-- Every Lebesgue-measurable function `f : ℝ → ℝ` agrees almost everywhere with a Borel
measurable function `g : ℝ → ℝ`. -/
theorem exists_measurable_ae_eq_of_nullMeasurable_real {f : ℝ → ℝ}
    (hf : NullMeasurable f volume) :
    ∃ g : ℝ → ℝ, Measurable g ∧ f =ᵐ[volume] g :=
  ⟨hf.aemeasurable.mk f, hf.aemeasurable.measurable_mk, hf.aemeasurable.ae_eq_mk⟩

/-- If `f : ℝ → ℝ` agrees almost everywhere with a locally integrable function `g : ℝ → ℝ`, then
`f` is also locally integrable. -/
theorem locallyIntegrable_of_ae_eq_measurable {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g)
    (hg : LocallyIntegrable g volume) :
    LocallyIntegrable f volume :=
  hg.congr hfg.symm

/-- Joint witness packaging a Borel measurable right inverse `X` of `TauCeti.cantorFunction` on
`[0, 1]`, a Lebesgue-measurable function `f` agreeing almost everywhere with a Borel locally
integrable `g`, `LocallyIntegrable f volume`, and non-measurability of `f ∘ X` on completed
`[0, 1]`. -/
theorem joint_nonvacuity_cantorCounterexample :
    ∃ (X : Icc (0 : ℝ) 1 → ℝ) (f g : ℝ → ℝ),
      Measurable X ∧
      (∀ w : Icc (0 : ℝ) 1, cantorFunction (X w) = w) ∧
      NullMeasurable f volume ∧
      Measurable g ∧
      f =ᵐ[volume] g ∧
      LocallyIntegrable g volume ∧
      LocallyIntegrable f volume ∧
      ¬ NullMeasurable (fun w : Icc (0 : ℝ) 1 ↦ f (X w))
        (Measure.comap ((↑) : Icc (0 : ℝ) 1 → ℝ) volume) :=
  ⟨fun w ↦ cantorRightInv w, cantorCounterexampleFun, fun _ ↦ 0,
    measurable_cantorRightInv.comp measurable_subtype_coe,
    fun w ↦ cantorFunction_cantorRightInv w.2,
    nullMeasurable_cantorCounterexampleFun, measurable_const,
    cantorCounterexampleFun_ae_eq_zero, locallyIntegrable_zero,
    locallyIntegrable_cantorCounterexampleFun, not_nullMeasurable_cantorCounterexampleFun_comp⟩

end CompletionCounterexample

end Papers.arxiv_2105_09804
