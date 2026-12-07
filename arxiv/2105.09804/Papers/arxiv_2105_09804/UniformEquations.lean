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

public import PaperLib.Probability.Distributions.DiracCharacterization
public import PaperLib.Probability.Distributions.UniformTransform
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Papers.arxiv_2105_09804.UniformMaps

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Functional Equations Associated with Characterizations of Uniform Distributions

Formalization of Theorems 1.1 and 1.2, Lemma 2.1 (``), and the Lebesgue-completed
extension in Remark 3.1(ii) of Kazuki Okamura, *"Non-existence of measurable solutions of certain
functional equations via probabilistic approaches"* (`arXiv:2105.09804v1`), building on the
unit-interval measure-preserving examples and kernels from `Papers.arxiv_2105_09804.UniformMaps`
and the Dirac characterization from `PaperLib.Probability.Distributions.DiracCharacterization`.

## Main declarations

- `Papers.arxiv_2105_09804.dirac_characterization_map`,
  `Papers.arxiv_2105_09804.dirac_characterization_ae`: Dirac-law and a.e.-constancy
  characterizations via independence of `X` with `Y` and `X + Y` with `Y`.
- `Papers.arxiv_2105_09804.no_measurable_sol_minDivIoc`, `no_measurable_sol_minDivIoc_real`,
  `no_nullMeasurable_sol_minDivIoc`, `no_nullMeasurable_sol_minDivIoc_real`,
  `no_completion_measurable_sol_minDivIoc`, `no_completion_measurable_sol_minDivIoc_real`:
  non-existence of Borel and Lebesgue measurable solutions for the quotient-minimum equation.
- `Papers.arxiv_2105_09804.no_measurable_sol_fractAddIco`, `no_measurable_sol_fractAddIco_real`,
  `no_nullMeasurable_sol_fractAddIco`, `no_nullMeasurable_sol_fractAddIco_real`,
  `no_completion_measurable_sol_fractAddIco`, `no_completion_measurable_sol_fractAddIco_real`:
  non-existence of Borel and Lebesgue measurable solutions for the fractional-sum equation.
- `Papers.arxiv_2105_09804.joint_nonvacuity_minDivIoc`,
  `Papers.arxiv_2105_09804.joint_nonvacuity_fractAddIco`:
  joint satisfiability witnesses on non-identity transformations of `(0, 1)`.

## Source correspondence

- `compare-fe-submit-v2.tex` (`arXiv:2105.09804v1`):
  - Section 1, `` (lines 81–88): `no_measurable_sol_minDivIoc`,
    `no_measurable_sol_minDivIoc_real`.
  - Section 1, `` (lines 98–106): `no_measurable_sol_fractAddIco`,
    `no_measurable_sol_fractAddIco_real`.
  - Section 2, `` (lines 134–136): `dirac_characterization_map`,
    `dirac_characterization_ae`.
  - Section 3, Remark 3.1(ii) (lines 268–271): `no_completion_measurable_sol_minDivIoc`,
    `no_completion_measurable_sol_minDivIoc_real`, `no_nullMeasurable_sol_minDivIoc`,
    `no_nullMeasurable_sol_minDivIoc_real`, `no_completion_measurable_sol_fractAddIco`,
    `no_completion_measurable_sol_fractAddIco_real`, `no_nullMeasurable_sol_fractAddIco`,
    `no_nullMeasurable_sol_fractAddIco_real`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_09804

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open TauCeti.Probability

section DiracCharacterizationRecall

/-- Characterization of Dirac laws via independence: if `X` and `Y` are a.e. measurable real
random variables on a probability space `(Ω, P)` with `X ⟂ᵢ[P] Y` and `(X + Y) ⟂ᵢ[P] Y`, then
`P.map Y` is a Dirac measure. -/
theorem dirac_characterization_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ⟂ᵢ[P] Y) (hadd : (X + Y) ⟂ᵢ[P] Y) :
    ∃ c : ℝ, P.map Y = Measure.dirac c :=
  hXY.exists_map_eq_dirac_of_add_left hX hY hadd

/-- Almost-sure constancy characterization via independence: if `X` and `Y` are a.e. measurable
real random variables on a probability space `(Ω, P)` with `X ⟂ᵢ[P] Y` and `(X + Y) ⟂ᵢ[P] Y`,
then `Y` is almost surely constant. -/
theorem dirac_characterization_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ⟂ᵢ[P] Y) (hadd : (X + Y) ⟂ᵢ[P] Y) :
    ∃ c : ℝ, Y =ᵐ[P] fun _ ↦ c :=
  hXY.exists_ae_eq_const_of_add_left hX hY hadd

end DiracCharacterizationRecall

section CompletionAndNullHelpers

private theorem measurePreserving_completion_of_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) :
    @MeasurePreserving (NullMeasurableSpace α μ) (NullMeasurableSpace β ν) _ _ f
      μ.completion ν.completion := by
  let f' : NullMeasurableSpace α μ → NullMeasurableSpace β ν := f
  have hm : @Measurable (NullMeasurableSpace α μ) (NullMeasurableSpace β ν) _ _ f' := by
    intro s hs
    let s' : Set β := s
    have hns : NullMeasurableSet s' ν := hs
    obtain ⟨t, hts, htm, hteq⟩ := hns.exists_measurable_subset_ae_eq
    obtain ⟨u, hsu, hum, hueq⟩ := hns.exists_measurable_superset_ae_eq
    have hnull : ν (u \ t) = 0 := ae_eq_empty.mp ((hueq.diff hteq).trans (by simp))
    have hsub : f ⁻¹' s' \ f ⁻¹' t ⊆ f ⁻¹' (u \ t) := fun _ ⟨hxs, hxt⟩ ↦ ⟨hsu hxs, hxt⟩
    refine ⟨f ⁻¹' t, hf.measurable htm, (ae_eq_set.2 ⟨?_, ?_⟩).symm⟩
    · exact measure_mono_null (fun _ hx ↦ hx.2 (hts hx.1)) measure_empty
    · exact measure_mono_null hsub
        (by rw [hf.measure_preimage (hum.diff htm).nullMeasurableSet, hnull])
  refine ⟨hm, ?_⟩
  ext s hs
  let s' : Set β := s
  have hns : NullMeasurableSet s' ν := hs
  rw [Measure.map_apply hm hs, Measure.coe_completion, Measure.coe_completion]
  change μ (f ⁻¹' s') = ν s'
  rw [hf.measure_preimage hns]

private theorem exists_measurable_real_ae_eq_of_nullMeasurable {S : Set ℝ} (hS : MeasurableSet S)
    {f : S → ℝ} (hf : NullMeasurable f (Measure.comap ((↑) : S → ℝ) volume)) :
    ∃ F : ℝ → ℝ, Measurable F ∧
      ∀ᵐ x ∂(Measure.comap ((↑) : S → ℝ) volume), F ((x : S) : ℝ) = f x := by
  let f₀ : S → ℝ := hf.aemeasurable.mk f
  classical
  let F : ℝ → ℝ := fun r ↦ if hr : r ∈ S then f₀ ⟨r, hr⟩ else 0
  have hF_meas : Measurable F := by
    intro U hU
    have hpre : F ⁻¹' U = ((↑) '' (f₀ ⁻¹' U)) ∪ (if (0 : ℝ) ∈ U then Sᶜ else ∅) := by
      ext r
      by_cases hr : r ∈ S
      · by_cases h0 : (0 : ℝ) ∈ U <;> simp [F, hr, h0]
      · by_cases h0 : (0 : ℝ) ∈ U
        · simp [F, hr, h0]
        · simp only [mem_preimage, F, dite_eq_right_of_eq_false (eq_false hr), mem_union,
            mem_image, Subtype.exists, h0, ↓reduceIte, mem_empty_iff_false, or_false]
          exact ⟨False.elim, by rintro ⟨a, ha, -, rfl⟩; exact hr ha⟩
    rw [hpre]
    refine ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr
      (hf.aemeasurable.measurable_mk hU)).union ?_
    split_ifs <;> [exact hS.compl; exact MeasurableSet.empty]
  refine ⟨F, hF_meas, ?_⟩
  filter_upwards [hf.aemeasurable.ae_eq_mk] with x hx
  simpa [F, x.2] using hx.symm

private theorem forall_lt_gt_measure_pos_of_forall_ne_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (huniv : μ univ ≠ 0) {j : α → ℝ} (hj : ∀ c : ℝ, μ {x | j x ≠ c} ≠ 0) :
    ∃ c₁ : ℝ, 0 < μ {x | j x < c₁} ∧ 0 < μ {x | c₁ < j x} := by
  by_contra! hnot
  let L : Set ℝ := {c : ℝ | μ {x | j x < c} = 0}
  let U : Set ℝ := {c : ℝ | μ {x | c < j x} = 0}
  have hcov : L ∪ U = univ := by
    ext c; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true, L, U]
    by_cases hL : μ {x | j x < c} = 0
    · exact Or.inl hL
    · exact Or.inr (nonpos_iff_eq_zero.mp (hnot c (pos_iff_ne_zero.mpr hL)))
  have hL_ne : L.Nonempty := by
    by_contra hLe; rw [not_nonempty_iff_eq_empty] at hLe
    have hunion : (univ : Set α) = ⋃ n : ℕ, {x | -(n : ℝ) < j x} := by
      ext x; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt (-j x); exact ⟨n, by linarith⟩
    exact huniv (hunion ▸ measure_iUnion_null fun n ↦
      (hcov ▸ mem_univ (-(n : ℝ))).resolve_left (hLe ▸ notMem_empty _))
  have hU_ne : U.Nonempty := by
    by_contra hUe; rw [not_nonempty_iff_eq_empty] at hUe
    have hunion : (univ : Set α) = ⋃ n : ℕ, {x | j x < (n : ℝ)} := by
      ext x; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]; exact exists_nat_gt (j x)
    exact huniv (hunion ▸ measure_iUnion_null fun n ↦
      (hcov ▸ mem_univ (n : ℝ)).resolve_right (hUe ▸ notMem_empty _))
  have hle : ∀ a ∈ L, ∀ b ∈ U, a ≤ b := by
    intro a ha b hb; by_contra! hba
    have hunion : (univ : Set α) = {x | j x < a} ∪ {x | b < j x} := by
      ext x; simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
      exact (lt_or_ge (j x) a).imp id (lt_of_lt_of_le hba)
    exact huniv (hunion ▸ measure_union_null ha hb)
  obtain ⟨b₀, hb₀⟩ := hU_ne
  have hbdd : BddAbove L := ⟨b₀, fun a ha ↦ hle a ha b₀ hb₀⟩
  let c₀ : ℝ := sSup L
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hlt_zero : μ {x | j x < c₀} = 0 := by
    have hunion : {x | j x < c₀} = ⋃ n : ℕ, {x | j x < c₀ - 1 / ((n : ℝ) + 1)} := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); ⟨n, by linarith⟩,
        fun ⟨n, hn⟩ ↦ by linarith [hpos n]⟩
    rw [hunion]
    refine measure_iUnion_null fun n ↦ ?_
    obtain ⟨d, hdL, hlt_d⟩ := (lt_csSup_iff hbdd hL_ne).mp
      (by linarith [hpos n] : c₀ - 1 / ((n : ℝ) + 1) < c₀)
    exact measure_mono_null (fun x hx ↦ lt_trans hx hlt_d) hdL
  have hgt_zero : μ {x | c₀ < j x} = 0 := by
    have hunion : {x | c₀ < j x} = ⋃ n : ℕ, {x | c₀ + 1 / ((n : ℝ) + 1) < j x} := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); ⟨n, by linarith⟩,
        fun ⟨n, hn⟩ ↦ by linarith [hpos n]⟩
    rw [hunion]
    refine measure_iUnion_null fun n ↦ (hcov ▸ mem_univ _).resolve_left fun hmem ↦ ?_
    linarith [le_csSup hbdd hmem, hpos n]
  have hne_eq : {x | j x ≠ c₀} = {x | j x < c₀} ∪ {x | c₀ < j x} := by
    ext x; simp only [mem_ofPred_eq, mem_union, ne_iff_lt_or_gt]
  exact hj c₀ (hne_eq ▸ measure_union_null hlt_zero hgt_zero)

private theorem forall_ne_null_of_lt_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (huniv : μ univ = 1) {j : α → ℝ} (hj : NullMeasurable j μ)
    (hlt : ∀ c : ℝ, μ {x | j x = c} < 1) (c : ℝ) : μ {x | j x ≠ c} ≠ 0 := by
  intro hnull
  have hadd := measure_add_measure_compl₀ (s := {x | j x = c}) (μ := μ)
    (hj (MeasurableSet.singleton c))
  rw [show ({x | j x = c}ᶜ : Set α) = {x | j x ≠ c} from rfl, hnull, add_zero, huniv] at hadd
  exact (hlt c).ne hadd

end CompletionAndNullHelpers

section KernelsAndNullImage

private theorem lipschitzOnWith_min_of_lipschitzOnWith {K₁ K₂ : ℝ≥0} {f₁ f₂ : ℝ → ℝ}
    {s : Set ℝ} (h₁ : LipschitzOnWith K₁ f₁ s) (h₂ : LipschitzOnWith K₂ f₂ s) :
    LipschitzOnWith (max K₁ K₂) (fun x ↦ min (f₁ x) (f₂ x)) s := by
  rw [lipschitzOnWith_iff_dist_le_mul] at h₁ h₂ ⊢
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_max] at h₁ h₂ ⊢
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    ((h₁ x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    ((h₂ x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))))

private theorem volume_image_min_div_eq_zero {a : ℝ} (ha : a ∈ Ioo 0 1) {E : Set ℝ}
    (hE : volume E = 0) :
    volume ((fun y : ℝ ↦ min (a / y) ((1 - a) / (1 - y))) '' (E ∩ Ioo 0 1)) = 0 := by
  have hcov : (Ioo (0 : ℝ) 1) = ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
    ext y; simp only [mem_Ioo, mem_iUnion, mem_Icc]
    refine ⟨fun ⟨hy0, hy1⟩ ↦ ?_, fun ⟨n, hy_lo, hy_hi⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hy0 (sub_pos.mpr hy1))
      have hle : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) := by gcongr; linarith
      exact ⟨n, hle.trans (hn.trans_le (min_le_left _ _)).le,
        by linarith [lt_of_le_of_lt hle (lt_of_lt_of_le hn (min_le_right _ _))]⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      exact ⟨lt_of_lt_of_le hpos hy_lo, by linarith⟩
  rw [hcov, inter_iUnion, image_iUnion]
  refine measure_iUnion_null fun n ↦ ?_
  let δ : ℝ := 1 / ((n : ℝ) + 3)
  have hδ : 0 < δ := by positivity
  let K : ℝ≥0 := ⟨1 / δ ^ 2, by positivity⟩
  have hK_eq : (K : ℝ) = (δ ^ 2)⁻¹ := one_div (δ ^ 2)
  have hL_div : ∀ c : ℝ, c ∈ Ioo 0 1 →
      LipschitzOnWith K (fun y : ℝ ↦ c / y) (Icc δ (1 - δ)) := by
    intro c hc
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx0 : 0 < x := lt_of_lt_of_le hδ hx.1
    have hy0 : 0 < y := lt_of_lt_of_le hδ hy.1
    rw [Real.dist_eq, Real.dist_eq, div_sub_div _ _ hx0.ne' hy0.ne', abs_div, abs_mul,
      abs_of_pos hx0, abs_of_pos hy0, show c * y - x * c = c * (y - x) by ring, abs_mul,
      abs_of_pos hc.1, abs_sub_comm y x, div_eq_mul_inv, hK_eq, mul_comm (δ ^ 2)⁻¹]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hc.2.le (abs_nonneg _)).trans_eq (one_mul _))
      (inv_anti₀ (sq_pos_of_pos hδ) (sq δ ▸ mul_le_mul hx.1 hy.1 hδ.le hx0.le))
      (inv_nonneg.mpr (mul_nonneg hx0.le hy0.le)) (abs_nonneg _)
  have hL₂ : LipschitzOnWith K (fun y : ℝ ↦ (1 - a) / (1 - y)) (Icc δ (1 - δ)) := by
    have hsub : LipschitzOnWith 1 (fun y : ℝ ↦ 1 - y) (Icc δ (1 - δ)) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x _ y _
      rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, NNReal.coe_one,
        one_mul]
    simpa only [Function.comp_def, mul_one] using
      (hL_div (1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩).comp hsub
        fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  exact ((lipschitzOnWith_min_of_lipschitzOnWith (hL_div a ha) hL₂).mono
    inter_subset_right).addHaar_image_eq_zero volume volume le_rfl
    (measure_mono_null inter_subset_left hE)

private theorem volume_image_fract_add_eq_zero {a : ℝ} (ha : a ∈ Ioo 0 1) {E : Set ℝ}
    (hE : volume E = 0) :
    volume ((fun y : ℝ ↦ Int.fract (a + y)) '' (E ∩ Ioo 0 1)) = 0 := by
  let H : ℝ → ℝ := fun y ↦ Int.fract (a + y)
  have hcov : (Ioo (0 : ℝ) 1) = Ioo 0 (1 - a) ∪ {1 - a} ∪ Ioo (1 - a) 1 := by
    ext y; simp only [mem_Ioo, mem_union, mem_singleton_iff]
    refine ⟨fun ⟨hy0, hy1⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy y (1 - a) with h | h | h
      · exact Or.inl (Or.inl ⟨hy0, h⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h, hy1⟩
    · rintro ((⟨hy0, hy1a⟩ | rfl) | ⟨hy1a, hy1⟩) <;>
        exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  rw [hcov, inter_union_distrib_left, inter_union_distrib_left, image_union, image_union]
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · have hLip : LipschitzOnWith 1 H (Ioo 0 (1 - a)) := fun x hx y hy ↦ by
      have hx_eq : H x = a + x :=
        Int.fract_eq_self.mpr ⟨by linarith [hx.1, ha.1], by linarith [hx.2]⟩
      have hy_eq : H y = a + y :=
        Int.fract_eq_self.mpr ⟨by linarith [hy.1, ha.1], by linarith [hy.2]⟩
      simp [hx_eq, hy_eq, edist_dist]
    exact (hLip.mono inter_subset_right).addHaar_image_eq_zero volume volume le_rfl
      (measure_mono_null inter_subset_left hE)
  · exact measure_mono_null (image_subset_iff.mpr fun _ h ↦ mem_singleton_iff.mpr (by rw [h.2]))
      Real.volume_singleton
  · have hLip : LipschitzOnWith 1 H (Ioo (1 - a) 1) := fun x hx y hy ↦ by
      have h_eq : ∀ u ∈ Ioo (1 - a) 1, H u = a + u - 1 := fun u hu ↦ by
        have hsub : Int.fract (a + u - ((1 : ℕ) : ℝ)) = a + u - 1 := by
          rw [Nat.cast_one, Int.fract_eq_self]
          exact ⟨by linarith [hu.1], by linarith [hu.2, ha.2]⟩
        simpa [H] using (Int.fract_sub_natCast (a + u) 1).symm.trans hsub
      simp [h_eq x hx, h_eq y hy, edist_dist, Real.dist_eq]
    exact (hLip.mono inter_subset_right).addHaar_image_eq_zero volume volume le_rfl
      (measure_mono_null inter_subset_left hE)

private theorem exists_ae_const_of_uniform_kernel_eq {S : Set ℝ} (hS : MeasurableSet S)
    (hmap_S : (Measure.comap ((↑) : S → ℝ) volume).map ((↑) : S → ℝ) = uniformMeasure 0 1)
    (K : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 → S) (K_val : ℝ × ℝ → ℝ) (hK_meas : Measurable K_val)
    (hK_eq : ∀ a y : Ioo (0 : ℝ) 1, (K a y : ℝ) = K_val ((a : ℝ), (y : ℝ)))
    (hK_inv : ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
      (fun p : ℝ × ℝ ↦ (K_val p, p.2)) = (uniformMeasure 0 1).prod (uniformMeasure 0 1))
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : @MeasurePreserving
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      _ _ h
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion)
    {j : S → ℝ} (hj : NullMeasurable j (Measure.comap ((↑) : S → ℝ) volume))
    {f g : Ioo (0 : ℝ) 1 → ℝ}
    (hf : NullMeasurable f (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    (hg : NullMeasurable g (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    (heq : ∀ x y : Ioo (0 : ℝ) 1, f x + g y = j (K (h x) y)) :
    ∃ c₀ : ℝ, volume ((↑) '' {y : Ioo (0 : ℝ) 1 | g y ≠ c₀} : Set ℝ) = 0 := by
  let μ₀ : Measure (Ioo (0 : ℝ) 1) := Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume
  let Ω₀ := NullMeasurableSpace (Ioo (0 : ℝ) 1) μ₀
  let P : Measure (Ω₀ × Ω₀) := μ₀.completion.prod μ₀.completion
  have : IsProbabilityMeasure μ₀.completion :=
    ⟨by rw [Measure.coe_completion]; exact volume_comap_Ioo_univ⟩
  let h' : Ω₀ → Ω₀ := h
  have hh' : @MeasurePreserving Ω₀ Ω₀ _ _ h' μ₀.completion μ₀.completion := hh
  let coeIoo : Ω₀ → ℝ := (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)
  have hcoe_meas : @Measurable Ω₀ ℝ _ _ coeIoo :=
    measurable_subtype_coe.nullMeasurable.measurable'
  have hcoe_h_meas : @Measurable Ω₀ ℝ _ _ (coeIoo ∘ h') := hcoe_meas.comp hh'.measurable
  let U : Ω₀ × Ω₀ → ℝ := fun p ↦ coeIoo (h' p.1)
  let V : Ω₀ × Ω₀ → ℝ := fun p ↦ coeIoo p.2
  have hcoe_map : @Measure.map Ω₀ ℝ _ _ coeIoo μ₀.completion = uniformMeasure 0 1 := by
    ext s hs; rw [Measure.map_apply hcoe_meas hs, Measure.coe_completion]
    change μ₀ (((↑) : Ioo (0 : ℝ) 1 → ℝ) ⁻¹' s) = uniformMeasure 0 1 s
    rw [← Measure.map_apply measurable_subtype_coe hs, map_coe_comap_Ioo]
  have hU_law : HasLaw U (uniformMeasure 0 1) P := by
    refine ⟨(hcoe_h_meas.comp (@measurable_fst Ω₀ Ω₀ _ _)).aemeasurable, ?_⟩
    change P.map ((coeIoo ∘ h') ∘ (@Prod.fst Ω₀ Ω₀)) = uniformMeasure 0 1
    rw [← Measure.map_map hcoe_h_meas (@measurable_fst Ω₀ Ω₀ _ _),
      (@measurePreserving_fst Ω₀ Ω₀ _ _ μ₀.completion μ₀.completion).map_eq,
      ← Measure.map_map hcoe_meas hh'.measurable, hh'.map_eq, hcoe_map]
  have hV_law : HasLaw V (uniformMeasure 0 1) P := by
    refine ⟨(hcoe_meas.comp (@measurable_snd Ω₀ Ω₀ _ _)).aemeasurable, ?_⟩
    change P.map (coeIoo ∘ (@Prod.snd Ω₀ Ω₀)) = uniformMeasure 0 1
    rw [← Measure.map_map hcoe_meas (@measurable_snd Ω₀ Ω₀ _ _),
      (@measurePreserving_snd Ω₀ Ω₀ _ _ μ₀.completion μ₀.completion).map_eq, hcoe_map]
  have hUV : U ⟂ᵢ[P] V := indepFun_prod hcoe_h_meas hcoe_meas
  let toIoo : Ω₀ → Ioo (0 : ℝ) 1 := id
  let W : Ω₀ × Ω₀ → S := fun p ↦ K (h (toIoo p.1)) (toIoo p.2)
  let UV : Ω₀ × Ω₀ → ℝ × ℝ := fun p ↦ (U p, V p)
  have hUV_meas : @Measurable (Ω₀ × Ω₀) (ℝ × ℝ) _ _ UV :=
    (hcoe_h_meas.comp (@measurable_fst Ω₀ Ω₀ _ _)).prodMk
      (hcoe_meas.comp (@measurable_snd Ω₀ Ω₀ _ _))
  have hW_coe_meas : @Measurable (Ω₀ × Ω₀) ℝ _ _ (fun p ↦ (W p : ℝ)) := by
    rw [show (fun p : Ω₀ × Ω₀ ↦ (W p : ℝ)) = K_val ∘ UV from
      funext fun p ↦ hK_eq (h (toIoo p.1)) (toIoo p.2)]
    exact hK_meas.comp hUV_meas
  have hW_meas : @Measurable (Ω₀ × Ω₀) S _ _ W := Measurable.subtype_mk hW_coe_meas
  have hjoint : HasLaw (fun p ↦ ((W p : ℝ), V p))
      ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) P := by
    refine ⟨(hW_coe_meas.prodMk (hcoe_meas.comp (@measurable_snd Ω₀ Ω₀ _ _))).aemeasurable, ?_⟩
    rw [show (fun p : Ω₀ × Ω₀ ↦ ((W p : ℝ), V p)) = (fun q : ℝ × ℝ ↦ (K_val q, q.2)) ∘ UV from
        funext fun p ↦ Prod.ext (hK_eq (h (toIoo p.1)) (toIoo p.2)) rfl,
      ← Measure.map_map (μ := P) (hK_meas.prodMk measurable_snd) hUV_meas,
      (hUV.hasLaw_prod hU_law hV_law).map_eq]
    exact hK_inv
  have hW_coe_law : HasLaw (fun p ↦ (W p : ℝ)) (uniformMeasure 0 1) P := by
    simpa [Function.comp_def, measurePreserving_fst.map_eq] using
      (measurePreserving_fst (μ := uniformMeasure (0 : ℝ) 1)
        (ν := uniformMeasure 0 1)).comp_hasLaw hjoint
  have hW_coe_ind : (fun p ↦ (W p : ℝ)) ⟂ᵢ[P] V :=
    (indepFun_iff_hasLaw_prodMk_prod hW_coe_law hV_law).mpr hjoint
  have hW_mp : @MeasurePreserving (Ω₀ × Ω₀) S _ _ W P (Measure.comap ((↑) : S → ℝ) volume) := by
    refine ⟨hW_meas, ?_⟩
    have hemb : MeasurableEmbedding ((↑) : S → ℝ) := MeasurableEmbedding.subtype_coe hS
    calc
      P.map W = ((P.map W).map ((↑) : S → ℝ)).comap (↑) := (hemb.comap_map _).symm
      _ = (uniformMeasure 0 1).comap (↑) := by
        rw [Measure.map_map measurable_subtype_coe hW_meas, ← hW_coe_law.map_eq]; rfl
      _ = Measure.comap ((↑) : S → ℝ) volume := by rw [← hmap_S]; exact hemb.comap_map _
  obtain ⟨J, hJ_meas, hJ_ae⟩ := exists_measurable_real_ae_eq_of_nullMeasurable hS hj
  obtain ⟨G, hG_meas, hG_ae⟩ := exists_measurable_real_ae_eq_of_nullMeasurable measurableSet_Ioo hg
  let f' : Ω₀ → ℝ := f
  let g' : Ω₀ → ℝ := g
  have hf_meas : @Measurable Ω₀ ℝ _ _ f' := hf.measurable'
  have hg_meas : @Measurable Ω₀ ℝ _ _ g' := hg.measurable'
  let X : Ω₀ × Ω₀ → ℝ := fun p ↦ f' p.1
  let Y : Ω₀ × Ω₀ → ℝ := fun p ↦ g' p.2
  have hsnd_mp : @MeasurePreserving (Ω₀ × Ω₀) Ω₀ _ _ (@Prod.snd Ω₀ Ω₀) P μ₀.completion :=
    measurePreserving_snd (μ := μ₀.completion) (ν := μ₀.completion)
  have hg_G_ae : (fun p ↦ G (V p)) =ᵐ[P] Y := by
    have h1 : ∀ᵐ y : Ω₀ ∂μ₀.completion, G (coeIoo y) = g' y := by
      rw [Measure.ae_completion]; exact hG_ae
    exact hsnd_mp.quasiMeasurePreserving.ae h1
  have hadd_ind : (X + Y) ⟂ᵢ[P] Y := by
    rw [show (X + Y) = fun p ↦ j (W p) from funext fun p ↦ heq p.1 p.2]
    exact (hW_coe_ind.comp hJ_meas hG_meas).congr (hW_mp.quasiMeasurePreserving.ae hJ_ae) hg_G_ae
  obtain ⟨c₀, hc₀⟩ := dirac_characterization_ae
    (hf_meas.comp (@measurable_fst Ω₀ Ω₀ _ _)).aemeasurable
    (hg_meas.comp (@measurable_snd Ω₀ Ω₀ _ _)).aemeasurable
    (indepFun_prod hf_meas hg_meas) hadd_ind
  refine ⟨c₀, ?_⟩
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply]
  let S_g : Set Ω₀ := {y : Ω₀ | g' y ≠ c₀}
  have hS_meas : @MeasurableSet Ω₀ _ S_g := hg_meas (MeasurableSet.singleton c₀).compl
  change μ₀.completion S_g = 0
  rw [← hsnd_mp.measure_preimage hS_meas.nullMeasurableSet]
  exact ae_iff.mp hc₀

private theorem exists_sdiff_nonempty_of_pos_of_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A bad : Set α} (hA : 0 < μ A) (hbad : μ bad = 0) :
    (A \ bad).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
  exact hA.ne' (measure_mono_null hemp hbad)

private theorem false_of_exists_fiber_hit {S : Set ℝ} (hS : MeasurableSet S)
    {K : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 → S} {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    {j : S → ℝ} {f g : Ioo (0 : ℝ) 1 → ℝ}
    (heq : ∀ x y : Ioo (0 : ℝ) 1, f x + g y = j (K (h x) y))
    (c₀ : ℝ) {c₁ : ℝ} (x₀ : Ioo (0 : ℝ) 1) {A_lt A_gt : Set S}
    (hA_lt : 0 < Measure.comap ((↑) : S → ℝ) volume A_lt)
    (hA_gt : 0 < Measure.comap ((↑) : S → ℝ) volume A_gt)
    (hj_lt : ∀ z ∈ A_lt, j z < c₁) (hj_gt : ∀ z ∈ A_gt, c₁ < j z)
    {bad : Set ℝ} (hbad : volume bad = 0)
    (hreach : ∀ z ∈ A_lt ∪ A_gt, (z : ℝ) ∉ bad →
      ∃ y : Ioo (0 : ℝ) 1, K (h x₀) y = z ∧ g y = c₀) :
    False := by
  have hemb : MeasurableEmbedding ((↑) : S → ℝ) := MeasurableEmbedding.subtype_coe hS
  have hB_lt : 0 < volume ((↑) '' A_lt : Set ℝ) := by rwa [← hemb.comap_apply]
  have hB_gt : 0 < volume ((↑) '' A_gt : Set ℝ) := by rwa [← hemb.comap_apply]
  obtain ⟨_, ⟨⟨z₁, hz₁A, rfl⟩, hz₁E⟩⟩ := exists_sdiff_nonempty_of_pos_of_null hB_lt hbad
  obtain ⟨_, ⟨⟨z₂, hz₂A, rfl⟩, hz₂E⟩⟩ := exists_sdiff_nonempty_of_pos_of_null hB_gt hbad
  obtain ⟨y₁, hy₁_eq, hg₁⟩ := hreach z₁ (Or.inl hz₁A) hz₁E
  obtain ⟨y₂, hy₂_eq, hg₂⟩ := hreach z₂ (Or.inr hz₂A) hz₂E
  have h_eq₁ : f x₀ + c₀ = j z₁ := by rw [← hg₁, ← hy₁_eq]; exact heq x₀ y₁
  have h_eq₂ : f x₀ + c₀ = j z₂ := by rw [← hg₂, ← hy₂_eq]; exact heq x₀ y₂
  linarith [hj_lt z₁ hz₁A, hj_gt z₂ hz₂A]

end KernelsAndNullImage

section UniformQuotientMinEquations

private theorem exists_Ioc_cutoff_pos {μ : Measure (Ioc (0 : ℝ) 1)} {B : Set (Ioc (0 : ℝ) 1)}
    (hB : 0 < μ B) :
    ∃ n : ℕ, 0 < μ (B ∩ {z : Ioc (0 : ℝ) 1 | 1 / ((n : ℝ) + 3) < (z : ℝ)}) := by
  by_contra! hnot
  have hunion : B = ⋃ n : ℕ, (B ∩ {z : Ioc (0 : ℝ) 1 | 1 / ((n : ℝ) + 3) < (z : ℝ)}) := by
    ext z; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun hz ↦ ?_, fun ⟨_, hz, _⟩ ↦ hz⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt z.2.1
    exact ⟨n, hz, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn⟩
  exact hB.ne' (hunion ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hnot n))

private theorem exists_Ioo_lt_of_completion_mp {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : @MeasurePreserving
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      _ _ h
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    ∃ x₀ : Ioo (0 : ℝ) 1, (h x₀ : ℝ) < δ := by
  let μ₀ : Measure (Ioo (0 : ℝ) 1) := Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume
  let Ω₀ := NullMeasurableSpace (Ioo (0 : ℝ) 1) μ₀
  let h' : Ω₀ → Ω₀ := h
  have hh' : @MeasurePreserving Ω₀ Ω₀ _ _ h' μ₀.completion μ₀.completion := hh
  let coeIoo : Ω₀ → ℝ := (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)
  have hcoe_meas : @Measurable Ω₀ ℝ _ _ coeIoo := measurable_subtype_coe.nullMeasurable.measurable'
  let S_h : Set Ω₀ := {x : Ω₀ | coeIoo x < δ}
  have hSh_meas : @MeasurableSet Ω₀ _ S_h := hcoe_meas measurableSet_Iio
  have hmeas_pos : 0 < μ₀.completion (h' ⁻¹' S_h) := by
    rw [hh'.measure_preimage hSh_meas.nullMeasurableSet, Measure.coe_completion]
    change 0 < μ₀ {x : Ioo (0 : ℝ) 1 | (x : ℝ) < δ}
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply]
    have himg : ((↑) '' {x : Ioo (0 : ℝ) 1 | (x : ℝ) < δ} : Set ℝ) = Ioo 0 δ := by
      ext r; simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_Ioo]
      exact ⟨fun ⟨_, ⟨ha0, _⟩, hr, hEq⟩ ↦ hEq ▸ ⟨ha0, hr⟩,
        fun ⟨hr0, hrδ⟩ ↦ ⟨r, ⟨hr0, hrδ.trans hδ_lt⟩, hrδ, rfl⟩⟩
    rw [himg, Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]; exact hδ_pos
  by_contra! hnot
  have hemp : h' ⁻¹' S_h = ∅ := by
    ext x; simp only [mem_preimage, S_h, coeIoo, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_lt]; exact hnot x
  rw [hemp, measure_empty] at hmeas_pos; exact lt_irrefl 0 hmeas_pos

/-- Completion-measurable non-existence of real-valued solutions for the quotient-minimum
equation `f x + g y = j (minDivIoc (h x) y)` when `j` takes every value with measure `< 1`. -/
theorem no_completion_measurable_sol_minDivIoc_real
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : @MeasurePreserving
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      _ _ h
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion)
    {j : Ioc (0 : ℝ) 1 → ℝ}
    (hj : NullMeasurable j (Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume))
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → ℝ}
    (hf : NullMeasurable f (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    (hg : NullMeasurable g (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, f x + g y = j (minDivIoc (h x) y) := by
  intro heq
  let μ₁ : Measure (Ioc (0 : ℝ) 1) := Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume
  obtain ⟨c₀, hE_null⟩ := exists_ae_const_of_uniform_kernel_eq measurableSet_Ioc map_coe_comap_Ioc
    minDivIoc (fun p ↦ min (p.1 / p.2) ((1 - p.1) / (1 - p.2))) (by fun_prop) minDivIoc_val
    map_prod_uniformMeasure_min_div_eq hh hj hf hg heq
  obtain ⟨c₁, hc₁_lt, hc₁_gt⟩ := forall_lt_gt_measure_pos_of_forall_ne_null
    (by rw [volume_comap_Ioc_univ]; exact one_ne_zero)
    (forall_ne_null_of_lt_one volume_comap_Ioc_univ hj hj_lt)
  obtain ⟨n₁, hn₁⟩ := exists_Ioc_cutoff_pos hc₁_lt
  obtain ⟨n₂, hn₂⟩ := exists_Ioc_cutoff_pos hc₁_gt
  let δ : ℝ := 1 / ((max n₁ n₂ : ℝ) + 3)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [le_max_left (n₁ : ℝ) n₂, Nat.cast_nonneg (α := ℝ) n₁])
  let A_lt : Set (Ioc (0 : ℝ) 1) := {z | j z < c₁ ∧ δ < (z : ℝ)}
  let A_gt : Set (Ioc (0 : ℝ) 1) := {z | c₁ < j z ∧ δ < (z : ℝ)}
  have hδ_le : ∀ m : ℕ, (m : ℝ) ≤ max (n₁ : ℝ) n₂ → δ ≤ 1 / ((m : ℝ) + 3) := fun m hm ↦
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hA_lt_pos : 0 < μ₁ A_lt := lt_of_lt_of_le hn₁ <|
    measure_mono fun z ⟨h1, h2⟩ ↦ ⟨h1, (hδ_le n₁ (le_max_left _ _)).trans_lt h2⟩
  have hA_gt_pos : 0 < μ₁ A_gt := lt_of_lt_of_le hn₂ <|
    measure_mono fun z ⟨h1, h2⟩ ↦ ⟨h1, (hδ_le n₂ (le_max_right _ _)).trans_lt h2⟩
  obtain ⟨x₀, hx₀⟩ := exists_Ioo_lt_of_completion_mp hh hδ_pos hδ_lt
  let a : ℝ := (h x₀ : ℝ)
  have ha_mem : a ∈ Ioo (0 : ℝ) 1 := (h x₀).2
  let H : ℝ → ℝ := fun y ↦ min (a / y) ((1 - a) / (1 - y))
  have hHE_null : volume (H '' ((↑) '' {y : Ioo (0 : ℝ) 1 | g y ≠ c₀})) = 0 := by
    have h := volume_image_min_div_eq_zero ha_mem hE_null
    rwa [inter_eq_left.mpr (image_subset_iff.mpr fun y _ ↦ y.2)] at h
  have hmin_lt : min a (1 - a) < δ := lt_of_le_of_lt (min_le_left _ _) hx₀
  refine false_of_exists_fiber_hit measurableSet_Ioc heq c₀ x₀ hA_lt_pos hA_gt_pos
    (fun _ h ↦ h.1) (fun _ h ↦ h.1) hHE_null fun z hz hzE ↦ ?_
  have hz_img : (z : ℝ) ∈ H '' Ioo 0 1 := by
    rw [image_Ioo_min_div ha_mem]
    exact ⟨hmin_lt.trans (hz.elim (fun h ↦ h.2) (fun h ↦ h.2)), z.2.2⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := hz_img
  refine ⟨⟨y, hy_mem⟩, Subtype.ext ((minDivIoc_val _ _).trans hy_eq), ?_⟩
  by_contra hne; exact hzE ⟨y, ⟨⟨y, hy_mem⟩, hne, rfl⟩, hy_eq⟩

/-- Completion-measurable non-existence of `(0, 1)`-valued solutions for the quotient-minimum
equation `(f x : ℝ) + (g y : ℝ) = j (minDivIoc (h x) y)`. -/
theorem no_completion_measurable_sol_minDivIoc
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : @MeasurePreserving
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      _ _ h
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion)
    {j : Ioc (0 : ℝ) 1 → ℝ}
    (hj : NullMeasurable j (Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume))
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hf : NullMeasurable f (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    (hg : NullMeasurable g (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, (f x : ℝ) + (g y : ℝ) = j (minDivIoc (h x) y) :=
  no_completion_measurable_sol_minDivIoc_real hh hj hj_lt
    (measurable_subtype_coe.comp_nullMeasurable hf) (measurable_subtype_coe.comp_nullMeasurable hg)

/-- Null-measurable non-existence of real-valued solutions for the quotient-minimum equation. -/
theorem no_nullMeasurable_sol_minDivIoc_real
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : MeasurePreserving h (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    {j : Ioc (0 : ℝ) 1 → ℝ} (hj : NullMeasurable j (Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume))
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → ℝ}
    (hf : NullMeasurable f (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    (hg : NullMeasurable g (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, f x + g y = j (minDivIoc (h x) y) :=
  no_completion_measurable_sol_minDivIoc_real
    (measurePreserving_completion_of_measurePreserving hh) hj hj_lt hf hg

/-- Null-measurable non-existence of `(0, 1)`-valued solutions for the quotient-minimum equation. -/
theorem no_nullMeasurable_sol_minDivIoc
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : MeasurePreserving h (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    {j : Ioc (0 : ℝ) 1 → ℝ} (hj : NullMeasurable j (Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume))
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hf : NullMeasurable f (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    (hg : NullMeasurable g (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, (f x : ℝ) + (g y : ℝ) = j (minDivIoc (h x) y) :=
  no_nullMeasurable_sol_minDivIoc_real hh hj hj_lt
    (measurable_subtype_coe.comp_nullMeasurable hf) (measurable_subtype_coe.comp_nullMeasurable hg)

/-- Real-valued Borel non-existence of solutions for the quotient-minimum equation. -/
theorem no_measurable_sol_minDivIoc_real
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : MeasurePreserving h (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    {j : Ioc (0 : ℝ) 1 → ℝ} (hj : Measurable j)
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, f x + g y = j (minDivIoc (h x) y) :=
  no_nullMeasurable_sol_minDivIoc_real hh hj.nullMeasurable hj_lt
    hf.nullMeasurable hg.nullMeasurable

/-- Borel non-existence of `(0, 1)`-valued solutions `f, g` for the quotient-minimum equation
`f x + g y = j (min (h x / y) ((1 - h x) / (1 - y)))` on `(0, 1)`. -/
theorem no_measurable_sol_minDivIoc
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : MeasurePreserving h (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    {j : Ioc (0 : ℝ) 1 → ℝ} (hj : Measurable j)
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1} (hf : Measurable f) (hg : Measurable g) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, (f x : ℝ) + (g y : ℝ) = j (minDivIoc (h x) y) :=
  no_measurable_sol_minDivIoc_real hh hj hj_lt
    (measurable_subtype_coe.comp hf) (measurable_subtype_coe.comp hg)

end UniformQuotientMinEquations

section UniformFractionalSumEquations

/-- Completion-measurable non-existence of real-valued solutions for the fractional-sum
equation `f x + g y = j (fractAddIco (h x) y)` when `j` takes every value with measure `< 1`. -/
theorem no_completion_measurable_sol_fractAddIco_real
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : @MeasurePreserving
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      _ _ h
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion)
    {j : Ico (0 : ℝ) 1 → ℝ}
    (hj : NullMeasurable j (Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume))
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → ℝ}
    (hf : NullMeasurable f (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    (hg : NullMeasurable g (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, f x + g y = j (fractAddIco (h x) y) := by
  intro heq
  obtain ⟨c₀, hE_null⟩ := exists_ae_const_of_uniform_kernel_eq measurableSet_Ico map_coe_comap_Ico
    fractAddIco (fun p ↦ Int.fract (p.1 + p.2)) (by fun_prop) fractAddIco_val
    map_prod_uniformMeasure_fract_add_eq hh hj hf hg heq
  obtain ⟨c₁, hc₁_lt, hc₁_gt⟩ := forall_lt_gt_measure_pos_of_forall_ne_null
    (by rw [volume_comap_Ico_univ]; exact one_ne_zero)
    (forall_ne_null_of_lt_one volume_comap_Ico_univ hj hj_lt)
  let x₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let a : ℝ := (h x₀ : ℝ)
  have ha_mem : a ∈ Ioo (0 : ℝ) 1 := (h x₀).2
  let H : ℝ → ℝ := fun y ↦ Int.fract (a + y)
  have hHEa_null : volume (H '' ((↑) '' {y : Ioo (0 : ℝ) 1 | g y ≠ c₀}) ∪ {a}) = 0 := by
    have h := volume_image_fract_add_eq_zero ha_mem hE_null
    rw [inter_eq_left.mpr (image_subset_iff.mpr fun y _ ↦ y.2)] at h
    exact measure_union_null h Real.volume_singleton
  refine false_of_exists_fiber_hit measurableSet_Ico heq c₀ x₀ hc₁_lt hc₁_gt
    (fun _ h ↦ h) (fun _ h ↦ h) hHEa_null fun z _ hzE ↦ ?_
  have hz_img : (z : ℝ) ∈ H '' Ioo 0 1 := by
    rw [image_Ioo_fract_add ha_mem]; exact ⟨z.2, fun hza ↦ hzE (Or.inr hza)⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := hz_img
  refine ⟨⟨y, hy_mem⟩, Subtype.ext ((fractAddIco_val _ _).trans hy_eq), ?_⟩
  by_contra hne; exact hzE (Or.inl ⟨y, ⟨⟨y, hy_mem⟩, hne, rfl⟩, hy_eq⟩)

/-- Completion-measurable non-existence of `(0, 1)`-valued solutions for the fractional-sum equation
`(f x : ℝ) + (g y : ℝ) = j (fractAddIco (h x) y)`. -/
theorem no_completion_measurable_sol_fractAddIco
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : @MeasurePreserving
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      (NullMeasurableSpace (Ioo (0 : ℝ) 1) (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
      _ _ h
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume).completion)
    {j : Ico (0 : ℝ) 1 → ℝ}
    (hj : NullMeasurable j (Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume))
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hf : NullMeasurable f (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    (hg : NullMeasurable g (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, (f x : ℝ) + (g y : ℝ) = j (fractAddIco (h x) y) :=
  no_completion_measurable_sol_fractAddIco_real hh hj hj_lt
    (measurable_subtype_coe.comp_nullMeasurable hf) (measurable_subtype_coe.comp_nullMeasurable hg)

/-- Null-measurable non-existence of real-valued solutions for the fractional-sum equation. -/
theorem no_nullMeasurable_sol_fractAddIco_real
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : MeasurePreserving h (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    {j : Ico (0 : ℝ) 1 → ℝ} (hj : NullMeasurable j (Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume))
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → ℝ}
    (hf : NullMeasurable f (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    (hg : NullMeasurable g (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, f x + g y = j (fractAddIco (h x) y) :=
  no_completion_measurable_sol_fractAddIco_real
    (measurePreserving_completion_of_measurePreserving hh) hj hj_lt hf hg

/-- Null-measurable non-existence of `(0, 1)`-valued solutions for the fractional-sum equation. -/
theorem no_nullMeasurable_sol_fractAddIco
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : MeasurePreserving h (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    {j : Ico (0 : ℝ) 1 → ℝ} (hj : NullMeasurable j (Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume))
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hf : NullMeasurable f (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    (hg : NullMeasurable g (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, (f x : ℝ) + (g y : ℝ) = j (fractAddIco (h x) y) :=
  no_nullMeasurable_sol_fractAddIco_real hh hj hj_lt
    (measurable_subtype_coe.comp_nullMeasurable hf) (measurable_subtype_coe.comp_nullMeasurable hg)

/-- Real-valued Borel non-existence of solutions for the fractional-sum equation. -/
theorem no_measurable_sol_fractAddIco_real
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : MeasurePreserving h (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    {j : Ico (0 : ℝ) 1 → ℝ} (hj : Measurable j)
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, f x + g y = j (fractAddIco (h x) y) :=
  no_nullMeasurable_sol_fractAddIco_real hh hj.nullMeasurable hj_lt
    hf.nullMeasurable hg.nullMeasurable

/-- Borel non-existence of `(0, 1)`-valued solutions `f, g` for the fractional-sum equation
`f x + g y = j (Int.fract (h x + y))` on `(0, 1)`. -/
theorem no_measurable_sol_fractAddIco
    {h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1}
    (hh : MeasurePreserving h (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
      (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume))
    {j : Ico (0 : ℝ) 1 → ℝ} (hj : Measurable j)
    (hj_lt : ∀ c : ℝ, Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1)
    {f g : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1} (hf : Measurable f) (hg : Measurable g) :
    ¬ ∀ x y : Ioo (0 : ℝ) 1, (f x : ℝ) + (g y : ℝ) = j (fractAddIco (h x) y) :=
  no_measurable_sol_fractAddIco_real hh hj hj_lt
    (measurable_subtype_coe.comp hf) (measurable_subtype_coe.comp hg)

end UniformFractionalSumEquations

section JointNonVacuity

private theorem comap_coe_singleton_lt_one (S : Set ℝ) (hS : MeasurableSet S) (c : ℝ) :
    Measure.comap ((↑) : S → ℝ) volume {x : S | (x : ℝ) = c} < 1 := by
  have hzero : Measure.comap ((↑) : S → ℝ) volume {x : S | (x : ℝ) = c} = 0 := by
    rw [(MeasurableEmbedding.subtype_coe hS).comap_apply]
    exact measure_mono_null (t := {c}) (by rintro _ ⟨x, hx, rfl⟩; exact hx) Real.volume_singleton
  rw [hzero]; exact zero_lt_one

/-- Joint satisfiability check for `Papers.arxiv_2105_09804.no_measurable_sol_minDivIoc` using
`Papers.arxiv_2105_09804.doublingUnit` and `(↑) : (0, 1] → ℝ`. -/
theorem joint_nonvacuity_minDivIoc :
    ∃ (h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1) (j : Ioc (0 : ℝ) 1 → ℝ),
      MeasurePreserving h (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
        (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume) ∧
      Measurable j ∧
      (∀ c : ℝ, Measure.comap ((↑) : Ioc (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1) ∧
      (∃ x : Ioo (0 : ℝ) 1, h x ≠ x) ∧
      (∀ (f g : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1), Measurable f → Measurable g →
        ¬ ∀ x y : Ioo (0 : ℝ) 1, (f x : ℝ) + (g y : ℝ) = j (minDivIoc (h x) y)) := by
  have hj_lt := comap_coe_singleton_lt_one (Ioc 0 1) measurableSet_Ioc
  refine ⟨doublingUnit, (↑), measurePreserving_doublingUnit, measurable_subtype_coe, hj_lt,
    ⟨⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩, fun f g hf hg ↦
      no_measurable_sol_minDivIoc measurePreserving_doublingUnit measurable_subtype_coe hj_lt hf hg⟩
  intro heq; have hval := congrArg Subtype.val heq; rw [doublingUnit_def] at hval; norm_num at hval

/-- Joint satisfiability check for `Papers.arxiv_2105_09804.no_measurable_sol_fractAddIco` using
`Papers.arxiv_2105_09804.rotateUnit` at `a = 1 / 3` and `(↑) : [0, 1) → ℝ`. -/
theorem joint_nonvacuity_fractAddIco :
    ∃ (h : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1) (j : Ico (0 : ℝ) 1 → ℝ),
      MeasurePreserving h (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume)
        (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume) ∧
      Measurable j ∧
      (∀ c : ℝ, Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume {x | j x = c} < 1) ∧
      (∃ x : Ioo (0 : ℝ) 1, h x ≠ x) ∧
      (∀ (f g : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1), Measurable f → Measurable g →
        ¬ ∀ x y : Ioo (0 : ℝ) 1, (f x : ℝ) + (g y : ℝ) = j (fractAddIco (h x) y)) := by
  have ha : (1 / 3 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hj_lt := comap_coe_singleton_lt_one (Ico 0 1) measurableSet_Ico
  refine ⟨rotateUnit ha, (↑), measurePreserving_rotateUnit ha, measurable_subtype_coe, hj_lt,
    ⟨⟨1 / 3, by norm_num, by norm_num⟩, ?_⟩, fun f g hf hg ↦
      no_measurable_sol_fractAddIco (measurePreserving_rotateUnit ha) measurable_subtype_coe hj_lt
        hf hg⟩
  intro heq; have hval := congrArg Subtype.val heq; rw [rotateUnit_def ha] at hval; norm_num at hval

end JointNonVacuity

end Papers.arxiv_2105_09804
