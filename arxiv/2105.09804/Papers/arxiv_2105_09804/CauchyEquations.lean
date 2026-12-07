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

public import PaperLib.Probability.Distributions.CauchyTangent
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Probability.Distributions.DiracCharacterization
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Cauchy Functional Equations

Formalization of Theorem 1.3 (``), the repaired Cauchy–uniform conjugacy
criterion (Section 1, lines 121–123), the Lebesgue-completed extension for the Cauchy equation in
Remark 3.1(ii), and non-identity Cauchy-preserving transformations from Kazuki Okamura,
*"Non-existence of measurable solutions of certain functional equations via probabilistic
approaches"* (`arXiv:2105.09804v1`). All proofs use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_09804.cauchyMeasure_absolutelyContinuous_volume`,
  `Papers.arxiv_2105_09804.volume_absolutelyContinuous_cauchyMeasure`,
  `Papers.arxiv_2105_09804.cauchyMeasure_eq_zero_iff_volume_eq_zero`,
  `Papers.arxiv_2105_09804.nullMeasurableSet_cauchyMeasure_iff`,
  `Papers.arxiv_2105_09804.nullMeasurable_cauchyMeasure_iff`:
  mutual absolute continuity between `cauchyMeasure 0 1` and Lebesgue measure `volume`.
- `Papers.arxiv_2105_09804.measurePreserving_completion_of_nullMeasurable`,
  `Papers.arxiv_2105_09804.lipschitzOnWith_add_div_one_sub_mul_of_le_abs`:
  reusable completion-extension and local-Lipschitz helpers shared across Cauchy-type equations.
- `Papers.arxiv_2105_09804.cauchyMeasure_preserving_iff_arctan_comp_tan`:
  repaired Cauchy–uniform conjugacy criterion recalling
  `ProbabilityTheory.map_cauchyMeasure_eq_self_iff_map_arctan_comp_tan`.
- `Papers.arxiv_2105_09804.exists_ae_const_of_cauchy_add_div`,
  `Papers.arxiv_2105_09804.no_completion_measurable_sol_cauchyAddDiv_of_mul_ne_one`,
  `Papers.arxiv_2105_09804.no_completion_measurable_sol_cauchyAddDiv`,
  `Papers.arxiv_2105_09804.no_nullMeasurable_sol_cauchyAddDiv_of_mul_ne_one`,
  `Papers.arxiv_2105_09804.no_measurable_sol_cauchyAddDiv_of_mul_ne_one`,
  `Papers.arxiv_2105_09804.no_measurable_sol_cauchyAddDiv`:
  a.e.-constancy lemma and non-existence of Borel and Lebesgue measurable solutions of Theorem 1.3
  (``).
- `Papers.arxiv_2105_09804.cauchyNeg`,
  `Papers.arxiv_2105_09804.measurePreserving_cauchyNeg`,
  `Papers.arxiv_2105_09804.joint_nonvacuity_cauchyAddDiv`:
  non-identity Cauchy-preserving map and joint satisfiability witness for Theorem 1.3.

## Source correspondence

- `compare-fe-submit-v2.tex` (`arXiv:2105.09804v1`):
  - Section 1, `` (lines 111–119):
    `Papers.arxiv_2105_09804.no_measurable_sol_cauchyAddDiv_of_mul_ne_one`,
    `Papers.arxiv_2105_09804.no_measurable_sol_cauchyAddDiv`.
  - Section 1, Cauchy–uniform conjugacy criterion (lines 121–123, repaired):
    `Papers.arxiv_2105_09804.cauchyMeasure_preserving_iff_arctan_comp_tan`.
  - Section 3, Remark 3.1(ii) (lines 268–271):
    `Papers.arxiv_2105_09804.cauchyMeasure_eq_zero_iff_volume_eq_zero`,
    `Papers.arxiv_2105_09804.nullMeasurable_cauchyMeasure_iff`,
    `Papers.arxiv_2105_09804.no_completion_measurable_sol_cauchyAddDiv_of_mul_ne_one`,
    `Papers.arxiv_2105_09804.no_completion_measurable_sol_cauchyAddDiv`,
    `Papers.arxiv_2105_09804.no_nullMeasurable_sol_cauchyAddDiv_of_mul_ne_one`.
-/

public section

namespace Papers.arxiv_2105_09804

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
open TauCeti.Probability

section CauchyLebesgueEquivalence

/-- The standard Cauchy measure `cauchyMeasure 0 1` is absolutely continuous with respect to
Lebesgue measure. -/
theorem cauchyMeasure_absolutelyContinuous_volume : cauchyMeasure 0 1 ≪ volume := by
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  exact withDensity_absolutelyContinuous volume (cauchyPDF 0 1)

/-- Lebesgue measure is absolutely continuous with respect to `cauchyMeasure 0 1`. -/
theorem volume_absolutelyContinuous_cauchyMeasure : volume ≪ cauchyMeasure 0 1 := by
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, funext (cauchyPDF_def 0 1)]
  exact absolutelyContinuous_withDensity_ofReal
    (measurable_cauchyPDFReal 0 1).aemeasurable
    (ae_of_all _ fun x ↦ cauchyPDF_pos 0 one_ne_zero x)

/-- A set has `cauchyMeasure 0 1` measure zero if and only if it has Lebesgue measure zero. -/
theorem cauchyMeasure_eq_zero_iff_volume_eq_zero {s : Set ℝ} :
    cauchyMeasure 0 1 s = 0 ↔ volume s = 0 :=
  ⟨fun h ↦ volume_absolutelyContinuous_cauchyMeasure h,
    fun h ↦ cauchyMeasure_absolutelyContinuous_volume h⟩

private theorem ae_cauchyMeasure_iff {p : ℝ → Prop} :
    (∀ᵐ x ∂cauchyMeasure 0 1, p x) ↔ ∀ᵐ x ∂volume, p x := by
  simp only [ae_iff, cauchyMeasure_eq_zero_iff_volume_eq_zero]

/-- Null-measurability of a set coincides for `cauchyMeasure 0 1` and `volume`. -/
theorem nullMeasurableSet_cauchyMeasure_iff {s : Set ℝ} :
    NullMeasurableSet s (cauchyMeasure 0 1) ↔ NullMeasurableSet s volume :=
  ⟨fun ⟨t, htm, hst⟩ ↦ ⟨t, htm, ae_cauchyMeasure_iff.mp hst⟩,
    fun ⟨t, htm, hst⟩ ↦ ⟨t, htm, ae_cauchyMeasure_iff.mpr hst⟩⟩

/-- Null-measurability of a function coincides for `cauchyMeasure 0 1` and `volume`. -/
theorem nullMeasurable_cauchyMeasure_iff {β : Type*} [MeasurableSpace β] {f : ℝ → β} :
    NullMeasurable f (cauchyMeasure 0 1) ↔ NullMeasurable f volume := by
  simp only [NullMeasurable, nullMeasurableSet_cauchyMeasure_iff]

end CauchyLebesgueEquivalence

section CauchyHelpers

/-- A null-measurable self-map preserving a measure `μ` on all measurable sets extends to a
measure-preserving self-map of the completion `μ.completion`. -/
theorem measurePreserving_completion_of_nullMeasurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → α} (hf_nm : NullMeasurable f μ)
    (hf_mp : ∀ s : Set α, MeasurableSet s → μ (f ⁻¹' s) = μ s) :
    @MeasurePreserving (NullMeasurableSpace α μ) (NullMeasurableSpace α μ) _ _ f
      μ.completion μ.completion := by
  let f' : NullMeasurableSpace α μ → NullMeasurableSpace α μ := f
  have hm : @Measurable (NullMeasurableSpace α μ) (NullMeasurableSpace α μ) _ _ f' := by
    intro s hs
    let s' : Set α := s
    have hns : NullMeasurableSet s' μ := hs
    obtain ⟨t, hts, htm, hteq⟩ := hns.exists_measurable_subset_ae_eq
    obtain ⟨u, hsu, hum, hueq⟩ := hns.exists_measurable_superset_ae_eq
    have hnull : μ (u \ t) = 0 := ae_eq_empty.mp ((hueq.diff hteq).trans (by simp))
    have hnull_pre : μ (f ⁻¹' (u \ t)) = 0 := by rw [hf_mp _ (hum.diff htm), hnull]
    have hsub : f ⁻¹' s' \ f ⁻¹' t ⊆ f ⁻¹' (u \ t) := fun _ ⟨hxs, hxt⟩ ↦ ⟨hsu hxs, hxt⟩
    have hdiff_null : μ (f ⁻¹' s' \ f ⁻¹' t) = 0 := measure_mono_null hsub hnull_pre
    obtain ⟨a, ha_sub, ha_m, ha_ae⟩ := (hf_nm htm).exists_measurable_subset_ae_eq
    refine ⟨a, ha_m, (ae_eq_set.2 ⟨?_, ?_⟩).symm⟩
    · exact measure_mono_null (fun _ hx ↦ hx.2 (hts (ha_sub hx.1))) measure_empty
    · have h1 : f ⁻¹' s' \ a ⊆ (f ⁻¹' s' \ f ⁻¹' t) ∪ (f ⁻¹' t \ a) := by
        intro x ⟨hxs, hxa⟩
        by_cases hxt : x ∈ f ⁻¹' t
        · exact Or.inr ⟨hxt, hxa⟩
        · exact Or.inl ⟨hxs, hxt⟩
      have h2 : μ (f ⁻¹' t \ a) = 0 :=
        ae_eq_empty.mp ((ha_ae.symm.diff .rfl).trans (by simp))
      exact measure_mono_null h1 (measure_union_null hdiff_null h2)
  refine ⟨hm, ?_⟩
  ext s hs
  let s' : Set α := s
  have hns : NullMeasurableSet s' μ := hs
  rw [Measure.map_apply hm hs, Measure.coe_completion]
  change μ (f ⁻¹' s') = μ s'
  obtain ⟨t, hts, htm, hteq⟩ := hns.exists_measurable_subset_ae_eq
  obtain ⟨u, hsu, hum, hueq⟩ := hns.exists_measurable_superset_ae_eq
  have hnull : μ (u \ t) = 0 := ae_eq_empty.mp ((hueq.diff hteq).trans (by simp))
  have hft_le : μ (f ⁻¹' t) ≤ μ (f ⁻¹' s') := measure_mono fun _ hx ↦ hts hx
  have hfs_le : μ (f ⁻¹' s') ≤ μ (f ⁻¹' u) := measure_mono fun _ hx ↦ hsu hx
  have hfu_eq : μ (f ⁻¹' u) = μ (f ⁻¹' t) := by
    rw [hf_mp _ hum, hf_mp _ htm]
    have hu_eq : u = t ∪ (u \ t) := (union_sdiff_cancel (hts.trans hsu)).symm
    conv_lhs => rw [hu_eq]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull]; simp))
      (measure_mono subset_union_left)
  calc
    μ (f ⁻¹' s') = μ (f ⁻¹' t) := le_antisymm (hfs_le.trans_eq hfu_eq) hft_le
    _ = μ t := hf_mp _ htm
    _ = μ s' := measure_congr hteq

private theorem forall_lt_gt_volume_pos_of_forall_lt_one {j : ℝ → ℝ} (hj : NullMeasurable j volume)
    (hj_lt : ∀ c : ℝ, volume {x | j x = c} < 1) :
    ∃ c₁ : ℝ, 0 < volume {x | j x < c₁} ∧ 0 < volume {x | c₁ < j x} := by
  have hj_ne : ∀ c : ℝ, volume {x | j x ≠ c} ≠ 0 := by
    intro c hnull
    have hadd := measure_add_measure_compl₀ (s := {x | j x = c}) (μ := volume)
      (hj (MeasurableSet.singleton c))
    have hcompl : ({x | j x = c}ᶜ : Set ℝ) = {x | j x ≠ c} := rfl
    rw [hcompl, hnull, add_zero, Real.volume_univ] at hadd
    exact (hj_lt c).ne_top hadd
  by_contra! hnot
  let L : Set ℝ := {c : ℝ | volume {x | j x < c} = 0}
  let U : Set ℝ := {c : ℝ | volume {x | c < j x} = 0}
  have hcov : L ∪ U = univ := by
    ext c
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true, L, U]
    by_cases hL : volume {x | j x < c} = 0
    · exact Or.inl hL
    · exact Or.inr (nonpos_iff_eq_zero.mp (hnot c (pos_iff_ne_zero.mpr hL)))
  have hL_ne : L.Nonempty := by
    by_contra hLe
    rw [not_nonempty_iff_eq_empty] at hLe
    have hU_all : ∀ n : ℕ, volume {x | -(n : ℝ) < j x} = 0 := fun n ↦ by
      rcases (hcov ▸ mem_univ (-(n : ℝ)) : -(n : ℝ) ∈ L ∪ U) with hnL | hnU
      · exact absurd (hLe ▸ hnL) (notMem_empty _)
      · exact hnU
    have hunion : (univ : Set ℝ) = ⋃ n : ℕ, {x | -(n : ℝ) < j x} := by
      ext x
      simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt (-j x)
      exact ⟨n, by linarith⟩
    exact ENNReal.top_ne_zero (Real.volume_univ ▸ hunion ▸ measure_iUnion_null hU_all)
  have hU_ne : U.Nonempty := by
    by_contra hUe
    rw [not_nonempty_iff_eq_empty] at hUe
    have hL_all : ∀ n : ℕ, volume {x | j x < (n : ℝ)} = 0 := fun n ↦ by
      rcases (hcov ▸ mem_univ (n : ℝ) : (n : ℝ) ∈ L ∪ U) with hnL | hnU
      · exact hnL
      · exact absurd (hUe ▸ hnU) (notMem_empty _)
    have hunion : (univ : Set ℝ) = ⋃ n : ℕ, {x | j x < (n : ℝ)} := by
      ext x
      simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      exact exists_nat_gt (j x)
    exact ENNReal.top_ne_zero (Real.volume_univ ▸ hunion ▸ measure_iUnion_null hL_all)
  have hle : ∀ a ∈ L, ∀ b ∈ U, a ≤ b := by
    intro a ha b hb
    by_contra hba
    rw [not_le] at hba
    have hunion : (univ : Set ℝ) = {x | j x < a} ∪ {x | b < j x} := by
      ext x
      simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
      exact (lt_or_ge (j x) a).imp id (lt_of_lt_of_le hba)
    exact ENNReal.top_ne_zero
      (Real.volume_univ ▸ hunion ▸ measure_union_null ha hb)
  obtain ⟨b₀, hb₀⟩ := hU_ne
  have hbdd : BddAbove L := ⟨b₀, fun a ha ↦ hle a ha b₀ hb₀⟩
  let c₀ : ℝ := sSup L
  have hlt_zero : volume {x | j x < c₀} = 0 := by
    have hunion : {x | j x < c₀} = ⋃ n : ℕ, {x | j x < c₀ - 1 / ((n : ℝ) + 1)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hunion]
    refine measure_iUnion_null fun n ↦ ?_
    have hlt_c : c₀ - 1 / ((n : ℝ) + 1) < c₀ := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨d, hdL, hlt_d⟩ := (lt_csSup_iff hbdd hL_ne).mp hlt_c
    exact measure_mono_null (fun x hx ↦ lt_trans hx hlt_d) hdL
  have hgt_zero : volume {x | c₀ < j x} = 0 := by
    have hunion : {x | c₀ < j x} = ⋃ n : ℕ, {x | c₀ + 1 / ((n : ℝ) + 1) < j x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hunion]
    refine measure_iUnion_null fun n ↦ ?_
    have hnot_L : c₀ + 1 / ((n : ℝ) + 1) ∉ L := fun hmem ↦ by
      linarith [le_csSup hbdd hmem, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rcases (hcov ▸ mem_univ _ : c₀ + 1 / ((n : ℝ) + 1) ∈ L ∪ U) with hL | hU
    · exact (hnot_L hL).elim
    · exact hU
  have hne_eq : {x | j x ≠ c₀} = {x | j x < c₀} ∪ {x | c₀ < j x} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, ne_iff_lt_or_gt]
  exact hj_ne c₀ (hne_eq ▸ measure_union_null hlt_zero hgt_zero)

/-- Explicit Lipschitz constant for the Möbius map `y ↦ (a + y) / (1 - a * y)` on any set `s`
where the denominator satisfies `δ ≤ |1 - a * y|`. -/
theorem lipschitzOnWith_add_div_one_sub_mul_of_le_abs {a δ : ℝ} (hδ : 0 < δ) {s : Set ℝ}
    (hs : ∀ y ∈ s, δ ≤ |1 - a * y|) :
    LipschitzOnWith ⟨(1 + a ^ 2) / δ ^ 2, by positivity⟩
      (fun y : ℝ ↦ (a + y) / (1 - a * y)) s := by
  let K : ℝ≥0 := ⟨(1 + a ^ 2) / δ ^ 2, by positivity⟩
  have hK : (K : ℝ) = (1 + a ^ 2) / δ ^ 2 := rfl
  change LipschitzOnWith K (fun y : ℝ ↦ (a + y) / (1 - a * y)) s
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg),
    Real.dist_eq, Real.dist_eq, hK]
  have hx0 : 1 - a * x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ (hs x hx))
  have hy0 : 1 - a * y ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ (hs y hy))
  have hdiff : (a + x) / (1 - a * x) - (a + y) / (1 - a * y) =
      ((1 + a ^ 2) * (x - y)) / ((1 - a * x) * (1 - a * y)) := by
    field_simp [hx0, hy0]; ring
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 + a ^ 2)]
  have hden : δ ^ 2 ≤ |1 - a * x| * |1 - a * y| := by
    rw [sq]
    exact mul_le_mul (hs x hx) (hs y hy) hδ.le (abs_nonneg _)
  rw [div_eq_mul_inv, show ((1 + a ^ 2) / δ ^ 2) * |x - y| =
    ((1 + a ^ 2) * |x - y|) * (δ ^ 2)⁻¹ by ring]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hδ) hden) (by positivity)

private theorem volume_image_add_div_one_sub_mul_eq_zero (a : ℝ) {E : Set ℝ}
    (hE : volume E = 0) :
    volume ((fun y : ℝ ↦ (a + y) / (1 - a * y)) '' (E ∩ {y : ℝ | a * y ≠ 1})) = 0 := by
  by_cases ha : a = 0
  · subst ha
    have hfun : (fun y : ℝ ↦ (0 + y) / (1 - 0 * y)) = id := by ext y; simp
    rw [hfun, image_id]
    exact measure_mono_null inter_subset_left hE
  · let S_n (n : ℕ) : Set ℝ :=
      Icc (1 / a - ((n : ℝ) + 1)) (1 / a - 1 / ((n : ℝ) + 1)) ∪
        Icc (1 / a + 1 / ((n : ℝ) + 1)) (1 / a + ((n : ℝ) + 1))
    have hcov : {y : ℝ | a * y ≠ 1} = ⋃ n : ℕ, S_n n := by
      ext y
      simp only [mem_ofPred_eq, ne_eq, mem_iUnion, mem_union, mem_Icc, S_n]
      constructor
      · intro hay
        have hne : y ≠ 1 / a := fun heq ↦ hay (by rw [heq, mul_one_div_cancel ha])
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (abs_sub_pos.mpr hne)
        obtain ⟨n₂, hn₂⟩ := exists_nat_gt |y - 1 / a|
        let N : ℕ := max n₁ n₂
        have hlo : 1 / ((N : ℝ) + 1) ≤ |y - 1 / a| :=
          (one_div_le_one_div_of_le (by positivity)
            (by gcongr; exact_mod_cast le_max_left n₁ n₂)).trans hn₁.le
        have hhi : |y - 1 / a| ≤ (N : ℝ) + 1 :=
          hn₂.le.trans (by
            have : (n₂ : ℝ) ≤ N := by exact_mod_cast le_max_right n₁ n₂
            linarith)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr hlt)] at hlo hhi
          exact ⟨N, Or.inl ⟨by linarith, by linarith⟩⟩
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hlo hhi
          exact ⟨N, Or.inr ⟨by linarith, by linarith⟩⟩
      · rintro ⟨n, ⟨_, hhi⟩ | ⟨hlo, _⟩⟩ hay
        · have hy : y = 1 / a := by field_simp [ha] at hay ⊢; linarith
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        · have hy : y = 1 / a := by field_simp [ha] at hay ⊢; linarith
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [hcov, inter_iUnion, image_iUnion]
    refine measure_iUnion_null fun n ↦ ?_
    let δ : ℝ := |a| / ((n : ℝ) + 1)
    have hδ : 0 < δ := div_pos (abs_pos.mpr ha) (by positivity)
    have hLip : LipschitzOnWith ⟨(1 + a ^ 2) / δ ^ 2, by positivity⟩
        (fun y : ℝ ↦ (a + y) / (1 - a * y)) (S_n n) := by
      refine lipschitzOnWith_add_div_one_sub_mul_of_le_abs hδ fun y hy ↦ ?_
      have hfactor : 1 - a * y = a * (1 / a - y) := by field_simp [ha]
      rw [hfactor, abs_mul]
      have hy_dist : 1 / ((n : ℝ) + 1) ≤ |1 / a - y| := by
        have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rcases hy with ⟨_, hhi⟩ | ⟨hlo, _⟩
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      calc
        δ = |a| * (1 / ((n : ℝ) + 1)) := by ring
        _ ≤ |a| * |1 / a - y| := mul_le_mul_of_nonneg_left hy_dist (abs_nonneg a)
    exact (hLip.mono inter_subset_right).addHaar_image_eq_zero volume volume le_rfl
      (measure_mono_null inter_subset_left hE)

/-- Conjugacy criterion for maps preserving the standard Cauchy measure: an a.e.-measurable
self-map `f : ℝ → ℝ` preserves `cauchyMeasure 0 1` if and only if
`z ↦ Real.arctan (f (Real.tan z))` preserves `uniformMeasure (-(π / 2)) (π / 2)`. -/
theorem cauchyMeasure_preserving_iff_arctan_comp_tan {f : ℝ → ℝ}
    (hf : AEMeasurable f (cauchyMeasure 0 1)) :
    (cauchyMeasure 0 1).map f = cauchyMeasure 0 1 ↔
      (uniformMeasure (-(π / 2)) (π / 2)).map (fun z ↦ Real.arctan (f (Real.tan z))) =
        uniformMeasure (-(π / 2)) (π / 2) :=
  map_cauchyMeasure_eq_self_iff_map_arctan_comp_tan hf

/-- Intermediate probabilistic constancy lemma: if `h` preserves the completed standard Cauchy
measure and Lebesgue null-measurable functions `f, g, j : ℝ → ℝ` satisfy
`f x + g y = j ((h x + y) / (1 - h x * y))` whenever `h x * y ≠ 1`, then `g` is almost everywhere
constant with respect to Lebesgue measure. -/
theorem exists_ae_const_of_cauchy_add_div
    {h : ℝ → ℝ}
    (hh : @MeasurePreserving (NullMeasurableSpace ℝ (cauchyMeasure 0 1))
      (NullMeasurableSpace ℝ (cauchyMeasure 0 1)) _ _ h
      (cauchyMeasure 0 1).completion (cauchyMeasure 0 1).completion)
    {j : ℝ → ℝ} (hj : NullMeasurable j volume)
    {f g : ℝ → ℝ} (hf : NullMeasurable f volume) (hg : NullMeasurable g volume)
    (heq : ∀ x y : ℝ, h x * y ≠ 1 → f x + g y = j ((h x + y) / (1 - h x * y))) :
    ∃ c₀ : ℝ, volume {y | g y ≠ c₀} = 0 := by
  let γ : Measure ℝ := cauchyMeasure 0 1
  let Ω₀ := NullMeasurableSpace ℝ γ
  let P : Measure (Ω₀ × Ω₀) := γ.completion.prod γ.completion
  have hγ_prob : IsProbabilityMeasure γ.completion :=
    ⟨by change γ.completion (univ : Set ℝ) = 1; rw [Measure.coe_completion, measure_univ]⟩
  let h' : Ω₀ → Ω₀ := h
  have hh' : @MeasurePreserving Ω₀ Ω₀ _ _ h' γ.completion γ.completion := hh
  let coeR : Ω₀ → ℝ := id
  have hcoe_meas : @Measurable Ω₀ ℝ _ _ coeR :=
    (measurable_id : Measurable (id : ℝ → ℝ)).nullMeasurable.measurable'
  have hcoe_h_meas : @Measurable Ω₀ ℝ _ _ (coeR ∘ h') := hcoe_meas.comp hh'.measurable
  have hcoe_map : @Measure.map Ω₀ ℝ _ _ coeR γ.completion = γ := by
    ext s hs
    rw [Measure.map_apply hcoe_meas hs, Measure.coe_completion]
    rfl
  let X : Ω₀ × Ω₀ → ℝ := fun p ↦ coeR (h' p.1)
  let Y : Ω₀ × Ω₀ → ℝ := fun p ↦ coeR p.2
  have hX_law : HasLaw X γ P := by
    refine ⟨(hcoe_h_meas.comp (@measurable_fst Ω₀ Ω₀ _ _)).aemeasurable, ?_⟩
    change P.map ((coeR ∘ h') ∘ (@Prod.fst Ω₀ Ω₀)) = γ
    rw [← Measure.map_map hcoe_h_meas (@measurable_fst Ω₀ Ω₀ _ _),
      (@measurePreserving_fst Ω₀ Ω₀ _ _ γ.completion γ.completion).map_eq,
      ← Measure.map_map hcoe_meas hh'.measurable, hh'.map_eq, hcoe_map]
  have hY_law : HasLaw Y γ P := by
    refine ⟨(hcoe_meas.comp (@measurable_snd Ω₀ Ω₀ _ _)).aemeasurable, ?_⟩
    change P.map (coeR ∘ (@Prod.snd Ω₀ Ω₀)) = γ
    rw [← Measure.map_map hcoe_meas (@measurable_snd Ω₀ Ω₀ _ _),
      (@measurePreserving_snd Ω₀ Ω₀ _ _ γ.completion γ.completion).map_eq, hcoe_map]
  have hXY : X ⟂ᵢ[P] Y := indepFun_prod hcoe_h_meas hcoe_meas
  let W : Ω₀ × Ω₀ → ℝ := fun p ↦ (X p + Y p) / (1 - X p * Y p)
  have hW_law : HasLaw W γ P := hXY.hasLaw_add_div_one_sub_mul_of_cauchyMeasure hX_law hY_law
  have hWY_ind : W ⟂ᵢ[P] Y := hXY.indepFun_add_div_one_sub_mul_of_cauchyMeasure hX_law hY_law
  have hj_γ : NullMeasurable j γ := nullMeasurable_cauchyMeasure_iff.mpr hj
  have hf_γ : NullMeasurable f γ := nullMeasurable_cauchyMeasure_iff.mpr hf
  have hg_γ : NullMeasurable g γ := nullMeasurable_cauchyMeasure_iff.mpr hg
  let J : ℝ → ℝ := hj_γ.aemeasurable.mk j
  let G : ℝ → ℝ := hg_γ.aemeasurable.mk g
  have hJ_meas : Measurable J := hj_γ.aemeasurable.measurable_mk
  have hG_meas : Measurable G := hg_γ.aemeasurable.measurable_mk
  have hW_meas : @Measurable (Ω₀ × Ω₀) ℝ _ _ W := by
    have hX_m : @Measurable (Ω₀ × Ω₀) ℝ _ _ X := hcoe_h_meas.comp (@measurable_fst Ω₀ Ω₀ _ _)
    have hY_m : @Measurable (Ω₀ × Ω₀) ℝ _ _ Y := hcoe_meas.comp (@measurable_snd Ω₀ Ω₀ _ _)
    exact (hX_m.add hY_m).div (measurable_const.sub (hX_m.mul hY_m))
  have hW_mp : @MeasurePreserving (Ω₀ × Ω₀) ℝ _ _ W P γ := ⟨hW_meas, hW_law.map_eq⟩
  have hY_mp : @MeasurePreserving (Ω₀ × Ω₀) ℝ _ _ Y P γ :=
    ⟨hcoe_meas.comp (@measurable_snd Ω₀ Ω₀ _ _), hY_law.map_eq⟩
  have hWJ_ae : (fun p ↦ J (W p)) =ᵐ[P] (fun p ↦ j (W p)) :=
    (hW_mp.quasiMeasurePreserving.ae hj_γ.aemeasurable.ae_eq_mk).mono fun _ hp ↦ hp.symm
  have hYG_ae : (fun p ↦ G (Y p)) =ᵐ[P] (fun p ↦ g (Y p)) :=
    (hY_mp.quasiMeasurePreserving.ae hg_γ.aemeasurable.ae_eq_mk).mono fun _ hp ↦ hp.symm
  let S_bad : Set (Ω₀ × Ω₀) := {p : Ω₀ × Ω₀ | coeR (h' p.1) * coeR p.2 = 1}
  have hS_bad_meas : @MeasurableSet (Ω₀ × Ω₀) _ S_bad :=
    ((hcoe_h_meas.comp (@measurable_fst Ω₀ Ω₀ _ _)).mul
      (hcoe_meas.comp (@measurable_snd Ω₀ Ω₀ _ _))) (MeasurableSet.singleton 1)
  have hS_bad_null : P S_bad = 0 := by
    rw [Measure.measure_prod_null hS_bad_meas]
    refine ae_of_all _ fun x ↦ ?_
    have hsub : Prod.mk x ⁻¹' S_bad ⊆ coeR ⁻¹' {(coeR (h' x))⁻¹} := by
      intro y hy
      rw [mem_preimage, mem_ofPred_eq] at hy
      rw [mem_preimage, mem_singleton_iff]
      exact eq_inv_of_mul_eq_one_right hy
    have hsing : γ.completion (coeR ⁻¹' {(coeR (h' x))⁻¹}) = 0 := by
      rw [← Measure.map_apply hcoe_meas (MeasurableSet.singleton _), hcoe_map,
        cauchyMeasure_eq_zero_iff_volume_eq_zero]
      exact Real.volume_singleton
    exact measure_mono_null hsub hsing
  have h_ae_ne : ∀ᵐ p ∂P, h p.1 * p.2 ≠ 1 :=
    (measure_eq_zero_iff_ae_notMem.mp hS_bad_null).mono fun _ hp ↦ hp
  let f' : Ω₀ → ℝ := f
  let g' : Ω₀ → ℝ := g
  have hf'_meas : @Measurable Ω₀ ℝ _ _ f' := hf_γ.measurable'
  have hg'_meas : @Measurable Ω₀ ℝ _ _ g' := hg_γ.measurable'
  let FX : Ω₀ × Ω₀ → ℝ := fun p ↦ f' p.1
  let GY : Ω₀ × Ω₀ → ℝ := fun p ↦ g' p.2
  have hFX_GY_ind : FX ⟂ᵢ[P] GY := indepFun_prod hf'_meas hg'_meas
  have h_eq_ae : (fun p ↦ J (W p)) =ᵐ[P] (fun p ↦ FX p + GY p) := by
    filter_upwards [hWJ_ae, h_ae_ne] with p hpW hpne
    exact hpW.trans (heq p.1 p.2 hpne).symm
  have hadd_ind : (fun p ↦ FX p + GY p) ⟂ᵢ[P] GY :=
    (hWY_ind.comp hJ_meas hG_meas).congr h_eq_ae hYG_ae
  obtain ⟨c₀, hc₀⟩ := hFX_GY_ind.exists_ae_eq_const_of_fun_add_left
    (hf'_meas.comp (@measurable_fst Ω₀ Ω₀ _ _)).aemeasurable
    (hg'_meas.comp (@measurable_snd Ω₀ Ω₀ _ _)).aemeasurable hadd_ind
  refine ⟨c₀, ?_⟩
  let S_g : Set Ω₀ := {y : Ω₀ | g' y ≠ c₀}
  have hS_meas : @MeasurableSet Ω₀ _ S_g := hg'_meas (MeasurableSet.singleton c₀).compl
  have hpre : (@Prod.snd Ω₀ Ω₀) ⁻¹' S_g = {p : Ω₀ × Ω₀ | GY p ≠ c₀} := rfl
  have hsnd_mp : @MeasurePreserving (Ω₀ × Ω₀) Ω₀ _ _ (@Prod.snd Ω₀ Ω₀) P γ.completion :=
    measurePreserving_snd (μ := γ.completion) (ν := γ.completion)
  rw [← cauchyMeasure_eq_zero_iff_volume_eq_zero]
  change γ.completion S_g = 0
  rw [← hsnd_mp.measure_preimage hS_meas.nullMeasurableSet, hpre]
  exact ae_iff.mp hc₀

end CauchyHelpers

section CauchyEquations

/-- Completion-measurable non-existence of solutions for the Cauchy addition-division equation:
there are no Lebesgue-measurable solutions `f, g : ℝ → ℝ` of
`f x + g y = j ((h x + y) / (1 - h x * y))` away from the pole `h x * y = 1` when `h` preserves
the completed standard Cauchy measure and `j` takes every value with Lebesgue measure `< 1`. -/
theorem no_completion_measurable_sol_cauchyAddDiv_of_mul_ne_one
    {h : ℝ → ℝ}
    (hh : @MeasurePreserving (NullMeasurableSpace ℝ (cauchyMeasure 0 1))
      (NullMeasurableSpace ℝ (cauchyMeasure 0 1)) _ _ h
      (cauchyMeasure 0 1).completion (cauchyMeasure 0 1).completion)
    {j : ℝ → ℝ} (hj : NullMeasurable j volume) (hj_lt : ∀ c : ℝ, volume {x | j x = c} < 1)
    {f g : ℝ → ℝ} (hf : NullMeasurable f volume) (hg : NullMeasurable g volume) :
    ¬ ∀ x y : ℝ, h x * y ≠ 1 → f x + g y = j ((h x + y) / (1 - h x * y)) := by
  intro heq
  obtain ⟨c₀, hg_null⟩ := exists_ae_const_of_cauchy_add_div hh hj hf hg heq
  obtain ⟨c₁, hc₁_lt, hc₁_gt⟩ := forall_lt_gt_volume_pos_of_forall_lt_one hj hj_lt
  let x₀ : ℝ := 0
  let a : ℝ := h x₀
  let H : ℝ → ℝ := fun y ↦ (a + y) / (1 - a * y)
  let E : Set ℝ := {y : ℝ | g y ≠ c₀}
  let bad : Set ℝ := H '' (E ∩ {y : ℝ | a * y ≠ 1}) ∪ (if a = 0 then ∅ else {-(1 / a)})
  have hbad_null : volume bad = 0 := by
    refine measure_union_null (volume_image_add_div_one_sub_mul_eq_zero a hg_null) ?_
    split_ifs
    · exact measure_empty
    · exact Real.volume_singleton
  have hpick : ∀ {s : Set ℝ}, 0 < volume s → ∃ z ∈ s, f x₀ + c₀ = j z := by
    intro s hs
    have hne : (s \ bad).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
      exact hs.ne' (measure_mono_null hemp hbad_null)
    obtain ⟨z, hzs, hz_bad⟩ := hne
    have hz_img : z ∈ H '' {y : ℝ | a * y ≠ 1} := by
      rw [image_add_div_one_sub_mul a]
      split_ifs with ha
      · exact mem_univ z
      · exact fun hEq ↦ hz_bad (Or.inr (by simp [ha, hEq]))
    obtain ⟨y, hy_ne, hy_eq⟩ := hz_img
    have hgy : g y = c₀ := by
      by_contra hne
      exact hz_bad (Or.inl ⟨y, ⟨hne, hy_ne⟩, hy_eq⟩)
    exact ⟨z, hzs, by rw [← hgy, ← hy_eq]; exact heq x₀ y hy_ne⟩
  obtain ⟨z₁, hz₁_lt, heq₁⟩ := hpick hc₁_lt
  obtain ⟨z₂, hz₂_gt, heq₂⟩ := hpick hc₁_gt
  linarith [show j z₁ < c₁ from hz₁_lt, show c₁ < j z₂ from hz₂_gt]

/-- Literal all-`(x, y)` completion-measurable non-existence of solutions for the Cauchy
addition-division equation `f x + g y = j ((h x + y) / (1 - h x * y))`. -/
theorem no_completion_measurable_sol_cauchyAddDiv
    {h : ℝ → ℝ}
    (hh : @MeasurePreserving (NullMeasurableSpace ℝ (cauchyMeasure 0 1))
      (NullMeasurableSpace ℝ (cauchyMeasure 0 1)) _ _ h
      (cauchyMeasure 0 1).completion (cauchyMeasure 0 1).completion)
    {j : ℝ → ℝ} (hj : NullMeasurable j volume) (hj_lt : ∀ c : ℝ, volume {x | j x = c} < 1)
    {f g : ℝ → ℝ} (hf : NullMeasurable f volume) (hg : NullMeasurable g volume) :
    ¬ ∀ x y : ℝ, f x + g y = j ((h x + y) / (1 - h x * y)) :=
  fun heq ↦ no_completion_measurable_sol_cauchyAddDiv_of_mul_ne_one hh hj hj_lt hf hg
    fun x y _ ↦ heq x y

/-- Null-measurable non-existence of solutions for the Cauchy addition-division equation: when
`h : ℝ → ℝ` is Lebesgue null-measurable and preserves `cauchyMeasure 0 1` on Borel sets, and
`j, f, g` are null-measurable with `volume {j = c} < 1` for every `c`, there is no solution of
`f x + g y = j ((h x + y) / (1 - h x * y))` away from `h x * y = 1`. -/
theorem no_nullMeasurable_sol_cauchyAddDiv_of_mul_ne_one
    {h : ℝ → ℝ} (hh_nm : NullMeasurable h volume)
    (hh_mp : ∀ s : Set ℝ, MeasurableSet s → cauchyMeasure 0 1 (h ⁻¹' s) = cauchyMeasure 0 1 s)
    {j : ℝ → ℝ} (hj : NullMeasurable j volume) (hj_lt : ∀ c : ℝ, volume {x | j x = c} < 1)
    {f g : ℝ → ℝ} (hf : NullMeasurable f volume) (hg : NullMeasurable g volume) :
    ¬ ∀ x y : ℝ, h x * y ≠ 1 → f x + g y = j ((h x + y) / (1 - h x * y)) :=
  no_completion_measurable_sol_cauchyAddDiv_of_mul_ne_one
    (measurePreserving_completion_of_nullMeasurable (nullMeasurable_cauchyMeasure_iff.mpr hh_nm)
      hh_mp)
    hj hj_lt hf hg

/-- Pole-guarded Borel non-existence of solutions for the Cauchy addition-division equation: if
`h : ℝ → ℝ` preserves the standard Cauchy measure and `j : ℝ → ℝ` is Borel measurable with
`volume {x | j x = c} < 1` for every `c : ℝ`, then there are no Borel measurable functions
`f, g : ℝ → ℝ` satisfying `f x + g y = j ((h x + y) / (1 - h x * y))` whenever `h x * y ≠ 1`. -/
theorem no_measurable_sol_cauchyAddDiv_of_mul_ne_one
    {h : ℝ → ℝ} (hh : MeasurePreserving h (cauchyMeasure 0 1) (cauchyMeasure 0 1))
    {j : ℝ → ℝ} (hj : Measurable j) (hj_lt : ∀ c : ℝ, volume {x | j x = c} < 1)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ¬ ∀ x y : ℝ, h x * y ≠ 1 → f x + g y = j ((h x + y) / (1 - h x * y)) :=
  no_nullMeasurable_sol_cauchyAddDiv_of_mul_ne_one hh.measurable.nullMeasurable
    (fun _ hs ↦ hh.measure_preimage hs.nullMeasurableSet)
    hj.nullMeasurable hj_lt hf.nullMeasurable hg.nullMeasurable

/-- Literal all-`(x, y)` Borel non-existence of solutions for the Cauchy addition-division equation,
obtained by specializing `Papers.arxiv_2105_09804.no_measurable_sol_cauchyAddDiv_of_mul_ne_one`.
-/
theorem no_measurable_sol_cauchyAddDiv
    {h : ℝ → ℝ} (hh : MeasurePreserving h (cauchyMeasure 0 1) (cauchyMeasure 0 1))
    {j : ℝ → ℝ} (hj : Measurable j) (hj_lt : ∀ c : ℝ, volume {x | j x = c} < 1)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ¬ ∀ x y : ℝ, f x + g y = j ((h x + y) / (1 - h x * y)) :=
  fun heq ↦ no_measurable_sol_cauchyAddDiv_of_mul_ne_one hh hj hj_lt hf hg fun x y _ ↦ heq x y

/-- Negation `x ↦ -x` on `ℝ`, a non-identity transformation preserving `cauchyMeasure 0 1`. -/
def cauchyNeg (x : ℝ) : ℝ := -x

/-- Definitional formula for `Papers.arxiv_2105_09804.cauchyNeg`. -/
lemma cauchyNeg_def (x : ℝ) : cauchyNeg x = -x := by
  change -x = -x
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_09804.cauchyNeg`. -/
@[simp, grind =]
theorem cauchyNeg_apply (x : ℝ) : cauchyNeg x = -x := by
  change -x = -x
  rfl

/-- Negation `Papers.arxiv_2105_09804.cauchyNeg` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_cauchyNeg : Measurable cauchyNeg := measurable_neg

/-- Negation `Papers.arxiv_2105_09804.cauchyNeg` preserves the standard Cauchy measure via the
tangent/arctan conjugacy with negation on `(-π / 2, π / 2)`. -/
theorem measurePreserving_cauchyNeg :
    MeasurePreserving cauchyNeg (cauchyMeasure 0 1) (cauchyMeasure 0 1) := by
  refine ⟨measurable_cauchyNeg, map_cauchyMeasure_eq_self_of_map_arctan_comp_tan
    measurable_cauchyNeg.aemeasurable ?_⟩
  rw [show (fun z : ℝ ↦ Real.arctan (cauchyNeg (Real.tan z))) = fun z ↦ Real.arctan (-Real.tan z)
    from rfl]
  simp_rw [Real.arctan_neg]
  have h_ae : (fun z : ℝ ↦ -Real.arctan (Real.tan z)) =ᵐ[uniformMeasure (-(π / 2)) (π / 2)]
      fun z ↦ -z := by
    rw [uniformMeasure_eq_smul, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.arctan_tan hz.1 hz.2]
  rw [Measure.map_congr h_ae]
  ext s hs
  rw [Measure.map_apply measurable_neg hs, uniformMeasure_eq_smul,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, _root_.smul_apply, smul_eq_mul,
    _root_.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ioo,
    Measure.restrict_apply' measurableSet_Ioo]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' s ∩ Ioo (-(π / 2)) (π / 2) =
      (Neg.neg : ℝ → ℝ) ⁻¹' (s ∩ Ioo (-(π / 2)) (π / 2)) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Ioo),
    Measure.map_neg_eq_self]

/-- Joint satisfiability check for the Cauchy addition-division equation: `cauchyNeg` and `id`
jointly inhabit all hypotheses of
`Papers.arxiv_2105_09804.no_measurable_sol_cauchyAddDiv_of_mul_ne_one`. -/
theorem joint_nonvacuity_cauchyAddDiv :
    ∃ (h : ℝ → ℝ) (j : ℝ → ℝ),
      MeasurePreserving h (cauchyMeasure 0 1) (cauchyMeasure 0 1) ∧
      Measurable j ∧
      (∀ c : ℝ, volume {x | j x = c} < 1) ∧
      (∃ x : ℝ, h x ≠ x) ∧
      (∀ f g : ℝ → ℝ, Measurable f → Measurable g →
        ¬ ∀ x y : ℝ, h x * y ≠ 1 → f x + g y = j ((h x + y) / (1 - h x * y))) := by
  have hj_lt : ∀ c : ℝ, volume {x : ℝ | id x = c} < 1 := by
    intro c
    have hsing : {x : ℝ | id x = c} = {c} := rfl
    rw [hsing, Real.volume_singleton]
    exact zero_lt_one
  refine ⟨cauchyNeg, id, measurePreserving_cauchyNeg, measurable_id, hj_lt, ⟨1, by norm_num⟩,
    fun f g hf hg ↦ no_measurable_sol_cauchyAddDiv_of_mul_ne_one measurePreserving_cauchyNeg
      measurable_id hj_lt hf hg⟩

end CauchyEquations

end Papers.arxiv_2105_09804
