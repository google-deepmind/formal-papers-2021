module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayin Liu, "On the dimension of Kakeya
   sets in the first Heisenberg group", arXiv:2106.11937v2 (2021),
   https://arxiv.org/abs/2106.11937, DOI: https://doi.org/10.1090/proc/15914. Original paper
   copyright (c) 2021 Jiayin Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2106_11937.HorizontalSegments

import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import Mathlib.Topology.Compactness.Compact

/-!
# Parameter-Space Regularity and Compact Slice Selection (Claims I–III)

This module formalizes Section 3, Step 1 of `arXiv:2106.11937v2` (*On the Dimension of Kakeya Sets
in the First Heisenberg Group*, by Jiayin Liu) on the quadruple parameter sets `segParams E`
(`L(E)`) and slice sets `segParamsSlice E c` (`L(E, c)`), under standard Lean axioms:

1. **Euclidean parameter projection `proj123`**: projects `(a, b, d, ε) ∈ ℝ⁴` to `(a, b, d) ∈ ℝ³`
   (`EuclideanSpace ℝ (Fin 3)`), proving continuity and that the second coordinate map `x ↦ x 1`
   is `1`-Lipschitz.
2. **Claim I counterexample and repair**: proves
   `not_isOpen_segParamsSlice_of_isOpen`, exhibiting the open Kakeya half-space
   `{w | 0 < coordX w}` for which `segParamsSlice U (1 / 2)` is not open in `ℝ⁴`, and repairs the
   intermediate step via `isGδ_segParamsSlice_of_isOpen` using compact subinterval exhaustion and
   the tube lemma, yielding `claim_I_isGδ_segParamsSlice`.
3. **Countable union decomposition and positive 1-measure slice (`Claim II`)**: proves
   `segParams_eq_iUnion_rat` and `claim_II_exists_hausdorffMeasure_proj123_pos`.
4. **Compact slice-intersection extraction (`Claim III`)**: proves
   `claim_III_exists_compact_subset` and `exists_compact_segParamsSlice_interval` via the analytic
   compact-subset extraction theorem
   `MeasureTheory.exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet`.

## Main declarations

- `Papers.arxiv_2106_11937.proj123`, `Papers.arxiv_2106_11937.continuous_proj123`,
  `Papers.arxiv_2106_11937.lipschitzWith_proj2_of_proj123`.
- `Papers.arxiv_2106_11937.not_isOpen_segParamsSlice_of_isOpen`,
  `Papers.arxiv_2106_11937.isGδ_segParamsSlice_of_isOpen`,
  `Papers.arxiv_2106_11937.claim_I_isGδ_segParamsSlice`.
- `Papers.arxiv_2106_11937.segParams_eq_iUnion_rat`,
  `Papers.arxiv_2106_11937.claim_II_exists_hausdorffMeasure_proj123_pos`.
- `Papers.arxiv_2106_11937.claim_III_exists_compact_subset`,
  `Papers.arxiv_2106_11937.exists_compact_segParamsSlice_interval`.

## Source correspondence

- `Jiayinkakeya.tex` (`arXiv:2106.11937v2`), Section 3, Step 1:
  - Claim I (Eq. (3.2)):
    `isGδ_segParamsSlice_of_isOpen`, `claim_I_isGδ_segParamsSlice`.
  - Claim II (Eq. (3.5), Eq. (3.6), Eq. (3.7)):
    `segParams_eq_iUnion_rat`, `claim_II_exists_hausdorffMeasure_proj123_pos`.
  - Claim III (Eq. (3.8), Eq. (3.9), Eq. (3.10), Eq. (3.11), Eq. (3.12)):
    `claim_III_exists_compact_subset`, `exists_compact_segParamsSlice_interval`.

## Formalization Notes

- `not_isOpen_segParamsSlice_of_isOpen` disproves the intermediate openness assertion for open
  supersets in the proof of Claim I; `isGδ_segParamsSlice_of_isOpen` establishes the valid `G_δ`
  replacement (see `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_11937

/-! ### 1. Euclidean Parameter Projection `proj123` -/

section ParameterProjection

/-- Orthogonal projection `π₁₂₃ : ℝ⁴ → ℝ³` retaining the first three segment parameters
`(a, b, d)` and dropping the endpoint offset `ε`. -/
noncomputable def proj123 (p : ℝ × ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦
    match i with
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2.1)

/-- Definitional unfolding of `proj123`. -/
theorem proj123_def (p : ℝ × ℝ × ℝ × ℝ) :
    proj123 p =
      WithLp.toLp 2 (fun i : Fin 3 ↦
        match i with
        | 0 => p.1
        | 1 => p.2.1
        | 2 => p.2.2.1) := by rfl

@[simp, grind =]
theorem proj123_apply_zero (p : ℝ × ℝ × ℝ × ℝ) : proj123 p 0 = p.1 := by rfl

@[simp, grind =]
theorem proj123_apply_one (p : ℝ × ℝ × ℝ × ℝ) : proj123 p 1 = p.2.1 := by rfl

@[simp, grind =]
theorem proj123_apply_two (p : ℝ × ℝ × ℝ × ℝ) : proj123 p 2 = p.2.2.1 := by rfl

/-- Continuity of the parameter projection `proj123 : ℝ⁴ → EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_proj123 : Continuous proj123 := by
  have hpi : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ fun i : Fin 3 ↦
      match i with
      | 0 => p.1
      | 1 => p.2.1
      | 2 => p.2.2.1) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> fun_prop
  have heq : proj123 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ∘
      fun p : ℝ × ℝ × ℝ × ℝ ↦ fun i : Fin 3 ↦
        match i with
        | 0 => p.1
        | 1 => p.2.1
        | 2 => p.2.2.1 := by
    funext p
    rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi

/-- The second coordinate projection `x ↦ x 1` on `EuclideanSpace ℝ (Fin 3)` is `1`-Lipschitz. -/
theorem lipschitzWith_proj2_of_proj123 :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x - y) 1

/-- Composing the `1`-Lipschitz second coordinate map with `proj123` recovers `p ↦ p.2.1`. -/
theorem proj2_comp_proj123 :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ∘ proj123 =
      fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1 := by
  funext p
  simp

/-- Monotonicity of 1-dimensional Hausdorff measure from the three-parameter projection down to the
slope coordinate. -/
theorem hausdorffMeasure_one_proj2_le_proj123 (S : Set (ℝ × ℝ × ℝ × ℝ)) :
    μH[1] ((fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' S) ≤ μH[1] (proj123 '' S) := by
  have himg : (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' S =
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) '' (proj123 '' S) := by
    rw [← Set.image_comp, proj2_comp_proj123]
  rw [himg]
  have hle := lipschitzWith_proj2_of_proj123.hausdorffMeasure_image_le zero_le_one (proj123 '' S)
  simpa using hle

end ParameterProjection

/-! ### 2. Claim I Counterexample, Open-Set `G_δ` Repair, and Claim I -/

section ClaimI

/-- Claim I counterexample: for the open Kakeya half-space `U = {w | 0 < coordX w}`,
`(0, 0, 0, 0) ∈ segParamsSlice U (1 / 2)` yet `(0, 0, 0, ε') ∉ segParamsSlice U (1 / 2)` for all
`ε' < 0`, so `segParamsSlice U (1 / 2)` is not open in `ℝ⁴`. This also witnesses joint
non-vacuity of `IsOpen`, `IsGδ`, and `IsKakeyaSet` on `TauCeti.HeisenbergGroup.WithKoranyiMetric`.
-/
theorem not_isOpen_segParamsSlice_of_isOpen :
    let U : Set TauCeti.HeisenbergGroup.WithKoranyiMetric := {w | 0 < coordX w}
    (IsOpen U ∧ IsGδ U ∧ IsKakeyaSet U) ∧
      (0, 0, 0, 0) ∈ segParamsSlice U (1 / 2) ∧
      (∀ ε' : ℝ, ε' < 0 → (0, 0, 0, ε') ∉ segParamsSlice U (1 / 2)) ∧
      ¬ IsOpen (segParamsSlice U (1 / 2)) := by
  dsimp only
  set U : Set TauCeti.HeisenbergGroup.WithKoranyiMetric := {w | 0 < coordX w}
  have hU_open : IsOpen U := by
    have hpre : U = coordX ⁻¹' Set.Ioi 0 := rfl
    rw [hpre]
    exact isOpen_Ioi.preimage continuous_coordX
  have hU_gdelta : IsGδ U := hU_open.isGδ
  have hU_kakeya : IsKakeyaSet U := by
    rw [isKakeyaSet_iff]
    intro I hI
    rw [isOriginHorizUnitSegment_iff] at hI
    obtain ⟨u, hu, rfl⟩ := hI
    refine ⟨ofCoords 1 0 0, ?_⟩
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    change 0 < coordX (ofCoords 1 0 0 * ofCoords (τ * u 0) (τ * u 1) 0)
    rw [coordX_mul, coordX_ofCoords, coordX_ofCoords]
    have hτ_abs : |τ| < 1 / 2 := abs_lt.mpr hτ
    have hu0_abs : |u 0| ≤ 1 := by
      have hle : ‖u 0‖ ≤ ‖u‖ := PiLp.norm_apply_le u 0
      rwa [hu, Real.norm_eq_abs] at hle
    have hmul_abs : |τ * u 0| < 1 / 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg τ, abs_nonneg (u 0)]
    linarith [(abs_lt.mp hmul_abs).1]
  have hmem_zero : (0, 0, 0, 0) ∈ segParamsSlice U (1 / 2) := by
    rw [mem_segParamsSlice_iff, mem_segParams_iff]
    have hsqrt3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨⟨⟨by linarith, hsqrt3⟩, ?_⟩, by norm_num, by norm_num⟩
    rw [paramSeg_def]
    rintro _ ⟨s, hs, rfl⟩
    change 0 < coordX (paramLineCurve 0 0 0 s)
    rw [coordX_paramLineCurve]
    exact hs.1
  have hnotmem : ∀ ε' : ℝ, ε' < 0 → (0, 0, 0, ε') ∉ segParamsSlice U (1 / 2) := by
    intro ε' hε' hmem
    rw [mem_segParamsSlice_iff, mem_segParams_iff] at hmem
    let s : ℝ := ε' + min (-ε' / 2) (1 / 2)
    have hmin_pos : 0 < min (-ε' / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hmin_le1 : min (-ε' / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hmin_le2 : min (-ε' / 2) (1 / 2) ≤ -ε' / 2 := min_le_left _ _
    have hs_mem : s ∈ Set.Ioo ε' (ε' + 1 / √((0 : ℝ) ^ 2 + 1)) := by
      refine ⟨by dsimp [s]; linarith, ?_⟩
      have hsqrt1 : √((0 : ℝ) ^ 2 + 1) = 1 := by norm_num
      rw [hsqrt1, div_one]
      dsimp [s]
      linarith
    have hsU : paramLineCurve 0 0 0 s ∈ U :=
      hmem.1.2 (by rw [paramSeg_def]; exact ⟨s, hs_mem, rfl⟩)
    change 0 < coordX (paramLineCurve 0 0 0 s) at hsU
    rw [coordX_paramLineCurve] at hsU
    dsimp [s] at hsU
    linarith
  have hnot_open : ¬ IsOpen (segParamsSlice U (1 / 2)) := by
    intro hopen
    let f : ℝ → ℝ × ℝ × ℝ × ℝ := fun ε' ↦ (0, 0, 0, ε')
    have hf_cont : Continuous f := by fun_prop
    have hf_open : IsOpen (f ⁻¹' segParamsSlice U (1 / 2)) := hopen.preimage hf_cont
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hf_open 0 hmem_zero
    have hball : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      linarith
    exact hnotmem (-(r / 2)) (by linarith) (hr_sub hball)
  exact ⟨⟨hU_open, hU_gdelta, hU_kakeya⟩, hmem_zero, hnotmem, hnot_open⟩

/-- Universal negation of the intermediate openness assertion in Claim I. -/
theorem not_forall_isOpen_segParamsSlice :
    ¬ ∀ (U : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) (c : ℝ),
      IsOpen U → IsGδ U → IsKakeyaSet U → IsOpen (segParamsSlice U c) := by
  intro hall
  obtain ⟨⟨hU_open, hU_gdelta, hU_kakeya⟩, _, _, hnot_open⟩ :=
    not_isOpen_segParamsSlice_of_isOpen
  exact hnot_open (hall _ (1 / 2) hU_open hU_gdelta hU_kakeya)

private lemma paramSeg_eq_image_unit_interval (a b d ε : ℝ) :
    paramSeg a b d ε =
      (fun u : ℝ ↦ paramLineCurve a b d (ε + u / √(b ^ 2 + 1))) '' Set.Ioo 0 1 := by
  have hL_pos : 0 < √(b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  ext w
  simp only [paramSeg_def, mem_image, mem_Ioo]
  constructor
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine ⟨(s - ε) * √(b ^ 2 + 1), ⟨mul_pos (sub_pos.mpr hs1) hL_pos, ?_⟩, ?_⟩
    · have h := mul_lt_mul_of_pos_right hs2 hL_pos
      have hmul : (ε + 1 / √(b ^ 2 + 1)) * √(b ^ 2 + 1) = ε * √(b ^ 2 + 1) + 1 := by
        field_simp [hL_pos.ne']
      linarith
    · congr 1
      field_simp [hL_pos.ne']
      ring
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    refine ⟨ε + u / √(b ^ 2 + 1), ⟨lt_add_of_pos_right ε (div_pos hu1 hL_pos), ?_⟩, rfl⟩
    have hdiv : u / √(b ^ 2 + 1) < 1 / √(b ^ 2 + 1) := div_lt_div_of_pos_right hu2 hL_pos
    linarith

private lemma mem_Ioo_zero_one_iff_exists_Icc {u : ℝ} :
    u ∈ Set.Ioo (0 : ℝ) 1 ↔
      ∃ n : ℕ, u ∈ Set.Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
  constructor
  · rintro ⟨hu0, hu1⟩
    have hm_pos : 0 < min u (1 - u) := lt_min hu0 (sub_pos.mpr hu1)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm_pos
    refine ⟨n, ?_, ?_⟩
    · have h13 : (1 / ((n : ℝ) + 3)) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact h13.trans (hn.le.trans (min_le_left _ _))
    · have h13 : (1 / ((n : ℝ) + 3)) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hle : 1 / ((n : ℝ) + 3) ≤ 1 - u := h13.trans (hn.le.trans (min_le_right _ _))
      linarith
  · rintro ⟨n, hn1, hn2⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    exact ⟨hpos.trans_le hn1, by linarith⟩

/-- Repaired intermediate regularity for Claim I: for every open set
`U ⊆ TauCeti.HeisenbergGroup.WithKoranyiMetric` and `c : ℝ`, `segParamsSlice U c` is a `G_δ` set
in `ℝ⁴` (expressed as a countable intersection of open sets obtained by compact subinterval
exhaustion and the generalized tube lemma). -/
theorem isGδ_segParamsSlice_of_isOpen {U : Set TauCeti.HeisenbergGroup.WithKoranyiMetric}
    (hU : IsOpen U) (c : ℝ) : IsGδ (segParamsSlice U c) := by
  let W₀ : Set (ℝ × ℝ × ℝ × ℝ) :=
    {p | p.2.1 ∈ Set.Ioo (-√3) √3 ∧ p.2.2.2 < c ∧ c < p.2.2.2 + 1 / √(p.2.1 ^ 2 + 1)}
  have hW₀_open : IsOpen W₀ := by
    have hden_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ 1 / √(p.2.1 ^ 2 + 1)) :=
      continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
        fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | p.2.1 ∈ Set.Ioo (-√3) √3} :=
      isOpen_Ioo.preimage (by fun_prop)
    have h2 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | p.2.2.2 < c} :=
      isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | c < p.2.2.2 + 1 / √(p.2.1 ^ 2 + 1)} :=
      isOpen_lt continuous_const ((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2).add
        hden_cont)
    exact h1.inter (h2.inter h3)
  let F : (ℝ × ℝ × ℝ × ℝ) × ℝ → TauCeti.HeisenbergGroup.WithKoranyiMetric :=
    fun x ↦ paramLineCurve x.1.1 x.1.2.1 x.1.2.2.1
      (x.1.2.2.2 + x.2 / √(x.1.2.1 ^ 2 + 1))
  have hF_cont : Continuous F := by
    have harg_cont : Continuous (fun x : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦
        (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2 + x.2 / √(x.1.2.1 ^ 2 + 1))) := by
      have hdiv_cont : Continuous (fun x : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦
          x.2 / √(x.1.2.1 ^ 2 + 1)) :=
        (by fun_prop : Continuous fun x : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦ x.2).div
          (Real.continuous_sqrt.comp (by fun_prop))
          fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
      refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop)
        (Continuous.prodMk (by fun_prop) (Continuous.add (by fun_prop) hdiv_cont)))
    exact continuous_paramLineCurve_uncurry.comp harg_cont
  let K : ℕ → Set ℝ := fun n ↦ Set.Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))
  let W : ℕ → Set (ℝ × ℝ × ℝ × ℝ) := fun n ↦ W₀ ∩ {p | ∀ u ∈ K n, F (p, u) ∈ U}
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n ↦ by
    refine hW₀_open.inter (isOpen_iff_forall_mem_open.mpr fun p₀ hp₀ ↦ ?_)
    have hp₀_sub : ({p₀} : Set (ℝ × ℝ × ℝ × ℝ)) ×ˢ K n ⊆ F ⁻¹' U := by
      rintro ⟨p, u⟩ ⟨hp, hu⟩
      rw [mem_singleton_iff] at hp
      subst hp
      exact hp₀ u hu
    obtain ⟨u, v, hu_open, hv_open, hp₀_u, hKn_v, huv_sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc (hU.preimage hF_cont) hp₀_sub
    refine ⟨u, ?_, hu_open, hp₀_u (mem_singleton p₀)⟩
    intro p hp t ht
    exact huv_sub ⟨hp, hKn_v ht⟩
  have hslice_eq : segParamsSlice U c = ⋂ n : ℕ, W n := by
    ext p
    simp only [mem_segParamsSlice_iff, mem_segParams_iff, mem_iInter, W, mem_inter_iff,
      mem_ofPred_eq, W₀]
    have hsub_iff : paramSeg p.1 p.2.1 p.2.2.1 p.2.2.2 ⊆ U ↔
        ∀ n : ℕ, ∀ u ∈ K n, F (p, u) ∈ U := by
      rw [paramSeg_eq_image_unit_interval]
      constructor
      · intro h n u hu
        exact h ⟨u, mem_Ioo_zero_one_iff_exists_Icc.mpr ⟨n, hu⟩, rfl⟩
      · rintro h _ ⟨u, hu, rfl⟩
        obtain ⟨n, hn⟩ := mem_Ioo_zero_one_iff_exists_Icc.mp hu
        exact h n u hn
    rw [hsub_iff]
    constructor <;> intro h
    · intro n
      exact ⟨⟨h.1.1, h.2⟩, h.1.2 n⟩
    · exact ⟨⟨(h 0).1.1, fun n ↦ (h n).2⟩, (h 0).1.2⟩
  rw [hslice_eq]
  exact IsGδ.iInter_of_isOpen hW_open

/-- **Claim I**: for any `G_δ` set `E ⊆ TauCeti.HeisenbergGroup.WithKoranyiMetric` and `c : ℝ`,
`segParamsSlice E c` is a `G_δ` set in `ℝ⁴`. -/
theorem claim_I_isGδ_segParamsSlice {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric}
    (hE : IsGδ E) (c : ℝ) : IsGδ (segParamsSlice E c) := by
  obtain ⟨U, hU_open, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hE
  have heq : segParamsSlice (⋂ n : ℕ, U n) c = ⋂ n : ℕ, segParamsSlice (U n) c := by
    ext p
    simp only [mem_segParamsSlice_iff, mem_segParams_iff, mem_iInter, subset_iInter_iff]
    constructor <;> intro h
    · intro n
      exact ⟨⟨h.1.1, h.1.2 n⟩, h.2⟩
    · exact ⟨⟨(h 0).1.1, fun n ↦ (h n).1.2⟩, (h 0).2⟩
  rw [heq]
  exact IsGδ.iInter fun n ↦ isGδ_segParamsSlice_of_isOpen (hU_open n) c

end ClaimI

/-! ### 3. Claim II: Rational Slice Exhaustion and Positive 1-Dimensional Measure -/

section ClaimII

/-- Every quadruple in `segParams A` lies in at least one rational vertical slice
`segParamsSlice A (c : ℝ)` (`c ∈ ℚ`). -/
theorem segParams_eq_iUnion_rat (A : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    segParams A = ⋃ c : ℚ, segParamsSlice A (c : ℝ) := by
  ext p
  simp only [mem_iUnion, mem_segParamsSlice_iff]
  constructor
  · intro hp
    have hden_pos : 0 < 1 / √(p.2.1 ^ 2 + 1) :=
      one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (lt_add_of_pos_right p.2.2.2 hden_pos)
    exact ⟨c, hp, hc1, hc2⟩
  · rintro ⟨_, hp, _⟩
    exact hp

private lemma Ioo_sqrt3_subset_proj2_segParams
    {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} (hE : IsKakeyaSet E) :
    Set.Ioo (-√3) √3 ⊆ (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' segParams E := by
  intro b hb
  obtain ⟨q, hq⟩ :=
    (isKakeyaSet_iff.mp hE) (horizUnitSeg b) (isOriginHorizUnitSegment_horizUnitSeg b)
  rw [leftMul_horizUnitSeg] at hq
  refine ⟨(coordY q - b * coordX q, b,
    coordT q + (coordY q - b * coordX q) * coordX q / 2,
    coordX q - 1 / (2 * √(b ^ 2 + 1))), ?_, rfl⟩
  rw [mem_segParams_iff]
  exact ⟨hb, hq⟩

/-- **Claim II**: for every Kakeya set `E ⊆ TauCeti.HeisenbergGroup.WithKoranyiMetric`, there
exists `c₀ : ℝ` such that `0 < μH[1] (proj123 '' segParamsSlice E c₀)`. -/
theorem claim_II_exists_hausdorffMeasure_proj123_pos
    {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} (hE : IsKakeyaSet E) :
    ∃ c₀ : ℝ, 0 < μH[1] (proj123 '' segParamsSlice E c₀) := by
  have hIoo_pos : (0 : ℝ≥0∞) < μH[1] (Set.Ioo (-√3) √3) := by
    rw [hausdorffMeasure_real, Real.volume_Ioo, ENNReal.ofReal_pos]
    have hsqrt3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hproj_pos : 0 < μH[1] ((fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' segParams E) :=
    hIoo_pos.trans_le (measure_mono (Ioo_sqrt3_subset_proj2_segParams hE))
  have hunion : (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' segParams E =
      ⋃ c : ℚ, (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' segParamsSlice E (c : ℝ) := by
    rw [segParams_eq_iUnion_rat, Set.image_iUnion]
  have hex_rat : ∃ c₀ : ℚ,
      0 < μH[1] ((fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' segParamsSlice E (c₀ : ℝ)) := by
    by_contra hall
    push Not at hall
    have hnull : μH[1] ((fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' segParams E) = 0 := by
      rw [hunion]
      exact measure_iUnion_null fun c ↦ le_bot_iff.mp (hall c)
    exact hproj_pos.ne' hnull
  obtain ⟨c₀, hc₀⟩ := hex_rat
  exact ⟨(c₀ : ℝ), hc₀.trans_le (hausdorffMeasure_one_proj2_le_proj123 (segParamsSlice E c₀))⟩

end ClaimII

/-! ### 4. Claim III: Compact Slice-Intersection Extraction -/

section ClaimIII

private lemma one_half_lt_inv_sqrt_sq_add_one {b : ℝ} (hb : b ∈ Set.Ioo (-√3) √3) :
    (1 / 2 : ℝ) < 1 / √(b ^ 2 + 1) := by
  have h := one_half_lt_diam_xProj_paramSeg hb 0 0 0
  have hden_pos : 0 < √(b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hlen_pos : 0 < 1 / √(b ^ 2 + 1) := one_div_pos.mpr hden_pos
  rw [xProj_paramSeg, Real.diam_Ioo (by linarith), sub_zero] at h
  simpa using h

private lemma segParamsSlice_subset_union_quarter
    (A : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) (c₀ : ℝ) :
    segParamsSlice A c₀ ⊆
      (segParamsSlice A c₀ ∩ segParamsSlice A (c₀ - 1 / 4)) ∪
        (segParamsSlice A c₀ ∩ segParamsSlice A (c₀ + 1 / 4)) := by
  intro p hp
  have hp_slice := hp
  rw [mem_segParamsSlice_iff] at hp_slice
  have hp_param := hp_slice.1
  rw [mem_segParams_iff] at hp_param
  have hlen : (1 / 2 : ℝ) < 1 / √(p.2.1 ^ 2 + 1) :=
    one_half_lt_inv_sqrt_sq_add_one hp_param.1
  by_cases hlt : p.2.2.2 < c₀ - 1 / 4
  · refine Or.inl ⟨hp, ?_⟩
    rw [mem_segParamsSlice_iff]
    exact ⟨hp_slice.1, hlt, by linarith [hp_slice.2.2]⟩
  · refine Or.inr ⟨hp, ?_⟩
    rw [mem_segParamsSlice_iff]
    exact ⟨hp_slice.1, by linarith [hp_slice.2.1], by linarith⟩

private lemma segParamsSlice_inter_left_subset
    (A : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) (c₀ : ℝ) :
    ∀ c ∈ Set.Icc (c₀ - 1 / 4) c₀,
      segParamsSlice A c₀ ∩ segParamsSlice A (c₀ - 1 / 4) ⊆ segParamsSlice A c := by
  intro c ⟨hc1, hc2⟩ p ⟨hp0, hpm⟩
  rw [mem_segParamsSlice_iff] at hp0 hpm ⊢
  exact ⟨hp0.1, by linarith [hpm.2.1], by linarith [hp0.2.2]⟩

private lemma segParamsSlice_inter_right_subset
    (A : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) (c₀ : ℝ) :
    ∀ c ∈ Set.Icc c₀ (c₀ + 1 / 4),
      segParamsSlice A c₀ ∩ segParamsSlice A (c₀ + 1 / 4) ⊆ segParamsSlice A c := by
  intro c ⟨hc1, hc2⟩ p ⟨hp0, hpp⟩
  rw [mem_segParamsSlice_iff] at hp0 hpp ⊢
  exact ⟨hp0.1, by linarith [hp0.2.1], by linarith [hpp.2.2]⟩

private lemma exists_isCompact_subset_of_gdelta_inter
    {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} (hE : IsGδ E) (c₀ c₁ : ℝ)
    (hpos : 0 < μH[1] (proj123 '' (segParamsSlice E c₀ ∩ segParamsSlice E c₁))) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact B ∧ B ⊆ proj123 '' (segParamsSlice E c₀ ∩ segParamsSlice E c₁) ∧ 0 < μH[1] B := by
  have hgdelta : IsGδ (segParamsSlice E c₀ ∩ segParamsSlice E c₁) :=
    (claim_I_isGδ_segParamsSlice hE c₀).inter (claim_I_isGδ_segParamsSlice hE c₁)
  have hmeas : MeasurableSet (segParamsSlice E c₀ ∩ segParamsSlice E c₁) := hgdelta.measurableSet
  have han : AnalyticSet (proj123 '' (segParamsSlice E c₀ ∩ segParamsSlice E c₁)) :=
    hmeas.analyticSet.image_of_continuous continuous_proj123
  exact MeasureTheory.exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet
    zero_le_one han hpos

/-- **Claim III**: for any `G_δ` Kakeya set `E ⊆ TauCeti.HeisenbergGroup.WithKoranyiMetric`, there
exist `c₀ : ℝ` and a compact subset `B ⊆ proj123 '' segParamsSlice E c₀` with `0 < μH[1] B`,
`1 ≤ dimH B`, and `B ⊆ proj123 '' segParamsSlice E c` for all `c` in either `[c₀ - 1 / 4, c₀]`
or `[c₀, c₀ + 1 / 4]`. -/
theorem claim_III_exists_compact_subset
    {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} (hE : IsKakeyaSet E) (hGδ : IsGδ E) :
    ∃ c₀ : ℝ, ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact B ∧ B ⊆ proj123 '' segParamsSlice E c₀ ∧
        0 < μH[1] B ∧ 1 ≤ dimH B ∧
        ((∀ c ∈ Set.Icc (c₀ - 1 / 4) c₀, B ⊆ proj123 '' segParamsSlice E c) ∨
          (∀ c ∈ Set.Icc c₀ (c₀ + 1 / 4), B ⊆ proj123 '' segParamsSlice E c)) := by
  obtain ⟨c₀, hc₀_pos⟩ := claim_II_exists_hausdorffMeasure_proj123_pos hE
  let L₁ : Set (ℝ × ℝ × ℝ × ℝ) := segParamsSlice E c₀ ∩ segParamsSlice E (c₀ - 1 / 4)
  let R₁ : Set (ℝ × ℝ × ℝ × ℝ) := segParamsSlice E c₀ ∩ segParamsSlice E (c₀ + 1 / 4)
  have hunion_sub : proj123 '' segParamsSlice E c₀ ⊆ (proj123 '' L₁) ∪ (proj123 '' R₁) := by
    rw [← Set.image_union]
    exact Set.image_mono (segParamsSlice_subset_union_quarter E c₀)
  have hbranch : 0 < μH[1] (proj123 '' L₁) ∨ 0 < μH[1] (proj123 '' R₁) := by
    by_contra hboth
    push Not at hboth
    have hL0 : μH[1] (proj123 '' L₁) = 0 := le_bot_iff.mp hboth.1
    have hR0 : μH[1] (proj123 '' R₁) = 0 := le_bot_iff.mp hboth.2
    have hzero : μH[1] (proj123 '' segParamsSlice E c₀) = 0 := by
      refine le_bot_iff.mp ?_
      calc μH[1] (proj123 '' segParamsSlice E c₀)
          ≤ μH[1] ((proj123 '' L₁) ∪ (proj123 '' R₁)) := measure_mono hunion_sub
        _ ≤ μH[1] (proj123 '' L₁) + μH[1] (proj123 '' R₁) := measure_union_le _ _
        _ = 0 := by rw [hL0, hR0, add_zero]
    exact hc₀_pos.ne' hzero
  rcases hbranch with hL_pos | hR_pos
  · obtain ⟨B, hB_comp, hB_sub, hB_pos⟩ :=
      exists_isCompact_subset_of_gdelta_inter hGδ c₀ (c₀ - 1 / 4) hL_pos
    have hB_dim : 1 ≤ dimH B := by
      have hne : μH[((1 : ℝ≥0) : ℝ)] B ≠ 0 := by simpa using hB_pos.ne'
      simpa using le_dimH_of_hausdorffMeasure_ne_zero hne
    refine ⟨c₀, B, hB_comp, hB_sub.trans (Set.image_mono inter_subset_left), hB_pos, hB_dim,
      Or.inl fun c hc ↦ hB_sub.trans (Set.image_mono (segParamsSlice_inter_left_subset E c₀ c hc))⟩
  · obtain ⟨B, hB_comp, hB_sub, hB_pos⟩ :=
      exists_isCompact_subset_of_gdelta_inter hGδ c₀ (c₀ + 1 / 4) hR_pos
    have hB_dim : 1 ≤ dimH B := by
      have hne : μH[((1 : ℝ≥0) : ℝ)] B ≠ 0 := by simpa using hB_pos.ne'
      simpa using le_dimH_of_hausdorffMeasure_ne_zero hne
    refine ⟨c₀, B, hB_comp, hB_sub.trans (Set.image_mono inter_subset_left), hB_pos, hB_dim,
      Or.inr fun c hc ↦ hB_sub.trans (Set.image_mono (segParamsSlice_inter_right_subset E c₀ c hc))⟩

/-- Interval normalization of Claim III: for any `G_δ` Kakeya set
`E ⊆ TauCeti.HeisenbergGroup.WithKoranyiMetric`, there exist `u < v` and a compact set
`B ⊆ EuclideanSpace ℝ (Fin 3)` with `0 < μH[1] B`, `1 ≤ dimH B`, and
`B ⊆ proj123 '' segParamsSlice E c` for every `c ∈ Set.Icc u v`. -/
theorem exists_compact_segParamsSlice_interval
    {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} (hE : IsKakeyaSet E) (hGδ : IsGδ E) :
    ∃ u v : ℝ, u < v ∧ ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact B ∧ 0 < μH[1] B ∧ 1 ≤ dimH B ∧
        ∀ c ∈ Set.Icc u v, B ⊆ proj123 '' segParamsSlice E c := by
  obtain ⟨c₀, B, hB_comp, _, hB_pos, hB_dim, hbranch⟩ :=
    claim_III_exists_compact_subset hE hGδ
  rcases hbranch with hL | hR
  · exact ⟨c₀ - 1 / 4, c₀, by linarith, B, hB_comp, hB_pos, hB_dim, hL⟩
  · exact ⟨c₀, c₀ + 1 / 4, by linarith, B, hB_comp, hB_pos, hB_dim, hR⟩

end ClaimIII

end Papers.arxiv_2106_11937
