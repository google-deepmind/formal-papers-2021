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

public import PaperLib.MeasureTheory.Geometric.EilenbergCoarea
public import PaperLib.MeasureTheory.Geometric.RestrictedProjection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2106_11937.Sharpness
public import Papers.arxiv_2106_11937.Step1Claims

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Duality Principle, Cone Rotation, and Main Theorem 1.2

This module completes Section 2 (`Theorem 2.3`, `Theorem 2.4`) and Section 3 (`Step 2`, `Step 3`,
and `Theorem 1.2`) of `arXiv:2106.11937v2` (*On the Dimension of Kakeya Sets in the First Heisenberg
Group*, by Jiayin Liu):

1. **Paper-level Preliminaries (`Theorem 2.3` and `Theorem 2.4`)**: provides faithful paper-level
   theorems `thm_2_3_marstrand_restricted_projection` and `thm_2_4_eilenberg_harrold_coarea`.
2. **Step 2 — Duality Principle (Eq. (3.13), Eq. (3.14), Eq. (3.15), Eq. (3.16))**:
   defines the vertical slice subset `dualSliceSet B c` (`E_c`), its left translate
   `translatedDualSliceSet B c` (`E_c^1`) inside the `{yot}`-plane, the `1`-Lipschitz vertical
   projection `vertAxisProj` (`φ : (0, y, t) ↦ (0, 0, t)` on `{x = 0}`), the cone-parabola vector
   `coneParabolaVec c = (-c, -c² / 2, 1)`, the cone `cone1 = {x² = -2 y z}`, and the unit spherical
   arc `coneUnitArc c`, identifying `φ(E_c^1)` with the scaled orthogonal projection of `B` along
   `coneParabolaVec c`.
3. **Step 3 — Cone Rotation, Vertical Snowflaking, and Conclusion (Eq. (3.17), `Theorem 1.2`)**:
   constructs the orthogonal linear isometry `coneRot : ℝ³ ≃ₗᵢ[ℝ] ℝ³` mapping `cone1` onto
   `cone2 = {x² + y² = z²}` and `coneUnitArc c` to `kovConeCurve (coneAngle c)` where
   `coneAngle c = π / 2 + 2 arctan(c / √2)`, proves Lebesgue null-set pullback along `coneAngle`,
   establishes vertical-axis Korányi dimension doubling `dimH_vertAxis_image`
   (`dimH (vertAxis '' S) = 2 * dimH S`), deduces slice dimension `≥ 2` a.e. on `[u, v]` via
   Käenmäki–Orponen–Venieri restricted projection, and applies Eilenberg–Harrold coarea to conclude
   `three_le_dimH_of_isKakeyaSet`, `thm_1_2_kakeya_dimH`, and `thm_1_2_kakeya_dimH_crHeisenbergOne`.

## Main declarations

- `Papers.arxiv_2106_11937.thm_2_3_marstrand_restricted_projection`,
  `Papers.arxiv_2106_11937.thm_2_4_eilenberg_harrold_coarea`.
- `Papers.arxiv_2106_11937.dualSliceSet`, `Papers.arxiv_2106_11937.translatedDualSliceSet`,
  `Papers.arxiv_2106_11937.vertAxis`, `Papers.arxiv_2106_11937.vertAxisProj`,
  `Papers.arxiv_2106_11937.coneParabolaVec`, `Papers.arxiv_2106_11937.cone1`,
  `Papers.arxiv_2106_11937.coneUnitArc`,
  `Papers.arxiv_2106_11937.vertAxisProj_translatedDualSliceSet_eq`,
  `Papers.arxiv_2106_11937.dimH_inner_coneParabolaVec_eq_lineOrthoProj`.
- `Papers.arxiv_2106_11937.cone2`, `Papers.arxiv_2106_11937.coneRot`,
  `Papers.arxiv_2106_11937.coneAngle`, `Papers.arxiv_2106_11937.coneRot_maps_cone1_to_cone2`,
  `Papers.arxiv_2106_11937.coneRot_coneUnitArc_eq_kovConeCurve`,
  `Papers.arxiv_2106_11937.coneRot_lineOrthoProj_coneParabolaVec`,
  `Papers.arxiv_2106_11937.ae_coneAngle_Icc`,
  `Papers.arxiv_2106_11937.dimH_vertAxis_image`,
  `Papers.arxiv_2106_11937.two_mul_dimH_lineOrthoProj_le_dimH_slice`.
- `Papers.arxiv_2106_11937.three_le_dimH_of_isKakeyaSet`,
  `Papers.arxiv_2106_11937.thm_1_2_kakeya_dimH`,
  `Papers.arxiv_2106_11937.three_le_dimH_of_isKakeyaSetN_one`,
  `Papers.arxiv_2106_11937.thm_1_2_kakeya_dimH_crHeisenbergOne`.

## Source correspondence

- `Jiayinkakeya.tex` (`arXiv:2106.11937v2`):
  - Theorem 1.2: `three_le_dimH_of_isKakeyaSet`, `thm_1_2_kakeya_dimH`,
    `three_le_dimH_of_isKakeyaSetN_one`, `thm_1_2_kakeya_dimH_crHeisenbergOne`.
  - Section 2, Theorem 2.3: `thm_2_3_marstrand_restricted_projection`.
  - Section 2, Theorem 2.4 (Eq. (2.9)): `thm_2_4_eilenberg_harrold_coarea`.
  - Section 3, Step 2 (Eq. (3.13), Eq. (3.14), Eq. (3.15), Eq. (3.16)):
    `dualSliceSet`, `dualSliceSet_eq_biUnion_inter`, `dualSliceSet_subset_slice`,
    `translatedDualSliceSet`, `translatedDualSliceSet_eq`, `vertAxisProj`,
    `vertAxisProj_translatedDualSliceSet_eq`, `dimH_inner_coneParabolaVec_eq_lineOrthoProj`,
    `coneParabolaVec`, `cone1`, `coneUnitArc`.
  - Section 3, Step 3 (Eq. (3.17), Eq. (3.18), conclusion):
    `cone2`, `coneRot`, `coneAngle`, `coneRot_maps_cone1_to_cone2`,
    `coneRot_coneUnitArc_eq_kovConeCurve`, `coneRot_lineOrthoProj_coneParabolaVec`,
    `ae_coneAngle_Icc`, `dimH_vertAxis_image`, `two_mul_dimH_lineOrthoProj_le_dimH_slice`,
    `hausdorffMeasure_slice_eq_top`, `hausdorffMeasure_slab_eq_top`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3 Claim I).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2106_11937

/-! ### 1. Paper-Level Preliminaries (`Theorem 2.3` and `Theorem 2.4`) -/

section PreliminariesTheorems

/-- **Theorem 2.3** — Käenmäki–Orponen–Venieri restricted projection theorem in
`ℝ³`: for every Borel set `K ⊆ EuclideanSpace ℝ (Fin 3)`,
`dimH (lineOrthoProj (kovConeCurve θ) '' K) = min (dimH K) 1` for Lebesgue-almost every
`θ ∈ [0, 2π)`. -/
theorem thm_2_3_marstrand_restricted_projection
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : MeasurableSet K) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))),
      dimH (MeasureTheory.lineOrthoProj (MeasureTheory.kovConeCurve θ) '' K) =
        min (dimH K) 1 :=
  MeasureTheory.kaenmaki_orponen_venieri_restricted_projection hK

/-- **Theorem 2.4** — Eilenberg–Harrold coarea inequality: for every metric Borel
space `X`, finite exponent `α : ℝ≥0` (`0 ≤ α < ∞`), subset `F ⊆ X`, and `1`-Lipschitz map
`f : X → ℝ`, the upper Lebesgue integral of fiber Hausdorff measures satisfies
`∫* μH[α] (F ∩ f ⁻¹' {y}) dy ≤ μH[α + 1] F`. -/
theorem thm_2_4_eilenberg_harrold_coarea {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (α : ℝ≥0) (F : Set X) {f : X → ℝ} (hf : LipschitzWith 1 f) :
    MeasureTheory.upperLIntegral volume (fun y ↦ μH[(α : ℝ)] (F ∩ f ⁻¹' {y})) ≤
      μH[(α : ℝ) + 1] F :=
  MeasureTheory.eilenberg_harrold_upperLIntegral_le_of_lipschitzWith hf F

end PreliminariesTheorems

/-! ### 2. Step 2: Duality Principle (Eq. (3.13), Eq. (3.14), Eq. (3.15), Eq. (3.16)) -/

section Step2Duality

private lemma isometry_leftMul_heis (q : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    Isometry (fun w : TauCeti.HeisenbergGroup.WithKoranyiMetric ↦ q * w) := by
  refine Isometry.of_dist_eq fun w₁ w₂ ↦ ?_
  rw [TauCeti.HeisenbergGroup.dist_withKoranyiMetric_def,
    TauCeti.HeisenbergGroup.dist_withKoranyiMetric_def,
    ← TauCeti.HeisenbergGroup.ofKoranyi_inv, ← TauCeti.HeisenbergGroup.ofKoranyi_mul,
    ← TauCeti.HeisenbergGroup.ofKoranyi_inv, ← TauCeti.HeisenbergGroup.ofKoranyi_mul,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The dual vertical slice subset `E_c = {(c, b c + a, -a c / 2 + d) | (a, b, d) ∈ B}`
(Eq. (3.13)). -/
noncomputable def dualSliceSet (B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    Set TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  (fun p : EuclideanSpace ℝ (Fin 3) ↦ paramLineCurve (p 0) (p 1) (p 2) c) '' B

/-- Definitional unfolding of `dualSliceSet`. -/
theorem dualSliceSet_def (B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    dualSliceSet B c =
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ paramLineCurve (p 0) (p 1) (p 2) c) '' B := by rfl

/-- Set-theoretic representation `E_c = ⋃_{(a, b, d) ∈ B} (l_{(a, b, d)} ∩ {x = c})`
(Eq. (3.13)). -/
theorem dualSliceSet_eq_biUnion_inter (B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    dualSliceSet B c =
      ⋃ p ∈ B,
        paramLine (p 0) (p 1) (p 2) ∩
          {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c} := by
  ext w
  simp only [dualSliceSet_def, mem_image, mem_iUnion, exists_prop,
    paramLine_inter_coordX_eq_singleton, mem_singleton_iff]
  exact ⟨fun ⟨p, hp, hEq⟩ ↦ ⟨p, hp, hEq.symm⟩, fun ⟨p, hp, hEq⟩ ↦ ⟨p, hp, hEq.symm⟩⟩

/-- Whenever `B ⊆ π₁₂₃(L(E, c))`, the dual slice set satisfies `E_c ⊆ E ∩ {x = c}`. -/
theorem dualSliceSet_subset_slice {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric}
    {B : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ} (hB : B ⊆ proj123 '' segParamsSlice E c) :
    dualSliceSet B c ⊆ E ∩ {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c} := by
  rintro _ ⟨p, hpB, rfl⟩
  obtain ⟨q, hq_slice, rfl⟩ := hB hpB
  rw [mem_segParamsSlice_iff, mem_segParams_iff] at hq_slice
  refine ⟨?_, by simp⟩
  apply hq_slice.1.2
  rw [paramSeg_def]
  exact ⟨c, hq_slice.2, by simp⟩

/-- Left translation `E_c^1 = T_{(-c, 0, 0)}(E_c)` into the `{yot}`-plane (Eq. (3.14)). -/
noncomputable def translatedDualSliceSet (B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    Set TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  (fun w ↦ ofCoords (-c) 0 0 * w) '' dualSliceSet B c

/-- Definitional unfolding of `translatedDualSliceSet`. -/
theorem translatedDualSliceSet_def (B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    translatedDualSliceSet B c = (fun w ↦ ofCoords (-c) 0 0 * w) '' dualSliceSet B c := by rfl

/-- Left translation by `(-c, 0, 0)` preserves Korányi Hausdorff dimension
(`dimH E_c^1 = dimH E_c`). -/
theorem dimH_translatedDualSliceSet (B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    dimH (translatedDualSliceSet B c) = dimH (dualSliceSet B c) := by
  rw [translatedDualSliceSet_def, (isometry_leftMul_heis (ofCoords (-c) 0 0)).dimH_image]

/-- Explicit coordinate formula Eq. (3.14):
`E_c^1 = {(0, b c + a, -a c - b c² / 2 + d) | (a, b, d) ∈ B}`. -/
theorem translatedDualSliceSet_eq (B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    translatedDualSliceSet B c =
      (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ofCoords 0 (p 1 * c + p 0) (-(p 0 * c) - p 1 * c ^ 2 / 2 + p 2)) '' B := by
  rw [translatedDualSliceSet_def, dualSliceSet_def, ← Set.image_comp]
  congr 1
  funext p
  dsimp only [Function.comp_apply]
  rw [paramLineCurve_def, ofCoords_mul]
  congr 1 <;> ring

/-- Every point of `translatedDualSliceSet B c` lies in the `{yot}`-plane `{w | coordX w = 0}`. -/
theorem translatedDualSliceSet_subset_yotPlane (B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    translatedDualSliceSet B c ⊆
      {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = 0} := by
  rw [translatedDualSliceSet_eq]
  rintro _ ⟨p, _, rfl⟩
  simp

/-- Embedding `t ↦ (0, 0, t)` of `ℝ` onto the vertical `t`-axis in `ℍ`. -/
noncomputable def vertAxis (t : ℝ) : TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  ofCoords 0 0 t

/-- Definitional unfolding of `vertAxis`. -/
theorem vertAxis_def (t : ℝ) : vertAxis t = ofCoords 0 0 t := by rfl

@[simp]
theorem coordX_vertAxis (t : ℝ) : coordX (vertAxis t) = 0 := by
  simp [vertAxis_def]

@[simp]
theorem coordY_vertAxis (t : ℝ) : coordY (vertAxis t) = 0 := by
  simp [vertAxis_def]

@[simp]
theorem coordT_vertAxis (t : ℝ) : coordT (vertAxis t) = t := by
  simp [vertAxis_def]

/-- Vertical projection `φ : (x, y, t) ↦ (0, 0, t)` onto the `t`-axis (Eq. (3.15)). -/
noncomputable def vertAxisProj (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  vertAxis (coordT w)

/-- Definitional unfolding of `vertAxisProj`. -/
theorem vertAxisProj_def (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    vertAxisProj w = vertAxis (coordT w) := by rfl

/-- On the `{yot}`-plane `{w | coordX w = 0}`, `vertAxisProj` (`φ`) is `1`-Lipschitz with respect to
the Korányi metric `d_ℍ`. -/
theorem lipschitzOnWith_one_vertAxisProj :
    LipschitzOnWith 1 vertAxisProj
      {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = 0} := by
  refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, vertAxisProj_def, vertAxisProj_def, vertAxis_def, vertAxis_def]
  conv_rhs => rw [← ofCoords_coords w₁, ← ofCoords_coords w₂]
  rw [Set.mem_ofPred_eq] at hw₁ hw₂
  rw [hw₁, hw₂, dist_ofCoords, dist_ofCoords]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  have h1 : ((0 : ℝ) - 0) ^ 2 = 0 := by ring
  have h2 : (0 : ℝ) * coordY w₁ - 0 * coordY w₂ = 0 := by ring
  rw [h1, h2]
  linarith [sq_nonneg ((coordY w₁ - coordY w₂) ^ 2)]

/-- The cone-parabola vector `(-c, -c² / 2, 1) ∈ ℝ³`. -/
noncomputable def coneParabolaVec (c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦
    match i with
    | 0 => -c
    | 1 => -(c ^ 2) / 2
    | 2 => 1)

/-- Definitional unfolding of `coneParabolaVec`. -/
theorem coneParabolaVec_def (c : ℝ) :
    coneParabolaVec c =
      WithLp.toLp 2 (fun i : Fin 3 ↦
        match i with
        | 0 => -c
        | 1 => -(c ^ 2) / 2
        | 2 => 1) := by rfl

@[simp]
theorem coneParabolaVec_apply_zero (c : ℝ) : coneParabolaVec c 0 = -c := by rfl

@[simp]
theorem coneParabolaVec_apply_one (c : ℝ) : coneParabolaVec c 1 = -(c ^ 2) / 2 := by rfl

@[simp]
theorem coneParabolaVec_apply_two (c : ℝ) : coneParabolaVec c 2 = 1 := by rfl

/-- Euclidean inner product of `coneParabolaVec c` with `(a, b, d)` equals `-a c - b c² / 2 + d`. -/
theorem inner_coneParabolaVec (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (coneParabolaVec c) p = -(p 0 * c) - p 1 * c ^ 2 / 2 + p 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, coneParabolaVec_apply_zero,
    coneParabolaVec_apply_one, coneParabolaVec_apply_two]
  ring

/-- Exact Euclidean norm `‖(-c, -c² / 2, 1)‖ = 1 + c² / 2`. -/
theorem norm_coneParabolaVec (c : ℝ) : ‖coneParabolaVec c‖ = 1 + c ^ 2 / 2 := by
  have hpos : 0 < 1 + c ^ 2 / 2 := by positivity
  have hsq : ‖coneParabolaVec c‖ ^ 2 = (1 + c ^ 2 / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, coneParabolaVec_apply_zero, coneParabolaVec_apply_one,
      coneParabolaVec_apply_two]
    ring
  nlinarith [norm_nonneg (coneParabolaVec c)]

/-- `coneParabolaVec c` is nonzero for every `c : ℝ`. -/
theorem coneParabolaVec_ne_zero (c : ℝ) : coneParabolaVec c ≠ 0 := by
  intro h
  have hnorm := norm_coneParabolaVec c
  rw [h, norm_zero] at hnorm
  linarith [sq_nonneg c]

/-- Duality identity Eq. (3.16): `φ(E_c^1)` equals the `t`-axis embedding of
`{⟨(-c, -c² / 2, 1), p⟩ | p ∈ B}`. -/
theorem vertAxisProj_translatedDualSliceSet_eq (B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    vertAxisProj '' translatedDualSliceSet B c =
      vertAxis '' ((fun p : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ (coneParabolaVec c) p) '' B) := by
  rw [translatedDualSliceSet_eq, ← Set.image_comp, ← Set.image_comp]
  congr 1
  funext p
  simp [Function.comp_apply, vertAxisProj_def, inner_coneParabolaVec]

/-- Scaling equivalence in Eq. (3.16): the scalar inner-product image
`{⟨(-c, -c² / 2, 1), p⟩ | p ∈ B} ⊆ ℝ` and the vector orthogonal projection
`lineOrthoProj (coneParabolaVec c) '' B ⊆ ℝ³` are related by a bi-Lipschitz similarity of factor
`1 + c² / 2`, hence have identical Euclidean Hausdorff dimension. -/
theorem dimH_inner_coneParabolaVec_eq_lineOrthoProj (B : Set (EuclideanSpace ℝ (Fin 3)))
    (c : ℝ) :
    dimH ((fun p : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ (coneParabolaVec c) p) '' B) =
      dimH (MeasureTheory.lineOrthoProj (coneParabolaVec c) '' B) := by
  let M : ℝ := 1 + c ^ 2 / 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let u : EuclideanSpace ℝ (Fin 3) := M⁻¹ • coneParabolaVec c
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), norm_coneParabolaVec]
    exact inv_mul_cancel₀ hM_pos.ne'
  have hproj_u : MeasureTheory.lineOrthoProj (coneParabolaVec c) =
      MeasureTheory.lineOrthoProj u := by
    dsimp [u]
    exact (MeasureTheory.lineOrthoProj_smul (inv_ne_zero hM_pos.ne') _).symm
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (M⁻¹ * t) • u
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ M * inner ℝ u q
  have hf_lip : LipschitzWith ⟨M⁻¹, inv_nonneg.mpr hM_pos.le⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    dsimp [f]
    rw [dist_eq_norm, ← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
      ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hM_pos), Real.dist_eq]
    rfl
  have hg_lip : LipschitzWith ⟨M, hM_pos.le⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
    dsimp [g]
    rw [Real.dist_eq, ← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos hM_pos]
    refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
    calc |inner ℝ u (q₁ - q₂)|
        ≤ ‖u‖ * ‖q₁ - q₂‖ := abs_real_inner_le_norm u (q₁ - q₂)
      _ = dist q₁ q₂ := by rw [hu_norm, one_mul, dist_eq_norm]
  have hf_img :
      f '' ((fun p : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ (coneParabolaVec c) p) '' B) =
        MeasureTheory.lineOrthoProj (coneParabolaVec c) '' B := by
    rw [hproj_u, ← Set.image_comp]
    congr 1
    funext p
    dsimp [Function.comp_apply, f]
    rw [MeasureTheory.lineOrthoProj_apply_unit hu_norm]
    congr 1
    dsimp [u]
    rw [real_inner_smul_left]
  have hg_img :
      g '' (MeasureTheory.lineOrthoProj (coneParabolaVec c) '' B) =
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ (coneParabolaVec c) p) '' B := by
    rw [← hf_img, ← Set.image_comp, ← Set.image_comp]
    congr 1
    funext p
    dsimp [Function.comp_apply, f, g]
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    rw [real_inner_smul_right, huu, mul_one, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
  refine le_antisymm ?_ ?_
  · rw [← hg_img]
    exact hg_lip.dimH_image_le _
  · rw [← hf_img]
    exact hf_lip.dimH_image_le _

/-- The quadratic cone `C₁ = {(x, y, z) ∈ ℝ³ | x² = -2 y z}` containing `coneParabolaVec c`. -/
def cone1 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ^ 2 = -2 * p 1 * p 2}

/-- Definitional unfolding of `cone1`. -/
theorem cone1_def :
    cone1 = {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 = -2 * p 1 * p 2} := by rfl

/-- The unit spherical arc `γ̃(c) = (2 / (2 + c²)) (-c, -c² / 2, 1)` on `C₁ ∩ S²`. -/
noncomputable def coneUnitArc (c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (2 / (2 + c ^ 2)) • coneParabolaVec c

/-- Definitional unfolding of `coneUnitArc`. -/
theorem coneUnitArc_def (c : ℝ) :
    coneUnitArc c = (2 / (2 + c ^ 2)) • coneParabolaVec c := by rfl

/-- Both `coneParabolaVec c` and `coneUnitArc c` lie on `cone1`, with `‖coneUnitArc c‖ = 1`. -/
theorem coneUnitArc_mem_cone1_and_norm (c : ℝ) :
    coneParabolaVec c ∈ cone1 ∧ coneUnitArc c ∈ cone1 ∧ ‖coneUnitArc c‖ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cone1_def, Set.mem_ofPred_eq]
    simp only [coneParabolaVec_apply_zero, coneParabolaVec_apply_one, coneParabolaVec_apply_two]
    ring
  · rw [cone1_def, Set.mem_ofPred_eq, coneUnitArc_def]
    simp only [PiLp.smul_apply, smul_eq_mul, coneParabolaVec_apply_zero,
      coneParabolaVec_apply_one, coneParabolaVec_apply_two]
    ring
  · rw [coneUnitArc_def, norm_smul, norm_coneParabolaVec,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 / (2 + c ^ 2))]
    have hden : 2 + c ^ 2 ≠ 0 := by positivity
    field_simp [hden]

end Step2Duality

/-! ### 3. Step 3: Cone Rotation, Angle Pullback, `t`-Axis Doubling, and Theorem 1.2 -/

section Step3AndMainTheorem

/-- The standard circular cone `C₂ = {(x, y, z) ∈ ℝ³ | x² + y² = z²}`. -/
def cone2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ^ 2 + p 1 ^ 2 = p 2 ^ 2}

/-- Definitional unfolding of `cone2`. -/
theorem cone2_def :
    cone2 = {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 = p 2 ^ 2} := by rfl

/-- The orthogonal rotation `ℛ : ℝ³ ≃ₗᵢ[ℝ] ℝ³` given by
`(x, y, z) ↦ (x, (√2 / 2)(y + z), (√2 / 2)(z - y))`. -/
noncomputable def coneRot : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := WithLp.toLp 2 (fun i : Fin 3 ↦
    match i with
    | 0 => p 0
    | 1 => √2 / 2 * (p 1 + p 2)
    | 2 => √2 / 2 * (p 2 - p 1))
  invFun q := WithLp.toLp 2 (fun i : Fin 3 ↦
    match i with
    | 0 => q 0
    | 1 => √2 / 2 * (q 1 - q 2)
    | 2 => √2 / 2 * (q 1 + q 2))
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r p := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv p := by
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    ext i
    fin_cases i
    · rfl
    · change √2 / 2 * (√2 / 2 * (p 1 + p 2) - √2 / 2 * (p 2 - p 1)) = p 1
      calc √2 / 2 * (√2 / 2 * (p 1 + p 2) - √2 / 2 * (p 2 - p 1))
          = (√2 * √2) / 4 * (2 * p 1) := by ring
        _ = p 1 := by rw [hsq2]; ring
    · change √2 / 2 * (√2 / 2 * (p 1 + p 2) + √2 / 2 * (p 2 - p 1)) = p 2
      calc √2 / 2 * (√2 / 2 * (p 1 + p 2) + √2 / 2 * (p 2 - p 1))
          = (√2 * √2) / 4 * (2 * p 2) := by ring
        _ = p 2 := by rw [hsq2]; ring
  right_inv q := by
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    ext i
    fin_cases i
    · rfl
    · change √2 / 2 * (√2 / 2 * (q 1 - q 2) + √2 / 2 * (q 1 + q 2)) = q 1
      calc √2 / 2 * (√2 / 2 * (q 1 - q 2) + √2 / 2 * (q 1 + q 2))
          = (√2 * √2) / 4 * (2 * q 1) := by ring
        _ = q 1 := by rw [hsq2]; ring
    · change √2 / 2 * (√2 / 2 * (q 1 + q 2) - √2 / 2 * (q 1 - q 2)) = q 2
      calc √2 / 2 * (√2 / 2 * (q 1 + q 2) - √2 / 2 * (q 1 - q 2))
          = (√2 * √2) / 4 * (2 * q 2) := by ring
        _ = q 2 := by rw [hsq2]; ring
  norm_map' p := by
    change ‖WithLp.toLp 2 (fun i : Fin 3 ↦
      match i with
      | 0 => p 0
      | 1 => √2 / 2 * (p 1 + p 2)
      | 2 => √2 / 2 * (p 2 - p 1))‖ = ‖p‖
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 ↦
        match i with
        | 0 => p 0
        | 1 => √2 / 2 * (p 1 + p 2)
        | 2 => √2 / 2 * (p 2 - p 1))‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      calc p 0 ^ 2 + (√2 / 2 * (p 1 + p 2)) ^ 2 + (√2 / 2 * (p 2 - p 1)) ^ 2
          = p 0 ^ 2 + √2 ^ 2 / 4 * ((p 1 + p 2) ^ 2 + (p 2 - p 1) ^ 2) := by ring
        _ = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by rw [hsq2]; ring
    nlinarith [norm_nonneg p, norm_nonneg (WithLp.toLp 2 (fun i : Fin 3 ↦
      match i with
      | 0 => p 0
      | 1 => √2 / 2 * (p 1 + p 2)
      | 2 => √2 / 2 * (p 2 - p 1)))]

@[simp]
theorem coneRot_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : coneRot p 0 = p 0 := by rfl

@[simp]
theorem coneRot_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    coneRot p 1 = √2 / 2 * (p 1 + p 2) := by rfl

@[simp]
theorem coneRot_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    coneRot p 2 = √2 / 2 * (p 2 - p 1) := by rfl

/-- `coneRot` maps the parabola cone `C₁ = {x² = -2 y z}` bijectively onto the circular cone
`C₂ = {x² + y² = z²}`. -/
theorem coneRot_maps_cone1_to_cone2 : coneRot '' cone1 = cone2 := by
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  ext q
  simp only [mem_image, cone1_def, cone2_def, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [coneRot_apply_zero, coneRot_apply_one, coneRot_apply_two]
    calc p 0 ^ 2 + (√2 / 2 * (p 1 + p 2)) ^ 2
        = -2 * p 1 * p 2 + √2 ^ 2 / 4 * (p 1 + p 2) ^ 2 := by rw [hp]; ring
      _ = √2 ^ 2 / 4 * (p 2 - p 1) ^ 2 := by rw [hsq2]; ring
      _ = (√2 / 2 * (p 2 - p 1)) ^ 2 := by ring
  · intro hq
    refine ⟨coneRot.symm q, ?_, coneRot.apply_symm_apply q⟩
    have hp := coneRot.apply_symm_apply q
    set p := coneRot.symm q
    rw [← hp] at hq
    simp only [coneRot_apply_zero, coneRot_apply_one, coneRot_apply_two] at hq
    have hdiff : (√2 / 2 * (p 2 - p 1)) ^ 2 - (√2 / 2 * (p 1 + p 2)) ^ 2 = -2 * p 1 * p 2 := by
      calc (√2 / 2 * (p 2 - p 1)) ^ 2 - (√2 / 2 * (p 1 + p 2)) ^ 2
          = √2 ^ 2 / 4 * ((p 2 - p 1) ^ 2 - (p 1 + p 2) ^ 2) := by ring
        _ = -2 * p 1 * p 2 := by rw [hsq2]; ring
    linarith

/-- Smooth Weierstrass angle parametrization `θ(c) = π / 2 + 2 arctan(c / √2)`. -/
noncomputable def coneAngle (c : ℝ) : ℝ :=
  Real.pi / 2 + 2 * Real.arctan (c / √2)

/-- Definitional unfolding of `coneAngle`. -/
theorem coneAngle_def (c : ℝ) : coneAngle c = Real.pi / 2 + 2 * Real.arctan (c / √2) := by rfl

/-- Exact cosine and sine formulas
`(cos(θ(c)), sin(θ(c))) = (-2√2 c / (2 + c²), (2 - c²) / (2 + c²))` from Step 3. -/
theorem cos_and_sin_coneAngle (c : ℝ) :
    Real.cos (coneAngle c) = -2 * √2 * c / (2 + c ^ 2) ∧
      Real.sin (coneAngle c) = (2 - c ^ 2) / (2 + c ^ 2) := by
  rw [coneAngle_def]
  set α : ℝ := Real.arctan (c / √2)
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hden_pos : 0 < 1 + (c / √2) ^ 2 := by positivity
  have hden2 : 1 + (c / √2) ^ 2 = (2 + c ^ 2) / 2 := by
    rw [div_pow, hsq2]
    ring
  have hcos_add : Real.cos (Real.pi / 2 + 2 * α) = -Real.sin (2 * α) := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hsin_add : Real.sin (Real.pi / 2 + 2 * α) = Real.cos (2 * α) := by
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hsq_sqrt : √(1 + (c / √2) ^ 2) * √(1 + (c / √2) ^ 2) = 1 + (c / √2) ^ 2 :=
    Real.mul_self_sqrt hden_pos.le
  have hsq_sqrt' : √(1 + (c / √2) ^ 2) ^ 2 = 1 + (c / √2) ^ 2 :=
    Real.sq_sqrt hden_pos.le
  refine ⟨?_, ?_⟩
  · rw [hcos_add, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc -(2 * (c / √2 / √(1 + (c / √2) ^ 2)) * (1 / √(1 + (c / √2) ^ 2)))
        = -(2 * (c / √2)) / (√(1 + (c / √2) ^ 2) * √(1 + (c / √2) ^ 2)) := by ring
      _ = -(2 * (c / √2)) / ((2 + c ^ 2) / 2) := by rw [hsq_sqrt, hden2]
      _ = -2 * √2 * c / (2 + c ^ 2) := by
          have hden_ne : 2 + c ^ 2 ≠ 0 := by positivity
          field_simp [hsqrt2_ne, hden_ne]
          rw [hsq2]
          ring
  · rw [hsin_add, Real.cos_two_mul', Real.cos_arctan, Real.sin_arctan]
    calc (1 / √(1 + (c / √2) ^ 2)) ^ 2 - (c / √2 / √(1 + (c / √2) ^ 2)) ^ 2
        = (1 - (c / √2) ^ 2) / √(1 + (c / √2) ^ 2) ^ 2 := by ring
      _ = (1 - c ^ 2 / 2) / ((2 + c ^ 2) / 2) := by rw [hsq_sqrt', hden2, div_pow, hsq2]
      _ = (2 - c ^ 2) / (2 + c ^ 2) := by
          have hden_ne : 2 + c ^ 2 ≠ 0 := by positivity
          field_simp [hden_ne]

/-- `coneRot` maps `coneUnitArc c` onto `MeasureTheory.kovConeCurve (coneAngle c)`. -/
theorem coneRot_coneUnitArc_eq_kovConeCurve (c : ℝ) :
    coneRot (coneUnitArc c) = MeasureTheory.kovConeCurve (coneAngle c) := by
  obtain ⟨hcos, hsin⟩ := cos_and_sin_coneAngle c
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hden_ne : 2 + c ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change coneRot (coneUnitArc c) 0 = MeasureTheory.kovConeCurve (coneAngle c) 0
    simp only [coneUnitArc_def, map_smul, PiLp.smul_apply, smul_eq_mul, coneRot_apply_zero,
      coneParabolaVec_apply_zero, MeasureTheory.kovConeCurve_apply_zero, hcos]
    field_simp [hsqrt2_ne, hden_ne]
  · change coneRot (coneUnitArc c) 1 = MeasureTheory.kovConeCurve (coneAngle c) 1
    simp only [coneUnitArc_def, map_smul, PiLp.smul_apply, smul_eq_mul, coneRot_apply_one,
      coneParabolaVec_apply_one, coneParabolaVec_apply_two, MeasureTheory.kovConeCurve_apply_one,
      hsin]
    field_simp [hsqrt2_ne, hden_ne]
    rw [hsq2]
    ring
  · change coneRot (coneUnitArc c) 2 = MeasureTheory.kovConeCurve (coneAngle c) 2
    simp only [coneUnitArc_def, map_smul, PiLp.smul_apply, smul_eq_mul, coneRot_apply_two,
      coneParabolaVec_apply_one, coneParabolaVec_apply_two, MeasureTheory.kovConeCurve_apply_two]
    field_simp [hsqrt2_ne, hden_ne]
    rw [hsq2]
    ring

/-- Equivariance of line orthogonal projections (Eq. (3.17)):
`ℛ(ρ_{(-c, -c² / 2, 1)}(p)) = ρ_{γ(θ(c))}(ℛ(p))` for every `p ∈ ℝ³`. -/
theorem coneRot_lineOrthoProj_coneParabolaVec (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    coneRot (MeasureTheory.lineOrthoProj (coneParabolaVec c) p) =
      MeasureTheory.lineOrthoProj (MeasureTheory.kovConeCurve (coneAngle c)) (coneRot p) := by
  have hsmul : coneParabolaVec c = ((2 + c ^ 2) / 2) • coneUnitArc c := by
    rw [coneUnitArc_def, smul_smul]
    have hden_ne : 2 + c ^ 2 ≠ 0 := by positivity
    have hone : (2 + c ^ 2) / 2 * (2 / (2 + c ^ 2)) = 1 := by field_simp [hden_ne]
    rw [hone, one_smul]
  have hpos : (2 + c ^ 2) / 2 ≠ 0 := by positivity
  rw [MeasureTheory.lineOrthoProj_map_isometry coneRot, hsmul, map_smul,
    MeasureTheory.lineOrthoProj_smul hpos, coneRot_coneUnitArc_eq_kovConeCurve]

/-- Equality of Euclidean Hausdorff dimensions of projections along `coneParabolaVec c` and
`kovConeCurve (coneAngle c)` (Eq. (3.18), first equality). -/
theorem dimH_lineOrthoProj_coneParabolaVec_eq (B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    dimH (MeasureTheory.lineOrthoProj (coneParabolaVec c) '' B) =
      dimH (MeasureTheory.lineOrthoProj (MeasureTheory.kovConeCurve (coneAngle c)) ''
        (coneRot '' B)) := by
  rw [← coneRot.toIsometryEquiv.dimH_image (MeasureTheory.lineOrthoProj (coneParabolaVec c) '' B)]
  change dimH (coneRot '' (MeasureTheory.lineOrthoProj (coneParabolaVec c) '' B)) = _
  rw [← Set.image_comp, ← Set.image_comp]
  congr 2
  funext p
  exact coneRot_lineOrthoProj_coneParabolaVec c p

/-- Null-set pullback along `coneAngle` on any compact interval `[u, v]`: if a property `P θ`
holds for Lebesgue-almost every `θ ∈ [coneAngle u, coneAngle v]`, then `P (coneAngle c)` holds for
Lebesgue-almost every `c ∈ [u, v]`. -/
theorem ae_coneAngle_Icc {u v : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ θ ∂(volume.restrict (Set.Icc (coneAngle u) (coneAngle v))), P θ) :
    ∀ᵐ c ∂(volume.restrict (Set.Icc u v)), P (coneAngle c) := by
  rcases lt_or_ge v u with hvu | huv
  · rw [Set.Icc_eq_empty (not_le.mpr hvu), Measure.restrict_empty]
    simp
  let αu : ℝ := Real.arctan (u / √2)
  let αv : ℝ := Real.arctan (v / √2)
  let Mφ : ℝ := max (-αu) αv
  have hMφ_nn : 0 ≤ Mφ := by
    dsimp [Mφ]
    rcases le_total 0 αv with h0 | h0
    · exact h0.trans (le_max_right _ _)
    · have hu_le_v : αu ≤ αv :=
        Real.arctan_mono (div_le_div_of_nonneg_right huv (Real.sqrt_nonneg 2))
      have hneg : 0 ≤ -αu := by linarith
      exact hneg.trans (le_max_left _ _)
  have hMφ_lt : Mφ < Real.pi / 2 :=
    max_lt (neg_lt.mpr (Real.neg_pi_div_two_lt_arctan _)) (Real.arctan_lt_pi_div_two _)
  let δ : ℝ := Real.cos Mφ
  have hδ_pos : 0 < δ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans_le hMφ_nn, hMφ_lt⟩
  let g : ℝ → ℝ := fun θ ↦ √2 * Real.tan ((θ - Real.pi / 2) / 2)
  have hg_left : ∀ c : ℝ, g (coneAngle c) = c := fun c ↦ by
    dsimp [g]
    rw [coneAngle_def]
    have harg : (Real.pi / 2 + 2 * Real.arctan (c / √2) - Real.pi / 2) / 2 =
        Real.arctan (c / √2) := by ring
    rw [harg, Real.tan_arctan, mul_div_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  let J : Set ℝ := Set.Icc (coneAngle u) (coneAngle v)
  have hcos_ge : ∀ θ ∈ J, δ ≤ Real.cos ((θ - Real.pi / 2) / 2) := by
    intro θ ⟨hθ1, hθ2⟩
    rw [coneAngle_def] at hθ1 hθ2
    let φ : ℝ := (θ - Real.pi / 2) / 2
    have hφ_lo : αu ≤ φ := by dsimp [φ, αu]; linarith
    have hφ_hi : φ ≤ αv := by dsimp [φ, αv]; linarith
    have habs_le : |φ| ≤ Mφ := abs_le.mpr ⟨by dsimp [Mφ]; linarith [le_max_left (-αu) αv],
      by dsimp [Mφ]; linarith [le_max_right (-αu) αv]⟩
    have hpi_le : Mφ ≤ Real.pi := hMφ_lt.le.trans (by linarith [Real.pi_pos])
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg φ, habs_le.trans hpi_le⟩ ⟨hMφ_nn, hpi_le⟩ habs_le
    rwa [Real.cos_abs] at hanti
  let K : ℝ≥0 := ⟨√2 / (2 * δ ^ 2), by positivity⟩
  have hg_lip : LipschitzOnWith K g J := by
    refine LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
    let φ₁ : ℝ := (θ₁ - Real.pi / 2) / 2
    let φ₂ : ℝ := (θ₂ - Real.pi / 2) / 2
    have hc₁ : δ ≤ Real.cos φ₁ := hcos_ge θ₁ hθ₁
    have hc₂ : δ ≤ Real.cos φ₂ := hcos_ge θ₂ hθ₂
    have hc₁_pos : 0 < Real.cos φ₁ := hδ_pos.trans_le hc₁
    have hc₂_pos : 0 < Real.cos φ₂ := hδ_pos.trans_le hc₂
    have htan_sub : Real.tan φ₁ - Real.tan φ₂ =
        Real.sin (φ₁ - φ₂) / (Real.cos φ₁ * Real.cos φ₂) := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
      field_simp [hc₁_pos.ne', hc₂_pos.ne']
    have hprod_ge : δ ^ 2 ≤ Real.cos φ₁ * Real.cos φ₂ := by
      rw [sq]
      exact mul_le_mul hc₁ hc₂ hδ_pos.le hc₁_pos.le
    rw [Real.dist_eq, Real.dist_eq]
    change |√2 * Real.tan φ₁ - √2 * Real.tan φ₂| ≤ (√2 / (2 * δ ^ 2)) * |θ₁ - θ₂|
    rw [← mul_sub, htan_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_div,
      abs_of_pos (mul_pos hc₁_pos hc₂_pos)]
    have hsin_le : |Real.sin (φ₁ - φ₂)| ≤ |θ₁ - θ₂| / 2 := by
      refine Real.abs_sin_le_abs.trans ?_
      have hsub : φ₁ - φ₂ = (θ₁ - θ₂) / 2 := by dsimp [φ₁, φ₂]; ring
      rw [hsub, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hdiv_le : |Real.sin (φ₁ - φ₂)| / (Real.cos φ₁ * Real.cos φ₂) ≤
        (|θ₁ - θ₂| / 2) / δ ^ 2 :=
      div_le_div₀ (by positivity) hsin_le (by positivity) hprod_ge
    calc √2 * (|Real.sin (φ₁ - φ₂)| / (Real.cos φ₁ * Real.cos φ₂))
        ≤ √2 * ((|θ₁ - θ₂| / 2) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv_le (Real.sqrt_nonneg 2)
      _ = √2 / (2 * δ ^ 2) * |θ₁ - θ₂| := by ring
  have hnull_J : volume ({θ : ℝ | ¬ P θ} ∩ J) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Icc]
    exact ae_iff.mp hP
  have hmono_angle : Monotone coneAngle := fun c₁ c₂ hc ↦ by
    rw [coneAngle_def, coneAngle_def]
    have h := Real.arctan_mono (div_le_div_of_nonneg_right hc (Real.sqrt_nonneg 2))
    linarith
  have hsub_img : {c : ℝ | ¬ P (coneAngle c)} ∩ Set.Icc u v ⊆
      g '' ({θ : ℝ | ¬ P θ} ∩ J) := by
    rintro c ⟨hcP, hcu, hcv⟩
    exact ⟨coneAngle c, ⟨hcP, hmono_angle hcu, hmono_angle hcv⟩, hg_left c⟩
  have himg_null : volume (g '' ({θ : ℝ | ¬ P θ} ∩ J)) = 0 := by
    have hg_sub : LipschitzOnWith K g ({θ : ℝ | ¬ P θ} ∩ J) := hg_lip.mono inter_subset_right
    have hle := hg_sub.hausdorffMeasure_image_le zero_le_one
    rw [MeasureTheory.hausdorffMeasure_real, hnull_J, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null hsub_img himg_null

/-- Vertical-axis Korányi dimension doubling (Step 3, line 718): for every subset `S ⊆ ℝ`,
`dimH (vertAxis '' S) = 2 * dimH S`. -/
theorem dimH_vertAxis_image (S : Set ℝ) :
    dimH (vertAxis '' S) = 2 * dimH S := by
  have hdist_vert : ∀ t₁ t₂ : ℝ,
      dist (vertAxis t₁) (vertAxis t₂) = 2 * |t₁ - t₂| ^ ((1 : ℝ) / 2) := fun t₁ t₂ ↦ by
    rw [vertAxis_def, vertAxis_def, dist_ofCoords]
    have hring : ((0 - 0) ^ 2 + (0 - 0) ^ 2) ^ 2 + 16 * (t₁ - t₂ - (0 * 0 - 0 * 0) / 2) ^ 2 =
        16 * |t₁ - t₂| ^ (2 : ℕ) := by
      rw [sq_abs]
      ring
    rw [hring, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast |t₁ - t₂| 2, ← Real.rpow_mul (abs_nonneg _)]
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two]
      norm_num
    rw [h16]
    congr 2
    norm_num
  have hholder_fwd : HolderWith 2 (1 / 2 : ℝ≥0) vertAxis := by
    intro t₁ t₂
    rw [edist_dist, edist_dist, hdist_vert, Real.dist_eq,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
    push_cast
    rfl
  have hholder_inv : HolderOnWith (1 / 4 : ℝ≥0) 2 coordT (vertAxis '' S) := by
    rintro _ ⟨t₁, _, rfl⟩ _ ⟨t₂, _, rfl⟩
    rw [edist_dist, edist_dist, coordT_vertAxis, coordT_vertAxis, Real.dist_eq, hdist_vert]
    have hsq : |t₁ - t₂| = (1 / 4 : ℝ) * (2 * |t₁ - t₂| ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
      rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast (_ ^ _),
        ← Real.rpow_mul (abs_nonneg _)]
      norm_num
      ring
    conv_lhs => rw [hsq]
    rw [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two]
    simp
  have hupper : dimH (vertAxis '' S) ≤ 2 * dimH S := by
    have h := hholder_fwd.dimH_image_le (by norm_num : (0 : ℝ≥0) < 1 / 2) S
    rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat,
      ENNReal.div_eq_inv_mul, ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero),
      div_one] at h
    exact h
  have hlower : 2 * dimH S ≤ dimH (vertAxis '' S) := by
    have himg : coordT '' (vertAxis '' S) = S := by
      ext t
      simp only [mem_image]
      exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hEq⟩ ↦ by rw [coordT_vertAxis] at hEq; exact hEq ▸ hs,
        fun ht ↦ ⟨vertAxis t, ⟨t, ht, rfl⟩, coordT_vertAxis t⟩⟩
    have h := hholder_inv.dimH_image_le (by norm_num : (0 : ℝ≥0) < 2)
    rw [himg, ENNReal.coe_ofNat] at h
    have hm := mul_le_mul_right h (2 : ℝ≥0∞)
    rwa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top] at hm
  exact le_antisymm hupper hlower

/-- Combined Step 2 & Step 3 slice dimension lower bound (lines 720–724): whenever
`B ⊆ proj123 '' segParamsSlice E c`, the vertical slice `E ∩ {x = c}` satisfies
`2 * dimH (lineOrthoProj (kovConeCurve (coneAngle c)) '' (coneRot '' B)) ≤
  dimH (E ∩ {w | coordX w = c})`. -/
theorem two_mul_dimH_lineOrthoProj_le_dimH_slice
    {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric}
    {B : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ}
    (hB : B ⊆ proj123 '' segParamsSlice E c) :
    2 * dimH (MeasureTheory.lineOrthoProj (MeasureTheory.kovConeCurve (coneAngle c)) ''
      (coneRot '' B)) ≤
      dimH (E ∩ {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c}) := by
  calc 2 * dimH (MeasureTheory.lineOrthoProj (MeasureTheory.kovConeCurve (coneAngle c)) ''
        (coneRot '' B))
      = 2 * dimH (MeasureTheory.lineOrthoProj (coneParabolaVec c) '' B) := by
          rw [← dimH_lineOrthoProj_coneParabolaVec_eq]
    _ = 2 * dimH ((fun p : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ (coneParabolaVec c) p) '' B) := by
          rw [dimH_inner_coneParabolaVec_eq_lineOrthoProj]
    _ = dimH (vertAxisProj '' translatedDualSliceSet B c) := by
          rw [vertAxisProj_translatedDualSliceSet_eq, dimH_vertAxis_image]
    _ ≤ dimH (translatedDualSliceSet B c) :=
          (lipschitzOnWith_one_vertAxisProj.mono
            (translatedDualSliceSet_subset_yotPlane B c)).dimH_image_le
    _ = dimH (dualSliceSet B c) := dimH_translatedDualSliceSet B c
    _ ≤ dimH (E ∩ {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c}) :=
          dimH_mono (dualSliceSet_subset_slice hB)

/-- Explicit infinite slice Hausdorff measure (line 726): whenever
`2 ≤ dimH (E ∩ {w | coordX w = c})` and `0 ≤ α < 2`, `μH[α] (E ∩ {w | coordX w = c}) = ⊤`. -/
theorem hausdorffMeasure_slice_eq_top {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} {c : ℝ}
    (hdim : (2 : ℝ≥0∞) ≤ dimH (E ∩ {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c}))
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 2) :
    μH[α] (E ∩ {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c}) = ⊤ := by
  lift α to ℝ≥0 using hα_nn
  have hlt : (α : ℝ≥0∞) < 2 := by exact_mod_cast hα_lt
  exact hausdorffMeasure_of_lt_dimH (hlt.trans_le hdim)

/-- Explicit infinite slab Hausdorff measure via Eilenberg–Harrold upper-integral coarea
(lines 727–728): if `u < v` and `2 ≤ dimH (E ∩ {x = c})` for a.e. `c ∈ [u, v]`, then for every
`0 ≤ α < 2`, `μH[α + 1] (E ∩ {w | coordX w ∈ [u, v]}) = ⊤`. -/
theorem hausdorffMeasure_slab_eq_top {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric}
    {u v : ℝ} (huv : u < v)
    (hslice : ∀ᵐ c ∂(volume.restrict (Set.Icc u v)),
      (2 : ℝ≥0∞) ≤ dimH (E ∩ {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c}))
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 2) :
    μH[α + 1] (E ∩ {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w ∈ Set.Icc u v}) =
      ⊤ := by
  let F : Set TauCeti.HeisenbergGroup.WithKoranyiMetric :=
    E ∩ {w | coordX w ∈ Set.Icc u v}
  have hvol_ne : volume.restrict (Set.Icc u v) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne'
  have hae_top : ∀ᵐ c ∂(volume.restrict (Set.Icc u v)),
      μH[α] (F ∩ coordX ⁻¹' {c}) = ⊤ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hslice] with c hc hdim
    have hF_slice : F ∩ coordX ⁻¹' {c} =
        E ∩ {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c} := by
      ext w
      simp only [F, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨⟨hwE, _⟩, hwc⟩ ↦ ⟨hwE, hwc⟩, fun ⟨hwE, hwc⟩ ↦ ⟨⟨hwE, hwc ▸ hc⟩, hwc⟩⟩
    rw [hF_slice]
    exact hausdorffMeasure_slice_eq_top hdim hα_nn hα_lt
  have hupper_top := MeasureTheory.upperLIntegral_eq_top_of_ae_eq_top hvol_ne hae_top
  exact top_unique (hupper_top ▸ MeasureTheory.eilenberg_harrold_setUpperLIntegral_le
    (Set.Icc u v) (lipschitzWith_one_coordX.lipschitzOnWith (s := F)))

/-- **Theorem 1.2 (lower bound)**: every Kakeya set `E` in the first Heisenberg group `ℍ` equipped
with the Korányi metric has Heisenberg Hausdorff dimension at least `3`. -/
theorem three_le_dimH_of_isKakeyaSet {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric}
    (hE : IsKakeyaSet E) :
    (3 : ℝ≥0∞) ≤ dimH E := by
  obtain ⟨G, hEG, hGδ, hdim_eq⟩ := MeasureTheory.exists_isGδ_superset_dimH_eq E
  rw [← hdim_eq]
  have hG_kakeya : IsKakeyaSet G := hE.mono hEG
  obtain ⟨u, v, huv, B, hB_comp, _, hB_dim, hB_slice⟩ :=
    exists_compact_segParamsSlice_interval hG_kakeya hGδ
  let K : Set (EuclideanSpace ℝ (Fin 3)) := coneRot '' B
  have hK_meas : MeasurableSet K := (hB_comp.image coneRot.continuous).isClosed.measurableSet
  have hK_dim : 1 ≤ dimH K := by
    dsimp only [K]
    rwa [coneRot.isometry.dimH_image]
  have hmin_eq : min (dimH K) 1 = 1 := min_eq_right hK_dim
  have hkov_theta := MeasureTheory.kaenmaki_orponen_venieri_restricted_projection_ae_Icc
    hK_meas (coneAngle u) (coneAngle v)
  have hkov_c : ∀ᵐ c ∂(volume.restrict (Set.Icc u v)),
      dimH (MeasureTheory.lineOrthoProj (MeasureTheory.kovConeCurve (coneAngle c)) '' K) = 1 := by
    refine ae_coneAngle_Icc
      (P := fun θ ↦ dimH (MeasureTheory.lineOrthoProj (MeasureTheory.kovConeCurve θ) '' K) = 1) ?_
    filter_upwards [hkov_theta] with θ hθ
    exact hθ.trans hmin_eq
  let F : Set TauCeti.HeisenbergGroup.WithKoranyiMetric :=
    G ∩ {w | coordX w ∈ Set.Icc u v}
  have hvol_pos : 0 < volume (Set.Icc u v) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  have hslice_ge : ∀ᵐ c ∂(volume.restrict (Set.Icc u v)),
      ((2 : ℝ≥0) : ℝ≥0∞) ≤ dimH (F ∩ coordX ⁻¹' {c}) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hkov_c] with c hc hproj1
    have hF_eq : F ∩ coordX ⁻¹' {c} =
        G ∩ {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c} := by
      ext w
      simp only [F, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨⟨hwG, _⟩, hwc⟩ ↦ ⟨hwG, hwc⟩, fun ⟨hwG, hwc⟩ ↦ ⟨⟨hwG, hwc ▸ hc⟩, hwc⟩⟩
    rw [hF_eq]
    have hle := two_mul_dimH_lineOrthoProj_le_dimH_slice (hB_slice c hc)
    rw [hproj1, mul_one] at hle
    simpa using hle
  have h3_F : (3 : ℝ≥0∞) ≤ dimH F := by
    have h := MeasureTheory.add_one_le_dimH_of_ae_slice_le
      (lipschitzWith_one_coordX.lipschitzOnWith (s := F)) hvol_pos
      (by norm_num : (0 : ℝ≥0) < 2) hslice_ge
    have h3 : ((2 : ℝ≥0) : ℝ≥0∞) + 1 = 3 := by norm_num
    rwa [h3] at h
  exact h3_F.trans (dimH_mono inter_subset_left)

/-- **Theorem 1.2** — *On the dimension of Kakeya sets in the first Heisenberg
group*: every Kakeya set in `ℍ` equipped with the Korányi metric has Heisenberg Hausdorff
dimension at least `3`, and this lower bound is sharp (attained by the `{xoy}`-plane). -/
theorem thm_1_2_kakeya_dimH :
    (∀ E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric, IsKakeyaSet E → 3 ≤ dimH E) ∧
      (∃ E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric, IsKakeyaSet E ∧ dimH E = 3) :=
  ⟨fun _ hE ↦ three_le_dimH_of_isKakeyaSet hE, ⟨xoyPlane, isKakeyaSet_xoyPlane, dimH_xoyPlane⟩⟩

/-- Lower bound of Theorem 1.2 transported to `CRHeisenberg 1`. -/
theorem three_le_dimH_of_isKakeyaSetN_one {E : Set (CRHeisenberg 1)} (hE : IsKakeyaSetN 1 E) :
    (3 : ℝ≥0∞) ≤ dimH E := by
  let E' : Set TauCeti.HeisenbergGroup.WithKoranyiMetric := crHeisenbergOneIsometryEquiv '' E
  have hpre : crHeisenbergOneIsometryEquiv ⁻¹' E' = E :=
    Set.preimage_image_eq E crHeisenbergOneIsometryEquiv.injective
  have hE'_kakeya : IsKakeyaSet E' :=
    (isKakeyaSet_iff_crHeisenbergOne E').mpr (hpre.symm ▸ hE)
  have h3 := three_le_dimH_of_isKakeyaSet hE'_kakeya
  rwa [crHeisenbergOneIsometryEquiv.dimH_image] at h3

/-- Complete Theorem 1.2 stated on `CRHeisenberg 1` via `IsKakeyaSetN 1`. -/
theorem thm_1_2_kakeya_dimH_crHeisenbergOne :
    (∀ E : Set (CRHeisenberg 1), IsKakeyaSetN 1 E → 3 ≤ dimH E) ∧
      (∃ E : Set (CRHeisenberg 1), IsKakeyaSetN 1 E ∧ dimH E = 3) := by
  refine ⟨fun _ hE ↦ three_le_dimH_of_isKakeyaSetN_one hE, ?_⟩
  refine ⟨crHeisenbergOneIsometryEquiv.symm '' xoyPlane, ?_, ?_⟩
  · have hpre : crHeisenbergOneIsometryEquiv ⁻¹' xoyPlane =
        crHeisenbergOneIsometryEquiv.symm '' xoyPlane := by
      ext p
      constructor
      · intro hp
        exact ⟨crHeisenbergOneIsometryEquiv p, hp, crHeisenbergOneIsometryEquiv.symm_apply_apply p⟩
      · rintro ⟨x, hx, rfl⟩
        simpa only [Set.mem_preimage, crHeisenbergOneIsometryEquiv.apply_symm_apply] using hx
    rw [← hpre]
    exact (isKakeyaSet_iff_crHeisenbergOne xoyPlane).mp isKakeyaSet_xoyPlane
  · rw [crHeisenbergOneIsometryEquiv.symm.dimH_image, dimH_xoyPlane]

end Step3AndMainTheorem

end Papers.arxiv_2106_11937
