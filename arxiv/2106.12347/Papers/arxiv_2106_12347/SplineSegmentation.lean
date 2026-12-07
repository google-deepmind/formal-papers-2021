module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. C. Divi, C. V. Verhoosel, F. Auricchio,
   A. Reali, E. H. van Brummelen, "Topology-preserving Scan-based Immersed Isogeometric
   Analysis", arXiv:2106.12347, https://arxiv.org/abs/2106.12347, DOI:
   https://doi.org/10.1016/j.cma.2022.114648. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.TruncatedHierarchical.Basic
public import PaperLib.NumericalAnalysis.Approximation.TruncatedHierarchical.QuasiInterp
public import Papers.arxiv_2106_12347.WindowTopology
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Voxel Meshes, B-Spline Convolution Kernels, and Adaptive THB-Spline Segmentation

Formalization of Section 2.1 and Section 3.2 of Divi, Verhoosel, Auricchio, Reali, and van
Brummelen, *Topology-preserving Scan-based Immersed Isogeometric Analysis* (`arXiv:2106.12347`),
bridging continuous B-spline and THB-spline quasi-interpolation (`BSpline`) with moving-window
voxel topology (`VoxelTopology`).

## Main declarations

* Section 2.1 voxel mesh & grayscale: `voxelTransform`, `imageLength`,
  `image{Open,HalfOpen,Closed}Box`, `voxel{Closed,Open,HalfOpen}Box`,
  `image_voxelTransform_{closedBox,openBox,halfOpenBox}`, `voxelMesh`, `card_voxelMesh`,
  `pairwiseDisjoint_voxelHalfOpenBox`, `biUnion_voxelHalfOpenBox_eq_imageHalfOpenBox`,
  `voxelGrayscale`, `integral_voxelGrayscale_eq`, `directThresholdDomain`, `voxelThresholdSet`,
  `directThresholdDomain_eq_biUnion`.
* Section 2.1 kernel & level set: `thbConvolutionKernel`, `bsplineConvolutionKernel`,
  `thbConvolutionKernel_{zero_eq_bsplineConvolutionKernel,symm,nonneg}`,
  `quasiInterp_eq_integral_thbConvolutionKernel`,
  `integral_thbConvolutionKernel_eq_one_{right,left}`, `le_quasiInterp_of_le`,
  `quasiInterp_le_of_le`, `bsplineControlCoeff`, `regularLevelSet_eq_bsplineSum`,
  `integral_quasiInterp_voxelGrayscale_eq`, `splineSegmentedDomain`.
* Section 3.2 anomaly & THB hierarchy: `windowCompareOn`, `windowAnomalyVoxels`,
  `windowAnomalyVoxels_{eq_empty_iff,compl}`, `flaggedVoxelDomain`, `nestedVoxelRefinementDomains`,
  `refinedDims`, `refinedVoxelSize`, `activeVoxelMesh`, `activeLevelSplineSet`,
  `thbBasisIndexSet`, `quasiInterp_eq_sum_thbBasisIndexSet`,
  `exists_thb_voxel_segmentation_2d_witness`.

## Source correspondence

* `chapters/image_segmentation.tex`, Section 2.1: Eqs. (1)–(6).
* `chapters/adaptive_segmentation.tex`, Section 3.2:
  `windowCompareOn`, `windowAnomalyVoxels`, `flaggedVoxelDomain`, `nestedVoxelRefinementDomains`,
  Eqs. (27)–(31) (`activeVoxelMesh`, `activeLevelSplineSet`, `thbBasisIndexSet`).
* Formalization notes: `voxelGrayscale` partitions `imageHalfOpenBox` by half-open voxels;
  `windowCompareOn` restricts both `V ∩ W` and `Vᶜ ∩ W` to `W` (Eq. (21)), preserving
  `windowAnomalyVoxels_compl`.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2106_12347.ImageSegmentation
open Finset MeasureTheory BSpline Papers.arxiv_2106_12347.VoxelTopology
open scoped BigOperators
attribute [local instance 10] Classical.propDecidable

/-! ### 1. Voxel Mesh, Transform, Piecewise Grayscale, and Direct Thresholding -/
section VoxelMeshAndGrayscale
variable {d : ℕ}

/-- Affine voxel map $T_{\mathbf{i}}(\boldsymbol{\xi}) = \mathrm{diag}(\boldsymbol{\Delta})
(\boldsymbol{\xi} + \mathbf{i})$ mapping `[0, 1]^d` onto voxel `idx`. -/
@[expose] def voxelTransform (Δ : Fin d → ℝ) (idx : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun r ↦ Δ r * (ξ r + (idx r : ℝ)))
theorem voxelTransform_def (Δ : Fin d → ℝ) (idx : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    voxelTransform Δ idx ξ = WithLp.toLp 2 (fun r ↦ Δ r * (ξ r + (idx r : ℝ))) := rfl
@[simp, grind =] theorem voxelTransform_apply (Δ : Fin d → ℝ) (idx : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    voxelTransform Δ idx ξ r = Δ r * (ξ r + (idx r : ℝ)) := rfl
/-- Injectivity of `ImageSegmentation.voxelTransform` when every voxel side `Δ r` is nonzero. -/
theorem voxelTransform_injective {Δ : Fin d → ℝ} (hΔ : ∀ r, Δ r ≠ 0) (idx : Fin d → ℕ) :
    Function.Injective (voxelTransform Δ idx) := fun _ _ h ↦ by
  ext r; have hr := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) h
  simp only [voxelTransform_apply] at hr; exact add_right_cancel (mul_left_cancel₀ (hΔ r) hr)
/-- Total image side length `L_r = Δ r * dims r` along axis `r`. -/
@[expose] def imageLength (dims : Fin d → ℕ) (Δ : Fin d → ℝ) (r : Fin d) : ℝ := Δ r * (dims r : ℝ)
theorem imageLength_def (dims : Fin d → ℕ) (Δ : Fin d → ℝ) (r : Fin d) :
    imageLength dims Δ r = Δ r * (dims r : ℝ) := rfl
@[simp, grind =] theorem imageLength_apply (dims : Fin d → ℕ) (Δ : Fin d → ℝ) (r : Fin d) :
    imageLength dims Δ r = Δ r * (dims r : ℝ) := rfl
/-- Open image bounding box `∏ r, (0, Δ r * dims r)`. -/
@[expose] def imageOpenBox (dims : Fin d → ℕ) (Δ : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  openBox 0 (imageLength dims Δ)
theorem imageOpenBox_def (dims : Fin d → ℕ) (Δ : Fin d → ℝ) :
    imageOpenBox dims Δ = openBox 0 (imageLength dims Δ) := rfl
@[simp, grind =] theorem mem_imageOpenBox {dims : Fin d → ℕ} {Δ : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ imageOpenBox dims Δ ↔ ∀ r, 0 < x r ∧ x r < imageLength dims Δ r := mem_openBox
/-- Half-open image bounding box `∏ r, [0, Δ r * dims r)`. -/
@[expose]
def imageHalfOpenBox (dims : Fin d → ℕ) (Δ : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  halfOpenBox 0 (imageLength dims Δ)
theorem imageHalfOpenBox_def (dims : Fin d → ℕ) (Δ : Fin d → ℝ) :
    imageHalfOpenBox dims Δ = halfOpenBox 0 (imageLength dims Δ) := rfl
@[simp, grind =] theorem mem_imageHalfOpenBox {dims : Fin d → ℕ} {Δ : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ imageHalfOpenBox dims Δ ↔ ∀ r, 0 ≤ x r ∧ x r < imageLength dims Δ r := mem_halfOpenBox
/-- Closed image bounding box `∏ r, [0, Δ r * dims r]`. -/
@[expose] def imageClosedBox (dims : Fin d → ℕ) (Δ : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  closedBox 0 (imageLength dims Δ)
theorem imageClosedBox_def (dims : Fin d → ℕ) (Δ : Fin d → ℝ) :
    imageClosedBox dims Δ = closedBox 0 (imageLength dims Δ) := rfl
@[simp, grind =] theorem mem_imageClosedBox {dims : Fin d → ℕ} {Δ : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ imageClosedBox dims Δ ↔ ∀ r, 0 ≤ x r ∧ x r ≤ imageLength dims Δ r := mem_closedBox
/-- Closed box of voxel `v` with side lengths `Δ`: `∏ r, [Δ r * v r, Δ r * (v r + 1)]`. -/
@[expose] def voxelClosedBox (Δ : Fin d → ℝ) {dims : Fin d → ℕ} (v : VoxelIndex dims) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  closedBox (fun r ↦ Δ r * (v r).val) (fun r ↦ Δ r * ((v r).val + 1))
theorem voxelClosedBox_def (Δ : Fin d → ℝ) {dims : Fin d → ℕ} (v : VoxelIndex dims) : voxelClosedBox
    Δ v = closedBox (fun r ↦ Δ r * (v r).val) (fun r ↦ Δ r * ((v r).val + 1)) := rfl
@[simp, grind =] theorem mem_voxelClosedBox {Δ : Fin d → ℝ} {dims : Fin d → ℕ}
    {v : VoxelIndex dims} {x : EuclideanSpace ℝ (Fin d)} : x ∈ voxelClosedBox Δ v ↔
      ∀ r, Δ r * (v r).val ≤ x r ∧ x r ≤ Δ r * ((v r).val + 1) := mem_closedBox
/-- Open box of voxel `v` with side lengths `Δ`: `∏ r, (Δ r * v r, Δ r * (v r + 1))`. -/
@[expose] def voxelOpenBox (Δ : Fin d → ℝ) {dims : Fin d → ℕ} (v : VoxelIndex dims) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  openBox (fun r ↦ Δ r * (v r).val) (fun r ↦ Δ r * ((v r).val + 1))
theorem voxelOpenBox_def (Δ : Fin d → ℝ) {dims : Fin d → ℕ} (v : VoxelIndex dims) :
    voxelOpenBox Δ v = openBox (fun r ↦ Δ r * (v r).val) (fun r ↦ Δ r * ((v r).val + 1)) := rfl
@[simp, grind =] theorem mem_voxelOpenBox {Δ : Fin d → ℝ} {dims : Fin d → ℕ}
    {v : VoxelIndex dims} {x : EuclideanSpace ℝ (Fin d)} : x ∈ voxelOpenBox Δ v ↔
      ∀ r, Δ r * (v r).val < x r ∧ x r < Δ r * ((v r).val + 1) := mem_openBox
/-- Half-open box of voxel `v` with side lengths `Δ`: `∏ r, [Δ r * v r, Δ r * (v r + 1))`. -/
@[expose] def voxelHalfOpenBox (Δ : Fin d → ℝ) {dims : Fin d → ℕ} (v : VoxelIndex dims) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  halfOpenBox (fun r ↦ Δ r * (v r).val) (fun r ↦ Δ r * ((v r).val + 1))
theorem voxelHalfOpenBox_def (Δ : Fin d → ℝ) {dims : Fin d → ℕ} (v : VoxelIndex dims) :
    voxelHalfOpenBox Δ v =
      halfOpenBox (fun r ↦ Δ r * (v r).val) (fun r ↦ Δ r * ((v r).val + 1)) := rfl
@[simp, grind =] theorem mem_voxelHalfOpenBox {Δ : Fin d → ℝ} {dims : Fin d → ℕ}
    {v : VoxelIndex dims} {x : EuclideanSpace ℝ (Fin d)} : x ∈ voxelHalfOpenBox Δ v ↔
      ∀ r, Δ r * (v r).val ≤ x r ∧ x r < Δ r * ((v r).val + 1) := mem_halfOpenBox
theorem measurableSet_voxelHalfOpenBox (Δ : Fin d → ℝ) {dims : Fin d → ℕ} (v : VoxelIndex dims) :
    MeasurableSet (voxelHalfOpenBox Δ v) := by
  rw [show voxelHalfOpenBox Δ v = ⋂ r : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) ⁻¹'
      Set.Ico (Δ r * (v r).val) (Δ r * ((v r).val + 1)) by ext x; simp [mem_voxelHalfOpenBox]]
  exact MeasurableSet.iInter fun r ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj r).continuous.measurable
private lemma voxelTransform_box_eq {Δ : Fin d → ℝ} (hΔ : ∀ r, 0 < Δ r) (idx : Fin d → ℕ)
    (S : Set ℝ) (T : Fin d → Set ℝ) (hiff : ∀ r y, (y / Δ r - (idx r : ℝ)) ∈ S ↔ y ∈ T r) :
    voxelTransform Δ idx '' {ξ : EuclideanSpace ℝ (Fin d) | ∀ r, ξ r ∈ S} =
      {y : EuclideanSpace ℝ (Fin d) | ∀ r, y r ∈ T r} := by
  ext y; refine ⟨fun ⟨ξ, hξ, hxy⟩ r ↦ ?_, fun hy ↦ ⟨WithLp.toLp 2 fun r ↦ y r / Δ r - (idx r : ℝ),
    fun r ↦ (hiff r (y r)).mpr (hy r), by
      ext r; simp only [voxelTransform_apply]; field_simp [(hΔ r).ne']; ring⟩⟩
  subst hxy; exact (hiff r _).mp (by simpa [mul_div_cancel_left₀ _ (hΔ r).ne'] using hξ r)
/-- Image of `[0, 1]^d` under `voxelTransform Δ` equals `voxelClosedBox Δ v` (`∀ r, 0 < Δ r`). -/
theorem image_voxelTransform_closedBox {Δ : Fin d → ℝ} (hΔ : ∀ r, 0 < Δ r) {dims : Fin d → ℕ}
    (v : VoxelIndex dims) :
    voxelTransform Δ (fun r ↦ (v r).val) '' closedBox 0 1 = voxelClosedBox Δ v :=
  voxelTransform_box_eq hΔ _ (Set.Icc 0 1) (fun r ↦ Set.Icc (Δ r * (v r).val)
    (Δ r * ((v r).val + 1))) fun r y ↦ by
      simp only [Set.mem_Icc, sub_nonneg, le_div_iff₀ (hΔ r), sub_le_iff_le_add, div_le_iff₀ (hΔ r)]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Image of `(0, 1)^d` under `voxelTransform Δ` equals `voxelOpenBox Δ v` (`∀ r, 0 < Δ r`). -/
theorem image_voxelTransform_openBox {Δ : Fin d → ℝ} (hΔ : ∀ r, 0 < Δ r) {dims : Fin d → ℕ}
    (v : VoxelIndex dims) :
    voxelTransform Δ (fun r ↦ (v r).val) '' openBox 0 1 = voxelOpenBox Δ v :=
  voxelTransform_box_eq hΔ _ (Set.Ioo 0 1) (fun r ↦ Set.Ioo (Δ r * (v r).val)
    (Δ r * ((v r).val + 1))) fun r y ↦ by
      simp only [Set.mem_Ioo, sub_pos, lt_div_iff₀ (hΔ r), sub_lt_iff_lt_add, div_lt_iff₀ (hΔ r)]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Image of `[0, 1)^d` under `voxelTransform Δ` equals `voxelHalfOpenBox Δ v` (`∀ r, 0 < Δ r`).
-/
theorem image_voxelTransform_halfOpenBox {Δ : Fin d → ℝ} (hΔ : ∀ r, 0 < Δ r) {dims : Fin d → ℕ}
    (v : VoxelIndex dims) :
    voxelTransform Δ (fun r ↦ (v r).val) '' halfOpenBox 0 1 = voxelHalfOpenBox Δ v :=
  voxelTransform_box_eq hΔ _ (Set.Ico 0 1) (fun r ↦ Set.Ico (Δ r * (v r).val)
    (Δ r * ((v r).val + 1))) fun r y ↦ by
      simp only [Set.mem_Ico, sub_nonneg, le_div_iff₀ (hΔ r), sub_lt_iff_lt_add, div_lt_iff₀ (hΔ r)]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma voxelHalfOpenBox_sub {Δ : Fin d → ℝ} {dims : Fin d → ℕ} (v : VoxelIndex dims) :
    voxelHalfOpenBox Δ v ⊆ imageHalfOpenBox dims Δ := fun _ hx ↦ by
  rw [mem_voxelHalfOpenBox] at hx; rw [mem_imageHalfOpenBox]; intro r
  have hr := hx r; have hΔr : 0 < Δ r := by linarith [hr.1, hr.2]
  have h2 : ((v r).val + 1 : ℝ) ≤ dims r := by exact_mod_cast (v r).isLt
  exact ⟨(mul_nonneg hΔr.le (Nat.cast_nonneg _)).trans hr.1,
    hr.2.trans_le (mul_le_mul_of_nonneg_left h2 hΔr.le)⟩
/-- Finite voxel mesh $\mathcal{V}_{\mathrm{vox}}$ as all voxel indices in `dims`. -/
@[expose] def voxelMesh (dims : Fin d → ℕ) : Finset (VoxelIndex dims) := Finset.univ
theorem voxelMesh_def (dims : Fin d → ℕ) :
    voxelMesh dims = (Finset.univ : Finset (VoxelIndex dims)) := rfl
/-- Total voxel count $m_{\mathrm{vox}} = \#\mathcal{V}_{\mathrm{vox}} = \prod_r \mathrm{dims}_r$.
-/
theorem card_voxelMesh (dims : Fin d → ℕ) : (voxelMesh dims).card = ∏ r : Fin d, dims r := by
  rw [voxelMesh_def, Finset.card_univ, Fintype.card_pi]; simp
/-- Half-open voxel boxes are pairwise disjoint when `∀ r, 0 < Δ r`. -/
theorem pairwiseDisjoint_voxelHalfOpenBox {Δ : Fin d → ℝ} (hΔ : ∀ r, 0 < Δ r) (dims : Fin d → ℕ) :
    (voxelMesh dims : Set (VoxelIndex dims)).PairwiseDisjoint (voxelHalfOpenBox Δ) := by
  intro u _ v _ huv; rw [Function.onFun, Set.disjoint_left]; intro x hxu hxv; apply huv; ext r
  rw [mem_voxelHalfOpenBox] at hxu hxv
  have hu : (u r).val < (v r).val + 1 := Nat.cast_lt.mp (by
    push_cast; exact lt_of_mul_lt_mul_left ((hxu r).1.trans_lt (hxv r).2) (hΔ r).le)
  have hv : (v r).val < (u r).val + 1 := Nat.cast_lt.mp (by
    push_cast; exact lt_of_mul_lt_mul_left ((hxv r).1.trans_lt (hxu r).2) (hΔ r).le)
  omega
/-- Exact half-open partition of the image domain by the voxel mesh when `∀ r, 0 < Δ r`. -/
theorem biUnion_voxelHalfOpenBox_eq_imageHalfOpenBox (dims : Fin d → ℕ) {Δ : Fin d → ℝ}
    (hΔ : ∀ r, 0 < Δ r) :
    (⋃ v ∈ voxelMesh dims, voxelHalfOpenBox Δ v) = imageHalfOpenBox dims Δ := by
  ext x; simp only [Set.mem_iUnion, voxelMesh_def, Finset.mem_univ, exists_true_left]
  refine ⟨fun ⟨v, hv⟩ ↦ voxelHalfOpenBox_sub v hv, fun hx ↦ ?_⟩; rw [mem_imageHalfOpenBox] at hx
  have hcoord (r : Fin d) : ∃ kr : Fin (dims r),
      Δ r * (kr.val : ℝ) ≤ x r ∧ x r < Δ r * ((kr.val : ℝ) + 1) := by
    have hr := hx r; have hdiv_nn : 0 ≤ x r / Δ r := div_nonneg hr.1 (hΔ r).le
    have hdiv_lt : x r / Δ r < dims r := by rw [div_lt_iff₀ (hΔ r), mul_comm]; exact hr.2
    let k := Nat.floor (x r / Δ r)
    have hk_lt : k < dims r := by
      by_contra hge; have h1 : (dims r : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hge
      linarith [Nat.floor_le hdiv_nn]
    exact ⟨⟨k, hk_lt⟩, (le_div_iff₀' (hΔ r)).mp (Nat.floor_le hdiv_nn),
      (div_lt_iff₀' (hΔ r)).mp (Nat.lt_floor_add_one (x r / Δ r))⟩
  choose v hv using hcoord; exact ⟨v, mem_voxelHalfOpenBox.mpr hv⟩
/-- Piecewise-constant voxel grayscale intensity function $g$ on $\Omega_{\mathrm{img}}$,
taking value `α v` on `voxelHalfOpenBox Δ v` and `0` outside `imageHalfOpenBox dims Δ`. -/
@[expose] noncomputable def voxelGrayscale (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (α : VoxelIndex dims → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ v ∈ voxelMesh dims, (voxelHalfOpenBox Δ v).indicator (fun _ ↦ α v) x
theorem voxelGrayscale_def (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (α : VoxelIndex dims → ℝ) (x : EuclideanSpace ℝ (Fin d)) : voxelGrayscale dims Δ α x =
      ∑ v ∈ voxelMesh dims, (voxelHalfOpenBox Δ v).indicator (fun _ ↦ α v) x := rfl
/-- Evaluation of `voxelGrayscale` on a half-open voxel cell `voxelHalfOpenBox Δ v`. -/
theorem voxelGrayscale_eq_of_mem_voxelHalfOpenBox (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (α : VoxelIndex dims → ℝ) {v : VoxelIndex dims} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ voxelHalfOpenBox Δ v) : voxelGrayscale dims Δ α x = α v := by
  have hΔ : ∀ r, 0 < Δ r := fun r ↦ by
    have hr := (mem_voxelHalfOpenBox.mp hx) r; linarith [hr.1, hr.2]
  rw [voxelGrayscale_def, Finset.sum_eq_single v]
  · exact Set.indicator_of_mem hx _
  · intro u _ huv; exact Set.indicator_of_notMem (Set.disjoint_right.mp
      (pairwiseDisjoint_voxelHalfOpenBox hΔ dims (mem_univ u) (mem_univ v) huv) hx) _
  · intro hv; exact absurd (mem_univ v) hv
/-- Evaluation of `voxelGrayscale` on an open voxel cell `voxelOpenBox Δ v`. -/
theorem voxelGrayscale_eq_of_mem_voxelOpenBox (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (α : VoxelIndex dims → ℝ) {v : VoxelIndex dims} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ voxelOpenBox Δ v) : voxelGrayscale dims Δ α x = α v :=
  voxelGrayscale_eq_of_mem_voxelHalfOpenBox dims Δ α (openBox_subset_halfOpenBox _ _ hx)
/-- `voxelGrayscale` vanishes outside `imageHalfOpenBox dims Δ`. -/
theorem voxelGrayscale_eq_zero_of_notMem_imageHalfOpenBox (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (α : VoxelIndex dims → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ imageHalfOpenBox dims Δ) :
    voxelGrayscale dims Δ α x = 0 := by
  rw [voxelGrayscale_def]; exact Finset.sum_eq_zero fun v _ ↦
    Set.indicator_of_notMem (fun h ↦ hx (voxelHalfOpenBox_sub v h)) _
/-- Borel measurability of `ImageSegmentation.voxelGrayscale`. -/
theorem measurable_voxelGrayscale (dims : Fin d → ℕ) (Δ : Fin d → ℝ) (α : VoxelIndex dims → ℝ) :
    Measurable (voxelGrayscale dims Δ α) := by
  rw [show voxelGrayscale dims Δ α = fun x ↦
      ∑ v ∈ voxelMesh dims, (voxelHalfOpenBox Δ v).indicator (fun _ ↦ α v) x from
    funext (voxelGrayscale_def dims Δ α)]
  exact Finset.measurable_sum _ fun v _ ↦
    measurable_const.indicator (measurableSet_voxelHalfOpenBox Δ v)
/-- Integrability of `voxelGrayscale dims Δ α` on `imageOpenBox dims Δ`. -/
theorem integrableOn_voxelGrayscale (dims : Fin d → ℕ) (Δ : Fin d → ℝ) (α : VoxelIndex dims → ℝ) :
    IntegrableOn (voxelGrayscale dims Δ α) (imageOpenBox dims Δ) volume := by
  refine IntegrableOn.of_bound (volume_openBox_lt_top 0 (imageLength dims Δ))
    (measurable_voxelGrayscale dims Δ α).aestronglyMeasurable.restrict
    (∑ v ∈ voxelMesh dims, |α v|) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, voxelGrayscale_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  by_cases hx : x ∈ voxelHalfOpenBox Δ v
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg _
private lemma exists_mem_voxelHalfOpenBox_of_mem (dims : Fin d → ℕ) {Δ : Fin d → ℝ}
    (hΔ : ∀ r, 0 < Δ r) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ imageHalfOpenBox dims Δ) :
    ∃ v : VoxelIndex dims, x ∈ voxelHalfOpenBox Δ v := by
  rw [← biUnion_voxelHalfOpenBox_eq_imageHalfOpenBox dims hΔ, Set.mem_iUnion] at hx
  obtain ⟨v, hv⟩ := hx; rw [Set.mem_iUnion] at hv; exact ⟨v, hv.2⟩
/-- Pointwise lower range bound on `imageHalfOpenBox dims Δ` for `voxelGrayscale`. -/
theorem le_voxelGrayscale_of_le (dims : Fin d → ℕ) {Δ : Fin d → ℝ} (hΔ : ∀ r, 0 < Δ r)
    (α : VoxelIndex dims → ℝ) {m : ℝ} (hm : ∀ v, m ≤ α v) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ imageHalfOpenBox dims Δ) : m ≤ voxelGrayscale dims Δ α x := by
  obtain ⟨v, hxv⟩ := exists_mem_voxelHalfOpenBox_of_mem dims hΔ hx
  rw [voxelGrayscale_eq_of_mem_voxelHalfOpenBox dims Δ α hxv]; exact hm v
/-- Pointwise upper range bound on `imageHalfOpenBox dims Δ` for `voxelGrayscale`. -/
theorem voxelGrayscale_le_of_le (dims : Fin d → ℕ) {Δ : Fin d → ℝ} (hΔ : ∀ r, 0 < Δ r)
    (α : VoxelIndex dims → ℝ) {M : ℝ} (hM : ∀ v, α v ≤ M) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ imageHalfOpenBox dims Δ) : voxelGrayscale dims Δ α x ≤ M := by
  obtain ⟨v, hxv⟩ := exists_mem_voxelHalfOpenBox_of_mem dims hΔ hx
  rw [voxelGrayscale_eq_of_mem_voxelHalfOpenBox dims Δ α hxv]; exact hM v
private lemma volume_box_eq {u v : Fin d → ℝ} (huv : ∀ r, u r ≤ v r) :
    volume (openBox u v) = ENNReal.ofReal (∏ r : Fin d, (v r - u r)) ∧
      volume (halfOpenBox u v) = ENNReal.ofReal (∏ r : Fin d, (v r - u r)) := by
  have hpi : ∀ (S : Fin d → Set ℝ) (B : Set (EuclideanSpace ℝ (Fin d))),
      (B = (WithLp.ofLp (p := 2) (V := Fin d → ℝ)) ⁻¹' Set.univ.pi S) →
      (∀ r, MeasurableSet (S r)) → volume B = ∏ r : Fin d, volume (S r) := fun S B hB hm ↦ by
    rw [hB, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi hm).nullMeasurableSet, volume_pi_pi]
  refine ⟨?_, ?_⟩
  · rw [hpi (fun r ↦ Set.Ioo (u r) (v r)) (openBox u v)
        (by ext x; simp [mem_openBox, Set.mem_pi]) fun _ ↦ measurableSet_Ioo]
    simp_rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_prod_of_nonneg fun r _ ↦ sub_nonneg.mpr (huv r)).symm
  · rw [hpi (fun r ↦ Set.Ico (u r) (v r)) (halfOpenBox u v)
        (by ext x; simp [mem_halfOpenBox, Set.mem_pi]) fun _ ↦ measurableSet_Ico]
    simp_rw [Real.volume_Ico]
    exact (ENNReal.ofReal_prod_of_nonneg fun r _ ↦ sub_nonneg.mpr (huv r)).symm
/-- **Exact Riemann-sum integral formula** for the piecewise-constant voxel grayscale image:
for `∀ r, 0 < Δ r`, `∫ x in imageOpenBox dims Δ, voxelGrayscale dims Δ α x =
(∏ r, Δ r) * ∑ v : VoxelIndex dims, α v`. -/
theorem integral_voxelGrayscale_eq {dims : Fin d → ℕ} {Δ : Fin d → ℝ} (hΔ : ∀ r, 0 < Δ r)
    (α : VoxelIndex dims → ℝ) : ∫ x in imageOpenBox dims Δ, voxelGrayscale dims Δ α x =
      (∏ r : Fin d, Δ r) * ∑ v : VoxelIndex dims, α v := by
  have hterm (v : VoxelIndex dims) :
      ∫ x in imageOpenBox dims Δ, (voxelHalfOpenBox Δ v).indicator (fun _ ↦ α v) x =
        (∏ r : Fin d, Δ r) * α v := by
    rw [setIntegral_indicator (measurableSet_voxelHalfOpenBox Δ v), setIntegral_const, smul_eq_mul]
    congr 1
    have hsub1 : voxelOpenBox Δ v ⊆ imageOpenBox dims Δ ∩ voxelHalfOpenBox Δ v := by
      refine Set.subset_inter (fun x hx ↦ ?_) (openBox_subset_halfOpenBox _ _)
      rw [mem_voxelOpenBox] at hx; rw [mem_imageOpenBox]; intro r
      have h2 : ((v r).val + 1 : ℝ) ≤ dims r := by exact_mod_cast (v r).isLt
      exact ⟨(mul_nonneg (hΔ r).le (Nat.cast_nonneg _)).trans_lt (hx r).1,
        (hx r).2.trans_le (mul_le_mul_of_nonneg_left h2 (hΔ r).le)⟩
    obtain ⟨hvo, hvh⟩ := volume_box_eq
      (fun r ↦ by linarith [hΔ r] : ∀ r, Δ r * (v r).val ≤ Δ r * ((v r).val + 1))
    simp_rw [show ∀ r, Δ r * ((v r).val + 1) - Δ r * (v r).val = Δ r from fun r ↦ by ring]
      at hvo hvh
    rw [Measure.real_def, show volume (imageOpenBox dims Δ ∩ voxelHalfOpenBox Δ v) =
        ENNReal.ofReal (∏ r : Fin d, Δ r) from le_antisymm ((measure_mono
        Set.inter_subset_right).trans_eq hvh) (hvo.symm.trans_le (measure_mono hsub1)),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ ↦ (hΔ r).le)]
  rw [show ∫ x in imageOpenBox dims Δ, voxelGrayscale dims Δ α x = ∑ v ∈ voxelMesh dims,
      ∫ x in imageOpenBox dims Δ, (voxelHalfOpenBox Δ v).indicator (fun _ ↦ α v) x from by
    simp_rw [voxelGrayscale_def]; refine integral_finsetSum _ fun v _ ↦ IntegrableOn.of_bound
      (volume_openBox_lt_top 0 (imageLength dims Δ)) (measurable_const.indicator
      (measurableSet_voxelHalfOpenBox Δ v)).aestronglyMeasurable.restrict |α v|
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; by_cases hx : x ∈ voxelHalfOpenBox Δ v
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg _),
    Finset.sum_congr rfl fun v _ ↦ hterm v, voxelMesh_def, ← Finset.mul_sum]
/-- Direct voxel-thresholded domain `{x ∈ imageOpenBox dims Δ | gCrit < voxelGrayscale dims Δ α x}`.
-/
@[expose] def directThresholdDomain (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (α : VoxelIndex dims → ℝ) (gCrit : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ imageOpenBox dims Δ | gCrit < voxelGrayscale dims Δ α x}
theorem directThresholdDomain_def (dims : Fin d → ℕ) (Δ : Fin d → ℝ) (α : VoxelIndex dims → ℝ)
    (gCrit : ℝ) : directThresholdDomain dims Δ α gCrit =
      {x ∈ imageOpenBox dims Δ | gCrit < voxelGrayscale dims Δ α x} := rfl
@[simp, grind =] theorem mem_directThresholdDomain {dims : Fin d → ℕ} {Δ : Fin d → ℝ}
    {α : VoxelIndex dims → ℝ} {gCrit : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ directThresholdDomain dims Δ α gCrit ↔
      x ∈ imageOpenBox dims Δ ∧ gCrit < voxelGrayscale dims Δ α x := Iff.rfl
/-- Finite set of voxels whose grayscale intensity strictly exceeds `gCrit`. -/
@[expose]
noncomputable def voxelThresholdSet (dims : Fin d → ℕ) (α : VoxelIndex dims → ℝ) (gCrit : ℝ) :
    Finset (VoxelIndex dims) := Finset.univ.filter fun v ↦ gCrit < α v
theorem voxelThresholdSet_def (dims : Fin d → ℕ) (α : VoxelIndex dims → ℝ) (gCrit : ℝ) :
    voxelThresholdSet dims α gCrit = Finset.univ.filter fun v ↦ gCrit < α v := rfl
@[simp, grind =] theorem mem_voxelThresholdSet {dims : Fin d → ℕ} {α : VoxelIndex dims → ℝ}
    {gCrit : ℝ} {v : VoxelIndex dims} :
    v ∈ voxelThresholdSet dims α gCrit ↔ gCrit < α v := by simp [voxelThresholdSet_def]
/-- Exact characterization of `directThresholdDomain` as the union of thresholded half-open voxels
intersected with `imageOpenBox dims Δ`. -/
theorem directThresholdDomain_eq_biUnion (dims : Fin d → ℕ) {Δ : Fin d → ℝ}
    (hΔ : ∀ r, 0 < Δ r) (α : VoxelIndex dims → ℝ) (gCrit : ℝ) :
    directThresholdDomain dims Δ α gCrit =
      imageOpenBox dims Δ ∩ ⋃ v ∈ voxelThresholdSet dims α gCrit, voxelHalfOpenBox Δ v := by
  ext x; simp only [mem_directThresholdDomain, Set.mem_inter_iff, Set.mem_iUnion,
    mem_voxelThresholdSet, exists_prop]
  refine ⟨fun ⟨hx_open, hx_gt⟩ ↦ ?_, fun ⟨hx_open, v, hv_gt, hxv⟩ ↦ ?_⟩
  · obtain ⟨v, hxv⟩ := exists_mem_voxelHalfOpenBox_of_mem dims hΔ
      (openBox_subset_halfOpenBox _ _ hx_open)
    rw [voxelGrayscale_eq_of_mem_voxelHalfOpenBox dims Δ α hxv] at hx_gt
    exact ⟨hx_open, v, hx_gt, hxv⟩
  · rw [voxelGrayscale_eq_of_mem_voxelHalfOpenBox dims Δ α hxv]; exact ⟨hx_open, hv_gt⟩
end VoxelMeshAndGrayscale

/-! ### 2. B-Spline & THB-Spline Convolution Kernel and Level Set -/
section THBConvolutionKernel
variable {d : ℕ}
/-- THB-spline convolution kernel $\mathcal{K}(x, y) = \sum_{(\ell, j) \text{ selected}}
\frac{T_{L,(\ell,j)}(x) T_{L,(\ell,j)}(y)}{\int_{\Omega_{\mathrm{img}}} T_{L,(\ell,j)}}$
over `BSpline.openBox a b`. -/
@[expose] noncomputable def thbConvolutionKernel (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ) (a b : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
    if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then (truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x *
      truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) y) /
      ∫ z in openBox a b, truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) z else 0
theorem thbConvolutionKernel_def (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))) (k₀ : Fin d → ℕ → ℝ)
    (p m₀ : Fin d → ℕ) (L : ℕ) (a b : Fin d → ℝ) : thbConvolutionKernel Ω k₀ p m₀ L a b =
      fun x y ↦ ∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
          (truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x *
            truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) y) /
            ∫ z in openBox a b, truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) z else 0 := rfl
@[simp, grind =] theorem thbConvolutionKernel_apply (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ) (a b : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : thbConvolutionKernel Ω k₀ p m₀ L a b x y =
      ∑ ℓ : Fin (L + 1), ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
          (truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x *
            truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) y) /
            ∫ z in openBox a b, truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) z else 0 := rfl
/-- Regular single-level tensor-product B-spline convolution kernel
$\sum_j \frac{N_j(x) N_j(y)}{\int_{\Omega_{\mathrm{img}}} N_j}$ over `BSpline.openBox a b`. -/
@[expose] noncomputable def bsplineConvolutionKernel (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ)
    (a b : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ j : TensorIndex p m₀,
  (tensorBasisOn k₀ p (fun i ↦ (j i).val) x * tensorBasisOn k₀ p (fun i ↦ (j i).val) y) /
    ∫ z in openBox a b, tensorBasisOn k₀ p (fun i ↦ (j i).val) z
theorem bsplineConvolutionKernel_def (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (a b : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : bsplineConvolutionKernel k₀ p m₀ a b x y =
      ∑ j : TensorIndex p m₀, (tensorBasisOn k₀ p (fun i ↦ (j i).val) x *
        tensorBasisOn k₀ p (fun i ↦ (j i).val) y) /
        ∫ z in openBox a b, tensorBasisOn k₀ p (fun i ↦ (j i).val) z := rfl
/-- Specialization of `thbConvolutionKernel` at `L = 0` and `Ω = fun _ ↦ closedBox a b`
to `bsplineConvolutionKernel`. -/
theorem thbConvolutionKernel_zero_eq_bsplineConvolutionKernel {k₀ : Fin d → ℕ → ℝ}
    {p m₀ : Fin d → ℕ} {a b : Fin d → ℝ}
    (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (x y : EuclideanSpace ℝ (Fin d)) :
    thbConvolutionKernel (fun _ ↦ closedBox a b) k₀ p m₀ 0 a b x y =
      bsplineConvolutionKernel k₀ p m₀ a b x y := by
  rw [thbConvolutionKernel_apply, bsplineConvolutionKernel_def, Fin.sum_univ_one]
  simp only [Fin.val_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsel : IsTHBSelected (fun _ ↦ closedBox a b) k₀ p m₀ 0 0 j := by
    rw [isTHBSelected_top_iff, dyadicKnot_zero]; exact closedSupport_subset_closedBox hk₀ _
  rw [ite_eq_left hsel]; simp_rw [truncBasis_at_top]; rfl
/-- Symmetry of the THB-spline convolution kernel: `K(x, y) = K(y, x)`. -/
theorem thbConvolutionKernel_symm (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ) (a b : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    thbConvolutionKernel Ω k₀ p m₀ L a b x y = thbConvolutionKernel Ω k₀ p m₀ L a b y x := by
  rw [thbConvolutionKernel_apply, thbConvolutionKernel_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [mul_comm]

private lemma setIntegral_thbTerm_eq (T : EuclideanSpace ℝ (Fin d) → ℝ) (V : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ y in openBox a b, (T x * T y / V) * g y) = ((∫ y in openBox a b, T y * g y) / V) * T x := by
  rw [show (∫ y in openBox a b, (T x * T y / V) * g y) =
      ∫ y in openBox a b, (T x / V) * (T y * g y) from
    setIntegral_congr_fun (measurableSet_openBox a b) fun y _ ↦ by ring,
    MeasureTheory.integral_const_mul]; ring
section SimpleKnotKernel
variable {Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ} {p m₀ : Fin d → ℕ}
  {a b : Fin d → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
include hk₀
/-- Nonnegativity of `thbConvolutionKernel` for any simple open base knot sequence `k₀`. -/
theorem thbConvolutionKernel_nonneg (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ thbConvolutionKernel Ω k₀ p m₀ L a b x y := by
  rw [thbConvolutionKernel_apply]; refine Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact div_nonneg (mul_nonneg (truncBasis_nonneg hk₀ Ω L ℓ.val _ x)
        (truncBasis_nonneg hk₀ Ω L ℓ.val _ y))
      (setIntegral_nonneg (measurableSet_openBox a b) fun z _ ↦ truncBasis_nonneg hk₀ Ω L ℓ.val _ z)
  · exact le_rfl
private lemma integrableOn_thbKernelTerm_mul (L : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g (openBox a b) volume) (x : EuclideanSpace ℝ (Fin d)) (ℓ : Fin (L + 1))
    (j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val)) : IntegrableOn (fun y ↦ (if IsTHBSelected Ω k₀
      p m₀ L ℓ.val j then (truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x * truncBasis Ω k₀
      p m₀ L ℓ.val (fun i ↦ (j i).val) y / ∫ z in openBox a b, truncBasis Ω k₀ p m₀ L ℓ.val
      (fun i ↦ (j i).val) z) else 0) * g y) (openBox a b) volume := by
  by_cases hsel : IsTHBSelected Ω k₀ p m₀ L ℓ.val j
  · simp only [ite_eq_left hsel]
    have hmul : IntegrableOn (fun y ↦ truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) y * g y)
        (openBox a b) volume := hg.bdd_mul
      (measurable_truncBasis Ω k₀ p m₀ L ℓ.val _).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (truncBasis_nonneg hk₀ Ω L ℓ.val _ y)]
        exact truncBasis_le_one hk₀ Ω L ℓ.val _ y)
    rw [show (fun y ↦ (truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x *
          truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) y /
          ∫ z in openBox a b, truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) z) * g y) =
        fun y ↦ (truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x /
          ∫ z in openBox a b, truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) z) *
          (truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) y * g y) from funext fun y ↦ by ring]
    exact hmul.const_mul _
  · simp only [ite_eq_right hsel, zero_mul]; exact integrableOn_zero
private lemma integrableOn_thbConvolutionKernel_mul (L : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g (openBox a b) volume) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ thbConvolutionKernel Ω k₀ p m₀ L a b x y * g y) (openBox a b) volume := by
  simp_rw [thbConvolutionKernel_apply, Finset.sum_mul]
  exact integrable_finsetSum univ fun ℓ _ ↦
    integrable_finsetSum univ fun j _ ↦ integrableOn_thbKernelTerm_mul hk₀ L hg x ℓ j
/-- Exact integral-transform identity expressing `BSpline.thbQuasiInterp` as integration against
`thbConvolutionKernel` over `BSpline.openBox a b`. -/
theorem quasiInterp_eq_integral_thbConvolutionKernel (L : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g (openBox a b) volume) (x : EuclideanSpace ℝ (Fin d)) :
    thbQuasiInterp Ω k₀ p m₀ L a b g x =
      ∫ y in openBox a b, thbConvolutionKernel Ω k₀ p m₀ L a b x y * g y := by
  rw [show (fun y ↦ thbConvolutionKernel Ω k₀ p m₀ L a b x y * g y) = fun y ↦ ∑ ℓ : Fin (L + 1),
      ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val), (if IsTHBSelected Ω k₀ p m₀ L ℓ.val j then
        truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x *
          truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) y /
          ∫ z in openBox a b, truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) z else 0) * g y
      from by ext y; simp [thbConvolutionKernel_apply, Finset.sum_mul],
    integral_finsetSum univ fun ℓ _ ↦ integrable_finsetSum univ fun j _ ↦
      integrableOn_thbKernelTerm_mul hk₀ L hg x ℓ j, thbQuasiInterp_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_finsetSum univ fun j _ ↦ integrableOn_thbKernelTerm_mul hk₀ L hg x ℓ j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hsel
  · rw [thbQuasiInterpCoeff_def]; exact (setIntegral_thbTerm_eq
      (truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val)) _ g a b x).symm
  · simp
section NestedDomains
variable (L : ℕ) (hΩ_nested : ∀ r < L, Ω (r + 1) ⊆ Ω r)
  (hΩ_closed : ∀ r ≤ L, IsClosed (Ω r)) (hΩ₀ : closedBox a b ⊆ Ω 0)
include L hΩ_nested hΩ_closed hΩ₀
/-- Right Markov property $\int_{\Omega_{\mathrm{img}}} \mathcal{K}(x, y)\,dy = 1$ for every
`x ∈ BSpline.halfOpenBox a b`. -/
theorem integral_thbConvolutionKernel_eq_one_right {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ halfOpenBox a b) :
    ∫ y in openBox a b, thbConvolutionKernel Ω k₀ p m₀ L a b x y = 1 := by
  have hq := quasiInterp_eq_integral_thbConvolutionKernel (Ω := Ω) hk₀ L
    (integrableOn_const (C := (1 : ℝ)) (volume_openBox_lt_top a b).ne) x
  simp only [mul_one] at hq; rw [← hq]
  exact thbQuasiInterp_const hk₀ L hΩ_nested hΩ_closed hΩ₀ 1 hx
/-- Left Markov property $\int_{\Omega_{\mathrm{img}}} \mathcal{K}(x, y)\,dx = 1$ for every
`y ∈ BSpline.halfOpenBox a b`. -/
theorem integral_thbConvolutionKernel_eq_one_left {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ halfOpenBox a b) :
    ∫ x in openBox a b, thbConvolutionKernel Ω k₀ p m₀ L a b x y = 1 := by
  simp_rw [thbConvolutionKernel_symm Ω k₀ p m₀ L a b _ y]
  exact integral_thbConvolutionKernel_eq_one_right hk₀ L hΩ_nested hΩ_closed hΩ₀ hy
private lemma setIntegral_thbKernel_const (c : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ halfOpenBox a b) :
    ∫ y in openBox a b, thbConvolutionKernel Ω k₀ p m₀ L a b x y * c = c := by
  rw [show (fun y ↦ thbConvolutionKernel Ω k₀ p m₀ L a b x y * c) =
      fun y ↦ c * thbConvolutionKernel Ω k₀ p m₀ L a b x y from funext fun y ↦ mul_comm _ _,
    MeasureTheory.integral_const_mul,
    integral_thbConvolutionKernel_eq_one_right hk₀ L hΩ_nested hΩ_closed hΩ₀ hx, mul_one]
/-- Lower range preservation for `BSpline.thbQuasiInterp` on `BSpline.halfOpenBox a b`. -/
theorem le_quasiInterp_of_le {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g (openBox a b) volume) {m : ℝ} (hm : ∀ y ∈ openBox a b, m ≤ g y)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenBox a b) :
    m ≤ thbQuasiInterp Ω k₀ p m₀ L a b g x := by
  have hle := setIntegral_mono_on (integrableOn_thbConvolutionKernel_mul (Ω := Ω) hk₀ L
      (integrableOn_const (C := m) (volume_openBox_lt_top a b).ne) x)
    (integrableOn_thbConvolutionKernel_mul (Ω := Ω) hk₀ L hg x) (measurableSet_openBox a b)
    fun y hy ↦ mul_le_mul_of_nonneg_left (hm y hy) (thbConvolutionKernel_nonneg (Ω := Ω) hk₀ L x y)
  rwa [← quasiInterp_eq_integral_thbConvolutionKernel (Ω := Ω) hk₀ L hg x,
    setIntegral_thbKernel_const hk₀ L hΩ_nested hΩ_closed hΩ₀ m hx] at hle
/-- Upper range preservation for `BSpline.thbQuasiInterp` on `BSpline.halfOpenBox a b`. -/
theorem quasiInterp_le_of_le {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g (openBox a b) volume) {M : ℝ} (hM : ∀ y ∈ openBox a b, g y ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenBox a b) :
    thbQuasiInterp Ω k₀ p m₀ L a b g x ≤ M := by
  have hle := setIntegral_mono_on (integrableOn_thbConvolutionKernel_mul (Ω := Ω) hk₀ L hg x)
    (integrableOn_thbConvolutionKernel_mul (Ω := Ω) hk₀ L
      (integrableOn_const (C := M) (volume_openBox_lt_top a b).ne) x) (measurableSet_openBox a b)
    fun y hy ↦ mul_le_mul_of_nonneg_left (hM y hy) (thbConvolutionKernel_nonneg (Ω := Ω) hk₀ L x y)
  rwa [← quasiInterp_eq_integral_thbConvolutionKernel (Ω := Ω) hk₀ L hg x,
    setIntegral_thbKernel_const hk₀ L hΩ_nested hΩ_closed hΩ₀ M hx] at hle
end NestedDomains
end SimpleKnotKernel
/-- Single-level B-spline control point level set value
$a_j = \frac{\int_{\Omega_{\mathrm{img}}} N_j(\boldsymbol{x}) g(\boldsymbol{x})\,d\boldsymbol{x}}
{\int_{\Omega_{\mathrm{img}}} N_j(\boldsymbol{x})\,d\boldsymbol{x}}$. -/
@[expose] noncomputable def bsplineControlCoeff (k₀ : Fin d → ℕ → ℝ) (p : Fin d → ℕ)
    (a b : Fin d → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d → ℕ) : ℝ :=
  (∫ x in openBox a b, tensorBasisOn k₀ p j x * g x) / (∫ x in openBox a b, tensorBasisOn k₀ p j x)
theorem bsplineControlCoeff_def (k₀ : Fin d → ℕ → ℝ) (p : Fin d → ℕ)
    (a b : Fin d → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d → ℕ) :
    bsplineControlCoeff k₀ p a b g j = (∫ x in openBox a b, tensorBasisOn k₀ p j x * g x) /
      (∫ x in openBox a b, tensorBasisOn k₀ p j x) := rfl
/-- Specialization of `BSpline.thbQuasiInterp` at `L = 0` and `Ω = fun _ ↦ closedBox a b`
to the regular single-level tensor-product B-spline level set expansion (Eq. (5)). -/
theorem regularLevelSet_eq_bsplineSum {k₀ : Fin d → ℕ → ℝ} {p m₀ : Fin d → ℕ} {a b : Fin d → ℝ}
    (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    thbQuasiInterp (fun _ ↦ closedBox a b) k₀ p m₀ 0 a b g x = ∑ j : TensorIndex p m₀,
      bsplineControlCoeff k₀ p a b g (fun i ↦ (j i).val) *
        tensorBasisOn k₀ p (fun i ↦ (j i).val) x := by
  rw [thbQuasiInterp_apply, Fin.sum_univ_one]; simp only [Fin.val_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsel : IsTHBSelected (fun _ ↦ closedBox a b) k₀ p m₀ 0 0 j := by
    rw [isTHBSelected_top_iff, dyadicKnot_zero]; exact closedSupport_subset_closedBox hk₀ _
  rw [ite_eq_left hsel, thbQuasiInterpCoeff_def, bsplineControlCoeff_def]
  simp_rw [truncBasis_at_top]; rfl
/-- **Exact grayscale mass conservation** for THB-spline quasi-interpolation of a voxel image:
$\int_{\Omega_{\mathrm{img}}} f = \int_{\Omega_{\mathrm{img}}} g =
(\prod_r \Delta_r) \sum_v \alpha(v)$. -/
theorem integral_quasiInterp_voxelGrayscale_eq {dims : Fin d → ℕ} {Δ : Fin d → ℝ}
    (hΔ : ∀ r, 0 < Δ r) {Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ}
    {p m₀ : Fin d → ℕ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) 0 (imageLength dims Δ i))
    (L : ℕ) (hΩ_nested : ∀ r < L, Ω (r + 1) ⊆ Ω r) (hΩ_closed : ∀ r ≤ L, IsClosed (Ω r))
    (hΩ₀ : imageClosedBox dims Δ ⊆ Ω 0) (α : VoxelIndex dims → ℝ) : ∫ x in imageOpenBox dims Δ,
      thbQuasiInterp Ω k₀ p m₀ L 0 (imageLength dims Δ) (voxelGrayscale dims Δ α) x =
      (∏ r : Fin d, Δ r) * ∑ v : VoxelIndex dims, α v := by
  rw [imageOpenBox_def, integral_thbQuasiInterp_eq (a := 0) hk₀ L hΩ_nested hΩ_closed hΩ₀
    (integrableOn_voxelGrayscale dims Δ α)]
  exact integral_voxelGrayscale_eq hΔ α
/-- Smooth spline-segmented domain `{x ∈ imageOpenBox dims Δ | gCrit < thbQuasiInterp ... x}`. -/
@[expose] def splineSegmentedDomain (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))) (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (gCrit : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ imageOpenBox dims Δ | gCrit < thbQuasiInterp Ω k₀ p m₀ L 0 (imageLength dims Δ) g x}
theorem splineSegmentedDomain_def (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))) (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (gCrit : ℝ) :
    splineSegmentedDomain dims Δ Ω k₀ p m₀ L g gCrit =
      {x ∈ imageOpenBox dims Δ |
        gCrit < thbQuasiInterp Ω k₀ p m₀ L 0 (imageLength dims Δ) g x} := rfl
@[simp, grind =] theorem mem_splineSegmentedDomain {dims : Fin d → ℕ} {Δ : Fin d → ℝ}
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ} {p m₀ : Fin d → ℕ} {L : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {gCrit : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ splineSegmentedDomain dims Δ Ω k₀ p m₀ L g gCrit ↔ x ∈ imageOpenBox dims Δ ∧
      gCrit < thbQuasiInterp Ω k₀ p m₀ L 0 (imageLength dims Δ) g x := Iff.rfl
end THBConvolutionKernel

/-! ### 3. Moving-Window Anomaly Flagging and THB Refinement Hierarchy -/
section AnomalyFlaggingAndHierarchy
variable {d : ℕ}
/-- Window-local topological comparison operator comparing foreground regions `V ∩ W` vs `F ∩ W`
and window-void regions `Vᶜ ∩ W` vs `Fᶜ ∩ W` inside a window `W`. -/
@[expose]
noncomputable def windowCompareOn (dims : Fin d → ℕ) (W V F : Finset (VoxelIndex dims)) : Bool := by
  classical
  exact decide ((∀ c : ℤ, (eulerBuckets dims (V ∩ W) c).card = (eulerBuckets dims (F ∩ W) c).card) ∧
    (∀ c : ℤ, (eulerBuckets dims (Vᶜ ∩ W) c).card = (eulerBuckets dims (Fᶜ ∩ W) c).card))
theorem windowCompareOn_def (dims : Fin d → ℕ) (W V F : Finset (VoxelIndex dims)) :
    windowCompareOn dims W V F = by
      classical
      exact decide ((∀ c : ℤ, (eulerBuckets dims (V ∩ W) c).card = (eulerBuckets dims
        (F ∩ W) c).card) ∧ (∀ c : ℤ, (eulerBuckets dims (Vᶜ ∩ W) c).card =
        (eulerBuckets dims (Fᶜ ∩ W) c).card)) := rfl
@[simp, grind =] theorem windowCompareOn_eq_true_iff (dims : Fin d → ℕ)
    (W V F : Finset (VoxelIndex dims)) : windowCompareOn dims W V F = true ↔
      (∀ c : ℤ, (eulerBuckets dims (V ∩ W) c).card = (eulerBuckets dims (F ∩ W) c).card) ∧
      (∀ c : ℤ, (eulerBuckets dims (Vᶜ ∩ W) c).card = (eulerBuckets dims (Fᶜ ∩ W) c).card) := by
  classical
  rw [windowCompareOn_def, decide_eq_true_eq]
@[simp] theorem windowCompareOn_compl (dims : Fin d → ℕ) (W V F : Finset (VoxelIndex dims)) :
    windowCompareOn dims W Vᶜ Fᶜ = windowCompareOn dims W V F := by
  rw [Bool.eq_iff_iff, windowCompareOn_eq_true_iff, windowCompareOn_eq_true_iff,
    compl_compl, compl_compl, and_comm]
/-- Finite set of voxels whose `r`-neighborhood moving window detects a topological discrepancy
between `V` and the masked smoothed image `F`. -/
@[expose] noncomputable def windowAnomalyVoxels (dims : Fin d → ℕ) (r : ℕ)
    (V F : Finset (VoxelIndex dims)) : Finset (VoxelIndex dims) :=
  Finset.univ.filter fun v ↦ !windowCompareOn dims (movingWindow dims r v) V F
theorem windowAnomalyVoxels_def (dims : Fin d → ℕ) (r : ℕ) (V F : Finset (VoxelIndex dims)) :
    windowAnomalyVoxels dims r V F =
      Finset.univ.filter fun v ↦ !windowCompareOn dims (movingWindow dims r v) V F := rfl
@[simp, grind =] theorem mem_windowAnomalyVoxels {dims : Fin d → ℕ} {r : ℕ}
    {V F : Finset (VoxelIndex dims)} {v : VoxelIndex dims} : v ∈ windowAnomalyVoxels dims r V F ↔
      windowCompareOn dims (movingWindow dims r v) V F = false := by simp [windowAnomalyVoxels_def]
/-- No topological anomalies are flagged iff `windowCompareOn` holds on every moving window. -/
theorem windowAnomalyVoxels_eq_empty_iff (dims : Fin d → ℕ) (r : ℕ)
    (V F : Finset (VoxelIndex dims)) : windowAnomalyVoxels dims r V F = ∅ ↔
      ∀ v : VoxelIndex dims, windowCompareOn dims (movingWindow dims r v) V F = true :=
  Finset.eq_empty_iff_forall_notMem.trans <| forall_congr' fun _ ↦ by
    rw [mem_windowAnomalyVoxels, Bool.not_eq_false]
/-- Complement invariance of moving-window anomaly flagging:
`windowAnomalyVoxels dims r Vᶜ Fᶜ = windowAnomalyVoxels dims r V F`. -/
@[simp] theorem windowAnomalyVoxels_compl (dims : Fin d → ℕ) (r : ℕ)
    (V F : Finset (VoxelIndex dims)) :
    windowAnomalyVoxels dims r Vᶜ Fᶜ = windowAnomalyVoxels dims r V F := by
  ext v; simp [mem_windowAnomalyVoxels, windowCompareOn_compl]
/-- Closed Euclidean domain covered by a finite set of flagged voxels `A`. -/
@[expose] def flaggedVoxelDomain (Δ : Fin d → ℝ) {dims : Fin d → ℕ} (A : Finset (VoxelIndex dims)) :
    Set (EuclideanSpace ℝ (Fin d)) := ⋃ v ∈ A, voxelClosedBox Δ v
theorem flaggedVoxelDomain_def (Δ : Fin d → ℝ) {dims : Fin d → ℕ} (A : Finset (VoxelIndex dims)) :
    flaggedVoxelDomain Δ A = ⋃ v ∈ A, voxelClosedBox Δ v := rfl
@[simp, grind =] theorem mem_flaggedVoxelDomain {Δ : Fin d → ℝ} {dims : Fin d → ℕ}
    {A : Finset (VoxelIndex dims)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ flaggedVoxelDomain Δ A ↔ ∃ v ∈ A, x ∈ voxelClosedBox Δ v := by simp [flaggedVoxelDomain_def]
/-- Every `flaggedVoxelDomain Δ A` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_flaggedVoxelDomain (Δ : Fin d → ℝ) {dims : Fin d → ℕ}
    (A : Finset (VoxelIndex dims)) : IsClosed (flaggedVoxelDomain Δ A) :=
  A.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedBox _ _
/-- Monotonicity of `flaggedVoxelDomain` with respect to voxel-set inclusion. -/
theorem flaggedVoxelDomain_mono (Δ : Fin d → ℝ) {dims : Fin d → ℕ}
    {A B : Finset (VoxelIndex dims)} (hAB : A ⊆ B) :
    flaggedVoxelDomain Δ A ⊆ flaggedVoxelDomain Δ B := fun _ hx ↦ by
  rw [mem_flaggedVoxelDomain] at hx ⊢; obtain ⟨v, hvA, hxv⟩ := hx; exact ⟨v, hAB hvA, hxv⟩
/-- Nested hierarchy of THB refinement domains induced by levelwise flagged voxel sets `A`:
level `0` is `imageClosedBox dims Δ`, and level `ℓ + 1` is `flaggedVoxelDomain Δ (A (ℓ + 1))`. -/
@[expose] def nestedVoxelRefinementDomains (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (A : ℕ → Finset (VoxelIndex dims)) : ℕ → Set (EuclideanSpace ℝ (Fin d))
  | 0 => imageClosedBox dims Δ | ℓ + 1 => flaggedVoxelDomain Δ (A (ℓ + 1))
@[simp, grind =] theorem nestedVoxelRefinementDomains_zero (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (A : ℕ → Finset (VoxelIndex dims)) :
    nestedVoxelRefinementDomains dims Δ A 0 = imageClosedBox dims Δ := rfl
@[simp, grind =] theorem nestedVoxelRefinementDomains_succ (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (A : ℕ → Finset (VoxelIndex dims)) (ℓ : ℕ) :
    nestedVoxelRefinementDomains dims Δ A (ℓ + 1) = flaggedVoxelDomain Δ (A (ℓ + 1)) := rfl
/-- Monotone decreasing flagged voxel sets yield nested refinement domains
`Ω (r + 1) ⊆ Ω r` for `r < L` whenever `∀ i, 0 ≤ Δ i`. -/
theorem nestedVoxelRefinementDomains_nested (dims : Fin d → ℕ) {Δ : Fin d → ℝ}
    (hΔ : ∀ i, 0 ≤ Δ i) {A : ℕ → Finset (VoxelIndex dims)} (L : ℕ)
    (hA : ∀ r < L, A (r + 1) ⊆ A r) : ∀ r < L,
      nestedVoxelRefinementDomains dims Δ A (r + 1) ⊆ nestedVoxelRefinementDomains dims Δ A r := by
  intro r hr; cases r with
  | zero =>
    intro x hx; rw [nestedVoxelRefinementDomains_succ, mem_flaggedVoxelDomain] at hx
    obtain ⟨v, _, hxv⟩ := hx; rw [mem_voxelClosedBox] at hxv
    rw [nestedVoxelRefinementDomains_zero, mem_imageClosedBox]; intro i
    have h2 : ((v i).val + 1 : ℝ) ≤ dims i := by exact_mod_cast (v i).isLt
    exact ⟨(mul_nonneg (hΔ i) (Nat.cast_nonneg _)).trans (hxv i).1,
      (hxv i).2.trans (mul_le_mul_of_nonneg_left h2 (hΔ i))⟩
  | succ r => exact flaggedVoxelDomain_mono Δ (hA (r + 1) hr)
/-- Every domain in `nestedVoxelRefinementDomains` is closed. -/
theorem isClosed_nestedVoxelRefinementDomains (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (A : ℕ → Finset (VoxelIndex dims)) (L : ℕ) :
    ∀ r ≤ L, IsClosed (nestedVoxelRefinementDomains dims Δ A r) := fun r _ ↦ by
  cases r with
  | zero => exact isClosed_closedBox 0 (imageLength dims Δ)
  | succ r => exact isClosed_flaggedVoxelDomain Δ (A (r + 1))
/-- Level `0` of `nestedVoxelRefinementDomains` covers `BSpline.closedBox 0 (imageLength dims Δ)`.
-/
theorem closedBox_subset_nestedVoxelRefinementDomains_zero (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (A : ℕ → Finset (VoxelIndex dims)) :
    closedBox 0 (imageLength dims Δ) ⊆ nestedVoxelRefinementDomains dims Δ A 0 := Set.Subset.rfl
/-- Uniformly refined voxel dimensions `2 ^ ℓ * dims r` at hierarchical level `ℓ`. -/
def refinedDims (dims : Fin d → ℕ) (ℓ : ℕ) (r : Fin d) : ℕ := 2 ^ ℓ * dims r
/-- Uniformly refined voxel side length `Δ r / 2 ^ ℓ` at hierarchical level `ℓ`. -/
noncomputable def refinedVoxelSize (Δ : Fin d → ℝ) (ℓ : ℕ) (r : Fin d) : ℝ := Δ r / (2 : ℝ) ^ ℓ
/-- Active level-`ℓ` voxel mesh $\mathcal{V}^\ell = \{ v \in \mathcal{V}_{\mathrm{vox}}^\ell
\mid v \cap \Omega^\ell \neq \emptyset \}$ (Eq. (27)). -/
noncomputable def activeVoxelMesh (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))) (ℓ : ℕ) :
    Finset (VoxelIndex (refinedDims dims ℓ)) :=
  Finset.univ.filter fun v ↦ (voxelClosedBox (refinedVoxelSize Δ ℓ) v ∩ Ω ℓ).Nonempty
@[simp, grind =] theorem mem_activeVoxelMesh_iff (dims : Fin d → ℕ) (Δ : Fin d → ℝ)
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))) (ℓ : ℕ) (v : VoxelIndex (refinedDims dims ℓ)) :
    v ∈ activeVoxelMesh dims Δ Ω ℓ ↔
      (voxelClosedBox (refinedVoxelSize Δ ℓ) v ∩ Ω ℓ).Nonempty := by simp [activeVoxelMesh]
/-- At level `0`, if `∀ r, 0 ≤ Δ r` and `imageClosedBox dims Δ ⊆ Ω 0`, every voxel belongs to
`activeVoxelMesh`. -/
theorem activeVoxelMesh_zero_eq_univ (dims : Fin d → ℕ) {Δ : Fin d → ℝ} (hΔ : ∀ r, 0 ≤ Δ r)
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hΩ₀ : imageClosedBox dims Δ ⊆ Ω 0) :
    activeVoxelMesh dims Δ Ω 0 = Finset.univ := by
  ext v; simp only [mem_activeVoxelMesh_iff, Finset.mem_univ, iff_true]
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun r ↦ refinedVoxelSize Δ 0 r * (v r).val)
  refine ⟨x, mem_voxelClosedBox.mpr fun r ↦ ?_, hΩ₀ (mem_imageClosedBox.mpr fun r ↦ ?_)⟩
  · have hnn : 0 ≤ refinedVoxelSize Δ 0 r := by rw [refinedVoxelSize, pow_zero, div_one]; exact hΔ r
    exact ⟨le_rfl, by dsimp [x]; linarith⟩
  · have h : (v r).val < 2 ^ 0 * dims r := (v r).isLt
    have hv_le : ((v r).val : ℝ) ≤ dims r := by
      exact_mod_cast (by simpa using h : (v r).val < dims r).le
    rw [show x r = Δ r * (v r).val by dsimp [x, refinedVoxelSize]; simp]
    exact ⟨mul_nonneg (hΔ r) (Nat.cast_nonneg _), mul_le_mul_of_nonneg_left hv_le (hΔ r)⟩
/-- Active level-`ℓ` B-spline index set $\mathcal{B}(\mathcal{V}^\ell) = \{ N \in
\mathcal{B}(\mathcal{V}_{\mathrm{vox}}^\ell) \mid \mathrm{supp}(N) \cap \Omega^\ell \neq
\emptyset \}$ (Eq. (28)). -/
noncomputable def activeLevelSplineSet (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (ℓ : ℕ) :
    Finset (TensorIndex p (dyadicLastIdx p m₀ ℓ)) := Finset.univ.filter fun j ↦
  (closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ∩ Ω ℓ).Nonempty
@[simp, grind =] theorem mem_activeLevelSplineSet_iff (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (ℓ : ℕ) (j : TensorIndex p (dyadicLastIdx p m₀ ℓ)) :
    j ∈ activeLevelSplineSet Ω k₀ p m₀ ℓ ↔ (closedSupport (dyadicKnot k₀ p m₀ ℓ) p
      (fun i ↦ (j i).val) ∩ Ω ℓ).Nonempty := by simp [activeLevelSplineSet]
/-- Level-`ℓ` THB-spline selected index set $\mathcal{H}(\mathcal{V}^\ell)$ (Eqs. (29)–(31)). -/
noncomputable def thbBasisIndexSet (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L ℓ : ℕ) :
    Finset (TensorIndex p (dyadicLastIdx p m₀ ℓ)) :=
  Finset.univ.filter fun j ↦ IsTHBSelected Ω k₀ p m₀ L ℓ j
@[simp, grind =] theorem mem_thbBasisIndexSet_iff (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L ℓ : ℕ) (j : TensorIndex p (dyadicLastIdx p m₀ ℓ)) :
    j ∈ thbBasisIndexSet Ω k₀ p m₀ L ℓ ↔ IsTHBSelected Ω k₀ p m₀ L ℓ j := by simp [thbBasisIndexSet]
section THBSelectionBridge
variable {Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ} {p m₀ : Fin d → ℕ}
  {a b : Fin d → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
include hk₀
/-- Every THB-selected spline at level `ℓ` belongs to `activeLevelSplineSet` for simple open base
knots `k₀`. -/
theorem thbBasisIndexSet_subset_activeLevelSplineSet (L ℓ : ℕ) :
    thbBasisIndexSet Ω k₀ p m₀ L ℓ ⊆ activeLevelSplineSet Ω k₀ p m₀ ℓ := fun j hj ↦ by
  rw [mem_thbBasisIndexSet_iff, isTHBSelected_iff] at hj; rw [mem_activeLevelSplineSet_iff]
  have hk_ℓ := isSimpleOpenKnot_dyadicKnot hk₀ ℓ
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ dyadicKnot k₀ p m₀ ℓ i (j i).val)
  exact ⟨x, mem_closedSupport.mpr fun i ↦ ⟨le_rfl, ((hk_ℓ i).knot_lt_add_succ
    (by simpa [numBasis_def] using (j i).isLt)).le⟩, hj.2.1 (mem_closedSupport.mpr fun i ↦ ⟨le_rfl,
      ((hk_ℓ i).knot_lt_add_succ (by simpa [numBasis_def] using (j i).isLt)).le⟩)⟩
/-- Finest-level (`ℓ = L`) THB-spline selection characterization (Eq. (29)). -/
theorem mem_thbBasisIndexSet_top_iff (L : ℕ) (j : TensorIndex p (dyadicLastIdx p m₀ L)) :
    j ∈ thbBasisIndexSet Ω k₀ p m₀ L L ↔ j ∈ activeLevelSplineSet Ω k₀ p m₀ L ∧
      closedSupport (dyadicKnot k₀ p m₀ L) p (fun i ↦ (j i).val) ⊆ Ω L :=
  ⟨fun hj ↦ ⟨thbBasisIndexSet_subset_activeLevelSplineSet hk₀ L L hj,
      (isTHBSelected_top_iff Ω k₀ p m₀ L j).mp ((mem_thbBasisIndexSet_iff Ω k₀ p m₀ L L j).mp hj)⟩,
    fun ⟨_, hsub⟩ ↦ (mem_thbBasisIndexSet_iff Ω k₀ p m₀ L L j).mpr
      ((isTHBSelected_top_iff Ω k₀ p m₀ L j).mpr hsub)⟩
/-- Coarse-level (`ℓ < L`) THB-spline selection characterization (Eq. (30)). -/
theorem mem_thbBasisIndexSet_lt_iff {L ℓ : ℕ} (hℓ : ℓ < L)
    (j : TensorIndex p (dyadicLastIdx p m₀ ℓ)) :
    j ∈ thbBasisIndexSet Ω k₀ p m₀ L ℓ ↔ j ∈ activeLevelSplineSet Ω k₀ p m₀ ℓ ∧
      closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω ℓ ∧
      ¬ closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω (ℓ + 1) := by
  refine ⟨fun hj ↦ ?_, fun ⟨_, h1, h2⟩ ↦ (mem_thbBasisIndexSet_iff Ω k₀ p m₀ L ℓ j).mpr
      ((isTHBSelected_lt_iff Ω k₀ p m₀ hℓ j).mpr ⟨h1, h2⟩)⟩
  have hsel := (isTHBSelected_lt_iff Ω k₀ p m₀ hℓ j).mp
    ((mem_thbBasisIndexSet_iff Ω k₀ p m₀ L ℓ j).mp hj)
  exact ⟨thbBasisIndexSet_subset_activeLevelSplineSet hk₀ L ℓ hj, hsel.1, hsel.2⟩
end THBSelectionBridge
/-- Hierarchical union form of `BSpline.thbQuasiInterp` summed over `thbBasisIndexSet`
(Eq. (31)). -/
theorem quasiInterp_eq_sum_thbBasisIndexSet (Ω : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ) (a b : Fin d → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    thbQuasiInterp Ω k₀ p m₀ L a b g x = ∑ ℓ : Fin (L + 1),
      ∑ j ∈ thbBasisIndexSet Ω k₀ p m₀ L ℓ.val,
        thbQuasiInterpCoeff Ω k₀ p m₀ L a b g ℓ.val (fun i ↦ (j i).val) *
          truncBasis Ω k₀ p m₀ L ℓ.val (fun i ↦ (j i).val) x := by
  rw [thbQuasiInterp_apply]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [thbBasisIndexSet, Finset.sum_filter]
end AnomalyFlaggingAndHierarchy

/-! ### 4. Concrete 2D Intended-Domain THB Voxel Segmentation Witness -/
section Witness2D
private lemma isSimpleOpenKnot_witness2D :
    IsSimpleOpenKnot (clampedUniformKnot 2 1 0 1) 1 5 0 1 := by
  refine ⟨by decide, zero_lt_one, monotone_clampedUniformKnot 2 1 zero_le_one,
    fun j hj ↦ clampedUniformKnot_of_le 2 1 0 1 hj, ?_,
    fun j hj ↦ clampedUniformKnot_of_ge (by decide : 1 ≤ 2) 0 1 hj⟩
  intro i hi j hj hij; rw [Set.mem_Icc] at hi hj
  have hcases (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 3) : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases i hi.1 hi.2 with rfl | rfl | rfl <;> rcases hcases j hj.1 hj.2 with
    rfl | rfl | rfl <;> first | omega | (norm_num [clampedUniformKnot_def])
private lemma witness2D_knot0_eval :
    let k := clampedUniformKnot 2 1 0 1
    k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1 / 2 ∧ k 3 = 1 ∧ k 4 = 1 := by norm_num [clampedUniformKnot_def]
private lemma witness2D_knot1_eval (i : Fin 2) :
    let k₁ := dyadicKnot (fun _ : Fin 2 ↦ clampedUniformKnot 2 1 0 1) ![1, 1] ![5, 5] 1 i
    k₁ 0 = 0 ∧ k₁ 1 = 0 ∧ k₁ 2 = 1 / 4 ∧ k₁ 3 = 1 / 2 ∧ k₁ 4 = 3 / 4 ∧ k₁ 5 = 1 ∧ k₁ 6 = 1 := by
  intro k₁; obtain ⟨h0, h1, h2, h3, _⟩ := witness2D_knot0_eval
  have hk1 : k₁ = bisectKnot (clampedUniformKnot 2 1 0 1) 1 5 := by
    change dyadicKnot _ ![1, 1] ![5, 5] 1 i = _
    rw [dyadicKnot_succ_apply, dyadicKnot_zero, dyadicLastIdx_zero,
      show (![1, 1] : Fin 2 → ℕ) i = 1 by fin_cases i <;> rfl,
      show (![5, 5] : Fin 2 → ℕ) i = 5 by fin_cases i <;> rfl]
  have hk0 : ∀ j ≤ 1, k₁ j = 0 := fun j hj ↦ by
    rw [hk1, bisectKnot_def]; dsimp only; rw [ite_eq_left hj]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> [exact h0; exact h1]
  have hm5 : 2 * (1 + 1) ≤ 5 := by decide
  refine ⟨hk0 0 (by decide), hk0 1 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk1, bisectKnot_odd (c := 0) (by rw [numSpans_def]; decide), h1, h2]; norm_num
  · rw [hk1]; simpa [h2] using bisectKnot_even (k := clampedUniformKnot 2 1 0 1) (c := 1) hm5
      (by rw [numSpans_def]; decide)
  · rw [hk1, bisectKnot_odd (c := 1) (by rw [numSpans_def]; decide), h2, h3]; norm_num
  · rw [hk1]; simpa [h3] using bisectKnot_even_succ (k := clampedUniformKnot 2 1 0 1) (c := 1) hm5
      (by rw [numSpans_def]; decide)
  · rw [hk1, bisectKnot_def]; dsimp only
    rw [ite_eq_right (by decide : ¬ 6 ≤ 1), ite_eq_right (by rw [numSpans_def]; decide)]; exact h3
private lemma witness2D_basis1_eq_zero_of_ne_one (hk₁ : IsSimpleOpenKnot (dyadicKnot
      (fun _ : Fin 2 ↦ clampedUniformKnot 2 1 0 1) ![1, 1] ![5, 5] 1 0) 1 7 0 1)
    {q : ℕ} (hq : q < 5) (hq1 : q ≠ 1) : basis (dyadicKnot (fun _ : Fin 2 ↦
      clampedUniformKnot 2 1 0 1) ![1, 1] ![5, 5] 1 0) 1 q (1 / 4) = 0 := by
  obtain ⟨_, _, h12, h13, h14, _, _⟩ := witness2D_knot1_eval 0
  rcases (by omega : q = 0 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl
  · exact basis_eq_zero_of_le hk₁.monotone (by rw [h12])
  · have hb03 : basis _ 0 3 (1 / 4) = 0 := basis_eq_zero_of_lt hk₁.monotone (by rw [h13]; norm_num)
    rw [basis_succ_apply, hb03, h12, h13, h14]; norm_num
  · exact basis_eq_zero_of_lt hk₁.monotone (by rw [h13]; norm_num)
  · exact basis_eq_zero_of_lt hk₁.monotone (by rw [h14]; norm_num)
private lemma witness2D_anomaly_eq (v₀ : VoxelIndex ![2, 2]) :
    windowAnomalyVoxels ![2, 2] 0 {v₀} ∅ = {v₀} := by
  ext v; rw [mem_windowAnomalyVoxels, Finset.mem_singleton]; by_cases hv : v = v₀
  · subst hv; simp only [iff_true]; by_contra hne
    have h1 := ((windowCompareOn_eq_true_iff _ _ _ _).mp (Bool.eq_true_of_not_eq_false hne)).1 1
    rw [show ({v} : Finset _) ∩ movingWindow ![2, 2] 0 v = {v} by simp,
      show (∅ : Finset _) ∩ movingWindow ![2, 2] 0 v = ∅ by simp] at h1
    have hcr : connectedRegions ![2, 2] {v} = {{v}} := connectedRegions_eq_of_partition
      (fun R hR ↦ by rw [Finset.mem_singleton.mp hR]; exact ⟨v, Finset.mem_singleton_self v⟩)
      (fun R hR ↦ by obtain rfl := Finset.mem_singleton.mp hR; intro a b; rw [Subtype.ext
        ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)])
      (fun R hR _ _ w hw _ ↦ by rw [Finset.mem_singleton.mp hR]; exact hw) (by simp)
    rw [show (eulerBuckets ![2, 2] {v} 1).card = 1 from by
        rw [show eulerBuckets ![2, 2] {v} 1 = {{v}} from by
          ext R; rw [mem_eulerBuckets_iff, hcr, Finset.mem_singleton]
          exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ voxelEulerChar_singleton ![2, 2] v⟩⟩,
          Finset.card_singleton],
      show (eulerBuckets ![2, 2] ∅ 1).card = 0 from by
        rw [show eulerBuckets ![2, 2] ∅ 1 = ∅ from by ext R; simp [mem_eulerBuckets_iff],
          Finset.card_empty]] at h1; omega
  · simp only [hv, iff_false, Bool.not_eq_false]; rw [windowCompareOn_eq_true_iff]
    rw [show ({v₀} : Finset _) ∩ movingWindow ![2, 2] 0 v = ∅ by
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton, movingWindow_zero,
          Finset.notMem_empty, iff_false, not_and]; rintro rfl; exact Ne.symm hv,
      show (∅ : Finset _) ∩ movingWindow ![2, 2] 0 v = ∅ by simp,
      show ({v₀} : Finset _)ᶜ ∩ movingWindow ![2, 2] 0 v = {v} by
        ext u; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_singleton,
          movingWindow_zero, and_iff_right_iff_imp]; rintro rfl; exact hv,
      show (∅ : Finset _)ᶜ ∩ movingWindow ![2, 2] 0 v = {v} by
        ext u; simp only [Finset.compl_empty, Finset.univ_inter, movingWindow_zero]]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma witness2D_trunc_zero {Ω : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hk₀ : ∀ i, IsSimpleOpenKnot (clampedUniformKnot 2 1 0 1) (![1, 1] i) (![5, 5] i) 0
      (![1, 1] i)) (hΩ1 : Ω 1 = voxelClosedBox ![1 / 2, 1 / 2]
        (fun i ↦ ⟨0, by fin_cases i <;> decide⟩ : VoxelIndex ![2, 2])) :
    truncBasis Ω (fun _ ↦ clampedUniformKnot 2 1 0 1) ![1, 1] ![5, 5] 1 0 ![1, 1]
      !₂[1 / 4, 1 / 4] = 0 := by
  let k₀ : Fin 2 → ℕ → ℝ := fun _ ↦ clampedUniformKnot 2 1 0 1
  let p : Fin 2 → ℕ := ![1, 1]; let m₀ : Fin 2 → ℕ := ![5, 5]
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 1 / 4]
  let v₀ : VoxelIndex ![2, 2] := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
  rw [truncBasis_apply]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hk₁_0 : IsSimpleOpenKnot (dyadicKnot k₀ p m₀ 1 0) 1 7 0 1 := by
    simpa [p, m₀, dyadicLastIdx_succ_apply, numSpans_def] using isSimpleOpenKnot_dyadicKnot hk₀ 1 0
  by_cases hq1 : (q 0).val = 1 ∧ (q 1).val = 1
  · have hsup : closedSupport (dyadicKnot k₀ p m₀ 1) p (fun i ↦ (q i).val) ⊆ Ω 1 := by
      rw [hΩ1]; intro x hx; rw [mem_closedSupport] at hx; rw [mem_voxelClosedBox]; intro i
      obtain ⟨_, h11, _, h13, _, _, _⟩ := witness2D_knot1_eval i; have hxi := hx i
      rw [show (q i).val = 1 by fin_cases i <;> [exact hq1.1; exact hq1.2],
        show p i = 1 by fin_cases i <;> rfl] at hxi
      dsimp only [k₀, p, m₀] at hxi; rw [h11, h13] at hxi
      fin_cases i <;> norm_num [v₀] at hxi ⊢ <;> exact hxi
    rw [truncCoeff_succ_of_le Ω k₀ p m₀ le_rfl, truncStep_eq_zero_of_subset _ _ _ _ _ _ hsup,
      zero_mul]
  · have htb : tensorBasisOn (dyadicKnot k₀ p m₀ 1) p (fun i ↦ (q i).val) x₀ = 0 := by
      rw [tensorBasisOn_apply, Fin.prod_univ_two]
      rcases (by tauto : (q 0).val ≠ 1 ∨ (q 1).val ≠ 1) with h0 | h1
      · rw [show basis (dyadicKnot k₀ p m₀ 1 0) (p 0) (q 0).val (x₀ 0) = 0 from by
          have hq0 : (q 0).val < 5 := by
            simpa [p, m₀, numBasis_def, dyadicLastIdx_succ_apply] using (q 0).isLt
          simpa [x₀, p, m₀, k₀] using witness2D_basis1_eq_zero_of_ne_one hk₁_0 hq0 h0, zero_mul]
      · rw [show basis (dyadicKnot k₀ p m₀ 1 1) (p 1) (q 1).val (x₀ 1) = 0 from by
          have hq1' : (q 1).val < 5 := by
            simpa [p, m₀, numBasis_def, dyadicLastIdx_succ_apply] using (q 1).isLt
          simpa [x₀, p, m₀, k₀] using witness2D_basis1_eq_zero_of_ne_one hk₁_0 hq1' h1, mul_zero]
    rw [htb, mul_zero]
/-- **Concrete 2D (`d = 2`) intended-domain THB voxel segmentation witness**:
on `[0, 1]²` partitioned into a `2 × 2` voxel grid (`Δ = ![1/2, 1/2]`) with bilinear B-splines
(`p = ![1, 1]`, `m₀ = ![5, 5]`) and 8-bit grayscale data `0 ≤ α v ≤ 255` flagging corner voxel
`v₀ = (0, 0)` via `windowAnomalyVoxels`, verifies `IsSimpleOpenKnot`, nestedness, closedness,
partition of unity, linear independence, strict truncation at `!₂[1/4, 1/4]`, exact integral
conservation, and range bounds `0 ≤ f x ≤ 255` on `[0, 1)²`. -/
theorem exists_thb_voxel_segmentation_2d_witness :
    let dims : Fin 2 → ℕ := ![2, 2]; let Δ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let p : Fin 2 → ℕ := ![1, 1]; let m₀ : Fin 2 → ℕ := ![5, 5]
    let k₀ : Fin 2 → ℕ → ℝ := fun _ ↦ clampedUniformKnot 2 1 0 1
    let v₀ : VoxelIndex dims := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
    let A : ℕ → Finset (VoxelIndex dims) :=
      fun r ↦ if r = 0 then voxelMesh dims else windowAnomalyVoxels dims 0 {v₀} ∅
    let Ω := nestedVoxelRefinementDomains dims Δ A
    let α : VoxelIndex dims → ℝ := fun v ↦ if (v 0).val = 0 ∧ (v 1).val = 0 then 255
      else if (v 0).val = 1 ∧ (v 1).val = 0 then 80
      else if (v 0).val = 0 ∧ (v 1).val = 1 then 40 else 0
    let f := thbQuasiInterp Ω k₀ p m₀ 1 0 ![1, 1] (voxelGrayscale dims Δ α)
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 1 / 4]
    A 1 = {v₀} ∧ Ω 0 = closedBox 0 ![1, 1] ∧ Ω 1 = voxelClosedBox Δ v₀ ∧
      (∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) 0 (![1, 1] i)) ∧
      (∀ r < 1, Ω (r + 1) ⊆ Ω r) ∧ (∀ r ≤ 1, IsClosed (Ω r)) ∧
      closedBox 0 ![1, 1] ⊆ Ω 0 ∧ x₀ ∈ Ω 1 ∧
      IsTHBSelected Ω k₀ p m₀ 1 0 (fun i ↦ ⟨1, by fin_cases i <;> simp [p, m₀, numBasis_def]⟩) ∧
      truncBasis Ω k₀ p m₀ 1 0 ![1, 1] x₀ = 0 ∧ tensorBasisOn k₀ p ![1, 1] x₀ = 1 / 4 ∧
      truncBasis Ω k₀ p m₀ 1 0 ![1, 1] x₀ < tensorBasisOn k₀ p ![1, 1] x₀ ∧
      (∀ x ∈ halfOpenBox 0 ![1, 1], ∑ ℓ : Fin 2, ∑ j : TensorIndex p (dyadicLastIdx p m₀ ℓ.val),
        (if IsTHBSelected Ω k₀ p m₀ 1 ℓ.val j then
          truncBasis Ω k₀ p m₀ 1 ℓ.val (fun i ↦ (j i).val) x else 0) = 1) ∧
      LinearIndependent ℝ (fun (s : THBIndex Ω k₀ p m₀ 1) (x : openBox 0 ![1, 1]) ↦
        truncBasis Ω k₀ p m₀ 1 s.1.1.val (fun i ↦ (s.1.2 i).val) x.1) ∧
      (∫ x in openBox 0 ![1, 1], f x) = (1 / 4 : ℝ) * ∑ v : VoxelIndex dims, α v ∧
      (∀ x ∈ halfOpenBox 0 ![1, 1], 0 ≤ f x ∧ f x ≤ 255) := by
  intro dims Δ p m₀ k₀ v₀ A Ω α f x₀
  have hlen : imageLength dims Δ = ![1, 1] := by
    ext i; fin_cases i <;> norm_num [imageLength_def, dims, Δ]
  have hΔ : ∀ r, 0 < Δ r := fun r ↦ by fin_cases r <;> norm_num [Δ]
  have hΩ0_eq : Ω 0 = closedBox 0 ![1, 1] := by
    change imageClosedBox dims Δ = _; rw [imageClosedBox_def, hlen]
  have hΩ1_eq : Ω 1 = voxelClosedBox Δ v₀ := by
    change flaggedVoxelDomain Δ (A 1) = _
    rw [show A 1 = {v₀} from witness2D_anomaly_eq v₀, flaggedVoxelDomain_def]; simp
  have hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) 0 (![1, 1] i) := fun i ↦ by
    rw [show p i = 1 by fin_cases i <;> rfl, show m₀ i = 5 by fin_cases i <;> rfl,
      show (![1, 1] : Fin 2 → ℝ) i = 1 by fin_cases i <;> rfl]; exact isSimpleOpenKnot_witness2D
  have hΩ_nested : ∀ r < 1, Ω (r + 1) ⊆ Ω r := nestedVoxelRefinementDomains_nested dims
    (fun r ↦ (hΔ r).le) 1 fun r hr ↦ by obtain rfl : r = 0 := (by omega); simp [A, voxelMesh_def]
  have hΩ_closed : ∀ r ≤ 1, IsClosed (Ω r) := isClosed_nestedVoxelRefinementDomains dims Δ A 1
  have hsel11 : IsTHBSelected Ω k₀ p m₀ 1 0
      (fun i ↦ ⟨1, by fin_cases i <;> simp [p, m₀, numBasis_def]⟩) := by
    rw [isTHBSelected_lt_iff Ω k₀ p m₀ zero_lt_one]
    obtain ⟨_, h01, _, h03, _⟩ := witness2D_knot0_eval
    refine ⟨by rw [dyadicKnot_zero, hΩ0_eq]; exact closedSupport_subset_closedBox hk₀ _,
      fun hsub ↦ ?_⟩
    have hin := hsub (show !₂[(1 : ℝ), 1] ∈ closedSupport (dyadicKnot k₀ p m₀ 0) p
        (fun i ↦ (⟨1, by fin_cases i <;> simp [p, m₀, numBasis_def]⟩ :
          Fin (numBasis (p i) (dyadicLastIdx p m₀ 0 i))).val) by
      rw [mem_closedSupport, dyadicKnot_zero]; intro i
      dsimp only [k₀]; rw [show p i = 1 by fin_cases i <;> rfl, h01, h03]; fin_cases i <;> norm_num)
    rw [hΩ1_eq, mem_voxelClosedBox] at hin; have hbad := (hin 0).2; norm_num [Δ, v₀] at hbad
  have hcoarse_val : tensorBasisOn k₀ p ![1, 1] x₀ = 1 / 4 := by
    obtain ⟨_, h01, h02, h03, _⟩ := witness2D_knot0_eval
    have hb1d : basis (clampedUniformKnot 2 1 0 1) 1 1 (1 / 4) = 1 / 2 := by
      rw [basis_succ_apply, show basis (clampedUniformKnot 2 1 0 1) 0 1 (1 / 4) = 1 by
          rw [basis_zero_apply, h01, h02, ite_eq_left (by norm_num)],
        show basis (clampedUniformKnot 2 1 0 1) 0 2 (1 / 4) = 0 from
          basis_eq_zero_of_lt isSimpleOpenKnot_witness2D.monotone (by rw [h02]; norm_num),
        h01, h02, h03]; norm_num
    rw [tensorBasisOn_apply, Fin.prod_univ_two]; dsimp only [k₀, p, x₀]; norm_num [hb1d]
  have hint_f : (∫ x in openBox 0 ![1, 1], f x) = (1 / 4 : ℝ) * ∑ v : VoxelIndex dims, α v := by
    have hcons := integral_quasiInterp_voxelGrayscale_eq hΔ (fun i ↦ by rw [hlen]; exact hk₀ i)
      1 hΩ_nested hΩ_closed (by rw [imageClosedBox_def, hlen, hΩ0_eq]) α
    rw [imageOpenBox_def, hlen] at hcons
    rwa [show (∏ r : Fin 2, Δ r) = 1 / 4 by rw [Fin.prod_univ_two]; norm_num [Δ]] at hcons
  have hbounds : ∀ x ∈ halfOpenBox 0 ![1, 1], 0 ≤ f x ∧ f x ≤ 255 := fun x hx ↦ by
    have hg' : IntegrableOn (voxelGrayscale dims Δ α) (openBox 0 ![1, 1]) volume := by
      rw [← hlen, ← imageOpenBox_def]; exact integrableOn_voxelGrayscale dims Δ α
    refine ⟨le_quasiInterp_of_le hk₀ 1 hΩ_nested hΩ_closed (by rw [hΩ0_eq]; rfl) hg' (fun y hy ↦
        le_voxelGrayscale_of_le dims hΔ α (fun v ↦ by dsimp [α]; split_ifs <;> norm_num)
          (by rw [imageHalfOpenBox_def, hlen]; exact openBox_subset_halfOpenBox _ _ hy)) hx,
      quasiInterp_le_of_le hk₀ 1 hΩ_nested hΩ_closed (by rw [hΩ0_eq]; rfl) hg' (fun y hy ↦
        voxelGrayscale_le_of_le dims hΔ α (fun v ↦ by dsimp [α]; split_ifs <;> norm_num)
          (by rw [imageHalfOpenBox_def, hlen]; exact openBox_subset_halfOpenBox _ _ hy)) hx⟩
  exact ⟨witness2D_anomaly_eq v₀, hΩ0_eq, hΩ1_eq, hk₀, hΩ_nested, hΩ_closed, by rw [hΩ0_eq],
    by rw [hΩ1_eq, mem_voxelClosedBox]; intro i; fin_cases i <;> norm_num [x₀, Δ, v₀], hsel11,
    witness2D_trunc_zero hk₀ hΩ1_eq, hcoarse_val, by linarith [witness2D_trunc_zero hk₀ hΩ1_eq],
    fun x hx ↦ sum_truncBasis_eq_one hk₀ 1 hΩ_nested (by rw [hΩ0_eq]; rfl) hx,
    linearIndependent_truncBasis hk₀ 1 hΩ_nested hΩ_closed, hint_f, hbounds⟩
end Witness2D
end Papers.arxiv_2106_12347.ImageSegmentation
