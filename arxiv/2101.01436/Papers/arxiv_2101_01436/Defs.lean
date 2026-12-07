module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Ygouf, "Isoperiodic Dynamics in
   Rank 1 Affine Invariant Orbifolds", arXiv:2101.01436v1, https://arxiv.org/abs/2101.01436v1, DOI:
   https://doi.org/10.1093/imrn/rnab153. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.FoliatedMinimal
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Core Definitions for Isoperiodic Dynamics in Rank 1 Affine Invariant Orbifolds

Foundational definitions for the formalization of Florent Ygouf,
*Isoperiodic dynamics in rank 1 affine invariant orbifolds*
(`isoperiodic_in_rank_1.tex`, `arXiv:2101.01436v1`):

1. **Absolute period projection and standard symplectic form**: `absPeriodLinearProj`,
   `absPeriodProj`, `stdSymplecticForm`, and compatibility with `Dynamics.prodMatTwoRealAct` and
   `Dynamics.riemannBilinearArea`.
2. **Definition 1 (`mIsoperiodicLeaf`)**: the leaf of $x \in \mathcal{M}_1$ inside the
   $\mathcal{M}$-isoperiodic foliation is the connected component of $x$ in
   $\mathcal{F}_x \cap \mathcal{M}_1$, forming the equivalence setoid `mIsoperiodicSetoid` and
   permuted by continuous group actions preserving $\mathcal{M}_1$ and $\mathcal{F}$
   (`mIsoperiodicLeaf_smul`).
3. **Foliation, orbifold, and rank-1 period-chart predicates**: `IsTransitiveFoliation`,
   `IsRankOneIsoperiodicOrbifold`, `IsRankOnePeriodSubmanifold`, the topological leaf space
   `LeafSpace` with projection `leafQuotientMk`, action `leafSpaceMulAction`, and leaf stabilizer
   `leafStabilizer`.
4. **Leaf-saturated sets, $\mathcal{A}_{\mathrm{sat}}$, and foliation ergodicity**:
   `leafSaturation`, `leafSaturatedMeasurableSpace`, and `IsFoliationErgodic`.

## Main declarations

- `Papers.arxiv_2101_01436.absPeriodLinearProj`, `Papers.arxiv_2101_01436.absPeriodProj`,
  `Papers.arxiv_2101_01436.stdSymplecticForm`,
  `Papers.arxiv_2101_01436.stdSymplecticForm_eq_riemannBilinearArea`,
  `Papers.arxiv_2101_01436.stdSymplecticForm_prodMatTwoRealAct`.
- `Papers.arxiv_2101_01436.mIsoperiodicLeaf`, `Papers.arxiv_2101_01436.mIsoperiodicSetoid`,
  `Papers.arxiv_2101_01436.isConnected_mIsoperiodicLeaf`,
  `Papers.arxiv_2101_01436.mIsoperiodicLeaf_smul`.
- `Papers.arxiv_2101_01436.IsTransitiveFoliation`,
  `Papers.arxiv_2101_01436.IsRankOneIsoperiodicOrbifold`,
  `Papers.arxiv_2101_01436.IsRankOnePeriodSubmanifold`,
  `Papers.arxiv_2101_01436.leafSetoid`, `Papers.arxiv_2101_01436.LeafSpace`,
  `Papers.arxiv_2101_01436.leafQuotientMk`, `Papers.arxiv_2101_01436.leafSpaceMulAction`,
  `Papers.arxiv_2101_01436.leafStabilizer`.
- `Papers.arxiv_2101_01436.leafSaturation`,
  `Papers.arxiv_2101_01436.leafSaturatedMeasurableSpace`,
  `Papers.arxiv_2101_01436.IsFoliationErgodic`.

## Source correspondence

- `isoperiodic_in_rank_1.tex`:
  - Definition 1 (`lines 42–46`): `mIsoperiodicLeaf`, `mIsoperiodicSetoid`,
    `isConnected_mIsoperiodicLeaf`.
  - Saturation and foliation ergodicity (`lines 52–53, 70`): `leafSaturation`,
    `leafSaturatedMeasurableSpace`, `IsFoliationErgodic`.
  - Proposition 1 (part 1, `lines 66–68`): `mIsoperiodicLeaf_smul`.

## Formalization notes

None.
-/

public section

noncomputable section

open Dynamics Filter Matrix MeasureTheory Set Topology
open scoped Dynamics Manifold MatrixGroups Pointwise

namespace Papers.arxiv_2101_01436

/-! ### 1. Absolute Period Projection and the Standard Symplectic Form -/

section AbsolutePeriods

/-- Linear projection `(Fin d → ℝ) →ₗ[ℝ] (Fin (2 * g) → ℝ)` onto the first `2 * g` absolute
homology period coordinates when `2 * g ≤ d`. -/
@[expose]
def absPeriodLinearProj {g d : ℕ} (hgd : 2 * g ≤ d) : (Fin d → ℝ) →ₗ[ℝ] (Fin (2 * g) → ℝ) where
  toFun v i := v (Fin.castLE hgd i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `absPeriodLinearProj`. -/
lemma absPeriodLinearProj_def {g d : ℕ} (hgd : 2 * g ≤ d) (v : Fin d → ℝ) :
    absPeriodLinearProj hgd v = fun i ↦ v (Fin.castLE hgd i) := rfl

/-- Coordinate evaluation of `absPeriodLinearProj`. -/
@[simp, grind =] lemma absPeriodLinearProj_apply {g d : ℕ} (hgd : 2 * g ≤ d)
    (v : Fin d → ℝ) (i : Fin (2 * g)) :
    absPeriodLinearProj hgd v i = v (Fin.castLE hgd i) := rfl

/-- Continuity of `absPeriodLinearProj`. -/
@[fun_prop] lemma continuous_absPeriodLinearProj {g d : ℕ} (hgd : 2 * g ≤ d) :
    Continuous (absPeriodLinearProj hgd) :=
  continuous_pi fun i ↦ continuous_apply (Fin.castLE hgd i)

/-- Projection `PeriodSpace d → PeriodSpace (2 * g)` onto the first `2 * g` real and imaginary
absolute period coordinates when `2 * g ≤ d`. -/
@[expose]
def absPeriodProj {g d : ℕ} (hgd : 2 * g ≤ d) (p : PeriodSpace d) : PeriodSpace (2 * g) :=
  (absPeriodLinearProj hgd p.1, absPeriodLinearProj hgd p.2)

/-- Definitional formula for `absPeriodProj`. -/
lemma absPeriodProj_def {g d : ℕ} (hgd : 2 * g ≤ d) (p : PeriodSpace d) :
    absPeriodProj hgd p = (absPeriodLinearProj hgd p.1, absPeriodLinearProj hgd p.2) := rfl

/-- First component of `absPeriodProj`. -/
@[simp, grind =] lemma absPeriodProj_fst {g d : ℕ} (hgd : 2 * g ≤ d) (p : PeriodSpace d) :
    (absPeriodProj hgd p).1 = absPeriodLinearProj hgd p.1 := rfl

/-- Second component of `absPeriodProj`. -/
@[simp, grind =] lemma absPeriodProj_snd {g d : ℕ} (hgd : 2 * g ≤ d) (p : PeriodSpace d) :
    (absPeriodProj hgd p).2 = absPeriodLinearProj hgd p.2 := rfl

/-- Continuity of `absPeriodProj`. -/
@[fun_prop] lemma continuous_absPeriodProj {g d : ℕ} (hgd : 2 * g ≤ d) :
    Continuous (absPeriodProj hgd) :=
  (continuous_absPeriodLinearProj hgd).comp continuous_fst |>.prodMk
    ((continuous_absPeriodLinearProj hgd).comp continuous_snd)

/-- Equivariance of `absPeriodProj` under the real $2 \times 2$ linear action
`Dynamics.prodMatTwoRealAct`. -/
@[grind =] theorem absPeriodProj_prodMatTwoRealAct {g d : ℕ} (hgd : 2 * g ≤ d)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (p : PeriodSpace d) :
    absPeriodProj hgd (prodMatTwoRealAct (Fin d → ℝ) B p) =
      prodMatTwoRealAct (Fin (2 * g) → ℝ) B (absPeriodProj hgd p) := by
  ext i <;> simp [absPeriodProj_def]

/-- Scalar homogeneity of `absPeriodProj`. -/
@[simp, grind =] theorem absPeriodProj_smul {g d : ℕ} (hgd : 2 * g ≤ d) (r : ℝ)
    (p : PeriodSpace d) :
    absPeriodProj hgd (r • p) = r • absPeriodProj hgd p := by
  ext i <;> simp [absPeriodProj_def]

/-- Additive linearity of `absPeriodProj`. -/
@[simp, grind =] theorem absPeriodProj_add {g d : ℕ} (hgd : 2 * g ≤ d) (p q : PeriodSpace d) :
    absPeriodProj hgd (p + q) = absPeriodProj hgd p + absPeriodProj hgd q := by
  ext i <;> simp [absPeriodProj_def]

/-- Standard symplectic bilinear form on `Fin (2 * g) → ℝ` matching `Dynamics.riemannBilinearArea`
in the `(A_k, B_k)` coordinate splitting `k` and `g + k`. -/
@[expose] def stdSymplecticForm (g : ℕ) : LinearMap.BilinForm ℝ (Fin (2 * g) → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∑ k : Fin g, (u ⟨k.1, by omega⟩ * v ⟨g + k.1, by omega⟩ -
      u ⟨g + k.1, by omega⟩ * v ⟨k.1, by omega⟩))
    (fun u₁ u₂ v ↦ by
      simp only [Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun c u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun u v₁ v₂ ↦ by
      simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun c u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Definitional evaluation formula for `stdSymplecticForm`. -/
lemma stdSymplecticForm_def (g : ℕ) (u v : Fin (2 * g) → ℝ) :
    stdSymplecticForm g u v = ∑ k : Fin g, (u ⟨k.1, by omega⟩ * v ⟨g + k.1, by omega⟩ -
      u ⟨g + k.1, by omega⟩ * v ⟨k.1, by omega⟩) := rfl

/-- Evaluation formula for `stdSymplecticForm`. -/
@[simp, grind =] lemma stdSymplecticForm_apply (g : ℕ) (u v : Fin (2 * g) → ℝ) :
    stdSymplecticForm g u v = ∑ k : Fin g, (u ⟨k.1, by omega⟩ * v ⟨g + k.1, by omega⟩ -
      u ⟨g + k.1, by omega⟩ * v ⟨k.1, by omega⟩) := rfl

/-- `stdSymplecticForm g` is an alternating bilinear form. -/
theorem stdSymplecticForm_isAlt (g : ℕ) : (stdSymplecticForm g).IsAlt := fun u ↦ by
  rw [stdSymplecticForm_def]
  exact Finset.sum_eq_zero fun k _ ↦ by ring

/-- Antisymmetry `stdSymplecticForm g u v = -stdSymplecticForm g v u`. -/
theorem stdSymplecticForm_swap (g : ℕ) (u v : Fin (2 * g) → ℝ) :
    stdSymplecticForm g u v = -stdSymplecticForm g v u := by
  rw [stdSymplecticForm_def, stdSymplecticForm_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuity of `stdSymplecticForm g` in pairs `(u, v)`. -/
@[fun_prop] lemma continuous_stdSymplecticForm (g : ℕ) :
    Continuous (fun p : (Fin (2 * g) → ℝ) × (Fin (2 * g) → ℝ) ↦ stdSymplecticForm g p.1 p.2) := by
  simp only [stdSymplecticForm_def]
  refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  have h1 : Continuous (fun p : (Fin (2 * g) → ℝ) × (Fin (2 * g) → ℝ) ↦
      p.1 ⟨k.1, by omega⟩ * p.2 ⟨g + k.1, by omega⟩) :=
    ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
  have h2 : Continuous (fun p : (Fin (2 * g) → ℝ) × (Fin (2 * g) → ℝ) ↦
      p.1 ⟨g + k.1, by omega⟩ * p.2 ⟨k.1, by omega⟩) :=
    ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
  exact h1.sub h2

/-- Exact match between `stdSymplecticForm g` and `Dynamics.riemannBilinearArea` on complexified
period coordinates `periodSpaceToComplex (2 * g) (u, v)`. -/
theorem stdSymplecticForm_eq_riemannBilinearArea (g : ℕ) (u v : Fin (2 * g) → ℝ) :
    stdSymplecticForm g u v =
      riemannBilinearArea
        (fun k : Fin g ↦ periodSpaceToComplex (2 * g) (u, v) ⟨k.1, by omega⟩)
        (fun k : Fin g ↦ periodSpaceToComplex (2 * g) (u, v) ⟨g + k.1, by omega⟩) := by
  rw [stdSymplecticForm_def, riemannBilinearArea_eq_re_im]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [periodSpaceToComplex_re, periodSpaceToComplex_im, periodSpaceToComplex_re,
    periodSpaceToComplex_im]
  ring

/-- Determinant scaling of `stdSymplecticForm g` under `prodMatTwoRealAct`. -/
theorem stdSymplecticForm_prodMatTwoRealAct (g : ℕ) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : Fin (2 * g) → ℝ) :
    stdSymplecticForm g (prodMatTwoRealAct (Fin (2 * g) → ℝ) B (u, v)).1
        (prodMatTwoRealAct (Fin (2 * g) → ℝ) B (u, v)).2 =
      B.det * stdSymplecticForm g u v := by
  rw [stdSymplecticForm_def, stdSymplecticForm_def, Matrix.det_fin_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [prodMatTwoRealAct_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end AbsolutePeriods

/-! ### 2. Definition 1: The $\mathcal{M}$-Isoperiodic Foliation -/

section MIsoperiodicFoliation

/-- **Definition 1 ($\mathcal{M}$-isoperiodic foliation)**: given an ambient space `X`, an ambient
isoperiodic leaf assignment `F : X → Set X`, a sublocus `M : Set X`, and a point `x : M`, the leaf
`mIsoperiodicLeaf F M x : Set M` is the connected component of `x` in the intersection
`(Subtype.val : M → X) ⁻¹' F x.1`. -/
@[expose]
def mIsoperiodicLeaf {X : Type*} [TopologicalSpace X] (F : X → Set X) (M : Set X) (x : M) :
    Set M :=
  connectedComponentIn ((Subtype.val : M → X) ⁻¹' F x.1) x

/-- Definitional formula for `mIsoperiodicLeaf`. -/
lemma mIsoperiodicLeaf_def {X : Type*} [TopologicalSpace X] (F : X → Set X) (M : Set X) (x : M) :
    mIsoperiodicLeaf F M x = connectedComponentIn ((Subtype.val : M → X) ⁻¹' F x.1) x := rfl

/-- Every point `x : M` belongs to its own $\mathcal{M}$-isoperiodic leaf whenever `x.1 ∈ F x.1`. -/
theorem mem_mIsoperiodicLeaf_self {X : Type*} [TopologicalSpace X] {F : X → Set X}
    {M : Set X} (hx : ∀ y ∈ M, y ∈ F y) (x : M) : x ∈ mIsoperiodicLeaf F M x :=
  mem_connectedComponentIn (hx x.1 x.2)

/-- Every $\mathcal{M}$-isoperiodic leaf `mIsoperiodicLeaf F M x` is contained in `F x.1 ∩ M`. -/
theorem mIsoperiodicLeaf_subset_preimage {X : Type*} [TopologicalSpace X] (F : X → Set X)
    (M : Set X) (x : M) :
    mIsoperiodicLeaf F M x ⊆ (Subtype.val : M → X) ⁻¹' F x.1 :=
  connectedComponentIn_subset _ _

/-- Every $\mathcal{M}$-isoperiodic leaf `mIsoperiodicLeaf F M x` is connected when
`x.1 ∈ F x.1`. -/
theorem isConnected_mIsoperiodicLeaf {X : Type*} [TopologicalSpace X] {F : X → Set X}
    {M : Set X} (hx : ∀ y ∈ M, y ∈ F y) (x : M) :
    IsConnected (mIsoperiodicLeaf F M x) :=
  isConnected_connectedComponentIn_iff.mpr (hx x.1 x.2)

/-- If `y ∈ mIsoperiodicLeaf F M x` and the ambient leaves `F` form an equivalence partition
(`y.1 ∈ F x.1 → F y.1 = F x.1`), then `mIsoperiodicLeaf F M y = mIsoperiodicLeaf F M x`. -/
theorem mIsoperiodicLeaf_eq_of_mem {X : Type*} [TopologicalSpace X] {F : X → Set X}
    (hFeq : ∀ {a b : X}, b ∈ F a → F b = F a) {M : Set X} {x y : M}
    (hy : y ∈ mIsoperiodicLeaf F M x) :
    mIsoperiodicLeaf F M y = mIsoperiodicLeaf F M x := by
  have hxy : y.1 ∈ F x.1 := mIsoperiodicLeaf_subset_preimage F M x hy
  rw [mIsoperiodicLeaf_def, mIsoperiodicLeaf_def, hFeq hxy]
  exact (connectedComponentIn_eq hy).symm

/-- Equivalence setoid on `M` whose equivalence classes are the leaves `mIsoperiodicLeaf F M x`. -/
def mIsoperiodicSetoid {X : Type*} [TopologicalSpace X] (F : X → Set X)
    (hFself : ∀ a : X, a ∈ F a) (hFeq : ∀ {a b : X}, b ∈ F a → F b = F a) (M : Set X) :
    Setoid M where
  r x y := y ∈ mIsoperiodicLeaf F M x
  iseqv :=
    { refl := fun x ↦ mem_mIsoperiodicLeaf_self (fun a _ ↦ hFself a) x
      symm := fun {x y} hxy ↦ by
        have hy : x ∈ mIsoperiodicLeaf F M x := mem_mIsoperiodicLeaf_self (fun a _ ↦ hFself a) x
        rwa [← mIsoperiodicLeaf_eq_of_mem hFeq hxy] at hy
      trans := fun {x y z} hxy hyz ↦ by
        rwa [mIsoperiodicLeaf_eq_of_mem hFeq hxy] at hyz }

/-- Membership in `mIsoperiodicLeaf F M x` is symmetric when `F` is a partition. -/
theorem mem_mIsoperiodicLeaf_comm {X : Type*} [TopologicalSpace X] {F : X → Set X}
    (hFself : ∀ a : X, a ∈ F a) (hFeq : ∀ {a b : X}, b ∈ F a → F b = F a) {M : Set X}
    {x y : M} : y ∈ mIsoperiodicLeaf F M x ↔ x ∈ mIsoperiodicLeaf F M y :=
  let s := mIsoperiodicSetoid F hFself hFeq M
  ⟨fun h ↦ Setoid.symm' s h, fun h ↦ Setoid.symm' s h⟩

/-- **Proposition 1 (part 1)**: if a group `G` acts continuously on `X`
preserving `M` and permuting the ambient leaves `F (g • a) = (g • ·) '' F a`, then `G` permutes
the $\mathcal{M}$-isoperiodic leaves:
`mIsoperiodicLeaf F M (g • x) = (g • ·) '' mIsoperiodicLeaf F M x`. -/
theorem mIsoperiodicLeaf_smul {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : X → Set X}
    (hFsmul : ∀ (g : G) (a : X), F (g • a) = (g • ·) '' F a)
    (M : Set X) (hM : ∀ (g : G) {a : X}, a ∈ M → g • a ∈ M) (g : G)
    (x : M) :
    let _ : MulAction G M :=
      { smul := fun g y ↦ ⟨g • y.1, hM g y.2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul G y.1)
        mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1) }
    mIsoperiodicLeaf F M (g • x) = (g • ·) '' mIsoperiodicLeaf F M x := by
  let _ : MulAction G M :=
    { smul := fun g y ↦ ⟨g • y.1, hM g y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul G y.1)
      mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1) }
  have _ : ContinuousConstSMul G M :=
    ⟨fun g ↦ ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  let h : M ≃ₜ M := Homeomorph.smul g
  have himg_pre : (h : M → M) '' ((Subtype.val : M → X) ⁻¹' F x.1) =
      (Subtype.val : M → X) ⁻¹' F (g • x).1 := by
    ext y; simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (g • z.1) ∈ F (g • x.1)
      rw [hFsmul g x.1]
      exact ⟨z.1, hz, rfl⟩
    · intro hy
      refine ⟨g⁻¹ • y, ?_, by simp [h]⟩
      change g⁻¹ • y.1 ∈ F x.1
      have hy' : y.1 ∈ (g • ·) '' F x.1 := by
        have h' : y.1 ∈ F (g • x.1) := hy
        rwa [hFsmul g x.1] at h'
      obtain ⟨w, hw, hgw⟩ := hy'
      rwa [← hgw, inv_smul_smul]
  have hcomp_eq : h '' connectedComponentIn ((Subtype.val : M → X) ⁻¹' F x.1) x =
      connectedComponentIn (h '' ((Subtype.val : M → X) ⁻¹' F x.1)) (h x) := by
    by_cases hx : x ∈ (Subtype.val : M → X) ⁻¹' F x.1
    · refine Subset.antisymm (h.continuous.continuousOn.image_connectedComponentIn_subset hx) ?_
      have hx' : h x ∈ h '' ((Subtype.val : M → X) ⁻¹' F x.1) := ⟨x, hx, rfl⟩
      have hsub := h.symm.continuous.continuousOn.image_connectedComponentIn_subset hx'
      rw [h.symm_apply_apply] at hsub
      intro z hz
      refine ⟨h.symm z, ?_, h.apply_symm_apply z⟩
      have hsymm_img : (h.symm : M → M) '' ((h : M → M) '' ((Subtype.val : M → X) ⁻¹' F x.1)) =
          (Subtype.val : M → X) ⁻¹' F x.1 := by
        ext u; constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [h.symm_apply_apply]
        · intro hu; exact ⟨h u, ⟨u, hu, rfl⟩, h.symm_apply_apply u⟩
      rw [hsymm_img] at hsub
      exact hsub ⟨z, hz, rfl⟩
    · have hx' : h x ∉ h '' ((Subtype.val : M → X) ⁻¹' F x.1) := by
        rintro ⟨w, hw, hhw⟩; exact hx (h.injective hhw ▸ hw)
      rw [connectedComponentIn_eq_empty hx, image_empty, connectedComponentIn_eq_empty hx']
  change connectedComponentIn ((Subtype.val : M → X) ⁻¹' F (g • x).1) (h x) =
    (h : M → M) '' connectedComponentIn ((Subtype.val : M → X) ⁻¹' F x.1) x
  rw [← himg_pre]
  exact hcomp_eq.symm

end MIsoperiodicFoliation

/-! ### 3. Foliation Classes, Leaf Space, and Period-Chart Orbifolds -/

section FoliationClasses

/-- Mixin predicate for a topological $G$-foliation `leaf : M₁ → Set M₁` on which `G` acts
continuously, permutes leaves, and acts transitively on the set of leaves. -/
class IsTransitiveFoliation (G : Type*) [Group G] [TopologicalSpace G]
    {M₁ : Type*} [TopologicalSpace M₁] [MulAction G M₁] (leaf : M₁ → Set M₁) : Prop where
  /-- Joint continuity of the `G`-action on `M₁`. -/
  continuousSMul : ContinuousSMul G M₁
  /-- Every point lies in its own leaf. -/
  mem_leaf_self : ∀ x : M₁, x ∈ leaf x
  /-- Leaves sharing a point coincide. -/
  leaf_eq_of_mem : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x
  /-- `G` permutes the leaves. -/
  leaf_smul : ∀ (g : G) (x : M₁), leaf (g • x) = (g • ·) '' leaf x
  /-- `G` acts transitively on the set of leaves. -/
  exists_smul_mem_leaf : ∀ x y : M₁, ∃ g : G, g • x ∈ leaf y

/-- Mixin predicate for a rank-$1$ isoperiodic orbifold `M₁` under a continuous `G`-action
permuting leaves `leaf : M₁ → Set M₁` with local `G`-transversality and connectedness:
for any `z : M₁` and neighborhood `W` of `1` in `G`, every `y` sufficiently close to `z` has some
`h ∈ W` translating `z` into `leaf y`. -/
class IsRankOneIsoperiodicOrbifold (G : Type*) [Group G] [TopologicalSpace G]
    {M₁ : Type*} [TopologicalSpace M₁] [MulAction G M₁] (leaf : M₁ → Set M₁) : Prop where
  /-- Connectedness of the ambient unit-area locus `M₁`. -/
  connectedSpace : ConnectedSpace M₁
  /-- Joint continuity of the `G`-action on `M₁`. -/
  continuousSMul : ContinuousSMul G M₁
  /-- Every point lies in its own leaf. -/
  mem_leaf_self : ∀ x : M₁, x ∈ leaf x
  /-- Leaves sharing a point coincide. -/
  leaf_eq_of_mem : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x
  /-- `G` permutes the leaves. -/
  leaf_smul : ∀ (g : G) (x : M₁), leaf (g • x) = (g • ·) '' leaf x
  /-- Local `G`-transversality across leaves: near every `z`, every point `y` lies in the leaf of
  `h • z` for some `h` arbitrarily close to `1` in `G`. -/
  local_transverse : ∀ (z : M₁) {W : Set G}, W ∈ 𝓝 (1 : G) → ∀ᶠ y in 𝓝 z, ∃ h ∈ W, h • z ∈ leaf y

/-- Equivalence setoid on `M₁` induced by a partition `leaf : M₁ → Set M₁` with reflexivity and
overlap consistency. -/
@[expose] def leafSetoid {M₁ : Type*} (leaf : M₁ → Set M₁) (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) : Setoid M₁ where
  r x y := y ∈ leaf x
  iseqv :=
    { refl := hself
      symm := fun {x y} hxy ↦ by
        have hx : x ∈ leaf x := hself x
        rwa [← heq hxy] at hx
      trans := fun {x y z} hxy hyz ↦ by rwa [heq hxy] at hyz }

/-- The topological quotient leaf space `M₁ / leaf`. -/
@[expose] def LeafSpace {M₁ : Type*} (leaf : M₁ → Set M₁) (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) : Type _ :=
  Quotient (leafSetoid leaf hself heq)

section LeafSpaceNoTopo

variable {M₁ : Type*} (leaf : M₁ → Set M₁)
  (hself : ∀ x : M₁, x ∈ leaf x) (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x)

/-- Quotient projection `M₁ → LeafSpace leaf hself heq`. -/
@[expose] def leafQuotientMk : M₁ → LeafSpace leaf hself heq :=
  Quotient.mk (leafSetoid leaf hself heq)

/-- Definitional formula for `leafQuotientMk`. -/
lemma leafQuotientMk_def (x : M₁) :
    leafQuotientMk leaf hself heq x = Quotient.mk (leafSetoid leaf hself heq) x := rfl

/-- Characterization of equality in `LeafSpace` in terms of leaf membership. -/
@[simp, grind =] theorem leafQuotientMk_eq_iff {x y : M₁} :
    leafQuotientMk leaf hself heq x = leafQuotientMk leaf hself heq y ↔ y ∈ leaf x :=
  Quotient.eq (r := leafSetoid leaf hself heq)

/-- Surjectivity of `leafQuotientMk`. -/
lemma surjective_leafQuotientMk : Function.Surjective (leafQuotientMk leaf hself heq) :=
  Quotient.mk_surjective

/-- Preimage of a singleton `{leafQuotientMk ... x}` is the leaf `leaf x`. -/
@[simp, grind =] theorem preimage_leafQuotientMk_singleton (x : M₁) :
    leafQuotientMk leaf hself heq ⁻¹' {leafQuotientMk leaf hself heq x} = leaf x := by
  ext y; simp [eq_comm]

end LeafSpaceNoTopo

section LeafSpaceTopo

variable {M₁ : Type*} [TopologicalSpace M₁] (leaf : M₁ → Set M₁)
  (hself : ∀ x : M₁, x ∈ leaf x) (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x)

/-- Quotient topology on `LeafSpace`. -/
scoped instance instTopologicalSpaceLeafSpace :
    TopologicalSpace (LeafSpace leaf hself heq) :=
  inferInstanceAs (TopologicalSpace (Quotient (leafSetoid leaf hself heq)))

/-- Continuity of `leafQuotientMk`. -/
@[fun_prop] lemma continuous_leafQuotientMk : Continuous (leafQuotientMk leaf hself heq) :=
  continuous_coinduced_rng

/-- The quotient map `leafQuotientMk` is a topological quotient map. -/
lemma isQuotientMap_leafQuotientMk : IsQuotientMap (leafQuotientMk leaf hself heq) :=
  ⟨⟨rfl⟩, Quotient.exists_rep⟩

end LeafSpaceTopo

section LeafSpaceAction

variable (G : Type*) [Group G] {M₁ : Type*} [MulAction G M₁] (leaf : M₁ → Set M₁)

/-- Induced left `G`-action on `LeafSpace leaf` whenever `G` permutes the leaves. -/
@[expose, instance_reducible] def leafSpaceMulAction (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x)
    (hsmul : ∀ (g : G) (x : M₁), leaf (g • x) = (g • ·) '' leaf x) :
    MulAction G (LeafSpace leaf hself heq) where
  smul g q := Quotient.liftOn' q (fun x ↦ leafQuotientMk leaf hself heq (g • x))
    fun x y hxy ↦ by
      change leafQuotientMk leaf hself heq (g • x) = leafQuotientMk leaf hself heq (g • y)
      rw [leafQuotientMk_eq_iff, hsmul g x]
      exact ⟨y, hxy, rfl⟩
  one_smul q := Quotient.inductionOn' q fun x ↦ by
    change leafQuotientMk leaf hself heq ((1 : G) • x) = leafQuotientMk leaf hself heq x
    rw [one_smul]
  mul_smul g₁ g₂ q := Quotient.inductionOn' q fun x ↦ by
    change leafQuotientMk leaf hself heq ((g₁ * g₂) • x) =
      leafQuotientMk leaf hself heq (g₁ • g₂ • x)
    rw [mul_smul]

/-- Stabilizer subgroup in `G` of the leaf `leaf x` (equivalently `{g : G | g • x ∈ leaf x}`). -/
@[expose] def leafStabilizer (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x)
    (hsmul : ∀ (g : G) (x : M₁), leaf (g • x) = (g • ·) '' leaf x) (x : M₁) : Subgroup G :=
  @MulAction.stabilizer G (LeafSpace leaf hself heq) _
    (leafSpaceMulAction G leaf hself heq hsmul) (leafQuotientMk leaf hself heq x)

/-- Definitional formula for `leafStabilizer`. -/
lemma leafStabilizer_def (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x)
    (hsmul : ∀ (g : G) (x : M₁), leaf (g • x) = (g • ·) '' leaf x) (x : M₁) :
    leafStabilizer G leaf hself heq hsmul x =
      @MulAction.stabilizer G (LeafSpace leaf hself heq) _
        (leafSpaceMulAction G leaf hself heq hsmul) (leafQuotientMk leaf hself heq x) := rfl

/-- Membership characterization for `leafStabilizer`: `g` stabilizes `leaf x` iff
`g • x ∈ leaf x`. -/
@[simp, grind =] theorem mem_leafStabilizer_iff (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x)
    (hsmul : ∀ (g : G) (x : M₁), leaf (g • x) = (g • ·) '' leaf x) (x : M₁) (g : G) :
    g ∈ leafStabilizer G leaf hself heq hsmul x ↔ g • x ∈ leaf x := by
  let _ := leafSpaceMulAction G leaf hself heq hsmul
  rw [leafStabilizer_def, MulAction.mem_stabilizer_iff]
  change leafQuotientMk leaf hself heq (g • x) = leafQuotientMk leaf hself heq x ↔ _
  rw [leafQuotientMk_eq_iff]
  exact ⟨fun hx ↦ by
      have h : g • x ∈ leaf (g • x) := hself (g • x)
      rw [← heq hx] at h
      exact h,
    fun hx ↦ by
      have h : x ∈ leaf x := hself x
      rw [← heq hx] at h
      exact h⟩

end LeafSpaceAction

/-- Mixin predicate for a connected rank-$1$ immersed affine invariant submanifold / orbifold `M`
inside the unit-area locus `unitAreaLocus A` of an integral period manifold `X` of complex period
dimension `d ≥ 2 * g`, equipped with the ambient isoperiodic foliation `F` on `unitAreaLocus A`.
In local period charts around every `x ∈ M`, `M` is modeled by a nonempty finite union of real
subspaces `V : Fin k → Submodule ℝ (Fin d → ℝ)` whose absolute-period projections each have real
dimension `2` with unit symplectic area, and points on the same branch with equal absolute periods
belong to the same $\mathcal{M}$-isoperiodic leaf. -/
class IsRankOnePeriodSubmanifold (g d : ℕ) (hgd : 2 * g ≤ d) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [IsIntegralPeriodManifold d X A]
    (F : unitAreaLocus A → Set (unitAreaLocus A)) (M : Set (unitAreaLocus A)) : Prop where
  /-- Connectedness of `M`. -/
  isConnected_M : IsConnected M
  /-- Closedness of `M` inside `unitAreaLocus A`. -/
  isClosed_M : IsClosed M
  /-- $\mathrm{SL}_2(\mathbb{R})$-invariance of `M` under `unitAreaSpecialLinearAct`. -/
  sl2_invariant_M :
    let _ := unitAreaSpecialLinearAct A
      (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
    ∀ (B : SL(2, ℝ)) (x : unitAreaLocus A), x ∈ M → B • x ∈ M
  /-- Reflexivity of ambient foliation `F`. -/
  mem_F_self : ∀ x : unitAreaLocus A, x ∈ F x
  /-- Partition property of ambient foliation `F`. -/
  F_eq_of_mem : ∀ {x y : unitAreaLocus A}, y ∈ F x → F y = F x
  /-- $\mathrm{SL}_2(\mathbb{R})$-equivariance of ambient foliation `F`. -/
  F_sl2_equivariant :
    let _ := unitAreaSpecialLinearAct A
      (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
    ∀ (B : SL(2, ℝ)) (x : unitAreaLocus A), F (B • x) = (B • ·) '' F x
  /-- Local multi-branch rank-$1$ symplectic period chart at every `x ∈ M`. -/
  local_rankOne_chart : ∀ x : M,
    ∃ (e : OpenPartialHomeomorph X (PeriodSpace d)) (k : ℕ)
      (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X),
      e ∈ atlas (PeriodSpace d) X ∧ 0 < k ∧ IsOpen U ∧ x.1.1 ∈ U ∧ U ⊆ e.source ∧
      (∀ j : Fin k, Module.finrank ℝ ((V j).map (absPeriodLinearProj hgd)) = 2) ∧
      (∀ y : unitAreaLocus A, y.1 ∈ U →
        (y ∈ M ↔ ∃ j : Fin k, e y.1 ∈ complexifiedSubspace (V j))) ∧
      (∀ y : M, y.1.1 ∈ U →
        stdSymplecticForm g (absPeriodLinearProj hgd (e y.1.1).1)
          (absPeriodLinearProj hgd (e y.1.1).2) = 1) ∧
      (∀ y₁ y₂ : M, y₁.1.1 ∈ U → y₂.1.1 ∈ U →
        (∃ j : Fin k, e y₁.1.1 ∈ complexifiedSubspace (V j) ∧
          e y₂.1.1 ∈ complexifiedSubspace (V j)) →
        absPeriodProj hgd (e y₁.1.1) = absPeriodProj hgd (e y₂.1.1) →
        y₂ ∈ mIsoperiodicLeaf F M y₁)

end FoliationClasses

/-! ### 4. Leaf-Saturated Sets, $\mathcal{A}_{\mathrm{sat}}$, and Foliation Ergodicity -/

section SaturationDefs

/-- The leaf saturation $\bigcup_{y \in U} \mathcal{F}_y$ of a subset `U ⊆ M₁`. -/
@[expose] def leafSaturation {M₁ : Type*} (leaf : M₁ → Set M₁) (U : Set M₁) : Set M₁ :=
  ⋃ y ∈ U, leaf y

/-- Definitional formula for `leafSaturation`. -/
lemma leafSaturation_def {M₁ : Type*} (leaf : M₁ → Set M₁) (U : Set M₁) :
    leafSaturation leaf U = ⋃ y ∈ U, leaf y := rfl

/-- Membership characterization of `leafSaturation`. -/
@[simp, grind =] lemma mem_leafSaturation_iff {M₁ : Type*} {leaf : M₁ → Set M₁} {U : Set M₁}
    {z : M₁} :
    z ∈ leafSaturation leaf U ↔ ∃ y ∈ U, z ∈ leaf y := by
  simp only [leafSaturation_def, Set.mem_iUnion, exists_prop]

/-- The $\sigma$-algebra $\mathcal{A}_{\mathrm{sat}}$ of `m₁`-measurable subsets of `M₁` that are
saturated by the leaves `leaf : M₁ → Set M₁`. -/
@[expose, instance_reducible]
def leafSaturatedMeasurableSpace {M₁ : Type*} (m₁ : MeasurableSpace M₁) (leaf : M₁ → Set M₁)
    (hself : ∀ x : M₁, x ∈ leaf x) (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) :
    MeasurableSpace M₁ where
  MeasurableSet' S :=
    MeasurableSet[m₁] S ∧ Dynamics.IsLeafSaturated (fun x y ↦ y ∈ leaf x) S
  measurableSet_empty := ⟨m₁.measurableSet_empty, Dynamics.isLeafSaturated_empty _⟩
  measurableSet_compl s hs :=
    ⟨m₁.measurableSet_compl s hs.1, hs.2.compl (leafSetoid leaf hself heq).iseqv⟩
  measurableSet_iUnion f hf :=
    ⟨m₁.measurableSet_iUnion f fun n ↦ (hf n).1,
      Dynamics.IsLeafSaturated.iUnion fun n ↦ (hf n).2⟩

/-- Measurability characterization in `leafSaturatedMeasurableSpace`. -/
lemma measurableSet_leafSaturatedMeasurableSpace_iff {M₁ : Type*}
    {m₁ : MeasurableSpace M₁} {leaf : M₁ → Set M₁} {hself : ∀ x : M₁, x ∈ leaf x}
    {heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x} {S : Set M₁} :
    MeasurableSet[leafSaturatedMeasurableSpace m₁ leaf hself heq] S ↔
      MeasurableSet[m₁] S ∧ Dynamics.IsLeafSaturated (fun x y ↦ y ∈ leaf x) S := Iff.rfl

/-- `leafSaturatedMeasurableSpace` is a sub-$\sigma$-algebra of the ambient `m₁`. -/
lemma leafSaturatedMeasurableSpace_le {M₁ : Type*} (m₁ : MeasurableSpace M₁)
    (leaf : M₁ → Set M₁) (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) :
    leafSaturatedMeasurableSpace m₁ leaf hself heq ≤ m₁ :=
  fun _ hs ↦ hs.1

/-- A foliation `leaf : M₁ → Set M₁` is *ergodic* with respect to a measure `m` on `M₁` if every
measurable leaf-saturated set is either `m`-null or `m`-conull (`m S = 0 ∨ m Sᶜ = 0`). -/
@[expose] def IsFoliationErgodic {M₁ : Type*} [MeasurableSpace M₁] (leaf : M₁ → Set M₁)
    (m : Measure M₁) : Prop :=
  ∀ S : Set M₁, MeasurableSet S →
    Dynamics.IsLeafSaturated (fun x y ↦ y ∈ leaf x) S →
    m S = 0 ∨ m Sᶜ = 0

/-- Definitional unfolding of `IsFoliationErgodic`. -/
lemma isFoliationErgodic_def {M₁ : Type*} [MeasurableSpace M₁] (leaf : M₁ → Set M₁)
    (m : Measure M₁) :
    IsFoliationErgodic leaf m =
      (∀ S : Set M₁, MeasurableSet S →
        Dynamics.IsLeafSaturated (fun x y ↦ y ∈ leaf x) S →
        m S = 0 ∨ m Sᶜ = 0) := rfl

/-- Characterization of `IsFoliationErgodic`. -/
@[simp, grind =] lemma isFoliationErgodic_iff {M₁ : Type*} [MeasurableSpace M₁]
    {leaf : M₁ → Set M₁} {m : Measure M₁} :
    IsFoliationErgodic leaf m ↔
      ∀ S : Set M₁, MeasurableSet S →
        Dynamics.IsLeafSaturated (fun x y ↦ y ∈ leaf x) S →
        m S = 0 ∨ m Sᶜ = 0 := Iff.rfl

end SaturationDefs

end Papers.arxiv_2101_01436
end
