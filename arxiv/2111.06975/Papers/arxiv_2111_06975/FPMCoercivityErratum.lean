module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos A. Mountris, Leiting Dong, Yue
   Guan, Satya N. Atluri, Esther Pueyo, "Meshfree implementation of the cardiac monodomain model
   through the Fragile Points Method", arXiv:2111.06975, https://arxiv.org/abs/2111.06975.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2111_06975.FPMAssembly
public import Papers.arxiv_2111_06975.FPMWeakForm
public import Papers.arxiv_2111_06975.GFDShapeFunctions
public import Papers.arxiv_2111_06975.MonodomainModel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Concrete Voronoi FPM Discretization and Section 2.4 Stiffness Positivity Analysis

Formalizes a concrete 4-node, 2-subdomain Voronoi partition of the unit square `(0, 1)^2` and
establishes the exact spectral/coercivity behavior of the assembled FPM global diffusion matrix
`K` under homogeneous Neumann boundary conditions (`main.tex` line 276, `arXiv:2111.06975v2`)
under standard Lean axioms.

## Main declarations

- **Concrete 2D Voronoi partition and discretization**: `rectNormal`, `twoCellLeftDomain`,
  `twoCellRightDomain`, `twoCellInterface`, `twoCellMesh`, `twoCellDiscretization`,
  `twoCellCapacityMatrix`, `twoCellDiffusionMatrix`, `twoCellCapacityMatrix_posDef`,
  `twoCellSemidiscrete_ode`.
- **Section 2.4 counterexamples (`main.tex:276`)**: `dotProduct_twoCellDiffusionMatrix_mulVec`,
  `twoCellDiffusionMatrix_not_posDef`, `ventricular2D_twoCellDiffusionMatrix_not_posDef`,
  `twoCellDiffusionMatrix_not_posSemidef_of_small_penalty`.
- **Repaired coercivity, zero-mean positivity, and positive definiteness**:
  `twoCellDiffusionMatrix_posSemidef`, `twoCellDiffusionMatrix_coercive_and_continuous`,
  `twoCellDiffusionMatrix_quad_pos_of_not_const`, `twoCellDiffusionMatrix_pos_on_zeroMean`,
  `twoCellDiffusionMatrix_dirichlet_posDef`, `twoCellCapacityAddDiffusion_posDef`.

## Source correspondence

- `main.tex` (Section 2.4, line 276):
  - Counterexample to unqualified positive definiteness of `K` under pure Neumann boundary
    conditions (`eq:monodomain`): `twoCellDiffusionMatrix_not_posDef`,
    `ventricular2D_twoCellDiffusionMatrix_not_posDef`.
  - Sharp penalty threshold for positive semidefiniteness:
    `twoCellDiffusionMatrix_not_posSemidef_of_small_penalty`, `twoCellDiffusionMatrix_posSemidef`.
  - Repaired positive definiteness on the zero-mean subspace, with Dirichlet anchoring, and for
    the backward-Euler system matrix `C + dt • K`: `twoCellDiffusionMatrix_pos_on_zeroMean`,
    `twoCellDiffusionMatrix_dirichlet_posDef`, `twoCellCapacityAddDiffusion_posDef`.

## Formalization Notes

In Section 2.4 (`main.tex`, line 276, `arXiv:2111.06975v2`), the
paper states without qualification that the assembled global diffusion matrix `K` is symmetric,
sparse, and positive definite. Under the homogeneous Neumann boundary conditions of Equations
`eq:monodomain` and `eq:monodomain_decoupled` (`Γ_D = ∅`), constant nodal vectors `1` satisfy
`K *ᵥ 1 = 0`, so `K` has a nontrivial kernel (`twoCellDiffusionMatrix_not_posDef`). Moreover,
positive semidefiniteness of `K` requires `η ≥ (3 / 4) * d₀ * (1 - ρ)`
(`twoCellDiffusionMatrix_not_posSemidef_of_small_penalty`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Bornology InnerProductSpace Matrix MeasureTheory Metric Module Set TauCeti
open TauCeti.Semigroups NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_06975

/-! ## 1. Concrete Two-Subdomain Voronoi Partition and Exact Quadrature -/

section TwoCellWitness

/-- Outward unit normals `e₀, e₁, -e₀, -e₁` of an axis-aligned rectangle in `ℝ^2`. -/
def rectNormal : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1
  | 2 => -EuclideanSpace.single 0 1
  | 3 => -EuclideanSpace.single 1 1

/-- Each rectangular facet normal has Euclidean norm `1`. -/
theorem norm_rectNormal (f : Fin 4) : ‖rectNormal f‖ = 1 := by
  fin_cases f <;> simp [rectNormal]

private lemma rectNormal_coord (f : Fin 4) (k : Fin 2) :
    rectNormal f k = ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]] f k := by
  fin_cases f <;> fin_cases k <;> simp [rectNormal]

/-- The four rectangular facet normals are pairwise distinct. -/
theorem pairwise_ne_rectNormal : Pairwise fun i j ↦ rectNormal i ≠ rectNormal j := by
  intro i j hij h
  have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 + 2 * v 1) h
  rw [rectNormal_coord, rectNormal_coord, rectNormal_coord, rectNormal_coord] at h01
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | norm_num at h01

/-- Hyperplane thresholds defining the left Voronoi cell `(0, 1/2) × (0, 1)`. -/
def twoCellLeftThreshold : Fin 4 → ℝ := ![1 / 2, 1, 0, 0]

/-- Hyperplane thresholds defining the right Voronoi cell `(1/2, 1) × (0, 1)`. -/
def twoCellRightThreshold : Fin 4 → ℝ := ![1, 1, -1 / 2, 0]

/-- Left open Voronoi cell `(0, 1/2) × (0, 1)` around `(0, 0)`. -/
def twoCellLeftDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  openPolyhedron rectNormal twoCellLeftThreshold

/-- Right open Voronoi cell `(1/2, 1) × (0, 1)` around `(1, 0)`. -/
def twoCellRightDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  openPolyhedron rectNormal twoCellRightThreshold

/-- Shared interior Voronoi interface `{1/2} × [0, 1]` between `twoCellLeftDomain` and
`twoCellRightDomain`. -/
def twoCellInterface : Set (EuclideanSpace ℝ (Fin 2)) :=
  polyhedronFacet rectNormal twoCellLeftThreshold 0

private lemma forall_fin4_iff {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma inner_rectNormal_0 (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rectNormal 0⟫_ℝ = x 0 := by
  simp [rectNormal, EuclideanSpace.inner_single_right]
private lemma inner_rectNormal_1 (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rectNormal 1⟫_ℝ = x 1 := by
  simp [rectNormal, EuclideanSpace.inner_single_right]
private lemma inner_rectNormal_2 (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rectNormal 2⟫_ℝ = -x 0 := by
  simp [rectNormal, EuclideanSpace.inner_single_right]
private lemma inner_rectNormal_3 (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rectNormal 3⟫_ℝ = -x 1 := by
  simp [rectNormal, EuclideanSpace.inner_single_right]

/-- Coordinate characterization of `twoCellLeftDomain` as `(0, 1/2) × (0, 1)`. -/
theorem mem_twoCellLeftDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoCellLeftDomain ↔ 0 < x 0 ∧ x 0 < 1 / 2 ∧ 0 < x 1 ∧ x 1 < 1 := by
  rw [twoCellLeftDomain, mem_openPolyhedron_iff, forall_fin4_iff, inner_rectNormal_0,
    inner_rectNormal_1, inner_rectNormal_2, inner_rectNormal_3]
  simp only [twoCellLeftThreshold, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    neg_lt_zero]
  tauto

/-- Coordinate characterization of `twoCellRightDomain` as `(1/2, 1) × (0, 1)`. -/
theorem mem_twoCellRightDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoCellRightDomain ↔ 1 / 2 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by
  rw [twoCellRightDomain, mem_openPolyhedron_iff, forall_fin4_iff, inner_rectNormal_0,
    inner_rectNormal_1, inner_rectNormal_2, inner_rectNormal_3]
  simp only [twoCellRightThreshold, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, neg_lt_zero]
  constructor <;> intro h <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma isBounded_rect {a₁ b₁ a₂ b₂ : ℝ} :
    IsBounded {x : EuclideanSpace ℝ (Fin 2) | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂} := by
  refine isBounded_iff_forall_norm_le.2 ⟨|a₁| + |b₁| + |a₂| + |b₂|, fun x hx ↦ ?_⟩
  rcases hx with ⟨hx0a, hx0b, hx1a, hx1b⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hx0 : |x 0| ≤ |a₁| + |b₁| := abs_le.2
    ⟨by linarith [neg_abs_le a₁, abs_nonneg b₁], by linarith [le_abs_self b₁, abs_nonneg a₁]⟩
  have hx1 : |x 1| ≤ |a₂| + |b₂| := abs_le.2
    ⟨by linarith [neg_abs_le a₂, abs_nonneg b₂], by linarith [le_abs_self b₂, abs_nonneg a₂]⟩
  exact Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg a₁, abs_nonneg b₁,
      abs_nonneg a₂, abs_nonneg b₂]⟩

/-- Boundedness of `twoCellLeftDomain`. -/
theorem isBounded_twoCellLeftDomain : IsBounded twoCellLeftDomain := by
  rw [show twoCellLeftDomain = {x | 0 < x 0 ∧ x 0 < 1 / 2 ∧ 0 < x 1 ∧ x 1 < 1} from
    Set.ext fun _ ↦ mem_twoCellLeftDomain_iff]; exact isBounded_rect

/-- Boundedness of `twoCellRightDomain`. -/
theorem isBounded_twoCellRightDomain : IsBounded twoCellRightDomain := by
  rw [show twoCellRightDomain = {x | 1 / 2 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} from
    Set.ext fun _ ↦ mem_twoCellRightDomain_iff]; exact isBounded_rect

/-- Nonemptiness of `twoCellLeftDomain`. -/
theorem nonempty_twoCellLeftDomain : twoCellLeftDomain.Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 4, 1 / 2], mem_twoCellLeftDomain_iff.2 (by norm_num)⟩

/-- Nonemptiness of `twoCellRightDomain`. -/
theorem nonempty_twoCellRightDomain : twoCellRightDomain.Nonempty :=
  ⟨WithLp.toLp 2 ![3 / 4, 1 / 2], mem_twoCellRightDomain_iff.2 (by norm_num)⟩

/-- Coordinate characterization of `twoCellInterface` as `{1/2} × [0, 1]`. -/
theorem twoCellInterface_eq :
    twoCellInterface = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1 / 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  rw [twoCellInterface, polyhedronFacet_eq_closedPolyhedron_inter nonempty_twoCellLeftDomain]; ext x
  rw [mem_inter_iff, mem_closedPolyhedron_iff, forall_fin4_iff, mem_polyhedronHyperplane_iff,
    inner_rectNormal_0, inner_rectNormal_1, inner_rectNormal_2, inner_rectNormal_3]
  simp only [twoCellLeftThreshold, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, neg_nonpos, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, h1, _, h3⟩, hx0⟩; exact ⟨hx0, h3, h1⟩
  · rintro ⟨hx0, h3, h1⟩; exact ⟨⟨by linarith, h1, by linarith, h3⟩, hx0⟩

/-- Matching of facet `2` of `twoCellRightDomain` with `twoCellInterface`. -/
theorem twoCellRight_facet2_eq :
    polyhedronFacet rectNormal twoCellRightThreshold 2 = twoCellInterface := by
  rw [polyhedronFacet_eq_closedPolyhedron_inter nonempty_twoCellRightDomain, twoCellInterface_eq]
  ext x
  rw [mem_inter_iff, mem_closedPolyhedron_iff, forall_fin4_iff, mem_polyhedronHyperplane_iff,
    inner_rectNormal_0, inner_rectNormal_1, inner_rectNormal_2, inner_rectNormal_3]
  simp only [twoCellRightThreshold, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, neg_nonpos, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, h1, _, h3⟩, hx0⟩; exact ⟨by linarith, h3, h1⟩
  · rintro ⟨hx0, h3, h1⟩; exact ⟨⟨by linarith, h1, by linarith, h3⟩, by linarith⟩

/-- Facet decomposition equivalence `(Σ _ : Fin 2, Fin 4) ≃ (Fin 1 ⊕ Fin 1) ⊕ Fin 6` for the
two-subdomain unit square partition. -/
def twoCellFacetEquiv : (Σ _ : Fin 2, Fin 4) ≃ (Fin 1 ⊕ Fin 1) ⊕ Fin 6 where
  toFun p := match p.1.1, p.2.1 with
    | 0, 0 => Sum.inl (Sum.inl 0)
    | 0, 1 => Sum.inr 0
    | 0, 2 => Sum.inr 1
    | 0, 3 => Sum.inr 2
    | 1, 0 => Sum.inr 3
    | 1, 1 => Sum.inr 4
    | 1, 2 => Sum.inl (Sum.inr 0)
    | _, _ => Sum.inr 5
  invFun q := match q with
    | Sum.inl (Sum.inl _) => ⟨0, 0⟩
    | Sum.inl (Sum.inr _) => ⟨1, 2⟩
    | Sum.inr b => match b.1 with
      | 0 => ⟨0, 1⟩ | 1 => ⟨0, 2⟩ | 2 => ⟨0, 3⟩ | 3 => ⟨1, 0⟩ | 4 => ⟨1, 1⟩ | _ => ⟨1, 3⟩
  left_inv p := by rcases p with ⟨k, f⟩; fin_cases k <;> fin_cases f <;> rfl
  right_inv q := by rcases q with (e | e) | b <;> [fin_cases e; fin_cases e; fin_cases b] <;> rfl

/-- Facet-count cast equivalence between dependent `Fin (P k)` and uniform `Fin 4`. -/
def sigmaFinTwoFin4 {P : Fin 2 → ℕ} (h0 : P 0 = 4) (h1 : P 1 = 4) :
    (Σ k : Fin 2, Fin (P k)) ≃ (Σ _ : Fin 2, Fin 4) where
  toFun p := ⟨p.1, Fin.cast (by rcases p with ⟨k, _⟩; fin_cases k <;> simp [h0, h1]) p.2⟩
  invFun p := ⟨p.1, Fin.cast (by rcases p with ⟨k, _⟩; fin_cases k <;> simp [h0, h1]) p.2⟩
  left_inv p := by rcases p with ⟨k, f⟩; fin_cases k <;> simp
  right_inv p := by rcases p with ⟨k, f⟩; fin_cases k <;> simp

/-- Subdomain index of each of the six exterior boundary facets of `twoCellMesh`. -/
def twoCellBdySub : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

/-- Local facet index of each of the six exterior boundary facets of `twoCellMesh`. -/
def twoCellBdyFacet : Fin 6 → Fin 4 := ![1, 2, 3, 0, 1, 3]

/-- Valid `FPMPartition 2` splitting `(0, 1)^2` into `(0, 1/2) × (0, 1)` and `(1/2, 1) × (0, 1)`
across the shared interior edge `x₀ = 1/2`. -/
@[reducible] def twoCellMesh : FPMPartition 2 where
  numSubdomains := 2
  subdomain := ![
    ⟨4, rectNormal, twoCellLeftThreshold, norm_rectNormal, pairwise_ne_rectNormal,
      isBounded_twoCellLeftDomain⟩,
    ⟨4, rectNormal, twoCellRightThreshold, norm_rectNormal, pairwise_ne_rectNormal,
      isBounded_twoCellRightDomain⟩]
  numIntFaces := 1
  leftSub := ![0]
  rightSub := ![1]
  leftFacet := fun e ↦ Fin.cast (by fin_cases e; rfl) (0 : Fin 4)
  rightFacet := fun e ↦ Fin.cast (by fin_cases e; rfl) (2 : Fin 4)
  facet_eq e := by fin_cases e; exact twoCellRight_facet2_eq.symm
  normal_eq_neg e := by fin_cases e; rfl
  faceLength := ![‖rightCellCenter - unitStencilCenter‖]
  numBdyFaces := 6
  bdySub := twoCellBdySub
  bdyFacet := fun e ↦ Fin.cast (by fin_cases e <;> rfl) (twoCellBdyFacet e)
  facetEquiv := (sigmaFinTwoFin4 rfl rfl).trans twoCellFacetEquiv
  facetEquiv_symm_left := fun e ↦ by fin_cases e; exact rfl
  facetEquiv_symm_right := fun e ↦ by fin_cases e; exact rfl
  facetEquiv_symm_bdy := fun e ↦ by fin_cases e <;> exact rfl

/-- Four-node (`(0,0), (1,0), (0,1), (1,1)`), two-subdomain FPM discretization equipped with the
anisotropic cardiac fiber diffusion tensor `fiberDiffusionMatrix d₀ ρ ventricular2DFiber`. -/
@[reducible] def twoCellDiscretization (d₀ ρ : ℝ) : FPMDiscretization 2 4 where
  partition := twoCellMesh
  m := fun _ ↦ 2
  center := fun k ↦ if k.1 = 0 then unitStencilCenter else rightCellCenter
  supp := fun k ↦ if k.1 = 0 then unitStencilSupp else rightCellSupp
  scatter := fun k ↦ if k.1 = 0 then ![0, 1, 2] else ![1, 0, 3]
  diffTensor := fun _ ↦ fiberDiffusionMatrix d₀ ρ ventricular2DFiber

/-- Assembled `4 × 4` global capacity matrix of `twoCellDiscretization`. -/
def twoCellCapacityMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  assembleFPMCapacity (twoCellDiscretization 1 1)

/-- Assembled `4 × 4` global diffusion matrix of `twoCellDiscretization d₀ ρ` with penalty `η`. -/
def twoCellDiffusionMatrix (d₀ ρ η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  assembleFPMDiffusion (twoCellDiscretization d₀ ρ) η

/-- Symmetry of `twoCellCapacityMatrix`. -/
theorem twoCellCapacityMatrix_isSymm : twoCellCapacityMatrix.IsSymm :=
  assembleFPMCapacity_isSymm (twoCellDiscretization 1 1)

/-- Independence of `assembleFPMCapacity (twoCellDiscretization d₀ ρ)` from `d₀` and `ρ`. -/
theorem assembleFPMCapacity_twoCellDiscretization (d₀ ρ : ℝ) :
    assembleFPMCapacity (twoCellDiscretization d₀ ρ) = twoCellCapacityMatrix := rfl

private def fin2LE : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ where
  toFun x := (x 0, x 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma fin2LE_measurePreserving : MeasurePreserving fin2LE volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma volume_real_rect {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    volume.real {x : EuclideanSpace ℝ (Fin 2) | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂} =
      (b₁ - a₁) * (b₂ - a₂) := by
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂} =
      fin2LE ⁻¹' (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := by ext x; simp [fin2LE]; tauto
  rw [Measure.real_def, hpre, fin2LE_measurePreserving.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 h₁),
    ENNReal.toReal_ofReal (sub_nonneg.2 h₂)]

private lemma setIntegral_rect {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂}, g x =
      ∫ x in a₁..b₁, ∫ y in a₂..b₂, g (WithLp.toLp 2 ![x, y]) := by
  let he := fin2LE.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂} =
      fin2LE ⁻¹' (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := by ext x; simp [fin2LE]; tauto
  have hinv : Continuous fun p : ℝ × ℝ ↦ g (fin2LE.symm p) :=
    hg.comp fin2LE.toContinuousLinearEquiv.symm.continuous
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ g (fin2LE.symm p)) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
      (volume.prod volume) :=
    (hinv.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hmp : ∫ x in fin2LE ⁻¹' (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂), g x =
      ∫ p in Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, g (fin2LE.symm p) := by
    have h0 := fin2LE_measurePreserving.setIntegral_preimage_emb he
      (fun p ↦ g (fin2LE.symm p)) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
    simpa [LinearEquiv.symm_apply_apply] using h0
  rw [hpre, hmp,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod _ hint, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le h₁]
  congr 1; ext x
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le h₂]; rfl

private lemma setIntegral_twoCellInterface {g : EuclideanSpace ℝ (Fin 2) → ℝ} :
    ∫ x in twoCellInterface, g x ∂μHE[1] = ∫ t in (0 : ℝ)..1, g (WithLp.toLp 2 ![1 / 2, t]) := by
  let segMap : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1 / 2, t]
  have hiso : Isometry segMap := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [segMap, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hmap : Measure.map segMap (volume : Measure ℝ) = μHE[1].restrict (Set.range segMap) := by
    have hR : (volume : Measure ℝ) = μHE[1] := by
      simpa [Module.finrank_self] using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume
        (V := ℝ)).symm
    rw [hR, hiso.map_euclideanHausdorffMeasure]
  have hset : twoCellInterface = segMap '' Icc 0 1 := by
    rw [twoCellInterface_eq]; ext x; constructor
    · rintro ⟨h0, h1⟩; refine ⟨x 1, h1, ?_⟩; ext i; fin_cases i <;> simp [segMap, h0]
    · rintro ⟨t, ht, rfl⟩; simpa [segMap] using ht
  have hmeas : MeasurableSet (segMap '' Icc (0 : ℝ) 1) :=
    hiso.isClosedEmbedding.measurableEmbedding.measurableSet_image' measurableSet_Icc
  have hres : μHE[1].restrict (segMap '' Icc 0 1) =
      (μHE[1].restrict (Set.range segMap)).restrict (segMap '' Icc 0 1) := by
    rw [Measure.restrict_restrict hmeas, inter_eq_left.mpr (image_subset_range _ _)]
  rw [hset, hres, ← hmap, hiso.isClosedEmbedding.measurableEmbedding.setIntegral_map,
    hiso.injective.preimage_image, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- Exact Lebesgue area `1 / 2` of `twoCellLeftDomain`. -/
theorem volume_real_twoCellLeftDomain : volume.real twoCellLeftDomain = 1 / 2 := by
  rw [show twoCellLeftDomain = {x | 0 < x 0 ∧ x 0 < 1 / 2 ∧ 0 < x 1 ∧ x 1 < 1} from
    Set.ext fun _ ↦ mem_twoCellLeftDomain_iff, volume_real_rect (by norm_num) (by norm_num)]
  norm_num

/-- Exact Lebesgue area `1 / 2` of `twoCellRightDomain`. -/
theorem volume_real_twoCellRightDomain : volume.real twoCellRightDomain = 1 / 2 := by
  rw [show twoCellRightDomain = {x | 1 / 2 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} from
    Set.ext fun _ ↦ mem_twoCellRightDomain_iff, volume_real_rect (by norm_num) (by norm_num)]
  norm_num

private lemma integral_sq_zero (b : ℝ) : ∫ t in (0 : ℝ)..b, t ^ 2 = b ^ 3 / 3 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) b, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := fun t _ ↦ by
    simpa using ((hasDerivAt_id t).pow 3).div_const (3 : ℝ)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).intervalIntegrable 0 b)
  norm_num at h; exact h

private lemma integral_id_zero_one : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
    simpa using ((hasDerivAt_id t).pow 2).div_const (2 : ℝ)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)
  norm_num at h; exact h

/-- Exact entry `(C_E)_{1,1} = 1 / 24` of the left-cell point capacity matrix, proving that exact
capacity quadrature differs from the rank-1 one-point approximation `fpmCapacityOnePointApprox`. -/
theorem twoCellLeftCapacity_one_one_eq :
    fpmPointCapacityMatrix twoCellLeftDomain unitStencilCenter unitStencilSupp 1 1 = 1 / 24 ∧
      fpmPointCapacityMatrix twoCellLeftDomain unitStencilCenter unitStencilSupp ≠
        fpmCapacityOnePointApprox twoCellLeftDomain unitStencilCenter unitStencilSupp := by
  have hrow1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      fpmShapeRow unitStencilCenter unitStencilSupp x 1 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        fpmShapeRow unitStencilCenter unitStencilSupp x 1) =
        fun x ↦ x 0 := by
      ext x; rw [unitStencilShapeRow_eq]; simp
    rw [heq]; fun_prop
  have h11 : fpmPointCapacityMatrix twoCellLeftDomain unitStencilCenter unitStencilSupp 1 1 =
      1 / 24 := by
    rw [fpmPointCapacityMatrix_def, Matrix.of_apply,
      show twoCellLeftDomain = {x | 0 < x 0 ∧ x 0 < 1 / 2 ∧ 0 < x 1 ∧ x 1 < 1} from
        Set.ext fun _ ↦ mem_twoCellLeftDomain_iff,
      setIntegral_rect (by norm_num) (by norm_num)
        (g := fun x ↦ fpmShapeRow unitStencilCenter unitStencilSupp x 1 *
          fpmShapeRow unitStencilCenter unitStencilSupp x 1) (hrow1.mul hrow1)]
    have hfun : ∀ x y : ℝ, fpmShapeRow unitStencilCenter unitStencilSupp (WithLp.toLp 2 ![x, y]) 1 *
        fpmShapeRow unitStencilCenter unitStencilSupp (WithLp.toLp 2 ![x, y]) 1 =
        x ^ 2 := fun x y ↦ by
      rw [unitStencilShapeRow_eq]; simp [sq]
    simp_rw [hfun, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      integral_sq_zero]
    norm_num
  refine ⟨h11, fun heq ↦ ?_⟩
  have h0 :
      fpmCapacityOnePointApprox twoCellLeftDomain unitStencilCenter unitStencilSupp 1 1 = 0 := by
    simp
  have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) heq
  rw [h11, h0] at this; norm_num at this

private lemma open_sq_integral_eq_zero_imp {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen E) (hbdd : IsBounded E) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    (hint0 : ∫ x in E, f x * f x = 0) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ E) : f p = 0 := by
  by_contra hfp
  have hpos : 0 < f p * f p := mul_self_pos.mpr hfp
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hopen p hp
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1 (hf.mul hf).continuousAt
    ((f p * f p) / 2) (half_pos hpos)
  set r := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
  have hsub : ball p r ⊆ E := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hlow : ∀ x ∈ ball p r, (f p * f p) / 2 ≤ f x * f x := fun x hx ↦ by
    have hlt := hball₂ (Metric.ball_subset_ball (min_le_right _ _) hx)
    dsimp only [Pi.mul_apply] at hlt
    rw [Real.dist_eq] at hlt; linarith [(abs_lt.1 hlt).1]
  have hint_E : IntegrableOn (fun x ↦ f x * f x) E :=
    ((hf.mul hf).continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set
      subset_closure
  have hle : (f p * f p) / 2 * volume.real (ball p r) ≤ ∫ x in E, f x * f x := by
    calc (f p * f p) / 2 * volume.real (ball p r)
        = ∫ _ in ball p r, (f p * f p) / 2 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in ball p r, f x * f x :=
          setIntegral_mono_on (integrableOn_const (by simp [measure_ball_lt_top.ne]))
            (hint_E.mono_set hsub) measurableSet_ball hlow
      _ ≤ ∫ x in E, f x * f x :=
          setIntegral_mono_set hint_E (Filter.Eventually.of_forall fun _ ↦ mul_self_nonneg _)
            hsub.eventuallySubset
  have hvol_pos : 0 < volume.real (ball p r) :=
    ENNReal.toReal_pos (measure_ball_pos volume p hr).ne' measure_ball_lt_top.ne
  linarith [mul_pos (half_pos hpos) hvol_pos]

private def twoCellSub0 (d₀ ρ : ℝ) : Fin (twoCellDiscretization d₀ ρ).partition.numSubdomains :=
  ⟨0, by change 0 < 2; norm_num⟩

private def twoCellSub1 (d₀ ρ : ℝ) : Fin (twoCellDiscretization d₀ ρ).partition.numSubdomains :=
  ⟨1, by change 1 < 2; norm_num⟩

private def twoCellFace0 (d₀ ρ : ℝ) : Fin (twoCellDiscretization d₀ ρ).partition.numIntFaces :=
  ⟨0, by change 0 < 1; norm_num⟩

private lemma twoCell_sum_subdomains (d₀ ρ : ℝ)
    (f : Fin (twoCellDiscretization d₀ ρ).partition.numSubdomains → ℝ) :
    (∑ k, f k) = f (twoCellSub0 d₀ ρ) + f (twoCellSub1 d₀ ρ) := by
  have hnum : (twoCellDiscretization d₀ ρ).partition.numSubdomains = 2 := by
    unfold twoCellDiscretization twoCellMesh; rfl
  rw [← Equiv.sum_comp (finCongr hnum).symm f, Fin.sum_univ_two]
  rfl

private lemma twoCell_sum_intFaces (d₀ ρ : ℝ)
    (f : Fin (twoCellDiscretization d₀ ρ).partition.numIntFaces → ℝ) :
    (∑ e, f e) = f (twoCellFace0 d₀ ρ) := by
  have hnum : (twoCellDiscretization d₀ ρ).partition.numIntFaces = 1 := by
    unfold twoCellDiscretization twoCellMesh; rfl
  rw [← Equiv.sum_comp (finCongr hnum).symm f, Fin.sum_univ_one]
  rfl

private lemma twoCell_sub0_domain (d₀ ρ : ℝ) :
    ((twoCellDiscretization d₀ ρ).partition.subdomain (twoCellSub0 d₀ ρ)).domain =
      twoCellLeftDomain := by
  unfold twoCellDiscretization twoCellMesh; rfl

private lemma twoCell_sub1_domain (d₀ ρ : ℝ) :
    ((twoCellDiscretization d₀ ρ).partition.subdomain (twoCellSub1 d₀ ρ)).domain =
      twoCellRightDomain := by
  unfold twoCellDiscretization twoCellMesh; rfl

private lemma twoCell_leftSub0 (d₀ ρ : ℝ) :
    (twoCellDiscretization d₀ ρ).partition.leftSub (twoCellFace0 d₀ ρ) = twoCellSub0 d₀ ρ := by
  ext; unfold twoCellDiscretization twoCellMesh; rfl

private lemma twoCell_rightSub0 (d₀ ρ : ℝ) :
    (twoCellDiscretization d₀ ρ).partition.rightSub (twoCellFace0 d₀ ρ) = twoCellSub1 d₀ ρ := by
  ext; unfold twoCellDiscretization twoCellMesh; rfl

private lemma twoCell_intFace0 (d₀ ρ : ℝ) :
    (twoCellDiscretization d₀ ρ).partition.intFaceSet (twoCellFace0 d₀ ρ) = twoCellInterface := by
  unfold twoCellDiscretization twoCellMesh; rfl

private lemma twoCell_intNormal0 (d₀ ρ : ℝ) :
    (twoCellDiscretization d₀ ρ).partition.intNormal (twoCellFace0 d₀ ρ) = rectNormal 0 := by
  unfold twoCellDiscretization twoCellMesh; rfl

private lemma twoCell_faceLength0 (d₀ ρ : ℝ) :
    (twoCellDiscretization d₀ ρ).partition.faceLength (twoCellFace0 d₀ ρ) =
      ‖rightCellCenter - unitStencilCenter‖ := by
  unfold twoCellDiscretization twoCellMesh; rfl

private lemma twoCell_diffOp_apply (d₀ ρ : ℝ)
    (k : Fin (twoCellDiscretization d₀ ρ).partition.numSubdomains)
    (x u : EuclideanSpace ℝ (Fin 2)) :
    (twoCellDiscretization d₀ ρ).diffOp k x u =
      (fiberDiffusionMatrix d₀ ρ ventricular2DFiber).toEuclideanLin u := by
  unfold twoCellDiscretization twoCellMesh; rfl

private lemma twoCell_trial0_eq (d₀ ρ : ℝ) (v : Fin 4 → ℝ) (x y : ℝ) :
    (twoCellDiscretization d₀ ρ).trialFun v (twoCellSub0 d₀ ρ) (WithLp.toLp 2 ![x, y]) =
      v 0 + (v 1 - v 0) * x + (v 2 - v 0) * y := by
  have h : (twoCellDiscretization d₀ ρ).trialFun v (twoCellSub0 d₀ ρ) =
      fpmTrialFun unitStencilCenter unitStencilSupp (v ∘ ![0, 1, 2]) := rfl
  rw [h, fpmTrialFun_def, unitStencilShapeRow_eq, dotProduct, Fin.sum_univ_three]
  simp; ring

private lemma twoCell_trial1_eq (d₀ ρ : ℝ) (v : Fin 4 → ℝ) (x y : ℝ) :
    (twoCellDiscretization d₀ ρ).trialFun v (twoCellSub1 d₀ ρ) (WithLp.toLp 2 ![x, y]) =
      v 0 + (v 1 - v 0) * x + (v 3 - v 1) * y := by
  have h : (twoCellDiscretization d₀ ρ).trialFun v (twoCellSub1 d₀ ρ) =
      fpmTrialFun rightCellCenter rightCellSupp (v ∘ ![1, 0, 3]) := rfl
  rw [h, fpmTrialFun_def, fpmShapeRow_def, rightCellGrad_eq, rightCellCenter_def, dotProduct,
    Fin.sum_univ_three]
  simp; ring

/-- Strict positive definiteness of `twoCellCapacityMatrix` (`C > 0`). -/
theorem twoCellCapacityMatrix_posDef : twoCellCapacityMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr twoCellCapacityMatrix_isSymm) fun v hv ↦ ?_
  rw [star_trivial]
  have hnn : 0 ≤ v ⬝ᵥ (twoCellCapacityMatrix *ᵥ v) := by
    rw [twoCellCapacityMatrix]
    simpa using
      (assembleFPMCapacity_posSemidef (twoCellDiscretization 1 1)).dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnn fun heq ↦ hv ?_
  have hsum : (∑ k, ∫ x in ((twoCellDiscretization 1 1).partition.subdomain k).domain,
      (twoCellDiscretization 1 1).trialFun v k x *
        (twoCellDiscretization 1 1).trialFun v k x) = 0 := by
    simpa [twoCellCapacityMatrix, dotProduct_assembleFPMCapacity_mulVec] using heq.symm
  rw [twoCell_sum_subdomains, twoCell_sub0_domain, twoCell_sub1_domain] at hsum
  have h0_nn : 0 ≤ ∫ x in twoCellLeftDomain,
      (twoCellDiscretization 1 1).trialFun v (twoCellSub0 1 1) x *
        (twoCellDiscretization 1 1).trialFun v (twoCellSub0 1 1) x :=
    integral_nonneg fun _ ↦ mul_self_nonneg _
  have h1_nn : 0 ≤ ∫ x in twoCellRightDomain,
      (twoCellDiscretization 1 1).trialFun v (twoCellSub1 1 1) x *
        (twoCellDiscretization 1 1).trialFun v (twoCellSub1 1 1) x :=
    integral_nonneg fun _ ↦ mul_self_nonneg _
  have h0_eq : ∫ x in twoCellLeftDomain,
      (twoCellDiscretization 1 1).trialFun v (twoCellSub0 1 1) x *
        (twoCellDiscretization 1 1).trialFun v (twoCellSub0 1 1) x = 0 := by linarith
  have h1_eq : ∫ x in twoCellRightDomain,
      (twoCellDiscretization 1 1).trialFun v (twoCellSub1 1 1) x *
        (twoCellDiscretization 1 1).trialFun v (twoCellSub1 1 1) x = 0 := by linarith
  have hcoord : ∀ k : Fin 2, Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p k) :=
    fun k ↦ PiLp.continuous_apply 2 _ k
  have hc0 : Continuous ((twoCellDiscretization 1 1).trialFun v (twoCellSub0 1 1)) := by
    have heq0 : (twoCellDiscretization 1 1).trialFun v (twoCellSub0 1 1) =
        fun p ↦ v 0 + (v 1 - v 0) * p 0 + (v 2 - v 0) * p 1 :=
      funext fun p ↦ twoCell_trial0_eq 1 1 v (p 0) (p 1)
    rw [heq0]; fun_prop
  have hc1 : Continuous ((twoCellDiscretization 1 1).trialFun v (twoCellSub1 1 1)) := by
    have heq1 : (twoCellDiscretization 1 1).trialFun v (twoCellSub1 1 1) =
        fun p ↦ v 0 + (v 1 - v 0) * p 0 + (v 3 - v 1) * p 1 :=
      funext fun p ↦ twoCell_trial1_eq 1 1 v (p 0) (p 1)
    rw [heq1]; fun_prop
  have hz0 : ∀ p ∈ twoCellLeftDomain,
      (twoCellDiscretization 1 1).trialFun v (twoCellSub0 1 1) p = 0 :=
    fun p hp ↦ open_sq_integral_eq_zero_imp (isOpen_openPolyhedron _ _)
      isBounded_twoCellLeftDomain hc0 h0_eq hp
  have hz1 : ∀ p ∈ twoCellRightDomain,
      (twoCellDiscretization 1 1).trialFun v (twoCellSub1 1 1) p = 0 :=
    fun p hp ↦ open_sq_integral_eq_zero_imp (isOpen_openPolyhedron _ _)
      isBounded_twoCellRightDomain hc1 h1_eq hp
  have p1 := hz0 (WithLp.toLp 2 ![1 / 8, 1 / 4]) (mem_twoCellLeftDomain_iff.2 (by norm_num))
  have p2 := hz0 (WithLp.toLp 2 ![3 / 8, 1 / 4]) (mem_twoCellLeftDomain_iff.2 (by norm_num))
  have p3 := hz0 (WithLp.toLp 2 ![1 / 8, 3 / 4]) (mem_twoCellLeftDomain_iff.2 (by norm_num))
  have p4 := hz1 (WithLp.toLp 2 ![5 / 8, 1 / 4]) (mem_twoCellRightDomain_iff.2 (by norm_num))
  rw [twoCell_trial0_eq] at p1 p2 p3; rw [twoCell_trial1_eq] at p4
  ext i; fin_cases i <;> simp <;> linarith

/-- Specialization of `fpmSemidiscrete_ode` to the concrete two-subdomain cardiac FPM
discretization. -/
theorem twoCellSemidiscrete_ode (d₀ ρ η : ℝ) (V₀ : Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let disc := twoCellDiscretization d₀ ρ
    let A_D := semidiscreteDiffusionOp (assembleFPMCapacity disc) (assembleFPMDiffusion disc η)
    let V_diff := (StronglyContinuousSemigroup.ofBounded A_D).realOperator t V₀
    HasDerivAt (fun s ↦ NormedSpace.exp (s • A_D) V₀) (A_D V_diff) t ∧
      assembleFPMCapacity disc *ᵥ (A_D V_diff) + assembleFPMDiffusion disc η *ᵥ V_diff = 0 ∧
      ∀ c : ℝ, A_D (fun _ ↦ c) = 0 := by
  have hC : IsUnit (assembleFPMCapacity (twoCellDiscretization d₀ ρ)) := by
    rw [assembleFPMCapacity_twoCellDiscretization]
    exact twoCellCapacityMatrix_posDef.isUnit
  exact fpmSemidiscrete_ode (twoCellDiscretization d₀ ρ) η hC V₀ ht

/-! ## 2. Exact Stiffness Quadratic Form, Counterexamples, and Repaired Coercivity -/

private lemma twoCell_grad0_eq (d₀ ρ : ℝ) (v : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ((twoCellDiscretization d₀ ρ).trialFun v (twoCellSub0 d₀ ρ)) x =
      WithLp.toLp 2 ![v 1 - v 0, v 2 - v 0] := by
  have h : (twoCellDiscretization d₀ ρ).trialFun v (twoCellSub0 d₀ ρ) =
      fpmTrialFun unitStencilCenter unitStencilSupp (v ∘ ![0, 1, 2]) := rfl
  rw [h, gradient_fpmTrialFun]; ext i; fin_cases i <;>
    simp [unitStencilGrad_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma twoCell_grad1_eq (d₀ ρ : ℝ) (v : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ((twoCellDiscretization d₀ ρ).trialFun v (twoCellSub1 d₀ ρ)) x =
      WithLp.toLp 2 ![v 1 - v 0, v 3 - v 1] := by
  have h : (twoCellDiscretization d₀ ρ).trialFun v (twoCellSub1 d₀ ρ) =
      fpmTrialFun rightCellCenter rightCellSupp (v ∘ ![1, 0, 3]) := rfl
  rw [h, gradient_fpmTrialFun]; ext i; fin_cases i <;>
    simp [rightCellGrad_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma twoCell_fiber_apply (d₀ ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (fiberDiffusionMatrix d₀ ρ ventricular2DFiber).toEuclideanLin u =
      WithLp.toLp 2 ![d₀ * u 0, d₀ * ρ * u 1] := by
  rw [toEuclideanLin_fiberDiffusionMatrix_eq, ventricular2DFiber_def]
  have hin : ⟪WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ), u⟫_ℝ = u 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ext i; fin_cases i <;> simp [fiberDiffusionMap_apply, hin] <;> ring

private lemma twoCell_bulkForm_eq (d₀ ρ : ℝ) (a b : Fin 4 → ℝ) :
    fpmBulkForm (twoCellDiscretization d₀ ρ).partition (twoCellDiscretization d₀ ρ).diffOp
        ((twoCellDiscretization d₀ ρ).trialFun a) ((twoCellDiscretization d₀ ρ).trialFun b) =
      d₀ * ((b 1 - b 0) * (a 1 - a 0) +
        (ρ / 2) * ((b 2 - b 0) * (a 2 - a 0) + (b 3 - b 1) * (a 3 - a 1))) := by
  rw [fpmBulkForm_def, twoCell_sum_subdomains, twoCell_sub0_domain, twoCell_sub1_domain]
  simp_rw [twoCell_diffOp_apply, twoCell_grad0_eq, twoCell_grad1_eq, twoCell_fiber_apply]
  simp only [setIntegral_const, smul_eq_mul, volume_real_twoCellLeftDomain,
    volume_real_twoCellRightDomain, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two]
  simp; ring

private lemma twoCell_fluxForm_eq (d₀ ρ : ℝ) (a b : Fin 4 → ℝ) :
    fpmFluxForm (twoCellDiscretization d₀ ρ).partition (twoCellDiscretization d₀ ρ).diffOp
        ((twoCellDiscretization d₀ ρ).trialFun a) ((twoCellDiscretization d₀ ρ).trialFun b) =
      (d₀ * (a 1 - a 0)) * ((b 2 - b 0) - (b 3 - b 1)) / 2 := by
  rw [fpmFluxForm_def, twoCell_sum_intFaces, twoCell_intFace0, twoCell_intNormal0,
    twoCell_leftSub0, twoCell_rightSub0]
  simp_rw [twoCell_diffOp_apply, twoCell_grad0_eq, twoCell_grad1_eq, twoCell_fiber_apply]
  have hinteg : ∀ t : ℝ,
      fpmAvg (.internal
          ⟪rectNormal 0, WithLp.toLp 2 ![d₀ * ![a 1 - a 0, a 2 - a 0] 0,
            d₀ * ρ * ![a 1 - a 0, a 2 - a 0] 1]⟫_ℝ
          ⟪rectNormal 0, WithLp.toLp 2 ![d₀ * ![a 1 - a 0, a 3 - a 1] 0,
            d₀ * ρ * ![a 1 - a 0, a 3 - a 1] 1]⟫_ℝ) *
        fpmJump (.internal
          ((twoCellDiscretization d₀ ρ).trialFun b (twoCellSub0 d₀ ρ) (WithLp.toLp 2 ![1 / 2, t]))
          ((twoCellDiscretization d₀ ρ).trialFun b (twoCellSub1 d₀ ρ)
            (WithLp.toLp 2 ![1 / 2, t]))) =
      (d₀ * (a 1 - a 0) * ((b 2 - b 0) - (b 3 - b 1))) * t := fun t ↦ by
    rw [real_inner_comm _ (rectNormal 0), inner_rectNormal_0,
      real_inner_comm _ (rectNormal 0), inner_rectNormal_0,
      twoCell_trial0_eq, twoCell_trial1_eq]
    simp [fpmAvg_internal, fpmJump_internal]; ring
  rw [setIntegral_twoCellInterface, intervalIntegral.integral_congr fun t _ ↦ hinteg t,
    intervalIntegral.integral_const_mul, integral_id_zero_one]
  ring

private lemma twoCell_jumpForm_eq (d₀ ρ : ℝ) (a b : Fin 4 → ℝ) :
    fpmJumpForm (twoCellDiscretization d₀ ρ).partition
        ((twoCellDiscretization d₀ ρ).trialFun a) ((twoCellDiscretization d₀ ρ).trialFun b) =
      (1 / 3 : ℝ) * ((a 2 - a 0) - (a 3 - a 1)) * ((b 2 - b 0) - (b 3 - b 1)) := by
  rw [fpmJumpForm_def, twoCell_sum_intFaces, twoCell_faceLength0, twoCell_intFace0,
    twoCell_leftSub0, twoCell_rightSub0]
  have hdist : ‖rightCellCenter - unitStencilCenter‖ = 1 := by
    rw [rightCellCenter_def, unitStencilCenter_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  rw [hdist, div_one, one_mul, setIntegral_twoCellInterface]
  have hfun : ∀ t : ℝ, fpmJump (.internal
        ((twoCellDiscretization d₀ ρ).trialFun a (twoCellSub0 d₀ ρ) (WithLp.toLp 2 ![1 / 2, t]))
        ((twoCellDiscretization d₀ ρ).trialFun a (twoCellSub1 d₀ ρ) (WithLp.toLp 2 ![1 / 2, t]))) *
      fpmJump (.internal
        ((twoCellDiscretization d₀ ρ).trialFun b (twoCellSub0 d₀ ρ) (WithLp.toLp 2 ![1 / 2, t]))
        ((twoCellDiscretization d₀ ρ).trialFun b (twoCellSub1 d₀ ρ) (WithLp.toLp 2 ![1 / 2, t]))) =
      (((a 2 - a 0) - (a 3 - a 1)) * ((b 2 - b 0) - (b 3 - b 1))) * t ^ 2 := fun t ↦ by
    simp_rw [twoCell_trial0_eq, twoCell_trial1_eq, fpmJump_internal]; ring
  simp_rw [hfun, intervalIntegral.integral_const_mul, integral_sq_zero]
  norm_num; ring

/-- Closed-form quadratic energy `v ⬝ᵥ (K *ᵥ v)` of `twoCellDiffusionMatrix d₀ ρ η`. -/
theorem dotProduct_twoCellDiffusionMatrix_mulVec (d₀ ρ η : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (twoCellDiffusionMatrix d₀ ρ η *ᵥ v) =
      d₀ * (v 1 - v 0) ^ 2 + (d₀ * ρ / 2) * ((v 2 - v 0) ^ 2 + (v 3 - v 1) ^ 2) -
        d₀ * (v 1 - v 0) * ((v 2 - v 0) - (v 3 - v 1)) +
        (η / 3) * ((v 2 - v 0) - (v 3 - v 1)) ^ 2 := by
  rw [twoCellDiffusionMatrix, dotProduct_assembleFPMDiffusion_mulVec, fpmBilinear_eq_sum,
    twoCell_bulkForm_eq, twoCell_fluxForm_eq, twoCell_jumpForm_eq]; ring

/-- Symmetry of `twoCellDiffusionMatrix d₀ ρ η` for all `d₀, ρ, η`. -/
theorem twoCellDiffusionMatrix_isSymm (d₀ ρ η : ℝ) : (twoCellDiffusionMatrix d₀ ρ η).IsSymm := by
  refine assembleFPMDiffusion_isSymm (twoCellDiscretization d₀ ρ) (fun k ↦ ?_) η
  have h : (twoCellDiscretization d₀ ρ).diffTensor k =
      fiberDiffusionMatrix d₀ ρ ventricular2DFiber := by
    unfold twoCellDiscretization; rfl
  rw [h]
  exact fiberDiffusionMatrix_isSymm d₀ ρ ventricular2DFiber

/-- Constant nodal vectors lie in the kernel of `twoCellDiffusionMatrix d₀ ρ η`. -/
theorem twoCellDiffusionMatrix_mulVec_const (d₀ ρ η c : ℝ) :
    twoCellDiffusionMatrix d₀ ρ η *ᵥ (fun _ ↦ c) = 0 :=
  assembleFPMDiffusion_mulVec_const (twoCellDiscretization d₀ ρ) η c

/-- **Section 2.4 erratum counterexample (`main.tex` line 276):** under the homogeneous Neumann
boundary conditions of `eq:monodomain`, `twoCellDiffusionMatrix d₀ ρ η` is never positive definite
for any `d₀, ρ, η ∈ ℝ`, because `(1, 1, 1, 1) ≠ 0` lies in its kernel. -/
theorem twoCellDiffusionMatrix_not_posDef (d₀ ρ η : ℝ) :
    ¬ (twoCellDiffusionMatrix d₀ ρ η).PosDef := by
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos
    (fun h : (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 ↦ one_ne_zero (congrFun h 0))
  rw [star_trivial, twoCellDiffusionMatrix_mulVec_const, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Specialization of `twoCellDiffusionMatrix_not_posDef` to the exact 2D ventricular tissue
parameters (`d₀ = 0.0013`, `ρ = 0.15`) and support penalty `fpmSupportPenalty p ...` of
Section 3.1. -/
theorem ventricular2D_twoCellDiffusionMatrix_not_posDef {p : ℝ} :
    ¬ (twoCellDiffusionMatrix 0.0013 0.15
      (fpmSupportPenalty p ![volume.real twoCellLeftDomain, volume.real twoCellRightDomain]
        (fun _ ↦ diagonalMean ventricular2DDiffusionMatrix))).PosDef :=
  twoCellDiffusionMatrix_not_posDef _ _ _

/-- **Sharp penalty threshold necessity:** if `η < (3 / 4) * d₀ * (1 - ρ)`, then
`twoCellDiffusionMatrix d₀ ρ η` is not even positive semidefinite (witnessed by `![0, 1/2, 1/2, 0]`,
giving quadratic value `η / 3 - d₀ * (1 - ρ) / 4 < 0`). -/
theorem twoCellDiffusionMatrix_not_posSemidef_of_small_penalty {d₀ ρ η : ℝ}
    (hη : η < (3 / 4) * d₀ * (1 - ρ)) : ¬ (twoCellDiffusionMatrix d₀ ρ η).PosSemidef := by
  intro hpsd; let w : Fin 4 → ℝ := ![0, 1 / 2, 1 / 2, 0]
  have hnn := hpsd.dotProduct_mulVec_nonneg w
  rw [star_trivial, dotProduct_twoCellDiffusionMatrix_mulVec] at hnn
  simp only [w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hnn
  linarith

/-- **Sharp penalty threshold sufficiency:** for `0 ≤ d₀`, `0 ≤ ρ`, and
`(3 / 4) * d₀ * (1 - ρ) ≤ η`, `twoCellDiffusionMatrix d₀ ρ η` is positive semidefinite. -/
theorem twoCellDiffusionMatrix_posSemidef {d₀ ρ η : ℝ} (hd₀ : 0 ≤ d₀) (hρ : 0 ≤ ρ)
    (hη : (3 / 4) * d₀ * (1 - ρ) ≤ η) : (twoCellDiffusionMatrix d₀ ρ η).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (twoCellDiffusionMatrix_isSymm d₀ ρ η)) fun v ↦ ?_
  rw [star_trivial, dotProduct_twoCellDiffusionMatrix_mulVec]
  let a := v 1 - v 0; let b₀ := v 2 - v 0; let b₁ := v 3 - v 1
  have hid : d₀ * a ^ 2 + (d₀ * ρ / 2) * (b₀ ^ 2 + b₁ ^ 2) - d₀ * a * (b₀ - b₁) +
      (η / 3) * (b₀ - b₁) ^ 2 =
      d₀ * (a - (b₀ - b₁) / 2) ^ 2 + (η / 3 - d₀ * (1 - ρ) / 4) * (b₀ - b₁) ^ 2 +
        (d₀ * ρ / 4) * (b₀ + b₁) ^ 2 := by ring
  change d₀ * a ^ 2 + (d₀ * ρ / 2) * (b₀ ^ 2 + b₁ ^ 2) - d₀ * a * (b₀ - b₁) +
    (η / 3) * (b₀ - b₁) ^ 2 ≥ 0
  rw [hid]
  have hc : 0 ≤ η / 3 - d₀ * (1 - ρ) / 4 := by linarith
  have h1 := mul_nonneg hd₀ (sq_nonneg (a - (b₀ - b₁) / 2))
  have h2 := mul_nonneg hc (sq_nonneg (b₀ - b₁))
  have h3 : 0 ≤ (d₀ * ρ / 4) * (b₀ + b₁) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Coercivity (positive semidefiniteness) and DG energy-norm continuity of
`twoCellDiffusionMatrix d₀ ρ η` when `2 * d₀ ≤ η`. -/
theorem twoCellDiffusionMatrix_coercive_and_continuous {d₀ ρ η : ℝ} (hd₀ : 0 < d₀) (hρ₀ : 0 < ρ)
    (hη : 2 * d₀ ≤ η) :
    (twoCellDiffusionMatrix d₀ ρ η).PosSemidef ∧
      ∀ u w : Fin 4 → ℝ, |u ⬝ᵥ (twoCellDiffusionMatrix d₀ ρ η *ᵥ w)| ≤
        (d₀ + 2 * (d₀ * Real.sqrt 3 / 2) + |η|) *
          Real.sqrt (sipgEnergySq (fun v ↦ (v 1 - v 0) ^ 2 + (ρ / 2) *
              ((v 2 - v 0) ^ 2 + (v 3 - v 1) ^ 2))
            (fun v ↦ (1 / 3 : ℝ) * ((v 2 - v 0) - (v 3 - v 1)) ^ 2) u) *
          Real.sqrt (sipgEnergySq (fun v ↦ (v 1 - v 0) ^ 2 + (ρ / 2) *
              ((v 2 - v 0) ^ 2 + (v 3 - v 1) ^ 2))
            (fun v ↦ (1 / 3 : ℝ) * ((v 2 - v 0) - (v 3 - v 1)) ^ 2) w) := by
  refine ⟨twoCellDiffusionMatrix_posSemidef hd₀.le hρ₀.le (by nlinarith), fun u w ↦ ?_⟩
  let gradSq : (Fin 4 → ℝ) → ℝ :=
    fun v ↦ (v 1 - v 0) ^ 2 + (ρ / 2) * ((v 2 - v 0) ^ 2 + (v 3 - v 1) ^ 2)
  let jumpSq : (Fin 4 → ℝ) → ℝ := fun v ↦ (1 / 3 : ℝ) * ((v 2 - v 0) - (v 3 - v 1)) ^ 2
  have hg_nn : ∀ v, 0 ≤ gradSq v := fun v ↦ add_nonneg (sq_nonneg _)
    (mul_nonneg (half_pos hρ₀).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hj_nn : ∀ v, 0 ≤ jumpSq v := fun v ↦ mul_nonneg (by positivity) (sq_nonneg _)
  let disc := twoCellDiscretization d₀ ρ
  have hbulk_bd : ∀ a b : Fin 4 → ℝ,
      |fpmBulkForm disc.partition disc.diffOp (disc.trialFun a) (disc.trialFun b)| ≤
        d₀ * Real.sqrt (gradSq a) * Real.sqrt (gradSq b) := fun a b ↦ by
    rw [twoCell_bulkForm_eq, abs_mul, abs_of_pos hd₀, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hd₀.le
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hg_nn a)]
    refine Real.sqrt_le_sqrt (sub_nonneg.mp ?_)
    dsimp only [gradSq]
    have hid : ((a 1 - a 0) ^ 2 + (ρ / 2) * ((a 2 - a 0) ^ 2 + (a 3 - a 1) ^ 2)) *
          ((b 1 - b 0) ^ 2 + (ρ / 2) * ((b 2 - b 0) ^ 2 + (b 3 - b 1) ^ 2)) -
        ((b 1 - b 0) * (a 1 - a 0) +
          (ρ / 2) * ((b 2 - b 0) * (a 2 - a 0) + (b 3 - b 1) * (a 3 - a 1))) ^ 2 =
        (ρ / 2) * ((a 1 - a 0) * (b 2 - b 0) - (b 1 - b 0) * (a 2 - a 0)) ^ 2 +
        (ρ / 2) * ((a 1 - a 0) * (b 3 - b 1) - (b 1 - b 0) * (a 3 - a 1)) ^ 2 +
        (ρ / 2) ^ 2 * ((a 2 - a 0) * (b 3 - b 1) - (b 2 - b 0) * (a 3 - a 1)) ^ 2 := by ring
    rw [hid]; positivity
  have hflux_bd : ∀ a b : Fin 4 → ℝ,
      |fpmFluxForm disc.partition disc.diffOp (disc.trialFun a) (disc.trialFun b)| ≤
        (d₀ * Real.sqrt 3 / 2) * Real.sqrt (gradSq a) * Real.sqrt (jumpSq b) := fun a b ↦ by
    rw [twoCell_fluxForm_eq]
    have ha_le : |a 1 - a 0| ≤ Real.sqrt (gradSq a) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
        (mul_nonneg (half_pos hρ₀).le (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    have hb_eq : |(b 2 - b 0) - (b 3 - b 1)| = Real.sqrt 3 * Real.sqrt (jumpSq b) := by
      rw [← Real.sqrt_mul (by norm_num), show 3 * jumpSq b = ((b 2 - b 0) - (b 3 - b 1)) ^ 2 by
        simp [jumpSq], Real.sqrt_sq_eq_abs]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hd₀, abs_of_pos (by norm_num : (0 : ℝ) < 2), hb_eq]
    have hmul := mul_le_mul_of_nonneg_left ha_le (mul_nonneg hd₀.le (Real.sqrt_nonneg 3))
    nlinarith [Real.sqrt_nonneg (jumpSq b)]
  have hjump_bd : ∀ a b : Fin 4 → ℝ,
      |fpmJumpForm disc.partition (disc.trialFun a) (disc.trialFun b)| ≤
        Real.sqrt (jumpSq a) * Real.sqrt (jumpSq b) := fun a b ↦ by
    rw [twoCell_jumpForm_eq, ← Real.sqrt_mul (hj_nn a), show jumpSq a * jumpSq b =
      ((1 / 3 : ℝ) * ((a 2 - a 0) - (a 3 - a 1)) * ((b 2 - b 0) - (b 3 - b 1))) ^ 2 by
      simp [jumpSq]; ring, Real.sqrt_sq_eq_abs]
  rw [twoCellDiffusionMatrix, dotProduct_assembleFPMDiffusion_mulVec]
  have hcont := fpmBilinear_continuous (η := η) disc.partition disc.diffOp disc.trialFun hd₀.le
    (by positivity) hg_nn hj_nn hbulk_bd hflux_bd hjump_bd w u
  calc |fpmBilinear disc.partition disc.diffOp η (disc.trialFun w) (disc.trialFun u)|
      ≤ (d₀ + 2 * (d₀ * Real.sqrt 3 / 2) + |η|) *
          Real.sqrt (sipgEnergySq gradSq jumpSq w) * Real.sqrt (sipgEnergySq gradSq jumpSq u) :=
        hcont
    _ = (d₀ + 2 * (d₀ * Real.sqrt 3 / 2) + |η|) *
          Real.sqrt (sipgEnergySq gradSq jumpSq u) * Real.sqrt (sipgEnergySq gradSq jumpSq w) := by
        ring

/-- **Exact kernel characterization:** for `(3 / 4) * d₀ * (1 - ρ) < η`, the quadratic form
`v ⬝ᵥ (twoCellDiffusionMatrix d₀ ρ η *ᵥ v)` is strictly positive for every non-constant vector
`v`. -/
theorem twoCellDiffusionMatrix_quad_pos_of_not_const {d₀ ρ η : ℝ} (hd₀ : 0 < d₀) (hρ : 0 < ρ)
    (hη : (3 / 4) * d₀ * (1 - ρ) < η) {v : Fin 4 → ℝ} (hnc : ¬ ∃ c : ℝ, v = fun _ ↦ c) :
    0 < v ⬝ᵥ (twoCellDiffusionMatrix d₀ ρ η *ᵥ v) := by
  have hnn := (twoCellDiffusionMatrix_posSemidef hd₀.le hρ.le hη.le).dotProduct_mulVec_nonneg v
  rw [star_trivial] at hnn; refine lt_of_le_of_ne hnn fun heq ↦ hnc ?_
  rw [dotProduct_twoCellDiffusionMatrix_mulVec] at heq
  let a := v 1 - v 0; let b₀ := v 2 - v 0; let b₁ := v 3 - v 1
  have hid : d₀ * a ^ 2 + (d₀ * ρ / 2) * (b₀ ^ 2 + b₁ ^ 2) - d₀ * a * (b₀ - b₁) +
      (η / 3) * (b₀ - b₁) ^ 2 =
      d₀ * (a - (b₀ - b₁) / 2) ^ 2 + (η / 3 - d₀ * (1 - ρ) / 4) * (b₀ - b₁) ^ 2 +
        (d₀ * ρ / 4) * (b₀ + b₁) ^ 2 := by ring
  have hzero : d₀ * (a - (b₀ - b₁) / 2) ^ 2 + (η / 3 - d₀ * (1 - ρ) / 4) * (b₀ - b₁) ^ 2 +
      (d₀ * ρ / 4) * (b₀ + b₁) ^ 2 = 0 := by rw [← hid]; exact heq.symm
  have hc : 0 < η / 3 - d₀ * (1 - ρ) / 4 := by linarith
  have h1 := mul_nonneg hd₀.le (sq_nonneg (a - (b₀ - b₁) / 2))
  have h2 := mul_nonneg hc.le (sq_nonneg (b₀ - b₁))
  have h3 : 0 ≤ (d₀ * ρ / 4) * (b₀ + b₁) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have ha0 : a - (b₀ - b₁) / 2 = 0 := sq_eq_zero_iff.1
    ((mul_eq_zero.mp (by linarith : d₀ * (a - (b₀ - b₁) / 2) ^ 2 = 0)).resolve_left hd₀.ne')
  have hd0 : b₀ - b₁ = 0 := sq_eq_zero_iff.1
    ((mul_eq_zero.mp (by linarith : (η / 3 - d₀ * (1 - ρ) / 4) * (b₀ - b₁) ^ 2 = 0)).resolve_left
      hc.ne')
  have hs0 : b₀ + b₁ = 0 := sq_eq_zero_iff.1
    ((mul_eq_zero.mp (by linarith : (d₀ * ρ / 4) * (b₀ + b₁) ^ 2 = 0)).resolve_left (by positivity))
  refine ⟨v 0, funext fun i ↦ ?_⟩; fin_cases i <;> simp <;> linarith

/-- **Repaired positivity on the zero-mean subspace:** for `(3 / 4) * d₀ * (1 - ρ) < η`,
`twoCellDiffusionMatrix d₀ ρ η` is strictly positive definite on `{v | ∑ i, v i = 0}`. -/
theorem twoCellDiffusionMatrix_pos_on_zeroMean {d₀ ρ η : ℝ} (hd₀ : 0 < d₀) (hρ : 0 < ρ)
    (hη : (3 / 4) * d₀ * (1 - ρ) < η) {v : Fin 4 → ℝ} (hv : v ≠ 0) (hmean : ∑ i, v i = 0) :
    0 < v ⬝ᵥ (twoCellDiffusionMatrix d₀ ρ η *ᵥ v) := by
  refine twoCellDiffusionMatrix_quad_pos_of_not_const hd₀ hρ hη fun ⟨c, hc⟩ ↦ hv ?_
  subst hc; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_eq_zero] at hmean
  have hc0 : c = 0 := hmean.resolve_left (by norm_num)
  ext i; simp [hc0]

/-- **Repaired positive definiteness under Dirichlet anchoring:** pinning any single node `k` with
penalty `α > 0` makes `twoCellDiffusionMatrix d₀ ρ η + Matrix.single k k α` strictly positive
definite. -/
theorem twoCellDiffusionMatrix_dirichlet_posDef {d₀ ρ η α : ℝ} (hd₀ : 0 < d₀) (hρ : 0 < ρ)
    (hη : (3 / 4) * d₀ * (1 - ρ) < η) (hα : 0 < α) (k : Fin 4) :
    (twoCellDiffusionMatrix d₀ ρ η + Matrix.single k k α).PosDef := by
  have hsymm : (twoCellDiffusionMatrix d₀ ρ η + Matrix.single k k α).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, (twoCellDiffusionMatrix_isSymm d₀ ρ η).eq,
      Matrix.transpose_single]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun v hv ↦ ?_
  have hsingle : v ⬝ᵥ (Matrix.single k k α *ᵥ v) = α * v k ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro i _ hi; simp [hi.symm]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, hsingle]
  have h1 : 0 ≤ v ⬝ᵥ (twoCellDiffusionMatrix d₀ ρ η *ᵥ v) := by
    simpa using (twoCellDiffusionMatrix_posSemidef hd₀.le hρ.le hη.le).dotProduct_mulVec_nonneg v
  have h2 : 0 ≤ α * v k ^ 2 := mul_nonneg hα.le (sq_nonneg _)
  by_cases hconst : ∃ c : ℝ, v = fun _ ↦ c
  · rcases hconst with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h ↦ hv (by ext i; simp [h])
    linarith [mul_pos hα (sq_pos_of_ne_zero hc)]
  · linarith [twoCellDiffusionMatrix_quad_pos_of_not_const hd₀ hρ hη hconst]

/-- **Repaired positive definiteness of the implicit step matrix `C + dt • K`:** for any
`dt ≥ 0` and `(3 / 4) * d₀ * (1 - ρ) ≤ η`, `twoCellCapacityMatrix + dt • twoCellDiffusionMatrix`
is strictly positive definite. -/
theorem twoCellCapacityAddDiffusion_posDef {d₀ ρ η dt : ℝ} (hd₀ : 0 ≤ d₀) (hρ : 0 ≤ ρ)
    (hη : (3 / 4) * d₀ * (1 - ρ) ≤ η) (hdt : 0 ≤ dt) :
    (twoCellCapacityMatrix + dt • twoCellDiffusionMatrix d₀ ρ η).PosDef := by
  have hsymm : (twoCellCapacityMatrix + dt • twoCellDiffusionMatrix d₀ ρ η).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
      twoCellCapacityMatrix_isSymm.eq, (twoCellDiffusionMatrix_isSymm d₀ ρ η).eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun v hv ↦ ?_
  have h1 := twoCellCapacityMatrix_posDef.dotProduct_mulVec_pos hv
  have h2 := (twoCellDiffusionMatrix_posSemidef hd₀ hρ hη).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
  nlinarith

end TwoCellWitness

end Papers.arxiv_2111_06975

end
