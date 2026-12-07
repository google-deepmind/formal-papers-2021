module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuefeng Liu, Mitsuhiro T. Nakao, Shin'ichi
   Oishi, "Computer-assisted proof for the stationary solution existence of the Navier-Stokes
   equation over 3D domains", arXiv:2101.03727v2, https://arxiv.org/abs/2101.03727v2, DOI:
   https://doi.org/10.1016/j.cnsns.2021.106223. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.TemamForm

/-!
# 3D Solenoidal Velocity Spaces and Stokes Solution Operator

Formalization in Lean under standard Lean axioms of the three-dimensional function spaces
$\mathbf{X} = (L^2(\Omega))^3$, $(H_0^1(\Omega))^3$, and
$\mathbf{V}(\Omega) = \{\mathbf{v} \in (H_0^1(\Omega))^3 \mid \mathrm{div}\,\mathbf{v} = 0\}$,
the Riesz dual embedding $\mathbf{X} \to \mathbf{V}^\ast$, and the linear Stokes operators
$\mathcal{A} : \mathbf{V} \to \mathbf{V}^\ast$ and
$\Delta_s^{-1} : (L^2(\Omega))^3 \to \mathbf{V}$ from Section 2 (lines
104–153) and Section 3.1 (lines 375–380) of Xuefeng Liu,
Mitsuhiro T. Nakao, and Shin'ichi Oishi, *Computer-assisted proof for the stationary solution
existence of the Navier--Stokes equation over 3D domains* (`arXiv:2101.03727v2`).

## Main declarations

* **3D `L²`, homogeneous Dirichlet `H¹₀`, and solenoidal `V(Ω)` spaces**:
  `Papers.arxiv_2101_03727.L2Vec3`,
  `Papers.arxiv_2101_03727.L2Mat3`,
  `Papers.arxiv_2101_03727.DirichletH10Vec`,
  `Papers.arxiv_2101_03727.toSobolevH10VecCLE`,
  `Papers.arxiv_2101_03727.dirichletValueCLM`,
  `Papers.arxiv_2101_03727.isCompactOperator_dirichletValueCLM`,
  `Papers.arxiv_2101_03727.dirichletGradLI`,
  `Papers.arxiv_2101_03727.dirichletDivCLM`,
  `Papers.arxiv_2101_03727.SolenoidalSpace`,
  `Papers.arxiv_2101_03727.isClosed_solenoidalSpace`,
  `Papers.arxiv_2101_03727.mem_solenoidalSpace_iff`,
  `Papers.arxiv_2101_03727.mem_solenoidalSpace_iff_mem_solenoidalH10Submodule`,
  `Papers.arxiv_2101_03727.nontrivial_solenoidalSpace`,
  `Papers.arxiv_2101_03727.solenoidalToL2CLM`,
  `Papers.arxiv_2101_03727.isCompactOperator_solenoidalToL2CLM`,
  `Papers.arxiv_2101_03727.solenoidalGradLI`,
  `Papers.arxiv_2101_03727.l2ToSolenoidalDualCLM`.
* **Stokes linear operators and inverse `Δ_s⁻¹`**:
  `Papers.arxiv_2101_03727.stokesLinearOp`,
  `Papers.arxiv_2101_03727.stokesLinearEquiv`,
  `Papers.arxiv_2101_03727.norm_stokesLinearEquiv_symm_le`,
  `Papers.arxiv_2101_03727.norm_stokesLinearEquiv_symm_eq`,
  `Papers.arxiv_2101_03727.stokesInvOp`,
  `Papers.arxiv_2101_03727.inner_stokesInvOp_eq`,
  `Papers.arxiv_2101_03727.forall_inner_eq_iff_eq_stokesInvOp`,
  `Papers.arxiv_2101_03727.stokesLinearEquiv_symm_l2ToSolenoidalDualCLM`.

## Source correspondence

* `manuscript.tex` (`arXiv:2101.03727v2`):
  * Section 2 (lines 104–153): `L2Vec3`, `L2Mat3`,
    `DirichletH10Vec`, `SolenoidalSpace`, `solenoidalToL2CLM`, `solenoidalGradLI`,
    `l2ToSolenoidalDualCLM`, `stokesLinearOp`, `stokesLinearEquiv`.
  * Section 3.1 (lines 375–380, 480–485): `stokesInvOp`,
    `inner_stokesInvOp_eq`, `forall_inner_eq_iff_eq_stokesInvOp`,
    `stokesLinearEquiv_symm_l2ToSolenoidalDualCLM`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2101_03727

open TauCeti.PDE

/-! ### Section 1: 3D `L²`, Homogeneous Dirichlet `H¹₀`, and Solenoidal `V(Ω)` Spaces -/

/-- Three-dimensional `L²` vector field space `X = (L²(Ω))³` on an open set `Ω ⊆ ℝ³`. -/
abbrev L2Vec3 (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :=
  PiLp 2 (fun _ : Fin 3 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))

/-- Three-dimensional `L²` matrix field space `(L²(Ω))³ˣ³` on an open set `Ω ⊆ ℝ³`. -/
abbrev L2Mat3 (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :=
  PiLp 2 (fun _ : Fin 3 ↦ PiLp 2 (fun _ : Fin 3 ↦
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instNSOpsSobolevNormedAddCommGroup
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instNSOpsSobolevInnerProductSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instNSOpsSobolevNormedSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedAddCommGroup` shortcut on `L2Vec3 Ω`. -/
local instance instNSOpsL2Vec3NormedAddCommGroup
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedAddCommGroup (L2Vec3 Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `L2Vec3 Ω`. -/
local instance instNSOpsL2Vec3InnerProductSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : InnerProductSpace ℝ (L2Vec3 Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `L2Vec3 Ω`. -/
local instance instNSOpsL2Vec3NormedSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedSpace ℝ (L2Vec3 Ω) := inferInstance

/-- Local `NormedAddCommGroup` shortcut on `L2Mat3 Ω`. -/
local instance instNSOpsL2Mat3NormedAddCommGroup
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedAddCommGroup (L2Mat3 Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `L2Mat3 Ω`. -/
local instance instNSOpsL2Mat3InnerProductSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : InnerProductSpace ℝ (L2Mat3 Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `L2Mat3 Ω`. -/
local instance instNSOpsL2Mat3NormedSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedSpace ℝ (L2Mat3 Ω) := inferInstance

/-- Homogeneous Dirichlet Sobolev velocity space `(H¹₀(Ω))³` on `Ω ⊆ ℝ³`, equipped on bounded
open domains with the homogeneous gradient inner product `(u, v) = ∫_Ω ∇u · ∇v` and norm
`‖u‖ = ‖∇u‖_{L²(Ω)}`. -/
@[ext]
structure DirichletH10Vec (Ω : Opens (EuclideanSpace ℝ (Fin 3))) where
  /-- Underlying Sobolev velocity field in `SobolevH10Vec Ω = (W^{1,2}_0(Ω))³`. -/
  toSobolev : SobolevH10Vec Ω

section DirichletAlgebra

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}

/-- Zero element of `DirichletH10Vec Ω`. -/
instance : Zero (DirichletH10Vec Ω) := ⟨⟨0⟩⟩
/-- Addition on `DirichletH10Vec Ω`. -/
instance : Add (DirichletH10Vec Ω) := ⟨fun u v ↦ ⟨u.toSobolev + v.toSobolev⟩⟩
/-- Negation on `DirichletH10Vec Ω`. -/
instance : Neg (DirichletH10Vec Ω) := ⟨fun u ↦ ⟨-u.toSobolev⟩⟩
/-- Subtraction on `DirichletH10Vec Ω`. -/
instance : Sub (DirichletH10Vec Ω) := ⟨fun u v ↦ ⟨u.toSobolev - v.toSobolev⟩⟩
/-- Natural-number scalar action on `DirichletH10Vec Ω`. -/
instance : SMul ℕ (DirichletH10Vec Ω) := ⟨fun n u ↦ ⟨n • u.toSobolev⟩⟩
/-- Integer scalar action on `DirichletH10Vec Ω`. -/
instance : SMul ℤ (DirichletH10Vec Ω) := ⟨fun n u ↦ ⟨n • u.toSobolev⟩⟩
/-- Real scalar multiplication on `DirichletH10Vec Ω`. -/
instance : SMul ℝ (DirichletH10Vec Ω) := ⟨fun c u ↦ ⟨c • u.toSobolev⟩⟩

@[simp, grind =]
theorem DirichletH10Vec.toSobolev_zero : (0 : DirichletH10Vec Ω).toSobolev = 0 := by rfl

@[simp, grind =]
theorem DirichletH10Vec.toSobolev_add (u v : DirichletH10Vec Ω) :
    (u + v).toSobolev = u.toSobolev + v.toSobolev := by rfl

@[simp, grind =]
theorem DirichletH10Vec.toSobolev_neg (u : DirichletH10Vec Ω) :
    (-u).toSobolev = -u.toSobolev := by rfl

@[simp, grind =]
theorem DirichletH10Vec.toSobolev_sub (u v : DirichletH10Vec Ω) :
    (u - v).toSobolev = u.toSobolev - v.toSobolev := by rfl

@[simp, grind =]
theorem DirichletH10Vec.toSobolev_smul (c : ℝ) (u : DirichletH10Vec Ω) :
    (c • u).toSobolev = c • u.toSobolev := by rfl

/-- Injectivity of `DirichletH10Vec.toSobolev`. -/
theorem DirichletH10Vec.toSobolev_injective :
    Function.Injective (DirichletH10Vec.toSobolev (Ω := Ω)) :=
  fun _ _ ↦ DirichletH10Vec.ext

/-- Additive commutative group structure on `DirichletH10Vec Ω`. -/
instance instAddCommGroupDirichletH10Vec : AddCommGroup (DirichletH10Vec Ω) :=
  fast_instance% DirichletH10Vec.toSobolev_injective.addCommGroup _
    DirichletH10Vec.toSobolev_zero DirichletH10Vec.toSobolev_add
    DirichletH10Vec.toSobolev_neg DirichletH10Vec.toSobolev_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `DirichletH10Vec Ω`. -/
instance instModuleDirichletH10Vec : Module ℝ (DirichletH10Vec Ω) :=
  fast_instance% DirichletH10Vec.toSobolev_injective.module ℝ
    { toFun := DirichletH10Vec.toSobolev
      map_zero' := DirichletH10Vec.toSobolev_zero
      map_add' := DirichletH10Vec.toSobolev_add }
    DirichletH10Vec.toSobolev_smul

/-- Linear map projection `DirichletH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω`. -/
def DirichletH10Vec.toSobolevₗ : DirichletH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω where
  toFun := DirichletH10Vec.toSobolev
  map_add' := DirichletH10Vec.toSobolev_add
  map_smul' := DirichletH10Vec.toSobolev_smul

end DirichletAlgebra

section DirichletHilbert

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Inner-product core on `DirichletH10Vec Ω` induced by `velocityGradForm Ω` on bounded
`Ω ⊆ ℝ³`. -/
@[instance_reducible]
def DirichletH10Vec.innerCore : InnerProductSpace.Core ℝ (DirichletH10Vec Ω) :=
  ((isInnerProductForm_velocityGradForm hΩ.out).compl₁₂
    (f := DirichletH10Vec.toSobolevₗ (Ω := Ω)) DirichletH10Vec.toSobolev_injective).toCore

/-- Homogeneous gradient norm structure on `DirichletH10Vec Ω` for bounded `Ω ⊆ ℝ³`. -/
instance instNormedAddCommGroupDirichletH10Vec : NormedAddCommGroup (DirichletH10Vec Ω) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := DirichletH10Vec.innerCore)

/-- Homogeneous gradient inner-product space structure on `DirichletH10Vec Ω` for bounded
`Ω ⊆ ℝ³`. -/
instance instInnerProductSpaceDirichletH10Vec : InnerProductSpace ℝ (DirichletH10Vec Ω) :=
  InnerProductSpace.ofCore DirichletH10Vec.innerCore.toCore

/-- The inner product on `DirichletH10Vec Ω` is the `L²` inner product of weak Jacobian
gradients. -/
@[simp, grind =]
theorem DirichletH10Vec.inner_eq (u v : DirichletH10Vec Ω) :
    ⟪u, v⟫_ℝ = ⟪sobolevH10VecGradL u.toSobolev, sobolevH10VecGradL v.toSobolev⟫_ℝ :=
  velocityGradForm_apply u.toSobolev v.toSobolev

/-- The norm on `DirichletH10Vec Ω` equals the `L²` Frobenius norm of the weak Jacobian
gradient. -/
@[simp, grind =]
theorem DirichletH10Vec.norm_eq (u : DirichletH10Vec Ω) :
    ‖u‖ = ‖sobolevH10VecGradL u.toSobolev‖ :=
  formNorm_velocityGradForm_eq u.toSobolev

/-- Bi-Lipschitz continuous linear equivalence `DirichletH10Vec Ω ≃L[ℝ] SobolevH10Vec Ω` induced
by the Dirichlet Poincaré inequality on a bounded open set `Ω ⊆ ℝ³`. -/
def toSobolevH10VecCLE : DirichletH10Vec Ω ≃L[ℝ] SobolevH10Vec Ω :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      (DirichletH10Vec.toSobolevₗ (Ω := Ω))
      (exists_mul_norm_le_formNorm_velocityGradForm hΩ.out).choose⁻¹
      fun u ↦ by
        obtain ⟨hc, hle⟩ := (exists_mul_norm_le_formNorm_velocityGradForm hΩ.out).choose_spec
        have hu := hle u.toSobolev
        rw [formNorm_velocityGradForm_eq, ← DirichletH10Vec.norm_eq] at hu
        exact (le_inv_mul_iff₀ hc).mpr hu)
    (LinearMap.mkContinuous
      { toFun := fun w : SobolevH10Vec Ω ↦ (⟨w⟩ : DirichletH10Vec Ω)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun w ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, DirichletH10Vec.norm_eq]
        exact norm_sobolevH10VecGradL_le w)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)

/-- Unfolding formula for `toSobolevH10VecCLE` on elements. -/
theorem toSobolevH10VecCLE_def (u : DirichletH10Vec Ω) :
    toSobolevH10VecCLE u = u.toSobolev := by rfl

@[simp, grind =]
theorem toSobolevH10VecCLE_apply (u : DirichletH10Vec Ω) :
    toSobolevH10VecCLE u = u.toSobolev := by rfl

@[simp, grind =]
theorem toSobolevH10VecCLE_symm_apply (w : SobolevH10Vec Ω) :
    (toSobolevH10VecCLE (Ω := Ω)).symm w = ⟨w⟩ := by rfl

/-- Completeness of `DirichletH10Vec Ω` under the homogeneous gradient norm on bounded `Ω ⊆ ℝ³`. -/
instance instCompleteSpaceDirichletH10Vec : CompleteSpace (DirichletH10Vec Ω) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : CauchySeq (fun n ↦ (toSobolevH10VecCLE (Ω := Ω)) (u n)) :=
    (toSobolevH10VecCLE (Ω := Ω)).toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨(toSobolevH10VecCLE (Ω := Ω)).symm w, ?_⟩
  have hcomp := ((toSobolevH10VecCLE (Ω := Ω)).symm.continuous.tendsto w).comp hw
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hcomp

/-- Continuous linear `L²`-value embedding `(H¹₀(Ω))³ → (L²(Ω))³`. -/
def dirichletValueCLM : DirichletH10Vec Ω →L[ℝ] L2Vec3 Ω :=
  sobolevH10VecValueL.comp (toSobolevH10VecCLE (Ω := Ω)).toContinuousLinearMap

/-- Unfolding formula for `dirichletValueCLM`. -/
theorem dirichletValueCLM_def :
    dirichletValueCLM (Ω := Ω) =
      sobolevH10VecValueL.comp (toSobolevH10VecCLE (Ω := Ω)).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem dirichletValueCLM_apply (u : DirichletH10Vec Ω) :
    dirichletValueCLM u = sobolevH10VecValueL u.toSobolev := by rfl

/-- Rellich--Kondrachov compactness of `dirichletValueCLM : DirichletH10Vec Ω →L[ℝ] L2Vec3 Ω`. -/
theorem isCompactOperator_dirichletValueCLM :
    IsCompactOperator (dirichletValueCLM (Ω := Ω)) :=
  (isCompactOperator_sobolevH10VecValueL hΩ.out).comp_clm
    (toSobolevH10VecCLE (Ω := Ω)).toContinuousLinearMap

/-- Linear isometric weak-gradient embedding `DirichletH10Vec Ω →ₗᵢ[ℝ] L2Mat3 Ω`. -/
def dirichletGradLI : DirichletH10Vec Ω →ₗᵢ[ℝ] L2Mat3 Ω where
  toFun u := sobolevH10VecGradL u.toSobolev
  map_add' u v := (sobolevH10VecGradL (Ω := Ω)).map_add u.toSobolev v.toSobolev
  map_smul' c u := (sobolevH10VecGradL (Ω := Ω)).map_smul c u.toSobolev
  norm_map' u := (DirichletH10Vec.norm_eq u).symm

/-- Unfolding formula for `dirichletGradLI` on elements. -/
theorem dirichletGradLI_def (u : DirichletH10Vec Ω) :
    dirichletGradLI u = sobolevH10VecGradL u.toSobolev := by rfl

@[simp, grind =]
theorem dirichletGradLI_apply (u : DirichletH10Vec Ω) :
    dirichletGradLI u = sobolevH10VecGradL u.toSobolev := by rfl

/-- Continuous linear weak divergence operator `div : DirichletH10Vec Ω →L[ℝ] L²(Ω)`. -/
def dirichletDivCLM :
    DirichletH10Vec Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
  sobolevDivH10L.comp (toSobolevH10VecCLE (Ω := Ω)).toContinuousLinearMap

/-- Unfolding formula for `dirichletDivCLM`. -/
theorem dirichletDivCLM_def :
    dirichletDivCLM (Ω := Ω) =
      sobolevDivH10L.comp (toSobolevH10VecCLE (Ω := Ω)).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem dirichletDivCLM_apply (u : DirichletH10Vec Ω) :
    dirichletDivCLM u = sobolevDivH10L u.toSobolev := by rfl

/-- Solenoidal (divergence-free) homogeneous Dirichlet velocity subspace
`V(Ω) = {v ∈ (H¹₀(Ω))³ | div v = 0}`, carrying the restricted gradient inner product and norm. -/
def SolenoidalSpace (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    [Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))] :
    Submodule ℝ (DirichletH10Vec Ω) :=
  LinearMap.ker (dirichletDivCLM (Ω := Ω)).toLinearMap

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instNSOpsSolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instNSOpsSolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instNSOpsSolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

/-- Unfolding formula for `SolenoidalSpace`. -/
theorem solenoidalSpace_def :
    SolenoidalSpace Ω = LinearMap.ker (dirichletDivCLM (Ω := Ω)).toLinearMap := by rfl

@[simp, grind =]
theorem mem_solenoidalSpace_iff (u : DirichletH10Vec Ω) :
    u ∈ SolenoidalSpace Ω ↔ sobolevDivH10L u.toSobolev = 0 := by rfl

/-- Membership in `SolenoidalSpace Ω` is equivalent to membership of `u.toSobolev` in
`solenoidalH10Submodule Ω`. -/
theorem mem_solenoidalSpace_iff_mem_solenoidalH10Submodule (u : DirichletH10Vec Ω) :
    u ∈ SolenoidalSpace Ω ↔ u.toSobolev ∈ solenoidalH10Submodule Ω := by
  rw [mem_solenoidalSpace_iff, mem_solenoidalH10Submodule_iff]

/-- `SolenoidalSpace Ω` is a closed linear subspace of `DirichletH10Vec Ω`. -/
theorem isClosed_solenoidalSpace :
    IsClosed (SolenoidalSpace Ω : Set (DirichletH10Vec Ω)) := by
  rw [show (SolenoidalSpace Ω : Set (DirichletH10Vec Ω)) = (dirichletDivCLM (Ω := Ω)) ⁻¹' {0} by
    ext u; simp [mem_solenoidalSpace_iff]]
  exact isClosed_singleton.preimage (dirichletDivCLM (Ω := Ω)).continuous

/-- `SolenoidalSpace Ω` is a complete real Hilbert space under the gradient inner product. -/
instance instCompleteSpaceSolenoidalSpace : CompleteSpace (SolenoidalSpace Ω) :=
  isClosed_solenoidalSpace.completeSpace_coe

/-- On any nonempty bounded open set `Ω ⊆ ℝ³`, `SolenoidalSpace Ω` contains a nonzero
divergence-free velocity field. -/
theorem nontrivial_solenoidalSpace (hneb : (Ω : Set (EuclideanSpace ℝ (Fin 3))).Nonempty) :
    Nontrivial (SolenoidalSpace Ω) := by
  obtain ⟨u, hu0, hu_mem⟩ := exists_ne_zero_mem_solenoidalH10Submodule (by decide : 2 ≤ 3) hneb
  refine ⟨⟨⟨⟨u⟩, (mem_solenoidalSpace_iff_mem_solenoidalH10Submodule ⟨u⟩).mpr hu_mem⟩, 0,
    fun h ↦ hu0 ?_⟩⟩
  simpa using congrArg (fun v : SolenoidalSpace Ω ↦ v.1.toSobolev) h

/-- Continuous linear `L²`-embedding `V(Ω) →L[ℝ] (L²(Ω))³`. -/
def solenoidalToL2CLM : SolenoidalSpace Ω →L[ℝ] L2Vec3 Ω :=
  (dirichletValueCLM (Ω := Ω)).comp (SolenoidalSpace Ω).subtypeL

/-- Unfolding formula for `solenoidalToL2CLM`. -/
theorem solenoidalToL2CLM_def :
    solenoidalToL2CLM (Ω := Ω) =
      (dirichletValueCLM (Ω := Ω)).comp (SolenoidalSpace Ω).subtypeL := by rfl

@[simp, grind =]
theorem solenoidalToL2CLM_apply (v : SolenoidalSpace Ω) :
    solenoidalToL2CLM v = sobolevH10VecValueL v.1.toSobolev := by rfl

/-- Compactness of the canonical embedding `solenoidalToL2CLM : V(Ω) →L[ℝ] (L²(Ω))³`. -/
theorem isCompactOperator_solenoidalToL2CLM :
    IsCompactOperator (solenoidalToL2CLM (Ω := Ω)) :=
  (isCompactOperator_dirichletValueCLM (Ω := Ω)).comp_clm (SolenoidalSpace Ω).subtypeL

/-- Linear isometric weak Jacobian gradient `V(Ω) →ₗᵢ[ℝ] (L²(Ω))³ˣ³`. -/
def solenoidalGradLI : SolenoidalSpace Ω →ₗᵢ[ℝ] L2Mat3 Ω :=
  (dirichletGradLI (Ω := Ω)).comp (SolenoidalSpace Ω).subtypeₗᵢ

/-- Unfolding formula for `solenoidalGradLI`. -/
theorem solenoidalGradLI_def :
    solenoidalGradLI (Ω := Ω) =
      (dirichletGradLI (Ω := Ω)).comp (SolenoidalSpace Ω).subtypeₗᵢ := by rfl

@[simp, grind =]
theorem solenoidalGradLI_apply (v : SolenoidalSpace Ω) :
    solenoidalGradLI v = sobolevH10VecGradL v.1.toSobolev := by rfl

/-- Canonical continuous linear map `(L²(Ω))³ →L[ℝ] V(Ω)*` sending a body force `f ∈ (L²(Ω))³` to
the functional `v ↦ (f, v)_{L²(Ω)}`. -/
def l2ToSolenoidalDualCLM : L2Vec3 Ω →L[ℝ] StrongDual ℝ (SolenoidalSpace Ω) :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun v ↦ ⟪f, solenoidalToL2CLM v⟫_ℝ
          map_add' := fun u v ↦ by rw [map_add, inner_add_right]
          map_smul' := fun c v ↦ by rw [map_smul, inner_smul_right]; rfl }
      map_add' := fun f g ↦ LinearMap.ext fun v ↦ inner_add_left f g (solenoidalToL2CLM v)
      map_smul' := fun c f ↦ LinearMap.ext fun v ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [LinearMap.smul_apply, smul_eq_mul, real_inner_smul_left]; rfl }
    ‖solenoidalToL2CLM (Ω := Ω)‖
    fun f v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs]
      calc |⟪f, solenoidalToL2CLM v⟫_ℝ|
          ≤ ‖f‖ * ‖solenoidalToL2CLM v‖ := abs_real_inner_le_norm f (solenoidalToL2CLM v)
        _ ≤ ‖f‖ * (‖solenoidalToL2CLM (Ω := Ω)‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((solenoidalToL2CLM (Ω := Ω)).le_opNorm v) (norm_nonneg f)
        _ = ‖solenoidalToL2CLM (Ω := Ω)‖ * ‖f‖ * ‖v‖ := by ring

/-- Pointwise evaluation formula unfolding `l2ToSolenoidalDualCLM`. -/
theorem l2ToSolenoidalDualCLM_def (f : L2Vec3 Ω) (v : SolenoidalSpace Ω) :
    l2ToSolenoidalDualCLM f v = ⟪f, solenoidalToL2CLM v⟫_ℝ := by rfl

@[simp, grind =]
theorem l2ToSolenoidalDualCLM_apply (f : L2Vec3 Ω) (v : SolenoidalSpace Ω) :
    l2ToSolenoidalDualCLM f v = ⟪f, solenoidalToL2CLM v⟫_ℝ := by rfl

/-! ### Section 2: Linear Stokes Operators `𝒜` and `Δ_s⁻¹` -/

/-- Linear Stokes operator `𝒜 : V(Ω) →L[ℝ] V(Ω)*` defined by `⟨𝒜[u], v⟩ = ε (∇u, ∇v)`. -/
def stokesLinearOp (ε : ℝ) : SolenoidalSpace Ω →L[ℝ] StrongDual ℝ (SolenoidalSpace Ω) :=
  ε • (InnerProductSpace.toDual ℝ (SolenoidalSpace Ω)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Unfolding formula for `stokesLinearOp`. -/
theorem stokesLinearOp_def (ε : ℝ) :
    stokesLinearOp (Ω := Ω) ε =
      ε • (InnerProductSpace.toDual ℝ
        (SolenoidalSpace Ω)).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem stokesLinearOp_apply (ε : ℝ) (u v : SolenoidalSpace Ω) :
    stokesLinearOp ε u v = ε * ⟪u, v⟫_ℝ := by
  simp [stokesLinearOp_def]

/-- Continuous linear equivalence `𝒜 : V(Ω) ≃L[ℝ] V(Ω)*` when `ε ≠ 0`. -/
def stokesLinearEquiv {ε : ℝ} (hε : ε ≠ 0) :
    SolenoidalSpace Ω ≃L[ℝ] StrongDual ℝ (SolenoidalSpace Ω) :=
  ContinuousLinearEquiv.equivOfInverse
    (stokesLinearOp (Ω := Ω) ε)
    (ε⁻¹ • (InnerProductSpace.toDual ℝ
      (SolenoidalSpace Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (fun u ↦ by
      rw [stokesLinearOp_def, smul_apply, smul_apply]
      change ε⁻¹ • (InnerProductSpace.toDual ℝ (SolenoidalSpace Ω)).symm
        (ε • InnerProductSpace.toDual ℝ (SolenoidalSpace Ω) u) = u
      rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hε, one_smul])
    (fun ℓ ↦ by
      rw [stokesLinearOp_def, smul_apply, smul_apply]
      change ε • InnerProductSpace.toDual ℝ (SolenoidalSpace Ω)
        (ε⁻¹ • (InnerProductSpace.toDual ℝ (SolenoidalSpace Ω)).symm ℓ) = ℓ
      rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hε, one_smul])

/-- Unfolding formula for `stokesLinearEquiv` on elements. -/
theorem stokesLinearEquiv_def {ε : ℝ} (hε : ε ≠ 0) (u : SolenoidalSpace Ω) :
    stokesLinearEquiv hε u = stokesLinearOp ε u := by rfl

@[simp, grind =]
theorem stokesLinearEquiv_apply {ε : ℝ} (hε : ε ≠ 0) (u : SolenoidalSpace Ω) :
    stokesLinearEquiv hε u = stokesLinearOp ε u := by rfl

/-- Explicit inverse formula `(stokesLinearEquiv hε).symm ℓ = ε⁻¹ • Riesz⁻¹(ℓ)`. -/
theorem stokesLinearEquiv_symm_apply {ε : ℝ} (hε : ε ≠ 0)
    (ℓ : StrongDual ℝ (SolenoidalSpace Ω)) :
    (stokesLinearEquiv hε).symm ℓ =
      ε⁻¹ • (InnerProductSpace.toDual ℝ (SolenoidalSpace Ω)).symm ℓ := by rfl

private theorem norm_stokesLinearEquiv_symm_apply {ε : ℝ} (hε : ε ≠ 0)
    (ℓ : StrongDual ℝ (SolenoidalSpace Ω)) :
    ‖(stokesLinearEquiv hε).symm ℓ‖ = |ε|⁻¹ * ‖ℓ‖ := by
  rw [stokesLinearEquiv_symm_apply, norm_smul, Real.norm_eq_abs, abs_inv,
    LinearIsometryEquiv.norm_map]

/-- Operator norm bound `‖𝒜⁻¹‖_{V(Ω)* → V(Ω)} ≤ |ε|⁻¹` for `ε ≠ 0`. -/
theorem norm_stokesLinearEquiv_symm_le {ε : ℝ} (hε : ε ≠ 0) :
    ‖(stokesLinearEquiv (Ω := Ω) hε).symm.toContinuousLinearMap‖ ≤ |ε|⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (abs_nonneg ε)) fun ℓ ↦
    (norm_stokesLinearEquiv_symm_apply (Ω := Ω) hε ℓ).le

/-- Exact operator norm `‖𝒜⁻¹‖_{V(Ω)* → V(Ω)} = |ε|⁻¹` when `V(Ω)` is nontrivial and `ε ≠ 0`. -/
theorem norm_stokesLinearEquiv_symm_eq {ε : ℝ} (hε : ε ≠ 0)
    (hV : Nontrivial (SolenoidalSpace Ω)) :
    ‖(stokesLinearEquiv (Ω := Ω) hε).symm.toContinuousLinearMap‖ = |ε|⁻¹ := by
  refine le_antisymm (norm_stokesLinearEquiv_symm_le hε) ?_
  obtain ⟨u, hu⟩ := exists_ne (0 : SolenoidalSpace Ω)
  let ℓ : StrongDual ℝ (SolenoidalSpace Ω) := InnerProductSpace.toDual ℝ (SolenoidalSpace Ω) u
  have hℓ_pos : 0 < ‖ℓ‖ := by
    rw [LinearIsometryEquiv.norm_map]; exact norm_pos_iff.mpr hu
  have hle : |ε|⁻¹ * ‖ℓ‖ ≤
      ‖(stokesLinearEquiv (Ω := Ω) hε).symm.toContinuousLinearMap‖ * ‖ℓ‖ := by
    rw [← norm_stokesLinearEquiv_symm_apply hε ℓ]
    exact (stokesLinearEquiv (Ω := Ω) hε).symm.toContinuousLinearMap.le_opNorm ℓ
  exact le_of_mul_le_mul_right hle hℓ_pos

/-- Unit-viscosity Stokes inverse operator `Δ_s⁻¹ : (L²(Ω))³ →L[ℝ] V(Ω)`, mapping each body force
`f ∈ (L²(Ω))³` to the unique solution `u ∈ V(Ω)` of `(∇u, ∇v) = (f, v)` for all `v ∈ V(Ω)`. -/
def stokesInvOp (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    [Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))] :
    L2Vec3 Ω →L[ℝ] SolenoidalSpace Ω :=
  (InnerProductSpace.toDual ℝ
    (SolenoidalSpace Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (l2ToSolenoidalDualCLM (Ω := Ω))

/-- Unfolding formula for `stokesInvOp`. -/
theorem stokesInvOp_def (f : L2Vec3 Ω) :
    stokesInvOp Ω f =
      (InnerProductSpace.toDual ℝ (SolenoidalSpace Ω)).symm (l2ToSolenoidalDualCLM f) := by rfl

/-- Variational identity `(∇(Δ_s⁻¹ f), ∇v) = (f, v)` for all `v ∈ V(Ω)`. -/
theorem inner_stokesInvOp_eq (f : L2Vec3 Ω) (v : SolenoidalSpace Ω) :
    ⟪stokesInvOp Ω f, v⟫_ℝ = ⟪f, solenoidalToL2CLM v⟫_ℝ := by
  rw [stokesInvOp_def, InnerProductSpace.toDual_symm_apply, l2ToSolenoidalDualCLM_apply]

/-- Uniqueness characterization of `stokesInvOp`: `u ∈ V(Ω)` satisfies `(∇u, ∇v) = (f, v)` for
all `v ∈ V(Ω)` if and only if `u = Δ_s⁻¹ f`. -/
theorem forall_inner_eq_iff_eq_stokesInvOp (f : L2Vec3 Ω) (u : SolenoidalSpace Ω) :
    (∀ v : SolenoidalSpace Ω, ⟪u, v⟫_ℝ = ⟪f, solenoidalToL2CLM v⟫_ℝ) ↔
      u = stokesInvOp Ω f := by
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ inner_stokesInvOp_eq f⟩
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
    (by rw [inner_sub_left (𝕜 := ℝ), hu (u - stokesInvOp Ω f), inner_stokesInvOp_eq, sub_self]))

/-- Relation between the viscosity-`ε` Stokes inverse and `stokesInvOp`:
`𝒜⁻¹(f) = ε⁻¹ • Δ_s⁻¹ f`. -/
@[simp, grind =]
theorem stokesLinearEquiv_symm_l2ToSolenoidalDualCLM {ε : ℝ} (hε : ε ≠ 0) (f : L2Vec3 Ω) :
    (stokesLinearEquiv (Ω := Ω) hε).symm (l2ToSolenoidalDualCLM f) =
      ε⁻¹ • stokesInvOp Ω f := by rfl

end DirichletHilbert

end Papers.arxiv_2101_03727
