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
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2111_06975.Benchmarks
public import Papers.arxiv_2111_06975.GFDShapeFunctions
public import Papers.arxiv_2111_06975.MonodomainModel

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Fragile Points Method Weak Form, Flux Corrections, and Support Penalty

Formalizes Section 2.3 of Mountris, Dong, Guan, Atluri, and Pueyo (*Meshfree implementation of the
cardiac monodomain model through the Fragile Points Method*, `arXiv:2111.06975v2`,
`main.tex` lines 205–254) under standard Lean axioms.

## Main declarations

- **Polyhedral Galerkin weak form and exact quadrature (`eq:galerkin_monodomain`)**:
  `setIntegral_openPolyhedron_mul_spatialDiv_add_inner_gradient`,
  `setIntegral_openPolyhedron_galerkin_monodomain`, `setIntegral_fpmTrialFun_stiffness_eq`,
  `setIntegral_fpmTrialFun_stiffness_eq_dotProduct`, and `fpmCapacityOnePointApprox`.
- **Discontinuous Galerkin trace operators and consistent bilinear form (`eq:jump_avg_operators`,
  `eq:fpm_galerkin_sums`, `eq:fpm_consistent`)**: `FPMFaceTrace`, `fpmJump`, `fpmAvg`,
  `dg_flux_pairing_identity`, `dg_flux_pairing_eq_fpmJump_fpmAvg`, `FPMSubdomain`,
  `FPMPartition`, `fpmBulkForm`, `fpmFluxForm`, `fpmJumpForm`, `fpmBilinear`, `fpmBilinear_symm`,
  `fpm_galerkin_sums_eq`, `fpmNeumannBdySum_eq_zero`, `fpmBilinear_consistent`,
  `fpmBilinear_consistent_of_global`, `fpmBilinear_coercive`, and `fpmBilinear_continuous`.
- **Support-domain interior penalty parameter (`eq:eta`)**: `fpmSupportPenalty`,
  `fpmSupportPenalty_pos`, `fpmSupportPenalty_pos_of_posDef`, `fpmSupportPenalty_bounds_inf_sup`,
  `fpmSupportPenalty_eq_mul_of_const`, and `fpmSupportPenalty_fiberDiffusion_of_norm_eq_one`.

## Source correspondence

- `main.tex` (Section 2.3):
  - Eq. `eq:galerkin_monodomain`: `setIntegral_openPolyhedron_mul_spatialDiv_add_inner_gradient`,
    `setIntegral_openPolyhedron_galerkin_monodomain`, `setIntegral_fpmTrialFun_stiffness_eq`.
  - Eq. `eq:jump_avg_operators`: `FPMFaceTrace`, `fpmJump`, `fpmAvg`.
  - Eq. `eq:fpm_galerkin_sums`: `dg_flux_pairing_identity`, `fpm_galerkin_sums_eq`.
  - Eq. `eq:fpm_consistent`: `fpmBilinear`, `fpmBilinear_symm`, `fpmNeumannBdySum_eq_zero`,
    `fpmBilinear_consistent`, `fpmBilinear_coercive`, `fpmBilinear_continuous`.
  - Eq. `eq:eta`: `fpmSupportPenalty`, `fpmSupportPenalty_pos`,
    `fpmSupportPenalty_bounds_inf_sup`.

## Formalization Notes

None for Section 2.3. See `Papers/arxiv_2111_06975/FPMCoercivityErratum.lean` and
`README.md#formalization-notes` for Section 2.4 (`main.tex` line 276).
-/

@[expose] public section

noncomputable section

open Bornology InnerProductSpace Matrix MeasureTheory Metric Module Set TauCeti
open NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_06975

/-! ## 1. Polyhedral Weak Form, Gauss–Green Identity, and Exact Quadrature -/

section PolyhedralWeakForm

variable {d : ℕ}

private lemma continuous_gradient_of_contDiff {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) : Continuous (gradient u) := by
  have heq : gradient u =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv ∘
        fderiv ℝ u := by ext x; rfl
  rw [heq]; exact ContinuousLinearEquiv.continuous _ |>.comp (hu.continuous_fderiv one_ne_zero)

private lemma continuous_spatialDiv_of_contDiff
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (spatialDiv Φ) := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have heq : spatialDiv Φ = fun x ↦ ∑ m, ⟪b m, fderiv ℝ Φ x (b m)⟫_ℝ := by
    ext x; exact LinearMap.trace_eq_sum_inner _ b
  rw [heq]; have := hΦ.continuous_fderiv one_ne_zero; fun_prop

private lemma integrableOn_of_continuous_isBounded {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsBounded s) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    IntegrableOn g s :=
  (hg.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

/-- Polyhedral integration-by-parts (Gauss–Green) identity on a bounded open convex polyhedron
`openPolyhedron ν c`: `∫_E v div Φ + ∫_E ⟪∇v, Φ⟫ = ∑_f ∫_{∂E_f} v ⟪ν_f, Φ⟫ dH^{d-1}`. -/
theorem setIntegral_openPolyhedron_mul_spatialDiv_add_inner_gradient {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 1 v)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    (∫ x in openPolyhedron ν c, v x * spatialDiv Φ x) +
        (∫ x in openPolyhedron ν c, ⟪gradient v x, Φ x⟫_ℝ) =
      ∑ f : ι, ∫ x in polyhedronFacet ν c f, v x * ⟪ν f, Φ x⟫_ℝ
        ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  have hgg := setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd (hv.smul hΦ)
  have hint1 : IntegrableOn (fun x ↦ v x * spatialDiv Φ x) (openPolyhedron ν c) :=
    integrableOn_of_continuous_isBounded hbdd
      (hv.continuous.mul (continuous_spatialDiv_of_contDiff hΦ))
  have hint2 : IntegrableOn (fun x ↦ ⟪gradient v x, Φ x⟫_ℝ) (openPolyhedron ν c) :=
    integrableOn_of_continuous_isBounded hbdd
      ((continuous_gradient_of_contDiff hv).inner hΦ.continuous)
  have hlhs : ∫ x in openPolyhedron ν c,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (v • Φ) x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (∫ x in openPolyhedron ν c, v x * spatialDiv Φ x) +
        ∫ x in openPolyhedron ν c, ⟪gradient v x, Φ x⟫_ℝ := by
    rw [← integral_add hint1 hint2]
    exact setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x _ ↦
      spatialDiv_smul (hv.differentiable one_ne_zero x) (hΦ.differentiable one_ne_zero x)
  have hrhs : ∀ f : ι,
      ∫ x in polyhedronFacet ν c f, ⟪(v • Φ) x, ν f⟫_ℝ
          ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        ∫ x in polyhedronFacet ν c f, v x * ⟪ν f, Φ x⟫_ℝ
          ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun f ↦
    setIntegral_congr_fun (measurableSet_polyhedronFacet ν c f) fun x _ ↦ by
      change ⟪v x • Φ x, ν f⟫_ℝ = _; rw [real_inner_comm, real_inner_smul_right]
  rw [← hlhs, hgg]; exact Finset.sum_congr rfl fun f _ ↦ hrhs f

/-- Local Galerkin weak form of the pure-diffusion monodomain equation on a polyhedral subdomain
`E` (`eq:galerkin_monodomain`). -/
theorem setIntegral_openPolyhedron_galerkin_monodomain {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    {V_h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 1 v) {t : ℝ} (hFlux : ContDiff ℝ 1 (monodomainFlux D V_h t))
    (hpde : ∀ x ∈ openPolyhedron ν c,
      deriv (fun s ↦ V_h s x) t = spatialDiv (monodomainFlux D V_h t) x) :
    (∫ x in openPolyhedron ν c, v x * deriv (fun s ↦ V_h s x) t) +
        (∫ x in openPolyhedron ν c, ⟪gradient v x, monodomainFlux D V_h t x⟫_ℝ) =
      ∑ f : ι, ∫ x in polyhedronFacet ν c f, v x * ⟪ν f, monodomainFlux D V_h t x⟫_ℝ
        ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  have hcongr : ∫ x in openPolyhedron ν c, v x * deriv (fun s ↦ V_h s x) t =
      ∫ x in openPolyhedron ν c, v x * spatialDiv (monodomainFlux D V_h t) x :=
    setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ by rw [hpde x hx]
  rw [hcongr]
  exact setIntegral_openPolyhedron_mul_spatialDiv_add_inner_gradient hν hdist c hbdd hv hFlux

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) :
    ⟪WithLp.toLp 2 u, D.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ = u ⬝ᵥ (D *ᵥ v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]

/-- Exact one-point volume quadrature for the local FPM stiffness integral with piecewise-linear
trial and test functions (`∇V_h = B V_E` is constant on `E`). -/
theorem setIntegral_fpmTrialFun_stiffness_eq {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin d) (Fin d) ℝ) (W_E V_E : Fin (m + 1) → ℝ) :
    ∫ x in E, ⟪gradient (fpmTrialFun x₀ xSupp W_E) x,
        D.toEuclideanLin (gradient (fpmTrialFun x₀ xSupp V_E) x)⟫_ℝ =
      volume.real E *
        ⟪WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ W_E),
          D.toEuclideanLin (WithLp.toLp 2 (gfdGradMatrix x₀ xSupp *ᵥ V_E))⟫_ℝ := by
  simp_rw [gradient_fpmTrialFun]; rw [setIntegral_const, smul_eq_mul]

/-- Matrix quadratic-form identity `volume.real E * (W_E ⬝ᵥ ((Bᵀ D B) *ᵥ V_E))` for the local FPM
stiffness integral. -/
theorem setIntegral_fpmTrialFun_stiffness_eq_dotProduct {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) (D : Matrix (Fin d) (Fin d) ℝ)
    (W_E V_E : Fin (m + 1) → ℝ) :
    ∫ x in E, ⟪gradient (fpmTrialFun x₀ xSupp W_E) x,
        D.toEuclideanLin (gradient (fpmTrialFun x₀ xSupp V_E) x)⟫_ℝ =
      volume.real E *
        (W_E ⬝ᵥ (((gfdGradMatrix x₀ xSupp)ᵀ * D * gfdGradMatrix x₀ xSupp) *ᵥ V_E)) := by
  rw [setIntegral_fpmTrialFun_stiffness_eq, inner_toEuclideanLin_eq_dotProduct_mulVec]
  congr 1
  calc (gfdGradMatrix x₀ xSupp *ᵥ W_E) ⬝ᵥ (D *ᵥ (gfdGradMatrix x₀ xSupp *ᵥ V_E))
      = (gfdGradMatrix x₀ xSupp *ᵥ W_E) ⬝ᵥ ((D * gfdGradMatrix x₀ xSupp) *ᵥ V_E) := by
        rw [Matrix.mulVec_mulVec]
    _ = ((W_E ᵥ* (gfdGradMatrix x₀ xSupp)ᵀ) ᵥ* (D * gfdGradMatrix x₀ xSupp)) ⬝ᵥ V_E := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose]
    _ = W_E ⬝ᵥ (((gfdGradMatrix x₀ xSupp)ᵀ * D * gfdGradMatrix x₀ xSupp) *ᵥ V_E) := by
        rw [Matrix.vecMul_vecMul, Matrix.mul_assoc, ← Matrix.dotProduct_mulVec]

/-- One-point center quadrature approximation `|E| N(x₀)ᵀ N(x₀)` for the local capacity matrix
(note: rank-1 lumped approximation, distinct from the exact quadratic integral `C_E`). -/
def fpmCapacityOnePointApprox {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  volume.real E • Matrix.vecMulVec (fpmShapeRow x₀ xSupp x₀) (fpmShapeRow x₀ xSupp x₀)

/-- Definitional unfolding of `fpmCapacityOnePointApprox`. -/
theorem fpmCapacityOnePointApprox_def {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d)) :
    fpmCapacityOnePointApprox E x₀ xSupp =
      volume.real E • Matrix.vecMulVec (fpmShapeRow x₀ xSupp x₀) (fpmShapeRow x₀ xSupp x₀) := rfl

/-- Entrywise Kronecker-delta evaluation of `fpmCapacityOnePointApprox`. -/
@[simp, grind =]
theorem fpmCapacityOnePointApprox_apply {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSupp : Fin m → EuclideanSpace ℝ (Fin d))
    (i j : Fin (m + 1)) :
    fpmCapacityOnePointApprox E x₀ xSupp i j = if i = 0 ∧ j = 0 then volume.real E else 0 := by
  rw [fpmCapacityOnePointApprox_def, Matrix.smul_apply, Matrix.vecMulVec_apply, fpmShapeRow_self,
    smul_eq_mul]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

end PolyhedralWeakForm

/-! ## 2. Jump/Average Operators, DG Pairing, and Consistent FPM Bilinear Form -/

section JumpAvgAndBilinear

/-- Trace values of a piecewise function along an internal facet (`internal w₁ w₂`) or an
exterior boundary facet (`boundary w`), corresponding to `eq:jump_avg_operators`. -/
inductive FPMFaceTrace (α : Type*)
  | internal (left right : α)
  | boundary (val : α)
  deriving DecidableEq

/-- Discontinuous Galerkin jump operator `⟦w⟧` (`w₁ - w₂` on internal facets, `w` on `∂Ω`). -/
def fpmJump : FPMFaceTrace ℝ → ℝ
  | .internal w₁ w₂ => w₁ - w₂
  | .boundary w => w

/-- Discontinuous Galerkin average operator `{w}` (`(w₁ + w₂) / 2` on internal facets, `w` on
`∂Ω`). -/
def fpmAvg : FPMFaceTrace ℝ → ℝ
  | .internal w₁ w₂ => (w₁ + w₂) / 2
  | .boundary w => w

/-- Definitional unfolding of `fpmJump`. -/
theorem fpmJump_def (w : FPMFaceTrace ℝ) :
    fpmJump w = match w with | .internal w₁ w₂ => w₁ - w₂ | .boundary w => w := rfl

/-- Definitional unfolding of `fpmAvg`. -/
theorem fpmAvg_def (w : FPMFaceTrace ℝ) :
    fpmAvg w = match w with | .internal w₁ w₂ => (w₁ + w₂) / 2 | .boundary w => w := rfl

/-- Evaluation of `fpmJump` on an internal facet. -/
@[simp, grind =] theorem fpmJump_internal (w₁ w₂ : ℝ) :
    fpmJump (.internal w₁ w₂) = w₁ - w₂ := rfl

/-- Evaluation of `fpmJump` on a boundary facet. -/
@[simp, grind =] theorem fpmJump_boundary (w : ℝ) : fpmJump (.boundary w) = w := rfl

/-- Evaluation of `fpmAvg` on an internal facet. -/
@[simp, grind =] theorem fpmAvg_internal (w₁ w₂ : ℝ) :
    fpmAvg (.internal w₁ w₂) = (w₁ + w₂) / 2 := rfl

/-- Evaluation of `fpmAvg` on a boundary facet. -/
@[simp, grind =] theorem fpmAvg_boundary (w : ℝ) : fpmAvg (.boundary w) = w := rfl

/-- Jump of a single-valued trace vanishes. -/
@[grind =] theorem fpmJump_internal_self (c : ℝ) : fpmJump (.internal c c) = 0 := by simp

/-- Average of two equal traces equals their common value. -/
@[grind =] theorem fpmAvg_internal_self (c : ℝ) : fpmAvg (.internal c c) = c := by simp

/-- Additivity of `fpmJump` on internal traces. -/
theorem fpmJump_internal_add (u₁ u₂ v₁ v₂ : ℝ) :
    fpmJump (.internal (u₁ + v₁) (u₂ + v₂)) =
      fpmJump (.internal u₁ u₂) + fpmJump (.internal v₁ v₂) := by simp; ring

/-- Homogeneity of `fpmJump` on internal traces. -/
theorem fpmJump_internal_smul (c w₁ w₂ : ℝ) :
    fpmJump (.internal (c * w₁) (c * w₂)) = c * fpmJump (.internal w₁ w₂) := by simp; ring

/-- Vanishing of `fpmJump` on an internal facet characterizes continuity `w₁ = w₂`. -/
theorem fpmJump_internal_eq_zero_iff (w₁ w₂ : ℝ) :
    fpmJump (.internal w₁ w₂) = 0 ↔ w₁ = w₂ := by simp [sub_eq_zero]

/-- Additivity of `fpmAvg` on internal traces. -/
theorem fpmAvg_internal_add (u₁ u₂ v₁ v₂ : ℝ) :
    fpmAvg (.internal (u₁ + v₁) (u₂ + v₂)) =
      fpmAvg (.internal u₁ u₂) + fpmAvg (.internal v₁ v₂) := by simp; ring

/-- Homogeneity of `fpmAvg` on internal traces. -/
theorem fpmAvg_internal_smul (c w₁ w₂ : ℝ) :
    fpmAvg (.internal (c * w₁) (c * w₂)) = c * fpmAvg (.internal w₁ w₂) := by simp; ring

/-- Symmetry of `fpmAvg` under swapping left and right traces. -/
theorem fpmAvg_internal_comm (w₁ w₂ : ℝ) :
    fpmAvg (.internal w₁ w₂) = fpmAvg (.internal w₂ w₁) := by simp; ring

/-- `fpmAvg` coincides with unit-weight `weightedAvg 1 1` from `HarmonicPenalty`. -/
theorem fpmAvg_internal_eq_weightedAvg (w₁ w₂ : ℝ) :
    fpmAvg (.internal w₁ w₂) = weightedAvg 1 1 w₁ w₂ := by
  rw [weightedAvg_def, harmonicWeightLeft_def, harmonicWeightRight_def, fpmAvg_internal]; ring

/-- Algebraic flux-jump pairing identity for opposing unit normals `n₂ = -n₁`. -/
theorem dg_flux_pairing_identity {d : ℕ} {n₁ n₂ : EuclideanSpace ℝ (Fin d)} (hn : n₂ = -n₁)
    (q₁ q₂ : EuclideanSpace ℝ (Fin d)) (v₁ v₂ : ℝ) :
    v₁ * ⟪n₁, q₁⟫_ℝ + v₂ * ⟪n₂, q₂⟫_ℝ =
      ((v₁ + v₂) / 2) * ⟪n₁, q₁ - q₂⟫_ℝ + (v₁ - v₂) * (⟪n₁, q₁ + q₂⟫_ℝ / 2) := by
  rw [hn, inner_neg_left, inner_sub_right, inner_add_right]; ring

/-- DG flux-jump identity written directly in terms of `fpmAvg` and `fpmJump`. -/
theorem dg_flux_pairing_eq_fpmJump_fpmAvg {d : ℕ} {n₁ n₂ : EuclideanSpace ℝ (Fin d)}
    (hn : n₂ = -n₁) (q₁ q₂ : EuclideanSpace ℝ (Fin d)) (v₁ v₂ : ℝ) :
    v₁ * ⟪n₁, q₁⟫_ℝ + v₂ * ⟪n₂, q₂⟫_ℝ =
      fpmAvg (.internal v₁ v₂) * fpmJump (.internal ⟪n₁, q₁⟫_ℝ ⟪n₁, q₂⟫_ℝ) +
        fpmJump (.internal v₁ v₂) * fpmAvg (.internal ⟪n₁, q₁⟫_ℝ ⟪n₁, q₂⟫_ℝ) := by
  rw [fpmAvg_internal, fpmJump_internal, fpmJump_internal, fpmAvg_internal,
    dg_flux_pairing_identity hn, inner_sub_right, inner_add_right]

/-- A bounded open convex polyhedral subdomain `E` in `ℝ^d` represented by outward unit facet
normals and hyperplane thresholds. -/
structure FPMSubdomain (d : ℕ) where
  /-- Number of bounding facets of the polyhedron. -/
  numFacets : ℕ
  /-- Outward unit normal vector for each facet. -/
  normal : Fin numFacets → EuclideanSpace ℝ (Fin d)
  /-- Affine hyperplane threshold `⟪x, normal f⟫ = threshold f` for each facet. -/
  threshold : Fin numFacets → ℝ
  /-- Each facet normal has Euclidean norm `1`. -/
  norm_normal : ∀ f, ‖normal f‖ = 1
  /-- Distinct facets have distinct outward unit normals. -/
  pairwise_ne_normal : Pairwise fun i j ↦ normal i ≠ normal j
  /-- The open polyhedron is bounded. -/
  isBounded_domain : Bornology.IsBounded (openPolyhedron normal threshold)

/-- The open polyhedral domain `E` of `FPMSubdomain`. -/
@[reducible] def FPMSubdomain.domain {d : ℕ} (E : FPMSubdomain d) :
    Set (EuclideanSpace ℝ (Fin d)) := openPolyhedron E.normal E.threshold

/-- The `f`-th closed facet of `FPMSubdomain`. -/
@[reducible] def FPMSubdomain.facet {d : ℕ} (E : FPMSubdomain d) (f : Fin E.numFacets) :
    Set (EuclideanSpace ℝ (Fin d)) := polyhedronFacet E.normal E.threshold f

/-- Measurability of `E.domain`. -/
lemma FPMSubdomain.measurableSet_domain {d : ℕ} (E : FPMSubdomain d) : MeasurableSet E.domain :=
  (isOpen_openPolyhedron E.normal E.threshold).measurableSet

/-- Measurability of `E.facet f`. -/
lemma FPMSubdomain.measurableSet_facet {d : ℕ} (E : FPMSubdomain d) (f : Fin E.numFacets) :
    MeasurableSet (E.facet f) := measurableSet_polyhedronFacet E.normal E.threshold f

/-- Finite `(d - 1)`-dimensional Euclidean Hausdorff measure of each facet of `E`. -/
lemma FPMSubdomain.hausdorffMeasure_facet_lt_top {d : ℕ} (E : FPMSubdomain d)
    (f : Fin E.numFacets) : μHE[d - 1] (E.facet f) < ⊤ := by
  simpa [FPMSubdomain.facet, finrank_euclideanSpace_fin] using
    euclideanHausdorffMeasure_polyhedronFacet_lt_top E.norm_normal E.threshold E.isBounded_domain f

/-- Boundedness of each facet of `E`. -/
lemma FPMSubdomain.isBounded_facet {d : ℕ} (E : FPMSubdomain d) (f : Fin E.numFacets) :
    IsBounded (E.facet f) :=
  E.isBounded_domain.closure.subset fun _ hx ↦ frontier_subset_closure hx.1

/-- Conforming polyhedral partition of a domain `Ω ⊂ ℝ^d` into `numSubdomains` subdomains whose
facets partition bijectively into paired interior interfaces `Γ_h` and exterior Neumann boundary
facets `Γ_N = ∂Ω`. -/
structure FPMPartition (d : ℕ) where
  /-- Number of polyhedral subdomains in the partition. -/
  numSubdomains : ℕ
  /-- Subdomain geometry for each index `k`. -/
  subdomain : Fin numSubdomains → FPMSubdomain d
  /-- Number of interior shared interfaces in `Γ_h`. -/
  numIntFaces : ℕ
  /-- Left subdomain index of each interior interface. -/
  leftSub : Fin numIntFaces → Fin numSubdomains
  /-- Right subdomain index of each interior interface. -/
  rightSub : Fin numIntFaces → Fin numSubdomains
  /-- Local facet index on the left subdomain of each interior interface. -/
  leftFacet : ∀ e, Fin (subdomain (leftSub e)).numFacets
  /-- Local facet index on the right subdomain of each interior interface. -/
  rightFacet : ∀ e, Fin (subdomain (rightSub e)).numFacets
  /-- Left and right facets coincide geometrically on every interior interface. -/
  facet_eq : ∀ e,
    (subdomain (leftSub e)).facet (leftFacet e) = (subdomain (rightSub e)).facet (rightFacet e)
  /-- Right outward unit normal is the negation of the left outward unit normal. -/
  normal_eq_neg : ∀ e,
    (subdomain (rightSub e)).normal (rightFacet e) = -(subdomain (leftSub e)).normal (leftFacet e)
  /-- Characteristic inter-node distance `h_e` associated with each interior interface. -/
  faceLength : Fin numIntFaces → ℝ
  /-- Number of exterior boundary facets in `Γ_N = ∂Ω`. -/
  numBdyFaces : ℕ
  /-- Subdomain index of each exterior boundary facet. -/
  bdySub : Fin numBdyFaces → Fin numSubdomains
  /-- Local facet index of each exterior boundary facet. -/
  bdyFacet : ∀ e, Fin (subdomain (bdySub e)).numFacets
  /-- Bijection decomposing all subdomain facets into paired interior facets and boundary facets. -/
  facetEquiv : (Σ k : Fin numSubdomains, Fin (subdomain k).numFacets) ≃
      (Fin numIntFaces ⊕ Fin numIntFaces) ⊕ Fin numBdyFaces
  /-- Inverse of `facetEquiv` on left interior facets. -/
  facetEquiv_symm_left : ∀ e : Fin numIntFaces,
    facetEquiv.symm (Sum.inl (Sum.inl e)) = ⟨leftSub e, leftFacet e⟩
  /-- Inverse of `facetEquiv` on right interior facets. -/
  facetEquiv_symm_right : ∀ e : Fin numIntFaces,
    facetEquiv.symm (Sum.inl (Sum.inr e)) = ⟨rightSub e, rightFacet e⟩
  /-- Inverse of `facetEquiv` on exterior boundary facets. -/
  facetEquiv_symm_bdy : ∀ e : Fin numBdyFaces,
    facetEquiv.symm (Sum.inr e) = ⟨bdySub e, bdyFacet e⟩

/-- Geometric point set of the `e`-th interior interface `e ∈ Γ_h`. -/
@[reducible] def FPMPartition.intFaceSet {d : ℕ} (P : FPMPartition d) (e : Fin P.numIntFaces) :
    Set (EuclideanSpace ℝ (Fin d)) := (P.subdomain (P.leftSub e)).facet (P.leftFacet e)

/-- Unit normal vector `n` of the `e`-th interior interface pointing outward from `leftSub e`. -/
@[reducible] def FPMPartition.intNormal {d : ℕ} (P : FPMPartition d) (e : Fin P.numIntFaces) :
    EuclideanSpace ℝ (Fin d) := (P.subdomain (P.leftSub e)).normal (P.leftFacet e)

/-- Geometric point set of the `e`-th exterior boundary facet `e ∈ Γ_N`. -/
@[reducible] def FPMPartition.bdyFaceSet {d : ℕ} (P : FPMPartition d) (e : Fin P.numBdyFaces) :
    Set (EuclideanSpace ℝ (Fin d)) := (P.subdomain (P.bdySub e)).facet (P.bdyFacet e)

/-- Outward unit normal vector of the `e`-th exterior boundary facet `e ∈ Γ_N`. -/
@[reducible] def FPMPartition.bdyNormal {d : ℕ} (P : FPMPartition d) (e : Fin P.numBdyFaces) :
    EuclideanSpace ℝ (Fin d) := (P.subdomain (P.bdySub e)).normal (P.bdyFacet e)

/-- Broken bulk diffusion bilinear form `∑_E ∫_E ⟪∇v, D ∇u⟫`. -/
def fpmBulkForm {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ k : Fin P.numSubdomains, ∫ x in (P.subdomain k).domain,
    ⟪gradient (v k) x, D k x (gradient (u k) x)⟫_ℝ

/-- Definitional unfolding of `fpmBulkForm`. -/
theorem fpmBulkForm_def {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ) :
    fpmBulkForm P D u v = ∑ k : Fin P.numSubdomains, ∫ x in (P.subdomain k).domain,
      ⟪gradient (v k) x, D k x (gradient (u k) x)⟫_ℝ := rfl

/-- Interior-interface flux-jump coupling `∑_{e ∈ Γ_h} ∫_e {nᵀ D ∇u} ⟦v⟧ dΓ`. -/
def fpmFluxForm {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ e : Fin P.numIntFaces, ∫ x in P.intFaceSet e,
    fpmAvg (.internal
        ⟪P.intNormal e, D (P.leftSub e) x (gradient (u (P.leftSub e)) x)⟫_ℝ
        ⟪P.intNormal e, D (P.rightSub e) x (gradient (u (P.rightSub e)) x)⟫_ℝ) *
      fpmJump (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) ∂μHE[d - 1]

/-- Definitional unfolding of `fpmFluxForm`. -/
theorem fpmFluxForm_def {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ) :
    fpmFluxForm P D u v = ∑ e : Fin P.numIntFaces, ∫ x in P.intFaceSet e,
      fpmAvg (.internal
          ⟪P.intNormal e, D (P.leftSub e) x (gradient (u (P.leftSub e)) x)⟫_ℝ
          ⟪P.intNormal e, D (P.rightSub e) x (gradient (u (P.rightSub e)) x)⟫_ℝ) *
        fpmJump (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) ∂μHE[d - 1] := rfl

/-- Unweighted interior-interface jump penalty form `∑_{e ∈ Γ_h} (1 / h_e) ∫_e ⟦u⟧ ⟦v⟧ dΓ`. -/
def fpmJumpForm {d : ℕ} (P : FPMPartition d)
    (u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ e : Fin P.numIntFaces, (1 / P.faceLength e) * ∫ x in P.intFaceSet e,
    fpmJump (.internal (u (P.leftSub e) x) (u (P.rightSub e) x)) *
      fpmJump (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) ∂μHE[d - 1]

/-- Definitional unfolding of `fpmJumpForm`. -/
theorem fpmJumpForm_def {d : ℕ} (P : FPMPartition d)
    (u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ) :
    fpmJumpForm P u v = ∑ e : Fin P.numIntFaces, (1 / P.faceLength e) * ∫ x in P.intFaceSet e,
      fpmJump (.internal (u (P.leftSub e) x) (u (P.rightSub e) x)) *
        fpmJump (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) ∂μHE[d - 1] := rfl

/-- Symmetric Interior Penalty (SIPG) FPM spatial diffusion bilinear form (`eq:fpm_consistent`). -/
def fpmBilinear {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sipgBilinear (fpmBulkForm P D) (fpmFluxForm P D) (fpmJumpForm P) η u v

/-- Definitional unfolding of `fpmBilinear`. -/
theorem fpmBilinear_def {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ) :
    fpmBilinear P D η u v =
      sipgBilinear (fpmBulkForm P D) (fpmFluxForm P D) (fpmJumpForm P) η u v := rfl

/-- Expansion of `fpmBilinear` into bulk, primal-flux, adjoint-flux, and penalty terms. -/
theorem fpmBilinear_eq_sum {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ) :
    fpmBilinear P D η u v =
      fpmBulkForm P D u v - fpmFluxForm P D u v - fpmFluxForm P D v u + η * fpmJumpForm P u v := rfl

/-- Symmetry of `fpmBilinear` whenever `D k x` is symmetric on each subdomain. -/
theorem fpmBilinear_symm {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hD : ∀ k x, (D k x).IsSymmetric) (η : ℝ)
    (u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ) :
    fpmBilinear P D η u v = fpmBilinear P D η v u := by
  refine sipgBilinear_symm ?_ ?_ η u v
  · exact fun a b ↦ Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun
      (P.subdomain k).measurableSet_domain fun x _ ↦ by
        rw [real_inner_comm, hD k x (gradient (a k) x) (gradient (b k) x)]
  · exact fun a b ↦ Finset.sum_congr rfl fun e _ ↦ congrArg _ (setIntegral_congr_fun
      ((P.subdomain (P.leftSub e)).measurableSet_facet (P.leftFacet e)) fun _ _ ↦ mul_comm _ _)

private lemma integrableOn_facet_of_continuous {d : ℕ} (E : FPMSubdomain d) (f : Fin E.numFacets)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    IntegrableOn g (E.facet f) μHE[d - 1] := by
  have hlt := E.hausdorffMeasure_facet_lt_top f
  obtain ⟨R, hR⟩ := (E.isBounded_facet f).subset_closedBall 0
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      hg.continuousOn
  exact Measure.integrableOn_of_bounded hlt.ne hg.aestronglyMeasurable
    ((ae_restrict_mem (E.measurableSet_facet f)).mono fun x hx ↦ hM x (hR hx))

/-- Global subdomain summation identity (`eq:fpm_galerkin_sums`) rewriting the sum of local
Gauss–Green boundary integrals into exterior boundary terms over `Γ_N` plus interior jump/average
flux integrals over `Γ_h`. -/
theorem fpm_galerkin_sums_eq {d : ℕ} (P : FPMPartition d)
    {v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ k, ContDiff ℝ 1 (v k)) (hΦ : ∀ k, ContDiff ℝ 1 (Φ k)) :
    ∑ k : Fin P.numSubdomains,
        ((∫ x in (P.subdomain k).domain, v k x * spatialDiv (Φ k) x) +
          (∫ x in (P.subdomain k).domain, ⟪gradient (v k) x, Φ k x⟫_ℝ)) =
      (∑ e : Fin P.numBdyFaces, ∫ x in P.bdyFaceSet e,
        fpmJump (.boundary (v (P.bdySub e) x)) *
          fpmAvg (.boundary ⟪P.bdyNormal e, Φ (P.bdySub e) x⟫_ℝ) ∂μHE[d - 1]) +
      (∑ e : Fin P.numIntFaces, ∫ x in P.intFaceSet e,
        fpmAvg (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) *
          fpmJump (.internal ⟪P.intNormal e, Φ (P.leftSub e) x⟫_ℝ
            ⟪P.intNormal e, Φ (P.rightSub e) x⟫_ℝ) ∂μHE[d - 1]) +
      (∑ e : Fin P.numIntFaces, ∫ x in P.intFaceSet e,
        fpmJump (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) *
          fpmAvg (.internal ⟪P.intNormal e, Φ (P.leftSub e) x⟫_ℝ
            ⟪P.intNormal e, Φ (P.rightSub e) x⟫_ℝ) ∂μHE[d - 1]) := by
  let g : (Σ k : Fin P.numSubdomains, Fin (P.subdomain k).numFacets) → ℝ := fun ⟨k, f⟩ ↦
    ∫ x in (P.subdomain k).facet f, v k x * ⟪(P.subdomain k).normal f, Φ k x⟫_ℝ ∂μHE[d - 1]
  have hbulk : ∑ k : Fin P.numSubdomains,
        ((∫ x in (P.subdomain k).domain, v k x * spatialDiv (Φ k) x) +
          (∫ x in (P.subdomain k).domain, ⟪gradient (v k) x, Φ k x⟫_ℝ)) =
      ∑ p : (Σ k : Fin P.numSubdomains, Fin (P.subdomain k).numFacets), g p := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [g, finrank_euclideanSpace_fin] using
      setIntegral_openPolyhedron_mul_spatialDiv_add_inner_gradient (P.subdomain k).norm_normal
        (P.subdomain k).pairwise_ne_normal (P.subdomain k).threshold
        (P.subdomain k).isBounded_domain (hv k) (hΦ k)
  have hreindex : (∑ p : (Σ k : Fin P.numSubdomains, Fin (P.subdomain k).numFacets), g p) =
      (∑ e : Fin P.numBdyFaces, g ⟨P.bdySub e, P.bdyFacet e⟩) +
        (∑ e : Fin P.numIntFaces,
          (g ⟨P.leftSub e, P.leftFacet e⟩ + g ⟨P.rightSub e, P.rightFacet e⟩)) := by
    rw [← Equiv.sum_comp P.facetEquiv.symm g]
    simp only [Fintype.sum_sum_type, P.facetEquiv_symm_left, P.facetEquiv_symm_right,
      P.facetEquiv_symm_bdy, Finset.sum_add_distrib]; ring
  have hbdy : ∀ e : Fin P.numBdyFaces,
      g ⟨P.bdySub e, P.bdyFacet e⟩ = ∫ x in P.bdyFaceSet e,
        fpmJump (.boundary (v (P.bdySub e) x)) *
          fpmAvg (.boundary ⟪P.bdyNormal e, Φ (P.bdySub e) x⟫_ℝ) ∂μHE[d - 1] := fun e ↦ by simp [g]
  have hint : ∀ e : Fin P.numIntFaces,
      g ⟨P.leftSub e, P.leftFacet e⟩ + g ⟨P.rightSub e, P.rightFacet e⟩ =
        (∫ x in P.intFaceSet e,
          fpmAvg (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) *
            fpmJump (.internal ⟪P.intNormal e, Φ (P.leftSub e) x⟫_ℝ
              ⟪P.intNormal e, Φ (P.rightSub e) x⟫_ℝ) ∂μHE[d - 1]) +
        (∫ x in P.intFaceSet e,
          fpmJump (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) *
            fpmAvg (.internal ⟪P.intNormal e, Φ (P.leftSub e) x⟫_ℝ
              ⟪P.intNormal e, Φ (P.rightSub e) x⟫_ℝ) ∂μHE[d - 1]) := fun e ↦ by
    let intOf : ∀ F : EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous F → IntegrableOn F (P.intFaceSet e) μHE[d - 1] := fun F hF ↦
      integrableOn_facet_of_continuous (P.subdomain (P.leftSub e)) (P.leftFacet e) hF
    have hL : g ⟨P.leftSub e, P.leftFacet e⟩ = ∫ x in P.intFaceSet e,
        v (P.leftSub e) x * ⟪P.intNormal e, Φ (P.leftSub e) x⟫_ℝ ∂μHE[d - 1] := rfl
    have hR : g ⟨P.rightSub e, P.rightFacet e⟩ = ∫ x in P.intFaceSet e,
        v (P.rightSub e) x * ⟪(P.subdomain (P.rightSub e)).normal (P.rightFacet e),
          Φ (P.rightSub e) x⟫_ℝ ∂μHE[d - 1] := by simp [g, P.facet_eq e]
    have hi1 : IntegrableOn (fun x ↦ v (P.leftSub e) x * ⟪P.intNormal e, Φ (P.leftSub e) x⟫_ℝ)
        (P.intFaceSet e) μHE[d - 1] :=
      intOf _ ((hv _).continuous.mul (continuous_const.inner (hΦ _).continuous))
    have hi2 : IntegrableOn (fun x ↦ v (P.rightSub e) x *
        ⟪(P.subdomain (P.rightSub e)).normal (P.rightFacet e), Φ (P.rightSub e) x⟫_ℝ)
        (P.intFaceSet e) μHE[d - 1] :=
      intOf _ ((hv _).continuous.mul (continuous_const.inner (hΦ _).continuous))
    have hi3 : IntegrableOn (fun x ↦
        fpmAvg (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) *
          fpmJump (.internal ⟪P.intNormal e, Φ (P.leftSub e) x⟫_ℝ
            ⟪P.intNormal e, Φ (P.rightSub e) x⟫_ℝ)) (P.intFaceSet e) μHE[d - 1] :=
      intOf _ (by
        simp only [fpmAvg_internal, fpmJump_internal]
        exact (((hv _).continuous.add (hv _).continuous).div_const 2).mul
          ((continuous_const.inner (hΦ _).continuous).sub
            (continuous_const.inner (hΦ _).continuous)))
    have hi4 : IntegrableOn (fun x ↦
        fpmJump (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) *
          fpmAvg (.internal ⟪P.intNormal e, Φ (P.leftSub e) x⟫_ℝ
            ⟪P.intNormal e, Φ (P.rightSub e) x⟫_ℝ)) (P.intFaceSet e) μHE[d - 1] :=
      intOf _ (by
        simp only [fpmAvg_internal, fpmJump_internal]
        exact ((hv _).continuous.sub (hv _).continuous).mul
          (((continuous_const.inner (hΦ _).continuous).add
            (continuous_const.inner (hΦ _).continuous)).div_const 2))
    rw [hL, hR, ← integral_add hi1 hi2, ← integral_add hi3 hi4]
    exact setIntegral_congr_fun ((P.subdomain (P.leftSub e)).measurableSet_facet (P.leftFacet e))
      fun x _ ↦ dg_flux_pairing_eq_fpmJump_fpmAvg (P.normal_eq_neg e)
        (Φ (P.leftSub e) x) (Φ (P.rightSub e) x) (v (P.leftSub e) x) (v (P.rightSub e) x)
  rw [hbulk, hreindex]; simp_rw [hbdy, hint, Finset.sum_add_distrib]; ring

/-- Vanishing of the exterior Neumann boundary integral under `n · Φ = 0` on `Γ_N`. -/
theorem fpmNeumannBdySum_eq_zero {d : ℕ} (P : FPMPartition d)
    (v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hbc : ∀ e : Fin P.numBdyFaces, ∀ x ∈ P.bdyFaceSet e,
      ⟪P.bdyNormal e, Φ (P.bdySub e) x⟫_ℝ = 0) :
    ∑ e : Fin P.numBdyFaces, ∫ x in P.bdyFaceSet e,
      fpmJump (.boundary (v (P.bdySub e) x)) *
        fpmAvg (.boundary ⟪P.bdyNormal e, Φ (P.bdySub e) x⟫_ℝ) ∂μHE[d - 1] = 0 :=
  Finset.sum_eq_zero fun e _ ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hbc e x hx]

/-- Consistency of `fpmBilinear` (`eq:fpm_consistent`): for any broken function `u` with zero
solution jump `⟦u⟧ = 0`, zero normal-flux jump `⟦nᵀ D ∇u⟧ = 0` across `Γ_h`, and homogeneous
Neumann flux `nᵀ D ∇u = 0` on `Γ_N`, `fpmBilinear P D η u v = -∑_E ∫_E v div(D ∇u)`. -/
theorem fpmBilinear_consistent {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (η : ℝ) {u v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ∀ k, ContDiff ℝ 1 (v k))
    (hFlux : ∀ k, ContDiff ℝ 1 (fun x ↦ D k x (gradient (u k) x)))
    (hu_jump : ∀ e : Fin P.numIntFaces, ∀ x ∈ P.intFaceSet e,
      fpmJump (.internal (u (P.leftSub e) x) (u (P.rightSub e) x)) = 0)
    (hflux_jump : ∀ e : Fin P.numIntFaces, ∀ x ∈ P.intFaceSet e,
      fpmJump (.internal
        ⟪P.intNormal e, D (P.leftSub e) x (gradient (u (P.leftSub e)) x)⟫_ℝ
        ⟪P.intNormal e, D (P.rightSub e) x (gradient (u (P.rightSub e)) x)⟫_ℝ) = 0)
    (hbc : ∀ e : Fin P.numBdyFaces, ∀ x ∈ P.bdyFaceSet e,
      ⟪P.bdyNormal e, D (P.bdySub e) x (gradient (u (P.bdySub e)) x)⟫_ℝ = 0) :
    fpmBilinear P D η u v =
      -(∑ k : Fin P.numSubdomains, ∫ x in (P.subdomain k).domain,
        v k x * spatialDiv (fun y ↦ D k y (gradient (u k) y)) x) := by
  let Φ : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun k x ↦ D k x (gradient (u k) x)
  have hsums := fpm_galerkin_sums_eq P hv hFlux
  have hbdy0 := fpmNeumannBdySum_eq_zero P v Φ hbc
  have hfj0 : ∑ e : Fin P.numIntFaces, ∫ x in P.intFaceSet e,
      fpmAvg (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) *
        fpmJump (.internal ⟪P.intNormal e, Φ (P.leftSub e) x⟫_ℝ
          ⟪P.intNormal e, Φ (P.rightSub e) x⟫_ℝ) ∂μHE[d - 1] = 0 :=
    Finset.sum_eq_zero fun e _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp [Φ, hflux_jump e x hx]
  have hsym0 : fpmFluxForm P D v u = 0 := Finset.sum_eq_zero fun e _ ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hu_jump e x hx]
  have hpen0 : fpmJumpForm P u v = 0 := Finset.sum_eq_zero fun e _ ↦ by
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hu_jump e x hx], mul_zero]
  have hflux_match : ∑ e : Fin P.numIntFaces, ∫ x in P.intFaceSet e,
      fpmJump (.internal (v (P.leftSub e) x) (v (P.rightSub e) x)) *
        fpmAvg (.internal ⟪P.intNormal e, Φ (P.leftSub e) x⟫_ℝ
          ⟪P.intNormal e, Φ (P.rightSub e) x⟫_ℝ) ∂μHE[d - 1] = fpmFluxForm P D u v :=
    Finset.sum_congr rfl fun e _ ↦ setIntegral_congr_fun
      ((P.subdomain (P.leftSub e)).measurableSet_facet (P.leftFacet e)) fun _ _ ↦ mul_comm _ _
  have hbulk_split : ∑ k : Fin P.numSubdomains,
      ((∫ x in (P.subdomain k).domain, v k x * spatialDiv (Φ k) x) +
        (∫ x in (P.subdomain k).domain, ⟪gradient (v k) x, Φ k x⟫_ℝ)) =
      (∑ k : Fin P.numSubdomains, ∫ x in (P.subdomain k).domain, v k x * spatialDiv (Φ k) x) +
        fpmBulkForm P D u v := by rw [Finset.sum_add_distrib]; rfl
  rw [hbdy0, hfj0, add_zero, zero_add, hflux_match, hbulk_split] at hsums
  rw [fpmBilinear_eq_sum, hsym0, hpen0, mul_zero, add_zero, sub_zero]; linarith

/-- Specialization of `fpmBilinear_consistent` to a globally defined function `u : ℝ^d → ℝ`. -/
theorem fpmBilinear_consistent_of_global {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (η : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ} (hv : ∀ k, ContDiff ℝ 1 (v k))
    (hFlux : ∀ k, ContDiff ℝ 1 (fun x ↦ D k x (gradient u x)))
    (hD_cont : ∀ e : Fin P.numIntFaces, ∀ x ∈ P.intFaceSet e,
      D (P.leftSub e) x (gradient u x) = D (P.rightSub e) x (gradient u x))
    (hbc : ∀ e : Fin P.numBdyFaces, ∀ x ∈ P.bdyFaceSet e,
      ⟪P.bdyNormal e, D (P.bdySub e) x (gradient u x)⟫_ℝ = 0) :
    fpmBilinear P D η (fun _ ↦ u) v =
      -(∑ k : Fin P.numSubdomains, ∫ x in (P.subdomain k).domain,
        v k x * spatialDiv (fun y ↦ D k y (gradient u y)) x) :=
  fpmBilinear_consistent P D η hv hFlux
    (fun _ _ _ ↦ by simp) (fun e x hx ↦ by simp [hD_cont e x hx]) hbc

/-- Discrete coercivity of `fpmBilinear` with respect to the DG energy norm `sipgEnergySq` once
`η ≥ 2 C_tr^2 / c₁ + c₁ / 2`. -/
theorem fpmBilinear_coercive {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    {V : Type*} (eval : V → Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ)
    {gradSq jumpSq : V → ℝ} {c₁ C_tr η : ℝ} (hc₁ : 0 < c₁)
    (hgrad_nonneg : ∀ w, 0 ≤ gradSq w) (hjump_nonneg : ∀ w, 0 ≤ jumpSq w)
    (hbulk : ∀ w, c₁ * gradSq w ≤ fpmBulkForm P D (eval w) (eval w))
    (hjump : ∀ w, fpmJumpForm P (eval w) (eval w) = jumpSq w)
    (hflux : ∀ u w, |fpmFluxForm P D (eval u) (eval w)| ≤
      C_tr * Real.sqrt (gradSq u) * Real.sqrt (jumpSq w))
    (hη : 2 * C_tr ^ 2 / c₁ + c₁ / 2 ≤ η) (w : V) :
    (c₁ / 2) * sipgEnergySq gradSq jumpSq w ≤ fpmBilinear P D η (eval w) (eval w) :=
  sipgBilinear_coercive (V := V) (aHat := fun a b ↦ fpmBulkForm P D (eval a) (eval b))
    (flux := fun a b ↦ fpmFluxForm P D (eval a) (eval b))
    (jump := fun a b ↦ fpmJumpForm P (eval a) (eval b))
    hc₁ hgrad_nonneg hjump_nonneg hbulk hjump hflux hη w

/-- Continuity (boundedness) of `fpmBilinear` with respect to the DG energy norm `sipgEnergySq`. -/
theorem fpmBilinear_continuous {d : ℕ} (P : FPMPartition d)
    (D : Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    {V : Type*} (eval : V → Fin P.numSubdomains → EuclideanSpace ℝ (Fin d) → ℝ)
    {gradSq jumpSq : V → ℝ} {c₂ C_tr η : ℝ} (hc₂ : 0 ≤ c₂) (hC : 0 ≤ C_tr)
    (hgrad_nonneg : ∀ w, 0 ≤ gradSq w) (hjump_nonneg : ∀ w, 0 ≤ jumpSq w)
    (hbulk : ∀ u w, |fpmBulkForm P D (eval u) (eval w)| ≤
      c₂ * Real.sqrt (gradSq u) * Real.sqrt (gradSq w))
    (hflux : ∀ u w, |fpmFluxForm P D (eval u) (eval w)| ≤
      C_tr * Real.sqrt (gradSq u) * Real.sqrt (jumpSq w))
    (hjump : ∀ u w, |fpmJumpForm P (eval u) (eval w)| ≤
      Real.sqrt (jumpSq u) * Real.sqrt (jumpSq w))
    (u w : V) :
    |fpmBilinear P D η (eval u) (eval w)| ≤
      (c₂ + 2 * C_tr + |η|) * Real.sqrt (sipgEnergySq gradSq jumpSq u) *
        Real.sqrt (sipgEnergySq gradSq jumpSq w) :=
  sipgBilinear_continuous (V := V) (aHat := fun a b ↦ fpmBulkForm P D (eval a) (eval b))
    (flux := fun a b ↦ fpmFluxForm P D (eval a) (eval b))
    (jump := fun a b ↦ fpmJumpForm P (eval a) (eval b))
    hc₂ hC hgrad_nonneg hjump_nonneg hbulk hflux hjump u w

end JumpAvgAndBilinear

/-! ## 3. FPM Support-Domain Penalty Parameter (`eq:eta`) -/

section SupportPenalty

/-- Volume-weighted FPM interior penalty parameter
`η = p * (∑_i V_{E_i} \bar{d}_i) / (∑_i V_{E_i})` (`eq:eta`). -/
def fpmSupportPenalty {m : ℕ} (p : ℝ) (vol dBar : Fin m → ℝ) : ℝ :=
  p * (∑ i : Fin m, vol i * dBar i) / (∑ i : Fin m, vol i)

/-- Definitional unfolding of `fpmSupportPenalty`. -/
theorem fpmSupportPenalty_def {m : ℕ} (p : ℝ) (vol dBar : Fin m → ℝ) :
    fpmSupportPenalty p vol dBar = p * (∑ i : Fin m, vol i * dBar i) / (∑ i : Fin m, vol i) := rfl

/-- Agreement of `fpmSupportPenalty` with `fpmPenalty` from `Benchmarks.lean`. -/
theorem fpmSupportPenalty_eq_fpmPenalty {m : ℕ} (p : ℝ) (vol dBar : Fin m → ℝ) :
    fpmSupportPenalty p vol dBar = fpmPenalty p Finset.univ vol dBar := rfl

/-- Agreement of `diagonalMean` with `meanDiagDiffusion` from `Benchmarks.lean`. -/
theorem diagonalMean_eq_meanDiagDiffusion {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) :
    diagonalMean D = meanDiagDiffusion D := rfl

/-- Strict positivity of `diagonalMean D` for any positive definite `d × d` matrix (`d > 0`). -/
theorem diagonalMean_pos_of_posDef {d : ℕ} (hd : 0 < d) {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.PosDef) : 0 < diagonalMean D := by
  rw [diagonalMean_def]
  have hdiag : ∀ i : Fin d, 0 < D i i := fun i ↦ by
    let e : Fin d → ℝ := Pi.single i (1 : ℝ)
    have hne : e ≠ 0 := fun h ↦
      one_ne_zero ((Pi.single_eq_same i (1 : ℝ)).symm.trans (congrArg (fun f : Fin d → ℝ ↦ f i) h))
    have hq := hD.dotProduct_mulVec_pos hne
    have hdot : star e ⬝ᵥ (D *ᵥ e) = D i i := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, e]
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, one_mul, Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, mul_one]
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rwa [hdot] at hq
  exact div_pos (Finset.sum_pos (fun i _ ↦ hdiag i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩)
    (Nat.cast_pos.mpr hd)

/-- Strict positivity of `fpmSupportPenalty` for `m > 0`, `p > 0`, positive cell volumes, and
positive mean diagonal conductivities. -/
theorem fpmSupportPenalty_pos {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 < p) {vol dBar : Fin m → ℝ}
    (hvol : ∀ i, 0 < vol i) (hdBar : ∀ i, 0 < dBar i) :
    0 < fpmSupportPenalty p vol dBar :=
  fpmPenalty_pos hp ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i _ ↦ hvol i) (fun i _ ↦ hdBar i)

/-- Strict positivity of `fpmSupportPenalty` when each cell has a positive-definite diffusion
tensor. -/
theorem fpmSupportPenalty_pos_of_posDef {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {p : ℝ} (hp : 0 < p)
    {vol : Fin m → ℝ} (hvol : ∀ i, 0 < vol i) {D : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ i, (D i).PosDef) :
    0 < fpmSupportPenalty p vol (fun i ↦ diagonalMean (D i)) :=
  fpmSupportPenalty_pos hm hp hvol fun i ↦ diagonalMean_pos_of_posDef hd (hD i)

/-- Lower bound `p * dMin ≤ fpmSupportPenalty p vol dBar` when `dMin ≤ dBar i`. -/
theorem mul_le_fpmSupportPenalty_of_le {m : ℕ} {p dMin : ℝ} (hp : 0 ≤ p)
    {vol dBar : Fin m → ℝ} (hvol : ∀ i, 0 ≤ vol i) (hvol_sum : 0 < ∑ i, vol i)
    (hd : ∀ i, dMin ≤ dBar i) : p * dMin ≤ fpmSupportPenalty p vol dBar := by
  rw [fpmSupportPenalty_def, le_div_iff₀ hvol_sum]
  have hsum : (∑ i, vol i) * dMin ≤ ∑ i, vol i * dBar i := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hd i) (hvol i)
  calc (p * dMin) * ∑ i, vol i = p * ((∑ i, vol i) * dMin) := by ring
    _ ≤ p * ∑ i, vol i * dBar i := mul_le_mul_of_nonneg_left hsum hp

/-- Upper bound `fpmSupportPenalty p vol dBar ≤ p * dMax` when `dBar i ≤ dMax`. -/
theorem fpmSupportPenalty_le_mul_of_le {m : ℕ} {p dMax : ℝ} (hp : 0 ≤ p)
    {vol dBar : Fin m → ℝ} (hvol : ∀ i, 0 ≤ vol i) (hvol_sum : 0 < ∑ i, vol i)
    (hd : ∀ i, dBar i ≤ dMax) : fpmSupportPenalty p vol dBar ≤ p * dMax := by
  rw [fpmSupportPenalty_def, div_le_iff₀ hvol_sum]
  have hsum : ∑ i, vol i * dBar i ≤ (∑ i, vol i) * dMax := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hd i) (hvol i)
  calc p * ∑ i, vol i * dBar i ≤ p * ((∑ i, vol i) * dMax) := mul_le_mul_of_nonneg_left hsum hp
    _ = (p * dMax) * ∑ i, vol i := by ring

/-- Two-sided enclosure of `fpmSupportPenalty` between `p * inf dBar` and `p * sup dBar`. -/
theorem fpmSupportPenalty_bounds_inf_sup {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p)
    {vol dBar : Fin m → ℝ} (hvol : ∀ i, 0 < vol i) :
    let ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    p * Finset.univ.inf' ne dBar ≤ fpmSupportPenalty p vol dBar ∧
      fpmSupportPenalty p vol dBar ≤ p * Finset.univ.sup' ne dBar := by
  intro ne; have hsum : 0 < ∑ i, vol i := Finset.sum_pos (fun i _ ↦ hvol i) ne
  exact ⟨mul_le_fpmSupportPenalty_of_le hp (fun i ↦ (hvol i).le) hsum
      fun i ↦ Finset.inf'_le _ (Finset.mem_univ i),
    fpmSupportPenalty_le_mul_of_le hp (fun i ↦ (hvol i).le) hsum
      fun i ↦ Finset.le_sup' _ (Finset.mem_univ i)⟩

/-- Exact evaluation `fpmSupportPenalty p vol dBar = p * c` when `dBar i = c` is constant. -/
theorem fpmSupportPenalty_eq_mul_of_const {m : ℕ} (hm : 0 < m) (p c : ℝ) {vol dBar : Fin m → ℝ}
    (hvol : ∀ i, 0 < vol i) (hd : ∀ i, dBar i = c) : fpmSupportPenalty p vol dBar = p * c :=
  fpmPenalty_eq_mul_of_const_of_pos ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i _ ↦ hvol i)
    (fun i _ ↦ hd i)

/-- Exact evaluation `p * d₀ * (1 + (d - 1) * ρ) / d` for unit-norm cardiac fiber tensors. -/
theorem fpmSupportPenalty_fiberDiffusion_of_norm_eq_one {d m : ℕ} (hm : 0 < m) (p d₀ ρ : ℝ)
    {vol : Fin m → ℝ} (hvol : ∀ i, 0 < vol i) {f : Fin m → Fin d → ℝ}
    (hf : ∀ i, ‖WithLp.toLp 2 (f i)‖ = 1) :
    fpmSupportPenalty p vol (fun i ↦ diagonalMean (fiberDiffusionMatrix d₀ ρ (f i))) =
      p * d₀ * (1 + ((d : ℝ) - 1) * ρ) / d := by
  rw [fpmSupportPenalty_eq_mul_of_const hm p (d₀ * (1 + ((d : ℝ) - 1) * ρ) / d) hvol
    fun i ↦ diagonalMean_fiberDiffusionMatrix_of_norm_eq_one d₀ ρ (hf i)]; ring

end SupportPenalty

end Papers.arxiv_2111_06975

end
