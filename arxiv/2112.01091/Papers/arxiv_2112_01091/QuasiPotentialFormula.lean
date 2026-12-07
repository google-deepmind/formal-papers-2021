module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angèle Bouley, Claudio Landim,
   "Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary
   Reservoirs", arXiv:2112.01091, https://arxiv.org/abs/2112.01091, DOI:
   https://doi.org/10.1007/s10955-022-02948-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2112_01091.QuasiPotential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Explicit Formula for the Quasi-Potential at Vanishing External Field

This module formalizes Section 3 (`\label{sec6}`, lines 733–941) of Angèle Bouley and Claudio
Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak contact with boundary
reservoirs* (`arXiv:2112.01091v2`) under standard Lean axioms:

1. **Laplacian bridge and scalar-diffusivity mediums** (`laplacian_eq_divergence_gradient`,
   `HasScalarDiffusivity`, `IsDiffusiveMedium.freeEnergySecondDeriv_pos`,
   `hasScalarDiffusivity_of_scalar_matrix`, `gradient_dPrim_eq_mobility_grad_freeEnergyDeriv`):
   identifies Mathlib's inner-product Laplacian `Δ g` with `divergence (∇ g)`, shows that scalar
   diffusivity $D(\rho) = D_{\mathrm{sc}}(\rho) I$ automatically entails scalar mobility
   $\sigma(\rho) = \sigma_{\mathrm{sc}}(\rho) I$ via the local Einstein relation `\eqref{0-1}`,
   and proves the chain-rule identity $\nabla d(F) = \sigma(F)\,\nabla f'(F)$.
2. **Auxiliary elliptic PDE `\eqref{3-13}` and Hamilton–Jacobi representation `\eqref{3-14}`**
   (`SolvesAuxQuasiPotentialPDE`, `SolvesAuxQuasiPotentialPDEDiv`,
   `solvesAuxQuasiPotentialPDEDiv_iff_solvesAuxQuasiPotentialPDE`,
   `hamiltonian_zero_field_sub_freeEnergyDeriv_eq`,
   `solvesHamiltonJacobi_of_solvesAuxQuasiPotentialPDE`): establishes via scalar–vector Green
   integration by parts on bounded Lipschitz domains that
   $\delta V_{0,\lambda} / \delta \rho = f'(\rho) - f'(F)$ solves the stationary Hamilton–Jacobi
   equation whenever $F$ solves the auxiliary elliptic boundary-value problem `\eqref{3-13}`.
3. **Boundary condition coincidence and autonomous bulk reductions**
   (`HasBoundaryCoincidenceRelation`, `auxBoundary_iff_stationary_robin`,
   `solvesAuxQuasiPotentialPDEDiv_iff_robin`, `auxBulk_iff_const_mobility`,
   `auxBulk_iff_mobility_eq_dPrim`, `solvesAuxQuasiPotentialPDE_of_isStationaryProfile`):
   formalizes Remark `\ref{rm-x}` (`\eqref{x18}`, `\eqref{3-131}`) showing coincidence of the
   auxiliary boundary condition with the stationary Robin boundary condition `\eqref{3-09}`, and
   Remark `\ref{rm4}` showing autonomy of the bulk equation in $F$ when $\sigma$ is constant or
   $\sigma = d$.
4. **Current representations and weak-contact current orthogonality `\eqref{3-16}`**
   (`symmCurrent_aux_eq`, `antiSymmCurrent_aux_eq`, `adjointCurrent_aux_eq`,
   `current_orthogonality_inv_mobility`, `current_orthogonality_scalar_diffusivity`): expresses
   $J^s_{0,\lambda}$, $J^a_{0,\lambda}$, and $J^\dagger_{0,\lambda}$ in terms of $F$ and proves
   the bulk-plus-boundary current orthogonality identity `\eqref{3-16}`.

## Main declarations

* `Papers.arxiv_2112_01091.laplacian_eq_divergence_gradient`,
  `Papers.arxiv_2112_01091.HasScalarDiffusivity`,
  `Papers.arxiv_2112_01091.hasScalarDiffusivity_of_scalar_matrix`,
  `Papers.arxiv_2112_01091.gradient_dPrim_eq_mobility_grad_freeEnergyDeriv`.
* `Papers.arxiv_2112_01091.SolvesAuxQuasiPotentialPDE`,
  `Papers.arxiv_2112_01091.SolvesAuxQuasiPotentialPDEDiv`,
  `Papers.arxiv_2112_01091.solvesAuxQuasiPotentialPDEDiv_iff_solvesAuxQuasiPotentialPDE`,
  `Papers.arxiv_2112_01091.hamiltonian_zero_field_sub_freeEnergyDeriv_eq`,
  `Papers.arxiv_2112_01091.solvesHamiltonJacobi_of_solvesAuxQuasiPotentialPDE`.
* `Papers.arxiv_2112_01091.HasBoundaryCoincidenceRelation`,
  `Papers.arxiv_2112_01091.auxBoundary_iff_stationary_robin`,
  `Papers.arxiv_2112_01091.solvesAuxQuasiPotentialPDEDiv_iff_robin`,
  `Papers.arxiv_2112_01091.auxBulk_iff_const_mobility`,
  `Papers.arxiv_2112_01091.auxBulk_iff_mobility_eq_dPrim`,
  `Papers.arxiv_2112_01091.solvesAuxQuasiPotentialPDE_of_isStationaryProfile`.
* `Papers.arxiv_2112_01091.symmCurrent_aux_eq`,
  `Papers.arxiv_2112_01091.antiSymmCurrent_aux_eq`,
  `Papers.arxiv_2112_01091.adjointCurrent_aux_eq`,
  `Papers.arxiv_2112_01091.current_orthogonality_inv_mobility`,
  `Papers.arxiv_2112_01091.current_orthogonality_scalar_diffusivity`.

## Source correspondence

* `main.tex`, Section 3 (`\label{sec6}`, lines 733–941):
  - Scalar diffusivity and primitive $d' = D$ (lines 736–762, 776–778) —
    `HasScalarDiffusivity`, `hasScalarDiffusivity_of_scalar_matrix`,
    `gradient_dPrim_eq_mobility_grad_freeEnergyDeriv`.
  - `\eqref{3-13}`, `\eqref{3-14}` and proof (lines 742–811) —
    `SolvesAuxQuasiPotentialPDE`, `SolvesAuxQuasiPotentialPDEDiv`,
    `bulkHamiltonian_zero_field_sub_freeEnergyDeriv_eq`,
    `hamiltonian_zero_field_sub_freeEnergyDeriv_eq`,
    `solvesHamiltonJacobi_of_solvesAuxQuasiPotentialPDE`.
  - Remark `\ref{rm-x}`, `\eqref{x18}`, `\eqref{3-131}` (lines 813–859) —
    `HasBoundaryCoincidenceRelation`, `auxBoundary_iff_current_normal`,
    `auxBoundary_iff_stationary_robin`, `solvesAuxQuasiPotentialPDEDiv_iff_robin`.
  - Remark `\ref{rm4}` (lines 877–882) — `auxBulk_iff_const_mobility`,
    `auxBulk_iff_mobility_eq_dPrim`, `solvesAuxQuasiPotentialPDE_of_isStationaryProfile`.
  - Current representations and `\eqref{3-16}` (lines 906–941) —
    `symmCurrent_aux_eq`, `antiSymmCurrent_aux_eq`, `adjointCurrent_aux_eq`,
    `current_orthogonality_inv_mobility`, `current_orthogonality_scalar_diffusivity`.

## Formalization Notes

None for Section 3.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Laplacian Matrix Topology

namespace Papers.arxiv_2112_01091

/-! ### 1. Laplacian–Divergence Bridge and Scalar-Diffusivity Mediums -/

section ScalarDiffusivity

variable {d : ℕ}

/-- Bridge identity identifying the inner-product Laplacian `Δ g` on `EuclideanSpace ℝ (Fin d)`
with the divergence of the gradient `divergence (∇ g)`. -/
theorem laplacian_eq_divergence_gradient (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Δ g) x = divergence (∇ g) x := by
  let X := EuclideanSpace ℝ (Fin d)
  let b := stdOrthonormalBasis ℝ X
  let iso : StrongDual ℝ X ≃L[ℝ] X :=
    { toFun := (InnerProductSpace.toDual ℝ X).symm
      invFun := InnerProductSpace.toDual ℝ X
      left_inv := (InnerProductSpace.toDual ℝ X).right_inv
      right_inv := (InnerProductSpace.toDual ℝ X).left_inv
      map_add' := map_add _
      map_smul' := fun c α ↦ by simp
      continuous_toFun := (InnerProductSpace.toDual ℝ X).symm.continuous
      continuous_invFun := (InnerProductSpace.toDual ℝ X).continuous }
  have hgrad_eq : ∇ g = iso ∘ fderiv ℝ g := by ext y; rfl
  have hfderiv : fderiv ℝ (∇ g) x =
      (iso : StrongDual ℝ X →L[ℝ] X).comp (fderiv ℝ (fderiv ℝ g) x) := by
    rw [hgrad_eq]
    exact iso.comp_fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b, divergence_def,
    LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply g x ![b i, b i], Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, ContinuousLinearMap.coe_coe, hfderiv, ContinuousLinearMap.comp_apply,
    real_inner_comm]
  exact (InnerProductSpace.toDual_symm_apply).symm

/-- Scalar-diffusivity structure: the diffusivity and mobility matrices are scalar multiples
`D_sc(r) • 1` and `σ_sc(r) • 1` of the identity matrix on `M.densityRange`, and `dPrim` is a
primitive of `D_sc` (`dPrim'(r) = D_sc(r)`). -/
def HasScalarDiffusivity (M : DiffusiveMedium d) (D_sc σ_sc dPrim : ℝ → ℝ) : Prop :=
  (∀ r ∈ M.densityRange, M.diffusivity r = D_sc r • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
  (∀ r ∈ M.densityRange, M.mobility r = σ_sc r • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
  (∀ r ∈ M.densityRange, HasDerivAt dPrim (D_sc r) r)

/-- Definitional expansion of `HasScalarDiffusivity`. -/
theorem hasScalarDiffusivity_def (M : DiffusiveMedium d) (D_sc σ_sc dPrim : ℝ → ℝ) :
    HasScalarDiffusivity M D_sc σ_sc dPrim =
      ((∀ r ∈ M.densityRange, M.diffusivity r = D_sc r • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      (∀ r ∈ M.densityRange, M.mobility r = σ_sc r • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      (∀ r ∈ M.densityRange, HasDerivAt dPrim (D_sc r) r)) := by
  rfl

/-- Characterization of `HasScalarDiffusivity`. -/
@[simp, grind =]
theorem hasScalarDiffusivity_iff {M : DiffusiveMedium d} {D_sc σ_sc dPrim : ℝ → ℝ} :
    HasScalarDiffusivity M D_sc σ_sc dPrim ↔
      (∀ r ∈ M.densityRange, M.diffusivity r = D_sc r • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      (∀ r ∈ M.densityRange, M.mobility r = σ_sc r • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      (∀ r ∈ M.densityRange, HasDerivAt dPrim (D_sc r) r) := by
  rfl

/-- Scalar diffusivity matrix projection from `HasScalarDiffusivity`. -/
theorem HasScalarDiffusivity.diffusivity_eq {M : DiffusiveMedium d} {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim) {r : ℝ} (hr : r ∈ M.densityRange) :
    M.diffusivity r = D_sc r • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  (hasScalarDiffusivity_iff.mp hsc).1 r hr

/-- Scalar mobility matrix projection from `HasScalarDiffusivity`. -/
theorem HasScalarDiffusivity.mobility_eq {M : DiffusiveMedium d} {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim) {r : ℝ} (hr : r ∈ M.densityRange) :
    M.mobility r = σ_sc r • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  (hasScalarDiffusivity_iff.mp hsc).2.1 r hr

/-- Primitive-derivative projection `dPrim'(r) = D_sc(r)` from `HasScalarDiffusivity`. -/
theorem HasScalarDiffusivity.hasDerivAt_dPrim {M : DiffusiveMedium d} {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim) {r : ℝ} (hr : r ∈ M.densityRange) :
    HasDerivAt dPrim (D_sc r) r :=
  (hasScalarDiffusivity_iff.mp hsc).2.2 r hr

private lemma toEuclideanLin_smul_one (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (c • (1 : Matrix (Fin d) (Fin d) ℝ)) v = c • v := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- Action of `M.diffusivity r` on `EuclideanSpace ℝ (Fin d)` under `HasScalarDiffusivity`. -/
theorem HasScalarDiffusivity.toEuclideanLin_diffusivity {M : DiffusiveMedium d}
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {r : ℝ} (hr : r ∈ M.densityRange) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M.diffusivity r) v = D_sc r • v := by
  rw [hsc.diffusivity_eq hr, toEuclideanLin_smul_one]

/-- Action of `M.mobility r` on `EuclideanSpace ℝ (Fin d)` under `HasScalarDiffusivity`. -/
theorem HasScalarDiffusivity.toEuclideanLin_mobility {M : DiffusiveMedium d}
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {r : ℝ} (hr : r ∈ M.densityRange) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M.mobility r) v = σ_sc r • v := by
  rw [hsc.mobility_eq hr, toEuclideanLin_smul_one]

private lemma scalar_pos_of_posDef_smul_one {c : ℝ} (hd : 0 < d)
    (hpos : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef) : 0 < c := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : Fin d → ℝ := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 i₀
    simp [e₀] at h1
  have hq := hpos.dotProduct_mulVec_pos he₀
  simpa [e₀, Matrix.smul_mulVec, dotProduct_smul] using hq

/-- Strict convexity `f''(r) > 0` of the free energy on `M.densityRange` for any diffusive medium,
derived from positive definiteness of `D(r)` and `σ(r)` and the local Einstein relation. -/
theorem IsDiffusiveMedium.freeEnergySecondDeriv_pos {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {r : ℝ} (hr : r ∈ M.densityRange) :
    0 < freeEnergySecondDeriv M r := by
  let i₀ : Fin d := ⟨0, hM.isBoundedLipschitzDomain.dim_pos⟩
  let e₀ : Fin d → ℝ := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 i₀
    simp [e₀] at h1
  have hD : 0 < star e₀ ⬝ᵥ (M.diffusivity r *ᵥ e₀) :=
    (hM.posDef_diffusivity hr).dotProduct_mulVec_pos he₀
  have hσ : 0 < star e₀ ⬝ᵥ (M.mobility r *ᵥ e₀) :=
    (hM.posDef_mobility hr).dotProduct_mulVec_pos he₀
  rw [hasEinsteinRelation_iff.mp hM.hasEinsteinRelation r hr, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul] at hD
  exact pos_of_mul_pos_left hD hσ.le

/-- Scalar diffusivity `D(r) = D_sc(r) • 1` automatically forces scalar mobility
`σ(r) = (D_sc(r) / f''(r)) • 1` via the local Einstein relation. -/
theorem mobility_eq_scalar_of_diffusivity_eq_scalar {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {D_sc : ℝ → ℝ}
    (hD : ∀ r ∈ M.densityRange, M.diffusivity r = D_sc r • (1 : Matrix (Fin d) (Fin d) ℝ))
    {r : ℝ} (hr : r ∈ M.densityRange) :
    M.mobility r = (D_sc r / freeEnergySecondDeriv M r) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hf'' : freeEnergySecondDeriv M r ≠ 0 := (hM.freeEnergySecondDeriv_pos hr).ne'
  have hein := hasEinsteinRelation_iff.mp hM.hasEinsteinRelation r hr
  rw [hD r hr] at hein
  calc M.mobility r
    _ = (freeEnergySecondDeriv M r)⁻¹ • (freeEnergySecondDeriv M r • M.mobility r) := by
        rw [inv_smul_smul₀ hf'']
    _ = (freeEnergySecondDeriv M r)⁻¹ • (D_sc r • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [← hein]
    _ = (D_sc r / freeEnergySecondDeriv M r) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [smul_smul, div_eq_inv_mul]

/-- Constructor for `HasScalarDiffusivity` from scalar diffusivity alone: in any diffusive medium,
scalar diffusivity `D(r) = D_sc(r) • 1` and `dPrim' = D_sc` automatically yield scalar mobility
with `σ_sc(r) = D_sc(r) / f''(r)`. -/
theorem hasScalarDiffusivity_of_scalar_matrix {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {D_sc dPrim : ℝ → ℝ}
    (hD : ∀ r ∈ M.densityRange, M.diffusivity r = D_sc r • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hd : ∀ r ∈ M.densityRange, HasDerivAt dPrim (D_sc r) r) :
    HasScalarDiffusivity M D_sc (fun r ↦ D_sc r / freeEnergySecondDeriv M r) dPrim :=
  hasScalarDiffusivity_iff.mpr
    ⟨hD, fun _ hr ↦ mobility_eq_scalar_of_diffusivity_eq_scalar hM hD hr, hd⟩

/-- Strict positivity `D_sc(r) > 0` for `r ∈ M.densityRange`. -/
theorem HasScalarDiffusivity.diffusivity_pos {M : DiffusiveMedium d} {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim) (hM : IsDiffusiveMedium M)
    {r : ℝ} (hr : r ∈ M.densityRange) : 0 < D_sc r := by
  have hp := hM.posDef_diffusivity hr
  rw [hsc.diffusivity_eq hr] at hp
  exact scalar_pos_of_posDef_smul_one hM.isBoundedLipschitzDomain.dim_pos hp

/-- Strict positivity `σ_sc(r) > 0` for `r ∈ M.densityRange`. -/
theorem HasScalarDiffusivity.mobility_pos {M : DiffusiveMedium d} {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim) (hM : IsDiffusiveMedium M)
    {r : ℝ} (hr : r ∈ M.densityRange) : 0 < σ_sc r := by
  have hp := hM.posDef_mobility hr
  rw [hsc.mobility_eq hr] at hp
  exact scalar_pos_of_posDef_smul_one hM.isBoundedLipschitzDomain.dim_pos hp

/-- Scalar Einstein relation `D_sc(r) = f''(r) * σ_sc(r)` on `M.densityRange`. -/
theorem HasScalarDiffusivity.einstein_scalar {M : DiffusiveMedium d} {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim) (hM : IsDiffusiveMedium M)
    {r : ℝ} (hr : r ∈ M.densityRange) :
    D_sc r = freeEnergySecondDeriv M r * σ_sc r := by
  let i₀ : Fin d := ⟨0, hM.isBoundedLipschitzDomain.dim_pos⟩
  have hein := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i₀ i₀)
    (hasEinsteinRelation_iff.mp hM.hasEinsteinRelation r hr)
  rw [hsc.diffusivity_eq hr, hsc.mobility_eq hr] at hein
  simpa using hein

/-- Action of the inverse mobility `(M.mobility r)⁻¹` under `HasScalarDiffusivity`. -/
theorem HasScalarDiffusivity.toEuclideanLin_mobility_inv {M : DiffusiveMedium d}
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hM : IsDiffusiveMedium M) {r : ℝ} (hr : r ∈ M.densityRange)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M.mobility r)⁻¹ v = (σ_sc r)⁻¹ • v := by
  have hσ : σ_sc r ≠ 0 := (hsc.mobility_pos hM hr).ne'
  have hmul : Matrix.toEuclideanLin (M.mobility r) ((σ_sc r)⁻¹ • v) = v := by
    rw [hsc.toEuclideanLin_mobility hr, smul_inv_smul₀ hσ]
  simpa [hmul] using
    posDef_toEuclideanLin_inv_cancel_left (hM.posDef_mobility hr) ((σ_sc r)⁻¹ • v)

/-- `C¹` regularity of `D_sc` on `M.densityRange`. -/
theorem HasScalarDiffusivity.contDiffOn_diffusivity_scalar {M : DiffusiveMedium d}
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hM : IsDiffusiveMedium M) : ContDiffOn ℝ 1 D_sc M.densityRange := by
  let i₀ : Fin d := ⟨0, hM.isBoundedLipschitzDomain.dim_pos⟩
  refine (hM.contDiffOn_diffusivity i₀ i₀).congr fun r hr ↦ ?_
  simpa using congrArg (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i₀ i₀) (hsc.diffusivity_eq hr).symm

/-- `C¹` regularity of `σ_sc` on `M.densityRange`. -/
theorem HasScalarDiffusivity.contDiffOn_mobility_scalar {M : DiffusiveMedium d}
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hM : IsDiffusiveMedium M) : ContDiffOn ℝ 1 σ_sc M.densityRange := by
  let i₀ : Fin d := ⟨0, hM.isBoundedLipschitzDomain.dim_pos⟩
  refine (hM.contDiffOn_mobility i₀ i₀).congr fun r hr ↦ ?_
  simpa using congrArg (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i₀ i₀) (hsc.mobility_eq hr).symm

/-- `C¹` regularity of the primitive `dPrim` on `M.densityRange`. -/
theorem HasScalarDiffusivity.contDiffOn_dPrim {M : DiffusiveMedium d}
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hM : IsDiffusiveMedium M) : ContDiffOn ℝ 1 dPrim M.densityRange := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hM.isOpen_densityRange]
  refine ⟨fun r hr ↦ (hsc.hasDerivAt_dPrim hr).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  refine ((hsc.contDiffOn_diffusivity_scalar hM).of_le zero_le_one).congr fun r hr ↦ ?_
  exact (hsc.hasDerivAt_dPrim hr).deriv

/-- Strict monotonicity of `dPrim` on `M.densityRange` when `M.densityRange` is convex. -/
theorem HasScalarDiffusivity.strictMonoOn_dPrim {M : DiffusiveMedium d}
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hM : IsDiffusiveMedium M) (hconv : Convex ℝ M.densityRange) :
    StrictMonoOn dPrim M.densityRange := by
  refine strictMonoOn_of_deriv_pos hconv
    (fun r hr ↦ (hsc.hasDerivAt_dPrim hr).differentiableAt.continuousAt.continuousWithinAt)
    fun r hr ↦ ?_
  have hr' : r ∈ M.densityRange := interior_subset hr
  rw [(hsc.hasDerivAt_dPrim hr').deriv]
  exact hsc.diffusivity_pos hM hr'

/-- On a convex `M.densityRange`, `dPrim r₁ ≠ dPrim r₂ ↔ r₁ ≠ r₂`. -/
theorem HasScalarDiffusivity.dPrim_ne_dPrim_iff {M : DiffusiveMedium d}
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hM : IsDiffusiveMedium M) (hconv : Convex ℝ M.densityRange)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ M.densityRange) (hr₂ : r₂ ∈ M.densityRange) :
    dPrim r₁ ≠ dPrim r₂ ↔ r₁ ≠ r₂ :=
  (hsc.strictMonoOn_dPrim hM hconv).injOn.ne_iff hr₁ hr₂

/-- Chain rule `HasGradientAt` for `dPrim ∘ F`. -/
theorem HasScalarDiffusivity.hasGradientAt_dPrim_comp {M : DiffusiveMedium d}
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) (hr : F x ∈ M.densityRange) :
    HasGradientAt (dPrim ∘ F) (D_sc (F x) • ∇ F x) x := by
  rw [HasGradientAt, HasGradientAtFilter, map_smul]
  exact (hsc.hasDerivAt_dPrim hr).comp_hasFDerivAt x hF.hasGradientAt.hasFDerivAt

/-- Chain rule `∇ (dPrim ∘ F)(x) = D_sc(F(x)) • ∇F(x)`. -/
theorem gradient_dPrim_comp_eq_diffusivity_grad {M : DiffusiveMedium d}
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) (hr : F x ∈ M.densityRange) :
    ∇ (dPrim ∘ F) x = D_sc (F x) • ∇ F x :=
  (hsc.hasGradientAt_dPrim_comp hF hr).gradient

/-- Einstein chain-rule identity `∇ (dPrim ∘ F)(x) = σ_sc(F(x)) • ∇(f' ∘ F)(x)`. -/
theorem gradient_dPrim_eq_mobility_grad_freeEnergyDeriv {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hmaps : MapsTo F U M.densityRange) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    ∇ (dPrim ∘ F) x = σ_sc (F x) • ∇ (fun z ↦ freeEnergyDeriv M (F z)) x := by
  have hF_diff : DifferentiableAt ℝ F x :=
    (hF.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  rw [gradient_dPrim_comp_eq_diffusivity_grad hsc hF_diff (hmaps hx),
    gradient_freeEnergyDeriv_comp hM hF_diff (hmaps hx),
    hsc.einstein_scalar hM (hmaps hx), mul_comm, mul_smul]

/-- Zero-field macroscopic current identity `J_0(F)(x) = -σ_sc(F(x)) • ∇(f' ∘ F)(x)`. -/
theorem current_zero_eq_neg_mobility_grad_freeEnergyDeriv {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) (hr : F x ∈ M.densityRange) :
    current M 0 F x = -(σ_sc (F x) • ∇ (fun z ↦ freeEnergyDeriv M (F z)) x) := by
  rw [current_apply, Pi.zero_apply, map_zero, add_zero,
    ← mobility_grad_freeEnergyDeriv_eq_diffusivity_grad hM hF hr,
    hsc.toEuclideanLin_mobility hr]

end ScalarDiffusivity

/-! ### 2. Auxiliary Elliptic PDE and Hamilton–Jacobi Representation -/

section AuxQuasiPotentialPDE

variable {d : ℕ}

/-- Division-free multiplicative form of the auxiliary elliptic boundary-value problem, valid
unconditionally even where `d(ρ) = d(F)`:
`(d(ρ) - d(F)) Δ f'(F) + (σ(ρ) - σ(F)) ‖∇ f'(F)‖² = 0` in `Ω` and
`(d(ρ) - d(F)) ∇ f'(F) · n = κ ℳ^{bd}_{λ, ρ}(f'(ρ) - f'(F))` on `∂Ω`. -/
def SolvesAuxQuasiPotentialPDE (M : DiffusiveMedium d) (σ_sc dPrim : ℝ → ℝ)
    (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ M.domain,
    (dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
      (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ∧
  (∀ y ∈ frontier M.domain,
    (dPrim (rho y) - dPrim (F y)) *
      ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
      M.kappa y * bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y)))

/-- Definitional expansion of `SolvesAuxQuasiPotentialPDE`. -/
theorem solvesAuxQuasiPotentialPDE_def (M : DiffusiveMedium d) (σ_sc dPrim : ℝ → ℝ)
    (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesAuxQuasiPotentialPDE M σ_sc dPrim lam rho F =
      ((∀ x ∈ M.domain,
        (dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
          (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ∧
      (∀ y ∈ frontier M.domain,
        (dPrim (rho y) - dPrim (F y)) *
          ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
          M.kappa y *
            bdMoment M (lam y) (rho y)
              (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y)))) := by
  rfl

/-- Characterization of `SolvesAuxQuasiPotentialPDE`. -/
@[simp, grind =]
theorem solvesAuxQuasiPotentialPDE_iff {M : DiffusiveMedium d} {σ_sc dPrim : ℝ → ℝ}
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ} :
    SolvesAuxQuasiPotentialPDE M σ_sc dPrim lam rho F ↔
      (∀ x ∈ M.domain,
        (dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
          (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ∧
      (∀ y ∈ frontier M.domain,
        (dPrim (rho y) - dPrim (F y)) *
          ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
          M.kappa y *
            bdMoment M (lam y) (rho y)
              (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) := by
  rfl

/-- Divided form of the auxiliary elliptic boundary-value problem:
`Δ f'(F) + ((σ(ρ) - σ(F)) / (d(ρ) - d(F))) ‖∇ f'(F)‖² = 0` in `Ω` together with the boundary
condition `(d(ρ) - d(F)) ∇ f'(F) · n = κ ℳ^{bd}_{λ, ρ}(f'(ρ) - f'(F))` on `∂Ω`. -/
def SolvesAuxQuasiPotentialPDEDiv (M : DiffusiveMedium d) (σ_sc dPrim : ℝ → ℝ)
    (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ M.domain,
    (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
      ((σ_sc (rho x) - σ_sc (F x)) / (dPrim (rho x) - dPrim (F x))) *
        ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ∧
  (∀ y ∈ frontier M.domain,
    (dPrim (rho y) - dPrim (F y)) *
      ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
      M.kappa y * bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y)))

/-- Definitional expansion of `SolvesAuxQuasiPotentialPDEDiv`. -/
theorem solvesAuxQuasiPotentialPDEDiv_def (M : DiffusiveMedium d) (σ_sc dPrim : ℝ → ℝ)
    (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesAuxQuasiPotentialPDEDiv M σ_sc dPrim lam rho F =
      ((∀ x ∈ M.domain,
        (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
          ((σ_sc (rho x) - σ_sc (F x)) / (dPrim (rho x) - dPrim (F x))) *
            ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ∧
      (∀ y ∈ frontier M.domain,
        (dPrim (rho y) - dPrim (F y)) *
          ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
          M.kappa y *
            bdMoment M (lam y) (rho y)
              (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y)))) := by
  rfl

/-- Characterization of `SolvesAuxQuasiPotentialPDEDiv`. -/
@[simp, grind =]
theorem solvesAuxQuasiPotentialPDEDiv_iff {M : DiffusiveMedium d} {σ_sc dPrim : ℝ → ℝ}
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ} :
    SolvesAuxQuasiPotentialPDEDiv M σ_sc dPrim lam rho F ↔
      (∀ x ∈ M.domain,
        (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
          ((σ_sc (rho x) - σ_sc (F x)) / (dPrim (rho x) - dPrim (F x))) *
            ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ∧
      (∀ y ∈ frontier M.domain,
        (dPrim (rho y) - dPrim (F y)) *
          ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
          M.kappa y *
            bdMoment M (lam y) (rho y)
              (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) := by
  rfl

/-- Whenever `d(ρ(x)) ≠ d(F(x))` throughout `M.domain`, the divided PDE
`SolvesAuxQuasiPotentialPDEDiv` is equivalent to the multiplicative PDE
`SolvesAuxQuasiPotentialPDE`. -/
theorem solvesAuxQuasiPotentialPDEDiv_iff_solvesAuxQuasiPotentialPDE
    {M : DiffusiveMedium d} {σ_sc dPrim : ℝ → ℝ}
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : ∀ x ∈ M.domain, dPrim (rho x) ≠ dPrim (F x)) :
    SolvesAuxQuasiPotentialPDEDiv M σ_sc dPrim lam rho F ↔
      SolvesAuxQuasiPotentialPDE M σ_sc dPrim lam rho F := by
  simp only [solvesAuxQuasiPotentialPDEDiv_iff, solvesAuxQuasiPotentialPDE_iff]
  refine and_congr_left fun _ ↦ forall₂_congr fun x hx ↦ ?_
  have hsub : dPrim (rho x) - dPrim (F x) ≠ 0 := sub_ne_zero.mpr (hd x hx)
  constructor
  · intro h
    have hm := congrArg (fun t ↦ (dPrim (rho x) - dPrim (F x)) * t) h
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hsub] at hm
    exact hm
  · intro h
    apply mul_left_cancel₀ hsub
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hsub]
    exact h

private lemma contDiffOn_gradient_of_contDiffOn_two
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 2 g U) :
    ContDiffOn ℝ 1 (∇ g) U := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by norm_num)
  have heq : ∇ g = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ g x) := by
    ext x; rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
    |>.contDiff).comp_contDiffOn hfd

private lemma continuousOn_gradient_of_contDiffOn_one
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    ContinuousOn (∇ g) U := fun x hx ↦ by
  have hfc : ContinuousAt (fderiv ℝ g) x :=
    (hg.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.continuousAt.comp
    hfc).continuousWithinAt

private lemma continuousOn_laplacian_of_contDiffOn_two
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 2 g U) :
    ContinuousOn (Δ g) U := by
  let X := EuclideanSpace ℝ (Fin d)
  let φ := ∇ g
  have hφ : ContDiffOn ℝ 1 φ U := contDiffOn_gradient_of_contDiffOn_two hU hg
  have hfd : ContinuousOn (fderiv ℝ φ) U := fun _ hx ↦
    ((hφ.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  let b := stdOrthonormalBasis ℝ X
  have heq : Δ g = fun x ↦ ∑ i, ⟪b i, (fderiv ℝ φ x) (b i)⟫_ℝ := funext fun x ↦ by
    rw [laplacian_eq_divergence_gradient, divergence_def,
      LinearMap.trace_eq_sum_inner (fderiv ℝ φ x : X →ₗ[ℝ] X) b]
    rfl
  rw [heq]
  exact continuousOn_finsetSum _ fun i _ ↦ continuous_inner.comp_continuousOn
    (continuousOn_const.prodMk (hfd.clm_apply continuousOn_const))

/-- Bulk Hamiltonian Green-identity decomposition at `E = 0` and `Γ = f' ∘ ρ - f' ∘ F`,
valid prior to imposing any boundary equation on `F`. -/
theorem bulkHamiltonian_zero_field_sub_freeEnergyDeriv_eq (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps_rho : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 1 F U) (hmaps_F : MapsTo F U M.densityRange)
    (hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U) :
    bulkHamiltonian M 0 rho (fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x)) =
      (∫ x in M.domain,
          (dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x) -
        (∫ y, (dPrim (rho y) - dPrim (F y)) *
            ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
        ∫ x in M.domain,
          (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 := by
  let X := EuclideanSpace ℝ (Fin d)
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  let f : X → ℝ := fun z ↦ dPrim (rho z) - dPrim (F z)
  let gF : X → ℝ := fun z ↦ freeEnergyDeriv M (F z)
  let φ : X → X := ∇ gF
  let Γ : X → ℝ := fun z ↦ freeEnergyDeriv M (rho z) - freeEnergyDeriv M (F z)
  have hd_cd : ContDiffOn ℝ 1 dPrim M.densityRange := hsc.contDiffOn_dPrim hM
  have hf_cd : ContDiffOn ℝ 1 f U := (hd_cd.comp hrho hmaps_rho).sub (hd_cd.comp hF hmaps_F)
  have hφ_cd : ContDiffOn ℝ 1 φ U := contDiffOn_gradient_of_contDiffOn_two hU hfF
  have hσ_cont : ContinuousOn σ_sc M.densityRange :=
    (hsc.contDiffOn_mobility_scalar hM).continuousOn
  have hpt : EqOn
      (fun x ↦ -⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x), ∇ Γ x⟫_ℝ +
        ⟪Matrix.toEuclideanLin (M.mobility (rho x)) ((0 : X → X) x + ∇ Γ x), ∇ Γ x⟫_ℝ)
      (fun x ↦ -⟪∇ f x, φ x⟫_ℝ + (σ_sc (rho x) - σ_sc (F x)) * ‖φ x‖ ^ 2) M.domain := by
    intro x hx
    have hxU : x ∈ U := hΩU (subset_closure hx)
    have hd_rho : DifferentiableAt ℝ rho x :=
      (hrho.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
    have hd_F : DifferentiableAt ℝ F x :=
      (hF.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
    have hg_rho := hasGradientAt_freeEnergyDeriv_comp hM hd_rho (hmaps_rho hxU)
    have hg_F := hasGradientAt_freeEnergyDeriv_comp hM hd_F (hmaps_F hxU)
    have hgradΓ : ∇ Γ x = ∇ (fun z ↦ freeEnergyDeriv M (rho z)) x - φ x := by
      have hsub : HasGradientAt Γ
          (freeEnergySecondDeriv M (rho x) • ∇ rho x -
            freeEnergySecondDeriv M (F x) • ∇ F x) x := by
        rw [HasGradientAt, HasGradientAtFilter, map_sub]
        exact hg_rho.hasFDerivAt.sub hg_F.hasFDerivAt
      dsimp only [φ, gF]
      rw [hsub.gradient, hg_rho.gradient, hg_F.gradient]
    have hgradf : ∇ f x = ∇ (dPrim ∘ rho) x - ∇ (dPrim ∘ F) x := by
      have hd1 := hsc.hasGradientAt_dPrim_comp hd_rho (hmaps_rho hxU)
      have hd2 := hsc.hasGradientAt_dPrim_comp hd_F (hmaps_F hxU)
      have hsub : HasGradientAt f (D_sc (rho x) • ∇ rho x - D_sc (F x) • ∇ F x) x := by
        rw [HasGradientAt, HasGradientAtFilter, map_sub]
        exact hd1.hasFDerivAt.sub hd2.hasFDerivAt
      rw [hsub.gradient, hd1.gradient, hd2.gradient]
    dsimp only [φ, gF] at hgradΓ ⊢
    rw [Pi.zero_apply, zero_add,
      ← mobility_grad_freeEnergyDeriv_eq_diffusivity_grad hM hd_rho (hmaps_rho hxU),
      hsc.toEuclideanLin_mobility (hmaps_rho hxU),
      hsc.toEuclideanLin_mobility (hmaps_rho hxU), hgradΓ, hgradf,
      gradient_dPrim_eq_mobility_grad_freeEnergyDeriv hM hsc hU hrho hmaps_rho hxU,
      gradient_dPrim_eq_mobility_grad_freeEnergyDeriv hM hsc hU hF hmaps_F hxU,
      real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_left,
      inner_sub_right, inner_sub_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left,
      real_inner_comm (∇ (fun z ↦ freeEnergyDeriv M (F z)) x)
        (∇ (fun z ↦ freeEnergyDeriv M (rho z)) x),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hint1 : IntegrableOn (fun x ↦ -⟪∇ f x, φ x⟫_ℝ) M.domain := by
    have hc : ContinuousOn (fun x ↦ -⟪∇ f x, φ x⟫_ℝ) U :=
      (continuous_inner.comp_continuousOn
        ((continuousOn_gradient_of_contDiffOn_one hU hf_cd).prodMk hφ_cd.continuousOn)).neg
    exact (hc.mono hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ (σ_sc (rho x) - σ_sc (F x)) * ‖φ x‖ ^ 2) M.domain := by
    have hc : ContinuousOn (fun x ↦ (σ_sc (rho x) - σ_sc (F x)) * ‖φ x‖ ^ 2) U :=
      ((hσ_cont.comp hrho.continuousOn hmaps_rho).sub
        (hσ_cont.comp hF.continuousOn hmaps_F)).mul (hφ_cd.continuousOn.norm.pow 2)
    exact (hc.mono hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hgg := hΩ.integral_inner_gradient_add_mul_trace_eq_surface hU hΩU hf_cd hφ_cd
  have hlap_eq : (∫ x in M.domain, f x * LinearMap.trace ℝ X
        (fderiv ℝ φ x : X →ₗ[ℝ] X)) =
      ∫ x in M.domain, f x * (Δ gF) x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
      rw [← divergence_def, ← laplacian_eq_divergence_gradient]
  have hsurf_eq : (∫ y, f y *
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens X) M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
      ∫ y, f y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [outerUnitNormal_def])
  rw [hlap_eq, hsurf_eq] at hgg
  rw [bulkHamiltonian_def, setIntegral_congr_fun hΩ.isOpen.measurableSet hpt,
    integral_add hint1 hint2, integral_neg]
  linarith

/-- Intermediate Hamiltonian identity: when `F` satisfies the boundary condition
`(d(ρ) - d(F)) ∇ f'(F) · n = κ ℳ^{bd}_{λ, ρ}(f'(ρ) - f'(F))` on `∂Ω`, the total Hamiltonian at
`E = 0` and `Γ = f' ∘ ρ - f' ∘ F` equals
`∫_Ω (d(ρ) - d(F)) Δ f'(F) dx + ∫_Ω (σ(ρ) - σ(F)) ‖∇ f'(F)‖² dx`. -/
theorem hamiltonian_zero_field_sub_freeEnergyDeriv_eq (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps_rho : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 1 F U) (hmaps_F : MapsTo F U M.densityRange)
    (hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U)
    (hbc : ∀ y ∈ frontier M.domain,
      (dPrim (rho y) - dPrim (F y)) *
        ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
        M.kappa y *
          bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) :
    hamiltonian M 0 lam rho (fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x)) =
      (∫ x in M.domain,
          (dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x) +
        ∫ x in M.domain,
          (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 := by
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hsurf : (∫ y, (dPrim (rho y) - dPrim (F y)) *
        ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
      bdHamiltonian M lam rho (fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x)) := by
    rw [bdHamiltonian_def]
    refine integral_congr_ae (hfr_ae.mono fun y hy ↦ ?_)
    dsimp only
    rw [hbc y hy, mul_comm]
  rw [hamiltonian_def,
    bulkHamiltonian_zero_field_sub_freeEnergyDeriv_eq M hM hsc hU hΩU hrho hmaps_rho hF hmaps_F
      hfF,
    hsurf]
  ring

/-- Vanishing of `hamiltonian M 0 lam rho (f' ∘ ρ - f' ∘ F)` for a solution `F` of
`SolvesAuxQuasiPotentialPDE`. -/
theorem hamiltonian_eq_zero_of_solvesAuxQuasiPotentialPDE (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps_rho : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 1 F U) (hmaps_F : MapsTo F U M.densityRange)
    (hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U)
    (hpde : SolvesAuxQuasiPotentialPDE M σ_sc dPrim lam rho F) :
    hamiltonian M 0 lam rho (fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x)) = 0 := by
  obtain ⟨hbulk, hbc⟩ := solvesAuxQuasiPotentialPDE_iff.mp hpde
  have hKc := hM.isCompact_closure_domain
  have hd_cont : ContinuousOn dPrim M.densityRange := (hsc.contDiffOn_dPrim hM).continuousOn
  have hσ_cont : ContinuousOn σ_sc M.densityRange :=
    (hsc.contDiffOn_mobility_scalar hM).continuousOn
  have hφ_cont : ContinuousOn (∇ (fun z ↦ freeEnergyDeriv M (F z))) U :=
    (contDiffOn_gradient_of_contDiffOn_two hU hfF).continuousOn
  have hlap_cont : ContinuousOn (Δ (fun z ↦ freeEnergyDeriv M (F z))) U :=
    continuousOn_laplacian_of_contDiffOn_two hU hfF
  have hint1 : IntegrableOn
      (fun x ↦ (dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x)
      M.domain := by
    have hc : ContinuousOn
        (fun x ↦ (dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x) U :=
      ((hd_cont.comp hrho.continuousOn hmaps_rho).sub
        (hd_cont.comp hF.continuousOn hmaps_F)).mul hlap_cont
    exact (hc.mono hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hint2 : IntegrableOn
      (fun x ↦ (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2)
      M.domain := by
    have hc : ContinuousOn
        (fun x ↦ (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2) U :=
      ((hσ_cont.comp hrho.continuousOn hmaps_rho).sub
        (hσ_cont.comp hF.continuousOn hmaps_F)).mul (hφ_cont.norm.pow 2)
    exact (hc.mono hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  rw [hamiltonian_zero_field_sub_freeEnergyDeriv_eq M hM hsc hU hΩU hrho hmaps_rho hF hmaps_F hfF
    hbc, ← integral_add hint1 hint2]
  have hzero : EqOn
      (fun x ↦ (dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
        (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2)
      (fun _ ↦ (0 : ℝ)) M.domain := fun x hx ↦ hbulk x hx
  rw [setIntegral_congr_fun hM.isBoundedLipschitzDomain.isOpen.measurableSet hzero, integral_zero]

/-- At vanishing external field `E = 0` with scalar diffusivity, `VDeriv(ρ) = f'(ρ) - f'(F)`
solves the stationary Hamilton–Jacobi equation at `ρ` whenever `F` solves
`SolvesAuxQuasiPotentialPDE`. -/
theorem solvesHamiltonJacobi_of_solvesAuxQuasiPotentialPDE (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps_rho : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 1 F U) (hmaps_F : MapsTo F U M.densityRange)
    (hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U)
    (hpde : SolvesAuxQuasiPotentialPDE M σ_sc dPrim lam rho F)
    (hV : VDeriv rho = fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x)) :
    SolvesHamiltonJacobi M 0 lam VDeriv rho := by
  rw [solvesHamiltonJacobi_iff, hV]
  exact hamiltonian_eq_zero_of_solvesAuxQuasiPotentialPDE M hM hsc hU hΩU hrho hmaps_rho hF
    hmaps_F hfF hpde

/-- Divided-equation form of the Hamilton–Jacobi representation: if `d(ρ(x)) ≠ d(F(x))` on
`M.domain` and `F` solves `SolvesAuxQuasiPotentialPDEDiv`, then `VDeriv(ρ) = f'(ρ) - f'(F)`
solves the stationary Hamilton–Jacobi equation at `ρ`. -/
theorem solvesHamiltonJacobi_of_solvesAuxQuasiPotentialPDEDiv (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps_rho : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 1 F U) (hmaps_F : MapsTo F U M.densityRange)
    (hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U)
    (hd : ∀ x ∈ M.domain, dPrim (rho x) ≠ dPrim (F x))
    (hpde : SolvesAuxQuasiPotentialPDEDiv M σ_sc dPrim lam rho F)
    (hV : VDeriv rho = fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x)) :
    SolvesHamiltonJacobi M 0 lam VDeriv rho :=
  solvesHamiltonJacobi_of_solvesAuxQuasiPotentialPDE M hM hsc hU hΩU hrho hmaps_rho hF hmaps_F hfF
    ((solvesAuxQuasiPotentialPDEDiv_iff_solvesAuxQuasiPotentialPDE hd).mp hpde) hV

end AuxQuasiPotentialPDE

/-! ### 3. Boundary Condition Coincidence and Autonomous Bulk Reductions -/

section BoundaryCoincidenceAndAutonomy

variable {d : ℕ}

/-- When `d(ρ(y)) ≠ d(F(y))`, the auxiliary boundary condition at `y` is equivalent to
`J_0(F)(y) · n(y) = -κ(y) (σ(F(y)) / (d(ρ(y)) - d(F(y)))) ℳ^{bd}_{λ(y), ρ(y)}(f'(ρ(y)) - f'(F(y)))`.
-/
theorem auxBoundary_iff_current_normal {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F y) (hFy : F y ∈ M.densityRange)
    (hd : dPrim (rho y) ≠ dPrim (F y)) :
    ((dPrim (rho y) - dPrim (F y)) *
        ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
      M.kappa y *
        bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) ↔
    (⟪current M 0 F y, outerUnitNormal M.domain y⟫_ℝ =
      -M.kappa y * (σ_sc (F y) / (dPrim (rho y) - dPrim (F y))) *
        bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) := by
  have hσ : σ_sc (F y) ≠ 0 := (hsc.mobility_pos hM hFy).ne'
  have hsub : dPrim (rho y) - dPrim (F y) ≠ 0 := sub_ne_zero.mpr hd
  rw [current_zero_eq_neg_mobility_grad_freeEnergyDeriv hM hsc hF hFy, inner_neg_left,
    real_inner_smul_left]
  constructor
  · intro h
    apply mul_left_cancel₀ hsub
    calc (dPrim (rho y) - dPrim (F y)) *
          -(σ_sc (F y) * ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ)
      _ = -σ_sc (F y) * ((dPrim (rho y) - dPrim (F y)) *
            ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ) := by ring
      _ = -σ_sc (F y) * (M.kappa y *
            bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) := by
          rw [h]
      _ = (dPrim (rho y) - dPrim (F y)) *
          (-M.kappa y * (σ_sc (F y) / (dPrim (rho y) - dPrim (F y))) *
            bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) := by
          field_simp [hsub]
  · intro h
    apply mul_left_cancel₀ hσ
    have hm := congrArg (fun t ↦ -(dPrim (rho y) - dPrim (F y)) * t) h
    have hL : -(dPrim (rho y) - dPrim (F y)) *
          -(σ_sc (F y) * ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ) =
        σ_sc (F y) * ((dPrim (rho y) - dPrim (F y)) *
          ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ) := by ring
    have hR : -(dPrim (rho y) - dPrim (F y)) *
          (-M.kappa y * (σ_sc (F y) / (dPrim (rho y) - dPrim (F y))) *
            bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) =
        σ_sc (F y) * (M.kappa y *
          bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) := by
      field_simp [hsub]
    rw [hL, hR] at hm
    exact hm

/-- Division-safe multiplicative boundary coincidence relation:
`σ_sc(p) * ℳ^{bd}_{μ, ϱ}(f'(ϱ) - f'(p)) = (d(ϱ) - d(p)) * (ℳ^{bd}_{μ, p})'(0)` for all
`μ ∈ M.potentialRange` and `ϱ, p ∈ M.densityRange`. -/
def HasBoundaryCoincidenceRelation (M : DiffusiveMedium d) (σ_sc dPrim : ℝ → ℝ) : Prop :=
  ∀ μ ∈ M.potentialRange, ∀ ϱ ∈ M.densityRange, ∀ p ∈ M.densityRange,
    σ_sc p * bdMoment M μ ϱ (freeEnergyDeriv M ϱ - freeEnergyDeriv M p) =
      (dPrim ϱ - dPrim p) * bdMomentDerivP M μ p 0

/-- Definitional expansion of `HasBoundaryCoincidenceRelation`. -/
theorem hasBoundaryCoincidenceRelation_def (M : DiffusiveMedium d) (σ_sc dPrim : ℝ → ℝ) :
    HasBoundaryCoincidenceRelation M σ_sc dPrim =
      (∀ μ ∈ M.potentialRange, ∀ ϱ ∈ M.densityRange, ∀ p ∈ M.densityRange,
        σ_sc p * bdMoment M μ ϱ (freeEnergyDeriv M ϱ - freeEnergyDeriv M p) =
          (dPrim ϱ - dPrim p) * bdMomentDerivP M μ p 0) := by
  rfl

/-- Characterization of `HasBoundaryCoincidenceRelation`. -/
@[simp, grind =]
theorem hasBoundaryCoincidenceRelation_iff {M : DiffusiveMedium d} {σ_sc dPrim : ℝ → ℝ} :
    HasBoundaryCoincidenceRelation M σ_sc dPrim ↔
      ∀ μ ∈ M.potentialRange, ∀ ϱ ∈ M.densityRange, ∀ p ∈ M.densityRange,
        σ_sc p * bdMoment M μ ϱ (freeEnergyDeriv M ϱ - freeEnergyDeriv M p) =
          (dPrim ϱ - dPrim p) * bdMomentDerivP M μ p 0 := by
  rfl

/-- Quotient form of `HasBoundaryCoincidenceRelation` when `d(ϱ) ≠ d(p)`:
`(σ_sc(p) / (d(ϱ) - d(p))) * ℳ^{bd}_{μ, ϱ}(f'(ϱ) - f'(p)) = (ℳ^{bd}_{μ, p})'(0)`. -/
theorem HasBoundaryCoincidenceRelation.div_eq {M : DiffusiveMedium d} {σ_sc dPrim : ℝ → ℝ}
    (hbc : HasBoundaryCoincidenceRelation M σ_sc dPrim)
    {μ ϱ p : ℝ} (hμ : μ ∈ M.potentialRange) (hϱ : ϱ ∈ M.densityRange) (hp : p ∈ M.densityRange)
    (hd : dPrim ϱ ≠ dPrim p) :
    (σ_sc p / (dPrim ϱ - dPrim p)) * bdMoment M μ ϱ (freeEnergyDeriv M ϱ - freeEnergyDeriv M p) =
      bdMomentDerivP M μ p 0 := by
  have hsub : dPrim ϱ - dPrim p ≠ 0 := sub_ne_zero.mpr hd
  rw [div_mul_eq_mul_div, div_eq_iff hsub, hasBoundaryCoincidenceRelation_iff.mp hbc μ hμ ϱ hϱ p hp,
    mul_comm]

/-- Equivalence between `HasBoundaryCoincidenceRelation` and its quotient form on pairs with
`d(ϱ) ≠ d(p)` whenever `dPrim` is injective on `M.densityRange`. -/
theorem hasBoundaryCoincidenceRelation_iff_div_of_injOn {M : DiffusiveMedium d}
    {σ_sc dPrim : ℝ → ℝ} (hinj : InjOn dPrim M.densityRange) :
    HasBoundaryCoincidenceRelation M σ_sc dPrim ↔
      ∀ μ ∈ M.potentialRange, ∀ ϱ ∈ M.densityRange, ∀ p ∈ M.densityRange,
        dPrim ϱ ≠ dPrim p →
          (σ_sc p / (dPrim ϱ - dPrim p)) *
            bdMoment M μ ϱ (freeEnergyDeriv M ϱ - freeEnergyDeriv M p) =
            bdMomentDerivP M μ p 0 := by
  constructor
  · intro hbc μ hμ ϱ hϱ p hp hd
    exact hbc.div_eq hμ hϱ hp hd
  · intro hdiv
    rw [hasBoundaryCoincidenceRelation_iff]
    intro μ hμ ϱ hϱ p hp
    rcases eq_or_ne (dPrim ϱ) (dPrim p) with heq | hne
    · have hϱp : ϱ = p := hinj hϱ hp heq
      subst hϱp
      simp [bdMoment_zero]
    · have hsub : dPrim ϱ - dPrim p ≠ 0 := sub_ne_zero.mpr hne
      have hq := hdiv μ hμ ϱ hϱ p hp hne
      rw [div_mul_eq_mul_div, div_eq_iff hsub] at hq
      linarith

/-- Equivalence between `HasBoundaryCoincidenceRelation` and its quotient form when
`M.densityRange` is convex. -/
theorem hasBoundaryCoincidenceRelation_iff_div_of_convex {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim) (hconv : Convex ℝ M.densityRange) :
    HasBoundaryCoincidenceRelation M σ_sc dPrim ↔
      ∀ μ ∈ M.potentialRange, ∀ ϱ ∈ M.densityRange, ∀ p ∈ M.densityRange,
        dPrim ϱ ≠ dPrim p →
          (σ_sc p / (dPrim ϱ - dPrim p)) *
            bdMoment M μ ϱ (freeEnergyDeriv M ϱ - freeEnergyDeriv M p) =
            bdMomentDerivP M μ p 0 :=
  hasBoundaryCoincidenceRelation_iff_div_of_injOn (hsc.strictMonoOn_dPrim hM hconv).injOn

/-- Unconditional implication from the stationary Robin boundary condition
`J_0(F) · n = -κ (ℳ^{bd}_{λ, F})'(0)` to the auxiliary boundary condition under
`HasBoundaryCoincidenceRelation` (valid even where `d(ρ(y)) = d(F(y))`). -/
theorem auxBoundary_of_stationary_robin {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hbc : HasBoundaryCoincidenceRelation M σ_sc dPrim)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F y) (hlam : lam y ∈ M.potentialRange)
    (hrho : rho y ∈ M.densityRange) (hFy : F y ∈ M.densityRange)
    (hrobin : ⟪current M 0 F y, outerUnitNormal M.domain y⟫_ℝ =
      -M.kappa y * bdMomentDerivP M (lam y) (F y) 0) :
    (dPrim (rho y) - dPrim (F y)) *
      ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
      M.kappa y *
        bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y)) := by
  have hσ : σ_sc (F y) ≠ 0 := (hsc.mobility_pos hM hFy).ne'
  rw [current_zero_eq_neg_mobility_grad_freeEnergyDeriv hM hsc hF hFy, inner_neg_left,
    real_inner_smul_left] at hrobin
  have hgrad : σ_sc (F y) *
      ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
      M.kappa y * bdMomentDerivP M (lam y) (F y) 0 := by linarith
  apply mul_left_cancel₀ hσ
  calc σ_sc (F y) * ((dPrim (rho y) - dPrim (F y)) *
        ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ)
    _ = (dPrim (rho y) - dPrim (F y)) * (σ_sc (F y) *
          ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ) := by ring
    _ = (dPrim (rho y) - dPrim (F y)) * (M.kappa y * bdMomentDerivP M (lam y) (F y) 0) := by
        rw [hgrad]
    _ = M.kappa y * ((dPrim (rho y) - dPrim (F y)) * bdMomentDerivP M (lam y) (F y) 0) := by ring
    _ = M.kappa y * (σ_sc (F y) *
          bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) := by
        rw [← hasBoundaryCoincidenceRelation_iff.mp hbc (lam y) hlam (rho y) hrho (F y) hFy]
    _ = σ_sc (F y) * (M.kappa y *
          bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) := by
        ring

/-- Under `HasBoundaryCoincidenceRelation` and `d(ρ(y)) ≠ d(F(y))`, the boundary condition of
`SolvesAuxQuasiPotentialPDE` is equivalent to the stationary Robin boundary condition
`J_0(F)(y) · n(y) = -κ(y) (ℳ^{bd}_{λ(y), F(y)})'(0)`. -/
theorem auxBoundary_iff_stationary_robin {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hbc : HasBoundaryCoincidenceRelation M σ_sc dPrim)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F y) (hlam : lam y ∈ M.potentialRange)
    (hrho : rho y ∈ M.densityRange) (hFy : F y ∈ M.densityRange)
    (hd : dPrim (rho y) ≠ dPrim (F y)) :
    ((dPrim (rho y) - dPrim (F y)) *
        ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
      M.kappa y *
        bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) ↔
    (⟪current M 0 F y, outerUnitNormal M.domain y⟫_ℝ =
      -M.kappa y * bdMomentDerivP M (lam y) (F y) 0) := by
  constructor
  · intro haux
    have hcur := (auxBoundary_iff_current_normal hM hsc hF hFy hd).mp haux
    have hq := hbc.div_eq hlam hrho hFy hd
    calc ⟪current M 0 F y, outerUnitNormal M.domain y⟫_ℝ
      _ = -M.kappa y * ((σ_sc (F y) / (dPrim (rho y) - dPrim (F y))) *
            bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) := by
          rw [hcur, mul_assoc]
      _ = -M.kappa y * bdMomentDerivP M (lam y) (F y) 0 := by rw [hq]
  · exact auxBoundary_of_stationary_robin hM hsc hbc hF hlam hrho hFy

/-- Equivalence of the auxiliary boundary condition with `-bdHamiltonianDerivF M lam F 0 y`
(matching `IsStationaryProfile`). -/
theorem auxBoundary_iff_bdHamiltonianDerivF {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hbc : HasBoundaryCoincidenceRelation M σ_sc dPrim)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F y) (hlam : lam y ∈ M.potentialRange)
    (hrho : rho y ∈ M.densityRange) (hFy : F y ∈ M.densityRange)
    (hd : dPrim (rho y) ≠ dPrim (F y)) :
    ((dPrim (rho y) - dPrim (F y)) *
        ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ =
      M.kappa y *
        bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - freeEnergyDeriv M (F y))) ↔
    (⟪current M 0 F y, outerUnitNormal M.domain y⟫_ℝ = -bdHamiltonianDerivF M lam F 0 y) := by
  rw [auxBoundary_iff_stationary_robin hM hsc hbc hF hlam hrho hFy hd, bdHamiltonianDerivF_def,
    Pi.zero_apply, neg_mul]

/-- Full-system Robin boundary reformulation of `SolvesAuxQuasiPotentialPDEDiv` under
`HasBoundaryCoincidenceRelation` and `d(ρ(y)) ≠ d(F(y))` on `frontier M.domain`. -/
theorem solvesAuxQuasiPotentialPDEDiv_iff_robin {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hbc : HasBoundaryCoincidenceRelation M σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 1 F U) (hlam : MapsTo lam (frontier M.domain) M.potentialRange)
    (hrho : MapsTo rho (frontier M.domain) M.densityRange)
    (hmaps_F : MapsTo F U M.densityRange)
    (hd_bd : ∀ y ∈ frontier M.domain, dPrim (rho y) ≠ dPrim (F y)) :
    SolvesAuxQuasiPotentialPDEDiv M σ_sc dPrim lam rho F ↔
      (∀ x ∈ M.domain,
        (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
          ((σ_sc (rho x) - σ_sc (F x)) / (dPrim (rho x) - dPrim (F x))) *
            ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ∧
      (∀ y ∈ frontier M.domain,
        ⟪current M 0 F y, outerUnitNormal M.domain y⟫_ℝ =
          -M.kappa y * bdMomentDerivP M (lam y) (F y) 0) := by
  rw [solvesAuxQuasiPotentialPDEDiv_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y hy ↦ ?_
  have hyU : y ∈ U := hΩU (frontier_subset_closure hy)
  have hF_diff : DifferentiableAt ℝ F y :=
    (hF.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
  exact auxBoundary_iff_stationary_robin hM hsc hbc hF_diff (hlam hy) (hrho hy) (hmaps_F hyU)
    (hd_bd y hy)

/-- When `σ_sc` is constant on `M.densityRange` (Ginzburg–Landau mobility), the multiplicative
bulk equation reduces to `(d(ρ(x)) - d(F(x))) * Δ f'(F)(x) = 0`. -/
theorem auxBulk_iff_const_mobility {M : DiffusiveMedium d} {σ_sc dPrim : ℝ → ℝ} {σ₀ : ℝ}
    (hσ : EqOn σ_sc (fun _ ↦ σ₀) M.densityRange)
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : rho x ∈ M.densityRange) (hF : F x ∈ M.densityRange) :
    ((dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
      (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ↔
    ((dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x = 0) := by
  rw [hσ hrho, hσ hF, sub_self, zero_mul, add_zero]

/-- Autonomous harmonic reduction `Δ f'(F)(x) = 0` under constant mobility when
`d(ρ(x)) ≠ d(F(x))`. -/
theorem auxBulk_iff_laplacian_eq_zero_of_const_mobility {M : DiffusiveMedium d}
    {σ_sc dPrim : ℝ → ℝ} {σ₀ : ℝ} (hσ : EqOn σ_sc (fun _ ↦ σ₀) M.densityRange)
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : rho x ∈ M.densityRange) (hF : F x ∈ M.densityRange)
    (hd : dPrim (rho x) ≠ dPrim (F x)) :
    ((dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
      (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ↔
    ((Δ (fun z ↦ freeEnergyDeriv M (F z))) x = 0) := by
  rw [auxBulk_iff_const_mobility hσ hrho hF, mul_eq_zero]
  exact or_iff_right (sub_ne_zero.mpr hd)

/-- When `σ_sc` coincides with `dPrim` on `M.densityRange` (zero-range mobility), the
multiplicative bulk equation factors as
`(d(ρ(x)) - d(F(x))) * (Δ f'(F)(x) + ‖∇ f'(F)(x)‖²) = 0`. -/
theorem auxBulk_iff_mobility_eq_dPrim {M : DiffusiveMedium d} {σ_sc dPrim : ℝ → ℝ}
    (hσd : EqOn σ_sc dPrim M.densityRange)
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : rho x ∈ M.densityRange) (hF : F x ∈ M.densityRange) :
    ((dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
      (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ↔
    ((dPrim (rho x) - dPrim (F x)) *
      ((Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
        ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2) = 0) := by
  rw [hσd hrho, hσd hF, mul_add]

/-- Autonomous bulk equation `Δ f'(F)(x) + ‖∇ f'(F)(x)‖² = 0` when `σ_sc = dPrim` on
`M.densityRange` and `d(ρ(x)) ≠ d(F(x))`. -/
theorem auxBulk_iff_autonomous_of_mobility_eq_dPrim {M : DiffusiveMedium d} {σ_sc dPrim : ℝ → ℝ}
    (hσd : EqOn σ_sc dPrim M.densityRange)
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : rho x ∈ M.densityRange) (hF : F x ∈ M.densityRange)
    (hd : dPrim (rho x) ≠ dPrim (F x)) :
    ((dPrim (rho x) - dPrim (F x)) * (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
      (σ_sc (rho x) - σ_sc (F x)) * ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) ↔
    ((Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
      ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0) := by
  rw [auxBulk_iff_mobility_eq_dPrim hσd hrho hF, mul_eq_zero]
  exact or_iff_right (sub_ne_zero.mpr hd)

/-- Zero-range divergence identity: when `σ_sc = dPrim` on `M.densityRange`,
`divergence (current M 0 F) x = -σ_sc(F(x)) * (Δ f'(F)(x) + ‖∇ f'(F)(x)‖²)`. -/
theorem divergence_current_zero_eq_of_mobility_eq_dPrim {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hσd : EqOn σ_sc dPrim M.densityRange)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hmaps : MapsTo F U M.densityRange)
    (hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    divergence (current M 0 F) x =
      -σ_sc (F x) * ((Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
        ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2) := by
  let X := EuclideanSpace ℝ (Fin d)
  let φ : X → X := ∇ (fun z ↦ freeEnergyDeriv M (F z))
  let ψ : X → X := fun z ↦ (dPrim ∘ F) z • φ z
  have hφ_cd : ContDiffOn ℝ 1 φ U := contDiffOn_gradient_of_contDiffOn_two hU hfF
  have hcur_eq : EqOn (current M 0 F) (-ψ) U := fun z hz ↦ by
    have hF_z : DifferentiableAt ℝ F z :=
      (hF.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
    simp only [Pi.neg_apply, ψ, Function.comp_apply]
    rw [current_zero_eq_neg_mobility_grad_freeEnergyDeriv hM hsc hF_z (hmaps hz), hσd (hmaps hz)]
  have hev : current M 0 F =ᶠ[𝓝 x] -ψ :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hcur_eq
  have hd_diff : DifferentiableAt ℝ (dPrim ∘ F) x := by
    have hF_x : DifferentiableAt ℝ F x :=
      (hF.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    exact (hsc.hasGradientAt_dPrim_comp hF_x (hmaps hx)).differentiableAt
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (hφ_cd.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  rw [divergence_def, hev.fderiv_eq, fderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]
  change -(LinearMap.trace ℝ X (fderiv ℝ (fun z ↦ (dPrim ∘ F) z • φ z) x : X →ₗ[ℝ] X)) = _
  rw [TauCeti.trace_fderiv_smul hd_diff hφ_diff, ← divergence_def,
    ← laplacian_eq_divergence_gradient, ← inner_gradient_left,
    gradient_dPrim_eq_mobility_grad_freeEnergyDeriv hM hsc hU hF hmaps hx,
    real_inner_smul_left]
  dsimp only [φ, Function.comp_apply]
  rw [real_inner_self_eq_norm_sq, hσd (hmaps hx)]
  ring

/-- When `σ_sc = dPrim` on `M.densityRange` and `HasBoundaryCoincidenceRelation` holds, every
stationary profile `F` for `(0, λ)` solves `SolvesAuxQuasiPotentialPDE` for every admissible
density profile `ρ` (unconditionally, even where `ρ = F`). -/
theorem solvesAuxQuasiPotentialPDE_of_isStationaryProfile {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    (hσd : EqOn σ_sc dPrim M.densityRange)
    (hbc : HasBoundaryCoincidenceRelation M σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstat : IsStationaryProfile M 0 lam F)
    (hlam : MapsTo lam (frontier M.domain) M.potentialRange)
    (hmaps_rho : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 1 F U) (hmaps_F : MapsTo F U M.densityRange)
    (hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U) :
    SolvesAuxQuasiPotentialPDE M σ_sc dPrim lam rho F := by
  obtain ⟨hdiv, hbd_stat⟩ := isStationaryProfile_iff.mp hstat
  rw [solvesAuxQuasiPotentialPDE_iff]
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hxU : x ∈ U := hΩU (subset_closure hx)
    have h0 := hdiv x hx
    rw [divergence_current_zero_eq_of_mobility_eq_dPrim hM hsc hσd hU hF hmaps_F hfF hxU,
      neg_mul, neg_eq_zero, mul_eq_zero] at h0
    have hσ_ne : σ_sc (F x) ≠ 0 := (hsc.mobility_pos hM (hmaps_F hxU)).ne'
    have haut : (Δ (fun z ↦ freeEnergyDeriv M (F z))) x +
        ‖∇ (fun z ↦ freeEnergyDeriv M (F z)) x‖ ^ 2 = 0 := h0.resolve_left hσ_ne
    rw [auxBulk_iff_mobility_eq_dPrim hσd (hmaps_rho hxU) (hmaps_F hxU), haut, mul_zero]
  · have hyU : y ∈ U := hΩU (frontier_subset_closure hy)
    have hF_diff : DifferentiableAt ℝ F y :=
      (hF.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
    have hrobin : ⟪current M 0 F y, outerUnitNormal M.domain y⟫_ℝ =
        -M.kappa y * bdMomentDerivP M (lam y) (F y) 0 := by
      rw [hbd_stat y hy, bdHamiltonianDerivF_def, Pi.zero_apply, neg_mul]
    exact auxBoundary_of_stationary_robin hM hsc hbc hF_diff (hlam hy) (hmaps_rho hyU)
      (hmaps_F hyU) hrobin

end BoundaryCoincidenceAndAutonomy

/-! ### 4. Currents in Terms of `F` and Weak-Contact Current Orthogonality -/

section CurrentsAndOrthogonality

variable {d : ℕ}

private lemma gradient_vDeriv_aux_eq {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho_diff : DifferentiableAt ℝ rho x) (hrho_mem : rho x ∈ M.densityRange)
    (hF_diff : DifferentiableAt ℝ F x) (hF_mem : F x ∈ M.densityRange)
    (hV : VDeriv rho =ᶠ[𝓝 x] fun z ↦ freeEnergyDeriv M (rho z) - freeEnergyDeriv M (F z)) :
    ∇ (VDeriv rho) x =
      ∇ (fun z ↦ freeEnergyDeriv M (rho z)) x - ∇ (fun z ↦ freeEnergyDeriv M (F z)) x := by
  have hg1 := hasGradientAt_freeEnergyDeriv_comp hM hrho_diff hrho_mem
  have hg2 := hasGradientAt_freeEnergyDeriv_comp hM hF_diff hF_mem
  have hsub : HasGradientAt (fun z ↦ freeEnergyDeriv M (rho z) - freeEnergyDeriv M (F z))
      (freeEnergySecondDeriv M (rho x) • ∇ rho x -
        freeEnergySecondDeriv M (F x) • ∇ F x) x := by
    rw [HasGradientAt, HasGradientAtFilter, map_sub]
    exact hg1.hasFDerivAt.sub hg2.hasFDerivAt
  have hV_grad : HasGradientAt (VDeriv rho)
      (freeEnergySecondDeriv M (rho x) • ∇ rho x -
        freeEnergySecondDeriv M (F x) • ∇ F x) x := by
    rw [HasGradientAt, HasGradientAtFilter]
    exact hsub.hasFDerivAt.congr_of_eventuallyEq hV
  rw [hV_grad.gradient, hg1.gradient, hg2.gradient]

/-- Symmetric current representation in terms of `F`:
`J^s_{0, λ}(ρ)(x) = J_0(ρ)(x) + σ(ρ(x)) • ∇(f' ∘ F)(x)`. -/
theorem symmCurrent_aux_eq {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho_diff : DifferentiableAt ℝ rho x) (hrho_mem : rho x ∈ M.densityRange)
    (hF_diff : DifferentiableAt ℝ F x) (hF_mem : F x ∈ M.densityRange)
    (hV : VDeriv rho =ᶠ[𝓝 x] fun z ↦ freeEnergyDeriv M (rho z) - freeEnergyDeriv M (F z)) :
    symmCurrent M VDeriv rho x =
      current M 0 rho x + σ_sc (rho x) • ∇ (fun z ↦ freeEnergyDeriv M (F z)) x := by
  rw [symmCurrent_apply, gradient_vDeriv_aux_eq hM hrho_diff hrho_mem hF_diff hF_mem hV,
    map_sub, mobility_grad_freeEnergyDeriv_eq_diffusivity_grad hM hrho_diff hrho_mem,
    hsc.toEuclideanLin_mobility hrho_mem, current_apply, Pi.zero_apply, map_zero, add_zero,
    neg_sub', sub_neg_eq_add]

/-- Anti-symmetric current representation in terms of `F`:
`J^a_{0, λ}(ρ)(x) = -(σ(ρ(x)) • ∇(f' ∘ F)(x))`. -/
theorem antiSymmCurrent_aux_eq {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho_diff : DifferentiableAt ℝ rho x) (hrho_mem : rho x ∈ M.densityRange)
    (hF_diff : DifferentiableAt ℝ F x) (hF_mem : F x ∈ M.densityRange)
    (hV : VDeriv rho =ᶠ[𝓝 x] fun z ↦ freeEnergyDeriv M (rho z) - freeEnergyDeriv M (F z)) :
    antiSymmCurrent M 0 VDeriv rho x =
      -(σ_sc (rho x) • ∇ (fun z ↦ freeEnergyDeriv M (F z)) x) := by
  have hcur := current_eq_symmCurrent_add_antiSymmCurrent M 0 VDeriv rho x
  rw [symmCurrent_aux_eq hM hsc hrho_diff hrho_mem hF_diff hF_mem hV] at hcur
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hcur
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply] at hi ⊢
  linarith

/-- Adjoint current representation in terms of `F`:
`J^†_{0, λ}(ρ)(x) = J_0(ρ)(x) + (2 * σ(ρ(x))) • ∇(f' ∘ F)(x)`. -/
theorem adjointCurrent_aux_eq {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {D_sc σ_sc dPrim : ℝ → ℝ} (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho_diff : DifferentiableAt ℝ rho x) (hrho_mem : rho x ∈ M.densityRange)
    (hF_diff : DifferentiableAt ℝ F x) (hF_mem : F x ∈ M.densityRange)
    (hV : VDeriv rho =ᶠ[𝓝 x] fun z ↦ freeEnergyDeriv M (rho z) - freeEnergyDeriv M (F z)) :
    adjointCurrent M 0 VDeriv rho x =
      current M 0 rho x + (2 * σ_sc (rho x)) • ∇ (fun z ↦ freeEnergyDeriv M (F z)) x := by
  rw [adjointCurrent_eq_symmCurrent_sub_antiSymmCurrent,
    symmCurrent_aux_eq hM hsc hrho_diff hrho_mem hF_diff hF_mem hV,
    antiSymmCurrent_aux_eq hM hsc hrho_diff hrho_mem hF_diff hF_mem hV]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Matrix-inverse form of the weak-contact current orthogonality relation, matching
`integral_antiSymm_inv_mobility_symm_eq_bdHamiltonian`. -/
theorem current_orthogonality_inv_mobility (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps_rho : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 1 F U) (hmaps_F : MapsTo F U M.densityRange)
    (hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U)
    (hpde : SolvesAuxQuasiPotentialPDE M σ_sc dPrim lam rho F)
    (hV : VDeriv rho = fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x)) :
    (∫ x in M.domain,
        ⟪antiSymmCurrent M 0 VDeriv rho x,
          Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv rho x)⟫_ℝ) +
      (∫ y, ((dPrim (rho y) - dPrim (F y)) / σ_sc (rho y)) *
          ⟪antiSymmCurrent M 0 VDeriv rho y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) = 0 := by
  have hHJ := solvesHamiltonJacobi_of_solvesAuxQuasiPotentialPDE M hM hsc hU hΩU hrho hmaps_rho hF
    hmaps_F hfF hpde hV
  have hmaps_dom : MapsTo rho M.domain M.densityRange :=
    hmaps_rho.mono_left (subset_closure.trans hΩU)
  have hpair := integral_antiSymm_inv_mobility_symm_eq_surface_integral M hM 0 lam VDeriv rho
    hmaps_dom hHJ
  have hbc := (solvesAuxQuasiPotentialPDE_iff.mp hpde).2
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hsurf : (∫ y, ((dPrim (rho y) - dPrim (F y)) / σ_sc (rho y)) *
        ⟪antiSymmCurrent M 0 VDeriv rho y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
      -∫ y, bdMoment M (lam y) (rho y) (VDeriv rho y) * M.kappa y
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    rw [← integral_neg]
    refine integral_congr_ae (hfr_ae.mono fun y hy ↦ ?_)
    have hyU : y ∈ U := hΩU (frontier_subset_closure hy)
    have hrho_y : DifferentiableAt ℝ rho y :=
      (hrho.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
    have hF_y : DifferentiableAt ℝ F y :=
      (hF.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
    have hσ_ne : σ_sc (rho y) ≠ 0 := (hsc.mobility_pos hM (hmaps_rho hyU)).ne'
    dsimp only
    rw [antiSymmCurrent_aux_eq hM hsc hrho_y (hmaps_rho hyU) hF_y (hmaps_F hyU)
        (EventuallyEq.of_eq hV),
      inner_neg_left, real_inner_smul_left]
    have hmul : ((dPrim (rho y) - dPrim (F y)) / σ_sc (rho y)) *
        -(σ_sc (rho y) * ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ) =
        -((dPrim (rho y) - dPrim (F y)) *
          ⟪∇ (fun z ↦ freeEnergyDeriv M (F z)) y, outerUnitNormal M.domain y⟫_ℝ) := by
      field_simp [hσ_ne]
    rw [hmul, hbc y hy, hV, mul_comm]
  rw [hpair, hsurf, add_neg_cancel]

/-- Weak-contact current orthogonality relation under scalar diffusivity at `E = 0` and
`SolvesAuxQuasiPotentialPDE`:
`∫_Ω (1 / σ(ρ)) ⟪J^a_{0, λ}(ρ), J^s_{0, λ}(ρ)⟫ dx +
  ∫_{∂Ω} ((d(ρ) - d(F)) / σ(ρ)) ⟪J^a_{0, λ}(ρ), n⟫ dS = 0`. -/
theorem current_orthogonality_scalar_diffusivity (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps_rho : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 1 F U) (hmaps_F : MapsTo F U M.densityRange)
    (hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U)
    (hpde : SolvesAuxQuasiPotentialPDE M σ_sc dPrim lam rho F)
    (hV : VDeriv rho = fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x)) :
    (∫ x in M.domain,
        (σ_sc (rho x))⁻¹ * ⟪antiSymmCurrent M 0 VDeriv rho x, symmCurrent M VDeriv rho x⟫_ℝ) +
      (∫ y, ((dPrim (rho y) - dPrim (F y)) / σ_sc (rho y)) *
          ⟪antiSymmCurrent M 0 VDeriv rho y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) = 0 := by
  have hbulk_eq : (∫ x in M.domain,
        (σ_sc (rho x))⁻¹ * ⟪antiSymmCurrent M 0 VDeriv rho x, symmCurrent M VDeriv rho x⟫_ℝ) =
      ∫ x in M.domain,
        ⟪antiSymmCurrent M 0 VDeriv rho x,
          Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv rho x)⟫_ℝ :=
    setIntegral_congr_fun hM.isBoundedLipschitzDomain.isOpen.measurableSet fun x hx ↦ by
      have hxU : x ∈ U := hΩU (subset_closure hx)
      rw [hsc.toEuclideanLin_mobility_inv hM (hmaps_rho hxU), real_inner_smul_right]
  rw [hbulk_eq]
  exact current_orthogonality_inv_mobility M hM hsc hU hΩU hrho hmaps_rho hF hmaps_F hfF hpde hV

/-- Divided-equation corollary of the weak-contact current orthogonality relation when
`d(ρ(x)) ≠ d(F(x))` on `M.domain` and `F` solves `SolvesAuxQuasiPotentialPDEDiv`. -/
theorem current_orthogonality_of_solvesAuxQuasiPotentialPDEDiv (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {D_sc σ_sc dPrim : ℝ → ℝ}
    (hsc : HasScalarDiffusivity M D_sc σ_sc dPrim)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps_rho : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 1 F U) (hmaps_F : MapsTo F U M.densityRange)
    (hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U)
    (hd : ∀ x ∈ M.domain, dPrim (rho x) ≠ dPrim (F x))
    (hpde : SolvesAuxQuasiPotentialPDEDiv M σ_sc dPrim lam rho F)
    (hV : VDeriv rho = fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x)) :
    (∫ x in M.domain,
        (σ_sc (rho x))⁻¹ * ⟪antiSymmCurrent M 0 VDeriv rho x, symmCurrent M VDeriv rho x⟫_ℝ) +
      (∫ y, ((dPrim (rho y) - dPrim (F y)) / σ_sc (rho y)) *
          ⟪antiSymmCurrent M 0 VDeriv rho y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) = 0 :=
  current_orthogonality_scalar_diffusivity M hM hsc hU hΩU hrho hmaps_rho hF hmaps_F hfF
    ((solvesAuxQuasiPotentialPDEDiv_iff_solvesAuxQuasiPotentialPDE hd).mp hpde) hV

end CurrentsAndOrthogonality

end Papers.arxiv_2112_01091

end
