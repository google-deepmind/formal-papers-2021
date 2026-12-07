module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chengyuan Wu, "Weighted
   Simplicial Complexes and Weighted Analytic Torsions", arXiv:2103.04252,
   https://arxiv.org/abs/2103.04252. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2103_04252.Defs
public import Papers.arxiv_2103_04252.WeightedChain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Weighted Hodge-Laplace Operators and Spectral Zeta Function

Formalization of the weighted Hodge-Laplace operators `\tilde{\Delta}_n^{f,g}` and
`\Delta_n^{f,g}`, the spectral zeta function `\zeta_n(s)`, and the weighted analytic torsion
`T(K, f, g)` from the first half of Section 4 (``, lines 643–717) of Shiquan Ren and
Chengyuan Wu, *Weighted Simplicial Complexes and Weighted Analytic Torsions* (`arXiv:2103.04252v2`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_04252.subcomplexBoundaryInner`,
  `Papers.arxiv_2103_04252.hodgeLaplacian`,
  `Papers.arxiv_2103_04252.reducedBoundaryInner`,
  `Papers.arxiv_2103_04252.reducedHodgeLaplacian`,
  `Papers.arxiv_2103_04252.isSymmetric_hodgeLaplacian`,
  `Papers.arxiv_2103_04252.inner_hodgeLaplacian_nonneg`,
  `Papers.arxiv_2103_04252.isSymmetric_reducedHodgeLaplacian`,
  `Papers.arxiv_2103_04252.inner_reducedHodgeLaplacian_nonneg`,
  `Papers.arxiv_2103_04252.hodgeLaplacian_comp_iotaChainEquiv_symm`
- `Papers.arxiv_2103_04252.hodgeLaplacianEigenvalues`,
  `Papers.arxiv_2103_04252.charpoly_reducedHodgeLaplacian`,
  `Papers.arxiv_2103_04252.multiset_eigenvalues_reducedHodgeLaplacian`,
  `Papers.arxiv_2103_04252.spectralZeta`,
  `Papers.arxiv_2103_04252.hasDerivAt_spectralZeta_zero`,
  `Papers.arxiv_2103_04252.deriv_spectralZeta_zero`,
  `Papers.arxiv_2103_04252.logWeightedAnalyticTorsion`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_pos`,
  `Papers.arxiv_2103_04252.logWeightedAnalyticTorsion_eq_sum_range_of_dimension_le`
- `Papers.arxiv_2103_04252.sum_log_pos_eigenvalues_adjoint_comp_eq_comp_adjoint`,
  `Papers.arxiv_2103_04252.prod_pos_eigenvalues_eq_det_of_ker_eq_bot`,
  `Papers.arxiv_2103_04252.prod_pos_eigenvalues_of_basis_eigenvector`

## Source correspondence

- `main.tex`:
  - Hodge-Laplace operators `\tilde\Delta_n^{f,g}` and `\Delta_n^{f,g}` (lines 652–699):
    `subcomplexBoundaryInner`, `hodgeLaplacian`, `reducedBoundaryInner`, `reducedHodgeLaplacian`,
    `hodgeLaplacian_comp_iotaChainEquiv_symm`, `multiset_eigenvalues_reducedHodgeLaplacian`.
  - Spectral zeta `\zeta_n(s)` and weighted analytic torsion `T(K, f, g)` (``,
    lines 709–717): `hodgeLaplacianEigenvalues`, `spectralZeta`, `hasDerivAt_spectralZeta_zero`,
    `logWeightedAnalyticTorsion`, `weightedAnalyticTorsion`.

## Formalization Notes

- In `main.tex` lines 667 and 687, the second summand of the Hodge-Laplace operator is printed as
  `(\tilde \partial^f_{n+1})^*_g \tilde \partial^f_{n+1}` and
  `(\partial^f_{n+1}|_{K_g^\times})^*_g \partial^f_{n+1}`; the domain/codomain-consistent
  operator in degree `n` is `d_n^* ∘ d_n + d_{n+1} ∘ d_{n+1}^*`, used here.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04252

open scoped InnerProductSpace RealInnerProductSpace

universe u

/-! ### 1. Weighted Hodge-Laplace operators (lines 652–699) -/

section HodgeLaplacian

variable {V : Type u} [LinearOrder V]

/-- The `(n + 1)`-st `f`-weighted boundary operator on `K_g^×` viewed as a linear map between the
Euclidean inner product spaces `WeightedChainInnerSpace K g (n + 1)` and
`WeightedChainInnerSpace K g n`. -/
def subcomplexBoundaryInner (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    WeightedChainInnerSpace K g (n + 1) →ₗ[ℝ] WeightedChainInnerSpace K g n :=
  (WithFormInner.toLinear _ _).symm.toLinearMap.comp
    ((weightedBoundary (nonvanishingSubcomplex K g) f n).comp
      (WithFormInner.toLinear _ _).toLinearMap)

theorem subcomplexBoundaryInner_def (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    subcomplexBoundaryInner K f g n =
      (WithFormInner.toLinear _ _).symm.toLinearMap.comp
        ((weightedBoundary (nonvanishingSubcomplex K g) f n).comp
          (WithFormInner.toLinear _ _).toLinearMap) := by
  rw [subcomplexBoundaryInner]

@[simp]
theorem toLinear_subcomplexBoundaryInner_apply (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) (x : WeightedChainInnerSpace K g (n + 1)) :
    WithFormInner.toLinear _ _ (subcomplexBoundaryInner K f g n x) =
      weightedBoundary (nonvanishingSubcomplex K g) f n (WithFormInner.toLinear _ _ x) := by
  rw [subcomplexBoundaryInner_def]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply]

/-- Square-zero identity `d_n ∘ d_{n+1} = 0` for `subcomplexBoundaryInner`. -/
@[simp]
theorem subcomplexBoundaryInner_comp_subcomplexBoundaryInner (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) :
    (subcomplexBoundaryInner K f g n).comp (subcomplexBoundaryInner K f g (n + 1)) = 0 := by
  ext x
  apply (WithFormInner.toLinear _ _).injective
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, map_zero,
    toLinear_subcomplexBoundaryInner_apply]
  change ((weightedBoundary (nonvanishingSubcomplex K g) f n).comp
    (weightedBoundary (nonvanishingSubcomplex K g) f (n + 1)))
    (WithFormInner.toLinear _ _ x) = 0
  rw [weightedBoundary_comp_weightedBoundary, LinearMap.zero_apply]

/-- Reduced boundary operator `\tilde{∂}^f_{n+1}` on `QuotientNullInnerSpace`. -/
def reducedBoundaryInner (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    QuotientNullInnerSpace (weightedChainForm K g (n + 1))
        (isPosSemidef_weightedChainForm K g (n + 1)) →ₗ[ℝ]
      QuotientNullInnerSpace (weightedChainForm K g n)
        (isPosSemidef_weightedChainForm K g n) :=
  (WithFormInner.toLinear _ _).symm.toLinearMap.comp
    ((chainQuotientNullEquiv K g n).toLinearMap.comp
      ((reducedWeightedBoundary K f g n).comp
        ((chainQuotientNullEquiv K g (n + 1)).symm.toLinearMap.comp
          (WithFormInner.toLinear _ _).toLinearMap)))

@[simp]
theorem toLinear_reducedBoundaryInner_apply (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) (y : QuotientNullInnerSpace (weightedChainForm K g (n + 1))
      (isPosSemidef_weightedChainForm K g (n + 1))) :
    WithFormInner.toLinear _ _ (reducedBoundaryInner K f g n y) =
      chainQuotientNullEquiv K g n
        (reducedWeightedBoundary K f g n
          ((chainQuotientNullEquiv K g (n + 1)).symm (WithFormInner.toLinear _ _ y))) := by
  rw [reducedBoundaryInner]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply]

theorem reducedBoundaryInner_comp_iotaChainEquiv (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) :
    reducedBoundaryInner K f g n ∘ₗ (iotaChainEquiv K g (n + 1)).toLinearMap =
      (iotaChainEquiv K g n).toLinearMap ∘ₗ subcomplexBoundaryInner K f g n := by
  ext x
  apply (WithFormInner.toLinear _ _).injective
  change WithFormInner.toLinear _ _ (reducedBoundaryInner K f g n (iotaChainEquiv K g (n + 1) x)) =
    WithFormInner.toLinear _ _ (iotaChainEquiv K g n (subcomplexBoundaryInner K f g n x))
  rw [toLinear_reducedBoundaryInner_apply, toLinear_iotaChainEquiv_apply,
    LinearEquiv.symm_apply_apply, reducedWeightedBoundary_iotaChainLinearEquiv,
    toLinear_iotaChainEquiv_apply, toLinear_subcomplexBoundaryInner_apply]

variable [Finite V]

/-- The `n`-th `(f, g)`-weighted Hodge-Laplace operator `Δ_n^{f,g}` on
`WeightedChainInnerSpace K g n`: `d₀ ∘ d₀^*` in degree `0`, and `d_m^* ∘ d_m + d_{m+1} ∘ d_{m+1}^*`
in degree `m + 1`. -/
def hodgeLaplacian (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    (n : ℕ) → WeightedChainInnerSpace K g n →ₗ[ℝ] WeightedChainInnerSpace K g n
  | 0 => subcomplexBoundaryInner K f g 0 ∘ₗ (subcomplexBoundaryInner K f g 0).adjoint
  | m + 1 =>
    (subcomplexBoundaryInner K f g m).adjoint ∘ₗ subcomplexBoundaryInner K f g m +
      subcomplexBoundaryInner K f g (m + 1) ∘ₗ (subcomplexBoundaryInner K f g (m + 1)).adjoint

@[simp]
theorem hodgeLaplacian_zero (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    hodgeLaplacian K f g 0 =
      subcomplexBoundaryInner K f g 0 ∘ₗ (subcomplexBoundaryInner K f g 0).adjoint := by
  rfl

@[simp]
theorem hodgeLaplacian_succ (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (m : ℕ) :
    hodgeLaplacian K f g (m + 1) =
      (subcomplexBoundaryInner K f g m).adjoint ∘ₗ subcomplexBoundaryInner K f g m +
        subcomplexBoundaryInner K f g (m + 1) ∘ₗ
          (subcomplexBoundaryInner K f g (m + 1)).adjoint := by
  rfl

/-- Symmetry of `hodgeLaplacian K f g n`. -/
theorem isSymmetric_hodgeLaplacian (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    (hodgeLaplacian K f g n).IsSymmetric := by
  cases n with
  | zero =>
    rw [hodgeLaplacian_zero]
    exact LinearMap.isSymmetric_self_comp_adjoint _
  | succ m =>
    rw [hodgeLaplacian_succ]
    exact (LinearMap.isSymmetric_adjoint_comp_self _).add
      (LinearMap.isSymmetric_self_comp_adjoint _)

/-- Positive semidefiniteness `0 ≤ ⟪x, Δ_n^{f,g} x⟫_ℝ` of `hodgeLaplacian K f g n`. -/
theorem inner_hodgeLaplacian_nonneg (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ)
    (x : WeightedChainInnerSpace K g n) :
    0 ≤ ⟪x, hodgeLaplacian K f g n x⟫_ℝ := by
  cases n with
  | zero =>
    rw [hodgeLaplacian_zero, LinearMap.coe_comp, Function.comp_apply,
      ← LinearMap.adjoint_inner_left (subcomplexBoundaryInner K f g 0)]
    exact real_inner_self_nonneg
  | succ m =>
    rw [hodgeLaplacian_succ, LinearMap.add_apply, inner_add_right, LinearMap.coe_comp,
      LinearMap.coe_comp, Function.comp_apply, Function.comp_apply,
      LinearMap.adjoint_inner_right,
      ← LinearMap.adjoint_inner_left (subcomplexBoundaryInner K f g (m + 1))]
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg

theorem iotaChainEquiv_symm_comp_reducedBoundaryInner_adjoint (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) :
    (iotaChainEquiv K g (n + 1)).symm.toLinearMap ∘ₗ (reducedBoundaryInner K f g n).adjoint =
      (subcomplexBoundaryInner K f g n).adjoint ∘ₗ (iotaChainEquiv K g n).symm.toLinearMap := by
  have hadj :
      (reducedBoundaryInner K f g n ∘ₗ (iotaChainEquiv K g (n + 1)).toLinearMap).adjoint =
        ((iotaChainEquiv K g n).toLinearMap ∘ₗ subcomplexBoundaryInner K f g n).adjoint :=
    congrArg LinearMap.adjoint (reducedBoundaryInner_comp_iotaChainEquiv K f g n)
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm] at hadj
  exact hadj

/-- Reduced `(f, g)`-weighted Hodge-Laplace operator `\tilde{Δ}_n^{f,g}` on
`QuotientNullInnerSpace (weightedChainForm K g n) _`. -/
def reducedHodgeLaplacian (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    (n : ℕ) →
      QuotientNullInnerSpace (weightedChainForm K g n) (isPosSemidef_weightedChainForm K g n) →ₗ[ℝ]
        QuotientNullInnerSpace (weightedChainForm K g n) (isPosSemidef_weightedChainForm K g n)
  | 0 => reducedBoundaryInner K f g 0 ∘ₗ (reducedBoundaryInner K f g 0).adjoint
  | m + 1 =>
    (reducedBoundaryInner K f g m).adjoint ∘ₗ reducedBoundaryInner K f g m +
      reducedBoundaryInner K f g (m + 1) ∘ₗ (reducedBoundaryInner K f g (m + 1)).adjoint

@[simp]
theorem reducedHodgeLaplacian_zero (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    reducedHodgeLaplacian K f g 0 =
      reducedBoundaryInner K f g 0 ∘ₗ (reducedBoundaryInner K f g 0).adjoint := by
  rfl

@[simp]
theorem reducedHodgeLaplacian_succ (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (m : ℕ) :
    reducedHodgeLaplacian K f g (m + 1) =
      (reducedBoundaryInner K f g m).adjoint ∘ₗ reducedBoundaryInner K f g m +
        reducedBoundaryInner K f g (m + 1) ∘ₗ
          (reducedBoundaryInner K f g (m + 1)).adjoint := by
  rfl

/-- Symmetry of `reducedHodgeLaplacian K f g n`. -/
theorem isSymmetric_reducedHodgeLaplacian (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) : (reducedHodgeLaplacian K f g n).IsSymmetric := by
  cases n with
  | zero =>
    rw [reducedHodgeLaplacian_zero]
    exact LinearMap.isSymmetric_self_comp_adjoint _
  | succ m =>
    rw [reducedHodgeLaplacian_succ]
    exact (LinearMap.isSymmetric_adjoint_comp_self _).add
      (LinearMap.isSymmetric_self_comp_adjoint _)

/-- Positive semidefiniteness `0 ≤ ⟪x, \tilde{Δ}_n^{f,g} x⟫_ℝ` of `reducedHodgeLaplacian`. -/
theorem inner_reducedHodgeLaplacian_nonneg (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ)
    (x : QuotientNullInnerSpace (weightedChainForm K g n) (isPosSemidef_weightedChainForm K g n)) :
    0 ≤ ⟪x, reducedHodgeLaplacian K f g n x⟫_ℝ := by
  cases n with
  | zero =>
    rw [reducedHodgeLaplacian_zero, LinearMap.coe_comp, Function.comp_apply,
      ← LinearMap.adjoint_inner_left (reducedBoundaryInner K f g 0)]
    exact real_inner_self_nonneg
  | succ m =>
    rw [reducedHodgeLaplacian_succ, LinearMap.add_apply, inner_add_right, LinearMap.coe_comp,
      LinearMap.coe_comp, Function.comp_apply, Function.comp_apply,
      LinearMap.adjoint_inner_right,
      ← LinearMap.adjoint_inner_left (reducedBoundaryInner K f g (m + 1))]
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg

/-- Intertwining identity `Δ_n^{f,g} ∘ ι_n⁻¹ = ι_n⁻¹ ∘ \tilde{Δ}_n^{f,g}` (lines 695–696). -/
theorem hodgeLaplacian_comp_iotaChainEquiv_symm (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) :
    hodgeLaplacian K f g n ∘ₗ (iotaChainEquiv K g n).symm.toLinearMap =
      (iotaChainEquiv K g n).symm.toLinearMap ∘ₗ reducedHodgeLaplacian K f g n := by
  have hcomm : ∀ m : ℕ,
      subcomplexBoundaryInner K f g m ∘ₗ (iotaChainEquiv K g (m + 1)).symm.toLinearMap =
        (iotaChainEquiv K g m).symm.toLinearMap ∘ₗ reducedBoundaryInner K f g m := by
    intro m
    ext y
    have h := LinearMap.congr_fun (reducedBoundaryInner_comp_iotaChainEquiv K f g m)
      ((iotaChainEquiv K g (m + 1)).symm y)
    change reducedBoundaryInner K f g m
        (iotaChainEquiv K g (m + 1) ((iotaChainEquiv K g (m + 1)).symm y)) =
      iotaChainEquiv K g m (subcomplexBoundaryInner K f g m ((iotaChainEquiv K g (m + 1)).symm y))
      at h
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    have h' := congrArg (iotaChainEquiv K g m).symm h
    rw [LinearIsometryEquiv.symm_apply_apply] at h'
    exact h'.symm
  cases n with
  | zero =>
    rw [hodgeLaplacian_zero, reducedHodgeLaplacian_zero, LinearMap.comp_assoc,
      ← iotaChainEquiv_symm_comp_reducedBoundaryInner_adjoint, ← LinearMap.comp_assoc, hcomm 0,
      LinearMap.comp_assoc]
  | succ m =>
    rw [hodgeLaplacian_succ, reducedHodgeLaplacian_succ, LinearMap.add_comp, LinearMap.comp_add]
    congr 1
    · rw [LinearMap.comp_assoc, hcomm m, ← LinearMap.comp_assoc,
        ← iotaChainEquiv_symm_comp_reducedBoundaryInner_adjoint K f g m, LinearMap.comp_assoc]
    · rw [LinearMap.comp_assoc,
        ← iotaChainEquiv_symm_comp_reducedBoundaryInner_adjoint K f g (m + 1),
        ← LinearMap.comp_assoc, hcomm (m + 1), LinearMap.comp_assoc]

end HodgeLaplacian

/-! ### 2. Spectral zeta function and weighted analytic torsion (lines 709–717) -/

section SpectralZeta

variable {V : Type u} [Finite V] [LinearOrder V]

/-- Decreasing list of real eigenvalues of `hodgeLaplacian K f g n`. -/
def hodgeLaplacianEigenvalues (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    Fin (Module.finrank ℝ (WeightedChainInnerSpace K g n)) → ℝ :=
  (isSymmetric_hodgeLaplacian K f g n).eigenvalues rfl

theorem hodgeLaplacianEigenvalues_def (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    hodgeLaplacianEigenvalues K f g n = (isSymmetric_hodgeLaplacian K f g n).eigenvalues rfl := by
  rw [hodgeLaplacianEigenvalues]

theorem hodgeLaplacianEigenvalues_nonneg (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) (i : Fin (Module.finrank ℝ (WeightedChainInnerSpace K g n))) :
    0 ≤ hodgeLaplacianEigenvalues K f g n i :=
  eigenvalue_nonneg_of_nonneg
    ((isSymmetric_hodgeLaplacian K f g n).hasEigenvalue_eigenvalues rfl i)
    (inner_hodgeLaplacian_nonneg K f g n)

/-- Equality of characteristic polynomials of `\tilde{Δ}_n^{f,g}` and `Δ_n^{f,g}` via `ι_n`. -/
theorem charpoly_reducedHodgeLaplacian (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) :
    (reducedHodgeLaplacian K f g n).charpoly = (hodgeLaplacian K f g n).charpoly := by
  have hconj : (iotaChainEquiv K g n).symm.toLinearEquiv.conj (reducedHodgeLaplacian K f g n) =
      hodgeLaplacian K f g n := by
    ext x
    change (iotaChainEquiv K g n).symm
        (reducedHodgeLaplacian K f g n ((iotaChainEquiv K g n).symm.symm x)) =
      hodgeLaplacian K f g n x
    have h := LinearMap.congr_fun (hodgeLaplacian_comp_iotaChainEquiv_symm K f g n)
      ((iotaChainEquiv K g n).symm.symm x)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm
  rw [← hconj, LinearEquiv.charpoly_conj]

/-- Equality of eigenvalue multisets (counted with multiplicities) of `\tilde{Δ}_n^{f,g}` and
`Δ_n^{f,g}`. -/
theorem multiset_eigenvalues_reducedHodgeLaplacian (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) :
    Multiset.map ((isSymmetric_reducedHodgeLaplacian K f g n).eigenvalues rfl) Finset.univ.val =
      Multiset.map (hodgeLaplacianEigenvalues K f g n) Finset.univ.val := by
  have h1 := (isSymmetric_reducedHodgeLaplacian K f g n).roots_charpoly_eq_eigenvalues rfl
  have h2 := (isSymmetric_hodgeLaplacian K f g n).roots_charpoly_eq_eigenvalues rfl
  rw [charpoly_reducedHodgeLaplacian K f g n] at h1
  have h3 := h1.symm.trans h2
  simpa [RCLike.ofReal_real_eq_id, hodgeLaplacianEigenvalues_def] using h3

/-- Spectral zeta function `ζ_n(s) = ∑_{λ > 0} λ^{-s}` of `hodgeLaplacian K f g n`. -/
def spectralZeta (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  by classical exact
    ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
      (hodgeLaplacianEigenvalues K f g n i) ^ (-s)

theorem spectralZeta_def (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) (s : ℝ) :
    spectralZeta K f g n s =
      (by classical exact
        ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
          (hodgeLaplacianEigenvalues K f g n i) ^ (-s)) := by
  rw [spectralZeta]

/-- Derivative of `spectralZeta K f g n` at `s = 0`:
`ζ_n'(0) = - ∑_{λ > 0} log λ`. -/
theorem hasDerivAt_spectralZeta_zero (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) :
    HasDerivAt (spectralZeta K f g n)
      (-(by
        classical
        exact ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
          Real.log (hodgeLaplacianEigenvalues K f g n i))) 0 := by
  classical
  have hterm : ∀ i ∈ Finset.univ.filter (fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
      HasDerivAt (fun s : ℝ ↦ (hodgeLaplacianEigenvalues K f g n i) ^ (-s))
        (-Real.log (hodgeLaplacianEigenvalues K f g n i)) 0 := by
    intro i hi
    have hpos : 0 < hodgeLaplacianEigenvalues K f g n i := (Finset.mem_filter.mp hi).2
    have hd := (hasDerivAt_neg (0 : ℝ)).const_rpow hpos
    simpa only [neg_zero, Real.rpow_zero, mul_neg, mul_one] using hd
  have hf : spectralZeta K f g n = fun s ↦
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
        (hodgeLaplacianEigenvalues K f g n i) ^ (-s) := by
    ext s
    rw [spectralZeta_def]
  have hd : -(by
      classical
      exact ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
        Real.log (hodgeLaplacianEigenvalues K f g n i)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
        -Real.log (hodgeLaplacianEigenvalues K f g n i) := by
    symm
    rw [Finset.sum_neg_distrib]
  rw [hf, hd, show (fun s ↦ ∑ i ∈ Finset.univ.filter
      (fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
        (hodgeLaplacianEigenvalues K f g n i) ^ (-s)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
        fun s : ℝ ↦ (hodgeLaplacianEigenvalues K f g n i) ^ (-s) from
      funext fun s ↦ by rw [Finset.sum_apply]]
  exact HasDerivAt.sum hterm

theorem deriv_spectralZeta_zero (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    deriv (spectralZeta K f g n) 0 =
      -(by
        classical
        exact ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
          Real.log (hodgeLaplacianEigenvalues K f g n i)) :=
  (hasDerivAt_spectralZeta_zero K f g n).deriv

/-- If a simplicial complex has no `m`-simplices, it has no `n`-simplices for any `n ≥ m`. -/
theorem isEmpty_simplex_of_le_of_isEmpty {W : Type*}
    {K : PreAbstractSimplicialComplex W} {m n : ℕ} (hmn : m ≤ n)
    (hEmpty : IsEmpty (Simplex K m)) : IsEmpty (Simplex K n) := by
  refine ⟨fun σ ↦ ?_⟩
  have hcard : m + 1 ≤ σ.1.1.card := by rw [σ.2]; omega
  obtain ⟨τ, hτσ, hτcard⟩ := Finset.exists_subset_card_eq hcard
  have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
  have hτK : τ ∈ K := (K.isRelLowerSet_faces.mem_of_le σ.1.2 hτσ hτne)
  exact hEmpty.false ⟨⟨τ, hτK⟩, hτcard⟩

/-- A simplicial complex on a finite type `W` has no `n`-simplices whenever `Nat.card W ≤ n`. -/
theorem isEmpty_simplex_of_card_le {W : Type*} [Finite W]
    (K : PreAbstractSimplicialComplex W) {n : ℕ} (hn : Nat.card W ≤ n) :
    IsEmpty (Simplex K n) := by
  refine ⟨fun σ ↦ ?_⟩
  have hle : σ.1.1.card ≤ Nat.card W := by
    let _ := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ σ.1.1
  omega

omit [Finite V] [LinearOrder V] in
/-- If `K_g^×` has no `n`-simplices, `WeightedChainInnerSpace K g n` has finrank `0`. -/
theorem finrank_weightedChainInnerSpace_eq_zero_of_isEmpty
    (K : PreAbstractSimplicialComplex V) (g : V → ℝ) {n : ℕ}
    (hEmpty : IsEmpty (Simplex (nonvanishingSubcomplex K g) n)) :
    Module.finrank ℝ (WeightedChainInnerSpace K g n) = 0 := by
  have hsub : Subsingleton (WeightedChainInnerSpace K g n) := ⟨fun x y ↦ by
    apply (WithFormInner.toLinear _ _).injective
    exact Finsupp.ext fun σ ↦ (hEmpty.false σ).elim⟩
  exact Module.finrank_zero_of_subsingleton

/-- Vanishing of `deriv (spectralZeta K f g n) 0` when `K_g^×` has no `n`-simplices. -/
theorem deriv_spectralZeta_zero_of_isEmpty (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    {n : ℕ} (hEmpty : IsEmpty (Simplex (nonvanishingSubcomplex K g) n)) :
    deriv (spectralZeta K f g n) 0 = 0 := by
  rw [deriv_spectralZeta_zero]
  have h0 : Module.finrank ℝ (WeightedChainInnerSpace K g n) = 0 :=
    finrank_weightedChainInnerSpace_eq_zero_of_isEmpty K g hEmpty
  have hFin : IsEmpty (Fin (Module.finrank ℝ (WeightedChainInnerSpace K g n))) := by
    rw [h0]
    infer_instance
  rw [Finset.sum_eq_zero (fun i _ ↦ (hFin.false i).elim), neg_zero]

omit [LinearOrder V] in
/-- Two `Finset.range` sums of a function `F : ℕ → ℝ` that vanishes whenever every simplex of `K`
has cardinality at most `n` agree for `Nat.card V` and `N + 1`. -/
theorem sum_range_card_eq_sum_range_of_vanishes (K : PreAbstractSimplicialComplex V)
    {N : ℕ} (hN : ∀ σ ∈ K, σ.card ≤ N + 1) (F : ℕ → ℝ)
    (hF : ∀ n : ℕ, (∀ σ ∈ K, σ.card ≤ n) → F n = 0) :
    ∑ n ∈ Finset.range (Nat.card V), F n = ∑ n ∈ Finset.range (N + 1), F n := by
  let M := max (Nat.card V) (N + 1)
  have h1 : ∑ n ∈ Finset.range (Nat.card V), F n = ∑ n ∈ Finset.range M, F n := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun n _ hnV ↦ ?_
    rw [Finset.mem_range, not_lt] at hnV
    refine hF n fun σ _ ↦ ?_
    let _ := Fintype.ofFinite V
    have hle : σ.card ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ σ
    exact hle.trans hnV
  have h2 : ∑ n ∈ Finset.range (N + 1), F n = ∑ n ∈ Finset.range M, F n := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun n _ hnN ↦ ?_
    rw [Finset.mem_range, not_lt] at hnN
    exact hF n fun σ hσ ↦ (hN σ hσ).trans hnN
  exact h1.trans h2.symm

/-- Logarithm `log T(K, f, g) = (1 / 2) * ∑ n, (-1)^n n ζ_n'(0)` of the `(f, g)`-weighted
analytic torsion (``). Since every simplex in `K` has dimension strictly below
`Nat.card V`, summing over `Finset.range (Nat.card V)` agrees with summing up to `dim K`. -/
def logWeightedAnalyticTorsion (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n ∈ Finset.range (Nat.card V),
    (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K f g n) 0

theorem logWeightedAnalyticTorsion_def (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    logWeightedAnalyticTorsion K f g =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range (Nat.card V),
        (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K f g n) 0 := by
  rw [logWeightedAnalyticTorsion]

/-- The `(f, g)`-weighted analytic torsion `T(K, f, g) = exp (log T(K, f, g))`. -/
def weightedAnalyticTorsion (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) : ℝ :=
  Real.exp (logWeightedAnalyticTorsion K f g)

theorem weightedAnalyticTorsion_def (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    weightedAnalyticTorsion K f g = Real.exp (logWeightedAnalyticTorsion K f g) := by
  rw [weightedAnalyticTorsion]

/-- Positivity `0 < T(K, f, g)` of the weighted analytic torsion. -/
theorem weightedAnalyticTorsion_pos (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    0 < weightedAnalyticTorsion K f g := by
  rw [weightedAnalyticTorsion_def]
  exact Real.exp_pos _

/-- Agreement of `logWeightedAnalyticTorsion` with the finite sum up to any dimension bound
`N` satisfying `∀ σ ∈ K, σ.card ≤ N + 1`. -/
theorem logWeightedAnalyticTorsion_eq_sum_range_of_le (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) {N : ℕ} (hN : ∀ σ ∈ K, σ.card ≤ N + 1) :
    logWeightedAnalyticTorsion K f g =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K f g n) 0 := by
  rw [logWeightedAnalyticTorsion_def]
  congr 1
  refine sum_range_card_eq_sum_range_of_vanishes K hN _ fun n hn ↦ ?_
  have hEmpty : IsEmpty (Simplex (nonvanishingSubcomplex K g) n) := ⟨fun σ ↦ by
    have hcard := hn σ.1.1 (nonvanishingSubcomplex_le K g σ.1.2)
    have hσ := σ.2
    omega⟩
  rw [deriv_spectralZeta_zero_of_isEmpty K f g hEmpty, mul_zero]

/-- Agreement of `logWeightedAnalyticTorsion` with the finite sum up to `N` whenever
`K.dimension ≤ N`. -/
theorem logWeightedAnalyticTorsion_eq_sum_range_of_dimension_le
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) {N : ℕ}
    (hdim : K.dimension ≤ (N : WithBot ℕ∞)) :
    logWeightedAnalyticTorsion K f g =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K f g n) 0 := by
  refine logWeightedAnalyticTorsion_eq_sum_range_of_le K f g fun σ hσ ↦ ?_
  have hle := (PreAbstractSimplicialComplex.dimension_le_iff.mp hdim) σ hσ
  have hle' : ((σ.card - 1 : ℕ) : WithBot ℕ∞) ≤ ((N : ℕ) : WithBot ℕ∞) := hle
  have hnat : σ.card - 1 ≤ N := by exact_mod_cast hle'
  omega

end SpectralZeta

/-! ### 3. Spectral conjugation, adjoint invariance, and determinant lemmas -/

section SpectralHelpers

private theorem sum_eigenvalues_cast {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (F : ℝ → ℝ) :
    ((by
      classical
      exact ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hT.eigenvalues hn i),
        F (hT.eigenvalues hn i)) : ℝ) =
      ((by
        classical
        exact ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hT.eigenvalues rfl i),
          F (hT.eigenvalues rfl i)) : ℝ) := by
  subst hn
  rfl

/-- Conjugation by a linear equivalence preserves any sum over strictly positive eigenvalues. -/
theorem sum_pos_eigenvalues_eq_of_conj
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {T₁ : E₁ →ₗ[ℝ] E₁} (hT₁ : T₁.IsSymmetric)
    {T₂ : E₂ →ₗ[ℝ] E₂} (hT₂ : T₂.IsSymmetric)
    (e : E₁ ≃ₗ[ℝ] E₂) (he : T₂ ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ T₁) (F : ℝ → ℝ) :
    ((by
      classical
      exact ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hT₁.eigenvalues rfl i),
        F (hT₁.eigenvalues rfl i)) : ℝ) =
      ((by
        classical
        exact ∑ j ∈ (Finset.univ.filter fun j ↦ 0 < hT₂.eigenvalues rfl j),
          F (hT₂.eigenvalues rfl j)) : ℝ) := by
  classical
  have hconj : e.conj T₁ = T₂ := by
    ext y
    change e (T₁ (e.symm y)) = T₂ y
    have h := LinearMap.congr_fun he (e.symm y)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      e.apply_symm_apply] at h
    exact h.symm
  have hcp : T₁.charpoly = T₂.charpoly := by
    rw [← hconj, LinearEquiv.charpoly_conj]
  have hfr : Module.finrank ℝ E₂ = Module.finrank ℝ E₁ := e.symm.finrank_eq
  have heig : hT₁.eigenvalues rfl = hT₂.eigenvalues hfr :=
    (hT₁.eigenvalues_eq_eigenvalues_iff rfl hT₂ hfr).mpr hcp
  have h1 :
      (∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hT₁.eigenvalues rfl i),
          F (hT₁.eigenvalues rfl i)) =
        ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hT₂.eigenvalues hfr i),
          F (hT₂.eigenvalues hfr i) := by
    rw [heig]
  exact h1.trans (sum_eigenvalues_cast hT₂ hfr F)

theorem isSymmetric_smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (c : ℝ) : (c • T).IsSymmetric := by
  intro x y
  simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [hT x y]

theorem linearMap_adjoint_smul_real {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (c : ℝ) (A : E₁ →ₗ[ℝ] E₂) : (c • A).adjoint = c • A.adjoint := by
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_right, LinearMap.smul_apply, LinearMap.smul_apply,
    real_inner_smul_left, real_inner_smul_right, LinearMap.adjoint_inner_right]

theorem eigenvalues_smul_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {a : ℝ} (ha : 0 ≤ a) :
    (isSymmetric_smul_real hT a).eigenvalues rfl = fun i ↦ a * hT.eigenvalues rfl i := by
  let b := (hT.eigenvectorBasis rfl).toBasis
  have hmat : (a • T).toMatrix b b = Matrix.diagonal (fun i ↦ a * hT.eigenvalues rfl i) := by
    ext i j
    rw [map_smul (LinearMap.toMatrix b b) a T, Matrix.smul_apply, smul_eq_mul,
      show T.toMatrix b b = Matrix.diagonal (RCLike.ofReal ∘ hT.eigenvalues rfl) from
        hT.toMatrix_eigenvectorBasis rfl]
    by_cases hij : i = j <;> simp [hij]
  have hcp : (a • T).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (a * hT.eigenvalues rfl i)) := by
    rw [← LinearMap.charpoly_toMatrix (a • T) b, hmat, Matrix.charpoly_diagonal]
  have hroots : (a • T).charpoly.roots =
      Multiset.map (fun i ↦ a * hT.eigenvalues rfl i) Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hsort : ((a • T).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn (fun i ↦ a * hT.eigenvalues rfl i) := by
    rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
    have hanti : Antitone (fun i ↦ a * hT.eigenvalues rfl i) := fun i j hij ↦
      mul_le_mul_of_nonneg_left ((hT.eigenvalues_antitone rfl) hij) ha
    convert List.mergeSort_of_pairwise _
    · simp only [Function.comp_def, RCLike.re_to_real]
    · simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hanti.sortedGE_ofFn
  have hsort2 := (isSymmetric_smul_real hT a).sort_roots_charpoly_eq_eigenvalues rfl
  rw [hsort2] at hsort
  exact List.ofFn_inj.mp hsort

/-- Intertwining of `hodgeLaplacian` induced by isometric chain maps scaling `∂` by `c`. -/
theorem hodgeLaplacian_conj_of_boundary {V : Type u} [Finite V] [LinearOrder V]
    (K₁ K₂ : PreAbstractSimplicialComplex V) (f₁ f₂ g₁ g₂ : V → ℝ) (c : ℝ)
    (e : (n : ℕ) → WeightedChainInnerSpace K₁ g₁ n ≃ₗᵢ[ℝ] WeightedChainInnerSpace K₂ g₂ n)
    (hbd : ∀ m : ℕ,
      subcomplexBoundaryInner K₂ f₂ g₂ m ∘ₗ (e (m + 1)).toLinearMap =
        c • ((e m).toLinearMap ∘ₗ subcomplexBoundaryInner K₁ f₁ g₁ m))
    (n : ℕ) :
    hodgeLaplacian K₂ f₂ g₂ n ∘ₗ (e n).toLinearMap =
      (e n).toLinearMap ∘ₗ ((c ^ 2) • hodgeLaplacian K₁ f₁ g₁ n) := by
  have hadj : ∀ m : ℕ,
      (subcomplexBoundaryInner K₂ f₂ g₂ m).adjoint ∘ₗ (e m).toLinearMap =
        c • ((e (m + 1)).toLinearMap ∘ₗ (subcomplexBoundaryInner K₁ f₁ g₁ m).adjoint) := by
    intro m
    ext y
    refine ext_inner_left ℝ fun x ↦ ?_
    obtain ⟨z, rfl⟩ := (e (m + 1)).surjective x
    have hbdz := LinearMap.congr_fun (hbd m) z
    simp only [LinearMap.coe_comp, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply] at hbdz ⊢
    change ⟪e (m + 1) z, (subcomplexBoundaryInner K₂ f₂ g₂ m).adjoint (e m y)⟫_ℝ =
      ⟪e (m + 1) z, c • e (m + 1) ((subcomplexBoundaryInner K₁ f₁ g₁ m).adjoint y)⟫_ℝ
    rw [LinearMap.adjoint_inner_right, hbdz, real_inner_smul_left, real_inner_smul_right,
      LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
      LinearMap.adjoint_inner_right]
  ext x
  cases n with
  | zero =>
    have h0 := LinearMap.congr_fun (hadj 0) x
    simp only [LinearMap.coe_comp, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply] at h0
    simp only [hodgeLaplacian_zero, LinearMap.coe_comp, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply]
    rw [h0, map_smul]
    have h1 := LinearMap.congr_fun (hbd 0) ((subcomplexBoundaryInner K₁ f₁ g₁ 0).adjoint x)
    simp only [LinearMap.coe_comp, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply] at h1
    rw [h1, smul_smul, ← sq, map_smul]
  | succ m =>
    have hbdm := LinearMap.congr_fun (hbd m) x
    have hadjm := LinearMap.congr_fun (hadj m) (subcomplexBoundaryInner K₁ f₁ g₁ m x)
    have hadjm1 := LinearMap.congr_fun (hadj (m + 1)) x
    have hbdm1 := LinearMap.congr_fun (hbd (m + 1))
      ((subcomplexBoundaryInner K₁ f₁ g₁ (m + 1)).adjoint x)
    simp only [LinearMap.coe_comp, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply]
      at hbdm hadjm hadjm1 hbdm1
    simp only [hodgeLaplacian_succ, LinearMap.coe_comp, LinearMap.add_apply, LinearMap.smul_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply]
    rw [hbdm, map_smul, hadjm, smul_smul, ← sq, hadjm1, map_smul, hbdm1, smul_smul, ← sq,
      ← smul_add, map_smul, map_add]

/-- For any linear map `A : E₁ →ₗ[ℝ] E₂` between finite-dimensional inner product spaces,
`∑_{λ > 0} log λ` for `A^* ∘ A` equals `∑_{λ > 0} log λ` for `A ∘ A^*`. -/
theorem sum_log_pos_eigenvalues_adjoint_comp_eq_comp_adjoint
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →ₗ[ℝ] E₂) :
    ((by
      classical
      exact ∑ i ∈ (Finset.univ.filter
        fun i ↦ 0 < (LinearMap.isSymmetric_adjoint_comp_self A).eigenvalues rfl i),
        Real.log ((LinearMap.isSymmetric_adjoint_comp_self A).eigenvalues rfl i)) : ℝ) =
      ((by
        classical
        exact ∑ j ∈ (Finset.univ.filter
          fun j ↦ 0 < (LinearMap.isSymmetric_self_comp_adjoint A).eigenvalues rfl j),
          Real.log ((LinearMap.isSymmetric_self_comp_adjoint A).eigenvalues rfl j)) : ℝ) := by
  classical
  let T₁ : Module.End ℝ E₁ := A.adjoint ∘ₗ A
  let T₂ : Module.End ℝ E₂ := A ∘ₗ A.adjoint
  have hT₁ : T₁.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self A
  have hT₂ : T₂.IsSymmetric := LinearMap.isSymmetric_self_comp_adjoint A
  let ev₁ : Fin (Module.finrank ℝ E₁) → ℝ := hT₁.eigenvalues rfl
  let ev₂ : Fin (Module.finrank ℝ E₂) → ℝ := hT₂.eigenvalues rfl
  have hcard : ∀ μ : ℝ, 0 < μ →
      (Finset.univ.filter fun i ↦ ev₁ i = μ).card =
        (Finset.univ.filter fun j ↦ ev₂ j = μ).card := by
    intro μ hμ
    have hc₁ : (Finset.univ.filter fun i ↦ ev₁ i = μ).card =
        Module.finrank ℝ (T₁.eigenspace μ) := by
      simpa [ev₁] using hT₁.card_filter_eigenvalues_eq rfl μ
    have hc₂ : (Finset.univ.filter fun j ↦ ev₂ j = μ).card =
        Module.finrank ℝ (T₂.eigenspace μ) := by
      simpa [ev₂] using hT₂.card_filter_eigenvalues_eq rfl μ
    rw [hc₁, hc₂]
    let e : T₁.eigenspace μ ≃ₗ[ℝ] T₂.eigenspace μ :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨A v, Module.End.mem_eigenspace_iff.mpr (by
          have hv' : A.adjoint (A v) = μ • v := Module.End.mem_eigenspace_iff.mp hv
          change A (A.adjoint (A v)) = μ • A v
          rw [hv', map_smul])⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨μ⁻¹ • A.adjoint w, Module.End.mem_eigenspace_iff.mpr (by
          have hw' : A (A.adjoint w) = μ • w := Module.End.mem_eigenspace_iff.mp hw
          change A.adjoint (A (μ⁻¹ • A.adjoint w)) = μ • (μ⁻¹ • A.adjoint w)
          rw [map_smul, map_smul, hw', map_smul, smul_smul, smul_smul, mul_comm μ μ⁻¹])⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by
          dsimp only
          have hv' : A.adjoint (A v) = μ • v := Module.End.mem_eigenspace_iff.mp hv
          rw [hv', smul_smul, inv_mul_cancel₀ hμ.ne', one_smul])
        right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
          dsimp only
          have hw' : A (A.adjoint w) = μ • w := Module.End.mem_eigenspace_iff.mp hw
          rw [map_smul, hw', smul_smul, inv_mul_cancel₀ hμ.ne', one_smul])
        map_add' := fun _ _ ↦ Subtype.ext (map_add A _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul A _ _) }
    exact e.finrank_eq
  let S : Finset ℝ :=
    (Finset.univ.filter (fun i ↦ 0 < ev₁ i)).image ev₁ ∪
      (Finset.univ.filter (fun j ↦ 0 < ev₂ j)).image ev₂
  have hSpos : ∀ μ ∈ S, 0 < μ := by
    intro μ hμS
    rcases Finset.mem_union.mp hμS with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
  have hsum : ∀ {k : ℕ} (f : Fin k → ℝ),
      (∀ i ∈ Finset.univ.filter (fun i ↦ 0 < f i), f i ∈ S) →
      ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < f i), Real.log (f i) =
        ∑ μ ∈ S, ((Finset.univ.filter fun i ↦ f i = μ).card : ℝ) * Real.log μ := by
    intro k f hmap
    rw [← Finset.sum_fiberwise_of_maps_to (t := S) hmap]
    refine Finset.sum_congr rfl fun μ hμS ↦ ?_
    have hμ := hSpos μ hμS
    have hfilt : ((Finset.univ.filter (fun i ↦ 0 < f i)).filter fun i ↦ f i = μ) =
        Finset.univ.filter fun i ↦ f i = μ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hμ, h⟩⟩
    rw [hfilt]
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  have h1 :
      ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < ev₁ i), Real.log (ev₁ i) =
        ∑ μ ∈ S, ((Finset.univ.filter fun i ↦ ev₁ i = μ).card : ℝ) * Real.log μ :=
    hsum ev₁ fun i hi ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem ev₁ hi)
  have h2 :
      ∑ j ∈ (Finset.univ.filter fun j ↦ 0 < ev₂ j), Real.log (ev₂ j) =
        ∑ μ ∈ S, ((Finset.univ.filter fun j ↦ ev₂ j = μ).card : ℝ) * Real.log μ :=
    hsum ev₂ fun j hj ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem ev₂ hj)
  calc
    ((by
      classical
      exact ∑ i ∈ (Finset.univ.filter
        fun i ↦ 0 < (LinearMap.isSymmetric_adjoint_comp_self A).eigenvalues rfl i),
        Real.log ((LinearMap.isSymmetric_adjoint_comp_self A).eigenvalues rfl i)) : ℝ)
      = ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < ev₁ i), Real.log (ev₁ i) :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
    _ = ∑ μ ∈ S, ((Finset.univ.filter fun i ↦ ev₁ i = μ).card : ℝ) * Real.log μ := h1
    _ = ∑ μ ∈ S, ((Finset.univ.filter fun j ↦ ev₂ j = μ).card : ℝ) * Real.log μ :=
        Finset.sum_congr rfl fun μ hμS ↦ by rw [hcard μ (hSpos μ hμS)]
    _ = ∑ j ∈ (Finset.univ.filter fun j ↦ 0 < ev₂ j), Real.log (ev₂ j) := h2.symm
    _ = ((by
      classical
      exact ∑ j ∈ (Finset.univ.filter
        fun j ↦ 0 < (LinearMap.isSymmetric_self_comp_adjoint A).eigenvalues rfl j),
        Real.log ((LinearMap.isSymmetric_self_comp_adjoint A).eigenvalues rfl j)) : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ rfl

/-- For a positive-semidefinite symmetric operator `T` with trivial kernel, the product of all
positive eigenvalues equals `LinearMap.det T`. -/
theorem prod_pos_eigenvalues_eq_det_of_ker_eq_bot
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hnn : ∀ x : E, 0 ≤ ⟪x, T x⟫_ℝ)
    (hker : LinearMap.ker T = ⊥) :
    ((by
      classical
      exact ∏ i ∈ (Finset.univ.filter fun i ↦ 0 < hT.eigenvalues rfl i), hT.eigenvalues rfl i) :
      ℝ) = LinearMap.det T := by
  classical
  have hpos : ∀ i, 0 < hT.eigenvalues rfl i := by
    intro i
    have hge : 0 ≤ hT.eigenvalues rfl i :=
      eigenvalue_nonneg_of_nonneg (hT.hasEigenvalue_eigenvalues rfl i) hnn
    refine lt_of_le_of_ne hge (fun heq ↦ ?_)
    have hv : T (hT.eigenvectorBasis rfl i) = 0 := by
      simp [hT.apply_eigenvectorBasis rfl i, ← heq]
    have hmem : hT.eigenvectorBasis rfl i ∈ LinearMap.ker T := LinearMap.mem_ker.mpr hv
    rw [hker, Submodule.mem_bot] at hmem
    have hne := (hT.eigenvectorBasis rfl).orthonormal.ne_zero i
    exact hne hmem
  have hfilt : (Finset.univ.filter fun i ↦ 0 < hT.eigenvalues rfl i) = Finset.univ := by
    ext i
    simp [hpos i]
  rw [hfilt]
  let b := (hT.eigenvectorBasis rfl).toBasis
  rw [← LinearMap.det_toMatrix b T,
    show T.toMatrix b b = Matrix.diagonal (RCLike.ofReal ∘ hT.eigenvalues rfl) from
      hT.toMatrix_eigenvectorBasis rfl,
    Matrix.det_diagonal]
  simp

/-- If `T` acts diagonally in a vector-space basis `b : Module.Basis ι ℝ E` with eigenvalues
`d : ι → ℝ`, then the product of positive eigenvalues of `T` equals
`∏ i ∈ (Finset.univ.filter fun i ↦ 0 < d i), d i`. -/
theorem prod_pos_eigenvalues_of_basis_eigenvector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (d : ι → ℝ)
    (hdiag : ∀ i : ι, T (b i) = d i • b i) :
    ((by
      classical
      exact ∏ j ∈ (Finset.univ.filter fun j ↦ 0 < hT.eigenvalues rfl j), hT.eigenvalues rfl j) :
      ℝ) =
      ((by
        classical
        exact ∏ i ∈ (Finset.univ.filter fun i ↦ 0 < d i), d i) : ℝ) := by
  classical
  have hmat : T.toMatrix b b = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, hdiag j, map_smul, b.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2
    · rw [h1]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have hcp : T.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
    rw [← LinearMap.charpoly_toMatrix T b, hmat, Matrix.charpoly_diagonal]
  have hroots : T.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hms : Finset.univ.val.map (hT.eigenvalues rfl) = Finset.univ.val.map d := by
    have h1 := hT.roots_charpoly_eq_eigenvalues rfl
    rw [hroots] at h1
    simpa [RCLike.ofReal_real_eq_id] using h1.symm
  have lhs_eq :
      ((by
        classical
        exact ∏ j ∈ (Finset.univ.filter fun j ↦ 0 < hT.eigenvalues rfl j),
          hT.eigenvalues rfl j) : ℝ) =
        ((Finset.univ.val.map (hT.eigenvalues rfl)).filter (0 < ·)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.filter_map]
    congr 2
  have rhs_eq :
      ((by
        classical
        exact ∏ i ∈ (Finset.univ.filter fun i ↦ 0 < d i), d i) : ℝ) =
        ((Finset.univ.val.map d).filter (0 < ·)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.filter_map]
    congr 2
  rw [lhs_eq, rhs_eq, hms]

end SpectralHelpers

end Papers.arxiv_2103_04252
