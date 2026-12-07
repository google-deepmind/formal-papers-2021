module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mukund Madhav Mishra and Rachna Aggarwal, "Group of isometries of the Hilbert ball equipped with
the Caratheodory metric", arXiv:2108.05703 (v2), https://arxiv.org/abs/2108.05703. Original paper
copyright (c) 2021 Mukund Madhav Mishra and Rachna Aggarwal, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Spectral.NormalMultiplicity.Basic
public import Papers.arxiv_2108_05703.ProjectiveDynamics

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Special Subclasses, Reducing Subspaces, and Spectral Structure in `G`

This module formalizes the reducing-subspace decompositions and spectral characterizations of
special subclasses of the Pontryagin isometry group `G` (`kreinIsometryGroup H`) from Section 3
(lines 179–340) of Mukund Madhav Mishra and Rachna Aggarwal, *"Group of isometries of Hilbert ball
equipped with the Carathéodory metric"*, `arXiv:2108.05703v2`.

## Main declarations

* `directSumCLM`, `isUnit_directSumCLM_iff`, `spectrum_directSumCLM`: block-diagonal direct-sum
  bounded operators `T₁ ⊕ T₂` on `WithLp 2 (E₁ × E₂)` and the spectral union identity
  `σ(T₁ ⊕ T₂) = σ(T₁) ∪ σ(T₂)`.
* `kreinSubspaceLift`, `kreinOrthLinearIsometryEquiv`,
  `isReducing_kreinSubspaceLift_of_mem_of_reducing`,
  `isUnitarilyEquiv_kreinCanonical_directSum_of_mem_of_reducing`,
  `exists_closed_invariant_not_orthogonal_invariant_l2_int`: lifted subspaces `K ⊕ ℂ`, reducing
  decomposition under `kreinCanonical θ U ξ` when `ξ ∈ K` and `K` reduces `U`, and the
  bilateral-shift counterexample on `ℓ²(ℤ, ℂ)` when `K` is merely `U`-invariant.
* `kreinSpanSubspace`, `isReducing_kreinSpanSubspace_kreinCanonical_iff`: characterization of
  reducibility along `⟨ξ⟩ ⊕ ℂ` for `ξ ≠ 0` by `U ξ = r • ξ` with `‖r‖ = 1`.

## Source correspondence

From `main.tex` (`arXiv:2108.05703v2`, Section 3, lines 179–340):
* Proposition 3.3 (lines 179–207): `kreinSpanSubspace`,
  `isReducing_kreinSpanSubspace_kreinCanonical_iff`.
* Proposition 3.5 (lines 237–263): `kreinSubspaceLift`,
  `isReducing_kreinSubspaceLift_of_mem_of_reducing`,
  `isUnitarilyEquiv_kreinCanonical_directSum_of_mem_of_reducing`,
  `exists_closed_invariant_not_orthogonal_invariant_l2_int`.

## Formalization Notes

In `arXiv:2108.05703v2`, Proposition 3.5 (lines 237–263), the hypothesis assumes only that the
closed subspace `K ⊆ H` containing `ξ` is invariant under `U`, and concludes that `T` decomposes
`H ⊕ ℂ` into `K ⊕ ℂ` and `(K ⊕ ℂ)⊥` via `T(y, 0) = (U(y), 0) ∈ (K ⊕ ℂ)⊥` for `y ∈ K⊥`. In
infinite dimensions, a closed `U`-invariant subspace of a unitary operator `U` need not reduce `U`:
on `ℓ²(ℤ, ℂ)` with the bilateral shift `U`, `K = {x | ∀ n < 0, x n = 0}` is closed and
`U`-invariant and contains `ξ = e₀`, yet `T(e_{-1}, 0) = (e₀, 0) ∉ (K ⊕ ℂ)⊥`; see
`exists_closed_invariant_not_orthogonal_invariant_l2_int`. The decomposition holds whenever `K`
reduces `U` (`U(K) ⊆ K` and `U*(K) ⊆ K`); see `isReducing_kreinSubspaceLift_of_mem_of_reducing`.
-/

public section
noncomputable section

open Filter Function Metric Set Submodule
open scoped ComplexConjugate ENNReal NNReal Topology lp

namespace Papers.arxiv_2108_05703

open InnerProductSpace ContinuousLinearMap

/-! ### Part 1: Direct-sum operator spectrum and subspace decompositions `K ⊕ ℂ`, `⟨ξ⟩ ⊕ ℂ` -/

section DirectSumOps

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]

/-- Block-diagonal continuous linear operator `T₁ ⊕ T₂` on `WithLp 2 (E₁ × E₂)`. -/
def directSumCLM (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂) :
    WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap.comp
    ((T₁.prodMap T₂).comp (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).toContinuousLinearMap)

@[simp, grind =]
theorem directSumCLM_apply (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂) (u : WithLp 2 (E₁ × E₂)) :
    directSumCLM T₁ T₂ u =
      WithLp.toLp 2 (T₁ (WithLp.ofLp u).1, T₂ (WithLp.ofLp u).2) := by
  rfl

@[simp]
theorem directSumCLM_one :
    directSumCLM (1 : E₁ →L[ℂ] E₁) (1 : E₂ →L[ℂ] E₂) = 1 := by
  ext u
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp

@[simp]
theorem directSumCLM_sub (S₁ T₁ : E₁ →L[ℂ] E₁) (S₂ T₂ : E₂ →L[ℂ] E₂) :
    directSumCLM (S₁ - T₁) (S₂ - T₂) = directSumCLM S₁ S₂ - directSumCLM T₁ T₂ := by
  ext u
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp

@[simp]
theorem directSumCLM_smul (c : ℂ) (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂) :
    directSumCLM (c • T₁) (c • T₂) = c • directSumCLM T₁ T₂ := by
  ext u
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp

@[simp]
theorem directSumCLM_mul (S₁ T₁ : E₁ →L[ℂ] E₁) (S₂ T₂ : E₂ →L[ℂ] E₂) :
    directSumCLM (S₁ * T₁) (S₂ * T₂) = directSumCLM S₁ S₂ * directSumCLM T₁ T₂ := by
  ext u
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp

/-- `directSumCLM T₁ T₂` is invertible in `WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)` if and only
if both `T₁` and `T₂` are invertible. -/
theorem isUnit_directSumCLM_iff (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂) :
    IsUnit (directSumCLM T₁ T₂) ↔ IsUnit T₁ ∧ IsUnit T₂ := by
  constructor
  · rintro ⟨u, hu⟩
    let R : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂) := ↑u⁻¹
    have hTR : directSumCLM T₁ T₂ * R = 1 := by rw [← hu]; exact Units.mul_inv u
    have hRT : R * directSumCLM T₁ T₂ = 1 := by rw [← hu]; exact Units.inv_mul u
    let inl : E₁ →L[ℂ] WithLp 2 (E₁ × E₂) :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℂ E₁ E₂)
    let inr : E₂ →L[ℂ] WithLp 2 (E₁ × E₂) :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℂ E₁ E₂)
    let S₁ : E₁ →L[ℂ] E₁ := (WithLp.fstL 2 ℂ E₁ E₂).comp (R.comp inl)
    let S₂ : E₂ →L[ℂ] E₂ := (WithLp.sndL 2 ℂ E₁ E₂).comp (R.comp inr)
    refine ⟨isUnit_iff_exists.mpr ⟨S₁, ?_, ?_⟩, isUnit_iff_exists.mpr ⟨S₂, ?_, ?_⟩⟩
    · ext x₁
      have h1 := congrArg (fun v : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp v).1)
        (DFunLike.congr_fun hTR (WithLp.toLp 2 (x₁, 0)))
      simpa [S₁, inl] using h1
    · ext x₁
      have h1 := congrArg (fun v : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp v).1)
        (DFunLike.congr_fun hRT (WithLp.toLp 2 (x₁, 0)))
      simpa [S₁, inl] using h1
    · ext x₂
      have h2 := congrArg (fun v : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp v).2)
        (DFunLike.congr_fun hTR (WithLp.toLp 2 (0, x₂)))
      simpa [S₂, inr] using h2
    · ext x₂
      have h2 := congrArg (fun v : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp v).2)
        (DFunLike.congr_fun hRT (WithLp.toLp 2 (0, x₂)))
      simpa [S₂, inr] using h2
  · rintro ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
    refine isUnit_iff_exists.mpr ⟨directSumCLM ↑u₁⁻¹ ↑u₂⁻¹, ?_, ?_⟩
    · rw [← directSumCLM_mul, Units.mul_inv, Units.mul_inv, directSumCLM_one]
    · rw [← directSumCLM_mul, Units.inv_mul, Units.inv_mul, directSumCLM_one]

/-- Spectrum of a block-diagonal operator `directSumCLM T₁ T₂`:
`spectrum ℂ (directSumCLM T₁ T₂) = spectrum ℂ T₁ ∪ spectrum ℂ T₂`. -/
theorem spectrum_directSumCLM (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂) :
    spectrum ℂ (directSumCLM T₁ T₂) = spectrum ℂ T₁ ∪ spectrum ℂ T₂ := by
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, mem_union, ← directSumCLM_one,
    ← directSumCLM_smul, ← directSumCLM_sub, isUnit_directSumCLM_iff, not_and_or]

end DirectSumOps

section KreinSubspaceDecomp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Subspace `K ⊕ ℂ` of `WithLp 2 (H × ℂ)` associated with a `ℂ`-subspace `K` of `H`. -/
def kreinSubspaceLift (K : Submodule ℂ H) : Submodule ℂ (WithLp 2 (H × ℂ)) where
  carrier := {u | (WithLp.ofLp u).1 ∈ K}
  add_mem' ha hb := K.add_mem ha hb
  zero_mem' := K.zero_mem
  smul_mem' c _ ha := K.smul_mem c ha

@[simp, grind =]
theorem mem_kreinSubspaceLift_iff {K : Submodule ℂ H} {u : WithLp 2 (H × ℂ)} :
    u ∈ kreinSubspaceLift K ↔ (WithLp.ofLp u).1 ∈ K := by
  rfl

/-- Closedness of `kreinSubspaceLift K` whenever `K` is closed in `H`. -/
theorem isClosed_kreinSubspaceLift {K : Submodule ℂ H} (hK : IsClosed (K : Set H)) :
    IsClosed (kreinSubspaceLift K : Set (WithLp 2 (H × ℂ))) :=
  hK.preimage (WithLp.fstL 2 ℂ H ℂ).continuous

/-- Characterization of the orthogonal complement `(kreinSubspaceLift K)ᗮ` as `Kᗮ ⊕ {0}`. -/
theorem mem_orthogonal_kreinSubspaceLift_iff {K : Submodule ℂ H} {u : WithLp 2 (H × ℂ)} :
    u ∈ (kreinSubspaceLift K)ᗮ ↔ (WithLp.ofLp u).1 ∈ Kᗮ ∧ (WithLp.ofLp u).2 = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro horth
    refine ⟨(Submodule.mem_orthogonal K _).mpr fun x hx ↦ ?_, ?_⟩
    · have h := horth (WithLp.toLp 2 (x, 0)) hx
      simpa [WithLp.prod_inner_apply] using h
    · have h := horth (WithLp.toLp 2 (0, 1)) K.zero_mem
      simpa [WithLp.prod_inner_apply] using h
  · rintro ⟨hx, hz⟩ v hv
    rw [WithLp.prod_inner_apply, (Submodule.mem_orthogonal K _).mp hx _ hv, hz, inner_zero_right,
      add_zero]

/-- Embedding of `Kᗮ` onto `(kreinSubspaceLift K)ᗮ` sending `y ↦ (y, 0)`. -/
def kreinOrthLinearIsometryEquiv (K : Submodule ℂ H) :
    Kᗮ ≃ₗᵢ[ℂ] (kreinSubspaceLift K)ᗮ where
  toFun y := ⟨WithLp.toLp 2 ((y : H), 0),
    mem_orthogonal_kreinSubspaceLift_iff.mpr ⟨y.2, rfl⟩⟩
  invFun u := ⟨(WithLp.ofLp (u : WithLp 2 (H × ℂ))).1,
    (mem_orthogonal_kreinSubspaceLift_iff.mp u.2).1⟩
  map_add' _ _ := by
    ext1
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp
  map_smul' _ _ := by
    ext1
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp
  left_inv _ := by ext; rfl
  right_inv u := by
    ext1
    refine WithLp.ofLp_injective 2 <| Prod.ext rfl ?_
    exact ((mem_orthogonal_kreinSubspaceLift_iff.mp u.2).2).symm
  norm_map' y := by
    change ‖WithLp.toLp 2 ((y : H), (0 : ℂ))‖ = ‖(y : H)‖
    have hsq : ‖WithLp.toLp 2 ((y : H), (0 : ℂ))‖ ^ 2 = ‖(y : H)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem coe_kreinOrthLinearIsometryEquiv (K : Submodule ℂ H) (y : Kᗮ) :
    (kreinOrthLinearIsometryEquiv K y : WithLp 2 (H × ℂ)) = WithLp.toLp 2 ((y : H), 0) := by
  rfl

/-- **Proposition 3.5 (`arXiv:2108.05703v2`, repaired)**: if `K` is a subspace of `H` containing
`ξ` that reduces `U` (invariant under both `U` and `U*`), then `T = kreinCanonical θ U ξ` leaves
both `kreinSubspaceLift K` and `(kreinSubspaceLift K)ᗮ` invariant and acts on
`(kreinSubspaceLift K)ᗮ` as `e^{iθ} U|_{Kᗮ}`. -/
theorem isReducing_kreinSubspaceLift_of_mem_of_reducing [CompleteSpace H]
    (θ : ℝ) (U : unitary (H →L[ℂ] H)) {ξ : H} {K : Submodule ℂ H}
    (hξ : ξ ∈ K) (hU : ∀ x ∈ K, (U : H →L[ℂ] H) x ∈ K)
    (hUstar : ∀ x ∈ K, (star (U : H →L[ℂ] H)) x ∈ K) :
    (∀ u ∈ kreinSubspaceLift K, kreinOp (kreinCanonical θ U ξ) u ∈ kreinSubspaceLift K) ∧
      (∀ u ∈ (kreinSubspaceLift K)ᗮ,
        kreinOp (kreinCanonical θ U ξ) u ∈ (kreinSubspaceLift K)ᗮ) ∧
      ∀ y ∈ Kᗮ,
        kreinOp (kreinCanonical θ U ξ) (WithLp.toLp 2 (y, 0)) =
          WithLp.toLp 2
            ((Complex.exp ((θ : ℂ) * Complex.I) • (U : H →L[ℂ] H)) y, 0) := by
  have horth_step : ∀ y ∈ Kᗮ,
      kreinOp (kreinCanonical θ U ξ) (WithLp.toLp 2 (y, 0)) =
        WithLp.toLp 2
          ((Complex.exp ((θ : ℂ) * Complex.I) • (U : H →L[ℂ] H)) y, 0) := by
    intro y hy
    have horth_ξ : y ∈ (Submodule.span ℂ {ξ})ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        ((Submodule.mem_orthogonal K _).mp hy ξ hξ)
    rw [kreinOp_kreinCanonical, smul_apply, kreinBlockCLM_apply, mul_apply_eq_comp]
    simp only [boostPosOp_apply_of_mem_orthogonal horth_ξ,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp horth_ξ, zero_smul, add_zero,
      mul_zero]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp
  refine ⟨?_, ?_, horth_step⟩
  · intro u hu
    rw [mem_kreinSubspaceLift_iff, kreinOp_kreinCanonical, smul_apply, kreinBlockCLM_apply,
      mul_apply_eq_comp]
    simp only [WithLp.ofLp_smul, Prod.smul_fst]
    refine K.smul_mem _ (K.add_mem (hU _ ?_) (K.smul_mem _ (hU ξ hξ)))
    rw [boostPosOp_apply]
    exact K.add_mem hu (K.smul_mem _ (K.smul_mem _ hξ))
  · intro u hu
    obtain ⟨hy, hz⟩ := mem_orthogonal_kreinSubspaceLift_iff.mp hu
    have hu_eq : u = WithLp.toLp 2 ((WithLp.ofLp u).1, 0) :=
      WithLp.ofLp_injective 2 <| Prod.ext rfl hz
    rw [hu_eq, horth_step _ hy, mem_orthogonal_kreinSubspaceLift_iff]
    refine ⟨(Submodule.mem_orthogonal K _).mpr fun w hw ↦ ?_, rfl⟩
    simp only [smul_apply, inner_smul_right]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      (Submodule.mem_orthogonal K _).mp hy _ (hUstar w hw), mul_zero]

/-- Direct-sum unitary equivalence for `kreinCanonical θ U ξ` when `K` is a closed reducing
subspace of `U` containing `ξ`. -/
theorem isUnitarilyEquiv_kreinCanonical_directSum_of_mem_of_reducing [CompleteSpace H]
    (θ : ℝ) (U : unitary (H →L[ℂ] H)) {ξ : H} {K : Submodule ℂ H}
    (hK : IsClosed (K : Set H)) (hξ : ξ ∈ K)
    (hU : ∀ x ∈ K, (U : H →L[ℂ] H) x ∈ K)
    (hUstar : ∀ x ∈ K, (star (U : H →L[ℂ] H)) x ∈ K) :
    have : CompleteSpace (kreinSubspaceLift K) := (isClosed_kreinSubspaceLift hK).completeSpace_coe
    have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
    let hred := isReducing_kreinSubspaceLift_of_mem_of_reducing θ U hξ hU hUstar
    let T₁ : kreinSubspaceLift K →L[ℂ] kreinSubspaceLift K :=
      (kreinOp (kreinCanonical θ U ξ)).restrict hred.1
    let T₂ : Kᗮ →L[ℂ] Kᗮ :=
      (Complex.exp ((θ : ℂ) * Complex.I) • (U : H →L[ℂ] H)).restrict fun y hy ↦ by
        have hmem := hred.2.1 (WithLp.toLp 2 (y, 0))
          (mem_orthogonal_kreinSubspaceLift_iff.mpr ⟨hy, rfl⟩)
        rw [hred.2.2 y hy, mem_orthogonal_kreinSubspaceLift_iff] at hmem
        exact hmem.1
    (kreinOp (kreinCanonical θ U ξ)).IsUnitarilyEquiv (directSumCLM T₁ T₂) := by
  have : CompleteSpace (kreinSubspaceLift K) := (isClosed_kreinSubspaceLift hK).completeSpace_coe
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  let hred := isReducing_kreinSubspaceLift_of_mem_of_reducing θ U hξ hU hUstar
  let T₁ : kreinSubspaceLift K →L[ℂ] kreinSubspaceLift K :=
    (kreinOp (kreinCanonical θ U ξ)).restrict hred.1
  let T₂ : Kᗮ →L[ℂ] Kᗮ :=
    (Complex.exp ((θ : ℂ) * Complex.I) • (U : H →L[ℂ] H)).restrict fun y hy ↦ by
      have hmem := hred.2.1 (WithLp.toLp 2 (y, 0))
        (mem_orthogonal_kreinSubspaceLift_iff.mpr ⟨hy, rfl⟩)
      rw [hred.2.2 y hy, mem_orthogonal_kreinSubspaceLift_iff] at hmem
      exact hmem.1
  have : (kreinSubspaceLift K).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (kreinSubspaceLift K)
  let eSplit : WithLp 2 (H × ℂ) ≃ₗᵢ[ℂ]
      WithLp 2 ((kreinSubspaceLift K) × (kreinSubspaceLift K)ᗮ) :=
    (kreinSubspaceLift K).orthogonalDecomposition
  let eRight : WithLp 2 ((kreinSubspaceLift K) × (kreinSubspaceLift K)ᗮ) ≃ₗᵢ[ℂ]
      WithLp 2 ((kreinSubspaceLift K) × Kᗮ) :=
    { toFun := fun p ↦ WithLp.toLp 2
        ((WithLp.ofLp p).1, (kreinOrthLinearIsometryEquiv K).symm (WithLp.ofLp p).2)
      invFun := fun q ↦ WithLp.toLp 2
        ((WithLp.ofLp q).1, kreinOrthLinearIsometryEquiv K (WithLp.ofLp q).2)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext rfl (map_add _ _ _)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext rfl (map_smul _ _ _)
      left_inv := fun p ↦
        WithLp.ofLp_injective 2 <| Prod.ext rfl (LinearIsometryEquiv.apply_symm_apply _ _)
      right_inv := fun q ↦
        WithLp.ofLp_injective 2 <| Prod.ext rfl (LinearIsometryEquiv.symm_apply_apply _ _)
      norm_map' := fun p ↦ by
        have hsq :
            ‖WithLp.toLp 2
              ((WithLp.ofLp p).1, (kreinOrthLinearIsometryEquiv K).symm (WithLp.ofLp p).2)‖ ^ 2 =
              ‖p‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let Φ : WithLp 2 (H × ℂ) ≃ₗᵢ[ℂ] WithLp 2 ((kreinSubspaceLift K) × Kᗮ) :=
    eSplit.trans eRight
  rw [isUnitarilyEquiv_def]
  refine ⟨Φ, fun u ↦ ?_⟩
  let p₁ : kreinSubspaceLift K :=
    ⟨(kreinSubspaceLift K).starProjection u, Submodule.starProjection_apply_mem _ u⟩
  let p₂ : (kreinSubspaceLift K)ᗮ :=
    ⟨(kreinSubspaceLift K)ᗮ.starProjection u, Submodule.starProjection_apply_mem _ u⟩
  have hu_decomp : u = (p₁ : WithLp 2 (H × ℂ)) + (p₂ : WithLp 2 (H × ℂ)) :=
    (Submodule.starProjection_add_starProjection_orthogonal u).symm
  have horth_u :
      (p₂ : WithLp 2 (H × ℂ)) = WithLp.toLp 2 ((WithLp.ofLp (p₂ : WithLp 2 (H × ℂ))).1, 0) :=
    WithLp.ofLp_injective 2 <| Prod.ext rfl
      ((mem_orthogonal_kreinSubspaceLift_iff.mp p₂.2).2)
  have h1 :
      (kreinSubspaceLift K).starProjection (kreinOp (kreinCanonical θ U ξ) u) =
        (T₁ p₁ : WithLp 2 (H × ℂ)) := by
    have hmap := map_add (kreinOp (kreinCanonical θ U ξ))
      (p₁ : WithLp 2 (H × ℂ)) (p₂ : WithLp 2 (H × ℂ))
    rw [← hu_decomp] at hmap
    have hproj1 :
        (kreinSubspaceLift K).starProjection (kreinOp (kreinCanonical θ U ξ) p₁) =
          kreinOp (kreinCanonical θ U ξ) p₁ :=
      (kreinSubspaceLift K).starProjection_eq_self_iff.mpr (hred.1 _ p₁.2)
    have hproj2 :
        (kreinSubspaceLift K).starProjection (kreinOp (kreinCanonical θ U ξ) p₂) = 0 := by
      have hv := (kreinSubspaceLift K).starProjection_orthogonal_val
        (kreinOp (kreinCanonical θ U ξ) p₂)
      have hv_self :
          (kreinSubspaceLift K)ᗮ.starProjection (kreinOp (kreinCanonical θ U ξ) p₂) =
            kreinOp (kreinCanonical θ U ξ) p₂ :=
        (kreinSubspaceLift K)ᗮ.starProjection_eq_self_iff.mpr (hred.2.1 _ p₂.2)
      rw [hv_self] at hv
      exact sub_eq_self.mp hv.symm
    rw [hmap, map_add, hproj1, hproj2, add_zero]
    rfl
  have h2 :
      (kreinSubspaceLift K)ᗮ.starProjection (kreinOp (kreinCanonical θ U ξ) u) =
        kreinOp (kreinCanonical θ U ξ) (p₂ : WithLp 2 (H × ℂ)) := by
    have hmap := map_add (kreinOp (kreinCanonical θ U ξ))
      (p₁ : WithLp 2 (H × ℂ)) (p₂ : WithLp 2 (H × ℂ))
    rw [← hu_decomp] at hmap
    have hproj1 :
        (kreinSubspaceLift K)ᗮ.starProjection (kreinOp (kreinCanonical θ U ξ) p₁) = 0 := by
      rw [(kreinSubspaceLift K).starProjection_orthogonal_val,
        (kreinSubspaceLift K).starProjection_eq_self_iff.mpr (hred.1 _ p₁.2), sub_self]
    have hproj2 :
        (kreinSubspaceLift K)ᗮ.starProjection (kreinOp (kreinCanonical θ U ξ) p₂) =
          kreinOp (kreinCanonical θ U ξ) p₂ :=
      (kreinSubspaceLift K)ᗮ.starProjection_eq_self_iff.mpr (hred.2.1 _ p₂.2)
    rw [hmap, map_add, hproj1, hproj2, zero_add]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · ext1
    exact h1
  · ext1
    have h2' := congrArg (fun v : WithLp 2 (H × ℂ) ↦ (WithLp.ofLp v).1) h2
    have horth_apply := hred.2.2
      (WithLp.ofLp (p₂ : WithLp 2 (H × ℂ))).1
      ((mem_orthogonal_kreinSubspaceLift_iff.mp p₂.2).1)
    rw [← horth_u] at horth_apply
    rw [horth_apply, WithLp.ofLp_toLp] at h2'
    have horth_proj_coe (v : WithLp 2 (H × ℂ)) :
        (((kreinSubspaceLift K)ᗮ.orthogonalProjectionOnto v : WithLp 2 (H × ℂ))) =
          (kreinSubspaceLift K)ᗮ.starProjection v := by
      rw [Submodule.orthogonalProjectionOnto_orthogonal, Submodule.starProjection_orthogonal_val]
    have h2'' :
        (((kreinSubspaceLift K)ᗮ.orthogonalProjectionOnto
          (kreinOp (kreinCanonical θ U ξ) u) : WithLp 2 (H × ℂ))).ofLp.1 =
          (Complex.exp ((θ : ℂ) * Complex.I) • (U : H →L[ℂ] H))
            (((kreinSubspaceLift K)ᗮ.orthogonalProjectionOnto u : WithLp 2 (H × ℂ))).ofLp.1 := by
      rw [horth_proj_coe, horth_proj_coe]
      exact h2'
    dsimp only [Φ, eSplit, eRight, T₂, LinearIsometryEquiv.trans_apply]
    rw [Submodule.orthogonalDecomposition_apply, Submodule.orthogonalDecomposition_apply]
    exact h2''

/-- Two-dimensional subspace `⟨ξ⟩ ⊕ ℂ` of `WithLp 2 (H × ℂ)`. -/
def kreinSpanSubspace (ξ : H) : Submodule ℂ (WithLp 2 (H × ℂ)) :=
  kreinSubspaceLift (Submodule.span ℂ {ξ})

@[simp, grind =]
theorem mem_kreinSpanSubspace_iff {ξ : H} {u : WithLp 2 (H × ℂ)} :
    u ∈ kreinSpanSubspace ξ ↔ (WithLp.ofLp u).1 ∈ Submodule.span ℂ {ξ} := by
  rfl

/-- `kreinSpanSubspace ξ` is finite-dimensional (of dimension at most `2`), hence closed. -/
theorem finiteDimensional_kreinSpanSubspace (ξ : H) :
    FiniteDimensional ℂ (kreinSpanSubspace ξ) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ({ξ} : Set H)) :=
    FiniteDimensional.span_of_finite ℂ (finite_singleton ξ)
  let e : kreinSpanSubspace ξ ≃ₗ[ℂ] (Submodule.span ℂ ({ξ} : Set H)) × ℂ :=
    { toFun := fun u ↦ (⟨(WithLp.ofLp (u : WithLp 2 (H × ℂ))).1, u.2⟩,
        (WithLp.ofLp (u : WithLp 2 (H × ℂ))).2)
      invFun := fun p ↦ ⟨WithLp.toLp 2 ((p.1 : H), p.2), p.1.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ Subtype.ext (WithLp.toLp_ofLp (p := 2) (u : WithLp 2 (H × ℂ)))
      right_inv := fun _ ↦ rfl }
  exact e.symm.finiteDimensional

/-- Closedness of `kreinSpanSubspace ξ`. -/
theorem isClosed_kreinSpanSubspace (ξ : H) :
    IsClosed (kreinSpanSubspace ξ : Set (WithLp 2 (H × ℂ))) :=
  have := finiteDimensional_kreinSpanSubspace ξ
  Submodule.isClosed_of_finiteDimensional _

/-- **Proposition 3.3 (`arXiv:2108.05703v2`)**: for `ξ ≠ 0`, `kreinCanonical θ U ξ` decomposes
`H ⊕ ℂ` into `⟨ξ⟩ ⊕ ℂ` and `(⟨ξ⟩ ⊕ ℂ)⊥` (with orthogonal action `e^{iθ} U|_{⟨ξ⟩⊥}`) if and only if
`U ξ = r • ξ` for a unimodular scalar `r` (`‖r‖ = 1`). -/
theorem isReducing_kreinSpanSubspace_kreinCanonical_iff [CompleteSpace H]
    (θ : ℝ) (U : unitary (H →L[ℂ] H)) {ξ : H} (hξ : ξ ≠ 0) :
    ((∀ u ∈ kreinSpanSubspace ξ,
        kreinOp (kreinCanonical θ U ξ) u ∈ kreinSpanSubspace ξ) ∧
      (∀ u ∈ (kreinSpanSubspace ξ)ᗮ,
        kreinOp (kreinCanonical θ U ξ) u ∈ (kreinSpanSubspace ξ)ᗮ)) ↔
      ∃ r : ℂ, ‖r‖ = 1 ∧ (U : H →L[ℂ] H) ξ = r • ξ := by
  constructor
  · rintro ⟨hinv, -⟩
    have h0 : WithLp.toLp 2 ((0 : H), (1 : ℂ)) ∈ kreinSpanSubspace ξ :=
      (Submodule.span ℂ {ξ}).zero_mem
    have himg := hinv _ h0
    rw [mem_kreinSpanSubspace_iff, kreinOp_kreinCanonical, smul_apply, kreinBlockCLM_apply] at himg
    simp only [WithLp.ofLp_smul, Prod.smul_fst, map_zero, zero_add, one_smul] at himg
    have hmem_span : (U : H →L[ℂ] H) ξ ∈ Submodule.span ℂ {ξ} := by
      have h1 := (Submodule.span ℂ {ξ}).smul_mem
        (Complex.exp (-(θ : ℂ) * Complex.I)) himg
      rwa [smul_smul, ← Complex.exp_add,
        show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring,
        Complex.exp_zero, one_smul] at h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem_span
    refine ⟨r, ?_, hr.symm⟩
    have hnormU : ‖(U : H →L[ℂ] H) ξ‖ = ‖ξ‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint]
      have hmul : (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) =
          ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) := rfl
      rw [hmul, Unitary.coe_star_mul_self]; rfl
    rw [← hr, norm_smul] at hnormU
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hξ) (hnormU.trans (one_mul ‖ξ‖).symm)
  · rintro ⟨r, hr1, hUξ⟩
    have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr1]; exact one_ne_zero)
    have hU_span : ∀ x ∈ Submodule.span ℂ ({ξ} : Set H),
        (U : H →L[ℂ] H) x ∈ Submodule.span ℂ ({ξ} : Set H) := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hUξ, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c * r, rfl⟩
    have hUstar_span : ∀ x ∈ Submodule.span ℂ ({ξ} : Set H),
        (star (U : H →L[ℂ] H)) x ∈ Submodule.span ℂ ({ξ} : Set H) := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hUstar_ξ : (star (U : H →L[ℂ] H)) ξ = r⁻¹ • ξ := by
        have h1 : (star (U : H →L[ℂ] H)) ((U : H →L[ℂ] H) ξ) = ξ := by
          change ((star (U : H →L[ℂ] H) * (U : H →L[ℂ] H)) ξ) = ξ
          rw [Unitary.coe_star_mul_self]; rfl
        rw [hUξ, map_smul] at h1
        exact ((inv_smul_eq_iff₀ hr_ne).mpr h1.symm).symm
      rw [map_smul, hUstar_ξ, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c * r⁻¹, rfl⟩
    have hred := isReducing_kreinSubspaceLift_of_mem_of_reducing θ U
      (Submodule.mem_span_singleton_self ξ) hU_span hUstar_span
    exact ⟨hred.1, hred.2.1⟩

private lemma memℓp_shift_int (x : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    Memℓp (fun n : ℤ ↦ x (n + k)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen' (C := ‖x‖ ^ (2 : ℝ≥0∞).toReal) fun s ↦ ?_
  calc
    ∑ n ∈ s, ‖x (n + k)‖ ^ (2 : ℝ≥0∞).toReal
        = ∑ m ∈ s.image (Equiv.addRight k), ‖x m‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (Equiv.addRight k).injective h)]
          rfl
    _ ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow hp x _

private def shiftIntCLM (k : ℤ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (n + k), memℓp_shift_int x k⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1
    fun x ↦ by
      rw [one_mul]
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hnorm :
          ‖(⟨fun n ↦ x (n + k), memℓp_shift_int x k⟩ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^
            (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
        exact (Equiv.addRight k).tsum_eq fun n ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp hnorm.le

@[simp]
private theorem shiftIntCLM_apply (k : ℤ) (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    shiftIntCLM k x n = x (n + k) := by
  rfl

private def bilateralShiftUnitary :
    unitary (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
  ⟨shiftIntCLM (-1), by
    have hadj :
        ContinuousLinearMap.adjoint (shiftIntCLM (-1)) = shiftIntCLM 1 := by
      refine ((ContinuousLinearMap.eq_adjoint_iff
        (A := shiftIntCLM 1) (B := shiftIntCLM (-1))).mpr fun x y ↦ ?_).symm
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine ((Equiv.addRight (-1 : ℤ)).tsum_eq fun n ↦
        inner ℂ (shiftIntCLM 1 x n) (y n)).symm.trans ?_
      congr 1 with n
      simp
    refine ⟨?_, ?_⟩
    · change ContinuousLinearMap.adjoint (shiftIntCLM (-1)) * shiftIntCLM (-1) = 1
      rw [hadj]
      ext x n; simp
    · change shiftIntCLM (-1) * ContinuousLinearMap.adjoint (shiftIntCLM (-1)) = 1
      rw [hadj]
      ext x n; simp⟩

/-- **Counterexample to `arXiv:2108.05703v2`, Proposition 3.5**: on `H = lp (fun _ : ℤ ↦ ℂ) 2`
equipped with the bilateral shift `U`, the Hardy subspace `K = {x | ∀ n < 0, x n = 0}` is a closed
`U`-invariant subspace containing `ξ = e₀ ≠ 0`, yet `kreinOp (kreinCanonical 0 U ξ)` does not
leave `(kreinSubspaceLift K)ᗮ` invariant (`T(e_{-1}, 0) = (e₀, 0) ∉ (K ⊕ ℂ)⊥`). -/
theorem exists_closed_invariant_not_orthogonal_invariant_l2_int :
    ∃ (U : unitary (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
      (ξ : lp (fun _ : ℤ ↦ ℂ) 2) (K : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2)),
      ξ ≠ 0 ∧ IsClosed (K : Set (lp (fun _ : ℤ ↦ ℂ) 2)) ∧ ξ ∈ K ∧
      (∀ x ∈ K, (U : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) x ∈ K) ∧
      ∃ u ∈ (kreinSubspaceLift K)ᗮ,
        kreinOp (kreinCanonical 0 U ξ) u ∉ (kreinSubspaceLift K)ᗮ := by
  let K : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2) :=
    { carrier := {x | ∀ n : ℤ, n < 0 → x n = 0}
      add_mem' := fun ha hb n hn ↦ by simp [ha n hn, hb n hn]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ ha n hn ↦ by simp [ha n hn] }
  let ξ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have h := congrArg (fun v : lp (fun _ : ℤ ↦ ℂ) 2 ↦ v 0) h0
    simp [ξ] at h
  have hK_closed : IsClosed (K : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
    have heq : (K : Set (lp (fun _ : ℤ ↦ ℂ) 2)) =
        ⋂ (n : ℤ) (_ : n < 0), {x : lp (fun _ : ℤ ↦ ℂ) 2 | x n = 0} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq]
      rfl
    rw [heq]
    refine isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).continuous continuous_const
  have hξ_mem : ξ ∈ K := fun n hn ↦ by simp [ξ, lp.single_apply, Pi.single_eq_of_ne hn.ne]
  have hU_inv : ∀ x ∈ K,
      (bilateralShiftUnitary : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) x ∈ K := by
    intro x hx n hn
    change shiftIntCLM (-1) x n = 0
    rw [shiftIntCLM_apply]
    exact hx (n + -1) (by omega)
  let y : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (-1 : ℤ) (1 : ℂ)
  have hy_orth : y ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    have h0 : x (-1) = 0 := hx (-1) (by omega)
    simp [y, lp.inner_single_right, h0]
  refine ⟨bilateralShiftUnitary, ξ, K, hξ_ne, hK_closed, hξ_mem, hU_inv,
    WithLp.toLp 2 (y, 0), mem_orthogonal_kreinSubspaceLift_iff.mpr ⟨hy_orth, rfl⟩, ?_⟩
  intro hmem
  have horth_ξ : y ∈ (Submodule.span ℂ {ξ})ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((Submodule.mem_orthogonal K _).mp hy_orth ξ hξ_mem)
  have hop : kreinOp (kreinCanonical 0 bilateralShiftUnitary ξ) (WithLp.toLp 2 (y, 0)) =
      WithLp.toLp 2 (ξ, 0) := by
    rw [kreinOp_kreinCanonical, smul_apply, kreinBlockCLM_apply, mul_apply_eq_comp]
    simp only [boostPosOp_apply_of_mem_orthogonal horth_ξ,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp horth_ξ, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_smul, zero_smul, add_zero, mul_zero]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ (by simp)
    ext n
    change shiftIntCLM (-1) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 (-1 : ℤ) (1 : ℂ)) n =
      (lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)) n
    rw [shiftIntCLM_apply, lp.single_apply, lp.single_apply]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, show n + -1 ≠ -1 by omega]
  rw [hop, mem_orthogonal_kreinSubspaceLift_iff] at hmem
  have h0 := (Submodule.mem_orthogonal K _).mp hmem.1 ξ hξ_mem
  rw [inner_self_eq_zero] at h0
  exact hξ_ne h0

end KreinSubspaceDecomp

end Papers.arxiv_2108_05703

end
