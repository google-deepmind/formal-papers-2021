module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hüseyin Talha Şenyaşa and Gökhan Torun, "Golden states in resource theory of superposition",
arXiv:2111.05690 (v2), https://arxiv.org/abs/2111.05690, Phys. Rev. A 105, 042410 (2022),
DOI: 10.1103/PhysRevA.105.042410. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianRayleigh
public import PaperLib.LinearAlgebra.QuantumInformation.KrausChannel
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Foundations of the Resource Theory of Superposition

Foundational definitions and preliminaries for the resource theory of superposition over a
finite-dimensional complex Hilbert space $H$ with a linearly independent spanning family
$\{c_k\}_{k \in \mathrm{Fin}\,d}$.

## Main declarations

- Basis, dual, and Gram matrix: `superpositionBasis`, `dualBasis`, `inner_dualBasis_self`,
  `dualBasis_repr`, `ketVec`, `ketVec_injective`, `superpositionGramMatrix`,
  `posDef_superpositionGramMatrix`, `inner_ketVec_eq_dotProduct`, `norm_ketVec_eq_one_iff`.
- Rayleigh and elliptic bounds: `rayleighQuotient`, `minEigenvalue_le_rayleighQuotient`,
  `rayleighQuotient_le_maxEigenvalue`, `inv_maxEigenvalue_le_sum_norm_sq`,
  `sum_norm_sq_le_inv_minEigenvalue`, `one_sub_minEigenvalue_mul_sum_norm_sq_nonneg`,
  `one_sub_minEigenvalue_mul_sum_norm_sq_le`.
- Free states, channels, and maximality: `IsFreeSuperpositionState`,
  `IsFreeSuperpositionState.isDensityOperator`, `isFreeSuperpositionState_rankOne`,
  `isFreeSuperpositionState_convex`, `IsSuperpositionFreeKrausOp`,
  `isSuperpositionFreeKrausOp_iff_eq_sum_rankOne`, `freeKrausMatrix`,
  `ketVec_freeKrausMatrix_mulVec`, `isTracePreservingKraus_iff_matrix`,
  `IsSuperpositionFreeChannel`, `IsSuperpositionFreeChannel.maps_free_to_free`,
  `SuperpositionConvertible`, `IsMaximalSuperpositionState`, `IsMixedMaximalSuperpositionState`,
  `IsMaximalSuperpositionState.isMixedMaximalSuperpositionState`.

## Source correspondence

Formalizes Section II (``) and the mixed-state maximality reduction
(lines 660–663 of Section IV) of `arXiv:2111.05690v2`.

## Formalization Notes

None.
-/

@[expose] public section

open Module
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2111_05690

/-! ### Nonorthogonal Basis, Dual Basis, Pure States, and Gram Matrix -/

section BasisAndDual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {d : ℕ}

/-- The `Basis (Fin d) ℂ H` formed by a linearly independent spanning family `c : Fin d → H`. -/
noncomputable def superpositionBasis (c : Fin d → H) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) : Basis (Fin d) ℂ H :=
  Basis.mk hc_li hc_span.ge

@[simp] lemma superpositionBasis_apply (c : Fin d → H) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) (i : Fin d) :
    superpositionBasis c hc_li hc_span i = c i := Basis.mk_apply hc_li hc_span.ge i

/-- Biorthogonal dual vectors of a linearly independent spanning family `c : Fin d → H`. -/
noncomputable def dualBasis [FiniteDimensional ℂ H] (c : Fin d → H) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) : Fin d → H :=
  have _hcs : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  fun i ↦ (InnerProductSpace.toDual ℂ H).symm
    (((superpositionBasis c hc_li hc_span).coord i).toContinuousLinearMap)

private lemma inner_dualBasis_eq_coord [FiniteDimensional ℂ H] (c : Fin d → H)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤) (i : Fin d)
    (x : H) : ⟪dualBasis c hc_li hc_span i, x⟫_ℂ =
      (superpositionBasis c hc_li hc_span).coord i x := by
  have _hcs : CompleteSpace H := FiniteDimensional.completeSpace ℂ H; simp [dualBasis]

/-- Biorthogonality relation `⟪dualBasis c hc_li hc_span i, c j⟫_ℂ = δ_{ij}`. -/
@[simp] theorem inner_dualBasis_self [FiniteDimensional ℂ H] (c : Fin d → H)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    (i j : Fin d) : ⟪dualBasis c hc_li hc_span i, c j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_dualBasis_eq_coord, ← superpositionBasis_apply c hc_li hc_span j, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_apply]; simp only [eq_comm]

/-- Expansion of any vector `x : H` in the basis `c` with coefficients given by `dualBasis`. -/
theorem dualBasis_repr [FiniteDimensional ℂ H] (c : Fin d → H) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) (x : H) :
    x = ∑ i : Fin d, ⟪dualBasis c hc_li hc_span i, x⟫_ℂ • c i := by
  conv_lhs => rw [← (superpositionBasis c hc_li hc_span).sum_equivFun x]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_dualBasis_eq_coord, Basis.equivFun_apply, Basis.coord_apply, superpositionBasis_apply]

end BasisAndDual

section KetAndGram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {d : ℕ}

/-- Pure superposition state vector `∑ k, ψ k • c k` with coordinate vector `ψ : Fin d → ℂ`. -/
def ketVec (c : Fin d → H) (ψ : Fin d → ℂ) : H := ∑ k : Fin d, ψ k • c k

lemma ketVec_def (c : Fin d → H) (ψ : Fin d → ℂ) : ketVec c ψ = ∑ k : Fin d, ψ k • c k := rfl

@[simp] lemma ketVec_zero (c : Fin d → H) : ketVec c 0 = 0 := by simp [ketVec_def]

lemma ketVec_add (c : Fin d → H) (φ ψ : Fin d → ℂ) : ketVec c (φ + ψ) = ketVec c φ + ketVec c ψ :=
  by simp [ketVec_def, add_smul, Finset.sum_add_distrib]

lemma ketVec_smul (c : Fin d → H) (a : ℂ) (ψ : Fin d → ℂ) : ketVec c (a • ψ) = a • ketVec c ψ :=
  by simp [ketVec_def, smul_smul, Finset.smul_sum]

@[simp] lemma dualBasis_ketVec [FiniteDimensional ℂ H] (c : Fin d → H)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    (ψ : Fin d → ℂ) (i : Fin d) : ⟪dualBasis c hc_li hc_span i, ketVec c ψ⟫_ℂ = ψ i := by
  rw [ketVec_def, inner_sum]; simp only [inner_smul_right, inner_dualBasis_self, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Injectivity of `ketVec c` when `c : Fin d → H` is linearly independent. -/
theorem ketVec_injective (c : Fin d → H) (hc_li : LinearIndependent ℂ c) :
    Function.Injective (ketVec c) := by
  intro φ ψ h; rw [Fintype.linearIndependent_iff] at hc_li
  have hsub : ∑ k : Fin d, (φ k - ψ k) • c k = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr h
  ext k; exact sub_eq_zero.mp (hc_li (fun i ↦ φ i - ψ i) hsub k)

/-- The `d × d` complex Gram matrix `G_{ij} = ⟪c i, c j⟫_ℂ` of a family `c : Fin d → H`. -/
noncomputable def superpositionGramMatrix (c : Fin d → H) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.gram ℂ c

lemma superpositionGramMatrix_def (c : Fin d → H) :
    superpositionGramMatrix c = Matrix.gram ℂ c := rfl

@[simp, grind =] lemma superpositionGramMatrix_apply (c : Fin d → H) (i j : Fin d) :
    superpositionGramMatrix c i j = ⟪c i, c j⟫_ℂ := rfl

/-- The Gram matrix `superpositionGramMatrix c` is Hermitian. -/
theorem isHermitian_superpositionGramMatrix (c : Fin d → H) :
    (superpositionGramMatrix c).IsHermitian := Matrix.isHermitian_gram ℂ c

/-- The Gram matrix `superpositionGramMatrix c` is positive semidefinite. -/
theorem posSemidef_superpositionGramMatrix (c : Fin d → H) :
    (superpositionGramMatrix c).PosSemidef := Matrix.posSemidef_gram ℂ c

/-- `superpositionGramMatrix c` is positive definite when `c` is linearly independent. -/
theorem posDef_superpositionGramMatrix (c : Fin d → H) (hc_li : LinearIndependent ℂ c) :
    (superpositionGramMatrix c).PosDef :=
  Matrix.posDef_gram_of_linearIndependent hc_li

/-- Diagonal entries of `superpositionGramMatrix c` equal `1` when each `c i` is normalized. -/
theorem superpositionGramMatrix_diag_eq_one (c : Fin d → H) (hc_norm : ∀ i, ‖c i‖ = 1)
    (i : Fin d) : superpositionGramMatrix c i i = 1 := by
  rw [superpositionGramMatrix_apply, inner_self_eq_norm_sq_to_K, hc_norm]; simp

/-- Inner product of two superposition vectors in terms of `superpositionGramMatrix c`. -/
theorem inner_ketVec_eq_dotProduct (c : Fin d → H) (φ ψ : Fin d → ℂ) :
    ⟪ketVec c φ, ketVec c ψ⟫_ℂ = star φ ⬝ᵥ (superpositionGramMatrix c *ᵥ ψ) :=
  (Matrix.star_dotProduct_gram_mulVec c φ ψ).symm

/-- Squared norm of `ketVec c ψ` as a complex quadratic form in `superpositionGramMatrix c`. -/
theorem norm_ketVec_sq_eq_dotProduct (c : Fin d → H) (ψ : Fin d → ℂ) :
    (‖ketVec c ψ‖ : ℂ) ^ 2 = star ψ ⬝ᵥ (superpositionGramMatrix c *ᵥ ψ) := by
  have h := inner_ketVec_eq_dotProduct c ψ ψ
  rw [inner_self_eq_norm_sq_to_K] at h
  exact h

/-- Unit-norm characterization `‖ketVec c ψ‖ = 1 ↔ star ψ ⬝ᵥ (superpositionGramMatrix c *ᵥ ψ) = 1`.
-/
theorem norm_ketVec_eq_one_iff (c : Fin d → H) (ψ : Fin d → ℂ) :
    ‖ketVec c ψ‖ = 1 ↔ star ψ ⬝ᵥ (superpositionGramMatrix c *ᵥ ψ) = 1 := by
  rw [← norm_ketVec_sq_eq_dotProduct]
  refine ⟨fun h ↦ by rw [h, Complex.ofReal_one, one_pow], fun h ↦ ?_⟩
  nlinarith [norm_nonneg (ketVec c ψ), (by exact_mod_cast h : ‖ketVec c ψ‖ ^ 2 = 1)]

end KetAndGram

/-! ### Rayleigh Quotient and Elliptic-Constraint Bounds -/

section RayleighBounds

variable {d : ℕ}

/-- The Rayleigh quotient `RCLike.re (star x ⬝ᵥ (G *ᵥ x)) / ∑ i, ‖x i‖ ^ 2` of `G` at `x`. -/
noncomputable def rayleighQuotient (G : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) : ℝ :=
  RCLike.re (star x ⬝ᵥ (G *ᵥ x)) / ∑ i : Fin d, ‖x i‖ ^ 2

lemma rayleighQuotient_def (G : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    rayleighQuotient G x = RCLike.re (star x ⬝ᵥ (G *ᵥ x)) / ∑ i : Fin d, ‖x i‖ ^ 2 := rfl

private lemma sum_norm_sq_pos_of_ne_zero {x : Fin d → ℂ} (hx : x ≠ 0) :
    0 < ∑ i : Fin d, ‖x i‖ ^ 2 := by
  by_contra hle; push Not at hle
  exact hx (funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
      (le_antisymm hle (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) i (Finset.mem_univ i))))

/-- Lower Rayleigh quotient bound `λ_min(G) ≤ rayleighQuotient G x` for nonzero `x`. -/
theorem minEigenvalue_le_rayleighQuotient [NeZero d] {G : Matrix (Fin d) (Fin d) ℂ}
    (hG : G.IsHermitian) {x : Fin d → ℂ} (hx : x ≠ 0) : hG.minEigenvalue ≤ rayleighQuotient G x :=
  (le_div_iff₀ (sum_norm_sq_pos_of_ne_zero hx)).mpr (hG.minEigenvalue_mul_sum_norm_sq_le x)

/-- Upper Rayleigh quotient bound `rayleighQuotient G x ≤ λ_max(G)` for nonzero `x`. -/
theorem rayleighQuotient_le_maxEigenvalue [NeZero d] {G : Matrix (Fin d) (Fin d) ℂ}
    (hG : G.IsHermitian) {x : Fin d → ℂ} (hx : x ≠ 0) : rayleighQuotient G x ≤ hG.maxEigenvalue :=
  (div_le_iff₀ (sum_norm_sq_pos_of_ne_zero hx)).mpr (hG.sum_norm_sq_le_maxEigenvalue_mul x)

/-- Elliptic-constraint lower norm bound `λ_max(G)⁻¹ ≤ ∑ i, ‖x i‖ ^ 2`. -/
theorem inv_maxEigenvalue_le_sum_norm_sq [NeZero d] {G : Matrix (Fin d) (Fin d) ℂ}
    (hG : G.PosDef) {x : Fin d → ℂ} (hx : star x ⬝ᵥ (G *ᵥ x) = 1) :
    (hG.isHermitian.maxEigenvalue)⁻¹ ≤ ∑ i : Fin d, ‖x i‖ ^ 2 :=
  hG.inv_maxEigenvalue_le_sum_norm_sq hx

/-- Elliptic-constraint upper norm bound `∑ i, ‖x i‖ ^ 2 ≤ λ_min(G)⁻¹`. -/
theorem sum_norm_sq_le_inv_minEigenvalue [NeZero d] {G : Matrix (Fin d) (Fin d) ℂ}
    (hG : G.PosDef) {x : Fin d → ℂ} (hx : star x ⬝ᵥ (G *ᵥ x) = 1) :
    ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (hG.isHermitian.minEigenvalue)⁻¹ :=
  hG.sum_norm_sq_le_inv_minEigenvalue hx

/-- Elliptic-constraint residual nonnegativity `0 ≤ 1 - λ_min(G) * ∑ i, ‖x i‖ ^ 2`. -/
theorem one_sub_minEigenvalue_mul_sum_norm_sq_nonneg [NeZero d] {G : Matrix (Fin d) (Fin d) ℂ}
    (hG : G.PosDef) {x : Fin d → ℂ} (hx : star x ⬝ᵥ (G *ᵥ x) = 1) :
    0 ≤ 1 - hG.isHermitian.minEigenvalue * ∑ i : Fin d, ‖x i‖ ^ 2 :=
  hG.one_sub_minEigenvalue_mul_sum_norm_sq_nonneg hx

/-- Elliptic-constraint residual bound `1 - λ_min(G) ∑ |x_i|^2 ≤ 1 - λ_min(G) / λ_max(G)`. -/
theorem one_sub_minEigenvalue_mul_sum_norm_sq_le [NeZero d] {G : Matrix (Fin d) (Fin d) ℂ}
    (hG : G.PosDef) {x : Fin d → ℂ} (hx : star x ⬝ᵥ (G *ᵥ x) = 1) :
    1 - hG.isHermitian.minEigenvalue * ∑ i : Fin d, ‖x i‖ ^ 2 ≤
      1 - hG.isHermitian.minEigenvalue / hG.isHermitian.maxEigenvalue :=
  hG.one_sub_minEigenvalue_mul_sum_norm_sq_le hx

end RayleighBounds

/-! ### Free States, Superposition-Free Channels, and Maximal States -/

private noncomputable abbrev ketBra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : H →ₗ[ℂ] H := InnerProductSpace.rankOne ℂ x y

section FreeStatesAndChannels

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {d : ℕ}

private lemma ketBra_smul_self (a : ℂ) (v : H) :
    ketBra (a • v) (a • v) = ((‖a‖ ^ 2 : ℝ) : ℂ) • ketBra v v := by
  ext z; simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    LinearMap.smul_apply, smul_smul, Complex.ofReal_pow]; rw [mul_right_comm, RCLike.conj_mul]; rfl

private lemma mul_ketBra_mul_adjoint [FiniteDimensional ℂ H] (K : H →ₗ[ℂ] H) (v : H) :
    K * ketBra v v * LinearMap.adjoint K = ketBra (K v) (K v) := by
  ext z; simp [LinearMap.adjoint_inner_right]

/-- A state `ρ` is superposition-free (`ρ ∈ F`) if `ρ = ∑ k, p k • |c_k⟩⟨c_k|` with `p` a
probability distribution on `Fin d`. -/
def IsFreeSuperpositionState (c : Fin d → H) (ρ : H →ₗ[ℂ] H) : Prop :=
  ∃ p : Fin d → ℝ, (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
    ρ = ∑ k : Fin d, (p k : ℂ) • (InnerProductSpace.rankOne ℂ (c k) (c k) : H →ₗ[ℂ] H)

@[simp, grind =] lemma isFreeSuperpositionState_iff (c : Fin d → H) (ρ : H →ₗ[ℂ] H) :
    IsFreeSuperpositionState c ρ ↔ ∃ p : Fin d → ℝ, (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
      ρ = ∑ k : Fin d, (p k : ℂ) • (InnerProductSpace.rankOne ℂ (c k) (c k) : H →ₗ[ℂ] H) := Iff.rfl

/-- Every pure basis projector `|c_k⟩⟨c_k|` is a superposition-free state. -/
theorem isFreeSuperpositionState_rankOne (c : Fin d → H) (k : Fin d) :
    IsFreeSuperpositionState c (InnerProductSpace.rankOne ℂ (c k) (c k) : H →ₗ[ℂ] H) :=
  ⟨fun j ↦ if j = k then 1 else 0, fun j ↦ by dsimp; split_ifs <;> norm_num, by simp, by simp⟩

/-- The set of superposition-free states `{ρ | IsFreeSuperpositionState c ρ}` is convex. -/
theorem isFreeSuperpositionState_convex (c : Fin d → H) :
    Convex ℝ {ρ : H →ₗ[ℂ] H | IsFreeSuperpositionState c ρ} := by
  rintro ρ₁ ⟨p₁, hp₁_nn, hp₁_sum, rfl⟩ ρ₂ ⟨p₂, hp₂_nn, hp₂_sum, rfl⟩ a b ha hb hab
  refine ⟨fun k ↦ a * p₁ k + b * p₂ k,
    fun k ↦ add_nonneg (mul_nonneg ha (hp₁_nn k)) (mul_nonneg hb (hp₂_nn k)),
    by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp₁_sum, hp₂_sum, mul_one, hab],
    by simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl fun k _ ↦ by
         rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, ← Complex.ofReal_mul,
           ← Complex.ofReal_mul, ← add_smul, ← Complex.ofReal_add]⟩

/-- Every superposition-free state is a density operator when all `c k` are normalized. -/
theorem IsFreeSuperpositionState.isDensityOperator [FiniteDimensional ℂ H] {c : Fin d → H}
    {ρ : H →ₗ[ℂ] H} (hρ : IsFreeSuperpositionState c ρ) (hc : ∀ k, ‖c k‖ = 1) :
    QuantumInformation.IsDensityOperator ρ := by
  obtain ⟨p, hp_nn, hp_sum, rfl⟩ := hρ; rw [QuantumInformation.isDensityOperator_iff]
  refine ⟨LinearMap.isPositive_sum Finset.univ fun k _ ↦ ?_, by
    simp only [map_sum, map_smul, QuantumInformation.trace_rankOne_self_eq_norm_sq, hc,
      Complex.ofReal_one, one_pow, smul_eq_mul, mul_one, ← Complex.ofReal_sum, hp_sum]⟩
  rw [show (p k : ℂ) • ketBra (c k) (c k) =
      ketBra ((Real.sqrt (p k) : ℂ) • c k) ((Real.sqrt (p k) : ℂ) • c k) by
    rw [ketBra_smul_self, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hp_nn k)]]
  exact (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (InnerProductSpace.isPositive_rankOne_self _)

/-- `K` is a superposition-free Kraus operator if `K (c j) = α j • c (f j)` for all `j`. -/
def IsSuperpositionFreeKrausOp (c : Fin d → H) (K : H →ₗ[ℂ] H) : Prop :=
  ∃ (f : Fin d → Fin d) (α : Fin d → ℂ), ∀ j : Fin d, K (c j) = α j • c (f j)

@[simp, grind =] lemma isSuperpositionFreeKrausOp_iff (c : Fin d → H) (K : H →ₗ[ℂ] H) :
    IsSuperpositionFreeKrausOp c K ↔
      ∃ (f : Fin d → Fin d) (α : Fin d → ℂ), ∀ j : Fin d, K (c j) = α j • c (f j) := Iff.rfl

/-- Rank-one biorthogonal representation `K = ∑ k, α k • |c_{f(k)}⟩⟨c_k^⊥|`. -/
theorem isSuperpositionFreeKrausOp_iff_eq_sum_rankOne [FiniteDimensional ℂ H] (c : Fin d → H)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    (K : H →ₗ[ℂ] H) :
    IsSuperpositionFreeKrausOp c K ↔ ∃ (f : Fin d → Fin d) (α : Fin d → ℂ),
      K = ∑ k : Fin d, α k •
        (InnerProductSpace.rankOne ℂ (c (f k)) (dualBasis c hc_li hc_span k) : H →ₗ[ℂ] H) :=
  ⟨fun ⟨f, α, hK⟩ ↦ ⟨f, α, (superpositionBasis c hc_li hc_span).ext fun j ↦ by
      rw [superpositionBasis_apply, hK j]; simp⟩,
    fun ⟨f, α, hK⟩ ↦ ⟨f, α, fun j ↦ by simp [hK]⟩⟩

/-- Coordinate matrix `(M)_{ij} = α j` if `f j = i` else `0` of a free Kraus operator. -/
def freeKrausMatrix (f : Fin d → Fin d) (α : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if f j = i then α j else 0

@[simp, grind =] lemma freeKrausMatrix_apply (f : Fin d → Fin d) (α : Fin d → ℂ) (i j : Fin d) :
    freeKrausMatrix f α i j = if f j = i then α j else 0 := rfl

/-- Action of a superposition-free Kraus operator on `ketVec c ψ` via `freeKrausMatrix`. -/
theorem ketVec_freeKrausMatrix_mulVec (c : Fin d → H) (K : H →ₗ[ℂ] H) (f : Fin d → Fin d)
    (α : Fin d → ℂ) (hK : ∀ j, K (c j) = α j • c (f j)) (ψ : Fin d → ℂ) :
    K (ketVec c ψ) = ketVec c (freeKrausMatrix f α *ᵥ ψ) := by
  rw [ketVec_def, map_sum]; simp only [map_smul, hK, smul_smul]; rw [ketVec_def]
  simp only [Matrix.mulVec, dotProduct, freeKrausMatrix_apply, ite_mul, zero_mul, Finset.sum_smul,
    ite_smul, zero_smul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

private lemma eq_one_of_inner_basis_eq (c : Fin d → H)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) (T : H →ₗ[ℂ] H)
    (hT : ∀ i j : Fin d, ⟪c i, T (c j)⟫_ℂ = ⟪c i, c j⟫_ℂ) : T = 1 := by
  have hright : ∀ (i : Fin d) (y : H), ⟪c i, T y⟫_ℂ = ⟪c i, y⟫_ℂ := fun i y ↦ by
    induction (hc_span ▸ Submodule.mem_top : y ∈ Submodule.span ℂ (Set.range c))
      using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hT i j
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, inner_add_right, hu, hv]
    | smul a u _ hu => simp only [map_smul, inner_smul_right, hu]
  ext y; refine ext_inner_left ℂ fun x ↦ ?_
  induction (hc_span ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range c))
    using Submodule.span_induction with
  | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hright i y
  | zero => simp
  | add u v _ _ hu hv => simp only [inner_add_left, hu, hv]
  | smul a u _ hu => simp only [inner_smul_left, hu]

/-- Matrix trace-preservation characterization: `IsTracePreservingKraus K` iff
`∑ n, (freeKrausMatrix (f n) (α n))ᴴ * G * freeKrausMatrix (f n) (α n) = G`. -/
theorem isTracePreservingKraus_iff_matrix [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (c : Fin d → H) (hc_span : Submodule.span ℂ (Set.range c) = ⊤) (K : ι → (H →ₗ[ℂ] H))
    (f : ι → Fin d → Fin d) (α : ι → Fin d → ℂ)
    (hK : ∀ n j, K n (c j) = α n j • c (f n j)) :
    QuantumInformation.IsTracePreservingKraus K ↔
      ∑ n : ι, (freeKrausMatrix (f n) (α n))ᴴ * superpositionGramMatrix c *
        freeKrausMatrix (f n) (α n) = superpositionGramMatrix c := by
  set G := superpositionGramMatrix c
  set M : ι → Matrix (Fin d) (Fin d) ℂ := fun n ↦ freeKrausMatrix (f n) (α n)
  set T : H →ₗ[ℂ] H := ∑ n : ι, LinearMap.adjoint (K n) * K n
  have hquad : ∀ φ ψ : Fin d → ℂ,
      star φ ⬝ᵥ ((∑ n : ι, (M n)ᴴ * G * M n) *ᵥ ψ) = ⟪ketVec c φ, T (ketVec c ψ)⟫_ℂ := fun φ ψ ↦ by
    simp only [T, Matrix.sum_mulVec, dotProduct_sum, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star, ← inner_ketVec_eq_dotProduct]
    simp_rw [M, ← ketVec_freeKrausMatrix_mulVec c (K n) (f n) (α n) (hK n)]
    exact (LinearMap.adjoint_inner_right (K n) (ketVec c φ) (K n (ketVec c ψ))).symm
  have hentry : ∀ i j : Fin d, (∑ n : ι, (M n)ᴴ * G * M n) i j = ⟪c i, T (c j)⟫_ℂ := fun i j ↦ by
    simpa [ketVec_def, Matrix.mulVec_single, dotProduct_single] using
      hquad (Pi.single i 1) (Pi.single j 1)
  rw [QuantumInformation.isTracePreservingKraus_iff]; change T = 1 ↔ ∑ n : ι, (M n)ᴴ * G * M n = G
  exact ⟨fun hT ↦ by ext i j; rw [hentry i j, hT]; rfl,
    fun hM ↦ eq_one_of_inner_basis_eq c hc_span T fun i j ↦ by rw [← hentry i j, hM]; rfl⟩

/-- A trace-preserving family `K` of superposition-free Kraus operators. -/
def IsSuperpositionFreeChannel [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι] (c : Fin d → H)
    (K : ι → (H →ₗ[ℂ] H)) : Prop :=
  QuantumInformation.IsTracePreservingKraus K ∧ ∀ i : ι, IsSuperpositionFreeKrausOp c (K i)

@[simp, grind =] lemma isSuperpositionFreeChannel_iff [FiniteDimensional ℂ H] {ι : Type*}
    [Fintype ι] (c : Fin d → H) (K : ι → (H →ₗ[ℂ] H)) : IsSuperpositionFreeChannel c K ↔
      QuantumInformation.IsTracePreservingKraus K ∧
        ∀ i : ι, IsSuperpositionFreeKrausOp c (K i) := Iff.rfl

private lemma ketBra_eq_sum_ite {c : Fin d → H} (idx : Fin d) (r : ℝ) :
    (r : ℂ) • ketBra (c idx) (c idx) =
      ∑ m : Fin d, ((if idx = m then r else 0 : ℝ) : ℂ) • ketBra (c m) (c m) := by
  have hite := Finset.sum_ite_eq Finset.univ idx fun x ↦ (r : ℂ) • ketBra (c x) (c x)
  simp only [Finset.mem_univ, ↓reduceIte] at hite
  rw [← hite]; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp

/-- A superposition-free channel maps free states to free states (`Φ(F) ⊆ F`) when `‖c k‖ = 1`.
-/
theorem IsSuperpositionFreeChannel.maps_free_to_free [FiniteDimensional ℂ H] {ι : Type*}
    [Fintype ι] {c : Fin d → H} {K : ι → (H →ₗ[ℂ] H)} (hK : IsSuperpositionFreeChannel c K)
    (hc : ∀ k, ‖c k‖ = 1) {ρ : H →ₗ[ℂ] H} (hρ : IsFreeSuperpositionState c ρ) :
    IsFreeSuperpositionState c (QuantumInformation.krausApply K ρ) := by
  obtain ⟨p, hp_nn, hp_sum, rfl⟩ := hρ; choose f α hKf using hK.2
  have hnorm_sum : ∀ k : Fin d, ∑ i : ι, ‖α i k‖ ^ 2 = 1 := fun k ↦
    (Finset.sum_congr rfl fun i _ ↦ by rw [hKf i k, norm_smul, hc (f i k), mul_one]).trans
      (hK.1.sum_norm_sq_apply_eq_one (hc k))
  refine ⟨fun m ↦ ∑ k : Fin d, ∑ i : ι, if f i k = m then p k * ‖α i k‖ ^ 2 else 0,
    fun m ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ by
      split_ifs; exacts [mul_nonneg (hp_nn k) (sq_nonneg _), le_rfl],
    by rw [Finset.sum_comm]; refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm) ?_
       simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hnorm_sum,
         mul_one, hp_sum],
    by rw [QuantumInformation.krausApply_def]; simp_rw [Finset.mul_sum, Finset.sum_mul]
       rw [Finset.sum_comm, show (∑ k : Fin d, ∑ i : ι, K i * ((p k : ℂ) • ketBra (c k) (c k)) *
           LinearMap.adjoint (K i)) = ∑ k : Fin d, ∑ i : ι, ∑ m : Fin d,
             ((if f i k = m then p k * ‖α i k‖ ^ 2 else 0 : ℝ) : ℂ) • ketBra (c m) (c m) from
         Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
           rw [mul_smul_comm, smul_mul_assoc, mul_ketBra_mul_adjoint, hKf i k, ketBra_smul_self,
             smul_smul, ← Complex.ofReal_mul, ketBra_eq_sum_ite]]
       rw [Finset.sum_comm]; refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm) ?_
       rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
       rw [Finset.sum_comm]; simp only [Complex.ofReal_sum, Finset.sum_smul]⟩

/-- Deterministic convertibility `ρ → σ` via a finite superposition-free quantum channel. -/
def SuperpositionConvertible [FiniteDimensional ℂ H] (c : Fin d → H) (ρ σ : H →ₗ[ℂ] H) : Prop :=
  ∃ (m : ℕ) (K : Fin m → (H →ₗ[ℂ] H)),
    IsSuperpositionFreeChannel c K ∧ QuantumInformation.krausApply K ρ = σ

@[simp, grind =] lemma superpositionConvertible_iff [FiniteDimensional ℂ H] (c : Fin d → H)
    (ρ σ : H →ₗ[ℂ] H) : SuperpositionConvertible c ρ σ ↔
      ∃ (m : ℕ) (K : Fin m → (H →ₗ[ℂ] H)),
        IsSuperpositionFreeChannel c K ∧ QuantumInformation.krausApply K ρ = σ := Iff.rfl

/-- Convertibility from an arbitrary finite-type superposition-free channel. -/
lemma superpositionConvertible_of_fintype [FiniteDimensional ℂ H] {c : Fin d → H}
    {ρ σ : H →ₗ[ℂ] H} {ι : Type*} [Fintype ι] (K : ι → (H →ₗ[ℂ] H))
    (hK : IsSuperpositionFreeChannel c K) (happly : QuantumInformation.krausApply K ρ = σ) :
    SuperpositionConvertible c ρ σ := by
  set e := Fintype.equivFin ι
  exact ⟨Fintype.card ι, K ∘ e.symm, ⟨by
    rw [QuantumInformation.isTracePreservingKraus_iff]; simp_rw [Function.comp_apply]
    exact (Fintype.sum_equiv e.symm _ (fun q : ι ↦ LinearMap.adjoint (K q) * K q)
      (fun _ ↦ rfl)).trans hK.1, fun idx ↦ hK.2 (e.symm idx)⟩, by
    rw [QuantumInformation.krausApply_def]; simp_rw [Function.comp_apply]
    exact (Fintype.sum_equiv e.symm _ (fun q : ι ↦ K q * ρ * LinearMap.adjoint (K q))
      (fun _ ↦ rfl)).trans (QuantumInformation.krausApply_def K ρ ▸ happly)⟩

/-- A unit pure state `ketVec c ψ` is maximal if it converts to every unit `ketVec c φ`. -/
def IsMaximalSuperpositionState [FiniteDimensional ℂ H] (c : Fin d → H) (ψ : Fin d → ℂ) : Prop :=
  ‖ketVec c ψ‖ = 1 ∧ ∀ φ : Fin d → ℂ, ‖ketVec c φ‖ = 1 →
    SuperpositionConvertible c
      (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ))
      (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ))

@[simp, grind =] lemma isMaximalSuperpositionState_iff [FiniteDimensional ℂ H] (c : Fin d → H)
    (ψ : Fin d → ℂ) : IsMaximalSuperpositionState c ψ ↔ ‖ketVec c ψ‖ = 1 ∧
      ∀ φ : Fin d → ℂ, ‖ketVec c φ‖ = 1 → SuperpositionConvertible c
        (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ))
        (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ)) := Iff.rfl

/-- A unit pure state `ketVec c ψ` is mixed-state maximal if it converts to every density `σ`. -/
def IsMixedMaximalSuperpositionState [FiniteDimensional ℂ H] (c : Fin d → H)
    (ψ : Fin d → ℂ) : Prop :=
  ‖ketVec c ψ‖ = 1 ∧ ∀ σ : H →ₗ[ℂ] H, QuantumInformation.IsDensityOperator σ →
    SuperpositionConvertible c (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ)) σ

@[simp, grind =] lemma isMixedMaximalSuperpositionState_iff [FiniteDimensional ℂ H]
    (c : Fin d → H) (ψ : Fin d → ℂ) : IsMixedMaximalSuperpositionState c ψ ↔
      ‖ketVec c ψ‖ = 1 ∧ ∀ σ : H →ₗ[ℂ] H, QuantumInformation.IsDensityOperator σ →
        SuperpositionConvertible c
          (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ)) σ := Iff.rfl

private lemma IsSuperpositionFreeKrausOp.smul {c : Fin d → H} {K : H →ₗ[ℂ] H}
    (hK : IsSuperpositionFreeKrausOp c K) (a : ℂ) : IsSuperpositionFreeKrausOp c (a • K) := by
  obtain ⟨f, α, h⟩ := hK
  exact ⟨f, fun j ↦ a * α j, fun j ↦ by rw [LinearMap.smul_apply, h j, smul_smul]⟩

/-- Pure-state maximality implies mixed-state maximality via spectral decomposition and convex
combination of superposition-free channels. -/
theorem IsMaximalSuperpositionState.isMixedMaximalSuperpositionState [FiniteDimensional ℂ H]
    {c : Fin d → H} {ψ : Fin d → ℂ} (hψ : IsMaximalSuperpositionState c ψ)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤) :
    IsMixedMaximalSuperpositionState c ψ := by
  refine ⟨hψ.1, fun σ hσ ↦ ?_⟩
  set n := Module.finrank ℂ H; have hsymm : σ.IsSymmetric := hσ.isPositive.isSymmetric
  set b := hsymm.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  set μ := hsymm.eigenvalues (rfl : Module.finrank ℂ H = n)
  have hμ_nn : ∀ k : Fin n, 0 ≤ μ k := fun k ↦ Complex.zero_le_real.mp (by
    have h := hσ.isPositive.inner_nonneg_right (b k)
    rwa [hsymm.apply_eigenvectorBasis, inner_smul_right, b.inner_eq_one, mul_one] at h)
  have hdecomp : σ = ∑ k : Fin n, (μ k : ℂ) • ketBra (b k) (b k) := by
    ext x; conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hsymm.apply_eigenvectorBasis, smul_smul, smul_smul, mul_comm]; rfl
  have hμ_sum : ∑ k : Fin n, μ k = 1 := Complex.ofReal_injective (by
    simpa [hdecomp, QuantumInformation.trace_rankOne_self_eq_norm_sq,
      b.orthonormal.norm_eq_one] using hσ.trace_eq_one)
  have hconv_k : ∀ k : Fin n,
      SuperpositionConvertible c (ketBra (ketVec c ψ) (ketVec c ψ)) (ketBra (b k) (b k)) := by
    intro k; obtain ⟨φ, hφ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hc_span ▸ Submodule.mem_top : b k ∈ Submodule.span ℂ (Set.range c))
    exact (show ketVec c φ = b k from hφ) ▸ hψ.2 φ (by
      rw [show ketVec c φ = b k from hφ, b.orthonormal.norm_eq_one])
  choose m K hK_chan hK_eq using hconv_k
  have hcc := QuantumInformation.IsTracePreservingKraus.convexCombo
    (fun k ↦ (hK_chan k).1) hμ_nn hμ_sum
  exact superpositionConvertible_of_fintype
    (fun q : (k : Fin n) × Fin (m k) ↦ (Real.sqrt (μ q.1) : ℂ) • K q.1 q.2)
    ⟨hcc.1, fun q ↦ (hK_chan q.1).2 q.2 |>.smul _⟩
    (by rw [hcc.2]; simp_rw [hK_eq, ← Complex.coe_smul]; exact hdecomp.symm)

end FreeStatesAndChannels

end Papers.arxiv_2111_05690
