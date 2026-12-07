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

public import PaperLib.Analysis.Spectral.RayleighRitzCluster
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

/-!
# Guaranteed Eigenvalue Lower Bounds and Subspace Operator-Norm Reduction

This module formalizes the abstract spectral and operator-norm foundations of Section 3.2 and
Section 3.3 of Xuefeng Liu, Mitsuhiro T. Nakao, and Shin'ichi Oishi, *Computer-assisted proof for
the stationary solution existence of the Navier--Stokes equation over 3D domains*
(`arXiv:2101.03727v2`) in Lean under standard Lean axioms:

1. **Liu's Guaranteed Eigenvalue Lower Bound**: for symmetric bilinear forms `(a, b)` that are
   strictly positive definite on `V ⊔ Vh` (allowing non-conforming finite element subspaces
   `¬ Vh ≤ V`), if `Ph` is an `a`-orthogonal Ritz projection onto a finite-dimensional subspace
   `Vh` satisfying `√(b (u - Ph u) (u - Ph u)) ≤ C * √(a (u - Ph u) (u - Ph u))` on `V`, then every
   Courant–Fischer eigenvalue index `k < Module.finrank ℝ Vh` satisfies
   `a.courantFischer b Vh k / (1 + C ^ 2 * a.courantFischer b Vh k) ≤ a.courantFischer b V k`,
   together with the Crouzeix–Raviart specialization `C ≤ 0.3804 * h` and a non-conforming witness
   in `EuclideanSpace ℝ (Fin 3)`.
2. **Range–Adjoint Subspace Operator-Norm Reduction**: on a real Hilbert space `U`, if a bounded
   linear operator `M : U →L[ℝ] U` satisfies `range(M*) ≤ V`, then `M` vanishes on `Vᗮ` and the
   restricted operator norm on `V.topologicalClosure` (or `V` when `V.HasOrthogonalProjection` or
   `FiniteDimensional ℝ U`) equals the ambient operator norm `‖M‖`, with attained Rayleigh-quotient
   maxima on finite-dimensional spaces and a sharpness counterexample when `range(M*) ⊈ V`.
3. **Generalized Matrix Eigenvalue Characterization of `‖M‖`**: given a basis
   `b : Module.Basis (Fin m) ℝ U` (`0 < m`) with positive definite Gram/stiffness matrix
   `A_{ij} = ⟪b i, b j⟫` and operator matrix `Mmat = LinearMap.toMatrix b b M.toLinearMap`, the
   operator norm satisfies
   `‖M‖ = √(sSup {lam : ℝ | ∃ x ≠ 0, (Mmatᵀ * A * Mmat) *ᵥ x = lam • (A *ᵥ x)})` and the supremum
   generalized eigenvalue `‖M‖ ^ 2` is attained.

## Main declarations

* Liu's eigenvalue lower bound: `Papers.arxiv_2101_03727.liuEigenvalueLowerBound`,
  `Papers.arxiv_2101_03727.liuEigenvalueLowerBound_def`,
  `Papers.arxiv_2101_03727.liuEigenvalueLowerBound_apply`,
  `Papers.arxiv_2101_03727.liuEigenvalueLowerBound_zero_left`,
  `Papers.arxiv_2101_03727.liuEigenvalueLowerBound_zero_right`,
  `Papers.arxiv_2101_03727.liuEigenvalueLowerBound_pos`,
  `Papers.arxiv_2101_03727.liuEigenvalueLowerBound_le_self`,
  `Papers.arxiv_2101_03727.liuEigenvalueLowerBound_anti_const`,
  `Papers.arxiv_2101_03727.liu_eigenvalue_lower_bound_of_sq`,
  `Papers.arxiv_2101_03727.liu_eigenvalue_lower_bound`,
  `Papers.arxiv_2101_03727.liu_eigenvalue_lower_bound_crouzeix_raviart`,
  `Papers.arxiv_2101_03727.exists_nonconforming_liu_eigenvalue_witness_fin3`.
* Range–adjoint subspace norm equality:
  `Papers.arxiv_2101_03727.subspace_opNorm_eq_of_range_adjoint_le`,
  `Papers.arxiv_2101_03727.apply_eq_zero_of_mem_orthogonal_of_range_adjoint_le`,
  `Papers.arxiv_2101_03727.subspace_opNorm_eq_of_hasOrthogonalProjection`,
  `Papers.arxiv_2101_03727.subspace_opNorm_eq_of_finiteDimensional`,
  `Papers.arxiv_2101_03727.range_opNorm_eq_of_range_adjoint_le`,
  `Papers.arxiv_2101_03727.subspace_rayleigh_sSup_eq_of_range_adjoint_le`,
  `Papers.arxiv_2101_03727.exists_subspace_opNorm_lt_without_adjoint_cond`.
* Generalized matrix eigenvalue characterization: `Papers.arxiv_2101_03727.basisGramMatrix`,
  `Papers.arxiv_2101_03727.basisGramMatrix_def`,
  `Papers.arxiv_2101_03727.basisGramMatrix_apply`,
  `Papers.arxiv_2101_03727.basisGramMatrix_eq_gramMass`,
  `Papers.arxiv_2101_03727.posDef_basisGramMatrix`,
  `Papers.arxiv_2101_03727.norm_basisRepr_sq_eq_quadForm`,
  `Papers.arxiv_2101_03727.norm_map_sq_eq_quadForm`,
  `Papers.arxiv_2101_03727.isGreatest_genEigenvalue_opNorm_sq`,
  `Papers.arxiv_2101_03727.opNorm_eq_sqrt_sSup_genEigenvalue`,
  `Papers.arxiv_2101_03727.exists_nonorthonormal_genEigenvalue_witness_fin2`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2101.03727v2`):
* Section 3.2, Theorem 7 (Liu 2015, lines 501–534)
  and Crouzeix–Raviart (lines 571–575): `liuEigenvalueLowerBound`, `liuEigenvalueLowerBound_pos`,
  `liuEigenvalueLowerBound_le_self`, `liuEigenvalueLowerBound_anti_const`,
  `liu_eigenvalue_lower_bound_of_sq`, `liu_eigenvalue_lower_bound`,
  `liu_eigenvalue_lower_bound_crouzeix_raviart`, `exists_nonconforming_liu_eigenvalue_witness_fin3`.
* Section 3.3 (Sub-problem c, lines 604–631, 668–677):
  `apply_eq_zero_of_mem_orthogonal_of_range_adjoint_le`,
  `subspace_opNorm_eq_of_hasOrthogonalProjection`, `subspace_opNorm_eq_of_range_adjoint_le`,
  `subspace_opNorm_eq_of_finiteDimensional`, `range_opNorm_eq_of_range_adjoint_le`,
  `subspace_rayleigh_sSup_eq_of_range_adjoint_le`, `exists_subspace_opNorm_lt_without_adjoint_cond`.
* Section 3.3 (generalized eigenvalue characterization, lines 683–690): `basisGramMatrix`,
  `posDef_basisGramMatrix`, `norm_basisRepr_sq_eq_quadForm`, `norm_map_sq_eq_quadForm`,
  `isGreatest_genEigenvalue_opNorm_sq`, `opNorm_eq_sqrt_sSup_genEigenvalue`,
  `exists_nonorthonormal_genEigenvalue_witness_fin2`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace
open LinearMap (BilinForm)

namespace Papers.arxiv_2101_03727

/-! ### Section 3.2: Liu's Guaranteed Eigenvalue Lower Bound -/

section LiuLowerBoundAlgebra

/-- Liu's guaranteed eigenvalue lower-bound expression `lamH / (1 + C ^ 2 * lamH)` associated with a
discrete eigenvalue `lamH` and projection error constant `C`. -/
noncomputable def liuEigenvalueLowerBound (lamH C : ℝ) : ℝ :=
  lamH / (1 + C ^ 2 * lamH)

/-- Definitional unfolding of `liuEigenvalueLowerBound`. -/
theorem liuEigenvalueLowerBound_def (lamH C : ℝ) :
    liuEigenvalueLowerBound lamH C = lamH / (1 + C ^ 2 * lamH) := by
  unfold liuEigenvalueLowerBound; rfl

@[grind =]
theorem liuEigenvalueLowerBound_apply (lamH C : ℝ) :
    liuEigenvalueLowerBound lamH C = lamH / (1 + C ^ 2 * lamH) := by
  unfold liuEigenvalueLowerBound; rfl

@[simp, grind =]
theorem liuEigenvalueLowerBound_zero_left (C : ℝ) : liuEigenvalueLowerBound 0 C = 0 := by
  simp [liuEigenvalueLowerBound]

@[simp, grind =]
theorem liuEigenvalueLowerBound_zero_right (lamH : ℝ) : liuEigenvalueLowerBound lamH 0 = lamH := by
  simp [liuEigenvalueLowerBound]

/-- Strict positivity of `liuEigenvalueLowerBound lamH C` whenever `0 < lamH`. -/
theorem liuEigenvalueLowerBound_pos {lamH : ℝ} (hlam : 0 < lamH) (C : ℝ) :
    0 < liuEigenvalueLowerBound lamH C := by
  rw [liuEigenvalueLowerBound_def]; exact div_pos hlam (by positivity)

/-- Upper bound `liuEigenvalueLowerBound lamH C ≤ lamH` whenever `0 ≤ lamH`. -/
theorem liuEigenvalueLowerBound_le_self {lamH : ℝ} (hlam : 0 ≤ lamH) (C : ℝ) :
    liuEigenvalueLowerBound lamH C ≤ lamH := by
  rw [liuEigenvalueLowerBound_def]; exact div_le_self hlam (by nlinarith [sq_nonneg C])

/-- Antotonicity of `liuEigenvalueLowerBound lamH C` in the nonnegative projection constant `C`
when `0 ≤ lamH`. -/
theorem liuEigenvalueLowerBound_anti_const {lamH C₁ C₂ : ℝ} (hlam : 0 ≤ lamH)
    (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) :
    liuEigenvalueLowerBound lamH C₂ ≤ liuEigenvalueLowerBound lamH C₁ := by
  rw [liuEigenvalueLowerBound_def, liuEigenvalueLowerBound_def]
  have hsq : C₁ ^ 2 ≤ C₂ ^ 2 := pow_le_pow_left₀ hC₁ hC 2
  exact div_le_div_of_nonneg_left hlam (by positivity) (by nlinarith)

end LiuLowerBoundAlgebra

section LiuEigenvalueTheorem

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

private lemma exists_b_isometry_equiv {b : BilinForm ℝ W} {Vh : Submodule ℝ W}
    [FiniteDimensional ℝ Vh]
    (hb_symm : ∀ u ∈ Vh, ∀ v ∈ Vh, b u v = b v u) (hb_pos : b.IsPosDefOn Vh) :
    ∃ e₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ Vh)) ≃ₗ[ℝ] Vh,
      ∀ x y : EuclideanSpace ℝ (Fin (Module.finrank ℝ Vh)), b (e₁ x).1 (e₁ y).1 = ⟪x, y⟫ := by
  classical
  set n := Module.finrank ℝ Vh
  let B₀ : Module.Basis (Fin n) ℝ Vh := Module.finBasis ℝ Vh
  have hnE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let e₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Vh :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans B₀.equivFun.symm
  have he₀_expand : ∀ y : EuclideanSpace ℝ (Fin n), (e₀ y).1 = ∑ i : Fin n, y i • (B₀ i).1 :=
    fun y ↦ by
      change ((B₀.equivFun.symm (WithLp.ofLp y)) : W) = _
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
  let Tb : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ b (e₀ x).1 (B₀ i).1)
      map_add' := fun x y ↦ by ext i; simp [map_add, LinearMap.add_apply]
      map_smul' := fun r x ↦ by ext i; simp [map_smul, LinearMap.smul_apply] }
  have hTb_inner : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪Tb x, y⟫ = b (e₀ x).1 (e₀ y).1 := fun x y ↦ by
    rw [PiLp.inner_apply, he₀_expand y, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Tb, map_smul, smul_eq_mul]
  have hTb_sym : Tb.IsSymmetric := fun x y ↦ by
    rw [hTb_inner, real_inner_comm, hTb_inner]
    exact hb_symm (e₀ x).1 (e₀ x).2 (e₀ y).1 (e₀ y).2
  let g : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hTb_sym.eigenvectorBasis hnE
  let β : Fin n → ℝ := hTb_sym.eigenvalues hnE
  have hβ_pos : ∀ i : Fin n, 0 < β i := fun i ↦ by
    have hgi_ne : (e₀ (g i)).1 ≠ 0 := fun h0 ↦ by
      have hg0 : g i = 0 := e₀.injective (Subtype.ext (by simpa using h0))
      have hn1 := g.orthonormal.1 i; rw [hg0, norm_zero] at hn1; norm_num at hn1
    have hb_gi : 0 < b (e₀ (g i)).1 (e₀ (g i)).1 := hb_pos (e₀ (g i)).1 (e₀ (g i)).2 hgi_ne
    rwa [← hTb_inner, hTb_sym.apply_eigenvectorBasis hnE i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, g.orthonormal.1 i, one_pow, mul_one] at hb_gi
  let Dinv : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (Real.sqrt (β i))⁻¹ * x i)
      map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply]; ring
      map_smul' := fun r x ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ Real.sqrt (β i) * x i)
      left_inv := fun x ↦ by
        ext i; simp only [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hβ_pos i)).ne', one_mul]
      right_inv := fun x ↦ by
        ext i
        simp only [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hβ_pos i)).ne', one_mul] }
  refine ⟨(Dinv.trans g.repr.symm.toLinearEquiv).trans e₀, fun x y ↦ ?_⟩
  change b (e₀ (g.repr.symm (Dinv x))).1 (e₀ (g.repr.symm (Dinv y))).1 = ⟪x, y⟫
  rw [← hTb_inner, ← g.repr.inner_map_map, g.repr.apply_symm_apply,
    PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hTb_sym.eigenvectorBasis_apply_self_apply hnE _ i]
  dsimp only [g, β, Dinv]
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id_eq]
  calc (Real.sqrt (β i))⁻¹ * y i * (β i * ((Real.sqrt (β i))⁻¹ * x i))
      = (Real.sqrt (β i) * Real.sqrt (β i))⁻¹ * β i * (y i * x i) := by ring
    _ = (β i)⁻¹ * β i * (y i * x i) := by rw [Real.mul_self_sqrt (hβ_pos i).le]
    _ = y i * x i := by rw [inv_mul_cancel₀ (hβ_pos i).ne', one_mul]

/-- Finite-dimensional generalized spectral decomposition of `(a, b)` on a finite-dimensional
submodule `Vh` on which `a` and `b` are symmetric and strictly positive definite. -/
private lemma exists_b_orthonormal_eigenbasis_courantFischer
    {a b : BilinForm ℝ W} {Vh : Submodule ℝ W} [FiniteDimensional ℝ Vh]
    (ha_symm : ∀ u ∈ Vh, ∀ v ∈ Vh, a u v = a v u)
    (hb_symm : ∀ u ∈ Vh, ∀ v ∈ Vh, b u v = b v u)
    (ha_pos : a.IsPosDefOn Vh) (hb_pos : b.IsPosDefOn Vh) :
    let n := Module.finrank ℝ Vh
    ∃ (ψ : Fin n → W) (μ : Fin n → ℝ),
      (∀ i, ψ i ∈ Vh) ∧ (∀ i, 0 < μ i) ∧ Monotone μ ∧
      (∀ i j, b (ψ i) (ψ j) = if i = j then 1 else 0) ∧
      (∀ i, ∀ w ∈ Vh, a (ψ i) w = μ i * b (ψ i) w) ∧
      ∀ (k : ℕ) (hk : k < n),
        a.courantFischer b Vh k = μ ⟨k, hk⟩ ∧
        ∀ w ∈ Vh, (∀ i : Fin k, b (ψ ⟨i.1, by omega⟩) w = 0) → μ ⟨k, hk⟩ * b w w ≤ a w w := by
  classical
  intro n
  have hnE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨e₁, he₁_b⟩ := exists_b_isometry_equiv hb_symm hb_pos
  let stdE : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (Pi.single i 1)
  have he₁_expand : ∀ y : EuclideanSpace ℝ (Fin n),
      (e₁ y).1 = ∑ i : Fin n, y i • (e₁ (stdE i)).1 := fun y ↦ by
    have hy : y = ∑ i : Fin n, y i • stdE i := by
      apply (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective
      ext j; simp [stdE, map_sum, map_smul, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, SetLike.val_smul]
  let Ta : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ a (e₁ x).1 (e₁ (stdE i)).1)
      map_add' := fun x y ↦ by ext i; simp [map_add, LinearMap.add_apply]
      map_smul' := fun r x ↦ by ext i; simp [map_smul, LinearMap.smul_apply] }
  have hTa_inner : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪Ta x, y⟫ = a (e₁ x).1 (e₁ y).1 := fun x y ↦ by
    rw [PiLp.inner_apply, he₁_expand y, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Ta, map_smul, smul_eq_mul]
  have hTa_sym : Ta.IsSymmetric := fun x y ↦ by
    rw [hTa_inner, real_inner_comm, hTa_inner]
    exact ha_symm (e₁ x).1 (e₁ x).2 (e₁ y).1 (e₁ y).2
  let uEig : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hTa_sym.eigenvectorBasis hnE
  let ν : Fin n → ℝ := hTa_sym.eigenvalues hnE
  let ψ : Fin n → W := fun i ↦ (e₁ (uEig i.rev)).1
  let μ : Fin n → ℝ := fun i ↦ ν i.rev
  have hψ_mem : ∀ i, ψ i ∈ Vh := fun i ↦ (e₁ (uEig i.rev)).2
  have hμ_mono : Monotone μ := fun i j hij ↦
    hTa_sym.eigenvalues_antitone hnE (Fin.rev_le_rev.mpr hij)
  have hψ_ortho : ∀ i j, b (ψ i) (ψ j) = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [ψ]; rw [he₁_b]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, real_inner_self_eq_norm_sq, uEig.orthonormal.1, one_pow]
    · simp only [hij, ↓reduceIte]; exact uEig.orthonormal.2 (fun h ↦ hij (Fin.rev_injective h))
  have hψ_eig : ∀ i, ∀ w ∈ Vh, a (ψ i) w = μ i * b (ψ i) w := fun i w hw ↦ by
    let y : EuclideanSpace ℝ (Fin n) := e₁.symm ⟨w, hw⟩
    have hy : (e₁ y).1 = w := congrArg Subtype.val (e₁.apply_symm_apply ⟨w, hw⟩)
    dsimp only [ψ, μ]
    rw [← hy, ← hTa_inner,
      show Ta (uEig i.rev) = ν i.rev • uEig i.rev from hTa_sym.apply_eigenvectorBasis hnE i.rev,
      real_inner_smul_left, ← he₁_b]
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ by
    have hbi : b (ψ i) (ψ i) = 1 := by simp [hψ_ortho]
    have hψ_ne : ψ i ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hbi; norm_num at hbi
    have hai : 0 < a (ψ i) (ψ i) := ha_pos (ψ i) (hψ_mem i) hψ_ne
    rwa [hψ_eig i (ψ i) (hψ_mem i), hbi, mul_one] at hai
  have hcomp_all : ∀ (k : ℕ) (hk : k < n),
      ∀ w ∈ Vh, (∀ i : Fin k, b (ψ ⟨i.1, by omega⟩) w = 0) → μ ⟨k, hk⟩ * b w w ≤ a w w := by
    intro k hk w hw hortho_w
    let y : EuclideanSpace ℝ (Fin n) := e₁.symm ⟨w, hw⟩
    have hy : (e₁ y).1 = w := congrArg Subtype.val (e₁.apply_symm_apply ⟨w, hw⟩)
    have hrepr_b : ∀ j : Fin n, uEig.repr y j.rev = b (ψ j) w := fun j ↦ by
      rw [uEig.repr_apply_apply, ← hy, ← he₁_b]
    have ha_sum : a w w = ∑ j : Fin n, μ j * (uEig.repr y j.rev) ^ 2 := by
      rw [← hy, ← hTa_inner, ← uEig.repr.inner_map_map, PiLp.inner_apply]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans
        (Equiv.sum_comp Fin.revPerm (fun r ↦ ν r * (uEig.repr y r) ^ 2)).symm
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hTa_sym.eigenvectorBasis_apply_self_apply hnE y r]
      dsimp only [uEig, ν]; simp only [RCLike.ofReal_real_eq_id, id_eq]; ring
    have hb_sum : b w w = ∑ j : Fin n, (uEig.repr y j.rev) ^ 2 := by
      rw [← hy, he₁_b, ← uEig.repr.inner_map_map, real_inner_self_eq_norm_sq,
        EuclideanSpace.real_norm_sq_eq]
      exact (Equiv.sum_comp Fin.revPerm (fun r ↦ (uEig.repr y r) ^ 2)).symm
    rw [ha_sum, hb_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hjk : j.1 < k
    · have hz : uEig.repr y j.rev = 0 := (hrepr_b j).trans (hortho_w ⟨j.1, hjk⟩)
      simp [hz]
    · exact mul_le_mul_of_nonneg_right (hμ_mono (Nat.not_lt.mp hjk)) (sq_nonneg _)
  refine ⟨ψ, μ, hψ_mem, hμ_pos, hμ_mono, hψ_ortho, hψ_eig, fun k hk ↦ ⟨?_, hcomp_all k hk⟩⟩
  exact LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal hb_pos
    (e := fun j : Fin (k + 1) ↦ ψ ⟨j.1, by omega⟩)
    (μ := fun j : Fin (k + 1) ↦ μ ⟨j.1, by omega⟩)
    (fun _ _ hj ↦ hμ_mono hj)
    (fun j ↦ ⟨hψ_mem ⟨j.1, by omega⟩, hψ_eig ⟨j.1, by omega⟩⟩)
    (fun j₁ j₂ ↦ by simp [hψ_ortho, Fin.ext_iff])
    (fun v hv hv_ortho ↦ hcomp_all k hk v hv fun i ↦ hv_ortho i)

/-- Cauchy–Schwarz / Young inequality for a symmetric nonnegative bilinear form `b` on `U`:
for every `0 < α` and `x, y ∈ U`, `b (x + y) (x + y) ≤ (1 + α) * b x x + (1 + α⁻¹) * b y y`. -/
private lemma bilin_add_self_le_of_pos {b : BilinForm ℝ W} {U : Submodule ℝ W}
    (hb_symm : ∀ u ∈ U, ∀ v ∈ U, b u v = b v u) (hb_nonneg : b.IsNonnegOn U)
    {α : ℝ} (hα : 0 < α) {x y : W} (hx : x ∈ U) (hy : y ∈ U) :
    b (x + y) (x + y) ≤ (1 + α) * b x x + (1 + α⁻¹) * b y y := by
  have hnn : 0 ≤ b (α • x - y) (α • x - y) :=
    (b.isNonnegOn_iff U).mp hb_nonneg _ (U.sub_mem (U.smul_mem α hx) hy)
  have hexp1 : b (α • x - y) (α • x - y) = α ^ 2 * b x x - 2 * α * b x y + b y y := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hb_symm y hy x hx]; ring
  have h2bxy : 2 * b x y ≤ α * b x x + α⁻¹ * b y y := by
    have hmul : 2 * α * b x y ≤ α * (α * b x x + α⁻¹ * b y y) :=
      calc 2 * α * b x y ≤ α ^ 2 * b x x + b y y := by linarith
        _ = α * (α * b x x + α⁻¹ * b y y) := by field_simp [hα.ne']
    exact le_of_mul_le_mul_left (by linarith) hα
  have hexp2 : b (x + y) (x + y) = b x x + 2 * b x y + b y y := by
    simp only [map_add, LinearMap.add_apply, hb_symm y hy x hx]; ring
  linarith

/-- **Liu's Guaranteed Eigenvalue Lower Bound** (squared-norm error form): for symmetric bilinear
forms `a, b` strictly positive definite on `V ⊔ Vh` (without assuming `Vh ≤ V`) and an
`a`-orthogonal Ritz projection `Ph` onto a finite-dimensional subspace `Vh` satisfying
`b (u - Ph u) (u - Ph u) ≤ C ^ 2 * a (u - Ph u) (u - Ph u)` for all `u ∈ V`, every eigenvalue index
`k < Module.finrank ℝ Vh` with `(a.courantFischerSet b V k).Nonempty` satisfies
`liuEigenvalueLowerBound (a.courantFischer b Vh k) C ≤ a.courantFischer b V k`. -/
theorem liu_eigenvalue_lower_bound_of_sq {V Vh : Submodule ℝ W} [FiniteDimensional ℝ Vh]
    {a b : BilinForm ℝ W} {Ph : W →ₗ[ℝ] W} {C : ℝ} {k : ℕ}
    (ha_symm : ∀ u ∈ V ⊔ Vh, ∀ v ∈ V ⊔ Vh, a u v = a v u)
    (hb_symm : ∀ u ∈ V ⊔ Vh, ∀ v ∈ V ⊔ Vh, b u v = b v u)
    (ha_pos : a.IsPosDefOn (V ⊔ Vh)) (hb_pos : b.IsPosDefOn (V ⊔ Vh))
    (hPh : a.IsRitzProjOn Vh Ph)
    (herr : ∀ u ∈ V, b (u - Ph u) (u - Ph u) ≤ C ^ 2 * a (u - Ph u) (u - Ph u))
    (hk : k < Module.finrank ℝ Vh) (hne : (a.courantFischerSet b V k).Nonempty) :
    liuEigenvalueLowerBound (a.courantFischer b Vh k) C ≤ a.courantFischer b V k := by
  obtain ⟨ψ, μ, _, hμ_pos, _, _, _, hcf_comp⟩ :=
    exists_b_orthonormal_eigenbasis_courantFischer
      (fun u hu v hv ↦ ha_symm u (Submodule.mem_sup_right hu) v (Submodule.mem_sup_right hv))
      (fun u hu v hv ↦ hb_symm u (Submodule.mem_sup_right hu) v (Submodule.mem_sup_right hv))
      (ha_pos.mono le_sup_right) (hb_pos.mono le_sup_right)
  obtain ⟨hcf_eq, hcomp⟩ := hcf_comp k hk
  rw [hcf_eq]
  set lamH := μ ⟨k, hk⟩
  have hlamH_pos : 0 < lamH := hμ_pos ⟨k, hk⟩
  let φ : Fin k → W →ₗ[ℝ] ℝ := fun i ↦ (b (ψ ⟨i.1, by omega⟩)).comp Ph
  refine LinearMap.BilinForm.le_courantFischer_of_forall_ker_le (hb_pos.mono le_sup_left) hne φ
    fun u huV hker ↦ ?_
  have hu_sup : u ∈ V ⊔ Vh := Submodule.mem_sup_left huV
  have hPh_mem : Ph u ∈ Vh := hPh.apply_mem u
  have hPh_sup : Ph u ∈ V ⊔ Vh := Submodule.mem_sup_right hPh_mem
  have herr_sup : u - Ph u ∈ V ⊔ Vh := (V ⊔ Vh).sub_mem hu_sup hPh_sup
  have hpyth : a u u = a (Ph u) (Ph u) + a (u - Ph u) (u - Ph u) :=
    LinearMap.BilinForm.apply_self_eq_add_sub_of_isRitzProjOn hPh le_sup_right ha_symm hu_sup
  have hPh_coer : lamH * b (Ph u) (Ph u) ≤ a (Ph u) (Ph u) :=
    hcomp (Ph u) hPh_mem fun i ↦ hker i
  have hb_Ph_le : b (Ph u) (Ph u) ≤ lamH⁻¹ * a (Ph u) (Ph u) := by
    rwa [inv_mul_eq_div, le_div_iff₀' hlamH_pos]
  by_cases hC0 : C = 0
  · subst hC0
    rw [liuEigenvalueLowerBound_zero_right]
    have hsub_zero : u - Ph u = 0 :=
      hb_pos.eq_zero_of_nonpos herr_sup (by simpa using herr u huV)
    simpa [← sub_eq_zero.mp hsub_zero] using hPh_coer
  · have hC2_pos : 0 < C ^ 2 := sq_pos_of_ne_zero hC0
    set α : ℝ := C ^ 2 * lamH
    have hα_pos : 0 < α := mul_pos hC2_pos hlamH_pos
    have hb_split : b u u ≤
        (1 + α) * b (Ph u) (Ph u) + (1 + α⁻¹) * b (u - Ph u) (u - Ph u) := by
      simpa only [add_sub_cancel (Ph u) u] using
        bilin_add_self_le_of_pos hb_symm hb_pos.isNonnegOn hα_pos hPh_sup herr_sup
    have h1 : (1 + α) * b (Ph u) (Ph u) ≤ ((1 + α) / lamH) * a (Ph u) (Ph u) :=
      calc (1 + α) * b (Ph u) (Ph u)
          ≤ (1 + α) * (lamH⁻¹ * a (Ph u) (Ph u)) :=
            mul_le_mul_of_nonneg_left hb_Ph_le (by positivity)
        _ = ((1 + α) / lamH) * a (Ph u) (Ph u) := by ring
    have h2 : (1 + α⁻¹) * b (u - Ph u) (u - Ph u) ≤
        ((1 + α) / lamH) * a (u - Ph u) (u - Ph u) :=
      calc (1 + α⁻¹) * b (u - Ph u) (u - Ph u)
          ≤ (1 + α⁻¹) * (C ^ 2 * a (u - Ph u) (u - Ph u)) :=
            mul_le_mul_of_nonneg_left (herr u huV) (by positivity)
        _ = ((1 + α) / lamH) * a (u - Ph u) (u - Ph u) := by
            dsimp only [α]; field_simp [hC2_pos.ne', hlamH_pos.ne']; ring
    have hb_total : b u u ≤ ((1 + α) / lamH) * a u u := by rw [hpyth]; linarith
    rw [liuEigenvalueLowerBound_def, show 1 + C ^ 2 * lamH = 1 + α from rfl, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity : 0 < 1 + α)]
    have hmul := mul_le_mul_of_nonneg_left hb_total hlamH_pos.le
    have hcancel : lamH * ((1 + α) / lamH * a u u) = a u u * (1 + α) := by
      field_simp [hlamH_pos.ne']
    linarith

/-- **Liu's Guaranteed Eigenvalue Lower Bound**: let `V, Vh ≤ W` be submodules of a real vector
space `W` with `Vh` finite-dimensional, let `a, b` be symmetric bilinear forms strictly positive
definite on `V ⊔ Vh`, and let `Ph` be an `a`-orthogonal Ritz projection onto `Vh`. If `0 ≤ C` and
`√(b (u - Ph u) (u - Ph u)) ≤ C * √(a (u - Ph u) (u - Ph u))` for every `u ∈ V`, then for every
`k < Module.finrank ℝ Vh` with `(a.courantFischerSet b V k).Nonempty`,
`liuEigenvalueLowerBound (a.courantFischer b Vh k) C ≤ a.courantFischer b V k`. -/
theorem liu_eigenvalue_lower_bound {V Vh : Submodule ℝ W} [FiniteDimensional ℝ Vh]
    {a b : BilinForm ℝ W} {Ph : W →ₗ[ℝ] W} {C : ℝ} {k : ℕ}
    (ha_symm : ∀ u ∈ V ⊔ Vh, ∀ v ∈ V ⊔ Vh, a u v = a v u)
    (hb_symm : ∀ u ∈ V ⊔ Vh, ∀ v ∈ V ⊔ Vh, b u v = b v u)
    (ha_pos : a.IsPosDefOn (V ⊔ Vh)) (hb_pos : b.IsPosDefOn (V ⊔ Vh))
    (hPh : a.IsRitzProjOn Vh Ph) (hC : 0 ≤ C)
    (herr : ∀ u ∈ V,
      Real.sqrt (b (u - Ph u) (u - Ph u)) ≤ C * Real.sqrt (a (u - Ph u) (u - Ph u)))
    (hk : k < Module.finrank ℝ Vh) (hne : (a.courantFischerSet b V k).Nonempty) :
    liuEigenvalueLowerBound (a.courantFischer b Vh k) C ≤ a.courantFischer b V k := by
  refine liu_eigenvalue_lower_bound_of_sq ha_symm hb_symm ha_pos hb_pos hPh (fun u huV ↦ ?_) hk hne
  have herr_mem : u - Ph u ∈ V ⊔ Vh :=
    (V ⊔ Vh).sub_mem (Submodule.mem_sup_left huV) (Submodule.mem_sup_right (hPh.apply_mem u))
  have ha_nn : 0 ≤ a (u - Ph u) (u - Ph u) :=
    (a.isNonnegOn_iff (V ⊔ Vh)).mp ha_pos.isNonnegOn _ herr_mem
  have hsq : b (u - Ph u) (u - Ph u) ≤ (C * Real.sqrt (a (u - Ph u) (u - Ph u))) ^ 2 :=
    (Real.sqrt_le_left (mul_nonneg hC (Real.sqrt_nonneg _))).mp (herr u huV)
  rwa [mul_pow, Real.sq_sqrt ha_nn] at hsq

/-- **Crouzeix–Raviart Eigenvalue Lower Bound Specialization**: if `0 ≤ h`, `C ≤ 0.3804 * h`, and
`Ph` satisfies the `a`-projection error bound with constant `C` on `V`, then
`a.courantFischer b Vh k / (1 + (0.3804 * h) ^ 2 * a.courantFischer b Vh k) ≤
  a.courantFischer b V k`. -/
theorem liu_eigenvalue_lower_bound_crouzeix_raviart {V Vh : Submodule ℝ W} [FiniteDimensional ℝ Vh]
    {a b : BilinForm ℝ W} {Ph : W →ₗ[ℝ] W} {C h : ℝ} {k : ℕ}
    (ha_symm : ∀ u ∈ V ⊔ Vh, ∀ v ∈ V ⊔ Vh, a u v = a v u)
    (hb_symm : ∀ u ∈ V ⊔ Vh, ∀ v ∈ V ⊔ Vh, b u v = b v u)
    (ha_pos : a.IsPosDefOn (V ⊔ Vh)) (hb_pos : b.IsPosDefOn (V ⊔ Vh))
    (hPh : a.IsRitzProjOn Vh Ph) (hh : 0 ≤ h) (hCh : C ≤ (3804 / 10000 : ℝ) * h)
    (herr : ∀ u ∈ V,
      Real.sqrt (b (u - Ph u) (u - Ph u)) ≤ C * Real.sqrt (a (u - Ph u) (u - Ph u)))
    (hk : k < Module.finrank ℝ Vh) (hne : (a.courantFischerSet b V k).Nonempty) :
    a.courantFischer b Vh k / (1 + ((3804 / 10000 : ℝ) * h) ^ 2 * a.courantFischer b Vh k) ≤
      a.courantFischer b V k := by
  rw [← liuEigenvalueLowerBound_def]
  refine liu_eigenvalue_lower_bound ha_symm hb_symm ha_pos hb_pos hPh
    (mul_nonneg (by norm_num) hh) (fun u huV ↦ ?_) hk hne
  exact (herr u huV).trans (mul_le_mul_of_nonneg_right hCh (Real.sqrt_nonneg _))

end LiuEigenvalueTheorem

section NonconformingWitness

/-- Concrete non-conforming witness (`¬ Vh ≤ V` and `¬ V ≤ Vh`) in `EuclideanSpace ℝ (Fin 3)`
instantiating `liu_eigenvalue_lower_bound` with anisotropic forms `a = diag(20, 32, 18)` and
`b = diag(1, 1, 1)` and sharp projection error constant `C = 5 / 24`. -/
theorem exists_nonconforming_liu_eigenvalue_witness_fin3 :
    ∃ (V Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (a b : BilinForm ℝ (EuclideanSpace ℝ (Fin 3)))
      (Ph : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      ¬ Vh ≤ V ∧ ¬ V ≤ Vh ∧
      (∀ u ∈ V ⊔ Vh, ∀ v ∈ V ⊔ Vh, a u v = a v u) ∧
      (∀ u ∈ V ⊔ Vh, ∀ v ∈ V ⊔ Vh, b u v = b v u) ∧
      a.IsPosDefOn (V ⊔ Vh) ∧ b.IsPosDefOn (V ⊔ Vh) ∧ a.IsRitzProjOn Vh Ph ∧
      (∀ u ∈ V,
        Real.sqrt (b (u - Ph u) (u - Ph u)) ≤
          (5 / 24 : ℝ) * Real.sqrt (a (u - Ph u) (u - Ph u))) ∧
      Module.finrank ℝ Vh = 2 ∧
      ∀ k < 2,
        liuEigenvalueLowerBound (a.courantFischer b Vh k) (5 / 24 : ℝ) ≤
          a.courantFischer b V k := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let g₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3, 4]
  let fV : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e₀, e₁]
  let fVh : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e₀, g₁]
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (Set.range fV)
  let Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (Set.range fVh)
  let a : BilinForm ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.mk₂ ℝ (fun x y ↦ 20 * (x 0 * y 0) + 32 * (x 1 * y 1) + 18 * (x 2 * y 2))
      (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  let b : BilinForm ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 0 + x 1 * y 1 + x 2 * y 2)
      (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  let Ph : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun w ↦ w 0 • e₀ + ((4 * w 1 + 3 * w 2) / 24) • g₁
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [e₀, g₁] <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [e₀, g₁] <;> ring }
  have hnot_Vh_le_V : ¬ Vh ≤ V := fun hle ↦ by
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hle (Submodule.subset_span ⟨1, rfl⟩))
    have h2 : (∑ j, c j • fV j) 2 = g₁ 2 := by rw [hc]; rfl
    simp [Fin.sum_univ_two, fV, e₀, e₁, g₁] at h2
  have hnot_V_le_Vh : ¬ V ≤ Vh := fun hle ↦ by
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hle (Submodule.subset_span ⟨1, rfl⟩))
    have h1 : (∑ j, c j • fVh j) 1 = e₁ 1 := by rw [hc]; rfl
    have h2 : (∑ j, c j • fVh j) 2 = e₁ 2 := by rw [hc]; rfl
    simp [Fin.sum_univ_two, fVh, e₀, e₁, g₁] at h1 h2; linarith
  have ha_symm : ∀ u ∈ V ⊔ Vh, ∀ v ∈ V ⊔ Vh, a u v = a v u := fun u _ v _ ↦ by
    change 20 * (u 0 * v 0) + 32 * (u 1 * v 1) + 18 * (u 2 * v 2) =
      20 * (v 0 * u 0) + 32 * (v 1 * u 1) + 18 * (v 2 * u 2); ring
  have hb_symm : ∀ u ∈ V ⊔ Vh, ∀ v ∈ V ⊔ Vh, b u v = b v u := fun u _ v _ ↦ by
    change u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = v 0 * u 0 + v 1 * u 1 + v 2 * u 2; ring
  have hb_pos : b.IsPosDefOn (V ⊔ Vh) := by
    rw [LinearMap.BilinForm.isPosDefOn_iff]; intro x _ hxne
    change 0 < x 0 * x 0 + x 1 * x 1 + x 2 * x 2
    by_contra hle; push Not at hle; apply hxne; ext i
    fin_cases i <;> dsimp <;> exact mul_self_eq_zero.mp
      (by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)])
  have ha_pos : a.IsPosDefOn (V ⊔ Vh) := by
    rw [LinearMap.BilinForm.isPosDefOn_iff]; intro x hx hxne
    have hbx := (b.isPosDefOn_iff (V ⊔ Vh)).mp hb_pos x hx hxne
    change 0 < x 0 * x 0 + x 1 * x 1 + x 2 * x 2 at hbx
    change 0 < 20 * (x 0 * x 0) + 32 * (x 1 * x 1) + 18 * (x 2 * x 2)
    nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  have hPh_ritz : a.IsRitzProjOn Vh Ph := by
    rw [LinearMap.BilinForm.isRitzProjOn_iff]
    refine fun v ↦ ⟨Vh.add_mem (Vh.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (Vh.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)), fun w hw ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    simp [Fin.sum_univ_two, fVh, a, Ph, e₀, g₁]; ring
  have herr : ∀ u ∈ V, Real.sqrt (b (u - Ph u) (u - Ph u)) ≤
      (5 / 24 : ℝ) * Real.sqrt (a (u - Ph u) (u - Ph u)) := fun u huV ↦ by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huV
    set v := ∑ i : Fin 2, c i • fV i
    have hv2 : v 2 = 0 := by simp [v, Fin.sum_univ_two, fV, e₀, e₁]
    have hd0 : (v - Ph v) 0 = 0 := by simp [Ph, e₀, g₁]
    have hd1 : (v - Ph v) 1 = v 1 / 2 := by simp [Ph, e₀, g₁, hv2]; ring
    have hd2 : (v - Ph v) 2 = -(2 * v 1 / 3) := by simp [Ph, e₀, g₁, hv2]; ring
    have hb_eq : b (v - Ph v) (v - Ph v) = (5 / 6 * v 1) ^ 2 := by
      change (v - Ph v) 0 * (v - Ph v) 0 + (v - Ph v) 1 * (v - Ph v) 1 +
        (v - Ph v) 2 * (v - Ph v) 2 = (5 / 6 * v 1) ^ 2; rw [hd0, hd1, hd2]; ring
    have ha_eq : a (v - Ph v) (v - Ph v) = (4 * v 1) ^ 2 := by
      change 20 * ((v - Ph v) 0 * (v - Ph v) 0) + 32 * ((v - Ph v) 1 * (v - Ph v) 1) +
        18 * ((v - Ph v) 2 * (v - Ph v) 2) = (4 * v 1) ^ 2; rw [hd0, hd1, hd2]; ring
    rw [hb_eq, ha_eq, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul, abs_mul]
    norm_num; linarith [abs_nonneg (v 1)]
  have hli_V : LinearIndependent ℝ fV := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : (∑ j, c j • fV j) 0 = 0 := by rw [hc]; rfl
    have h1 : (∑ j, c j • fV j) 1 = 0 := by rw [hc]; rfl
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fV, e₀, e₁,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  have hli_Vh : LinearIndependent ℝ fVh := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : (∑ j, c j • fVh j) 0 = 0 := by rw [hc]; rfl
    have h1 : (∑ j, c j • fVh j) 1 = 0 := by rw [hc]; rfl
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fVh, e₀, g₁,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  have hdim_V : Module.finrank ℝ V = 2 := by rw [finrank_span_eq_card hli_V, Fintype.card_fin]
  have hdim_Vh : Module.finrank ℝ Vh = 2 := by rw [finrank_span_eq_card hli_Vh, Fintype.card_fin]
  refine ⟨V, Vh, a, b, Ph, hnot_Vh_le_V, hnot_V_le_Vh, ha_symm, hb_symm, ha_pos, hb_pos,
    hPh_ritz, herr, hdim_Vh, fun k hk ↦ ?_⟩
  have hne_V : (a.courantFischerSet b V k).Nonempty := by
    obtain ⟨W₀, hW₀V, hFinW₀, hDimW₀⟩ :=
      LinearMap.BilinForm.exists_submodule_le_finrank_eq (W' := V) (m := k + 1)
        (by rw [hdim_V]; omega)
    exact ⟨a.subspaceRayleighSup b W₀, W₀, ⟨hW₀V, hFinW₀, hDimW₀⟩, rfl⟩
  exact liu_eigenvalue_lower_bound ha_symm hb_symm ha_pos hb_pos hPh_ritz (by norm_num) herr
    (by rw [hdim_Vh]; exact hk) hne_V

end NonconformingWitness

/-! ### Section 3.3: Range–Adjoint Subspace Operator-Norm Equality -/

section RangeAdjointSubspaceNorm

section HilbertSpace

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- If `range(M*) ≤ V` for a bounded linear operator `M : U →L[ℝ] U` on a real Hilbert space `U`,
then `M` vanishes identically on the orthogonal complement `Vᗮ`. -/
theorem apply_eq_zero_of_mem_orthogonal_of_range_adjoint_le {M : U →L[ℝ] U} {V : Submodule ℝ U}
    (hrange : LinearMap.range (ContinuousLinearMap.adjoint M).toLinearMap ≤ V)
    {u₂ : U} (hu₂ : u₂ ∈ Vᗮ) : M u₂ = 0 := by
  have hinner : ⟪M u₂, M u₂⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal V u₂).mp hu₂ _ (hrange ⟨M u₂, rfl⟩)
  exact inner_self_eq_zero.mp hinner

/-- When `V` admits an orthogonal projection (`[V.HasOrthogonalProjection]`) and `range(M*) ≤ V`,
restricting `M` to `V` preserves its operator norm: `‖M.comp V.subtypeL‖ = ‖M‖`. -/
theorem subspace_opNorm_eq_of_hasOrthogonalProjection {M : U →L[ℝ] U} {V : Submodule ℝ U}
    [V.HasOrthogonalProjection]
    (hrange : LinearMap.range (ContinuousLinearMap.adjoint M).toLinearMap ≤ V) :
    ‖M.comp V.subtypeL‖ = ‖M‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ by
    simpa [Submodule.norm_coe] using M.le_opNorm v.1) ?_
  refine ContinuousLinearMap.opNorm_le_bound M (norm_nonneg _) fun u ↦ ?_
  let u₁ : V := V.orthogonalProjectionOnto u
  have hu₂_mem : u - V.starProjection u ∈ Vᗮ := V.sub_starProjection_mem_orthogonal u
  have hMu₂ : M (u - V.starProjection u) = 0 :=
    apply_eq_zero_of_mem_orthogonal_of_range_adjoint_le hrange hu₂_mem
  have hMu_eq : M u = (M.comp V.subtypeL) u₁ := by
    conv_lhs => rw [(add_sub_cancel (V.starProjection u) u).symm, map_add, hMu₂, add_zero]
    rfl
  have hnorm_u₁ : ‖u₁‖ ≤ ‖u‖ := by
    have hortho : ⟪V.starProjection u, u - V.starProjection u⟫ = 0 :=
      (Submodule.mem_orthogonal V _).mp hu₂_mem _ (V.starProjection_apply_mem u)
    have hpyth : ‖u‖ ^ 2 = ‖V.starProjection u‖ ^ 2 + ‖u - V.starProjection u‖ ^ 2 := by
      conv_lhs => rw [(add_sub_cancel (V.starProjection u) u).symm]
      rw [norm_add_sq_real, hortho, mul_zero, add_zero]
    have hsq_le : ‖u₁‖ * ‖u₁‖ ≤ ‖u‖ * ‖u‖ := by
      change ‖V.starProjection u‖ * ‖V.starProjection u‖ ≤ ‖u‖ * ‖u‖
      rw [← sq, ← sq, hpyth]; linarith [sq_nonneg ‖u - V.starProjection u‖]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u) hsq_le
  rw [hMu_eq]
  exact ((M.comp V.subtypeL).le_opNorm u₁).trans
    (mul_le_mul_of_nonneg_left hnorm_u₁ (norm_nonneg _))

/-- **Range–Adjoint Subspace Operator-Norm Equality** on an arbitrary real Hilbert space `U`: if
`range(M*) ≤ V`, then restricting `M` to `V.topologicalClosure` preserves its operator norm,
`‖M.comp V.topologicalClosure.subtypeL‖ = ‖M‖`. -/
theorem subspace_opNorm_eq_of_range_adjoint_le {M : U →L[ℝ] U} {V : Submodule ℝ U}
    (hrange : LinearMap.range (ContinuousLinearMap.adjoint M).toLinearMap ≤ V) :
    ‖M.comp V.topologicalClosure.subtypeL‖ = ‖M‖ := by
  have : CompleteSpace V.topologicalClosure :=
    (Submodule.isClosed_topologicalClosure V).completeSpace_coe
  exact subspace_opNorm_eq_of_hasOrthogonalProjection
    (hrange.trans (Submodule.le_topologicalClosure V))

end HilbertSpace

section FiniteDimensionalSubspaceNorm

private lemma inv_norm_smul_mem_sphere {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {x : U} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : U) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- On a finite-dimensional real inner product space `U`, if `range(M*) ≤ V`, then
`‖M.comp V.subtypeL‖ = ‖M‖`. -/
theorem subspace_opNorm_eq_of_finiteDimensional {M : U →L[ℝ] U} {V : Submodule ℝ U}
    (hrange : LinearMap.range (ContinuousLinearMap.adjoint M).toLinearMap ≤ V) :
    ‖M.comp V.subtypeL‖ = ‖M‖ :=
  subspace_opNorm_eq_of_hasOrthogonalProjection hrange

/-- Specialization to `V = LinearMap.range M.toLinearMap` on a finite-dimensional real inner
product space `U`: if `range(M*) ≤ range(M)`, then
`‖M.comp (LinearMap.range M.toLinearMap).subtypeL‖ = ‖M‖`. -/
theorem range_opNorm_eq_of_range_adjoint_le {M : U →L[ℝ] U}
    (hrange : LinearMap.range (ContinuousLinearMap.adjoint M).toLinearMap ≤
      LinearMap.range M.toLinearMap) :
    ‖M.comp (LinearMap.range M.toLinearMap).subtypeL‖ = ‖M‖ :=
  subspace_opNorm_eq_of_finiteDimensional hrange

/-- **Rayleigh-Quotient Maximum Form of the Range–Adjoint Subspace Norm Equality**: on a
finite-dimensional real inner product space `U`, if `M ≠ 0` and `range(M*) ≤ range(M)`, then with
`V = LinearMap.range M.toLinearMap`, both `{‖M v‖ / ‖v‖ | v ∈ V, v ≠ 0}` and
`{‖M v‖ / ‖v‖ | v : U, v ≠ 0}` attain their greatest element at `‖M‖`, and their suprema coincide.
-/
theorem subspace_rayleigh_sSup_eq_of_range_adjoint_le {M : U →L[ℝ] U}
    (hrange : LinearMap.range (ContinuousLinearMap.adjoint M).toLinearMap ≤
      LinearMap.range M.toLinearMap)
    (hM : M ≠ 0) :
    IsGreatest {r : ℝ | ∃ v ∈ LinearMap.range M.toLinearMap, v ≠ 0 ∧ r = ‖M v‖ / ‖v‖} ‖M‖ ∧
      IsGreatest {r : ℝ | ∃ v : U, v ≠ 0 ∧ r = ‖M v‖ / ‖v‖} ‖M‖ ∧
      sSup {r : ℝ | ∃ v ∈ LinearMap.range M.toLinearMap, v ≠ 0 ∧ r = ‖M v‖ / ‖v‖} =
        sSup {r : ℝ | ∃ v : U, v ≠ 0 ∧ r = ‖M v‖ / ‖v‖} ∧
      sSup {r : ℝ | ∃ v ∈ LinearMap.range M.toLinearMap, v ≠ 0 ∧ r = ‖M v‖ / ‖v‖} = ‖M‖ := by
  let V : Submodule ℝ U := LinearMap.range M.toLinearMap
  have hM_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM
  obtain ⟨x_nz, hx_nz⟩ : ∃ x : U, x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hM (ContinuousLinearMap.ext fun x ↦ by rw [hall x, map_zero, zero_apply])
  obtain ⟨u₀, hu₀S, hu₀_max⟩ := (isCompact_sphere (0 : U) 1).exists_isMaxOn
    ⟨‖x_nz‖⁻¹ • x_nz, inv_norm_smul_mem_sphere hx_nz⟩
    (continuous_norm.comp M.continuous).continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀S
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hMu₀_eq : ‖M u₀‖ = ‖M‖ := by
    refine le_antisymm (by simpa [hu₀_norm] using M.le_opNorm u₀) ?_
    refine ContinuousLinearMap.opNorm_le_bound M (norm_nonneg (M u₀)) fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hle : ‖M (‖x‖⁻¹ • x)‖ ≤ ‖M u₀‖ := hu₀_max (inv_norm_smul_mem_sphere hx0)
      rwa [map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)), inv_mul_le_iff₀ (norm_pos_iff.mpr hx0),
        mul_comm] at hle
  have hGreatU : IsGreatest {r : ℝ | ∃ v : U, v ≠ 0 ∧ r = ‖M v‖ / ‖v‖} ‖M‖ :=
    ⟨⟨u₀, hu₀_ne, by rw [hMu₀_eq, hu₀_norm, div_one]⟩, fun _ ⟨v, hv_ne, hr⟩ ↦
      hr ▸ (div_le_iff₀ (norm_pos_iff.mpr hv_ne)).mpr (M.le_opNorm v)⟩
  let u₁ : U := V.starProjection u₀
  have hu₁V : u₁ ∈ V := V.starProjection_apply_mem u₀
  have hu₂_mem : u₀ - u₁ ∈ Vᗮ := V.sub_starProjection_mem_orthogonal u₀
  have hMu₂ : M (u₀ - u₁) = 0 :=
    apply_eq_zero_of_mem_orthogonal_of_range_adjoint_le hrange hu₂_mem
  have hMu₁_eq : M u₁ = M u₀ := by
    conv_rhs => rw [(add_sub_cancel u₁ u₀).symm, map_add, hMu₂, add_zero]
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by
    have h0' : ‖M u₁‖ = 0 := by simp [h0]
    rw [hMu₁_eq, hMu₀_eq] at h0'; linarith
  have hu₁_norm_le : ‖u₁‖ ≤ 1 := by
    have hortho : ⟪u₁, u₀ - u₁⟫ = 0 := (Submodule.mem_orthogonal V _).mp hu₂_mem u₁ hu₁V
    have hpyth : ‖u₀‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₀ - u₁‖ ^ 2 := by
      conv_lhs => rw [(add_sub_cancel u₁ u₀).symm]
      rw [norm_add_sq_real, hortho, mul_zero, add_zero]
    rw [hu₀_norm, one_pow] at hpyth
    exact nonneg_le_nonneg_of_sq_le_sq zero_le_one
      (by rw [← sq, ← sq]; linarith [sq_nonneg ‖u₀ - u₁‖])
  have hquot_u₁ : ‖M u₁‖ / ‖u₁‖ = ‖M‖ := by
    refine le_antisymm ((div_le_iff₀ (norm_pos_iff.mpr hu₁_ne)).mpr (M.le_opNorm u₁)) ?_
    rw [hMu₁_eq, hMu₀_eq, le_div_iff₀ (norm_pos_iff.mpr hu₁_ne)]
    exact mul_le_of_le_one_right hM_pos.le hu₁_norm_le
  have hGreatV : IsGreatest {r : ℝ | ∃ v ∈ V, v ≠ 0 ∧ r = ‖M v‖ / ‖v‖} ‖M‖ :=
    ⟨⟨u₁, hu₁V, hu₁_ne, hquot_u₁.symm⟩, fun _ ⟨v, _, hv_ne, hr⟩ ↦
      hr ▸ (div_le_iff₀ (norm_pos_iff.mpr hv_ne)).mpr (M.le_opNorm v)⟩
  exact ⟨hGreatV, hGreatU, by rw [hGreatV.csSup_eq, hGreatU.csSup_eq], hGreatV.csSup_eq⟩

end FiniteDimensionalSubspaceNorm

section SharpnessCounterexample

/-- Sharpness counterexample when the adjoint-range hypothesis `range(M*) ≤ V` is omitted: on
`EuclideanSpace ℝ (Fin 2)`, the oblique projection `M(x₀, x₁) = (x₀ + x₁, 0)` onto
`V = LinearMap.range M.toLinearMap` acts as the identity on `V` (`‖M.comp V.subtypeL‖ = 1`),
violates `range(M*) ≤ V`, and satisfies `‖M.comp V.subtypeL‖ < ‖M‖`. -/
theorem exists_subspace_opNorm_lt_without_adjoint_cond :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      ¬ (LinearMap.range (ContinuousLinearMap.adjoint M).toLinearMap ≤
        LinearMap.range M.toLinearMap) ∧
      0 < ‖M.comp (LinearMap.range M.toLinearMap).subtypeL‖ ∧
      ‖M.comp (LinearMap.range M.toLinearMap).subtypeL‖ < ‖M‖ := by
  let Mlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp; ring }
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Mlin.toContinuousLinearMap
  refine ⟨M, ?_⟩
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.range M.toLinearMap
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀V : e₀ ∈ V := ⟨e₀, by ext i; fin_cases i <;> simp [M, Mlin, e₀]⟩
  have hV_coord : ∀ v ∈ V, v 1 = 0 := by rintro v ⟨x, rfl⟩; simp [M, Mlin]
  have hnot_adj : ¬ (LinearMap.range (ContinuousLinearMap.adjoint M).toLinearMap ≤ V) := by
    intro hle
    have hadj_mem : (ContinuousLinearMap.adjoint M) e₀ ∈ V := hle ⟨e₀, rfl⟩
    have hadj_1 : ((ContinuousLinearMap.adjoint M) e₀) 1 = 1 := by
      have hinner := ContinuousLinearMap.adjoint_inner_left M e₁ e₀
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hinner
      simp [M, Mlin, e₀, e₁] at hinner; linarith
    linarith [hV_coord _ hadj_mem]
  have hMv_eq : ∀ v : V, (M.comp V.subtypeL) v = v.1 := fun v ↦ by
    have hv1 : v.1 1 = 0 := hV_coord v.1 v.2
    ext i; fin_cases i <;> simp [M, Mlin, hv1]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, e₀]
  have hopV_eq : ‖M.comp V.subtypeL‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [hMv_eq, one_mul, Submodule.norm_coe]) ?_
    have hle := (M.comp V.subtypeL).le_opNorm ⟨e₀, he₀V⟩
    rw [hMv_eq] at hle; change ‖e₀‖ ≤ ‖M.comp V.subtypeL‖ * ‖e₀‖ at hle
    rwa [he₀_norm, mul_one] at hle
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hw_norm : ‖w‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, w]; norm_num
  have hMw_norm : ‖M w‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, M, Mlin, w]; norm_num
  have hop_gt : 1 < ‖M‖ := by
    have hle := M.le_opNorm w; rw [hMw_norm, hw_norm] at hle
    have hsqrt_lt : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [norm_nonneg M, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact ⟨hnot_adj, by linarith, by linarith⟩

end SharpnessCounterexample

end RangeAdjointSubspaceNorm

/-! ### Section 3.3: Generalized Matrix Eigenvalue Characterization of `‖M‖` -/

section GeneralizedMatrixEigenvalue

section BasisGramMatrix

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {m : ℕ}

/-- The Gram (inner-product stiffness) matrix `A_{ij} = ⟪b i, b j⟫` associated with a basis
`b : Module.Basis (Fin m) ℝ U` of a real inner product space `U`. -/
noncomputable def basisGramMatrix (b : Module.Basis (Fin m) ℝ U) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪b i, b j⟫

/-- Definitional unfolding of `basisGramMatrix`. -/
theorem basisGramMatrix_def (b : Module.Basis (Fin m) ℝ U) :
    basisGramMatrix b = Matrix.of fun i j ↦ ⟪b i, b j⟫ := by
  unfold basisGramMatrix; rfl

@[simp, grind =]
theorem basisGramMatrix_apply (b : Module.Basis (Fin m) ℝ U) (i j : Fin m) :
    basisGramMatrix b i j = ⟪b i, b j⟫ := by
  unfold basisGramMatrix; rfl

/-- Agreement between `basisGramMatrix b` and `Matrix.gramMass LinearMap.id b`. -/
theorem basisGramMatrix_eq_gramMass (b : Module.Basis (Fin m) ℝ U) :
    basisGramMatrix b = Matrix.gramMass LinearMap.id b := by
  ext i j; simp [real_inner_comm]

/-- Symmetric positive definiteness of the basis Gram/stiffness matrix `A_{ij} = ⟪b i, b j⟫`. -/
theorem posDef_basisGramMatrix (b : Module.Basis (Fin m) ℝ U) :
    Matrix.PosDef (basisGramMatrix b) := by
  rw [basisGramMatrix_eq_gramMass]
  exact Matrix.posDef_gramMass b.linearIndependent fun x y hxy ↦ Subtype.ext (by simpa using hxy)

private lemma inner_eq_dotProduct_basisGramMatrix (b : Module.Basis (Fin m) ℝ U) (u v : U) :
    ⟪u, v⟫ = dotProduct (b.repr u) ((basisGramMatrix b).mulVec (b.repr v)) := by
  rw [basisGramMatrix_eq_gramMass, Matrix.dotProduct_mulVec_gramMass]
  simp only [LinearMap.id_coe, id_eq, Module.Basis.sum_repr, real_inner_comm]

/-- Quadratic-form norm identity for basis coordinates: for every `u : U`,
`‖u‖ ^ 2 = (b.repr u) ⬝ᵥ (A *ᵥ (b.repr u))`. -/
theorem norm_basisRepr_sq_eq_quadForm (b : Module.Basis (Fin m) ℝ U) (u : U) :
    ‖u‖ ^ 2 = dotProduct (b.repr u) ((basisGramMatrix b).mulVec (b.repr u)) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_basisGramMatrix]

/-- Operator-image quadratic-form identity: for `M : U →L[ℝ] U` and
`Mmat = LinearMap.toMatrix b b M.toLinearMap`,
`‖M u‖ ^ 2 = (b.repr u) ⬝ᵥ ((Mmatᵀ * A * Mmat) *ᵥ (b.repr u))`. -/
theorem norm_map_sq_eq_quadForm (b : Module.Basis (Fin m) ℝ U) (M : U →L[ℝ] U) (u : U) :
    ‖M u‖ ^ 2 = dotProduct (b.repr u)
      (((LinearMap.toMatrix b b M.toLinearMap).transpose * basisGramMatrix b *
        LinearMap.toMatrix b b M.toLinearMap).mulVec (b.repr u)) := by
  rw [norm_basisRepr_sq_eq_quadForm b (M u),
    show ⇑(b.repr (M u)) = (LinearMap.toMatrix b b M.toLinearMap).mulVec (b.repr u) from
      (LinearMap.toMatrix_mulVec_repr b b M.toLinearMap u).symm]
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private lemma genEigenvalue_iff_adjoint_comp_eq_smul [CompleteSpace U]
    (b : Module.Basis (Fin m) ℝ U) (M : U →L[ℝ] U) (u : U) (lam : ℝ) :
    let A := basisGramMatrix b
    let Mmat := LinearMap.toMatrix b b M.toLinearMap
    (Mmat.transpose * A * Mmat).mulVec (b.repr u) = lam • (A.mulVec (b.repr u)) ↔
      (ContinuousLinearMap.adjoint M) (M u) = lam • u := by
  intro A Mmat
  have hquad : ∀ v : U,
      dotProduct (b.repr v) ((Mmat.transpose * A * Mmat).mulVec (b.repr u)) =
        ⟪v, (ContinuousLinearMap.adjoint M) (M u)⟫ := fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_eq_dotProduct_basisGramMatrix b (M v) (M u),
      show ⇑(b.repr (M v)) = Mmat.mulVec (b.repr v) from
        (LinearMap.toMatrix_mulVec_repr b b M.toLinearMap v).symm,
      show ⇑(b.repr (M u)) = Mmat.mulVec (b.repr u) from
        (LinearMap.toMatrix_mulVec_repr b b M.toLinearMap u).symm]
    conv_lhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have hrhs : ∀ v : U,
      dotProduct (b.repr v) (lam • (A.mulVec (b.repr u))) = ⟪v, lam • u⟫ := fun v ↦ by
    rw [dotProduct_smul, smul_eq_mul, real_inner_smul_right,
      inner_eq_dotProduct_basisGramMatrix b v u]
  refine ⟨fun hmat ↦ ext_inner_left ℝ fun v ↦ by rw [← hquad v, hmat, hrhs v], fun hop ↦ ?_⟩
  ext i
  have hi_lhs := hquad (b i)
  have hi_rhs := hrhs (b i)
  have hrepr_bi : ⇑(b.repr (b i)) = Pi.single i 1 := by
    ext j; simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [hrepr_bi] at hi_lhs hi_rhs
  simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hi_lhs hi_rhs
  rw [hi_lhs, hop, ← hi_rhs]

/-- Attainment of the largest generalized eigenvalue of `(Mmatᵀ * A * Mmat) *ᵥ x = lam • (A *ᵥ x)`
at `‖M‖ ^ 2` whenever `0 < m`. -/
theorem isGreatest_genEigenvalue_opNorm_sq (b : Module.Basis (Fin m) ℝ U) (M : U →L[ℝ] U)
    (hm : 0 < m) :
    IsGreatest
      {lam : ℝ | ∃ x : Fin m → ℝ, x ≠ 0 ∧
        ((LinearMap.toMatrix b b M.toLinearMap).transpose * basisGramMatrix b *
          LinearMap.toMatrix b b M.toLinearMap).mulVec x =
          lam • ((basisGramMatrix b).mulVec x)}
      (‖M‖ ^ 2) := by
  have : FiniteDimensional ℝ U := Module.Finite.equiv b.equivFun.symm
  let A := basisGramMatrix b
  let Mmat := LinearMap.toMatrix b b M.toLinearMap
  have hnU : Module.finrank ℝ U = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let L : U →ₗ[ℝ] U := ((ContinuousLinearMap.adjoint M).comp M).toLinearMap
  have hL_sym : L.IsSymmetric := fun u v ↦ by
    change ⟪(ContinuousLinearMap.adjoint M) (M u), v⟫ =
      ⟪u, (ContinuousLinearMap.adjoint M) (M v)⟫
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  let f : OrthonormalBasis (Fin m) ℝ U := hL_sym.eigenvectorBasis hnU
  let ν : Fin m → ℝ := hL_sym.eigenvalues hnU
  let i₀ : Fin m := ⟨0, hm⟩
  have hν₀_nonneg : 0 ≤ ν i₀ := by
    have h := ContinuousLinearMap.adjoint_inner_right M (f i₀) (M (f i₀))
    have hLf : L (f i₀) = ν i₀ • f i₀ := hL_sym.apply_eigenvectorBasis hnU i₀
    change ⟪f i₀, L (f i₀)⟫ = ⟪M (f i₀), M (f i₀)⟫ at h
    rw [hLf, real_inner_smul_right, real_inner_self_eq_norm_sq, f.orthonormal.1 i₀, one_pow,
      mul_one, real_inner_self_eq_norm_sq] at h
    linarith [sq_nonneg ‖M (f i₀)‖]
  have hop_sq : ‖M‖ ^ 2 = ν i₀ := by
    have hnorm_eq : ‖M‖ = Real.sqrt (ν i₀) := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound M (Real.sqrt_nonneg _) fun u ↦ ?_
        have hMu_sq : ‖M u‖ ^ 2 ≤ ν i₀ * ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
          change ⟪u, L u⟫ ≤ ν i₀ * ‖u‖ ^ 2
          rw [← f.repr.inner_map_map, PiLp.inner_apply, ← f.repr.norm_map u,
            EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hL_sym.eigenvectorBasis_apply_self_apply hnU u i]; dsimp only [f, ν]
          simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id_eq]
          have hle : ν i ≤ ν i₀ := hL_sym.eigenvalues_antitone hnU (Nat.zero_le i.1)
          nlinarith [sq_nonneg (f.repr u i)]
        have hrhs_sq : ‖M u‖ * ‖M u‖ ≤ (Real.sqrt (ν i₀) * ‖u‖) * (Real.sqrt (ν i₀) * ‖u‖) := by
          rw [← sq, ← sq, mul_pow, Real.sq_sqrt hν₀_nonneg]; exact hMu_sq
        exact nonneg_le_nonneg_of_sq_le_sq
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)) hrhs_sq
      · have hfi₀_norm : ‖f i₀‖ = 1 := f.orthonormal.1 i₀
        have hMfi₀_sq : ‖M (f i₀)‖ ^ 2 = ν i₀ := by
          rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
          change ⟪f i₀, L (f i₀)⟫ = ν i₀
          rw [hL_sym.apply_eigenvectorBasis hnU i₀, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hfi₀_norm, one_pow, mul_one]; rfl
        have hle := M.le_opNorm (f i₀)
        rwa [← Real.sqrt_sq (norm_nonneg (M (f i₀))), hMfi₀_sq, hfi₀_norm, mul_one] at hle
    rw [hnorm_eq, Real.sq_sqrt hν₀_nonneg]
  rw [hop_sq]
  refine ⟨⟨⇑(b.repr (f i₀)), fun h0 ↦ ?_,
    (genEigenvalue_iff_adjoint_comp_eq_smul b M (f i₀) (ν i₀)).mpr
      (hL_sym.apply_eigenvectorBasis hnU i₀)⟩, ?_⟩
  · have hf0 : f i₀ = 0 := b.equivFun.injective (by simpa [Module.Basis.equivFun_apply] using h0)
    have hn1 := f.orthonormal.1 i₀; rw [hf0, norm_zero] at hn1; norm_num at hn1
  · rintro lam ⟨x, hx_ne, hmat⟩
    let u : U := b.equivFun.symm x
    have hrepr_u : ⇑(b.repr u) = x := b.equivFun.apply_symm_apply x
    have hu_ne : u ≠ 0 := fun h0 ↦ hx_ne (by rw [← hrepr_u, h0, map_zero]; rfl)
    have hLu : (ContinuousLinearMap.adjoint M) (M u) = lam • u :=
      (genEigenvalue_iff_adjoint_comp_eq_smul b M u lam).mp (by rwa [hrepr_u])
    have hMu_sq_le : ‖M u‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖u‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm u) 2
    have hMu_sq_eq : ‖M u‖ ^ 2 = lam * ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, hLu,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hMu_sq_eq, hop_sq] at hMu_sq_le
    exact le_of_mul_le_mul_right hMu_sq_le (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))

/-- **Generalized Matrix Eigenvalue Characterization of `‖M‖`**: for any basis
`b : Module.Basis (Fin m) ℝ U` (`0 < m`) of a real inner product space `U`, Gram/stiffness matrix
`A = basisGramMatrix b` (`A_{ij} = ⟪b i, b j⟫`), and `M : U →L[ℝ] U` with matrix
`Mmat = LinearMap.toMatrix b b M.toLinearMap`,
`‖M‖ = √(sSup {lam : ℝ | ∃ x : Fin m → ℝ, x ≠ 0 ∧ (Mmatᵀ * A * Mmat) *ᵥ x = lam • (A *ᵥ x)})`. -/
theorem opNorm_eq_sqrt_sSup_genEigenvalue (b : Module.Basis (Fin m) ℝ U) (M : U →L[ℝ] U)
    (hm : 0 < m) :
    ‖M‖ = Real.sqrt
      (sSup {lam : ℝ | ∃ x : Fin m → ℝ, x ≠ 0 ∧
        ((LinearMap.toMatrix b b M.toLinearMap).transpose * basisGramMatrix b *
          LinearMap.toMatrix b b M.toLinearMap).mulVec x =
          lam • ((basisGramMatrix b).mulVec x)}) := by
  rw [(isGreatest_genEigenvalue_opNorm_sq b M hm).csSup_eq, Real.sqrt_sq (norm_nonneg M)]

end BasisGramMatrix

section NonOrthonormalBasisWitness

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` with a non-orthonormal basis
`b 0 = (1, 0)`, `b 1 = (1, 1)` (whose Gram/stiffness matrix `A` has off-diagonal entry `1`, hence
`A ≠ 1`) instantiating `posDef_basisGramMatrix` and `opNorm_eq_sqrt_sSup_genEigenvalue` on
`M(x₀, x₁) = (2 x₀, 3 x₁)` with `‖M‖ = 3`. -/
theorem exists_nonorthonormal_genEigenvalue_witness_fin2 :
    ∃ (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      basisGramMatrix b ≠ 1 ∧ Matrix.PosDef (basisGramMatrix b) ∧ ‖M‖ = 3 ∧
      Real.sqrt
        (sSup {lam : ℝ | ∃ x : Fin 2 → ℝ, x ≠ 0 ∧
          ((LinearMap.toMatrix b b M.toLinearMap).transpose * basisGramMatrix b *
            LinearMap.toMatrix b b M.toLinearMap).mulVec x =
            lam • ((basisGramMatrix b).mulVec x)}) = 3 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : (∑ j, c j • v j) 0 = 0 := by rw [hc]; rfl
    have h1 : (∑ j, c j • v j) 1 = 0 := by rw [hc]; rfl
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hb_apply : ∀ i, b i = v i := fun i ↦ by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  let Mlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![2 * x 0, 3 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Mlin.toContinuousLinearMap
  have hA_ne_one : basisGramMatrix b ≠ 1 := fun h1 ↦ by
    have h01 := congrFun (congrFun h1 0) 1
    simp [basisGramMatrix_apply, hb_apply, v, PiLp.inner_apply, Fin.sum_univ_two] at h01
  have hopM : ‖M‖ = 3 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound M (by norm_num) fun x ↦ ?_
      have hsq : ‖M x‖ * ‖M x‖ ≤ (3 * ‖x‖) * (3 * ‖x‖) := by
        rw [← sq, ← sq, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp only [Fin.sum_univ_two, M, Mlin, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (by norm_num) (norm_nonneg x)) hsq
    · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, e₁]
      have hMe₁_norm : ‖M e₁‖ = 3 := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, M, Mlin, e₁]
      have hle := M.le_opNorm e₁; rwa [hMe₁_norm, he₁_norm, mul_one] at hle
  have hgen := opNorm_eq_sqrt_sSup_genEigenvalue b M (by omega)
  exact ⟨b, M, hA_ne_one, posDef_basisGramMatrix b, hopM, by linarith⟩

end NonOrthonormalBasisWitness

end GeneralizedMatrixEigenvalue

end Papers.arxiv_2101_03727

end
