module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candan Güdücü, Jörg Liesen, Volker
   Mehrmann, Daniel B. Szyld, "On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
   Arising from Dissipative Hamiltonian DAEs", arXiv:2111.05616,
   https://arxiv.org/abs/2111.05616, DOI: https://doi.org/10.1137/21m1458594. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2111_05616.WidlundSolver

import Papers.arxiv_2111_05616.Defs

/-!
# Rapoport's Minimal-Residual Method, Lanczos Least Squares, and `H⁻¹`-Optimality

Formalizes Section 5.2 (lines 751--805) and the Rapoport rows of Table 1 (lines 880 and 885)
of Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B. Szyld, *On Non-Hermitian Positive
(Semi)Definite Linear Algebraic Systems Arising from Dissipative Hamiltonian DAEs*
(`arXiv:2111.05616v3`), proved completely under standard Lean axioms:

1. **Rapoport's minimal-residual method (`rapoportIterate`, `rapoportMetric`)**:
   Krylov membership $x_k^R \in \mathcal{K}_k(K, \hat{b})$, Petrov--Galerkin orthogonality
   $b - (H + S) x_k^R \perp (I + K)\mathcal{K}_k(K, \hat{b}) = H^{-1}(H + S)\mathcal{K}_k(K,
   \hat{b})$, and uniqueness.
2. **Three-term Lanczos least squares and normal equations**:
   For any $H$-orthonormal Lanczos decomposition `hL`, unique least-squares solution
   $y_k \in \mathbb{K}^k$ of $\min_y \|\|\hat{b}\|_H e_1 - \tilde{T}_{k+1,k} y\|_2$, normal
   equations $\tilde{T}_{k+1,k}^* \tilde{T}_{k+1,k} y_k = \|\hat{b}\|_H \tilde{T}_{k+1,k}^* e_1$
   with $x_k^R = V_k y_k$.
3. **$B$-orthogonality, optimality chain (5.5), and finite termination**:
   $B$-orthogonality $x_* - x_k^R \perp_B \mathcal{K}_k(K, \hat{b})$ and $B$-energy minimization
   for $B = (I + K)^* H (I + K) > 0$, $H^{-1}$-residual minimization, the nine-step equality
   chain (5.5), and finite termination at Krylov breakdown or step $|I|$.

## Main declarations

- **Iterates, metric, and Petrov--Galerkin theory**: `rapoportIterate`, `rapoportIterate_def`,
  `rapoportIterate_zero`, `rapoportIterate_zero_rhs`, `rapoportMetric`, `rapoportMetric_def`,
  `rapoportMetric_zero_right`, `rapoportMetric_one_left`, `isHermitian_rapoportMetric`,
  `posDef_rapoportMetric`, `rapoportIterate_mem_krylovSubspace`, `rapoportIterate_orthog`,
  `rapoportIterate_orthog_inv_mul_add`, `eq_rapoportIterate_iff`,
  `existsUnique_rapoportIterate_orthog`.
- **Lanczos least squares**: `IsHLanczosDecomp.existsUnique_isLeastSquaresSol_rapoportIterate`,
  `IsHLanczosDecomp.rapoportIterate_eq`.
- **$B$-optimality, (5.5), and termination**: `weightedInner_rapoportMetric_orthog`,
  `isLeast_rapoportMetric_energyNorm`, `isLeast_inv_energyNorm_rapoportIterate`,
  `isLeast_residualPolySet_rapoportIterate`, `rapoportIterate_optimality_chain`,
  `rapoportIterate_eq_of_krylovBreakdownIdx_le`, `rapoportIterate_eq_of_card_le`.

## Source correspondence

- `glms.tex`:
  - Section 5.2, lines 751--805 (equation (5.4), Lanczos least-squares and normal-equations
    reduction, $B$-orthogonality, and equation (5.5)).
  - Table 1, lines 880 and 885 (Rapoport characterization and $H^{-1}$-residual minimization).

## Formalization Notes

None.
-/

public section

open Matrix Polynomial
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_05616

section RapoportMethod
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma inv_toEuclideanLin_cancel {M : Matrix I I 𝕜} (hM : IsUnit M)
    (v : EuclideanSpace 𝕜 I) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧
      M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hd : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul M hd, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv M hd, toLpLin_one, LinearMap.id_apply]⟩

private lemma isUnit_cfcSqrt_of_posDef {H : Matrix I I 𝕜} (hH : H.PosDef) :
    IsUnit (CFC.sqrt H) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hH.posSemidef.det_sqrt,
    RCLike.sqrt_of_nonneg hH.posSemidef.det_nonneg]
  exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp hH.det_pos).1).ne'

private lemma krylovResidual_eq_image_residualPolySet (M : Matrix I I 𝕜)
    (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    {r : EuclideanSpace 𝕜 I | ∃ z ∈ Module.End.krylovSubspace M.toEuclideanLin v k,
      r = v - M.toEuclideanLin z} =
      (fun p : 𝕜[X] ↦ (aeval M.toEuclideanLin p) v) '' Polynomial.residualPolySet 𝕜 k := by
  let fM : Module.End 𝕜 (EuclideanSpace 𝕜 I) := M.toEuclideanLin
  have hexp : ∀ q : 𝕜[X], (aeval fM (1 - X * q)) v = v - fM ((aeval fM q) v) := fun q ↦ by
    rw [show aeval fM (1 - X * q) = 1 - fM * aeval fM q by rw [map_sub, map_one, map_mul, aeval_X],
      LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, Polynomial.mem_residualPolySet_iff_exists_degreeLT]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨q, hq, rfl⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hz
    exact ⟨1 - X * q, ⟨q, hq, rfl⟩, hexp q⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨(aeval fM q) v, Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨q, hq, rfl⟩,
      hexp q⟩

private lemma aeval_inv_mul_mul_inv (H A : Matrix I I 𝕜) (p : 𝕜[X]) :
    aeval (H⁻¹ * A) p * H⁻¹ = H⁻¹ * aeval (A * H⁻¹) p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, ih₁, ih₂]
  | monomial n c =>
    have hpow : ∀ m : ℕ, (H⁻¹ * A) ^ m * H⁻¹ = H⁻¹ * (A * H⁻¹) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        calc (H⁻¹ * A) ^ (m + 1) * H⁻¹
            = ((H⁻¹ * A) ^ m * H⁻¹) * (A * H⁻¹) := by
              rw [pow_succ]; simp only [Matrix.mul_assoc]
          _ = H⁻¹ * (A * H⁻¹) ^ (m + 1) := by rw [ihm, Matrix.mul_assoc, ← pow_succ]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, hpow n]

private lemma aeval_inv_mul_add_precondRhs_eq (H S : Matrix I I 𝕜)
    (b : EuclideanSpace 𝕜 I) (p : 𝕜[X]) :
    (aeval (H⁻¹ * (H + S)).toEuclideanLin p) (precondRhs H b) =
      H⁻¹.toEuclideanLin ((aeval ((H + S) * H⁻¹).toEuclideanLin p) b) := by
  rw [Matrix.aeval_toEuclideanLin_eq, Matrix.aeval_toEuclideanLin_eq, precondRhs_def]
  simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
    congr_arg (fun M : Matrix I I 𝕜 ↦ M.toEuclideanLin b) (aeval_inv_mul_mul_inv H (H + S) p)

private lemma aeval_one_add_precondSkew_precondRhs_eq {H : Matrix I I 𝕜} (hH : IsUnit H)
    (S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) (p : 𝕜[X]) :
    (aeval (1 + precondSkew H S).toEuclideanLin p) (precondRhs H b) =
      H⁻¹.toEuclideanLin ((aeval ((H + S) * H⁻¹).toEuclideanLin p) b) := by
  rw [← inv_mul_add_eq_one_add_precondSkew hH S, aeval_inv_mul_add_precondRhs_eq]

private lemma energyNorm_inv_eq_energyNorm_toEuclideanLin {H : Matrix I I 𝕜}
    (hH_herm : H.IsHermitian) (hH_unit : IsUnit H) (v : EuclideanSpace 𝕜 I) :
    H⁻¹.energyNorm v = H.energyNorm (H⁻¹.toEuclideanLin v) := by
  have hHinv_herm : H⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_nonsing_inv, hH_herm.eq]
  have hinter : ⟪H⁻¹.toEuclideanLin v, H.toEuclideanLin (H⁻¹.toEuclideanLin v)⟫_𝕜 =
      ⟪v, H⁻¹.toEuclideanLin v⟫_𝕜 := by
    rw [(inv_toEuclideanLin_cancel hH_unit v).2, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint, hHinv_herm.eq]
  rw [Matrix.energyNorm_def, Matrix.energyNorm_def, hinter]

/-- The $k$-th Rapoport minimal-residual iterate $x_k^R \in \mathcal{K}_k(K, \hat{b})$ for
$(H + S) x = b$, defined as the $H$-weighted GMRES iterate on $(I + K) x = \hat{b}$ from
$x_0 = 0$. -/
noncomputable def rapoportIterate (H S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    EuclideanSpace 𝕜 I :=
  H.weightedGmresIterate (1 + precondSkew H S) (precondRhs H b) 0 k

/-- Definitional formula for `rapoportIterate`. -/
theorem rapoportIterate_def (H S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    rapoportIterate H S b k =
      H.weightedGmresIterate (1 + precondSkew H S) (precondRhs H b) 0 k := by rfl

/-- At step `k = 0`, `rapoportIterate H S b 0 = 0`. -/
@[simp, grind =] theorem rapoportIterate_zero (H S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) :
    rapoportIterate H S b 0 = 0 := by
  simp [rapoportIterate_def]

/-- For zero right-hand side `b = 0`, `rapoportIterate H S 0 k = 0`. -/
@[simp, grind =] theorem rapoportIterate_zero_rhs (H S : Matrix I I 𝕜) (k : ℕ) :
    rapoportIterate H S 0 k = 0 := by
  simp [rapoportIterate_def, Matrix.weightedGmresIterate_def, Matrix.gmresIterate_def]

/-- The Rapoport error-norm metric matrix $B = (I + K)^* H (I + K)$ ($K = H^{-1} S$). -/
noncomputable def rapoportMetric (H S : Matrix I I 𝕜) : Matrix I I 𝕜 :=
  (1 + precondSkew H S)ᴴ * H * (1 + precondSkew H S)

/-- Definitional formula for `rapoportMetric`. -/
theorem rapoportMetric_def (H S : Matrix I I 𝕜) :
    rapoportMetric H S = (1 + precondSkew H S)ᴴ * H * (1 + precondSkew H S) := by rfl

/-- At `S = 0`, `rapoportMetric H 0 = H`. -/
@[simp, grind =] theorem rapoportMetric_zero_right (H : Matrix I I 𝕜) :
    rapoportMetric H 0 = H := by
  simp [rapoportMetric_def]

/-- With `H = 1`, `rapoportMetric 1 S = (1 + S)ᴴ * (1 + S)`. -/
@[simp, grind =] theorem rapoportMetric_one_left (S : Matrix I I 𝕜) :
    rapoportMetric 1 S = (1 + S)ᴴ * (1 + S) := by
  simp [rapoportMetric_def]

/-- Hermiticity of `rapoportMetric H S` when `H` is Hermitian. -/
theorem isHermitian_rapoportMetric {H : Matrix I I 𝕜} (hH : H.IsHermitian)
    (S : Matrix I I 𝕜) : (rapoportMetric H S).IsHermitian := by
  rw [Matrix.IsHermitian, rapoportMetric_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

/-- Positive definiteness of $B = (I + K)^* H (I + K)$ when $H > 0$ and $S = -S^*$. -/
theorem posDef_rapoportMetric {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ) :
    (rapoportMetric H S).PosDef := by
  let R := CFC.sqrt H
  have hR_unit : IsUnit R := isUnit_cfcSqrt_of_posDef hH
  have hRh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hRR : Rᴴ * R = H := by rw [hRh.eq, CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  have hgram : rapoportMetric H S =
      (R * (1 + precondSkew H S))ᴴ * (R * (1 + precondSkew H S)) := by
    rw [rapoportMetric_def, ← hRR, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hgram]
  exact Matrix.PosDef.conjTranspose_mul_self _
    (Matrix.mulVec_injective_iff_isUnit.mpr (hR_unit.mul (isUnit_one_add_precondSkew hH hS)))

private lemma weightedInner_precondResidual_eq {H : Matrix I I 𝕜} (hH : IsUnit H)
    (S : Matrix I I 𝕜) (b u z : EuclideanSpace 𝕜 I) :
    H.weightedInner u (precondRhs H b - (1 + precondSkew H S).toEuclideanLin z) =
      ⟪u, b - (H + S).toEuclideanLin z⟫_𝕜 := by
  rw [Matrix.weightedInner_def, map_sub, precondRhs_def, (inv_toEuclideanLin_cancel hH b).2]
  have hmul : H.toEuclideanLin ((1 + precondSkew H S).toEuclideanLin z) =
      (H + S).toEuclideanLin z := by
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
      congr_arg (fun M : Matrix I I 𝕜 ↦ M.toEuclideanLin z) (mul_one_add_precondSkew hH S)
  rw [hmul]

/-- **Krylov membership of Rapoport iterates**: when $H > 0$ and $S = -S^*$,
$x_k^R \in \mathcal{K}_k(K, \hat{b})$. -/
theorem rapoportIterate_mem_krylovSubspace {H S : Matrix I I 𝕜} (hH : H.PosDef)
    (hS : S = -Sᴴ) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    rapoportIterate H S b k ∈
      Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k := by
  rw [← krylovSubspace_one_add_eq, rapoportIterate_def]
  simpa using H.weightedGmresIterate_sub_mem_krylovSubspace hH
    (isUnit_one_add_precondSkew hH hS) (precondRhs H b) 0 k

/-- **Petrov--Galerkin orthogonality of Rapoport iterates**: when $H > 0$ and $S = -S^*$,
$b - (H + S) x_k^R \perp (I + K)\mathcal{K}_k(K, \hat{b})$. -/
theorem rapoportIterate_orthog {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {w : EuclideanSpace 𝕜 I}
    (hw : w ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k).map
      (1 + precondSkew H S).toEuclideanLin) :
    ⟪w, b - (H + S).toEuclideanLin (rapoportIterate H S b k)⟫_𝕜 = 0 := by
  rw [← weightedInner_precondResidual_eq hH.isUnit S b w (rapoportIterate H S b k),
    rapoportIterate_def]
  refine H.isWeightedOrthogonal_residual_weightedGmresIterate hH
    (isUnit_one_add_precondSkew hH hS) (precondRhs H b) 0 k ?_
  rwa [map_zero, sub_zero, krylovSubspace_one_add_eq]

/-- **Table 1 Petrov--Galerkin form of Rapoport's method**: $b - (H + S) x_k^R \perp
H^{-1}(H + S)\mathcal{K}_k(K, \hat{b})$. -/
theorem rapoportIterate_orthog_inv_mul_add {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {w : EuclideanSpace 𝕜 I}
    (hw : w ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k).map
      (H⁻¹ * (H + S)).toEuclideanLin) :
    ⟪w, b - (H + S).toEuclideanLin (rapoportIterate H S b k)⟫_𝕜 = 0 := by
  rw [inv_mul_add_eq_one_add_precondSkew hH.isUnit S] at hw
  exact rapoportIterate_orthog hH hS b k hw

/-- **Petrov--Galerkin uniqueness characterization of `rapoportIterate`**: $z = x_k^R$ iff
$z \in \mathcal{K}_k(K, \hat{b})$ and $b - (H + S) z \perp (I + K)\mathcal{K}_k(K, \hat{b})$. -/
theorem eq_rapoportIterate_iff {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {z : EuclideanSpace 𝕜 I} :
    z = rapoportIterate H S b k ↔
      z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k ∧
        ∀ w ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k).map
          (1 + precondSkew H S).toEuclideanLin,
          ⟪w, b - (H + S).toEuclideanLin z⟫_𝕜 = 0 := by
  refine ⟨?_, fun ⟨hz_mem, hz_orth⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨rapoportIterate_mem_krylovSubspace hH hS b k,
      fun _ hw ↦ rapoportIterate_orthog hH hS b k hw⟩
  · let d := z - rapoportIterate H S b k
    have hd_mem : d ∈
        Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k :=
      Submodule.sub_mem _ hz_mem (rapoportIterate_mem_krylovSubspace hH hS b k)
    let w := (1 + precondSkew H S).toEuclideanLin d
    have hw_mem : w ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin
        (precondRhs H b) k).map (1 + precondSkew H S).toEuclideanLin :=
      Submodule.mem_map_of_mem hd_mem
    have hdiff : ⟪w, (H + S).toEuclideanLin d⟫_𝕜 = 0 := by
      have h1 := rapoportIterate_orthog hH hS b k hw_mem
      have h2 := hz_orth w hw_mem
      have hsub : (b - (H + S).toEuclideanLin (rapoportIterate H S b k)) -
          (b - (H + S).toEuclideanLin z) = (H + S).toEuclideanLin d := by
        dsimp only [d]; rw [map_sub]; abel
      rw [← hsub, inner_sub_right, h1, h2, sub_self]
    have hH_w : (H + S).toEuclideanLin d = H.toEuclideanLin w := by
      dsimp only [w]
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
        congr_arg (fun M : Matrix I I 𝕜 ↦ M.toEuclideanLin d)
          (mul_one_add_precondSkew hH.isUnit S).symm
    rw [hH_w, ← Matrix.weightedInner_def,
      Matrix.weightedInner_self_eq_energyNorm_sq hH.posSemidef] at hdiff
    have hw0 : w = 0 := (H.energyNorm_eq_zero_iff hH).mp
      (sq_eq_zero_iff.mp (RCLike.ofReal_eq_zero.mp hdiff))
    have hd0 : d = 0 := by
      have h1K := isUnit_one_add_precondSkew hH hS
      simpa [w] using (inv_toEuclideanLin_cancel h1K d).1.symm.trans
        (by rw [show (1 + precondSkew H S).toEuclideanLin d = w from rfl, hw0, map_zero])
    exact sub_eq_zero.mp hd0

/-- **Existence and uniqueness of the Petrov--Galerkin Rapoport iterate**. -/
theorem existsUnique_rapoportIterate_orthog {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    ∃! z : EuclideanSpace 𝕜 I,
      z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k ∧
        ∀ w ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k).map
          (1 + precondSkew H S).toEuclideanLin,
          ⟪w, b - (H + S).toEuclideanLin z⟫_𝕜 = 0 :=
  ⟨rapoportIterate H S b k,
    (eq_rapoportIterate_iff hH hS b k).mp rfl,
    fun _ hz ↦ (eq_rapoportIterate_iff hH hS b k).mpr hz⟩

/-- **Three-term Lanczos least-squares and normal-equations characterization of `rapoportIterate`**:
for any $H$-orthonormal Lanczos decomposition `hL`, there exists a unique least-squares solution
$y_k \in \mathbb{K}^k$ of $\min_y \|\|\hat{b}\|_H e_1 - \tilde{T}_{k+1,k} y\|_2$, equivalently
solving the normal equations $\tilde{T}_{k+1,k}^* \tilde{T}_{k+1,k} y_k = \|\hat{b}\|_H
\tilde{T}_{k+1,k}^* e_1$, and $x_k^R = V_k y_k$. -/
theorem IsHLanczosDecomp.existsUnique_isLeastSquaresSol_rapoportIterate
    {H S : Matrix I I 𝕜} {b : EuclideanSpace 𝕜 I} {k : ℕ}
    {V_next : Matrix I (Fin (k + 1)) 𝕜} {T_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (hH : H.PosDef) (hS : S = -Sᴴ)
    (hL : IsHLanczosDecomp H S (precondRhs H b) k V_next T_ext) :
    let rhs_ls : EuclideanSpace 𝕜 (Fin (k + 1)) :=
      (H.energyNorm (precondRhs H b) : 𝕜) • EuclideanSpace.single 0 1
    let T_tilde := shiftedLanczosMatrix T_ext
    (∃! y : EuclideanSpace 𝕜 (Fin k), T_tilde.IsLeastSquaresSol rhs_ls y) ∧
      ∀ y : EuclideanSpace 𝕜 (Fin k),
        (T_tilde.IsLeastSquaresSol rhs_ls y ↔
          (T_tildeᴴ * T_tilde).toEuclideanLin y =
            (H.energyNorm (precondRhs H b) : 𝕜) •
              T_tildeᴴ.toEuclideanLin (EuclideanSpace.single 0 1)) ∧
          (T_tilde.IsLeastSquaresSol rhs_ls y →
            rapoportIterate H S b k = (Matrix.firstCols V_next).toEuclideanLin y) := by
  intro rhs_ls T_tilde
  let G := T_tildeᴴ * T_tilde
  have hG : IsUnit G := hL.isUnit_conjTranspose_mul_shiftedLanczosMatrix hH.isUnit hS
  let y_sol : EuclideanSpace 𝕜 (Fin k) := G⁻¹.toEuclideanLin (T_tildeᴴ.toEuclideanLin rhs_ls)
  have hls_iff_eq : ∀ y : EuclideanSpace 𝕜 (Fin k), T_tilde.IsLeastSquaresSol rhs_ls y ↔
      y = y_sol := fun y ↦ by
    rw [Matrix.isLeastSquaresSol_iff_normal_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp only [y_sol]; rw [← h]; exact (inv_toEuclideanLin_cancel hG y).1.symm
    · rw [h]; exact (inv_toEuclideanLin_cancel hG _).2
  have hx_mem : rapoportIterate H S b k ∈
      LinearMap.range (Matrix.firstCols V_next).toEuclideanLin :=
    hL.range_firstCols.symm ▸ rapoportIterate_mem_krylovSubspace hH hS b k
  rcases hx_mem with ⟨y_R, hy_R⟩
  have hy_R_ls : T_tilde.IsLeastSquaresSol rhs_ls y_R := by
    rw [Matrix.isLeastSquaresSol_iff]
    intro y
    dsimp only [T_tilde, rhs_ls]
    rw [norm_sub_rev (T_tilde.toEuclideanLin y_R) _, norm_sub_rev (T_tilde.toEuclideanLin y) _,
      ← hL.energyNorm_precondResidual_eq y_R, ← hL.energyNorm_precondResidual_eq y, hy_R,
      rapoportIterate_def]
    refine (H.isLeast_energyNorm_sub_weightedGmresIterate hH
      (isUnit_one_add_precondSkew hH hS) (precondRhs H b) 0 k).2 ⟨_, ?_, rfl⟩
    rw [sub_zero, map_zero, sub_zero, krylovSubspace_one_add_eq, ← hL.range_firstCols]
    exact LinearMap.mem_range_self _ y
  have hy_R_eq : y_R = y_sol := (hls_iff_eq y_R).mp hy_R_ls
  refine ⟨⟨y_sol, (hls_iff_eq y_sol).mpr rfl, fun y hy ↦ (hls_iff_eq y).mp hy⟩, fun y ↦ ⟨?_, ?_⟩⟩
  · rw [Matrix.isLeastSquaresSol_iff_normal_eq, LinearMap.map_smul]
  · intro hy
    rw [(hls_iff_eq y).mp hy, ← hy_R_eq, hy_R]

/-- Explicit normal-equation Lanczos formula for `rapoportIterate`. -/
theorem IsHLanczosDecomp.rapoportIterate_eq
    {H S : Matrix I I 𝕜} {b : EuclideanSpace 𝕜 I} {k : ℕ}
    {V_next : Matrix I (Fin (k + 1)) 𝕜} {T_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (hH : H.PosDef) (hS : S = -Sᴴ)
    (hL : IsHLanczosDecomp H S (precondRhs H b) k V_next T_ext) :
    let T_tilde := shiftedLanczosMatrix T_ext
    rapoportIterate H S b k =
      (Matrix.firstCols V_next).toEuclideanLin
        ((T_tildeᴴ * T_tilde)⁻¹.toEuclideanLin
          ((H.energyNorm (precondRhs H b) : 𝕜) •
            T_tildeᴴ.toEuclideanLin (EuclideanSpace.single 0 1))) := by
  intro T_tilde
  have hmain := hL.existsUnique_isLeastSquaresSol_rapoportIterate hH hS
  dsimp only at hmain
  let y_sol := (T_tildeᴴ * T_tilde)⁻¹.toEuclideanLin
    ((H.energyNorm (precondRhs H b) : 𝕜) • T_tildeᴴ.toEuclideanLin (EuclideanSpace.single 0 1))
  have hG : IsUnit (T_tildeᴴ * T_tilde) :=
    hL.isUnit_conjTranspose_mul_shiftedLanczosMatrix hH.isUnit hS
  exact (hmain.2 y_sol).2 ((hmain.2 y_sol).1.mpr (inv_toEuclideanLin_cancel hG _).2)

private lemma one_add_precondSkew_error_eq {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b z : EuclideanSpace 𝕜 I) :
    (1 + precondSkew H S).toEuclideanLin ((H + S)⁻¹.toEuclideanLin b - z) =
      precondRhs H b - (1 + precondSkew H S).toEuclideanLin z := by
  have hHS : IsUnit (H + S) := isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS
  have hx_star : (1 + precondSkew H S).toEuclideanLin ((H + S)⁻¹.toEuclideanLin b) =
      precondRhs H b :=
    (toEuclideanLin_add_eq_iff_one_add_precondSkew hH.isUnit S _ b).mp
      (inv_toEuclideanLin_cancel hHS b).2
  rw [map_sub, hx_star]

private lemma inv_residual_eq_precondResidual {H : Matrix I I 𝕜} (hH : IsUnit H)
    (S : Matrix I I 𝕜) (b z : EuclideanSpace 𝕜 I) :
    H⁻¹.toEuclideanLin (b - (H + S).toEuclideanLin z) =
      precondRhs H b - (1 + precondSkew H S).toEuclideanLin z := by
  rw [map_sub, precondRhs_def]; congr 1
  simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
    congr_arg (fun M : Matrix I I 𝕜 ↦ M.toEuclideanLin z)
      (inv_mul_add_eq_one_add_precondSkew hH S)

private lemma rapoportMetric_energyNorm_eq (H S : Matrix I I 𝕜) (u : EuclideanSpace 𝕜 I) :
    (rapoportMetric H S).energyNorm u =
      H.energyNorm ((1 + precondSkew H S).toEuclideanLin u) := by
  rw [Matrix.energyNorm_def, Matrix.energyNorm_def, rapoportMetric_def]
  have hadj : ⟪u, ((1 + precondSkew H S)ᴴ * H * (1 + precondSkew H S)).toEuclideanLin u⟫_𝕜 =
      ⟪(1 + precondSkew H S).toEuclideanLin u,
        H.toEuclideanLin ((1 + precondSkew H S).toEuclideanLin u)⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
  rw [hadj]

/-- **$B$-orthogonality of Rapoport's error**: for $B = (I + K)^* H (I + K)$ and
$x_* = (H + S)^{-1} b$, $x_* - x_k^R \perp_B \mathcal{K}_k(K, \hat{b})$. -/
theorem weightedInner_rapoportMetric_orthog {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {w : EuclideanSpace 𝕜 I}
    (hw : w ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k) :
    (rapoportMetric H S).weightedInner w
      ((H + S)⁻¹.toEuclideanLin b - rapoportIterate H S b k) = 0 := by
  rw [Matrix.weightedInner_def, rapoportMetric_def]
  have hadj :
      ⟪w, ((1 + precondSkew H S)ᴴ * H * (1 + precondSkew H S)).toEuclideanLin
        ((H + S)⁻¹.toEuclideanLin b - rapoportIterate H S b k)⟫_𝕜 =
        H.weightedInner ((1 + precondSkew H S).toEuclideanLin w)
          ((1 + precondSkew H S).toEuclideanLin
            ((H + S)⁻¹.toEuclideanLin b - rapoportIterate H S b k)) := by
    rw [Matrix.weightedInner_def, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
  rw [hadj, one_add_precondSkew_error_eq hH hS, weightedInner_precondResidual_eq hH.isUnit]
  exact rapoportIterate_orthog hH hS b k (Submodule.mem_map_of_mem hw)

/-- **$B$-energy error minimization of Rapoport's method**: $x_k^R$ minimizes $\|x_* - z\|_B$ over
$z \in \mathcal{K}_k(K, \hat{b})$. -/
theorem isLeast_rapoportMetric_energyNorm {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := (H + S)⁻¹.toEuclideanLin b
    IsLeast
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = (rapoportMetric H S).energyNorm (x_star - z) }
      ((rapoportMetric H S).energyNorm (x_star - rapoportIterate H S b k)) := by
  intro x_star
  have hleast := H.isLeast_energyNorm_sub_weightedGmresIterate hH
    (isUnit_one_add_precondSkew hH hS) (precondRhs H b) 0 k
  dsimp only at hleast
  have heq : ∀ z : EuclideanSpace 𝕜 I,
      (rapoportMetric H S).energyNorm (x_star - z) =
        H.energyNorm (precondRhs H b - (1 + precondSkew H S).toEuclideanLin z) := fun z ↦ by
    rw [rapoportMetric_energyNorm_eq, one_add_precondSkew_error_eq hH hS]
  have hset :
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = (rapoportMetric H S).energyNorm (x_star - z) } =
      { t : ℝ | ∃ x : EuclideanSpace 𝕜 I,
        x - 0 ∈ Module.End.krylovSubspace (1 + precondSkew H S).toEuclideanLin
          (precondRhs H b - (1 + precondSkew H S).toEuclideanLin 0) k ∧
        t = H.energyNorm (precondRhs H b - (1 + precondSkew H S).toEuclideanLin x) } := by
    ext t; simp only [Set.mem_ofPred_eq, sub_zero, map_zero, krylovSubspace_one_add_eq, heq]
  rw [hset, heq, rapoportIterate_def]
  exact hleast

/-- **Table 1 $H^{-1}$-residual minimization of Rapoport's method**: $x_k^R$ minimizes
$\|b - (H + S) z\|_{H^{-1}}$ over $z \in \mathcal{K}_k(K, \hat{b})$. -/
theorem isLeast_inv_energyNorm_rapoportIterate {H S : Matrix I I 𝕜} (hH : H.PosDef)
    (hS : S = -Sᴴ) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    IsLeast
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = H⁻¹.energyNorm (b - (H + S).toEuclideanLin z) }
      (H⁻¹.energyNorm (b - (H + S).toEuclideanLin (rapoportIterate H S b k))) := by
  have hleast := isLeast_rapoportMetric_energyNorm hH hS b k
  dsimp only at hleast
  have heq : ∀ z : EuclideanSpace 𝕜 I,
      H⁻¹.energyNorm (b - (H + S).toEuclideanLin z) =
        (rapoportMetric H S).energyNorm ((H + S)⁻¹.toEuclideanLin b - z) := fun z ↦ by
    rw [energyNorm_inv_eq_energyNorm_toEuclideanLin hH.isHermitian hH.isUnit,
      inv_residual_eq_precondResidual hH.isUnit, rapoportMetric_energyNorm_eq,
      one_add_precondSkew_error_eq hH hS]
  have hset :
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = H⁻¹.energyNorm (b - (H + S).toEuclideanLin z) } =
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = (rapoportMetric H S).energyNorm ((H + S)⁻¹.toEuclideanLin b - z) } := by
    ext t; simp only [Set.mem_ofPred_eq, heq]
  rw [hset, heq]
  exact hleast

/-- **Residual-polynomial `IsLeast` characterization of Rapoport's method** (Table 1):
$\|b - (H + S) x_k^R\|_{H^{-1}} =
\min_{p(0) = 1, \deg p \le k} \|p((H + S) H^{-1}) b\|_{H^{-1}}$. -/
theorem isLeast_residualPolySet_rapoportIterate {H S : Matrix I I 𝕜} (hH : H.PosDef)
    (hS : S = -Sᴴ) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    IsLeast
      { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = H⁻¹.energyNorm ((aeval ((H + S) * H⁻¹).toEuclideanLin p) b) }
      (H⁻¹.energyNorm (b - (H + S).toEuclideanLin (rapoportIterate H S b k))) := by
  have hleast := isLeast_inv_energyNorm_rapoportIterate hH hS b k
  have hres := krylovResidual_eq_image_residualPolySet (1 + precondSkew H S) (precondRhs H b) k
  have hset :
      { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = H⁻¹.energyNorm ((aeval ((H + S) * H⁻¹).toEuclideanLin p) b) } =
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = H⁻¹.energyNorm (b - (H + S).toEuclideanLin z) } := by
    ext t; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hmem : (aeval (1 + precondSkew H S).toEuclideanLin p) (precondRhs H b) ∈
          {r | ∃ z ∈ Module.End.krylovSubspace (1 + precondSkew H S).toEuclideanLin
            (precondRhs H b) k,
            r = precondRhs H b - (1 + precondSkew H S).toEuclideanLin z} := by
        rw [hres]; exact ⟨p, hp, rfl⟩
      rcases hmem with ⟨z, hz, hz_eq⟩
      rw [krylovSubspace_one_add_eq] at hz
      refine ⟨z, hz, ?_⟩
      rw [energyNorm_inv_eq_energyNorm_toEuclideanLin hH.isHermitian hH.isUnit,
        ← aeval_one_add_precondSkew_precondRhs_eq hH.isUnit, hz_eq,
        ← inv_residual_eq_precondResidual hH.isUnit,
        ← energyNorm_inv_eq_energyNorm_toEuclideanLin hH.isHermitian hH.isUnit]
    · rintro ⟨z, hz, rfl⟩
      rw [← krylovSubspace_one_add_eq] at hz
      have hmem : precondRhs H b - (1 + precondSkew H S).toEuclideanLin z ∈
          (fun p : 𝕜[X] ↦ (aeval (1 + precondSkew H S).toEuclideanLin p) (precondRhs H b)) ''
            Polynomial.residualPolySet 𝕜 k := by
        rw [← hres]; exact ⟨z, hz, rfl⟩
      rcases hmem with ⟨p, hp, hp_eq⟩
      dsimp only at hp_eq
      refine ⟨p, hp, ?_⟩
      rw [energyNorm_inv_eq_energyNorm_toEuclideanLin hH.isHermitian hH.isUnit,
        inv_residual_eq_precondResidual hH.isUnit, ← hp_eq,
        aeval_one_add_precondSkew_precondRhs_eq hH.isUnit,
        ← energyNorm_inv_eq_energyNorm_toEuclideanLin hH.isHermitian hH.isUnit]
  rwa [hset]

/-- **Complete nine-equality Rapoport optimality chain (5.5)** unifying the
$H^{-1}$-residual norm, $H$-preconditioned residual norm, $B$-error norm, Krylov infima over
$\mathcal{K}_k(K, \hat{b})$ and $\mathcal{K}_k(I + K, \hat{b})$, and residual-polynomial infima
in $I + K$ and $(H + S) H^{-1}$. -/
theorem rapoportIterate_optimality_chain {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    let A := H + S
    let K := precondSkew H S
    let b_hat := precondRhs H b
    let x_star := A⁻¹.toEuclideanLin b
    let x_R := rapoportIterate H S b k
    let B := rapoportMetric H S
    H⁻¹.energyNorm (b - A.toEuclideanLin x_R) =
        H.energyNorm (H⁻¹.toEuclideanLin (b - A.toEuclideanLin x_R)) ∧
      H.energyNorm (H⁻¹.toEuclideanLin (b - A.toEuclideanLin x_R)) =
        H.energyNorm ((1 + K).toEuclideanLin (x_star - x_R)) ∧
      H.energyNorm ((1 + K).toEuclideanLin (x_star - x_R)) = B.energyNorm (x_star - x_R) ∧
      B.energyNorm (x_star - x_R) =
        sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
          t = B.energyNorm (x_star - z) } ∧
      sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
          t = B.energyNorm (x_star - z) } =
        sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
          t = H.energyNorm (b_hat - (1 + K).toEuclideanLin z) } ∧
      sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
          t = H.energyNorm (b_hat - (1 + K).toEuclideanLin z) } =
        sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (1 + K).toEuclideanLin b_hat k,
          t = H.energyNorm (b_hat - (1 + K).toEuclideanLin z) } ∧
      sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (1 + K).toEuclideanLin b_hat k,
          t = H.energyNorm (b_hat - (1 + K).toEuclideanLin z) } =
        sInf { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
          t = H.energyNorm ((aeval (1 + K).toEuclideanLin p) b_hat) } ∧
      sInf { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
          t = H.energyNorm ((aeval (1 + K).toEuclideanLin p) b_hat) } =
        sInf { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
          t = H.energyNorm (H⁻¹.toEuclideanLin ((aeval (A * H⁻¹).toEuclideanLin p) b)) } ∧
      sInf { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
          t = H.energyNorm (H⁻¹.toEuclideanLin ((aeval (A * H⁻¹).toEuclideanLin p) b)) } =
        sInf { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
          t = H⁻¹.energyNorm ((aeval (A * H⁻¹).toEuclideanLin p) b) } := by
  intro A K b_hat x_star x_R B
  have h1 : H⁻¹.energyNorm (b - A.toEuclideanLin x_R) =
      H.energyNorm (H⁻¹.toEuclideanLin (b - A.toEuclideanLin x_R)) :=
    energyNorm_inv_eq_energyNorm_toEuclideanLin hH.isHermitian hH.isUnit _
  have h2 : H.energyNorm (H⁻¹.toEuclideanLin (b - A.toEuclideanLin x_R)) =
      H.energyNorm ((1 + K).toEuclideanLin (x_star - x_R)) := by
    rw [inv_residual_eq_precondResidual hH.isUnit, one_add_precondSkew_error_eq hH hS]
  have h3 : H.energyNorm ((1 + K).toEuclideanLin (x_star - x_R)) = B.energyNorm (x_star - x_R) :=
    (rapoportMetric_energyNorm_eq H S _).symm
  have h4 : B.energyNorm (x_star - x_R) =
      sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
        t = B.energyNorm (x_star - z) } :=
    (isLeast_rapoportMetric_energyNorm hH hS b k).csInf_eq.symm
  have h5 : { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
        t = B.energyNorm (x_star - z) } =
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
        t = H.energyNorm (b_hat - (1 + K).toEuclideanLin z) } := by
    ext t; simp only [Set.mem_ofPred_eq, B, rapoportMetric_energyNorm_eq, x_star, A, K, b_hat,
      one_add_precondSkew_error_eq hH hS]
  have h6 : { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
        t = H.energyNorm (b_hat - (1 + K).toEuclideanLin z) } =
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (1 + K).toEuclideanLin b_hat k,
        t = H.energyNorm (b_hat - (1 + K).toEuclideanLin z) } := by
    simp only [K, krylovSubspace_one_add_eq]
  have h7 : { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (1 + K).toEuclideanLin b_hat k,
        t = H.energyNorm (b_hat - (1 + K).toEuclideanLin z) } =
      { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = H.energyNorm ((aeval (1 + K).toEuclideanLin p) b_hat) } := by
    have hres := krylovResidual_eq_image_residualPolySet (1 + K) b_hat k
    ext t; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hm : b_hat - (1 + K).toEuclideanLin z ∈
          (fun p : 𝕜[X] ↦ (aeval (1 + K).toEuclideanLin p) b_hat) ''
            Polynomial.residualPolySet 𝕜 k := by
        rw [← hres]; exact ⟨z, hz, rfl⟩
      rcases hm with ⟨p, hp, hp_eq⟩; exact ⟨p, hp, congr_arg H.energyNorm hp_eq.symm⟩
    · rintro ⟨p, hp, rfl⟩
      have hm : (aeval (1 + K).toEuclideanLin p) b_hat ∈
          {r | ∃ z ∈ Module.End.krylovSubspace (1 + K).toEuclideanLin b_hat k,
            r = b_hat - (1 + K).toEuclideanLin z} := by
        rw [hres]; exact ⟨p, hp, rfl⟩
      rcases hm with ⟨z, hz, hz_eq⟩; exact ⟨z, hz, congr_arg H.energyNorm hz_eq⟩
  have h8 : { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = H.energyNorm ((aeval (1 + K).toEuclideanLin p) b_hat) } =
      { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = H.energyNorm (H⁻¹.toEuclideanLin ((aeval (A * H⁻¹).toEuclideanLin p) b)) } := by
    ext t; simp only [Set.mem_ofPred_eq, K, b_hat, A,
      aeval_one_add_precondSkew_precondRhs_eq hH.isUnit]
  have h9 : { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = H.energyNorm (H⁻¹.toEuclideanLin ((aeval (A * H⁻¹).toEuclideanLin p) b)) } =
      { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = H⁻¹.energyNorm ((aeval (A * H⁻¹).toEuclideanLin p) b) } := by
    ext t; simp only [Set.mem_ofPred_eq,
      energyNorm_inv_eq_energyNorm_toEuclideanLin hH.isHermitian hH.isUnit]
  exact ⟨h1, h2, h3, h4, congr_arg sInf h5, congr_arg sInf h6, congr_arg sInf h7,
    congr_arg sInf h8, congr_arg sInf h9⟩

/-- Finite termination of `rapoportIterate` at Krylov breakdown $k \ge m(K, \hat{b})$. -/
theorem rapoportIterate_eq_of_krylovBreakdownIdx_le {H S : Matrix I I 𝕜} (hH : H.PosDef)
    (hS : S = -Sᴴ) (b : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : (precondSkew H S).krylovBreakdownIdx (precondRhs H b) ≤ k) :
    rapoportIterate H S b k = (H + S)⁻¹.toEuclideanLin b := by
  have hsub_eq : Module.End.krylovSubmodule (1 + precondSkew H S).toEuclideanLin (precondRhs H b) =
      Module.End.krylovSubmodule (precondSkew H S).toEuclideanLin (precondRhs H b) := by
    rw [← Module.End.iSup_krylovSubspace_eq_krylovSubmodule,
      ← Module.End.iSup_krylovSubspace_eq_krylovSubmodule]
    congr 1; funext m; exact krylovSubspace_one_add_eq _ _ m
  have hfin : Module.finrank 𝕜 (Module.End.krylovSubmodule (1 + precondSkew H S).toEuclideanLin
      (precondRhs H b - (1 + precondSkew H S).toEuclideanLin 0)) ≤ k := by
    rwa [map_zero, sub_zero, hsub_eq, ← Matrix.krylovBreakdownIdx_def]
  rw [rapoportIterate_def,
    H.weightedGmresIterate_eq_of_finrank_le hH (isUnit_one_add_precondSkew hH hS) _ 0 hfin]
  have h1K := isUnit_one_add_precondSkew hH hS
  have hHS := isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS
  have heq : (1 + precondSkew H S).toEuclideanLin ((H + S)⁻¹.toEuclideanLin b) =
      precondRhs H b :=
    (toEuclideanLin_add_eq_iff_one_add_precondSkew hH.isUnit S _ b).mp
      (inv_toEuclideanLin_cancel hHS b).2
  exact (congr_arg (1 + precondSkew H S)⁻¹.toEuclideanLin heq).symm.trans
    ((inv_toEuclideanLin_cancel h1K _).1)

/-- Finite termination of `rapoportIterate` in at most $|I|$ steps. -/
theorem rapoportIterate_eq_of_card_le {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    rapoportIterate H S b k = (H + S)⁻¹.toEuclideanLin b :=
  rapoportIterate_eq_of_krylovBreakdownIdx_le hH hS b
    (((precondSkew H S).krylovBreakdownIdx_le_card (precondRhs H b)).trans hk)

end RapoportMethod

end Papers.arxiv_2111_05616
