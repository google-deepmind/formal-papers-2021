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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Papers.arxiv_2111_05616.HPreconditioning
public import Papers.arxiv_2111_05616.HSSIteration

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Three-Term `H`-Orthonormal Lanczos Decompositions and Shifted Tridiagonal Reduction

Formalizes the three-term $H$-orthonormal Lanczos relation $K V_k = V_{k+1} T_{k+1,k}$ and
shifted tridiagonal factorization
$(I + K) V_k = V_{k+1} \tilde{T}_{k+1,k}$ in Section 5 of `arXiv:2111.05616v3`:
`shiftedLanczosMatrix`, `IsHLanczosDecomp`, Galerkin projections $V_k^* H V_k = I_k$,
$V_k^* S V_k = T_{k,k}$, $(T_{k,k})^* = -T_{k,k}$, and $V_k^* (H + S) V_k = I_k + T_{k,k}$,
nonsingularity of $I_k + T_{k,k}$ and $\tilde{T}_{k+1,k}^* \tilde{T}_{k+1,k}$,
right-hand side projections, isometric $H$-energy residual reduction, constructive existence before
Krylov breakdown via $H^{1/2}$-weighted Gram--Schmidt, and `Fin 2` witnesses.

## Main declarations

- `shiftedLanczosMatrix`, `isRectTridiagonal_shiftedLanczosMatrix`, `IsHLanczosDecomp`.
- `IsHLanczosDecomp.isWeightedOrthonormalCols_firstCols`,
  `IsHLanczosDecomp.conjTranspose_firstCols_mul_eq_topSquare`,
  `IsHLanczosDecomp.conjTranspose_topSquare`, `IsHLanczosDecomp.conjTranspose_firstCols_add_mul_eq`,
  `IsHLanczosDecomp.isUnit_one_add_topSquare`,
  `IsHLanczosDecomp.conjTranspose_toEuclideanLin_mul_rhs`,
  `IsHLanczosDecomp.conjTranspose_firstCols_toEuclideanLin_mul_rhs`,
  `IsHLanczosDecomp.one_add_precondSkew_mul_firstCols`,
  `IsHLanczosDecomp.posDef_conjTranspose_mul_shiftedLanczosMatrix`,
  `IsHLanczosDecomp.isUnit_conjTranspose_mul_shiftedLanczosMatrix`,
  `IsHLanczosDecomp.precondResidual_eq`, `IsHLanczosDecomp.energyNorm_precondResidual_eq`.
- `exists_isHLanczosDecomp_of_lt_krylovBreakdownIdx`,
  `exists_isHLanczosDecomp_and_not_fin_two`, `exists_hss_and_krylov_witness_fin_two`.

## Source correspondence

- `glms.tex`, Section 5,
  lines 714--777 ($H$-orthonormal Lanczos and $\tilde{T}_{k+1,k}$
  least-squares reduction).

## Formalization Notes

None.
-/

public section

open Filter Matrix Polynomial
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_05616

section LocalHelpers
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

private lemma conjTranspose_eq_neg_of_eq_neg {J R : Type*} [AddGroup R] [StarAddMonoid R]
    {S : Matrix J J R} (hS : S = -Sᴴ) : Sᴴ = -S := by
  conv_lhs => rw [hS]; rw [conjTranspose_neg, conjTranspose_conjTranspose]
end LocalHelpers

section ShiftedLanczosMatrix
variable {R : Type*}

/-- Shifted `(k + 1) × k` Lanczos matrix $\tilde{T}_{k+1,k}$ adding `1` on the leading diagonal. -/
def shiftedLanczosMatrix [Zero R] [One R] [Add R] {k : ℕ}
    (T_ext : Matrix (Fin (k + 1)) (Fin k) R) : Matrix (Fin (k + 1)) (Fin k) R :=
  Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
    (if (i : ℕ) = (j : ℕ) then (1 : R) else 0) + T_ext i j
/-- Definitional formula for `shiftedLanczosMatrix`. -/
theorem shiftedLanczosMatrix_def [Zero R] [One R] [Add R] {k : ℕ}
    (T_ext : Matrix (Fin (k + 1)) (Fin k) R) :
    shiftedLanczosMatrix T_ext = Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
      (if (i : ℕ) = (j : ℕ) then (1 : R) else 0) + T_ext i j := by rfl
/-- Entrywise evaluation of `shiftedLanczosMatrix`. -/
@[simp, grind =] theorem shiftedLanczosMatrix_apply [Zero R] [One R] [Add R] {k : ℕ}
    (T_ext : Matrix (Fin (k + 1)) (Fin k) R) (i : Fin (k + 1)) (j : Fin k) :
    shiftedLanczosMatrix T_ext i j =
      (if (i : ℕ) = (j : ℕ) then (1 : R) else 0) + T_ext i j := by rfl
/-- Leading `k × k` block: `(shiftedLanczosMatrix T_ext).topSquare = 1 + T_ext.topSquare`. -/
@[simp, grind =] theorem topSquare_shiftedLanczosMatrix [AddZeroClass R] [One R] {k : ℕ}
    (T_ext : Matrix (Fin (k + 1)) (Fin k) R) :
    (shiftedLanczosMatrix T_ext).topSquare = 1 + T_ext.topSquare := by
  ext i j; simp [Matrix.one_apply, Fin.ext_iff]
/-- Bottom row: `shiftedLanczosMatrix T_ext (Fin.last k) j = T_ext (Fin.last k) j`. -/
theorem shiftedLanczosMatrix_last [AddZeroClass R] [One R] {k : ℕ}
    (T_ext : Matrix (Fin (k + 1)) (Fin k) R) (j : Fin k) :
    shiftedLanczosMatrix T_ext (Fin.last k) j = T_ext (Fin.last k) j := by simp [j.isLt.ne']

/-- Adding the leading `k × k` identity block preserves `Matrix.IsRectTridiagonal`. -/
theorem isRectTridiagonal_shiftedLanczosMatrix [AddZeroClass R] [One R] {k : ℕ}
    {T_ext : Matrix (Fin (k + 1)) (Fin k) R} (hT : T_ext.IsRectTridiagonal) :
    (shiftedLanczosMatrix T_ext).IsRectTridiagonal := by
  rw [Matrix.isRectTridiagonal_iff] at hT ⊢
  intro i j hij; have hne : (i : ℕ) ≠ (j : ℕ) := by omega
  simp [hne, hT i j hij]
end ShiftedLanczosMatrix

section ColsHelper
private lemma krylovSubspace_eq_span_fin_pow {𝕜 V : Type*} [Semiring 𝕜] [AddCommMonoid V]
    [Module 𝕜 V] (f : Module.End 𝕜 V) (v : V) (m : ℕ) :
    f.krylovSubspace v m = Submodule.span 𝕜 (Set.range fun j : Fin m ↦ (f ^ (j : ℕ)) v) := by
  rw [Module.End.krylovSubspace_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j.1, j.2, hx⟩⟩

private lemma cols_matrix_toEuclideanLin_range {I 𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (q : Fin m → EuclideanSpace 𝕜 I) :
    LinearMap.range (Matrix.of fun r j ↦ (q j).ofLp r).toEuclideanLin =
      Submodule.span 𝕜 (Set.range q) := by
  let Q : Matrix I (Fin m) 𝕜 := Matrix.of fun r j ↦ (q j).ofLp r
  have hcol : ∀ j : Fin m, Q.toEuclideanLin (EuclideanSpace.single j 1) = q j := fun j ↦ by
    apply WithLp.ofLp_injective 2; ext r
    simp [Q, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hx : x = ∑ j : Fin m, x.ofLp j • EuclideanSpace.single j (1 : 𝕜) := by
      apply WithLp.ofLp_injective 2; ext j
      simp [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, hcol j]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨EuclideanSpace.single j 1, hcol j⟩
end ColsHelper

section HLanczos
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- A $k$-step **$H$-orthonormal three-term Lanczos decomposition** for $(H, S, \hat{b})$. -/
def IsHLanczosDecomp (H S : Matrix I I 𝕜) (b_hat : EuclideanSpace 𝕜 I) (k : ℕ)
    (V_next : Matrix I (Fin (k + 1)) 𝕜) (T_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜) : Prop :=
  H.IsWeightedOrthonormalCols V_next ∧
    LinearMap.range (Matrix.firstCols V_next).toEuclideanLin =
      Module.End.krylovSubspace (precondSkew H S).toEuclideanLin b_hat k ∧
    (H.energyNorm b_hat : 𝕜) • V_next.toEuclideanLin (EuclideanSpace.single 0 1) = b_hat ∧
    precondSkew H S * Matrix.firstCols V_next = V_next * T_ext ∧
    T_ext.IsRectTridiagonal
/-- Definitional formula for `IsHLanczosDecomp`. -/
theorem isHLanczosDecomp_def (H S : Matrix I I 𝕜) (b_hat : EuclideanSpace 𝕜 I) (k : ℕ)
    (V_next : Matrix I (Fin (k + 1)) 𝕜) (T_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜) :
    IsHLanczosDecomp H S b_hat k V_next T_ext ↔
      H.IsWeightedOrthonormalCols V_next ∧
        LinearMap.range (Matrix.firstCols V_next).toEuclideanLin =
          Module.End.krylovSubspace (precondSkew H S).toEuclideanLin b_hat k ∧
        (H.energyNorm b_hat : 𝕜) • V_next.toEuclideanLin (EuclideanSpace.single 0 1) = b_hat ∧
        precondSkew H S * Matrix.firstCols V_next = V_next * T_ext ∧
        T_ext.IsRectTridiagonal := by rfl
section HLanczosProps
variable {H S : Matrix I I 𝕜} {b_hat : EuclideanSpace 𝕜 I} {k : ℕ}
  {V_next : Matrix I (Fin (k + 1)) 𝕜} {T_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜}

/-- Simplification characterization of `IsHLanczosDecomp`. -/
@[simp, grind =] theorem isHLanczosDecomp_iff :
    IsHLanczosDecomp H S b_hat k V_next T_ext ↔
      H.IsWeightedOrthonormalCols V_next ∧
        LinearMap.range (Matrix.firstCols V_next).toEuclideanLin =
          Module.End.krylovSubspace (precondSkew H S).toEuclideanLin b_hat k ∧
        (H.energyNorm b_hat : 𝕜) • V_next.toEuclideanLin (EuclideanSpace.single 0 1) = b_hat ∧
        precondSkew H S * Matrix.firstCols V_next = V_next * T_ext ∧
        T_ext.IsRectTridiagonal := by rfl

/-- `H`-orthonormality of `V_next` in `IsHLanczosDecomp`. -/
theorem IsHLanczosDecomp.isWeightedOrthonormalCols
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) : H.IsWeightedOrthonormalCols V_next := hL.1
/-- Krylov span identity `range (V_next.firstCols) = K_k(K, b_hat)`. -/
theorem IsHLanczosDecomp.range_firstCols (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    LinearMap.range (Matrix.firstCols V_next).toEuclideanLin =
      Module.End.krylovSubspace (precondSkew H S).toEuclideanLin b_hat k := hL.2.1
/-- Starting-vector normalization `‖b_hat‖_H • V_next e_0 = b_hat`. -/
theorem IsHLanczosDecomp.energyNorm_smul_single_zero
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    (H.energyNorm b_hat : 𝕜) • V_next.toEuclideanLin (EuclideanSpace.single 0 1) = b_hat :=
  hL.2.2.1
/-- Three-term Lanczos matrix relation `K V_k = V_{k+1} T_{k+1,k}`. -/
theorem IsHLanczosDecomp.precondSkew_mul_firstCols
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    precondSkew H S * Matrix.firstCols V_next = V_next * T_ext := hL.2.2.2.1
/-- Rectangular tridiagonality of `T_ext`. -/
theorem IsHLanczosDecomp.isRectTridiagonal
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) : T_ext.IsRectTridiagonal := hL.2.2.2.2

/-- Leading $k$ columns `V_next.firstCols` inherit $H$-orthonormality $V_k^* H V_k = I_k$. -/
theorem IsHLanczosDecomp.isWeightedOrthonormalCols_firstCols
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    H.IsWeightedOrthonormalCols (Matrix.firstCols V_next) := by
  have hV : V_nextᴴ * H * V_next = 1 := (Matrix.isWeightedOrthonormalCols_iff H V_next).mp hL.1
  rw [Matrix.isWeightedOrthonormalCols_iff]; ext r s
  simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hV r.castSucc) s.castSucc

omit [DecidableEq I] in
private lemma conjTranspose_firstCols_mul_H_mul_V (hV : H.IsWeightedOrthonormalCols V_next)
    (i : Fin k) (l : Fin (k + 1)) :
    ((Matrix.firstCols V_next)ᴴ * H * V_next) i l =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) i.castSucc l := by
  have h1 : V_nextᴴ * H * V_next = 1 := (Matrix.isWeightedOrthonormalCols_iff H V_next).mp hV
  simpa [Matrix.mul_apply] using congr_fun (congr_fun h1 i.castSucc) l

/-- Unpreconditioned Lanczos identity $S V_k = H V_{k+1} T_{k+1,k}$ when `IsUnit H`. -/
theorem IsHLanczosDecomp.mul_firstCols_eq_mul_mul (hH : IsUnit H)
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    S * Matrix.firstCols V_next = H * V_next * T_ext := by
  have hmul := congr_arg (H * ·) hL.precondSkew_mul_firstCols
  rwa [precondSkew_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH), Matrix.one_mul, ← Matrix.mul_assoc] at hmul

/-- Galerkin skew-part compression $V_k^* S V_k = T_{k,k}$. -/
theorem IsHLanczosDecomp.conjTranspose_firstCols_mul_eq_topSquare (hH : IsUnit H)
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    (Matrix.firstCols V_next)ᴴ * S * Matrix.firstCols V_next = Matrix.topSquare T_ext := by
  rw [Matrix.mul_assoc, hL.mul_firstCols_eq_mul_mul hH, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  ext i j; rw [Matrix.mul_apply, Matrix.topSquare_apply]
  trans ∑ l : Fin (k + 1),
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) i.castSucc l * T_ext l j
  · exact Finset.sum_congr rfl fun l _ ↦ by
      rw [conjTranspose_firstCols_mul_H_mul_V hL.isWeightedOrthonormalCols i l]
  · simp [Matrix.one_apply]

/-- Skew-Hermiticity $(T_{k,k})^* = -T_{k,k}$ of the leading $k \times k$ Lanczos block. -/
theorem IsHLanczosDecomp.conjTranspose_topSquare (hH : IsUnit H) (hS : S = -Sᴴ)
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    (Matrix.topSquare T_ext)ᴴ = -Matrix.topSquare T_ext := by
  rw [← hL.conjTranspose_firstCols_mul_eq_topSquare hH, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_eq_neg_of_eq_neg hS]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Petrov--Galerkin system compression $V_k^* (H + S) V_k = I_k + T_{k,k}$. -/
theorem IsHLanczosDecomp.conjTranspose_firstCols_add_mul_eq (hH : IsUnit H)
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    (Matrix.firstCols V_next)ᴴ * (H + S) * Matrix.firstCols V_next =
      1 + Matrix.topSquare T_ext := by
  rw [Matrix.mul_add, Matrix.add_mul,
    (Matrix.isWeightedOrthonormalCols_iff H (Matrix.firstCols V_next)).mp
      hL.isWeightedOrthonormalCols_firstCols,
    hL.conjTranspose_firstCols_mul_eq_topSquare hH]

/-- Nonsingularity of the compressed Widlund tridiagonal matrix $I_k + T_{k,k}$. -/
theorem IsHLanczosDecomp.isUnit_one_add_topSquare (hH : IsUnit H) (hS : S = -Sᴴ)
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    IsUnit (1 + Matrix.topSquare T_ext) := by
  have hT_skew : Matrix.topSquare T_ext = -(Matrix.topSquare T_ext)ᴴ := by
    rw [hL.conjTranspose_topSquare hH hS, neg_neg]
  simpa using isUnit_smul_one_add_of_eq_neg_conjTranspose hT_skew zero_lt_one

/-- Full $(k + 1)$-row right-hand side projection $V_{k+1}^* H \hat{b} = \|\hat{b}\|_H e_0$. -/
theorem IsHLanczosDecomp.conjTranspose_toEuclideanLin_mul_rhs
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    V_nextᴴ.toEuclideanLin (H.toEuclideanLin b_hat) =
      (H.energyNorm b_hat : 𝕜) • EuclideanSpace.single 0 1 := by
  conv_lhs => rw [← hL.energyNorm_smul_single_zero]
  rw [map_smul, map_smul]; congr 1
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
    (Matrix.isWeightedOrthonormalCols_iff H V_next).mp hL.isWeightedOrthonormalCols, toLpLin_one,
    LinearMap.id_apply]

/-- Leading $k$-row right-hand side projection $V_k^* H \hat{b} = \|\hat{b}\|_H e_0$
(vanishing at $k = 0$). -/
theorem IsHLanczosDecomp.conjTranspose_firstCols_toEuclideanLin_mul_rhs
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    (Matrix.firstCols V_next)ᴴ.toEuclideanLin (H.toEuclideanLin b_hat) =
      if hk : 0 < k then (H.energyNorm b_hat : 𝕜) • EuclideanSpace.single ⟨0, hk⟩ 1 else 0 := by
  split_ifs with hk
  · conv_lhs => rw [← hL.energyNorm_smul_single_zero]
    rw [map_smul, map_smul]; congr 1
    have hmat : (Matrix.firstCols V_next)ᴴ.toEuclideanLin
        (H.toEuclideanLin (V_next.toEuclideanLin (EuclideanSpace.single 0 1))) =
        ((Matrix.firstCols V_next)ᴴ * H * V_next).toEuclideanLin (EuclideanSpace.single 0 1) := by
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
    rw [hmat]; apply WithLp.ofLp_injective 2; ext i
    have hentry := conjTranspose_firstCols_mul_H_mul_V hL.isWeightedOrthonormalCols i 0
    have h0 : (((Matrix.firstCols V_next)ᴴ * H * V_next).toEuclideanLin
        (EuclideanSpace.single 0 1)).ofLp i =
        ((Matrix.firstCols V_next)ᴴ * H * V_next) i 0 := by
      simp only [toEuclideanLin, toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single,
        Matrix.mulVec_single_one, col_apply]
    rw [h0, hentry]; simp [Matrix.one_apply, EuclideanSpace.single, Fin.ext_iff]
  · have hk0 : k = 0 := by omega
    subst hk0; exact Subsingleton.elim _ _

/-- Shifted Lanczos relation $(I + K) V_k = V_{k+1} \tilde{T}_{k+1,k}$. -/
theorem IsHLanczosDecomp.one_add_precondSkew_mul_firstCols
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    (1 + precondSkew H S) * Matrix.firstCols V_next = V_next * shiftedLanczosMatrix T_ext := by
  rw [Matrix.add_mul, Matrix.one_mul, hL.precondSkew_mul_firstCols]
  ext r j; rw [Matrix.add_apply, Matrix.firstCols_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hsplit : (∑ l : Fin (k + 1),
      V_next r l * ((if (l : ℕ) = (j : ℕ) then (1 : 𝕜) else 0) + T_ext l j)) =
      (∑ l : Fin (k + 1), V_next r l * (if l = j.castSucc then (1 : 𝕜) else 0)) +
        ∑ l : Fin (k + 1), V_next r l * T_ext l j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hiff : ((l : ℕ) = (j : ℕ)) ↔ l = j.castSucc := by simp [Fin.ext_iff]
    simp only [hiff, mul_add]
  simp only [shiftedLanczosMatrix_apply, hsplit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- In any `IsHLanczosDecomp`, `shiftedLanczosMatrix T_ext` is rectangular tridiagonal. -/
theorem IsHLanczosDecomp.isRectTridiagonal_shiftedLanczosMatrix
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    (shiftedLanczosMatrix T_ext).IsRectTridiagonal :=
  Papers.arxiv_2111_05616.isRectTridiagonal_shiftedLanczosMatrix hL.isRectTridiagonal

/-- Positive definiteness of $\tilde{T}_{k+1,k}^* \tilde{T}_{k+1,k}$. -/
theorem IsHLanczosDecomp.posDef_conjTranspose_mul_shiftedLanczosMatrix
    (hH : IsUnit H) (hS : S = -Sᴴ) (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    ((shiftedLanczosMatrix T_ext)ᴴ * shiftedLanczosMatrix T_ext).PosDef := by
  refine Matrix.PosDef.conjTranspose_mul_self (shiftedLanczosMatrix T_ext) ?_
  have hinj_top := Matrix.mulVec_injective_iff_isUnit.mpr (hL.isUnit_one_add_topSquare hH hS)
  intro x y hxy; apply hinj_top; rw [← topSquare_shiftedLanczosMatrix]; ext i
  simpa [mulVec, dotProduct] using congr_fun hxy i.castSucc

/-- Nonsingularity of $\tilde{T}_{k+1,k}^* \tilde{T}_{k+1,k}$. -/
theorem IsHLanczosDecomp.isUnit_conjTranspose_mul_shiftedLanczosMatrix
    (hH : IsUnit H) (hS : S = -Sᴴ) (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) :
    IsUnit ((shiftedLanczosMatrix T_ext)ᴴ * shiftedLanczosMatrix T_ext) :=
  (hL.posDef_conjTranspose_mul_shiftedLanczosMatrix hH hS).isUnit

/-- Preconditioned residual factorization
$\hat{b} - (I + K) V_k y = V_{k+1}(\|\hat{b}\|_H e_0 - \tilde{T}_{k+1,k} y)$. -/
theorem IsHLanczosDecomp.precondResidual_eq
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) (y : EuclideanSpace 𝕜 (Fin k)) :
    b_hat - (1 + precondSkew H S).toEuclideanLin ((Matrix.firstCols V_next).toEuclideanLin y) =
      V_next.toEuclideanLin ((H.energyNorm b_hat : 𝕜) • EuclideanSpace.single 0 1 -
        (shiftedLanczosMatrix T_ext).toEuclideanLin y) := by
  have hmul : (1 + precondSkew H S).toEuclideanLin ((Matrix.firstCols V_next).toEuclideanLin y) =
      V_next.toEuclideanLin ((shiftedLanczosMatrix T_ext).toEuclideanLin y) := by
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
      congr_arg (fun M ↦ M.toEuclideanLin y) hL.one_add_precondSkew_mul_firstCols
  rw [hmul, map_sub, map_smul, hL.energyNorm_smul_single_zero]

/-- Isometric `H`-energy norm reduction
$\|\hat{b} - (I + K) V_k y\|_H = \|\|\hat{b}\|_H e_0 - \tilde{T}_{k+1,k} y\|_2$. -/
theorem IsHLanczosDecomp.energyNorm_precondResidual_eq
    (hL : IsHLanczosDecomp H S b_hat k V_next T_ext) (y : EuclideanSpace 𝕜 (Fin k)) :
    H.energyNorm
      (b_hat - (1 + precondSkew H S).toEuclideanLin ((Matrix.firstCols V_next).toEuclideanLin y)) =
      ‖(H.energyNorm b_hat : 𝕜) • EuclideanSpace.single 0 1 -
        (shiftedLanczosMatrix T_ext).toEuclideanLin y‖ := by
  rw [hL.precondResidual_eq y]
  set u := (H.energyNorm b_hat : 𝕜) • EuclideanSpace.single 0 1 -
    (shiftedLanczosMatrix T_ext).toEuclideanLin y
  have hinner : ⟪V_next.toEuclideanLin u, H.toEuclideanLin (V_next.toEuclideanLin u)⟫_𝕜 =
      ⟪u, u⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
      (Matrix.isWeightedOrthonormalCols_iff H V_next).mp hL.isWeightedOrthonormalCols, toLpLin_one,
      LinearMap.id_apply]
  rw [Matrix.energyNorm_def, hinner, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    RCLike.ofReal_re, Real.sqrt_sq (norm_nonneg u)]
end HLanczosProps

private lemma linearIndependent_krylov_fin {J : Matrix I I 𝕜} {q_hat : EuclideanSpace 𝕜 I} {m : ℕ}
    (hm : m ≤ J.krylovBreakdownIdx q_hat) :
    LinearIndependent 𝕜 (fun j : Fin m ↦ (J.toEuclideanLin ^ (j : ℕ)) q_hat) := by
  refine linearIndependent_iff_card_le_finrank_span.mpr ?_
  change Fintype.card (Fin m) ≤ Module.finrank 𝕜
    (Submodule.span 𝕜 (Set.range fun j : Fin m ↦ (J.toEuclideanLin ^ (j : ℕ)) q_hat))
  rw [← krylovSubspace_eq_span_fin_pow, J.krylovSubspace_finrank_eq_of_le q_hat hm,
    Fintype.card_fin]

private lemma map_krylovSubspace_conj_eq {P M : Matrix I I 𝕜} (hP : IsUnit P)
    (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    (Module.End.krylovSubspace M.toEuclideanLin v k).map P.toEuclideanLin =
      Module.End.krylovSubspace (P * M * P⁻¹).toEuclideanLin (P.toEuclideanLin v) k := by
  have hd : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  have hinter : ∀ w : EuclideanSpace 𝕜 I,
      P.toEuclideanLin (M.toEuclideanLin w) =
        (P * M * P⁻¹).toEuclideanLin (P.toEuclideanLin w) := fun w ↦ by
    have hid : P * M * P⁻¹ * P = P * M := by
      rw [Matrix.mul_assoc, nonsing_inv_mul P hd, Matrix.mul_one]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hid]
  have hpow : ∀ j : ℕ, P.toEuclideanLin ((M.toEuclideanLin ^ j) v) =
      ((P * M * P⁻¹).toEuclideanLin ^ j) (P.toEuclideanLin v) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_apply, LinearMap.comp_apply, ← ih, hinter]
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hy⟩ ↦ ⟨j, hj, (hpow j).symm.trans hy⟩,
    fun ⟨j, hj, hy⟩ ↦ ⟨_, ⟨j, hj, rfl⟩, (hpow j).trans hy⟩⟩

private lemma krylovBreakdownIdx_conj_eq {P M : Matrix I I 𝕜} (hP : IsUnit P)
    (v : EuclideanSpace 𝕜 I) :
    (P * M * P⁻¹).krylovBreakdownIdx (P.toEuclideanLin v) = M.krylovBreakdownIdx v := by
  let e : EuclideanSpace 𝕜 I ≃ₗ[𝕜] EuclideanSpace 𝕜 I :=
    LinearEquiv.ofLinearMap P.toEuclideanLin P⁻¹.toEuclideanLin
      (LinearMap.ext fun x ↦ (inv_toEuclideanLin_cancel hP x).2)
      (LinearMap.ext fun x ↦ (inv_toEuclideanLin_cancel hP x).1)
  have hmap : (Module.End.krylovSubmodule M.toEuclideanLin v).map (e : _ →ₗ[𝕜] _) =
      Module.End.krylovSubmodule (P * M * P⁻¹).toEuclideanLin (P.toEuclideanLin v) := by
    rw [← Module.End.iSup_krylovSubspace_eq_krylovSubmodule,
      ← Module.End.iSup_krylovSubspace_eq_krylovSubmodule, Submodule.map_iSup]
    congr 1; funext k; exact map_krylovSubspace_conj_eq hP v k
  rw [Matrix.krylovBreakdownIdx_def, Matrix.krylovBreakdownIdx_def, ← hmap]
  exact (e.submoduleMap _).finrank_eq.symm

private lemma euclidean_skew_lanczos_exists {J : Matrix I I 𝕜} (hJh : Jᴴ = -J)
    (q_hat : EuclideanSpace 𝕜 I) {k : ℕ} (hk : k < J.krylovBreakdownIdx q_hat) :
    ∃ (Q_next : Matrix I (Fin (k + 1)) 𝕜) (T_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜),
      Q_nextᴴ * Q_next = 1 ∧
        LinearMap.range (Matrix.firstCols Q_next).toEuclideanLin =
          Module.End.krylovSubspace J.toEuclideanLin q_hat k ∧
        (‖q_hat‖ : 𝕜) • Q_next.toEuclideanLin (EuclideanSpace.single 0 1) = q_hat ∧
        J * Matrix.firstCols Q_next = Q_next * T_ext ∧
        T_ext.IsRectTridiagonal := by
  classical
  let u : Fin (k + 1) → EuclideanSpace 𝕜 I := fun j ↦ (J.toEuclideanLin ^ (j : ℕ)) q_hat
  have hli : LinearIndependent 𝕜 u := linearIndependent_krylov_fin hk
  let q : Fin (k + 1) → EuclideanSpace 𝕜 I := InnerProductSpace.gramSchmidtNormed 𝕜 u
  have hortho : Orthonormal 𝕜 q := InnerProductSpace.gramSchmidtNormed_orthonormal hli
  have hspan_all : Submodule.span 𝕜 (Set.range q) =
      Module.End.krylovSubspace J.toEuclideanLin q_hat (k + 1) := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt,
      krylovSubspace_eq_span_fin_pow]
  have hmem_iic : ∀ j : Fin k, q j.castSucc ∈
      Module.End.krylovSubspace J.toEuclideanLin q_hat ((j : ℕ) + 1) := fun j ↦ by
    have hm : q j.castSucc ∈ Submodule.span 𝕜 (q '' Set.Iic j.castSucc) :=
      Submodule.subset_span ⟨j.castSucc, Set.mem_Iic.mpr le_rfl, rfl⟩
    rw [InnerProductSpace.span_gramSchmidtNormed, InnerProductSpace.span_gramSchmidt_Iic] at hm
    rw [Module.End.krylovSubspace_def]; refine Submodule.span_mono ?_ hm
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨(l : ℕ), Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hl), rfl⟩
  have hJq_mem : ∀ j : Fin k, J.toEuclideanLin (q j.castSucc) ∈
      Module.End.krylovSubspace J.toEuclideanLin q_hat ((j : ℕ) + 2) := fun j ↦ by
    have hmem := hmem_iic j
    rw [Module.End.krylovSubspace_def] at hmem ⊢
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hmem
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.subset_span ⟨l + 1, by simp at hl ⊢; omega, ?_⟩
    dsimp only; rw [pow_succ', mul_apply_eq_comp]
  have horth_lt : ∀ (i : Fin (k + 1)) (w : EuclideanSpace 𝕜 I),
      w ∈ Module.End.krylovSubspace J.toEuclideanLin q_hat (i : ℕ) → ⟪q i, w⟫_𝕜 = 0 := by
    intro i w hw
    have hsub : Module.End.krylovSubspace J.toEuclideanLin q_hat (i : ℕ) ≤
        Submodule.span 𝕜 (u '' Set.Iio i) := by
      rw [Module.End.krylovSubspace_def]; refine Submodule.span_mono ?_
      rintro _ ⟨l, hl, rfl⟩; exact ⟨⟨l, hl.trans i.isLt⟩, Fin.lt_def.mpr hl, rfl⟩
    refine Submodule.span_induction (p := fun x _ ↦ ⟪q i, x⟫_𝕜 = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) (hsub hw)
    rintro _ ⟨l, hl, rfl⟩
    simp only [q, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
      InnerProductSpace.gramSchmidt_inv_triangular 𝕜 u hl, mul_zero]
  let Q_next : Matrix I (Fin (k + 1)) 𝕜 := Matrix.of fun r l ↦ (q l).ofLp r
  let T_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜 := Q_nextᴴ * J * Matrix.firstCols Q_next
  have hQ_col : ∀ l : Fin (k + 1), Q_next.toEuclideanLin (EuclideanSpace.single l 1) = q l :=
    fun l ↦ by
      apply WithLp.ofLp_injective 2; ext r
      simp [Q_next, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  have hQQ : Q_nextᴴ * Q_next = 1 := by
    ext i j
    have hinner : ⟪q i, q j⟫_𝕜 = (Q_nextᴴ * Q_next) i j := by
      rw [← hQ_col i, ← hQ_col j, ← LinearMap.adjoint_inner_right,
        ← toEuclideanLin_conjTranspose_eq_adjoint]
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
      rw [toLpLin_apply, EuclideanSpace.inner_single_left]
      simp [mulVec, dotProduct, EuclideanSpace.single]
    rw [← hinner, orthonormal_iff_ite.mp hortho i j, Matrix.one_apply]
  have hT_entry : ∀ (i : Fin (k + 1)) (j : Fin k),
      T_ext i j = ⟪q i, J.toEuclideanLin (q j.castSucc)⟫_𝕜 := fun i j ↦ by
    have hqj : (Matrix.firstCols Q_next).toEuclideanLin (EuclideanSpace.single j 1) =
        q j.castSucc := by
      apply WithLp.ofLp_injective 2; ext r
      simp [Q_next, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
    rw [← hQ_col i, ← hqj, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc]
    rw [toLpLin_apply, EuclideanSpace.inner_single_left]
    simp [T_ext, mulVec, dotProduct, EuclideanSpace.single]
  have hfirst_eq : Matrix.firstCols Q_next = Matrix.of fun r (j : Fin k) ↦ (q j.castSucc).ofLp r :=
    by ext r j; simp [Q_next]
  have hrange_first : LinearMap.range (Matrix.firstCols Q_next).toEuclideanLin =
      Module.End.krylovSubspace J.toEuclideanLin q_hat k := by
    rw [hfirst_eq, cols_matrix_toEuclideanLin_range]
    have hrng : Set.range (fun j : Fin k ↦ q j.castSucc) = q '' Set.Iio (Fin.last k) := by
      ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.castSucc, j.castSucc_lt_last, hj⟩,
        fun ⟨l, hl, hx⟩ ↦ ⟨⟨l.1, Fin.lt_def.mp hl⟩, hx⟩⟩
    have hurng : u '' Set.Iio (Fin.last k) =
        Set.range (fun j : Fin k ↦ (J.toEuclideanLin ^ (j : ℕ)) q_hat) := by
      ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range, u]
      exact ⟨fun ⟨l, hl, hx⟩ ↦ ⟨⟨l.1, Fin.lt_def.mp hl⟩, hx⟩,
        fun ⟨j, hj⟩ ↦ ⟨j.castSucc, j.castSucc_lt_last, hj⟩⟩
    rw [hrng, InnerProductSpace.span_gramSchmidtNormed, InnerProductSpace.span_gramSchmidt_Iio,
      hurng, ← krylovSubspace_eq_span_fin_pow]
  have hq0_init : (‖q_hat‖ : 𝕜) • Q_next.toEuclideanLin (EuclideanSpace.single 0 1) = q_hat := by
    have hq_ne : q_hat ≠ 0 := fun h0 ↦ by
      have hm0 := (Matrix.krylovBreakdownIdx_eq_zero_iff J q_hat).mpr h0; omega
    have hgs0 : InnerProductSpace.gramSchmidt 𝕜 u ⊥ = u ⊥ :=
      InnerProductSpace.gramSchmidt_bot 𝕜 u
    change InnerProductSpace.gramSchmidt 𝕜 u 0 = u 0 at hgs0
    simp only [u, Fin.val_zero, pow_zero, one_apply_eq_self] at hgs0
    have hc_ne : ((‖q_hat‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr hq_ne).ne'
    rw [hQ_col 0]; dsimp only [q]
    rw [InnerProductSpace.gramSchmidtNormed, hgs0, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  have hJQ : J * Matrix.firstCols Q_next = Q_next * T_ext := by
    ext r j
    have hmem_span : J.toEuclideanLin (q j.castSucc) ∈ Submodule.span 𝕜 (Set.range q) := by
      rw [hspan_all]
      exact Module.End.krylovSubspace_mono J.toEuclideanLin q_hat (by omega) (hJq_mem j)
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun 𝕜 |>.mp hmem_span
    have hc_eq : ∀ i : Fin (k + 1), c i = T_ext i j := fun i ↦ by
      rw [hT_entry i j, ← hc, inner_sum]
      simp_rw [inner_smul_right, orthonormal_iff_ite.mp hortho]; simp
    have hsum_eq : ∑ i : Fin (k + 1), c i • q i = ∑ i : Fin (k + 1), T_ext i j • q i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hc_eq i]
    have hlhs : (J * Matrix.firstCols Q_next) r j = (J.toEuclideanLin (q j.castSucc)).ofLp r := by
      rw [hfirst_eq]; simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply]
    have hrhs : (Q_next * T_ext) r j = (∑ i : Fin (k + 1), T_ext i j • q i).ofLp r := by
      simp [Q_next, Matrix.mul_apply, mul_comm]
    rw [hlhs, hrhs, ← hc, hsum_eq]
  have hT_lower : ∀ (i : Fin (k + 1)) (j : Fin k), (j : ℕ) + 1 < (i : ℕ) → T_ext i j = 0 :=
    fun i j hij ↦ by
      rw [hT_entry i j]
      exact horth_lt i _ (Module.End.krylovSubspace_mono J.toEuclideanLin q_hat (by omega)
        (hJq_mem j))
  have hT_tri : T_ext.IsRectTridiagonal := by
    rw [Matrix.isRectTridiagonal_iff]; intro i j hij
    rcases hij with hlow | hhigh
    · exact hT_lower i j hlow
    · let i' : Fin k := ⟨(i : ℕ), by omega⟩
      have hi_eq : i = i'.castSucc := by ext; rfl
      rw [hi_eq, hT_entry i'.castSucc j]
      have hskew : ⟪q i'.castSucc, J.toEuclideanLin (q j.castSucc)⟫_𝕜 =
          -star (T_ext j.castSucc i') := by
        rw [hT_entry j.castSucc i', ← LinearMap.adjoint_inner_left,
          ← toEuclideanLin_conjTranspose_eq_adjoint, hJh, map_neg, LinearMap.neg_apply,
          inner_neg_left, RCLike.star_def, inner_conj_symm]
      rw [hskew, hT_lower j.castSucc i' (by simpa [i'] using hhigh), star_zero, neg_zero]
  exact ⟨Q_next, T_ext, hQQ, hrange_first, hq0_init, hJQ, hT_tri⟩

/-- **Existence of three-term $H$-Lanczos decompositions before Krylov breakdown**: whenever
`H > 0`, `S = -Sᴴ`, and `k < (precondSkew H S).krylovBreakdownIdx b_hat`, there exist `V_next` and
`T_ext` satisfying `IsHLanczosDecomp H S b_hat k V_next T_ext`. -/
theorem exists_isHLanczosDecomp_of_lt_krylovBreakdownIdx {H S : Matrix I I 𝕜} (hH : H.PosDef)
    (hS : S = -Sᴴ) (b_hat : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : k < (precondSkew H S).krylovBreakdownIdx b_hat) :
    ∃ (V_next : Matrix I (Fin (k + 1)) 𝕜) (T_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜),
      IsHLanczosDecomp H S b_hat k V_next T_ext := by
  let R := CFC.sqrt H
  let J := symmetrizedSkew H S
  let q_hat := R.toEuclideanLin b_hat
  have hR_unit : IsUnit R := isUnit_cfcSqrt_of_posDef hH
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR_unit
  have hR_gram : Rᴴ * R = H := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  have hRK : R * precondSkew H S * R⁻¹ = J := cfcSqrt_mul_precondSkew_mul_inv hH S
  have hm_eq : J.krylovBreakdownIdx q_hat = (precondSkew H S).krylovBreakdownIdx b_hat := by
    rw [← hRK]; exact krylovBreakdownIdx_conj_eq hR_unit b_hat
  obtain ⟨Q_next, T_ext, hQQ, hrange_Q, hq0, hJQ, hT_tri⟩ :=
    euclidean_skew_lanczos_exists (conjTranspose_symmetrizedSkew H hS) q_hat (hm_eq.symm ▸ hk)
  let V_next : Matrix I (Fin (k + 1)) 𝕜 := R⁻¹ * Q_next
  refine ⟨V_next, T_ext, ?_, ?_, ?_, ?_, hT_tri⟩
  · rw [Matrix.isWeightedOrthonormalCols_iff, ← hR_gram]
    have hRV : R * V_next = Q_next := by
      dsimp only [V_next]; rw [← Matrix.mul_assoc, mul_nonsing_inv R hdetR, Matrix.one_mul]
    have hVhR : V_nextᴴ * Rᴴ = Q_nextᴴ := by rw [← conjTranspose_mul, hRV]
    calc V_nextᴴ * (Rᴴ * R) * V_next = (V_nextᴴ * Rᴴ) * (R * V_next) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVhR, hRV, hQQ]
  · have hfirst_V : Matrix.firstCols V_next = R⁻¹ * Matrix.firstCols Q_next :=
      (Matrix.mul_firstCols R⁻¹ Q_next).symm
    have hmap_K : (Module.End.krylovSubspace J.toEuclideanLin q_hat k).map R⁻¹.toEuclideanLin =
        Module.End.krylovSubspace (precondSkew H S).toEuclideanLin b_hat k := by
      have h1 := map_krylovSubspace_conj_eq (M := precondSkew H S) hR_unit b_hat k
      rw [hRK] at h1; rw [← h1, ← Submodule.map_comp]
      have hid : R⁻¹.toEuclideanLin.comp R.toEuclideanLin = LinearMap.id :=
        LinearMap.ext fun x ↦ (inv_toEuclideanLin_cancel hR_unit x).1
      rw [hid, Submodule.map_id]
    rw [hfirst_V, toEuclideanLin, toLpLin_mul_same, ← toEuclideanLin, ← toEuclideanLin,
      LinearMap.range_comp, hrange_Q, hmap_K]
  · rw [Matrix.energyNorm_conjTranspose_mul_self hR_gram.symm]
    have hV_apply : V_next.toEuclideanLin (EuclideanSpace.single 0 1) =
        R⁻¹.toEuclideanLin (Q_next.toEuclideanLin (EuclideanSpace.single 0 1)) := by
      simp only [V_next, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hV_apply, ← map_smul, hq0]; exact (inv_toEuclideanLin_cancel hR_unit b_hat).1
  · rw [precondSkew_eq_inv_cfcSqrt_mul_symmetrizedSkew_mul hH S]
    have hfirst_V : Matrix.firstCols V_next = R⁻¹ * Matrix.firstCols Q_next :=
      (Matrix.mul_firstCols R⁻¹ Q_next).symm
    rw [hfirst_V]
    calc (R⁻¹ * J * R) * (R⁻¹ * Matrix.firstCols Q_next)
        = R⁻¹ * (J * (R * R⁻¹) * Matrix.firstCols Q_next) := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (J * Matrix.firstCols Q_next) := by rw [mul_nonsing_inv R hdetR, Matrix.mul_one]
      _ = V_next * T_ext := by rw [hJQ, ← Matrix.mul_assoc]
end HLanczos

section FinTwoWitnesses
private def witnessH (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 4 else 1
private def witnessS (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then -2 else 0
private lemma witnessH_posDef (𝕜 : Type*) [RCLike 𝕜] : (witnessH 𝕜).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
private lemma witnessS_skew (𝕜 : Type*) [RCLike 𝕜] : witnessS 𝕜 = -(witnessS 𝕜)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessS]
private lemma witnessS_ne_zero (𝕜 : Type*) [RCLike 𝕜] : witnessS 𝕜 ≠ 0 := fun h ↦ by
  have h01 := congr_fun (congr_fun h 0) 1; simp [witnessS] at h01
private lemma witnessH_inv (𝕜 : Type*) [RCLike 𝕜] :
    (witnessH 𝕜)⁻¹ = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (4 : 𝕜)⁻¹ else 1 := by
  apply Matrix.inv_eq_right_inv
  rw [witnessH, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp

private lemma witness_breakdown_eq_two (𝕜 : Type*) [RCLike 𝕜] :
    1 < (precondSkew (witnessH 𝕜) (witnessS 𝕜)).krylovBreakdownIdx
      (EuclideanSpace.single 0 1) := by
  let K := precondSkew (witnessH 𝕜) (witnessS 𝕜)
  let b_hat : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  have hKb : K.toEuclideanLin b_hat = (-2 : 𝕜) • EuclideanSpace.single 1 1 := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [K, b_hat, precondSkew_def, witnessH_inv, witnessS, toEuclideanLin,
      toLpLin_apply, mulVec, dotProduct, EuclideanSpace.single]
  have hli : LinearIndependent 𝕜 ![b_hat, K.toEuclideanLin b_hat] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congr_fun (congr_arg WithLp.ofLp hc) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp hc) 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hKb, b_hat,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_zero,
      Pi.zero_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul,
      ↓reduceIte, mul_one, Fin.isValue, zero_ne_one, mul_zero, add_zero, one_ne_zero,
      zero_add] at h0 h1
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right (neg_ne_zero.mpr two_ne_zero)
    intro j; fin_cases j <;> assumption
  have hsub : Submodule.span 𝕜 (Set.range ![b_hat, K.toEuclideanLin b_hat]) ≤
      Module.End.krylovSubmodule K.toEuclideanLin b_hat := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j
    · exact Module.End.mem_krylovSubmodule_self _ b_hat
    · simpa using Module.End.pow_apply_mem_krylovSubmodule K.toEuclideanLin b_hat 1
  have h2 : 2 ≤ K.krylovBreakdownIdx b_hat := by
    rw [Matrix.krylovBreakdownIdx_def]
    calc 2 = Fintype.card (Fin 2) := by simp
      _ = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range ![b_hat, K.toEuclideanLin b_hat])) :=
          (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank 𝕜 (Module.End.krylovSubmodule K.toEuclideanLin b_hat) :=
          Submodule.finrank_mono hsub
  exact Nat.lt_of_succ_le h2


/-- Positive and negative witnesses for `IsHLanczosDecomp` on `Fin 2` at step `k = 1`. -/
theorem exists_isHLanczosDecomp_and_not_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    (∃ (H S : Matrix (Fin 2) (Fin 2) 𝕜) (b_hat : EuclideanSpace 𝕜 (Fin 2))
        (V_next : Matrix (Fin 2) (Fin 2) 𝕜) (T_ext : Matrix (Fin 2) (Fin 1) 𝕜),
      H.PosDef ∧ S = -Sᴴ ∧ S ≠ 0 ∧ IsHLanczosDecomp H S b_hat 1 V_next T_ext) ∧
    ∃ (H S : Matrix (Fin 2) (Fin 2) 𝕜) (b_hat : EuclideanSpace 𝕜 (Fin 2))
        (V_next : Matrix (Fin 2) (Fin 2) 𝕜) (T_ext : Matrix (Fin 2) (Fin 1) 𝕜),
      H.PosDef ∧ S = -Sᴴ ∧ ¬ IsHLanczosDecomp H S b_hat 1 V_next T_ext := by
  obtain ⟨V_next, T_ext, hL⟩ :=
    exists_isHLanczosDecomp_of_lt_krylovBreakdownIdx (witnessH_posDef 𝕜) (witnessS_skew 𝕜)
      (EuclideanSpace.single 0 1) (witness_breakdown_eq_two 𝕜)
  refine ⟨⟨witnessH 𝕜, witnessS 𝕜, EuclideanSpace.single 0 1, V_next, T_ext,
    witnessH_posDef 𝕜, witnessS_skew 𝕜, witnessS_ne_zero 𝕜, hL⟩,
    ⟨witnessH 𝕜, witnessS 𝕜, 0, 0, 0, witnessH_posDef 𝕜, witnessS_skew 𝕜, fun h ↦ ?_⟩⟩
  have h00 := congr_fun (congr_fun ((Matrix.isWeightedOrthonormalCols_iff _ _).mp h.1) 0) 0
  simp at h00

/-- Comprehensive `Fin 2` non-vacuity witness over `ℂ` exhibiting `H > 0`, `S = -Sᴴ ≠ 0`, HSS
contraction and convergence, `H`-skew-adjointness of `K`, `H`-unitary diagonalization, and
`IsHLanczosDecomp`. -/
theorem exists_hss_and_krylov_witness_fin_two :
    ∃ (H S : Matrix (Fin 2) (Fin 2) ℂ) (b b_hat : EuclideanSpace ℂ (Fin 2))
      (Y : Matrix (Fin 2) (Fin 2) ℂ) (ω : Fin 2 → ℝ)
      (V_next : Matrix (Fin 2) (Fin 2) ℂ) (T_ext : Matrix (Fin 2) (Fin 1) ℂ),
      H.PosDef ∧ S = -Sᴴ ∧ S ≠ 0 ∧ ‖hssSimMatrix H S 1‖ < 1 ∧
        spectralRadius ℂ (hssIterMatrix H S 1) < 1 ∧
        (∀ x₀ : EuclideanSpace ℂ (Fin 2),
          Tendsto (fun k : ℕ ↦ (hssStep H S 1 b)^[k] x₀) atTop
            (nhds ((H + S)⁻¹.toEuclideanLin b))) ∧
        hAdjoint H (precondSkew H S) = -precondSkew H S ∧
        IsUnit Y ∧ H.IsWeightedOrthonormalCols Y ∧
        precondSkew H S = Y * diagonal (fun i ↦ Complex.I * (ω i : ℂ)) * Y⁻¹ ∧
        IsHLanczosDecomp H S b_hat 1 V_next T_ext := by
  let H := witnessH ℂ; let S := witnessS ℂ
  let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hH : H.PosDef := witnessH_posDef ℂ
  have hS : S = -Sᴴ := witnessS_skew ℂ
  obtain ⟨Y, ω, hY_unit, hY_ortho, -, hK_diag, -, -, -⟩ :=
    exists_hUnitary_diagonalization_precondSkew hH hS
  obtain ⟨V_next, T_ext, hL⟩ :=
    exists_isHLanczosDecomp_of_lt_krylovBreakdownIdx hH hS b (witness_breakdown_eq_two ℂ)
  exact ⟨H, S, b, b, Y, ω, V_next, T_ext, hH, hS, witnessS_ne_zero ℂ,
    l2_opNorm_hssSimMatrix_lt_one hH hS zero_lt_one,
    spectralRadius_hssIterMatrix_lt_one hH hS zero_lt_one,
    fun x₀ ↦ tendsto_hssStep_iterate hH hS zero_lt_one b x₀,
    hAdjoint_precondSkew hH hS, hY_unit, hY_ortho, hK_diag, hL⟩
end FinTwoWitnesses
end Papers.arxiv_2111_05616
