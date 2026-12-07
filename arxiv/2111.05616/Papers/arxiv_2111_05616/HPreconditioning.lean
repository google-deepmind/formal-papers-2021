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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES

import Papers.arxiv_2111_05616.HSSIteration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Left-Preconditioned `I + K` System, `H`-Adjoint, `H`-Normal(1), and `H`-Unitary Diagonalization

Formalizes the left-preconditioned system $(I + K) x = \hat{b}$ ($K = H^{-1} S$,
$\hat{b} = H^{-1} b$) in Section 5 of `arXiv:2111.05616v3`: equivalence with $(H + S) x = b$,
Krylov subspace coincidence $\mathcal{K}_k(H^{-1}(H + S), \hat{b}) =
\mathcal{K}_k(I + K, \hat{b}) = \mathcal{K}_k(K, \hat{b})$, the $H$-adjoint
$H^{-1} M^* H$, $H$-skew-adjointness $H^{-1} K^* H = -K$, `IsHNormalOne`, symmetric
preconditioning $H^{-1/2} S H^{-1/2}$, simultaneous $H$-unitary diagonalization of $K$ and
$I + K$ over $\mathbb{C}$ with pure-imaginary spectrum, and `Fin 2` witnesses.

## Main declarations

- `precondSkew`, `precondRhs`, `mul_one_add_precondSkew`, `inv_mul_add_eq_one_add_precondSkew`,
  `toEuclideanLin_add_eq_iff_one_add_precondSkew`, `isUnit_one_add_precondSkew`.
- `krylovSubspace_smul_one_add_smul_eq`, `krylovSubspace_one_add_eq`,
  `krylovSubspace_inv_mul_add_eq_one_add_precondSkew`, `krylovSubspace_inv_mul_add_eq_precondSkew`.
- `hAdjoint`, `hAdjoint_hAdjoint`, `weightedInner_toEuclideanLin_left`,
  `weightedInner_toEuclideanLin_right`, `hAdjoint_precondSkew`, `IsHNormalOne`,
  `isHNormalOne_iff_exists_ne_zero`, `IsHNormalOne.commute`, `isHNormalOne_precondSkew`,
  `isHNormalOne_one_add_precondSkew`.
- `symmetrizedSkew`, `conjTranspose_symmetrizedSkew`, `cfcSqrt_mul_precondSkew_mul_inv`,
  `precondSkew_eq_inv_cfcSqrt_mul_symmetrizedSkew_mul`,
  `exists_hUnitary_diagonalization_precondSkew`, `exists_isHNormalOne_and_not_fin_two`.

## Source correspondence

- `glms.tex`, Section 5,
  lines 701--712 (equation (5.1), $H$-adjoint, $H$-normal(1)), 743, 805, and 845.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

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

section PrecondAndAdjoint
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Left-preconditioned skew-symmetric/skew-Hermitian operator $K = H^{-1} S$. -/
noncomputable def precondSkew (H S : Matrix I I 𝕜) : Matrix I I 𝕜 := H⁻¹ * S
/-- Definitional formula for `precondSkew`. -/
theorem precondSkew_def (H S : Matrix I I 𝕜) : precondSkew H S = H⁻¹ * S := by rfl
/-- At `S = 0`, `precondSkew H 0` vanishes. -/
@[simp, grind =] theorem precondSkew_zero_right (H : Matrix I I 𝕜) : precondSkew H 0 = 0 := by
  simp [precondSkew_def]
/-- With identity preconditioner `H = 1`, `precondSkew 1 S` equals `S`. -/
@[simp, grind =] theorem precondSkew_one_left (S : Matrix I I 𝕜) : precondSkew 1 S = S := by
  simp [precondSkew_def]

/-- Left-preconditioned right-hand side $\hat{b} = H^{-1} b$. -/
noncomputable def precondRhs (H : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I :=
  H⁻¹.toEuclideanLin b
/-- Definitional formula for `precondRhs`. -/
theorem precondRhs_def (H : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) :
    precondRhs H b = H⁻¹.toEuclideanLin b := by rfl
/-- At `b = 0`, `precondRhs H 0` vanishes. -/
@[simp, grind =] theorem precondRhs_zero (H : Matrix I I 𝕜) : precondRhs H 0 = 0 := by
  simp [precondRhs_def]
/-- With identity preconditioner `H = 1`, `precondRhs 1 b` equals `b`. -/
@[simp, grind =] theorem precondRhs_one (b : EuclideanSpace 𝕜 I) : precondRhs 1 b = b := by
  simp [precondRhs_def, toEuclideanLin]

/-- When `H` is nonsingular, $H (I + K) = H + S$. -/
theorem mul_one_add_precondSkew {H : Matrix I I 𝕜} (hH : IsUnit H) (S : Matrix I I 𝕜) :
    H * (1 + precondSkew H S) = H + S := by
  rw [precondSkew_def, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
    mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH), Matrix.one_mul]

/-- When `H` is nonsingular, $H^{-1} (H + S) = I + K$. -/
theorem inv_mul_add_eq_one_add_precondSkew {H : Matrix I I 𝕜} (hH : IsUnit H)
    (S : Matrix I I 𝕜) : H⁻¹ * (H + S) = 1 + precondSkew H S := by
  rw [Matrix.mul_add, nonsing_inv_mul H (H.isUnit_iff_isUnit_det.mp hH), precondSkew_def]

/-- Equivalence $(H + S) x = b \iff (I + K) x = \hat{b}$ when `H` is nonsingular. -/
theorem toEuclideanLin_add_eq_iff_one_add_precondSkew {H : Matrix I I 𝕜} (hH : IsUnit H)
    (S : Matrix I I 𝕜) (x b : EuclideanSpace 𝕜 I) :
    (H + S).toEuclideanLin x = b ↔
      (1 + precondSkew H S).toEuclideanLin x = precondRhs H b := by
  rw [← inv_mul_add_eq_one_add_precondSkew hH S, precondRhs_def]
  refine ⟨fun h ↦ by rw [← h, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply], fun h ↦ ?_⟩
  have h' := congr_arg H.toEuclideanLin h
  have hmul : H.toEuclideanLin ((H⁻¹ * (H + S)).toEuclideanLin x) = (H + S).toEuclideanLin x := by
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin,
      (inv_toEuclideanLin_cancel hH _).2]
  rwa [hmul, (inv_toEuclideanLin_cancel hH b).2] at h'

/-- When `H > 0` and `S = -Sᴴ`, `1 + precondSkew H S` is nonsingular. -/
theorem isUnit_one_add_precondSkew {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ) :
    IsUnit (1 + precondSkew H S) := by
  rw [← inv_mul_add_eq_one_add_precondSkew hH.isUnit S]
  exact (Matrix.isUnit_nonsing_inv_iff.mpr hH.isUnit).mul
    (isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS)

private lemma krylovSubspace_smul_one_add_smul_le (M : Matrix I I 𝕜) (α c : 𝕜)
    (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    Module.End.krylovSubspace (α • (1 : Matrix I I 𝕜) + c • M).toEuclideanLin v k ≤
      Module.End.krylovSubspace M.toEuclideanLin v k := by
  intro x hx
  obtain ⟨p, hp_deg, rfl⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hx
  let lin : 𝕜[X] := C α + C c * X
  have hlin_deg : lin.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  let q : 𝕜[X] := p.comp lin
  have hq_deg : q ∈ Polynomial.degreeLT 𝕜 k := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [q, zero_comp]
    · obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (mt degree_eq_bot.mp hp0)
      have hdk : d < k := WithBot.coe_lt_coe.mp (hd ▸ Polynomial.mem_degreeLT.mp hp_deg)
      have hnat : p.natDegree = d := natDegree_eq_of_degree_eq_some hd.symm
      have hcomp_deg : q.natDegree ≤ d := by
        rw [show q.natDegree = p.natDegree * lin.natDegree from natDegree_comp, hnat]
        exact (Nat.mul_le_mul_left d hlin_deg).trans (Nat.mul_one d).le
      exact Polynomial.mem_degreeLT.mpr
        (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))
  have haeval_lin : aeval M.toEuclideanLin lin =
      (α • (1 : Matrix I I 𝕜) + c • M).toEuclideanLin := by
    ext w; simp [lin, Algebra.algebraMap_eq_smul_one, toEuclideanLin]
  exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr
    ⟨q, hq_deg, by rw [show q = p.comp lin from rfl, aeval_comp, haeval_lin]⟩

/-- Shift-and-scale invariance of order-`k` Krylov subspaces for `c ≠ 0`. -/
theorem krylovSubspace_smul_one_add_smul_eq (M : Matrix I I 𝕜) (α : 𝕜) {c : 𝕜} (hc : c ≠ 0)
    (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    Module.End.krylovSubspace (α • (1 : Matrix I I 𝕜) + c • M).toEuclideanLin v k =
      Module.End.krylovSubspace M.toEuclideanLin v k := by
  refine le_antisymm (krylovSubspace_smul_one_add_smul_le M α c v k) ?_
  have hrev : M = (-c⁻¹ * α) • (1 : Matrix I I 𝕜) + c⁻¹ • (α • (1 : Matrix I I 𝕜) + c • M) := by
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, ← add_assoc, ← add_smul]
    simp [neg_mul]
  conv_lhs => rw [hrev]
  exact krylovSubspace_smul_one_add_smul_le _ (-c⁻¹ * α) c⁻¹ v k
/-- Shift invariance of order-`k` Krylov subspaces:
`krylovSubspace (1 + M).toEuclideanLin v k = krylovSubspace M.toEuclideanLin v k`. -/
theorem krylovSubspace_one_add_eq (M : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    Module.End.krylovSubspace (1 + M).toEuclideanLin v k =
      Module.End.krylovSubspace M.toEuclideanLin v k := by
  simpa using krylovSubspace_smul_one_add_smul_eq M 1 one_ne_zero v k
/-- When `IsUnit H`, $\mathcal{K}_k(H^{-1}(H + S), \hat{b}) = \mathcal{K}_k(I + K, \hat{b})$. -/
theorem krylovSubspace_inv_mul_add_eq_one_add_precondSkew {H : Matrix I I 𝕜} (hH : IsUnit H)
    (S : Matrix I I 𝕜) (b_hat : EuclideanSpace 𝕜 I) (k : ℕ) :
    Module.End.krylovSubspace (H⁻¹ * (H + S)).toEuclideanLin b_hat k =
      Module.End.krylovSubspace (1 + precondSkew H S).toEuclideanLin b_hat k := by
  rw [inv_mul_add_eq_one_add_precondSkew hH S]
/-- When `IsUnit H`, $\mathcal{K}_k(H^{-1}(H + S), \hat{b}) = \mathcal{K}_k(K, \hat{b})$. -/
theorem krylovSubspace_inv_mul_add_eq_precondSkew {H : Matrix I I 𝕜} (hH : IsUnit H)
    (S : Matrix I I 𝕜) (b_hat : EuclideanSpace 𝕜 I) (k : ℕ) :
    Module.End.krylovSubspace (H⁻¹ * (H + S)).toEuclideanLin b_hat k =
      Module.End.krylovSubspace (precondSkew H S).toEuclideanLin b_hat k := by
  rw [krylovSubspace_inv_mul_add_eq_one_add_precondSkew hH S b_hat k, krylovSubspace_one_add_eq]

/-- The $H$-adjoint $M^{[*]} = H^{-1} M^* H$ with respect to `H.weightedInner`. -/
noncomputable def hAdjoint (H M : Matrix I I 𝕜) : Matrix I I 𝕜 := H⁻¹ * Mᴴ * H
/-- Definitional formula for `hAdjoint`. -/
theorem hAdjoint_def (H M : Matrix I I 𝕜) : hAdjoint H M = H⁻¹ * Mᴴ * H := by rfl
/-- The `H`-adjoint of `0` is `0`. -/
@[simp, grind =] theorem hAdjoint_zero_right (H : Matrix I I 𝕜) : hAdjoint H 0 = 0 := by
  simp [hAdjoint_def]
/-- With `H = 1`, `hAdjoint 1 M = Mᴴ`. -/
@[simp, grind =] theorem hAdjoint_one_left (M : Matrix I I 𝕜) : hAdjoint 1 M = Mᴴ := by
  simp [hAdjoint_def]
/-- When `H` is nonsingular, `hAdjoint H 1 = 1`. -/
theorem hAdjoint_one_right {H : Matrix I I 𝕜} (hH : IsUnit H) : hAdjoint H 1 = 1 := by
  rw [hAdjoint_def, conjTranspose_one, Matrix.mul_one,
    nonsing_inv_mul H (H.isUnit_iff_isUnit_det.mp hH)]
/-- Additivity of `hAdjoint H`. -/
theorem hAdjoint_add (H M N : Matrix I I 𝕜) :
    hAdjoint H (M + N) = hAdjoint H M + hAdjoint H N := by
  rw [hAdjoint_def, hAdjoint_def, hAdjoint_def, conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
/-- Conjugate-linearity of `hAdjoint H` under scalar multiplication. -/
theorem hAdjoint_smul (H : Matrix I I 𝕜) (c : 𝕜) (M : Matrix I I 𝕜) :
    hAdjoint H (c • M) = star c • hAdjoint H M := by
  rw [hAdjoint_def, hAdjoint_def, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Involution of `hAdjoint` when `H` is Hermitian and nonsingular. -/
theorem hAdjoint_hAdjoint {H : Matrix I I 𝕜} (hH_herm : H.IsHermitian) (hH_unit : IsUnit H)
    (M : Matrix I I 𝕜) : hAdjoint H (hAdjoint H M) = M := by
  have hd : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH_unit
  rw [hAdjoint_def, hAdjoint_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hH_herm.eq]
  calc H⁻¹ * (H * (M * H⁻¹)) * H = (H⁻¹ * H) * M * (H⁻¹ * H) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [nonsing_inv_mul H hd, Matrix.one_mul, Matrix.mul_one]

/-- Left adjointness $\langle M x, y \rangle_H = \langle x, (H^{-1} M^* H) y \rangle_H$
under `IsUnit H`. -/
theorem weightedInner_toEuclideanLin_left {H : Matrix I I 𝕜} (hH : IsUnit H)
    (M : Matrix I I 𝕜) (x y : EuclideanSpace 𝕜 I) :
    H.weightedInner (M.toEuclideanLin x) y =
      H.weightedInner x ((hAdjoint H M).toEuclideanLin y) := by
  have hd : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH
  rw [Matrix.weightedInner_def, Matrix.weightedInner_def, hAdjoint_def,
    ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
  have hmul : Mᴴ.toEuclideanLin (H.toEuclideanLin y) =
      H.toEuclideanLin ((H⁻¹ * Mᴴ * H).toEuclideanLin y) := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
      mul_nonsing_inv H hd, Matrix.one_mul]
  rw [hmul]

/-- Right adjointness $\langle x, M y \rangle_H = \langle (H^{-1} M^* H) x, y \rangle_H$. -/
theorem weightedInner_toEuclideanLin_right {H : Matrix I I 𝕜} (hH_herm : H.IsHermitian)
    (hH_unit : IsUnit H) (M : Matrix I I 𝕜) (x y : EuclideanSpace 𝕜 I) :
    H.weightedInner x (M.toEuclideanLin y) =
      H.weightedInner ((hAdjoint H M).toEuclideanLin x) y := by
  rw [weightedInner_toEuclideanLin_left hH_unit (hAdjoint H M) x y,
    hAdjoint_hAdjoint hH_herm hH_unit M]

/-- $H$-skew-adjointness $H^{-1} K^* H = -K$ for $H > 0$ and $S = -S^*$. -/
theorem hAdjoint_precondSkew {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ) :
    hAdjoint H (precondSkew H S) = -precondSkew H S := by
  have hd : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  rw [hAdjoint_def, precondSkew_def, conjTranspose_mul, conjTranspose_nonsing_inv,
    hH.isHermitian.eq, conjTranspose_eq_neg_of_eq_neg hS]
  calc H⁻¹ * (-S * H⁻¹) * H = -(H⁻¹ * S * (H⁻¹ * H)) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = -precondSkew H S := by rw [nonsing_inv_mul H hd, Matrix.mul_one, precondSkew_def]

/-- A matrix $M$ is **$H$-normal(1)** if $H^{-1} M^* H = c_0 I + c_1 M$ for some $c_0, c_1$. -/
def IsHNormalOne (H M : Matrix I I 𝕜) : Prop :=
  ∃ c₀ c₁ : 𝕜, hAdjoint H M = c₀ • 1 + c₁ • M
/-- Definitional formula for `IsHNormalOne`. -/
theorem isHNormalOne_def (H M : Matrix I I 𝕜) :
    IsHNormalOne H M ↔ ∃ c₀ c₁ : 𝕜, hAdjoint H M = c₀ • 1 + c₁ • M := by rfl
/-- Simplification characterization of `IsHNormalOne`. -/
@[simp, grind =] theorem isHNormalOne_iff {H M : Matrix I I 𝕜} :
    IsHNormalOne H M ↔ ∃ c₀ c₁ : 𝕜, hAdjoint H M = c₀ • 1 + c₁ • M := by rfl

/-- When `H` is Hermitian and nonsingular, `IsHNormalOne H M` admits a witness with `c₁ ≠ 0`. -/
theorem isHNormalOne_iff_exists_ne_zero {H : Matrix I I 𝕜} (hH_herm : H.IsHermitian)
    (hH_unit : IsUnit H) {M : Matrix I I 𝕜} :
    IsHNormalOne H M ↔ ∃ c₀ c₁ : 𝕜, c₁ ≠ 0 ∧ hAdjoint H M = c₀ • 1 + c₁ • M := by
  refine ⟨?_, fun ⟨c₀, c₁, _, h⟩ ↦ ⟨c₀, c₁, h⟩⟩
  rintro ⟨c₀, c₁, hM⟩
  rcases eq_or_ne c₁ 0 with rfl | hc₁
  · rw [zero_smul, add_zero] at hM
    have hM_eq : M = star c₀ • (1 : Matrix I I 𝕜) := by
      calc M = hAdjoint H (hAdjoint H M) := (hAdjoint_hAdjoint hH_herm hH_unit M).symm
        _ = star c₀ • 1 := by rw [hM, hAdjoint_smul, hAdjoint_one_right hH_unit]
    exact ⟨c₀ - star c₀, 1, one_ne_zero, by rw [hM, hM_eq, one_smul, sub_smul, sub_add_cancel]⟩
  · exact ⟨c₀, c₁, hc₁, hM⟩

/-- Every `H`-normal(1) matrix commutes with its `H`-adjoint. -/
theorem IsHNormalOne.commute {H M : Matrix I I 𝕜} (h : IsHNormalOne H M) :
    Commute M (hAdjoint H M) := by
  rcases h with ⟨c₀, c₁, hM⟩
  rw [hM]; exact ((Commute.one_right M).smul_right c₀).add_right ((Commute.refl M).smul_right c₁)

/-- For `H > 0` and `S = -Sᴴ`, `precondSkew H S` is `H`-normal(1). -/
theorem isHNormalOne_precondSkew {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ) :
    IsHNormalOne H (precondSkew H S) :=
  ⟨0, -1, by rw [hAdjoint_precondSkew hH hS, zero_smul, zero_add, neg_one_smul]⟩

/-- For `H > 0` and `S = -Sᴴ`, `1 + precondSkew H S` is `H`-normal(1). -/
theorem isHNormalOne_one_add_precondSkew {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ) :
    IsHNormalOne H (1 + precondSkew H S) := by
  refine ⟨2, -1, ?_⟩
  rw [hAdjoint_add, hAdjoint_one_right hH.isUnit, hAdjoint_precondSkew hH hS]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring

/-- Symmetrically preconditioned skew-Hermitian matrix $J = H^{-1/2} S H^{-1/2}$. -/
noncomputable def symmetrizedSkew (H S : Matrix I I 𝕜) : Matrix I I 𝕜 :=
  (CFC.sqrt H)⁻¹ * S * (CFC.sqrt H)⁻¹
/-- Definitional formula for `symmetrizedSkew`. -/
theorem symmetrizedSkew_def (H S : Matrix I I 𝕜) :
    symmetrizedSkew H S = (CFC.sqrt H)⁻¹ * S * (CFC.sqrt H)⁻¹ := by rfl
/-- At `S = 0`, `symmetrizedSkew H 0` vanishes. -/
@[simp, grind =] theorem symmetrizedSkew_zero_right (H : Matrix I I 𝕜) :
    symmetrizedSkew H 0 = 0 := by simp [symmetrizedSkew_def]
/-- With `H = 1`, `symmetrizedSkew 1 S = S`. -/
@[simp, grind =] theorem symmetrizedSkew_one_left (S : Matrix I I 𝕜) :
    symmetrizedSkew 1 S = S := by simp [symmetrizedSkew_def]

/-- Whenever `S = -Sᴴ`, `(symmetrizedSkew H S)ᴴ = -symmetrizedSkew H S`. -/
theorem conjTranspose_symmetrizedSkew (H : Matrix I I 𝕜) {S : Matrix I I 𝕜} (hS : S = -Sᴴ) :
    (symmetrizedSkew H S)ᴴ = -symmetrizedSkew H S := by
  have hRh : (CFC.sqrt H).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hR : ((CFC.sqrt H)⁻¹)ᴴ = (CFC.sqrt H)⁻¹ := by rw [conjTranspose_nonsing_inv, hRh.eq]
  rw [symmetrizedSkew_def, conjTranspose_mul, conjTranspose_mul, hR,
    conjTranspose_eq_neg_of_eq_neg hS]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Similarity transformation $H^{1/2} K H^{-1/2} = H^{-1/2} S H^{-1/2}$ for $H > 0$. -/
theorem cfcSqrt_mul_precondSkew_mul_inv {H : Matrix I I 𝕜} (hH : H.PosDef) (S : Matrix I I 𝕜) :
    CFC.sqrt H * precondSkew H S * (CFC.sqrt H)⁻¹ = symmetrizedSkew H S := by
  set R := CFC.sqrt H
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hH)
  have hH_inv : H⁻¹ = R⁻¹ * R⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg, Matrix.mul_inv_rev]
  rw [precondSkew_def, hH_inv, symmetrizedSkew_def]
  calc R * (R⁻¹ * R⁻¹ * S) * R⁻¹ = (R * R⁻¹) * R⁻¹ * S * R⁻¹ := by simp only [Matrix.mul_assoc]
    _ = R⁻¹ * S * R⁻¹ := by rw [mul_nonsing_inv R hdetR, Matrix.one_mul]

/-- Inverse similarity factorization $K = H^{-1/2} (H^{-1/2} S H^{-1/2}) H^{1/2}$ for $H > 0$. -/
theorem precondSkew_eq_inv_cfcSqrt_mul_symmetrizedSkew_mul {H : Matrix I I 𝕜} (hH : H.PosDef)
    (S : Matrix I I 𝕜) :
    precondSkew H S = (CFC.sqrt H)⁻¹ * symmetrizedSkew H S * CFC.sqrt H := by
  set R := CFC.sqrt H
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hH)
  rw [← cfcSqrt_mul_precondSkew_mul_inv hH S]
  calc precondSkew H S = (R⁻¹ * R) * precondSkew H S * (R⁻¹ * R) := by
        rw [nonsing_inv_mul R hdetR, Matrix.one_mul, Matrix.mul_one]
    _ = R⁻¹ * (R * precondSkew H S * R⁻¹) * R := by simp only [Matrix.mul_assoc]
end PrecondAndAdjoint

section ComplexHUnitaryDiag
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma spectrum_diagonal_eq_range (d : I → ℂ) :
    spectrum ℂ (diagonal d) = Set.range d := by
  ext μ; rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have hsub : algebraMap ℂ (Matrix I I ℂ) μ - diagonal d = diagonal (fun i ↦ μ - d i) := by
    ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  rw [hsub, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  push Not; simp [sub_eq_zero, eq_comm]

private lemma spectrum_conj_eq {Y M : Matrix I I ℂ} (hY : IsUnit Y) :
    spectrum ℂ (Y * M * Y⁻¹) = spectrum ℂ M := by
  have hd : IsUnit Y.det := Y.isUnit_iff_isUnit_det.mp hY
  ext μ; simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have hfac : algebraMap ℂ (Matrix I I ℂ) μ - Y * M * Y⁻¹ =
      Y * (algebraMap ℂ (Matrix I I ℂ) μ - M) * Y⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, mul_nonsing_inv Y hd]
  rw [hfac, det_mul, det_mul, mul_right_comm, ← det_mul, mul_nonsing_inv Y hd, det_one, one_mul]

/-- **$H$-unitary spectral diagonalization and pure-imaginary spectrum of $K = H^{-1} S$**:
over $\mathbb{C}$, when $H > 0$ and $S = -S^*$, there exist an $H$-orthonormal eigenvector matrix
`Y` and real frequencies `ω : I → ℝ` simultaneously diagonalizing $K$ and $I + K$ with
$H^{1/2} Y \in U(I)$, $|\omega_i| \le \|H^{-1/2} S H^{-1/2}\|_2$, and
$\sigma(K) \subseteq i\mathbb{R}$. -/
theorem exists_hUnitary_diagonalization_precondSkew {H S : Matrix I I ℂ} (hH : H.PosDef)
    (hS : S = -Sᴴ) :
    ∃ (Y : Matrix I I ℂ) (ω : I → ℝ),
      IsUnit Y ∧ H.IsWeightedOrthonormalCols Y ∧ CFC.sqrt H * Y ∈ unitaryGroup I ℂ ∧
        precondSkew H S = Y * diagonal (fun i ↦ Complex.I * (ω i : ℂ)) * Y⁻¹ ∧
        1 + precondSkew H S = Y * diagonal (fun i ↦ 1 + Complex.I * (ω i : ℂ)) * Y⁻¹ ∧
        (∀ i : I, |ω i| ≤ ‖symmetrizedSkew H S‖) ∧
        ∀ μ ∈ spectrum ℂ (precondSkew H S), μ.re = 0 ∧ ∃ i : I, μ = Complex.I * (ω i : ℂ) := by
  let R := CFC.sqrt H
  let B : Matrix I I ℂ := (-Complex.I) • symmetrizedSkew H S
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_symmetrizedSkew H hS]
    ext i j; simp [B]
  let U := hB.eigenvectorUnitary
  let ω : I → ℝ := hB.eigenvalues
  let Y : Matrix I I ℂ := R⁻¹ * (U : Matrix I I ℂ)
  have hR_unit : IsUnit R := isUnit_cfcSqrt_of_posDef hH
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR_unit
  have hRh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hRR : R * R = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hY_unit : IsUnit Y := (Matrix.isUnit_nonsing_inv_iff.mpr hR_unit).mul Unitary.isUnit_coe
  have hdetY : IsUnit Y.det := Y.isUnit_iff_isUnit_det.mp hY_unit
  have hRY : R * Y = (U : Matrix I I ℂ) := by
    dsimp only [Y]; rw [← Matrix.mul_assoc, mul_nonsing_inv R hdetR, Matrix.one_mul]
  have hY_ortho : H.IsWeightedOrthonormalCols Y := by
    rw [Matrix.isWeightedOrthonormalCols_iff, ← hRR]
    have hYhR : Yᴴ * R = ((star U : unitaryGroup I ℂ) : Matrix I I ℂ) := by
      have hc := congr_arg Matrix.conjTranspose hRY
      rwa [conjTranspose_mul, hRh.eq] at hc
    calc Yᴴ * (R * R) * Y = (Yᴴ * R) * (R * Y) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hYhR, hRY]; exact Unitary.coe_star_mul_self U
  have hY_inv : Y⁻¹ = ((star U : unitaryGroup I ℂ) : Matrix I I ℂ) * R := by
    apply Matrix.inv_eq_right_inv
    calc R⁻¹ * (U : Matrix I I ℂ) * (((star U : unitaryGroup I ℂ) : Matrix I I ℂ) * R)
        = R⁻¹ * ((U : Matrix I I ℂ) * ((star U : unitaryGroup I ℂ) : Matrix I I ℂ)) * R := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Unitary.coe_mul_star_self U, Matrix.mul_one, nonsing_inv_mul R hdetR]
  have hsymm_diag : symmetrizedSkew H S =
      (U : Matrix I I ℂ) * diagonal (fun i ↦ Complex.I * (ω i : ℂ)) *
        ((star U : unitaryGroup I ℂ) : Matrix I I ℂ) := by
    have hIB : Complex.I • B = symmetrizedSkew H S := by
      dsimp only [B]; rw [smul_smul, show Complex.I * -Complex.I = (1 : ℂ) by simp, one_smul]
    have hB_spec : B = (U : Matrix I I ℂ) * diagonal (fun i ↦ (ω i : ℂ)) *
        ((star U : unitaryGroup I ℂ) : Matrix I I ℂ) := hB.spectral_theorem.trans rfl
    rw [← hIB, hB_spec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl
  have hK_diag : precondSkew H S = Y * diagonal (fun i ↦ Complex.I * (ω i : ℂ)) * Y⁻¹ := by
    rw [precondSkew_eq_inv_cfcSqrt_mul_symmetrizedSkew_mul hH S, hsymm_diag, hY_inv]
    simp only [Y, R, Matrix.mul_assoc]
  have h1K_diag : 1 + precondSkew H S =
      Y * diagonal (fun i ↦ 1 + Complex.I * (ω i : ℂ)) * Y⁻¹ := by
    have hdiag_add : diagonal (fun i ↦ 1 + Complex.I * (ω i : ℂ)) =
        1 + diagonal (fun i ↦ Complex.I * (ω i : ℂ)) := by rw [← diagonal_one, ← diagonal_add]
    rw [hdiag_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, mul_nonsing_inv Y hdetY,
      ← hK_diag]
  have hω_bound : ∀ i : I, |ω i| ≤ ‖symmetrizedSkew H S‖ := fun i ↦ by
    have hnormB : ‖B‖ = ‖symmetrizedSkew H S‖ := by
      dsimp only [B]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    rw [← hnormB, hB.l2_opNorm_eq_norm_eigenvalues, ← Real.norm_eq_abs]
    exact norm_le_pi_norm ω i
  have hspec_eq : spectrum ℂ (precondSkew H S) = Set.range (fun i : I ↦ Complex.I * (ω i : ℂ)) := by
    rw [hK_diag, spectrum_conj_eq hY_unit, spectrum_diagonal_eq_range]
  refine ⟨Y, ω, hY_unit, hY_ortho, by rw [hRY]; exact U.2, hK_diag, h1K_diag, hω_bound,
    fun μ hμ ↦ ?_⟩
  rw [hspec_eq] at hμ; rcases hμ with ⟨i, rfl⟩; exact ⟨by simp, ⟨i, rfl⟩⟩
end ComplexHUnitaryDiag

section FinTwoHNormalWitness
private def witnessH (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 4 else 1
private def witnessS (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then -2 else 0
private lemma witnessH_posDef (𝕜 : Type*) [RCLike 𝕜] : (witnessH 𝕜).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
private lemma witnessS_skew (𝕜 : Type*) [RCLike 𝕜] : witnessS 𝕜 = -(witnessS 𝕜)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessS]
private lemma witnessH_inv (𝕜 : Type*) [RCLike 𝕜] :
    (witnessH 𝕜)⁻¹ = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (4 : 𝕜)⁻¹ else 1 := by
  apply Matrix.inv_eq_right_inv
  rw [witnessH, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp
private lemma witnessK_ne_neg_conjTranspose (𝕜 : Type*) [RCLike 𝕜] :
    precondSkew (witnessH 𝕜) (witnessS 𝕜) ≠ -(precondSkew (witnessH 𝕜) (witnessS 𝕜))ᴴ := by
  intro h; have h01 := congr_fun (congr_fun h 0) 1
  simp only [precondSkew_def, witnessH_inv, witnessS, Matrix.mul_apply, Fin.sum_univ_two,
    diagonal_apply, Matrix.of_apply, Matrix.neg_apply, conjTranspose_apply] at h01
  norm_num at h01
/-- Positive and negative witnesses for `IsHNormalOne` on `Fin 2`. -/
theorem exists_isHNormalOne_and_not_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    (∃ H M : Matrix (Fin 2) (Fin 2) 𝕜,
      H.PosDef ∧ M ≠ 0 ∧ M ≠ -Mᴴ ∧ IsHNormalOne H M) ∧
    ∃ H M : Matrix (Fin 2) (Fin 2) 𝕜, H.PosDef ∧ ¬ IsHNormalOne H M := by
  refine ⟨⟨witnessH 𝕜, precondSkew (witnessH 𝕜) (witnessS 𝕜), witnessH_posDef 𝕜, ?_,
    witnessK_ne_neg_conjTranspose 𝕜,
    isHNormalOne_precondSkew (witnessH_posDef 𝕜) (witnessS_skew 𝕜)⟩,
    ⟨1, Matrix.single 0 1 1, Matrix.PosDef.one, fun hN ↦ ?_⟩⟩
  · intro h0; have hK := witnessK_ne_neg_conjTranspose 𝕜; rw [h0] at hK; simp at hK
  · have hcomm := hN.commute.eq; rw [hAdjoint_one_left] at hcomm
    have h00 := congr_fun (congr_fun hcomm 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end FinTwoHNormalWitness
end Papers.arxiv_2111_05616
