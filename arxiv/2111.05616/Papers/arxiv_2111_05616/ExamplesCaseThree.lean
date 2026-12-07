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

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2111_05616.StaircaseIndex

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Linear dHDAE Cases: Case 3 (Index 2), Quasi-Stationary Poroelasticity, and Unstabilized Stokes

Formalization under standard Lean axioms of Section 3 Case 3 (index 2), Example 3.5
(equation (3.6)), and Example 3.6
(equation (3.7)) for Candan Güdücü, Jörg Liesen, Volker
Mehrmann, and Daniel B. Szyld, *On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
Arising from Dissipative Hamiltonian DAEs* (`arXiv:2111.05616v3`):

1. **Example 3.5**: full row rank of `[D^*  -A]`, `quasiStationaryPoroDHDAE`,
   constructive Householder QR reduction (`exists_staircaseForm_quasiStationaryPoroDHDAE`),
   regularity and index 2 (`isRegular_quasiStationaryPoroDHDAE`,
   `diffIndex_quasiStationaryPoroDHDAE`), and `Fin 1` non-vacuity witness.
2. **Example 3.6 (equation (3.7))**: dimension inequality
   `card_le_of_injective_mulVec`, `stokesUnstabDHDAE`, constructive SVD staircase reduction
   (`exists_stokesUnstab_svd_staircase`), regularity and index 2, and `Fin 2 ⊕ Fin 1` witness
   showing `midpointHermPart τ` is never positive definite.

## Source correspondence

- `glms.tex`: Section 3 Case 3, lines 393--431.
-/

public section

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2111_05616

section CaseThreeHelpers

private lemma caseThree_isUnit_iff_forall_mulVec_eq_zero {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {M : Matrix ι ι 𝕜} : IsUnit M ↔ ∀ v : ι → 𝕜, M *ᵥ v = 0 → v = 0 := by
  refine ⟨fun hu v hv ↦ Matrix.eq_zero_of_mulVec_eq_zero
    ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero hv, fun h ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet; exact hv_ne (h v hv0)

private lemma caseThree_fromCols_conjTranspose {m n₁ n₂ α : Type*} [Star α]
    (A : Matrix m n₁ α) (B : Matrix m n₂ α) :
    (Matrix.fromCols A B)ᴴ = Matrix.fromRows Aᴴ Bᴴ := by ext (i | i) j <;> rfl

private lemma caseThree_fromRows_conjTranspose {m₁ m₂ n α : Type*} [Star α]
    (A : Matrix m₁ n α) (B : Matrix m₂ n α) :
    (Matrix.fromRows A B)ᴴ = Matrix.fromCols Aᴴ Bᴴ := by ext i (j | j) <;> rfl

private lemma caseThree_isHermitian_fromBlocks {I₁ I₂ 𝕜 : Type*} [Ring 𝕜] [StarRing 𝕜]
    {A₁₁ : Matrix I₁ I₁ 𝕜} {A₁₂ : Matrix I₁ I₂ 𝕜} {A₂₁ : Matrix I₂ I₁ 𝕜}
    {A₂₂ : Matrix I₂ I₂ 𝕜} (h₁₁ : A₁₁.IsHermitian) (h₂₁ : A₂₁ = A₁₂ᴴ)
    (h₂₂ : A₂₂.IsHermitian) : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h₁₁.eq, h₂₂.eq, h₂₁,
    conjTranspose_conjTranspose]

private lemma caseThree_dotProduct_fromBlocks_diag {I₁ I₂ 𝕜 : Type*} [Fintype I₁] [Fintype I₂]
    [CommRing 𝕜] [StarRing 𝕜] (A₁ : Matrix I₁ I₁ 𝕜) (A₂ : Matrix I₂ I₂ 𝕜) (x : I₁ ⊕ I₂ → 𝕜) :
    star x ⬝ᵥ Matrix.fromBlocks A₁ 0 0 A₂ *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A₁ *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ A₂ *ᵥ (x ∘ Sum.inr) := by
  rw [show x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) from by ext (i | j) <;> rfl,
    Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

private lemma caseThree_posSemidef_fromBlocks_diag {I₁ I₂ 𝕜 : Type*} [Finite I₁] [Finite I₂]
    [RCLike 𝕜] {A₁ : Matrix I₁ I₁ 𝕜} {A₂ : Matrix I₂ I₂ 𝕜} (h₁ : A₁.PosSemidef)
    (h₂ : A₂.PosSemidef) : (Matrix.fromBlocks A₁ 0 0 A₂).PosSemidef := by
  have := Fintype.ofFinite I₁; have := Fintype.ofFinite I₂
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨caseThree_isHermitian_fromBlocks h₁.isHermitian (by simp) h₂.isHermitian, fun x ↦ ?_⟩
  rw [caseThree_dotProduct_fromBlocks_diag]
  obtain ⟨hr₁, hi₁⟩ := RCLike.nonneg_iff.mp (h₁.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
  obtain ⟨hr₂, hi₂⟩ := RCLike.nonneg_iff.mp (h₂.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  exact RCLike.nonneg_iff.mpr ⟨by simp; linarith, by simp [hi₁, hi₂]⟩

private lemma caseThree_posDef_fromBlocks_diag {I₁ I₂ 𝕜 : Type*} [Finite I₁] [Finite I₂]
    [RCLike 𝕜] {A₁ : Matrix I₁ I₁ 𝕜} {A₂ : Matrix I₂ I₂ 𝕜} (h₁ : A₁.PosDef) (h₂ : A₂.PosDef) :
    (Matrix.fromBlocks A₁ 0 0 A₂).PosDef := by
  have := Fintype.ofFinite I₁; have := Fintype.ofFinite I₂
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨caseThree_isHermitian_fromBlocks h₁.isHermitian (by simp) h₂.isHermitian, fun x hx ↦ ?_⟩
  rw [caseThree_dotProduct_fromBlocks_diag]
  obtain ⟨hr₁, hi₁⟩ := RCLike.nonneg_iff.mp (h₁.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
  obtain ⟨hr₂, hi₂⟩ := RCLike.nonneg_iff.mp (h₂.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  have hpos : 0 < RCLike.re (star (x ∘ Sum.inl) ⬝ᵥ A₁ *ᵥ (x ∘ Sum.inl)) +
      RCLike.re (star (x ∘ Sum.inr) ⬝ᵥ A₂ *ᵥ (x ∘ Sum.inr)) := by
    by_cases hx₁ : x ∘ Sum.inl = 0
    · have hx₂ : x ∘ Sum.inr ≠ 0 := fun h0 ↦
        hx (by ext (i | j); exacts [congrFun hx₁ i, congrFun h0 j])
      obtain ⟨hp, -⟩ := RCLike.pos_iff.mp (h₂.dotProduct_mulVec_pos hx₂); linarith
    · obtain ⟨hp, -⟩ := RCLike.pos_iff.mp (h₁.dotProduct_mulVec_pos hx₁); linarith
  exact RCLike.pos_iff.mpr ⟨by simp [hpos], by simp [hi₁, hi₂]⟩

private lemma caseThree_posSemidef_fromBlocks3_diag {I₁ I₂ I₃ 𝕜 : Type*} [Finite I₁] [Finite I₂]
    [Finite I₃] [RCLike 𝕜] {A₁ : Matrix I₁ I₁ 𝕜} {A₂ : Matrix I₂ I₂ 𝕜} {A₃ : Matrix I₃ I₃ 𝕜}
    (h₁ : A₁.PosSemidef) (h₂ : A₂.PosSemidef) (h₃ : A₃.PosSemidef) :
    (Matrix.fromBlocks3 A₁ 0 0 0 A₂ 0 0 0 A₃).PosSemidef := by
  rw [Matrix.fromBlocks3_def, Matrix.fromRows_zero, Matrix.fromCols_zero]
  exact caseThree_posSemidef_fromBlocks_diag (caseThree_posSemidef_fromBlocks_diag h₁ h₂) h₃

private lemma unitary_fromBlocks_diag {I₁ I₂ J₁ J₂ 𝕜 : Type*} [Fintype I₁] [Fintype I₂]
    [Fintype J₁] [Fintype J₂] [DecidableEq I₁] [DecidableEq I₂] [DecidableEq J₁]
    [DecidableEq J₂] [CommRing 𝕜] [StarRing 𝕜] {U₁ : Matrix I₁ J₁ 𝕜} {U₂ : Matrix I₂ J₂ 𝕜}
    (h1₁ : U₁ᴴ * U₁ = 1) (h2₁ : U₁ * U₁ᴴ = 1) (h1₂ : U₂ᴴ * U₂ = 1) (h2₂ : U₂ * U₂ᴴ = 1) :
    (Matrix.fromBlocks U₁ 0 0 U₂)ᴴ * Matrix.fromBlocks U₁ 0 0 U₂ = 1 ∧
      Matrix.fromBlocks U₁ 0 0 U₂ * (Matrix.fromBlocks U₁ 0 0 U₂)ᴴ = 1 :=
  ⟨by rw [← Matrix.fromBlocks_one]; simp [Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, h1₁, h1₂],
   by rw [← Matrix.fromBlocks_one]; simp [Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, h2₁, h2₂]⟩

private lemma unitary_submatrix_left {I α β 𝕜 : Type*} [Fintype I] [Fintype α] [Fintype β]
    [DecidableEq I] [DecidableEq α] [DecidableEq β] [CommRing 𝕜] [StarRing 𝕜]
    {U₀ : Matrix α β 𝕜} (h1 : U₀ᴴ * U₀ = 1) (h2 : U₀ * U₀ᴴ = 1) (e : α ≃ I) :
    (U₀.submatrix e.symm id)ᴴ * U₀.submatrix e.symm id = 1 ∧
      U₀.submatrix e.symm id * (U₀.submatrix e.symm id)ᴴ = 1 :=
  ⟨by ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
      exact (Equiv.sum_comp e.symm (fun a ↦ star (U₀ a i) * U₀ a j)).trans (congr_fun₂ h1 i j),
   by ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq] using
      congr_fun₂ h2 (e.symm i) (e.symm j)⟩

private lemma unitary_submatrix_right {α β γ 𝕜 : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [CommRing 𝕜] [StarRing 𝕜]
    {U₀ : Matrix α β 𝕜} (h1 : U₀ᴴ * U₀ = 1) (h2 : U₀ * U₀ᴴ = 1) (e : γ ≃ β) :
    (U₀.submatrix id e)ᴴ * U₀.submatrix id e = 1 ∧
      U₀.submatrix id e * (U₀.submatrix id e)ᴴ = 1 :=
  ⟨by ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq] using
      congr_fun₂ h1 (e i) (e j),
   by ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
      exact (Equiv.sum_comp e (fun b ↦ U₀ i b * star (U₀ j b))).trans (congr_fun₂ h2 i j)⟩

private lemma conj_submatrix_left {I α β 𝕜 : Type*} [Fintype I] [Fintype α] [CommRing 𝕜]
    [StarRing 𝕜] (U₀ : Matrix α β 𝕜) (Y : Matrix I I 𝕜) (e : α ≃ I) :
    (U₀.submatrix e.symm id)ᴴ * Y * U₀.submatrix e.symm id = U₀ᴴ * Y.submatrix e e * U₀ := by
  ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
  rw [← Equiv.sum_comp e (fun x ↦ (∑ y, star (U₀ (e.symm y) i) * Y y x) * U₀ (e.symm x) j)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [e.symm_apply_apply]; congr 1
  rw [← Equiv.sum_comp e (fun y ↦ star (U₀ (e.symm y) i) * Y y (e b))]
  simp only [e.symm_apply_apply]

private lemma conj_submatrix_right {I α β 𝕜 : Type*} [Fintype I] [CommRing 𝕜] [StarRing 𝕜]
    (U₀ : Matrix I α 𝕜) (Y : Matrix I I 𝕜) (e : β ≃ α) :
    (U₀.submatrix id e)ᴴ * Y * U₀.submatrix id e = (U₀ᴴ * Y * U₀).submatrix e e := by
  ext i j; simp [Matrix.mul_apply, conjTranspose_apply]

private lemma conj_fromBlocks_diag_top {α β γ δ 𝕜 : Type*} [Fintype α] [Fintype γ]
    [CommRing 𝕜] [StarRing 𝕜] (U₁ : Matrix α β 𝕜) (U₂ : Matrix γ δ 𝕜) (Y : Matrix α α 𝕜) :
    (Matrix.fromBlocks U₁ 0 0 U₂)ᴴ * Matrix.fromBlocks Y 0 0 0 * Matrix.fromBlocks U₁ 0 0 U₂ =
      Matrix.fromBlocks (U₁ᴴ * Y * U₁) 0 0 0 := by
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.mul_assoc]

private lemma isUnit_fin0_zero_sub_zero {𝕜 : Type*} [Ring 𝕜] :
    IsUnit ((0 : Matrix (Fin 0) (Fin 0) 𝕜) - 0) := by
  rw [show (0 : Matrix (Fin 0) (Fin 0) 𝕜) - 0 = 1 from Subsingleton.elim _ _]; exact isUnit_one

private def staircaseIdxZeroEquiv (n₁ n₂ n₄ : ℕ) :
    StaircaseIdx n₁ n₂ 0 n₄ 0 ≃ (Fin n₁ ⊕ Fin n₂) ⊕ Fin n₄ where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl i) | .inl (.inl (.inr i)) => .inl (.inr i)
    | .inl (.inr i) => Fin.elim0 i | .inr (.inl i) => .inr i | .inr (.inr i) => Fin.elim0 i
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i)) | .inl (.inr i) => .inl (.inl (.inr i))
    | .inr i => .inr (.inl i)
  left_inv s := by rcases s with ((i | i) | i) | (i | i) <;> first | rfl | exact Fin.elim0 i
  right_inv s := by rcases s with (i | i) | i <;> rfl

private lemma submatrix_staircaseIdxZeroEquiv_flow {n₁ n₂ n₄ : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (E_top : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) 𝕜) :
    (Matrix.fromBlocks E_top 0 0 (0 : Matrix (Fin n₄) (Fin n₄) 𝕜)).submatrix
        (staircaseIdxZeroEquiv n₁ n₂ n₄) (staircaseIdxZeroEquiv n₁ n₂ n₄) =
      staircaseFlow E_top.toBlocks₁₁ E_top.toBlocks₁₂ E_top.toBlocks₂₁ E_top.toBlocks₂₂ := by
  ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) (((j₁ | j₂) | j₃) | (j₄ | j₅)) <;>
    first | exact Fin.elim0 i₃ | exact Fin.elim0 i₅ | exact Fin.elim0 j₃ |
      exact Fin.elim0 j₅ | simp [staircaseIdxZeroEquiv, staircaseFlow_def,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

private lemma submatrix_staircaseIdxZeroEquiv_skew {n₁ n₂ n₄ : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (J_top : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) 𝕜)
    (J₁₄ : Matrix (Fin n₁) (Fin n₄) 𝕜) (J₄₁ : Matrix (Fin n₄) (Fin n₁) 𝕜) :
    (Matrix.fromBlocks J_top (Matrix.fromRows J₁₄ 0) (Matrix.fromCols J₄₁ 0) 0).submatrix
        (staircaseIdxZeroEquiv n₁ n₂ n₄) (staircaseIdxZeroEquiv n₁ n₂ n₄) =
      staircaseSkew J_top.toBlocks₁₁ J_top.toBlocks₁₂ 0 J_top.toBlocks₂₁ J_top.toBlocks₂₂
        0 0 0 0 J₁₄ J₄₁ := by
  ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) (((j₁ | j₂) | j₃) | (j₄ | j₅)) <;>
    first | exact Fin.elim0 i₃ | exact Fin.elim0 i₅ | exact Fin.elim0 j₃ |
      exact Fin.elim0 j₅ | simp [staircaseIdxZeroEquiv, staircaseSkew_def,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

private lemma submatrix_staircaseIdxZeroEquiv_dissip {n₁ n₂ n₄ : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (R_top : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) 𝕜) :
    (Matrix.fromBlocks R_top 0 0 (0 : Matrix (Fin n₄) (Fin n₄) 𝕜)).submatrix
        (staircaseIdxZeroEquiv n₁ n₂ n₄) (staircaseIdxZeroEquiv n₁ n₂ n₄) =
      staircaseDissip R_top.toBlocks₁₁ R_top.toBlocks₁₂ 0 R_top.toBlocks₂₁
        R_top.toBlocks₂₂ 0 0 0 0 := by
  ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) (((j₁ | j₂) | j₃) | (j₄ | j₅)) <;>
    first | exact Fin.elim0 i₃ | exact Fin.elim0 i₅ | exact Fin.elim0 j₃ |
      exact Fin.elim0 j₅ | simp [staircaseIdxZeroEquiv, staircaseDissip_def,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

private lemma linearIsometryEquiv_to_unitaryMatrix {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (L : EuclideanSpace 𝕜 (Fin m) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin m)) :
    ∃ M : Matrix (Fin m) (Fin m) 𝕜,
      Mᴴ * M = 1 ∧ M * Mᴴ = 1 ∧ ∀ x : EuclideanSpace 𝕜 (Fin m), M.toEuclideanLin x = L x := by
  let e := EuclideanSpace.basisFun (Fin m) 𝕜
  let M : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun r c ↦ (L (e c)).ofLp r
  have hinner_eq : ∀ u w : EuclideanSpace 𝕜 (Fin m),
      (∑ r : Fin m, star (u.ofLp r) * w.ofLp r) = ⟪u, w⟫_𝕜 := fun u w ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hMM : Mᴴ * M = 1 := by
    ext i j; simp only [M, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, hinner_eq, L.inner_map_map]; exact orthonormal_iff_ite.mp e.orthonormal i j
  refine ⟨M, hMM, mul_eq_one_comm.mp hMM, fun x ↦ ?_⟩
  have hx : x = ∑ c : Fin m, x.ofLp c • e c := by
    apply WithLp.ofLp_injective 2; ext r; simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  apply WithLp.ofLp_injective 2; ext r
  simp [M, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]

end CaseThreeHelpers

/-! ### 1. Case 3 (index 2) and Example 3.5 (QR staircase reduction) -/

section CaseThree

section Example35QuasiStationaryPoro
variable {I_p I_u 𝕜 : Type*} [Fintype I_p] [DecidableEq I_p] [Fintype I_u] [DecidableEq I_u]
  [RCLike 𝕜]

omit [DecidableEq I_p] [DecidableEq I_u] in
/-- Full row rank of `[D^*  -A]` (`glms.tex`, line 412) and injectivity of `[D; -A]`. -/
theorem surjective_mulVec_quasiStationaryPoro_coupling {A : Matrix I_u I_u 𝕜} (hA : A.PosDef)
    (D : Matrix I_p I_u 𝕜) :
    Function.Surjective (Matrix.fromCols Dᴴ (-A)).mulVec ∧
      Function.Injective (Matrix.fromRows D (-A)).mulVec := by
  classical
  refine ⟨fun y ↦ ⟨Sum.elim 0 (-A⁻¹ *ᵥ y), ?_⟩, fun x y hxy ↦ ?_⟩
  · rw [Matrix.fromCols_mulVec_sumElim, mulVec_zero, zero_add, neg_mulVec, neg_mulVec, mulVec_neg,
      neg_neg, mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp
      hA.isUnit), one_mulVec]
  · have hbot : (-A) *ᵥ x = (-A) *ᵥ y := by
      simpa [Matrix.fromRows_mulVec] using congr_arg (· ∘ Sum.inr) hxy
    simp only [neg_mulVec, neg_inj] at hbot; exact hA.mulVec_injective hbot

section Poro2API
variable {M K : Matrix I_p I_p 𝕜} {A : Matrix I_u I_u 𝕜} (hM : M.PosDef) (hA : A.PosDef)
  (hK : K.PosSemidef) (D : Matrix I_p I_u 𝕜)

/-- **Example 3.5** (equation (3.6), `glms.tex`, lines 396--415):
quasi-stationary poroelasticity dHDAE (`Y = 0`) on `(I_p ⊕ I_u) ⊕ I_u`. -/
def quasiStationaryPoroDHDAE : DHDAESystem ((I_p ⊕ I_u) ⊕ I_u) 𝕜 where
  E := Matrix.fromBlocks3 M 0 0 0 A 0 0 0 0
  J := Matrix.fromBlocks3 0 0 (-D) 0 0 A Dᴴ (-A) 0
  R := Matrix.fromBlocks3 K 0 0 0 0 0 0 0 0
  posSemidef_E :=
    caseThree_posSemidef_fromBlocks3_diag hM.posSemidef hA.posSemidef Matrix.PosSemidef.zero
  conjTranspose_J := by
    rw [Matrix.fromBlocks3_conjTranspose, Matrix.fromBlocks3_neg]; simp [hA.isHermitian.eq]
  posSemidef_R :=
    caseThree_posSemidef_fromBlocks3_diag hK Matrix.PosSemidef.zero Matrix.PosSemidef.zero

/-- Flow matrix of `quasiStationaryPoroDHDAE`. -/
theorem quasiStationaryPoroDHDAE_E :
    (quasiStationaryPoroDHDAE hM hA hK D).E = Matrix.fromBlocks3 M 0 0 0 A 0 0 0 0 := by rfl
/-- Structure matrix of `quasiStationaryPoroDHDAE`. -/
theorem quasiStationaryPoroDHDAE_J :
    (quasiStationaryPoroDHDAE hM hA hK D).J =
      Matrix.fromBlocks3 0 0 (-D) 0 0 A Dᴴ (-A) 0 := by rfl
/-- Dissipation matrix of `quasiStationaryPoroDHDAE`. -/
theorem quasiStationaryPoroDHDAE_R :
    (quasiStationaryPoroDHDAE hM hA hK D).R = Matrix.fromBlocks3 K 0 0 0 0 0 0 0 0 := by rfl

/-- Constructive unitary QR reduction of `quasiStationaryPoroDHDAE` (Example 3.5, `glms.tex`,
lines 411--413): uses `Matrix.exists_qr_factorization` on `[D₀; -A₀]` to build an explicit
`DHDAESystem.StaircaseForm` with `n₁ = |I_u|`, `n₂ = |I_p|`, `n₃ = 0`, `n₄ = |I_u|`, `n₅ = 0`,
and upper-triangular `-st.J₁₄`. -/
theorem exists_staircaseForm_quasiStationaryPoroDHDAE :
    ∃ st : (quasiStationaryPoroDHDAE hM hA hK D).StaircaseForm,
      st.n₁ = Fintype.card I_u ∧ st.n₂ = Fintype.card I_p ∧ st.n₃ = 0 ∧
        st.n₄ = Fintype.card I_u ∧ st.n₅ = 0 ∧
        ((-st.J₁₄).submatrix id (finCongr st.eq_n₁_n₄)).IsUpperTriangular := by
  classical
  let sys := quasiStationaryPoroDHDAE hM hA hK D
  let p := Fintype.card I_p; let u := Fintype.card I_u
  let ep := (Fintype.equivFin I_p).symm; let eu := (Fintype.equivFin I_u).symm
  let e_pu : Fin p ⊕ Fin u ≃ Fin (p + u) := finSumFinEquiv
  let e_up : Fin u ⊕ Fin p ≃ Fin (p + u) := finSumFinEquiv.trans (finCongr (Nat.add_comm u p))
  let D₀ := D.submatrix ep eu; let A₀ := A.submatrix eu eu
  let M₀ := M.submatrix ep ep; let K₀ := K.submatrix ep ep
  have hA₀ : A₀.PosDef := hA.submatrix eu.injective
  let X : Matrix (Fin (p + u)) (Fin u) 𝕜 := (Matrix.fromRows D₀ (-A₀)).submatrix e_pu.symm id
  obtain ⟨Q, hQ_mem, R_qr, hR_trap, -, hX_eq⟩ := Matrix.exists_qr_factorization X
  have hQ_mul : Qᴴ * Q = 1 := by
    rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hQ_mem
  have hmul_Q : Q * Qᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hQ_mem
  let Q' := Q.submatrix id e_up
  obtain ⟨hQ'1, hQ'2⟩ := unitary_submatrix_right hQ_mul hmul_Q e_up
  let R₁ : Matrix (Fin u) (Fin u) 𝕜 := R_qr.submatrix (e_up ∘ Sum.inl) id
  rw [Matrix.isUpperTrapezoidal_iff] at hR_trap
  have hR₁_tri : R₁.IsUpperTriangular := fun i j hji ↦
    hR_trap _ _ (by simpa [e_up, finSumFinEquiv_apply_left] using hji)
  have hR_bot : ∀ (i : Fin p) (j : Fin u), R_qr (e_up (Sum.inr i)) j = 0 := fun i j ↦
    hR_trap _ _ (by simp [e_up, finSumFinEquiv_apply_right]; omega)
  have hR₁_unit : IsUnit R₁ := by
    rw [caseThree_isUnit_iff_forall_mulVec_eq_zero]; intro v hv
    have hR_mul0 : R_qr *ᵥ v = 0 := by
      ext k; obtain ⟨a | b, rfl⟩ := e_up.surjective k
      · change (R₁ *ᵥ v) a = 0; rw [hv]; rfl
      · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hR_bot b j, zero_mul]
    have hX_mul0 : X *ᵥ v = 0 := by rw [hX_eq, ← mulVec_mulVec, hR_mul0, mulVec_zero]
    have hA_mul0 : A₀ *ᵥ v = 0 := by
      ext i; simpa [X, Matrix.mulVec, dotProduct, e_pu.symm_apply_apply] using
        congrFun hX_mul0 (e_pu (Sum.inr i))
    exact hA₀.mulVec_injective (hA_mul0.trans (mulVec_zero A₀).symm)
  let e_row : Fin (p + u) ⊕ Fin u ≃ (I_p ⊕ I_u) ⊕ I_u :=
    Equiv.sumCongr (e_pu.symm.trans (Equiv.sumCongr ep eu)) eu
  let U_poro := (Matrix.fromBlocks Q' 0 0 (1 : Matrix (Fin u) (Fin u) 𝕜)).submatrix e_row.symm id
  obtain ⟨hU₀1, hU₀2⟩ := unitary_fromBlocks_diag (U₂ := (1 : Matrix (Fin u) (Fin u) 𝕜))
    hQ'1 hQ'2 (by simp) (by simp)
  obtain ⟨hU1, hU2⟩ := unitary_submatrix_left hU₀1 hU₀2 e_row
  let V := U_poro.submatrix id (staircaseIdxZeroEquiv u p u)
  obtain ⟨hV_mul, hmul_V⟩ := unitary_submatrix_right hU1 hU2 (staircaseIdxZeroEquiv u p u)
  let E₁₂_0 := (Matrix.fromBlocks M₀ 0 0 A₀).submatrix e_pu.symm e_pu.symm
  have hE₁₂_0 : E₁₂_0.PosDef :=
    (caseThree_posDef_fromBlocks_diag (hM.submatrix ep.injective) hA₀).submatrix e_pu.symm.injective
  let E_top := Q'ᴴ * E₁₂_0 * Q'
  have hE_top : (Matrix.fromBlocks E_top.toBlocks₁₁ E_top.toBlocks₁₂ E_top.toBlocks₂₁
      E_top.toBlocks₂₂).PosDef := by
    rw [Matrix.fromBlocks_toBlocks]
    exact (hE₁₂_0.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit
      (isUnit_iff_exists.mpr ⟨Qᴴ, hmul_Q, hQ_mul⟩))).submatrix e_up.injective
  let R₁₂_0 := (Matrix.fromBlocks K₀ 0 0 (0 : Matrix (Fin u) (Fin u) 𝕜)).submatrix
    e_pu.symm e_pu.symm
  let R_top := Q'ᴴ * R₁₂_0 * Q'
  have hE_row : sys.E.submatrix e_row e_row = Matrix.fromBlocks E₁₂_0 0 0 0 := by
    rw [show sys.E = Matrix.fromBlocks3 M 0 0 0 A 0 0 0 0 from rfl, Matrix.fromBlocks3_def,
      Matrix.fromRows_zero, Matrix.fromCols_zero]
    ext (a | b) (c | d) <;> try (simp [e_row]; done)
    obtain ⟨a₁ | a₂, rfl⟩ := e_pu.surjective a <;>
      obtain ⟨c₁ | c₂, rfl⟩ := e_pu.surjective c <;> simp [e_row, E₁₂_0, M₀, A₀]
  have hJ_row : sys.J.submatrix e_row e_row = Matrix.fromBlocks 0 (-X) Xᴴ 0 := by
    rw [show sys.J = Matrix.fromBlocks3 0 0 (-D) 0 0 A Dᴴ (-A) 0 from rfl]
    ext (a | b) (c | d)
    · obtain ⟨a₁ | a₂, rfl⟩ := e_pu.surjective a <;>
        obtain ⟨c₁ | c₂, rfl⟩ := e_pu.surjective c <;> simp [e_row]
    · obtain ⟨a₁ | a₂, rfl⟩ := e_pu.surjective a <;> simp [e_row, X, D₀, A₀]
    · obtain ⟨c₁ | c₂, rfl⟩ := e_pu.surjective c
      · simp [e_row, X, D₀]
      · simpa [e_row, X, A₀] using (congr_fun₂ hA.isHermitian.eq _ _).symm
    · simp [e_row]
  have hR_row : sys.R.submatrix e_row e_row = Matrix.fromBlocks R₁₂_0 0 0 0 := by
    rw [show sys.R = Matrix.fromBlocks3 K 0 0 0 0 0 0 0 0 from rfl, Matrix.fromBlocks3_def,
      Matrix.fromRows_zero, Matrix.fromCols_zero]
    ext (a | b) (c | d) <;> try (simp [e_row]; done)
    obtain ⟨a₁ | a₂, rfl⟩ := e_pu.surjective a <;>
      obtain ⟨c₁ | c₂, rfl⟩ := e_pu.surjective c <;> simp [e_row, R₁₂_0, K₀]
  have hQ'X : Q'ᴴ * (-X) = Matrix.fromRows (-R₁) 0 := by
    have hsub : Q'ᴴ * X = R_qr.submatrix e_up id := by
      have hQ'Q : Q'ᴴ * Q = (Qᴴ * Q).submatrix e_up id := by
        ext a b; simp [Q', Matrix.mul_apply, conjTranspose_apply]
      rw [hX_eq, ← Matrix.mul_assoc, hQ'Q, hQ_mul]
      ext a b; simp [Matrix.mul_apply, Matrix.one_apply]
    rw [Matrix.mul_neg, hsub]; ext (i₁ | i₂) j; exacts [rfl, by simp [hR_bot i₂ j]]
  have hXQ' : Xᴴ * Q' = Matrix.fromCols R₁ᴴ 0 := by
    simpa [conjTranspose_mul, conjTranspose_neg, caseThree_fromRows_conjTranspose,
      conjTranspose_zero] using congr_arg (fun M ↦ -Mᴴ) hQ'X
  let st : sys.StaircaseForm :=
    { n₁ := u, n₂ := p, n₃ := 0, n₄ := u, n₅ := 0, eq_n₁_n₄ := rfl, V := V,
      conjTranspose_mul_V := hV_mul, V_mul_conjTranspose := hmul_V, E₁₁ := E_top.toBlocks₁₁,
      E₁₂ := E_top.toBlocks₁₂, E₂₁ := E_top.toBlocks₂₁, E₂₂ := E_top.toBlocks₂₂, J₁₁ := 0,
      J₁₂ := 0, J₁₃ := 0, J₂₁ := 0, J₂₂ := 0, J₂₃ := 0, J₃₁ := 0, J₃₂ := 0, J₃₃ := 0,
      J₁₄ := -R₁, J₄₁ := R₁ᴴ, R₁₁ := R_top.toBlocks₁₁, R₁₂ := R_top.toBlocks₁₂, R₁₃ := 0,
      R₂₁ := R_top.toBlocks₂₁, R₂₂ := R_top.toBlocks₂₂, R₂₃ := 0, R₃₁ := 0, R₃₂ := 0, R₃₃ := 0,
      posDef_E₁₂ := hE_top, isUnit_J₃₃_sub_R₃₃ := isUnit_fin0_zero_sub_zero,
      J₄₁_eq := by simp [conjTranspose_neg],
      isUnit_J₄₁ := by
        rw [finCongr_refl, Equiv.coe_refl, submatrix_id_id, Matrix.isUnit_iff_isUnit_det,
          det_conjTranspose, isUnit_iff_ne_zero, star_ne_zero]
        exact ((Matrix.isUnit_iff_isUnit_det R₁).mp hR₁_unit).ne_zero,
      conj_E := by
        rw [conj_submatrix_right, conj_submatrix_left, hE_row, conj_fromBlocks_diag_top]
        exact submatrix_staircaseIdxZeroEquiv_flow E_top,
      conj_J := by
        rw [conj_submatrix_right, conj_submatrix_left, hJ_row, show
          (Matrix.fromBlocks Q' 0 0 (1 : Matrix (Fin u) (Fin u) 𝕜))ᴴ *
            Matrix.fromBlocks 0 (-X) Xᴴ 0 * Matrix.fromBlocks Q' 0 0 1 =
            Matrix.fromBlocks 0 (Matrix.fromRows (-R₁) 0) (Matrix.fromCols R₁ᴴ 0) 0 by
          simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hQ'X, hXQ']]
        exact submatrix_staircaseIdxZeroEquiv_skew (0 : Matrix (Fin u ⊕ Fin p) _ 𝕜) (-R₁) R₁ᴴ,
      conj_R := by
        rw [conj_submatrix_right, conj_submatrix_left, hR_row, conj_fromBlocks_diag_top]
        exact submatrix_staircaseIdxZeroEquiv_dissip R_top }
  exact ⟨st, rfl, rfl, rfl, rfl, rfl, by simpa [st, finCongr_refl, submatrix_id_id] using hR₁_tri⟩

/-- `quasiStationaryPoroDHDAE` is regular. -/
theorem isRegular_quasiStationaryPoroDHDAE :
    (quasiStationaryPoroDHDAE hM hA hK D).IsRegular := by
  obtain ⟨st, -, -, -, -, hn5, -⟩ := exists_staircaseForm_quasiStationaryPoroDHDAE hM hA hK D
  exact st.isRegular_iff_n₅_eq_zero.mpr hn5

/-- Differentiation index of `quasiStationaryPoroDHDAE` (`2` if `Nonempty I_u`, `0` otherwise). -/
theorem diffIndex_quasiStationaryPoroDHDAE :
    (quasiStationaryPoroDHDAE hM hA hK D).diffIndex =
      if 0 < Fintype.card I_u then 2 else 0 := by
  obtain ⟨st, hn1, -, hn3, -, hn5, -⟩ := exists_staircaseForm_quasiStationaryPoroDHDAE hM hA hK D
  rw [st.diffIndex_eq (st.isRegular_iff_n₅_eq_zero.mpr hn5), hn1, hn3]
  by_cases hpos : 0 < Fintype.card I_u
  · simp [hpos]
  · simp [hpos]

/-- Under `[Nonempty I_u]`, `quasiStationaryPoroDHDAE` has differentiation index `2`. -/
theorem diffIndex_quasiStationaryPoroDHDAE_of_nonempty [Nonempty I_u] :
    (quasiStationaryPoroDHDAE hM hA hK D).diffIndex = 2 := by
  rw [diffIndex_quasiStationaryPoroDHDAE]
  exact ite_eq_left_iff.mpr fun h ↦ absurd Fintype.card_pos h

end Poro2API

/-- Non-vacuity witness for Example 3.5 on `I_p = Fin 1`, `I_u = Fin 1`. -/
theorem exists_quasiStationaryPoroDHDAE_witness :
    ∃ (M K A D : Matrix (Fin 1) (Fin 1) ℝ) (hM : M.PosDef) (hA : A.PosDef)
      (hK : K.PosSemidef), D ≠ 0 ∧ K ≠ 0 ∧ (quasiStationaryPoroDHDAE hM hA hK D).IsRegular ∧
        (quasiStationaryPoroDHDAE hM hA hK D).diffIndex = 2 :=
  let h2 := Matrix.PosDef.ofNat (n := Fin 1) (R := ℝ) 2
  let h3 := Matrix.PosDef.ofNat (n := Fin 1) (R := ℝ) 3
  let h1 := Matrix.PosSemidef.one (R := ℝ) (n := Fin 1)
  ⟨2, 1, 3, 1, h2, h3, h1, one_ne_zero, one_ne_zero,
    isRegular_quasiStationaryPoroDHDAE h2 h3 h1 1,
    diffIndex_quasiStationaryPoroDHDAE_of_nonempty h2 h3 h1 1⟩

end Example35QuasiStationaryPoro

/-! ### 2. Example 3.6: Unstabilized Stokes (SVD staircase reduction) -/

section Example36UnstabilizedStokes
variable {I_v I_p 𝕜 : Type*} [Fintype I_v] [DecidableEq I_v] [Fintype I_p] [DecidableEq I_p]
  [RCLike 𝕜]

omit [DecidableEq I_v] [DecidableEq I_p] in
/-- If `B.mulVec` is injective (equivalently `Bᴴ` has full row rank), then `|I_p| ≤ |I_v|`. -/
theorem card_le_of_injective_mulVec {B : Matrix I_v I_p 𝕜} (hB : Function.Injective B.mulVec) :
    Fintype.card I_p ≤ Fintype.card I_v := by
  have hle :=
    LinearMap.finrank_le_finrank_of_injective (show Function.Injective B.mulVecLin from hB)
  simpa only [Module.finrank_fintype_fun_eq_card] using hle

omit [DecidableEq I_v] [DecidableEq I_p] in
/-- If `B.mulVec` is injective over `[RCLike 𝕜]`, then `Bᴴ.mulVec` is surjective (full row
rank). -/
theorem surjective_conjTranspose_mulVec_of_injective_mulVec {B : Matrix I_v I_p 𝕜}
    (hB : Function.Injective B.mulVec) : Function.Surjective Bᴴ.mulVec := by
  classical
  have hpd : (Bᴴ * B).PosDef := Matrix.PosDef.conjTranspose_mul_self B hB
  have hdet : IsUnit (Bᴴ * B).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  intro y; refine ⟨B *ᵥ ((Bᴴ * B)⁻¹ *ᵥ y), ?_⟩
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

section StokesUnstabAPI
variable {M A_S A_H : Matrix I_v I_v 𝕜} (hM : M.PosDef) (hAS : A_S = -A_Sᴴ)
  (hAH : (-A_H).PosSemidef) (B : Matrix I_v I_p 𝕜)

/-- **Example 3.6** (`glms.tex`, lines 418--431): unstabilized unsteady Stokes /
linearized Navier--Stokes dHDAE (`C = 0`) on `I_v ⊕ I_p`. -/
def stokesUnstabDHDAE : DHDAESystem (I_v ⊕ I_p) 𝕜 where
  E := Matrix.fromBlocks M 0 0 0
  J := Matrix.fromBlocks A_S B (-Bᴴ) 0
  R := Matrix.fromBlocks (-A_H) 0 0 0
  posSemidef_E := caseThree_posSemidef_fromBlocks_diag hM.posSemidef Matrix.PosSemidef.zero
  conjTranspose_J := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg, conjTranspose_neg,
      conjTranspose_conjTranspose, conjTranspose_zero, neg_neg, neg_zero,
      show A_Sᴴ = -A_S by conv_lhs => rw [hAS]; simp]
  posSemidef_R := caseThree_posSemidef_fromBlocks_diag hAH Matrix.PosSemidef.zero

/-- Flow matrix of `stokesUnstabDHDAE`. -/
theorem stokesUnstabDHDAE_E :
    (stokesUnstabDHDAE hM hAS hAH B).E = Matrix.fromBlocks M 0 0 0 := by rfl
/-- Structure matrix of `stokesUnstabDHDAE`. -/
theorem stokesUnstabDHDAE_J :
    (stokesUnstabDHDAE hM hAS hAH B).J = Matrix.fromBlocks A_S B (-Bᴴ) 0 := by rfl
/-- Dissipation matrix of `stokesUnstabDHDAE`. -/
theorem stokesUnstabDHDAE_R :
    (stokesUnstabDHDAE hM hAS hAH B).R = Matrix.fromBlocks (-A_H) 0 0 0 := by rfl

/-- **Constructive SVD staircase reduction of `stokesUnstabDHDAE`** (Example 3.6, equation (3.7),
`glms.tex`, lines 421--428): computes an SVD $B_0^* = U_B [\Sigma\; 0] V_B^*$,
conjugates `(E, J - R)` via `diag(V_B, U_B)` to equation (3.7), and constructs a
`DHDAESystem.StaircaseForm` with `n₁ = |I_p|`, `n₂ = |I_v| - |I_p|`, `n₃ = 0`, `n₄ = |I_p|`,
`n₅ = 0`. -/
theorem exists_stokesUnstab_svd_staircase (hB : Function.Injective B.mulVec)
    (ev : Fin (Fintype.card I_v) ≃ I_v) (ep : Fin (Fintype.card I_p) ≃ I_p) :
    let v := Fintype.card I_v
    let p := Fintype.card I_p
    let sys := stokesUnstabDHDAE hM hAS hAH B
    let hle : p ≤ v := card_le_of_injective_mulVec hB
    let e_vp : Fin p ⊕ Fin (v - p) ≃ Fin v := finSumFinEquiv.trans (finCongr (by omega))
    ∃ (st : sys.StaircaseForm) (U_B : Matrix (Fin p) (Fin p) 𝕜)
      (V_B : Matrix (Fin v) (Fin v) 𝕜) (σ : Fin p → ℝ)
      (hn₁ : st.n₁ = p) (hn₂ : st.n₂ = v - p) (hn₄ : st.n₄ = p),
      st.n₃ = 0 ∧ st.n₅ = 0 ∧
      U_Bᴴ * U_B = 1 ∧ U_B * U_Bᴴ = 1 ∧ V_Bᴴ * V_B = 1 ∧ V_B * V_Bᴴ = 1 ∧
      (∀ i : Fin p, 0 < σ i) ∧
      let Sigma_mat : Matrix (Fin p) (Fin p) 𝕜 := Matrix.diagonal fun i ↦ (σ i : 𝕜)
      let V_B' : Matrix (Fin v) (Fin p ⊕ Fin (v - p)) 𝕜 := V_B.submatrix id e_vp
      let U_total : Matrix (I_v ⊕ I_p) ((Fin p ⊕ Fin (v - p)) ⊕ Fin p) 𝕜 :=
        (Matrix.fromBlocks V_B' 0 0 U_B).submatrix (Equiv.sumCongr ev ep).symm id
      IsUnit Sigma_mat ∧
      U_Bᴴ * (B.submatrix ev ep)ᴴ * V_B' = Matrix.fromCols Sigma_mat 0 ∧
      st.J₁₄.submatrix (finCongr hn₁.symm) (finCongr hn₄.symm) = Sigma_mat ∧
      st.J₄₁.submatrix (finCongr hn₄.symm) (finCongr hn₁.symm) = -Sigma_mat ∧
      U_totalᴴ * U_total = 1 ∧ U_total * U_totalᴴ = 1 ∧
      U_totalᴴ * sys.E * U_total =
        Matrix.fromBlocks3
          (st.E₁₁.submatrix (finCongr hn₁.symm) (finCongr hn₁.symm))
          (st.E₁₂.submatrix (finCongr hn₁.symm) (finCongr hn₂.symm)) 0
          (st.E₂₁.submatrix (finCongr hn₂.symm) (finCongr hn₁.symm))
          (st.E₂₂.submatrix (finCongr hn₂.symm) (finCongr hn₂.symm)) 0 0 0 0 ∧
      U_totalᴴ * (sys.J - sys.R) * U_total =
        Matrix.fromBlocks3
          ((st.J₁₁ - st.R₁₁).submatrix (finCongr hn₁.symm) (finCongr hn₁.symm))
          ((st.J₁₂ - st.R₁₂).submatrix (finCongr hn₁.symm) (finCongr hn₂.symm)) Sigma_mat
          ((st.J₂₁ - st.R₂₁).submatrix (finCongr hn₂.symm) (finCongr hn₁.symm))
          ((st.J₂₂ - st.R₂₂).submatrix (finCongr hn₂.symm) (finCongr hn₂.symm)) 0
          (-Sigma_mat) 0 0 := by
  classical
  intro v p sys hle e_vp
  let B₀ := B.submatrix ev ep; let M₀ := M.submatrix ev ev
  let AS₀ := A_S.submatrix ev ev; let AH₀ := A_H.submatrix ev ev
  have hM₀ : M₀.PosDef := hM.submatrix ev.injective
  have hB₀ : Function.Injective B₀.mulVec := fun x y hxy ↦ by
    have hmul : B *ᵥ (x ∘ ep.symm) = B *ᵥ (y ∘ ep.symm) := by
      ext i; have hi := congrFun hxy (ev.symm i)
      simp only [B₀, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, ev.apply_symm_apply,
        Function.comp_apply] at hi ⊢
      rw [← ep.sum_comp, ← ep.sum_comp]; simpa only [ep.symm_apply_apply] using hi
    ext j; simpa using congrFun (hB hmul) (ep j)
  let e_v_onb := EuclideanSpace.basisFun (Fin v) 𝕜
  let e_p_onb := EuclideanSpace.basisFun (Fin p) 𝕜
  obtain ⟨U_op, W_op, hB_fac⟩ :=
    LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp B₀ᴴ.toEuclideanLin e_v_onb e_p_onb
  obtain ⟨U_B, hU_mul, hmul_U, hU_act⟩ := linearIsometryEquiv_to_unitaryMatrix U_op
  obtain ⟨V_B, hV_mul, hmul_V, hV_act⟩ := linearIsometryEquiv_to_unitaryMatrix W_op.symm
  let σ_nat := B₀ᴴ.toEuclideanLin.singularValues
  let D_svd : Matrix (Fin p) (Fin v) 𝕜 :=
    Matrix.of fun j i ↦ if (j : ℕ) = i then (σ_nat i : 𝕜) else 0
  have hUBV : U_Bᴴ * B₀ᴴ * V_B = D_svd := by
    ext j i; let M_prod := U_Bᴴ * B₀ᴴ * V_B
    have hact : M_prod.toEuclideanLin (e_v_onb i) =
        Matrix.toLin e_v_onb.toBasis e_p_onb.toBasis D_svd (e_v_onb i) := by
      rw [show M_prod.toEuclideanLin (e_v_onb i) =
          U_Bᴴ.toEuclideanLin (B₀ᴴ.toEuclideanLin (V_B.toEuclideanLin (e_v_onb i))) by
        simp [M_prod, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], hV_act, hB_fac]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        W_op.apply_symm_apply, ← hU_act]
      apply WithLp.ofLp_injective 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec, hU_mul, one_mulVec]
      rfl
    have hval := congr_fun (congr_arg WithLp.ofLp hact) j
    rw [Matrix.toLin_of_ite_val_eq_apply (d := fun k ↦ (σ_nat k : 𝕜))] at hval
    have lhs_eq : (M_prod.toEuclideanLin (e_v_onb i)).ofLp j = M_prod j i := by
      simp [e_v_onb, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [lhs_eq] at hval; change M_prod j i = D_svd j i
    split_ifs at hval with hi
    · by_cases hji : (j : ℕ) = i <;> simpa [e_p_onb, EuclideanSpace.basisFun_apply, D_svd, hji,
        Fin.ext_iff, RCLike.real_smul_eq_coe_mul] using hval
    · simpa [D_svd, show (j : ℕ) ≠ i from fun h ↦ hi (h ▸ j.isLt)] using hval
  let σ : Fin p → ℝ := fun i ↦ σ_nat i
  let Sigma_mat : Matrix (Fin p) (Fin p) 𝕜 := Matrix.diagonal fun i ↦ (σ i : 𝕜)
  let V_B' := V_B.submatrix id e_vp
  obtain ⟨hV_B'1, hV_B'2⟩ := unitary_submatrix_right hV_mul hmul_V e_vp
  have hSVD_cols : U_Bᴴ * B₀ᴴ * V_B' = Matrix.fromCols Sigma_mat 0 := by
    have hsub : U_Bᴴ * B₀ᴴ * V_B' = D_svd.submatrix id e_vp := by
      rw [← hUBV, Matrix.mul_assoc, Matrix.mul_assoc]; ext i j; simp [V_B', Matrix.mul_apply]
    rw [hsub]; ext i (j₁ | j₂)
    · by_cases hij : i = j₁
      · subst hij; simp [e_vp, finSumFinEquiv_apply_left, D_svd, Sigma_mat, σ]
      · simp [e_vp, finSumFinEquiv_apply_left, D_svd, Sigma_mat, hij,
          show (i : ℕ) ≠ j₁ from fun h ↦ hij (Fin.ext h)]
    · simp [e_vp, finSumFinEquiv_apply_right, D_svd, show (i : ℕ) ≠ p + (j₂ : ℕ) by omega]
  have hSigma_herm : Sigma_matᴴ = Sigma_mat := by
    ext a b; by_cases hab : a = b <;> simp [Sigma_mat, hab, Ne.symm]
  have hSVD_rows : V_B'ᴴ * B₀ * U_B = Matrix.fromRows Sigma_mat 0 := by
    have hc := congr_arg conjTranspose hSVD_cols
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, caseThree_fromCols_conjTranspose,
      conjTranspose_zero] at hc
    rw [Matrix.mul_assoc, hc, hSigma_herm]
  have hSigma_unit : IsUnit Sigma_mat := by
    rw [caseThree_isUnit_iff_forall_mulVec_eq_zero]; intro y hy
    have hrows0 : (V_B'ᴴ * B₀ * U_B) *ᵥ y = 0 := by rw [hSVD_rows]; ext (a | b) <;> simp [hy]
    have hB_y0 : B₀ *ᵥ (U_B *ᵥ y) = 0 := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec] at hrows0
      have hmul := congr_arg (V_B' *ᵥ ·) hrows0
      rwa [mulVec_zero, mulVec_mulVec, hV_B'2, one_mulVec, ← mulVec_mulVec] at hmul
    have hy0 := congr_arg (U_Bᴴ *ᵥ ·) (hB₀ (hB_y0.trans (mulVec_zero B₀).symm))
    rwa [mulVec_zero, mulVec_mulVec, hU_mul, one_mulVec] at hy0
  have hσ_pos : ∀ i : Fin p, 0 < σ i := fun i ↦ by
    have hnn : 0 ≤ σ i := B₀ᴴ.toEuclideanLin.singularValues_nonneg i
    have hdet : Sigma_mat.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hSigma_unit).ne_zero
    rw [show Sigma_mat = Matrix.diagonal (fun k ↦ (σ k : 𝕜)) from rfl, det_diagonal,
      Finset.prod_ne_zero_iff] at hdet
    exact lt_of_le_of_ne hnn fun h0 ↦ hdet i (Finset.mem_univ i) (by simp [← h0])
  let e_row : Fin v ⊕ Fin p ≃ I_v ⊕ I_p := Equiv.sumCongr ev ep
  let U₀ := Matrix.fromBlocks V_B' 0 0 U_B; let U_total := U₀.submatrix e_row.symm id
  let V := U_total.submatrix id (staircaseIdxZeroEquiv p (v - p) p)
  obtain ⟨hU₀1, hU₀2⟩ := unitary_fromBlocks_diag hV_B'1 hV_B'2 hU_mul hmul_U
  obtain ⟨hU_total1, hU_total2⟩ := unitary_submatrix_left hU₀1 hU₀2 e_row
  obtain ⟨hV_mul', hmul_V'⟩ := unitary_submatrix_right hU_total1 hU_total2
    (staircaseIdxZeroEquiv p (v - p) p)
  let M_blk := V_B'ᴴ * M₀ * V_B'
  have hM_blk : (Matrix.fromBlocks M_blk.toBlocks₁₁ M_blk.toBlocks₁₂ M_blk.toBlocks₂₁
      M_blk.toBlocks₂₂).PosDef := by
    rw [Matrix.fromBlocks_toBlocks]
    exact hM₀.conjTranspose_mul_mul_same fun x y hxy ↦ by
      have h0 := congr_arg (V_B'ᴴ *ᵥ ·) hxy
      rwa [mulVec_mulVec, mulVec_mulVec, hV_B'1, one_mulVec, one_mulVec] at h0
  let AS_blk := V_B'ᴴ * AS₀ * V_B'; let AH_blk := V_B'ᴴ * (-AH₀) * V_B'
  have hUtot_E : U_totalᴴ * sys.E * U_total = Matrix.fromBlocks M_blk 0 0 0 := by
    rw [conj_submatrix_left, show sys.E.submatrix e_row e_row = Matrix.fromBlocks M₀ 0 0 0 by
      ext (a | b) (c | d) <;> simp [sys, stokesUnstabDHDAE_E, e_row, M₀]]
    exact conj_fromBlocks_diag_top V_B' U_B M₀
  have hUtot_J : U_totalᴴ * sys.J * U_total = Matrix.fromBlocks AS_blk
      (Matrix.fromRows Sigma_mat 0) (Matrix.fromCols (-Sigma_mat) 0) 0 := by
    have hneg_SVD : -(U_Bᴴ * B₀ᴴ * V_B') = Matrix.fromCols (-Sigma_mat) 0 := by
      rw [hSVD_cols]; ext a (b | c) <;> simp
    rw [conj_submatrix_left, show sys.J.submatrix e_row e_row = Matrix.fromBlocks AS₀ B₀ (-B₀ᴴ) 0
      by ext (a | b) (c | d) <;> simp [sys, stokesUnstabDHDAE_J, e_row, AS₀, B₀]]
    simp only [U₀, AS_blk, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, neg_zero, add_zero, zero_add,
      Matrix.mul_neg]
    rw [Matrix.neg_mul, hSVD_rows, hneg_SVD]
  have hUtot_R : U_totalᴴ * sys.R * U_total = Matrix.fromBlocks AH_blk 0 0 0 := by
    rw [conj_submatrix_left, show sys.R.submatrix e_row e_row = Matrix.fromBlocks (-AH₀) 0 0 0 by
      ext (a | b) (c | d) <;> simp [sys, stokesUnstabDHDAE_R, e_row, AH₀]]
    exact conj_fromBlocks_diag_top V_B' U_B (-AH₀)
  let st : sys.StaircaseForm :=
    { n₁ := p, n₂ := v - p, n₃ := 0, n₄ := p, n₅ := 0, eq_n₁_n₄ := rfl, V := V,
      conjTranspose_mul_V := hV_mul', V_mul_conjTranspose := hmul_V', E₁₁ := M_blk.toBlocks₁₁,
      E₁₂ := M_blk.toBlocks₁₂, E₂₁ := M_blk.toBlocks₂₁, E₂₂ := M_blk.toBlocks₂₂, J₁₁ :=
      AS_blk.toBlocks₁₁, J₁₂ := AS_blk.toBlocks₁₂, J₁₃ := 0, J₂₁ := AS_blk.toBlocks₂₁, J₂₂ :=
      AS_blk.toBlocks₂₂, J₂₃ := 0, J₃₁ := 0, J₃₂ := 0, J₃₃ := 0, J₁₄ := Sigma_mat, J₄₁ :=
      -Sigma_mat, R₁₁ := AH_blk.toBlocks₁₁, R₁₂ := AH_blk.toBlocks₁₂, R₁₃ := 0, R₂₁ :=
      AH_blk.toBlocks₂₁, R₂₂ := AH_blk.toBlocks₂₂, R₂₃ := 0, R₃₁ := 0, R₃₂ := 0, R₃₃ := 0,
      posDef_E₁₂ := hM_blk, isUnit_J₃₃_sub_R₃₃ := isUnit_fin0_zero_sub_zero,
      J₄₁_eq := congr_arg Neg.neg hSigma_herm.symm,
      isUnit_J₄₁ := by rw [finCongr_refl, Equiv.coe_refl, submatrix_id_id]; exact hSigma_unit.neg,
      conj_E := by rw [conj_submatrix_right, hUtot_E]; exact submatrix_staircaseIdxZeroEquiv_flow _,
      conj_J := by
        rw [conj_submatrix_right, hUtot_J]; exact submatrix_staircaseIdxZeroEquiv_skew _ _ _,
      conj_R := by
        rw [conj_submatrix_right, hUtot_R]; exact submatrix_staircaseIdxZeroEquiv_dissip _ }
  refine ⟨st, U_B, V_B, σ, rfl, rfl, rfl, rfl, rfl, hU_mul, hmul_U, hV_mul, hmul_V, hσ_pos,
    hSigma_unit, hSVD_cols, by ext i j; simp [st, Sigma_mat, finCongr_refl],
    by ext i j; by_cases hij : i = j <;> simp [st, Sigma_mat, finCongr_refl, hij],
    hU_total1, hU_total2, ?_, ?_⟩
  · rw [hUtot_E]; ext ((i₁ | i₂) | i₃) ((j₁ | j₂) | j₃) <;>
      simp [st, M_blk, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  · rw [Matrix.mul_sub, Matrix.sub_mul, hUtot_J, hUtot_R]
    ext ((i₁ | i₂) | i₃) ((j₁ | j₂) | j₃) <;> simp [st, AS_blk, AH_blk, Sigma_mat,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- `stokesUnstabDHDAE` is regular. -/
theorem isRegular_stokesUnstabDHDAE (hB : Function.Injective B.mulVec) :
    (stokesUnstabDHDAE hM hAS hAH B).IsRegular := by
  obtain ⟨st, -, -, -, -, -, -, -, hn5, -⟩ := exists_stokesUnstab_svd_staircase
    hM hAS hAH B hB (Fintype.equivFin I_v).symm (Fintype.equivFin I_p).symm
  exact st.isRegular_iff_n₅_eq_zero.mpr hn5

/-- Differentiation index of `stokesUnstabDHDAE` (`2` if `Nonempty I_p`, `0` otherwise). -/
theorem diffIndex_stokesUnstabDHDAE (hB : Function.Injective B.mulVec) :
    (stokesUnstabDHDAE hM hAS hAH B).diffIndex = if 0 < Fintype.card I_p then 2 else 0 := by
  obtain ⟨st, -, -, -, hn1, -, -, hn3, hn5, -⟩ := exists_stokesUnstab_svd_staircase
    hM hAS hAH B hB (Fintype.equivFin I_v).symm (Fintype.equivFin I_p).symm
  rw [st.diffIndex_eq (st.isRegular_iff_n₅_eq_zero.mpr hn5), hn1, hn3]
  by_cases hpos : 0 < Fintype.card I_p
  · simp [hpos]
  · simp [hpos]

/-- Under `[Nonempty I_p]`, `stokesUnstabDHDAE` has differentiation index `2`. -/
theorem diffIndex_stokesUnstabDHDAE_of_nonempty [Nonempty I_p]
    (hB : Function.Injective B.mulVec) :
    (stokesUnstabDHDAE hM hAS hAH B).diffIndex = 2 := by
  rw [diffIndex_stokesUnstabDHDAE hM hAS hAH B hB]
  exact ite_eq_left_iff.mpr fun h ↦ absurd Fintype.card_pos h

end StokesUnstabAPI

/-- Non-vacuity witness for Example 3.6 on `I_v = Fin 2`, `I_p = Fin 1` (`B = !![1; 0]`). -/
theorem exists_stokesUnstabDHDAE_witness :
    ∃ (M A_S A_H : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (hM : M.PosDef) (hAS : A_S = -A_Sᴴ) (hAH : (-A_H).PosSemidef),
      Function.Injective B.mulVec ∧ (stokesUnstabDHDAE hM hAS hAH B).IsRegular ∧
      (stokesUnstabDHDAE hM hAS hAH B).diffIndex = 2 ∧
      ∀ τ : ℝ, ¬ ((stokesUnstabDHDAE hM hAS hAH B).midpointHermPart τ).PosDef := by
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hAS : (0 : Matrix (Fin 2) (Fin 2) ℝ) = -(0 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ := by simp
  have hAH : (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by simpa using Matrix.PosSemidef.one
  have hB : Function.Injective B.mulVec := fun x y hxy ↦ by
    ext i; fin_cases i; simpa [B, Matrix.mulVec, dotProduct] using congrFun hxy 0
  refine ⟨1, 0, -1, B, Matrix.PosDef.one, hAS, hAH, hB,
    isRegular_stokesUnstabDHDAE Matrix.PosDef.one hAS hAH B hB,
    diffIndex_stokesUnstabDHDAE_of_nonempty Matrix.PosDef.one hAS hAH B hB, fun τ hpd ↦ ?_⟩
  let v : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim 0 1
  have hv0 : v = 0 := caseThree_isUnit_iff_forall_mulVec_eq_zero.mp hpd.isUnit v <| by
    rw [DHDAESystem.midpointHermPart_def, stokesUnstabDHDAE_E, stokesUnstabDHDAE_R, add_mulVec,
      smul_mulVec, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
    ext (i | j) <;> simp [v]
  exact one_ne_zero (congrFun hv0 (Sum.inr 0))

end Example36UnstabilizedStokes

end CaseThree

end Papers.arxiv_2111_05616
