module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Emil Björnson, David
   Gesbert, "Team MMSE Precoding with Applications to Cell-free Massive MIMO", arXiv:2104.15027
   (v2), https://arxiv.org/abs/2104.15027. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2104_15027.Defs
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Linear Algebra Infrastructure for Distributed Team MMSE Precoding

Appendix A-G matrix identities (`ms.tex:681-696`), left-ordered product identities
(`ms.tex:313-353`), flattened precoder/channel bridges, positive-definite and spectral bounds for
regularized Gram and local MMSE matrices, and deterministic block-matrix engines for Appendix A-D
(`ms.tex:616-625`, `ms.tex:274-277`) and Appendix A-E (`ms.tex:626-648`) of `arXiv:2104.15027v2`.

Main declarations: `woodbury_matrix_identity`, `inverse_product_identity`, `push_through_identity`,
`prefixLeftProd_split`, `prefixLeftProd_one_sub_add_sum`, `flattenPrecoder`, `fullChannelMatrix`,
`posDef_regGram`, `posDef_fullGramMatrix`, `posDef_gramBlock_diag`,
`re_inner_matVec_regGram_inv_le`, `re_inner_matVec_fullGramMatrix_inv_le`,
`posSemidef_mmseProj`, `posDef_one_sub_mmseProj`,
`norm_apply_of_posSemidef_of_one_sub_posSemidef`, `norm_matVec_mmseFilter_sq_le`,
`pointwiseCentralized_norm_sq_le`, `localCoeffBlock_capacitance_posDef`,
`localCoeffBlock_existsUnique`, `localCoeffBlock_diagonal_of_diagonal`,
`unidirectionalStep_nextPi_eq`, `unidirectionalStep_nextPi_posSemidef`, `unidirectionalStep_V_eq`.
-/

public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2104_15027

/-! ### 1. Appendix A-G: Matrix Inversion and Push-Through Identities -/

section AppendixAlgebra

/-- **Woodbury matrix identity** (Lemma 7, `ms.tex:683-686`).
Note: `ms.tex:684` writes "`C` invertible" instead of "`D` invertible" since `C ∈ ℂ^{m × n}`. -/
theorem woodbury_matrix_identity {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {A : Matrix n n ℂ} (B : Matrix n m ℂ) (C : Matrix m n ℂ)
    {D : Matrix m m ℂ} (hA : IsUnit A) (hD : IsUnit D) (hCap : IsUnit (D⁻¹ + C * A⁻¹ * B)) :
    IsUnit (A + B * D * C) ∧
      (A + B * D * C)⁻¹ = A⁻¹ - A⁻¹ * B * (D⁻¹ + C * A⁻¹ * B)⁻¹ * C * A⁻¹ := by
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hD_mul : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hCap_mul : (D⁻¹ + C * A⁻¹ * B) * (D⁻¹ + C * A⁻¹ * B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hCap)
  let W : Matrix n n ℂ := A⁻¹ - A⁻¹ * B * (D⁻¹ + C * A⁻¹ * B)⁻¹ * C * A⁻¹
  have hmul : (A + B * D * C) * W = 1 := by
    have h1 : (A + B * D * C) * A⁻¹ = 1 + B * D * (C * A⁻¹) := by
      rw [Matrix.add_mul, hA_mul, Matrix.mul_assoc]
    have h2 : (A + B * D * C) * (A⁻¹ * B) = B * D * (D⁻¹ + C * A⁻¹ * B) := by
      calc (A + B * D * C) * (A⁻¹ * B)
          = (A * A⁻¹) * B + B * D * (C * A⁻¹ * B) := by
              rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = B * (D * D⁻¹) + B * D * (C * A⁻¹ * B) := by
              rw [hA_mul, Matrix.one_mul, hD_mul, Matrix.mul_one]
        _ = B * D * (D⁻¹ + C * A⁻¹ * B) := by
              rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
    calc (A + B * D * C) * W
        = (A + B * D * C) * A⁻¹ -
            ((A + B * D * C) * (A⁻¹ * B)) * (D⁻¹ + C * A⁻¹ * B)⁻¹ * C * A⁻¹ := by
            dsimp only [W]; rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = (1 + B * D * (C * A⁻¹)) -
            (B * D * ((D⁻¹ + C * A⁻¹ * B) * (D⁻¹ + C * A⁻¹ * B)⁻¹)) * C * A⁻¹ := by
            rw [h1, h2]; simp only [Matrix.mul_assoc]
      _ = (1 + B * D * (C * A⁻¹)) - B * D * (C * A⁻¹) := by
            rw [hCap_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by abel
  have hM : IsUnit (A + B * D * C) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have hd : (A + B * D * C).det * W.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    rw [h0, zero_mul] at hd; exact zero_ne_one hd
  exact ⟨hM, Matrix.inv_eq_right_inv hmul⟩

/-- **Inverse of product** (Lemma 8, `ms.tex:688-691`). -/
theorem inverse_product_identity {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hAB : IsUnit (A * B)) : IsUnit A ∧ IsUnit B ∧ (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have hdet : IsUnit (A.det * B.det) := by
    rw [← Matrix.det_mul]; exact (Matrix.isUnit_iff_isUnit_det _).mp hAB
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdet)
  let _ := hA.invertible; let _ := hB.invertible
  exact ⟨hA, hB, Matrix.mul_inv_rev A B⟩

/-- **Push-through identity** (Lemma 9, `ms.tex:693-696`). -/
theorem push_through_identity {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n m ℂ} {B : Matrix m n ℂ} (hAB : IsUnit ((1 : Matrix n n ℂ) + A * B)) :
    IsUnit ((1 : Matrix m m ℂ) + B * A) ∧
      B * ((1 : Matrix n n ℂ) + A * B)⁻¹ = ((1 : Matrix m m ℂ) + B * A)⁻¹ * B := by
  have hAB_mul : ((1 : Matrix n n ℂ) + A * B) * ((1 : Matrix n n ℂ) + A * B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAB)
  have hcomm : ((1 : Matrix m m ℂ) + B * A) * B = B * ((1 : Matrix n n ℂ) + A * B) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  let W : Matrix m m ℂ := 1 - B * ((1 : Matrix n n ℂ) + A * B)⁻¹ * A
  have hmul : ((1 : Matrix m m ℂ) + B * A) * W = 1 := by
    calc ((1 : Matrix m m ℂ) + B * A) * W
        = ((1 : Matrix m m ℂ) + B * A) -
            (((1 : Matrix m m ℂ) + B * A) * B) * ((1 : Matrix n n ℂ) + A * B)⁻¹ * A := by
            dsimp only [W]; rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix m m ℂ) + B * A) -
            B * (((1 : Matrix n n ℂ) + A * B) * ((1 : Matrix n n ℂ) + A * B)⁻¹) * A := by
            rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix m m ℂ) + B * A) - B * A := by rw [hAB_mul, Matrix.mul_one]
      _ = 1 := by abel
  have hBA : IsUnit ((1 : Matrix m m ℂ) + B * A) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have hd : ((1 : Matrix m m ℂ) + B * A).det * W.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    rw [h0, zero_mul] at hd; exact zero_ne_one hd
  have hBA_lmul : ((1 : Matrix m m ℂ) + B * A)⁻¹ * ((1 : Matrix m m ℂ) + B * A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hBA)
  have heq : B * ((1 : Matrix n n ℂ) + A * B)⁻¹ = ((1 : Matrix m m ℂ) + B * A)⁻¹ * B := by
    calc B * ((1 : Matrix n n ℂ) + A * B)⁻¹
        = (((1 : Matrix m m ℂ) + B * A)⁻¹ * ((1 : Matrix m m ℂ) + B * A)) *
            B * ((1 : Matrix n n ℂ) + A * B)⁻¹ := by
            rw [hBA_lmul, Matrix.one_mul]
      _ = ((1 : Matrix m m ℂ) + B * A)⁻¹ *
            (B * (((1 : Matrix n n ℂ) + A * B) * ((1 : Matrix n n ℂ) + A * B)⁻¹)) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((1 : Matrix m m ℂ) + B * A) B, hcomm]
            simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix m m ℂ) + B * A)⁻¹ * B := by rw [hAB_mul, Matrix.mul_one]
  exact ⟨hBA, heq⟩

end AppendixAlgebra

/-! ### 2. Left Matrix Products and Flattened Precoder / Channel Bridge -/

section LeftMatrixProducts

variable {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m]

private theorem intervalLeftProd_eq_mul_of_le (A : ℕ → Matrix m m ℂ) {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) : intervalLeftProd A a c = intervalLeftProd A b c * intervalLeftProd A a b := by
  induction c with
  | zero => obtain rfl := Nat.le_zero.mp hbc; obtain rfl := Nat.le_zero.mp hab; simp
  | succ c ih =>
      rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
      · simp
      · have hbc' := Nat.lt_succ_iff.mp hlt
        rw [intervalLeftProd_succ_of_le A (hab.trans hbc'),
          intervalLeftProd_succ_of_le A hbc', ih hbc', Matrix.mul_assoc]

theorem prefixLeftProd_eq_leftMatrixProd (A : Fin L → Matrix m m ℂ) {l : ℕ} (hl : 0 < l) :
    prefixLeftProd A l = leftMatrixProd A 0 (l - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  simp [prefixLeftProd_def, leftMatrixProd_def]

theorem leftMatrixProd_eq_intervalLeftProd (A : Fin L → Matrix m m ℂ) {l' l : ℕ} (h : l' ≤ l) :
    leftMatrixProd A l' l =
      intervalLeftProd (fun i ↦ if hi : i < L then A ⟨i, hi⟩ else 1) l' (l + 1) := by
  rw [leftMatrixProd_def, ite_eq_right_iff]; exact fun hlt ↦ (Nat.not_lt.mpr h hlt).elim

theorem prefixLeftProd_split (A : Fin L → Matrix m m ℂ) {l j : ℕ} (hlj : l < j) (hj : j ≤ L) :
    prefixLeftProd A j =
      leftMatrixProd A (l + 1) (j - 1) * A ⟨l, hlj.trans_le hj⟩ * prefixLeftProd A l := by
  rw [prefixLeftProd_def, intervalLeftProd_eq_mul_of_le _ (Nat.zero_le _) hlj,
    ← prefixLeftProd_def, prefixLeftProd_succ A (hlj.trans_le hj), leftMatrixProd_def,
    ← Matrix.mul_assoc]
  by_cases hlt : j - 1 < l + 1
  · obtain rfl : j = l + 1 := by omega
    simp
  · simp [hlt, Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hlj))]

theorem prefixLeftProd_one_sub_add_sum (P V : Fin L → Matrix m m ℂ) {l : ℕ} (hl : l ≤ L) :
    prefixLeftProd (fun i ↦ 1 - P i * V i) l +
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ (j : ℕ) < l),
        P j * V j * prefixLeftProd (fun i ↦ 1 - P i * V i) j = 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
      let lFin : Fin L := ⟨l, hl⟩
      have hset : Finset.univ.filter (fun j : Fin L ↦ (j : ℕ) < l + 1) =
          insert lFin (Finset.univ.filter (fun j : Fin L ↦ (j : ℕ) < l)) := by
        ext j; simp [lFin, Fin.ext_iff]; omega
      rw [prefixLeftProd_succ _ hl, hset, Finset.sum_insert (by simp [lFin]), ← add_assoc,
        show (1 - P lFin * V lFin) * prefixLeftProd (fun i ↦ 1 - P i * V i) l +
            P lFin * V lFin * prefixLeftProd (fun i ↦ 1 - P i * V i) l =
          prefixLeftProd (fun i ↦ 1 - P i * V i) l from by noncomm_ring,
        ih (Nat.le_of_succ_le hl)]

end LeftMatrixProducts

section FlattenedBridge

/-- Flatten an `L`-tuple of `N`-dimensional vectors into `EuclideanSpace ℂ (Fin L × Fin N)`. -/
noncomputable def flattenPrecoder {L N : ℕ} (v : Fin L → EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin L × Fin N) := WithLp.toLp 2 fun p : Fin L × Fin N ↦ v p.1 p.2
theorem flattenPrecoder_def {L N : ℕ} (v : Fin L → EuclideanSpace ℂ (Fin N)) :
    flattenPrecoder v = WithLp.toLp 2 fun p : Fin L × Fin N ↦ v p.1 p.2 := by rfl
@[simp] theorem flattenPrecoder_apply {L N : ℕ} (v : Fin L → EuclideanSpace ℂ (Fin N))
    (p : Fin L × Fin N) : flattenPrecoder v p = v p.1 p.2 := by rfl

/-- Unflatten a vector in `EuclideanSpace ℂ (Fin L × Fin N)` into an `L`-tuple. -/
noncomputable def unflattenPrecoder {L N : ℕ} (w : EuclideanSpace ℂ (Fin L × Fin N)) :
    Fin L → EuclideanSpace ℂ (Fin N) := fun l ↦ WithLp.toLp 2 fun n : Fin N ↦ w (l, n)
theorem unflattenPrecoder_def {L N : ℕ} (w : EuclideanSpace ℂ (Fin L × Fin N)) :
    unflattenPrecoder w = fun l ↦ WithLp.toLp 2 fun n : Fin N ↦ w (l, n) := by rfl
@[simp] theorem unflattenPrecoder_apply {L N : ℕ} (w : EuclideanSpace ℂ (Fin L × Fin N))
    (l : Fin L) (n : Fin N) : unflattenPrecoder w l n = w (l, n) := by rfl
@[simp] theorem unflattenPrecoder_flattenPrecoder {L N : ℕ}
    (v : Fin L → EuclideanSpace ℂ (Fin N)) :
    unflattenPrecoder (flattenPrecoder v) = v := by ext l n; simp
@[simp] theorem flattenPrecoder_unflattenPrecoder {L N : ℕ}
    (w : EuclideanSpace ℂ (Fin L × Fin N)) :
    flattenPrecoder (unflattenPrecoder w) = w := by ext p; simp

@[simp] theorem flattenPrecoder_zero (L N : ℕ) :
    flattenPrecoder (0 : Fin L → EuclideanSpace ℂ (Fin N)) = 0 := by ext p; simp
@[simp] theorem flattenPrecoder_add {L N : ℕ} (u v : Fin L → EuclideanSpace ℂ (Fin N)) :
    flattenPrecoder (u + v) = flattenPrecoder u + flattenPrecoder v := by ext p; simp
@[simp] theorem flattenPrecoder_sub {L N : ℕ} (u v : Fin L → EuclideanSpace ℂ (Fin N)) :
    flattenPrecoder (u - v) = flattenPrecoder u - flattenPrecoder v := by ext p; simp
@[simp] theorem flattenPrecoder_smul {L N : ℕ} (c : ℂ) (v : Fin L → EuclideanSpace ℂ (Fin N)) :
    flattenPrecoder (c • v) = c • flattenPrecoder v := by ext p; simp

theorem norm_flattenPrecoder_sq {L N : ℕ} (v : Fin L → EuclideanSpace ℂ (Fin N)) :
    ‖flattenPrecoder v‖ ^ 2 = ∑ l, ‖v l‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, flattenPrecoder_apply, Fintype.sum_prod_type]

theorem inner_flattenPrecoder {L N : ℕ} (u v : Fin L → EuclideanSpace ℂ (Fin N)) :
    inner ℂ (flattenPrecoder u) (flattenPrecoder v) = ∑ l, inner ℂ (u l) (v l) := by
  simp only [PiLp.inner_apply, flattenPrecoder_apply, Fintype.sum_prod_type]

/-- Concatenated `K × LN` channel matrix `H = [H_1, ..., H_L]` (`ms.tex:83, 150`). -/
def fullChannelMatrix {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) : Matrix (Fin K) (Fin L × Fin N) ℂ :=
  Matrix.of fun k p ↦ H p.1 ω k p.2
theorem fullChannelMatrix_def {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) :
    fullChannelMatrix H ω = Matrix.of fun k p ↦ H p.1 ω k p.2 := by rfl
@[simp] theorem fullChannelMatrix_apply {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) (k : Fin K) (p : Fin L × Fin N) :
    fullChannelMatrix H ω k p = H p.1 ω k p.2 := by rfl

theorem fullGramMatrix_eq_conjTranspose_mul_add {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω) :
    fullGramMatrix H P ω = (fullChannelMatrix H ω)ᴴ * fullChannelMatrix H ω +
      ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ) := by
  ext p q
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    simp [gramBlock_def, Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff, h1, h2]

theorem matVec_fullChannelMatrix_flattenPrecoder {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω)
    (v : Fin L → EuclideanSpace ℂ (Fin N)) :
    matVec (fullChannelMatrix H ω) (flattenPrecoder v) = ∑ l, matVec (H l ω) (v l) := by
  ext k; simp [Fintype.sum_prod_type, matVec_apply, WithLp.ofLp_sum, Matrix.mulVec, dotProduct]

theorem matVec_fullChannelMatrix_conjTranspose {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (ω : Ω) (u : EuclideanSpace ℂ (Fin K)) :
    matVec (fullChannelMatrix H ω)ᴴ u = flattenPrecoder (fun l ↦ matVec (H l ω)ᴴ u) := by
  ext p; simp

theorem inner_matVec_fullGramMatrix_flattenPrecoder {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (P : ℝ) (ω : Ω)
    (u v : Fin L → EuclideanSpace ℂ (Fin N)) :
    inner ℂ (flattenPrecoder u) (matVec (fullGramMatrix H P ω) (flattenPrecoder v)) =
      ∑ l, ∑ j, inner ℂ (u l) (matVec (gramBlock H P l j ω) (v j)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, matVec_apply, fullGramMatrix_apply,
    Fintype.sum_prod_type, flattenPrecoder_apply, starRingEnd_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]; simp only [Finset.sum_mul]

end FlattenedBridge

/-! ### 3. Regularized Gram & Local MMSE PosDef, Contraction, and Operator-Norm Bounds -/

section RegularizedGramBounds

private theorem complex_re_inner_self {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v

private theorem re_inner_matVec_psd_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℂ n) : 0 ≤ (inner ℂ v (matVec M v)).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_matVec, dotProduct_comm]
  exact hM.re_dotProduct_nonneg _

private theorem re_inner_matVec_smul_one {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ)
    (v : EuclideanSpace ℂ n) :
    (inner ℂ v (matVec ((c : ℂ) • (1 : Matrix n n ℂ)) v)).re = c * ‖v‖ ^ 2 := by
  rw [show matVec ((c : ℂ) • (1 : Matrix n n ℂ)) v = (c : ℂ) • v from by
      ext i; simp [Matrix.one_apply],
    inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    complex_re_inner_self]

private theorem matVec_mul_inv_self {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ}
    (hQ : Q.PosDef) (v : EuclideanSpace ℂ n) : matVec Q (matVec Q⁻¹ v) = v := by
  rw [← matVec_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit),
    matVec_one]

theorem posDef_regGram {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (Aᴴ * A + Sigma + (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef :=
  Matrix.PosDef.posSemidef_add ((Matrix.posSemidef_conjTranspose_mul_self A).add hSigma)
    ((Matrix.PosDef.one).smul (Complex.pos_iff.mpr ⟨hc, rfl⟩))
theorem isUnit_regGram {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosSemidef) {c : ℝ} (hc : 0 < c) :
    IsUnit (Aᴴ * A + Sigma + (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) :=
  (posDef_regGram A hSigma hc).isUnit

theorem posDef_fullGramMatrix {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P) (ω : Ω) :
    (fullGramMatrix H P ω).PosDef :=
  fullGramMatrix_eq_conjTranspose_mul_add H P ω ▸ Matrix.PosDef.posSemidef_add
    (Matrix.posSemidef_conjTranspose_mul_self _)
    ((Matrix.PosDef.one).smul (Complex.pos_iff.mpr ⟨inv_pos.mpr hP, rfl⟩))
theorem isUnit_fullGramMatrix {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P) (ω : Ω) :
    IsUnit (fullGramMatrix H P ω) := (posDef_fullGramMatrix H hP ω).isUnit

theorem posDef_gramBlock_diag {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) :
    (gramBlock H P l l ω).PosDef := by
  simpa only [gramBlock_diag, add_zero] using
    posDef_regGram (H l ω) Matrix.PosSemidef.zero (inv_pos.mpr hP)
theorem isUnit_gramBlock_diag {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) :
    IsUnit (gramBlock H P l l ω) := (posDef_gramBlock_diag H hP l ω).isUnit

theorem re_inner_matVec_regGram_ge {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosSemidef) {c : ℝ} (_hc : 0 < c)
    (v : EuclideanSpace ℂ (Fin M)) : c * ‖v‖ ^ 2 ≤ (inner ℂ v
      (matVec (Aᴴ * A + Sigma + (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) v)).re := by
  have hB := re_inner_matVec_psd_nonneg ((Matrix.posSemidef_conjTranspose_mul_self A).add hSigma) v
  rw [matVec_add_left, inner_add_right, Complex.add_re, re_inner_matVec_smul_one]; linarith

theorem re_inner_matVec_regGram_inv_le {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosSemidef) {c : ℝ} (hc : 0 < c)
    (v : EuclideanSpace ℂ (Fin M)) : (inner ℂ v (matVec
      (Aᴴ * A + Sigma + (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ v)).re ≤ c⁻¹ * ‖v‖ ^ 2 := by
  let w := matVec (Aᴴ * A + Sigma + (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ v
  have hge : c * ‖w‖ ^ 2 ≤ (inner ℂ v w).re := by
    have := re_inner_matVec_regGram_ge A hSigma hc w
    rwa [matVec_mul_inv_self (posDef_regGram A hSigma hc) v, ← Complex.conj_re,
      inner_conj_symm] at this
  change (inner ℂ v w).re ≤ c⁻¹ * ‖v‖ ^ 2
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  nlinarith [(Complex.re_le_norm (inner ℂ v w)).trans (norm_inner_le_norm v w),
    sq_nonneg (c * ‖w‖ - ‖v‖)]

theorem re_inner_matVec_fullGramMatrix_inv_le {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {P : ℝ} (hP : 0 < P) (ω : Ω)
    (v : EuclideanSpace ℂ (Fin L × Fin N)) :
    (inner ℂ v (matVec (fullGramMatrix H P ω)⁻¹ v)).re ≤ P * ‖v‖ ^ 2 := by
  let e : (Fin L × Fin N) ≃ Fin (L * N) := finProdFinEquiv
  let A := (fullChannelMatrix H ω).submatrix id e.symm
  let Q' := Aᴴ * A + 0 + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (L * N)) (Fin (L * N)) ℂ)
  have hQeq : (fullGramMatrix H P ω).submatrix e.symm e.symm = Q' := by
    ext i j; simp [Q', A, fullGramMatrix_eq_conjTranspose_mul_add, Matrix.mul_apply,
      Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]
  let v' : EuclideanSpace ℂ (Fin (L * N)) := WithLp.toLp 2 (v ∘ e.symm)
  have hvnorm : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, v'] using Equiv.sum_comp e.symm (fun p ↦ ‖v p‖ ^ 2)
  have hinv : (fullGramMatrix H P ω)⁻¹.submatrix e.symm e.symm = Q'⁻¹ := by
    rw [← hQeq, Matrix.inv_submatrix_equiv]
  have hinner : (inner ℂ v (matVec (fullGramMatrix H P ω)⁻¹ v)).re =
      (inner ℂ v' (matVec Q'⁻¹ v')).re := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, matVec_apply, v', Function.comp_apply,
      ← hinv, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    exact congrArg Complex.re (Finset.sum_congr rfl fun p _ ↦ by rw [← Equiv.sum_comp e.symm])
  rw [hinner, ← hvnorm, ← inv_inv P]
  exact re_inner_matVec_regGram_inv_le A Matrix.PosSemidef.zero (inv_pos.mpr hP) v'

theorem posSemidef_mmseProj {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (A * (Aᴴ * A + Sigma + (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ * Aᴴ).PosSemidef :=
  (posDef_regGram A hSigma hc).inv.posSemidef.mul_mul_conjTranspose_same A

theorem posDef_one_sub_mmseProj {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosSemidef) {c : ℝ} (hc : 0 < c) :
    ((1 : Matrix (Fin K) (Fin K) ℂ) -
      A * (Aᴴ * A + Sigma + (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ * Aᴴ).PosDef := by
  let R : Matrix (Fin M) (Fin M) ℂ := Sigma + (c : ℂ) • 1
  have hR : R.PosDef := Matrix.PosDef.posSemidef_add hSigma
    ((Matrix.PosDef.one).smul (Complex.pos_iff.mpr ⟨hc, rfl⟩))
  have hCap : (R + Aᴴ * A).PosDef :=
    Matrix.PosDef.add_posSemidef hR (Matrix.posSemidef_conjTranspose_mul_self A)
  have hCap' : ((R⁻¹)⁻¹ + Aᴴ * (1 : Matrix (Fin K) (Fin K) ℂ)⁻¹ * A).PosDef := by
    rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit),
      inv_one, Matrix.mul_one]
    exact hCap
  have hW := (woodbury_matrix_identity (A := (1 : Matrix (Fin K) (Fin K) ℂ)) A Aᴴ
    (D := R⁻¹) isUnit_one hR.inv.isUnit hCap'.isUnit).2
  rw [inv_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit),
    show R + Aᴴ * (1 : Matrix (Fin K) (Fin K) ℂ) * A = Aᴴ * A + Sigma + (c : ℂ) • 1 from by
      rw [Matrix.mul_one]; simp only [R]; abel] at hW
  have hPD : ((1 : Matrix (Fin K) (Fin K) ℂ) + A * R⁻¹ * Aᴴ).PosDef :=
    Matrix.PosDef.add_posSemidef Matrix.PosDef.one (hR.inv.posSemidef.mul_mul_conjTranspose_same A)
  exact hW ▸ hPD.inv

theorem norm_apply_of_posSemidef_of_one_sub_posSemidef {K : ℕ} {M : Matrix (Fin K) (Fin K) ℂ}
    (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef) (i j : Fin K) : ‖M i j‖ ≤ 1 := by
  have hnn : ∀ k, 0 ≤ (M k k).re := fun k ↦ (Complex.nonneg_iff.mp (hM0.diag_nonneg (i := k))).1
  have hle : ∀ k, (M k k).re ≤ 1 := fun k ↦ by
    have h0 := (Complex.nonneg_iff.mp (hM1.diag_nonneg (i := k))).1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h0
    linarith
  have hsq : ‖M i j‖ ^ 2 ≤ 1 := (RCLike.normSq_eq_def' (M i j)).symm.le.trans
    ((hM0.normSq_le i j).trans (by simpa using mul_le_mul (hle i) (hle j) (hnn j) zero_le_one))
  nlinarith [norm_nonneg (M i j)]

theorem norm_matVec_mmseFilter_sq_le {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosSemidef) {c : ℝ} (hc : 0 < c)
    (u : EuclideanSpace ℂ (Fin K)) :
    ‖matVec ((Aᴴ * A + Sigma + (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ * Aᴴ) u‖ ^ 2 ≤
      (4 * c)⁻¹ * ‖u‖ ^ 2 := by
  let Q := Aᴴ * A + Sigma + (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  let w : EuclideanSpace ℂ (Fin M) := matVec (Q⁻¹ * Aᴴ) u
  have hQw : matVec Q w = matVec Aᴴ u := by
    simpa only [w, matVec_mul] using matVec_mul_inv_self (posDef_regGram A hSigma hc) (matVec Aᴴ u)
  have hLHS : ‖matVec A w‖ ^ 2 + c * ‖w‖ ^ 2 ≤ (inner ℂ w (matVec Q w)).re := by
    simp only [Q, matVec_add_left, inner_add_right, Complex.add_re, re_inner_matVec_smul_one,
      matVec_mul, ← inner_matVec_left, complex_re_inner_self]
    linarith [re_inner_matVec_psd_nonneg hSigma w]
  have hRHS : (inner ℂ w (matVec Q w)).re ≤ ‖matVec A w‖ * ‖u‖ := by
    rw [hQw, ← inner_matVec_left]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  change ‖w‖ ^ 2 ≤ (4 * c)⁻¹ * ‖u‖ ^ 2
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * ‖matVec A w‖ - ‖u‖)]

theorem pointwiseCentralized_norm_sq_le {L N K : ℕ}
    (H_hat : Fin L → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (hSigma : ∀ l, (Sigma l).PosSemidef) {c : ℝ} (hc : 0 < c) (u : EuclideanSpace ℂ (Fin K))
    (t : Fin L → EuclideanSpace ℂ (Fin N))
    (ht : ∀ l, t l = matVec
      ((H_hat l)ᴴ * H_hat l + Sigma l + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹
      (matVec (H_hat l)ᴴ (u - ∑ j ∈ Finset.univ.erase l, matVec (H_hat j) (t j)))) :
    ∑ l, ‖t l‖ ^ 2 ≤ (4 * c)⁻¹ * ‖u‖ ^ 2 := by
  let y : EuclideanSpace ℂ (Fin K) := ∑ j, matVec (H_hat j) (t j)
  have hSigma_eq : ∀ l, matVec (Sigma l + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) (t l) =
      matVec (H_hat l)ᴴ (u - y) := fun l ↦ by
    have hQl := congrArg (matVec ((H_hat l)ᴴ * H_hat l + Sigma l +
      (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) (ht l)
    rw [matVec_mul_inv_self (posDef_regGram (H_hat l) (hSigma l) hc),
      show u - ∑ j ∈ Finset.univ.erase l, matVec (H_hat j) (t j) =
          (u - y) + matVec (H_hat l) (t l) from by
        simp only [y, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]; abel,
      show matVec ((H_hat l)ᴴ * H_hat l + Sigma l + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
          (t l) = matVec (Sigma l + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) (t l) +
          matVec ((H_hat l)ᴴ * H_hat l) (t l) from by simp only [matVec_add_left]; abel,
      matVec_add, matVec_mul] at hQl
    exact add_right_cancel hQl
  have hLHS : c * ∑ l, ‖t l‖ ^ 2 ≤ (inner ℂ y (u - y)).re := by
    have hsum : ∑ l, (inner ℂ (t l)
        (matVec (Sigma l + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) (t l))).re =
        (inner ℂ y (u - y)).re := by
      simp_rw [hSigma_eq, ← inner_matVec_left]; rw [← Complex.re_sum]
      exact congrArg Complex.re
        (sum_inner Finset.univ (fun l ↦ matVec (H_hat l) (t l)) (u - y)).symm
    rw [← hsum, Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [matVec_add_left, inner_add_right, Complex.add_re, re_inner_matVec_smul_one]
    linarith [re_inner_matVec_psd_nonneg (hSigma l) (t l)]
  have hRHS : (inner ℂ y (u - y)).re ≤ ‖y‖ * ‖u‖ - ‖y‖ ^ 2 := by
    rw [inner_sub_right, Complex.sub_re, complex_re_inner_self]
    linarith [(Complex.re_le_norm _).trans (norm_inner_le_norm y u)]
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * ‖y‖ - ‖u‖)]

end RegularizedGramBounds

/-! ### 4. Appendix A-D: Local CSIT Block System and Diagonal NLoS Specialization -/

section AppendixLocalBlock

variable {L K : ℕ}

/-- Block-diagonal matrix `D := diag(I - Π_1, …, I - Π_L)` (`ms.tex:624`). -/
def localCoeffDiagBlock (Pi : Fin L → Matrix (Fin K) (Fin K) ℂ) :
    Matrix (Fin L × Fin K) (Fin L × Fin K) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi p.1) p.2 q.2 else 0
@[simp] theorem localCoeffDiagBlock_apply (Pi : Fin L → Matrix (Fin K) (Fin K) ℂ)
    (p q : Fin L × Fin K) : localCoeffDiagBlock Pi p q =
      if p.1 = q.1 then ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi p.1) p.2 q.2 else 0 := by rfl

/-- Tall block-column matrix `U := [I_K; …; I_K]` (`ms.tex:622-624`). -/
def localCoeffColOnes (L K : ℕ) : Matrix (Fin L × Fin K) (Fin K) ℂ :=
  Matrix.of fun p k ↦ if p.2 = k then 1 else 0
@[simp] theorem localCoeffColOnes_apply (p : Fin L × Fin K) (k : Fin K) :
    localCoeffColOnes L K p k = if p.2 = k then 1 else 0 := by rfl

/-- Block-row matrix `Πᵀ := [Π_1, …, Π_L]` (`ms.tex:620-624`). -/
def localCoeffPiRow (Pi : Fin L → Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin K) (Fin L × Fin K) ℂ :=
  Matrix.of fun k q ↦ Pi q.1 k q.2
@[simp] theorem localCoeffPiRow_apply (Pi : Fin L → Matrix (Fin K) (Fin K) ℂ)
    (k : Fin K) (q : Fin L × Fin K) : localCoeffPiRow Pi k q = Pi q.1 k q.2 := by rfl

theorem localCoeffDiagBlock_posDef {Pi : Fin L → Matrix (Fin K) (Fin K) ℂ}
    (hPi1 : ∀ l, (1 - Pi l).PosDef) : (localCoeffDiagBlock Pi).PosDef := by
  have hHerm : (localCoeffDiagBlock Pi).IsHermitian := by
    ext p q; by_cases hpq : p.1 = q.1
    · simpa [hpq] using (hPi1 q.1).isHermitian.apply p.2 q.2
    · simp [hpq, Ne.symm hpq]
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hHerm, fun x hx ↦ ?_⟩
  have hsum : star x ⬝ᵥ (localCoeffDiagBlock Pi *ᵥ x) =
      ∑ l : Fin L, star (fun k ↦ x (l, k)) ⬝ᵥ ((1 - Pi l) *ᵥ (fun k ↦ x (l, k))) := by
    simp only [dotProduct, Matrix.mulVec, localCoeffDiagBlock_apply, _root_.Pi.star_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k' _ ↦ by simp [ite_mul]
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
  exact hsum ▸ Finset.sum_pos' (fun l _ ↦ (hPi1 l).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨p.1, Finset.mem_univ _, (hPi1 p.1).dotProduct_mulVec_pos fun h0 ↦ hp (congrFun h0 p.2)⟩

private theorem one_add_mul_one_sub_inv_eq {M : Matrix (Fin K) (Fin K) ℂ}
    (hM1 : (1 - M).PosDef) : (1 : Matrix (Fin K) (Fin K) ℂ) + M * (1 - M)⁻¹ = (1 - M)⁻¹ := by
  have h := Matrix.mul_nonsing_inv (1 - M) ((Matrix.isUnit_iff_isUnit_det _).mp hM1.isUnit)
  rw [Matrix.sub_mul, Matrix.one_mul] at h; exact (sub_eq_iff_eq_add.mp h).symm

private theorem mul_one_sub_inv_posSemidef {M : Matrix (Fin K) (Fin K) ℂ}
    (hM0 : M.PosSemidef) (hM1 : (1 - M).PosDef) : (M * (1 - M)⁻¹).PosSemidef := by
  let S : Matrix (Fin K) (Fin K) ℂ := 1 - M
  have hmid : (1 : Matrix (Fin K) (Fin K) ℂ) - CFC.sqrt S * 1 * CFC.sqrt S = M := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hM1.posSemidef.nonneg]; simp [S]
  rw [eq_sub_of_add_eq' (one_add_mul_one_sub_inv_eq hM1), hM1.inv_sub_eq_conjugate 1, hmid]
  nth_rewrite 1 [← (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.inv.eq]
  exact hM0.conjTranspose_mul_mul_same (CFC.sqrt S)⁻¹

theorem localCoeffBlock_capacitance_posDef {Pi : Fin L → Matrix (Fin K) (Fin K) ℂ}
    (hPi0 : ∀ l, (Pi l).PosSemidef) (hPi1 : ∀ l, (1 - Pi l).PosDef) :
    ((1 : Matrix (Fin K) (Fin K) ℂ) + ∑ l : Fin L, Pi l * (1 - Pi l)⁻¹).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_sum Finset.univ fun l _ ↦ mul_one_sub_inv_posSemidef (hPi0 l) (hPi1 l))

private theorem localCoeffDiagBlock_mul_invBlock (Pi : Fin L → Matrix (Fin K) (Fin K) ℂ)
    (hPi1 : ∀ l, (1 - Pi l).PosDef) :
    localCoeffDiagBlock Pi * (Matrix.of fun p q : Fin L × Fin K ↦
      if p.1 = q.1 then (1 - Pi p.1)⁻¹ p.2 q.2 else 0) = 1 := by
  ext p q; simp only [Matrix.mul_apply, localCoeffDiagBlock_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1 (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp)]
  by_cases hpq : p.1 = q.1
  · simpa [hpq, Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff] using congrFun (congrFun
      (Matrix.mul_nonsing_inv (1 - Pi q.1) ((Matrix.isUnit_iff_isUnit_det _).mp
        (hPi1 q.1).isUnit)) p.2) q.2
  · simp [hpq, Prod.ext_iff]

private theorem localCoeffDiagBlock_inv_apply {Pi : Fin L → Matrix (Fin K) (Fin K) ℂ}
    (hPi1 : ∀ l, (1 - Pi l).PosDef) (p q : Fin L × Fin K) :
    (localCoeffDiagBlock Pi)⁻¹ p q = if p.1 = q.1 then (1 - Pi p.1)⁻¹ p.2 q.2 else 0 := by
  rw [Matrix.inv_eq_right_inv (localCoeffDiagBlock_mul_invBlock Pi hPi1)]; rfl

private theorem localCoeffPiRow_mul_diagInv_mul_colOnes {Pi : Fin L → Matrix (Fin K) (Fin K) ℂ}
    (hPi1 : ∀ l, (1 - Pi l).PosDef) :
    localCoeffPiRow Pi * (localCoeffDiagBlock Pi)⁻¹ * localCoeffColOnes L K =
      ∑ l : Fin L, Pi l * (1 - Pi l)⁻¹ := by
  rw [Matrix.mul_assoc]; ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, localCoeffDiagBlock_inv_apply hPi1,
    Fintype.sum_prod_type]

theorem localCoeffBlock_system_isUnit {Pi : Fin L → Matrix (Fin K) (Fin K) ℂ}
    (hPi0 : ∀ l, (Pi l).PosSemidef) (hPi1 : ∀ l, (1 - Pi l).PosDef) :
    IsUnit (localCoeffDiagBlock Pi + localCoeffColOnes L K * localCoeffPiRow Pi) := by
  have hCapPos : ((1 : Matrix (Fin K) (Fin K) ℂ) +
      localCoeffPiRow Pi * (localCoeffDiagBlock Pi)⁻¹ * localCoeffColOnes L K).PosDef := by
    rw [localCoeffPiRow_mul_diagInv_mul_colOnes hPi1]
    exact localCoeffBlock_capacitance_posDef hPi0 hPi1
  simpa using (woodbury_matrix_identity (localCoeffColOnes L K) (localCoeffPiRow Pi)
    (localCoeffDiagBlock_posDef hPi1).isUnit (isUnit_one (M := Matrix (Fin K) (Fin K) ℂ))
    (by simpa using hCapPos.isUnit)).1

/-- Explicit closed-form block solution
`C_l := (I - Π_l)⁻¹ (I + ∑_j Π_j (I - Π_j)⁻¹)⁻¹` (`ms.tex:618-625`). -/
noncomputable def localCoeffBlockSol (Pi : Fin L → Matrix (Fin K) (Fin K) ℂ) (l : Fin L) :
    Matrix (Fin K) (Fin K) ℂ :=
  (1 - Pi l)⁻¹ * ((1 : Matrix (Fin K) (Fin K) ℂ) + ∑ j : Fin L, Pi j * (1 - Pi j)⁻¹)⁻¹
theorem localCoeffBlockSol_def (Pi : Fin L → Matrix (Fin K) (Fin K) ℂ) (l : Fin L) :
    localCoeffBlockSol Pi l = (1 - Pi l)⁻¹ *
      ((1 : Matrix (Fin K) (Fin K) ℂ) + ∑ j : Fin L, Pi j * (1 - Pi j)⁻¹)⁻¹ := by rfl

theorem localCoeffBlockSol_eq (Pi : Fin L → Matrix (Fin K) (Fin K) ℂ)
    (hPi0 : ∀ l, (Pi l).PosSemidef) (hPi1 : ∀ l, (1 - Pi l).PosDef) (l : Fin L) :
    localCoeffBlockSol Pi l + ∑ j ∈ Finset.univ.erase l, Pi j * localCoeffBlockSol Pi j = 1 := by
  let S := (1 : Matrix (Fin K) (Fin K) ℂ) + ∑ j : Fin L, Pi j * (1 - Pi j)⁻¹
  have hsum : (1 - Pi l)⁻¹ + ∑ j ∈ Finset.univ.erase l, Pi j * (1 - Pi j)⁻¹ = S := by
    rw [← one_add_mul_one_sub_inv_eq (hPi1 l), add_assoc,
      Finset.add_sum_erase Finset.univ (fun j ↦ Pi j * (1 - Pi j)⁻¹) (Finset.mem_univ l)]
  rw [show localCoeffBlockSol Pi l + ∑ j ∈ Finset.univ.erase l, Pi j * localCoeffBlockSol Pi j =
      ((1 - Pi l)⁻¹ + ∑ j ∈ Finset.univ.erase l, Pi j * (1 - Pi j)⁻¹) * S⁻¹ from by
        simp only [localCoeffBlockSol_def]; rw [Matrix.add_mul, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ (Matrix.mul_assoc _ _ _).symm, hsum]
  exact Matrix.mul_nonsing_inv S
    ((Matrix.isUnit_iff_isUnit_det _).mp (localCoeffBlock_capacitance_posDef hPi0 hPi1).isUnit)

private theorem localCoeffBlock_eq_iff_blockSystem (Pi C : Fin L → Matrix (Fin K) (Fin K) ℂ) :
    (∀ l, C l + ∑ j ∈ Finset.univ.erase l, Pi j * C j = 1) ↔
      (localCoeffDiagBlock Pi + localCoeffColOnes L K * localCoeffPiRow Pi) *
        (Matrix.of fun (p : Fin L × Fin K) (k : Fin K) ↦ C p.1 p.2 k) =
        localCoeffColOnes L K := by
  let Cmat : Matrix (Fin L × Fin K) (Fin K) ℂ := Matrix.of fun p k ↦ C p.1 p.2 k
  have hrow : ∀ l i k,
      ((localCoeffDiagBlock Pi + localCoeffColOnes L K * localCoeffPiRow Pi) * Cmat) (l, i) k =
        (C l + ∑ j ∈ Finset.univ.erase l, Pi j * C j) i k := fun l i k ↦ by
    rw [Matrix.add_mul, Matrix.add_apply, Matrix.mul_assoc,
      show (localCoeffDiagBlock Pi * Cmat) (l, i) k = ((1 - Pi l) * C l) i k from by
        simp [Matrix.mul_apply, Fintype.sum_prod_type, Cmat, ite_mul],
      show (localCoeffColOnes L K * (localCoeffPiRow Pi * Cmat)) (l, i) k =
          ∑ l' : Fin L, (Pi l' * C l') i k from by
        simp [Matrix.mul_apply, Cmat, Fintype.sum_prod_type, ite_mul],
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (Pi j * C j) i k) (Finset.mem_univ l),
      ← add_assoc, show ((1 - Pi l) * C l) i k + (Pi l * C l) i k = C l i k from by
        rw [← Matrix.add_apply, ← Matrix.add_mul, sub_add_cancel, Matrix.one_mul],
      Matrix.add_apply, Matrix.sum_apply]
  constructor
  · intro h; ext ⟨l, i⟩ k; rw [hrow l i k, h l]; simp [Matrix.one_apply]
  · intro h l; ext i k
    have hij := congrFun (congrFun h (l, i)) k; rw [hrow l i k] at hij
    simpa [Matrix.one_apply] using hij

theorem localCoeffBlock_existsUnique {Pi : Fin L → Matrix (Fin K) (Fin K) ℂ}
    (hPi0 : ∀ l, (Pi l).PosSemidef) (hPi1 : ∀ l, (1 - Pi l).PosDef) :
    ∃! C : Fin L → Matrix (Fin K) (Fin K) ℂ,
      ∀ l, C l + ∑ j ∈ Finset.univ.erase l, Pi j * C j = 1 := by
  refine ⟨localCoeffBlockSol Pi, localCoeffBlockSol_eq Pi hPi0 hPi1, fun C hC ↦ ?_⟩
  let A := localCoeffDiagBlock Pi + localCoeffColOnes L K * localCoeffPiRow Pi
  have hmat := congrArg (A⁻¹ * ·) (((localCoeffBlock_eq_iff_blockSystem Pi C).mp hC).trans
    ((localCoeffBlock_eq_iff_blockSystem Pi (localCoeffBlockSol Pi)).mp
      (localCoeffBlockSol_eq Pi hPi0 hPi1)).symm)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A
    ((Matrix.isUnit_iff_isUnit_det _).mp (localCoeffBlock_system_isUnit hPi0 hPi1)),
    Matrix.one_mul, Matrix.one_mul] at hmat
  ext l i k; exact congrFun (congrFun hmat (l, i)) k

theorem localCoeffBlock_explicit_formula {Pi C : Fin L → Matrix (Fin K) (Fin K) ℂ}
    (hPi0 : ∀ l, (Pi l).PosSemidef) (hPi1 : ∀ l, (1 - Pi l).PosDef)
    (hC : ∀ l, C l + ∑ j ∈ Finset.univ.erase l, Pi j * C j = 1) :
    ∀ l, C l = (1 - Pi l)⁻¹ *
      ((1 : Matrix (Fin K) (Fin K) ℂ) + ∑ j : Fin L, Pi j * (1 - Pi j)⁻¹)⁻¹ := fun l ↦ by
  obtain ⟨_, _, huniq⟩ := localCoeffBlock_existsUnique hPi0 hPi1
  rw [(huniq C hC).trans (huniq (localCoeffBlockSol Pi) (localCoeffBlockSol_eq Pi hPi0 hPi1)).symm,
    localCoeffBlockSol_def]

private theorem inv_diagonal_of_posDef {M : Matrix (Fin K) (Fin K) ℂ} (hM : M.PosDef)
    {d : Fin K → ℂ} (hd : M = Matrix.diagonal d) :
    M⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := by
  have hne : ∀ k, d k ≠ 0 := fun k hk ↦ lt_irrefl 0 (by simpa [hd, hk] using hM.diag_pos (i := k))
  refine Matrix.inv_eq_right_inv ?_
  rw [hd, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h; simp [mul_inv_cancel₀ (hne i)]
  · simp [h]

theorem localCoeffBlock_diagonal_of_diagonal {Pi C : Fin L → Matrix (Fin K) (Fin K) ℂ}
    (hPi0 : ∀ l, (Pi l).PosSemidef) (hPi1 : ∀ l, (1 - Pi l).PosDef)
    (hdiag : ∀ l, ∃ d : Fin K → ℂ, Pi l = Matrix.diagonal d)
    (hC : ∀ l, C l + ∑ j ∈ Finset.univ.erase l, Pi j * C j = 1) :
    ∃ c : Fin L → Fin K → ℂ, ∀ l, C l = Matrix.diagonal (c l) := by
  choose d hd using hdiag
  have h1sub : ∀ l, (1 - Pi l)⁻¹ = Matrix.diagonal (fun k ↦ (1 - d l k)⁻¹) := fun l ↦
    inv_diagonal_of_posDef (hPi1 l) (by rw [hd l]; ext i j; by_cases h : i = j <;> simp [h])
  have hsum : (1 : Matrix (Fin K) (Fin K) ℂ) + ∑ j : Fin L, Pi j * (1 - Pi j)⁻¹ =
      Matrix.diagonal (fun k ↦ 1 + ∑ j : Fin L, d j k * (1 - d j k)⁻¹) := by
    simp_rw [fun j ↦ show Pi j * (1 - Pi j)⁻¹ = Matrix.diagonal (fun k ↦ d j k * (1 - d j k)⁻¹)
      from by rw [h1sub j, hd j, Matrix.diagonal_mul_diagonal]]
    ext i k; by_cases h : i = k <;> simp [h, Matrix.sum_apply]
  have hsinv := inv_diagonal_of_posDef (localCoeffBlock_capacitance_posDef hPi0 hPi1) hsum
  refine ⟨fun l k ↦ (1 - d l k)⁻¹ * (1 + ∑ j : Fin L, d j k * (1 - d j k)⁻¹)⁻¹, fun l ↦ ?_⟩
  rw [localCoeffBlock_explicit_formula hPi0 hPi1 hC l, h1sub l, hsinv, Matrix.diagonal_mul_diagonal]

end AppendixLocalBlock

/-! ### 5. Appendix A-E: Deterministic Unidirectional Step Engine -/

section AppendixUnidirectional

variable {K N : ℕ}

theorem unidirectionalStep_posDef_sub {Pi : Matrix (Fin K) (Fin K) ℂ}
    (hPi1 : (1 - Pi).PosDef) {Sigma : Matrix (Fin N) (Fin N) ℂ} (hSigma : Sigma.PosSemidef)
    {P : ℝ} (hP : 0 < P) (H_hat : Matrix (Fin K) (Fin N) ℂ) :
    ((H_hatᴴ * H_hat + Sigma + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) -
      H_hatᴴ * Pi * H_hat).PosDef := by
  rw [show (H_hatᴴ * H_hat + Sigma + ((P⁻¹ : ℝ) : ℂ) • 1) - H_hatᴴ * Pi * H_hat =
      (Sigma + ((P⁻¹ : ℝ) : ℂ) • 1) + H_hatᴴ * (1 - Pi) * H_hat from by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel]
  have h1 : (Sigma + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef :=
    Matrix.PosDef.posSemidef_add hSigma
      ((Matrix.PosDef.one).smul (Complex.pos_iff.mpr ⟨inv_pos.mpr hP, rfl⟩))
  exact Matrix.PosDef.add_posSemidef h1 (hPi1.posSemidef.conjTranspose_mul_mul_same H_hat)

private theorem unidirectionalStep_fac {Pi : Matrix (Fin K) (Fin K) ℂ}
    {Sigma : Matrix (Fin N) (Fin N) ℂ} (hSigma : Sigma.PosSemidef) {P : ℝ} (hP : 0 < P)
    (H_hat : Matrix (Fin K) (Fin N) ℂ) :
    let Q := H_hatᴴ * H_hat + Sigma + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    Q * ((1 : Matrix (Fin N) (Fin N) ℂ) - (Q⁻¹ * H_hatᴴ) * Pi * H_hat) =
      Q - H_hatᴴ * Pi * H_hat := by
  intro Q
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_regGram H_hat hSigma (inv_pos.mpr hP)).isUnit
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc Q, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mul]

theorem unidirectionalStep_isUnit {Pi : Matrix (Fin K) (Fin K) ℂ}
    (hPi1 : (1 - Pi).PosDef) {Sigma : Matrix (Fin N) (Fin N) ℂ} (hSigma : Sigma.PosSemidef)
    {P : ℝ} (hP : 0 < P) (H_hat : Matrix (Fin K) (Fin N) ℂ) :
    let Q := H_hatᴴ * H_hat + Sigma + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let F := Q⁻¹ * H_hatᴴ
    let P_mat := H_hat * F
    IsUnit ((1 : Matrix (Fin N) (Fin N) ℂ) - F * Pi * H_hat) ∧
      IsUnit ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi * P_mat) := by
  intro Q F P_mat
  have hUnit1 : IsUnit ((1 : Matrix (Fin N) (Fin N) ℂ) - F * Pi * H_hat) :=
    (inverse_product_identity (by
      rw [unidirectionalStep_fac hSigma hP H_hat]
      exact (unidirectionalStep_posDef_sub hPi1 hSigma hP H_hat).isUnit)).2.1
  have hPush := (push_through_identity (A := -F) (B := Pi * H_hat) (by
    rwa [show 1 + (-F) * (Pi * H_hat) = 1 - F * Pi * H_hat from by
      simp only [Matrix.neg_mul, ← Matrix.mul_assoc]; abel])).1
  rw [show 1 + (Pi * H_hat) * (-F) = 1 - Pi * P_mat from by
    simp only [P_mat, Matrix.mul_neg, Matrix.mul_assoc]; abel] at hPush
  exact ⟨hUnit1, hPush⟩

theorem unidirectionalStep_proj_inv_eq {Pi : Matrix (Fin K) (Fin K) ℂ}
    (hPi1 : (1 - Pi).PosDef) {Sigma : Matrix (Fin N) (Fin N) ℂ} (hSigma : Sigma.PosSemidef)
    {P : ℝ} (hP : 0 < P) (H_hat : Matrix (Fin K) (Fin N) ℂ) :
    let Q := H_hatᴴ * H_hat + Sigma + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let F := Q⁻¹ * H_hatᴴ
    let P_mat := H_hat * F
    H_hat * (Q - H_hatᴴ * Pi * H_hat)⁻¹ * H_hatᴴ =
      P_mat * ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi * P_mat)⁻¹ := by
  intro Q F P_mat
  have hQ : Q.PosDef := posDef_regGram H_hat hSigma (inv_pos.mpr hP)
  have hUnit := unidirectionalStep_isUnit hPi1 hSigma hP H_hat
  have hInv : (Q - H_hatᴴ * Pi * H_hat)⁻¹ = (1 - F * Pi * H_hat)⁻¹ * Q⁻¹ := by
    rw [← unidirectionalStep_fac hSigma hP H_hat]
    exact (inverse_product_identity (hQ.isUnit.mul hUnit.1)).2.2
  have hPush1 : H_hat * (1 - F * Pi * H_hat)⁻¹ = (1 - P_mat * Pi)⁻¹ * H_hat := by
    have hA : 1 + (-F * Pi) * H_hat = 1 - F * Pi * H_hat := by
      simp only [Matrix.neg_mul]; abel
    have hp := (push_through_identity (A := -F * Pi) (B := H_hat) (hA ▸ hUnit.1)).2
    rwa [hA, show 1 + H_hat * (-F * Pi) = 1 - P_mat * Pi from by
      simp only [P_mat, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel] at hp
  have hPush2 : (1 - P_mat * Pi)⁻¹ * P_mat = P_mat * (1 - Pi * P_mat)⁻¹ := by
    have hA : 1 + (-Pi) * P_mat = 1 - Pi * P_mat := by
      simp only [Matrix.neg_mul]; abel
    have hp := (push_through_identity (A := -Pi) (B := P_mat) (hA ▸ hUnit.2)).2
    rw [hA, show 1 + P_mat * (-Pi) = 1 - P_mat * Pi from by
      simp only [Matrix.mul_neg]; abel] at hp
    exact hp.symm
  rw [hInv, ← Matrix.mul_assoc H_hat, Matrix.mul_assoc _ Q⁻¹ H_hatᴴ, hPush1, Matrix.mul_assoc]
  exact hPush2

theorem unidirectionalStep_V_add_mul_VBar {Pi P_mat : Matrix (Fin K) (Fin K) ℂ}
    (hUnit : IsUnit ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi * P_mat)) :
    let V := ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi * P_mat)⁻¹ * (1 - Pi)
    let V_bar := (1 : Matrix (Fin K) (Fin K) ℂ) - P_mat * V
    V + Pi * V_bar = 1 := by
  intro V V_bar
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  rw [show V + Pi * V_bar = (1 - Pi * P_mat) * V + Pi from by dsimp [V_bar]; noncomm_ring]
  dsimp [V]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_add_cancel]

private theorem unidirectionalStep_sandwich_identity {Pi : Matrix (Fin K) (Fin K) ℂ}
    (hPi1 : (1 - Pi).PosDef) {Sigma : Matrix (Fin N) (Fin N) ℂ} (hSigma : Sigma.PosSemidef)
    {P : ℝ} (hP : 0 < P) (H_hat : Matrix (Fin K) (Fin N) ℂ) :
    let Q := H_hatᴴ * H_hat + Sigma + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let P_mat := H_hat * (Q⁻¹ * H_hatᴴ)
    let S := CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi)
    let H_tilde := S * H_hat
    let P_tilde := H_tilde * (H_tildeᴴ * H_tilde + Sigma +
      ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * H_tildeᴴ
    S * (P_mat * ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi * P_mat)⁻¹) * S = P_tilde := by
  intro Q P_mat S H_tilde P_tilde
  have hS_herm : S.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
  have hS_sq : S * S = 1 - Pi := CFC.sqrt_mul_sqrt_self _ hPi1.posSemidef.nonneg
  have hQ_sub : H_tildeᴴ * H_tilde + Sigma + ((P⁻¹ : ℝ) : ℂ) • 1 = Q - H_hatᴴ * Pi * H_hat := by
    rw [show H_tildeᴴ * H_tilde = H_hatᴴ * (S * S) * H_hat from by
      simp only [H_tilde, Matrix.conjTranspose_mul, Matrix.mul_assoc, hS_herm.eq], hS_sq]
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel
  rw [← unidirectionalStep_proj_inv_eq hPi1 hSigma hP H_hat, ← hQ_sub]
  dsimp only [P_tilde, H_tilde]; rw [Matrix.conjTranspose_mul, hS_herm.eq]
  simp only [Matrix.mul_assoc]

theorem unidirectionalStep_nextPi_eq {Pi : Matrix (Fin K) (Fin K) ℂ}
    (_hPi0 : Pi.PosSemidef) (hPi1 : (1 - Pi).PosDef) {Sigma : Matrix (Fin N) (Fin N) ℂ}
    (hSigma : Sigma.PosSemidef) {P : ℝ} (hP : 0 < P) (H_hat : Matrix (Fin K) (Fin N) ℂ) :
    let Q := H_hatᴴ * H_hat + Sigma + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let F := Q⁻¹ * H_hatᴴ
    let P_mat := H_hat * F
    let V := ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi * P_mat)⁻¹ * (1 - Pi)
    let V_bar := (1 : Matrix (Fin K) (Fin K) ℂ) - P_mat * V
    let H_tilde := CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi) * H_hat
    let P_tilde := H_tilde * (H_tildeᴴ * H_tilde + Sigma +
      ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * H_tildeᴴ
    P_mat * V + Pi * V_bar = Pi + CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi) * P_tilde *
      CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi) := by
  intro Q F P_mat V V_bar H_tilde P_tilde
  let S := CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi)
  have hS_sq : S * S = 1 - Pi := CFC.sqrt_mul_sqrt_self _ hPi1.posSemidef.nonneg
  change P_mat * V + Pi * V_bar = Pi + S * P_tilde * S
  calc P_mat * V + Pi * V_bar
      = Pi + (1 - Pi) * (P_mat * V) := by dsimp only [V_bar]; noncomm_ring
    _ = Pi + (S * S) * (P_mat * ((1 - Pi * P_mat)⁻¹ * (S * S))) := by
        dsimp only [V]; rw [hS_sq]
    _ = Pi + S * (S * (P_mat * (1 - Pi * P_mat)⁻¹) * S) * S := by noncomm_ring
    _ = Pi + S * P_tilde * S := by rw [unidirectionalStep_sandwich_identity hPi1 hSigma hP H_hat]

theorem unidirectionalStep_nextPi_posSemidef {Pi : Matrix (Fin K) (Fin K) ℂ}
    (hPi0 : Pi.PosSemidef) (hPi1 : (1 - Pi).PosDef) {Sigma : Matrix (Fin N) (Fin N) ℂ}
    (hSigma : Sigma.PosSemidef) {P : ℝ} (hP : 0 < P) (H_hat : Matrix (Fin K) (Fin N) ℂ) :
    let Q := H_hatᴴ * H_hat + Sigma + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let F := Q⁻¹ * H_hatᴴ
    let P_mat := H_hat * F
    let V := ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi * P_mat)⁻¹ * (1 - Pi)
    let V_bar := (1 : Matrix (Fin K) (Fin K) ℂ) - P_mat * V
    (P_mat * V + Pi * V_bar).PosSemidef ∧
      ((1 : Matrix (Fin K) (Fin K) ℂ) - (P_mat * V + Pi * V_bar)).PosDef := by
  intro Q F P_mat V V_bar
  let S := CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi)
  let H_tilde := S * H_hat
  let P_tilde := H_tilde *
    (H_tildeᴴ * H_tilde + Sigma + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * H_tildeᴴ
  have heq : P_mat * V + Pi * V_bar = Pi + S * P_tilde * S :=
    unidirectionalStep_nextPi_eq hPi0 hPi1 hSigma hP H_hat
  have hS_herm : S.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
  have hS_sq : S * S = 1 - Pi := CFC.sqrt_mul_sqrt_self _ hPi1.posSemidef.nonneg
  refine ⟨by rw [heq]; refine hPi0.add ?_; nth_rewrite 2 [← hS_herm.eq]; exact
      (posSemidef_mmseProj H_tilde hSigma (inv_pos.mpr hP)).mul_mul_conjTranspose_same S, ?_⟩
  have hsub : (1 : Matrix (Fin K) (Fin K) ℂ) - (P_mat * V + Pi * V_bar) =
      star S * (1 - P_tilde) * S := by
    rw [heq, Matrix.star_eq_conjTranspose, hS_herm.eq,
      show S * (1 - P_tilde) * S = S * S - S * P_tilde * S from by noncomm_ring, hS_sq]
    noncomm_ring
  rw [hsub]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff
    (hPi1.isStrictlyPositive.isUnit_cfcSqrt _)).mpr
    (posDef_one_sub_mmseProj H_tilde hSigma (inv_pos.mpr hP))

theorem unidirectionalStep_V_eq {Pi : Matrix (Fin K) (Fin K) ℂ}
    (_hPi0 : Pi.PosSemidef) (hPi1 : (1 - Pi).PosDef) {Sigma : Matrix (Fin N) (Fin N) ℂ}
    (hSigma : Sigma.PosSemidef) {P : ℝ} (hP : 0 < P) (H_hat : Matrix (Fin K) (Fin N) ℂ) :
    let Q := H_hatᴴ * H_hat + Sigma + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let F := Q⁻¹ * H_hatᴴ
    let P_mat := H_hat * F
    let V := ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi * P_mat)⁻¹ * (1 - Pi)
    let H_tilde := CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi) * H_hat
    let P_tilde := H_tilde * (H_tildeᴴ * H_tilde + Sigma +
      ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * H_tildeᴴ
    V = (1 - Pi) + Pi * (CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi))⁻¹ * P_tilde *
      CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi) := by
  intro Q F P_mat V H_tilde P_tilde
  let S := CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi)
  have hS_sq : S * S = 1 - Pi := CFC.sqrt_mul_sqrt_self _ hPi1.posSemidef.nonneg
  have hPV : P_mat * V = S⁻¹ * P_tilde * S := by
    have hS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S
      ((Matrix.isUnit_iff_isUnit_det _).mp (hPi1.isStrictlyPositive.isUnit_cfcSqrt _))
    have hsand : S * (P_mat * (1 - Pi * P_mat)⁻¹) * S = P_tilde :=
      unidirectionalStep_sandwich_identity hPi1 hSigma hP H_hat
    dsimp only [V]; rw [← hsand]
    calc P_mat * ((1 - Pi * P_mat)⁻¹ * (1 - Pi))
        = (S⁻¹ * S) * (P_mat * (1 - Pi * P_mat)⁻¹ * (S * S)) := by
          rw [hS, hS_sq, Matrix.one_mul]; noncomm_ring
      _ = S⁻¹ * (S * (P_mat * (1 - Pi * P_mat)⁻¹) * S) * S := by noncomm_ring
  conv_lhs =>
    rw [show V = 1 - Pi * (1 - P_mat * V) from eq_sub_of_add_eq
      (unidirectionalStep_V_add_mul_VBar (unidirectionalStep_isUnit hPi1 hSigma hP H_hat).2)]
  rw [show 1 - Pi * (1 - P_mat * V) = (1 - Pi) + Pi * (P_mat * V) from by noncomm_ring, hPV]
  change (1 - Pi) + Pi * (S⁻¹ * P_tilde * S) = (1 - Pi) + Pi * S⁻¹ * P_tilde * S; noncomm_ring

end AppendixUnidirectional

end Papers.arxiv_2104_15027
