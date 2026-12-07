module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Sanda Lefteriu, "An
   efficient, memory-saving approach for the Loewner framework", arXiv:2103.07146 (v1),
   https://arxiv.org/abs/2103.07146. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.HSSMatrix
public import Papers.arxiv_2103_07146.RealTransform

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Real-Arithmetic HSS Pencil Products, Rank Bounds, and Closure (`arXiv:2103.07146v1`)

Formalization of the real-arithmetic Cauchy–Hadamard decompositions, `4(p + q)` rank bounds,
HSS-accelerated inexact matrix-vector products, real Loewner HSS closure, and `Odd&Even (Real)`
joint non-vacuity witness from Palitta and Lefteriu (*An efficient, memory-saving approach for
the Loewner framework*, `arXiv:2103.07146v1`, `main.tex`,
lines 451–476, Table 2, lines 642–643, Remark 3 Footnote 3, and Remark 7
(line 665)) over standard Lean axioms, strictly inside
`namespace Papers.arxiv_2103_07146`:

1. **Real Cauchy–Hadamard decompositions and `4(p + q)` rank bounds**: diagonal-Cauchy sum
   expansions for real squared-Sylvester solutions `𝕃_r` and `𝕊_r`, exact matrix-vector product
   formula for `(𝕊_r - x • 𝕃_r) *ᵥ y`, and rank bounds `rank(𝕃_r), rank(𝕊_r) ≤ 2(p + q) rank(𝒞_r)`
   and `rank(𝕊_r - x • 𝕃_r) ≤ 4(p + q) rank(𝒞_r)`.
2. **Inexact real pencil matvecs and spectral-norm perturbation bounds**: `realApproxPencilMulVec`,
   its two-pass `G.fastMulVec` realization `realHssApproxPencilMulVec`, the error operator
   `realInexactErrorMatrix`, exact error decomposition, and `2(p + q)` spectral-norm bounds.
3. **Linear FLOP complexity and real Loewner HSS closure**: `realHssApproxPencilMulVecFlops`
   with linear `O((p + q) * (α + β + 1) * N)` bound `realHssApproxPencilMulVecFlops_le`, and the
   constructive `(2 * (p + q) * α, 2 * (p + q) * β)`-HSS generator `realLoewnerHSSGen` with
   inverse HSS preservation `exists_inv_realLoewnerHSSGen`.
4. **Joint non-vacuity witness (`m = 2`, `N = 4`, `Odd&Even (Real)`)**:
   `oddEven_real_fin_four_witness`.
-/

public section

namespace Papers.arxiv_2103_07146

open scoped Matrix

/-! ### 1. Real Cauchy–Hadamard Expansions and `4(p + q)` Rank Bounds -/

section RealCauchyHadamardAndRankBounds

private lemma mul_eq_sum_vecMulVec_col_row {α β γ R : Type*} [Semiring R] [Fintype β]
    (A : Matrix α β R) (B : Matrix β γ R) :
    A * B = ∑ j : β, Matrix.vecMulVec (A.col j) (B.row j) := by
  ext h k; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma hadamard_mul_eq_sum_diagonal_mul_diagonal {ι κ R : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : Matrix ι ι R) (A : Matrix ι κ R) (B : Matrix κ ι R) :
    C ⊙ (A * B) = ∑ j : κ, Matrix.diagonal (A.col j) * C * Matrix.diagonal (B.row j) := by
  ext h k; rw [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; simp only [Matrix.col_apply,
    Matrix.row_apply]; ring

private lemma expand_sum_diagonal_mul_diagonal {ι κ_q κ_p R : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ_q] [Fintype κ_p]
    (C M_r Lam_r : Matrix ι ι R) (V_r : Matrix ι κ_q R) (R_r : Matrix κ_q ι R)
    (L_dir : Matrix ι κ_p R) (W_r : Matrix κ_p ι R) :
    C ⊙ (M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r) =
      (∑ j : κ_q, Matrix.diagonal ((M_r * V_r).col j) * C * Matrix.diagonal (R_r.row j) +
       ∑ j : κ_q, Matrix.diagonal (V_r.col j) * C * Matrix.diagonal ((R_r * Lam_r).row j)) -
      (∑ j : κ_p, Matrix.diagonal ((M_r * L_dir).col j) * C * Matrix.diagonal (W_r.row j) +
       ∑ j : κ_p, Matrix.diagonal (L_dir.col j) * C * Matrix.diagonal ((W_r * Lam_r).row j)) := by
  have hrhs : M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r =
      ((M_r * V_r) * R_r + V_r * (R_r * Lam_r)) -
        ((M_r * L_dir) * W_r + L_dir * (W_r * Lam_r)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hdist : ∀ X Y : Matrix ι ι R, C ⊙ (X - Y) = C ⊙ X - C ⊙ Y :=
    fun _ _ ↦ by ext h k; simp [mul_sub]
  have hadd : ∀ X Y : Matrix ι ι R, C ⊙ (X + Y) = C ⊙ X + C ⊙ Y :=
    fun _ _ ↦ by ext h k; simp [mul_add]
  rw [hrhs, hdist, hadd, hadd, hadamard_mul_eq_sum_diagonal_mul_diagonal,
    hadamard_mul_eq_sum_diagonal_mul_diagonal, hadamard_mul_eq_sum_diagonal_mul_diagonal,
    hadamard_mul_eq_sum_diagonal_mul_diagonal]

private lemma rank_sub_le {ι K : Type*} [Field K] [Fintype ι] (A B : Matrix ι ι K) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]; exact (Matrix.rank_add_le A (-B)).trans_eq (by rw [Matrix.rank_neg])

private lemma rank_mul_sub_mul_le {ι κ_q κ_p K : Type*} [Field K] [Fintype ι] [Fintype κ_q]
    [Fintype κ_p] (A : Matrix ι κ_q K) (B : Matrix κ_q ι K)
    (C : Matrix ι κ_p K) (D : Matrix κ_p ι K) :
    (A * B - C * D).rank ≤ Fintype.card κ_p + Fintype.card κ_q := by
  have h1 := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  have h2 := (Matrix.rank_mul_le_left C D).trans (Matrix.rank_le_card_width C)
  have hsub := rank_sub_le (A * B) (C * D); omega

private lemma rank_smul_le {ι K : Type*} [Field K] [Fintype ι] (x : K) (A : Matrix ι ι K) :
    (x • A).rank ≤ A.rank := by
  rw [Matrix.rank, Matrix.rank]; refine Submodule.finrank_mono ?_; rintro _ ⟨v, rfl⟩
  refine ⟨x • v, ?_⟩; ext i; change (A *ᵥ (x • v)) i = ((x • A) *ᵥ v) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

section FieldDecompositions

variable {ι κ_q κ_p K : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ_q] [Fintype κ_p]
  {mu_sq lam_sq : ι → K} {M_r Lam_r L_r S_r : Matrix ι ι K}
  {V_r : Matrix ι κ_q K} {R_r : Matrix κ_q ι K} {L_dir : Matrix ι κ_p K} {W_r : Matrix κ_p ι K}

/-- **Cauchy–Hadamard factorization for `L_r`** solving the squared Sylvester equation. -/
theorem eq_cauchy_hadamard_of_sq_sylvester (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    (hL : Matrix.diagonal mu_sq * L_r - L_r * Matrix.diagonal lam_sq =
      M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r) :
    L_r = cauchyDiffMatrix mu_sq lam_sq ⊙
      (M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r) :=
  eq_cauchy_hadamard_of_diagonal_sylvester hdisj hL
/-- **Cauchy–Hadamard factorization for `S_r`** solving the shifted squared Sylvester equation. -/
theorem eq_cauchy_hadamard_shifted_of_sq_sylvester (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    (hS : Matrix.diagonal mu_sq * S_r - S_r * Matrix.diagonal lam_sq =
      M_r * (M_r * V_r * R_r - L_dir * W_r * Lam_r) +
        (M_r * V_r * R_r - L_dir * W_r * Lam_r) * Lam_r) :
    S_r = cauchyDiffMatrix mu_sq lam_sq ⊙
      (M_r * (M_r * V_r * R_r - L_dir * W_r * Lam_r) +
        (M_r * V_r * R_r - L_dir * W_r * Lam_r) * Lam_r) :=
  eq_cauchy_hadamard_of_diagonal_sylvester hdisj hS
/-- **`2(p + q)`-term diagonal-Cauchy sum decomposition of `L_r`**. -/
theorem eq_sum_diagonal_cauchy_of_sq_sylvester (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    (hL : Matrix.diagonal mu_sq * L_r - L_r * Matrix.diagonal lam_sq =
      M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r) :
    L_r =
      (∑ j : κ_q, Matrix.diagonal ((M_r * V_r).col j) * cauchyDiffMatrix mu_sq lam_sq *
          Matrix.diagonal (R_r.row j) +
       ∑ j : κ_q, Matrix.diagonal (V_r.col j) * cauchyDiffMatrix mu_sq lam_sq *
          Matrix.diagonal ((R_r * Lam_r).row j)) -
      (∑ j : κ_p, Matrix.diagonal ((M_r * L_dir).col j) * cauchyDiffMatrix mu_sq lam_sq *
          Matrix.diagonal (W_r.row j) +
       ∑ j : κ_p, Matrix.diagonal (L_dir.col j) * cauchyDiffMatrix mu_sq lam_sq *
          Matrix.diagonal ((W_r * Lam_r).row j)) := by
  rw [eq_cauchy_hadamard_of_sq_sylvester hdisj hL,
    expand_sum_diagonal_mul_diagonal (cauchyDiffMatrix mu_sq lam_sq) M_r Lam_r V_r R_r L_dir W_r]
/-- **`2(p + q)`-term diagonal-Cauchy sum decomposition of `S_r`**. -/
theorem eq_sum_diagonal_cauchy_shifted_of_sq_sylvester (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    (hS : Matrix.diagonal mu_sq * S_r - S_r * Matrix.diagonal lam_sq =
      M_r * (M_r * V_r * R_r - L_dir * W_r * Lam_r) +
        (M_r * V_r * R_r - L_dir * W_r * Lam_r) * Lam_r) :
    S_r =
      (∑ j : κ_q, Matrix.diagonal ((M_r ^ 2 * V_r).col j) * cauchyDiffMatrix mu_sq lam_sq *
          Matrix.diagonal (R_r.row j) +
       ∑ j : κ_q, Matrix.diagonal ((M_r * V_r).col j) * cauchyDiffMatrix mu_sq lam_sq *
          Matrix.diagonal ((R_r * Lam_r).row j)) -
      (∑ j : κ_p, Matrix.diagonal ((M_r * L_dir).col j) * cauchyDiffMatrix mu_sq lam_sq *
          Matrix.diagonal ((W_r * Lam_r).row j) +
       ∑ j : κ_p, Matrix.diagonal (L_dir.col j) * cauchyDiffMatrix mu_sq lam_sq *
          Matrix.diagonal ((W_r * Lam_r ^ 2).row j)) := by
  have hrew : M_r * (M_r * V_r * R_r - L_dir * W_r * Lam_r) +
        (M_r * V_r * R_r - L_dir * W_r * Lam_r) * Lam_r =
      M_r * ((M_r * V_r) * R_r - L_dir * (W_r * Lam_r)) +
        ((M_r * V_r) * R_r - L_dir * (W_r * Lam_r)) * Lam_r := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [eq_cauchy_hadamard_shifted_of_sq_sylvester hdisj hS, hrew,
    expand_sum_diagonal_mul_diagonal (cauchyDiffMatrix mu_sq lam_sq) M_r Lam_r
      (M_r * V_r) R_r L_dir (W_r * Lam_r)]
  simp only [sq, Matrix.mul_assoc]
/-- **Exact real matrix-vector product formula** for `(S_r - x • L_r) *ᵥ y`. -/
theorem sub_smul_mulVec_eq_of_sq_sylvester (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    (hL : Matrix.diagonal mu_sq * L_r - L_r * Matrix.diagonal lam_sq =
      M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r)
    (hshift : S_r - L_r * Lam_r = V_r * R_r) (x : K) (y : ι → K) :
    (S_r - x • L_r) *ᵥ y =
      let y_tilde := (Lam_r - x • 1) *ᵥ y
      ((∑ j : κ_q, (M_r * V_r).col j *
          (cauchyDiffMatrix mu_sq lam_sq *ᵥ (R_r.row j * y_tilde)) +
        ∑ j : κ_q, V_r.col j *
          (cauchyDiffMatrix mu_sq lam_sq *ᵥ ((R_r * Lam_r).row j * y_tilde))) -
       (∑ j : κ_p, (M_r * L_dir).col j *
          (cauchyDiffMatrix mu_sq lam_sq *ᵥ (W_r.row j * y_tilde)) +
        ∑ j : κ_p, L_dir.col j *
          (cauchyDiffMatrix mu_sq lam_sq *ᵥ ((W_r * Lam_r).row j * y_tilde)))) +
      (V_r * R_r) *ᵥ y := by
  have hpencil : S_r - x • L_r = L_r * (Lam_r - x • 1) + V_r * R_r := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← hshift]; abel
  rw [hpencil, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    eq_sum_diagonal_cauchy_of_sq_sylvester hdisj hL]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec,
    Matrix.diagonal_mul_diagonal_mulVec]
/-- **`2(p + q)` rank bound for `L_r`** solving the squared Sylvester equation. -/
theorem rank_le_of_sq_sylvester (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    (hL : Matrix.diagonal mu_sq * L_r - L_r * Matrix.diagonal lam_sq =
      M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r) :
    L_r.rank ≤ 2 * (Fintype.card κ_p + Fintype.card κ_q) *
      (cauchyDiffMatrix mu_sq lam_sq).rank := by
  set D := V_r * R_r - L_dir * W_r
  have hD := rank_mul_sub_mul_le V_r R_r L_dir W_r
  have hRHS : (M_r * D + D * Lam_r).rank ≤ 2 * (Fintype.card κ_p + Fintype.card κ_q) := by
    have h1 := (Matrix.rank_mul_le_right M_r D).trans hD
    have h2 := (Matrix.rank_mul_le_left D Lam_r).trans hD
    have hadd := Matrix.rank_add_le (M_r * D) (D * Lam_r)
    omega
  rw [eq_cauchy_hadamard_of_sq_sylvester hdisj hL]
  exact (Matrix.rank_hadamard_le _ _).trans
    ((Nat.mul_le_mul_left _ hRHS).trans_eq (mul_comm _ _))
/-- **`2(p + q)` rank bound for `S_r`** solving the shifted squared Sylvester equation. -/
theorem rank_shifted_le_of_sq_sylvester (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    (hS : Matrix.diagonal mu_sq * S_r - S_r * Matrix.diagonal lam_sq =
      M_r * (M_r * V_r * R_r - L_dir * W_r * Lam_r) +
        (M_r * V_r * R_r - L_dir * W_r * Lam_r) * Lam_r) :
    S_r.rank ≤ 2 * (Fintype.card κ_p + Fintype.card κ_q) *
      (cauchyDiffMatrix mu_sq lam_sq).rank := by
  set D_S := M_r * V_r * R_r - L_dir * W_r * Lam_r
  have hDS : D_S.rank ≤ Fintype.card κ_p + Fintype.card κ_q := by
    have heq : D_S = (M_r * V_r) * R_r - L_dir * (W_r * Lam_r) := by
      simp only [D_S, Matrix.mul_assoc]
    rw [heq]; exact rank_mul_sub_mul_le (M_r * V_r) R_r L_dir (W_r * Lam_r)
  have hRHS : (M_r * D_S + D_S * Lam_r).rank ≤ 2 * (Fintype.card κ_p + Fintype.card κ_q) := by
    have h1 := (Matrix.rank_mul_le_right M_r D_S).trans hDS
    have h2 := (Matrix.rank_mul_le_left D_S Lam_r).trans hDS
    have hadd := Matrix.rank_add_le (M_r * D_S) (D_S * Lam_r)
    omega
  rw [eq_cauchy_hadamard_shifted_of_sq_sylvester hdisj hS]
  exact (Matrix.rank_hadamard_le _ _).trans
    ((Nat.mul_le_mul_left _ hRHS).trans_eq (mul_comm _ _))
/-- **`4(p + q)` rank bound for the real pencil `S_r - x • L_r`**. -/
theorem rank_sub_smul_le_of_sq_sylvester (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    (hL : Matrix.diagonal mu_sq * L_r - L_r * Matrix.diagonal lam_sq =
      M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r)
    (hS : Matrix.diagonal mu_sq * S_r - S_r * Matrix.diagonal lam_sq =
      M_r * (M_r * V_r * R_r - L_dir * W_r * Lam_r) +
        (M_r * V_r * R_r - L_dir * W_r * Lam_r) * Lam_r) (x : K) :
    (S_r - x • L_r).rank ≤ 4 * (Fintype.card κ_p + Fintype.card κ_q) *
      (cauchyDiffMatrix mu_sq lam_sq).rank := by
  calc
    (S_r - x • L_r).rank ≤ S_r.rank + (x • L_r).rank := rank_sub_le _ _
    _ ≤ S_r.rank + L_r.rank := Nat.add_le_add_left (rank_smul_le x L_r) _
    _ ≤ 2 * (Fintype.card κ_p + Fintype.card κ_q) * (cauchyDiffMatrix mu_sq lam_sq).rank +
        2 * (Fintype.card κ_p + Fintype.card κ_q) * (cauchyDiffMatrix mu_sq lam_sq).rank :=
      Nat.add_le_add (rank_shifted_le_of_sq_sylvester hdisj hS) (rank_le_of_sq_sylvester hdisj hL)
    _ = 4 * (Fintype.card κ_p + Fintype.card κ_q) * (cauchyDiffMatrix mu_sq lam_sq).rank := by ring

end FieldDecompositions
end RealCauchyHadamardAndRankBounds

/-! ### 2. Real Inexact Pencil Matrix-Vector Products and Error Bounds -/

section RealInexactMatvec

section ApproxMulVec

variable {ι κ_q κ_p R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ_q] [Fintype κ_p]

/-- Inexact matrix-vector product approximating `(S_r - x • L_r) *ᵥ y` via `C_tilde`. -/
def realApproxPencilMulVec (M_r Lam_r : Matrix ι ι R) (V_r : Matrix ι κ_q R) (R_r : Matrix κ_q ι R)
    (L_dir : Matrix ι κ_p R) (W_r : Matrix κ_p ι R) (C_tilde : Matrix ι ι R)
    (x : R) (y : ι → R) : ι → R :=
  let y_tilde := (Lam_r - x • 1) *ᵥ y
  ((∑ j : κ_q, (M_r * V_r).col j * (C_tilde *ᵥ (R_r.row j * y_tilde)) +
    ∑ j : κ_q, V_r.col j * (C_tilde *ᵥ ((R_r * Lam_r).row j * y_tilde))) -
   (∑ j : κ_p, (M_r * L_dir).col j * (C_tilde *ᵥ (W_r.row j * y_tilde)) +
    ∑ j : κ_p, L_dir.col j * (C_tilde *ᵥ ((W_r * Lam_r).row j * y_tilde)))) +
  (V_r * R_r) *ᵥ y
/-- Definitional expansion of `realApproxPencilMulVec`. -/
theorem realApproxPencilMulVec_def (M_r Lam_r : Matrix ι ι R) (V_r : Matrix ι κ_q R)
    (R_r : Matrix κ_q ι R) (L_dir : Matrix ι κ_p R) (W_r : Matrix κ_p ι R) (C_tilde : Matrix ι ι R)
    (x : R) (y : ι → R) :
    realApproxPencilMulVec M_r Lam_r V_r R_r L_dir W_r C_tilde x y =
      let y_tilde := (Lam_r - x • 1) *ᵥ y
      ((∑ j : κ_q, (M_r * V_r).col j * (C_tilde *ᵥ (R_r.row j * y_tilde)) +
        ∑ j : κ_q, V_r.col j * (C_tilde *ᵥ ((R_r * Lam_r).row j * y_tilde))) -
       (∑ j : κ_p, (M_r * L_dir).col j * (C_tilde *ᵥ (W_r.row j * y_tilde)) +
        ∑ j : κ_p, L_dir.col j * (C_tilde *ᵥ ((W_r * Lam_r).row j * y_tilde)))) +
      (V_r * R_r) *ᵥ y := by rfl
@[simp, grind =] theorem realApproxPencilMulVec_apply (M_r Lam_r : Matrix ι ι R)
    (V_r : Matrix ι κ_q R) (R_r : Matrix κ_q ι R) (L_dir : Matrix ι κ_p R) (W_r : Matrix κ_p ι R)
    (C_tilde : Matrix ι ι R) (x : R) (y : ι → R) (i : ι) :
    realApproxPencilMulVec M_r Lam_r V_r R_r L_dir W_r C_tilde x y i =
      (let y_tilde := (Lam_r - x • 1) *ᵥ y
       ((∑ j : κ_q, (M_r * V_r).col j * (C_tilde *ᵥ (R_r.row j * y_tilde)) +
         ∑ j : κ_q, V_r.col j * (C_tilde *ᵥ ((R_r * Lam_r).row j * y_tilde))) -
        (∑ j : κ_p, (M_r * L_dir).col j * (C_tilde *ᵥ (W_r.row j * y_tilde)) +
         ∑ j : κ_p, L_dir.col j * (C_tilde *ᵥ ((W_r * Lam_r).row j * y_tilde)))) +
       (V_r * R_r) *ᵥ y) i := by rfl
/-- Two-pass HSS-accelerated matrix-free real Loewner pencil matrix-vector product via
`G.fastMulVec`. -/
def realHssApproxPencilMulVec {m : ℕ} {grp : ι → Fin m} {α β : ℕ}
    (M_r Lam_r : Matrix ι ι R) (V_r : Matrix ι κ_q R) (R_r : Matrix κ_q ι R)
    (L_dir : Matrix ι κ_p R) (W_r : Matrix κ_p ι R) (G : Matrix.HSSGen R grp α β)
    (x : R) (y : ι → R) : ι → R :=
  let y_tilde := (Lam_r - x • 1) *ᵥ y
  ((∑ j : κ_q, (M_r * V_r).col j * G.fastMulVec (R_r.row j * y_tilde) +
    ∑ j : κ_q, V_r.col j * G.fastMulVec ((R_r * Lam_r).row j * y_tilde)) -
   (∑ j : κ_p, (M_r * L_dir).col j * G.fastMulVec (W_r.row j * y_tilde) +
    ∑ j : κ_p, L_dir.col j * G.fastMulVec ((W_r * Lam_r).row j * y_tilde))) +
  V_r *ᵥ (R_r *ᵥ y)
/-- Definitional expansion of `realHssApproxPencilMulVec`. -/
theorem realHssApproxPencilMulVec_def {m : ℕ} {grp : ι → Fin m} {α β : ℕ}
    (M_r Lam_r : Matrix ι ι R) (V_r : Matrix ι κ_q R) (R_r : Matrix κ_q ι R)
    (L_dir : Matrix ι κ_p R) (W_r : Matrix κ_p ι R) (G : Matrix.HSSGen R grp α β)
    (x : R) (y : ι → R) :
    realHssApproxPencilMulVec M_r Lam_r V_r R_r L_dir W_r G x y =
      let y_tilde := (Lam_r - x • 1) *ᵥ y
      ((∑ j : κ_q, (M_r * V_r).col j * G.fastMulVec (R_r.row j * y_tilde) +
        ∑ j : κ_q, V_r.col j * G.fastMulVec ((R_r * Lam_r).row j * y_tilde)) -
       (∑ j : κ_p, (M_r * L_dir).col j * G.fastMulVec (W_r.row j * y_tilde) +
        ∑ j : κ_p, L_dir.col j * G.fastMulVec ((W_r * Lam_r).row j * y_tilde))) +
      V_r *ᵥ (R_r *ᵥ y) := by rfl
/-- `realHssApproxPencilMulVec` coincides with `realApproxPencilMulVec` at `C_tilde = G.toMatrix`.
-/
@[simp, grind =]
theorem realHssApproxPencilMulVec_eq_realApproxPencilMulVec {m : ℕ} {grp : ι → Fin m} {α β : ℕ}
    (M_r Lam_r : Matrix ι ι R) (V_r : Matrix ι κ_q R) (R_r : Matrix κ_q ι R)
    (L_dir : Matrix ι κ_p R) (W_r : Matrix κ_p ι R) (G : Matrix.HSSGen R grp α β)
    (x : R) (y : ι → R) :
    realHssApproxPencilMulVec M_r Lam_r V_r R_r L_dir W_r G x y =
      realApproxPencilMulVec M_r Lam_r V_r R_r L_dir W_r G.toMatrix x y := by
  simp only [realHssApproxPencilMulVec_def, realApproxPencilMulVec_def,
    Matrix.HSSGen.fastMulVec_eq_mulVec, Matrix.mulVec_mulVec]
/-- Evaluation of `realApproxPencilMulVec` via two-pass `G.fastMulVec` when `C_tilde = G.toMatrix`.
-/
theorem realApproxPencilMulVec_toMatrix_hssGen {m : ℕ} {grp : ι → Fin m} {α β : ℕ}
    (M_r Lam_r : Matrix ι ι R) (V_r : Matrix ι κ_q R) (R_r : Matrix κ_q ι R)
    (L_dir : Matrix ι κ_p R) (W_r : Matrix κ_p ι R) (G : Matrix.HSSGen R grp α β)
    (x : R) (y : ι → R) :
    realApproxPencilMulVec M_r Lam_r V_r R_r L_dir W_r G.toMatrix x y =
      let y_tilde := (Lam_r - x • 1) *ᵥ y
      ((∑ j : κ_q, (M_r * V_r).col j * G.fastMulVec (R_r.row j * y_tilde) +
        ∑ j : κ_q, V_r.col j * G.fastMulVec ((R_r * Lam_r).row j * y_tilde)) -
       (∑ j : κ_p, (M_r * L_dir).col j * G.fastMulVec (W_r.row j * y_tilde) +
        ∑ j : κ_p, L_dir.col j * G.fastMulVec ((W_r * Lam_r).row j * y_tilde))) +
      V_r *ᵥ (R_r *ᵥ y) :=
  (realHssApproxPencilMulVec_eq_realApproxPencilMulVec M_r Lam_r V_r R_r L_dir W_r G x y).symm
end ApproxMulVec

section ErrorMatrix
variable {ι κ_q κ_p K : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ_q] [Fintype κ_p]
/-- Perturbation operator `E` arising from replacing `cauchyDiffMatrix mu_sq lam_sq` by `C_tilde`.
-/
def realInexactErrorMatrix (M_r Lam_r : Matrix ι ι K) (V_r : Matrix ι κ_q K) (R_r : Matrix κ_q ι K)
    (L_dir : Matrix ι κ_p K) (W_r : Matrix κ_p ι K) (mu_sq lam_sq : ι → K)
    (C_tilde : Matrix ι ι K) : Matrix ι ι K :=
  let Δ := cauchyDiffMatrix mu_sq lam_sq - C_tilde
  (∑ j : κ_q, Matrix.diagonal ((M_r * V_r).col j) * Δ * Matrix.diagonal (R_r.row j) +
   ∑ j : κ_q, Matrix.diagonal (V_r.col j) * Δ * Matrix.diagonal ((R_r * Lam_r).row j)) -
  (∑ j : κ_p, Matrix.diagonal ((M_r * L_dir).col j) * Δ * Matrix.diagonal (W_r.row j) +
   ∑ j : κ_p, Matrix.diagonal (L_dir.col j) * Δ * Matrix.diagonal ((W_r * Lam_r).row j))
/-- Definitional expansion of `realInexactErrorMatrix`. -/
theorem realInexactErrorMatrix_def (M_r Lam_r : Matrix ι ι K) (V_r : Matrix ι κ_q K)
    (R_r : Matrix κ_q ι K) (L_dir : Matrix ι κ_p K) (W_r : Matrix κ_p ι K) (mu_sq lam_sq : ι → K)
    (C_tilde : Matrix ι ι K) :
    realInexactErrorMatrix M_r Lam_r V_r R_r L_dir W_r mu_sq lam_sq C_tilde =
      let Δ := cauchyDiffMatrix mu_sq lam_sq - C_tilde
      (∑ j : κ_q, Matrix.diagonal ((M_r * V_r).col j) * Δ * Matrix.diagonal (R_r.row j) +
       ∑ j : κ_q, Matrix.diagonal (V_r.col j) * Δ * Matrix.diagonal ((R_r * Lam_r).row j)) -
      (∑ j : κ_p, Matrix.diagonal ((M_r * L_dir).col j) * Δ * Matrix.diagonal (W_r.row j) +
       ∑ j : κ_p, Matrix.diagonal (L_dir.col j) * Δ *
         Matrix.diagonal ((W_r * Lam_r).row j)) := by rfl
@[simp, grind =] theorem realInexactErrorMatrix_self (M_r Lam_r : Matrix ι ι K)
    (V_r : Matrix ι κ_q K) (R_r : Matrix κ_q ι K) (L_dir : Matrix ι κ_p K) (W_r : Matrix κ_p ι K)
    (mu_sq lam_sq : ι → K) :
    realInexactErrorMatrix M_r Lam_r V_r R_r L_dir W_r mu_sq lam_sq
        (cauchyDiffMatrix mu_sq lam_sq) = 0 := by simp [realInexactErrorMatrix]
/-- **Exact decomposition of the inexact real pencil matrix-vector product** into
`realApproxPencilMulVec` plus `realInexactErrorMatrix *ᵥ ((Lam_r - x • 1) *ᵥ y)`. -/
theorem sub_smul_mulVec_eq_realApproxPencilMulVec_add_error
    {mu_sq lam_sq : ι → K} (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    {M_r Lam_r L_r S_r : Matrix ι ι K} {V_r : Matrix ι κ_q K} {R_r : Matrix κ_q ι K}
    {L_dir : Matrix ι κ_p K} {W_r : Matrix κ_p ι K}
    (hL : Matrix.diagonal mu_sq * L_r - L_r * Matrix.diagonal lam_sq =
      M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r)
    (hshift : S_r - L_r * Lam_r = V_r * R_r)
    (C_tilde : Matrix ι ι K) (x : K) (y : ι → K) :
    (S_r - x • L_r) *ᵥ y =
      realApproxPencilMulVec M_r Lam_r V_r R_r L_dir W_r C_tilde x y +
        realInexactErrorMatrix M_r Lam_r V_r R_r L_dir W_r mu_sq lam_sq C_tilde *ᵥ
          ((Lam_r - x • 1) *ᵥ y) := by
  rw [sub_smul_mulVec_eq_of_sq_sylvester hdisj hL hshift x y, realApproxPencilMulVec_def,
    realInexactErrorMatrix_def]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec,
    Matrix.diagonal_mul_diagonal_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, mul_sub,
    Finset.sum_sub_distrib]
  ring
/-- **Two-pass HSS inexact real pencil matrix-vector decomposition** via `G.fastMulVec`. -/
theorem sub_smul_mulVec_eq_realHssApproxPencilMulVec_add_error {m α β : ℕ} {grp : ι → Fin m}
    {mu_sq lam_sq : ι → K} (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    {M_r Lam_r L_r S_r : Matrix ι ι K} {V_r : Matrix ι κ_q K} {R_r : Matrix κ_q ι K}
    {L_dir : Matrix ι κ_p K} {W_r : Matrix κ_p ι K}
    (hL : Matrix.diagonal mu_sq * L_r - L_r * Matrix.diagonal lam_sq =
      M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r)
    (hshift : S_r - L_r * Lam_r = V_r * R_r)
    (G : Matrix.HSSGen K grp α β) (x : K) (y : ι → K) :
    (S_r - x • L_r) *ᵥ y =
      realHssApproxPencilMulVec M_r Lam_r V_r R_r L_dir W_r G x y +
        realInexactErrorMatrix M_r Lam_r V_r R_r L_dir W_r mu_sq lam_sq G.toMatrix *ᵥ
          ((Lam_r - x • 1) *ᵥ y) := by
  rw [realHssApproxPencilMulVec_eq_realApproxPencilMulVec,
    sub_smul_mulVec_eq_realApproxPencilMulVec_add_error hdisj hL hshift]
end ErrorMatrix

private lemma col_pi_norm_le {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    (A : Matrix ι κ 𝕜) {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) (j : κ) : ‖A.col j‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).mpr fun i ↦ hA i j

private lemma row_pi_norm_le {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    (A : Matrix κ ι 𝕜) {B : ℝ} (hB : 0 ≤ B) (hA : ∀ j k, ‖A j k‖ ≤ B) (j : κ) : ‖A.row j‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).mpr fun k ↦ hA j k

section SpectralNormErrorBound

open scoped Matrix.Norms.L2Operator

variable {ι κ_q κ_p 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ_q] [Fintype κ_p]

private lemma norm_sum_diag_mul_diag_le {κ : Type*} [Fintype κ]
    (Δ : Matrix ι ι 𝕜) (u v : κ → ι → 𝕜) :
    ‖∑ j : κ, Matrix.diagonal (u j) * Δ * Matrix.diagonal (v j)‖ ≤
      (∑ j : κ, ‖u j‖ * ‖v j‖) * ‖Δ‖ := by
  calc
    ‖∑ j : κ, Matrix.diagonal (u j) * Δ * Matrix.diagonal (v j)‖
      ≤ ∑ j : κ, ‖Matrix.diagonal (u j) * Δ * Matrix.diagonal (v j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : κ, ‖u j‖ * ‖v j‖ * ‖Δ‖ :=
        Finset.sum_le_sum fun j _ ↦ Matrix.l2_opNorm_diagonal_mul_diagonal_le Δ (u j) (v j)
    _ = (∑ j : κ, ‖u j‖ * ‖v j‖) * ‖Δ‖ := (Finset.sum_mul _ _ _).symm

/-- **Spectral-norm perturbation bound on `realInexactErrorMatrix`** in terms of column and row
supremum norms and `‖cauchyDiffMatrix mu_sq lam_sq - C_tilde‖`. -/
theorem l2_opNorm_realInexactErrorMatrix_le
    (M_r Lam_r : Matrix ι ι 𝕜) (V_r : Matrix ι κ_q 𝕜) (R_r : Matrix κ_q ι 𝕜)
    (L_dir : Matrix ι κ_p 𝕜) (W_r : Matrix κ_p ι 𝕜) (mu_sq lam_sq : ι → 𝕜)
    (C_tilde : Matrix ι ι 𝕜) :
    ‖realInexactErrorMatrix M_r Lam_r V_r R_r L_dir W_r mu_sq lam_sq C_tilde‖ ≤
      ((∑ j : κ_q, (‖(M_r * V_r).col j‖ * ‖R_r.row j‖ +
          ‖V_r.col j‖ * ‖(R_r * Lam_r).row j‖)) +
       (∑ j : κ_p, (‖(M_r * L_dir).col j‖ * ‖W_r.row j‖ +
          ‖L_dir.col j‖ * ‖(W_r * Lam_r).row j‖))) *
        ‖cauchyDiffMatrix mu_sq lam_sq - C_tilde‖ := by
  let Δ := cauchyDiffMatrix mu_sq lam_sq - C_tilde
  let S₁ := ∑ j : κ_q, Matrix.diagonal ((M_r * V_r).col j) * Δ * Matrix.diagonal (R_r.row j)
  let S₂ := ∑ j : κ_q, Matrix.diagonal (V_r.col j) * Δ * Matrix.diagonal ((R_r * Lam_r).row j)
  let S₃ := ∑ j : κ_p, Matrix.diagonal ((M_r * L_dir).col j) * Δ * Matrix.diagonal (W_r.row j)
  let S₄ := ∑ j : κ_p, Matrix.diagonal (L_dir.col j) * Δ * Matrix.diagonal ((W_r * Lam_r).row j)
  change ‖(S₁ + S₂) - (S₃ + S₄)‖ ≤ _
  calc
    ‖(S₁ + S₂) - (S₃ + S₄)‖ ≤ ‖S₁ + S₂‖ + ‖S₃ + S₄‖ := norm_sub_le _ _
    _ ≤ (‖S₁‖ + ‖S₂‖) + (‖S₃‖ + ‖S₄‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ ((∑ j : κ_q, ‖(M_r * V_r).col j‖ * ‖R_r.row j‖) * ‖Δ‖ +
          (∑ j : κ_q, ‖V_r.col j‖ * ‖(R_r * Lam_r).row j‖) * ‖Δ‖) +
        ((∑ j : κ_p, ‖(M_r * L_dir).col j‖ * ‖W_r.row j‖) * ‖Δ‖ +
          (∑ j : κ_p, ‖L_dir.col j‖ * ‖(W_r * Lam_r).row j‖) * ‖Δ‖) :=
      add_le_add
        (add_le_add (norm_sum_diag_mul_diag_le Δ _ _) (norm_sum_diag_mul_diag_le Δ _ _))
        (add_le_add (norm_sum_diag_mul_diag_le Δ _ _) (norm_sum_diag_mul_diag_le Δ _ _))
    _ = ((∑ j : κ_q, (‖(M_r * V_r).col j‖ * ‖R_r.row j‖ +
            ‖V_r.col j‖ * ‖(R_r * Lam_r).row j‖)) +
         (∑ j : κ_p, (‖(M_r * L_dir).col j‖ * ‖W_r.row j‖ +
            ‖L_dir.col j‖ * ‖(W_r * Lam_r).row j‖))) * ‖Δ‖ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

/-- **Uniform `2(p + q)` spectral-norm error bound on `realInexactErrorMatrix`** under an
entrywise magnitude envelope `B`. -/
theorem l2_opNorm_realInexactErrorMatrix_le_of_entry_bound
    (M_r Lam_r : Matrix ι ι 𝕜) (V_r : Matrix ι κ_q 𝕜) (R_r : Matrix κ_q ι 𝕜)
    (L_dir : Matrix ι κ_p 𝕜) (W_r : Matrix κ_p ι 𝕜) (mu_sq lam_sq : ι → 𝕜)
    (C_tilde : Matrix ι ι 𝕜) {B : ℝ} (hB : 0 ≤ B)
    (hMV : ∀ i j, ‖(M_r * V_r) i j‖ ≤ B) (hR : ∀ j k, ‖R_r j k‖ ≤ B)
    (hV : ∀ i j, ‖V_r i j‖ ≤ B) (hRLam : ∀ j k, ‖(R_r * Lam_r) j k‖ ≤ B)
    (hML : ∀ i j, ‖(M_r * L_dir) i j‖ ≤ B) (hW : ∀ j k, ‖W_r j k‖ ≤ B)
    (hL : ∀ i j, ‖L_dir i j‖ ≤ B) (hWLam : ∀ j k, ‖(W_r * Lam_r) j k‖ ≤ B) :
    ‖realInexactErrorMatrix M_r Lam_r V_r R_r L_dir W_r mu_sq lam_sq C_tilde‖ ≤
      2 * ((Fintype.card κ_p : ℝ) + Fintype.card κ_q) * B ^ 2 *
        ‖cauchyDiffMatrix mu_sq lam_sq - C_tilde‖ := by
  have hsum_q : ∑ j : κ_q, (‖(M_r * V_r).col j‖ * ‖R_r.row j‖ +
      ‖V_r.col j‖ * ‖(R_r * Lam_r).row j‖) ≤ 2 * (Fintype.card κ_q : ℝ) * B ^ 2 := by
    calc
      ∑ j : κ_q, (‖(M_r * V_r).col j‖ * ‖R_r.row j‖ + ‖V_r.col j‖ * ‖(R_r * Lam_r).row j‖)
        ≤ ∑ _j : κ_q, (B * B + B * B) := Finset.sum_le_sum fun j _ ↦ add_le_add
          (mul_le_mul (col_pi_norm_le _ hB hMV j) (row_pi_norm_le _ hB hR j)
            (norm_nonneg ((R_r : Matrix κ_q ι 𝕜).row j)) hB)
          (mul_le_mul (col_pi_norm_le _ hB hV j) (row_pi_norm_le _ hB hRLam j)
            (norm_nonneg ((R_r * Lam_r).row j)) hB)
      _ = 2 * (Fintype.card κ_q : ℝ) * B ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsum_p : ∑ j : κ_p, (‖(M_r * L_dir).col j‖ * ‖W_r.row j‖ +
      ‖L_dir.col j‖ * ‖(W_r * Lam_r).row j‖) ≤ 2 * (Fintype.card κ_p : ℝ) * B ^ 2 := by
    calc
      ∑ j : κ_p, (‖(M_r * L_dir).col j‖ * ‖W_r.row j‖ + ‖L_dir.col j‖ * ‖(W_r * Lam_r).row j‖)
        ≤ ∑ _j : κ_p, (B * B + B * B) := Finset.sum_le_sum fun j _ ↦ add_le_add
          (mul_le_mul (col_pi_norm_le _ hB hML j) (row_pi_norm_le _ hB hW j)
            (norm_nonneg ((W_r : Matrix κ_p ι 𝕜).row j)) hB)
          (mul_le_mul (col_pi_norm_le _ hB hL j) (row_pi_norm_le _ hB hWLam j)
            (norm_nonneg ((W_r * Lam_r).row j)) hB)
      _ = 2 * (Fintype.card κ_p : ℝ) * B ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hΔ : 0 ≤ ‖(cauchyDiffMatrix mu_sq lam_sq - C_tilde : Matrix ι ι 𝕜)‖ :=
    norm_nonneg (cauchyDiffMatrix mu_sq lam_sq - C_tilde : Matrix ι ι 𝕜)
  calc
    ‖realInexactErrorMatrix M_r Lam_r V_r R_r L_dir W_r mu_sq lam_sq C_tilde‖
      ≤ ((∑ j : κ_q, (‖(M_r * V_r).col j‖ * ‖R_r.row j‖ +
            ‖V_r.col j‖ * ‖(R_r * Lam_r).row j‖)) +
         (∑ j : κ_p, (‖(M_r * L_dir).col j‖ * ‖W_r.row j‖ +
            ‖L_dir.col j‖ * ‖(W_r * Lam_r).row j‖))) *
          ‖cauchyDiffMatrix mu_sq lam_sq - C_tilde‖ :=
      l2_opNorm_realInexactErrorMatrix_le M_r Lam_r V_r R_r L_dir W_r mu_sq lam_sq C_tilde
    _ ≤ (2 * (Fintype.card κ_q : ℝ) * B ^ 2 + 2 * (Fintype.card κ_p : ℝ) * B ^ 2) *
          ‖cauchyDiffMatrix mu_sq lam_sq - C_tilde‖ :=
      mul_le_mul_of_nonneg_right (add_le_add hsum_q hsum_p) hΔ
    _ = 2 * ((Fintype.card κ_p : ℝ) + Fintype.card κ_q) * B ^ 2 *
          ‖cauchyDiffMatrix mu_sq lam_sq - C_tilde‖ := by ring

end SpectralNormErrorBound

end RealInexactMatvec

/-! ### 3. Linear FLOP Complexity and Real Loewner HSS Closure -/

section RealFlopAndClosure

/-- Total scalar operation count for `realHssApproxPencilMulVec`: `2 * (|κ_q| + |κ_p|)` HSS branches
(`G.fastMulVecFlops + 3 N` each), plus `V_r *ᵥ (R_r *ᵥ y)` (`4 |κ_q| N`) and the `O(N)`
`2 × 2` block-diagonal `y_tilde = (Lam_r - x • 1) *ᵥ y` and final vector addition (`4 N`). -/
def realHssApproxPencilMulVecFlops (κ_q κ_p : Type*) [Fintype κ_q] [Fintype κ_p]
    {R ι : Type*} [Fintype ι] {m α β : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen R grp α β) : ℕ :=
  2 * (Fintype.card κ_q + Fintype.card κ_p) * (G.fastMulVecFlops + 3 * Fintype.card ι) +
    4 * Fintype.card κ_q * Fintype.card ι + 4 * Fintype.card ι
/-- Definitional expansion of `realHssApproxPencilMulVecFlops`. -/
theorem realHssApproxPencilMulVecFlops_def (κ_q κ_p : Type*) [Fintype κ_q] [Fintype κ_p]
    {R ι : Type*} [Fintype ι] {m α β : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen R grp α β) :
    realHssApproxPencilMulVecFlops κ_q κ_p G =
      2 * (Fintype.card κ_q + Fintype.card κ_p) * (G.fastMulVecFlops + 3 * Fintype.card ι) +
        4 * Fintype.card κ_q * Fintype.card ι + 4 * Fintype.card ι := by rfl
/-- **Linear `O((p + q) * (α + β + 1) * N)` FLOP complexity of `realHssApproxPencilMulVec`**: under
bounded fiber sizes `|{i // grp i = s}| ≤ c * (α + β + 1)`, partition scaling
`m * (α + β) ≤ C * |ι|`, and `1 ≤ |κ_p| + |κ_q|`, the operation count is at most
`(4 * c + 6 * C + 26) * (|κ_p| + |κ_q|) * (α + β + 1) * |ι|`. -/
theorem realHssApproxPencilMulVecFlops_le {κ_q κ_p R ι : Type*} [Fintype κ_q] [Fintype κ_p]
    [Fintype ι] {m α β c C : ℕ} {grp : ι → Fin m} (G : Matrix.HSSGen R grp α β)
    (hfib : ∀ s : Fin m, Fintype.card {i // grp i = s} ≤ c * (α + β + 1))
    (hm : m * (α + β) ≤ C * Fintype.card ι) (hpq : 1 ≤ Fintype.card κ_p + Fintype.card κ_q) :
    realHssApproxPencilMulVecFlops κ_q κ_p G ≤
      (4 * c + 6 * C + 26) * (Fintype.card κ_p + Fintype.card κ_q) * (α + β + 1) *
        Fintype.card ι := by
  set pq := Fintype.card κ_p + Fintype.card κ_q
  set ab1 := α + β + 1
  set N := Fintype.card ι
  have hfast : G.fastMulVecFlops ≤ (2 * c + 3 * C + 6) * ab1 * N := G.fastMulVecFlops_le hfib hm
  have h1 : 2 * (Fintype.card κ_q + Fintype.card κ_p) * (G.fastMulVecFlops + 3 * N) ≤
      (4 * c + 6 * C + 18) * pq * ab1 * N := by
    have h3N : 3 * N ≤ 3 * ab1 * N := by dsimp [ab1]; nlinarith
    rw [Nat.add_comm (Fintype.card κ_q) (Fintype.card κ_p)]
    exact (Nat.mul_le_mul_left (2 * pq) (Nat.add_le_add hfast h3N)).trans_eq (by ring)
  have h2 : 4 * Fintype.card κ_q * N ≤ 4 * pq * ab1 * N := by
    have hq : Fintype.card κ_q ≤ pq := Nat.le_add_left _ _
    have hab : 1 ≤ ab1 := Nat.le_add_left 1 (α + β)
    exact (show 4 * Fintype.card κ_q * N ≤ 4 * pq * (1 * N) by nlinarith).trans
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N hab)).trans_eq (by ring))
  have h3 : 4 * N ≤ 4 * pq * ab1 * N := by
    have hab : 1 ≤ pq * ab1 := Nat.one_le_iff_ne_zero.mpr (by dsimp [ab1]; positivity)
    simpa only [one_mul, mul_assoc] using Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right N hab)
  rw [realHssApproxPencilMulVecFlops_def]; nlinarith
/-- Constructive `(2 * (p + q) * α, 2 * (p + q) * β)`-HSS generator for the real Loewner
approximation `G.toMatrix ⊙ (M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r)`.
-/
def realLoewnerHSSGen {K ι : Type*} [CommRing K] [Fintype ι] {m α β q p : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen K grp α β) (M_r Lam_r : Matrix ι ι K)
    (V_r : Matrix ι (Fin q) K) (R_r : Matrix (Fin q) ι K)
    (L_dir : Matrix ι (Fin p) K) (W_r : Matrix (Fin p) ι K) :
    Matrix.HSSGen K grp (2 * (p + q) * α) (2 * (p + q) * β) :=
  (((G.hadamardSumOuter (M_r * V_r).col R_r.row).add
      (G.hadamardSumOuter V_r.col (R_r * Lam_r).row)).sub
    ((G.hadamardSumOuter (M_r * L_dir).col W_r.row).add
      (G.hadamardSumOuter L_dir.col (W_r * Lam_r).row))).congrRank (by ring) (by ring)
/-- Definitional expansion of `realLoewnerHSSGen`. -/
theorem realLoewnerHSSGen_def {K ι : Type*} [CommRing K] [Fintype ι] {m α β q p : ℕ}
    {grp : ι → Fin m} (G : Matrix.HSSGen K grp α β) (M_r Lam_r : Matrix ι ι K)
    (V_r : Matrix ι (Fin q) K) (R_r : Matrix (Fin q) ι K)
    (L_dir : Matrix ι (Fin p) K) (W_r : Matrix (Fin p) ι K) :
    realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r =
      (((G.hadamardSumOuter (M_r * V_r).col R_r.row).add
          (G.hadamardSumOuter V_r.col (R_r * Lam_r).row)).sub
        ((G.hadamardSumOuter (M_r * L_dir).col W_r.row).add
          (G.hadamardSumOuter L_dir.col (W_r * Lam_r).row))).congrRank (by ring) (by ring) := by rfl
@[simp, grind =]
theorem toMatrix_realLoewnerHSSGen {K ι : Type*} [CommRing K] [Fintype ι] {m α β q p : ℕ}
    {grp : ι → Fin m} (G : Matrix.HSSGen K grp α β) (M_r Lam_r : Matrix ι ι K)
    (V_r : Matrix ι (Fin q) K) (R_r : Matrix (Fin q) ι K)
    (L_dir : Matrix ι (Fin p) K) (W_r : Matrix (Fin p) ι K) :
    (realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).toMatrix =
      G.toMatrix ⊙ (M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r) := by
  rw [realLoewnerHSSGen_def, Matrix.HSSGen.toMatrix_congrRank, Matrix.HSSGen.toMatrix_sub,
    Matrix.HSSGen.toMatrix_add, Matrix.HSSGen.toMatrix_add,
    Matrix.HSSGen.toMatrix_hadamardSumOuter, Matrix.HSSGen.toMatrix_hadamardSumOuter,
    Matrix.HSSGen.toMatrix_hadamardSumOuter, Matrix.HSSGen.toMatrix_hadamardSumOuter,
    ← mul_eq_sum_vecMulVec_col_row (M_r * V_r) R_r,
    ← mul_eq_sum_vecMulVec_col_row V_r (R_r * Lam_r),
    ← mul_eq_sum_vecMulVec_col_row (M_r * L_dir) W_r,
    ← mul_eq_sum_vecMulVec_col_row L_dir (W_r * Lam_r)]
  ext h k
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  ring
/-- Exact error identity `L_r - (realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).toMatrix =
realInexactErrorMatrix`. -/
theorem sub_toMatrix_realLoewnerHSSGen_eq_realInexactErrorMatrix
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {m α β q p : ℕ} {grp : ι → Fin m}
    {mu_sq lam_sq : ι → K} (hdisj : ∀ h k, mu_sq h ≠ lam_sq k)
    {M_r Lam_r L_r : Matrix ι ι K} {V_r : Matrix ι (Fin q) K} {R_r : Matrix (Fin q) ι K}
    {L_dir : Matrix ι (Fin p) K} {W_r : Matrix (Fin p) ι K}
    (hL : Matrix.diagonal mu_sq * L_r - L_r * Matrix.diagonal lam_sq =
      M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r)
    (G : Matrix.HSSGen K grp α β) :
    L_r - (realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).toMatrix =
      realInexactErrorMatrix M_r Lam_r V_r R_r L_dir W_r mu_sq lam_sq G.toMatrix := by
  rw [eq_cauchy_hadamard_of_sq_sylvester hdisj hL, toMatrix_realLoewnerHSSGen,
    realInexactErrorMatrix_def, ← expand_sum_diagonal_mul_diagonal]
  ext h k; simp only [Matrix.sub_apply, Matrix.hadamard_apply]; ring
/-- `(realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).toMatrix` has block HSS cut rank at most
`(2 * (p + q) * α, 2 * (p + q) * β)`. -/
theorem isHSSBlockRankLe_realLoewnerHSSGen {K ι : Type*} [Field K] [Fintype ι]
    {m α β q p : ℕ} {grp : ι → Fin m} (G : Matrix.HSSGen K grp α β)
    (M_r Lam_r : Matrix ι ι K) (V_r : Matrix ι (Fin q) K) (R_r : Matrix (Fin q) ι K)
    (L_dir : Matrix ι (Fin p) K) (W_r : Matrix (Fin p) ι K) :
    Matrix.IsHSSBlockRankLe grp (2 * (p + q) * α) (2 * (p + q) * β)
      (realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).toMatrix :=
  (realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).isHSSBlockRankLe_toMatrix
/-- **Inverse HSS preservation for the real HSS Loewner approximation** (Subsection 3.3,
Remark 7; cf. Remark 3 Footnote 3): if `(realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).toMatrix`
is invertible, its inverse admits a `(2 * (p + q) * α, 2 * (p + q) * β)`-HSS generator `G_inv`.
-/
theorem exists_inv_realLoewnerHSSGen {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {m α β q p : ℕ} {grp : ι → Fin m} (G : Matrix.HSSGen K grp α β)
    (M_r Lam_r : Matrix ι ι K) (V_r : Matrix ι (Fin q) K) (R_r : Matrix (Fin q) ι K)
    (L_dir : Matrix ι (Fin p) K) (W_r : Matrix (Fin p) ι K)
    (hUnit : IsUnit (realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).toMatrix) :
    ∃ G_inv : Matrix.HSSGen K grp (2 * (p + q) * α) (2 * (p + q) * β),
      G_inv.toMatrix = (realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).toMatrix⁻¹ ∧
      ∀ y : ι → K,
        G_inv.fastMulVec y = (realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).toMatrix⁻¹ *ᵥ y := by
  obtain ⟨G_inv, hG_inv⟩ := (realLoewnerHSSGen G M_r Lam_r V_r R_r L_dir W_r).exists_inv hUnit
  exact ⟨G_inv, hG_inv, fun y ↦ by rw [G_inv.fastMulVec_eq_mulVec, hG_inv]⟩

end RealFlopAndClosure

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness (`m = 2`, `N = 4`, `Odd&Even (Real)`) -/

section Witness

/-- Concrete `m = 2` (`N = 4`, `Fin (2 * 2)`) `Odd&Even (Real)` joint non-vacuity witness with
strictly positive injective frequencies `ω i = i + 1` and real-symmetric rational transfer function
`H(s) = [(s + 1)⁻¹]`, jointly verifying unitarity of `realBasisMatrix 2`, entrywise reality of all
eight transformed Loewner matrices, non-diagonality of `Λ_r` (`Λ_r 0 1 ≠ 0`) vs diagonality of
`Λ_r ^ 2` and `M_r ^ 2`, unique solvability of the squared Sylvester equations, exact Cauchy rank
halving (`4` vs `2`), and transfer-function invariance over `ℂ` and `ℝ`. -/
theorem oddEven_real_fin_four_witness :
    let ω : Fin (2 * 2) → ℝ := fun i ↦ (i.1 : ℝ) + 1
    let H : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun s ↦ Matrix.of fun _ _ ↦ (s + 1)⁻¹
    let mu := oddEvenLeftFreq ω; let lam := oddEvenRightFreq ω
    let R : Matrix (Fin 1) (Fin (2 * 2)) ℂ := Matrix.of fun _ _ ↦ 1
    let L : Matrix (Fin (2 * 2)) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let V := leftTangentialVal H mu L; let W := rightTangentialVal H lam R
    let L_mat := loewnerMatrix mu lam V R L W; let S_mat := shiftedLoewnerMatrix mu lam V R L W
    let M_r := realConjRe 2 (Matrix.diagonal mu); let Lam_r := realConjRe 2 (Matrix.diagonal lam)
    let D := realLeftRe 2 V * realRightRe 2 R - realLeftRe 2 L * realRightRe 2 W
    let D_S := M_r * realLeftRe 2 V * realRightRe 2 R - realLeftRe 2 L * realRightRe 2 W * Lam_r
    realBasisMatrix 2 ∈ Matrix.unitaryGroup (Fin (2 * 2)) ℂ ∧
      ((realConj 2 (Matrix.diagonal lam)).map star = realConj 2 (Matrix.diagonal lam) ∧
       (realConj 2 (Matrix.diagonal mu)).map star = realConj 2 (Matrix.diagonal mu) ∧
       (realLeft 2 L).map star = realLeft 2 L ∧ (realLeft 2 V).map star = realLeft 2 V ∧
       (realRight 2 R).map star = realRight 2 R ∧ (realRight 2 W).map star = realRight 2 W ∧
       (realConj 2 L_mat).map star = realConj 2 L_mat ∧
       (realConj 2 S_mat).map star = realConj 2 S_mat) ∧
      (realConj 2 (Matrix.diagonal lam) 0 1 ≠ 0 ∧
       Lam_r ^ 2 = Matrix.diagonal (oddEvenRealRightSq ω) ∧
       M_r ^ 2 = Matrix.diagonal (oddEvenRealLeftSq ω)) ∧
      ((∃! X : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ,
          Matrix.diagonal (oddEvenRealLeftSq ω) * X - X * Matrix.diagonal (oddEvenRealRightSq ω) =
            M_r * D + D * Lam_r) ∧
       (∃! X : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ,
          Matrix.diagonal (oddEvenRealLeftSq ω) * X - X * Matrix.diagonal (oddEvenRealRightSq ω) =
            M_r * D_S + D_S * Lam_r)) ∧
      ((cauchyDiffMatrix mu lam).rank = 4 ∧
       (cauchyDiffMatrix (oddEvenRealLeftSq ω) (oddEvenRealRightSq ω)).rank = 2) ∧
      ((∀ s : ℂ, loewnerTransfer (realConj 2 L_mat) (realConj 2 S_mat)
          (realLeft 2 V) (realRight 2 W) s = loewnerTransfer L_mat S_mat V W s) ∧
       (∀ s : ℝ, (loewnerTransfer (realConjRe 2 L_mat) (realConjRe 2 S_mat)
          (realLeftRe 2 V) (realRightRe 2 W) s).map Complex.ofReal =
            loewnerTransfer L_mat S_mat V W (s : ℂ))) := by
  dsimp only
  let ω : Fin (2 * 2) → ℝ := fun i ↦ (i.1 : ℝ) + 1
  let H : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun s ↦ Matrix.of fun _ _ ↦ (s + 1)⁻¹
  let mu := oddEvenLeftFreq ω; let lam := oddEvenRightFreq ω
  let R : Matrix (Fin 1) (Fin (2 * 2)) ℂ := Matrix.of fun _ _ ↦ 1
  let L : Matrix (Fin (2 * 2)) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let V := leftTangentialVal H mu L; let W := rightTangentialVal H lam R
  have hpos : ∀ i : Fin (2 * 2), 0 < ω i := fun i ↦ by dsimp [ω]; positivity
  have hinj : Function.Injective ω := fun i j hij ↦ by
    dsimp [ω] at hij; exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  have hH : ∀ s : ℂ, H (star s) = (H s).map star := fun s ↦ by ext i j; simp [H]
  have hmu := oddEvenLeftFreq_pairPerm ω; have hlam := oddEvenRightFreq_pairPerm ω
  have hR : ∀ j k, R j (pairPerm 2 k) = star (R j k) := fun _ _ ↦ by simp [R]
  have hL : ∀ h i, L (pairPerm 2 h) i = star (L h i) := fun _ _ ↦ by simp [L]
  have hV := leftTangentialVal_pairPerm hH hmu hL
  have hW := rightTangentialVal_pairPerm hH hlam hR
  have hL_mat := loewnerMatrix_pairPerm_apply hmu hlam hV hR hL hW
  have hS_mat := shiftedLoewnerMatrix_pairPerm_apply hmu hlam hV hR hL hW
  have hoff : realConj 2 (Matrix.diagonal lam) 0 1 ≠ 0 := by
    have h01 := realConj_diagonal_oddEvenRightFreq_zero_one (by decide : 0 < 2) ω
    simpa [lam, ω] using h01.trans_ne (by norm_num)
  exact ⟨realBasisMatrix_mem_unitaryGroup 2,
    ⟨map_star_realConj_eq_self (diagonal_pairPerm_apply hlam),
     map_star_realConj_eq_self (diagonal_pairPerm_apply hmu),
     map_star_realLeft_eq_self hL, map_star_realLeft_eq_self hV,
     map_star_realRight_eq_self hR, map_star_realRight_eq_self hW,
     map_star_realConj_eq_self hL_mat, map_star_realConj_eq_self hS_mat⟩,
    ⟨hoff, realConjRe_diagonal_oddEvenRightFreq_sq ω, realConjRe_diagonal_oddEvenLeftFreq_sq ω⟩,
    ⟨existsUnique_sylvester_sq_realConjRe_loewnerMatrix_oddEven hpos hinj hV hR hL hW,
     existsUnique_sylvester_sq_realConjRe_shiftedLoewnerMatrix_oddEven hpos hinj hV hR hL hW⟩,
    ⟨rank_cauchyDiffMatrix_oddEvenFreq_eq hpos hinj,
     rank_cauchyDiffMatrix_oddEvenRealSq_eq hpos hinj⟩,
    ⟨fun s ↦ loewnerTransfer_realConj 2 _ _ V W s,
     fun s ↦ map_ofReal_loewnerTransfer_realConjRe hL_mat hS_mat hV hW s⟩⟩

/-- Non-singular `m = 2` (`N = 4`, `Fin (2 * 2)`) `Odd&Even (Real)` witness with degree-`4`
rational transfer function `H(s) = [∑ a : Fin 4, (s + (a.1 + 1))⁻¹]`, jointly verifying
invertibility of both `L_mat` and `S_mat` (`S_mat - 0 • L_mat`), invertibility of their real-basis
transforms `realConjRe 2 L_mat` and `realConjRe 2 S_mat`, non-zero transfer evaluation
`loewnerTransfer L_mat S_mat V W 0 ≠ 0`, and non-degenerate transfer-function invariance over `ℂ`
and `ℝ`. -/
theorem oddEven_real_fin_four_nonsingular_witness :
    let ω : Fin (2 * 2) → ℝ := fun i ↦ (i.1 : ℝ) + 1
    let poles : Fin 4 → ℂ := fun a ↦ -((a.1 : ℂ) + 1)
    let H : ℂ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun s ↦ Matrix.of fun _ _ ↦ ∑ a : Fin 4, (s - poles a)⁻¹
    let mu := oddEvenLeftFreq ω; let lam := oddEvenRightFreq ω
    let R : Matrix (Fin 1) (Fin (2 * 2)) ℂ := Matrix.of fun _ _ ↦ 1
    let L : Matrix (Fin (2 * 2)) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let V := leftTangentialVal H mu L; let W := rightTangentialVal H lam R
    let L_mat := loewnerMatrix mu lam V R L W; let S_mat := shiftedLoewnerMatrix mu lam V R L W
    IsUnit L_mat ∧ IsUnit S_mat ∧
      IsUnit (realConjRe 2 L_mat) ∧ IsUnit (realConjRe 2 S_mat) ∧
      loewnerTransfer L_mat S_mat V W 0 ≠ 0 ∧
      loewnerTransfer (realConj 2 L_mat) (realConj 2 S_mat) (realLeft 2 V) (realRight 2 W) 0 =
        loewnerTransfer L_mat S_mat V W 0 ∧
      (loewnerTransfer (realConjRe 2 L_mat) (realConjRe 2 S_mat)
        (realLeftRe 2 V) (realRightRe 2 W) 0).map Complex.ofReal =
          loewnerTransfer L_mat S_mat V W 0 := by
  dsimp only
  let ω : Fin (2 * 2) → ℝ := fun i ↦ (i.1 : ℝ) + 1
  let poles : Fin 4 → ℂ := fun a ↦ -((a.1 : ℂ) + 1)
  let H : ℂ → Matrix (Fin 1) (Fin 1) ℂ :=
    fun s ↦ Matrix.of fun _ _ ↦ ∑ a : Fin 4, (s - poles a)⁻¹
  let mu := oddEvenLeftFreq ω; let lam := oddEvenRightFreq ω
  let R : Matrix (Fin 1) (Fin (2 * 2)) ℂ := Matrix.of fun _ _ ↦ 1
  let L : Matrix (Fin (2 * 2)) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let V := leftTangentialVal H mu L; let W := rightTangentialVal H lam R
  let L_mat := loewnerMatrix mu lam V R L W; let S_mat := shiftedLoewnerMatrix mu lam V R L W
  have hpos : ∀ i : Fin (2 * 2), 0 < ω i := fun i ↦ by dsimp [ω]; positivity
  have hinj : Function.Injective ω := fun i j hij ↦ by
    dsimp [ω] at hij; exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  have hpoles_inj : Function.Injective poles := fun a b hab ↦ by
    dsimp [poles] at hab
    have : (a.1 : ℂ) = (b.1 : ℂ) := by linear_combination -hab
    exact Fin.ext (Nat.cast_injective this)
  have hmu_poles : ∀ h a, mu h ≠ poles a := fun h a heq ↦ by
    have hre := congr_arg Complex.re heq
    rw [show (mu h).re = 0 from re_oddEvenLeftFreq ω h] at hre
    have hp : (poles a).re = -((a.1 : ℝ) + 1) := by simp [poles]
    linarith [show (0 : ℝ) ≤ a.1 by positivity]
  have hlam_poles : ∀ k a, lam k ≠ poles a := fun k a heq ↦ by
    have hre := congr_arg Complex.re heq
    rw [show (lam k).re = 0 from re_oddEvenRightFreq ω k] at hre
    have hp : (poles a).re = -((a.1 : ℝ) + 1) := by simp [poles]
    linarith [show (0 : ℝ) ≤ a.1 by positivity]
  have hdisj : ∀ h k, mu h ≠ lam k := oddEvenLeftFreq_ne_oddEvenRightFreq hpos hinj
  let U : Matrix (Fin 4) (Fin 4) ℂ := cauchyDiffMatrix mu poles
  let Vc : Matrix (Fin 4) (Fin 4) ℂ := cauchyDiffMatrix lam poles
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun a ↦ -poles a
  have hU : IsUnit U := (isUnit_cauchyDiffMatrix_iff hmu_poles).mpr
    ⟨injective_oddEvenLeftFreq hpos hinj, hpoles_inj⟩
  have hVc : IsUnit Vc := (isUnit_cauchyDiffMatrix_iff hlam_poles).mpr
    ⟨injective_oddEvenRightFreq hpos hinj, hpoles_inj⟩
  have hVcT : IsUnit Vcᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  have hD_diag : ∀ a : Fin 4, -poles a ≠ 0 := fun a ↦ by
    dsimp [poles]; norm_cast; omega
  have hD : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun a _ ↦ hD_diag a
  have hL_eq : L_mat = -(U * Vcᵀ) := by
    ext h k
    have hVR : (V * R) h k = H (mu h) 0 0 := by
      simp [V, R, L, Matrix.mul_apply, leftTangentialVal_apply, Matrix.vecMul, dotProduct]
    have hLW : (L * W) h k = H (lam k) 0 0 := by
      simp [L, W, R, Matrix.mul_apply, rightTangentialVal_apply, Matrix.mulVec, dotProduct]
    change loewnerMatrix mu lam V R L W h k = _
    rw [loewnerMatrix_apply, hVR, hLW]
    simp only [H, Matrix.of_apply, ← Finset.sum_sub_distrib, Finset.sum_div,
      Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, U, Vc, cauchyDiffMatrix_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 := sub_ne_zero.mpr (hdisj h k)
    have h2 := sub_ne_zero.mpr (hmu_poles h a)
    have h3 := sub_ne_zero.mpr (hlam_poles k a)
    field_simp
    ring
  have hS_eq : S_mat = U * D * Vcᵀ := by
    ext h k
    have hVR : (V * R) h k = H (mu h) 0 0 := by
      simp [V, R, L, Matrix.mul_apply, leftTangentialVal_apply, Matrix.vecMul, dotProduct]
    have hLW : (L * W) h k = H (lam k) 0 0 := by
      simp [L, W, R, Matrix.mul_apply, rightTangentialVal_apply, Matrix.mulVec, dotProduct]
    change shiftedLoewnerMatrix mu lam V R L W h k = _
    rw [shiftedLoewnerMatrix_apply, hVR, hLW]
    rw [Matrix.mul_apply]
    simp only [H, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div,
      Matrix.mul_diagonal, Matrix.transpose_apply, U, Vc, D, cauchyDiffMatrix_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 := sub_ne_zero.mpr (hdisj h k)
    have h2 := sub_ne_zero.mpr (hmu_poles h a)
    have h3 := sub_ne_zero.mpr (hlam_poles k a)
    field_simp
    ring
  have hL_unit : IsUnit L_mat := hL_eq ▸ (hU.mul hVcT).neg
  have hS_unit : IsUnit S_mat := hS_eq ▸ (hU.mul hD).mul hVcT
  have hH : ∀ s : ℂ, H (star s) = (H s).map star := fun s ↦ by
    ext i j
    simp only [H, Matrix.of_apply, Matrix.map_apply, star_sum, star_inv₀, star_sub]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hp : star (poles a) = poles a := by simp [poles]
    rw [hp]
  have hmu := oddEvenLeftFreq_pairPerm ω; have hlam := oddEvenRightFreq_pairPerm ω
  have hR : ∀ j k, R j (pairPerm 2 k) = star (R j k) := fun _ _ ↦ by simp [R]
  have hL : ∀ h i, L (pairPerm 2 h) i = star (L h i) := fun _ _ ↦ by simp [L]
  have hV := leftTangentialVal_pairPerm hH hmu hL
  have hW := rightTangentialVal_pairPerm hH hlam hR
  have hL_mat := loewnerMatrix_pairPerm_apply hmu hlam hV hR hL hW
  have hS_mat := shiftedLoewnerMatrix_pairPerm_apply hmu hlam hV hR hL hW
  have hL_re_unit : IsUnit (realConjRe 2 L_mat) := (isUnit_realConjRe_iff hL_mat).mpr hL_unit
  have hS_re_unit : IsUnit (realConjRe 2 S_mat) := (isUnit_realConjRe_iff hS_mat).mpr hS_unit
  have htr_ne : loewnerTransfer L_mat S_mat V W 0 ≠ 0 := by
    let u : Fin 4 → ℂ := fun _ ↦ 1
    have hVcol : V.col 0 = U *ᵥ u := by
      ext h
      simp [V, leftTangentialVal_apply, H, Matrix.vecMul, L, Matrix.mulVec, dotProduct, u, U]
    have hWrow : W.row 0 = Vc *ᵥ u := by
      ext k
      simp [W, rightTangentialVal_apply, H, R, Matrix.mulVec, dotProduct, u, Vc]
    have hD_inv : D⁻¹ = Matrix.diagonal fun a ↦ (-poles a)⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [inv_neg, mul_neg, neg_mul, neg_neg, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq]
        exact inv_mul_cancel₀ (neg_ne_zero.mp (hD_diag i))
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hVcT_det : IsUnit Vcᵀ.det := (Matrix.isUnit_iff_isUnit_det Vcᵀ).mp hVcT
    have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
    have hS_det : IsUnit S_mat.det := (Matrix.isUnit_iff_isUnit_det S_mat).mp hS_unit
    have hsol : S_mat *ᵥ (Vcᵀ⁻¹ *ᵥ (D⁻¹ *ᵥ u)) = V.col 0 := by
      rw [hS_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (U * D) Vcᵀ Vcᵀ⁻¹, Matrix.mul_nonsing_inv Vcᵀ hVcT_det, Matrix.mul_one,
        Matrix.mul_assoc U D D⁻¹, Matrix.mul_nonsing_inv D hD_det, Matrix.mul_one]
      exact hVcol.symm
    have hSinv_V : S_mat⁻¹ *ᵥ V.col 0 = Vcᵀ⁻¹ *ᵥ (D⁻¹ *ᵥ u) := by
      have := congr_arg (S_mat⁻¹ *ᵥ ·) hsol
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S_mat hS_det, Matrix.one_mulVec] at this
      exact this.symm
    have h00 : loewnerTransfer L_mat S_mat V W 0 0 0 = ∑ a : Fin 4, (-poles a)⁻¹ := by
      rw [loewnerTransfer_apply, zero_smul, sub_zero, Matrix.mul_assoc]
      change W.row 0 ⬝ᵥ (S_mat⁻¹ *ᵥ V.col 0) = _
      rw [hSinv_V, hWrow, ← Matrix.vecMul_transpose Vc u, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv Vcᵀ hVcT_det, Matrix.vecMul_one, hD_inv]
      simp [dotProduct, Matrix.mulVec_diagonal, u]
    have hsum : (∑ a : Fin 4, (-poles a)⁻¹) ≠ 0 := by
      simp only [poles, neg_neg, Fin.sum_univ_four, Fin.val_zero, Fin.val_one]
      norm_num
    intro hzero
    exact hsum (h00.symm.trans (congr_fun (congr_fun hzero 0) 0))
  exact ⟨hL_unit, hS_unit, hL_re_unit, hS_re_unit, htr_ne,
    loewnerTransfer_realConj 2 L_mat S_mat V W 0,
    map_ofReal_loewnerTransfer_realConjRe hL_mat hS_mat hV hW 0⟩

end Witness

end Papers.arxiv_2103_07146
