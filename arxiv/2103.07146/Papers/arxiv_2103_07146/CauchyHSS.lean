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
public import Papers.arxiv_2103_07146.Basic
import PaperLib.Analysis.Matrix.HadamardProduct
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cauchy–Hadamard Structure of Loewner and Shifted Loewner Matrices (`arXiv:2103.07146v1`)

This module formalizes Subsection 3.1 (lines 366–508) of
Palitta and Lefteriu (*An efficient, memory-saving approach for the Loewner framework*,
`arXiv:2103.07146v1`, `main.tex`) over standard Lean axioms,
strictly inside `namespace Papers.arxiv_2103_07146`:

1. **Hadamard–outer-product identities**: expands `C ⊙ (A * B)` as two-sided diagonal scalings
   of `C` by columns of `A` and unconjugated rows of `B`, and `(C ⊙ (A * B)) *ᵥ v` as a sum of
   scaled matrix-vector products with `C`.
2. **Diagonal–Cauchy decompositions and Section 2–compliant transpose-vs-conjugate-transpose
   disproofs** (Theorem 1, Eqs. (31)–(32)): proves the
   repaired unconjugated diagonal–Cauchy expansions for `loewnerMatrix` and
   `shiftedLoewnerMatrix` (and arbitrary Sylvester solutions under node disjointness), recovers
   the literal `star` formulas when `star R = R`, `star W = W`, and `star lam = lam`, and proves
   `Fin (2 * 1)` counterexamples satisfying all standing hypotheses of Section 2 (conjugate-paired
   frequencies `oddEvenLeftFreq ω`, `oddEvenRightFreq ω` for strictly positive ascending `ω`,
   real-symmetric transfer function `H(s) = (s + 1)⁻¹`, conjugate-paired tangential directions
   `R = 1, L = 1`, invertible Cauchy matrix, and exact Sylvester equations) refuting the literal
   conjugate-transpose formulas over `ℂ`.
3. **Matrix-free pencil matrix-vector product** (Corollary 1): proves the repaired
   identity for `(𝕊 - x • 𝕃) *ᵥ y` and a Section 2–compliant `ℂ` counterexample at real
   frequency `x = ω₀ / (2π)`.
4. **Hadamard rank and spectral/Frobenius norm bounds** (Remark 3, Eq. (34),
   and Remark 4, lines 479–504): proves rank bounds for `𝕃`, `𝕊`,
   and `𝕊 - x • 𝕃`, as well as spectral–Frobenius norm bounds for `𝕃` and `𝕊`.
-/

public section

namespace Papers.arxiv_2103_07146

open scoped Matrix

/-! ### 1. Hadamard–Outer-Product Helpers -/

section HadamardHelpers

/-- Outer-product expansion `A * B = ∑ j, vecMulVec (A.col j) (B.row j)`. -/
theorem mul_eq_sum_vecMulVec_col_row {α β γ R : Type*} [Semiring R] [Fintype β]
    (A : Matrix α β R) (B : Matrix β γ R) :
    A * B = ∑ j : β, Matrix.vecMulVec (A.col j) (B.row j) := by
  ext h k
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Hadamard product of `C` with a matrix product `A * B` expressed as a sum of two-sided
diagonal scalings `diagonal (A.col j) * C * diagonal (B.row j)`. -/
theorem hadamard_mul_eq_sum_diagonal {α β γ R : Type*} [CommSemiring R]
    [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (C : Matrix α γ R) (A : Matrix α β R) (B : Matrix β γ R) :
    C ⊙ (A * B) = ∑ j : β, Matrix.diagonal (A.col j) * C * Matrix.diagonal (B.row j) := by
  rw [mul_eq_sum_vecMulVec_col_row]
  ext h k
  simp only [Matrix.hadamard_apply, Matrix.sum_apply, Finset.mul_sum,
    ← Matrix.hadamard_vecMulVec_eq_diagonal_mul_diagonal]

/-- Left distributivity of Hadamard product over matrix subtraction. -/
theorem hadamard_sub {α γ R : Type*} [Ring R] (C X Y : Matrix α γ R) :
    C ⊙ (X - Y) = C ⊙ X - C ⊙ Y := by
  ext h k; exact mul_sub (C h k) (X h k) (Y h k)

/-- Matrix-vector product `(C ⊙ (A * B)) *ᵥ v` reduced to `∑ j, A.col j * (C *ᵥ (B.row j * v))`. -/
theorem hadamard_mul_mulVec {α β γ R : Type*} [CommRing R] [Fintype β] [Fintype γ]
    (C : Matrix α γ R) (A : Matrix α β R) (B : Matrix β γ R) (v : γ → R) :
    (C ⊙ (A * B)) *ᵥ v = ∑ j : β, A.col j * (C *ᵥ (B.row j * v)) := by
  ext h
  simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, Matrix.mul_apply, Finset.sum_apply,
    Pi.mul_apply, Matrix.col_apply, Matrix.row_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

end HadamardHelpers

/-! ### 2. Diagonal–Cauchy Decompositions and Transpose Disproofs (Theorem 1) -/

section DiagonalCauchy

section Field

variable {ι ι' κ_q κ_p K : Type*} [Field K]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ_q] [Fintype κ_p]

/-- **Diagonal–Cauchy sum decomposition of the Loewner matrix**: `loewnerMatrix mu lam V R L W`
splits as a `(q + p)`-term difference of two-sided diagonal scalings of `cauchyDiffMatrix mu lam`
by the columns of `V, L` and unconjugated rows of `R, W`. -/
theorem loewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix (mu : ι → K) (lam : ι' → K)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    loewnerMatrix mu lam V R L W =
      ∑ j : κ_q, Matrix.diagonal (V.col j) * cauchyDiffMatrix mu lam * Matrix.diagonal (R.row j) -
        ∑ j : κ_p, Matrix.diagonal (L.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (W.row j) := by
  rw [loewnerMatrix_eq_cauchy_hadamard, hadamard_sub,
    hadamard_mul_eq_sum_diagonal, hadamard_mul_eq_sum_diagonal]

/-- Any matrix `L_mat` solving the Loewner Sylvester equation
`diagonal mu * L_mat - L_mat * diagonal lam = V * R - L * W` under `∀ h k, mu h ≠ lam k` admits
the diagonal–Cauchy decomposition over columns of `V, L` and unconjugated rows of `R, W`. -/
theorem eq_sum_diagonal_cauchyDiffMatrix_of_sylvester_loewner {mu : ι → K} {lam : ι' → K}
    (hdisj : ∀ h k, mu h ≠ lam k) {V : Matrix ι κ_q K} {R : Matrix κ_q ι' K}
    {L : Matrix ι κ_p K} {W : Matrix κ_p ι' K} {L_mat : Matrix ι ι' K}
    (hL : Matrix.diagonal mu * L_mat - L_mat * Matrix.diagonal lam = V * R - L * W) :
    L_mat = ∑ j : κ_q, Matrix.diagonal (V.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (R.row j) -
        ∑ j : κ_p, Matrix.diagonal (L.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (W.row j) := by
  rw [eq_loewnerMatrix_of_sylvester hdisj hL, loewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix]

/-- **Diagonal–Cauchy sum decomposition of the shifted Loewner matrix**:
`shiftedLoewnerMatrix mu lam V R L W` splits into two-sided diagonal scalings of
`cauchyDiffMatrix mu lam` with `diagonal mu *ᵥ V.col j` and `diagonal lam *ᵥ W.row j`. -/
theorem shiftedLoewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix (mu : ι → K) (lam : ι' → K)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    shiftedLoewnerMatrix mu lam V R L W =
      ∑ j : κ_q, Matrix.diagonal (Matrix.diagonal mu *ᵥ V.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (R.row j) -
        ∑ j : κ_p, Matrix.diagonal (L.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (Matrix.diagonal lam *ᵥ W.row j) := by
  have hcol (j : κ_q) : (Matrix.diagonal mu * V).col j = Matrix.diagonal mu *ᵥ V.col j := by
    ext h; simp [Matrix.diagonal_mul, Matrix.mulVec_diagonal]
  have hrow (j : κ_p) : (W * Matrix.diagonal lam).row j = Matrix.diagonal lam *ᵥ W.row j := by
    ext k; simp [Matrix.mul_diagonal, Matrix.mulVec_diagonal, mul_comm]
  rw [shiftedLoewnerMatrix_eq_cauchy_hadamard, hadamard_sub, Matrix.mul_assoc L W,
    hadamard_mul_eq_sum_diagonal, hadamard_mul_eq_sum_diagonal]
  simp_rw [hcol, hrow]

/-- Pointwise-product form of `shiftedLoewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix`. -/
theorem shiftedLoewnerMatrix_eq_sum_diagonal_mul_cauchyDiffMatrix (mu : ι → K) (lam : ι' → K)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    shiftedLoewnerMatrix mu lam V R L W =
      ∑ j : κ_q, Matrix.diagonal (mu * V.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (R.row j) -
        ∑ j : κ_p, Matrix.diagonal (L.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (lam * W.row j) := by
  rw [shiftedLoewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix]
  have h1 (j : κ_q) : Matrix.diagonal mu *ᵥ V.col j = mu * V.col j :=
    funext fun _ ↦ Matrix.mulVec_diagonal _ _ _
  have h2 (j : κ_p) : Matrix.diagonal lam *ᵥ W.row j = lam * W.row j :=
    funext fun _ ↦ Matrix.mulVec_diagonal _ _ _
  simp_rw [h1, h2]

/-- Any matrix `S_mat` solving the shifted Loewner Sylvester equation under `∀ h k, mu h ≠ lam k`
admits the diagonal–Cauchy decomposition with `diagonal mu *ᵥ V.col j` and
`diagonal lam *ᵥ W.row j`. -/
theorem eq_sum_diagonal_cauchyDiffMatrix_of_sylvester_shiftedLoewner {mu : ι → K} {lam : ι' → K}
    (hdisj : ∀ h k, mu h ≠ lam k) {V : Matrix ι κ_q K} {R : Matrix κ_q ι' K}
    {L : Matrix ι κ_p K} {W : Matrix κ_p ι' K} {S_mat : Matrix ι ι' K}
    (hS : Matrix.diagonal mu * S_mat - S_mat * Matrix.diagonal lam =
      Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam) :
    S_mat = ∑ j : κ_q, Matrix.diagonal (Matrix.diagonal mu *ᵥ V.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (R.row j) -
        ∑ j : κ_p, Matrix.diagonal (L.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (Matrix.diagonal lam *ᵥ W.row j) := by
  rw [eq_shiftedLoewnerMatrix_of_sylvester hdisj hS,
    shiftedLoewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix]

end Field

section StarRecovery

variable {ι ι' κ_q κ_p K : Type*} [Field K] [StarRing K]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ_q] [Fintype κ_p]

/-- When `R` and `W` have self-conjugate entries (`R.map star = R`, `W.map star = W`), the literal
`star (R.row j)` and `star (W.row j)` diagonal–Cauchy sum recovers `loewnerMatrix`. -/
theorem loewnerMatrix_eq_sum_diagonal_star_of_selfConj (mu : ι → K) (lam : ι' → K)
    (V : Matrix ι κ_q K) {R : Matrix κ_q ι' K} (L : Matrix ι κ_p K) {W : Matrix κ_p ι' K}
    (hR : R.map star = R) (hW : W.map star = W) :
    loewnerMatrix mu lam V R L W =
      ∑ j : κ_q, Matrix.diagonal (V.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (star (R.row j)) -
        ∑ j : κ_p, Matrix.diagonal (L.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (star (W.row j)) := by
  have hRj (j : κ_q) : star (R.row j) = R.row j := by ext k; exact congr_fun (congr_fun hR j) k
  have hWj (j : κ_p) : star (W.row j) = W.row j := by ext k; exact congr_fun (congr_fun hW j) k
  simp_rw [hRj, hWj]; exact loewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix mu lam V R L W

/-- When `R`, `W`, and `lam` are entrywise self-conjugate, the literal `(diagonal lam)ᴴ` and
`star`-row diagonal–Cauchy sum recovers `shiftedLoewnerMatrix`. -/
theorem shiftedLoewnerMatrix_eq_sum_diagonal_star_of_selfConj {mu : ι → K} {lam : ι' → K}
    (V : Matrix ι κ_q K) {R : Matrix κ_q ι' K} (L : Matrix ι κ_p K) {W : Matrix κ_p ι' K}
    (hR : R.map star = R) (hW : W.map star = W) (hlam : star lam = lam) :
    shiftedLoewnerMatrix mu lam V R L W =
      ∑ j : κ_q, Matrix.diagonal (Matrix.diagonal mu *ᵥ V.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal (star (R.row j)) -
        ∑ j : κ_p, Matrix.diagonal (L.col j) * cauchyDiffMatrix mu lam *
          Matrix.diagonal ((Matrix.diagonal lam)ᴴ *ᵥ star (W.row j)) := by
  have hRj (j : κ_q) : star (R.row j) = R.row j := by ext k; exact congr_fun (congr_fun hR j) k
  have hWj (j : κ_p) : star (W.row j) = W.row j := by ext k; exact congr_fun (congr_fun hW j) k
  have hdlam : (Matrix.diagonal lam)ᴴ = Matrix.diagonal lam := by
    rw [Matrix.diagonal_conjTranspose, hlam]
  simp_rw [hRj, hWj, hdlam]
  exact shiftedLoewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix mu lam V R L W

end StarRecovery

section Counterexamples

private noncomputable def errataFreq : Fin (2 * 1) → ℝ := fun i ↦ (i.1 : ℝ) + 1

private lemma errataFreq_pos (i : Fin (2 * 1)) : 0 < errataFreq i := by
  dsimp [errataFreq]; positivity

private lemma errataFreq_strictMono : StrictMono errataFreq := fun i j hij ↦ by
  dsimp [errataFreq]; linarith [show (i.1 : ℝ) < (j.1 : ℝ) from Nat.cast_lt.mpr hij]

private noncomputable def errataMu : Fin (2 * 1) → ℂ := oddEvenLeftFreq errataFreq
private noncomputable def errataLam : Fin (2 * 1) → ℂ := oddEvenRightFreq errataFreq

private lemma errataMu_zero : errataMu 0 = 2 * Complex.I := by
  have h := oddEvenLeftFreq_two_mul (m := 1) (r := 0) (by omega) errataFreq
  dsimp [errataFreq] at h; norm_num at h; exact h.trans (mul_comm _ _)

private lemma errataMu_one : errataMu 1 = -2 * Complex.I := by
  have h := oddEvenLeftFreq_two_mul_add_one (m := 1) (r := 0) (by omega) errataFreq
  dsimp [errataFreq] at h; norm_num at h; exact h.trans (by ring)

private lemma errataLam_zero : errataLam 0 = Complex.I := by
  have h := oddEvenRightFreq_two_mul (m := 1) (r := 0) (by omega) errataFreq
  dsimp [errataFreq] at h; norm_num at h; exact h

private lemma errataLam_one : errataLam 1 = -Complex.I := by
  have h := oddEvenRightFreq_two_mul_add_one (m := 1) (r := 0) (by omega) errataFreq
  dsimp [errataFreq] at h; norm_num at h; exact h

private lemma errata_disj (h k : Fin (2 * 1)) : errataMu h ≠ errataLam k :=
  oddEvenLeftFreq_ne_oddEvenRightFreq errataFreq_pos errataFreq_strictMono.injective h k

private lemma errata_isUnit_cauchy : IsUnit (cauchyDiffMatrix errataMu errataLam) :=
  (isUnit_cauchyDiffMatrix_iff errata_disj).mpr
    ⟨injective_oddEvenLeftFreq errataFreq_pos errataFreq_strictMono.injective,
      injective_oddEvenRightFreq errataFreq_pos errataFreq_strictMono.injective⟩

private noncomputable def errataTransfer (s : ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ (s + 1)⁻¹

private lemma errataTransfer_conj (s : ℂ) :
    errataTransfer (star s) = (errataTransfer s).map star := by
  ext i j; simp [errataTransfer]

private def errataR : Matrix (Fin 1) (Fin (2 * 1)) ℂ := Matrix.of fun _ _ ↦ 1

private def errataL : Matrix (Fin (2 * 1)) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1

private noncomputable def errataV : Matrix (Fin (2 * 1)) (Fin 1) ℂ :=
  leftTangentialVal errataTransfer errataMu errataL

private noncomputable def errataW : Matrix (Fin 1) (Fin (2 * 1)) ℂ :=
  rightTangentialVal errataTransfer errataLam errataR

private lemma errataR_conj (k : Fin (2 * 1)) :
    star (errataR.col (pairPerm 1 k)) = errataR.col k := by
  ext i; simp [errataR]

private lemma errataL_conj (h : Fin (2 * 1)) :
    star (errataL.row (pairPerm 1 h)) = errataL.row h := by
  ext j; simp [errataL]

private lemma errata_inv_mu0_sub_I_ne_zero : (errataMu 0 - Complex.I)⁻¹ ≠ 0 :=
  inv_ne_zero (sub_ne_zero.mpr (errataLam_zero ▸ errata_disj 0 0))

private lemma errataWitnessBase :
    (∀ i, 0 < errataFreq i) ∧ StrictMono errataFreq ∧
    errataMu = oddEvenLeftFreq errataFreq ∧ errataLam = oddEvenRightFreq errataFreq ∧
    (∀ h, (errataMu h).re = 0) ∧ (∀ k, (errataLam k).re = 0) ∧
    (∀ h, star (errataMu (pairPerm 1 h)) = errataMu h) ∧
    (∀ k, star (errataLam (pairPerm 1 k)) = errataLam k) ∧
    (∀ h k, errataMu h ≠ errataLam k) ∧
    IsUnit (cauchyDiffMatrix errataMu errataLam) ∧
    (∀ s, errataTransfer (star s) = (errataTransfer s).map star) ∧
    (∀ k, star (errataR.col (pairPerm 1 k)) = errataR.col k) ∧
    (∀ h, star (errataL.row (pairPerm 1 h)) = errataL.row h) :=
  ⟨errataFreq_pos, errataFreq_strictMono, rfl, rfl,
    re_oddEvenLeftFreq errataFreq, re_oddEvenRightFreq errataFreq,
    star_oddEvenLeftFreq_pairPerm errataFreq, star_oddEvenRightFreq_pairPerm errataFreq,
    errata_disj, errata_isUnit_cauchy, errataTransfer_conj, errataR_conj, errataL_conj⟩

/-- **Transpose-vs-conjugate-transpose counterexample for the Loewner diagonal–Cauchy formula
(Eq. (31))**: under all standing hypotheses of Section 2 on `Fin (2 * 1)`
(`Odd&Even` conjugate-paired purely imaginary frequencies from strictly positive ascending `ω`,
real-symmetric rational transfer function `H(s) = (s + 1)⁻¹`, conjugate-paired tangential
directions `R = 1, L = 1`, invertible Cauchy matrix, and exact Sylvester equation), `L_mat` strictly
disagrees with the literal `star`-row sum at entry `(0, 0)`. -/
theorem exists_loewner_sylvester_ne_star_diag_sum_complex :
    ∃ (ω : Fin (2 * 1) → ℝ) (mu lam : Fin (2 * 1) → ℂ)
      (H : ℂ → Matrix (Fin 1) (Fin 1) ℂ)
      (R : Matrix (Fin 1) (Fin (2 * 1)) ℂ) (L : Matrix (Fin (2 * 1)) (Fin 1) ℂ)
      (L_mat : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ),
      (∀ i, 0 < ω i) ∧ StrictMono ω ∧
      mu = oddEvenLeftFreq ω ∧ lam = oddEvenRightFreq ω ∧
      (∀ h, (mu h).re = 0) ∧ (∀ k, (lam k).re = 0) ∧
      (∀ h, star (mu (pairPerm 1 h)) = mu h) ∧
      (∀ k, star (lam (pairPerm 1 k)) = lam k) ∧
      (∀ h k, mu h ≠ lam k) ∧
      IsUnit (cauchyDiffMatrix mu lam) ∧
      (∀ s, H (star s) = (H s).map star) ∧
      (∀ k, star (R.col (pairPerm 1 k)) = R.col k) ∧
      (∀ h, star (L.row (pairPerm 1 h)) = L.row h) ∧
      (let V := leftTangentialVal H mu L
       let W := rightTangentialVal H lam R
       Matrix.diagonal mu * L_mat - L_mat * Matrix.diagonal lam = V * R - L * W ∧
       L_mat ≠
         ∑ j : Fin 1, Matrix.diagonal (V.col j) * cauchyDiffMatrix mu lam *
             Matrix.diagonal (star (R.row j)) -
           ∑ j : Fin 1, Matrix.diagonal (L.col j) * cauchyDiffMatrix mu lam *
             Matrix.diagonal (star (W.row j))) := by
  rcases errataWitnessBase with
    ⟨hω, hmono, hmu_eq, hlam_eq, hmu_re, hlam_re, hMu, hLam, hdisj, hC, hH, hR, hL⟩
  refine ⟨errataFreq, errataMu, errataLam, errataTransfer, errataR, errataL,
    loewnerMatrix errataMu errataLam errataV errataR errataL errataW,
    hω, hmono, hmu_eq, hlam_eq, hmu_re, hlam_re, hMu, hLam, hdisj, hC, hH, hR, hL,
    sylvester_loewnerMatrix errata_disj errataV errataR errataL errataW, fun heq ↦ ?_⟩
  have h00 :
      ((errataMu 0 + 1)⁻¹ - (Complex.I + 1)⁻¹) * (errataMu 0 - Complex.I)⁻¹ =
      (errataMu 0 + 1)⁻¹ * (errataMu 0 - Complex.I)⁻¹ -
        (errataMu 0 - Complex.I)⁻¹ * (-Complex.I + 1)⁻¹ := by
    simpa [loewnerMatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, errataV, errataW,
      errataR, errataL, errataTransfer, errataLam_zero, Matrix.vecMul, Matrix.mulVec,
      dotProduct, div_eq_mul_inv] using congr_fun (congr_fun heq 0) 0
  have hprod : ((Complex.I + 1)⁻¹ - (-Complex.I + 1)⁻¹) * (errataMu 0 - Complex.I)⁻¹ = 0 := by
    linear_combination -h00
  have hW : (Complex.I + 1)⁻¹ = (-Complex.I + 1)⁻¹ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right errata_inv_mu0_sub_I_ne_zero)
  have him := congr_arg Complex.im (inv_inj.mp hW)
  norm_num at him

/-- **Transpose-vs-conjugate-transpose counterexample for the shifted Loewner diagonal–Cauchy
formula (Eq. (32))**: under all standing hypotheses of Section 2 on `Fin (2 * 1)`,
`S_mat` strictly disagrees with the literal `star` formula at entry `(0, 0)` because
`lam 0 * W 0 0 = (1 + I) / 2` while `star (lam 0) * star (W 0 0) = (1 - I) / 2`. -/
theorem exists_shiftedLoewner_sylvester_ne_star_diag_sum_complex :
    ∃ (ω : Fin (2 * 1) → ℝ) (mu lam : Fin (2 * 1) → ℂ)
      (H : ℂ → Matrix (Fin 1) (Fin 1) ℂ)
      (R : Matrix (Fin 1) (Fin (2 * 1)) ℂ) (L : Matrix (Fin (2 * 1)) (Fin 1) ℂ)
      (S_mat : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ),
      (∀ i, 0 < ω i) ∧ StrictMono ω ∧
      mu = oddEvenLeftFreq ω ∧ lam = oddEvenRightFreq ω ∧
      (∀ h, (mu h).re = 0) ∧ (∀ k, (lam k).re = 0) ∧
      (∀ h, star (mu (pairPerm 1 h)) = mu h) ∧
      (∀ k, star (lam (pairPerm 1 k)) = lam k) ∧
      (∀ h k, mu h ≠ lam k) ∧
      IsUnit (cauchyDiffMatrix mu lam) ∧
      (∀ s, H (star s) = (H s).map star) ∧
      (∀ k, star (R.col (pairPerm 1 k)) = R.col k) ∧
      (∀ h, star (L.row (pairPerm 1 h)) = L.row h) ∧
      (let V := leftTangentialVal H mu L
       let W := rightTangentialVal H lam R
       Matrix.diagonal mu * S_mat - S_mat * Matrix.diagonal lam =
         Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam ∧
       S_mat ≠
         ∑ j : Fin 1, Matrix.diagonal (Matrix.diagonal mu *ᵥ V.col j) * cauchyDiffMatrix mu lam *
             Matrix.diagonal (star (R.row j)) -
           ∑ j : Fin 1, Matrix.diagonal (L.col j) * cauchyDiffMatrix mu lam *
             Matrix.diagonal ((Matrix.diagonal lam)ᴴ *ᵥ star (W.row j))) := by
  rcases errataWitnessBase with
    ⟨hω, hmono, hmu_eq, hlam_eq, hmu_re, hlam_re, hMu, hLam, hdisj, hC, hH, hR, hL⟩
  refine ⟨errataFreq, errataMu, errataLam, errataTransfer, errataR, errataL,
    shiftedLoewnerMatrix errataMu errataLam errataV errataR errataL errataW,
    hω, hmono, hmu_eq, hlam_eq, hmu_re, hlam_re, hMu, hLam, hdisj, hC, hH, hR, hL,
    sylvester_shiftedLoewnerMatrix errata_disj errataV errataR errataL errataW, fun heq ↦ ?_⟩
  have h00 :
      (errataMu 0 * (errataMu 0 + 1)⁻¹ - Complex.I * (Complex.I + 1)⁻¹) *
        (errataMu 0 - Complex.I)⁻¹ =
      errataMu 0 * (errataMu 0 + 1)⁻¹ * (errataMu 0 - Complex.I)⁻¹ +
        (errataMu 0 - Complex.I)⁻¹ * (Complex.I * (-Complex.I + 1)⁻¹) := by
    simpa [shiftedLoewnerMatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, errataV, errataW,
      errataR, errataL, errataTransfer, errataLam_zero, Matrix.vecMul, Matrix.mulVec,
      dotProduct, div_eq_mul_inv] using congr_fun (congr_fun heq 0) 0
  have hprod0 :
      (Complex.I * (Complex.I + 1)⁻¹ + Complex.I * (-Complex.I + 1)⁻¹) *
        (errataMu 0 - Complex.I)⁻¹ = 0 := by linear_combination -h00
  have hlamW : Complex.I * (Complex.I + 1)⁻¹ = -(Complex.I * (-Complex.I + 1)⁻¹) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hprod0).resolve_right errata_inv_mu0_sub_I_ne_zero)
  have hne1 : Complex.I + 1 ≠ 0 := fun h ↦ by
    have him := congr_arg Complex.im h; norm_num at him
  have hne2 : -Complex.I + 1 ≠ 0 := fun h ↦ by
    have him := congr_arg Complex.im h; norm_num at him
  have hprod : Complex.I * (-Complex.I + 1) = -Complex.I * (Complex.I + 1) := by
    calc Complex.I * (-Complex.I + 1)
        = Complex.I * ((Complex.I + 1)⁻¹ * (Complex.I + 1)) * (-Complex.I + 1) := by
            rw [inv_mul_cancel₀ hne1, mul_one]
      _ = -(Complex.I * (-Complex.I + 1)⁻¹) * (-Complex.I + 1) * (Complex.I + 1) := by
            rw [← hlamW]; ring
      _ = -Complex.I * ((-Complex.I + 1)⁻¹ * (-Complex.I + 1)) * (Complex.I + 1) := by ring
      _ = -Complex.I * (Complex.I + 1) := by rw [inv_mul_cancel₀ hne2, mul_one]
  have him := congr_arg Complex.im hprod
  simp [mul_add] at him; norm_num at him

/-- **Transpose-vs-conjugate-transpose counterexample for Eq. (32) with purely
real tangential blocks**: even with `Odd&Even` conjugate-paired purely imaginary `Fin (2 * 1)`
frequencies and real constant tangential blocks `V = L = [1, 1]ᵀ`, `R = W = [1, 1]` (arising from
constant `H(s) = [1]`), `(diagonal lam)ᴴ *ᵥ star (W.row j)` introduces a sign flip on `λ₀ = i`
that refutes Eq. (32). -/
theorem exists_shiftedLoewner_ne_star_diag_sum_real_data :
    ∃ (ω : Fin (2 * 1) → ℝ) (mu lam : Fin (2 * 1) → ℂ)
      (V : Matrix (Fin (2 * 1)) (Fin 1) ℂ) (R : Matrix (Fin 1) (Fin (2 * 1)) ℂ)
      (L : Matrix (Fin (2 * 1)) (Fin 1) ℂ) (W : Matrix (Fin 1) (Fin (2 * 1)) ℂ)
      (S_mat : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ),
      (∀ i, 0 < ω i) ∧ StrictMono ω ∧
      mu = oddEvenLeftFreq ω ∧ lam = oddEvenRightFreq ω ∧
      (∀ h, (mu h).re = 0) ∧ (∀ k, (lam k).re = 0) ∧
      (∀ h, star (mu (pairPerm 1 h)) = mu h) ∧
      (∀ k, star (lam (pairPerm 1 k)) = lam k) ∧
      (∀ h k, mu h ≠ lam k) ∧
      IsUnit (cauchyDiffMatrix mu lam) ∧
      V.map star = V ∧ R.map star = R ∧ L.map star = L ∧ W.map star = W ∧
      Matrix.diagonal mu * S_mat - S_mat * Matrix.diagonal lam =
        Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam ∧
      S_mat ≠
        ∑ j : Fin 1, Matrix.diagonal (Matrix.diagonal mu *ᵥ V.col j) * cauchyDiffMatrix mu lam *
            Matrix.diagonal (star (R.row j)) -
          ∑ j : Fin 1, Matrix.diagonal (L.col j) * cauchyDiffMatrix mu lam *
            Matrix.diagonal ((Matrix.diagonal lam)ᴴ *ᵥ star (W.row j)) := by
  refine ⟨errataFreq, errataMu, errataLam, errataL, errataR, errataL, errataR,
    shiftedLoewnerMatrix errataMu errataLam errataL errataR errataL errataR,
    errataFreq_pos, errataFreq_strictMono, rfl, rfl,
    re_oddEvenLeftFreq errataFreq, re_oddEvenRightFreq errataFreq,
    star_oddEvenLeftFreq_pairPerm errataFreq, star_oddEvenRightFreq_pairPerm errataFreq,
    errata_disj, errata_isUnit_cauchy,
    by ext; simp [errataL], by ext; simp [errataR],
    by ext; simp [errataL], by ext; simp [errataR],
    sylvester_shiftedLoewnerMatrix errata_disj errataL errataR errataL errataR, fun heq ↦ ?_⟩
  have h00 : (errataMu 0 - Complex.I) * (errataMu 0 - Complex.I)⁻¹ =
      errataMu 0 * (errataMu 0 - Complex.I)⁻¹ + (errataMu 0 - Complex.I)⁻¹ * Complex.I := by
    simpa [shiftedLoewnerMatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec_diagonal,
      errataL, errataR, errataLam_zero, div_eq_mul_inv] using
      congr_fun (congr_fun heq 0) 0
  have hprod : (2 * Complex.I) * (errataMu 0 - Complex.I)⁻¹ = 0 := by linear_combination -h00
  have hI0 : (2 * Complex.I : ℂ) = 0 :=
    (mul_eq_zero.mp hprod).resolve_right errata_inv_mu0_sub_I_ne_zero
  have him := congr_arg Complex.im hI0
  norm_num at him

end Counterexamples

end DiagonalCauchy

/-! ### 3. Matrix-Free Pencil Matrix-Vector Multiplication (Corollary 1) -/

section PencilMulVec

section Field

variable {ι ι' κ_q κ_p K : Type*} [Field K] [Fintype ι'] [DecidableEq ι'] [Fintype κ_q]
  [Fintype κ_p]

/-- **Matrix-free Loewner pencil matrix-vector product** (Corollary 1): under
`∀ h k, mu h ≠ lam k`, `(𝕊 - x • 𝕃) *ᵥ y` reduces to `p + q` matrix-vector products with
`cauchyDiffMatrix mu lam` on entrywise-scaled vectors `R.row j * y_tilde` and
`W.row j * y_tilde` (`y_tilde = (Λ - x I) y`) plus `V *ᵥ (R *ᵥ y)`. -/
theorem shiftedLoewnerMatrix_sub_smul_mulVec {mu : ι → K} {lam : ι' → K}
    (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K)
    (x : K) (y : ι' → K) :
    (shiftedLoewnerMatrix mu lam V R L W - x • loewnerMatrix mu lam V R L W) *ᵥ y =
      (∑ j : κ_q, V.col j * (cauchyDiffMatrix mu lam *ᵥ
          (R.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) -
        (∑ j : κ_p, L.col j * (cauchyDiffMatrix mu lam *ᵥ
          (W.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) +
        V *ᵥ (R *ᵥ y) := by
  rw [shiftedLoewnerMatrix_sub_smul_loewnerMatrix hdisj V R L W x, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, loewnerMatrix_eq_cauchy_hadamard,
    hadamard_sub, Matrix.sub_mulVec, hadamard_mul_mulVec, hadamard_mul_mulVec]

/-- Sylvester-solution form of the matrix-free Loewner pencil matrix-vector product under
`∀ h k, mu h ≠ lam k`. -/
theorem sub_smul_mulVec_of_sylvester [Fintype ι] [DecidableEq ι]
    {mu : ι → K} {lam : ι' → K} (hdisj : ∀ h k, mu h ≠ lam k)
    {V : Matrix ι κ_q K} {R : Matrix κ_q ι' K} {L : Matrix ι κ_p K} {W : Matrix κ_p ι' K}
    {L_mat S_mat : Matrix ι ι' K}
    (hL : Matrix.diagonal mu * L_mat - L_mat * Matrix.diagonal lam = V * R - L * W)
    (hS : Matrix.diagonal mu * S_mat - S_mat * Matrix.diagonal lam =
      Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam)
    (x : K) (y : ι' → K) :
    (S_mat - x • L_mat) *ᵥ y =
      (∑ j : κ_q, V.col j * (cauchyDiffMatrix mu lam *ᵥ
          (R.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) -
        (∑ j : κ_p, L.col j * (cauchyDiffMatrix mu lam *ᵥ
          (W.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) +
        V *ᵥ (R *ᵥ y) := by
  rw [eq_loewnerMatrix_of_sylvester hdisj hL, eq_shiftedLoewnerMatrix_of_sylvester hdisj hS,
    shiftedLoewnerMatrix_sub_smul_mulVec hdisj]

end Field

/-- When `R` and `W` are entrywise self-conjugate over a `StarRing`, the literal `star (R.row j)`
and `star (W.row j)` formula for `(𝕊 - x • 𝕃) *ᵥ y` holds under `∀ h k, mu h ≠ lam k`. -/
theorem shiftedLoewnerMatrix_sub_smul_mulVec_star_of_selfConj
    {ι ι' κ_q κ_p K : Type*} [Field K] [StarRing K]
    [Fintype ι'] [DecidableEq ι'] [Fintype κ_q] [Fintype κ_p]
    {mu : ι → K} {lam : ι' → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) {R : Matrix κ_q ι' K} (L : Matrix ι κ_p K) {W : Matrix κ_p ι' K}
    (hR : R.map star = R) (hW : W.map star = W) (x : K) (y : ι' → K) :
    (shiftedLoewnerMatrix mu lam V R L W - x • loewnerMatrix mu lam V R L W) *ᵥ y =
      (∑ j : κ_q, V.col j * (cauchyDiffMatrix mu lam *ᵥ
          (star (R.row j) * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) -
        (∑ j : κ_p, L.col j * (cauchyDiffMatrix mu lam *ᵥ
          (star (W.row j) * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) +
        V *ᵥ (R *ᵥ y) := by
  have hRj (j : κ_q) : star (R.row j) = R.row j := by ext k; exact congr_fun (congr_fun hR j) k
  have hWj (j : κ_p) : star (W.row j) = W.row j := by ext k; exact congr_fun (congr_fun hW j) k
  simp_rw [hRj, hWj]; exact shiftedLoewnerMatrix_sub_smul_mulVec hdisj V R L W x y

/-- **Transpose-vs-conjugate-transpose counterexample for the matrix-free pencil product**
(Corollary 1): under all standing hypotheses of Section 2 on `Fin (2 * 1)` (`Odd&Even`
conjugate-paired purely imaginary frequencies from `ω`) at real frequency shift
`x = ω₀ / (2 * π) ∈ {f_i}` and `y = fun _ ↦ 1`, `(S_mat - x • L_mat) *ᵥ y` strictly disagrees
with the literal `star`-row expression. -/
theorem exists_pencil_mulVec_ne_star_formula_complex :
    ∃ (ω : Fin (2 * 1) → ℝ) (mu lam : Fin (2 * 1) → ℂ)
      (H : ℂ → Matrix (Fin 1) (Fin 1) ℂ)
      (R : Matrix (Fin 1) (Fin (2 * 1)) ℂ) (L : Matrix (Fin (2 * 1)) (Fin 1) ℂ)
      (L_mat S_mat : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ)
      (x : ℂ) (y : Fin (2 * 1) → ℂ),
      (∀ i, 0 < ω i) ∧ StrictMono ω ∧
      mu = oddEvenLeftFreq ω ∧ lam = oddEvenRightFreq ω ∧
      (∀ h, (mu h).re = 0) ∧ (∀ k, (lam k).re = 0) ∧
      (∀ h, star (mu (pairPerm 1 h)) = mu h) ∧
      (∀ k, star (lam (pairPerm 1 k)) = lam k) ∧
      (∀ h k, mu h ≠ lam k) ∧
      IsUnit (cauchyDiffMatrix mu lam) ∧
      (∀ s, H (star s) = (H s).map star) ∧
      (∀ k, star (R.col (pairPerm 1 k)) = R.col k) ∧
      (∀ h, star (L.row (pairPerm 1 h)) = L.row h) ∧
      (∃ i, x = ((ω i / (2 * Real.pi) : ℝ) : ℂ)) ∧ y ≠ 0 ∧
      (let V := leftTangentialVal H mu L
       let W := rightTangentialVal H lam R
       Matrix.diagonal mu * L_mat - L_mat * Matrix.diagonal lam = V * R - L * W ∧
       Matrix.diagonal mu * S_mat - S_mat * Matrix.diagonal lam =
         Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam ∧
       (S_mat - x • L_mat) *ᵥ y ≠
         (∑ j : Fin 1, V.col j * (cauchyDiffMatrix mu lam *ᵥ
             (star (R.row j) * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) -
           (∑ j : Fin 1, L.col j * (cauchyDiffMatrix mu lam *ᵥ
             (star (W.row j) * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) +
           V *ᵥ (R *ᵥ y)) := by
  rcases errataWitnessBase with
    ⟨hω, hmono, hmu_eq, hlam_eq, hmu_re, hlam_re, hMu, hLam, hdisj, hC, hH, hR, hL⟩
  let x0 : ℂ := ((errataFreq 0 / (2 * Real.pi) : ℝ) : ℂ)
  refine ⟨errataFreq, errataMu, errataLam, errataTransfer, errataR, errataL,
    loewnerMatrix errataMu errataLam errataV errataR errataL errataW,
    shiftedLoewnerMatrix errataMu errataLam errataV errataR errataL errataW,
    x0, fun _ ↦ 1, hω, hmono, hmu_eq, hlam_eq, hmu_re, hlam_re, hMu, hLam, hdisj, hC, hH, hR, hL,
    ⟨0, rfl⟩, fun hy ↦ by have := congr_fun hy 0; norm_num at this,
    sylvester_loewnerMatrix errata_disj errataV errataR errataL errataW,
    sylvester_shiftedLoewnerMatrix errata_disj errataV errataR errataL errataW, fun heq ↦ ?_⟩
  change (shiftedLoewnerMatrix errataMu errataLam errataV errataR errataL errataW -
      x0 • loewnerMatrix errataMu errataLam errataV errataR errataL errataW) *ᵥ
      (fun _ ↦ 1) =
    (∑ j : Fin 1, errataV.col j * (cauchyDiffMatrix errataMu errataLam *ᵥ
        (star (errataR.row j) * ((Matrix.diagonal errataLam - x0 • 1) *ᵥ fun _ ↦ 1)))) -
      (∑ j : Fin 1, errataL.col j * (cauchyDiffMatrix errataMu errataLam *ᵥ
        (star (errataW.row j) * ((Matrix.diagonal errataLam - x0 • 1) *ᵥ fun _ ↦ 1)))) +
      errataV *ᵥ (errataR *ᵥ fun _ ↦ 1) at heq
  rw [shiftedLoewnerMatrix_sub_smul_mulVec errata_disj] at heq
  have hR_star : ∀ j : Fin 1, star (errataR.row j) = errataR.row j := fun j ↦ by
    ext k; simp [errataR]
  simp only [hR_star, Fin.sum_univ_one] at heq
  have hL0 : errataL.col 0 = 1 := by ext h; simp [errataL]
  set y_tilde : Fin (2 * 1) → ℂ := (Matrix.diagonal errataLam - x0 • 1) *ᵥ fun _ ↦ 1
  have hmul : cauchyDiffMatrix errataMu errataLam *ᵥ (errataW.row 0 * y_tilde) =
      cauchyDiffMatrix errataMu errataLam *ᵥ (star (errataW.row 0) * y_tilde) := by
    have heq' : errataV.col 0 * (cauchyDiffMatrix errataMu errataLam *ᵥ (errataR.row 0 * y_tilde)) -
        cauchyDiffMatrix errataMu errataLam *ᵥ (errataW.row 0 * y_tilde) +
        errataV *ᵥ (errataR *ᵥ fun _ ↦ 1) =
      errataV.col 0 * (cauchyDiffMatrix errataMu errataLam *ᵥ (errataR.row 0 * y_tilde)) -
        cauchyDiffMatrix errataMu errataLam *ᵥ (star (errataW.row 0) * y_tilde) +
        errataV *ᵥ (errataR *ᵥ fun _ ↦ 1) := by
      simpa only [hL0, one_mul] using heq
    have hsub := add_right_cancel heq'
    exact neg_inj.mp (add_left_cancel (by simpa only [sub_eq_add_neg] using hsub))
  obtain ⟨u, hu⟩ := errata_isUnit_cauchy
  have hu_inv : (u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ).val * cauchyDiffMatrix errataMu errataLam =
      1 := by
    rw [← hu]; exact_mod_cast u.inv_mul
  have hvec : errataW.row 0 * y_tilde = star (errataW.row 0) * y_tilde := by
    have h1 := congr_arg (u⁻¹.val *ᵥ ·) hmul
    simpa only [Matrix.mulVec_mulVec, hu_inv, Matrix.one_mulVec] using h1
  have h0 := congr_fun hvec 0
  have hyt0 : y_tilde 0 = Complex.I - x0 := by
    simp [y_tilde, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, errataLam_zero]
  have hW0 : errataW 0 0 = (Complex.I + 1)⁻¹ := by
    simp [errataW, errataR, rightTangentialVal_apply, Matrix.mulVec, dotProduct, errataTransfer,
      errataLam_zero]
  have hyt_ne : y_tilde 0 ≠ 0 := by
    intro hz
    have him := congr_arg Complex.im hz
    rw [hyt0, Complex.sub_im, Complex.I_im, Complex.zero_im] at him
    have hx0 : x0.im = 0 := Complex.ofReal_im _
    linarith
  have hW_eq : errataW 0 0 = star (errataW 0 0) :=
    mul_right_cancel₀ hyt_ne
      (by simpa only [Pi.mul_apply, Matrix.row_apply, Pi.star_apply] using h0)
  rw [hW0] at hW_eq
  simp only [Complex.star_def, map_inv₀, map_add, map_one, Complex.conj_I] at hW_eq
  have him := congr_arg Complex.im (inv_inj.mp hW_eq)
  norm_num at him

end PencilMulVec

/-! ### 4. Hadamard Rank and Spectral/Frobenius Norm Bounds (Remarks 3–4) -/

section RankAndNormBounds

section RankBounds

variable {ι ι' κ_q κ_p K : Type*} [Field K] [Fintype ι'] [Fintype κ_q] [Fintype κ_p]

private lemma rank_sub_le_add {α β : Type*} [Fintype β] (A B : Matrix α β K) :
    (A - B).rank ≤ A.rank + B.rank := by
  simpa only [sub_eq_add_neg, Matrix.rank_neg] using Matrix.rank_add_le A (-B)

private lemma rank_smul_le_self {α β : Type*} [Fintype β] (c : K) (A : Matrix α β K) :
    (c • A).rank ≤ A.rank := by
  rw [Matrix.rank, Matrix.rank]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨c • v, by
    rw [map_smul, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec]⟩

/-- Hadamard rank product bound for `loewnerMatrix`:
`(loewnerMatrix mu lam V R L W).rank ≤ (cauchyDiffMatrix mu lam).rank * (V * R - L * W).rank`. -/
theorem rank_loewnerMatrix_le_mul_rank_cauchy (mu : ι → K) (lam : ι' → K)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    (loewnerMatrix mu lam V R L W).rank ≤
      (cauchyDiffMatrix mu lam).rank * (V * R - L * W).rank := by
  rw [loewnerMatrix_eq_cauchy_hadamard]
  exact Matrix.rank_hadamard_le _ _

/-- **Channel-dimension Hadamard rank bound for the Loewner matrix**
(Remark 3):
`(loewnerMatrix mu lam V R L W).rank ≤ (|κ_p| + |κ_q|) * (cauchyDiffMatrix mu lam).rank`. -/
theorem rank_loewnerMatrix_le (mu : ι → K) (lam : ι' → K)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    (loewnerMatrix mu lam V R L W).rank ≤
      (Fintype.card κ_p + Fintype.card κ_q) * (cauchyDiffMatrix mu lam).rank := by
  have hVR : (V * R).rank ≤ Fintype.card κ_q :=
    (Matrix.rank_mul_le_left V R).trans V.rank_le_card_width
  have hLW : (L * W).rank ≤ Fintype.card κ_p :=
    (Matrix.rank_mul_le_left L W).trans L.rank_le_card_width
  have hsub : (V * R - L * W).rank ≤ Fintype.card κ_p + Fintype.card κ_q := by
    have h := rank_sub_le_add (V * R) (L * W); omega
  exact (rank_loewnerMatrix_le_mul_rank_cauchy mu lam V R L W).trans
    ((Nat.mul_le_mul_left _ hsub).trans_eq (Nat.mul_comm _ _))

/-- Hadamard rank product bound for `shiftedLoewnerMatrix`. -/
theorem rank_shiftedLoewnerMatrix_le_mul_rank_cauchy [Fintype ι] [DecidableEq ι] [DecidableEq ι']
    (mu : ι → K) (lam : ι' → K)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    (shiftedLoewnerMatrix mu lam V R L W).rank ≤
      (cauchyDiffMatrix mu lam).rank *
        (Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam).rank := by
  rw [shiftedLoewnerMatrix_eq_cauchy_hadamard]
  exact Matrix.rank_hadamard_le _ _

/-- **Channel-dimension Hadamard rank bound for the shifted Loewner matrix**:
`(shiftedLoewnerMatrix mu lam V R L W).rank ≤ (|κ_p| + |κ_q|) * (cauchyDiffMatrix mu lam).rank`. -/
theorem rank_shiftedLoewnerMatrix_le [Finite ι] (mu : ι → K) (lam : ι' → K)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    (shiftedLoewnerMatrix mu lam V R L W).rank ≤
      (Fintype.card κ_p + Fintype.card κ_q) * (cauchyDiffMatrix mu lam).rank := by
  classical
  cases nonempty_fintype ι
  have hMVR : (Matrix.diagonal mu * V * R).rank ≤ Fintype.card κ_q :=
    (Matrix.rank_mul_le_left (Matrix.diagonal mu * V) R).trans
      (Matrix.diagonal mu * V).rank_le_card_width
  have hLWL : (L * W * Matrix.diagonal lam).rank ≤ Fintype.card κ_p := by
    rw [Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left L (W * Matrix.diagonal lam)).trans L.rank_le_card_width
  have hsub : (Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam).rank ≤
      Fintype.card κ_p + Fintype.card κ_q := by
    have h := rank_sub_le_add (Matrix.diagonal mu * V * R) (L * W * Matrix.diagonal lam); omega
  exact (rank_shiftedLoewnerMatrix_le_mul_rank_cauchy mu lam V R L W).trans
    ((Nat.mul_le_mul_left _ hsub).trans_eq (Nat.mul_comm _ _))

/-- **Shifted Loewner pencil rank bound** (Eq. (34)): for any scalar shift `x : K`,
`(𝕊 - x • 𝕃).rank ≤ 2 * (|κ_p| + |κ_q|) * (cauchyDiffMatrix mu lam).rank`. -/
theorem rank_shiftedLoewnerMatrix_sub_smul_le [Finite ι] (mu : ι → K) (lam : ι' → K)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K)
    (x : K) :
    (shiftedLoewnerMatrix mu lam V R L W - x • loewnerMatrix mu lam V R L W).rank ≤
      2 * (Fintype.card κ_p + Fintype.card κ_q) * (cauchyDiffMatrix mu lam).rank := by
  calc
    (shiftedLoewnerMatrix mu lam V R L W - x • loewnerMatrix mu lam V R L W).rank
      ≤ (shiftedLoewnerMatrix mu lam V R L W).rank + (x • loewnerMatrix mu lam V R L W).rank :=
        rank_sub_le_add _ _
    _ ≤ (Fintype.card κ_p + Fintype.card κ_q) * (cauchyDiffMatrix mu lam).rank +
          (Fintype.card κ_p + Fintype.card κ_q) * (cauchyDiffMatrix mu lam).rank :=
        Nat.add_le_add (rank_shiftedLoewnerMatrix_le mu lam V R L W)
          ((rank_smul_le_self _ _).trans (rank_loewnerMatrix_le mu lam V R L W))
    _ = 2 * (Fintype.card κ_p + Fintype.card κ_q) * (cauchyDiffMatrix mu lam).rank := by ring

/-- Sylvester-solution form of the shifted Loewner pencil rank bound under
`∀ h k, mu h ≠ lam k`. -/
theorem rank_sub_smul_le_of_sylvester [Fintype ι] [DecidableEq ι] [DecidableEq ι']
    {mu : ι → K} {lam : ι' → K} (hdisj : ∀ h k, mu h ≠ lam k)
    {V : Matrix ι κ_q K} {R : Matrix κ_q ι' K} {L : Matrix ι κ_p K} {W : Matrix κ_p ι' K}
    {L_mat S_mat : Matrix ι ι' K}
    (hL : Matrix.diagonal mu * L_mat - L_mat * Matrix.diagonal lam = V * R - L * W)
    (hS : Matrix.diagonal mu * S_mat - S_mat * Matrix.diagonal lam =
      Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam)
    (x : K) :
    (S_mat - x • L_mat).rank ≤
      2 * (Fintype.card κ_p + Fintype.card κ_q) * (cauchyDiffMatrix mu lam).rank := by
  rw [eq_loewnerMatrix_of_sylvester hdisj hL, eq_shiftedLoewnerMatrix_of_sylvester hdisj hS]
  exact rank_shiftedLoewnerMatrix_sub_smul_le mu lam V R L W x

end RankBounds

section SpectralNormBounds

open scoped Matrix.Norms.L2Operator

variable {ι ι' κ_q κ_p 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype ι']

private lemma l2_opNorm_le_sqrt_sum_norm_sq [DecidableEq ι'] (A : Matrix ι ι' 𝕜) :
    ‖A‖ ≤ Real.sqrt (∑ h : ι, ∑ k : ι', ‖A h k‖ ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  change ‖(A *ᵥ y.ofLp) h‖ ^ 2 ≤ _
  calc
    ‖(A *ᵥ y.ofLp) h‖ ^ 2 ≤ (∑ k : ι', ‖A h k‖ * ‖y.ofLp k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [Matrix.mulVec, dotProduct, norm_mul] using
            norm_sum_le Finset.univ fun k ↦ A h k * y.ofLp k) 2
    _ ≤ (∑ k : ι', ‖A h k‖ ^ 2) * ∑ k : ι', ‖y.ofLp k‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ k : ι', ‖A h k‖ ^ 2) * ‖y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]

/-- Exact equality between the Frobenius norm of `cauchyDiffMatrix mu lam` and the square root of
its entrywise squared-modulus sum. -/
theorem frobenius_norm_cauchyDiffMatrix_eq_sqrt_sum (mu : ι → 𝕜) (lam : ι' → 𝕜) :
    @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (cauchyDiffMatrix mu lam) =
      Real.sqrt (∑ h : ι, ∑ k : ι', ‖(mu h - lam k)⁻¹‖ ^ 2) := by
  let _ : SeminormedAddCommGroup (Matrix ι ι' 𝕜) := Matrix.frobeniusSeminormedAddCommGroup
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two, cauchyDiffMatrix_apply]

section DecidableCol

variable [DecidableEq ι']

/-- Euclidean spectral-norm bound on `cauchyDiffMatrix mu lam` by its Frobenius norm. -/
theorem l2_opNorm_cauchyDiffMatrix_le_sqrt_sum (mu : ι → 𝕜) (lam : ι' → 𝕜) :
    ‖cauchyDiffMatrix mu lam‖ ≤ Real.sqrt (∑ h : ι, ∑ k : ι', ‖(mu h - lam k)⁻¹‖ ^ 2) := by
  simpa only [cauchyDiffMatrix_apply] using l2_opNorm_le_sqrt_sum_norm_sq (cauchyDiffMatrix mu lam)

section Channels

variable [Fintype κ_q] [Fintype κ_p]

/-- Hadamard spectral-norm bound for `loewnerMatrix`:
`‖loewnerMatrix mu lam V R L W‖ ≤ ‖cauchyDiffMatrix mu lam‖ * ‖V * R - L * W‖`. -/
theorem l2_opNorm_loewnerMatrix_le (mu : ι → 𝕜) (lam : ι' → 𝕜)
    (V : Matrix ι κ_q 𝕜) (R : Matrix κ_q ι' 𝕜) (L : Matrix ι κ_p 𝕜) (W : Matrix κ_p ι' 𝕜) :
    ‖loewnerMatrix mu lam V R L W‖ ≤ ‖cauchyDiffMatrix mu lam‖ * ‖V * R - L * W‖ := by
  rw [loewnerMatrix_eq_cauchy_hadamard]; exact Matrix.l2_opNorm_hadamard_le _ _

/-- Spectral–Frobenius norm bound for `loewnerMatrix` in terms of the Frobenius norm of
`cauchyDiffMatrix mu lam`. -/
theorem l2_opNorm_loewnerMatrix_le_frobenius (mu : ι → 𝕜) (lam : ι' → 𝕜)
    (V : Matrix ι κ_q 𝕜) (R : Matrix κ_q ι' 𝕜) (L : Matrix ι κ_p 𝕜) (W : Matrix κ_p ι' 𝕜) :
    ‖loewnerMatrix mu lam V R L W‖ ≤
      @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (cauchyDiffMatrix mu lam) *
        ‖V * R - L * W‖ := by
  rw [frobenius_norm_cauchyDiffMatrix_eq_sqrt_sum]
  exact (l2_opNorm_loewnerMatrix_le mu lam V R L W).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_cauchyDiffMatrix_le_sqrt_sum mu lam) (norm_nonneg _))

/-- **Spectral–Frobenius norm bound for the Loewner matrix**: bounds `‖loewnerMatrix‖` by
`‖V * R - L * W‖ * Real.sqrt (∑ h, ∑ k, ‖(mu h - lam k)⁻¹‖ ^ 2)`. -/
theorem l2_opNorm_loewnerMatrix_le_sqrt_sum (mu : ι → 𝕜) (lam : ι' → 𝕜)
    (V : Matrix ι κ_q 𝕜) (R : Matrix κ_q ι' 𝕜) (L : Matrix ι κ_p 𝕜) (W : Matrix κ_p ι' 𝕜) :
    ‖loewnerMatrix mu lam V R L W‖ ≤
      ‖V * R - L * W‖ * Real.sqrt (∑ h : ι, ∑ k : ι', ‖(mu h - lam k)⁻¹‖ ^ 2) :=
  (l2_opNorm_loewnerMatrix_le mu lam V R L W).trans
    ((mul_le_mul_of_nonneg_right (l2_opNorm_cauchyDiffMatrix_le_sqrt_sum mu lam)
      (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- Hadamard spectral-norm bound for `shiftedLoewnerMatrix`. -/
theorem l2_opNorm_shiftedLoewnerMatrix_le [DecidableEq ι] (mu : ι → 𝕜) (lam : ι' → 𝕜)
    (V : Matrix ι κ_q 𝕜) (R : Matrix κ_q ι' 𝕜) (L : Matrix ι κ_p 𝕜) (W : Matrix κ_p ι' 𝕜) :
    ‖shiftedLoewnerMatrix mu lam V R L W‖ ≤
      ‖cauchyDiffMatrix mu lam‖ * ‖Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam‖ := by
  rw [shiftedLoewnerMatrix_eq_cauchy_hadamard]; exact Matrix.l2_opNorm_hadamard_le _ _

/-- Spectral–Frobenius norm bound for `shiftedLoewnerMatrix` in terms of the Frobenius norm of
`cauchyDiffMatrix mu lam`. -/
theorem l2_opNorm_shiftedLoewnerMatrix_le_frobenius [DecidableEq ι] (mu : ι → 𝕜) (lam : ι' → 𝕜)
    (V : Matrix ι κ_q 𝕜) (R : Matrix κ_q ι' 𝕜) (L : Matrix ι κ_p 𝕜) (W : Matrix κ_p ι' 𝕜) :
    ‖shiftedLoewnerMatrix mu lam V R L W‖ ≤
      @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (cauchyDiffMatrix mu lam) *
        ‖Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam‖ := by
  rw [frobenius_norm_cauchyDiffMatrix_eq_sqrt_sum]
  exact (l2_opNorm_shiftedLoewnerMatrix_le mu lam V R L W).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_cauchyDiffMatrix_le_sqrt_sum mu lam) (norm_nonneg _))

/-- **Spectral–Frobenius norm bound for the shifted Loewner matrix**: bounds
`‖shiftedLoewnerMatrix‖` by `‖diagonal mu * V * R - L * W * diagonal lam‖ * ‖𝒞‖_F`. -/
theorem l2_opNorm_shiftedLoewnerMatrix_le_sqrt_sum [DecidableEq ι] (mu : ι → 𝕜) (lam : ι' → 𝕜)
    (V : Matrix ι κ_q 𝕜) (R : Matrix κ_q ι' 𝕜) (L : Matrix ι κ_p 𝕜) (W : Matrix κ_p ι' 𝕜) :
    ‖shiftedLoewnerMatrix mu lam V R L W‖ ≤
      ‖Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam‖ *
        Real.sqrt (∑ h : ι, ∑ k : ι', ‖(mu h - lam k)⁻¹‖ ^ 2) :=
  (l2_opNorm_shiftedLoewnerMatrix_le mu lam V R L W).trans
    ((mul_le_mul_of_nonneg_right (l2_opNorm_cauchyDiffMatrix_le_sqrt_sum mu lam)
      (norm_nonneg _)).trans_eq (mul_comm _ _))

end Channels

end DecidableCol

end SpectralNormBounds

end RankAndNormBounds

end Papers.arxiv_2103_07146
