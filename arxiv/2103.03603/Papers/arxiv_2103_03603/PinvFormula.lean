module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Balaji, R. B. Bapat, Shivani Goel,
   "Generalized Euclidean distance matrices", arXiv:2103.03603,
   https://arxiv.org/abs/2103.03603. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_03603.NullSpace
public import Papers.arxiv_2103_03603.Spectrum

/-!
# Generalized Euclidean Distance Matrices: Closed-Form Moore–Penrose Pseudoinverses

This module establishes closed-form formulas for the Moore–Penrose pseudoinverse `(gedm a b L)†`
and the orthogonal range projector `(gedm a b L) (gedm a b L)†` of any nonzero generalized
Euclidean distance matrix `gedm a b L` (`a, b > 0`, `L` a nonzero generalized Laplacian) in both
the circum-GEDM regime (`(P - L L†) diag(L) = 0`) and the non-circum-GEDM regime
(`(P - L L†) diag(L) ≠ 0`), supporting Sections 2.4 and 2.5 of R. Balaji, R. B. Bapat, and
Shivani Goel, *Generalized Euclidean distance matrices* (`arXiv:2103.03603v2`), in Lean with
standard axioms.

## Main declarations

* `gedmDiagResidual`, `gedmDiagResidual_def`, `gedmDiagResidual_mem_onesOrthogonal`:
  the centered diagonal residual `(P - L L†) diag(L) ∈ 1^⊥`.
* `pinv_gedm_eq_of_gedmDiagResidual_eq_zero`, `mul_pinv_gedm_of_gedmDiagResidual_eq_zero`:
  closed-form Moore–Penrose pseudoinverse and orthogonal range projector `n⁻¹ J + L L†` when
  `gedmDiagResidual L = 0`.
* `pinv_gedm_eq_of_gedmDiagResidual_ne_zero`, `mul_pinv_gedm_of_gedmDiagResidual_ne_zero`:
  closed-form Moore–Penrose pseudoinverse and orthogonal range projector
  `n⁻¹ J + L L† + (w₀ ⬝ᵥ w₀)⁻¹ w₀ w₀ᵀ` when `gedmDiagResidual L ≠ 0`.

## Source correspondence

* Structural preliminaries for Section 2.4 (`\label{1D1}`, `\label{pd+p}`, `\label{eab}`) and
  Section 2.5 (`\label{nulld}`, `\label{mpinverse}`):
  `gedmDiagResidual`, `pinv_gedm_eq_of_gedmDiagResidual_eq_zero`,
  `mul_pinv_gedm_of_gedmDiagResidual_eq_zero`, `pinv_gedm_eq_of_gedmDiagResidual_ne_zero`,
  `mul_pinv_gedm_of_gedmDiagResidual_ne_zero`.

## Formalization notes

* In Sections 2.4–2.5 of `arXiv:2103.03603v2`, the proofs of Theorems 2.12 and 2.13 use
  `(W⁻¹ Uᵀ D U W)† = W⁻¹ Uᵀ D† U W` and `-e₁ᵀ W⁻¹ Uᵀ D† U W e₁ = -1ᵀ D† 1`, which fail when `a ≠ b`
  because `W = Diag(b/a, 1, …, 1)` is non-orthogonal. Explicit verification of the closed-form
  pseudoinverses in both regimes (`gedmDiagResidual L = 0` and `gedmDiagResidual L ≠ 0`) avoids
  non-orthogonal pseudoinverse conjugation.
-/

public section

open scoped BigOperators Finset InnerProductSpace Matrix

namespace Papers.arxiv_2103_03603

section PinvFormula

/-- The centered diagonal residual `(P - L L†) diag(L)` of a matrix `L`, which vanishes
if and only if `P diag(L)` lies in the column space of `L`. -/
noncomputable def gedmDiagResidual {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  centeringProj n *ᵥ L.diag - (L * L.pinv) *ᵥ L.diag

/-- Definitional unfolding of `gedmDiagResidual`. -/
theorem gedmDiagResidual_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    gedmDiagResidual L = centeringProj n *ᵥ L.diag - (L * L.pinv) *ᵥ L.diag := by rfl

private lemma IsGenLaplacian.isSymm_pinv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L.pinv.IsSymm :=
  L.pinv.isHermitian_iff_isSymm.mp (L.isHermitian_iff_isSymm.mpr hL.isSymm).pinv

private lemma IsGenLaplacian.posSemidef_pinv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L.pinv.PosSemidef := by
  have h1 : L.pinv = L.pinvᴴ * L * L.pinv := by
    have hs : L.pinvᴴ = L.pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hL.isSymm_pinv.eq
    rw [hs, Matrix.pinv_mul_self_mul_pinv]
  rw [h1]
  exact hL.posSemidef.conjTranspose_mul_mul_same L.pinv

private lemma IsGenLaplacian.mul_pinv_eq_pinv_mul {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L * L.pinv = L.pinv * L := by
  have h1 := ((L * L.pinv).isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_pinv L)).eq
  rw [Matrix.transpose_mul, hL.isSymm.eq, hL.isSymm_pinv.eq] at h1
  exact h1.symm

private lemma IsGenLaplacian.pinv_mulVec_onesVec {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L.pinv *ᵥ onesVec n = 0 := by
  calc L.pinv *ᵥ onesVec n
      = (L.pinv * L * L.pinv) *ᵥ onesVec n := by rw [Matrix.pinv_mul_self_mul_pinv]
    _ = (L.pinv * (L * L.pinv)) *ᵥ onesVec n := by rw [Matrix.mul_assoc]
    _ = (L.pinv * (L.pinv * L)) *ᵥ onesVec n := by rw [hL.mul_pinv_eq_pinv_mul]
    _ = ((L.pinv * L.pinv) * L) *ᵥ onesVec n := by rw [← Matrix.mul_assoc]
    _ = (L.pinv * L.pinv) *ᵥ (L *ᵥ onesVec n) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hL.mulVec_onesVec, Matrix.mulVec_zero]

private lemma IsGenLaplacian.vecMul_onesVec_pinv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : onesVec n ᵥ* L.pinv = 0 := by
  rw [← Matrix.mulVec_transpose, hL.isSymm_pinv.eq, hL.pinv_mulVec_onesVec]

private lemma IsGenLaplacian.mul_pinv_mulVec_onesVec {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : (L * L.pinv) *ᵥ onesVec n = 0 := by
  rw [← Matrix.mulVec_mulVec, hL.pinv_mulVec_onesVec, Matrix.mulVec_zero]

private lemma IsGenLaplacian.vecMul_onesVec_mul_pinv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : onesVec n ᵥ* (L * L.pinv) = 0 := by
  rw [← Matrix.vecMul_vecMul, hL.vecMul_onesVec, Matrix.zero_vecMul]

private lemma IsGenLaplacian.centeringProj_mul_pinv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : centeringProj n * L.pinv = L.pinv := by
  rw [centeringProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    allOnesMatrix_eq_vecMulVec_onesVec, Matrix.vecMulVec_mul, hL.vecMul_onesVec_pinv,
    Matrix.vecMulVec_zero, smul_zero, sub_zero]

private lemma IsGenLaplacian.pinv_mul_centeringProj {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L.pinv * centeringProj n = L.pinv := by
  rw [centeringProj_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    allOnesMatrix_eq_vecMulVec_onesVec, Matrix.mul_vecMulVec, hL.pinv_mulVec_onesVec,
    Matrix.zero_vecMulVec, smul_zero, sub_zero]

private lemma dotProduct_pinv_mulVec_nonneg {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ (L.pinv *ᵥ v) := by
  simpa [star_trivial] using hL.posSemidef_pinv.dotProduct_mulVec_nonneg v

private lemma dotProduct_sub_sq_nonneg {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) (x y : Fin n → ℝ) :
    (x ⬝ᵥ (L.pinv *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (L.pinv *ᵥ x)) * (y ⬝ᵥ (L.pinv *ᵥ y)) := by
  let a : ℝ := y ⬝ᵥ (L.pinv *ᵥ y)
  let b : ℝ := x ⬝ᵥ (L.pinv *ᵥ y)
  let c : ℝ := x ⬝ᵥ (L.pinv *ᵥ x)
  have ha : 0 ≤ a := dotProduct_pinv_mulVec_nonneg hL y
  have hxy : y ⬝ᵥ (L.pinv *ᵥ x) = b := by
    calc y ⬝ᵥ (L.pinv *ᵥ x)
        = (y ᵥ* L.pinv) ⬝ᵥ x := Matrix.dotProduct_mulVec y L.pinv x
      _ = (L.pinvᵀ *ᵥ y) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = (L.pinv *ᵥ y) ⬝ᵥ x := by rw [hL.isSymm_pinv.eq]
      _ = x ⬝ᵥ (L.pinv *ᵥ y) := dotProduct_comm _ _
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := fun t ↦ by
    have h0 := dotProduct_pinv_mulVec_nonneg hL (x + t • y)
    have hq : (x + t • y) ⬝ᵥ (L.pinv *ᵥ (x + t • y)) = a * t ^ 2 + 2 * b * t + c := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy]
      dsimp only [a, b, c]
      ring
    rwa [hq] at h0
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hb0 : b = 0 := by
      by_contra hne
      have h1 := hquad (-(c + 1) / (2 * b))
      have ha0' : a = 0 := ha0.symm
      rw [ha0', zero_mul, zero_add] at h1
      have hmul : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp
      rw [hmul] at h1
      linarith
    have ha0' : y ⬝ᵥ (L.pinv *ᵥ y) = 0 := ha0.symm
    have hb0' : x ⬝ᵥ (L.pinv *ᵥ y) = 0 := hb0
    rw [hb0', ha0', zero_pow two_ne_zero, mul_zero]
  · have h1 := hquad (-b / a)
    have hcalc : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp; ring
    rw [hcalc, div_nonneg_iff] at h1
    rcases h1 with ⟨hac, _⟩ | ⟨_, hneg⟩
    · linarith
    · linarith

/-- The centered diagonal residual `gedmDiagResidual L` lies in `onesOrthogonal n`. -/
theorem gedmDiagResidual_mem_onesOrthogonal {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : gedmDiagResidual L ∈ onesOrthogonal n := by
  rw [mem_onesOrthogonal_iff, gedmDiagResidual, dotProduct_sub, Matrix.dotProduct_mulVec,
    vecMul_onesVec_centeringProj, zero_dotProduct, Matrix.dotProduct_mulVec,
    hL.vecMul_onesVec_mul_pinv, zero_dotProduct, sub_zero]

private lemma IsGenLaplacian.mulVec_gedmDiagResidual {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L *ᵥ gedmDiagResidual L = 0 := by
  have hLP : L * centeringProj n = L := by
    rw [centeringProj_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      allOnesMatrix_eq_vecMulVec_onesVec, Matrix.mul_vecMulVec, hL.mulVec_onesVec,
      Matrix.zero_vecMulVec, smul_zero, sub_zero]
  rw [gedmDiagResidual, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLP,
    ← Matrix.mul_assoc L L L.pinv, Matrix.mul_assoc L L L.pinv, hL.mul_pinv_eq_pinv_mul,
    ← Matrix.mul_assoc L L.pinv L, Matrix.mul_pinv_mul_self, sub_self]

private lemma IsGenLaplacian.pinv_mulVec_gedmDiagResidual {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L.pinv *ᵥ gedmDiagResidual L = 0 := by
  calc L.pinv *ᵥ gedmDiagResidual L
      = (L.pinv * L * L.pinv) *ᵥ gedmDiagResidual L := by rw [Matrix.pinv_mul_self_mul_pinv]
    _ = (L.pinv * (L * L.pinv)) *ᵥ gedmDiagResidual L := by rw [Matrix.mul_assoc]
    _ = (L.pinv * (L.pinv * L)) *ᵥ gedmDiagResidual L := by rw [hL.mul_pinv_eq_pinv_mul]
    _ = ((L.pinv * L.pinv) * L) *ᵥ gedmDiagResidual L := by rw [← Matrix.mul_assoc]
    _ = (L.pinv * L.pinv) *ᵥ (L *ᵥ gedmDiagResidual L) := by rw [← Matrix.mulVec_mulVec]
    _ = 0 := by rw [hL.mulVec_gedmDiagResidual, Matrix.mulVec_zero]

private lemma IsGenLaplacian.vecMul_gedmDiagResidual_pinv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : gedmDiagResidual L ᵥ* L.pinv = 0 := by
  rw [← Matrix.mulVec_transpose, hL.isSymm_pinv.eq, hL.pinv_mulVec_gedmDiagResidual]

private lemma IsGenLaplacian.vecMul_gedmDiagResidual_mul_pinv {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    gedmDiagResidual L ᵥ* (L * L.pinv) = 0 := by
  calc gedmDiagResidual L ᵥ* (L * L.pinv)
      = (gedmDiagResidual L ᵥ* L) ᵥ* L.pinv := (Matrix.vecMul_vecMul _ _ _).symm
    _ = (Lᵀ *ᵥ gedmDiagResidual L) ᵥ* L.pinv := by rw [Matrix.mulVec_transpose]
    _ = (L *ᵥ gedmDiagResidual L) ᵥ* L.pinv := by rw [hL.isSymm.eq]
    _ = 0 := by rw [hL.mulVec_gedmDiagResidual, Matrix.zero_vecMul]

private lemma vecMulVec_add' {n : ℕ} (x y z : Fin n → ℝ) :
    Matrix.vecMulVec x (y + z) = Matrix.vecMulVec x y + Matrix.vecMulVec x z := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_add]

private lemma add_vecMulVec' {n : ℕ} (x y z : Fin n → ℝ) :
    Matrix.vecMulVec (x + y) z = Matrix.vecMulVec x z + Matrix.vecMulVec y z := by
  ext i j; simp [Matrix.vecMulVec_apply, add_mul]

private lemma vecMulVec_smul_right' {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    Matrix.vecMulVec x (c • y) = c • Matrix.vecMulVec x y := by
  ext i j; simp [Matrix.vecMulVec_apply]; ring

private lemma vecMulVec_smul_left' {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    Matrix.vecMulVec (c • x) y = c • Matrix.vecMulVec x y := by
  ext i j; simp [Matrix.vecMulVec_apply]; ring

private lemma diagonal_mul_vecMulVec' {n : ℕ} (d x y : Fin n → ℝ) :
    Matrix.diagonal d * Matrix.vecMulVec x y = Matrix.vecMulVec (d * x) y := by
  ext i j; simp [Matrix.vecMulVec_apply, Matrix.diagonal_mul]; ring

private lemma vecMulVec_mul_diagonal' {n : ℕ} (x y d : Fin n → ℝ) :
    Matrix.vecMulVec x y * Matrix.diagonal d = Matrix.vecMulVec x (y * d) := by
  ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_diagonal]; ring

private lemma diag_eq_add_gedmDiagResidual {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    L.diag = (L.trace / (n : ℝ)) • onesVec n + L *ᵥ (L.pinv *ᵥ L.diag) + gedmDiagResidual L := by
  have htr : onesVec n ⬝ᵥ L.diag = L.trace := by
    rw [onesVec_dotProduct]; rfl
  have hPdiag : centeringProj n *ᵥ L.diag = L.diag - (L.trace / (n : ℝ)) • onesVec n := by
    rw [centeringProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      allOnesMatrix_mulVec, htr, smul_smul, inv_mul_eq_div]
  rw [gedmDiagResidual, hPdiag, ← Matrix.mulVec_mulVec]
  abel

private lemma IsGenLaplacian.diag_dotProduct_gedmDiagResidual {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    L.diag ⬝ᵥ gedmDiagResidual L = gedmDiagResidual L ⬝ᵥ gedmDiagResidual L := by
  have horth1 : ((L.trace / (n : ℝ)) • onesVec n) ⬝ᵥ gedmDiagResidual L = 0 := by
    rw [smul_dotProduct, mem_onesOrthogonal_iff.mp (gedmDiagResidual_mem_onesOrthogonal hL),
      smul_zero]
  have horth2 : (L *ᵥ (L.pinv *ᵥ L.diag)) ⬝ᵥ gedmDiagResidual L = 0 := by
    calc (L *ᵥ (L.pinv *ᵥ L.diag)) ⬝ᵥ gedmDiagResidual L
        = gedmDiagResidual L ⬝ᵥ (L *ᵥ (L.pinv *ᵥ L.diag)) := dotProduct_comm _ _
      _ = (gedmDiagResidual L ᵥ* L) ⬝ᵥ (L.pinv *ᵥ L.diag) :=
          Matrix.dotProduct_mulVec _ _ _
      _ = (Lᵀ *ᵥ gedmDiagResidual L) ⬝ᵥ (L.pinv *ᵥ L.diag) := by rw [Matrix.mulVec_transpose]
      _ = 0 := by rw [hL.isSymm.eq, hL.mulVec_gedmDiagResidual, zero_dotProduct]
  rw [diag_eq_add_gedmDiagResidual L, add_dotProduct, add_dotProduct, horth1, horth2, zero_add,
    zero_add]

private lemma diag_dotProduct_onesVec {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    L.diag ⬝ᵥ onesVec n = L.trace := by
  rw [dotProduct_onesVec]; rfl

private lemma vecMul_onesVec_gedm {n : ℕ} {a b : ℝ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) :
    onesVec n ᵥ* gedm a b L =
      (a ^ 2 * L.trace) • onesVec n + (b ^ 2 * (n : ℝ)) • L.diag := by
  ext j
  simp only [Matrix.vecMul, dotProduct, gedm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.diag_apply]
  have hsplit : ∀ i : Fin n,
      onesVec n i * (a ^ 2 * L i i + b ^ 2 * L j j - 2 * a * b * L i j) =
      onesVec n i * (a ^ 2 * L i i) + onesVec n i * (b ^ 2 * L j j) -
        onesVec n i * (2 * a * b * L i j) := fun i ↦ by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, onesVec n i * (a ^ 2 * L i i)) = a ^ 2 * L.trace := by
    simp only [onesVec_apply, one_mul, ← Finset.mul_sum]; rfl
  have h2 : (∑ i : Fin n, onesVec n i * (b ^ 2 * L j j)) = b ^ 2 * (n : ℝ) * L j j := by
    simp [onesVec_apply, Finset.sum_const]; ring
  have h3 : (∑ i : Fin n, onesVec n i * (2 * a * b * L i j)) = 0 := by
    have hcol := congrFun hL.vecMul_onesVec j
    simp only [Matrix.vecMul, dotProduct, onesVec_apply, one_mul] at hcol
    simp only [onesVec_apply, one_mul, ← Finset.mul_sum, hcol, Pi.zero_apply, mul_zero]
  rw [h1, h2, h3, sub_zero, onesVec_apply, mul_one, mul_assoc]

private lemma IsGenLaplacian.gedm_mul_pinv {n : ℕ} {a b : ℝ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) :
    gedm a b L * L.pinv =
      b ^ 2 • Matrix.vecMulVec (onesVec n) (L.pinv *ᵥ L.diag) - (2 * a * b) • (L * L.pinv) := by
  have hdiag_u : L.diag ᵥ* L.pinv = L.pinv *ᵥ L.diag := by
    rw [← Matrix.mulVec_transpose, hL.isSymm_pinv.eq]
  rw [gedm_def, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, allOnesMatrix_eq_vecMulVec_onesVec,
    Matrix.vecMulVec_mul, hL.vecMul_onesVec_pinv, Matrix.vecMulVec_zero, Matrix.mul_zero,
    smul_zero, zero_add, ← Matrix.mul_assoc (Matrix.vecMulVec (onesVec n) (onesVec n)),
    vecMulVec_mul_diagonal',
    show onesVec n * L.diag = L.diag by ext i; simp [onesVec_apply],
    Matrix.vecMulVec_mul, hdiag_u]

private lemma IsGenLaplacian.pinv_mul_gedm {n : ℕ} {a b : ℝ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) :
    L.pinv * gedm a b L =
      a ^ 2 • Matrix.vecMulVec (L.pinv *ᵥ L.diag) (onesVec n) - (2 * a * b) • (L.pinv * L) := by
  rw [gedm_def, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, allOnesMatrix_eq_vecMulVec_onesVec,
    Matrix.mul_assoc L.pinv (Matrix.diagonal L.diag), diagonal_mul_vecMulVec',
    show L.diag * onesVec n = L.diag by ext i; simp [onesVec_apply],
    Matrix.mul_vecMulVec,
    Matrix.mul_assoc L.pinv (Matrix.vecMulVec (onesVec n) (onesVec n)) (Matrix.diagonal L.diag),
    vecMulVec_mul_diagonal',
    show onesVec n * L.diag = L.diag by ext i; simp [onesVec_apply],
    Matrix.mul_vecMulVec, hL.pinv_mulVec_onesVec, Matrix.zero_vecMulVec,
    smul_zero, add_zero]

private lemma IsGenLaplacian.gedm_mulVec_onesVec_of_eq_zero {n : ℕ} [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hw0 : gedmDiagResidual L = 0) :
    gedm a b L *ᵥ onesVec n =
      ((a ^ 2 + b ^ 2) * L.trace) • onesVec n +
        (a ^ 2 * (n : ℝ)) • (L *ᵥ (L.pinv *ᵥ L.diag)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiag : L.diag = (L.trace / (n : ℝ)) • onesVec n + L *ᵥ (L.pinv *ᵥ L.diag) := by
    have h := diag_eq_add_gedmDiagResidual L; rwa [hw0, add_zero] at h
  rw [gedm_mulVec, onesVec_dotProduct_onesVec, diag_dotProduct_onesVec L, hL.mulVec_onesVec,
    smul_zero, sub_zero]
  conv_lhs => rw [hdiag]
  rw [smul_add, smul_smul]
  have hc1 : a ^ 2 * (n : ℝ) * (L.trace / (n : ℝ)) + b ^ 2 * L.trace =
      (a ^ 2 + b ^ 2) * L.trace := by field_simp
  calc (a ^ 2 * (n : ℝ) * (L.trace / (n : ℝ))) • onesVec n +
        (a ^ 2 * (n : ℝ)) • (L *ᵥ (L.pinv *ᵥ L.diag)) +
        (b ^ 2 * L.trace) • onesVec n
      = (a ^ 2 * (n : ℝ) * (L.trace / (n : ℝ)) + b ^ 2 * L.trace) • onesVec n +
          (a ^ 2 * (n : ℝ)) • (L *ᵥ (L.pinv *ᵥ L.diag)) := by module
    _ = ((a ^ 2 + b ^ 2) * L.trace) • onesVec n +
          (a ^ 2 * (n : ℝ)) • (L *ᵥ (L.pinv *ᵥ L.diag)) := by rw [hc1]

private lemma IsGenLaplacian.gedm_mulVec_pinv_diag {n : ℕ} {a b : ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    gedm a b L *ᵥ (L.pinv *ᵥ L.diag) =
      (b ^ 2 * (L.diag ⬝ᵥ (L.pinv *ᵥ L.diag))) • onesVec n -
        (2 * a * b) • (L *ᵥ (L.pinv *ᵥ L.diag)) := by
  have h1u : onesVec n ⬝ᵥ (L.pinv *ᵥ L.diag) = 0 := by
    rw [Matrix.dotProduct_mulVec, hL.vecMul_onesVec_pinv, zero_dotProduct]
  rw [gedm_mulVec, h1u, mul_zero, zero_smul, zero_add]

private lemma IsGenLaplacian.gedm_mulVec_circCenter_eq_zero {n : ℕ} [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hw0 : gedmDiagResidual L = 0) :
    let u := L.pinv *ᵥ L.diag
    let α := ((a ^ 2 + b ^ 2) * L.trace / (n : ℝ) + (a * b / 2) * (L.diag ⬝ᵥ u))⁻¹
    let xL := ((n : ℝ)⁻¹ • onesVec n) + (a / (2 * b)) • u
    gedm a b L *ᵥ xL = α⁻¹ • onesVec n := by
  intro u α xL
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  change gedm a b L *ᵥ ((n : ℝ)⁻¹ • onesVec n + (a / (2 * b)) • u) = α⁻¹ • onesVec n
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hL.gedm_mulVec_onesVec_of_eq_zero ha hb hw0, hL.gedm_mulVec_pinv_diag, smul_add,
    smul_smul, smul_sub, smul_smul, smul_smul]
  have hc1 : (n : ℝ)⁻¹ * ((a ^ 2 + b ^ 2) * L.trace) +
      a / (2 * b) * (b ^ 2 * (L.diag ⬝ᵥ u)) = α⁻¹ := by
    dsimp [α]; rw [inv_inv]; field_simp
  have hc2 : (n : ℝ)⁻¹ * (a ^ 2 * (n : ℝ)) - a / (2 * b) * (2 * a * b) = 0 := by
    field_simp; ring
  calc ((n : ℝ)⁻¹ * ((a ^ 2 + b ^ 2) * L.trace)) • onesVec n +
        ((n : ℝ)⁻¹ * (a ^ 2 * (n : ℝ))) • (L *ᵥ u) +
        ((a / (2 * b) * (b ^ 2 * (L.diag ⬝ᵥ u))) • onesVec n -
        (a / (2 * b)) • (2 * a * b) • (L *ᵥ u))
      = ((n : ℝ)⁻¹ * ((a ^ 2 + b ^ 2) * L.trace) +
          a / (2 * b) * (b ^ 2 * (L.diag ⬝ᵥ u))) • onesVec n +
        ((n : ℝ)⁻¹ * (a ^ 2 * (n : ℝ)) - a / (2 * b) * (2 * a * b)) • (L *ᵥ u) := by module
    _ = α⁻¹ • onesVec n := by rw [hc1, hc2, zero_smul, add_zero]

/-- Exact closed-form Moore–Penrose pseudoinverse of `gedm a b L` in the circum-GEDM regime
`gedmDiagResidual L = 0`. -/
theorem pinv_gedm_eq_of_gedmDiagResidual_eq_zero {n : ℕ} [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hL0 : L ≠ 0) (hw0 : gedmDiagResidual L = 0) :
    let u := L.pinv *ᵥ L.diag
    let α := ((a ^ 2 + b ^ 2) * L.trace / (n : ℝ) + (a * b / 2) * (L.diag ⬝ᵥ u))⁻¹
    let xL := ((n : ℝ)⁻¹ • onesVec n) + (a / (2 * b)) • u
    let xR := ((n : ℝ)⁻¹ • onesVec n) + (b / (2 * a)) • u
    (gedm a b L).pinv = -((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL xR := by
  intro u α xL xR
  set D := gedm a b L
  set G := -((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL xR
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have htr : 0 < L.trace := hL.trace_pos_iff_ne_zero.mpr hL0
  have hu_dot : 0 ≤ L.diag ⬝ᵥ u := dotProduct_pinv_mulVec_nonneg hL L.diag
  have hα_pos : 0 < α := inv_pos.mpr (by positivity)
  have h1u : onesVec n ⬝ᵥ u = 0 := by
    rw [Matrix.dotProduct_mulVec, hL.vecMul_onesVec_pinv, zero_dotProduct]
  have hdiag : L.diag = (L.trace / (n : ℝ)) • onesVec n + L *ᵥ u := by
    have h := diag_eq_add_gedmDiagResidual L; rwa [hw0, add_zero] at h
  have hDxL : D *ᵥ xL = α⁻¹ • onesVec n := hL.gedm_mulVec_circCenter_eq_zero ha hb hw0
  have hDTxR : Dᵀ *ᵥ xR = α⁻¹ • onesVec n := by
    have h := hL.gedm_mulVec_circCenter_eq_zero hb ha hw0
    rw [show D = gedm a b L from rfl, gedm_transpose hL.isSymm]
    simpa [xR, u, α, inv_inv, add_comm, mul_comm] using h
  have hDG : D * G = (n : ℝ)⁻¹ • allOnesMatrix n + L * L.pinv := by
    change D * (-((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL xR) =
      (n : ℝ)⁻¹ • allOnesMatrix n + L * L.pinv
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_vecMulVec, hDxL,
      vecMulVec_smul_left', smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul, hL.gedm_mul_pinv,
      smul_sub, smul_smul, smul_smul]
    have hc1 : -((2 * a * b)⁻¹) * b ^ 2 = -(b / (2 * a)) := by field_simp
    have hc2 : -((2 * a * b)⁻¹) * (2 * a * b) = -1 := by field_simp
    rw [hc1, hc2, neg_smul, neg_smul, sub_neg_eq_add, one_smul,
      show xR = ((n : ℝ)⁻¹ • onesVec n) + (b / (2 * a)) • u from rfl, vecMulVec_add',
      vecMulVec_smul_right', vecMulVec_smul_right', allOnesMatrix_eq_vecMulVec_onesVec]
    abel
  have hGD : G * D = (n : ℝ)⁻¹ • allOnesMatrix n + L * L.pinv := by
    change (-((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL xR) * D =
      (n : ℝ)⁻¹ • allOnesMatrix n + L * L.pinv
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]
    have hxRD : xR ᵥ* D = α⁻¹ • onesVec n := by rw [← Matrix.mulVec_transpose, hDTxR]
    rw [hxRD, vecMulVec_smul_right', smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul,
      hL.pinv_mul_gedm, smul_sub, smul_smul, smul_smul, ← hL.mul_pinv_eq_pinv_mul]
    have hc1 : -((2 * a * b)⁻¹) * a ^ 2 = -(a / (2 * b)) := by field_simp
    have hc2 : -((2 * a * b)⁻¹) * (2 * a * b) = -1 := by field_simp
    rw [hc1, hc2, neg_smul, neg_smul, sub_neg_eq_add, one_smul,
      show xL = ((n : ℝ)⁻¹ • onesVec n) + (a / (2 * b)) • u from rfl, add_vecMulVec',
      vecMulVec_smul_left', vecMulVec_smul_left', allOnesMatrix_eq_vecMulVec_onesVec]
    abel
  have hDG_herm : (D * G).IsHermitian := by
    rw [hDG]
    have hJ : ((n : ℝ)⁻¹ • allOnesMatrix n).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_smul, (isSymm_allOnesMatrix n).eq]
    exact hJ.add (Matrix.isHermitian_mul_pinv L)
  have hGD_herm : (G * D).IsHermitian := by rw [hGD, ← hDG]; exact hDG_herm
  have hDGD : D * G * D = D := by
    rw [hDG, Matrix.add_mul, Matrix.smul_mul, allOnesMatrix_eq_vecMulVec_onesVec]
    have hLLpinvD : (L * L.pinv) * D =
        a ^ 2 • Matrix.vecMulVec (L *ᵥ u) (onesVec n) - (2 * a * b) • L := by
      rw [Matrix.mul_assoc L L.pinv D, hL.pinv_mul_gedm, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_vecMulVec, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
    rw [Matrix.vecMulVec_mul, vecMul_onesVec_gedm hL, vecMulVec_add', vecMulVec_smul_right',
      vecMulVec_smul_right', smul_add, smul_smul, smul_smul,
      show (n : ℝ)⁻¹ * (b ^ 2 * (n : ℝ)) = b ^ 2 by field_simp, hLLpinvD,
      show D = gedm a b L from rfl, gedm_def, allOnesMatrix_eq_vecMulVec_onesVec,
      diagonal_mul_vecMulVec', vecMulVec_mul_diagonal',
      show L.diag * onesVec n = L.diag by ext i; simp [onesVec_apply],
      show onesVec n * L.diag = L.diag by ext i; simp [onesVec_apply],
      hdiag, add_vecMulVec', vecMulVec_add', vecMulVec_smul_left', vecMulVec_smul_right',
      smul_add, smul_smul,
      show (n : ℝ)⁻¹ * (a ^ 2 * L.trace) = a ^ 2 * (L.trace / (n : ℝ)) by ring]
    module
  have hGDG : G * D * G = G := by
    rw [Matrix.mul_assoc, hDG, Matrix.mul_add, Matrix.mul_smul, allOnesMatrix_eq_vecMulVec_onesVec]
    have hxR1 : xR ⬝ᵥ onesVec n = 1 := by
      have hu1 : u ⬝ᵥ onesVec n = 0 := by rw [dotProduct_comm, h1u]
      rw [show xR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, add_dotProduct,
        smul_dotProduct, smul_dotProduct, onesVec_dotProduct_onesVec, hu1, smul_zero, add_zero,
        smul_eq_mul, inv_mul_cancel₀ hn0]
    have hG_vec1 : G *ᵥ onesVec n = α • xL := by
      change (-((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL xR) *ᵥ onesVec n = α • xL
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hL.pinv_mulVec_onesVec, smul_zero, zero_add,
        Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hxR1]
      simp
    have huLLpinv : u ᵥ* (L * L.pinv) = u := by
      rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, hL.isSymm_pinv.eq, hL.isSymm.eq,
        show u = L.pinv *ᵥ L.diag from rfl]
      conv_rhs => rw [← Matrix.pinv_mul_self_mul_pinv L]
      rw [Matrix.mulVec_mulVec]
    have hxR_LLpinv : xR ᵥ* (L * L.pinv) = (b / (2 * a)) • u := by
      rw [show xR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, Matrix.add_vecMul,
        Matrix.smul_vecMul, Matrix.smul_vecMul, hL.vecMul_onesVec_mul_pinv, smul_zero, zero_add,
        huLLpinv]
    have hG_LLpinv : G * (L * L.pinv) =
        -((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL ((b / (2 * a)) • u) := by
      change (-((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL xR) * (L * L.pinv) =
        -((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL ((b / (2 * a)) • u)
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc,
        hL.mul_pinv_eq_pinv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L.pinv L L.pinv,
        Matrix.pinv_mul_self_mul_pinv, Matrix.vecMulVec_mul, ← hL.mul_pinv_eq_pinv_mul,
        hxR_LLpinv]
    rw [Matrix.mul_vecMulVec, hG_vec1, vecMulVec_smul_left', hG_LLpinv,
      show G = -((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL xR from rfl,
      show xR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, vecMulVec_add',
      vecMulVec_smul_right', vecMulVec_smul_right', smul_add, smul_smul, smul_smul, smul_smul,
      show (n : ℝ)⁻¹ * α = α * (n : ℝ)⁻¹ by ring]
    abel
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨hDGD, hGDG, hDG_herm, hGD_herm⟩

/-- Orthogonal-projector formula `(gedm a b L) * (gedm a b L)† = n⁻¹ J + L L†` in the circum-GEDM
regime `gedmDiagResidual L = 0`. -/
theorem mul_pinv_gedm_of_gedmDiagResidual_eq_zero {n : ℕ} [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hL0 : L ≠ 0) (hw0 : gedmDiagResidual L = 0) :
    gedm a b L * (gedm a b L).pinv = (n : ℝ)⁻¹ • allOnesMatrix n + L * L.pinv := by
  have hp := pinv_gedm_eq_of_gedmDiagResidual_eq_zero ha hb hL hL0 hw0
  dsimp only at hp
  set u := L.pinv *ᵥ L.diag
  set α := ((a ^ 2 + b ^ 2) * L.trace / (n : ℝ) + (a * b / 2) * (L.diag ⬝ᵥ u))⁻¹
  set xL := ((n : ℝ)⁻¹ • onesVec n) + (a / (2 * b)) • u
  set xR := ((n : ℝ)⁻¹ • onesVec n) + (b / (2 * a)) • u
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have htr : 0 < L.trace := hL.trace_pos_iff_ne_zero.mpr hL0
  have hu_dot : 0 ≤ L.diag ⬝ᵥ u := dotProduct_pinv_mulVec_nonneg hL L.diag
  have hα_pos : 0 < α := inv_pos.mpr (by positivity)
  rw [hp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_vecMulVec,
    hL.gedm_mulVec_circCenter_eq_zero ha hb hw0, vecMulVec_smul_left', smul_smul,
    mul_inv_cancel₀ hα_pos.ne', one_smul, hL.gedm_mul_pinv, smul_sub, smul_smul, smul_smul]
  have hc1 : -((2 * a * b)⁻¹) * b ^ 2 = -(b / (2 * a)) := by field_simp
  have hc2 : -((2 * a * b)⁻¹) * (2 * a * b) = -1 := by field_simp
  rw [hc1, hc2, neg_smul, neg_smul, sub_neg_eq_add, one_smul,
    show xR = ((n : ℝ)⁻¹ • onesVec n) + (b / (2 * a)) • u from rfl, vecMulVec_add',
    vecMulVec_smul_right', vecMulVec_smul_right', allOnesMatrix_eq_vecMulVec_onesVec]
  abel

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i))

private lemma IsGenLaplacian.gedm_mulVec_nonCircCenter_eq {n : ℕ} [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hw0 : gedmDiagResidual L ≠ 0) :
    let u := L.pinv *ᵥ L.diag
    let w₀ := gedmDiagResidual L
    let β := w₀ ⬝ᵥ w₀
    let κL := -(b ^ 2 * β)⁻¹ * ((a ^ 2 + b ^ 2) * L.trace / (a ^ 2 * (n : ℝ)) +
      (b / (2 * a)) * (L.diag ⬝ᵥ u))
    let yL := (a ^ 2 * (n : ℝ))⁻¹ • onesVec n + (2 * a * b)⁻¹ • u + κL • w₀
    gedm a b L *ᵥ yL = w₀ := by
  intro u w₀ β κL yL
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hβ_pos : 0 < β := dotProduct_self_pos_of_ne_zero hw0
  have hβ0 : β ≠ 0 := hβ_pos.ne'
  have h1w : onesVec n ⬝ᵥ w₀ = 0 :=
    mem_onesOrthogonal_iff.mp (gedmDiagResidual_mem_onesOrthogonal hL)
  have hdiag_w : L.diag ⬝ᵥ w₀ = β := hL.diag_dotProduct_gedmDiagResidual
  have hdiag : L.diag = (L.trace / (n : ℝ)) • onesVec n + L *ᵥ u + w₀ :=
    diag_eq_add_gedmDiagResidual L
  have hD1 : gedm a b L *ᵥ onesVec n =
      ((a ^ 2 + b ^ 2) * L.trace) • onesVec n + (a ^ 2 * (n : ℝ)) • (L *ᵥ u) +
        (a ^ 2 * (n : ℝ)) • w₀ := by
    rw [gedm_mulVec, onesVec_dotProduct_onesVec, diag_dotProduct_onesVec L, hL.mulVec_onesVec,
      smul_zero, sub_zero]
    conv_lhs => rw [hdiag]
    rw [smul_add, smul_add, smul_smul]
    have hc1 : a ^ 2 * (n : ℝ) * (L.trace / (n : ℝ)) + b ^ 2 * L.trace =
        (a ^ 2 + b ^ 2) * L.trace := by field_simp
    calc (a ^ 2 * (n : ℝ) * (L.trace / (n : ℝ))) • onesVec n +
          (a ^ 2 * (n : ℝ)) • (L *ᵥ u) + (a ^ 2 * (n : ℝ)) • w₀ +
          (b ^ 2 * L.trace) • onesVec n
        = (a ^ 2 * (n : ℝ) * (L.trace / (n : ℝ)) + b ^ 2 * L.trace) • onesVec n +
            (a ^ 2 * (n : ℝ)) • (L *ᵥ u) + (a ^ 2 * (n : ℝ)) • w₀ := by module
      _ = ((a ^ 2 + b ^ 2) * L.trace) • onesVec n +
            (a ^ 2 * (n : ℝ)) • (L *ᵥ u) + (a ^ 2 * (n : ℝ)) • w₀ := by rw [hc1]
  have hDw : gedm a b L *ᵥ w₀ = (b ^ 2 * β) • onesVec n := by
    rw [gedm_mulVec, h1w, mul_zero, zero_smul, zero_add, hdiag_w, hL.mulVec_gedmDiagResidual,
      smul_zero, sub_zero]
  change gedm a b L *ᵥ ((a ^ 2 * (n : ℝ))⁻¹ • onesVec n + (2 * a * b)⁻¹ • u + κL • w₀) = w₀
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hD1, hL.gedm_mulVec_pinv_diag, hDw, smul_add, smul_add, smul_smul,
    smul_smul, smul_smul, smul_sub, smul_smul, smul_smul, smul_smul]
  have hc1 : (a ^ 2 * (n : ℝ))⁻¹ * ((a ^ 2 + b ^ 2) * L.trace) +
      (2 * a * b)⁻¹ * (b ^ 2 * (L.diag ⬝ᵥ u)) + κL * (b ^ 2 * β) = 0 := by
    dsimp [κL]; field_simp; ring
  have hc2 : (a ^ 2 * (n : ℝ))⁻¹ * (a ^ 2 * (n : ℝ)) - (2 * a * b)⁻¹ * (2 * a * b) = 0 := by
    field_simp; ring
  have hc3 : (a ^ 2 * (n : ℝ))⁻¹ * (a ^ 2 * (n : ℝ)) = 1 := by field_simp
  calc ((a ^ 2 * (n : ℝ))⁻¹ * ((a ^ 2 + b ^ 2) * L.trace)) • onesVec n +
        ((a ^ 2 * (n : ℝ))⁻¹ * (a ^ 2 * (n : ℝ))) • (L *ᵥ u) +
        ((a ^ 2 * (n : ℝ))⁻¹ * (a ^ 2 * (n : ℝ))) • w₀ +
        (((2 * a * b)⁻¹ * (b ^ 2 * (L.diag ⬝ᵥ u))) • onesVec n -
        ((2 * a * b)⁻¹ * (2 * a * b)) • (L *ᵥ u)) +
        (κL * (b ^ 2 * β)) • onesVec n
      = ((a ^ 2 * (n : ℝ))⁻¹ * ((a ^ 2 + b ^ 2) * L.trace) +
          (2 * a * b)⁻¹ * (b ^ 2 * (L.diag ⬝ᵥ u)) + κL * (b ^ 2 * β)) • onesVec n +
        ((a ^ 2 * (n : ℝ))⁻¹ * (a ^ 2 * (n : ℝ)) - (2 * a * b)⁻¹ * (2 * a * b)) • (L *ᵥ u) +
        ((a ^ 2 * (n : ℝ))⁻¹ * (a ^ 2 * (n : ℝ))) • w₀ := by module
    _ = w₀ := by rw [hc1, hc2, hc3, zero_smul, zero_smul, zero_add, zero_add, one_smul]

/-- Exact closed-form Moore–Penrose pseudoinverse of `gedm a b L` in the non-circum-GEDM regime
`gedmDiagResidual L ≠ 0`. -/
theorem pinv_gedm_eq_of_gedmDiagResidual_ne_zero {n : ℕ} [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hL0 : L ≠ 0) (hw0 : gedmDiagResidual L ≠ 0) :
    let u := L.pinv *ᵥ L.diag
    let w₀ := gedmDiagResidual L
    let β := w₀ ⬝ᵥ w₀
    let κL := -(b ^ 2 * β)⁻¹ * ((a ^ 2 + b ^ 2) * L.trace / (a ^ 2 * (n : ℝ)) +
      (b / (2 * a)) * (L.diag ⬝ᵥ u))
    let yL := (a ^ 2 * (n : ℝ))⁻¹ • onesVec n + (2 * a * b)⁻¹ • u + κL • w₀
    let zR := (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u
    (gedm a b L).pinv = -((2 * a * b)⁻¹) • L.pinv +
      (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ zR + β⁻¹ • Matrix.vecMulVec yL w₀ := by
  intro u w₀ β κL yL zR
  set D := gedm a b L
  set G := -((2 * a * b)⁻¹) • L.pinv +
    (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ zR + β⁻¹ • Matrix.vecMulVec yL w₀
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have htr : 0 < L.trace := hL.trace_pos_iff_ne_zero.mpr hL0
  have hβ_pos : 0 < β := dotProduct_self_pos_of_ne_zero hw0
  have hβ0 : β ≠ 0 := hβ_pos.ne'
  have h1u : onesVec n ⬝ᵥ u = 0 := by
    rw [Matrix.dotProduct_mulVec, hL.vecMul_onesVec_pinv, zero_dotProduct]
  have h1w : onesVec n ⬝ᵥ w₀ = 0 :=
    mem_onesOrthogonal_iff.mp (gedmDiagResidual_mem_onesOrthogonal hL)
  have hw1 : w₀ ⬝ᵥ onesVec n = 0 := by rw [dotProduct_comm, h1w]
  have huw : u ⬝ᵥ w₀ = 0 := by
    calc u ⬝ᵥ w₀ = w₀ ⬝ᵥ (L.pinv *ᵥ L.diag) := dotProduct_comm _ _
      _ = (w₀ ᵥ* L.pinv) ⬝ᵥ L.diag := Matrix.dotProduct_mulVec _ _ _
      _ = (L.pinvᵀ *ᵥ w₀) ⬝ᵥ L.diag := by rw [Matrix.mulVec_transpose]
      _ = 0 := by rw [hL.isSymm_pinv.eq, hL.pinv_mulVec_gedmDiagResidual, zero_dotProduct]
  have hdiag_w : L.diag ⬝ᵥ w₀ = β := hL.diag_dotProduct_gedmDiagResidual
  have hdiag : L.diag = (L.trace / (n : ℝ)) • onesVec n + L *ᵥ u + w₀ :=
    diag_eq_add_gedmDiagResidual L
  have hDw : D *ᵥ w₀ = (b ^ 2 * β) • onesVec n := by
    rw [show D = gedm a b L from rfl, gedm_mulVec, h1w, mul_zero, zero_smul, zero_add,
      hdiag_w, hL.mulVec_gedmDiagResidual, smul_zero, sub_zero]
  have hDyL : D *ᵥ yL = w₀ := hL.gedm_mulVec_nonCircCenter_eq ha hb hw0
  have hDG : D * G = (n : ℝ)⁻¹ • allOnesMatrix n + L * L.pinv + β⁻¹ • Matrix.vecMulVec w₀ w₀ := by
    change D * (-((2 * a * b)⁻¹) • L.pinv +
      (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ zR + β⁻¹ • Matrix.vecMulVec yL w₀) =
      (n : ℝ)⁻¹ • allOnesMatrix n + L * L.pinv + β⁻¹ • Matrix.vecMulVec w₀ w₀
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hDw, hDyL, vecMulVec_smul_left', smul_smul,
      inv_mul_cancel₀ (by positivity : b ^ 2 * β ≠ 0), one_smul, hL.gedm_mul_pinv, smul_sub,
      smul_smul, smul_smul]
    have hc1 : -((2 * a * b)⁻¹) * b ^ 2 = -(b / (2 * a)) := by field_simp
    have hc2 : -((2 * a * b)⁻¹) * (2 * a * b) = -1 := by field_simp
    rw [hc1, hc2, neg_smul, neg_smul, sub_neg_eq_add, one_smul,
      show zR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, vecMulVec_add',
      vecMulVec_smul_right', vecMulVec_smul_right', allOnesMatrix_eq_vecMulVec_onesVec]
    abel
  let κR := -(a ^ 2 * β)⁻¹ * ((a ^ 2 + b ^ 2) * L.trace / (b ^ 2 * (n : ℝ)) +
    (a / (2 * b)) * (L.diag ⬝ᵥ u))
  let yR := (b ^ 2 * (n : ℝ))⁻¹ • onesVec n + (2 * a * b)⁻¹ • u + κR • w₀
  let zL := (n : ℝ)⁻¹ • onesVec n + (a / (2 * b)) • u
  have hG_symm_form : G = -((2 * a * b)⁻¹) • L.pinv +
      (a ^ 2 * β)⁻¹ • Matrix.vecMulVec zL w₀ + β⁻¹ • Matrix.vecMulVec w₀ yR := by
    change -((2 * a * b)⁻¹) • L.pinv +
      (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ zR + β⁻¹ • Matrix.vecMulVec yL w₀ =
      -((2 * a * b)⁻¹) • L.pinv +
      (a ^ 2 * β)⁻¹ • Matrix.vecMulVec zL w₀ + β⁻¹ • Matrix.vecMulVec w₀ yR
    have hκ_eq : β⁻¹ * κL = β⁻¹ * κR := by
      dsimp [κL, κR]; field_simp
    have hwzR : (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ zR =
        ((b ^ 2 * β)⁻¹ * (n : ℝ)⁻¹) • Matrix.vecMulVec w₀ (onesVec n) +
        (2 * a * b * β)⁻¹ • Matrix.vecMulVec w₀ u := by
      rw [show zR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, vecMulVec_add',
        vecMulVec_smul_right', vecMulVec_smul_right', smul_add, smul_smul, smul_smul,
        show (b ^ 2 * β)⁻¹ * (b / (2 * a)) = (2 * a * b * β)⁻¹ by field_simp]
    have hyLw : β⁻¹ • Matrix.vecMulVec yL w₀ =
        (β⁻¹ * (a ^ 2 * (n : ℝ))⁻¹) • Matrix.vecMulVec (onesVec n) w₀ +
        (2 * a * b * β)⁻¹ • Matrix.vecMulVec u w₀ +
        (β⁻¹ * κL) • Matrix.vecMulVec w₀ w₀ := by
      rw [show yL = (a ^ 2 * (n : ℝ))⁻¹ • onesVec n + (2 * a * b)⁻¹ • u + κL • w₀ from rfl,
        add_vecMulVec', add_vecMulVec', vecMulVec_smul_left', vecMulVec_smul_left',
        vecMulVec_smul_left', smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        show β⁻¹ * (2 * a * b)⁻¹ = (2 * a * b * β)⁻¹ by ring]
    have hzLw : (a ^ 2 * β)⁻¹ • Matrix.vecMulVec zL w₀ =
        ((a ^ 2 * β)⁻¹ * (n : ℝ)⁻¹) • Matrix.vecMulVec (onesVec n) w₀ +
        (2 * a * b * β)⁻¹ • Matrix.vecMulVec u w₀ := by
      rw [show zL = (n : ℝ)⁻¹ • onesVec n + (a / (2 * b)) • u from rfl, add_vecMulVec',
        vecMulVec_smul_left', vecMulVec_smul_left', smul_add, smul_smul, smul_smul,
        show (a ^ 2 * β)⁻¹ * (a / (2 * b)) = (2 * a * b * β)⁻¹ by field_simp]
    have hwyR : β⁻¹ • Matrix.vecMulVec w₀ yR =
        (β⁻¹ * (b ^ 2 * (n : ℝ))⁻¹) • Matrix.vecMulVec w₀ (onesVec n) +
        (2 * a * b * β)⁻¹ • Matrix.vecMulVec w₀ u +
        (β⁻¹ * κR) • Matrix.vecMulVec w₀ w₀ := by
      rw [show yR = (b ^ 2 * (n : ℝ))⁻¹ • onesVec n + (2 * a * b)⁻¹ • u + κR • w₀ from rfl,
        vecMulVec_add', vecMulVec_add', vecMulVec_smul_right', vecMulVec_smul_right',
        vecMulVec_smul_right', smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        show β⁻¹ * (2 * a * b)⁻¹ = (2 * a * b * β)⁻¹ by ring]
    rw [hwzR, hyLw, hzLw, hwyR, hκ_eq,
      show (b ^ 2 * β)⁻¹ * (n : ℝ)⁻¹ = β⁻¹ * (b ^ 2 * (n : ℝ))⁻¹ by ring,
      show β⁻¹ * (a ^ 2 * (n : ℝ))⁻¹ = (a ^ 2 * β)⁻¹ * (n : ℝ)⁻¹ by ring]
    abel
  have hDTw : Dᵀ *ᵥ w₀ = (a ^ 2 * β) • onesVec n := by
    rw [show D = gedm a b L from rfl, gedm_transpose hL.isSymm, gedm_mulVec, h1w, mul_zero,
      zero_smul, zero_add, hdiag_w, hL.mulVec_gedmDiagResidual, smul_zero, sub_zero]
  have hDTyR : Dᵀ *ᵥ yR = w₀ := by
    have h := hL.gedm_mulVec_nonCircCenter_eq hb ha hw0
    change (gedm a b L)ᵀ *ᵥ _ = w₀
    rw [gedm_transpose hL.isSymm]
    simpa [yR, κR, u, w₀, β, inv_inv, add_comm, mul_comm, mul_left_comm] using h
  have hwD : w₀ ᵥ* D = (a ^ 2 * β) • onesVec n := by rw [← Matrix.mulVec_transpose, hDTw]
  have hyRD : yR ᵥ* D = w₀ := by rw [← Matrix.mulVec_transpose, hDTyR]
  have hGD : G * D = (n : ℝ)⁻¹ • allOnesMatrix n + L * L.pinv + β⁻¹ • Matrix.vecMulVec w₀ w₀ := by
    rw [hG_symm_form, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, hwD, hyRD,
      vecMulVec_smul_right', smul_smul, inv_mul_cancel₀ (by positivity : a ^ 2 * β ≠ 0),
      one_smul, hL.pinv_mul_gedm, smul_sub, smul_smul, smul_smul, ← hL.mul_pinv_eq_pinv_mul]
    have hc1 : -((2 * a * b)⁻¹) * a ^ 2 = -(a / (2 * b)) := by field_simp
    have hc2 : -((2 * a * b)⁻¹) * (2 * a * b) = -1 := by field_simp
    rw [hc1, hc2, neg_smul, neg_smul, sub_neg_eq_add, one_smul,
      show zL = (n : ℝ)⁻¹ • onesVec n + (a / (2 * b)) • u from rfl, add_vecMulVec',
      vecMulVec_smul_left', vecMulVec_smul_left', allOnesMatrix_eq_vecMulVec_onesVec]
    abel
  have hDG_herm : (D * G).IsHermitian := by
    rw [hDG]
    have hJ : ((n : ℝ)⁻¹ • allOnesMatrix n).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_smul, (isSymm_allOnesMatrix n).eq]
    have hW : (β⁻¹ • Matrix.vecMulVec w₀ w₀).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_smul, Matrix.transpose_vecMulVec]
    exact (hJ.add (Matrix.isHermitian_mul_pinv L)).add hW
  have hGD_herm : (G * D).IsHermitian := by rw [hGD, ← hDG]; exact hDG_herm
  have hDGD : D * G * D = D := by
    rw [hDG, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      allOnesMatrix_eq_vecMulVec_onesVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul,
      vecMul_onesVec_gedm hL, hwD, vecMulVec_add', vecMulVec_smul_right', vecMulVec_smul_right',
      vecMulVec_smul_right', smul_add, smul_smul, smul_smul, smul_smul,
      show (n : ℝ)⁻¹ * (b ^ 2 * (n : ℝ)) = b ^ 2 by field_simp,
      show β⁻¹ * (a ^ 2 * β) = a ^ 2 by field_simp]
    have hLLpinvD : (L * L.pinv) * D =
        a ^ 2 • Matrix.vecMulVec (L *ᵥ u) (onesVec n) - (2 * a * b) • L := by
      rw [Matrix.mul_assoc L L.pinv D, hL.pinv_mul_gedm, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_vecMulVec, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
    rw [hLLpinvD, show D = gedm a b L from rfl, gedm_def, allOnesMatrix_eq_vecMulVec_onesVec,
      diagonal_mul_vecMulVec', vecMulVec_mul_diagonal',
      show L.diag * onesVec n = L.diag by ext i; simp [onesVec_apply],
      show onesVec n * L.diag = L.diag by ext i; simp [onesVec_apply],
      hdiag, add_vecMulVec', add_vecMulVec', vecMulVec_add', vecMulVec_add',
      vecMulVec_smul_left', vecMulVec_smul_right', smul_add, smul_add, smul_smul,
      show (n : ℝ)⁻¹ * (a ^ 2 * L.trace) = a ^ 2 * (L.trace / (n : ℝ)) by ring]
    module
  have hGDG : G * D * G = G := by
    rw [Matrix.mul_assoc, hDG, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      allOnesMatrix_eq_vecMulVec_onesVec]
    have hzR1 : zR ⬝ᵥ onesVec n = 1 := by
      have hu1 : u ⬝ᵥ onesVec n = 0 := by rw [dotProduct_comm, h1u]
      rw [show zR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, add_dotProduct,
        smul_dotProduct, smul_dotProduct, onesVec_dotProduct_onesVec, hu1, smul_zero, add_zero,
        smul_eq_mul, inv_mul_cancel₀ hn0]
    have hG_vec1 : G *ᵥ onesVec n = (b ^ 2 * β)⁻¹ • w₀ := by
      change (-((2 * a * b)⁻¹) • L.pinv +
        (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ zR + β⁻¹ • Matrix.vecMulVec yL w₀) *ᵥ onesVec n =
        (b ^ 2 * β)⁻¹ • w₀
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, hL.pinv_mulVec_onesVec, smul_zero, zero_add,
        Matrix.vecMulVec_mulVec, hzR1, Matrix.vecMulVec_mulVec, hw1]
      simp
    have hG_vecw : G *ᵥ w₀ = yL := by
      change (-((2 * a * b)⁻¹) • L.pinv +
        (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ zR + β⁻¹ • Matrix.vecMulVec yL w₀) *ᵥ w₀ = yL
      have hzRw : zR ⬝ᵥ w₀ = 0 := by
        rw [show zR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, add_dotProduct,
          smul_dotProduct, smul_dotProduct, h1w, huw, smul_zero, smul_zero, add_zero]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, hL.pinv_mulVec_gedmDiagResidual, smul_zero, zero_add,
        Matrix.vecMulVec_mulVec, hzRw, Matrix.vecMulVec_mulVec, MulOpposite.op_zero, zero_smul,
        smul_zero, zero_add, op_smul_eq_smul, smul_smul]
      change (β⁻¹ * β) • yL = yL
      rw [inv_mul_cancel₀ hβ0, one_smul]
    have huLLpinv : u ᵥ* (L * L.pinv) = u := by
      rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, hL.isSymm_pinv.eq, hL.isSymm.eq,
        show u = L.pinv *ᵥ L.diag from rfl]
      conv_rhs => rw [← Matrix.pinv_mul_self_mul_pinv L]
      rw [Matrix.mulVec_mulVec]
    have hzR_LLpinv : zR ᵥ* (L * L.pinv) = (b / (2 * a)) • u := by
      rw [show zR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, Matrix.add_vecMul,
        Matrix.smul_vecMul, Matrix.smul_vecMul, hL.vecMul_onesVec_mul_pinv, smul_zero, zero_add,
        huLLpinv]
    have hG_LLpinv : G * (L * L.pinv) =
        -((2 * a * b)⁻¹) • L.pinv + (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ ((b / (2 * a)) • u) := by
      change (-((2 * a * b)⁻¹) • L.pinv +
        (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ zR + β⁻¹ • Matrix.vecMulVec yL w₀) * (L * L.pinv) =
        -((2 * a * b)⁻¹) • L.pinv + (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ ((b / (2 * a)) • u)
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        ← Matrix.mul_assoc, hL.mul_pinv_eq_pinv_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc L.pinv L L.pinv, Matrix.pinv_mul_self_mul_pinv,
        Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, ← hL.mul_pinv_eq_pinv_mul, hzR_LLpinv,
        hL.vecMul_gedmDiagResidual_mul_pinv, Matrix.vecMulVec_zero, smul_zero, add_zero]
    rw [Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hG_vec1, hG_vecw, vecMulVec_smul_left',
      hG_LLpinv,
      show G = -((2 * a * b)⁻¹) • L.pinv +
        (b ^ 2 * β)⁻¹ • Matrix.vecMulVec w₀ zR + β⁻¹ • Matrix.vecMulVec yL w₀ from rfl,
      show zR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, vecMulVec_add',
      vecMulVec_smul_right', vecMulVec_smul_right', smul_add, smul_smul, smul_smul, smul_smul,
      show (n : ℝ)⁻¹ * (b ^ 2 * β)⁻¹ = (b ^ 2 * β)⁻¹ * (n : ℝ)⁻¹ by ring]
    abel
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨hDGD, hGDG, hDG_herm, hGD_herm⟩

/-- Orthogonal-projector formula `(gedm a b L) * (gedm a b L)† = n⁻¹ J + L L† + β⁻¹ w₀ w₀ᵀ` in the
non-circum-GEDM regime `gedmDiagResidual L ≠ 0`. -/
theorem mul_pinv_gedm_of_gedmDiagResidual_ne_zero {n : ℕ} [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hL0 : L ≠ 0) (hw0 : gedmDiagResidual L ≠ 0) :
    let w₀ := gedmDiagResidual L
    gedm a b L * (gedm a b L).pinv =
      (n : ℝ)⁻¹ • allOnesMatrix n + L * L.pinv + (w₀ ⬝ᵥ w₀)⁻¹ • Matrix.vecMulVec w₀ w₀ := by
  intro w₀
  have hp := pinv_gedm_eq_of_gedmDiagResidual_ne_zero ha hb hL hL0 hw0
  dsimp only at hp
  set u := L.pinv *ᵥ L.diag
  set β := w₀ ⬝ᵥ w₀
  set κL := -(b ^ 2 * β)⁻¹ * ((a ^ 2 + b ^ 2) * L.trace / (a ^ 2 * (n : ℝ)) +
    (b / (2 * a)) * (L.diag ⬝ᵥ u))
  set yL := (a ^ 2 * (n : ℝ))⁻¹ • onesVec n + (2 * a * b)⁻¹ • u + κL • w₀
  set zR := (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have htr : 0 < L.trace := hL.trace_pos_iff_ne_zero.mpr hL0
  have hβ_pos : 0 < β := dotProduct_self_pos_of_ne_zero hw0
  have h1w : onesVec n ⬝ᵥ w₀ = 0 :=
    mem_onesOrthogonal_iff.mp (gedmDiagResidual_mem_onesOrthogonal hL)
  have hdiag_w : L.diag ⬝ᵥ w₀ = β := hL.diag_dotProduct_gedmDiagResidual
  have hDw : gedm a b L *ᵥ w₀ = (b ^ 2 * β) • onesVec n := by
    rw [gedm_mulVec, h1w, mul_zero, zero_smul, zero_add, hdiag_w, hL.mulVec_gedmDiagResidual,
      smul_zero, sub_zero]
  rw [hp, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hDw, hL.gedm_mulVec_nonCircCenter_eq ha hb hw0,
    vecMulVec_smul_left', smul_smul, inv_mul_cancel₀ (by positivity : b ^ 2 * β ≠ 0), one_smul,
    hL.gedm_mul_pinv, smul_sub, smul_smul, smul_smul]
  have hc1 : -((2 * a * b)⁻¹) * b ^ 2 = -(b / (2 * a)) := by field_simp
  have hc2 : -((2 * a * b)⁻¹) * (2 * a * b) = -1 := by field_simp
  rw [hc1, hc2, neg_smul, neg_smul, sub_neg_eq_add, one_smul,
    show zR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, vecMulVec_add',
    vecMulVec_smul_right', vecMulVec_smul_right', allOnesMatrix_eq_vecMulVec_onesVec]
  abel

end PinvFormula

end Papers.arxiv_2103_03603
