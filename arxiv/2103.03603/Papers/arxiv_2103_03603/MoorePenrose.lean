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

public import Papers.arxiv_2103_03603.PinvFormula

/-!
# Generalized Euclidean Distance Matrices: Section 2.4 Moore–Penrose Theorems

This module formalizes Section 2.4 (Moore–Penrose inverse of a generalized Euclidean distance
matrix) of R. Balaji, R. B. Bapat, and Shivani Goel, *Generalized Euclidean distance matrices*
(`arXiv:2103.03603v2`), under standard Lean axioms.

## Main declarations

* `IsGEDM.onesVec_dotProduct_gInv_onesVec_eq`: Theorem 2.11, showing `1ᵀ G 1 = 1ᵀ D† 1` for
  every generalized inner inverse `G` of a generalized Euclidean distance matrix `D`.
* `IsGEDM.onesVec_dotProduct_pinv_onesVec_nonneg`: Theorem 2.12 (`\label{1D1}`), showing
  `1ᵀ D† 1 ≥ 0`.
* `IsGEDM.isSymm_centeringProj_mul_pinv_mul_centeringProj`,
  `IsGEDM.posSemidef_neg_centeringProj_mul_pinv_mul_centeringProj`: Theorem 2.13 (`\label{pd+p}`),
  showing `P D† P` is symmetric and `-P D† P` is positive semidefinite.
* `IsGEDM.dotProduct_pinv_mulVec_nonpos_of_mem_onesOrthogonal`: Corollary 2.14, showing `D†` is
  negative semidefinite on `1^⊥`.
* `zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero`,
  `zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff`,
  `IsGEDM.zero_lt_onesVec_dotProduct_pinv_onesVec_iff`: Theorem 2.15 (`\label{eab}`), showing
  `1ᵀ D† 1 > 0` if and only if `1ᵀ E† 1 > 0` for `E = diag(L) J + J diag(L) - 2 L`.

## Source correspondence

* Section 2.4 Theorem 2.11:
  `IsGEDM.onesVec_dotProduct_gInv_onesVec_eq`.
* Section 2.4 Theorem 2.12 (`\label{1D1}`):
  `IsGEDM.onesVec_dotProduct_pinv_onesVec_nonneg`.
* Section 2.4 Theorem 2.13 (`\label{pd+p}`):
  `IsGEDM.isSymm_centeringProj_mul_pinv_mul_centeringProj`,
  `IsGEDM.posSemidef_neg_centeringProj_mul_pinv_mul_centeringProj`.
* Section 2.4 Corollary 2.14:
  `IsGEDM.dotProduct_pinv_mulVec_nonpos_of_mem_onesOrthogonal`.
* Section 2.4 Theorem 2.15 (`\label{eab}`):
  `zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff`,
  `IsGEDM.zero_lt_onesVec_dotProduct_pinv_onesVec_iff`.

## Formalization notes

* **Conjugation identities in the proofs of Theorem 2.12 (`\label{1D1}`) and Theorem 2.13
  (`\label{pd+p}`) (Section 2.4, `arXiv:2103.03603v2`)**:
  In Theorem 2.12, the proof equates `(W⁻¹ Uᵀ D U W)†` with `W⁻¹ Uᵀ D† U W` and writes
  `-e₁ᵀ W⁻¹ Uᵀ D† U W e₁ = -1ᵀ D† 1`. Because `W = Diag(b/a, 1, …, 1)` is non-orthogonal when
  `a ≠ b`, conjugation by `U W` generally does not commute with the Moore–Penrose pseudoinverse
  `(W⁻¹ Uᵀ D U W)† ≠ W⁻¹ Uᵀ D† U W`, and `U W e₁ = (b/a) n⁻¹/² 1` also carries the factor
  `(b/a) n⁻¹/²`. Similarly, in Theorem 2.13, the proof invokes `(W⁻¹ Uᵀ D U W)† = W⁻¹ Uᵀ D† U W`,
  states `1 ∈ range(D)` implies `e₁ ∈ range(W⁻¹ Uᵀ D† U W)`, and writes `D†` for `D` in
  `-e₁ᵀ W⁻¹ Uᵀ D† U W e₁`. Both Theorem 2.12 (`1ᵀ D† 1 ≥ 0`) and Theorem 2.13 (`-P D† P ≥ 0`)
  hold as stated and are proved in Lean from the closed-form pseudoinverses in `PinvFormula`.
-/

public section

open scoped BigOperators Finset InnerProductSpace Matrix

namespace Papers.arxiv_2103_03603

section Section24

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

private lemma IsGenLaplacian.pinv_mulVec_onesVec {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L.pinv *ᵥ onesVec n = 0 := by
  have hcomm : L * L.pinv = L.pinv * L := by
    have h1 := ((L * L.pinv).isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_pinv L)).eq
    rw [Matrix.transpose_mul, hL.isSymm.eq, hL.isSymm_pinv.eq] at h1
    exact h1.symm
  calc L.pinv *ᵥ onesVec n
      = (L.pinv * L * L.pinv) *ᵥ onesVec n := by rw [Matrix.pinv_mul_self_mul_pinv]
    _ = (L.pinv * (L * L.pinv)) *ᵥ onesVec n := by rw [Matrix.mul_assoc]
    _ = (L.pinv * (L.pinv * L)) *ᵥ onesVec n := by rw [hcomm]
    _ = ((L.pinv * L.pinv) * L) *ᵥ onesVec n := by rw [← Matrix.mul_assoc]
    _ = (L.pinv * L.pinv) *ᵥ (L *ᵥ onesVec n) := by rw [← Matrix.mulVec_mulVec]
    _ = 0 := by rw [hL.mulVec_onesVec, Matrix.mulVec_zero]

private lemma IsGenLaplacian.vecMul_onesVec_pinv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : onesVec n ᵥ* L.pinv = 0 := by
  rw [← Matrix.mulVec_transpose, hL.isSymm_pinv.eq, hL.pinv_mulVec_onesVec]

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
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL.isSymm_pinv.eq, dotProduct_comm]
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
      rw [← ha0, zero_mul, zero_add] at h1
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

/-- **Theorem 2.11**: for any nonzero generalized Euclidean distance matrix `D` (Section 2 standing
assumption) and any generalized inner inverse `G` (`D * G * D = D`), `1ᵀ G 1 = 1ᵀ D† 1`. -/
theorem IsGEDM.onesVec_dotProduct_gInv_onesVec_eq {n : ℕ} {D G : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) (hG : Matrix.IsInnerInverse D G) :
    onesVec n ⬝ᵥ (G *ᵥ onesVec n) = onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) := by
  obtain ⟨y, hy⟩ := hD.onesVec_mem_range_transpose hD0
  change Dᵀ *ᵥ y = onesVec n at hy
  have h1_pinvD : onesVec n ᵥ* (D.pinv * D) = onesVec n := by
    rw [← hy, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  calc onesVec n ⬝ᵥ (G *ᵥ onesVec n)
      = (onesVec n ᵥ* (D.pinv * D)) ⬝ᵥ (G *ᵥ ((D * D.pinv) *ᵥ onesVec n)) := by
          rw [h1_pinvD, hD.mul_pinv_mulVec_onesVec hD0]
    _ = ((onesVec n ᵥ* (D.pinv * D)) ᵥ* G) ⬝ᵥ ((D * D.pinv) *ᵥ onesVec n) := by
          rw [Matrix.dotProduct_mulVec]
    _ = (((onesVec n ᵥ* (D.pinv * D)) ᵥ* G) ᵥ* (D * D.pinv)) ⬝ᵥ onesVec n := by
          rw [Matrix.dotProduct_mulVec]
    _ = (onesVec n ᵥ* ((D.pinv * D) * G * (D * D.pinv))) ⬝ᵥ onesVec n := by
          rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
          simp only [Matrix.mul_assoc]
    _ = (onesVec n ᵥ* (D.pinv * (D * G * D) * D.pinv)) ⬝ᵥ onesVec n := by
          simp only [Matrix.mul_assoc]
    _ = (onesVec n ᵥ* (D.pinv * D * D.pinv)) ⬝ᵥ onesVec n := by
          rw [show D * G * D = D from hG]
    _ = (onesVec n ᵥ* D.pinv) ⬝ᵥ onesVec n := by
          rw [Matrix.pinv_mul_self_mul_pinv]
    _ = onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) := by
          rw [← Matrix.dotProduct_mulVec]

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i))

private lemma dotProduct_zR_onesVec {n : ℕ} {a b : ℝ} (hn0 : (n : ℝ) ≠ 0)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    (((n : ℝ)⁻¹ • onesVec n) + (b / (2 * a)) • (L.pinv *ᵥ L.diag)) ⬝ᵥ onesVec n = 1 := by
  have h1u : onesVec n ⬝ᵥ (L.pinv *ᵥ L.diag) = 0 := by
    rw [Matrix.dotProduct_mulVec, hL.vecMul_onesVec_pinv, zero_dotProduct]
  have hu1 : (L.pinv *ᵥ L.diag) ⬝ᵥ onesVec n = 0 := by rw [dotProduct_comm, h1u]
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, onesVec_dotProduct_onesVec, hu1,
    smul_zero, add_zero, smul_eq_mul, inv_mul_cancel₀ hn0]

private lemma onesVec_dotProduct_pinv_gedm_onesVec_of_ne_zero {n : ℕ} [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hL0 : L ≠ 0) (hw0 : gedmDiagResidual L ≠ 0) :
    onesVec n ⬝ᵥ ((gedm a b L).pinv *ᵥ onesVec n) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [pinv_gedm_eq_of_gedmDiagResidual_ne_zero ha hb hL hL0 hw0]
  set u := L.pinv *ᵥ L.diag
  set w₀ := gedmDiagResidual L
  set β := w₀ ⬝ᵥ w₀
  set κL := -(b ^ 2 * β)⁻¹ * ((a ^ 2 + b ^ 2) * L.trace / (a ^ 2 * (n : ℝ)) +
    (b / (2 * a)) * (L.diag ⬝ᵥ u))
  set yL := (a ^ 2 * (n : ℝ))⁻¹ • onesVec n + (2 * a * b)⁻¹ • u + κL • w₀
  set zR := (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u
  have h1w : onesVec n ⬝ᵥ w₀ = 0 :=
    mem_onesOrthogonal_iff.mp (gedmDiagResidual_mem_onesOrthogonal hL)
  have hw1 : w₀ ⬝ᵥ onesVec n = 0 := by rw [dotProduct_comm, h1w]
  have hzR1 : zR ⬝ᵥ onesVec n = 1 := dotProduct_zR_onesVec hn0 hL
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, hL.pinv_mulVec_onesVec, smul_zero, zero_add, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, hzR1, one_smul, Matrix.vecMulVec_mulVec, op_smul_eq_smul, hw1,
    zero_smul, smul_zero, add_zero, dotProduct_smul, h1w, smul_zero]

private lemma centeringProj_mul_pinv_gedm_mul_centeringProj_of_ne_zero {n : ℕ} [NeZero n]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hL0 : L ≠ 0) (hw0 : gedmDiagResidual L ≠ 0) :
    let u := L.pinv *ᵥ L.diag
    let w₀ := gedmDiagResidual L
    let β := w₀ ⬝ᵥ w₀
    let κL := -(b ^ 2 * β)⁻¹ * ((a ^ 2 + b ^ 2) * L.trace / (a ^ 2 * (n : ℝ)) +
      (b / (2 * a)) * (L.diag ⬝ᵥ u))
    centeringProj n * (gedm a b L).pinv * centeringProj n =
      -((2 * a * b)⁻¹) • L.pinv +
      (2 * a * b * β)⁻¹ • (Matrix.vecMulVec w₀ u + Matrix.vecMulVec u w₀) +
      (β⁻¹ * κL) • Matrix.vecMulVec w₀ w₀ := by
  intro u w₀ β κL
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have h1u : onesVec n ⬝ᵥ u = 0 := by
    rw [Matrix.dotProduct_mulVec, hL.vecMul_onesVec_pinv, zero_dotProduct]
  have hPu : centeringProj n *ᵥ u = u :=
    centeringProj_mulVec_eq_self_of_mem_onesOrthogonal (mem_onesOrthogonal_iff.mpr h1u)
  have huP : u ᵥ* centeringProj n = u := by
    rw [← Matrix.mulVec_transpose, transpose_centeringProj, hPu]
  have hPLP : centeringProj n * L.pinv * centeringProj n = L.pinv := by
    rw [hL.centeringProj_mul_pinv, hL.pinv_mul_centeringProj]
  have hPw : centeringProj n *ᵥ w₀ = w₀ :=
    centeringProj_mulVec_eq_self_of_mem_onesOrthogonal (gedmDiagResidual_mem_onesOrthogonal hL)
  have hwP : w₀ ᵥ* centeringProj n = w₀ := by
    rw [← Matrix.mulVec_transpose, transpose_centeringProj, hPw]
  rw [pinv_gedm_eq_of_gedmDiagResidual_ne_zero ha hb hL hL0 hw0]
  set yL := (a ^ 2 * (n : ℝ))⁻¹ • onesVec n + (2 * a * b)⁻¹ • u + κL • w₀
  set zR := (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u
  have hPyL : centeringProj n *ᵥ yL = (2 * a * b)⁻¹ • u + κL • w₀ := by
    rw [show yL = (a ^ 2 * (n : ℝ))⁻¹ • onesVec n + (2 * a * b)⁻¹ • u + κL • w₀ from rfl,
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, centeringProj_mulVec_onesVec, smul_zero, zero_add, hPu, hPw]
  have hzRP : zR ᵥ* centeringProj n = (b / (2 * a)) • u := by
    rw [show zR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, Matrix.add_vecMul,
      Matrix.smul_vecMul, Matrix.smul_vecMul, vecMul_onesVec_centeringProj, smul_zero,
      zero_add, huP]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    hPLP, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, hPw, hzRP, hPyL, hwP, vecMulVec_smul_right', add_vecMulVec',
    vecMulVec_smul_left', vecMulVec_smul_left', smul_add, smul_add, smul_smul, smul_smul,
    smul_smul,
    show (b ^ 2 * β)⁻¹ * (b / (2 * a)) = (2 * a * b * β)⁻¹ by field_simp,
    show β⁻¹ * (2 * a * b)⁻¹ = (2 * a * b * β)⁻¹ by ring]
  abel_nf
  rfl

private lemma gedm_zero_eq_zero {n : ℕ} (a b : ℝ) :
    gedm a b (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- **Theorem 2.12**: for any generalized Euclidean distance matrix `D`, `1ᵀ D† 1 ≥ 0`. -/
theorem IsGEDM.onesVec_dotProduct_pinv_onesVec_nonneg {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) : 0 ≤ onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) := by
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
  rcases eq_or_ne L 0 with rfl | hL0
  · simp [gedm_zero_eq_zero]
  · have hn2 : 2 ≤ n := (two_le_and_trace_pos_of_gedm_ne_zero ha hb hL
      ((gedm_eq_zero_iff ha hb hL).not.mpr hL0)).1
    have _ : NeZero n := ⟨by omega⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have htr : 0 < L.trace := hL.trace_pos_iff_ne_zero.mpr hL0
    by_cases hw0 : gedmDiagResidual L = 0
    · rw [pinv_gedm_eq_of_gedmDiagResidual_eq_zero ha hb hL hL0 hw0]
      set u := L.pinv *ᵥ L.diag
      set α := ((a ^ 2 + b ^ 2) * L.trace / (n : ℝ) + (a * b / 2) * (L.diag ⬝ᵥ u))⁻¹
      set xL := ((n : ℝ)⁻¹ • onesVec n) + (a / (2 * b)) • u
      set xR := ((n : ℝ)⁻¹ • onesVec n) + (b / (2 * a)) • u
      have hu_dot : 0 ≤ L.diag ⬝ᵥ u := dotProduct_pinv_mulVec_nonneg hL L.diag
      have hα_pos : 0 < α := inv_pos.mpr (by positivity)
      have hxR1 : xR ⬝ᵥ onesVec n = 1 := dotProduct_zR_onesVec hn0 hL
      have hxL1 : onesVec n ⬝ᵥ xL = 1 := by
        rw [dotProduct_comm]; exact dotProduct_zR_onesVec hn0 hL
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hL.pinv_mulVec_onesVec,
        smul_zero, zero_add, Matrix.vecMulVec_mulVec, op_smul_eq_smul, hxR1, one_smul,
        dotProduct_smul, hxL1, smul_eq_mul, mul_one]
      exact hα_pos.le
    · rw [onesVec_dotProduct_pinv_gedm_onesVec_of_ne_zero ha hb hL hL0 hw0]

/-- **Theorem 2.13 (symmetry)**: for any generalized Euclidean distance matrix `D`, the matrix
`P D† P` is symmetric. -/
theorem IsGEDM.isSymm_centeringProj_mul_pinv_mul_centeringProj {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) :
    (centeringProj n * D.pinv * centeringProj n).IsSymm := by
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
  rcases eq_or_ne L 0 with rfl | hL0
  · simp [gedm_zero_eq_zero]
  · have hn2 : 2 ≤ n := (two_le_and_trace_pos_of_gedm_ne_zero ha hb hL
      ((gedm_eq_zero_iff ha hb hL).not.mpr hL0)).1
    have _ : NeZero n := ⟨by omega⟩
    have h1u : onesVec n ⬝ᵥ (L.pinv *ᵥ L.diag) = 0 := by
      rw [Matrix.dotProduct_mulVec, hL.vecMul_onesVec_pinv, zero_dotProduct]
    have hu_mem : L.pinv *ᵥ L.diag ∈ onesOrthogonal n := mem_onesOrthogonal_iff.mpr h1u
    have hPu : centeringProj n *ᵥ (L.pinv *ᵥ L.diag) = L.pinv *ᵥ L.diag :=
      centeringProj_mulVec_eq_self_of_mem_onesOrthogonal hu_mem
    have huP : (L.pinv *ᵥ L.diag) ᵥ* centeringProj n = L.pinv *ᵥ L.diag := by
      rw [← Matrix.mulVec_transpose, transpose_centeringProj, hPu]
    have hPLP : centeringProj n * L.pinv * centeringProj n = L.pinv := by
      rw [hL.centeringProj_mul_pinv, hL.pinv_mul_centeringProj]
    by_cases hw0 : gedmDiagResidual L = 0
    · rw [pinv_gedm_eq_of_gedmDiagResidual_eq_zero ha hb hL hL0 hw0]
      set u := L.pinv *ᵥ L.diag
      set α := ((a ^ 2 + b ^ 2) * L.trace / (n : ℝ) + (a * b / 2) * (L.diag ⬝ᵥ u))⁻¹
      set xL := ((n : ℝ)⁻¹ • onesVec n) + (a / (2 * b)) • u
      set xR := ((n : ℝ)⁻¹ • onesVec n) + (b / (2 * a)) • u
      have hPxL : centeringProj n *ᵥ xL = (a / (2 * b)) • u := by
        rw [show xL = (n : ℝ)⁻¹ • onesVec n + (a / (2 * b)) • u from rfl, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, centeringProj_mulVec_onesVec, smul_zero,
          zero_add, hPu]
      have hxRP : xR ᵥ* centeringProj n = (b / (2 * a)) • u := by
        rw [show xR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, Matrix.add_vecMul,
          Matrix.smul_vecMul, Matrix.smul_vecMul, vecMul_onesVec_centeringProj, smul_zero,
          zero_add, huP]
      have hP_eq : centeringProj n * (-((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL xR) *
          centeringProj n = -((2 * a * b)⁻¹) • L.pinv + (α / 4) • Matrix.vecMulVec u u := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, hPLP, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hPxL, hxRP,
          vecMulVec_smul_left', vecMulVec_smul_right', smul_smul, smul_smul]
        have ha0 : a ≠ 0 := ha.ne'
        have hb0 : b ≠ 0 := hb.ne'
        have hc : α * (a / (2 * b)) * (b / (2 * a)) = α / 4 := by field_simp; ring
        rw [hc]
      rw [hP_eq, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        hL.isSymm_pinv.eq, Matrix.transpose_vecMulVec]
    · rw [centeringProj_mul_pinv_gedm_mul_centeringProj_of_ne_zero ha hb hL hL0 hw0]
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_add, hL.isSymm_pinv.eq,
        Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec,
        add_comm (Matrix.vecMulVec _ (L.pinv *ᵥ L.diag))]

/-- **Theorem 2.13**: for any generalized Euclidean distance matrix `D`, the matrix `-P D† P` is
positive semidefinite. -/
theorem IsGEDM.posSemidef_neg_centeringProj_mul_pinv_mul_centeringProj {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) :
    (-(centeringProj n * D.pinv * centeringProj n)).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · simpa using hD.isSymm_centeringProj_mul_pinv_mul_centeringProj.neg
  · simp only [star_trivial]
    obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
    rcases eq_or_ne L 0 with rfl | hL0
    · simp [gedm_zero_eq_zero]
    · have hn2 : 2 ≤ n := (two_le_and_trace_pos_of_gedm_ne_zero ha hb hL
        ((gedm_eq_zero_iff ha hb hL).not.mpr hL0)).1
      have _ : NeZero n := ⟨by omega⟩
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have htr : 0 < L.trace := hL.trace_pos_iff_ne_zero.mpr hL0
      have ha0 : a ≠ 0 := ha.ne'
      have hb0 : b ≠ 0 := hb.ne'
      set u := L.pinv *ᵥ L.diag
      have h1u : onesVec n ⬝ᵥ u = 0 := by
        rw [Matrix.dotProduct_mulVec, hL.vecMul_onesVec_pinv, zero_dotProduct]
      have hu_mem : u ∈ onesOrthogonal n := mem_onesOrthogonal_iff.mpr h1u
      have hPu : centeringProj n *ᵥ u = u :=
        centeringProj_mulVec_eq_self_of_mem_onesOrthogonal hu_mem
      have huP : u ᵥ* centeringProj n = u := by
        rw [← Matrix.mulVec_transpose, transpose_centeringProj, hPu]
      have hPLP : centeringProj n * L.pinv * centeringProj n = L.pinv := by
        rw [hL.centeringProj_mul_pinv, hL.pinv_mul_centeringProj]
      have hcs : (u ⬝ᵥ v) ^ 2 ≤ (L.diag ⬝ᵥ u) * (v ⬝ᵥ (L.pinv *ᵥ v)) := by
        have h1 := dotProduct_sub_sq_nonneg hL L.diag v
        have h2 : L.diag ⬝ᵥ (L.pinv *ᵥ v) = u ⬝ᵥ v := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL.isSymm_pinv.eq]
        rwa [h2] at h1
      have hvLv : 0 ≤ v ⬝ᵥ (L.pinv *ᵥ v) := dotProduct_pinv_mulVec_nonneg hL v
      have hdu : 0 ≤ L.diag ⬝ᵥ u := dotProduct_pinv_mulVec_nonneg hL L.diag
      by_cases hw0 : gedmDiagResidual L = 0
      · rw [pinv_gedm_eq_of_gedmDiagResidual_eq_zero ha hb hL hL0 hw0]
        set α := ((a ^ 2 + b ^ 2) * L.trace / (n : ℝ) + (a * b / 2) * (L.diag ⬝ᵥ u))⁻¹
        set xL := ((n : ℝ)⁻¹ • onesVec n) + (a / (2 * b)) • u
        set xR := ((n : ℝ)⁻¹ • onesVec n) + (b / (2 * a)) • u
        have hα_pos : 0 < α := inv_pos.mpr (by positivity)
        have hPxL : centeringProj n *ᵥ xL = (a / (2 * b)) • u := by
          rw [show xL = (n : ℝ)⁻¹ • onesVec n + (a / (2 * b)) • u from rfl, Matrix.mulVec_add,
            Matrix.mulVec_smul, Matrix.mulVec_smul, centeringProj_mulVec_onesVec, smul_zero,
            zero_add, hPu]
        have hxRP : xR ᵥ* centeringProj n = (b / (2 * a)) • u := by
          rw [show xR = (n : ℝ)⁻¹ • onesVec n + (b / (2 * a)) • u from rfl, Matrix.add_vecMul,
            Matrix.smul_vecMul, Matrix.smul_vecMul, vecMul_onesVec_centeringProj, smul_zero,
            zero_add, huP]
        have hP_eq : centeringProj n * (-((2 * a * b)⁻¹) • L.pinv + α • Matrix.vecMulVec xL xR) *
            centeringProj n = -((2 * a * b)⁻¹) • L.pinv + (α / 4) • Matrix.vecMulVec u u := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, hPLP, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hPxL, hxRP,
            vecMulVec_smul_left', vecMulVec_smul_right', smul_smul, smul_smul,
            show α * (a / (2 * b)) * (b / (2 * a)) = α / 4 by field_simp; ring]
        rw [hP_eq, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm v u, ← sq]
        have hbound : (α / 4) * (u ⬝ᵥ v) ^ 2 ≤ (2 * a * b)⁻¹ * (v ⬝ᵥ (L.pinv *ᵥ v)) := by
          have hstep1 : (α / 4) * (u ⬝ᵥ v) ^ 2 ≤
              (α / 4) * ((L.diag ⬝ᵥ u) * (v ⬝ᵥ (L.pinv *ᵥ v))) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
          have hstep2 : (α / 4) * (L.diag ⬝ᵥ u) ≤ (2 * a * b)⁻¹ := by
            rcases eq_or_lt_of_le hdu with hdu0 | hdu_pos
            · rw [← hdu0, mul_zero]; positivity
            · have hden : (a * b / 2) * (L.diag ⬝ᵥ u) ≤ α⁻¹ := by
                dsimp [α]; rw [inv_inv]
                have h1 : 0 ≤ (a ^ 2 + b ^ 2) * L.trace / (n : ℝ) := by positivity
                linarith
              have hmul := mul_le_mul_of_nonneg_left hden hα_pos.le
              rw [mul_inv_cancel₀ hα_pos.ne'] at hmul
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4)]
              have h1 : α * (L.diag ⬝ᵥ u) * (a * b) ≤ 2 := by linarith
              have h2 : (2 * a * b)⁻¹ * 4 * (a * b) = 2 := by field_simp; ring
              nlinarith [mul_pos ha hb]
          calc (α / 4) * (u ⬝ᵥ v) ^ 2
              ≤ ((α / 4) * (L.diag ⬝ᵥ u)) * (v ⬝ᵥ (L.pinv *ᵥ v)) := by linarith
            _ ≤ (2 * a * b)⁻¹ * (v ⬝ᵥ (L.pinv *ᵥ v)) :=
                mul_le_mul_of_nonneg_right hstep2 hvLv
        linarith
      · rw [centeringProj_mul_pinv_gedm_mul_centeringProj_of_ne_zero ha hb hL hL0 hw0]
        set w₀ := gedmDiagResidual L
        set β := w₀ ⬝ᵥ w₀
        set κL := -(b ^ 2 * β)⁻¹ * ((a ^ 2 + b ^ 2) * L.trace / (a ^ 2 * (n : ℝ)) +
          (b / (2 * a)) * (L.diag ⬝ᵥ u))
        have hβ_pos : 0 < β := dotProduct_self_pos_of_ne_zero hw0
        rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, Matrix.add_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
          Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
          Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add, dotProduct_add,
          dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_add, dotProduct_smul,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul]
        have hneg_κL : (2 * a * b)⁻¹ * ((L.diag ⬝ᵥ u) / β ^ 2) ≤ -(β⁻¹ * κL) := by
          have hident : -(β⁻¹ * κL) =
              (a ^ 2 + b ^ 2) * L.trace / (a ^ 2 * b ^ 2 * (n : ℝ) * β ^ 2) +
                (2 * a * b)⁻¹ * ((L.diag ⬝ᵥ u) / β ^ 2) := by
            dsimp [κL]; field_simp
          rw [hident]
          have hpos_term : 0 ≤ (a ^ 2 + b ^ 2) * L.trace / (a ^ 2 * b ^ 2 * (n : ℝ) * β ^ 2) := by
            positivity
          linarith
        have hsq : 0 ≤ (2 * a * b)⁻¹ * (v ⬝ᵥ (L.pinv *ᵥ v)) -
            2 * (2 * a * b * β)⁻¹ * ((w₀ ⬝ᵥ v) * (u ⬝ᵥ v)) +
            (2 * a * b)⁻¹ * ((L.diag ⬝ᵥ u) / β ^ 2) * (w₀ ⬝ᵥ v) ^ 2 := by
          have hpos2ab : 0 < 2 * a * b := by positivity
          have hrew : (2 * a * b)⁻¹ * (v ⬝ᵥ (L.pinv *ᵥ v)) -
              2 * (2 * a * b * β)⁻¹ * ((w₀ ⬝ᵥ v) * (u ⬝ᵥ v)) +
              (2 * a * b)⁻¹ * ((L.diag ⬝ᵥ u) / β ^ 2) * (w₀ ⬝ᵥ v) ^ 2 =
              (2 * a * b)⁻¹ * ((v ⬝ᵥ (L.pinv *ᵥ v)) - 2 * ((w₀ ⬝ᵥ v) / β) * (u ⬝ᵥ v) +
                (L.diag ⬝ᵥ u) * ((w₀ ⬝ᵥ v) / β) ^ 2) := by field_simp
          rw [hrew]
          refine mul_nonneg (by positivity) ?_
          have hcs2 : (2 * ((w₀ ⬝ᵥ v) / β) * (u ⬝ᵥ v)) ^ 2 ≤
              ((v ⬝ᵥ (L.pinv *ᵥ v)) + (L.diag ⬝ᵥ u) * ((w₀ ⬝ᵥ v) / β) ^ 2) ^ 2 := by
            have hamgm : 0 ≤ ((v ⬝ᵥ (L.pinv *ᵥ v)) - (L.diag ⬝ᵥ u) * ((w₀ ⬝ᵥ v) / β) ^ 2) ^ 2 :=
              sq_nonneg _
            have hprod : 4 * (((w₀ ⬝ᵥ v) / β) ^ 2 * (u ⬝ᵥ v) ^ 2) ≤
                4 * ((v ⬝ᵥ (L.pinv *ᵥ v)) * ((L.diag ⬝ᵥ u) * ((w₀ ⬝ᵥ v) / β) ^ 2)) := by
              have h := mul_le_mul_of_nonneg_left hcs (sq_nonneg ((w₀ ⬝ᵥ v) / β))
              linarith
            nlinarith
          have hrhs_nn : 0 ≤ (v ⬝ᵥ (L.pinv *ᵥ v)) + (L.diag ⬝ᵥ u) * ((w₀ ⬝ᵥ v) / β) ^ 2 := by
            positivity
          have hAB := (abs_le_of_sq_le_sq' hcs2 hrhs_nn).2
          linarith
        have hterm_le : (2 * a * b)⁻¹ * ((L.diag ⬝ᵥ u) / β ^ 2) * (w₀ ⬝ᵥ v) ^ 2 ≤
            -(β⁻¹ * κL) * (w₀ ⬝ᵥ v) ^ 2 :=
          mul_le_mul_of_nonneg_right hneg_κL (sq_nonneg _)
        have hcomm : u ⬝ᵥ v * (v ⬝ᵥ w₀) + w₀ ⬝ᵥ v * (v ⬝ᵥ u) = 2 * ((w₀ ⬝ᵥ v) * (u ⬝ᵥ v)) := by
          rw [dotProduct_comm v u, dotProduct_comm v w₀]; ring
        have hwsq : w₀ ⬝ᵥ v * (v ⬝ᵥ w₀) = (w₀ ⬝ᵥ v) ^ 2 := by
          rw [dotProduct_comm v w₀, ← sq]
        rw [hcomm, hwsq]
        linarith

/-- **Corollary 2.14**: for any generalized Euclidean distance matrix `D`, `D†` is negative
semidefinite on `1^⊥`, i.e. `xᵀ D† x ≤ 0` for all `x ∈ onesOrthogonal n`. -/
theorem IsGEDM.dotProduct_pinv_mulVec_nonpos_of_mem_onesOrthogonal {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) {x : Fin n → ℝ}
    (hx : x ∈ onesOrthogonal n) : x ⬝ᵥ (D.pinv *ᵥ x) ≤ 0 := by
  have hP := Matrix.posSemidef_iff_dotProduct_mulVec.mp
    hD.posSemidef_neg_centeringProj_mul_pinv_mul_centeringProj
  have hxP : x ᵥ* centeringProj n = x := by
    rw [← Matrix.mulVec_transpose, transpose_centeringProj,
      centeringProj_mulVec_eq_self_of_mem_onesOrthogonal hx]
  have h0 : 0 ≤ x ⬝ᵥ ((-(centeringProj n * D.pinv * centeringProj n)) *ᵥ x) := by
    simpa [star_trivial] using hP.2 x
  rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
    centeringProj_mulVec_eq_self_of_mem_onesOrthogonal hx, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hxP] at h0
  linarith

/-- Characterization of `0 < 1ᵀ (gedm a b L)† 1` by vanishing of the centered diagonal residual
`gedmDiagResidual L = 0`. -/
theorem zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero {n : ℕ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hL0 : L ≠ 0) :
    0 < onesVec n ⬝ᵥ ((gedm a b L).pinv *ᵥ onesVec n) ↔ gedmDiagResidual L = 0 := by
  have hn2 : 2 ≤ n := (two_le_and_trace_pos_of_gedm_ne_zero ha hb hL
    ((gedm_eq_zero_iff ha hb hL).not.mpr hL0)).1
  have _ : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have htr : 0 < L.trace := hL.trace_pos_iff_ne_zero.mpr hL0
  constructor
  · intro hpos
    by_contra hw0
    rw [onesVec_dotProduct_pinv_gedm_onesVec_of_ne_zero ha hb hL hL0 hw0] at hpos
    exact lt_irrefl 0 hpos
  · intro hw0
    rw [pinv_gedm_eq_of_gedmDiagResidual_eq_zero ha hb hL hL0 hw0]
    set u := L.pinv *ᵥ L.diag
    set α := ((a ^ 2 + b ^ 2) * L.trace / (n : ℝ) + (a * b / 2) * (L.diag ⬝ᵥ u))⁻¹
    set xL := ((n : ℝ)⁻¹ • onesVec n) + (a / (2 * b)) • u
    set xR := ((n : ℝ)⁻¹ • onesVec n) + (b / (2 * a)) • u
    have hu_dot : 0 ≤ L.diag ⬝ᵥ u := dotProduct_pinv_mulVec_nonneg hL L.diag
    have hα_pos : 0 < α := inv_pos.mpr (by positivity)
    have hxR1 : xR ⬝ᵥ onesVec n = 1 := dotProduct_zR_onesVec hn0 hL
    have hxL1 : onesVec n ⬝ᵥ xL = 1 := by
      rw [dotProduct_comm]; exact dotProduct_zR_onesVec hn0 hL
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hL.pinv_mulVec_onesVec,
      smul_zero, zero_add, Matrix.vecMulVec_mulVec, op_smul_eq_smul, hxR1, one_smul,
      dotProduct_smul, hxL1, smul_eq_mul, mul_one]
    exact hα_pos

/-- **Theorem 2.15 (parameterized form)**: for `a, b > 0` and a nonzero generalized Laplacian `L`,
`1ᵀ (gedm a b L)† 1 > 0` if and only if `1ᵀ (gedm 1 1 L)† 1 > 0`. -/
theorem zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hL0 : L ≠ 0) :
    0 < onesVec n ⬝ᵥ ((gedm a b L).pinv *ᵥ onesVec n) ↔
      0 < onesVec n ⬝ᵥ ((gedm 1 1 L).pinv *ᵥ onesVec n) := by
  rw [zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero ha hb hL hL0,
    zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff_gedmDiagResidual_eq_zero zero_lt_one
      zero_lt_one hL hL0]

/-- **Theorem 2.15**: if `D = gedm a b L` (`a, b > 0`, `L` a generalized Laplacian) and
`E = diag(L) J + J diag(L) - 2 L`, then `1ᵀ D† 1 > 0` if and only if `1ᵀ E† 1 > 0`. -/
theorem IsGEDM.zero_lt_onesVec_dotProduct_pinv_onesVec_iff {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    0 < onesVec n ⬝ᵥ ((gedm a b L).pinv *ᵥ onesVec n) ↔
      0 < onesVec n ⬝ᵥ
        ((Matrix.diagonal L.diag * allOnesMatrix n + allOnesMatrix n * Matrix.diagonal L.diag -
          (2 : ℝ) • L).pinv *ᵥ onesVec n) := by
  rw [← gedm_one_one_eq L]
  rcases eq_or_ne L 0 with rfl | hL0
  · have h0 : gedm a b (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by ext i j; simp
    have h1 : gedm 1 1 (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by ext i j; simp
    rw [h0, h1]
  · exact zero_lt_onesVec_dotProduct_pinv_gedm_onesVec_iff ha hb hL hL0

end Section24

end Papers.arxiv_2103_03603
