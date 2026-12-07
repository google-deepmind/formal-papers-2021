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

public import Papers.arxiv_2103_07146.Basic

/-!
# Descriptor Transfer Functions, Bitangential Interpolation, and SVD Reduction
(`arXiv:2103.07146v1`)

Rational descriptor-form transfer functions, exact bitangential interpolation, Petrov–Galerkin
model reduction, and truncated-SVD pencil projection for Section 2 (Eqs. (29)–(30),
lines 335–355) of Palitta and Lefteriu (*An efficient,
memory-saving approach for the Loewner framework*, `arXiv:2103.07146v1`,
`main.tex`) over standard Lean axioms:

1. **Full Loewner descriptor transfer function**: zero-input/zero-output identities and bridge
   to `Matrix.pencilTransfer` (`loewnerTransfer_eq_pencilTransfer`).
2. **Exact bitangential interpolation**: resolvent evaluation at sample points
   (`\lambda_k`, `\mu_h`) and exact right/left tangential interpolation
   (`loewnerTransfer_mulVec_col`, `row_vecMul_loewnerTransfer`).
3. **Petrov–Galerkin reduced-order transfer function and SVD projection**: tangential-interpolation
   inheritance (`reducedLoewnerTransfer_mulVec_eq`, `vecMul_reducedLoewnerTransfer_eq`,
   `reducedLoewnerTransfer_mulVec_col`, `row_vecMul_reducedLoewnerTransfer`) and exact recovery and
   invertibility of the SVD-projected pencil (`projected_pencil_eq_of_svd`,
   `projected_pencil_eq_of_truncated_svd`, `isUnit_projected_pencil_of_svd`,
   Eqs. (29)–(30)).
4. **Non-vacuity witnesses**: a concrete `2 × 2` rational SISO bitangential realization witness
   (`siso_fin_two_bitangential_interp_rat`) and a `4 × 4` complex-conjugate frequency partition
   witness (`conj_partition_fin_four_witness`).
-/

public section

namespace Papers.arxiv_2103_07146

open scoped Matrix

/-! ### 1. Full Descriptor Transfer Function -/

section FullTransfer

variable {ι κ_p κ_q K : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Zero input matrix `V = 0` yields zero transfer function
`loewnerTransfer L_mat S_mat 0 W s = 0`. -/
@[simp, grind =] theorem loewnerTransfer_zero_V (L_mat S_mat : Matrix ι ι K)
    (W : Matrix κ_p ι K) (s : K) :
    loewnerTransfer L_mat S_mat (0 : Matrix ι κ_q K) W s = 0 := by simp [loewnerTransfer_def]

/-- Zero output matrix `W = 0` yields zero transfer function
`loewnerTransfer L_mat S_mat V 0 s = 0`. -/
@[simp, grind =] theorem loewnerTransfer_zero_W (L_mat S_mat : Matrix ι ι K)
    (V : Matrix ι κ_q K) (s : K) :
    loewnerTransfer L_mat S_mat V (0 : Matrix κ_p ι K) s = 0 := by simp [loewnerTransfer_def]

/-- Bridge from `loewnerTransfer` to `Matrix.pencilTransfer`:
`loewnerTransfer L_mat S_mat V W s = Matrix.pencilTransfer (-L_mat) (-S_mat) V W s`. -/
theorem loewnerTransfer_eq_pencilTransfer (L_mat S_mat : Matrix ι ι K) (V : Matrix ι κ_q K)
    (W : Matrix κ_p ι K) (s : K) :
    loewnerTransfer L_mat S_mat V W s = Matrix.pencilTransfer (-L_mat) (-S_mat) V W s := by
  simp [loewnerTransfer_def, Matrix.pencilTransfer_def, sub_eq_add_neg, add_comm]

end FullTransfer

/-! ### 2. Exact Bitangential Interpolation -/

section ExactInterpolation

variable {ι κ_p κ_q K : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ_p] [Fintype κ_q]

/-- Right resolvent evaluation at sample point `lam k`: maps `V *ᵥ R.col k` to `Pi.single k 1`. -/
theorem loewner_resolvent_mulVec_col {mu lam : ι → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι K)
    {k : ι}
    (hunit : IsUnit (shiftedLoewnerMatrix mu lam V R L W -
      lam k • loewnerMatrix mu lam V R L W)) :
    (shiftedLoewnerMatrix mu lam V R L W - lam k • loewnerMatrix mu lam V R L W)⁻¹ *ᵥ
      (V *ᵥ R.col k) = Pi.single k 1 := by
  set M := shiftedLoewnerMatrix mu lam V R L W - lam k • loewnerMatrix mu lam V R L W
  have hdiag : (Matrix.diagonal lam - lam k • (1 : Matrix ι ι K)) *ᵥ Pi.single k 1 = 0 := by
    ext j; by_cases hjk : j = k
    · subst hjk; simp [Matrix.mulVec_single]
    · simp [Matrix.mulVec_single, hjk]
  have hVR : (V * R) *ᵥ Pi.single k (1 : K) = V *ᵥ R.col k := by
    rw [← Matrix.mulVec_mulVec]; congr 1; ext j; simp [Matrix.mulVec_single]
  have hM : M *ᵥ Pi.single k 1 = V *ᵥ R.col k := by
    rw [show M = _ from shiftedLoewnerMatrix_sub_smul_loewnerMatrix hdisj V R L W (lam k),
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_zero, zero_add, hVR]
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  rw [← hM, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- **Exact right tangential interpolation**: under `∀ h k, mu h ≠ lam k` and invertibility of
`𝕊 - lam k • 𝕃`, `loewnerTransfer 𝕃 𝕊 V W (lam k) *ᵥ R.col k = W.col k`. -/
theorem loewnerTransfer_mulVec_col {mu lam : ι → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι K)
    {k : ι}
    (hunit : IsUnit (shiftedLoewnerMatrix mu lam V R L W -
      lam k • loewnerMatrix mu lam V R L W)) :
    loewnerTransfer (loewnerMatrix mu lam V R L W) (shiftedLoewnerMatrix mu lam V R L W)
        V W (lam k) *ᵥ R.col k = W.col k := by
  rw [loewnerTransfer_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    loewner_resolvent_mulVec_col hdisj V R L W hunit]
  ext i; simp [Matrix.mulVec_single]

/-- Left resolvent evaluation at sample point `mu h`: maps `L.row h ᵥ* W` to `Pi.single h 1`. -/
theorem row_vecMul_loewner_resolvent {mu lam : ι → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι K)
    {h : ι}
    (hunit : IsUnit (shiftedLoewnerMatrix mu lam V R L W -
      mu h • loewnerMatrix mu lam V R L W)) :
    (L.row h ᵥ* W) ᵥ*
      (shiftedLoewnerMatrix mu lam V R L W - mu h • loewnerMatrix mu lam V R L W)⁻¹ =
      Pi.single h 1 := by
  set M := shiftedLoewnerMatrix mu lam V R L W - mu h • loewnerMatrix mu lam V R L W
  have hdiag : Pi.single h (1 : K) ᵥ* (Matrix.diagonal mu - mu h • (1 : Matrix ι ι K)) = 0 := by
    ext j; by_cases hjh : h = j
    · subst hjh; simp [Matrix.single_vecMul]
    · simp [Matrix.single_vecMul, hjh]
  have hLW : Pi.single h (1 : K) ᵥ* (L * W) = L.row h ᵥ* W := by
    rw [← Matrix.vecMul_vecMul]; congr 1; ext j; simp [Matrix.single_vecMul]
  have hM : Pi.single h 1 ᵥ* M = L.row h ᵥ* W := by
    rw [show M = _ from shiftedLoewnerMatrix_sub_smul_loewnerMatrix_left hdisj V R L W (mu h),
      Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hdiag, Matrix.zero_vecMul, zero_add, hLW]
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  rw [← hM, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hdet, Matrix.vecMul_one]

/-- **Exact left tangential interpolation**: under `∀ h k, mu h ≠ lam k` and invertibility of
`𝕊 - mu h • 𝕃`, `L.row h ᵥ* loewnerTransfer 𝕃 𝕊 V W (mu h) = V.row h`. -/
theorem row_vecMul_loewnerTransfer {mu lam : ι → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι K)
    {h : ι}
    (hunit : IsUnit (shiftedLoewnerMatrix mu lam V R L W -
      mu h • loewnerMatrix mu lam V R L W)) :
    L.row h ᵥ* loewnerTransfer (loewnerMatrix mu lam V R L W)
        (shiftedLoewnerMatrix mu lam V R L W) V W (mu h) = V.row h := by
  rw [loewnerTransfer_def, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    row_vecMul_loewner_resolvent hdisj V R L W hunit]
  ext j; simp [Matrix.single_vecMul]

end ExactInterpolation

/-! ### 3. Petrov–Galerkin Reduced Transfer Function and SVD Projection -/

section ReducedTransfer

variable {ι κ_n κ_p κ_q K : Type*} [Field K] [Fintype ι] [Fintype κ_n] [DecidableEq κ_n]

/-- Bridge from `reducedLoewnerTransfer` to `Matrix.pencilTransfer`. -/
theorem reducedLoewnerTransfer_eq_pencilTransfer (L_mat S_mat : Matrix ι ι K)
    (V : Matrix ι κ_q K) (W : Matrix κ_p ι K) (Y_n : Matrix κ_n ι K) (X_n : Matrix ι κ_n K)
    (s : K) :
    reducedLoewnerTransfer L_mat S_mat V W Y_n X_n s =
      Matrix.pencilTransfer (-Y_n * L_mat * X_n) (-Y_n * S_mat * X_n)
        (Y_n * V) (W * X_n) s := by
  simp [reducedLoewnerTransfer_def, loewnerTransfer_eq_pencilTransfer]

/-- **Right tangential-interpolation inheritance** for `reducedLoewnerTransfer` via
`Matrix.petrovGalerkin_pencilTransfer_tangential_interp`. -/
theorem reducedLoewnerTransfer_mulVec_eq [DecidableEq ι] [Fintype κ_q]
    (L_mat S_mat : Matrix ι ι K) (V : Matrix ι κ_q K) (W : Matrix κ_p ι K)
    (Y_n : Matrix κ_n ι K) (X_n : Matrix ι κ_n K) (s : K) (d : κ_q → K)
    (hfull : IsUnit (S_mat - s • L_mat))
    (hred : IsUnit (Y_n * S_mat * X_n - s • (Y_n * L_mat * X_n)))
    (hrange : (S_mat - s • L_mat)⁻¹ *ᵥ (V *ᵥ d) ∈ LinearMap.range X_n.mulVecLin) :
    reducedLoewnerTransfer L_mat S_mat V W Y_n X_n s *ᵥ d =
      loewnerTransfer L_mat S_mat V W s *ᵥ d := by
  have hpencil : s • (-L_mat) - (-S_mat) = S_mat - s • L_mat := by
    simp [sub_eq_add_neg, add_comm]
  have hpencil_red :
      s • (Y_nᵀᵀ * (-L_mat) * X_n) - Y_nᵀᵀ * (-S_mat) * X_n =
        Y_n * S_mat * X_n - s • (Y_n * L_mat * X_n) := by
    simp [sub_eq_add_neg, add_comm]
  have h := Matrix.petrovGalerkin_pencilTransfer_tangential_interp
    (-L_mat) (-S_mat) V W X_n Y_nᵀ s d
    (hpencil.symm ▸ hfull) (hpencil_red.symm ▸ hred) (hpencil.symm ▸ hrange)
  simpa [loewnerTransfer_eq_pencilTransfer, reducedLoewnerTransfer_eq_pencilTransfer] using h.symm

/-- **Left tangential-interpolation inheritance** for `reducedLoewnerTransfer` via
`Matrix.petrovGalerkin_pencilTransfer_left_tangential_interp`. -/
theorem vecMul_reducedLoewnerTransfer_eq [DecidableEq ι] [Fintype κ_p]
    (L_mat S_mat : Matrix ι ι K) (V : Matrix ι κ_q K) (W : Matrix κ_p ι K)
    (Y_n : Matrix κ_n ι K) (X_n : Matrix ι κ_n K) (s : K) (b : κ_p → K)
    (hfull : IsUnit (S_mat - s • L_mat))
    (hred : IsUnit (Y_n * S_mat * X_n - s • (Y_n * L_mat * X_n)))
    (hrange : ((S_mat - s • L_mat)ᵀ)⁻¹ *ᵥ (Wᵀ *ᵥ b) ∈ LinearMap.range Y_nᵀ.mulVecLin) :
    b ᵥ* reducedLoewnerTransfer L_mat S_mat V W Y_n X_n s =
      b ᵥ* loewnerTransfer L_mat S_mat V W s := by
  have hpencil : s • (-L_mat) - (-S_mat) = S_mat - s • L_mat := by
    simp [sub_eq_add_neg, add_comm]
  have hpencilT : s • (-L_mat)ᵀ - (-S_mat)ᵀ = (S_mat - s • L_mat)ᵀ := by
    rw [← Matrix.transpose_smul, ← Matrix.transpose_sub, hpencil]
  have hpencil_red :
      s • (Y_nᵀᵀ * (-L_mat) * X_n) - Y_nᵀᵀ * (-S_mat) * X_n =
        Y_n * S_mat * X_n - s • (Y_n * L_mat * X_n) := by
    simp [sub_eq_add_neg, add_comm]
  have h := Matrix.petrovGalerkin_pencilTransfer_left_tangential_interp
    (-L_mat) (-S_mat) V W X_n Y_nᵀ s b
    (hpencil.symm ▸ hfull) (hpencil_red.symm ▸ hred) (hpencilT.symm ▸ hrange)
  simpa [loewnerTransfer_eq_pencilTransfer, reducedLoewnerTransfer_eq_pencilTransfer] using h.symm

/-- Exact right tangential data interpolation for `reducedLoewnerTransfer` at `lam k`. -/
theorem reducedLoewnerTransfer_mulVec_col [DecidableEq ι] [Fintype κ_p] [Fintype κ_q]
    {mu lam : ι → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι K)
    (Y_n : Matrix κ_n ι K) (X_n : Matrix ι κ_n K) {k : ι}
    (hfull : IsUnit (shiftedLoewnerMatrix mu lam V R L W -
      lam k • loewnerMatrix mu lam V R L W))
    (hred : IsUnit (Y_n * shiftedLoewnerMatrix mu lam V R L W * X_n -
      lam k • (Y_n * loewnerMatrix mu lam V R L W * X_n)))
    (hrange : (shiftedLoewnerMatrix mu lam V R L W -
      lam k • loewnerMatrix mu lam V R L W)⁻¹ *ᵥ (V *ᵥ R.col k) ∈
        LinearMap.range X_n.mulVecLin) :
    reducedLoewnerTransfer (loewnerMatrix mu lam V R L W) (shiftedLoewnerMatrix mu lam V R L W)
        V W Y_n X_n (lam k) *ᵥ R.col k = W.col k := by
  rw [reducedLoewnerTransfer_mulVec_eq _ _ V W Y_n X_n (lam k) (R.col k) hfull hred hrange,
    loewnerTransfer_mulVec_col hdisj V R L W hfull]

/-- Exact left tangential data interpolation for `reducedLoewnerTransfer` at `mu h`. -/
theorem row_vecMul_reducedLoewnerTransfer [DecidableEq ι] [Fintype κ_p] [Fintype κ_q]
    {mu lam : ι → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι K)
    (Y_n : Matrix κ_n ι K) (X_n : Matrix ι κ_n K) {h : ι}
    (hfull : IsUnit (shiftedLoewnerMatrix mu lam V R L W -
      mu h • loewnerMatrix mu lam V R L W))
    (hred : IsUnit (Y_n * shiftedLoewnerMatrix mu lam V R L W * X_n -
      mu h • (Y_n * loewnerMatrix mu lam V R L W * X_n)))
    (hrange : ((shiftedLoewnerMatrix mu lam V R L W -
      mu h • loewnerMatrix mu lam V R L W)ᵀ)⁻¹ *ᵥ (Wᵀ *ᵥ L.row h) ∈
        LinearMap.range Y_nᵀ.mulVecLin) :
    L.row h ᵥ* reducedLoewnerTransfer (loewnerMatrix mu lam V R L W)
        (shiftedLoewnerMatrix mu lam V R L W) V W Y_n X_n (mu h) = V.row h := by
  rw [vecMul_reducedLoewnerTransfer_eq _ _ V W Y_n X_n (mu h) (L.row h) hfull hred hrange,
    row_vecMul_loewnerTransfer hdisj V R L W hfull]

/-- Under a rank-`n` SVD factorization `S_mat - x • L_mat = Y_nᴴ * Sigma_n * X_nᴴ` with orthonormal
columns (`Y_n * Y_nᴴ = 1` and `X_nᴴ * X_n = 1`), the Petrov–Galerkin projected pencil
`Y_n * S_mat * X_n -
  x • (Y_n * L_mat * X_n)` equals `Sigma_n` (Eqs. (29)–(30)). -/
theorem projected_pencil_eq_of_svd [StarRing K]
    {L_mat S_mat : Matrix ι ι K} {Y_n : Matrix κ_n ι K} {X_n : Matrix ι κ_n K}
    {Sigma_n : Matrix κ_n κ_n K} {x : K}
    (hsvd : S_mat - x • L_mat = Y_nᴴ * Sigma_n * X_nᴴ)
    (hY : Y_n * Y_nᴴ = 1) (hX : X_nᴴ * X_n = 1) :
    Y_n * S_mat * X_n - x • (Y_n * L_mat * X_n) = Sigma_n := by
  calc
    Y_n * S_mat * X_n - x • (Y_n * L_mat * X_n)
      = Y_n * S_mat * X_n - Y_n * (x • L_mat) * X_n := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = Y_n * (S_mat - x • L_mat) * X_n := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = Y_n * (Y_nᴴ * Sigma_n * X_nᴴ) * X_n := by
        rw [hsvd]
    _ = (Y_n * Y_nᴴ) * Sigma_n * (X_nᴴ * X_n) := by
        simp only [Matrix.mul_assoc]
    _ = Sigma_n := by
        rw [hY, hX, Matrix.one_mul, Matrix.mul_one]

/-- Under a truncated SVD decomposition
`S_mat - x • L_mat = Y_nᴴ * Sigma_n * X_nᴴ + Y_tailᴴ * Sigma_tail * X_tailᴴ` with
orthonormal retained factors (`Y_n * Y_nᴴ = 1`, `X_nᴴ * X_n = 1`) orthogonal to the truncated
tail blocks (`Y_n * Y_tailᴴ = 0`, `X_tailᴴ * X_n = 0`), the Petrov–Galerkin projected pencil
`Y_n * S_mat * X_n - x • (Y_n * L_mat * X_n)` recovers `Sigma_n` even when `Sigma_tail ≠ 0`
(Eqs. (29)–(30)). -/
theorem projected_pencil_eq_of_truncated_svd [StarRing K] {κ_tail : Type*} [Fintype κ_tail]
    {L_mat S_mat : Matrix ι ι K} {Y_n : Matrix κ_n ι K} {X_n : Matrix ι κ_n K}
    {Sigma_n : Matrix κ_n κ_n K} {Y_tail : Matrix κ_tail ι K} {X_tail : Matrix ι κ_tail K}
    {Sigma_tail : Matrix κ_tail κ_tail K} {x : K}
    (hsvd : S_mat - x • L_mat = Y_nᴴ * Sigma_n * X_nᴴ + Y_tailᴴ * Sigma_tail * X_tailᴴ)
    (hY : Y_n * Y_nᴴ = 1) (hX : X_nᴴ * X_n = 1)
    (hY_orth : Y_n * Y_tailᴴ = 0) (hX_orth : X_tailᴴ * X_n = 0) :
    Y_n * S_mat * X_n - x • (Y_n * L_mat * X_n) = Sigma_n := by
  calc
    Y_n * S_mat * X_n - x • (Y_n * L_mat * X_n)
      = Y_n * S_mat * X_n - Y_n * (x • L_mat) * X_n := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = Y_n * (S_mat - x • L_mat) * X_n := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = Y_n * (Y_nᴴ * Sigma_n * X_nᴴ + Y_tailᴴ * Sigma_tail * X_tailᴴ) * X_n := by
        rw [hsvd]
    _ = (Y_n * Y_nᴴ) * Sigma_n * (X_nᴴ * X_n) +
          (Y_n * Y_tailᴴ) * Sigma_tail * (X_tailᴴ * X_n) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Sigma_n := by
        rw [hY, hX, hY_orth, hX_orth, Matrix.one_mul, Matrix.mul_one,
          Matrix.zero_mul, Matrix.mul_zero, add_zero]

/-- Invertibility of the SVD-projected pencil `Y_n * S_mat * X_n - x • (Y_n * L_mat * X_n)`
whenever the truncated singular-value matrix `Sigma_n` is invertible. -/
theorem isUnit_projected_pencil_of_svd [StarRing K]
    {L_mat S_mat : Matrix ι ι K} {Y_n : Matrix κ_n ι K} {X_n : Matrix ι κ_n K}
    {Sigma_n : Matrix κ_n κ_n K} {x : K}
    (hsvd : S_mat - x • L_mat = Y_nᴴ * Sigma_n * X_nᴴ)
    (hY : Y_n * Y_nᴴ = 1) (hX : X_nᴴ * X_n = 1) (hSigma : IsUnit Sigma_n) :
    IsUnit (Y_n * S_mat * X_n - x • (Y_n * L_mat * X_n)) := by
  rw [projected_pencil_eq_of_svd hsvd hY hX]
  exact hSigma

end ReducedTransfer

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `2 × 2` (`Fin 2` state, `Fin 1` SISO) rational Loewner realization witness over `ℚ`
realizing `H(s) = -4s / (s² - 2s - 1)` at distinct nodes `mu = ![1, 2]` and `lam = ![0, -1]`,
verifying `loewnerTransfer_mulVec_col` and `row_vecMul_loewnerTransfer` at every node. -/
theorem siso_fin_two_bitangential_interp_rat :
    let mu : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 2
    let lam : Fin 2 → ℚ := fun j ↦ if j = 0 then 0 else -1
    let V : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of fun i _ ↦ if i = 0 then 2 else 8
    let R : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
    let L : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of fun _ _ ↦ 1
    let W : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ j ↦ if j = 0 then 0 else 2
    let L_mat := loewnerMatrix mu lam V R L W
    let S_mat := shiftedLoewnerMatrix mu lam V R L W
    (∀ h k, mu h ≠ lam k) ∧ IsUnit (cauchyDiffMatrix mu lam) ∧
      (∀ k : Fin 2, IsUnit (S_mat - lam k • L_mat) ∧
        loewnerTransfer L_mat S_mat V W (lam k) *ᵥ R.col k = W.col k) ∧
      (∀ h : Fin 2, IsUnit (S_mat - mu h • L_mat) ∧
        L.row h ᵥ* loewnerTransfer L_mat S_mat V W (mu h) = V.row h) := by
  dsimp only
  let mu : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 2
  let lam : Fin 2 → ℚ := fun j ↦ if j = 0 then 0 else -1
  let V : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of fun i _ ↦ if i = 0 then 2 else 8
  let R : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
  let L : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of fun _ _ ↦ 1
  let W : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ j ↦ if j = 0 then 0 else 2
  have hdisj : ∀ h k : Fin 2, mu h ≠ lam k := by
    intro h k; fin_cases h <;> fin_cases k <;> norm_num [mu, lam]
  have hcauchy : IsUnit (cauchyDiffMatrix mu lam) := by
    rw [isUnit_cauchyDiffMatrix_iff hdisj]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [mu]
    · fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hunit_lam : ∀ k : Fin 2,
      IsUnit (shiftedLoewnerMatrix mu lam V R L W - lam k • loewnerMatrix mu lam V R L W) := by
    intro k; rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    fin_cases k <;>
      simp [shiftedLoewnerMatrix_apply, loewnerMatrix_apply, Matrix.mul_apply, mu, lam, V, R, L,
        W] <;>
      norm_num
  have hunit_mu : ∀ h : Fin 2,
      IsUnit (shiftedLoewnerMatrix mu lam V R L W - mu h • loewnerMatrix mu lam V R L W) := by
    intro h; rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    fin_cases h <;>
      simp [shiftedLoewnerMatrix_apply, loewnerMatrix_apply, Matrix.mul_apply, mu, lam, V, R, L,
        W] <;>
      norm_num
  exact ⟨hdisj, hcauchy,
    fun k ↦ ⟨hunit_lam k, loewnerTransfer_mulVec_col hdisj V R L W (hunit_lam k)⟩,
    fun h ↦ ⟨hunit_mu h, row_vecMul_loewnerTransfer hdisj V R L W (hunit_mu h)⟩⟩

/-- Concrete `4 × 4` (`m = 2`) complex-conjugate frequency partition witness verifying that both
the `Half&Half` and `Odd&Even` partitions on `ω i = i + 1` produce injective, mutually disjoint,
conjugate-paired node vectors with invertible `4 × 4` Cauchy difference matrices over `ℂ`. -/
theorem conj_partition_fin_four_witness :
    let ω : Fin (2 * 2) → ℝ := fun i ↦ (i.1 : ℝ) + 1
    (∀ k, star (halfHalfRightFreq ω (pairPerm 2 k)) = halfHalfRightFreq ω k) ∧
      (∀ h, star (halfHalfLeftFreq ω (pairPerm 2 h)) = halfHalfLeftFreq ω h) ∧
      IsUnit (cauchyDiffMatrix (halfHalfLeftFreq ω) (halfHalfRightFreq ω)) ∧
      (∀ k, star (oddEvenRightFreq ω (pairPerm 2 k)) = oddEvenRightFreq ω k) ∧
      (∀ h, star (oddEvenLeftFreq ω (pairPerm 2 h)) = oddEvenLeftFreq ω h) ∧
      IsUnit (cauchyDiffMatrix (oddEvenLeftFreq ω) (oddEvenRightFreq ω)) := by
  dsimp only
  let ω : Fin (2 * 2) → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hpos : ∀ i : Fin (2 * 2), 0 < ω i := fun i ↦ by dsimp [ω]; positivity
  have hinj : Function.Injective ω := fun i j hij ↦ by
    dsimp [ω] at hij; exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  have hHH : IsUnit (cauchyDiffMatrix (halfHalfLeftFreq ω) (halfHalfRightFreq ω)) :=
    (isUnit_cauchyDiffMatrix_iff (halfHalfLeftFreq_ne_halfHalfRightFreq hpos hinj)).mpr
      ⟨injective_halfHalfLeftFreq hpos hinj, injective_halfHalfRightFreq hpos hinj⟩
  have hOE : IsUnit (cauchyDiffMatrix (oddEvenLeftFreq ω) (oddEvenRightFreq ω)) :=
    (isUnit_cauchyDiffMatrix_iff (oddEvenLeftFreq_ne_oddEvenRightFreq hpos hinj)).mpr
      ⟨injective_oddEvenLeftFreq hpos hinj, injective_oddEvenRightFreq hpos hinj⟩
  exact ⟨star_halfHalfRightFreq_pairPerm ω, star_halfHalfLeftFreq_pairPerm ω, hHH,
    star_oddEvenRightFreq_pairPerm ω, star_oddEvenLeftFreq_pairPerm ω, hOE⟩

end Witnesses

end Papers.arxiv_2103_07146
