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

public import Papers.arxiv_2103_07146.CauchyHSS
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# HSS-Accelerated Inexact Pencil Products, Closure, and Error Metrics (`arXiv:2103.07146v1`)

This module formalizes Subsection 3.2 (Definition 1, lines 510–528),
Subsection 3.3 (Proposition 1, Remark 7),
and Section 4 (Table 2, lines 673–700) of Palitta and Lefteriu (*An efficient,
memory-saving approach for the Loewner framework*, `arXiv:2103.07146v1`,
`main.tex`) over standard Lean axioms, strictly inside
`namespace Papers.arxiv_2103_07146`:

1. **Inexact HSS Loewner pencil matrix-vector product and error decomposition**
   (Eq. (36), Proposition 1): defines
   `approxPencilMulVec`, the two-pass `G.fastMulVec` realization `hssApproxPencilMulVec`, and the
   exact error matrix `inexactErrorMatrix`, together with a Section 2–compliant `Fin (2 * 1)`
   complex counterexample (`exists_inexact_mulVec_ne_star_formula_complex`) refuting the literal
   `star`-row expansion.
2. **Spectral-norm error bounds (Proposition 1, line 611),
   linear FLOP complexity, and Table 2 storage**: bounds `‖inexactErrorMatrix‖` via `ℓ_∞` vector
   norms, entrywise envelopes, supremum norms, and Mathlib's canonical
   `Matrix.linftyOpSeminormedAddCommGroup` row-sum operator norm, proves the
   `O((p + q) * (α + β + 1) * N)` FLOP bound `hssApproxPencilMulVecFlops_le`, and proves the
   Table 2 `O((α + β + p + q + 1) * N)` storage bound
   `hssApproxStorageCount_le`.
3. **Loewner HSS closure and inverse FLOP bound** (Remark 7): constructs
   the `((p + q) * α, (p + q) * β)`-HSS generator `loewnerHSSGen` approximating `loewnerMatrix`,
   proves inverse HSS preservation (`exists_inv_loewnerHSSGen`), and establishes the linear
   `O((p + q) * (α + β + 1) * N)` inverse matvec complexity (`exists_inv_loewnerHSSGen_flops_le`).
4. **Section 4 error and residual metrics + joint MIMO witness**: formalizes the normalized
   `ℋ₂`-type frequency-response error `normalizedResponseError`, the Galerkin–ADI Sylvester
   residual `galerkinSylvesterResidual`, and the `p = q = 2, N = 4` complex witness
   `mimo_fin_four_hss_loewner_witness`.
-/

public section

namespace Papers.arxiv_2103_07146

open scoped Matrix

/-! ### 1. HSS-Accelerated Inexact Pencil Matrix-Vector Products and Error Decomposition -/

section InexactHSS

section AlgebraicDecomposition

variable {ι ι' κ_q κ_p K : Type*} [Field K] [Fintype κ_q] [Fintype κ_p]

/-- Approximate matrix-free Loewner pencil matrix-vector product replacing `cauchyDiffMatrix` by
`C_tilde : Matrix ι ι' K`. -/
def approxPencilMulVec [Fintype ι'] [DecidableEq ι'] (lam : ι' → K) (V : Matrix ι κ_q K)
    (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (C_tilde : Matrix ι ι' K)
    (x : K) (y : ι' → K) : ι → K :=
  (∑ j : κ_q, V.col j * (C_tilde *ᵥ (R.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) -
    (∑ j : κ_p, L.col j * (C_tilde *ᵥ (W.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) +
    V *ᵥ (R *ᵥ y)

/-- Definitional expansion of `approxPencilMulVec`. -/
theorem approxPencilMulVec_def [Fintype ι'] [DecidableEq ι'] (lam : ι' → K) (V : Matrix ι κ_q K)
    (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (C_tilde : Matrix ι ι' K)
    (x : K) (y : ι' → K) :
    approxPencilMulVec lam V R L W C_tilde x y =
      (∑ j : κ_q, V.col j * (C_tilde *ᵥ (R.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) -
        (∑ j : κ_p, L.col j * (C_tilde *ᵥ (W.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y)))) +
        V *ᵥ (R *ᵥ y) := by rfl

/-- Entrywise formula for `approxPencilMulVec`. -/
theorem approxPencilMulVec_apply [Fintype ι'] [DecidableEq ι'] (lam : ι' → K) (V : Matrix ι κ_q K)
    (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (C_tilde : Matrix ι ι' K)
    (x : K) (y : ι' → K) (h : ι) :
    approxPencilMulVec lam V R L W C_tilde x y h =
      (∑ j : κ_q, V h j * (C_tilde *ᵥ (R.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y))) h) -
        (∑ j : κ_p, L h j * (C_tilde *ᵥ (W.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y))) h) +
        (V *ᵥ (R *ᵥ y)) h := by simp [approxPencilMulVec]

/-- Two-pass HSS-accelerated matrix-free Loewner pencil matrix-vector product via `G.fastMulVec`. -/
def hssApproxPencilMulVec [Fintype ι] [DecidableEq ι] {m α β : ℕ} {grp : ι → Fin m}
    (lam : ι → K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι K) (L : Matrix ι κ_p K)
    (W : Matrix κ_p ι K) (G : Matrix.HSSGen K grp α β) (x : K) (y : ι → K) : ι → K :=
  (∑ j : κ_q, V.col j * G.fastMulVec (R.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y))) -
    (∑ j : κ_p, L.col j * G.fastMulVec (W.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y))) +
    V *ᵥ (R *ᵥ y)

/-- Definitional expansion of `hssApproxPencilMulVec`. -/
theorem hssApproxPencilMulVec_def [Fintype ι] [DecidableEq ι] {m α β : ℕ} {grp : ι → Fin m}
    (lam : ι → K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι K) (L : Matrix ι κ_p K)
    (W : Matrix κ_p ι K) (G : Matrix.HSSGen K grp α β) (x : K) (y : ι → K) :
    hssApproxPencilMulVec lam V R L W G x y =
      (∑ j : κ_q, V.col j * G.fastMulVec (R.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y))) -
        (∑ j : κ_p, L.col j * G.fastMulVec (W.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y))) +
        V *ᵥ (R *ᵥ y) := by rfl

/-- Entrywise formula for `hssApproxPencilMulVec`. -/
theorem hssApproxPencilMulVec_apply [Fintype ι] [DecidableEq ι] {m α β : ℕ} {grp : ι → Fin m}
    (lam : ι → K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι K) (L : Matrix ι κ_p K)
    (W : Matrix κ_p ι K) (G : Matrix.HSSGen K grp α β) (x : K) (y : ι → K) (h : ι) :
    hssApproxPencilMulVec lam V R L W G x y h =
      (∑ j : κ_q, V h j * G.fastMulVec (R.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y)) h) -
        (∑ j : κ_p, L h j * G.fastMulVec (W.row j * ((Matrix.diagonal lam - x • 1) *ᵥ y)) h) +
        (V *ᵥ (R *ᵥ y)) h := by
  simp only [hssApproxPencilMulVec, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply,
    Matrix.col_apply]

@[simp, grind =]
theorem hssApproxPencilMulVec_eq_approxPencilMulVec [Fintype ι] [DecidableEq ι]
    {m α β : ℕ} {grp : ι → Fin m} (lam : ι → K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι K)
    (L : Matrix ι κ_p K) (W : Matrix κ_p ι K) (G : Matrix.HSSGen K grp α β) (x : K) (y : ι → K) :
    hssApproxPencilMulVec lam V R L W G x y = approxPencilMulVec lam V R L W G.toMatrix x y := by
  simp only [hssApproxPencilMulVec_def, approxPencilMulVec_def, Matrix.HSSGen.fastMulVec_eq_mulVec]

section ErrorMatrix

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Inexact Cauchy approximation error matrix
`∑_j diag(V.col j) (𝒞 - C_tilde) diag(R.row j) - ∑_j diag(L.col j) (𝒞 - C_tilde) diag(W.row j)`. -/
def inexactErrorMatrix (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
    (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (C_tilde : Matrix ι ι' K) : Matrix ι ι' K :=
  ∑ j : κ_q, Matrix.diagonal (V.col j) * (cauchyDiffMatrix mu lam - C_tilde) *
      Matrix.diagonal (R.row j) -
    ∑ j : κ_p, Matrix.diagonal (L.col j) * (cauchyDiffMatrix mu lam - C_tilde) *
      Matrix.diagonal (W.row j)

/-- Definitional expansion of `inexactErrorMatrix`. -/
theorem inexactErrorMatrix_def (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K)
    (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (C_tilde : Matrix ι ι' K) :
    inexactErrorMatrix mu lam V R L W C_tilde =
      ∑ j : κ_q, Matrix.diagonal (V.col j) * (cauchyDiffMatrix mu lam - C_tilde) *
          Matrix.diagonal (R.row j) -
        ∑ j : κ_p, Matrix.diagonal (L.col j) * (cauchyDiffMatrix mu lam - C_tilde) *
          Matrix.diagonal (W.row j) := by rfl

/-- Hadamard factorization `(cauchyDiffMatrix mu lam - C_tilde) ⊙ (V * R - L * W)` of
`inexactErrorMatrix`. -/
theorem inexactErrorMatrix_eq_hadamard (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K)
    (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (C_tilde : Matrix ι ι' K) :
    inexactErrorMatrix mu lam V R L W C_tilde =
      (cauchyDiffMatrix mu lam - C_tilde) ⊙ (V * R - L * W) := by
  rw [inexactErrorMatrix_def, hadamard_sub, hadamard_mul_eq_sum_diagonal,
    hadamard_mul_eq_sum_diagonal]

/-- Entrywise formula for `inexactErrorMatrix`. -/
theorem inexactErrorMatrix_apply (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K)
    (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (C_tilde : Matrix ι ι' K)
    (h : ι) (k : ι') :
    inexactErrorMatrix mu lam V R L W C_tilde h k =
      ((mu h - lam k)⁻¹ - C_tilde h k) * ((V * R) h k - (L * W) h k) := by
  simp [inexactErrorMatrix_eq_hadamard, cauchyDiffMatrix_apply]

@[simp, grind =]
theorem inexactErrorMatrix_self (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K)
    (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    inexactErrorMatrix mu lam V R L W (cauchyDiffMatrix mu lam) = 0 := by
  rw [inexactErrorMatrix_eq_hadamard, sub_self, Matrix.zero_hadamard]

private lemma sum_col_mulVec_add_sub {α β γ : Type*} [Fintype β] [Fintype γ]
    (C D : Matrix α γ K) (A : Matrix α β K) (B : Matrix β γ K) (v : γ → K) :
    (∑ j : β, A.col j * (D *ᵥ (B.row j * v))) + ∑ j : β, A.col j * ((C - D) *ᵥ (B.row j * v)) =
      ∑ j : β, A.col j * (C *ᵥ (B.row j * v)) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_add, ← Matrix.add_mulVec, add_sub_cancel]

/-- **Inexact Loewner pencil matrix-vector product decomposition**: under `∀ h k, mu h ≠ lam k`,
`(𝕊 - x • 𝕃) *ᵥ y` equals `approxPencilMulVec` plus `E *ᵥ ((diagonal lam - x • 1) *ᵥ y)`. -/
theorem shiftedLoewnerMatrix_sub_smul_mulVec_eq_approx_add_error
    {mu : ι → K} {lam : ι' → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K)
    (C_tilde : Matrix ι ι' K) (x : K) (y : ι' → K) :
    (shiftedLoewnerMatrix mu lam V R L W - x • loewnerMatrix mu lam V R L W) *ᵥ y =
      approxPencilMulVec lam V R L W C_tilde x y +
        inexactErrorMatrix mu lam V R L W C_tilde *ᵥ ((Matrix.diagonal lam - x • 1) *ᵥ y) := by
  set y_tilde := (Matrix.diagonal lam - x • 1) *ᵥ y
  rw [shiftedLoewnerMatrix_sub_smul_mulVec hdisj, approxPencilMulVec_def,
    inexactErrorMatrix_eq_hadamard, hadamard_sub]
  conv_rhs => enter [2]; rw [Matrix.sub_mulVec, hadamard_mul_mulVec, hadamard_mul_mulVec]
  rw [← sum_col_mulVec_add_sub (cauchyDiffMatrix mu lam) C_tilde V R y_tilde,
    ← sum_col_mulVec_add_sub (cauchyDiffMatrix mu lam) C_tilde L W y_tilde]; abel

/-- Sylvester-solution form of `shiftedLoewnerMatrix_sub_smul_mulVec_eq_approx_add_error`. -/
theorem sub_smul_mulVec_eq_approx_add_error_of_sylvester {mu : ι → K} {lam : ι' → K}
    (hdisj : ∀ h k, mu h ≠ lam k) {V : Matrix ι κ_q K} {R : Matrix κ_q ι' K}
    {L : Matrix ι κ_p K} {W : Matrix κ_p ι' K} {L_mat S_mat : Matrix ι ι' K}
    (hL : Matrix.diagonal mu * L_mat - L_mat * Matrix.diagonal lam = V * R - L * W)
    (hS : Matrix.diagonal mu * S_mat - S_mat * Matrix.diagonal lam =
      Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam)
    (C_tilde : Matrix ι ι' K) (x : K) (y : ι' → K) :
    (S_mat - x • L_mat) *ᵥ y = approxPencilMulVec lam V R L W C_tilde x y +
        inexactErrorMatrix mu lam V R L W C_tilde *ᵥ ((Matrix.diagonal lam - x • 1) *ᵥ y) := by
  rw [eq_loewnerMatrix_of_sylvester hdisj hL, eq_shiftedLoewnerMatrix_of_sylvester hdisj hS,
    shiftedLoewnerMatrix_sub_smul_mulVec_eq_approx_add_error hdisj]

/-- **Two-pass HSS inexact Loewner pencil matrix-vector decomposition** via `G.fastMulVec`. -/
theorem shiftedLoewnerMatrix_sub_smul_mulVec_eq_hssApprox_add_error
    {m α β : ℕ} {grp : ι → Fin m} {mu lam : ι → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι K)
    (G : Matrix.HSSGen K grp α β) (x : K) (y : ι → K) :
    (shiftedLoewnerMatrix mu lam V R L W - x • loewnerMatrix mu lam V R L W) *ᵥ y =
      hssApproxPencilMulVec lam V R L W G x y +
        inexactErrorMatrix mu lam V R L W G.toMatrix *ᵥ ((Matrix.diagonal lam - x • 1) *ᵥ y) := by
  rw [hssApproxPencilMulVec_eq_approxPencilMulVec,
    shiftedLoewnerMatrix_sub_smul_mulVec_eq_approx_add_error hdisj]

/-- Sylvester-solution form of `shiftedLoewnerMatrix_sub_smul_mulVec_eq_hssApprox_add_error`. -/
theorem sub_smul_mulVec_eq_hssApprox_add_error_of_sylvester {m α β : ℕ} {grp : ι → Fin m}
    {mu lam : ι → K} (hdisj : ∀ h k, mu h ≠ lam k) {V : Matrix ι κ_q K} {R : Matrix κ_q ι K}
    {L : Matrix ι κ_p K} {W : Matrix κ_p ι K} {L_mat S_mat : Matrix ι ι K}
    (hL : Matrix.diagonal mu * L_mat - L_mat * Matrix.diagonal lam = V * R - L * W)
    (hS : Matrix.diagonal mu * S_mat - S_mat * Matrix.diagonal lam =
      Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam)
    (G : Matrix.HSSGen K grp α β) (x : K) (y : ι → K) :
    (S_mat - x • L_mat) *ᵥ y = hssApproxPencilMulVec lam V R L W G x y +
        inexactErrorMatrix mu lam V R L W G.toMatrix *ᵥ ((Matrix.diagonal lam - x • 1) *ᵥ y) := by
  rw [eq_loewnerMatrix_of_sylvester hdisj hL, eq_shiftedLoewnerMatrix_of_sylvester hdisj hS,
    shiftedLoewnerMatrix_sub_smul_mulVec_eq_hssApprox_add_error hdisj]

end ErrorMatrix

end AlgebraicDecomposition

/-- **Section 2–compliant transpose-vs-conjugate-transpose counterexample for the inexact HSS
matrix-vector decomposition over `ℂ`**: on `Fin (2 * 1)` under all standing hypotheses of Section 2
(`Odd&Even` conjugate-paired purely imaginary frequencies from strictly positive ascending `ω`,
real-symmetric transfer function `H(s) = (s + 1)⁻¹`, conjugate-paired tangential directions,
invertible Cauchy matrix, real frequency shift `x = ω₀ / (2 * π) ∈ {f_i}`, nonzero `y`, and exact
Sylvester equations) with an exact `(0, 0)`-HSS representation
`G.toMatrix = cauchyDiffMatrix mu lam`, `(S_mat - x • L_mat) *ᵥ y` refutes the literal `star`-row
expansion. -/
theorem exists_inexact_mulVec_ne_star_formula_complex :
    ∃ (ω : Fin (2 * 1) → ℝ) (mu lam : Fin (2 * 1) → ℂ)
      (H : ℂ → Matrix (Fin 1) (Fin 1) ℂ)
      (R : Matrix (Fin 1) (Fin (2 * 1)) ℂ) (L : Matrix (Fin (2 * 1)) (Fin 1) ℂ)
      (L_mat S_mat : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ)
      (G : Matrix.HSSGen ℂ (fun _ : Fin (2 * 1) ↦ (0 : Fin 1)) 0 0)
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
      G.toMatrix = cauchyDiffMatrix mu lam ∧
      (let V := leftTangentialVal H mu L
       let W := rightTangentialVal H lam R
       let y_tilde := (Matrix.diagonal lam - x • 1) *ᵥ y
       let E_star := ∑ j : Fin 1, Matrix.diagonal (V.col j) * (cauchyDiffMatrix mu lam - G.toMatrix)
             * Matrix.diagonal (star (R.row j)) -
           ∑ j : Fin 1, Matrix.diagonal (L.col j) * (cauchyDiffMatrix mu lam - G.toMatrix) *
             Matrix.diagonal (star (W.row j))
       Matrix.diagonal mu * L_mat - L_mat * Matrix.diagonal lam = V * R - L * W ∧
       Matrix.diagonal mu * S_mat - S_mat * Matrix.diagonal lam =
         Matrix.diagonal mu * V * R - L * W * Matrix.diagonal lam ∧
       (S_mat - x • L_mat) *ᵥ y ≠
         (∑ j : Fin 1, V.col j * (G.toMatrix *ᵥ (star (R.row j) * y_tilde))) -
           (∑ j : Fin 1, L.col j * (G.toMatrix *ᵥ (star (W.row j) * y_tilde))) +
           V *ᵥ (R *ᵥ y) + E_star *ᵥ y_tilde) := by
  obtain ⟨ω, mu, lam, H, R, L, L_mat, S_mat, x, y,
    hω_pos, hω_mono, hmu_eq, hlam_eq, hmu_re, hlam_re, hmu_conj, hlam_conj, hdisj, hcauchy, hH,
    hR_conj, hL_conj, hx, hy, hL, hS, hne⟩ := exists_pencil_mulVec_ne_star_formula_complex
  let G : Matrix.HSSGen ℂ (fun _ : Fin (2 * 1) ↦ (0 : Fin 1)) 0 0 :=
    { diagBlock := fun _ ↦ Matrix.of fun i j ↦ cauchyDiffMatrix mu lam i.1 j.1
      subColGen := fun _ ↦ 0, subTransGen := fun _ ↦ 0, subRowGen := fun _ ↦ 0
      supColGen := fun _ ↦ 0, supTransGen := fun _ ↦ 0, supRowGen := fun _ ↦ 0 }
  have hG : G.toMatrix = cauchyDiffMatrix mu lam := by ext i j; exact G.toMatrix_apply_eq rfl
  refine ⟨ω, mu, lam, H, R, L, L_mat, S_mat, G, x, y,
    hω_pos, hω_mono, hmu_eq, hlam_eq, hmu_re, hlam_re, hmu_conj, hlam_conj, hdisj, hcauchy, hH,
    hR_conj, hL_conj, hx, hy, hG, hL, hS, ?_⟩
  simpa only [hG, sub_self, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero,
    Matrix.zero_mulVec, add_zero] using hne

/-! ### 2. Spectral-Norm Error Bounds (Proposition 1) -/

section ErrorNormBounds

open scoped Matrix.Norms.L2Operator

variable {ι ι' κ_q κ_p 𝕜 : Type*} [RCLike 𝕜]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ_q] [Fintype κ_p]

/-- **Vector `ℓ_∞` spectral-norm bound on `inexactErrorMatrix`**:
`‖E‖ ≤ ‖𝒞 - C_tilde‖ * (∑_j ‖V.col j‖_∞ ‖R.row j‖_∞ + ∑_j ‖L.col j‖_∞ ‖W.row j‖_∞)`. -/
theorem l2_opNorm_inexactErrorMatrix_le_sum (mu : ι → 𝕜) (lam : ι' → 𝕜)
    (V : Matrix ι κ_q 𝕜) (R : Matrix κ_q ι' 𝕜) (L : Matrix ι κ_p 𝕜) (W : Matrix κ_p ι' 𝕜)
    (C_tilde : Matrix ι ι' 𝕜) :
    ‖inexactErrorMatrix mu lam V R L W C_tilde‖ ≤ ‖cauchyDiffMatrix mu lam - C_tilde‖ *
        ((∑ j : κ_q, ‖V.col j‖ * ‖R.row j‖) + ∑ j : κ_p, ‖L.col j‖ * ‖W.row j‖) := by
  set D := cauchyDiffMatrix mu lam - C_tilde
  rw [inexactErrorMatrix_def]
  calc
    ‖(∑ j : κ_q, Matrix.diagonal (V.col j) * D * Matrix.diagonal (R.row j)) -
        ∑ j : κ_p, Matrix.diagonal (L.col j) * D * Matrix.diagonal (W.row j)‖
      ≤ (∑ j : κ_q, ‖Matrix.diagonal (V.col j) * D * Matrix.diagonal (R.row j)‖) +
          ∑ j : κ_p, ‖Matrix.diagonal (L.col j) * D * Matrix.diagonal (W.row j)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    _ ≤ (∑ j : κ_q, ‖V.col j‖ * ‖R.row j‖ * ‖D‖) + ∑ j : κ_p, ‖L.col j‖ * ‖W.row j‖ * ‖D‖ :=
        add_le_add (Finset.sum_le_sum fun _ _ ↦ Matrix.l2_opNorm_diagonal_mul_diagonal_le D _ _)
          (Finset.sum_le_sum fun _ _ ↦ Matrix.l2_opNorm_diagonal_mul_diagonal_le D _ _)
    _ = ‖D‖ * ((∑ j : κ_q, ‖V.col j‖ * ‖R.row j‖) + ∑ j : κ_p, ‖L.col j‖ * ‖W.row j‖) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

private lemma sum_col_mul_row_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {M_env : ℝ} (hM : 0 ≤ M_env) (A : Matrix α β 𝕜) (B : Matrix β γ 𝕜)
    (hA : ∀ h j, ‖A h j‖ ≤ M_env) (hB : ∀ j k, ‖B j k‖ ≤ M_env) :
    ∑ j : β, ‖A.col j‖ * ‖B.row j‖ ≤ Fintype.card β * M_env ^ 2 := by
  calc
    ∑ j : β, ‖A.col j‖ * ‖B.row j‖ ≤ ∑ _j : β, M_env * M_env :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul
        ((pi_norm_le_iff_of_nonneg hM).mpr fun h ↦ hA h j)
        ((pi_norm_le_iff_of_nonneg hM).mpr fun k ↦ hB j k) (norm_nonneg _) hM
    _ = Fintype.card β * M_env ^ 2 := by simp [sq]

/-- **Uniform entrywise envelope spectral-norm bound on `inexactErrorMatrix`**: if `0 ≤ M_env`
bounds all entries of `V, R, L, W`, then `‖E‖ ≤ (|κ_p| + |κ_q|) * ‖𝒞 - C_tilde‖ * M_env ^ 2`. -/
theorem l2_opNorm_inexactErrorMatrix_le_of_entry_le (mu : ι → 𝕜) (lam : ι' → 𝕜)
    {V : Matrix ι κ_q 𝕜} {R : Matrix κ_q ι' 𝕜} {L : Matrix ι κ_p 𝕜} {W : Matrix κ_p ι' 𝕜}
    (C_tilde : Matrix ι ι' 𝕜) {M_env : ℝ} (hM : 0 ≤ M_env)
    (hV : ∀ h j, ‖V h j‖ ≤ M_env) (hR : ∀ j k, ‖R j k‖ ≤ M_env)
    (hL : ∀ h j, ‖L h j‖ ≤ M_env) (hW : ∀ j k, ‖W j k‖ ≤ M_env) :
    ‖inexactErrorMatrix mu lam V R L W C_tilde‖ ≤
      (Fintype.card κ_p + Fintype.card κ_q : ℝ) * ‖cauchyDiffMatrix mu lam - C_tilde‖ *
        M_env ^ 2 :=
  (l2_opNorm_inexactErrorMatrix_le_sum mu lam V R L W C_tilde).trans
    ((mul_le_mul_of_nonneg_left
      (add_le_add (sum_col_mul_row_le hM V R hV hR) (sum_col_mul_row_le hM L W hL hW))
      (norm_nonneg _)).trans_eq (by ring))

private lemma norm_apply_le_sup {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β 𝕜) (a : α) (b : β) : ‖M a b‖ ≤ ‖fun i j ↦ M i j‖ :=
  (norm_le_pi_norm (fun j ↦ M a j) b).trans (norm_le_pi_norm (fun i j ↦ M i j) a)

/-- **Elementwise supremum-norm bound on `inexactErrorMatrix`** with envelope
`max (max ‖V‖_max ‖R‖_max) (max ‖L‖_max ‖W‖_max)`. -/
theorem l2_opNorm_inexactErrorMatrix_le_max_sup_sq (mu : ι → 𝕜) (lam : ι' → 𝕜)
    (V : Matrix ι κ_q 𝕜) (R : Matrix κ_q ι' 𝕜)
    (L : Matrix ι κ_p 𝕜) (W : Matrix κ_p ι' 𝕜) (C_tilde : Matrix ι ι' 𝕜) :
    ‖inexactErrorMatrix mu lam V R L W C_tilde‖ ≤
      (Fintype.card κ_p + Fintype.card κ_q : ℝ) * ‖cauchyDiffMatrix mu lam - C_tilde‖ *
        (max (max ‖fun h j ↦ V h j‖ ‖fun j k ↦ R j k‖)
          (max ‖fun h j ↦ L h j‖ ‖fun j k ↦ W j k‖)) ^ 2 := by
  set mVR := max ‖fun h j ↦ V h j‖ ‖fun j k ↦ R j k‖
  set mLW := max ‖fun h j ↦ L h j‖ ‖fun j k ↦ W j k‖
  exact l2_opNorm_inexactErrorMatrix_le_of_entry_le mu lam C_tilde (by positivity)
    (fun h j ↦ (norm_apply_le_sup V h j).trans ((le_max_left _ _).trans (le_max_left mVR mLW)))
    (fun j k ↦ (norm_apply_le_sup R j k).trans ((le_max_right _ _).trans (le_max_left mVR mLW)))
    (fun h j ↦ (norm_apply_le_sup L h j).trans ((le_max_left _ _).trans (le_max_right mVR mLW)))
    (fun j k ↦ (norm_apply_le_sup W j k).trans ((le_max_right _ _).trans (le_max_right mVR mLW)))

private lemma norm_apply_le_linfty {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β 𝕜) (a : α) (b : β) : ‖M a b‖ ≤ ‖fun i ↦ WithLp.toLp 1 (M i)‖ :=
  (PiLp.norm_apply_le (WithLp.toLp 1 (M a)) b).trans
    (norm_le_pi_norm (fun i ↦ WithLp.toLp 1 (M i)) a)

/-- **Row-`ℓ_1` sup-norm bound on `inexactErrorMatrix`** with envelope
`max (max ‖V‖_∞ ‖R‖_∞) (max ‖L‖_∞ ‖W‖_∞)` expressed via `WithLp 1` row norms. -/
theorem l2_opNorm_inexactErrorMatrix_le_max_linfty_sq (mu : ι → 𝕜) (lam : ι' → 𝕜)
    (V : Matrix ι κ_q 𝕜) (R : Matrix κ_q ι' 𝕜)
    (L : Matrix ι κ_p 𝕜) (W : Matrix κ_p ι' 𝕜) (C_tilde : Matrix ι ι' 𝕜) :
    ‖inexactErrorMatrix mu lam V R L W C_tilde‖ ≤
      (Fintype.card κ_p + Fintype.card κ_q : ℝ) * ‖cauchyDiffMatrix mu lam - C_tilde‖ *
        (max (max ‖fun h ↦ WithLp.toLp 1 (V h)‖ ‖fun j ↦ WithLp.toLp 1 (R j)‖)
          (max ‖fun h ↦ WithLp.toLp 1 (L h)‖ ‖fun j ↦ WithLp.toLp 1 (W j)‖)) ^ 2 := by
  set mVR := max ‖fun h ↦ WithLp.toLp 1 (V h)‖ ‖fun j ↦ WithLp.toLp 1 (R j)‖
  set mLW := max ‖fun h ↦ WithLp.toLp 1 (L h)‖ ‖fun j ↦ WithLp.toLp 1 (W j)‖
  exact l2_opNorm_inexactErrorMatrix_le_of_entry_le mu lam C_tilde (by positivity)
    (fun h j ↦ (norm_apply_le_linfty V h j).trans ((le_max_left _ _).trans (le_max_left mVR mLW)))
    (fun j k ↦ (norm_apply_le_linfty R j k).trans ((le_max_right _ _).trans (le_max_left mVR mLW)))
    (fun h j ↦ (norm_apply_le_linfty L h j).trans ((le_max_left _ _).trans (le_max_right mVR mLW)))
    (fun j k ↦ (norm_apply_le_linfty W j k).trans ((le_max_right _ _).trans (le_max_right mVR mLW)))

private lemma norm_apply_le_linftyOpNorm {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β 𝕜) (a : α) (b : β) :
    ‖M a b‖ ≤ @Norm.norm _ Matrix.linftyOpSeminormedAddCommGroup.toNorm M := by
  let _ : SeminormedAddCommGroup (Matrix α β 𝕜) := Matrix.linftyOpSeminormedAddCommGroup
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M a b‖₊ ≤ ∑ j : β, ‖M a j‖₊ :=
    Finset.single_le_sum (f := fun j : β ↦ ‖M a j‖₊) (fun _ _ ↦ zero_le) (Finset.mem_univ b)
  have h2 : (∑ j : β, ‖M a j‖₊) ≤ Finset.univ.sup fun i ↦ ∑ j : β, ‖M i j‖₊ :=
    Finset.le_sup (f := fun i ↦ ∑ j : β, ‖M i j‖₊) (Finset.mem_univ a)
  exact_mod_cast h1.trans h2

private lemma linftyOpNorm_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β 𝕜) :
    0 ≤ @Norm.norm _ Matrix.linftyOpSeminormedAddCommGroup.toNorm M := by
  let _ : SeminormedAddCommGroup (Matrix α β 𝕜) := Matrix.linftyOpSeminormedAddCommGroup
  exact norm_nonneg M

/-- **Canonical `Matrix.linftyOpSeminormedAddCommGroup` operator-norm bound on
`inexactErrorMatrix`** (Proposition 1, line 611): bounds `‖E‖` by
`(|κ_p| + |κ_q|) * ‖𝒞 - C_tilde‖ * max (max ‖V‖_∞ ‖R‖_∞) (max ‖L‖_∞ ‖W‖_∞) ^ 2`
using Mathlib's induced `L^∞` matrix operator norm. -/
theorem l2_opNorm_inexactErrorMatrix_le_max_linftyOpNorm_sq (mu : ι → 𝕜) (lam : ι' → 𝕜)
    (V : Matrix ι κ_q 𝕜) (R : Matrix κ_q ι' 𝕜)
    (L : Matrix ι κ_p 𝕜) (W : Matrix κ_p ι' 𝕜) (C_tilde : Matrix ι ι' 𝕜) :
    ‖inexactErrorMatrix mu lam V R L W C_tilde‖ ≤
      (Fintype.card κ_p + Fintype.card κ_q : ℝ) * ‖cauchyDiffMatrix mu lam - C_tilde‖ *
        (max
          (max (@Norm.norm _ Matrix.linftyOpSeminormedAddCommGroup.toNorm V)
            (@Norm.norm _ Matrix.linftyOpSeminormedAddCommGroup.toNorm R))
          (max (@Norm.norm _ Matrix.linftyOpSeminormedAddCommGroup.toNorm L)
            (@Norm.norm _ Matrix.linftyOpSeminormedAddCommGroup.toNorm W))) ^ 2 := by
  set nV : ℝ := @Norm.norm _ Matrix.linftyOpSeminormedAddCommGroup.toNorm V
  set nR : ℝ := @Norm.norm _ Matrix.linftyOpSeminormedAddCommGroup.toNorm R
  set nL : ℝ := @Norm.norm _ Matrix.linftyOpSeminormedAddCommGroup.toNorm L
  set nW : ℝ := @Norm.norm _ Matrix.linftyOpSeminormedAddCommGroup.toNorm W
  set mVR : ℝ := max nV nR
  set mLW : ℝ := max nL nW
  have hnn : 0 ≤ max mVR mLW := le_max_of_le_left (le_max_of_le_left (linftyOpNorm_nonneg V))
  exact l2_opNorm_inexactErrorMatrix_le_of_entry_le mu lam C_tilde hnn
    (fun h j ↦ (norm_apply_le_linftyOpNorm V h j).trans
      ((le_max_left _ _).trans (le_max_left mVR mLW)))
    (fun j k ↦ (norm_apply_le_linftyOpNorm R j k).trans
      ((le_max_right _ _).trans (le_max_left mVR mLW)))
    (fun h j ↦ (norm_apply_le_linftyOpNorm L h j).trans
      ((le_max_left _ _).trans (le_max_right mVR mLW)))
    (fun j k ↦ (norm_apply_le_linftyOpNorm W j k).trans
      ((le_max_right _ _).trans (le_max_right mVR mLW)))

end ErrorNormBounds

/-! ### 3. FLOP Complexity and Loewner HSS Closure (Proposition 1 and Remark 7) -/

section FlopComplexity

/-- Total scalar operation count for `hssApproxPencilMulVec`: forming
`(diagonal lam - x • 1) *ᵥ y` (`2 N`), `|κ_q| + |κ_p|` HSS branches (`G.fastMulVecFlops + 3 N`
each), plus `V *ᵥ (R *ᵥ y)` (`4 |κ_q| N`) and final vector addition (`N`). -/
def hssApproxPencilMulVecFlops (κ_q κ_p : Type*) [Fintype κ_q] [Fintype κ_p]
    {R ι : Type*} [Fintype ι] {m α β : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen R grp α β) : ℕ :=
  2 * Fintype.card ι +
    (Fintype.card κ_q + Fintype.card κ_p) * (G.fastMulVecFlops + 3 * Fintype.card ι) +
    4 * Fintype.card κ_q * Fintype.card ι + Fintype.card ι

/-- Definitional expansion of `hssApproxPencilMulVecFlops`. -/
theorem hssApproxPencilMulVecFlops_def (κ_q κ_p : Type*) [Fintype κ_q] [Fintype κ_p]
    {R ι : Type*} [Fintype ι] {m α β : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen R grp α β) :
    hssApproxPencilMulVecFlops κ_q κ_p G =
      2 * Fintype.card ι +
        (Fintype.card κ_q + Fintype.card κ_p) * (G.fastMulVecFlops + 3 * Fintype.card ι) +
        4 * Fintype.card κ_q * Fintype.card ι + Fintype.card ι := by rfl

/-- Closed-form expression for `hssApproxPencilMulVecFlops` via `G.diagEntryCount` and
`G.offDiagParamCount`. -/
theorem hssApproxPencilMulVecFlops_eq (κ_q κ_p : Type*) [Fintype κ_q] [Fintype κ_p]
    {R ι : Type*} [Fintype ι] {m α β : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen R grp α β) :
    hssApproxPencilMulVecFlops κ_q κ_p G =
      (Fintype.card κ_p + Fintype.card κ_q) *
          (2 * G.diagEntryCount + 2 * G.offDiagParamCount + m * (α + β) + 5 * Fintype.card ι) +
        (4 * Fintype.card κ_q + 3) * Fintype.card ι := by
  rw [hssApproxPencilMulVecFlops_def, G.fastMulVecFlops_eq]; ring

/-- **Linear `O((p + q) * (α + β + 1) * N)` FLOP complexity of `hssApproxPencilMulVec`**: under
bounded fiber sizes `|{i // grp i = s}| ≤ c * (α + β + 1)`, partition scaling
`m * (α + β) ≤ C * |ι|`, and `1 ≤ |κ_p| + |κ_q|`, the operation count is at most
`(2 * c + 3 * C + 16) * (|κ_p| + |κ_q|) * (α + β + 1) * |ι|`. -/
theorem hssApproxPencilMulVecFlops_le {κ_q κ_p R ι : Type*} [Fintype κ_q] [Fintype κ_p]
    [Fintype ι] {m α β c C : ℕ} {grp : ι → Fin m} (G : Matrix.HSSGen R grp α β)
    (hfib : ∀ s : Fin m, Fintype.card {i // grp i = s} ≤ c * (α + β + 1))
    (hm : m * (α + β) ≤ C * Fintype.card ι) (hpq : 1 ≤ Fintype.card κ_p + Fintype.card κ_q) :
    hssApproxPencilMulVecFlops κ_q κ_p G ≤
      (2 * c + 3 * C + 16) * (Fintype.card κ_p + Fintype.card κ_q) * (α + β + 1) *
        Fintype.card ι := by
  set pq := Fintype.card κ_p + Fintype.card κ_q
  set ab1 := α + β + 1
  set N := Fintype.card ι
  have hfast : G.fastMulVecFlops ≤ (2 * c + 3 * C + 6) * ab1 * N := G.fastMulVecFlops_le hfib hm
  have h1 : (Fintype.card κ_q + Fintype.card κ_p) * (G.fastMulVecFlops + 3 * N) ≤
      (2 * c + 3 * C + 9) * pq * ab1 * N := by
    have h3N : 3 * N ≤ 3 * ab1 * N := by dsimp [ab1]; nlinarith
    rw [Nat.add_comm (Fintype.card κ_q) (Fintype.card κ_p)]
    exact (Nat.mul_le_mul_left pq (Nat.add_le_add hfast h3N)).trans_eq (by ring)
  have h2 : 4 * Fintype.card κ_q * N ≤ 4 * pq * ab1 * N := by
    have hq : Fintype.card κ_q ≤ pq := Nat.le_add_left _ _
    have hab : 1 ≤ ab1 := Nat.le_add_left 1 (α + β)
    exact (show 4 * Fintype.card κ_q * N ≤ 4 * pq * (1 * N) by nlinarith).trans
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N hab)).trans_eq (by ring))
  have h3 : 3 * N ≤ 3 * pq * ab1 * N := by
    have hab : 1 ≤ pq * ab1 := Nat.one_le_iff_ne_zero.mpr (by dsimp [ab1]; positivity)
    simpa only [one_mul, mul_assoc] using Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right N hab)
  rw [hssApproxPencilMulVecFlops_def]; nlinarith

/-- Total scalar storage count for the HSS-accelerated Loewner approach (Footnote 1 and Table 2):
HSS parameters `G.diagEntryCount + G.offDiagParamCount` for `G`, the `2 * (|κ_q| + |κ_p|) * |ι|`
entries of the data matrices `V, R, L, W`, and the `2 * |ι|` diagonal entries of `Λ` and `M`. -/
def hssApproxStorageCount (κ_q κ_p : Type*) [Fintype κ_q] [Fintype κ_p]
    {R ι : Type*} [Fintype ι] {m α β : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen R grp α β) : ℕ :=
  G.diagEntryCount + G.offDiagParamCount +
    2 * (Fintype.card κ_q + Fintype.card κ_p) * Fintype.card ι + 2 * Fintype.card ι

/-- Definitional expansion of `hssApproxStorageCount`. -/
theorem hssApproxStorageCount_def (κ_q κ_p : Type*) [Fintype κ_q] [Fintype κ_p]
    {R ι : Type*} [Fintype ι] {m α β : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen R grp α β) :
    hssApproxStorageCount κ_q κ_p G =
      G.diagEntryCount + G.offDiagParamCount +
        2 * (Fintype.card κ_q + Fintype.card κ_p) * Fintype.card ι + 2 * Fintype.card ι := by rfl

/-- **Linear `O((α + β + p + q + 1) * N)` storage complexity (Table 2, line 691)**:
under bounded fiber sizes `|{i // grp i = s}| ≤ c * (α + β + 1)` and partition scaling
`m * (α + β) ≤ C * |ι|`, the storage count `hssApproxStorageCount κ_q κ_p G` is at most
`(c + C + 4) * (α + β + |κ_p| + |κ_q| + 1) * |ι|`. -/
theorem hssApproxStorageCount_le {κ_q κ_p R ι : Type*} [Fintype κ_q] [Fintype κ_p]
    [Fintype ι] {m α β c C : ℕ} {grp : ι → Fin m} (G : Matrix.HSSGen R grp α β)
    (hfib : ∀ s : Fin m, Fintype.card {i // grp i = s} ≤ c * (α + β + 1))
    (hm : m * (α + β) ≤ C * Fintype.card ι) :
    hssApproxStorageCount κ_q κ_p G ≤
      (c + C + 4) * (α + β + Fintype.card κ_p + Fintype.card κ_q + 1) * Fintype.card ι := by
  have hG : G.diagEntryCount + G.offDiagParamCount ≤
      (c + 2 + C) * (α + β + 1) * Fintype.card ι :=
    G.diagEntryCount_add_offDiagParamCount_le hfib hm
  rw [hssApproxStorageCount_def]
  have hle : (c + 2 + C) * (α + β + 1) + 2 * (Fintype.card κ_q + Fintype.card κ_p) + 2 ≤
      (c + C + 4) * (α + β + Fintype.card κ_p + Fintype.card κ_q + 1) := by nlinarith
  nlinarith

end FlopComplexity

section LoewnerHSSClosure

/-- Constructive `((p + q) * α, (p + q) * β)`-HSS generator for `G.toMatrix ⊙ (V * R - L * W)`. -/
def loewnerHSSGen {K ι : Type*} [CommRing K] {m α β q p : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen K grp α β) (V : Matrix ι (Fin q) K) (R : Matrix (Fin q) ι K)
    (L : Matrix ι (Fin p) K) (W : Matrix (Fin p) ι K) :
    Matrix.HSSGen K grp ((p + q) * α) ((p + q) * β) :=
  ((G.hadamardSumOuter V.col R.row).sub (G.hadamardSumOuter L.col W.row)).congrRank
    (by ring) (by ring)

/-- Definitional expansion of `loewnerHSSGen`. -/
theorem loewnerHSSGen_def {K ι : Type*} [CommRing K] {m α β q p : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen K grp α β) (V : Matrix ι (Fin q) K) (R : Matrix (Fin q) ι K)
    (L : Matrix ι (Fin p) K) (W : Matrix (Fin p) ι K) :
    loewnerHSSGen G V R L W =
      ((G.hadamardSumOuter V.col R.row).sub (G.hadamardSumOuter L.col W.row)).congrRank
        (by ring) (by ring) := by rfl

@[simp, grind =]
theorem toMatrix_loewnerHSSGen {K ι : Type*} [CommRing K] {m α β q p : ℕ} {grp : ι → Fin m}
    (G : Matrix.HSSGen K grp α β) (V : Matrix ι (Fin q) K) (R : Matrix (Fin q) ι K)
    (L : Matrix ι (Fin p) K) (W : Matrix (Fin p) ι K) :
    (loewnerHSSGen G V R L W).toMatrix = G.toMatrix ⊙ (V * R - L * W) := by
  rw [loewnerHSSGen_def, Matrix.HSSGen.toMatrix_congrRank, Matrix.HSSGen.toMatrix_sub,
    Matrix.HSSGen.toMatrix_hadamardSumOuter, Matrix.HSSGen.toMatrix_hadamardSumOuter,
    ← mul_eq_sum_vecMulVec_col_row V R, ← mul_eq_sum_vecMulVec_col_row L W, hadamard_sub]

/-- Exact error identity `loewnerMatrix - (loewnerHSSGen G V R L W).toMatrix = inexactErrorMatrix`.
-/
theorem loewnerMatrix_sub_toMatrix_loewnerHSSGen_eq_inexactErrorMatrix
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {m α β q p : ℕ} {grp : ι → Fin m}
    (mu lam : ι → K) (G : Matrix.HSSGen K grp α β) (V : Matrix ι (Fin q) K)
    (R : Matrix (Fin q) ι K) (L : Matrix ι (Fin p) K) (W : Matrix (Fin p) ι K) :
    loewnerMatrix mu lam V R L W - (loewnerHSSGen G V R L W).toMatrix =
      inexactErrorMatrix mu lam V R L W G.toMatrix := by
  rw [loewnerMatrix_eq_cauchy_hadamard, toMatrix_loewnerHSSGen, inexactErrorMatrix_eq_hadamard]
  ext h k; exact (sub_mul _ _ _).symm

section NormClosure

open scoped Matrix.Norms.L2Operator

/-- Spectral-norm approximation bound for `loewnerHSSGen`. -/
theorem l2_opNorm_loewnerMatrix_sub_loewnerHSSGen_le_sum
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {m α β q p : ℕ} {grp : ι → Fin m}
    (mu lam : ι → 𝕜) (G : Matrix.HSSGen 𝕜 grp α β) (V : Matrix ι (Fin q) 𝕜)
    (R : Matrix (Fin q) ι 𝕜) (L : Matrix ι (Fin p) 𝕜) (W : Matrix (Fin p) ι 𝕜) :
    ‖loewnerMatrix mu lam V R L W - (loewnerHSSGen G V R L W).toMatrix‖ ≤
      ‖cauchyDiffMatrix mu lam - G.toMatrix‖ *
        ((∑ j : Fin q, ‖V.col j‖ * ‖R.row j‖) + ∑ j : Fin p, ‖L.col j‖ * ‖W.row j‖) := by
  rw [loewnerMatrix_sub_toMatrix_loewnerHSSGen_eq_inexactErrorMatrix]
  exact l2_opNorm_inexactErrorMatrix_le_sum mu lam V R L W G.toMatrix

end NormClosure

/-- `(loewnerHSSGen G V R L W).toMatrix` has block HSS cut rank at most `((p+q)α, (p+q)β)`. -/
theorem isHSSBlockRankLe_loewnerHSSGen {K ι : Type*} [Field K] [Fintype ι]
    {m α β q p : ℕ} {grp : ι → Fin m} (G : Matrix.HSSGen K grp α β)
    (V : Matrix ι (Fin q) K) (R : Matrix (Fin q) ι K)
    (L : Matrix ι (Fin p) K) (W : Matrix (Fin p) ι K) :
    Matrix.IsHSSBlockRankLe grp ((p + q) * α) ((p + q) * β) (loewnerHSSGen G V R L W).toMatrix :=
  (loewnerHSSGen G V R L W).isHSSBlockRankLe_toMatrix

/-- **Inverse HSS preservation for the HSS Loewner approximation** (Subsection 3.3, Remark 7):
if `(loewnerHSSGen G V R L W).toMatrix` is invertible, its inverse admits a
`((p + q) * α, (p + q) * β)`-HSS generator `G_inv`. -/
theorem exists_inv_loewnerHSSGen {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {m α β q p : ℕ} {grp : ι → Fin m} (G : Matrix.HSSGen K grp α β)
    (V : Matrix ι (Fin q) K) (R : Matrix (Fin q) ι K)
    (L : Matrix ι (Fin p) K) (W : Matrix (Fin p) ι K)
    (hUnit : IsUnit (loewnerHSSGen G V R L W).toMatrix) :
    ∃ G_inv : Matrix.HSSGen K grp ((p + q) * α) ((p + q) * β),
      G_inv.toMatrix = (loewnerHSSGen G V R L W).toMatrix⁻¹ ∧
      ∀ y : ι → K, G_inv.fastMulVec y = (loewnerHSSGen G V R L W).toMatrix⁻¹ *ᵥ y := by
  obtain ⟨G_inv, hG_inv⟩ := (loewnerHSSGen G V R L W).exists_inv hUnit
  exact ⟨G_inv, hG_inv, fun y ↦ by rw [G_inv.fastMulVec_eq_mulVec, hG_inv]⟩

/-- **Linear `O((p + q) * (α + β + 1) * N)` FLOP complexity for inverse Loewner HSS matvecs**
(Subsection 3.3, Remark 7, line 665): when `(loewnerHSSGen G V R L W).toMatrix` is invertible,
under Definition 1's diagonal-block fiber bound for the `((p + q) * α, (p + q) * β)`-HSS rank,
`|{i // grp i = s}| ≤ c * ((p + q) * (α + β) + 1)`, partition scaling
`m * ((p + q) * (α + β)) ≤ C * |ι|`, and `1 ≤ p + q`, the inverse generator `G_inv` applies
`(loewnerHSSGen G V R L W).toMatrix⁻¹ *ᵥ y` in at most
`(2 * c + 3 * C + 6) * (p + q) * (α + β + 1) * |ι|` scalar operations. -/
theorem exists_inv_loewnerHSSGen_flops_le {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {m α β q p c C : ℕ} {grp : ι → Fin m} (G : Matrix.HSSGen K grp α β)
    (V : Matrix ι (Fin q) K) (R : Matrix (Fin q) ι K)
    (L : Matrix ι (Fin p) K) (W : Matrix (Fin p) ι K)
    (hUnit : IsUnit (loewnerHSSGen G V R L W).toMatrix)
    (hfib : ∀ s : Fin m, Fintype.card {i // grp i = s} ≤ c * ((p + q) * (α + β) + 1))
    (hm : m * ((p + q) * (α + β)) ≤ C * Fintype.card ι) (hpq : 1 ≤ p + q) :
    ∃ G_inv : Matrix.HSSGen K grp ((p + q) * α) ((p + q) * β),
      G_inv.toMatrix = (loewnerHSSGen G V R L W).toMatrix⁻¹ ∧
      (∀ y : ι → K, G_inv.fastMulVec y = (loewnerHSSGen G V R L W).toMatrix⁻¹ *ᵥ y) ∧
      G_inv.fastMulVecFlops ≤
        (2 * c + 3 * C + 6) * (p + q) * (α + β + 1) * Fintype.card ι := by
  obtain ⟨G_inv, hG_inv, hfast⟩ := exists_inv_loewnerHSSGen G V R L W hUnit
  have hrk : (p + q) * α + (p + q) * β + 1 ≤ (p + q) * (α + β + 1) := by nlinarith
  have hfib' : ∀ s : Fin m,
      Fintype.card {i // grp i = s} ≤ c * ((p + q) * α + (p + q) * β + 1) := fun s ↦
    (hfib s).trans_eq (by ring)
  have hm' : m * ((p + q) * α + (p + q) * β) ≤ C * Fintype.card ι := by
    have heq : (p + q) * α + (p + q) * β = (p + q) * (α + β) := by ring
    rwa [heq]
  have hflops : G_inv.fastMulVecFlops ≤
      (2 * c + 3 * C + 6) * (p + q) * (α + β + 1) * Fintype.card ι :=
    (G_inv.fastMulVecFlops_le hfib' hm').trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrk)).trans_eq (by ring))
  exact ⟨G_inv, hG_inv, hfast, hflops⟩

end LoewnerHSSClosure

end InexactHSS

/-! ### 4. Normalized Response Error and Galerkin–ADI Sylvester Residual -/

section ErrorAndResidualMetrics

section NormalizedResponseError

variable {ι κ_p κ_q 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ_p] [Fintype κ_q]

/-- Relative Frobenius (`ℋ₂`-type) frequency-response error between measured transfer matrices
`H_meas` and reduced-model evaluations `H_mod` over sample index set `ι`. -/
noncomputable def normalizedResponseError (H_meas H_mod : ι → Matrix κ_p κ_q 𝕜) : ℝ :=
  Real.sqrt
    ((∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖H_meas j r c - H_mod j r c‖ ^ 2) /
      (∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖H_meas j r c‖ ^ 2))

/-- Definitional expansion of `normalizedResponseError`. -/
theorem normalizedResponseError_def (H_meas H_mod : ι → Matrix κ_p κ_q 𝕜) :
    normalizedResponseError H_meas H_mod =
      Real.sqrt
        ((∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖H_meas j r c - H_mod j r c‖ ^ 2) /
          (∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖H_meas j r c‖ ^ 2)) := by rfl

private lemma frobenius_norm_sq_eq_sum (M : Matrix κ_p κ_q 𝕜) :
    (@Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm M) ^ 2 =
      ∑ r : κ_p, ∑ c : κ_q, ‖M r c‖ ^ 2 := by
  let _ : SeminormedAddCommGroup (Matrix κ_p κ_q 𝕜) := Matrix.frobeniusSeminormedAddCommGroup
  have h : ‖M‖ = Real.sqrt (∑ r : κ_p, ∑ c : κ_q, ‖M r c‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
  rw [h, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Frobenius-norm ratio representation of `normalizedResponseError`. -/
theorem normalizedResponseError_eq_div_frobenius (H_meas H_mod : ι → Matrix κ_p κ_q 𝕜) :
    normalizedResponseError H_meas H_mod =
      Real.sqrt
        ((∑ j : ι, (@Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
            (H_meas j - H_mod j)) ^ 2) /
          (∑ j : ι, (@Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
            (H_meas j)) ^ 2)) := by
  rw [normalizedResponseError_def]
  simp_rw [frobenius_norm_sq_eq_sum, Matrix.sub_apply]

/-- `normalizedResponseError` is always nonnegative. -/
theorem normalizedResponseError_nonneg (H_meas H_mod : ι → Matrix κ_p κ_q 𝕜) :
    0 ≤ normalizedResponseError H_meas H_mod :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem normalizedResponseError_self (H_meas : ι → Matrix κ_p κ_q 𝕜) :
    normalizedResponseError H_meas H_meas = 0 := by
  simp [normalizedResponseError_def]

/-- Under positive measurement energy `0 < ∑ j, ∑ r, ∑ c, ‖H_meas j r c‖ ^ 2`,
`normalizedResponseError H_meas H_mod = 0` if and only if `H_mod = H_meas`. -/
theorem normalizedResponseError_eq_zero_iff {H_meas H_mod : ι → Matrix κ_p κ_q 𝕜}
    (hpos : 0 < ∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖H_meas j r c‖ ^ 2) :
    normalizedResponseError H_meas H_mod = 0 ↔ H_mod = H_meas := by
  have hnum_nn : 0 ≤ ∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖H_meas j r c - H_mod j r c‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [normalizedResponseError_def, Real.sqrt_eq_zero (div_nonneg hnum_nn hpos.le),
    div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ funext fun j ↦ Matrix.ext fun r c ↦ ?_, fun h j _ ↦ by subst h; simp⟩
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp (h j (Finset.mem_univ j)) r
    (Finset.mem_univ r)
  have hrc := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hj c
    (Finset.mem_univ c)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hrc))).symm

/-- Perturbation triangle inequality for `normalizedResponseError` when replacing an exact model
`H_mod₁` by a perturbed model `H_mod₂`. -/
theorem normalizedResponseError_le_add (H_meas H_mod₁ H_mod₂ : ι → Matrix κ_p κ_q 𝕜) :
    normalizedResponseError H_meas H_mod₂ ≤
      normalizedResponseError H_meas H_mod₁ +
        Real.sqrt
          ((∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖H_mod₁ j r c - H_mod₂ j r c‖ ^ 2) /
            (∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖H_meas j r c‖ ^ 2)) := by
  let vec (H : ι → Matrix κ_p κ_q 𝕜) : EuclideanSpace 𝕜 (ι × κ_p × κ_q) :=
    WithLp.toLp 2 fun p ↦ H p.1 p.2.1 p.2.2
  have hnorm (A B : ι → Matrix κ_p κ_q 𝕜) :
      Real.sqrt (∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖A j r c - B j r c‖ ^ 2) =
        ‖vec A - vec B‖ := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _]; rfl
  set D := ∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖H_meas j r c‖ ^ 2
  have hnn (A B : ι → Matrix κ_p κ_q 𝕜) :
      0 ≤ ∑ j : ι, ∑ r : κ_p, ∑ c : κ_q, ‖A j r c - B j r c‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [normalizedResponseError_def, normalizedResponseError_def,
    Real.sqrt_div (hnn H_meas H_mod₂), Real.sqrt_div (hnn H_meas H_mod₁),
    Real.sqrt_div (hnn H_mod₁ H_mod₂), hnorm H_meas H_mod₂, hnorm H_meas H_mod₁,
    hnorm H_mod₁ H_mod₂, ← add_div]
  have htri : ‖vec H_meas - vec H_mod₂‖ ≤ ‖vec H_meas - vec H_mod₁‖ + ‖vec H_mod₁ - vec H_mod₂‖ :=
    (sub_add_sub_cancel (vec H_meas) (vec H_mod₁) (vec H_mod₂)) ▸
      norm_add_le (vec H_meas - vec H_mod₁) (vec H_mod₁ - vec H_mod₂)
  exact div_le_div_of_nonneg_right htri (Real.sqrt_nonneg D)

end NormalizedResponseError

section GalerkinResidual

variable {ι ι' κ_q κ_p : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype κ_q] [Fintype κ_p]

/-- Sylvester residual `diagonal mu * X_approx - X_approx * diagonal lam - V * R + L * W` of an
approximate Loewner matrix `X_approx` (such as a low-rank Galerkin–ADI iterate `P_k L_k Q_kᴴ`). -/
def galerkinSylvesterResidual {K : Type*} [Ring K]
    (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
    (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (X_approx : Matrix ι ι' K) : Matrix ι ι' K :=
  Matrix.diagonal mu * X_approx - X_approx * Matrix.diagonal lam - V * R + L * W

/-- Definitional expansion of `galerkinSylvesterResidual`. -/
theorem galerkinSylvesterResidual_def {K : Type*} [Ring K]
    (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
    (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (X_approx : Matrix ι ι' K) :
    galerkinSylvesterResidual mu lam V R L W X_approx =
      Matrix.diagonal mu * X_approx - X_approx * Matrix.diagonal lam - V * R + L * W := by rfl

@[simp, grind =]
theorem galerkinSylvesterResidual_apply {K : Type*} [Ring K]
    (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
    (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (X_approx : Matrix ι ι' K) (h : ι) (k : ι') :
    galerkinSylvesterResidual mu lam V R L W X_approx h k =
      mu h * X_approx h k - X_approx h k * lam k - (V * R) h k + (L * W) h k := by
  simp [galerkinSylvesterResidual_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Under `∀ h k, mu h ≠ lam k`, the Sylvester residual of `X_approx` equals the Sylvester operator
applied to the approximation error `X_approx - loewnerMatrix mu lam V R L W`. -/
theorem galerkinSylvesterResidual_eq_sylvester_sub {K : Type*} [Field K]
    {mu : ι → K} {lam : ι' → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K)
    (X_approx : Matrix ι ι' K) :
    galerkinSylvesterResidual mu lam V R L W X_approx =
      Matrix.diagonal mu * (X_approx - loewnerMatrix mu lam V R L W) -
        (X_approx - loewnerMatrix mu lam V R L W) * Matrix.diagonal lam := by
  have hsylv := sylvester_loewnerMatrix hdisj V R L W
  rw [galerkinSylvesterResidual_def, Matrix.mul_sub, Matrix.sub_mul]
  calc
    Matrix.diagonal mu * X_approx - X_approx * Matrix.diagonal lam - V * R + L * W
      = Matrix.diagonal mu * X_approx - X_approx * Matrix.diagonal lam - (V * R - L * W) := by abel
    _ = Matrix.diagonal mu * X_approx - X_approx * Matrix.diagonal lam -
          (Matrix.diagonal mu * loewnerMatrix mu lam V R L W -
            loewnerMatrix mu lam V R L W * Matrix.diagonal lam) := by rw [hsylv]
    _ = Matrix.diagonal mu * X_approx - Matrix.diagonal mu * loewnerMatrix mu lam V R L W -
          (X_approx * Matrix.diagonal lam -
            loewnerMatrix mu lam V R L W * Matrix.diagonal lam) := by abel

/-- Under `∀ h k, mu h ≠ lam k`, the exact Loewner matrix has zero Sylvester residual. -/
theorem galerkinSylvesterResidual_loewnerMatrix {K : Type*} [Field K]
    {mu : ι → K} {lam : ι' → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    galerkinSylvesterResidual mu lam V R L W (loewnerMatrix mu lam V R L W) = 0 := by
  rw [galerkinSylvesterResidual_eq_sylvester_sub hdisj, sub_self, Matrix.mul_zero,
    Matrix.zero_mul, sub_self]

/-- Entrywise error-to-residual norm relation over a normed field under `∀ h k, mu h ≠ lam k`. -/
theorem norm_sub_loewnerMatrix_apply_eq_div {K : Type*} [NormedField K]
    {mu : ι → K} {lam : ι' → K} (hdisj : ∀ h k, mu h ≠ lam k)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K)
    (X_approx : Matrix ι ι' K) (h : ι) (k : ι') :
    ‖(X_approx - loewnerMatrix mu lam V R L W) h k‖ =
      ‖galerkinSylvesterResidual mu lam V R L W X_approx h k‖ / ‖mu h - lam k‖ := by
  have hhk := congr_fun (congr_fun
    (galerkinSylvesterResidual_eq_sylvester_sub hdisj V R L W X_approx) h) k
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hhk
  have hfac : galerkinSylvesterResidual mu lam V R L W X_approx h k =
      (mu h - lam k) * (X_approx h k - loewnerMatrix mu lam V R L W h k) := by rw [hhk]; ring
  have hne : ‖mu h - lam k‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hdisj h k))
  rw [Matrix.sub_apply, hfac, norm_mul, mul_div_cancel_left₀ _ hne]

end GalerkinResidual

end ErrorAndResidualMetrics

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness (`p = q = 2`, `N = 4` over `ℂ`) -/

section Witness

private def mapHSSGen {R S I : Type*} [Semiring R] [Semiring S] {m α β : ℕ} {grp : I → Fin m}
    (f : R →+* S) (G : Matrix.HSSGen R grp α β) : Matrix.HSSGen S grp α β where
  diagBlock s := (G.diagBlock s).map f
  subColGen s := (G.subColGen s).map f
  subTransGen s := (G.subTransGen s).map f
  subRowGen s := (G.subRowGen s).map f
  supColGen s := (G.supColGen s).map f
  supTransGen s := (G.supTransGen s).map f
  supRowGen s := (G.supRowGen s).map f

private lemma map_subdiagTrans {R S : Type*} [Semiring R] [Semiring S] {m α : ℕ}
    (f : R →+* S) (W : Fin m → Matrix (Fin α) (Fin α) R) (t s : Fin m) :
    Matrix.subdiagTrans (fun r ↦ (W r).map f) t s = (Matrix.subdiagTrans W t s).map f := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, s.val = d := ⟨s.val, rfl⟩
  induction d generalizing s with
  | zero =>
    rw [Matrix.subdiagTrans_of_le _ (by omega), Matrix.subdiagTrans_of_le _ (by omega)]
    ext a b; simp [Matrix.one_apply]
  | succ d ih =>
    by_cases hle : s.val ≤ t.val + 1
    · rw [Matrix.subdiagTrans_of_le _ hle, Matrix.subdiagTrans_of_le _ hle]
      ext a b; simp [Matrix.one_apply]
    · let s' : Fin m := ⟨d, by omega⟩
      have hts' : t < s' := by change t.val < d; omega
      rw [Matrix.subdiagTrans_step_right _ hts' hd, Matrix.subdiagTrans_step_right _ hts' hd,
        ih s' rfl, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul]; rfl

private lemma map_supdiagTrans {R S : Type*} [CommSemiring R] [CommSemiring S] {m β : ℕ}
    (f : R →+* S) (B : Fin m → Matrix (Fin β) (Fin β) R) (s t : Fin m) :
    Matrix.supdiagTrans (fun r ↦ (B r).map f) s t = (Matrix.supdiagTrans B s t).map f := by
  have hB : (fun r ↦ (B r)ᵀᵀ) = B := funext fun r ↦ Matrix.transpose_transpose (B r)
  have htr : (fun r ↦ ((B r).map f)ᵀ) = fun r ↦ (B r)ᵀ.map f := funext fun _ ↦ by ext; rfl
  rw [← Matrix.transpose_transpose (Matrix.supdiagTrans _ s t), Matrix.transpose_supdiagTrans,
    htr, map_subdiagTrans, ← Matrix.transpose_map, Matrix.transpose_subdiagTrans, hB]

private lemma toMatrix_mapHSSGen {R S I : Type*} [CommSemiring R] [CommSemiring S]
    {m α β : ℕ} {grp : I → Fin m} (f : R →+* S) (G : Matrix.HSSGen R grp α β) :
    (mapHSSGen f G).toMatrix = G.toMatrix.map f := by
  ext i j
  rcases lt_trichotomy (grp i) (grp j) with hij | hij | hij
  · rw [(mapHSSGen f G).toMatrix_apply_of_gt hij, Matrix.map_apply, G.toMatrix_apply_of_gt hij]
    dsimp [mapHSSGen]; rw [map_supdiagTrans]; simp [Matrix.mul_apply]
  · rw [(mapHSSGen f G).toMatrix_apply_eq hij, Matrix.map_apply, G.toMatrix_apply_eq hij]; rfl
  · rw [(mapHSSGen f G).toMatrix_apply_of_lt hij, Matrix.map_apply, G.toMatrix_apply_of_lt hij]
    dsimp [mapHSSGen]; rw [map_subdiagTrans]; simp [Matrix.mul_apply]

/-- **Intended-domain joint non-vacuity witness** (`p = 2, q = 2, N = 4` over `ℂ`): exhibits
conjugate-paired imaginary frequencies `mu, lam : Fin 4 → ℂ`, nonzero MIMO tangential blocks
`V, R, L, W`, and a genuine `(1, 1)`-HSS generator `G : Matrix.HSSGen ℂ Matrix.hssFin4Grp 1 1`
with off-diagonal cut rank `1`, jointly verifying nonzero invertible Loewner and shifted Loewner
matrices, the HSS inexact matrix-vector product, the rank bound, linear FLOP complexity, and
invertible `(4, 4)`-HSS Loewner approximation closure. -/
theorem mimo_fin_four_hss_loewner_witness :
    ∃ (mu lam : Fin 4 → ℂ) (V : Matrix (Fin 4) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 4) ℂ)
      (L : Matrix (Fin 4) (Fin 2) ℂ) (W : Matrix (Fin 2) (Fin 4) ℂ)
      (G : Matrix.HSSGen ℂ Matrix.hssFin4Grp 1 1),
      (∀ h, (mu h).re = 0) ∧ (∀ k, (lam k).re = 0) ∧
      (∀ h, star (mu (pairPerm 2 h)) = mu h) ∧ (∀ k, star (lam (pairPerm 2 k)) = lam k) ∧
      (∀ h k, mu h ≠ lam k) ∧ V ≠ 0 ∧ R ≠ 0 ∧ L ≠ 0 ∧ W ≠ 0 ∧
      loewnerMatrix mu lam V R L W ≠ 0 ∧ shiftedLoewnerMatrix mu lam V R L W ≠ 0 ∧
      IsUnit (loewnerMatrix mu lam V R L W) ∧
      (G.toMatrix.submatrix (Subtype.val : {i // (0 : Fin 2) < Matrix.hssFin4Grp i} → Fin 4)
        (Subtype.val : {j // Matrix.hssFin4Grp j ≤ (0 : Fin 2)} → Fin 4)).rank = 1 ∧
      (∀ (x : ℂ) y, (shiftedLoewnerMatrix mu lam V R L W - x • loewnerMatrix mu lam V R L W) *ᵥ y =
        hssApproxPencilMulVec lam V R L W G x y +
          inexactErrorMatrix mu lam V R L W G.toMatrix *ᵥ
            ((Matrix.diagonal lam - x • 1) *ᵥ y)) ∧
      (∀ (x : ℂ), (shiftedLoewnerMatrix mu lam V R L W - x • loewnerMatrix mu lam V R L W).rank ≤
        2 * (Fintype.card (Fin 2) + Fintype.card (Fin 2)) * (cauchyDiffMatrix mu lam).rank) ∧
      hssApproxPencilMulVecFlops (Fin 2) (Fin 2) G ≤
        (2 * 2 + 3 * 1 + 16) * (Fintype.card (Fin 2) + Fintype.card (Fin 2)) * (1 + 1 + 1) *
          Fintype.card (Fin 4) ∧
      IsUnit (loewnerHSSGen G V R L W).toMatrix ∧
      ∃ G_inv : Matrix.HSSGen ℂ Matrix.hssFin4Grp ((2 + 2) * 1) ((2 + 2) * 1),
        G_inv.toMatrix = (loewnerHSSGen G V R L W).toMatrix⁻¹ ∧
        ∀ y : Fin 4 → ℂ, G_inv.fastMulVec y = (loewnerHSSGen G V R L W).toMatrix⁻¹ *ᵥ y := by
  let ω : Fin (2 * 2) → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hpos : ∀ i : Fin (2 * 2), 0 < ω i := fun i ↦ by dsimp [ω]; positivity
  have hinj : Function.Injective ω := fun i j hij ↦ by
    dsimp [ω] at hij; exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  let mu : Fin 4 → ℂ := halfHalfLeftFreq ω
  let lam : Fin 4 → ℂ := halfHalfRightFreq ω
  have hdisj : ∀ h k : Fin 4, mu h ≠ lam k := halfHalfLeftFreq_ne_halfHalfRightFreq hpos hinj
  let V : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 2 else 1
  let R : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of fun _ _ ↦ 1
  let L : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let W : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of fun _ _ ↦ 1
  have hVRLW : V * R - L * W = Matrix.of (1 : Fin 4 → Fin 4 → ℂ) := by
    ext h k; simp [V, R, L, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hL_eq_C : loewnerMatrix mu lam V R L W = cauchyDiffMatrix mu lam := by
    rw [loewnerMatrix_eq_cauchy_hadamard, hVRLW]; ext h k; simp
  have hC_unit : IsUnit (cauchyDiffMatrix mu lam) := (isUnit_cauchyDiffMatrix_iff hdisj).mpr
    ⟨injective_halfHalfLeftFreq hpos hinj, injective_halfHalfRightFreq hpos hinj⟩
  have hL_unit : IsUnit (loewnerMatrix mu lam V R L W) := hL_eq_C ▸ hC_unit
  have hL_ne : loewnerMatrix mu lam V R L W ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun (hL_eq_C.symm.trans h0) 0) 0
    simp only [cauchyDiffMatrix_apply, Matrix.zero_apply, inv_eq_zero, sub_eq_zero] at h00
    exact hdisj 0 0 h00
  have hS_ne : shiftedLoewnerMatrix mu lam V R L W ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    have hmu0 : mu 0 = Complex.I * 3 :=
      (halfHalfLeftFreq_two_mul (m := 2) (r := 0) (by omega) ω).trans (by dsimp [ω]; norm_num)
    have hlam0 : lam 0 = Complex.I * 1 :=
      (halfHalfRightFreq_two_mul (m := 2) (r := 0) (by omega) ω).trans (by dsimp [ω]; norm_num)
    have hVR00 : (V * R) 0 0 = 3 := by simp [V, R, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hLW00 : (L * W) 0 0 = 2 := by simp [L, W, Matrix.mul_apply]
    rw [shiftedLoewnerMatrix_apply, Matrix.zero_apply, hmu0, hlam0, hVR00, hLW00] at h00
    have hsub : Complex.I * 3 - Complex.I * 1 = 2 * Complex.I := by ring
    have hnum : Complex.I * 3 * 3 - Complex.I * 1 * 2 = 7 * Complex.I := by ring
    rw [hsub, hnum, mul_div_mul_right _ _ Complex.I_ne_zero] at h00; norm_num at h00
  let G : Matrix.HSSGen ℂ Matrix.hssFin4Grp 1 1 :=
    mapHSSGen (algebraMap ℚ ℂ) Matrix.hssFin4WitnessGen
  have hG_mat : G.toMatrix = Matrix.hssFin4WitnessGen.toMatrix.map (algebraMap ℚ ℂ) :=
    toMatrix_mapHSSGen (algebraMap ℚ ℂ) Matrix.hssFin4WitnessGen
  have hG_cut :
      (G.toMatrix.submatrix (Subtype.val : {i // (0 : Fin 2) < Matrix.hssFin4Grp i} → Fin 4)
        (Subtype.val : {j // Matrix.hssFin4Grp j ≤ (0 : Fin 2)} → Fin 4)).rank = 1 := by
    rw [hG_mat]
    change ((Matrix.hssFin4WitnessGen.toMatrix.submatrix _ _).map (algebraMap ℚ ℂ)).rank = 1
    rw [Matrix.rank_map, Matrix.rank_cut_subdiag_hssFin4WitnessGen]
  have hG_unit : IsUnit G.toMatrix := by
    rw [hG_mat, ← RingHom.mapMatrix_apply]
    exact Matrix.isUnit_toMatrix_hssFin4WitnessGen.map (RingHom.mapMatrix (algebraMap ℚ ℂ))
  have hLHSS_unit : IsUnit (loewnerHSSGen G V R L W).toMatrix := by
    have hLHSS_eq : (loewnerHSSGen G V R L W).toMatrix = G.toMatrix := by
      rw [toMatrix_loewnerHSSGen, hVRLW]; ext h k; simp
    exact hLHSS_eq ▸ hG_unit
  have hflops := hssApproxPencilMulVecFlops_le (κ_q := Fin 2) (κ_p := Fin 2) G (c := 2) (C := 1)
    (fun _ ↦ (Fintype.card_subtype_le _).trans (by decide)) (by decide) (by decide)
  exact ⟨mu, lam, V, R, L, W, G,
    re_halfHalfLeftFreq ω, re_halfHalfRightFreq ω,
    star_halfHalfLeftFreq_pairPerm ω, star_halfHalfRightFreq_pairPerm ω, hdisj,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; norm_num [V] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; norm_num [R] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; norm_num [L] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; norm_num [W] at this,
    hL_ne, hS_ne, hL_unit, hG_cut,
    fun x y ↦ shiftedLoewnerMatrix_sub_smul_mulVec_eq_hssApprox_add_error hdisj V R L W G x y,
    fun x ↦ rank_shiftedLoewnerMatrix_sub_smul_le mu lam V R L W x,
    hflops, hLHSS_unit, exists_inv_loewnerHSSGen G V R L W hLHSS_unit⟩

end Witness

end Papers.arxiv_2103_07146
