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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2103_03603.Defs

/-!
# Generalized Euclidean Distance Matrices: Null Space and Column Space

This module formalizes Section 2.3 (Null space of a generalized Euclidean distance matrix) of
R. Balaji, R. B. Bapat, and Shivani Goel, *Generalized Euclidean distance matrices*
(`arXiv:2103.03603v2`), under standard Lean axioms.

## Main declarations

* **Action of `gedm` and kernel inclusion in `onesOrthogonal`**:
  `gedm_mulVec`, `ker_gedm_le_onesOrthogonal`, `IsGEDM.ker_mulVecLin_le_onesOrthogonal`,
  `IsGEDM.ker_transpose_mulVecLin_le_onesOrthogonal`.
* **Non-membership of `onesVec` in the null space and concrete `3 × 3` counterexamples**:
  `IsGEDM.onesVec_notMem_ker`, `IsGEDM.onesVec_notMem_ker_transpose`,
  `onesVec_notMem_ker_exampleGEDM`, `onesVec_notMem_ker_transpose_exampleGEDM`,
  `gedm_one_three_example_mulVec_onesVec`, `transpose_gedm_one_three_example_mulVec_onesVec`.
* **Column-space membership of `onesVec` and Moore–Penrose projector identities**:
  `IsGEDM.onesVec_mem_range`, `IsGEDM.onesVec_mem_range_transpose`,
  `IsGEDM.onesVec_mem_range_inf_range_transpose`,
  `IsGEDM.mul_pinv_mulVec_onesVec`, `IsGEDM.mulVec_pinv_onesVec`,
  `IsGEDM.vecMul_onesVec_mul_pinv`, `IsGEDM.pinv_mul_mulVec_onesVec`,
  `IsGEDM.pinv_mulVec_mulVec_onesVec`, `IsGEDM.vecMul_onesVec_pinv_mul`.
* **Vanishing of `1ᵀ D† 1` and kernel characterizations**:
  `IsGEDM.onesVec_dotProduct_pinv_onesVec_eq_zero_iff`,
  `IsGEDM.onesVec_dotProduct_pinv_onesVec_eq_zero_iff_transpose`,
  `mem_ker_gedm_iff`, `ker_gedm_transpose_eq_ker_gedm`, `IsGEDM.ker_transpose_eq_ker`,
  `onesVec_dotProduct_pinv_gedm_onesVec_ne_zero_iff_ker_eq`,
  `onesVec_dotProduct_pinv_gedm_onesVec_ne_zero_iff`.
* **Parameter invariance of the null space, nullity, and rank**:
  `gedm_one_one_eq`, `ker_gedm_eq_ker_gedm_one_one`, `ker_gedm_eq_ker_symmModel`,
  `nullity_gedm_eq_nullity_gedm_one_one`, `rank_gedm_eq_rank_gedm_one_one`,
  `rank_gedm_eq_rank_symmModel`.

## Source correspondence

* Section 2 standing setup (`\label{D}`) and Section 2.3 Theorem 2.5 (`\label{nuld}`):
  `gedm_mulVec`, `ker_gedm_le_onesOrthogonal`, `IsGEDM.ker_mulVecLin_le_onesOrthogonal`,
  `IsGEDM.onesVec_notMem_ker`, `onesVec_notMem_ker_exampleGEDM`,
  `gedm_one_three_example_mulVec_onesVec`.
* Section 2.3 Corollary 2.6:
  `IsGEDM.ker_transpose_mulVecLin_le_onesOrthogonal`, `IsGEDM.onesVec_notMem_ker_transpose`,
  `onesVec_notMem_ker_transpose_exampleGEDM`, `transpose_gedm_one_three_example_mulVec_onesVec`.
* Section 2.3 Corollary 2.7 (`\label{range}`):
  `IsGEDM.onesVec_mem_range`, `IsGEDM.onesVec_mem_range_transpose`,
  `IsGEDM.onesVec_mem_range_inf_range_transpose`, `IsGEDM.mul_pinv_mulVec_onesVec`,
  `IsGEDM.mulVec_pinv_onesVec`, `IsGEDM.vecMul_onesVec_mul_pinv`,
  `IsGEDM.pinv_mul_mulVec_onesVec`, `IsGEDM.pinv_mulVec_mulVec_onesVec`,
  `IsGEDM.vecMul_onesVec_pinv_mul`.
* Section 2.3 Corollary 2.8 (`\label{1'D1=0}`):
  `IsGEDM.onesVec_dotProduct_pinv_onesVec_eq_zero_iff`,
  `IsGEDM.onesVec_dotProduct_pinv_onesVec_eq_zero_iff_transpose`.
* Section 2.3 Corollary 2.9 (`\label{cor5}`):
  `mem_ker_gedm_iff`, `onesVec_dotProduct_pinv_gedm_onesVec_ne_zero_iff_ker_eq`,
  `onesVec_dotProduct_pinv_gedm_onesVec_ne_zero_iff`.
* Section 2.3 Corollary 2.10 (`\label{nullequal}`):
  `gedm_one_one_eq`, `ker_gedm_eq_ker_gedm_one_one`, `ker_gedm_eq_ker_symmModel`,
  `nullity_gedm_eq_nullity_gedm_one_one`, `rank_gedm_eq_rank_gedm_one_one`,
  `rank_gedm_eq_rank_symmModel`.

## Formalization notes

* **Typographical null-space statements in Theorem 2.5 (`\label{nuld}`) and Corollary 2.6
  (Section 2.3, `arXiv:2103.03603v2`)**:
  The introductory sentence of Section 2.3 states that the main result on the null space of a
  nonzero generalized Euclidean distance matrix `D` is `\mathrm{nul}(D) \subseteq \mathbf{1}^\perp`,
  and the proof of Theorem 2.5 starts from `D x = 0` and shows `\mathbf{1}' x = 0`, i.e.,
  `x \in \mathbf{1}^\perp`. However, the displayed statement of Theorem 2.5 writes
  `\mathbf{1} \in \mathrm{nul}(D)`, and Corollary 2.6 correspondingly writes
  `\mathbf{1} \in \mathrm{nul}(D')`. Because `\mathrm{nul}(D) \subseteq \mathbf{1}^\perp` for every
  nonzero generalized Euclidean distance matrix `D` while `\mathbf{1}' \mathbf{1} = n \ge 2`, the
  all-ones vector never lies in `\mathrm{nul}(D)` or `\mathrm{nul}(D')`
  (`IsGEDM.onesVec_notMem_ker`, `IsGEDM.onesVec_notMem_ker_transpose`), as witnessed concretely by
  `exampleGEDM` from Example 1.4 (`onesVec_notMem_ker_exampleGEDM`,
  `onesVec_notMem_ker_transpose_exampleGEDM`, where `D \mathbf{1} = (99, 99, 102)'` and
  `D' \mathbf{1} = (91, 91, 118)'` via `gedm_one_three_example_mulVec_onesVec` and
  `transpose_gedm_one_three_example_mulVec_onesVec`). Formalizing the intended inclusions
  `LinearMap.ker D.mulVecLin ≤ onesOrthogonal n` (`IsGEDM.ker_mulVecLin_le_onesOrthogonal`) and
  `LinearMap.ker Dᵀ.mulVecLin ≤ onesOrthogonal n`
  (`IsGEDM.ker_transpose_mulVecLin_le_onesOrthogonal`) directly yields Corollary 2.7
  (`\mathbf{1} \in \mathrm{range}(D) \cap \mathrm{range}(D')`) and all subsequent results in
  Sections 2.3–2.5.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2103_03603

/-! ### 1. Fundamental range–kernel orthogonality via the Moore–Penrose pseudoinverse -/

private lemma eq_zero_of_dotProduct_self_eq_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 0) :
    v = 0 := by
  ext i
  have hsum : ∑ j : Fin n, v j * v j = 0 := hv
  have hi : v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp hsum i
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private lemma mem_range_mulVecLin_iff_forall_ker_transpose {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ∈ LinearMap.range M.mulVecLin ↔
      ∀ y ∈ LinearMap.ker Mᵀ.mulVecLin, v ⬝ᵥ y = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ y hy
    have hMy : Mᵀ *ᵥ y = 0 := by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
    rw [Matrix.mulVecLin_apply, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hMy, zero_dotProduct]
  · intro hv
    let x : Fin n → ℝ := M.pinv *ᵥ v
    let r : Fin n → ℝ := v - M *ᵥ x
    have hP_symm : (M * M.pinv)ᵀ = M * M.pinv :=
      ((M * M.pinv).isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_pinv M)).eq
    have hMr : Mᵀ *ᵥ r = 0 := by
      change Mᵀ *ᵥ (v - M *ᵥ (M.pinv *ᵥ v)) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec v M M.pinv,
        Matrix.mulVec_mulVec v Mᵀ (M * M.pinv), ← hP_symm,
        ← Matrix.transpose_mul (M * M.pinv) M, Matrix.mul_pinv_mul_self, sub_self]
    have hr_ker : r ∈ LinearMap.ker Mᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hMr]
    have hvr : v ⬝ᵥ r = 0 := hv r hr_ker
    have hMxr : (M *ᵥ x) ⬝ᵥ r = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMr,
        zero_dotProduct]
    have hrr : r ⬝ᵥ r = 0 := by rw [sub_dotProduct, hvr, hMxr, sub_zero]
    have hr0 : r = 0 := eq_zero_of_dotProduct_self_eq_zero hrr
    exact ⟨x, by rw [Matrix.mulVecLin_apply, sub_eq_zero.mp hr0]⟩

/-! ### 2. Null space inclusion in `onesOrthogonal` and `exampleGEDM` counterexamples -/

/-- Action of `gedm a b L` on an arbitrary vector `x : Fin n → ℝ`. -/
theorem gedm_mulVec {n : ℕ} (a b : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    gedm a b L *ᵥ x =
      (a ^ 2 * (onesVec n ⬝ᵥ x)) • L.diag +
        (b ^ 2 * (L.diag ⬝ᵥ x)) • onesVec n - (2 * a * b) • (L *ᵥ x) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, gedm_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.diag_apply, onesVec_apply, one_mul, mul_one]
  have h1 : (∑ j, a ^ 2 * L i i * x j) = a ^ 2 * (∑ j, x j) * L i i := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ j, b ^ 2 * L j j * x j) = b ^ 2 * ∑ j, L j j * x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (∑ j, 2 * a * b * L i j * x j) = 2 * a * b * ∑ j, L i j * x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3]

/-- **Null-space orthogonality for `gedm a b L`**: if `a > 0`, `b > 0`, `L` is a generalized
Laplacian, and `gedm a b L ≠ 0`, then every vector in the null space of `gedm a b L` is orthogonal
to `onesVec n`. -/
theorem ker_gedm_le_onesOrthogonal {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) (hD0 : gedm a b L ≠ 0) :
    LinearMap.ker (gedm a b L).mulVecLin ≤ onesOrthogonal n := by
  obtain ⟨hn2, _, htr⟩ := two_le_and_trace_pos_of_gedm_ne_zero ha hb hL hD0
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  intro x hx
  have hDx : gedm a b L *ᵥ x = 0 := by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  rw [mem_onesOrthogonal_iff]
  set c : ℝ := onesVec n ⬝ᵥ x
  by_contra hc
  let z : Fin n → ℝ := centeringProj n *ᵥ x
  have hz_orth : z ∈ onesOrthogonal n := centeringProj_mulVec_mem_onesOrthogonal n x
  have hz_dot : onesVec n ⬝ᵥ z = 0 := mem_onesOrthogonal_iff.mp hz_orth
  have hx_eq : x = (c / (n : ℝ)) • onesVec n + z := by
    have hz_def : z = x - (c / (n : ℝ)) • onesVec n := by
      change centeringProj n *ᵥ x = x - (c / (n : ℝ)) • onesVec n
      rw [centeringProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        allOnesMatrix_mulVec, smul_smul, inv_mul_eq_div]
    rw [hz_def, add_sub_cancel]
  have hLx : L *ᵥ x = L *ᵥ z := by
    rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hL.mulVec_onesVec, smul_zero, zero_add]
  have hdiag_x : L.diag ⬝ᵥ x = (c / (n : ℝ)) * L.trace + L.diag ⬝ᵥ z := by
    have htr_eq : L.diag ⬝ᵥ onesVec n = L.trace := by
      rw [dotProduct_onesVec]
      rfl
    rw [hx_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, htr_eq]
  have hvec :
      (a ^ 2 * c) • L.diag + (b ^ 2 * (L.diag ⬝ᵥ x)) • onesVec n -
        (2 * a * b) • (L *ᵥ z) = 0 := by
    rw [← hLx, ← gedm_mulVec, hDx]
  have heq_z : a ^ 2 * (c * (L.diag ⬝ᵥ z)) = 2 * a * b * (z ⬝ᵥ (L *ᵥ z)) := by
    have hdot_z : z ⬝ᵥ ((a ^ 2 * c) • L.diag + (b ^ 2 * (L.diag ⬝ᵥ x)) • onesVec n -
        (2 * a * b) • (L *ᵥ z)) = 0 := by rw [hvec, dotProduct_zero]
    rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm z (onesVec n), hz_dot, mul_zero,
      add_zero, dotProduct_comm z L.diag] at hdot_z
    linarith
  have heq_one : c * (a ^ 2 + b ^ 2) * L.trace + (n : ℝ) * b ^ 2 * (L.diag ⬝ᵥ z) = 0 := by
    have htr_one : onesVec n ⬝ᵥ L.diag = L.trace := by
      rw [onesVec_dotProduct]
      rfl
    have hLz_one : onesVec n ⬝ᵥ (L *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_mulVec, hL.vecMul_onesVec, zero_dotProduct]
    have hdot_one : onesVec n ⬝ᵥ ((a ^ 2 * c) • L.diag + (b ^ 2 * (L.diag ⬝ᵥ x)) • onesVec n -
        (2 * a * b) • (L *ᵥ z)) = 0 := by rw [hvec, dotProduct_zero]
    rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, htr_one, onesVec_dotProduct_onesVec, hLz_one,
      mul_zero, sub_zero, hdiag_x] at hdot_one
    have hsimp :
        a ^ 2 * c * L.trace + b ^ 2 * (c / (n : ℝ) * L.trace + L.diag ⬝ᵥ z) * (n : ℝ) =
          c * (a ^ 2 + b ^ 2) * L.trace + (n : ℝ) * b ^ 2 * (L.diag ⬝ᵥ z) := by
      calc a ^ 2 * c * L.trace + b ^ 2 * (c / (n : ℝ) * L.trace + L.diag ⬝ᵥ z) * (n : ℝ)
          = a ^ 2 * c * L.trace + b ^ 2 * ((c / (n : ℝ) * (n : ℝ)) * L.trace) +
              (n : ℝ) * b ^ 2 * (L.diag ⬝ᵥ z) := by ring
        _ = c * (a ^ 2 + b ^ 2) * L.trace + (n : ℝ) * b ^ 2 * (L.diag ⬝ᵥ z) := by
            rw [div_mul_cancel₀ c hn_ne]; ring
    rwa [hsimp] at hdot_one
  have hcomb :
      a ^ 2 * c ^ 2 * (a ^ 2 + b ^ 2) * L.trace +
        2 * (n : ℝ) * a * b ^ 3 * (z ⬝ᵥ (L *ᵥ z)) = 0 := by
    calc a ^ 2 * c ^ 2 * (a ^ 2 + b ^ 2) * L.trace +
          2 * (n : ℝ) * a * b ^ 3 * (z ⬝ᵥ (L *ᵥ z))
        = a ^ 2 * c ^ 2 * (a ^ 2 + b ^ 2) * L.trace +
            (n : ℝ) * b ^ 2 * (2 * a * b * (z ⬝ᵥ (L *ᵥ z))) := by ring
      _ = a ^ 2 * c ^ 2 * (a ^ 2 + b ^ 2) * L.trace +
            (n : ℝ) * b ^ 2 * (a ^ 2 * (c * (L.diag ⬝ᵥ z))) := by rw [← heq_z]
      _ = a ^ 2 * c * (c * (a ^ 2 + b ^ 2) * L.trace +
            (n : ℝ) * b ^ 2 * (L.diag ⬝ᵥ z)) := by ring
      _ = 0 := by rw [heq_one, mul_zero]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hterm1 : 0 < a ^ 2 * c ^ 2 * (a ^ 2 + b ^ 2) * L.trace := by positivity
  have hz_psd : 0 ≤ z ⬝ᵥ (L *ᵥ z) := by
    simpa [star_trivial] using hL.posSemidef.dotProduct_mulVec_nonneg z
  have hterm2 : 0 ≤ 2 * (n : ℝ) * a * b ^ 3 * (z ⬝ᵥ (L *ᵥ z)) := by positivity
  linarith

/-- **Null-space orthogonality for generalized Euclidean distance matrices**: if `D` is a nonzero
GEDM, then `LinearMap.ker D.mulVecLin ≤ onesOrthogonal n`. -/
theorem IsGEDM.ker_mulVecLin_le_onesOrthogonal {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    LinearMap.ker D.mulVecLin ≤ onesOrthogonal n := by
  rw [isGEDM_def] at hD
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := hD
  exact ker_gedm_le_onesOrthogonal ha hb hL hD0

/-- **Transpose null-space orthogonality for generalized Euclidean distance matrices**: if `D` is a
nonzero GEDM, then `LinearMap.ker Dᵀ.mulVecLin ≤ onesOrthogonal n`. -/
theorem IsGEDM.ker_transpose_mulVecLin_le_onesOrthogonal {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    LinearMap.ker Dᵀ.mulVecLin ≤ onesOrthogonal n :=
  hD.transpose.ker_mulVecLin_le_onesOrthogonal (by simpa [Matrix.transpose_eq_zero] using hD0)

/-- For every nonzero generalized Euclidean distance matrix `D`, the all-ones vector `onesVec n`
does not lie in `LinearMap.ker D.mulVecLin`. -/
theorem IsGEDM.onesVec_notMem_ker {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    onesVec n ∉ LinearMap.ker D.mulVecLin := by
  rw [isGEDM_def] at hD
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := hD
  obtain ⟨hn2, _, _⟩ := two_le_and_trace_pos_of_gedm_ne_zero ha hb hL hD0
  intro hmem
  have horth := mem_onesOrthogonal_iff.mp (ker_gedm_le_onesOrthogonal ha hb hL hD0 hmem)
  rw [onesVec_dotProduct_onesVec] at horth
  exact (Nat.cast_ne_zero.mpr (by omega)) horth

/-- For every nonzero generalized Euclidean distance matrix `D`, the all-ones vector `onesVec n`
does not lie in `LinearMap.ker Dᵀ.mulVecLin`. -/
theorem IsGEDM.onesVec_notMem_ker_transpose {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    onesVec n ∉ LinearMap.ker Dᵀ.mulVecLin :=
  hD.transpose.onesVec_notMem_ker (by simpa [Matrix.transpose_eq_zero] using hD0)

/-- Explicit row-sum evaluation `(99, 99, 102)` on `onesVec 3` for the concrete `3 × 3` GEDM
`gedm 1 3 [[3, -1, -2], [-1, 3, -2], [-2, -2, 4]]`. -/
theorem gedm_one_three_example_mulVec_onesVec :
    gedm 1 3 (Matrix.of ![![(3 : ℝ), -1, -2], ![-1, 3, -2], ![-2, -2, 4]]) *ᵥ onesVec 3 =
      ![99, 99, 102] := by
  ext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gedm_apply, onesVec_apply]

/-- Explicit column-sum evaluation `(91, 91, 118)` on `onesVec 3` for the concrete `3 × 3` GEDM
`gedm 1 3 [[3, -1, -2], [-1, 3, -2], [-2, -2, 4]]`. -/
theorem transpose_gedm_one_three_example_mulVec_onesVec :
    (gedm 1 3 (Matrix.of ![![(3 : ℝ), -1, -2], ![-1, 3, -2], ![-2, -2, 4]]))ᵀ *ᵥ onesVec 3 =
      ![91, 91, 118] := by
  ext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gedm_apply, onesVec_apply]

/-- Concrete `3 × 3` counterexample showing that `exampleGEDM` is a nonzero GEDM for which
`onesVec 3` does not lie in `LinearMap.ker exampleGEDM.mulVecLin`. -/
theorem onesVec_notMem_ker_exampleGEDM :
    IsGEDM exampleGEDM ∧ exampleGEDM ≠ 0 ∧ onesVec 3 ∉ LinearMap.ker exampleGEDM.mulVecLin :=
  ⟨isGEDM_exampleGEDM, exampleGEDM_ne_zero,
    isGEDM_exampleGEDM.onesVec_notMem_ker exampleGEDM_ne_zero⟩

/-- Concrete `3 × 3` counterexample showing that `exampleGEDM` is a nonzero GEDM for which
`onesVec 3` does not lie in `LinearMap.ker exampleGEDMᵀ.mulVecLin`. -/
theorem onesVec_notMem_ker_transpose_exampleGEDM :
    IsGEDM exampleGEDM ∧ exampleGEDM ≠ 0 ∧ onesVec 3 ∉ LinearMap.ker exampleGEDMᵀ.mulVecLin :=
  ⟨isGEDM_exampleGEDM, exampleGEDM_ne_zero,
    isGEDM_exampleGEDM.onesVec_notMem_ker_transpose exampleGEDM_ne_zero⟩

/-! ### 3. Column-space membership of `onesVec` and Moore–Penrose projector identities -/

/-- For every nonzero generalized Euclidean distance matrix `D`, `onesVec n` belongs to the column
space `LinearMap.range D.mulVecLin`. -/
theorem IsGEDM.onesVec_mem_range {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    onesVec n ∈ LinearMap.range D.mulVecLin := by
  rw [mem_range_mulVecLin_iff_forall_ker_transpose]
  intro y hy
  exact mem_onesOrthogonal_iff.mp (hD.ker_transpose_mulVecLin_le_onesOrthogonal hD0 hy)

/-- For every nonzero generalized Euclidean distance matrix `D`, `onesVec n` belongs to the column
space `LinearMap.range Dᵀ.mulVecLin` of `Dᵀ`. -/
theorem IsGEDM.onesVec_mem_range_transpose {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    onesVec n ∈ LinearMap.range Dᵀ.mulVecLin :=
  hD.transpose.onesVec_mem_range (by simpa [Matrix.transpose_eq_zero] using hD0)

/-- **Column-space and row-space membership of `onesVec`**: for every nonzero generalized Euclidean
distance matrix `D`, `onesVec n` lies in
`LinearMap.range D.mulVecLin ⊓ LinearMap.range Dᵀ.mulVecLin`. -/
theorem IsGEDM.onesVec_mem_range_inf_range_transpose {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    onesVec n ∈ LinearMap.range D.mulVecLin ⊓ LinearMap.range Dᵀ.mulVecLin :=
  ⟨hD.onesVec_mem_range hD0, hD.onesVec_mem_range_transpose hD0⟩

/-- The column-space orthogonal projector `D * D.pinv` fixes `onesVec n` on the right for any
nonzero GEDM `D`. -/
theorem IsGEDM.mul_pinv_mulVec_onesVec {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    (D * D.pinv) *ᵥ onesVec n = onesVec n := by
  obtain ⟨x, hx⟩ := hD.onesVec_mem_range hD0
  rw [← hx, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

/-- Multiplying `D.pinv *ᵥ onesVec n` by `D` recovers `onesVec n` for any nonzero GEDM `D`. -/
theorem IsGEDM.mulVec_pinv_onesVec {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    D *ᵥ (D.pinv *ᵥ onesVec n) = onesVec n := by
  rw [Matrix.mulVec_mulVec, hD.mul_pinv_mulVec_onesVec hD0]

/-- The column-space orthogonal projector `D * D.pinv` fixes `onesVec n` under left row
multiplication for any nonzero GEDM `D`. -/
theorem IsGEDM.vecMul_onesVec_mul_pinv {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    onesVec n ᵥ* (D * D.pinv) = onesVec n := by
  rw [← Matrix.mulVec_transpose,
    ((D * D.pinv).isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_pinv D)).eq,
    hD.mul_pinv_mulVec_onesVec hD0]

/-- The row-space orthogonal projector `D.pinv * D` fixes `onesVec n` on the right for any nonzero
GEDM `D`. -/
theorem IsGEDM.pinv_mul_mulVec_onesVec {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    (D.pinv * D) *ᵥ onesVec n = onesVec n := by
  obtain ⟨y, hy⟩ := hD.onesVec_mem_range_transpose hD0
  have hQ_symm : (D.pinv * D)ᵀ = D.pinv * D :=
    ((D.pinv * D).isHermitian_iff_isSymm.mp (Matrix.isHermitian_pinv_mul D)).eq
  have hQD : (D.pinv * D) * Dᵀ = Dᵀ := by
    calc (D.pinv * D) * Dᵀ
        = (D.pinv * D)ᵀ * Dᵀ := by rw [hQ_symm]
      _ = (D * (D.pinv * D))ᵀ := (Matrix.transpose_mul D (D.pinv * D)).symm
      _ = (D * D.pinv * D)ᵀ := by rw [Matrix.mul_assoc]
      _ = Dᵀ := by rw [Matrix.mul_pinv_mul_self]
  rw [← hy, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQD]

/-- Multiplying `D *ᵥ onesVec n` by `D.pinv` recovers `onesVec n` for any nonzero GEDM `D`. -/
theorem IsGEDM.pinv_mulVec_mulVec_onesVec {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    D.pinv *ᵥ (D *ᵥ onesVec n) = onesVec n := by
  rw [Matrix.mulVec_mulVec, hD.pinv_mul_mulVec_onesVec hD0]

/-- The row-space orthogonal projector `D.pinv * D` fixes `onesVec n` under left row multiplication
for any nonzero GEDM `D`. -/
theorem IsGEDM.vecMul_onesVec_pinv_mul {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    onesVec n ᵥ* (D.pinv * D) = onesVec n := by
  rw [← Matrix.mulVec_transpose,
    ((D.pinv * D).isHermitian_iff_isSymm.mp (Matrix.isHermitian_pinv_mul D)).eq,
    hD.pinv_mul_mulVec_onesVec hD0]

/-! ### 4. Criterion for `1ᵀ D† 1 = 0` and kernel characterizations of `gedm a b L` -/

/-- **Zero-sum preimage criterion for `1ᵀ D† 1 = 0`**: for a nonzero GEDM `D`,
`onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) = 0` if and only if `D *ᵥ f = onesVec n` has a solution
`f ∈ onesOrthogonal n`. -/
theorem IsGEDM.onesVec_dotProduct_pinv_onesVec_eq_zero_iff {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) = 0 ↔
      ∃ f ∈ onesOrthogonal n, D *ᵥ f = onesVec n := by
  constructor
  · intro h0
    exact ⟨D.pinv *ᵥ onesVec n, mem_onesOrthogonal_iff.mpr h0, hD.mulVec_pinv_onesVec hD0⟩
  · rintro ⟨f, hf_orth, hf_eq⟩
    have hdiff_ker : f - D.pinv *ᵥ onesVec n ∈ LinearMap.ker D.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hf_eq,
        hD.mulVec_pinv_onesVec hD0, sub_self]
    have hdiff_orth : onesVec n ⬝ᵥ (f - D.pinv *ᵥ onesVec n) = 0 :=
      mem_onesOrthogonal_iff.mp (hD.ker_mulVecLin_le_onesOrthogonal hD0 hdiff_ker)
    rw [dotProduct_sub, mem_onesOrthogonal_iff.mp hf_orth, zero_sub, neg_eq_zero] at hdiff_orth
    exact hdiff_orth

/-- **Transpose zero-sum preimage criterion for `1ᵀ D† 1 = 0`**: for a nonzero GEDM `D`,
`onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) = 0` if and only if `Dᵀ *ᵥ g = onesVec n` has a solution
`g ∈ onesOrthogonal n`. -/
theorem IsGEDM.onesVec_dotProduct_pinv_onesVec_eq_zero_iff_transpose
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) (hD0 : D ≠ 0) :
    onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) = 0 ↔
      ∃ g ∈ onesOrthogonal n, Dᵀ *ᵥ g = onesVec n := by
  have hpinvT : Dᵀ.pinv = D.pinvᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose D
  have hdot : onesVec n ⬝ᵥ (Dᵀ.pinv *ᵥ onesVec n) = onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) := by
    rw [hpinvT, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [← hdot]
  exact hD.transpose.onesVec_dotProduct_pinv_onesVec_eq_zero_iff
    (by simpa [Matrix.transpose_eq_zero] using hD0)

/-- **Exact kernel characterization of `gedm a b L`**: for `a > 0`, `b > 0`, a generalized
Laplacian `L`, and `gedm a b L ≠ 0`, a vector `x` lies in `LinearMap.ker (gedm a b L).mulVecLin`
if and only if `L *ᵥ x = 0`, `x ∈ onesOrthogonal n`, and `L.diag ⬝ᵥ x = 0`. -/
theorem mem_ker_gedm_iff {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) (hD0 : gedm a b L ≠ 0)
    {x : Fin n → ℝ} :
    x ∈ LinearMap.ker (gedm a b L).mulVecLin ↔
      x ∈ LinearMap.ker L.mulVecLin ∧ x ∈ onesOrthogonal n ∧ L.diag ⬝ᵥ x = 0 := by
  obtain ⟨hn2, _, _⟩ := two_le_and_trace_pos_of_gedm_ne_zero ha hb hL hD0
  constructor
  · intro hx
    have hx_orth : x ∈ onesOrthogonal n := ker_gedm_le_onesOrthogonal ha hb hL hD0 hx
    have hDx : gedm a b L *ᵥ x = 0 := by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hxLx : x ⬝ᵥ (L *ᵥ x) = 0 := by
      have hquad := dotProduct_gedm_mulVec_of_mem_onesOrthogonal a b L hx_orth hx_orth
      rw [hDx, dotProduct_zero, eq_comm, mul_eq_zero] at hquad
      exact hquad.resolve_left (neg_ne_zero.mpr (by positivity))
    have hLx : L *ᵥ x = 0 :=
      (hL.mulVec_eq_zero_iff_dotProduct_mulVec_eq_zero x).mpr hxLx
    have hdiag : L.diag ⬝ᵥ x = 0 := by
      have hvec := gedm_mulVec_of_mem_onesOrthogonal a b L hx_orth
      rw [hDx, hLx, smul_zero, sub_zero, smul_smul] at hvec
      have h0 : b ^ 2 * (L.diag ⬝ᵥ x) = 0 := by
        simpa [onesVec_apply] using (congrFun hvec ⟨0, by omega⟩).symm
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    exact ⟨by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply], hx_orth, hdiag⟩
  · rintro ⟨hxL, hx_orth, hdiag⟩
    have hLx : L *ᵥ x = 0 := by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hxL
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      gedm_mulVec_of_mem_onesOrthogonal a b L hx_orth, hdiag, zero_smul, smul_zero, hLx,
      smul_zero, sub_self]

/-- **Parameter invariance of the null space of `gedm`**: for any `a > 0`, `b > 0`, and generalized
Laplacian `L`, `gedm a b L` and `gedm 1 1 L` have the same kernel. -/
theorem ker_gedm_eq_ker_gedm_one_one {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    LinearMap.ker (gedm a b L).mulVecLin = LinearMap.ker (gedm 1 1 L).mulVecLin := by
  by_cases hL0 : L = 0
  · rw [(gedm_eq_zero_iff ha hb hL).mpr hL0,
      (gedm_eq_zero_iff zero_lt_one zero_lt_one hL).mpr hL0]
  · have hD0 : gedm a b L ≠ 0 := fun h ↦ hL0 ((gedm_eq_zero_iff ha hb hL).mp h)
    have hE0 : gedm 1 1 L ≠ 0 := fun h ↦ hL0 ((gedm_eq_zero_iff zero_lt_one zero_lt_one hL).mp h)
    ext x
    rw [mem_ker_gedm_iff ha hb hL hD0, mem_ker_gedm_iff zero_lt_one zero_lt_one hL hE0]

/-- The transpose `(gedm a b L)ᵀ` has the same null space as `gedm a b L` for any `a > 0`, `b > 0`,
and generalized Laplacian `L`. -/
theorem ker_gedm_transpose_eq_ker_gedm {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    LinearMap.ker (gedm a b L)ᵀ.mulVecLin = LinearMap.ker (gedm a b L).mulVecLin := by
  rw [gedm_transpose hL.isSymm, ker_gedm_eq_ker_gedm_one_one hb ha hL,
    ← ker_gedm_eq_ker_gedm_one_one ha hb hL]

/-- Every generalized Euclidean distance matrix `D` satisfies
`LinearMap.ker Dᵀ.mulVecLin = LinearMap.ker D.mulVecLin`. -/
theorem IsGEDM.ker_transpose_eq_ker {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) :
    LinearMap.ker Dᵀ.mulVecLin = LinearMap.ker D.mulVecLin := by
  rw [isGEDM_def] at hD
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := hD
  exact ker_gedm_transpose_eq_ker_gedm ha hb hL

/-- **Single-kernel characterization of `1ᵀ D† 1 ≠ 0`**: for `D = gedm a b L ≠ 0` with `a, b > 0`
and `IsGenLaplacian L`, `onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) ≠ 0` if and only if
`LinearMap.ker D.mulVecLin = LinearMap.ker L.mulVecLin ⊓ onesOrthogonal n`. -/
theorem onesVec_dotProduct_pinv_gedm_onesVec_ne_zero_iff_ker_eq {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hD0 : gedm a b L ≠ 0) :
    onesVec n ⬝ᵥ ((gedm a b L).pinv *ᵥ onesVec n) ≠ 0 ↔
      LinearMap.ker (gedm a b L).mulVecLin = LinearMap.ker L.mulVecLin ⊓ onesOrthogonal n := by
  have hD : IsGEDM (gedm a b L) := isGEDM_def (gedm a b L) |>.mpr ⟨a, ha, b, hb, L, hL, rfl⟩
  obtain ⟨hn2, _, _⟩ := two_le_and_trace_pos_of_gedm_ne_zero ha hb hL hD0
  constructor
  · intro hne
    refine le_antisymm (fun x hx ↦ ?_) (fun f hf ↦ ?_)
    · obtain ⟨hxL, hx_orth, _⟩ := (mem_ker_gedm_iff ha hb hL hD0).mp hx
      exact ⟨hxL, hx_orth⟩
    · obtain ⟨hfL, hf_orth⟩ := Submodule.mem_inf.mp hf
      rw [mem_ker_gedm_iff ha hb hL hD0]
      refine ⟨hfL, hf_orth, ?_⟩
      by_contra hdiag
      have hLf : L *ᵥ f = 0 := by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hfL
      have hDf : gedm a b L *ᵥ f = (b ^ 2 * (L.diag ⬝ᵥ f)) • onesVec n := by
        rw [gedm_mulVec_of_mem_onesOrthogonal a b L hf_orth, hLf, smul_zero, sub_zero, smul_smul]
      set c : ℝ := b ^ 2 * (L.diag ⬝ᵥ f)
      have hc : c ≠ 0 := mul_ne_zero (by positivity) hdiag
      have hg_orth : c⁻¹ • f ∈ onesOrthogonal n := Submodule.smul_mem _ c⁻¹ hf_orth
      have hg_eq : gedm a b L *ᵥ (c⁻¹ • f) = onesVec n := by
        rw [Matrix.mulVec_smul, hDf, smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact hne ((hD.onesVec_dotProduct_pinv_onesVec_eq_zero_iff hD0).mpr ⟨c⁻¹ • f, hg_orth, hg_eq⟩)
  · intro hker h0
    obtain ⟨f, hf_orth, hf_eq⟩ := (hD.onesVec_dotProduct_pinv_onesVec_eq_zero_iff hD0).mp h0
    have hfDf : f ⬝ᵥ (gedm a b L *ᵥ f) = 0 := by
      rw [hf_eq, dotProduct_comm, mem_onesOrthogonal_iff.mp hf_orth]
    have hfLf : f ⬝ᵥ (L *ᵥ f) = 0 := by
      have hquad := dotProduct_gedm_mulVec_of_mem_onesOrthogonal a b L hf_orth hf_orth
      rw [hfDf, eq_comm, mul_eq_zero] at hquad
      exact hquad.resolve_left (neg_ne_zero.mpr (by positivity))
    have hfL : f ∈ LinearMap.ker L.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (hL.mulVec_eq_zero_iff_dotProduct_mulVec_eq_zero f).mpr hfLf
    have hf_kerD : f ∈ LinearMap.ker (gedm a b L).mulVecLin := by
      rw [hker]
      exact ⟨hfL, hf_orth⟩
    have hDf0 : gedm a b L *ᵥ f = 0 := by
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hf_kerD
    have h10 : (1 : ℝ) = 0 := by
      simpa [onesVec_apply] using congrFun (hf_eq.symm.trans hDf0) ⟨0, by omega⟩
    norm_num at h10

/-- **Characterization of `1ᵀ D† 1 ≠ 0` by equality of kernels**: for `D = gedm a b L ≠ 0` with
`a, b > 0` and `IsGenLaplacian L`, `onesVec n ⬝ᵥ (D.pinv *ᵥ onesVec n) ≠ 0` if and only if
`LinearMap.ker D.mulVecLin = LinearMap.ker Dᵀ.mulVecLin` and
`LinearMap.ker Dᵀ.mulVecLin = LinearMap.ker L.mulVecLin ⊓ onesOrthogonal n`. -/
theorem onesVec_dotProduct_pinv_gedm_onesVec_ne_zero_iff {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L)
    (hD0 : gedm a b L ≠ 0) :
    onesVec n ⬝ᵥ ((gedm a b L).pinv *ᵥ onesVec n) ≠ 0 ↔
      LinearMap.ker (gedm a b L).mulVecLin = LinearMap.ker (gedm a b L)ᵀ.mulVecLin ∧
        LinearMap.ker (gedm a b L)ᵀ.mulVecLin = LinearMap.ker L.mulVecLin ⊓ onesOrthogonal n := by
  rw [onesVec_dotProduct_pinv_gedm_onesVec_ne_zero_iff_ker_eq ha hb hL hD0]
  have hkt := (ker_gedm_transpose_eq_ker_gedm ha hb hL).symm
  exact ⟨fun h ↦ ⟨hkt, hkt.symm.trans h⟩, fun ⟨h1, h2⟩ ↦ h1.trans h2⟩

/-! ### 5. Symmetric EDM model `gedm 1 1 L` and invariance of null space, nullity, and rank -/

/-- At `a = b = 1`, `gedm 1 1 L` equals the symmetric model
`diagonal L.diag * allOnesMatrix n + allOnesMatrix n * diagonal L.diag - 2 • L`. -/
theorem gedm_one_one_eq {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    gedm 1 1 L =
      Matrix.diagonal L.diag * allOnesMatrix n +
        allOnesMatrix n * Matrix.diagonal L.diag - (2 : ℝ) • L := by
  rw [gedm_def]
  norm_num

/-- **Equality of null spaces with the symmetric EDM model**: for any `a > 0`, `b > 0`, and
generalized Laplacian `L`, `gedm a b L` has the same kernel as
`diagonal L.diag * allOnesMatrix n + allOnesMatrix n * diagonal L.diag - 2 • L`. -/
theorem ker_gedm_eq_ker_symmModel {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    LinearMap.ker (gedm a b L).mulVecLin =
      LinearMap.ker (Matrix.diagonal L.diag * allOnesMatrix n +
        allOnesMatrix n * Matrix.diagonal L.diag - (2 : ℝ) • L).mulVecLin := by
  rw [← gedm_one_one_eq, ker_gedm_eq_ker_gedm_one_one ha hb hL]

/-- For any `a > 0`, `b > 0`, and generalized Laplacian `L`, `gedm a b L` and `gedm 1 1 L` have the
same nullity. -/
theorem nullity_gedm_eq_nullity_gedm_one_one {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    (gedm a b L).nullity = (gedm 1 1 L).nullity := by
  rw [Matrix.nullity_def, Matrix.nullity_def, ker_gedm_eq_ker_gedm_one_one ha hb hL]

/-- For any `a > 0`, `b > 0`, and generalized Laplacian `L`, `gedm a b L` and `gedm 1 1 L` have the
same rank. -/
theorem rank_gedm_eq_rank_gedm_one_one {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    (gedm a b L).rank = (gedm 1 1 L).rank := by
  have h1 := (gedm a b L).rank_add_nullity
  have h2 := (gedm 1 1 L).rank_add_nullity
  have hnul := nullity_gedm_eq_nullity_gedm_one_one ha hb hL
  omega

/-- For any `a > 0`, `b > 0`, and generalized Laplacian `L`, `gedm a b L` has the same rank as
`diagonal L.diag * allOnesMatrix n + allOnesMatrix n * diagonal L.diag - 2 • L`. -/
theorem rank_gedm_eq_rank_symmModel {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    (gedm a b L).rank =
      (Matrix.diagonal L.diag * allOnesMatrix n +
        allOnesMatrix n * Matrix.diagonal L.diag - (2 : ℝ) • L).rank := by
  rw [← gedm_one_one_eq, rank_gedm_eq_rank_gedm_one_one ha hb hL]

end Papers.arxiv_2103_03603
