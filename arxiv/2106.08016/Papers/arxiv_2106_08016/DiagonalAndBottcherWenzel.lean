module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dariusz Chruscinski, Ryohei Fujii, Gen
   Kimura, Hiromichi Ohno, "Constraints for the spectra of generators of quantum dynamical
   semigroups", arXiv:2106.08016 (v2), https://arxiv.org/abs/2106.08016, DOI:
   https://doi.org/10.1016/j.laa.2021.08.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08016.RelaxationFunctional

import PaperLib.Analysis.Matrix.BottcherWenzel
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Diagonal Evaluation and Böttcher–Wenzel Relations for the Relaxation Functional

This module formalizes the diagonal evaluation $r(A, A)$ (Section 2) and the relation between
$r(A, B)$ and the Böttcher–Wenzel inequality (Section 3) from Chruściński–Fujii–Kimura–Ohno,
*Constraints for the spectra of generators of quantum dynamical semigroups*
(`RFunctDynamicalSemigroup_LAA.tex`, `arXiv:2106.08016v2`),
strictly inside `namespace Papers.arxiv_2106_08016`:

- **Diagonal evaluation $r(A, A)$, SVD formula, and sharp bounds**:
  `ofReal_relaxationFunctional_self`, `relaxationFunctional_self_eq_quarter_norm_sq_selfCommutator`,
  vanishing characterization `relaxationFunctional_self_eq_zero_iff_isStarNormal`, SVD formula
  `relaxationFunctional_self_unitary_mul_diagonal_mul_conjTranspose`, sharp upper bound
  `relaxationFunctional_self_le_half_norm_pow_four`, rank-one ket-bra witness
  `relaxationFunctional_self_rankOne_eq_half_norm_pow_four`, optimality
  `isLeast_relaxationFunctional_self_upper_const`, and subsingleton impossibility
  `not_exists_ne_zero_relaxationFunctional_self_eq_half_norm_pow_four_of_subsingleton`.
- **Relations with the Böttcher–Wenzel inequality**:
  the normal-`B` reduction `relaxationFunctional_of_isStarNormal_right`, restricted bound
  `relaxationFunctional_le_of_isStarNormal_right`, sharpness witness and optimality
  `isLeast_relaxationFunctional_isStarNormal_right_const`, and the general bound
  `relaxationFunctional_le_sqrt_two_mul_norm_sq`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_08016

open Matrix

section PrivateHelpers

private lemma ofReal_frobenius_norm_sq_eq_trace {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    (‖X‖ : ℂ) ^ 2 = (Xᴴ * X).trace := by
  have h1 := (frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := ℂ) X X).symm
  have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) X
  simpa using (h1.trans h2).symm

private lemma trace_cycle4 {n : Type*} [Fintype n] (A B C D : Matrix n n ℂ) :
    (A * B * C * D).trace = (B * C * D * A).trace := by
  rw [Matrix.mul_assoc A B C, Matrix.mul_assoc A (B * C) D, trace_mul_comm]

private lemma trace_unitary_conj_aux {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    (U * M * Uᴴ).trace = M.trace := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  rw [trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

end PrivateHelpers

/-! ### 1. Diagonal Evaluation $r(A, A)$, SVD Formula, and Sharp Bounds -/

section DiagonalCase

variable {n : Type*} [Fintype n]

/-- Self-commutator trace formula in `ℂ`:
`(relaxationFunctional A A : ℂ) = (1 / 2) * (Aᴴ * A * (Aᴴ * A - A * Aᴴ)).trace`. -/
theorem ofReal_relaxationFunctional_self (A : Matrix n n ℂ) :
    (relaxationFunctional A A : ℂ) = (1 / 2 : ℂ) * (Aᴴ * A * (Aᴴ * A - A * Aᴴ)).trace := by
  simpa [sub_self, norm_zero] using ofReal_relaxationFunctional_eq_norm_commutator_add_trace A A

/-- Real self-commutator trace formula for `relaxationFunctional A A`. -/
theorem relaxationFunctional_self_eq_re_trace (A : Matrix n n ℂ) :
    relaxationFunctional A A = (1 / 2 : ℝ) * (Aᴴ * A * (Aᴴ * A - A * Aᴴ)).trace.re := by
  have h := congrArg Complex.re (ofReal_relaxationFunctional_self A)
  simpa [Complex.mul_re] using h

/-- Exact squared-norm identity for the diagonal case:
`relaxationFunctional A A = (1 / 4) * ‖Aᴴ * A - A * Aᴴ‖ ^ 2`. -/
theorem relaxationFunctional_self_eq_quarter_norm_sq_selfCommutator (A : Matrix n n ℂ) :
    relaxationFunctional A A = (1 / 4 : ℝ) * ‖Aᴴ * A - A * Aᴴ‖ ^ 2 := by
  have hnorm : ((‖Aᴴ * A - A * Aᴴ‖ ^ 2 : ℝ) : ℂ) =
      2 * (Aᴴ * A * (Aᴴ * A - A * Aᴴ)).trace := by
    rw [Complex.ofReal_pow, ofReal_frobenius_norm_sq_eq_trace]
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, sub_mul, mul_sub,
      trace_sub]
    have hcyc : (A * Aᴴ * (A * Aᴴ)).trace = (Aᴴ * A * (Aᴴ * A)).trace := by
      rw [← Matrix.mul_assoc (A * Aᴴ) A Aᴴ, trace_cycle4, Matrix.mul_assoc]
    have hcomm : (A * Aᴴ * (Aᴴ * A)).trace = (Aᴴ * A * (A * Aᴴ)).trace :=
      trace_mul_comm _ _
    rw [hcyc, hcomm]
    ring
  have hc : (relaxationFunctional A A : ℂ) =
      (1 / 4 : ℂ) * ((‖Aᴴ * A - A * Aᴴ‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_relaxationFunctional_self, hnorm]
    ring
  have hre := congrArg Complex.re hc
  simpa [Complex.mul_re, ← Complex.ofReal_pow] using hre

/-- Nonnegativity in the diagonal case: `0 ≤ relaxationFunctional A A`. -/
theorem relaxationFunctional_self_nonneg (A : Matrix n n ℂ) :
    0 ≤ relaxationFunctional A A := by
  rw [relaxationFunctional_self_eq_quarter_norm_sq_selfCommutator]
  positivity

/-- Vanishing characterization for `r(A, A)`: `relaxationFunctional A A = 0 ↔ IsStarNormal A`. -/
theorem relaxationFunctional_self_eq_zero_iff_isStarNormal (A : Matrix n n ℂ) :
    relaxationFunctional A A = 0 ↔ IsStarNormal A := by
  rw [relaxationFunctional_self_eq_quarter_norm_sq_selfCommutator, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]
  constructor
  · intro h
    exact ⟨by rw [commute_iff_eq, star_eq_conjTranspose, h]⟩
  · intro h
    simpa only [star_eq_conjTranspose] using star_comm_self' A

/-- Nonzero witness attaining `r(A, A) = 0` for any nonempty finite index type. -/
theorem exists_ne_zero_relaxationFunctional_self_eq_zero [Nonempty n] :
    ∃ A : Matrix n n ℂ, A ≠ 0 ∧ relaxationFunctional A A = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let A : Matrix n n ℂ := Matrix.of fun _ _ ↦ 1
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h0 : A i₀ i₀ = 0 := by simp [h]
    simp [A] at h0
  have hA_norm : IsStarNormal A := ⟨by
    rw [commute_iff_eq, star_eq_conjTranspose]
    have hherm : Aᴴ = A := by
      ext i j
      simp [A]
    rw [hherm]⟩
  exact ⟨A, hA_ne, (relaxationFunctional_self_eq_zero_iff_isStarNormal A).mpr hA_norm⟩

/-- Crude Cauchy–Schwarz upper bound: `relaxationFunctional A A ≤ ‖A‖ ^ 4`. -/
theorem relaxationFunctional_self_le_norm_pow_four (A : Matrix n n ℂ) :
    relaxationFunctional A A ≤ ‖A‖ ^ 4 := by
  rw [relaxationFunctional_self_eq_quarter_norm_sq_selfCommutator]
  have htri : ‖Aᴴ * A - A * Aᴴ‖ ≤ 2 * ‖A‖ ^ 2 := by
    calc
      ‖Aᴴ * A - A * Aᴴ‖ ≤ ‖Aᴴ * A‖ + ‖A * Aᴴ‖ := norm_sub_le _ _
      _ ≤ ‖Aᴴ‖ * ‖A‖ + ‖A‖ * ‖Aᴴ‖ :=
        add_le_add (frobenius_norm_mul Aᴴ A) (frobenius_norm_mul A Aᴴ)
      _ = 2 * ‖A‖ ^ 2 := by
        rw [frobenius_norm_conjTranspose]
        ring
  have hsq : ‖Aᴴ * A - A * Aᴴ‖ ^ 2 ≤ (2 * ‖A‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  linarith

private lemma trace_diagonal_mul_conjTranspose_mul_diagonal_mul {m : Type*} [Fintype m]
    [DecidableEq m] (a : m → ℝ) (W : Matrix m m ℂ) :
    (diagonal (fun i ↦ ((a i ^ 2 : ℝ) : ℂ)) * Wᴴ *
        diagonal (fun i ↦ ((a i ^ 2 : ℝ) : ℂ)) * W).trace =
      ∑ i, ∑ j, ((a i ^ 2 * a j ^ 2 * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace, diag_apply, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq',
    conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hconj : star (W i j) * W i j = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  calc
    ((a j ^ 2 : ℝ) : ℂ) * star (W i j) * ((a i ^ 2 : ℝ) : ℂ) * W i j
        = ((a i ^ 2 : ℝ) : ℂ) * ((a j ^ 2 : ℝ) : ℂ) * (star (W i j) * W i j) := by ring
    _ = ((a i ^ 2 * a j ^ 2 * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hconj]
      push_cast
      ring

private lemma svd_gram_left [DecidableEq n] (U V : Matrix.unitaryGroup n ℂ) (a : n → ℝ) :
    let A : Matrix n n ℂ :=
      (U : Matrix n n ℂ) * diagonal (fun i ↦ (a i : ℂ)) * (V : Matrix n n ℂ)ᴴ
    Aᴴ * A =
      (V : Matrix n n ℂ) * diagonal (fun i ↦ ((a i ^ 2 : ℝ) : ℂ)) * (V : Matrix n n ℂ)ᴴ := by
  intro A
  let D : Matrix n n ℂ := diagonal (fun i ↦ (a i : ℂ))
  let D2 : Matrix n n ℂ := diagonal (fun i ↦ ((a i ^ 2 : ℝ) : ℂ))
  have hD : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have hD2 : D * D = D2 := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    push_cast
    ring
  have hUU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2
  have hAc : Aᴴ = (V : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := by
    dsimp only [A]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    change (V : Matrix n n ℂ) * (Dᴴ * (U : Matrix n n ℂ)ᴴ) = _
    rw [hD, Matrix.mul_assoc]
  calc
    Aᴴ * A = ((V : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ) *
        ((U : Matrix n n ℂ) * D * (V : Matrix n n ℂ)ᴴ) := by rw [hAc]
    _ = (V : Matrix n n ℂ) * (D * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * D) *
        (V : Matrix n n ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (V : Matrix n n ℂ) * D2 * (V : Matrix n n ℂ)ᴴ := by
      rw [hUU, Matrix.mul_one, hD2]

private lemma svd_gram_right [DecidableEq n] (U V : Matrix.unitaryGroup n ℂ) (a : n → ℝ) :
    let A : Matrix n n ℂ :=
      (U : Matrix n n ℂ) * diagonal (fun i ↦ (a i : ℂ)) * (V : Matrix n n ℂ)ᴴ
    A * Aᴴ =
      (U : Matrix n n ℂ) * diagonal (fun i ↦ ((a i ^ 2 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  intro A
  let D : Matrix n n ℂ := diagonal (fun i ↦ (a i : ℂ))
  let D2 : Matrix n n ℂ := diagonal (fun i ↦ ((a i ^ 2 : ℝ) : ℂ))
  have hD : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have hD2 : D * D = D2 := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    push_cast
    ring
  have hVV : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.2
  have hAc : Aᴴ = (V : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := by
    dsimp only [A]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    change (V : Matrix n n ℂ) * (Dᴴ * (U : Matrix n n ℂ)ᴴ) = _
    rw [hD, Matrix.mul_assoc]
  calc
    A * Aᴴ = ((U : Matrix n n ℂ) * D * (V : Matrix n n ℂ)ᴴ) *
        ((V : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ) := by rw [hAc]
    _ = (U : Matrix n n ℂ) * (D * ((V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) * D) *
        (U : Matrix n n ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * D2 * (U : Matrix n n ℂ)ᴴ := by
      rw [hVV, Matrix.mul_one, hD2]

/-- SVD evaluation for `A = U * diagonal a * Vᴴ`:
`r(A, A) = (1 / 2) * (∑ i, a i ^ 4 - ∑ i, ∑ j, a i ^ 2 * a j ^ 2 * ‖(Uᴴ * V) i j‖ ^ 2)`. -/
theorem relaxationFunctional_self_unitary_mul_diagonal_mul_conjTranspose [DecidableEq n]
    (U V : Matrix.unitaryGroup n ℂ) (a : n → ℝ) :
    let A : Matrix n n ℂ :=
      (U : Matrix n n ℂ) * diagonal (fun i ↦ (a i : ℂ)) * (V : Matrix n n ℂ)ᴴ
    relaxationFunctional A A =
      (1 / 2 : ℝ) * ((∑ i, a i ^ 4) -
        ∑ i, ∑ j,
          a i ^ 2 * a j ^ 2 * ‖((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) i j‖ ^ 2) := by
  intro A
  let D2 : Matrix n n ℂ := diagonal (fun i ↦ ((a i ^ 2 : ℝ) : ℂ))
  have hVV : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.2
  have hAA1 := svd_gram_left U V a
  have hAA2 := svd_gram_right U V a
  have htr1 : (Aᴴ * A * (Aᴴ * A)).trace = ∑ i, ((a i ^ 4 : ℝ) : ℂ) := by
    rw [hAA1]
    calc
      ((V : Matrix n n ℂ) * D2 * (V : Matrix n n ℂ)ᴴ *
          ((V : Matrix n n ℂ) * D2 * (V : Matrix n n ℂ)ᴴ)).trace
          = ((V : Matrix n n ℂ) * (D2 * ((V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) * D2) *
              (V : Matrix n n ℂ)ᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (D2 * D2).trace := by
            rw [hVV, Matrix.mul_one, trace_unitary_conj_aux V.2]
      _ = ∑ i, ((a i ^ 4 : ℝ) : ℂ) := by
            rw [diagonal_mul_diagonal, trace_diagonal]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            push_cast
            ring
  have htr2 : (Aᴴ * A * (A * Aᴴ)).trace =
      ∑ i, ∑ j, ((a i ^ 2 * a j ^ 2 *
        ‖((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hAA1, hAA2]
    have hcyc : ((V : Matrix n n ℂ) * D2 * (V : Matrix n n ℂ)ᴴ *
        ((U : Matrix n n ℂ) * D2 * (U : Matrix n n ℂ)ᴴ)).trace =
        (D2 * ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ))ᴴ * D2 *
          ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ))).trace := by
      have hW : ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ))ᴴ =
          (V : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
      rw [hW]
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm (V : Matrix n n ℂ)]
      simp only [Matrix.mul_assoc]
    rw [hcyc]
    exact trace_diagonal_mul_conjTranspose_mul_diagonal_mul a
      ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ))
  have hre_sum (f : n → ℝ) : (∑ i, (f i : ℂ)).re = ∑ i, f i := by
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  have hre_sum2 (g : n → n → ℝ) : (∑ i, ∑ j, (g i j : ℂ)).re = ∑ i, ∑ j, g i j := by
    simp only [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [relaxationFunctional_self_eq_re_trace, mul_sub, trace_sub, htr1, htr2, Complex.sub_re,
    hre_sum, hre_sum2]

/-- Exact SVD difference formula:
`(1 / 2) * ‖A‖ ^ 4 - r(A, A) = (1 / 2) * (∑ i, ∑ j ≠ i, a i ^ 2 * a j ^ 2 + ...)`. -/
theorem half_norm_pow_four_sub_relaxationFunctional_self_eq [DecidableEq n]
    (U V : Matrix.unitaryGroup n ℂ) (a : n → ℝ) :
    let A : Matrix n n ℂ :=
      (U : Matrix n n ℂ) * diagonal (fun i ↦ (a i : ℂ)) * (V : Matrix n n ℂ)ᴴ
    (1 / 2 : ℝ) * ‖A‖ ^ 4 - relaxationFunctional A A =
      (1 / 2 : ℝ) *
        ((∑ i, ∑ j ∈ Finset.univ.erase i, a i ^ 2 * a j ^ 2) +
          ∑ i, ∑ j,
            a i ^ 2 * a j ^ 2 * ‖((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) i j‖ ^ 2) := by
  intro A
  have hnorm_sq : ‖A‖ ^ 2 = ∑ i, a i ^ 2 := by
    have htr : (Aᴴ * A).trace = ∑ i, ((a i ^ 2 : ℝ) : ℂ) := by
      rw [svd_gram_left U V a, trace_unitary_conj_aux V.2, trace_diagonal]
    have hc : (‖A‖ : ℂ) ^ 2 = ∑ i, ((a i ^ 2 : ℝ) : ℂ) := by
      rw [ofReal_frobenius_norm_sq_eq_trace, htr]
    have hre := congrArg Complex.re hc
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum] using hre
  have hpow4 :
      ‖A‖ ^ 4 = (∑ i, a i ^ 4) + ∑ i, ∑ j ∈ Finset.univ.erase i, a i ^ 2 * a j ^ 2 := by
    have hsq : ‖A‖ ^ 4 = (‖A‖ ^ 2) ^ 2 := by ring
    rw [hsq, hnorm_sq, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a i ^ 2 * a j ^ 2) (Finset.mem_univ i)]
    ring_nf
  rw [hpow4, relaxationFunctional_self_unitary_mul_diagonal_mul_conjTranspose]
  ring

/-- Sharp upper bound for the diagonal case:
`relaxationFunctional A A ≤ (1 / 2) * ‖A‖ ^ 4`. -/
theorem relaxationFunctional_self_le_half_norm_pow_four (A : Matrix n n ℂ) :
    relaxationFunctional A A ≤ (1 / 2 : ℝ) * ‖A‖ ^ 4 := by
  classical
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := A.submatrix e e
  obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary A'
  let a : Fin (Fintype.card n) → ℝ := fun i ↦ (toEuclideanLin A').singularValues i
  have hA' : A' = (U : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) *
      diagonal (fun i ↦ (a i : ℂ)) *
      ((star V : Matrix.unitaryGroup (Fin (Fintype.card n)) ℂ) :
        Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ)ᴴ := by
    simpa [a, star_eq_conjTranspose] using hSVD
  have hdiff : (1 / 2 : ℝ) * ‖A'‖ ^ 4 - relaxationFunctional A' A' ≥ 0 := by
    rw [hA', half_norm_pow_four_sub_relaxationFunctional_self_eq]
    positivity
  have hnorm_eq : ‖A'‖ = ‖A‖ := by
    have htr : (A'ᴴ * A').trace = (Aᴴ * A).trace := by
      dsimp only [A']
      rw [conjTranspose_submatrix, submatrix_mul_equiv Aᴴ A e e e]
      exact Finset.sum_equiv e (by simp) fun _ _ ↦ rfl
    have hc : (‖A'‖ : ℂ) ^ 2 = (‖A‖ : ℂ) ^ 2 := by
      rw [ofReal_frobenius_norm_sq_eq_trace, ofReal_frobenius_norm_sq_eq_trace, htr]
    have hsq : ‖A'‖ ^ 2 = ‖A‖ ^ 2 := by
      have hre := congrArg Complex.re hc
      simpa [← Complex.ofReal_pow] using hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hr_eq : relaxationFunctional A' A' = relaxationFunctional A A :=
    relaxationFunctional_submatrix_equiv e A A
  rw [hnorm_eq, hr_eq] at hdiff
  linarith

/-- Sharp two-sided bounds for the diagonal case:
`0 ≤ relaxationFunctional A A ∧ relaxationFunctional A A ≤ (1 / 2) * ‖A‖ ^ 4`. -/
theorem relaxationFunctional_self_bounds (A : Matrix n n ℂ) :
    0 ≤ relaxationFunctional A A ∧ relaxationFunctional A A ≤ (1 / 2 : ℝ) * ‖A‖ ^ 4 :=
  ⟨relaxationFunctional_self_nonneg A, relaxationFunctional_self_le_half_norm_pow_four A⟩

/-- Rank-one orthogonal ket-bra formula: for unit orthogonal vectors `b, β`,
`A = a |b⟩⟨β|` attains `r(A, A) = (1 / 2) * ‖A‖ ^ 4`. -/
theorem relaxationFunctional_self_rankOne_eq_half_norm_pow_four (a : ℂ) (b β : n → ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hβ : ∑ i, star (β i) * β i = 1)
    (horth : ∑ i, star (b i) * β i = 0) :
    let A : Matrix n n ℂ := Matrix.of (fun i j ↦ a * b i * star (β j))
    relaxationFunctional A A = (1 / 2 : ℝ) * ‖A‖ ^ 4 := by
  intro A
  have hAA1 : Aᴴ * A = Matrix.of (fun i j ↦ (star a * a) * β i * star (β j)) := by
    ext i j
    dsimp only [A]
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, star_mul, star_star]
    rw [show (∑ k, β i * (star (b k) * star a) * (a * b k * star (β j))) =
        (star a * a) * β i * star (β j) * ∑ k, star (b k) * b k by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [hb, mul_one]
  have hAA2 : A * Aᴴ = Matrix.of (fun i j ↦ (star a * a) * b i * star (b j)) := by
    ext i j
    dsimp only [A]
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, star_mul, star_star]
    rw [show (∑ k, a * b i * star (β k) * (β k * (star (b j) * star a))) =
        (star a * a) * b i * star (b j) * ∑ k, star (β k) * β k by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [hβ, mul_one]
  have htr1 : (Aᴴ * A * (Aᴴ * A)).trace = (star a * a) ^ 2 := by
    rw [hAA1]
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.of_apply]
    calc
      ∑ i, ∑ k, (star a * a) * β i * star (β k) * ((star a * a) * β k * star (β i))
          = ∑ i, ∑ k, (star a * a) ^ 2 * ((star (β i) * β i) * (star (β k) * β k)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = (star a * a) ^ 2 * ((∑ i, star (β i) * β i) * ∑ k, star (β k) * β k) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ = (star a * a) ^ 2 := by rw [hβ, mul_one, mul_one]
  have htr2 : (Aᴴ * A * (A * Aᴴ)).trace = 0 := by
    rw [hAA1, hAA2]
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.of_apply]
    have hconj_orth : ∑ i, star (β i) * b i = 0 := by
      have hstar := congrArg star horth
      simpa [star_sum, star_mul, star_star] using hstar
    calc
      ∑ i, ∑ k, (star a * a) * β i * star (β k) * ((star a * a) * b k * star (b i))
          = ∑ i, ∑ k, (star a * a) ^ 2 * ((star (b i) * β i) * (star (β k) * b k)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = (star a * a) ^ 2 * ((∑ i, star (b i) * β i) * ∑ k, star (β k) * b k) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ = 0 := by rw [horth, hconj_orth, zero_mul, mul_zero]
  have hnorm_sq : (‖A‖ : ℂ) ^ 2 = star a * a := by
    rw [ofReal_frobenius_norm_sq_eq_trace, hAA1]
    simp only [trace, diag_apply, Matrix.of_apply]
    calc
      ∑ i, (star a * a) * β i * star (β i)
          = ∑ i, (star a * a) * (star (β i) * β i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (star a * a) * ∑ i, star (β i) * β i := by rw [← Finset.mul_sum]
      _ = star a * a := by rw [hβ, mul_one]
  have hpow4 : (‖A‖ : ℂ) ^ 4 = (star a * a) ^ 2 := by
    rw [show (‖A‖ : ℂ) ^ 4 = ((‖A‖ : ℂ) ^ 2) ^ 2 by ring, hnorm_sq]
  have hc : (relaxationFunctional A A : ℂ) = (1 / 2 : ℂ) * (‖A‖ : ℂ) ^ 4 := by
    rw [ofReal_relaxationFunctional_self, mul_sub, trace_sub, htr1, htr2, sub_zero, hpow4]
  have hre := congrArg Complex.re hc
  simpa [Complex.mul_re, ← Complex.ofReal_pow] using hre

/-- On any nontrivial finite index type, a rank-one nilpotent matrix `A ≠ 0` attains the upper
bound `relaxationFunctional A A = (1 / 2) * ‖A‖ ^ 4`. -/
theorem exists_ne_zero_relaxationFunctional_self_eq_half_norm_pow_four [Nontrivial n] :
    ∃ A : Matrix n n ℂ, A ≠ 0 ∧ relaxationFunctional A A = (1 / 2 : ℝ) * ‖A‖ ^ 4 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  let b : n → ℂ := Pi.single i 1
  let β : n → ℂ := Pi.single j 1
  have hb : ∑ k, star (b k) * b k = 1 := by
    simp [b, Pi.single_apply]
  have hβ : ∑ k, star (β k) * β k = 1 := by
    simp [β, Pi.single_apply]
  have horth : ∑ k, star (b k) * β k = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [b, β, hij]
    · simp [b, hki]
  let A : Matrix n n ℂ := Matrix.of (fun r s ↦ (1 : ℂ) * b r * star (β s))
  have hA_ne : A ≠ 0 := fun h ↦ by
    have hij_val : A i j = 0 := by simp [h]
    simp [A, b, β] at hij_val
  exact ⟨A, hA_ne, relaxationFunctional_self_rankOne_eq_half_norm_pow_four 1 b β hb hβ horth⟩

/-- Optimality of the upper-bound constant `1 / 2` for `relaxationFunctional A A` whenever `n` is
nontrivial. -/
theorem isLeast_relaxationFunctional_self_upper_const [Nontrivial n] :
    IsLeast {c : ℝ | ∀ A : Matrix n n ℂ, relaxationFunctional A A ≤ c * ‖A‖ ^ 4} (1 / 2) := by
  refine ⟨fun A ↦ relaxationFunctional_self_le_half_norm_pow_four A, fun c hc ↦ ?_⟩
  obtain ⟨A, hA_ne, hA_eq⟩ :=
    exists_ne_zero_relaxationFunctional_self_eq_half_norm_pow_four (n := n)
  have hnorm_pos : 0 < ‖A‖ ^ 4 := pow_pos (norm_pos_iff.mpr hA_ne) 4
  have hle := hc A
  rw [hA_eq] at hle
  nlinarith

/-- On a subsingleton index type (`n = 1`), no nonzero matrix can attain the upper bound
`r(A, A) = (1 / 2) * ‖A‖ ^ 4`. -/
theorem not_exists_ne_zero_relaxationFunctional_self_eq_half_norm_pow_four_of_subsingleton
    [Subsingleton n] :
    ¬ ∃ A : Matrix n n ℂ, A ≠ 0 ∧ relaxationFunctional A A = (1 / 2 : ℝ) * ‖A‖ ^ 4 := by
  rintro ⟨A, hA_ne, hA_eq⟩
  rw [relaxationFunctional_eq_zero_of_subsingleton] at hA_eq
  have hnorm_pos : 0 < ‖A‖ ^ 4 := pow_pos (norm_pos_iff.mpr hA_ne) 4
  linarith

end DiagonalCase

/-! ### 2. Relation with the Böttcher–Wenzel Inequality -/

section BottcherWenzelRelation

variable {n : Type*} [Fintype n]

/-- When `B` is normal, the relaxation functional reduces to half the squared Frobenius norm of
`[A, B]`: `relaxationFunctional A B = (1 / 2) * ‖A * B - B * A‖ ^ 2`. -/
theorem relaxationFunctional_of_isStarNormal_right (A B : Matrix n n ℂ) [IsStarNormal B] :
    relaxationFunctional A B = (1 / 2 : ℝ) * ‖A * B - B * A‖ ^ 2 := by
  have hcomm : Bᴴ * B = B * Bᴴ := by
    simpa only [star_eq_conjTranspose] using star_comm_self' B
  have hnorm : Bᴴ * B - B * Bᴴ = 0 := sub_eq_zero.mpr hcomm
  rw [relaxationFunctional_eq_norm_commutator_add_re_trace, hnorm, Matrix.mul_zero, trace_zero,
    Complex.zero_re, add_zero]

/-- Restricted upper bound for normal `B`:
`relaxationFunctional A B ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem relaxationFunctional_le_of_isStarNormal_right (A B : Matrix n n ℂ) [IsStarNormal B] :
    relaxationFunctional A B ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [relaxationFunctional_of_isStarNormal_right]
  have hBW := frobenius_norm_sq_mul_sub_mul_le A B
  linarith

/-- Sharpness of the normal-`B` upper bound for nontrivial index types: there exist nonzero `A, B`
with `B` normal attaining `relaxationFunctional A B = ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem exists_isStarNormal_right_relaxationFunctional_eq_norm_sq_mul [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ IsStarNormal B ∧ relaxationFunctional A B = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨A, B, hA, hB, _, hBnorm, _, heq⟩ :=
    exists_isHermitian_and_frobenius_norm_sq_mul_sub_mul_eq (𝕜 := ℂ) (n := n)
  refine ⟨A, B, hA, hB, hBnorm, ?_⟩
  rw [relaxationFunctional_of_isStarNormal_right, heq]
  ring

/-- Optimality of the constant `1` for normal `B` when `n` is nontrivial. -/
theorem isLeast_relaxationFunctional_isStarNormal_right_const [Nontrivial n] :
    IsLeast
      {c : ℝ | ∀ A B : Matrix n n ℂ, IsStarNormal B →
        relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2} 1 := by
  refine ⟨fun A B _ ↦ by
    simpa only [one_mul] using relaxationFunctional_le_of_isStarNormal_right A B, fun c hc ↦ ?_⟩
  obtain ⟨A, B, hA_ne, hB_ne, hB_norm, h_eq⟩ :=
    exists_isStarNormal_right_relaxationFunctional_eq_norm_sq_mul (n := n)
  have hAB_pos : 0 < ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr hA_ne) 2) (pow_pos (norm_pos_iff.mpr hB_ne) 2)
  have hle := hc A B hB_norm
  rw [h_eq] at hle
  nlinarith

/-- General Böttcher–Wenzel upper bound for the relaxation functional:
`relaxationFunctional A B ≤ √2 * ‖A‖ ^ 2 * ‖B‖ ^ 2` for all `A, B : Matrix n n ℂ`. -/
theorem relaxationFunctional_le_sqrt_two_mul_norm_sq (A B : Matrix n n ℂ) :
    relaxationFunctional A B ≤ √2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have h1 : (⟪B * A - A * B, B * A⟫_ℂ).re ≤ √2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
    calc
      (⟪B * A - A * B, B * A⟫_ℂ).re ≤ ‖⟪B * A - A * B, B * A⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖B * A - A * B‖ * ‖B * A‖ := norm_inner_le_norm _ _
      _ ≤ (√2 * ‖B‖ * ‖A‖) * (‖B‖ * ‖A‖) :=
        mul_le_mul (frobenius_norm_mul_sub_mul_le B A) (frobenius_norm_mul B A)
          (norm_nonneg _) (by positivity)
      _ = √2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by ring
  have h2 : (⟪B * Aᴴ - Aᴴ * B, B * Aᴴ⟫_ℂ).re ≤ √2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
    calc
      (⟪B * Aᴴ - Aᴴ * B, B * Aᴴ⟫_ℂ).re ≤ ‖⟪B * Aᴴ - Aᴴ * B, B * Aᴴ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖B * Aᴴ - Aᴴ * B‖ * ‖B * Aᴴ‖ := norm_inner_le_norm _ _
      _ ≤ (√2 * ‖B‖ * ‖Aᴴ‖) * (‖B‖ * ‖Aᴴ‖) :=
        mul_le_mul (frobenius_norm_mul_sub_mul_le B Aᴴ) (frobenius_norm_mul B Aᴴ)
          (norm_nonneg _) (by positivity)
      _ = √2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
        rw [frobenius_norm_conjTranspose]
        ring
  rw [relaxationFunctional_def]
  have hhalf :
      ((1 / 2 : ℂ) * (⟪B * A - A * B, B * A⟫_ℂ + ⟪B * Aᴴ - Aᴴ * B, B * Aᴴ⟫_ℂ)).re =
      (1 / 2 : ℝ) * ((⟪B * A - A * B, B * A⟫_ℂ).re + (⟪B * Aᴴ - Aᴴ * B, B * Aᴴ⟫_ℂ).re) := by
    simp [Complex.mul_re]
  rw [hhalf]
  linarith

end BottcherWenzelRelation

end Papers.arxiv_2106_08016
