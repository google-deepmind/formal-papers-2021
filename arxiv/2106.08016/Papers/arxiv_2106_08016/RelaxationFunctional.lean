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

public import Papers.arxiv_2106_08016.Defs

/-!
# Algebraic Identities and Structural Properties of the Relaxation Functional

This module establishes the foundational algebraic identities and structural properties of the
relaxation functional $r(A, B)$ from Section 2 of Chruściński–Fujii–Kimura–Ohno,
*Constraints for the spectra of generators of quantum dynamical semigroups*
(`RFunctDynamicalSemigroup_LAA.tex`, `arXiv:2106.08016v2`),
strictly inside `namespace Papers.arxiv_2106_08016`:

- **Cartesian Hermitian/skew-Hermitian helpers**: conjugate-transpose invariance, tracelessness
  preservation, Pythagorean Frobenius norm identity
  `frobenius_norm_sq_eq_hermitianPart_add_skewHermitianPart`, and self-adjointness of the
  anticommutator `Ring.anticommutator A Aᴴ`.
- **Equivalent trace, anticommutator, commutator, and Lie-bracket identities**:
  trace expansions (`ofReal_relaxationFunctional_eq_trace_expand`,
  `relaxationFunctional_eq_re_trace_expand`), anticommutator trace form
  (`relaxationFunctional_eq_anticommutator_sub_re_trace`), and commutator-norm identities
  (`ofReal_relaxationFunctional_eq_norm_commutator_add_trace`,
  `ofReal_relaxationFunctional_eq_quarter_norm_commutator_add_trace`, and adjoint/Lie variants).
- **Asymmetry witness, quartic scaling, unitary invariance, submatrix reindexing, and Cartesian
  additivity**: $2 \times 2$ counterexample `asymmetryExampleA`, `asymmetryExampleB` showing
  $r(A, B) \ne r(B, A)$, quartic scaling $r(\alpha A, \beta B) = |\alpha|^2 |\beta|^2 r(A, B)$,
  unitary conjugation invariance, equivalence reindexing, and Cartesian additivity
  `relaxationFunctional_eq_add_cartesian`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_08016

open Matrix PaperLib

/-! ### 1. Cartesian Decomposition and Anticommutator Helpers -/

section CartesianAndAnticommutator

/-- `Matrix.hermitianPart A` equals its own conjugate transpose. -/
theorem conjTranspose_hermitianPart {n : Type*} (A : Matrix n n ℂ) :
    A.hermitianPartᴴ = A.hermitianPart :=
  (isHermitian_hermitianPart A).eq

/-- `Matrix.skewHermitianPart A` equals its own conjugate transpose. -/
theorem conjTranspose_skewHermitianPart {n : Type*} (A : Matrix n n ℂ) :
    A.skewHermitianPartᴴ = A.skewHermitianPart :=
  (isHermitian_skewHermitianPart A).eq

/-- The Hermitian part of a traceless complex matrix is traceless. -/
theorem trace_hermitianPart_eq_zero_of_trace_eq_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.trace = 0) :
    A.hermitianPart.trace = 0 := by
  rw [hermitianPart_def, trace_smul, trace_add, trace_conjTranspose, hA, star_zero, add_zero,
    smul_zero]

/-- The Hermitian imaginary part of a traceless complex matrix is traceless. -/
theorem trace_skewHermitianPart_eq_zero_of_trace_eq_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.trace = 0) :
    A.skewHermitianPart.trace = 0 := by
  rw [skewHermitianPart_def, trace_smul, trace_sub, trace_conjTranspose, hA, star_zero,
    sub_zero, smul_zero]

private lemma ofReal_frobenius_norm_sq_eq_trace {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    (‖X‖ : ℂ) ^ 2 = (Xᴴ * X).trace := by
  have h1 := (frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := ℂ) X X).symm
  have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) X
  simpa using (h1.trans h2).symm

/-- Pythagorean Frobenius identity for the Cartesian decomposition:
`‖A‖ ^ 2 = ‖A.hermitianPart‖ ^ 2 + ‖A.skewHermitianPart‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_hermitianPart_add_skewHermitianPart {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) :
    ‖A‖ ^ 2 = ‖A.hermitianPart‖ ^ 2 + ‖A.skewHermitianPart‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_frobenius_norm_sq_eq_trace, ofReal_frobenius_norm_sq_eq_trace,
    ofReal_frobenius_norm_sq_eq_trace]
  have hAR := (isHermitian_hermitianPart A).eq
  have hAI := (isHermitian_skewHermitianPart A).eq
  have hA := eq_hermitianPart_add_I_smul_skewHermitianPart A
  conv_lhs => rw [hA]
  simp only [conjTranspose_add, conjTranspose_smul, RCLike.star_def, Complex.conj_I, hAR, hAI,
    neg_smul, add_mul, mul_add, neg_mul, smul_mul_assoc, mul_smul_comm, trace_add, trace_neg,
    trace_smul, smul_eq_mul, trace_mul_comm A.skewHermitianPart A.hermitianPart]
  rw [mul_neg, ← mul_assoc, Complex.I_mul_I]
  ring

/-- The anticommutator `Ring.anticommutator A Aᴴ = A * Aᴴ + Aᴴ * A` is Hermitian. -/
theorem isHermitian_anticommutator_conjTranspose {R n : Type*} [Fintype n] [Ring R] [StarRing R]
    (A : Matrix n n R) :
    (Ring.anticommutator A Aᴴ).IsHermitian := by
  ext i j
  simp [Ring.anticommutator_def, Matrix.mul_apply, star_sum]

end CartesianAndAnticommutator

/-! ### 2. Equivalent Trace, Anticommutator, and Commutator Identities -/

section Identities

variable {n : Type*} [Fintype n]

private lemma trace_cycle4 (A B C D : Matrix n n ℂ) :
    (A * B * C * D).trace = (B * C * D * A).trace := by
  rw [Matrix.mul_assoc A B C, Matrix.mul_assoc A (B * C) D, trace_mul_comm]

private lemma inner_commutator_add_conjTranspose_eq_trace (A B : Matrix n n ℂ) :
    ⟪B * A - A * B, B * A⟫_ℂ + ⟪B * Aᴴ - Aᴴ * B, B * Aᴴ⟫_ℂ =
      (Aᴴ * A * Bᴴ * B + A * Aᴴ * Bᴴ * B - Aᴴ * B * A * Bᴴ - B * Aᴴ * Bᴴ * A).trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_sub, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, sub_mul, sub_mul, trace_sub, trace_sub]
  have h1 : (Aᴴ * Bᴴ * (B * A)).trace = (A * Aᴴ * Bᴴ * B).trace := by
    rw [← Matrix.mul_assoc, trace_cycle4, trace_cycle4, trace_cycle4]
  have h2 : (Bᴴ * Aᴴ * (B * A)).trace = (Aᴴ * B * A * Bᴴ).trace := by
    rw [← Matrix.mul_assoc, trace_cycle4]
  have h3 : (A * Bᴴ * (B * Aᴴ)).trace = (Aᴴ * A * Bᴴ * B).trace := by
    rw [← Matrix.mul_assoc, trace_cycle4, trace_cycle4, trace_cycle4]
  have h4 : (Bᴴ * A * (B * Aᴴ)).trace = (B * Aᴴ * Bᴴ * A).trace := by
    rw [← Matrix.mul_assoc, trace_cycle4, trace_cycle4]
  rw [h1, h2, h3, h4, trace_sub, trace_sub, trace_add]
  ring

private lemma im_trace_expand_eq_zero (A B : Matrix n n ℂ) :
    (Aᴴ * A * Bᴴ * B + A * Aᴴ * Bᴴ * B - Aᴴ * B * A * Bᴴ - B * Aᴴ * Bᴴ * A).trace.im = 0 := by
  let M : Matrix n n ℂ :=
    Aᴴ * A * Bᴴ * B + A * Aᴴ * Bᴴ * B - Aᴴ * B * A * Bᴴ - B * Aᴴ * Bᴴ * A
  have hstar : star M.trace = M.trace := by
    rw [← trace_conjTranspose]
    have hM : Mᴴ =
        Bᴴ * B * Aᴴ * A + Bᴴ * B * A * Aᴴ - B * Aᴴ * Bᴴ * A - Aᴴ * B * A * Bᴴ := by
      simp only [M, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    have ha : (Bᴴ * B * Aᴴ * A).trace = (Aᴴ * A * Bᴴ * B).trace := by
      rw [trace_cycle4, trace_cycle4]
    have hb : (Bᴴ * B * A * Aᴴ).trace = (A * Aᴴ * Bᴴ * B).trace := by
      rw [trace_cycle4, trace_cycle4]
    rw [hM, trace_sub, trace_sub, trace_add, ha, hb]
    simp only [M, trace_sub, trace_add]
    ring
  exact Complex.conj_eq_iff_im.mp hstar

private lemma ofReal_relaxationFunctional_eq_inner (A B : Matrix n n ℂ) :
    (relaxationFunctional A B : ℂ) =
      (1 / 2 : ℂ) * (⟪B * A - A * B, B * A⟫_ℂ + ⟪B * Aᴴ - Aᴴ * B, B * Aᴴ⟫_ℂ) := by
  rw [relaxationFunctional_def]
  have him : ((1 / 2 : ℂ) * (⟪B * A - A * B, B * A⟫_ℂ + ⟪B * Aᴴ - Aᴴ * B, B * Aᴴ⟫_ℂ)).im = 0 := by
    rw [inner_commutator_add_conjTranspose_eq_trace, Complex.mul_im, im_trace_expand_eq_zero]
    norm_num
  exact Complex.ext rfl (by simpa using him.symm)

/-- Lie-bracket definition identity for `relaxationFunctional` in `ℂ`:
`(relaxationFunctional A B : ℂ) = (1 / 2) * (⟪⁅B, A⁆, B * A⟫_ℂ + ⟪⁅B, Aᴴ⁆, B * Aᴴ⟫_ℂ)`. -/
theorem ofReal_relaxationFunctional_eq_lie (A B : Matrix n n ℂ) :
    (relaxationFunctional A B : ℂ) =
      (1 / 2 : ℂ) * (⟪⁅B, A⁆, B * A⟫_ℂ + ⟪⁅B, Aᴴ⁆, B * Aᴴ⟫_ℂ) := by
  simpa only [Ring.lie_def] using ofReal_relaxationFunctional_eq_inner A B

/-- Real Lie-bracket definition identity for `relaxationFunctional`. -/
theorem relaxationFunctional_eq_lie (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      ((1 / 2 : ℂ) * (⟪⁅B, A⁆, B * A⟫_ℂ + ⟪⁅B, Aᴴ⁆, B * Aᴴ⟫_ℂ)).re := by
  simpa only [Ring.lie_def] using relaxationFunctional_def A B

/-- When `A` is Hermitian, `(relaxationFunctional A B : ℂ) = ⟪B * A - A * B, B * A⟫_ℂ`. -/
theorem relaxationFunctional_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (B : Matrix n n ℂ) :
    (relaxationFunctional A B : ℂ) = ⟪B * A - A * B, B * A⟫_ℂ := by
  rw [ofReal_relaxationFunctional_eq_inner, hA.eq]
  ring

/-- When `A` is Hermitian, `relaxationFunctional A B = (⟪B * A - A * B, B * A⟫_ℂ).re`. -/
theorem relaxationFunctional_eq_re_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (B : Matrix n n ℂ) :
    relaxationFunctional A B = (⟪B * A - A * B, B * A⟫_ℂ).re := by
  have h := congrArg Complex.re (relaxationFunctional_of_isHermitian hA B)
  simpa using h

/-- Trace expansion of `relaxationFunctional` in `ℂ`:
`(relaxationFunctional A B : ℂ) = (1 / 2) * (Aᴴ * A * Bᴴ * B + A * Aᴴ * Bᴴ * B - ...).trace`. -/
theorem ofReal_relaxationFunctional_eq_trace_expand (A B : Matrix n n ℂ) :
    (relaxationFunctional A B : ℂ) =
      (1 / 2 : ℂ) *
        (Aᴴ * A * Bᴴ * B + A * Aᴴ * Bᴴ * B - Aᴴ * B * A * Bᴴ - B * Aᴴ * Bᴴ * A).trace := by
  rw [ofReal_relaxationFunctional_eq_inner, inner_commutator_add_conjTranspose_eq_trace]

/-- Real trace expansion of `relaxationFunctional`:
`relaxationFunctional A B = (1 / 2) * (Aᴴ * A * Bᴴ * B + A * Aᴴ * Bᴴ * B - ...).trace.re`. -/
theorem relaxationFunctional_eq_re_trace_expand (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      (1 / 2 : ℝ) *
        (Aᴴ * A * Bᴴ * B + A * Aᴴ * Bᴴ * B - Aᴴ * B * A * Bᴴ - B * Aᴴ * Bᴴ * A).trace.re := by
  have h := congrArg Complex.re (ofReal_relaxationFunctional_eq_trace_expand A B)
  simpa [Complex.mul_re] using h

private lemma isHermitian_im_trace_mul_eq_zero {X Y : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (X * Y).trace.im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← RCLike.star_def, ← trace_conjTranspose, conjTranspose_mul, hX.eq, hY.eq, trace_mul_comm]

/-- The product of `Ring.anticommutator A Aᴴ` and `Bᴴ * B` has real trace. -/
theorem im_trace_anticommutator_mul_conjTranspose_mul_eq_zero (A B : Matrix n n ℂ) :
    (Ring.anticommutator A Aᴴ * (Bᴴ * B)).trace.im = 0 :=
  isHermitian_im_trace_mul_eq_zero (isHermitian_anticommutator_conjTranspose A)
    (isHermitian_conjTranspose_mul_self B)

/-- Anticommutator trace expansion of `relaxationFunctional`:
`r(A, B) = (1 / 2) * (Ring.anticommutator A Aᴴ * (Bᴴ * B)).trace.re - (Aᴴ * B * A * Bᴴ).trace.re`.
-/
theorem relaxationFunctional_eq_anticommutator_sub_re_trace (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      (1 / 2 : ℝ) * (Ring.anticommutator A Aᴴ * (Bᴴ * B)).trace.re -
        (Aᴴ * B * A * Bᴴ).trace.re := by
  have hconj : (B * Aᴴ * Bᴴ * A).trace = star (Aᴴ * B * A * Bᴴ).trace := by
    rw [← trace_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hanti : Ring.anticommutator A Aᴴ * (Bᴴ * B) = A * Aᴴ * Bᴴ * B + Aᴴ * A * Bᴴ * B := by
    rw [Ring.anticommutator_def, add_mul]
    simp only [Matrix.mul_assoc]
  rw [relaxationFunctional_eq_re_trace_expand, trace_sub, trace_sub, trace_add, hconj, hanti,
    trace_add]
  simp only [Complex.sub_re, Complex.add_re, RCLike.star_def, Complex.conj_re]
  linarith

/-- The trace of `Aᴴ * A * (Bᴴ * B - B * Bᴴ)` is real. -/
theorem im_trace_conjTranspose_mul_self_mul_commutator_eq_zero (A B : Matrix n n ℂ) :
    (Aᴴ * A * (Bᴴ * B - B * Bᴴ)).trace.im = 0 :=
  isHermitian_im_trace_mul_eq_zero (isHermitian_conjTranspose_mul_self A)
    ((isHermitian_conjTranspose_mul_self B).sub (isHermitian_mul_conjTranspose_self B))

/-- The trace of `A * Aᴴ * (Bᴴ * B - B * Bᴴ)` is real. -/
theorem im_trace_mul_conjTranspose_self_mul_commutator_eq_zero (A B : Matrix n n ℂ) :
    (A * Aᴴ * (Bᴴ * B - B * Bᴴ)).trace.im = 0 :=
  isHermitian_im_trace_mul_eq_zero (isHermitian_mul_conjTranspose_self A)
    ((isHermitian_conjTranspose_mul_self B).sub (isHermitian_mul_conjTranspose_self B))

/-- The trace of `Ring.anticommutator A Aᴴ * (Bᴴ * B - B * Bᴴ)` is real. -/
theorem im_trace_anticommutator_mul_commutator_eq_zero (A B : Matrix n n ℂ) :
    (Ring.anticommutator A Aᴴ * (Bᴴ * B - B * Bᴴ)).trace.im = 0 :=
  isHermitian_im_trace_mul_eq_zero (isHermitian_anticommutator_conjTranspose A)
    ((isHermitian_conjTranspose_mul_self B).sub (isHermitian_mul_conjTranspose_self B))

/-- Commutator-norm identity for `relaxationFunctional` in `ℂ`:
`(relaxationFunctional A B : ℂ) =
  (1 / 2) * (‖A * B - B * A‖ ^ 2 + (Aᴴ * A * (Bᴴ * B - B * Bᴴ)).trace)`. -/
theorem ofReal_relaxationFunctional_eq_norm_commutator_add_trace (A B : Matrix n n ℂ) :
    (relaxationFunctional A B : ℂ) =
      (1 / 2 : ℂ) *
        (((‖A * B - B * A‖ ^ 2 : ℝ) : ℂ) + (Aᴴ * A * (Bᴴ * B - B * Bᴴ)).trace) := by
  rw [ofReal_relaxationFunctional_eq_trace_expand, Complex.ofReal_pow,
    ofReal_frobenius_norm_sq_eq_trace]
  have hnorm : ((A * B - B * A)ᴴ * (A * B - B * A)).trace =
      (Aᴴ * A * B * Bᴴ + A * Aᴴ * Bᴴ * B - Aᴴ * B * A * Bᴴ - B * Aᴴ * Bᴴ * A).trace := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, sub_mul, mul_sub, mul_sub]
    have h1 : (Bᴴ * Aᴴ * (A * B)).trace = (Aᴴ * A * B * Bᴴ).trace := by
      rw [← Matrix.mul_assoc, trace_cycle4]
    have h2 : (Bᴴ * Aᴴ * (B * A)).trace = (Aᴴ * B * A * Bᴴ).trace := by
      rw [← Matrix.mul_assoc, trace_cycle4]
    have h3 : (Aᴴ * Bᴴ * (A * B)).trace = (B * Aᴴ * Bᴴ * A).trace := by
      rw [← Matrix.mul_assoc, trace_cycle4, trace_cycle4, trace_cycle4]
    have h4 : (Aᴴ * Bᴴ * (B * A)).trace = (A * Aᴴ * Bᴴ * B).trace := by
      rw [← Matrix.mul_assoc, trace_cycle4, trace_cycle4, trace_cycle4]
    simp only [trace_sub, trace_add, h1, h2, h3, h4]
    ring
  rw [hnorm, mul_sub, trace_sub, ← trace_add]
  congr 1
  simp only [trace_sub, trace_add, Matrix.mul_assoc]
  ring

/-- Real commutator-norm identity for `relaxationFunctional`. -/
theorem relaxationFunctional_eq_norm_commutator_add_re_trace (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      (1 / 2 : ℝ) * (‖A * B - B * A‖ ^ 2 + (Aᴴ * A * (Bᴴ * B - B * Bᴴ)).trace.re) := by
  have h := congrArg Complex.re (ofReal_relaxationFunctional_eq_norm_commutator_add_trace A B)
  simpa [Complex.mul_re, ← Complex.ofReal_pow] using h

/-- Lie-bracket commutator-norm identity for `relaxationFunctional`:
`relaxationFunctional A B = (1 / 2) * (‖⁅A, B⁆‖ ^ 2 + (Aᴴ * A * ⁅Bᴴ, B⁆).trace.re)`. -/
theorem relaxationFunctional_eq_norm_lie_add_re_trace (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      (1 / 2 : ℝ) * (‖⁅A, B⁆‖ ^ 2 + (Aᴴ * A * ⁅Bᴴ, B⁆).trace.re) := by
  simpa only [Ring.lie_def] using relaxationFunctional_eq_norm_commutator_add_re_trace A B

/-- Adjoint commutator-norm identity for `relaxationFunctional` in `ℂ`:
`(relaxationFunctional A B : ℂ) = (1 / 2) * (‖Aᴴ * Bᴴ - Bᴴ * Aᴴ‖ ^ 2 + ...)`. -/
theorem ofReal_relaxationFunctional_eq_norm_conjTranspose_commutator_add_trace
    (A B : Matrix n n ℂ) :
    (relaxationFunctional A B : ℂ) =
      (1 / 2 : ℂ) *
        (((‖Aᴴ * Bᴴ - Bᴴ * Aᴴ‖ ^ 2 : ℝ) : ℂ) + (Aᴴ * A * (Bᴴ * B - B * Bᴴ)).trace) := by
  have hnorm : ‖Aᴴ * Bᴴ - Bᴴ * Aᴴ‖ = ‖A * B - B * A‖ := by
    have hconj : Aᴴ * Bᴴ - Bᴴ * Aᴴ = -(A * B - B * A)ᴴ := by
      simp [conjTranspose_sub, conjTranspose_mul]
    rw [hconj, norm_neg, frobenius_norm_conjTranspose]
  rw [hnorm]
  exact ofReal_relaxationFunctional_eq_norm_commutator_add_trace A B

/-- Real adjoint commutator-norm identity for `relaxationFunctional`. -/
theorem relaxationFunctional_eq_norm_conjTranspose_commutator_add_re_trace
    (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      (1 / 2 : ℝ) * (‖Aᴴ * Bᴴ - Bᴴ * Aᴴ‖ ^ 2 + (Aᴴ * A * (Bᴴ * B - B * Bᴴ)).trace.re) := by
  have h := congrArg Complex.re
    (ofReal_relaxationFunctional_eq_norm_conjTranspose_commutator_add_trace A B)
  simpa [Complex.mul_re, ← Complex.ofReal_pow] using h

/-- Right-adjoint commutator-norm identity for `relaxationFunctional` in `ℂ`:
`(relaxationFunctional A B : ℂ) = (1 / 2) * (‖A * Bᴴ - Bᴴ * A‖ ^ 2 + ...)`. -/
theorem ofReal_relaxationFunctional_eq_norm_commutator_conjTranspose_right_add_trace
    (A B : Matrix n n ℂ) :
    (relaxationFunctional A B : ℂ) =
      (1 / 2 : ℂ) *
        (((‖A * Bᴴ - Bᴴ * A‖ ^ 2 : ℝ) : ℂ) + (A * Aᴴ * (Bᴴ * B - B * Bᴴ)).trace) := by
  have h := ofReal_relaxationFunctional_eq_norm_conjTranspose_commutator_add_trace Aᴴ B
  simpa [relaxationFunctional_conjTranspose_left, conjTranspose_conjTranspose] using h

/-- Real right-adjoint commutator-norm identity for `relaxationFunctional`. -/
theorem relaxationFunctional_eq_norm_commutator_conjTranspose_right_add_re_trace
    (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      (1 / 2 : ℝ) * (‖A * Bᴴ - Bᴴ * A‖ ^ 2 + (A * Aᴴ * (Bᴴ * B - B * Bᴴ)).trace.re) := by
  have h := congrArg Complex.re
    (ofReal_relaxationFunctional_eq_norm_commutator_conjTranspose_right_add_trace A B)
  simpa [Complex.mul_re, ← Complex.ofReal_pow] using h

/-- Left-adjoint commutator-norm identity for `relaxationFunctional` in `ℂ`:
`(relaxationFunctional A B : ℂ) = (1 / 2) * (‖Aᴴ * B - B * Aᴴ‖ ^ 2 + ...)`. -/
theorem ofReal_relaxationFunctional_eq_norm_conjTranspose_left_commutator_add_trace
    (A B : Matrix n n ℂ) :
    (relaxationFunctional A B : ℂ) =
      (1 / 2 : ℂ) *
        (((‖Aᴴ * B - B * Aᴴ‖ ^ 2 : ℝ) : ℂ) + (A * Aᴴ * (Bᴴ * B - B * Bᴴ)).trace) := by
  have h := ofReal_relaxationFunctional_eq_norm_commutator_add_trace Aᴴ B
  simpa [relaxationFunctional_conjTranspose_left, conjTranspose_conjTranspose] using h

/-- Real left-adjoint commutator-norm identity for `relaxationFunctional`. -/
theorem relaxationFunctional_eq_norm_conjTranspose_left_commutator_add_re_trace
    (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      (1 / 2 : ℝ) * (‖Aᴴ * B - B * Aᴴ‖ ^ 2 + (A * Aᴴ * (Bᴴ * B - B * Bᴴ)).trace.re) := by
  have h := congrArg Complex.re
    (ofReal_relaxationFunctional_eq_norm_conjTranspose_left_commutator_add_trace A B)
  simpa [Complex.mul_re, ← Complex.ofReal_pow] using h

/-- Symmetrized commutator-anticommutator identity for `relaxationFunctional` in `ℂ`:
`(relaxationFunctional A B : ℂ) = (1 / 4) * (‖A * B - B * A‖ ^ 2 + ‖Aᴴ * B - B * Aᴴ‖ ^ 2 + ...)`. -/
theorem ofReal_relaxationFunctional_eq_quarter_norm_commutator_add_trace (A B : Matrix n n ℂ) :
    (relaxationFunctional A B : ℂ) =
      (1 / 4 : ℂ) *
        (((‖A * B - B * A‖ ^ 2 : ℝ) : ℂ) + ((‖Aᴴ * B - B * Aᴴ‖ ^ 2 : ℝ) : ℂ) +
          (Ring.anticommutator A Aᴴ * (Bᴴ * B - B * Bᴴ)).trace) := by
  have h1 := ofReal_relaxationFunctional_eq_norm_commutator_add_trace A B
  have h2 := ofReal_relaxationFunctional_eq_norm_conjTranspose_left_commutator_add_trace A B
  have hanti : (Ring.anticommutator A Aᴴ * (Bᴴ * B - B * Bᴴ)).trace =
      (Aᴴ * A * (Bᴴ * B - B * Bᴴ)).trace + (A * Aᴴ * (Bᴴ * B - B * Bᴴ)).trace := by
    rw [Ring.anticommutator_def, add_mul, trace_add, add_comm]
  rw [hanti]
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

/-- Real symmetrized commutator-anticommutator identity for `relaxationFunctional`. -/
theorem relaxationFunctional_eq_quarter_norm_commutator_add_re_trace (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      (1 / 4 : ℝ) *
        (‖A * B - B * A‖ ^ 2 + ‖Aᴴ * B - B * Aᴴ‖ ^ 2 +
          (Ring.anticommutator A Aᴴ * (Bᴴ * B - B * Bᴴ)).trace.re) := by
  have h := congrArg Complex.re
    (ofReal_relaxationFunctional_eq_quarter_norm_commutator_add_trace A B)
  simpa [Complex.mul_re, ← Complex.ofReal_pow] using h

/-- Lie-bracket symmetrized commutator-anticommutator identity for `relaxationFunctional`. -/
theorem relaxationFunctional_eq_quarter_norm_lie_add_re_trace (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      (1 / 4 : ℝ) *
        (‖⁅A, B⁆‖ ^ 2 + ‖⁅Aᴴ, B⁆‖ ^ 2 +
          (Ring.anticommutator A Aᴴ * ⁅Bᴴ, B⁆).trace.re) := by
  simpa only [Ring.lie_def] using
    relaxationFunctional_eq_quarter_norm_commutator_add_re_trace A B

end Identities

/-! ### 3. Asymmetry Witness, Quartic Scaling, Unitary Invariance, and Cartesian Additivity -/

section StructuralProperties

/-- First matrix in the $2 \times 2$ asymmetry example: row-major entries `(0, 1; 1, 1)`. -/
def asymmetryExampleA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1

/-- Definitional expansion of `asymmetryExampleA`. -/
theorem asymmetryExampleA_def :
    asymmetryExampleA = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1 :=
  by rfl

/-- Entrywise evaluation of `asymmetryExampleA`. -/
@[simp, grind =]
theorem asymmetryExampleA_apply (i j : Fin 2) :
    asymmetryExampleA i j = if i = 0 ∧ j = 0 then 0 else 1 :=
  by rfl

/-- Second matrix in the $2 \times 2$ asymmetry example: row-major entries `(0, 0; 1, 0)`. -/
def asymmetryExampleB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional expansion of `asymmetryExampleB`. -/
theorem asymmetryExampleB_def :
    asymmetryExampleB = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 :=
  by rfl

/-- Entrywise evaluation of `asymmetryExampleB`. -/
@[simp, grind =]
theorem asymmetryExampleB_apply (i j : Fin 2) :
    asymmetryExampleB i j = if i = 1 ∧ j = 0 then 1 else 0 :=
  by rfl

/-- Explicit value `r(asymmetryExampleA, asymmetryExampleB) = 1`. -/
theorem relaxationFunctional_asymmetryExampleA_asymmetryExampleB :
    relaxationFunctional asymmetryExampleA asymmetryExampleB = 1 := by
  rw [relaxationFunctional_eq_re_trace_expand]
  simp only [trace, diag_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, conjTranspose_apply, asymmetryExampleA_apply, asymmetryExampleB_apply]
  norm_num [Complex.star_def]

/-- Explicit value `r(asymmetryExampleB, asymmetryExampleA) = 3 / 2`. -/
theorem relaxationFunctional_asymmetryExampleB_asymmetryExampleA :
    relaxationFunctional asymmetryExampleB asymmetryExampleA = 3 / 2 := by
  rw [relaxationFunctional_eq_re_trace_expand]
  simp only [trace, diag_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, conjTranspose_apply, asymmetryExampleA_apply, asymmetryExampleB_apply]
  norm_num [Complex.star_def]

/-- `relaxationFunctional` is asymmetric: `r(A, B) ≠ r(B, A)` in general. -/
theorem relaxationFunctional_asymmetry_witness :
    relaxationFunctional asymmetryExampleA asymmetryExampleB ≠
      relaxationFunctional asymmetryExampleB asymmetryExampleA := by
  rw [relaxationFunctional_asymmetryExampleA_asymmetryExampleB,
    relaxationFunctional_asymmetryExampleB_asymmetryExampleA]
  norm_num

variable {n : Type*} [Fintype n]

/-- Homogeneous quadratic scaling in the first argument of `relaxationFunctional`. -/
@[simp, grind =]
theorem relaxationFunctional_smul_left (α : ℂ) (A B : Matrix n n ℂ) :
    relaxationFunctional (α • A) B = ‖α‖ ^ 2 * relaxationFunctional A B := by
  have hnorm1 : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hnorm2 : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hnorm1]
  have hM : (α • A)ᴴ * (α • A) * Bᴴ * B + (α • A) * (α • A)ᴴ * Bᴴ * B -
      (α • A)ᴴ * B * (α • A) * Bᴴ - B * (α • A)ᴴ * Bᴴ * (α • A) =
      ((‖α‖ ^ 2 : ℝ) : ℂ) •
        (Aᴴ * A * Bᴴ * B + A * Aᴴ * Bᴴ * B - Aᴴ * B * A * Bᴴ - B * Aᴴ * Bᴴ * A) := by
    simp only [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hnorm1, hnorm2,
      smul_add, smul_sub]
  rw [relaxationFunctional_eq_re_trace_expand, relaxationFunctional_eq_re_trace_expand, hM,
    trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

/-- Homogeneous quadratic scaling in the second argument of `relaxationFunctional`. -/
@[simp, grind =]
theorem relaxationFunctional_smul_right (β : ℂ) (A B : Matrix n n ℂ) :
    relaxationFunctional A (β • B) = ‖β‖ ^ 2 * relaxationFunctional A B := by
  have hnorm1 : star β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hnorm2 : β * star β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hnorm1]
  have hM : Aᴴ * A * (β • B)ᴴ * (β • B) + A * Aᴴ * (β • B)ᴴ * (β • B) -
      Aᴴ * (β • B) * A * (β • B)ᴴ - (β • B) * Aᴴ * (β • B)ᴴ * A =
      ((‖β‖ ^ 2 : ℝ) : ℂ) •
        (Aᴴ * A * Bᴴ * B + A * Aᴴ * Bᴴ * B - Aᴴ * B * A * Bᴴ - B * Aᴴ * Bᴴ * A) := by
    simp only [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hnorm1, hnorm2,
      smul_add, smul_sub]
  rw [relaxationFunctional_eq_re_trace_expand, relaxationFunctional_eq_re_trace_expand, hM,
    trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

/-- Joint quartic scaling: `r(α • A, β • B) = ‖α‖ ^ 2 * ‖β‖ ^ 2 * r(A, B)`. -/
theorem relaxationFunctional_smul (α β : ℂ) (A B : Matrix n n ℂ) :
    relaxationFunctional (α • A) (β • B) = ‖α‖ ^ 2 * ‖β‖ ^ 2 * relaxationFunctional A B := by
  rw [relaxationFunctional_smul_left, relaxationFunctional_smul_right]
  ring

private lemma trace_unitary_conj_aux [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    (U * M * Uᴴ).trace = M.trace := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  rw [trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

/-- Unitary conjugation invariance:
`relaxationFunctional (U * A * Uᴴ) (U * B * Uᴴ) = relaxationFunctional A B`. -/
theorem relaxationFunctional_unitary_conj [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    relaxationFunctional (U * A * Uᴴ) (U * B * Uᴴ) = relaxationFunctional A B := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hconj (X : Matrix n n ℂ) : (U * X * Uᴴ)ᴴ = U * Xᴴ * Uᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hmul (X Y : Matrix n n ℂ) : (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
    calc
      (U * X * Uᴴ) * (U * Y * Uᴴ) = U * X * (Uᴴ * U) * Y * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = U * (X * Y) * Uᴴ := by
        rw [hUU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [relaxationFunctional_eq_re_trace_expand, relaxationFunctional_eq_re_trace_expand]
  simp only [hconj, hmul, trace_sub, trace_add, trace_unitary_conj_aux hU]

/-- Unitary conjugation invariance with `Uᴴ * · * U`. -/
theorem relaxationFunctional_conjTranspose_unitary_conj [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    relaxationFunctional (Uᴴ * A * U) (Uᴴ * B * U) = relaxationFunctional A B := by
  have h := relaxationFunctional_unitary_conj (Unitary.star_mem hU) A B
  simpa only [star_eq_conjTranspose, conjTranspose_conjTranspose] using h

/-- Reindexing both matrices by an equivalence preserves `relaxationFunctional`. -/
theorem relaxationFunctional_submatrix_equiv {m : Type*} [Fintype m] (e : m ≃ n)
    (A B : Matrix n n ℂ) :
    relaxationFunctional (A.submatrix e e) (B.submatrix e e) = relaxationFunctional A B := by
  have htrace (M : Matrix n n ℂ) : (M.submatrix e e).trace = M.trace :=
    Finset.sum_equiv e (by simp) fun _ _ ↦ rfl
  rw [relaxationFunctional_eq_re_trace_expand, relaxationFunctional_eq_re_trace_expand]
  simp only [conjTranspose_submatrix, submatrix_mul_equiv, trace_sub, trace_add, htrace]

/-- Additivity of `relaxationFunctional (·, B)` along `X + i • Y` for Hermitian `X, Y`. -/
theorem relaxationFunctional_add_I_smul_left {X Y : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (B : Matrix n n ℂ) :
    relaxationFunctional (X + Complex.I • Y) B =
      relaxationFunctional X B + relaxationFunctional Y B := by
  have hconj : (X + Complex.I • Y)ᴴ = X - Complex.I • Y := by
    rw [conjTranspose_add, conjTranspose_smul, RCLike.star_def, Complex.conj_I, hX.eq, hY.eq,
      neg_smul, sub_eq_add_neg]
  have hanti : (X - Complex.I • Y) * (X + Complex.I • Y) +
      (X + Complex.I • Y) * (X - Complex.I • Y) = 2 • (X * X + Y * Y) := by
    rw [sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, smul_smul, Complex.I_mul_I]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcross1 : ((X - Complex.I • Y) * B * (X + Complex.I • Y) * Bᴴ).trace +
      (B * (X - Complex.I • Y) * Bᴴ * (X + Complex.I • Y)).trace =
      (X * B * X * Bᴴ + B * X * Bᴴ * X).trace + (Y * B * Y * Bᴴ + B * Y * Bᴴ * Y).trace := by
    have ha : (B * X * Bᴴ * Y).trace = (Y * B * X * Bᴴ).trace := by
      rw [trace_mul_comm (B * X * Bᴴ) Y, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hb : (B * Y * Bᴴ * X).trace = (X * B * Y * Bᴴ).trace := by
      rw [trace_mul_comm (B * Y * Bᴴ) X, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [sub_mul, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, trace_add,
      trace_sub, trace_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
    rw [ha, hb]
    ring
  have hfront : ((X - Complex.I • Y) * (X + Complex.I • Y) * Bᴴ * B).trace +
      ((X + Complex.I • Y) * (X - Complex.I • Y) * Bᴴ * B).trace =
      (Xᴴ * X * Bᴴ * B + X * Xᴴ * Bᴴ * B).trace +
        (Yᴴ * Y * Bᴴ * B + Y * Yᴴ * Bᴴ * B).trace := by
    rw [← trace_add, ← add_mul, ← add_mul, hanti, hX.eq, hY.eq]
    simp only [two_smul, trace_add, add_mul]
    ring
  rw [relaxationFunctional_eq_re_trace_expand, relaxationFunctional_eq_re_trace_expand,
    relaxationFunctional_eq_re_trace_expand, hconj, trace_sub, trace_sub, trace_add,
    trace_sub, trace_sub, trace_add, trace_sub, trace_sub, trace_add]
  have htot :
      ((X - Complex.I • Y) * (X + Complex.I • Y) * Bᴴ * B).trace +
          ((X + Complex.I • Y) * (X - Complex.I • Y) * Bᴴ * B).trace -
          ((X - Complex.I • Y) * B * (X + Complex.I • Y) * Bᴴ).trace -
          (B * (X - Complex.I • Y) * Bᴴ * (X + Complex.I • Y)).trace =
        ((Xᴴ * X * Bᴴ * B).trace + (X * Xᴴ * Bᴴ * B).trace - (Xᴴ * B * X * Bᴴ).trace -
            (B * Xᴴ * Bᴴ * X).trace) +
          ((Yᴴ * Y * Bᴴ * B).trace + (Y * Yᴴ * Bᴴ * B).trace - (Yᴴ * B * Y * Bᴴ).trace -
            (B * Yᴴ * Bᴴ * Y).trace) := by
    rw [sub_sub, sub_sub, sub_sub, hfront, hcross1, hX.eq, hY.eq]
    simp only [trace_add]
    ring
  rw [htot, Complex.add_re, mul_add]

/-- **Cartesian additivity**:
`r(A, B) = r(A.hermitianPart, B) + r(A.skewHermitianPart, B)`. -/
theorem relaxationFunctional_eq_add_cartesian (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      relaxationFunctional A.hermitianPart B + relaxationFunctional A.skewHermitianPart B := by
  conv_lhs => rw [eq_hermitianPart_add_I_smul_skewHermitianPart A]
  exact relaxationFunctional_add_I_smul_left (isHermitian_hermitianPart A)
    (isHermitian_skewHermitianPart A) B

end StructuralProperties

end Papers.arxiv_2106_08016
