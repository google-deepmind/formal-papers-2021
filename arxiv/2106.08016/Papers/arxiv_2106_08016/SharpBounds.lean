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

/-!
# Sharp General Bounds for the Relaxation Functional

This module proves the optimal dimension-independent bounds
$$\frac{1 - \sqrt{2}}{2} \|A\|^2 \|B\|^2 \le r(A, B) \le \frac{1 + \sqrt{2}}{2} \|A\|^2 \|B\|^2$$
for all complex square matrices $A, B \in M_n(\mathbb{C})$, from Sections 1 and 4 of
Chruściński–Fujii–Kimura–Ohno, *Constraints for the spectra of generators of quantum dynamical
semigroups* (`RFunctDynamicalSemigroup_LAA.tex`), strictly inside
`namespace Papers.arxiv_2106_08016`.

Following the paper's proof architecture, we evaluate $r(A, B)$ explicitly on real diagonal matrices
$A = \mathrm{diag}(a_1, \dots, a_n)$, establish sum-of-squares lower bounds for the gaps
$(c_+ \|A\|^2 \|B\|^2 - r(A, B))$ and $(r(A, B) - c_- \|A\|^2 \|B\|^2)$, lift to Hermitian
matrices via the spectral theorem and unitary conjugation invariance, and lift to general complex
matrices via Cartesian additivity $r(A, B) = r(A_R, B) + r(A_I, B)$ and
$\|A\|^2 = \|A_R\|^2 + \|A_I\|^2$.

## Main declarations

- **Real diagonal evaluation (``)**:
  `frobenius_norm_sq_diagonal_ofReal`, `trace_diagonal_ofReal`,
  `relaxationFunctional_diagonal_real`, plus shared diagonal, witness, and spectral-lifting
  lemmas.
- **General Hermitian sharp bounds (`Proposition \ref{Prop:1}`, ``)**:
  `sub_relaxationFunctional_diagonal_real_ge_sum_sq`,
  `relaxationFunctional_diagonal_real_sub_ge_sum_sq`,
  `relaxationFunctional_diagonal_real_ge`, `relaxationFunctional_diagonal_real_le`,
  `relaxationFunctional_ge_of_isHermitian`, `relaxationFunctional_le_of_isHermitian`,
  `relaxationFunctional_bounds_of_isHermitian`,
  `exists_isHermitian_ne_zero_relaxationFunctional_eq_upper`,
  `exists_isHermitian_ne_zero_relaxationFunctional_eq_lower`,
  `isLeast_relaxationFunctional_isHermitian_upper_const`,
  `isGreatest_relaxationFunctional_isHermitian_lower_const`,
  `not_exists_ne_zero_relaxationFunctional_eq_upper_of_subsingleton`,
  `not_exists_ne_zero_relaxationFunctional_eq_lower_of_subsingleton`,
  `not_isLeast_relaxationFunctional_upper_const_of_subsingleton`,
  `not_isGreatest_relaxationFunctional_lower_const_of_subsingleton`.
- **General sharp bounds (`Theorem \ref{Thm:Main1New}`, ``)**:
  `relaxationFunctional_ge`, `relaxationFunctional_le`,
  `relaxationFunctional_bounds`, `exists_ne_zero_relaxationFunctional_eq_upper`,
  `exists_ne_zero_relaxationFunctional_eq_lower`,
  `exists_not_isHermitian_relaxationFunctional_eq_upper`,
  `exists_not_isHermitian_relaxationFunctional_eq_lower`,
  `isLeast_relaxationFunctional_upper_const`,
  `isGreatest_relaxationFunctional_lower_const`.

## Source correspondence

- `RFunctDynamicalSemigroup_LAA.tex`:
  - Section 1: Theorem `` (``).
  - Section 4 (``): real diagonal evaluation `` and Proposition
    `` (``).

## Formalization notes

- For $n = 1$ (`[Subsingleton n]`), Proposition `\ref{Prop:1}` (``) and
  Theorem `\ref{Thm:Main1New}` (``) state sharpness without explicitly noting the
  $n = 1$ degeneracy: because $r(A, B) = 0$ identically on a subsingleton index type while
  $(1 \pm \sqrt{2}) / 2 \neq 0$, no nonzero pair $(A, B)$ can attain either general bound when
  $n = 1$ (`not_exists_ne_zero_relaxationFunctional_eq_upper_of_subsingleton` and
  `not_exists_ne_zero_relaxationFunctional_eq_lower_of_subsingleton`), and neither constant is
  optimal as `IsLeast` / `IsGreatest`
  (`not_isLeast_relaxationFunctional_upper_const_of_subsingleton` and
  `not_isGreatest_relaxationFunctional_lower_const_of_subsingleton`).
- Nonzero attainment and `IsLeast` / `IsGreatest` optimality of both general bounds hold for all
  $n \ge 2$ (`[Nontrivial n]`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_08016

open Matrix

/-! ### 1. Real Diagonal Matrices and Exact Evaluation -/

section RealDiagonal

/-- A diagonal matrix with real diagonal entries coerced to `ℂ` is Hermitian. -/
theorem isHermitian_diagonal_real {n : Type*} [DecidableEq n] (a : n → ℝ) :
    (diagonal fun i ↦ (a i : ℂ)).IsHermitian := by
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1
  ext i
  simp

/-- A matrix unit `Matrix.single j₀ i₀ (1 : ℂ)` is nonzero. -/
theorem single_one_ne_zero {n : Type*} [DecidableEq n] (j₀ i₀ : n) :
    Matrix.single j₀ i₀ (1 : ℂ) ≠ 0 := by
  intro h
  have hval := congrFun (congrFun h j₀) i₀
  simp at hval

/-- A real diagonal matrix with a nonzero entry `a i₀ ≠ 0` is nonzero. -/
theorem diagonal_real_ne_zero_of_apply_ne_zero {n : Type*} [DecidableEq n] {a : n → ℝ}
    {i₀ : n} (hi : a i₀ ≠ 0) :
    (diagonal fun i ↦ (a i : ℂ)) ≠ 0 := by
  intro h
  have hval := congrFun (congrFun h i₀) i₀
  simp [hi] at hval

variable {n : Type*} [Fintype n]

/-- Squared Frobenius norm written with column index first: `‖B‖ ^ 2 = ∑ i, ∑ j, ‖B j i‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_swap (B : Matrix n n ℂ) :
    ‖B‖ ^ 2 = ∑ i : n, ∑ j : n, ‖B j i‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Complex.normSq_eq_norm_sq (B j i)

/-- The squared Frobenius norm of a complex diagonal matrix with real diagonal entries `a` is
`∑ i, a i ^ 2`. -/
theorem frobenius_norm_sq_diagonal_ofReal [DecidableEq n] (a : n → ℝ) :
    ‖diagonal fun i ↦ (a i : ℂ)‖ ^ 2 = ∑ i : n, a i ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Complex.normSq_ofReal, sq]
  · intro j _ hji
    simp [diagonal_apply_ne _ hji.symm]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- The trace of a complex diagonal matrix with real diagonal entries `a` is `∑ i, (a i : ℂ)`. -/
theorem trace_diagonal_ofReal [DecidableEq n] (a : n → ℝ) :
    (diagonal fun i ↦ (a i : ℂ)).trace = ∑ i : n, (a i : ℂ) :=
  trace_diagonal _

/-- Exact evaluation of `relaxationFunctional` when the first argument is a real diagonal
matrix `diagonal (fun i ↦ (a i : ℂ))`:
$$r(\mathrm{diag}(a), B) = \sum_{i} \sum_{j \neq i} \|B_{ji}\|^2 (a_i^2 - a_i a_j).$$ -/
theorem relaxationFunctional_diagonal_real [DecidableEq n] (a : n → ℝ) (B : Matrix n n ℂ) :
    relaxationFunctional (diagonal fun i ↦ (a i : ℂ)) B =
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * (a i ^ 2 - a i * a j) := by
  let D : Matrix n n ℂ := diagonal fun i ↦ (a i : ℂ)
  have hD : D.IsHermitian := isHermitian_diagonal_real a
  have hc : (relaxationFunctional D B : ℂ) =
      ∑ i : n, ∑ j : n, ((‖B j i‖ ^ 2 * (a i ^ 2 - a i * a j) : ℝ) : ℂ) := by
    rw [relaxationFunctional_of_isHermitian hD B, frobenius_inner_eq_sum_conj_mul,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : (B * D - D * B) j i = B j i * (a i : ℂ) - (a j : ℂ) * B j i := by
      simp [D, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    have hmul : (B * D) j i = B j i * (a i : ℂ) := by
      simp [D, mul_diagonal]
    have hnorm : star (B j i) * B j i = ((‖B j i‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hsub, hmul]
    calc
      (starRingEnd ℂ) (B j i * (a i : ℂ) - (a j : ℂ) * B j i) * (B j i * (a i : ℂ))
          = (star (B j i) * B j i) * (((a i : ℂ) - (a j : ℂ)) * (a i : ℂ)) := by
            simp only [map_sub, map_mul, Complex.conj_ofReal, RCLike.star_def]
            ring
      _ = ((‖B j i‖ ^ 2 * (a i ^ 2 - a i * a j) : ℝ) : ℂ) := by
            rw [hnorm]
            push_cast
            ring
  have hre : relaxationFunctional D B =
      ∑ i : n, ∑ j : n, ‖B j i‖ ^ 2 * (a i ^ 2 - a i * a j) := by
    have h := congrArg Complex.re hc
    simpa only [← Complex.ofReal_sum, Complex.ofReal_re] using h
  rw [hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖B j i‖ ^ 2 * (a i ^ 2 - a i * a j))
    (Finset.mem_univ i)]
  have hzero : ‖B i i‖ ^ 2 * (a i ^ 2 - a i * a i) = 0 := by ring
  rw [hzero, zero_add]

/-- Every matrix unit `Matrix.single j₀ i₀ (1 : ℂ)` has squared Frobenius norm `1`. -/
theorem frobenius_norm_sq_single_one_complex [DecidableEq n] (j₀ i₀ : n) :
    ‖Matrix.single j₀ i₀ (1 : ℂ)‖ ^ 2 = 1 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  rw [Finset.sum_eq_single j₀]
  · rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · exact fun hi ↦ (hi (Finset.mem_univ i₀)).elim
  · intro i _ hij
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hij.symm]
  · exact fun hj ↦ (hj (Finset.mem_univ j₀)).elim

/-- Evaluation of `relaxationFunctional (diagonal a) (Matrix.single j₀ i₀ 1)` for `j₀ ≠ i₀`. -/
theorem relaxationFunctional_diagonal_real_single_one [DecidableEq n] {i₀ j₀ : n}
    (h : j₀ ≠ i₀) (a : n → ℝ) :
    relaxationFunctional (diagonal fun i ↦ (a i : ℂ)) (Matrix.single j₀ i₀ 1) =
      a i₀ ^ 2 - a i₀ * a j₀ := by
  rw [relaxationFunctional_diagonal_real]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hjj₀
      simp [hjj₀.symm]
    · exact fun hj₀ ↦ (hj₀ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j₀⟩)).elim
  · intro i _ hii₀
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hii₀.symm]
  · exact fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim

/-- Spectral-theorem reduction of a Hermitian matrix `A` to a real diagonal matrix preserving
`relaxationFunctional`, Frobenius norms, and trace. -/
theorem exists_diagonal_real_of_isHermitian [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (B : Matrix n n ℂ) :
    ∃ (a : n → ℝ) (B' : Matrix n n ℂ),
      relaxationFunctional A B = relaxationFunctional (diagonal fun i ↦ (a i : ℂ)) B' ∧
      ‖A‖ ^ 2 = ‖diagonal fun i ↦ (a i : ℂ)‖ ^ 2 ∧
      ‖B‖ ^ 2 = ‖B'‖ ^ 2 ∧
      ((∑ i : n, a i : ℝ) : ℂ) = A.trace := by
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hA.eigenvectorUnitary.2
  have hUU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hUU_right : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  let a : n → ℝ := hA.eigenvalues
  let D : Matrix n n ℂ := diagonal fun i ↦ (a i : ℂ)
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hUAU : Uᴴ * A * U = D := by
    calc
      Uᴴ * A * U = Uᴴ * (U * D * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hUU_left, Matrix.one_mul, Matrix.mul_one]
  refine ⟨a, Uᴴ * B * U, ?_, ?_, ?_, ?_⟩
  · change relaxationFunctional A B = relaxationFunctional D (Uᴴ * B * U)
    rw [← hUAU, relaxationFunctional_conjTranspose_unitary_conj hU A B]
  · change ‖A‖ ^ 2 = ‖D‖ ^ 2
    rw [← hUAU, frobenius_norm_sq_conj_unitary U A hU]
  · exact (frobenius_norm_sq_conj_unitary U B hU).symm
  · have htr : D.trace = A.trace := by
      rw [← hUAU, trace_mul_comm, ← Matrix.mul_assoc, hUU_right, Matrix.one_mul]
    simpa only [D, trace_diagonal, Complex.ofReal_sum] using htr

/-- Generic `IsLeast` optimality helper from an upper bound and a nonzero attaining pair. -/
theorem isLeast_const_of_witness {P : Matrix n n ℂ → Prop} {c₀ : ℝ}
    (hub : ∀ A B : Matrix n n ℂ, P A → relaxationFunctional A B ≤ c₀ * ‖A‖ ^ 2 * ‖B‖ ^ 2)
    (hwit : ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ P A ∧ relaxationFunctional A B = c₀ * ‖A‖ ^ 2 * ‖B‖ ^ 2) :
    IsLeast
      {c : ℝ | ∀ A B : Matrix n n ℂ, P A → relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2}
      c₀ := by
  refine ⟨hub, fun c hc ↦ ?_⟩
  obtain ⟨A, B, hA_ne, hB_ne, hPA, heq⟩ := hwit
  have hpos : 0 < ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr hA_ne) 2) (pow_pos (norm_pos_iff.mpr hB_ne) 2)
  have hle := hc A B hPA
  rw [heq] at hle
  nlinarith

/-- Generic `IsGreatest` optimality helper from a lower bound and a nonzero attaining pair. -/
theorem isGreatest_const_of_witness {P : Matrix n n ℂ → Prop} {c₀ : ℝ}
    (hlb : ∀ A B : Matrix n n ℂ, P A → c₀ * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B)
    (hwit : ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ P A ∧ relaxationFunctional A B = c₀ * ‖A‖ ^ 2 * ‖B‖ ^ 2) :
    IsGreatest
      {c : ℝ | ∀ A B : Matrix n n ℂ, P A → c * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B}
      c₀ := by
  refine ⟨hlb, fun c hc ↦ ?_⟩
  obtain ⟨A, B, hA_ne, hB_ne, hPA, heq⟩ := hwit
  have hpos : 0 < ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr hA_ne) 2) (pow_pos (norm_pos_iff.mpr hB_ne) 2)
  have hge := hc A B hPA
  rw [heq] at hge
  nlinarith

/-- Lift two-sided bounds on the Hermitian and skew-Hermitian parts of `A` to `A` itself via
Cartesian additivity. -/
theorem cartesian_lift_bounds {A B : Matrix n n ℂ} {c_lo c_hi : ℝ}
    (hR : c_lo * ‖A.hermitianPart‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A.hermitianPart B ∧
      relaxationFunctional A.hermitianPart B ≤ c_hi * ‖A.hermitianPart‖ ^ 2 * ‖B‖ ^ 2)
    (hI : c_lo * ‖A.skewHermitianPart‖ ^ 2 * ‖B‖ ^ 2 ≤
        relaxationFunctional A.skewHermitianPart B ∧
      relaxationFunctional A.skewHermitianPart B ≤
        c_hi * ‖A.skewHermitianPart‖ ^ 2 * ‖B‖ ^ 2) :
    c_lo * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B ∧
      relaxationFunctional A B ≤ c_hi * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [relaxationFunctional_eq_add_cartesian A B,
    frobenius_norm_sq_eq_hermitianPart_add_skewHermitianPart A]
  exact ⟨by linarith [hR.1, hI.1], by linarith [hR.2, hI.2]⟩

/-- Weighted off-diagonal sum bound from a uniform upper bound `f i j ≤ ∑ k, a k ^ 2`. -/
theorem weighted_erase_le [DecidableEq n] {w : ℝ} (hw : 0 ≤ w) (a : n → ℝ)
    (B : Matrix n n ℂ) {f : n → n → ℝ}
    (hf : ∀ i : n, ∀ j ∈ Finset.univ.erase i, f i j ≤ ∑ k : n, a k ^ 2) :
    ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * (w * f i j) ≤
      w * (∑ k : n, a k ^ 2) * (∑ i : n, ∑ j : n, ‖B j i‖ ^ 2) := by
  have hall : w * (∑ k : n, a k ^ 2) * (∑ i : n, ∑ j : n, ‖B j i‖ ^ 2) =
      ∑ i : n, ∑ j : n, ‖B j i‖ ^ 2 * (w * ∑ k : n, a k ^ 2) := by
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
  rw [hall]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hf i j hj) hw) (sq_nonneg ‖B j i‖)).trans ?_
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦
    mul_nonneg (sq_nonneg ‖B j i‖) (mul_nonneg hw (Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k)))

end RealDiagonal

/-! ### 2. General Sharp Bounds for Hermitian Left Arguments -/

section HermitianGeneralBounds

variable {n : Type*} [Fintype n]

/-- Strict inequality `(1 : ℝ) < √2`. -/
theorem one_lt_sqrt_two : (1 : ℝ) < √2 := by
  have hsq : (1 : ℝ) ^ 2 < (√2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma sum_pair_sq_le (a : n → ℝ) {i j : n} (hij : j ≠ i) :
    a i ^ 2 + a j ^ 2 ≤ ∑ k : n, a k ^ 2 := by
  classical
  rw [← Finset.sum_pair (f := fun k ↦ a k ^ 2) hij.symm]
  exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg (a k)

/-- Completing-the-square identities `p x^2 + q y^2 ± m x y = (√p x ± √q y)^2` when
`4 p q = m^2`. -/
theorem complete_sq_of_sq_prod {p q m : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (h4 : 4 * p * q = m ^ 2) (x y : ℝ) :
    (p * x ^ 2 + q * y ^ 2 + m * x * y = (√p * x + √q * y) ^ 2) ∧
      (p * x ^ 2 + q * y ^ 2 - m * x * y = (√p * x - √q * y) ^ 2) := by
  have hprod : 2 * √p * √q = m := by
    refine (sq_eq_sq₀ (by positivity) hm).mp ?_
    rw [show (2 * √p * √q) ^ 2 = 4 * (√p ^ 2) * (√q ^ 2) by ring, Real.sq_sqrt hp,
      Real.sq_sqrt hq, h4]
  exact ⟨by linear_combination -x ^ 2 * Real.sq_sqrt hp - y ^ 2 * Real.sq_sqrt hq - x * y * hprod,
    by linear_combination -x ^ 2 * Real.sq_sqrt hp - y ^ 2 * Real.sq_sqrt hq + x * y * hprod⟩

private lemma general_upper_complete_sq (x y : ℝ) :
    (((1 + √2) / 2 - 1) * x ^ 2 + ((1 + √2) / 2) * y ^ 2 + x * y) =
      (√((1 + √2) / 2 - 1) * x + √((1 + √2) / 2) * y) ^ 2 := by
  have h4 : 4 * ((1 + √2) / 2 - 1) * ((1 + √2) / 2) = 1 ^ 2 := by
    linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simpa only [one_mul] using (complete_sq_of_sq_prod (by linarith [one_lt_sqrt_two])
    (by linarith [one_lt_sqrt_two]) zero_le_one h4 x y).1

private lemma general_lower_complete_sq (x y : ℝ) :
    ((1 - (1 - √2) / 2) * x ^ 2 + (-(1 - √2) / 2) * y ^ 2 - x * y) =
      (√(1 - (1 - √2) / 2) * x - √(-(1 - √2) / 2) * y) ^ 2 := by
  have h4 : 4 * (1 - (1 - √2) / 2) * (-(1 - √2) / 2) = 1 ^ 2 := by
    linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simpa only [one_mul] using (complete_sq_of_sq_prod (by linarith [one_lt_sqrt_two])
    (by linarith [one_lt_sqrt_two]) zero_le_one h4 x y).2

/-- Exact off-diagonal sum-of-squares lower bound for the upper gap
`((1 + √2) / 2) * ‖D‖ ^ 2 * ‖B‖ ^ 2 - r(D, B)` when `D = diagonal (fun i ↦ (a i : ℂ))`. -/
theorem sub_relaxationFunctional_diagonal_real_ge_sum_sq [DecidableEq n] (a : n → ℝ)
    (B : Matrix n n ℂ) :
    ∑ i : n, ∑ j ∈ Finset.univ.erase i,
        ‖B j i‖ ^ 2 * (√((1 + √2) / 2 - 1) * a i + √((1 + √2) / 2) * a j) ^ 2 ≤
      ((1 + √2) / 2) * ‖diagonal fun i ↦ (a i : ℂ)‖ ^ 2 * ‖B‖ ^ 2 -
        relaxationFunctional (diagonal fun i ↦ (a i : ℂ)) B := by
  rw [frobenius_norm_sq_diagonal_ofReal, frobenius_norm_sq_eq_sum_swap,
    relaxationFunctional_diagonal_real]
  have hc : 0 ≤ (1 + √2) / 2 := by linarith [one_lt_sqrt_two]
  have hmain := weighted_erase_le hc a B (f := fun i j ↦ a i ^ 2 + a j ^ 2)
    fun _ _ hj ↦ sum_pair_sq_le a (Finset.ne_of_mem_erase hj)
  have hid : ∑ i : n, ∑ j ∈ Finset.univ.erase i,
        ‖B j i‖ ^ 2 * (((1 + √2) / 2) * (a i ^ 2 + a j ^ 2)) -
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * (a i ^ 2 - a i * a j) =
      ∑ i : n, ∑ j ∈ Finset.univ.erase i,
        ‖B j i‖ ^ 2 * (√((1 + √2) / 2 - 1) * a i + √((1 + √2) / 2) * a j) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← general_upper_complete_sq (a i) (a j)]
    ring
  linarith

/-- Exact off-diagonal sum-of-squares lower bound for the lower gap
`r(D, B) - ((1 - √2) / 2) * ‖D‖ ^ 2 * ‖B‖ ^ 2` when `D = diagonal (fun i ↦ (a i : ℂ))`. -/
theorem relaxationFunctional_diagonal_real_sub_ge_sum_sq [DecidableEq n] (a : n → ℝ)
    (B : Matrix n n ℂ) :
    ∑ i : n, ∑ j ∈ Finset.univ.erase i,
        ‖B j i‖ ^ 2 * (√(1 - (1 - √2) / 2) * a i - √(-(1 - √2) / 2) * a j) ^ 2 ≤
      relaxationFunctional (diagonal fun i ↦ (a i : ℂ)) B -
        ((1 - √2) / 2) * ‖diagonal fun i ↦ (a i : ℂ)‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_diagonal_ofReal, frobenius_norm_sq_eq_sum_swap,
    relaxationFunctional_diagonal_real]
  have hc : 0 ≤ -(1 - √2) / 2 := by linarith [one_lt_sqrt_two]
  have hmain := weighted_erase_le hc a B (f := fun i j ↦ a i ^ 2 + a j ^ 2)
    fun _ _ hj ↦ sum_pair_sq_le a (Finset.ne_of_mem_erase hj)
  have hid : ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * (a i ^ 2 - a i * a j) +
      ∑ i : n, ∑ j ∈ Finset.univ.erase i,
        ‖B j i‖ ^ 2 * ((-(1 - √2) / 2) * (a i ^ 2 + a j ^ 2)) =
      ∑ i : n, ∑ j ∈ Finset.univ.erase i,
        ‖B j i‖ ^ 2 * (√(1 - (1 - √2) / 2) * a i - √(-(1 - √2) / 2) * a j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← general_lower_complete_sq (a i) (a j)]
    ring
  linarith

/-- Lower bound `((1 - √2) / 2) * ‖D‖ ^ 2 * ‖B‖ ^ 2 ≤ r(D, B)` for real diagonal matrices `D`. -/
theorem relaxationFunctional_diagonal_real_ge [DecidableEq n] (a : n → ℝ) (B : Matrix n n ℂ) :
    ((1 - √2) / 2) * ‖diagonal fun i ↦ (a i : ℂ)‖ ^ 2 * ‖B‖ ^ 2 ≤
      relaxationFunctional (diagonal fun i ↦ (a i : ℂ)) B := by
  have h := relaxationFunctional_diagonal_real_sub_ge_sum_sq a B
  have hnn : 0 ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i,
      ‖B j i‖ ^ 2 * (√(1 - (1 - √2) / 2) * a i - √(-(1 - √2) / 2) * a j) ^ 2 := by
    positivity
  linarith

/-- Upper bound `r(D, B) ≤ ((1 + √2) / 2) * ‖D‖ ^ 2 * ‖B‖ ^ 2` for real diagonal matrices `D`. -/
theorem relaxationFunctional_diagonal_real_le [DecidableEq n] (a : n → ℝ) (B : Matrix n n ℂ) :
    relaxationFunctional (diagonal fun i ↦ (a i : ℂ)) B ≤
      ((1 + √2) / 2) * ‖diagonal fun i ↦ (a i : ℂ)‖ ^ 2 * ‖B‖ ^ 2 := by
  have h := sub_relaxationFunctional_diagonal_real_ge_sum_sq a B
  have hnn : 0 ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i,
      ‖B j i‖ ^ 2 * (√((1 + √2) / 2 - 1) * a i + √((1 + √2) / 2) * a j) ^ 2 := by
    positivity
  linarith

/-- Sharp lower bound on `relaxationFunctional` when the first argument `A` is Hermitian:
`((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B`. -/
theorem relaxationFunctional_ge_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (B : Matrix n n ℂ) :
    ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B := by
  classical
  obtain ⟨a, B', hr, hAn, hBn, _⟩ := exists_diagonal_real_of_isHermitian hA B
  rw [hr, hAn, hBn]
  exact relaxationFunctional_diagonal_real_ge a B'

/-- Sharp upper bound on `relaxationFunctional` when the first argument `A` is Hermitian:
`relaxationFunctional A B ≤ ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem relaxationFunctional_le_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (B : Matrix n n ℂ) :
    relaxationFunctional A B ≤ ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  obtain ⟨a, B', hr, hAn, hBn, _⟩ := exists_diagonal_real_of_isHermitian hA B
  rw [hr, hAn, hBn]
  exact relaxationFunctional_diagonal_real_le a B'

/-- Two-sided sharp bounds on `relaxationFunctional` when `A` is Hermitian:
`((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ r(A, B) ≤ ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem relaxationFunctional_bounds_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (B : Matrix n n ℂ) :
    ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B ∧
      relaxationFunctional A B ≤ ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  ⟨relaxationFunctional_ge_of_isHermitian hA B, relaxationFunctional_le_of_isHermitian hA B⟩

private lemma exists_isHermitian_diagonal_witness [DecidableEq n] [Nontrivial n] (v : ℝ) :
    ∃ (i₁ i₂ : n), i₁ ≠ i₂ ∧
      let a : n → ℝ := fun k ↦ if k = i₁ then 1 else if k = i₂ then v else 0
      let A : Matrix n n ℂ := diagonal fun i ↦ (a i : ℂ)
      let B : Matrix n n ℂ := Matrix.single i₁ i₂ 1
      A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧
        ‖A‖ ^ 2 = 1 + v ^ 2 ∧ ‖B‖ ^ 2 = 1 ∧ relaxationFunctional A B = v ^ 2 - v := by
  obtain ⟨i₁, i₂, hij⟩ := exists_pair_ne n
  refine ⟨i₁, i₂, hij, ?_⟩
  let a : n → ℝ := fun k ↦ if k = i₁ then 1 else if k = i₂ then v else 0
  have ha₁ : a i₁ = 1 := by simp [a]
  have ha₂ : a i₂ = v := by simp [a, hij.symm]
  have hsum : ∑ k : n, a k ^ 2 = 1 + v ^ 2 := by
    have hsub : ∑ k : n, a k ^ 2 = ∑ k ∈ ({i₁, i₂} : Finset n), a k ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [a, hk.1, hk.2]
    rw [hsub, Finset.sum_pair (f := fun k ↦ a k ^ 2) hij, ha₁, ha₂]
    ring
  refine ⟨diagonal_real_ne_zero_of_apply_ne_zero (i₀ := i₁) (by simp),
    single_one_ne_zero i₁ i₂, isHermitian_diagonal_real a,
    (frobenius_norm_sq_diagonal_ofReal a).trans hsum,
    frobenius_norm_sq_single_one_complex i₁ i₂, ?_⟩
  rw [relaxationFunctional_diagonal_real_single_one hij a, ha₁, ha₂]
  ring

/-- On any nontrivial finite index type, there exist nonzero matrices `A, B` with `A` Hermitian
attaining the upper bound `relaxationFunctional A B = ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem exists_isHermitian_ne_zero_relaxationFunctional_eq_upper [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧
        relaxationFunctional A B = ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  obtain ⟨_, _, _, hA_ne, hB_ne, hA_herm, hAn, hBn, hr⟩ :=
    exists_isHermitian_diagonal_witness (n := n) (-(1 + √2))
  refine ⟨_, _, hA_ne, hB_ne, hA_herm, ?_⟩
  rw [hr, hAn, hBn]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -((√2 + 1) / 2) * hsq2

/-- On any nontrivial finite index type, there exist nonzero matrices `A, B` with `A` Hermitian
attaining the lower bound `relaxationFunctional A B = ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem exists_isHermitian_ne_zero_relaxationFunctional_eq_lower [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧
        relaxationFunctional A B = ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  obtain ⟨_, _, _, hA_ne, hB_ne, hA_herm, hAn, hBn, hr⟩ :=
    exists_isHermitian_diagonal_witness (n := n) (√2 - 1)
  refine ⟨_, _, hA_ne, hB_ne, hA_herm, ?_⟩
  rw [hr, hAn, hBn]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination ((√2 - 1) / 2) * hsq2

/-- Optimality of the upper constant `(1 + √2) / 2` over Hermitian first arguments when `n` is
nontrivial. -/
theorem isLeast_relaxationFunctional_isHermitian_upper_const [Nontrivial n] :
    IsLeast
      {c : ℝ | ∀ A B : Matrix n n ℂ, A.IsHermitian →
        relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2}
      ((1 + √2) / 2) :=
  isLeast_const_of_witness (fun _ B hA ↦ relaxationFunctional_le_of_isHermitian hA B)
    exists_isHermitian_ne_zero_relaxationFunctional_eq_upper

/-- Optimality of the lower constant `(1 - √2) / 2` over Hermitian first arguments when `n` is
nontrivial. -/
theorem isGreatest_relaxationFunctional_isHermitian_lower_const [Nontrivial n] :
    IsGreatest
      {c : ℝ | ∀ A B : Matrix n n ℂ, A.IsHermitian →
        c * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B}
      ((1 - √2) / 2) :=
  isGreatest_const_of_witness (fun _ B hA ↦ relaxationFunctional_ge_of_isHermitian hA B)
    exists_isHermitian_ne_zero_relaxationFunctional_eq_lower

private lemma not_exists_ne_zero_eq_of_subsingleton [Subsingleton n] {c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    ¬ ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ relaxationFunctional A B = c₀ * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rintro ⟨A, B, hA_ne, hB_ne, heq⟩
  rw [relaxationFunctional_eq_zero_of_subsingleton, mul_assoc] at heq
  have hpos : 0 < ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr hA_ne) 2) (pow_pos (norm_pos_iff.mpr hB_ne) 2)
  exact (mul_ne_zero hc₀ (ne_of_gt hpos)) heq.symm

/-- On a subsingleton index type, no nonzero pair `(A, B)` can attain the general upper bound
`relaxationFunctional A B = ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem not_exists_ne_zero_relaxationFunctional_eq_upper_of_subsingleton [Subsingleton n] :
    ¬ ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ relaxationFunctional A B = ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  not_exists_ne_zero_eq_of_subsingleton (by linarith [one_lt_sqrt_two])

/-- On a subsingleton index type, no nonzero pair `(A, B)` can attain the general lower bound
`relaxationFunctional A B = ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem not_exists_ne_zero_relaxationFunctional_eq_lower_of_subsingleton [Subsingleton n] :
    ¬ ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ relaxationFunctional A B = ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  not_exists_ne_zero_eq_of_subsingleton (by linarith [one_lt_sqrt_two])

/-- On a subsingleton index type, `(1 + √2) / 2` is not the least upper constant for
`relaxationFunctional`, since `0` belongs to the feasible constant set while `0 < (1 + √2) / 2`. -/
theorem not_isLeast_relaxationFunctional_upper_const_of_subsingleton [Subsingleton n] :
    ¬ IsLeast
      {c : ℝ | ∀ A B : Matrix n n ℂ, relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2}
      ((1 + √2) / 2) := by
  intro h
  have h0 : (0 : ℝ) ∈
      {c : ℝ | ∀ A B : Matrix n n ℂ, relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2} := by
    intro A B
    rw [relaxationFunctional_eq_zero_of_subsingleton]
    simp
  have hle : (1 + √2) / 2 ≤ 0 := h.2 h0
  linarith [one_lt_sqrt_two]

/-- On a subsingleton index type, `(1 - √2) / 2` is not the greatest lower constant for
`relaxationFunctional`, since `0` belongs to the feasible constant set while `(1 - √2) / 2 < 0`. -/
theorem not_isGreatest_relaxationFunctional_lower_const_of_subsingleton [Subsingleton n] :
    ¬ IsGreatest
      {c : ℝ | ∀ A B : Matrix n n ℂ, c * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B}
      ((1 - √2) / 2) := by
  intro h
  have h0 : (0 : ℝ) ∈
      {c : ℝ | ∀ A B : Matrix n n ℂ, c * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B} := by
    intro A B
    rw [relaxationFunctional_eq_zero_of_subsingleton]
    simp
  have hle : 0 ≤ (1 - √2) / 2 := h.2 h0
  linarith [one_lt_sqrt_two]

end HermitianGeneralBounds

/-! ### 3. General Sharp Bounds for Arbitrary Complex Matrices -/

section GeneralBounds

variable {n : Type*} [Fintype n]

/-- **Sharp general two-sided bounds** on `relaxationFunctional`: for all complex square
matrices `A, B : Matrix n n ℂ`,
$$\frac{1 - \sqrt{2}}{2} \|A\|^2 \|B\|^2 \le r(A, B) \le \frac{1 + \sqrt{2}}{2} \|A\|^2 \|B\|^2.$$
-/
theorem relaxationFunctional_bounds (A B : Matrix n n ℂ) :
    ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B ∧
      relaxationFunctional A B ≤ ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  cartesian_lift_bounds
    (relaxationFunctional_bounds_of_isHermitian (isHermitian_hermitianPart A) B)
    (relaxationFunctional_bounds_of_isHermitian (isHermitian_skewHermitianPart A) B)

/-- **Sharp general lower bound** on `relaxationFunctional`:
`((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B` for all `A, B : Matrix n n ℂ`. -/
theorem relaxationFunctional_ge (A B : Matrix n n ℂ) :
    ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B :=
  (relaxationFunctional_bounds A B).1

/-- **Sharp general upper bound** on `relaxationFunctional`:
`relaxationFunctional A B ≤ ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2` for all `A, B : Matrix n n ℂ`. -/
theorem relaxationFunctional_le (A B : Matrix n n ℂ) :
    relaxationFunctional A B ≤ ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  (relaxationFunctional_bounds A B).2

/-- Nonzero sharpness witness for the general upper bound `(1 + √2) / 2` on any nontrivial finite
index type. -/
theorem exists_ne_zero_relaxationFunctional_eq_upper [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ relaxationFunctional A B = ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨A, B, hA_ne, hB_ne, _, heq⟩ :=
    exists_isHermitian_ne_zero_relaxationFunctional_eq_upper (n := n)
  exact ⟨A, B, hA_ne, hB_ne, heq⟩

/-- Nonzero sharpness witness for the general lower bound `(1 - √2) / 2` on any nontrivial finite
index type. -/
theorem exists_ne_zero_relaxationFunctional_eq_lower [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ relaxationFunctional A B = ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨A, B, hA_ne, hB_ne, _, heq⟩ :=
    exists_isHermitian_ne_zero_relaxationFunctional_eq_lower (n := n)
  exact ⟨A, B, hA_ne, hB_ne, heq⟩

private lemma exists_not_isHermitian_witness_of_hermitian {c₀ : ℝ}
    (hwit : ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧ relaxationFunctional A B = c₀ * ‖A‖ ^ 2 * ‖B‖ ^ 2) :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ ¬ A.IsHermitian ∧ relaxationFunctional A B = c₀ * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨X, B, hX_ne, hB_ne, hX_herm, heq⟩ := hwit
  let A : Matrix n n ℂ := (1 + Complex.I) • X
  have h1I_ne : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have hA_not_herm : ¬ A.IsHermitian := fun hAh ↦ by
    have hconj : Aᴴ = (1 - Complex.I) • X := by
      simp only [A, conjTranspose_smul, hX_herm.eq, RCLike.star_def, map_add, map_one,
        Complex.conj_I, sub_eq_add_neg]
    have hdiff : ((2 * Complex.I : ℂ)) • X = 0 := by
      rw [show (2 * Complex.I : ℂ) = (1 + Complex.I) - (1 - Complex.I) by ring, sub_smul,
        ← hconj, sub_eq_zero.mpr hAh.eq.symm]
    exact hX_ne ((smul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  refine ⟨A, B, smul_ne_zero h1I_ne hX_ne, hB_ne, hA_not_herm, ?_⟩
  rw [relaxationFunctional_smul_left, norm_smul, mul_pow, heq]
  ring

/-- Non-Hermitian sharpness witness attaining the general upper bound `(1 + √2) / 2` when `n` is
nontrivial, via `A = (1 + i) • X` with `X` Hermitian. -/
theorem exists_not_isHermitian_relaxationFunctional_eq_upper [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ ¬ A.IsHermitian ∧
        relaxationFunctional A B = ((1 + √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  exists_not_isHermitian_witness_of_hermitian
    exists_isHermitian_ne_zero_relaxationFunctional_eq_upper

/-- Non-Hermitian sharpness witness attaining the general lower bound `(1 - √2) / 2` when `n` is
nontrivial, via `A = (1 + i) • X` with `X` Hermitian. -/
theorem exists_not_isHermitian_relaxationFunctional_eq_lower [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ ¬ A.IsHermitian ∧
        relaxationFunctional A B = ((1 - √2) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  exists_not_isHermitian_witness_of_hermitian
    exists_isHermitian_ne_zero_relaxationFunctional_eq_lower

/-- Optimality (`IsLeast`) of the general upper constant `(1 + √2) / 2` over all complex square
matrices when `n` is nontrivial. -/
theorem isLeast_relaxationFunctional_upper_const [Nontrivial n] :
    IsLeast
      {c : ℝ | ∀ A B : Matrix n n ℂ, relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2}
      ((1 + √2) / 2) := by
  simpa using isLeast_const_of_witness (P := fun _ ↦ True)
    (fun A B _ ↦ relaxationFunctional_le A B)
    (let ⟨A, B, hA, hB, heq⟩ := exists_ne_zero_relaxationFunctional_eq_upper (n := n)
     ⟨A, B, hA, hB, trivial, heq⟩)

/-- Optimality (`IsGreatest`) of the general lower constant `(1 - √2) / 2` over all complex square
matrices when `n` is nontrivial. -/
theorem isGreatest_relaxationFunctional_lower_const [Nontrivial n] :
    IsGreatest
      {c : ℝ | ∀ A B : Matrix n n ℂ, c * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B}
      ((1 - √2) / 2) := by
  simpa using isGreatest_const_of_witness (P := fun _ ↦ True)
    (fun A B _ ↦ relaxationFunctional_ge A B)
    (let ⟨A, B, hA, hB, heq⟩ := exists_ne_zero_relaxationFunctional_eq_lower (n := n)
     ⟨A, B, hA, hB, trivial, heq⟩)

end GeneralBounds

end Papers.arxiv_2106_08016
