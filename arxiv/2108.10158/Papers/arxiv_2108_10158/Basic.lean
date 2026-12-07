module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Nonlinear Fourier transform
   and probability distributions", arXiv:2108.10158 (v1), https://arxiv.org/abs/2108.10158.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fundamental Matrices and Continuous AKNS–ZS Gauge Equivalence

This module defines the `2 × 2` complex matrix building blocks `E(x, n)`, `J`, `R(θ)`, and
`E_δ(l, n)` used throughout Pavle Saksida's *Nonlinear Fourier transform and probability
distributions* (`arXiv:2108.10158`), establishes their algebraic commutation and discrete Fourier
orthogonality relations, and proves the gauge equivalence between the periodic AKNS–ZS linear
system and its gauged form together with `SU(2)` membership of solutions.

## Main declarations

* `Papers.arxiv_2108_10158.mat2`: constructor for `2 × 2` matrices without nested array literals.
* `Papers.arxiv_2108_10158.E`, `J`, `R`, `E_delta`: fundamental matrices from Eq. (7)
  (`main.tex:423–429`) and Section 2 (`main.tex:515`, `577`).
* `Papers.arxiv_2108_10158.E_mul_J`, `J_mul_E`: noncommutative intertwining relations
  `E(x, n) * J = J * E(-x, n)` and `J * E(x, n) = E(-x, n) * J` (Eq. (8)).
* `Papers.arxiv_2108_10158.sum_E_delta_mul_E_delta_neg`: discrete Fourier orthogonality on
  `{0, ..., N - 1}`.
* `Papers.arxiv_2108_10158.aknsMatrix`, `aknsGaugeMatrix`, `gaugeMatrix`: AKNS–ZS coefficient
  matrices `L(x, n)` and `L^G(x, n)` (Eq. (4)) and diagonal gauge `G(x, n)`.
* `Papers.arxiv_2108_10158.isAknsGaugeSolution_iff`: equivalence between the AKNS–ZS initial
  value problem and its gauged form (Eq. (5)).
* `Papers.arxiv_2108_10158.aknsSolution_mem_specialUnitaryGroup`: solutions with initial value `1`
  remain in `Matrix.specialUnitaryGroup (Fin 2) ℂ`.

## Source correspondence

* Section 1 (`Eq. (1)` context): continuous periodic AKNS–ZS system `Φ_x = L(x, n) Φ`.
* Section 2 (`Eq. (4)`, `Eq. (5)`, `Eq. (6)`, `Eq. (7)`, `Eq. (8)`): gauge transformation and
  matrix identities.
-/

public section

namespace Papers.arxiv_2108_10158

open Complex Matrix

/-- Construct a `2 × 2` matrix from its four entries `(a, b; c, d)`. -/
@[expose] def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp] theorem mat2_zero_zero {α : Type*} (a b c d : α) : mat2 a b c d 0 0 = a := rfl
@[simp] theorem mat2_zero_one {α : Type*} (a b c d : α) : mat2 a b c d 0 1 = b := rfl
@[simp] theorem mat2_one_zero {α : Type*} (a b c d : α) : mat2 a b c d 1 0 = c := rfl
@[simp] theorem mat2_one_one {α : Type*} (a b c d : α) : mat2 a b c d 1 1 = d := rfl

/-- Extensionality for `2 × 2` matrices written with `mat2`. -/
theorem mat2_inj {α : Type*} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ := by
  subst ha hb hc hd; rfl

/-- Every `2 × 2` matrix equals `mat2` of its four entries. -/
theorem eq_mat2 {α : Type*} (M : Matrix (Fin 2) (Fin 2) α) :
    M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Identity `2 × 2` matrix in `mat2` form. -/
theorem one_eq_mat2 {α : Type*} [Zero α] [One α] :
    (1 : Matrix (Fin 2) (Fin 2) α) = mat2 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Zero `2 × 2` matrix in `mat2` form. -/
theorem zero_eq_mat2 {α : Type*} [Zero α] :
    (0 : Matrix (Fin 2) (Fin 2) α) = mat2 0 0 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Addition of `mat2` matrices. -/
theorem mat2_add {α : Type*} [Add α] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Negation of a `mat2` matrix. -/
theorem mat2_neg {α : Type*} [Neg α] (a b c d : α) :
    -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Scalar multiplication of a `mat2` matrix. -/
theorem mat2_smul {R α : Type*} [SMul R α] (r : R) (a b c d : α) :
    r • mat2 a b c d = mat2 (r • a) (r • b) (r • c) (r • d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Multiplication of `mat2` matrices. -/
theorem mat2_mul {α : Type*} [NonUnitalNonAssocSemiring α] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
           (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugate transpose (`star`) of a `mat2` matrix. -/
theorem mat2_star {α : Type*} [Star α] (a b c d : α) :
    star (mat2 a b c d) = mat2 (star a) (star c) (star b) (star d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of a `2 × 2` matrix over a commutative ring. -/
theorem mat2_det {α : Type*} [CommRing α] (a b c d : α) :
    (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

/-- Diagonal phase matrix `E(x, n) = diag(exp(π i x n), exp(-π i x n))`. -/
noncomputable def E (x n : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (Complex.exp (↑Real.pi * Complex.I * ↑x * ↑n)) 0
       0 (Complex.exp (-(↑Real.pi * Complex.I * ↑x * ↑n)))

/-- Skew-symmetric matrix `J = [[0, 1], [-1, 0]]`. -/
@[expose] def J : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 0 1 (-1) 0

/-- Planar rotation matrix `R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]`. -/
noncomputable def R (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 ↑(Real.cos θ) ↑(Real.sin θ) (-↑(Real.sin θ)) ↑(Real.cos θ)

/-- Discretized phase matrix `E_δ(l, n) = E(l, n / N)` for grid size `N`. -/
noncomputable def E_delta (N : ℕ) (l n : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  E l (n / (N : ℝ))

@[simp]
theorem E_zero_left (n : ℝ) : E 0 n = 1 := by
  simp [E, one_eq_mat2]

@[simp]
theorem E_zero_right (x : ℝ) : E x 0 = 1 := by
  simp [E, one_eq_mat2]

@[simp]
theorem E_delta_zero_right (N : ℕ) (l : ℝ) : E_delta N l 0 = 1 := by
  simp [E_delta, E_zero_right]

theorem E_add_left (x y n : ℝ) : E (x + y) n = E x n * E y n := by
  simp only [E, mat2_mul, mul_zero, zero_mul, add_zero, zero_add]
  apply mat2_inj _ rfl rfl _
  · rw [← Complex.exp_add]
    congr 1; push_cast; ring
  · rw [← Complex.exp_add]
    congr 1; push_cast; ring

theorem E_mul_E_neg (x n : ℝ) : E x n * E (-x) n = 1 := by
  rw [← E_add_left, add_neg_cancel, E_zero_left]

theorem E_neg_mul_E (x n : ℝ) : E (-x) n * E x n = 1 := by
  rw [← E_add_left, neg_add_cancel, E_zero_left]

theorem E_smul_left (c x n : ℝ) : E (c * x) n = E x (c * n) := by
  simp only [E]
  apply mat2_inj _ rfl rfl _
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

theorem E_two_int_mul (k n : ℤ) : E (2 * (k : ℝ)) (n : ℝ) = 1 := by
  simp only [E, one_eq_mat2]
  apply mat2_inj _ rfl rfl _
  · have h : (↑Real.pi * Complex.I * ↑(2 * (k : ℝ)) * ↑(n : ℝ) : ℂ) =
        ↑(k * n) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  · have h : (-(↑Real.pi * Complex.I * ↑(2 * (k : ℝ)) * ↑(n : ℝ)) : ℂ) =
        ↑(-(k * n)) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- Fundamental intertwining relation `E(x, n) * J = J * E(-x, n)`. -/
theorem E_mul_J (x n : ℝ) : E x n * J = J * E (-x) n := by
  simp only [E, J, mat2_mul, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
    neg_mul, mul_neg]
  apply mat2_inj (by simp) _ _ (by simp)
  · congr 1; push_cast; ring
  · congr 2; push_cast; ring

/-- Symmetric form `J * E(x, n) = E(-x, n) * J`. -/
theorem J_mul_E (x n : ℝ) : J * E x n = E (-x) n * J := by
  simpa using (E_mul_J (-x) n).symm

/-- `J ^ 2 = -1`. -/
@[simp]
theorem J_sq : J ^ 2 = -1 := by
  rw [sq, J, mat2_mul, one_eq_mat2, mat2_neg]
  norm_num

/-- `J ^ 3 = -J`. -/
@[simp]
theorem J_cube : J ^ 3 = -J := by
  rw [pow_succ, J_sq, neg_one_mul]

/-- `J ^ 4 = 1`. -/
@[simp]
theorem J_four : J ^ 4 = 1 := by
  have : (4 : ℕ) = 2 + 2 := rfl
  rw [this, pow_add, J_sq, neg_mul_neg, one_mul]

/-- Even powers of `J`: `J ^ (2 * k) = (-1 : ℂ) ^ k • 1`. -/
theorem J_pow_two_mul (k : ℕ) : J ^ (2 * k) = ((-1 : ℂ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pow_mul, J_sq]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, one_mul,
      ← neg_one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), smul_smul, ← pow_succ]

/-- Odd powers of `J`: `J ^ (2 * k + 1) = (-1 : ℂ) ^ k • J`. -/
theorem J_pow_two_mul_add_one (k : ℕ) : J ^ (2 * k + 1) = ((-1 : ℂ) ^ k) • J := by
  rw [pow_succ, J_pow_two_mul, smul_mul_assoc, one_mul]

/-- Inverse power `J_inv_pow d` satisfying `J ^ d * J_inv_pow d = 1`. -/
@[expose] def J_inv_pow (d : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-J) ^ d

theorem J_pow_mul_J_inv_pow (d : ℕ) : J ^ d * J_inv_pow d = 1 := by
  unfold J_inv_pow
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : J * (-J) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [mul_neg, ← sq, J_sq, neg_neg]
    calc J ^ (d + 1) * (-J) ^ (d + 1)
        = (J ^ d * J) * ((-J) * (-J) ^ d) := by rw [pow_succ, pow_succ']
      _ = J ^ d * ((J * (-J)) * (-J) ^ d) := by simp only [mul_assoc]
      _ = J ^ d * (-J) ^ d := by rw [hstep, one_mul]
      _ = 1 := ih

theorem J_inv_pow_mul_J_pow (d : ℕ) : J_inv_pow d * J ^ d = 1 := by
  unfold J_inv_pow
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (-J) * J = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [neg_mul, ← sq, J_sq, neg_neg]
    calc (-J) ^ (d + 1) * J ^ (d + 1)
        = ((-J) ^ d * (-J)) * (J * J ^ d) := by rw [pow_succ, pow_succ']
      _ = (-J) ^ d * (((-J) * J) * J ^ d) := by simp only [mul_assoc]
      _ = (-J) ^ d * J ^ d := by rw [hstep, one_mul]
      _ = 1 := ih

/-- Trigonometric expansion `R(θ) = cos θ • 1 + sin θ • J`. -/
theorem R_eq_cos_add_sin_mul_J (θ : ℝ) :
    R θ = (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin θ : ℂ) • J := by
  simp only [R, J, one_eq_mat2, mat2_smul, mat2_add, smul_eq_mul, mul_one, mul_zero,
    mul_neg, add_zero, zero_add]

theorem E_mem_specialUnitaryGroup (x n : ℝ) :
    E x n ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · have hstar : star (E x n) = E (-x) n := by
      simp only [E, mat2_star, star_zero, Complex.star_def, ← Complex.exp_conj]
      apply mat2_inj _ rfl rfl _
      · congr 1; simp [Complex.conj_ofReal]
      · congr 1; simp [Complex.conj_ofReal]
    rw [hstar, E_mul_E_neg]
  · simp only [E, mat2_det, mul_zero, sub_zero, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]

theorem J_mem_specialUnitaryGroup : J ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · simp [J, mat2_star, mat2_mul, one_eq_mat2]
  · simp [J, mat2_det]

theorem R_mem_specialUnitaryGroup (θ : ℝ) :
    R θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_⟩
  · simp only [R, mat2_star, Complex.star_def, Complex.conj_ofReal, star_neg, mat2_mul,
      one_eq_mat2]
    apply mat2_inj
    · exact_mod_cast hcs
    · ring
    · ring
    · have hsc : -Real.sin θ * -Real.sin θ + Real.cos θ * Real.cos θ = 1 := by linarith
      exact_mod_cast hsc
  · simp only [R, mat2_det, mul_neg, sub_neg_eq_add]
    exact_mod_cast hcs

theorem E_delta_mem_specialUnitaryGroup (N : ℕ) (l n : ℝ) :
    E_delta N l n ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  E_mem_specialUnitaryGroup l (n / (N : ℝ))

theorem E_delta_add_left (N : ℕ) (l₁ l₂ n : ℝ) :
    E_delta N (l₁ + l₂) n = E_delta N l₁ n * E_delta N l₂ n :=
  E_add_left l₁ l₂ (n / (N : ℝ))

theorem E_delta_mul_J (N : ℕ) (l n : ℝ) :
    E_delta N l n * J = J * E_delta N (-l) n :=
  E_mul_J l (n / (N : ℝ))

theorem J_mul_E_delta (N : ℕ) (l n : ℝ) :
    J * E_delta N l n = E_delta N (-l) n * J :=
  J_mul_E l (n / (N : ℝ))

/-- Discrete Fourier orthogonality of `E_delta` over `n ∈ Fin N`. -/
theorem sum_E_delta_mul_E_delta_neg {N : ℕ} (hN : 0 < N) (l l' : Fin N) :
    ∑ n : Fin N, E_delta N (2 * (l : ℝ)) (n : ℝ) * E_delta N (-2 * (l' : ℝ)) (n : ℝ) =
      if l = l' then (N : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
  have hterm : ∀ n : Fin N,
      E_delta N (2 * (l : ℝ)) (n : ℝ) * E_delta N (-2 * (l' : ℝ)) (n : ℝ) =
        E_delta N (2 * ((l : ℝ) - (l' : ℝ))) (n : ℝ) := by
    intro n
    rw [← E_delta_add_left]
    congr 1; ring
  simp_rw [hterm]
  split_ifs with hll'
  · subst hll'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E_delta, E_zero_left]
  · set ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * ((l : ℂ) - (l' : ℂ)) / (N : ℂ))
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hω_pow : ω ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp : (N : ℂ) * (2 * ↑Real.pi * Complex.I * ((l : ℂ) - (l' : ℂ)) / (N : ℂ)) =
          ↑((l : ℤ) - (l' : ℤ)) * (2 * ↑Real.pi * Complex.I) := by
        field_simp [hN0]
        push_cast; ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((l : ℂ) - (l' : ℂ)) / (N : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * ↑Real.pi * Complex.I * (((l : ℂ) - (l' : ℂ)) / (N : ℂ))
            = 2 * ↑Real.pi * Complex.I * ((l : ℂ) - (l' : ℂ)) / (N : ℂ) := by ring
          _ = ↑m * (2 * ↑Real.pi * Complex.I) := hm
          _ = 2 * ↑Real.pi * Complex.I * ↑m := by ring
      have hint_eq : ((l : ℤ) - (l' : ℤ)) = m * (N : ℤ) := by
        have hce : ((l : ℂ) - (l' : ℂ)) = (m : ℂ) * (N : ℂ) := (div_eq_iff hN0).mp hdiv
        exact_mod_cast hce
      have hbound : |(l : ℤ) - (l' : ℤ)| < (N : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      rw [hint_eq, abs_mul, abs_of_pos (Int.ofNat_lt.mpr hN)] at hbound
      have hm0 : |m| = 0 := by nlinarith [abs_nonneg m]
      have hm0' : m = 0 := abs_eq_zero.mp hm0
      rw [hm0', zero_mul, sub_eq_zero] at hint_eq
      exact hll' (Fin.ext (by exact_mod_cast hint_eq))
    have hsum1 : ∑ n : Fin N, ω ^ (n : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]
    have hsum2 : ∑ n : Fin N, (ω ^ (n : ℕ))⁻¹ = 0 := by
      simp_rw [← inv_pow]
      rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (inv_ne_one.mpr hω_ne), inv_pow, hω_pow,
        inv_one, sub_self, zero_div]
    have hentry : ∀ n : Fin N, E_delta N (2 * ((l : ℝ) - (l' : ℝ))) (n : ℝ) =
        mat2 (ω ^ (n : ℕ)) 0 0 ((ω⁻¹) ^ (n : ℕ)) := by
      intro n
      simp only [E_delta, E]
      apply mat2_inj _ rfl rfl _
      · rw [← Complex.exp_nat_mul]
        congr 1; push_cast; field_simp [hN0]
      · rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
        congr 1; push_cast; field_simp [hN0]
    simp_rw [hentry]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.sum_apply, hsum1, hsum2]

/-! ### Continuous AKNS–ZS Linear System and Gauge Equivalence -/

/-- AKNS–ZS coefficient matrix `L(x, n)` for complex potential `u : ℝ → ℂ` and mode `n : ℤ`. -/
noncomputable def aknsMatrix (u : ℝ → ℂ) (x : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (↑Real.pi * Complex.I * ↑n) (u x) (-star (u x)) (-(↑Real.pi * Complex.I * ↑n))

/-- Gauged AKNS–ZS coefficient matrix `L^G(x, n)` from `Eq. (4)`. -/
noncomputable def aknsGaugeMatrix (u : ℝ → ℂ) (x : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 0 (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑n * ↑x)) * u x)
       (-Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑x) * star (u x)) 0

/-- Diagonal gauge transformation matrix `G(x, n) = diag(exp(-π i n x), exp(π i n x))`. -/
noncomputable def gaugeMatrix (x : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  E (-x) (n : ℝ)

theorem gaugeMatrix_mul_inv (x : ℝ) (n : ℤ) : gaugeMatrix x n * E x (n : ℝ) = 1 :=
  E_neg_mul_E x (n : ℝ)

theorem inv_mul_gaugeMatrix (x : ℝ) (n : ℤ) : E x (n : ℝ) * gaugeMatrix x n = 1 :=
  E_mul_E_neg x (n : ℝ)

@[simp]
theorem gaugeMatrix_zero (n : ℤ) : gaugeMatrix 0 n = 1 := by
  simp [gaugeMatrix]

private lemma exp_int_mul_pi_I (m : ℤ) :
    Complex.exp ((m : ℂ) * (↑Real.pi * Complex.I)) = (-1 : ℂ) ^ m := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hcast : (((k + k : ℤ) : ℂ) * (↑Real.pi * Complex.I)) =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [hcast, Complex.exp_int_mul_two_pi_mul_I, ← two_mul, _root_.zpow_mul]
    norm_num
  · have hcast : (((2 * k + 1 : ℤ) : ℂ) * (↑Real.pi * Complex.I)) =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [hcast, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_pi_mul_I, zpow_add₀ (by norm_num), _root_.zpow_mul]
    norm_num

theorem gaugeMatrix_one (n : ℤ) :
    gaugeMatrix 1 n = ((-1 : ℂ) ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [gaugeMatrix, E, one_eq_mat2, mat2_smul, smul_eq_mul, mul_one, mul_zero]
  apply mat2_inj _ rfl rfl _
  · have h : (↑Real.pi * Complex.I * ↑(-(1 : ℝ)) * ↑(n : ℝ) : ℂ) =
        ↑(-n) * (↑Real.pi * Complex.I) := by
      push_cast; ring
    calc Complex.exp (↑Real.pi * Complex.I * ↑(-(1 : ℝ)) * ↑(n : ℝ))
        = Complex.exp (↑(-n) * (↑Real.pi * Complex.I)) := by rw [h]
      _ = (-1 : ℂ) ^ (-n) := exp_int_mul_pi_I (-n)
      _ = (-1 : ℂ) ^ n := by rw [_root_.zpow_neg, ← inv_zpow, inv_neg, inv_one]
  · have h : (-(↑Real.pi * Complex.I * ↑(-(1 : ℝ)) * ↑(n : ℝ)) : ℂ) =
        ↑n * (↑Real.pi * Complex.I) := by
      push_cast; ring
    calc Complex.exp (-(↑Real.pi * Complex.I * ↑(-(1 : ℝ)) * ↑(n : ℝ)))
        = Complex.exp (↑n * (↑Real.pi * Complex.I)) := by rw [h]
      _ = (-1 : ℂ) ^ n := exp_int_mul_pi_I n

private lemma hasDerivAt_entry_matMul {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ}
    (hA : ∀ i j : Fin 2, HasDerivAt (fun t ↦ A t i j) (A' i j) x)
    (hB : ∀ i j : Fin 2, HasDerivAt (fun t ↦ B t i j) (B' i j) x)
    (i j : Fin 2) :
    HasDerivAt (fun t ↦ (A t * B t) i j) ((A' * B x + A x * B') i j) x := by
  have heq : (fun t ↦ (A t * B t) i j) =
      (fun t ↦ A t i 0 * B t 0 j) + (fun t ↦ A t i 1 * B t 1 j) := by
    ext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  convert ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j)) using 1
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma hasDerivAt_entry_star {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {Φ' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ}
    (hΦ : ∀ i j : Fin 2, HasDerivAt (fun t ↦ Φ t i j) (Φ' i j) x)
    (i j : Fin 2) :
    HasDerivAt (fun t ↦ star (Φ t) i j) (star Φ' i j) x := by
  have heq : (fun t ↦ star (Φ t) i j) = (⇑Complex.conjCLE) ∘ (fun t ↦ Φ t j i) := rfl
  rw [heq]
  simpa using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hΦ j i)

/-- Entrywise derivative of `gaugeMatrix x n` with respect to `x`. -/
theorem hasDerivAt_gaugeMatrix_entry (x : ℝ) (n : ℤ) (i j : Fin 2) :
    HasDerivAt (fun t ↦ gaugeMatrix t n i j)
      ((mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) *
        gaugeMatrix x n) i j) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (↑Real.pi * Complex.I * ↑(-t) * ↑n))
      (Complex.exp (↑Real.pi * Complex.I * ↑(-x) * ↑n) * (-(↑Real.pi * Complex.I * ↑n))) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (↑Real.pi * Complex.I * ↑(-t) * ↑n : ℂ))
        (-(↑Real.pi * Complex.I * ↑n)) x := by
      simpa using ((hasDerivAt_id x).neg.ofReal_comp.const_mul
        (↑Real.pi * Complex.I)).mul_const (n : ℂ)
    exact (Complex.hasDerivAt_exp _).comp x hlin
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(↑Real.pi * Complex.I * ↑(-t) * ↑n)))
      (Complex.exp (-(↑Real.pi * Complex.I * ↑(-x) * ↑n)) * (↑Real.pi * Complex.I * ↑n)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (-(↑Real.pi * Complex.I * ↑(-t) * ↑n) : ℂ))
        (↑Real.pi * Complex.I * ↑n) x := by
      have h0 : HasDerivAt (fun t : ℝ ↦ (↑Real.pi * Complex.I * ↑(-t) * ↑n : ℂ))
          (-(↑Real.pi * Complex.I * ↑n)) x := by
        simpa using ((hasDerivAt_id x).neg.ofReal_comp.const_mul
          (↑Real.pi * Complex.I)).mul_const (n : ℂ)
      convert h0.neg using 1
      ring
    exact (Complex.hasDerivAt_exp _).comp x hlin
  simp only [gaugeMatrix, E, mat2_mul, mul_zero, zero_mul, add_zero, zero_add]
  fin_cases i <;> fin_cases j <;> dsimp only [mat2, Matrix.of_apply]
  · convert h1 using 1
    push_cast; ring
  · exact hasDerivAt_const x 0
  · exact hasDerivAt_const x 0
  · convert h2 using 1
    push_cast; ring

/-- Gauge transformation law `G_x G⁻¹ + G L G⁻¹ = L^G` (`Eq. (4)`). -/
theorem gauge_transform_aknsMatrix (u : ℝ → ℂ) (x : ℝ) (n : ℤ) :
    mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) +
      gaugeMatrix x n * aknsMatrix u x n * E x (n : ℝ) = aknsGaugeMatrix u x n := by
  simp only [gaugeMatrix, E, aknsMatrix, aknsGaugeMatrix, mat2_mul, mat2_add]
  apply mat2_inj
  · have h : (↑Real.pi * Complex.I * ↑(-x) * ↑n + ↑Real.pi * Complex.I * ↑x * ↑n : ℂ) = 0 := by
      push_cast; ring
    simp only [zero_mul, add_zero, mul_zero]
    calc -(↑Real.pi * Complex.I * ↑n) +
            Complex.exp (↑Real.pi * Complex.I * ↑(-x) * ↑n) * (↑Real.pi * Complex.I * ↑n) *
              Complex.exp (↑Real.pi * Complex.I * ↑x * ↑n)
        = -(↑Real.pi * Complex.I * ↑n) +
            (Complex.exp (↑Real.pi * Complex.I * ↑(-x) * ↑n) *
              Complex.exp (↑Real.pi * Complex.I * ↑x * ↑n)) * (↑Real.pi * Complex.I * ↑n) := by
            ring
      _ = 0 := by rw [← Complex.exp_add, h, Complex.exp_zero]; ring
  · have h : (↑Real.pi * Complex.I * ↑(-x) * ↑n + -(↑Real.pi * Complex.I * ↑x * ↑n) : ℂ) =
        -(2 * ↑Real.pi * Complex.I * ↑n * ↑x) := by
      push_cast; ring
    simp only [zero_mul, add_zero, mul_zero, zero_add]
    calc Complex.exp (↑Real.pi * Complex.I * ↑(-x) * ↑n) * u x *
            Complex.exp (-(↑Real.pi * Complex.I * ↑x * ↑n))
        = (Complex.exp (↑Real.pi * Complex.I * ↑(-x) * ↑n) *
            Complex.exp (-(↑Real.pi * Complex.I * ↑x * ↑n))) * u x := by ring
      _ = Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑n * ↑x)) * u x := by
            rw [← Complex.exp_add, h]
  · have h : (-(↑Real.pi * Complex.I * ↑(-x) * ↑n) + ↑Real.pi * Complex.I * ↑x * ↑n : ℂ) =
        2 * ↑Real.pi * Complex.I * ↑n * ↑x := by
      push_cast; ring
    simp only [zero_mul, zero_add, mul_zero, add_zero]
    calc Complex.exp (-(↑Real.pi * Complex.I * ↑(-x) * ↑n)) * -star (u x) *
            Complex.exp (↑Real.pi * Complex.I * ↑x * ↑n)
        = -(Complex.exp (-(↑Real.pi * Complex.I * ↑(-x) * ↑n)) *
            Complex.exp (↑Real.pi * Complex.I * ↑x * ↑n)) * star (u x) := by ring
      _ = -Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑x) * star (u x) := by
            rw [← Complex.exp_add, h]
  · have h :
        (-(↑Real.pi * Complex.I * ↑(-x) * ↑n) + -(↑Real.pi * Complex.I * ↑x * ↑n) : ℂ) = 0 := by
      push_cast; ring
    simp only [zero_mul, zero_add, mul_zero]
    calc ↑Real.pi * Complex.I * ↑n +
            Complex.exp (-(↑Real.pi * Complex.I * ↑(-x) * ↑n)) * -(↑Real.pi * Complex.I * ↑n) *
              Complex.exp (-(↑Real.pi * Complex.I * ↑x * ↑n))
        = ↑Real.pi * Complex.I * ↑n -
            (Complex.exp (-(↑Real.pi * Complex.I * ↑(-x) * ↑n)) *
              Complex.exp (-(↑Real.pi * Complex.I * ↑x * ↑n))) * (↑Real.pi * Complex.I * ↑n) := by
            ring
      _ = 0 := by rw [← Complex.exp_add, h, Complex.exp_zero]; ring

/-- Factorized form of `L^G(x, n)` for real-valued potentials `u : ℝ → ℝ`. -/
theorem aknsGaugeMatrix_ofReal (u : ℝ → ℝ) (x : ℝ) (n : ℤ) :
    aknsGaugeMatrix (fun t ↦ (u t : ℂ)) x n = (u x : ℂ) • (E (-2 * x) (n : ℝ) * J) := by
  simp only [aknsGaugeMatrix, E, J, mat2_mul, mat2_smul, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal]
  apply mat2_inj (by simp) _ _ (by simp)
  · simp only [mul_zero, add_zero, mul_one]
    rw [mul_comm (u x : ℂ)]
    congr 2; push_cast; ring
  · simp only [mul_zero, zero_add, mul_neg, mul_one]
    have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑x) =
        Complex.exp (-(↑Real.pi * Complex.I * ↑(-2 * x) * ↑(n : ℝ))) := by
      congr 1; push_cast; ring
    rw [hexp]; ring

/-- Predicate that `Φ` solves the periodic AKNS–ZS initial value problem (`Eq. (5)` context). -/
def IsAknsSolution (u : ℝ → ℂ) (n : ℤ) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Φ 0 = 1 ∧ ∀ (x : ℝ) (i j : Fin 2),
    HasDerivAt (fun t ↦ Φ t i j) ((aknsMatrix u x n * Φ x) i j) x

/-- Predicate that `Ψ` solves the gauged AKNS–ZS linear initial value problem. -/
def IsAknsGaugeSolution (u : ℝ → ℂ) (n : ℤ) (Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Ψ 0 = 1 ∧ ∀ (x : ℝ) (i j : Fin 2),
    HasDerivAt (fun t ↦ Ψ t i j) ((aknsGaugeMatrix u x n * Ψ x) i j) x

/-- Equivalence between `IsAknsSolution` and `IsAknsGaugeSolution` via `Ψ(x) = G(x, n) Φ(x)`. -/
theorem isAknsGaugeSolution_iff (u : ℝ → ℂ) (n : ℤ) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsAknsSolution u n Φ ↔ IsAknsGaugeSolution u n (fun x ↦ gaugeMatrix x n * Φ x) := by
  constructor
  · rintro ⟨h0, hd⟩
    refine ⟨by simp [h0], fun x i j ↦ ?_⟩
    have hprod := hasDerivAt_entry_matMul (hasDerivAt_gaugeMatrix_entry x n) (hd x) i j
    have hmat : aknsGaugeMatrix u x n * (gaugeMatrix x n * Φ x) =
        mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) *
          gaugeMatrix x n * Φ x +
        gaugeMatrix x n * (aknsMatrix u x n * Φ x) := by
      calc aknsGaugeMatrix u x n * (gaugeMatrix x n * Φ x)
          = (mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) +
              gaugeMatrix x n * aknsMatrix u x n * E x (n : ℝ)) * (gaugeMatrix x n * Φ x) := by
            rw [gauge_transform_aknsMatrix]
        _ = mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) *
              gaugeMatrix x n * Φ x +
            gaugeMatrix x n * (aknsMatrix u x n * (E x (n : ℝ) * gaugeMatrix x n) * Φ x) := by
            simp only [add_mul, mul_assoc]
        _ = mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) *
              gaugeMatrix x n * Φ x +
            gaugeMatrix x n * (aknsMatrix u x n * Φ x) := by
            rw [inv_mul_gaugeMatrix, mul_one]
    rw [hmat]
    exact hprod
  · rintro ⟨h0, hd⟩
    have hΦ0 : Φ 0 = 1 := by simpa using h0
    refine ⟨hΦ0, fun x i j ↦ ?_⟩
    have hrewrite : Φ = fun t ↦ E t (n : ℝ) * (gaugeMatrix t n * Φ t) := by
      ext t; simp [← mul_assoc, inv_mul_gaugeMatrix]
    have hEd : ∀ a b : Fin 2, HasDerivAt (fun t ↦ E t (n : ℝ) a b)
        ((mat2 (↑Real.pi * Complex.I * ↑n) 0 0
          (-(↑Real.pi * Complex.I * ↑n)) * E x (n : ℝ)) a b) x := by
      intro a b
      have h := hasDerivAt_gaugeMatrix_entry x (-n) a b
      have heq : (fun t ↦ gaugeMatrix t (-n) a b) = fun t ↦ E t (n : ℝ) a b := by
        ext t; simp [gaugeMatrix, E]
      have hval : gaugeMatrix x (-n) = E x (n : ℝ) := by
        ext p q; simp [gaugeMatrix, E]
      rw [heq, hval] at h
      convert h using 3
      · push_cast; ring
      · push_cast; ring
    rw [hrewrite]
    have hprod := hasDerivAt_entry_matMul hEd (hd x) i j
    have hconj : E x (n : ℝ) * aknsGaugeMatrix u x n * gaugeMatrix x n =
        aknsMatrix u x n +
          mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) := by
      rw [← gauge_transform_aknsMatrix]
      simp only [mul_add, add_mul, ← mul_assoc, inv_mul_gaugeMatrix, one_mul]
      rw [mul_assoc _ (E x (n : ℝ)) (gaugeMatrix x n), inv_mul_gaugeMatrix, mul_one]
      have hcomm : E x (n : ℝ) *
          mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) *
          gaugeMatrix x n =
          mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) := by
        simp only [gaugeMatrix, E, mat2_mul, mul_zero, zero_mul, add_zero, zero_add]
        apply mat2_inj
        · have h :
              (↑Real.pi * Complex.I * ↑x * ↑n + ↑Real.pi * Complex.I * ↑(-x) * ↑n : ℂ) = 0 := by
            push_cast; ring
          calc Complex.exp (↑Real.pi * Complex.I * ↑x * ↑n) * -(↑Real.pi * Complex.I * ↑n) *
                  Complex.exp (↑Real.pi * Complex.I * ↑(-x) * ↑n)
              = (Complex.exp (↑Real.pi * Complex.I * ↑x * ↑n) *
                  Complex.exp (↑Real.pi * Complex.I * ↑(-x) * ↑n)) *
                  -(↑Real.pi * Complex.I * ↑n) := by ring
            _ = -(↑Real.pi * Complex.I * ↑n) := by
                  rw [← Complex.exp_add, h, Complex.exp_zero, one_mul]
        · rfl
        · rfl
        · have h :
              (-(↑Real.pi * Complex.I * ↑x * ↑n) +
                -(↑Real.pi * Complex.I * ↑(-x) * ↑n) : ℂ) = 0 := by
            push_cast; ring
          calc Complex.exp (-(↑Real.pi * Complex.I * ↑x * ↑n)) * (↑Real.pi * Complex.I * ↑n) *
                  Complex.exp (-(↑Real.pi * Complex.I * ↑(-x) * ↑n))
              = (Complex.exp (-(↑Real.pi * Complex.I * ↑x * ↑n)) *
                  Complex.exp (-(↑Real.pi * Complex.I * ↑(-x) * ↑n))) *
                  (↑Real.pi * Complex.I * ↑n) := by ring
            _ = ↑Real.pi * Complex.I * ↑n := by
                  rw [← Complex.exp_add, h, Complex.exp_zero, one_mul]
      rw [hcomm, add_comm]
    have hmat : aknsMatrix u x n * (E x (n : ℝ) * (gaugeMatrix x n * Φ x)) =
        mat2 (↑Real.pi * Complex.I * ↑n) 0 0 (-(↑Real.pi * Complex.I * ↑n)) * E x (n : ℝ) *
          (gaugeMatrix x n * Φ x) +
        E x (n : ℝ) * (aknsGaugeMatrix u x n * (gaugeMatrix x n * Φ x)) := by
      calc aknsMatrix u x n * (E x (n : ℝ) * (gaugeMatrix x n * Φ x))
          = (aknsMatrix u x n +
              mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) +
              mat2 (↑Real.pi * Complex.I * ↑n) 0 0 (-(↑Real.pi * Complex.I * ↑n))) *
              (E x (n : ℝ) * (gaugeMatrix x n * Φ x)) := by
            have hzero : mat2 (-(↑Real.pi * Complex.I * ↑n)) 0 0 (↑Real.pi * Complex.I * ↑n) +
                mat2 (↑Real.pi * Complex.I * ↑n) 0 0 (-(↑Real.pi * Complex.I * ↑n)) = 0 := by
              simp [mat2_add, zero_eq_mat2]
            rw [add_assoc, hzero, add_zero]
        _ = (E x (n : ℝ) * aknsGaugeMatrix u x n * gaugeMatrix x n +
              mat2 (↑Real.pi * Complex.I * ↑n) 0 0 (-(↑Real.pi * Complex.I * ↑n))) *
              (E x (n : ℝ) * (gaugeMatrix x n * Φ x)) := by
            rw [hconj]
        _ = E x (n : ℝ) * aknsGaugeMatrix u x n * gaugeMatrix x n *
              (E x (n : ℝ) * (gaugeMatrix x n * Φ x)) +
            mat2 (↑Real.pi * Complex.I * ↑n) 0 0 (-(↑Real.pi * Complex.I * ↑n)) *
              (E x (n : ℝ) * (gaugeMatrix x n * Φ x)) := by
            rw [add_mul]
        _ = mat2 (↑Real.pi * Complex.I * ↑n) 0 0 (-(↑Real.pi * Complex.I * ↑n)) * E x (n : ℝ) *
              (gaugeMatrix x n * Φ x) +
            E x (n : ℝ) * (aknsGaugeMatrix u x n * (gaugeMatrix x n * Φ x)) := by
            rw [add_comm, mul_assoc (mat2 _ _ _ _)]
            congr 1
            calc E x (n : ℝ) * aknsGaugeMatrix u x n * gaugeMatrix x n *
                    (E x (n : ℝ) * (gaugeMatrix x n * Φ x))
                = E x (n : ℝ) * aknsGaugeMatrix u x n * (gaugeMatrix x n * E x (n : ℝ)) *
                    (gaugeMatrix x n * Φ x) := by simp only [mul_assoc]
              _ = E x (n : ℝ) * (aknsGaugeMatrix u x n * (gaugeMatrix x n * Φ x)) := by
                    rw [gaugeMatrix_mul_inv, mul_one, mul_assoc]
    rw [hmat]
    exact hprod

/-- Equality `(-1)^n • Φ(1) = G(1, n) Φ(1)` between the AKNS–ZS transform and its gauged value. -/
theorem akns_eval_one_eq_gauge (n : ℤ) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    ((-1 : ℂ) ^ n) • Φ 1 = (fun x ↦ gaugeMatrix x n * Φ x) 1 := by
  simp [gaugeMatrix_one]

/-- Every solution of the AKNS–ZS initial value problem stays in `SU(2)`. -/
theorem aknsSolution_mem_specialUnitaryGroup {u : ℝ → ℂ} {n : ℤ}
    {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hΦ : IsAknsSolution u n Φ) (x : ℝ) :
    Φ x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    have hunit : ∀ t : ℝ, HasDerivAt (fun s ↦ (star (Φ s) * Φ s) i j) 0 t := by
      intro t
      have h2 := hasDerivAt_entry_matMul (hasDerivAt_entry_star (hΦ.2 t)) (hΦ.2 t) i j
      convert h2 using 1
      have hskew : star (aknsMatrix u t n) + aknsMatrix u t n = 0 := by
        simp only [aknsMatrix, mat2_star, mat2_add, Complex.star_def, star_neg,
          map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I, zero_eq_mat2]
        apply mat2_inj
        · ring
        · simp
        · simp
        · ring
      have hzero :
          star (aknsMatrix u t n * Φ t) * Φ t + star (Φ t) * (aknsMatrix u t n * Φ t) = 0 := by
        rw [star_mul]
        calc star (Φ t) * star (aknsMatrix u t n) * Φ t + star (Φ t) * (aknsMatrix u t n * Φ t)
            = star (Φ t) * (star (aknsMatrix u t n) + aknsMatrix u t n) * Φ t := by
              simp only [mul_add, add_mul, mul_assoc]
          _ = 0 := by rw [hskew, mul_zero, zero_mul]
      rw [hzero]
      rfl
    have hconst := is_const_of_deriv_eq_zero
      (fun t ↦ (hunit t).differentiableAt) (fun t ↦ (hunit t).deriv) x 0
    simpa [hΦ.1] using hconst
  · have hdet : ∀ t : ℝ, HasDerivAt (fun s ↦ (Φ s).det) 0 t := by
      intro t
      have h00 := hΦ.2 t 0 0
      have h01 := hΦ.2 t 0 1
      have h10 := hΦ.2 t 1 0
      have h11 := hΦ.2 t 1 1
      have hdet_eq : (fun s ↦ (Φ s).det) =
          fun s ↦ Φ s 0 0 * Φ s 1 1 - Φ s 0 1 * Φ s 1 0 := by
        ext s; simp [Matrix.det_fin_two]
      rw [hdet_eq]
      convert (h00.mul h11).sub (h01.mul h10) using 1
      simp only [aknsMatrix, Matrix.mul_apply, Fin.sum_univ_two, mat2_zero_zero, mat2_zero_one,
        mat2_one_zero, mat2_one_one]
      ring
    have hconst := is_const_of_deriv_eq_zero
      (fun t ↦ (hdet t).differentiableAt) (fun t ↦ (hdet t).deriv) x 0
    simpa [hΦ.1] using hconst

end Papers.arxiv_2108_10158
