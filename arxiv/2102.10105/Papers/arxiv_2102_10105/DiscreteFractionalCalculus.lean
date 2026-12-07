module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Díaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105v2, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Discrete Fractional Calculus on a Uniform Mesh

This module formalizes Section 3 of Abadias, Alvarez, and Díaz
(`arXiv:2102.10105v2`, `main.tex`), developing Cesàro numbers, the
backward difference operator, and the discrete Riemann-Liouville and Caputo fractional sum and
difference operators on a uniform mesh of step size `h > 0`, proved under standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2102.10105».cesaroNumber` and `Papers.«arxiv-2102.10105».cesaroNumberReal`:
  complex and real Cesàro numbers `k^α(n) = Ring.multichoose α n`.
* `Papers.«arxiv-2102.10105».backwardDiff`: the backward `h`-difference operator
  `δ_left f (n h) = h⁻¹ • (f n - f (n - 1))`.
* `Papers.«arxiv-2102.10105».fracSum`: the discrete fractional sum operator `δ^{-α}` of order `α`.
* `Papers.«arxiv-2102.10105».rlFracDiff`: the discrete Riemann-Liouville fractional difference
  `_{RL}δ^α`.
* `Papers.«arxiv-2102.10105».caputoFracDiff`: the discrete Caputo fractional difference `_{C}δ^α`.

## Main Results

* `Papers.«arxiv-2102.10105».cesaroNumber_eq_ascPochhammer_div_factorial` and
  `Papers.«arxiv-2102.10105».cesaroNumber_eq_gamma_div`: Pochhammer and Gamma representations of
  Cesàro numbers.
* `Papers.«arxiv-2102.10105».cesaroNumberReal_pos`, `Papers.«arxiv-2102.10105».cesaroNumber_add`,
  `Papers.«arxiv-2102.10105».tendsto_cesaroNumberReal_div_rpow`,
  `Papers.«arxiv-2102.10105».isBigO_cesaroNumberReal_sub`, and
  `Papers.«arxiv-2102.10105».cesaroNumber_succ`: positivity, semigroup property, asymptotic
  behavior, and recurrence for Cesàro numbers.
* `Papers.«arxiv-2102.10105».backwardDiff_rpow_mul_cesaroNumberReal`: backward difference of
  `h^α k^α(n)`.
* `Papers.«arxiv-2102.10105».fracSum_fracSum`: semigroup property of fractional sums.
* `Papers.«arxiv-2102.10105».fracSum_rlFracDiff`: left inversion of the Riemann-Liouville
  fractional difference.
* `Papers.«arxiv-2102.10105».caputoFracDiff_eq_rlFracDiff_sub` and
  `Papers.«arxiv-2102.10105».fracSum_caputoFracDiff`: relation between Caputo and
  Riemann-Liouville fractional differences and left inversion for Caputo differences.
* `Papers.«arxiv-2102.10105».fracSum_add_one_rlFracDiff_one_sub`: composition of fractional sums
  with Riemann-Liouville differences of order `1 - α`.
-/

public section

namespace Papers.arxiv_2102_10105

open Filter Topology Asymptotics

/-! ### Cesàro Numbers and Their Properties -/

/-- Complex Cesàro number `k^α(n) = α (α + 1) ⋯ (α + n - 1) / n!`. -/
noncomputable def cesaroNumber (α : ℂ) (n : ℕ) : ℂ :=
  Ring.multichoose α n

/-- Real Cesàro number `k^α(n) = α (α + 1) ⋯ (α + n - 1) / n!`. -/
noncomputable def cesaroNumberReal (α : ℝ) (n : ℕ) : ℝ :=
  Ring.multichoose α n

/-- Definitional unfolding of `cesaroNumber`. -/
theorem cesaroNumber_def (α : ℂ) (n : ℕ) :
    cesaroNumber α n = Ring.multichoose α n := by
  rfl

/-- Definitional unfolding of `cesaroNumberReal`. -/
theorem cesaroNumberReal_def (α : ℝ) (n : ℕ) :
    cesaroNumberReal α n = Ring.multichoose α n := by
  rfl

/-- Casting a real Cesàro number to `ℂ` agrees with the complex Cesàro number at `(α : ℂ)`. -/
@[simp, norm_cast]
theorem ofReal_cesaroNumber (α : ℝ) (n : ℕ) :
    (cesaroNumberReal α n : ℂ) = cesaroNumber (α : ℂ) n := by
  exact Ring.map_multichoose Complex.ofRealHom α n

/-- At index `0`, the complex Cesàro number equals `1`. -/
@[simp]
theorem cesaroNumber_zero_right (α : ℂ) : cesaroNumber α 0 = 1 := by
  exact Ring.multichoose_zero_right α

/-- At index `0`, the real Cesàro number equals `1`. -/
@[simp]
theorem cesaroNumberReal_zero_right (α : ℝ) : cesaroNumberReal α 0 = 1 := by
  exact Ring.multichoose_zero_right α

/-- For `α = 0`, the complex Cesàro number reduces to the Kronecker delta at `0`. -/
theorem cesaroNumber_zero_left (n : ℕ) :
    cesaroNumber 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [cesaroNumber]

/-- For `α = 0`, the real Cesàro number reduces to the Kronecker delta at `0`. -/
theorem cesaroNumberReal_zero_left (n : ℕ) :
    cesaroNumberReal 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [cesaroNumberReal]

/-- For `α = 1`, the complex Cesàro number is identically `1`. -/
@[simp]
theorem cesaroNumber_one_left (n : ℕ) : cesaroNumber 1 n = 1 := by
  exact Ring.multichoose_one n

/-- For `α = 1`, the real Cesàro number is identically `1`. -/
@[simp]
theorem cesaroNumberReal_one_left (n : ℕ) : cesaroNumberReal 1 n = 1 := by
  exact Ring.multichoose_one n

/-- Generating function of the Cesàro numbers on the open unit disk:
`∑_{n=0}^∞ k^α(n) z^n = (1 - z)^{-α}` for `‖z‖ < 1`. -/
theorem hasSum_cesaroNumber_mul_pow {α z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => cesaroNumber α n * z ^ n) (1 / (1 - z) ^ α) := by
  exact TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one hz

private theorem multichoose_eq_ascPochhammer_div_factorial {K : Type*} [Field K] [CharZero K]
    (α : K) (n : ℕ) :
    Ring.multichoose α n = (ascPochhammer K n).eval α / (n.factorial : K) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer α n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (eq_div_iff_mul_eq hfac).mpr (by rw [mul_comm, h])

/-- Rising-factorial (Pochhammer) formula for complex Cesàro numbers. -/
theorem cesaroNumber_eq_ascPochhammer_div_factorial (α : ℂ) (n : ℕ) :
    cesaroNumber α n = (ascPochhammer ℂ n).eval α / (n.factorial : ℂ) := by
  exact multichoose_eq_ascPochhammer_div_factorial α n

/-- Rising-factorial (Pochhammer) formula for real Cesàro numbers. -/
theorem cesaroNumberReal_eq_ascPochhammer_div_factorial (α : ℝ) (n : ℕ) :
    cesaroNumberReal α n = (ascPochhammer ℝ n).eval α / (n.factorial : ℝ) := by
  exact multichoose_eq_ascPochhammer_div_factorial α n

private theorem multichoose_succ_field {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ) :
    Ring.multichoose α (n + 1) = ((α + n) / (n + 1)) * Ring.multichoose α n := by
  rw [multichoose_eq_ascPochhammer_div_factorial, multichoose_eq_ascPochhammer_div_factorial,
    ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Recurrence relation `k^α(n + 1) = ((α + n) / (n + 1)) k^α(n)` for complex Cesàro numbers. -/
theorem cesaroNumber_succ (α : ℂ) (n : ℕ) :
    cesaroNumber α (n + 1) = ((α + n) / (n + 1)) * cesaroNumber α n := by
  exact multichoose_succ_field α n

/-- Recurrence relation `k^α(n + 1) = ((α + n) / (n + 1)) k^α(n)` for real Cesàro numbers. -/
theorem cesaroNumberReal_succ (α : ℝ) (n : ℕ) :
    cesaroNumberReal α (n + 1) = ((α + n) / (n + 1)) * cesaroNumberReal α n := by
  exact multichoose_succ_field α n

/-- Gamma-function representation `k^α(n) = Γ(n + α) / (Γ(α) Γ(n + 1))` away from nonpositive
integer orders. -/
theorem cesaroNumber_eq_gamma_div {α : ℂ} (hα : ∀ m : ℕ, α ≠ -(m : ℂ)) (n : ℕ) :
    cesaroNumber α n = Complex.Gamma (n + α) / (Complex.Gamma α * Complex.Gamma (n + 1)) := by
  induction n with
  | zero =>
    have hGα : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
    simp [div_self hGα]
  | succ n ih =>
    rw [cesaroNumber_succ, ih]
    have hαn : (n : ℂ) + α ≠ 0 := by
      intro h0
      exact hα n (by linear_combination h0)
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hGα : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
    have hGn1 : Complex.Gamma ((n : ℂ) + 1) ≠ 0 := by
      refine Complex.Gamma_ne_zero fun m h0 => ?_
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hG1 : Complex.Gamma (((n + 1 : ℕ) : ℂ) + α) = ((n : ℂ) + α) * Complex.Gamma (n + α) := by
      rw [Nat.cast_succ, add_right_comm]
      exact Complex.Gamma_add_one (n + α) hαn
    have hG2 : Complex.Gamma (((n + 1 : ℕ) : ℂ) + 1) = ((n : ℂ) + 1) * Complex.Gamma (n + 1) := by
      rw [Nat.cast_succ]
      exact Complex.Gamma_add_one (n + 1) hn1
    rw [hG1, hG2]
    field_simp
    ring

/-- Gamma-function representation `k^α(n) = Γ(n + α) / (Γ(α) Γ(n + 1))` for `α > 0`. -/
theorem cesaroNumberReal_eq_gamma_div {α : ℝ} (hα : 0 < α) (n : ℕ) :
    cesaroNumberReal α n = Real.Gamma (n + α) / (Real.Gamma α * Real.Gamma (n + 1)) := by
  apply Complex.ofReal_injective
  rw [ofReal_cesaroNumber, cesaroNumber_eq_gamma_div]
  · push_cast
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal]
    have h1 : ((n : ℝ) : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.Gamma_ofReal]
  · intro m h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith

/-- Positivity of real Cesàro numbers for `α > 0`. -/
theorem cesaroNumberReal_pos {α : ℝ} (hα : 0 < α) (n : ℕ) :
    0 < cesaroNumberReal α n := by
  rw [cesaroNumberReal_eq_gamma_div hα n]
  have h1 : 0 < Real.Gamma ((n : ℝ) + α) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have h3 : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private theorem multichoose_add_comm_ring {R : Type*} [CommRing R] [BinomialRing R]
    (α β : R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), Ring.multichoose α (n - j) * Ring.multichoose β j =
      Ring.multichoose (α + β) n := by
  simp_rw [mul_comm (Ring.multichoose α _)]
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Ring.multichoose β i * Ring.multichoose α j)]
  have hmul : ∀ ij ∈ Finset.antidiagonal n,
      Int.negOnePow n • (Ring.multichoose β ij.1 * Ring.multichoose α ij.2) =
        Ring.choose (-β) ij.1 * Ring.choose (-α) ij.2 := by
    intro ij hij
    rw [Ring.choose_neg', Ring.choose_neg', smul_mul_smul_comm, ← Int.negOnePow_add,
      ← Nat.cast_add, Finset.mem_antidiagonal.mp hij]
  have hsum : Int.negOnePow n •
      ∑ ij ∈ Finset.antidiagonal n, Ring.multichoose β ij.1 * Ring.multichoose α ij.2 =
      Int.negOnePow n • Ring.multichoose (α + β) n := by
    rw [Finset.smul_sum, Finset.sum_congr rfl hmul, ← Ring.add_choose_eq n (Commute.all (-β) (-α)),
      ← neg_add, add_comm β α, Ring.choose_neg']
  have hinv := congrArg (fun x : R => Int.negOnePow n • x) hsum
  simpa [smul_smul, ← Int.negOnePow_add] using hinv

/-- Semigroup convolution identity `∑_{j=0}^n k^α(n - j) k^β(j) = k^{α+β}(n)` over `ℂ`. -/
theorem cesaroNumber_add (α β : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), cesaroNumber α (n - j) * cesaroNumber β j =
      cesaroNumber (α + β) n := by
  exact multichoose_add_comm_ring α β n

/-- Semigroup convolution identity `∑_{j=0}^n k^α(n - j) k^β(j) = k^{α+β}(n)` over `ℝ`. -/
theorem cesaroNumberReal_add (α β : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), cesaroNumberReal α (n - j) * cesaroNumberReal β j =
      cesaroNumberReal (α + β) n := by
  exact multichoose_add_comm_ring α β n

private theorem abs_log_real_Gamma_sub_stirling_le {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) -
      ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2)| ≤ 2 / x := by
  have hδ : (0 : ℝ) < Real.pi / 2 := Real.pi_div_two_pos
  have hδπ : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have harg : |((x : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
    linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le hδ hδπ harg hx0
  have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hG : Real.log ‖Complex.Gamma (x : ℂ)‖ = Real.log (Real.Gamma x) := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx).le]
  rw [hG, hnorm, Complex.ofReal_re, Complex.ofReal_im, Complex.arg_ofReal_of_nonneg hx.le,
    hcos] at hst
  simpa using hst

private theorem abs_sub_log_one_add_le {t : ℝ} (ht : 0 ≤ t) :
    |t - Real.log (1 + t)| ≤ t ^ 2 := by
  have h1t : 0 < 1 + t := by linarith
  have hle : Real.log (1 + t) ≤ t := by
    simpa using Real.log_le_sub_one_of_pos h1t
  have hge : t / (1 + t) ≤ Real.log (1 + t) := by
    have h := Real.one_sub_inv_le_log_of_pos h1t
    have heq : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
    rwa [heq] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hdiff : t - t / (1 + t) = t ^ 2 / (1 + t) := by field_simp; ring
  have hdiv : t ^ 2 / (1 + t) ≤ t ^ 2 := div_le_self (sq_nonneg t) (by linarith)
  linarith

private theorem abs_log_one_add_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.log (1 + t)| ≤ t := by
  have h1t : 0 < 1 + t := by linarith
  have hnn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hnn]
  simpa using Real.log_le_sub_one_of_pos h1t

private theorem abs_exp_sub_one_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [Real.exp_neg] at h1
      exact (le_inv_comm₀ (by linarith) (Real.exp_pos u)).mp h1
    have h3 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      have hne : 1 - u ≠ 0 := by linarith
      have hid : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
      rw [hid, div_le_iff₀ (by linarith)]
      nlinarith
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp u]), abs_of_nonneg hu0]
    linarith
  · rw [abs_of_neg hu0]
    have h2 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0.le
    rw [abs_of_nonpos (sub_nonpos.mpr h2)]
    linarith [Real.add_one_le_exp u]

private theorem abs_log_cesaroNumberReal_div_rpow_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |Real.log (cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α))| ≤ C / n := by
  refine ⟨4 + α ^ 2 + |α - 1 / 2| * α + 3 / 2, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hnα : (0 : ℝ) < (n : ℝ) + α := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hGnα : 0 < Real.Gamma ((n : ℝ) + α) := Real.Gamma_pos_of_pos hnα
  have hGn1 : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos hn1
  have hrpow : 0 < (n : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hn0 (α - 1)
  have hratio : cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α) =
      Real.Gamma ((n : ℝ) + α) / Real.Gamma ((n : ℝ) + 1) / (n : ℝ) ^ (α - 1) := by
    rw [cesaroNumberReal_eq_gamma_div hα n]
    field_simp
  rw [hratio, Real.log_div (div_pos hGnα hGn1).ne' hrpow.ne',
    Real.log_div hGnα.ne' hGn1.ne', Real.log_rpow hn0]
  have hst1 := abs_log_real_Gamma_sub_stirling_le hnα
  have hst2 := abs_log_real_Gamma_sub_stirling_le hn1
  have hlog_nα : Real.log ((n : ℝ) + α) = Real.log n + Real.log (1 + α / n) := by
    rw [← Real.log_mul hn0.ne' (by positivity)]
    congr 1
    field_simp
  have hlog_n1 : Real.log ((n : ℝ) + 1) = Real.log n + Real.log (1 + 1 / n) := by
    rw [← Real.log_mul hn0.ne' (by positivity)]
    congr 1
    field_simp
  set E1 := Real.log (Real.Gamma ((n : ℝ) + α)) -
    (((n : ℝ) + α - 1 / 2) * Real.log ((n : ℝ) + α) - ((n : ℝ) + α) +
      Real.log (2 * Real.pi) / 2)
  set E2 := Real.log (Real.Gamma ((n : ℝ) + 1)) -
    (((n : ℝ) + 1 - 1 / 2) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) +
      Real.log (2 * Real.pi) / 2)
  set T1 := (n : ℝ) * (Real.log (1 + α / n) - α / n)
  set T2 := (α - 1 / 2) * Real.log (1 + α / n)
  set T3 := (n : ℝ) * (Real.log (1 + 1 / n) - 1 / n)
  set T4 := (1 / 2 : ℝ) * Real.log (1 + 1 / n)
  have hid : Real.log (Real.Gamma ((n : ℝ) + α)) - Real.log (Real.Gamma ((n : ℝ) + 1)) -
      (α - 1) * Real.log n = E1 - E2 + T1 + T2 - T3 - T4 := by
    dsimp [E1, E2, T1, T2, T3, T4]
    rw [hlog_nα, hlog_n1]
    have h1 : (n : ℝ) * (α / n) = α := mul_div_cancel₀ α hn0.ne'
    have h2 : (n : ℝ) * (1 / n) = 1 := mul_div_cancel₀ 1 hn0.ne'
    linear_combination h1 - h2
  rw [hid]
  have hE1 : |E1| ≤ 2 / n := hst1.trans (div_le_div_of_nonneg_left zero_le_two hn0 (by linarith))
  have hE2 : |E2| ≤ 2 / n := hst2.trans (div_le_div_of_nonneg_left zero_le_two hn0 (by linarith))
  have hT1 : |T1| ≤ α ^ 2 / n := by
    rw [abs_mul, abs_of_pos hn0, abs_sub_comm]
    calc (n : ℝ) * |α / n - Real.log (1 + α / n)| ≤ (n : ℝ) * (α / n) ^ 2 := by
          gcongr
          exact abs_sub_log_one_add_le (by positivity)
      _ = α ^ 2 / n := by field_simp
  have hT2 : |T2| ≤ |α - 1 / 2| * α / n := by
    rw [abs_mul]
    calc |α - 1 / 2| * |Real.log (1 + α / n)| ≤ |α - 1 / 2| * (α / n) := by
          gcongr
          exact abs_log_one_add_le (by positivity)
      _ = |α - 1 / 2| * α / n := by ring
  have hT3 : |T3| ≤ 1 / n := by
    rw [abs_mul, abs_of_pos hn0, abs_sub_comm]
    calc (n : ℝ) * |1 / n - Real.log (1 + 1 / n)| ≤ (n : ℝ) * (1 / n) ^ 2 := by
          gcongr
          exact abs_sub_log_one_add_le (by positivity)
      _ = 1 / n := by field_simp
  have hT4 : |T4| ≤ (1 / 2) / n := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Real.log (1 + 1 / n)| ≤ (1 / 2) * (1 / n) := by
          gcongr
          exact abs_log_one_add_le (by positivity)
      _ = (1 / 2) / n := by ring
  have htri : |E1 - E2 + T1 + T2 - T3 - T4| ≤ |E1| + |E2| + |T1| + |T2| + |T3| + |T4| := by
    calc |E1 - E2 + T1 + T2 - T3 - T4|
        ≤ |E1 - E2 + T1 + T2 - T3| + |T4| := abs_sub _ _
      _ ≤ |E1 - E2 + T1 + T2| + |T3| + |T4| := by gcongr; exact abs_sub _ _
      _ ≤ |E1 - E2 + T1| + |T2| + |T3| + |T4| := by gcongr; exact abs_add_le _ _
      _ ≤ |E1 - E2| + |T1| + |T2| + |T3| + |T4| := by gcongr; exact abs_add_le _ _
      _ ≤ |E1| + |E2| + |T1| + |T2| + |T3| + |T4| := by gcongr; exact abs_sub _ _
  calc |E1 - E2 + T1 + T2 - T3 - T4|
      ≤ 2 / n + 2 / n + α ^ 2 / n + |α - 1 / 2| * α / n + 1 / n + (1 / 2) / n := by linarith
    _ = (4 + α ^ 2 + |α - 1 / 2| * α + 3 / 2) / n := by ring

private theorem bound_cesaroNumberReal_div_rpow_sub_one {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      |cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α) - 1| ≤ K / n := by
  obtain ⟨C, hC0, hC⟩ := abs_log_cesaroNumberReal_div_rpow_le hα
  refine ⟨max (2 * C) ((2 * C + 1) * (Real.exp C + 1)), by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hpos : 0 < cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α) := by
    have h1 := cesaroNumberReal_pos hα n
    have h2 := Real.rpow_pos_of_pos hn0 (α - 1)
    have h3 := Real.Gamma_pos_of_pos hα
    positivity
  set u := Real.log (cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α))
  have hu : |u| ≤ C / n := hC n hn
  have hexp : Real.exp u = cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α) :=
    Real.exp_log hpos
  rw [← hexp]
  by_cases hsmall : C / n ≤ 1 / 2
  · calc |Real.exp u - 1| ≤ 2 * |u| := abs_exp_sub_one_le_two_mul (hu.trans hsmall)
      _ ≤ 2 * (C / n) := by gcongr
      _ = (2 * C) / n := by ring
      _ ≤ max (2 * C) ((2 * C + 1) * (Real.exp C + 1)) / n := by
          gcongr; exact le_max_left _ _
  · push Not at hsmall
    have hn_le : (n : ℝ) ≤ 2 * C := by
      have hlt := (lt_div_iff₀ hn0).mp hsmall
      linarith
    have huC : |u| ≤ C := hu.trans (div_le_self hC0 hn1)
    have hexp_le : |Real.exp u - 1| ≤ Real.exp C + 1 := by
      have hle : Real.exp u ≤ Real.exp C :=
        Real.exp_le_exp.mpr ((le_abs_self u).trans huC)
      rw [abs_le]
      constructor <;> linarith [Real.exp_pos u, Real.exp_pos C]
    have hmul : (n : ℝ) * |Real.exp u - 1| ≤ (2 * C + 1) * (Real.exp C + 1) := by
      have h2C : (n : ℝ) ≤ 2 * C + 1 := by linarith
      exact mul_le_mul h2C hexp_le (abs_nonneg _) (by positivity)
    calc |Real.exp u - 1| ≤ (2 * C + 1) * (Real.exp C + 1) / n :=
          (le_div_iff₀ hn0).mpr (by rw [mul_comm]; exact hmul)
      _ ≤ max (2 * C) ((2 * C + 1) * (Real.exp C + 1)) / n := by
          gcongr; exact le_max_right _ _

/-- Asymptotic ratio bound `k^α(n) / (n^{α - 1} / Γ(α)) - 1 = O(1 / n)` as `n → ∞` for `α > 0`. -/
theorem isBigO_cesaroNumberReal_div_rpow_sub_one {α : ℝ} (hα : 0 < α) :
    (fun n : ℕ => cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α) - 1)
      =O[atTop] (fun n : ℕ => ((n : ℝ))⁻¹) := by
  obtain ⟨K, _, hK⟩ := bound_cesaroNumberReal_div_rpow_sub_one hα
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn0), ← div_eq_mul_inv]
  exact hK n hn

/-- Asymptotic expansion `k^α(n) - n^{α - 1} / Γ(α) = O(n^{α - 2})` as `n → ∞` for `α > 0`. -/
theorem isBigO_cesaroNumberReal_sub {α : ℝ} (hα : 0 < α) :
    (fun n : ℕ => cesaroNumberReal α n - (n : ℝ) ^ (α - 1) / Real.Gamma α)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (α - 2)) := by
  obtain ⟨K, _, hK⟩ := bound_cesaroNumberReal_div_rpow_sub_one hα
  refine IsBigO.of_bound (K / Real.Gamma α) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hrpow1 : 0 < (n : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hn0 (α - 1)
  have hrpow2 : 0 < (n : ℝ) ^ (α - 2) := Real.rpow_pos_of_pos hn0 (α - 2)
  have hmain : 0 < (n : ℝ) ^ (α - 1) / Real.Gamma α := div_pos hrpow1 hGα
  have hfac : cesaroNumberReal α n - (n : ℝ) ^ (α - 1) / Real.Gamma α =
      (cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α) - 1) *
        ((n : ℝ) ^ (α - 1) / Real.Gamma α) := by
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrpow2, hfac, abs_mul, abs_of_pos hmain]
  have hpow_rel : (n : ℝ) ^ (α - 1) / n = (n : ℝ) ^ (α - 2) := by
    conv_rhs => rw [show α - 2 = (α - 1) - 1 by ring, Real.rpow_sub hn0, Real.rpow_one]
  calc |cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α) - 1| *
        ((n : ℝ) ^ (α - 1) / Real.Gamma α)
      ≤ (K / n) * ((n : ℝ) ^ (α - 1) / Real.Gamma α) := by gcongr; exact hK n hn
    _ = K / Real.Gamma α * ((n : ℝ) ^ (α - 1) / n) := by ring
    _ = K / Real.Gamma α * (n : ℝ) ^ (α - 2) := by rw [hpow_rel]

/-- Leading asymptotic behavior `k^α(n) / (n^{α - 1} / Γ(α)) → 1` as `n → ∞` for `α > 0`. -/
theorem tendsto_cesaroNumberReal_div_rpow {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α))
      atTop (nhds 1) := by
  have h0 : Tendsto (fun n : ℕ => cesaroNumberReal α n / ((n : ℝ) ^ (α - 1) / Real.Gamma α) - 1)
      atTop (nhds 0) :=
    (isBigO_cesaroNumberReal_div_rpow_sub_one hα).trans_tendsto
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa using h0.add_const (1 : ℝ)

/-! ### Backward Difference Operator -/

section FractionalOperators

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Backward `h`-difference operator `(δ_left f)(n h) = h⁻¹ • (f n - f (n - 1))`. -/
noncomputable def backwardDiff (h : ℝ) (f : ℕ → F) (n : ℕ) : F :=
  h⁻¹ • (f n - f (n - 1))

/-- Definitional unfolding of `backwardDiff`. -/
theorem backwardDiff_def (h : ℝ) (f : ℕ → F) (n : ℕ) :
    backwardDiff h f n = h⁻¹ • (f n - f (n - 1)) := by
  rfl

private theorem inv_mul_rpow_eq_rpow_sub_one {h : ℝ} (hh : h ≠ 0) (α : ℝ) :
    h⁻¹ * h ^ α = h ^ (α - 1) := by
  rcases lt_trichotomy h 0 with hh' | rfl | hh'
  · rw [Real.rpow_def_of_neg hh', Real.rpow_def_of_neg hh',
      show (α - 1) * Real.pi = α * Real.pi - Real.pi by ring, Real.cos_sub_pi,
      show Real.log h * (α - 1) = Real.log h * α - Real.log (-h) by rw [Real.log_neg_eq_log]; ring,
      Real.exp_sub, Real.exp_log (neg_pos.mpr hh')]
    field_simp
  · exact (hh rfl).elim
  · rw [Real.rpow_sub hh', Real.rpow_one, div_eq_inv_mul]

/-- Backward difference of the scaled Cesàro kernel:
`δ_left (h^α k^α(·))(n) = h^{α - 1} k^{α - 1}(n)` for `h ≠ 0` and `1 ≤ n`. -/
theorem backwardDiff_rpow_mul_cesaroNumberReal {h : ℝ} (hh : h ≠ 0) (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    backwardDiff h (fun k => h ^ α * cesaroNumberReal α k) n =
      h ^ (α - 1) * cesaroNumberReal (α - 1) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hpascal : cesaroNumberReal α (m + 1) - cesaroNumberReal α m =
      cesaroNumberReal (α - 1) (m + 1) := by
    have h := Ring.multichoose_succ_succ (α - 1) m
    rw [sub_add_cancel] at h
    exact sub_eq_of_eq_add h
  rw [backwardDiff_def, Nat.succ_sub_one, smul_eq_mul, ← mul_sub, hpascal, ← mul_assoc,
    inv_mul_rpow_eq_rpow_sub_one hh α]

/-! ### Discrete Fractional Sum Operator -/

/-- Discrete fractional sum operator of order `α` on a mesh of step size `h`:
`(δ^{-α} f)(n h) = h^α • ∑_{j=1}^n k^α(n - j) • f j`. -/
noncomputable def fracSum (h α : ℝ) (f : ℕ → F) (n : ℕ) : F :=
  h ^ α • ∑ j ∈ Finset.Icc 1 n, cesaroNumberReal α (n - j) • f j

/-- Definitional unfolding of `fracSum`. -/
theorem fracSum_def (h α : ℝ) (f : ℕ → F) (n : ℕ) :
    fracSum h α f n = h ^ α • ∑ j ∈ Finset.Icc 1 n, cesaroNumberReal α (n - j) • f j := by
  rfl

/-- At `n = 0`, the discrete fractional sum vanishes because the sum from `1` to `0` is empty. -/
@[simp]
theorem fracSum_zero_time (h α : ℝ) (f : ℕ → F) :
    fracSum h α f 0 = 0 := by
  simp [fracSum]

/-- At order `α = 0`, the discrete fractional sum acts as the identity for `1 ≤ n`. -/
theorem fracSum_zero_order (h : ℝ) (f : ℕ → F) {n : ℕ} (hn : 1 ≤ n) :
    fracSum h 0 f n = f n := by
  rw [fracSum_def, Real.rpow_zero, one_smul]
  have hsingle : ∀ j ∈ Finset.Icc 1 n, j ≠ n → cesaroNumberReal 0 (n - j) • f j = 0 := by
    intro j hj hjn
    have hne : n - j ≠ 0 := by
      have hle := (Finset.mem_Icc.mp hj).2
      omega
    rw [cesaroNumberReal_zero_left, ite_eq_right_iff.mpr fun h => (hne h).elim, zero_smul]
  rw [Finset.sum_eq_single n hsingle (fun hmem => (hmem (Finset.right_mem_Icc.mpr hn)).elim),
    Nat.sub_self, cesaroNumberReal_zero_right, one_smul]

/-- Semigroup property of the discrete fractional sum operator:
`δ^{-α} (δ^{-β} f)(n h) = δ^{-(α + β)} f(n h)` for `h > 0` and `1 ≤ n`. -/
theorem fracSum_fracSum {h : ℝ} (hh : 0 < h) (α β : ℝ) (f : ℕ → F) {n : ℕ} (_hn : 1 ≤ n) :
    fracSum h α (fracSum h β f) n = fracSum h (α + β) f n := by
  rw [fracSum_def, fracSum_def h (α + β)]
  have hlhs :
      h ^ α • ∑ j ∈ Finset.Icc 1 n, cesaroNumberReal α (n - j) • fracSum h β f j =
      h ^ (α + β) • ∑ j ∈ Finset.Icc 1 n, ∑ w ∈ Finset.Icc 1 j,
        (cesaroNumberReal α (n - j) * cesaroNumberReal β (j - w)) • f w := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fracSum_def, smul_smul, smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_smul, smul_smul, Real.rpow_add hh]
    congr 1
    ring
  rw [hlhs]
  congr 1
  have hswap :
      ∑ j ∈ Finset.Icc 1 n, ∑ w ∈ Finset.Icc 1 j,
        (cesaroNumberReal α (n - j) * cesaroNumberReal β (j - w)) • f w =
      ∑ w ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc w n,
        (cesaroNumberReal α (n - j) * cesaroNumberReal β (j - w)) • f w := by
    have hIcc : ∀ a b : ℕ, b ≤ n →
        Finset.Icc a b = (Finset.range (n + 1)).filter (fun k => a ≤ k ∧ k ≤ b) := by
      intro a b _
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    have hite : ∀ (P : Prop) [Decidable P] (g : ℕ → F),
        (if P then ∑ x ∈ Finset.range (n + 1), g x else 0) =
          ∑ x ∈ Finset.range (n + 1), if P then g x else 0 := by
      intro P _ g
      split_ifs <;> simp
    rw [hIcc 1 n le_rfl]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [hIcc 1 j (by rw [Finset.mem_filter] at hj; exact hj.2.2)]]
    conv_rhs =>
      rw [Finset.sum_congr rfl fun w _ => by rw [hIcc w n le_rfl]]
    simp_rw [Finset.sum_filter, hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : 1 ≤ j ∧ j ≤ n <;> by_cases h2 : 1 ≤ w ∧ w ≤ j <;>
      by_cases h3 : 1 ≤ w ∧ w ≤ n <;> by_cases h4 : w ≤ j ∧ j ≤ n <;>
      simp_all
  rw [hswap]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw_le : w ≤ n := (Finset.mem_Icc.mp hw).2
  rw [← Finset.sum_smul]
  congr 1
  have hshift :
      ∑ j ∈ Finset.Icc w n, cesaroNumberReal α (n - j) * cesaroNumberReal β (j - w) =
      ∑ r ∈ Finset.range (n - w + 1),
        cesaroNumberReal α ((n - w) - r) * cesaroNumberReal β r := by
    refine Finset.sum_nbij' (fun j => j - w) (fun r => r + w) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro r _
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      congr 2
      omega
  rw [hshift, cesaroNumberReal_add]

/-! ### Riemann-Liouville and Caputo Fractional Differences -/

/-- Discrete Riemann-Liouville fractional difference of order `α`:
`(_{RL}δ^α f)(n h) = (δ_left δ^{-(1 - α)} f)(n h)`. -/
noncomputable def rlFracDiff (h α : ℝ) (f : ℕ → F) (n : ℕ) : F :=
  backwardDiff h (fracSum h (1 - α) f) n

/-- Definitional unfolding of `rlFracDiff`. -/
theorem rlFracDiff_def (h α : ℝ) (f : ℕ → F) (n : ℕ) :
    rlFracDiff h α f n = backwardDiff h (fracSum h (1 - α) f) n := by
  rfl

/-- Discrete Caputo fractional difference of order `α`:
`(_{C}δ^α f)(n h) = (δ^{-(1 - α)} δ_left f)(n h)`. -/
noncomputable def caputoFracDiff (h α : ℝ) (f : ℕ → F) (n : ℕ) : F :=
  fracSum h (1 - α) (backwardDiff h f) n

/-- Definitional unfolding of `caputoFracDiff`. -/
theorem caputoFracDiff_def (h α : ℝ) (f : ℕ → F) (n : ℕ) :
    caputoFracDiff h α f n = fracSum h (1 - α) (backwardDiff h f) n := by
  rfl

/-- At order `α = 1`, the Caputo fractional difference coincides with the backward difference. -/
theorem caputoFracDiff_one (h : ℝ) (f : ℕ → F) {n : ℕ} (hn : 1 ≤ n) :
    caputoFracDiff h 1 f n = backwardDiff h f n := by
  rw [caputoFracDiff_def, sub_self]
  exact fracSum_zero_order h (backwardDiff h f) hn

private theorem fracSum_backwardDiff_of_zero {h : ℝ} (α : ℝ) {g : ℕ → F} (hg0 : g 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    fracSum h α (backwardDiff h g) n = backwardDiff h (fracSum h α g) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [fracSum_def, backwardDiff_def, Nat.succ_sub_one, fracSum_def, fracSum_def]
  simp_rw [backwardDiff_def, smul_comm (cesaroNumberReal α _) h⁻¹, ← Finset.smul_sum, smul_sub,
    Finset.sum_sub_distrib, smul_sub, smul_comm (h ^ α) h⁻¹]
  have heq : ∑ j ∈ Finset.Icc 1 (m + 1), cesaroNumberReal α (m + 1 - j) • g (j - 1) =
      ∑ j ∈ Finset.Icc 1 m, cesaroNumberReal α (m - j) • g j := by
    have hsplit : ∑ j ∈ Finset.Icc 1 (m + 1), cesaroNumberReal α (m + 1 - j) • g (j - 1) =
        ∑ j ∈ Finset.Icc 2 (m + 1), cesaroNumberReal α (m + 1 - j) • g (j - 1) := by
      have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 (m + 1)) :=
        Finset.disjoint_singleton_left.mpr (by simp)
      have hunion : ({1} : Finset ℕ) ∪ Finset.Icc 2 (m + 1) = Finset.Icc 1 (m + 1) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
        omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton, Nat.sub_self, hg0, smul_zero,
        zero_add]
    rw [hsplit]
    refine Finset.sum_nbij' (fun j => j - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro j _
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      congr 2
      omega
  rw [heq]

private theorem backwardDiff_fracSum_one {h : ℝ} (hh : h ≠ 0) (f : ℕ → F) {n : ℕ} (hn : 1 ≤ n) :
    backwardDiff h (fracSum h 1 f) n = f n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [backwardDiff_def, Nat.succ_sub_one, fracSum_def, fracSum_def, Real.rpow_one]
  simp_rw [cesaroNumberReal_one_left, one_smul]
  have hsum : ∑ j ∈ Finset.Icc 1 (m + 1), f j =
      (∑ j ∈ Finset.Icc 1 m, f j) + f (m + 1) := by
    have hdisj : Disjoint (Finset.Icc 1 m) ({m + 1} : Finset ℕ) :=
      Finset.disjoint_singleton_right.mpr (by simp)
    have hunion : Finset.Icc 1 m ∪ ({m + 1} : Finset ℕ) = Finset.Icc 1 (m + 1) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  rw [hsum, smul_add, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh, one_smul]

/-- Left-inverse property of the fractional sum and Riemann-Liouville fractional difference:
`δ^{-α} (_{RL}δ^α f)(n h) = f(n h)` for `h > 0` and `1 ≤ n`. -/
theorem fracSum_rlFracDiff {h : ℝ} (hh : 0 < h) (α : ℝ) (f : ℕ → F) {n : ℕ} (hn : 1 ≤ n) :
    fracSum h α (rlFracDiff h α f) n = f n := by
  have hrl : rlFracDiff h α f = backwardDiff h (fracSum h (1 - α) f) := rfl
  rw [hrl, fracSum_backwardDiff_of_zero α (fracSum_zero_time h (1 - α) f) hn]
  have hsemi : fracSum h α (fracSum h (1 - α) f) = fracSum h 1 f := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [fracSum_fracSum hh α (1 - α) f (Nat.one_le_iff_ne_zero.mpr hk0), add_sub_cancel]
  rw [hsemi, backwardDiff_fracSum_one hh.ne' f hn]

/-- Relation between Caputo and Riemann-Liouville fractional differences:
`(_{C}δ^α f)(n h) = (_{RL}δ^α (f - f 0))(n h)` for `h > 0` and `1 ≤ n`. -/
theorem caputoFracDiff_eq_rlFracDiff_sub {h : ℝ} (_hh : 0 < h) (α : ℝ) (f : ℕ → F)
    {n : ℕ} (hn : 1 ≤ n) :
    caputoFracDiff h α f n = rlFracDiff h α (fun k => f k - f 0) n := by
  have hbd : backwardDiff h f = backwardDiff h (fun k => f k - f 0) := by
    ext k
    simp [backwardDiff_def]
  have h0 : (fun k => f k - f 0) 0 = 0 := sub_self (f 0)
  rw [caputoFracDiff_def, hbd, fracSum_backwardDiff_of_zero (1 - α) h0 hn, rlFracDiff_def]

/-- Left-inverse property of the fractional sum and Caputo fractional difference:
`δ^{-α} (_{C}δ^α f)(n h) = f(n h) - f(0)` for `h > 0` and `1 ≤ n`. -/
theorem fracSum_caputoFracDiff {h : ℝ} (hh : 0 < h) (α : ℝ) (f : ℕ → F) {n : ℕ} (hn : 1 ≤ n) :
    fracSum h α (caputoFracDiff h α f) n = f n - f 0 := by
  have hcongr : fracSum h α (caputoFracDiff h α f) n =
      fracSum h α (rlFracDiff h α (fun k => f k - f 0)) n := by
    rw [fracSum_def, fracSum_def]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [caputoFracDiff_eq_rlFracDiff_sub hh α f (Finset.mem_Icc.mp hj).1]
  rw [hcongr, fracSum_rlFracDiff hh α (fun k => f k - f 0) hn]

/-- Composition of a fractional sum of order `β + 1` with the Riemann-Liouville fractional
difference of order `1 - α`: `δ^{-(β + 1)} (_{RL}δ^{1 - α} f)(n h) = δ^{-(β + α)} f(n h)`. -/
theorem fracSum_add_one_rlFracDiff_one_sub {h : ℝ} (hh : 0 < h) (α β : ℝ) (f : ℕ → F)
    {n : ℕ} (hn : 1 ≤ n) :
    fracSum h (β + 1) (rlFracDiff h (1 - α) f) n = fracSum h (β + α) f n := by
  have hrl : rlFracDiff h (1 - α) f = backwardDiff h (fracSum h α f) := by
    ext k
    rw [rlFracDiff_def, sub_sub_cancel]
  rw [hrl, fracSum_backwardDiff_of_zero (β + 1) (fracSum_zero_time h α f) hn]
  have hsemi : fracSum h (β + 1) (fracSum h α f) = fracSum h 1 (fracSum h (β + α) f) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 := Nat.one_le_iff_ne_zero.mpr hk0
      rw [fracSum_fracSum hh (β + 1) α f hk1, fracSum_fracSum hh 1 (β + α) f hk1]
      congr 1
      ring
  rw [hsemi, backwardDiff_fracSum_one hh.ne' (fracSum h (β + α) f) hn]

end FractionalOperators

end Papers.arxiv_2102_10105

end
