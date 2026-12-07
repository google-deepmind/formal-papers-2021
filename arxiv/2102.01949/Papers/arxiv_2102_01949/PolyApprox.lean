module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragos Ghioca, Alina Ostafe, Sina Saleh,
   and Igor E. Shparlinski, "On sparsity of representations of polynomials as linear
   combinations of exponential functions", arXiv:2102.01949v1, https://arxiv.org/abs/2102.01949
   (Journal of the London Mathematical Society, 2022, https://doi.org/10.1112/jlms.12554).
   Original paper copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sparsity of Polynomial Approximations by Exponential Sums

This module formalizes the polynomial-vs.-exponential approximation results from Ghioca, Ostafe,
Saleh, and Shparlinski, *On sparsity of representations of polynomials as linear combinations of
exponential functions* (`arXiv:2102.01949v1`):

1. **Counterexample with two bases**: a rapidly growing integer sequence `exampleExpSeq`, a real
   series `exampleAlpha`, and a complex number `exampleLambda` of modulus `2` such that every
   integer `n ≥ 2` is approximated to within `O(n / exampleExpSeq (n + 1))` by
   `(i / π) * (2 ^ k - exampleLambda ^ k)` for `k = 2 ^ exampleExpSeq n`, showing that the
   single-base sparsity bound cannot extend to two independent bases.
2. **Single-base sparsity bound**: for any non-constant polynomial `Q ∈ ℂ[X]`, any complex
   coefficients `c_1, ..., c_m`, any base `λ ∈ ℂ`, and any `B ∈ ℝ`, the number of `n ≤ N`
   satisfying `‖Q(n) - ∑ i, c_i * λ^{k_i}‖ ≤ B` for some `k_1, ..., k_m ∈ ℤ` is
   `O((log N) ^ m)` for all `N ≥ 2`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_01949`:

- **Two-base counterexample**:
  - `exampleExpSeq`, `exampleExpSeq_two`, `exampleExpSeq_succ_of_two_le`, `exampleExpSeq_mono`,
    `exampleExpSeq_strictMonoOn`, `self_le_exampleExpSeq`, `two_mul_sub_one_le_exampleExpSeq`,
    `exampleExpSeq_add_ge`.
  - `exampleAlpha`, `summable_exampleAlpha`, `exampleLambda`.
  - `example_transcendental_bound`, `exists_lambda_approx_all_nat`.
- **Single-base polynomial-exponential sparsity**:
  - `HasPolyExpApprox`, `polyExpApproxFinset`, `card_polyExpApproxFinset_le`.
  - `card_polyExpApproxFinset_pos_le`, `HasIntPolyExpEq`, `intPolyExpEqFinset`,
    `card_intPolyExpEq_le`.

## Source correspondence

- Example 2.1, equation (2.1), equation (2.2),
  equation (2.3), equation (2.4), equation (2.5), equation (2.6):
  `exampleExpSeq`, `exampleAlpha`, `exampleLambda`, `example_transcendental_bound`.
- Section 1.3 (equation (1.3) remark): `exists_lambda_approx_all_nat`.
- Theorem 1.1 (equation (1.2), Sections 2.2–2.3 including
  equation (2.7), equation (2.8), equation (2.13),
  equation (2.14)): `HasPolyExpApprox`, `polyExpApproxFinset`,
  `card_polyExpApproxFinset_le`, `card_polyExpApproxFinset_pos_le`, `card_intPolyExpEq_le`.

## Formalization Notes

- In Example 2.1, the sequence `b_j` is defined for `j ≥ 2`, while the subsequent
  sentence writes "let `n` be a positive integer" before forming `b_n`; we set `exampleExpSeq` to
  `0` for `j < 2` and state `example_transcendental_bound` for `2 ≤ n`.
- In Section 2.2, the case `λ = 0` is not mentioned separately alongside `|λ| = 1`, and in
  Section 2.3 the display before equation (2.14) contains a stray `c_0 +` term; the formal
  proof handles all `λ ∈ ℂ` (including `λ = 0` and `0 < |λ| < 1`), all `m : ℕ` (including
  `m = 0`), and all `B : ℝ` uniformly.
-/

public section

namespace Papers.arxiv_2102_01949

/-! ### Two-base counterexample -/

/-- Rapidly growing sequence `b_j` with `b_2 = 2` and `b_{j + 1} = 2 ^ b_j + b_j + 1` for `j ≥ 2`,
and `b_j = 0` for `j < 2`. -/
def exampleExpSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | j + 3 => 2 ^ exampleExpSeq (j + 2) + exampleExpSeq (j + 2) + 1

@[simp] theorem exampleExpSeq_zero : exampleExpSeq 0 = 0 := by rfl
@[simp] theorem exampleExpSeq_one : exampleExpSeq 1 = 0 := by rfl
@[simp] theorem exampleExpSeq_two : exampleExpSeq 2 = 2 := by rfl

/-- Recurrence relation `b_{j + 1} = 2 ^ b_j + b_j + 1` for all `j ≥ 2`. -/
theorem exampleExpSeq_succ_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    exampleExpSeq (j + 1) = 2 ^ exampleExpSeq j + exampleExpSeq j + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; rfl

/-- For `j ≥ 2`, the sequence `exampleExpSeq j` is at least `2`. -/
theorem two_le_exampleExpSeq {j : ℕ} (hj : 2 ≤ j) : 2 ≤ exampleExpSeq j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [exampleExpSeq_succ_of_two_le hk]
    have := Nat.one_le_two_pow (n := exampleExpSeq k); omega

/-- For `j ≥ 2`, `exampleExpSeq` strictly increases at every step. -/
theorem exampleExpSeq_lt_succ {j : ℕ} (hj : 2 ≤ j) : exampleExpSeq j < exampleExpSeq (j + 1) := by
  rw [exampleExpSeq_succ_of_two_le hj]
  have := Nat.one_le_two_pow (n := exampleExpSeq j); omega

/-- The sequence `exampleExpSeq` is monotone on `ℕ`. -/
theorem exampleExpSeq_mono : Monotone exampleExpSeq := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  match n with
  | 0 | 1 => simp
  | _ + 2 => exact (exampleExpSeq_lt_succ (by omega)).le

/-- The sequence `exampleExpSeq` is strictly increasing on `{j : ℕ | 2 ≤ j}`. -/
theorem exampleExpSeq_strictMonoOn : StrictMonoOn exampleExpSeq (Set.Ici 2) := by
  intro a ha b _ hab
  change 2 ≤ a at ha
  induction b, hab using Nat.le_induction with
  | base => exact exampleExpSeq_lt_succ ha
  | succ k hk ih => exact (ih (Set.mem_Ici.mpr (by omega))).trans (exampleExpSeq_lt_succ (by omega))

/-- Linear growth lower bound `j ≤ exampleExpSeq j` for all `j ≥ 2`. -/
theorem self_le_exampleExpSeq {j : ℕ} (hj : 2 ≤ j) : j ≤ exampleExpSeq j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [exampleExpSeq_succ_of_two_le hk]
    have := Nat.one_le_two_pow (n := exampleExpSeq k); omega

/-- Linear growth lower bound `2 * (j - 1) ≤ exampleExpSeq j` for all `j ≥ 2`. -/
theorem two_mul_sub_one_le_exampleExpSeq {j : ℕ} (hj : 2 ≤ j) :
    2 * (j - 1) ≤ exampleExpSeq j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [exampleExpSeq_succ_of_two_le hk]
    have := le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by omega) (two_le_exampleExpSeq hk))
    omega

/-- Additive step lower bound `exampleExpSeq j + 2 * k ≤ exampleExpSeq (j + k)` for `j ≥ 2`. -/
theorem exampleExpSeq_add_ge {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    exampleExpSeq j + 2 * k ≤ exampleExpSeq (j + k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, exampleExpSeq_succ_of_two_le (by omega)]
    have := le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by omega) (two_le_exampleExpSeq (j := j + m) (by omega)))
    omega

/-- Real parameter `α = ∑_{j = 2}^∞ (j - 1) / 2 ^ b_j` used to construct the two-base
counterexample. -/
noncomputable def exampleAlpha : ℝ :=
  ∑' j : ℕ, if 2 ≤ j then ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ exampleExpSeq j else 0

/-- Definitional unfolding of `exampleAlpha`. -/
theorem exampleAlpha_def :
    exampleAlpha =
      ∑' j : ℕ, if 2 ≤ j then ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ exampleExpSeq j else 0 := by rfl

/-- The defining series of `exampleAlpha` is summable. -/
theorem summable_exampleAlpha :
    Summable fun j : ℕ ↦ if 2 ≤ j then ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ exampleExpSeq j else 0 := by
  refine Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left 2)
  split_ifs with hj
  · have hnum : ((j - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j - 1) := by exact_mod_cast Nat.lt_two_pow_self.le
    have hpow : (2 : ℝ) ^ (2 * (j - 1)) ≤ (2 : ℝ) ^ exampleExpSeq j :=
      pow_le_pow_right₀ (by norm_num) (two_mul_sub_one_le_exampleExpSeq hj)
    have hdiv : ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ exampleExpSeq j ≤ 1 / (2 : ℝ) ^ (j - 1) :=
      (div_le_div₀ (by positivity) hnum (by positivity) hpow).trans_eq
        (by rw [two_mul, pow_add]; field_simp)
    refine hdiv.trans_eq ?_
    conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    simp only [one_div, inv_pow]; ring
  · positivity

/-- Complex base `λ = 2 * exp (2 * π * α * i)` of modulus `2` for the two-base counterexample. -/
noncomputable def exampleLambda : ℂ :=
  2 * Complex.exp (2 * Real.pi * exampleAlpha * Complex.I)

/-- Definitional unfolding of `exampleLambda`. -/
theorem exampleLambda_def :
    exampleLambda = 2 * Complex.exp (2 * Real.pi * exampleAlpha * Complex.I) := by rfl

private lemma sq_le_two_pow_of_four_le {u : ℕ} (hu : 4 ≤ u) : u ^ 2 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma two_mul_le_two_pow_of_three_le {u : ℕ} (hu : 3 ≤ u) : 2 * u ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k))
    calc 2 * (k + 1) = 2 * k + 2 := by ring
      _ ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_two]

private lemma complex_one_sub_exp_two_mul_I (x : ℝ) :
    1 - Complex.exp (2 * (x : ℂ) * Complex.I) =
      (-2 * Complex.I) * (Real.sin x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)) *
      Complex.exp ((x : ℂ) * Complex.I) = Complex.exp (2 * (x : ℂ) * Complex.I) - 1 := by
    rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add,
      show (x : ℂ) * Complex.I + (x : ℂ) * Complex.I = 2 * (x : ℂ) * Complex.I by ring,
      show -(x : ℂ) * Complex.I + (x : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  have h2 : (-2 * Complex.I) * ((Complex.exp (-(x : ℂ) * Complex.I) -
        Complex.exp ((x : ℂ) * Complex.I)) * Complex.I / 2) * Complex.exp ((x : ℂ) * Complex.I) =
      -((Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)) *
        Complex.exp ((x : ℂ) * Complex.I)) := by
    calc (-2 * Complex.I) * ((Complex.exp (-(x : ℂ) * Complex.I) -
            Complex.exp ((x : ℂ) * Complex.I)) * Complex.I / 2) *
            Complex.exp ((x : ℂ) * Complex.I)
        = -(Complex.I * Complex.I) * (Complex.exp (-(x : ℂ) * Complex.I) -
            Complex.exp ((x : ℂ) * Complex.I)) * Complex.exp ((x : ℂ) * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [h2, h1]; ring

private lemma norm_one_sub_exp_mul_I_le (θ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
  have h := complex_one_sub_exp_two_mul_I (θ / 2)
  rw [show (θ : ℂ) * Complex.I = 2 * (((θ / 2 : ℝ) : ℂ)) * Complex.I by push_cast; ring, h,
    norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc 2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |θ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma exampleLambda_pow_eq_exp_tail (n : ℕ) :
    let f : ℕ → ℝ := fun j ↦
      if 2 ≤ j then ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ exampleExpSeq j else 0
    let t : ℝ := (2 : ℝ) ^ exampleExpSeq n * ∑' k : ℕ, f (k + (n + 1))
    exampleLambda ^ (2 ^ exampleExpSeq n) =
      (2 : ℂ) ^ (2 ^ exampleExpSeq n) * Complex.exp (2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) := by
  intro f t
  set M : ℕ := ∑ j ∈ Finset.range (n + 1),
    if 2 ≤ j then (j - 1) * 2 ^ (exampleExpSeq n - exampleExpSeq j) else 0
  have hM : (∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ exampleExpSeq n * f j) = (M : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle := exampleExpSeq_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    dsimp only [f]
    split_ifs with hj2
    · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) ^ exampleExpSeq n =
          (2 : ℝ) ^ (exampleExpSeq n - exampleExpSeq j) * (2 : ℝ) ^ exampleExpSeq j by
            rw [← pow_add, Nat.sub_add_cancel hle]]
      field_simp
    · simp
  have hc' : (2 : ℂ) ^ exampleExpSeq n * (exampleAlpha : ℂ) = (M : ℂ) + (t : ℂ) := by
    have halpha : (2 : ℝ) ^ exampleExpSeq n * exampleAlpha = (M : ℝ) + t := by
      rw [exampleAlpha_def, ← summable_exampleAlpha.sum_add_tsum_nat_add (n + 1), mul_add,
        Finset.mul_sum, hM]
    exact_mod_cast halpha
  rw [exampleLambda_def, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  rw [show ((2 ^ exampleExpSeq n : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * (exampleAlpha : ℂ) * Complex.I) =
      (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I by
        calc _ = 2 * (Real.pi : ℂ) * ((2 : ℂ) ^ exampleExpSeq n * (exampleAlpha : ℂ)) * Complex.I :=
              by push_cast; ring
          _ = 2 * (Real.pi : ℂ) * ((M : ℂ) + (t : ℂ)) * Complex.I := by rw [hc']
          _ = _ := by ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private lemma exampleTail_remainder_bounds {n : ℕ} (hn : 2 ≤ n) :
    let f : ℕ → ℝ := fun j ↦
      if 2 ≤ j then ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ exampleExpSeq j else 0
    let t : ℝ := (2 : ℝ) ^ exampleExpSeq n * ∑' k : ℕ, f (k + (n + 1))
    let r : ℝ := t - (n : ℝ) / (2 : ℝ) ^ (2 ^ exampleExpSeq n + 1)
    0 ≤ r ∧ r ≤ 1 / (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)) := by
  intro f t r
  have hsum1 : Summable fun k : ℕ ↦ f (k + (n + 1)) :=
    (summable_nat_add_iff (n + 1)).mpr summable_exampleAlpha
  have hsplit := hsum1.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, zero_add] at hsplit
  have hf0 : (2 : ℝ) ^ exampleExpSeq n * f (n + 1) =
      (n : ℝ) / (2 : ℝ) ^ (2 ^ exampleExpSeq n + 1) := by
    dsimp only [f]
    rw [ite_eq_left (by omega : 2 ≤ n + 1), Nat.add_sub_cancel, exampleExpSeq_succ_of_two_le hn,
      show (2 : ℝ) ^ (2 ^ exampleExpSeq n + exampleExpSeq n + 1) =
        (2 : ℝ) ^ exampleExpSeq n * (2 : ℝ) ^ (2 ^ exampleExpSeq n + 1) by
          rw [← pow_add]; congr 1; omega]
    field_simp
  have hr_eq : r = ∑' k : ℕ, (2 : ℝ) ^ exampleExpSeq n * f (k + 1 + (n + 1)) := by
    dsimp only [r, t]; rw [← hsplit, mul_add, hf0, add_sub_cancel_left, tsum_mul_left]
  refine ⟨by rw [hr_eq]; exact tsum_nonneg fun k ↦ by dsimp only [f]; split_ifs <;> positivity, ?_⟩
  rw [hr_eq]
  have hgeom : Summable fun k : ℕ ↦
      (1 / (4 * (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)))) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ k : ℕ, (2 : ℝ) ^ exampleExpSeq n * f (k + 1 + (n + 1)) ≤
      (1 / (4 * (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)))) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [f]
    rw [ite_eq_left (by omega : 2 ≤ k + 1 + (n + 1)),
      show k + 1 + (n + 1) - 1 = n + 1 + k by omega,
      show k + 1 + (n + 1) = (n + 2) + k by omega]
    have hpow_le : (2 : ℝ) ^ (exampleExpSeq n +
          (2 ^ exampleExpSeq (n + 1) + 2 ^ exampleExpSeq n + 2 + 2 * k)) ≤
        (2 : ℝ) ^ exampleExpSeq ((n + 2) + k) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      have := exampleExpSeq_add_ge (j := n + 2) (by omega) k
      have : exampleExpSeq (n + 2) = 2 ^ exampleExpSeq (n + 1) + exampleExpSeq (n + 1) + 1 :=
        exampleExpSeq_succ_of_two_le (j := n + 1) (by omega)
      have := exampleExpSeq_succ_of_two_le hn; omega
    have hnum : ((n + 1 + k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 ^ exampleExpSeq n) * (2 : ℝ) ^ k := by
      have h1 : n + 1 ≤ 2 ^ (2 ^ exampleExpSeq n) := by
        have := Nat.lt_two_pow_self (n := n)
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (self_le_exampleExpSeq hn)
        have := Nat.lt_two_pow_self (n := 2 ^ exampleExpSeq n); omega
      exact_mod_cast (by nlinarith : n + 1 + k ≤ (n + 1) * (k + 1)).trans
        (Nat.mul_le_mul h1 Nat.lt_two_pow_self)
    calc (2 : ℝ) ^ exampleExpSeq n *
          (((n + 1 + k : ℕ) : ℝ) / (2 : ℝ) ^ exampleExpSeq ((n + 2) + k))
        ≤ (2 : ℝ) ^ exampleExpSeq n * (((2 : ℝ) ^ (2 ^ exampleExpSeq n) * (2 : ℝ) ^ k) /
            (2 : ℝ) ^ (exampleExpSeq n +
              (2 ^ exampleExpSeq (n + 1) + 2 ^ exampleExpSeq n + 2 + 2 * k))) := by gcongr
      _ = (1 / (4 * (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)))) * (1 / 2 : ℝ) ^ k := by
            have hsp : (2 : ℝ) ^ (exampleExpSeq n +
                  (2 ^ exampleExpSeq (n + 1) + 2 ^ exampleExpSeq n + 2 + 2 * k)) =
                (2 : ℝ) ^ exampleExpSeq n * (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)) *
                  (2 : ℝ) ^ (2 ^ exampleExpSeq n) * 4 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_add,
                ← pow_add, ← pow_add]; congr 1; omega
            rw [hsp, div_pow, one_pow]; field_simp
  calc (∑' k : ℕ, (2 : ℝ) ^ exampleExpSeq n * f (k + 1 + (n + 1)))
      ≤ ∑' k : ℕ, (1 / (4 * (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)))) * (1 / 2 : ℝ) ^ k :=
        (((summable_nat_add_iff 1).mpr hsum1).mul_left _).tsum_le_tsum hle hgeom
    _ = (1 / (4 * (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)))) * 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ ≤ 1 / (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)) := by positivity
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hpos]
        linarith

private lemma exampleExpSeq_mul_bounds {n : ℕ} (hn : 2 ≤ n) :
    7 ≤ exampleExpSeq (n + 1) ∧
    n * exampleExpSeq (n + 1) ≤ 2 ^ (2 ^ exampleExpSeq n + 1) ∧
    exampleExpSeq (n + 1) * 2 ^ (2 ^ exampleExpSeq n + 1) ≤ 2 ^ (2 ^ exampleExpSeq (n + 1)) := by
  have hb1_ge : 7 ≤ exampleExpSeq (n + 1) := by
    have h3 : exampleExpSeq 3 = 7 := by
      rw [exampleExpSeq_succ_of_two_le (le_refl 2), exampleExpSeq_two]; norm_num
    rw [← h3]; exact exampleExpSeq_mono (by omega)
  refine ⟨hb1_ge, ?_, ?_⟩
  · have hu_ge := le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by omega) (two_le_exampleExpSeq hn))
    have h2 : exampleExpSeq (n + 1) ≤ 2 * 2 ^ exampleExpSeq n := by
      rw [exampleExpSeq_succ_of_two_le hn]
      have := Nat.lt_two_pow_self (n := exampleExpSeq n); omega
    calc n * exampleExpSeq (n + 1) ≤ 2 ^ exampleExpSeq n * (2 * 2 ^ exampleExpSeq n) :=
          Nat.mul_le_mul ((self_le_exampleExpSeq hn).trans Nat.lt_two_pow_self.le) h2
      _ = 2 * (2 ^ exampleExpSeq n) ^ 2 := by ring
      _ ≤ 2 * 2 ^ (2 ^ exampleExpSeq n) := Nat.mul_le_mul_left 2 (sq_le_two_pow_of_four_le hu_ge)
      _ = 2 ^ (2 ^ exampleExpSeq n + 1) := by rw [pow_succ, mul_comm]
  · have hlt : 2 ^ exampleExpSeq n + 1 ≤ exampleExpSeq (n + 1) := by
      rw [exampleExpSeq_succ_of_two_le hn]; omega
    have h2 : exampleExpSeq (n + 1) + (2 ^ exampleExpSeq n + 1) ≤ 2 ^ exampleExpSeq (n + 1) := by
      have := two_mul_le_two_pow_of_three_le (u := exampleExpSeq (n + 1)) (by omega); omega
    calc exampleExpSeq (n + 1) * 2 ^ (2 ^ exampleExpSeq n + 1)
        ≤ 2 ^ exampleExpSeq (n + 1) * 2 ^ (2 ^ exampleExpSeq n + 1) :=
          Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (exampleExpSeq (n + 1) + (2 ^ exampleExpSeq n + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 ^ exampleExpSeq (n + 1)) := Nat.pow_le_pow_right (by omega) h2

/-- Quantitative two-base approximation bound: for every `n ≥ 2`, the integer `n` is within
`O(n / exampleExpSeq (n + 1))` of `(i / π) * (2 ^ k - exampleLambda ^ k)` at
`k = 2 ^ exampleExpSeq n`. -/
theorem example_transcendental_bound :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      ‖(n : ℂ) - (Complex.I / (Real.pi : ℂ)) *
        ((2 : ℂ) ^ (2 ^ exampleExpSeq n) - exampleLambda ^ (2 ^ exampleExpSeq n))‖ ≤
        C * (n : ℝ) / (exampleExpSeq (n + 1) : ℝ) := by
  refine ⟨1 + 8 * Real.pi, by positivity, fun n hn ↦ ?_⟩
  let f : ℕ → ℝ := fun j ↦
    if 2 ≤ j then ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ exampleExpSeq j else 0
  let t : ℝ := (2 : ℝ) ^ exampleExpSeq n * ∑' k : ℕ, f (k + (n + 1))
  let M : ℝ := (2 : ℝ) ^ (2 ^ exampleExpSeq n + 1)
  let r : ℝ := t - (n : ℝ) / M
  have hM_pos : 0 < M := by positivity
  have ⟨hb1_ge, hnat1, hnat2⟩ := exampleExpSeq_mul_bounds hn
  have hb1_pos : (0 : ℝ) < (exampleExpSeq (n + 1) : ℝ) := by positivity
  have ⟨hr_nonneg, hr_le⟩ := exampleTail_remainder_bounds hn
  have hn_div_M : (n : ℝ) / M ≤ 1 / (exampleExpSeq (n + 1) : ℝ) := by
    rw [div_le_div_iff₀ hM_pos hb1_pos, one_mul]; dsimp only [M]; exact_mod_cast hnat1
  have hMr_le : M * r ≤ 1 / (exampleExpSeq (n + 1) : ℝ) := by
    have hreal : (exampleExpSeq (n + 1) : ℝ) * M ≤ (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)) := by
      dsimp only [M]; exact_mod_cast hnat2
    calc M * r ≤ M * (1 / (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1))) := by gcongr
      _ = M / (2 : ℝ) ^ (2 ^ exampleExpSeq (n + 1)) := by ring
      _ ≤ 1 / (exampleExpSeq (n + 1) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hb1_pos, one_mul, mul_comm]; exact hreal
  have hM_ge_one : (1 : ℝ) ≤ M := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ht_eq : t = (n : ℝ) / M + r := by dsimp only [r]; ring
  have ht_nonneg : 0 ≤ t := by rw [ht_eq]; positivity
  have ht_le : t ≤ 2 / (exampleExpSeq (n + 1) : ℝ) := by
    have : r ≤ 1 / (exampleExpSeq (n + 1) : ℝ) := by nlinarith
    exact (ht_eq ▸ add_le_add hn_div_M this).trans_eq (by ring)
  have hMt_eq : M * t = (n : ℝ) + M * r := by rw [ht_eq, mul_add, mul_div_cancel₀ _ hM_pos.ne']
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hMt_le : M * t ≤ 2 * (n : ℝ) := by
    have := hMr_le.trans
      ((div_le_one hb1_pos).mpr (by exact_mod_cast (by omega : 1 ≤ exampleExpSeq (n + 1))))
    linarith
  set A : ℝ := M * Real.sin (Real.pi * t) / Real.pi
  have hmain_eq :
      (Complex.I / (Real.pi : ℂ)) *
          ((2 : ℂ) ^ (2 ^ exampleExpSeq n) - exampleLambda ^ (2 ^ exampleExpSeq n)) =
        (A : ℂ) * Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    rw [exampleLambda_pow_eq_exp_tail n,
      show (2 : ℂ) * (Real.pi : ℂ) * (t : ℂ) * Complex.I =
        2 * ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (Complex.I / (Real.pi : ℂ)) * ((2 : ℂ) ^ (2 ^ exampleExpSeq n) -
          (2 : ℂ) ^ (2 ^ exampleExpSeq n) *
            Complex.exp (2 * ((Real.pi * t : ℝ) : ℂ) * Complex.I)) =
        (2 : ℂ) ^ (2 ^ exampleExpSeq n) * ((Complex.I / (Real.pi : ℂ)) *
          (1 - Complex.exp (2 * ((Real.pi * t : ℝ) : ℂ) * Complex.I))) by ring,
      complex_one_sub_exp_two_mul_I (Real.pi * t)]
    have hI : Complex.I * (-2 * Complex.I) = 2 := by
      calc Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; norm_num
    have hM_cast : ((M : ℝ) : ℂ) = 2 * (2 : ℂ) ^ (2 ^ exampleExpSeq n) := by
      dsimp only [M]; push_cast; rw [pow_succ, mul_comm]
    dsimp only [A]; push_cast; rw [hM_cast]
    calc _ = (2 : ℂ) ^ (2 ^ exampleExpSeq n) * (Complex.I * (-2 * Complex.I)) *
            Complex.sin ((Real.pi : ℂ) * (t : ℂ)) / (Real.pi : ℂ) *
            Complex.exp ((Real.pi : ℂ) * (t : ℂ) * Complex.I) := by ring
      _ = _ := by rw [hI]; ring
  rw [hmain_eq]
  have htri :
      ‖(n : ℂ) - (A : ℂ) * Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)‖ ≤
        |(n : ℝ) - A| + |A| * ‖1 - Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)‖ := by
    rw [show (n : ℂ) - (A : ℂ) * Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) =
      (((n : ℝ) - A : ℝ) : ℂ) + (A : ℂ) * (1 - Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I))
      by push_cast; ring]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hpi_t_nn : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht_nonneg
  have hterm1 : |(n : ℝ) - A| ≤ M * r + Real.pi * (M * t) * t := by
    have hsin_err : |Real.pi * t - Real.sin (Real.pi * t)| ≤ (Real.pi * t) ^ 2 := by
      have ht27 : t ≤ 2 / 7 := ht_le.trans (by gcongr; exact_mod_cast hb1_ge)
      have hle6 : Real.pi * t ≤ 6 := by nlinarith [Real.pi_lt_four]
      calc |Real.pi * t - Real.sin (Real.pi * t)| ≤ |Real.pi * t| ^ 3 / 6 :=
            Real.abs_sub_sin_le (Real.pi * t)
        _ = (Real.pi * t) ^ 2 * (Real.pi * t / 6) := by rw [abs_of_nonneg hpi_t_nn]; ring
        _ ≤ (Real.pi * t) ^ 2 * 1 := by gcongr; linarith
        _ = (Real.pi * t) ^ 2 := mul_one _
    rw [show (n : ℝ) - A = -(M * r) + M / Real.pi * (Real.pi * t - Real.sin (Real.pi * t)) by
      have hn_eq : (n : ℝ) = M * t - M * r := by linarith [hMt_eq]
      dsimp only [A]; rw [hn_eq]; field_simp [Real.pi_ne_zero]; ring]
    calc |-(M * r) + M / Real.pi * (Real.pi * t - Real.sin (Real.pi * t))|
        ≤ |-(M * r)| + |M / Real.pi * (Real.pi * t - Real.sin (Real.pi * t))| := abs_add_le _ _
      _ = M * r + M / Real.pi * |Real.pi * t - Real.sin (Real.pi * t)| := by
          rw [abs_neg, abs_of_nonneg (mul_nonneg hM_pos.le hr_nonneg), abs_mul,
            abs_of_pos (div_pos hM_pos Real.pi_pos)]
      _ ≤ M * r + M / Real.pi * (Real.pi * t) ^ 2 := by gcongr
      _ = M * r + Real.pi * (M * t) * t := by field_simp [Real.pi_ne_zero]
  have hterm2 : |A| * ‖1 - Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.pi * (M * t) * t := by
    have hA_le : |A| ≤ M * t := by
      dsimp only [A]
      rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_pos Real.pi_pos]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hM_pos.le) Real.pi_pos.le).trans_eq
        (by rw [abs_of_nonneg hpi_t_nn]; field_simp [Real.pi_ne_zero])
    exact (mul_le_mul hA_le ((norm_one_sub_exp_mul_I_le (Real.pi * t)).trans_eq
      (abs_of_nonneg hpi_t_nn)) (norm_nonneg _) (mul_nonneg hM_pos.le ht_nonneg)).trans_eq (by ring)
  have hquad : Real.pi * (M * t) * t ≤ 4 * Real.pi * (n : ℝ) / (exampleExpSeq (n + 1) : ℝ) :=
    (show Real.pi * (M * t) * t ≤ Real.pi * (2 * (n : ℝ)) * (2 / (exampleExpSeq (n + 1) : ℝ)) by
      gcongr).trans_eq (by ring)
  calc ‖(n : ℂ) - (A : ℂ) * Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)‖
      ≤ |(n : ℝ) - A| + |A| * ‖1 - Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)‖ := htri
    _ ≤ (1 + 8 * Real.pi * (n : ℝ)) / (exampleExpSeq (n + 1) : ℝ) :=
        (by linarith : |(n : ℝ) - A| +
            |A| * ‖1 - Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)‖ ≤
          1 / (exampleExpSeq (n + 1) : ℝ) +
            (4 * Real.pi * (n : ℝ) / (exampleExpSeq (n + 1) : ℝ) +
              4 * Real.pi * (n : ℝ) / (exampleExpSeq (n + 1) : ℝ))).trans_eq (by ring)
    _ ≤ (1 + 8 * Real.pi) * (n : ℝ) / (exampleExpSeq (n + 1) : ℝ) := by gcongr; linarith

/-- There exists `λ ∈ ℂ` such that for every `ε > 0` and every sufficiently large natural number
`n`, some positive integer exponent `k` satisfies `‖n - (i / π) * (2 ^ k - λ ^ k)‖ ≤ ε`. -/
theorem exists_lambda_approx_all_nat :
    ∃ lam : ℂ, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k : ℕ, 0 < k ∧
        ‖(n : ℂ) - (Complex.I / (Real.pi : ℂ)) * ((2 : ℂ) ^ k - lam ^ k)‖ ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := example_transcendental_bound
  refine ⟨exampleLambda, fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / ε)
  refine Filter.eventually_atTop.mpr ⟨max 4 N₁, fun n hn ↦ ⟨2 ^ exampleExpSeq n, by positivity, ?_⟩⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hsq : (n : ℝ) ^ 2 ≤ (exampleExpSeq (n + 1) : ℝ) := by
    have : n ^ 2 ≤ exampleExpSeq (n + 1) := by
      calc n ^ 2 ≤ 2 ^ n := sq_le_two_pow_of_four_le hn4
        _ ≤ 2 ^ exampleExpSeq n :=
            Nat.pow_le_pow_right (by omega) (self_le_exampleExpSeq (by omega))
        _ ≤ exampleExpSeq (n + 1) := by rw [exampleExpSeq_succ_of_two_le (by omega)]; omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hCn : C / (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hn_pos]
    have hlt : C / ε < (n : ℝ) := hN₁.trans_le (by exact_mod_cast le_trans (le_max_right _ _) hn)
    exact ((div_lt_iff₀ hε).mp hlt).le.trans (by rw [mul_comm])
  calc ‖(n : ℂ) - (Complex.I / (Real.pi : ℂ)) *
          ((2 : ℂ) ^ (2 ^ exampleExpSeq n) - exampleLambda ^ (2 ^ exampleExpSeq n))‖
      ≤ C * (n : ℝ) / (exampleExpSeq (n + 1) : ℝ) := hbound n (by omega)
    _ ≤ C * (n : ℝ) / (n : ℝ) ^ 2 := by gcongr
    _ = C / (n : ℝ) := by field_simp [hn_pos.ne']
    _ ≤ ε := hCn

/-! ### Single-base polynomial-exponential sparsity -/

/-- `HasPolyExpApprox Q c lam B n` states that there exist integer exponents `k : Fin m → ℤ`
approximating `Q(n)` by `∑ i, c i * lam ^ (k i)` within distance `B`. -/
def HasPolyExpApprox {m : ℕ} (Q : Polynomial ℂ) (c : Fin m → ℂ) (lam : ℂ) (B : ℝ) (n : ℕ) :
    Prop :=
  ∃ k : Fin m → ℤ, ‖Q.eval (n : ℂ) - ∑ i : Fin m, c i * lam ^ (k i)‖ ≤ B

/-- Definitional unfolding of `HasPolyExpApprox`. -/
theorem hasPolyExpApprox_def {m : ℕ} (Q : Polynomial ℂ) (c : Fin m → ℂ) (lam : ℂ) (B : ℝ)
    (n : ℕ) :
    HasPolyExpApprox Q c lam B n ↔
      ∃ k : Fin m → ℤ, ‖Q.eval (n : ℂ) - ∑ i : Fin m, c i * lam ^ (k i)‖ ≤ B := by rfl

@[simp, grind =]
theorem hasPolyExpApprox_iff {m : ℕ} (Q : Polynomial ℂ) (c : Fin m → ℂ) (lam : ℂ) (B : ℝ)
    (n : ℕ) :
    HasPolyExpApprox Q c lam B n ↔
      ∃ k : Fin m → ℤ, ‖Q.eval (n : ℂ) - ∑ i : Fin m, c i * lam ^ (k i)‖ ≤ B := by rfl

/-- The finite set of natural numbers `n ≤ N` satisfying `HasPolyExpApprox Q c lam B n`. -/
noncomputable def polyExpApproxFinset {m : ℕ} (Q : Polynomial ℂ) (c : Fin m → ℂ) (lam : ℂ)
    (B : ℝ) (N : ℕ) : Finset ℕ := by
  classical exact (Finset.range (N + 1)).filter (HasPolyExpApprox Q c lam B)

/-- Definitional unfolding of `polyExpApproxFinset`. -/
theorem polyExpApproxFinset_def {m : ℕ} (Q : Polynomial ℂ) (c : Fin m → ℂ) (lam : ℂ) (B : ℝ)
    (N : ℕ) :
    polyExpApproxFinset Q c lam B N =
      (by classical exact (Finset.range (N + 1)).filter (HasPolyExpApprox Q c lam B)) := by rfl

@[simp, grind =]
theorem mem_polyExpApproxFinset_iff {m : ℕ} (Q : Polynomial ℂ) (c : Fin m → ℂ) (lam : ℂ)
    (B : ℝ) (N n : ℕ) :
    n ∈ polyExpApproxFinset Q c lam B N ↔ n ≤ N ∧ HasPolyExpApprox Q c lam B n := by
  classical simp [polyExpApproxFinset]

private lemma exists_pos_const_of_bdd {m : ℕ} (K : ℝ) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N → K ≤ C * (Real.log N) ^ m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max 1 (K / (Real.log 2) ^ m), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N hN ↦ ?_⟩
  have hle : (Real.log 2) ^ m ≤ (Real.log N) ^ m :=
    pow_le_pow_left₀ hlog2.le (Real.log_le_log (by norm_num) (by exact_mod_cast hN)) m
  calc K = (K / (Real.log 2) ^ m) * (Real.log 2) ^ m :=
        (div_mul_cancel₀ K (pow_pos hlog2 m).ne').symm
    _ ≤ max 1 (K / (Real.log 2) ^ m) * (Real.log 2) ^ m :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlog2.le m)
    _ ≤ max 1 (K / (Real.log 2) ^ m) * (Real.log N) ^ m :=
        mul_le_mul_of_nonneg_left hle (le_trans zero_le_one (le_max_left _ _))

private lemma exists_poly_norm_le_mul_pow (Q : Polynomial ℂ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ‖Q.eval (n : ℂ)‖ ≤ C * (n : ℝ) ^ Q.natDegree := by
  refine ⟨(∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖) + 1, by positivity, fun n hn ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc ‖∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * (n : ℂ) ^ j‖
      ≤ ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ Q.natDegree :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hn1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (norm_nonneg _))
    _ = (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖) * (n : ℝ) ^ Q.natDegree :=
        (Finset.sum_mul ..).symm
    _ ≤ ((∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖) + 1) * (n : ℝ) ^ Q.natDegree := by
        gcongr; linarith

private lemma exists_poly_norm_gt {Q : Polynomial ℂ} (hQ : 0 < Q.natDegree) (M : ℝ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → M < ‖Q.eval (n : ℂ)‖ :=
  Filter.eventually_atTop.mp
    ((Q.tendsto_norm_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp hQ)
      (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop M)

private lemma exists_poly_spacing {Q : Polynomial ℂ} (hQ : 0 < Q.natDegree) (B : ℝ) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n₁ n₂ : ℕ, N₀ ≤ n₁ → N₀ ≤ n₂ →
      2 * B < ‖Q.eval ((n₁ + n₂ : ℕ) : ℂ) - Q.eval (n₁ : ℂ)‖ := by
  have hlead_pos : 0 < ‖Q.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hQ)
  set d := Q.natDegree
  set S : ℝ := (∑ j ∈ Finset.range d, ‖Q.coeff j‖) * (d : ℝ)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((S + 1) / ‖Q.leadingCoeff‖)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (2 * max B 0) (2 * max B 0 / ‖Q.leadingCoeff‖))
  refine ⟨max 1 (max N₁ N₂), lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    fun n₁ n₂ hn₁ hn₂ ↦ ?_⟩
  have hge1 : (1 : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by
    exact_mod_cast (by have := le_trans (le_max_left _ _) hn₁; omega : 1 ≤ n₁ + n₂)
  have hdiff_eq : Q.eval ((n₁ + n₂ : ℕ) : ℂ) - Q.eval (n₁ : ℂ) =
      (∑ j ∈ Finset.range d, Q.coeff j * (((n₁ + n₂ : ℕ) : ℂ) ^ j - (n₁ : ℂ) ^ j)) +
        Q.leadingCoeff * (((n₁ + n₂ : ℕ) : ℂ) ^ d - (n₁ : ℂ) ^ d) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
      Finset.sum_range_succ, Polynomial.coeff_natDegree]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  have hN₂n₂ : (N₂ : ℝ) ≤ (n₂ : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn₂)
  by_cases hd1 : d = 1
  · rw [hdiff_eq, hd1]
    simp only [Finset.sum_range_one, pow_zero, sub_self, mul_zero, zero_add, pow_one]
    rw [show ((n₁ + n₂ : ℕ) : ℂ) - (n₁ : ℂ) = (n₂ : ℂ) by push_cast; ring, norm_mul,
      Complex.norm_natCast]
    have hmul := (div_lt_iff₀ hlead_pos).mp
      ((le_max_right _ _).trans_lt (hN₂.trans_le hN₂n₂))
    linarith [le_max_left B 0]
  · have hreal_diff : ∀ j : ℕ, ‖(((n₁ + n₂ : ℕ) : ℂ) ^ j - (n₁ : ℂ) ^ j)‖ =
        (n₂ : ℝ) * ∑ i ∈ Finset.range j, ((n₁ + n₂ : ℕ) : ℝ) ^ i * (n₁ : ℝ) ^ (j - 1 - i) :=
      fun j ↦ by
        rw [show (((n₁ + n₂ : ℕ) : ℂ) ^ j - (n₁ : ℂ) ^ j) =
            ((((n₁ + n₂ : ℕ) : ℝ) ^ j - (n₁ : ℝ) ^ j : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right n₁ n₂) _))]
        have h := geom_sum₂_mul ((n₁ + n₂ : ℕ) : ℝ) (n₁ : ℝ) j
        rw [show ((n₁ + n₂ : ℕ) : ℝ) - (n₁ : ℝ) = (n₂ : ℝ) by push_cast; ring, mul_comm] at h
        exact h.symm
    have hlead_norm : ‖Q.leadingCoeff‖ * ((n₂ : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 1)) ≤
        ‖Q.leadingCoeff * (((n₁ + n₂ : ℕ) : ℂ) ^ d - (n₁ : ℂ) ^ d)‖ := by
      rw [norm_mul, hreal_diff d]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        (norm_nonneg _)
      have hsingle := Finset.single_le_sum
        (f := fun i ↦ ((n₁ + n₂ : ℕ) : ℝ) ^ i * (n₁ : ℝ) ^ (d - 1 - i))
        (fun i _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) _) _)
          (pow_nonneg (Nat.cast_nonneg (α := ℝ) _) _))
        (Finset.mem_range.mpr (by omega : d - 1 < d))
      simpa using hsingle
    have htail_norm :
        ‖∑ j ∈ Finset.range d, Q.coeff j * (((n₁ + n₂ : ℕ) : ℂ) ^ j - (n₁ : ℂ) ^ j)‖ ≤
          S * (n₂ : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range d, ‖Q.coeff j * (((n₁ + n₂ : ℕ) : ℂ) ^ j - (n₁ : ℂ) ^ j)‖
          ≤ ∑ j ∈ Finset.range d,
              ‖Q.coeff j‖ * ((n₂ : ℝ) * (d : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj' : j < d := Finset.mem_range.mp hj
            rw [norm_mul, hreal_diff j]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rcases eq_or_ne j 0 with rfl | hj0
            · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]; positivity
            · have hsum : ∑ i ∈ Finset.range j,
                  ((n₁ + n₂ : ℕ) : ℝ) ^ i * (n₁ : ℝ) ^ (j - 1 - i) ≤
                    (d : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) := by
                calc _ ≤ ∑ _i ∈ Finset.range j, ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) :=
                      Finset.sum_le_sum fun i hi ↦ by
                        have hi' : i < j := Finset.mem_range.mp hi
                        have hle1 : (n₁ : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by
                          exact_mod_cast Nat.le_add_right n₁ n₂
                        calc _ ≤ ((n₁ + n₂ : ℕ) : ℝ) ^ i * ((n₁ + n₂ : ℕ) : ℝ) ^ (j - 1 - i) := by
                              gcongr
                          _ = ((n₁ + n₂ : ℕ) : ℝ) ^ (j - 1) := by rw [← pow_add]; congr 1; omega
                          _ ≤ ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) := pow_le_pow_right₀ hge1 (by omega)
                  _ = (j : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) := by simp
                  _ ≤ (d : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) := by gcongr
              exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans_eq (by ring)
        _ = S * (n₂ : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) := by
            rw [← Finset.sum_mul]; dsimp only [S]; ring
    have hn₂_big : 2 * B < (n₂ : ℝ) := by
      linarith [(le_max_left _ _).trans_lt (hN₂.trans_le hN₂n₂), le_max_left B 0]
    have hcoeff_big : 1 ≤ ‖Q.leadingCoeff‖ * ((n₁ + n₂ : ℕ) : ℝ) - S := by
      have hN₁n : (N₁ : ℝ) ≤ (n₁ : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn₁)
      have h2 := (div_lt_iff₀ hlead_pos).mp (hN₁.trans_le hN₁n)
      have h3 : (n₁ : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n₁ n₂
      nlinarith
    rw [hdiff_eq]
    have hrev := norm_sub_norm_le (Q.leadingCoeff * (((n₁ + n₂ : ℕ) : ℂ) ^ d - (n₁ : ℂ) ^ d))
      (-(∑ j ∈ Finset.range d, Q.coeff j * (((n₁ + n₂ : ℕ) : ℂ) ^ j - (n₁ : ℂ) ^ j)))
    simp only [sub_neg_eq_add, norm_neg] at hrev
    have hge_prod : 1 ≤ ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) *
        (‖Q.leadingCoeff‖ * ((n₁ + n₂ : ℕ) : ℝ) - S) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hge1) hcoeff_big
    have hfact : ‖Q.leadingCoeff‖ * ((n₂ : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 1)) -
          S * (n₂ : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) =
        (n₂ : ℝ) * (((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) *
          (‖Q.leadingCoeff‖ * ((n₁ + n₂ : ℕ) : ℝ) - S)) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
    have hprod : (n₂ : ℝ) ≤ (n₂ : ℝ) * (((n₁ + n₂ : ℕ) : ℝ) ^ (d - 2) *
        (‖Q.leadingCoeff‖ * ((n₁ + n₂ : ℕ) : ℝ) - S)) := by nlinarith [Nat.cast_nonneg (α := ℝ) n₂]
    rw [add_comm]; linarith

private lemma card_poly_ball_le (Q : Polynomial ℂ) (B : ℝ) (N₀ : ℕ)
    (hspacing : ∀ n₁ n₂ : ℕ, N₀ ≤ n₁ → N₀ ≤ n₂ →
      2 * B < ‖Q.eval ((n₁ + n₂ : ℕ) : ℂ) - Q.eval (n₁ : ℂ)‖)
    (z : ℂ) (S : Finset ℕ) (hS : ∀ n ∈ S, N₀ ≤ n ∧ ‖Q.eval (n : ℂ) - z‖ ≤ B) :
    S.card ≤ N₀ := by
  by_cases hne : S.Nonempty
  · set m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ Finset.Ico m (m + N₀) := fun n hn ↦ by
      have hmn : m ≤ n := Finset.min'_le S n hn
      refine Finset.mem_Ico.mpr ⟨hmn, ?_⟩
      by_contra hlt; push Not at hlt
      have hgt := hspacing m (n - m) (hS m hm_mem).1 (by omega)
      rw [Nat.add_sub_of_le hmn] at hgt
      have hle : ‖Q.eval (n : ℂ) - Q.eval (m : ℂ)‖ ≤ 2 * B := by
        rw [show Q.eval (n : ℂ) - Q.eval (m : ℂ) =
          (Q.eval (n : ℂ) - z) - (Q.eval (m : ℂ) - z) by ring]
        linarith [norm_sub_le (Q.eval (n : ℂ) - z) (Q.eval (m : ℂ) - z),
          (hS n hn).2, (hS m hm_mem).2]
      linarith
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private noncomputable def polyExpNatFinset {m : ℕ} (Q : Polynomial ℂ) (c : Fin m → ℂ) (lam : ℂ)
    (B : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter fun n ↦
    ∃ k : Fin m → ℕ, ‖Q.eval (n : ℂ) - ∑ i : Fin m, c i * lam ^ (k i)‖ ≤ B

private noncomputable def polyExpMonoFinset {m : ℕ} (Q : Polynomial ℂ) (c : Fin m → ℂ) (lam : ℂ)
    (B : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter fun n ↦
    ∃ k : Fin m → ℕ, Monotone k ∧ ‖Q.eval (n : ℂ) - ∑ i : Fin m, c i * lam ^ (k i)‖ ≤ B

private noncomputable def polyExpDomFinset {m : ℕ} (Q : Polynomial ℂ) (c : Fin (m + 1) → ℂ)
    (lam : ℂ) (B : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter fun n ↦
    ∃ k : Fin (m + 1) → ℕ, Monotone k ∧
      ‖Q.eval (n : ℂ) - ∑ i : Fin (m + 1), c i * lam ^ (k i)‖ ≤ B ∧
      (‖c (Fin.last m)‖ / 2) * ‖lam‖ ^ (k (Fin.last m)) ≤
        ‖∑ i : Fin (m + 1), c i * lam ^ (k i)‖

private lemma card_polyExpDominated_le {m : ℕ} (Q : Polynomial ℂ) (hQ : 0 < Q.natDegree)
    (c : Fin (m + 1) → ℂ) (hc : c (Fin.last m) ≠ 0) (lam : ℂ) (hlam : 1 < ‖lam‖) (B : ℝ) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      ((polyExpDomFinset Q c lam B N).card : ℝ) ≤ C * (Real.log N) ^ (m + 1) := by
  obtain ⟨C_Q, hC_Q, hQ_le⟩ := exists_poly_norm_le_mul_pow Q
  obtain ⟨N₀, hN₀_pos, hspacing⟩ := exists_poly_spacing hQ B
  have hclast : 0 < ‖c (Fin.last m)‖ := norm_pos_iff.mpr hc
  have hlog_lam : 0 < Real.log ‖lam‖ := Real.log_pos hlam
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : ℝ := max 1 (2 * (C_Q + |B|) / ‖c (Fin.last m)‖)
  have hA_ge : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge
  set b₀ : ℝ := (Real.log A / Real.log 2 + (Q.natDegree : ℝ)) / Real.log ‖lam‖
  have hb₀_nn : 0 ≤ b₀ := by have := Real.log_nonneg hA_ge; positivity
  set C₁ : ℝ := (N₀ : ℝ) * (b₀ + 1 / Real.log 2) ^ (m + 1)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pos_const_of_bdd (m := m + 1) (N₀ : ℝ)
  refine ⟨C₀ + C₁ + 1, by positivity, fun N hN ↦ ?_⟩
  classical
  set S := polyExpDomFinset Q c lam B N
  set S_small := S.filter (· < N₀)
  set S_large := S.filter (N₀ ≤ ·)
  have hcard_split : S.card ≤ S_small.card + S_large.card :=
    (Finset.card_le_card fun n hn ↦ by
      by_cases h : n < N₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, Nat.le_of_not_lt h⟩)).trans
      (Finset.card_union_le _ _)
  have hsmall : S_small.card ≤ N₀ :=
    (Finset.card_le_card fun n hn ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2).trans (by simp)
  set K : ℕ := Nat.floor (b₀ * Real.log N)
  set T : Finset (Fin (m + 1) → ℕ) :=
    Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (K + 1)
  have hlogN_ge : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log N := lt_of_lt_of_le hlog2 hlogN_ge
  have hlarge_sub : S_large ⊆ T.biUnion fun k ↦
      S_large.filter fun n ↦ ‖Q.eval (n : ℂ) - ∑ i : Fin (m + 1), c i * lam ^ (k i)‖ ≤ B :=
    fun n hn ↦ by
      have ⟨hnS, hn_ge⟩ := Finset.mem_filter.mp hn
      have ⟨hn_range, k, hk_mono, hk_approx, hk_dom⟩ := Finset.mem_filter.mp hnS
      have hn_le_N : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_range)
      have hQ_bound : ‖Q.eval (n : ℂ)‖ ≤ C_Q * (N : ℝ) ^ Q.natDegree :=
        (hQ_le n (le_trans hN₀_pos hn_ge)).trans (by gcongr)
      have hsum_bound : ‖∑ i : Fin (m + 1), c i * lam ^ (k i)‖ ≤
          (C_Q + |B|) * (N : ℝ) ^ Q.natDegree := by
        have h1 : ‖∑ i : Fin (m + 1), c i * lam ^ (k i)‖ - ‖Q.eval (n : ℂ)‖ ≤ B := by
          have h := norm_sub_norm_le (∑ i : Fin (m + 1), c i * lam ^ (k i)) (Q.eval (n : ℂ))
          rw [norm_sub_rev] at h; exact h.trans hk_approx
        have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ Q.natDegree :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
        nlinarith [le_abs_self B, abs_nonneg B]
      have hpow_lam : ‖lam‖ ^ (k (Fin.last m)) ≤ A * (N : ℝ) ^ Q.natDegree :=
        (((le_div_iff₀' (half_pos hclast)).mpr (hk_dom.trans hsum_bound)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hk_last_le : (k (Fin.last m) : ℝ) ≤ b₀ * Real.log N := by
        have hlog_le := Real.log_le_log (by positivity) hpow_lam
        rw [Real.log_pow, Real.log_mul hA_pos.ne' (by positivity), Real.log_pow] at hlog_le
        have hlogA_le : Real.log A ≤ (Real.log A / Real.log 2) * Real.log N := by
          have := Real.log_nonneg hA_ge
          calc Real.log A = (Real.log A / Real.log 2) * Real.log 2 :=
                (div_mul_cancel₀ _ hlog2.ne').symm
            _ ≤ (Real.log A / Real.log 2) * Real.log N := by gcongr
        calc (k (Fin.last m) : ℝ)
            ≤ ((Real.log A / Real.log 2 + (Q.natDegree : ℝ)) * Real.log N) / Real.log ‖lam‖ :=
              (le_div_iff₀ hlog_lam).mpr (by linarith)
          _ = b₀ * Real.log N := by dsimp only [b₀]; ring
      refine Finset.mem_biUnion.mpr ⟨k, ?_, Finset.mem_filter.mpr ⟨hn, hk_approx⟩⟩
      exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((hk_mono (Fin.le_last i)).trans (Nat.le_floor hk_last_le)))
  have hlarge_card : S_large.card ≤ (K + 1) ^ (m + 1) * N₀ := by
    have hT : T.card = (K + 1) ^ (m + 1) := by simp [T]
    rw [← hT]
    refine ((Finset.card_le_card hlarge_sub).trans Finset.card_biUnion_le).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦
      card_poly_ball_le Q B N₀ hspacing
        (∑ i : Fin (m + 1), c i * lam ^ (k i)) _ fun n hn ↦ ?_).trans (by simp)
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2, (Finset.mem_filter.mp hn).2⟩
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ (b₀ + 1 / Real.log 2) * Real.log N := by
    have hK_le : (K : ℝ) ≤ b₀ * Real.log N := Nat.floor_le (mul_nonneg hb₀_nn hlogN_pos.le)
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log N := by
      calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ (1 / Real.log 2) * Real.log N := by gcongr
    push_cast; linarith
  have hlarge_real : (S_large.card : ℝ) ≤ C₁ * (Real.log N) ^ (m + 1) := by
    calc (S_large.card : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ (m + 1) * (N₀ : ℝ) := by
          exact_mod_cast hlarge_card
      _ ≤ ((b₀ + 1 / Real.log 2) * Real.log N) ^ (m + 1) * (N₀ : ℝ) := by gcongr
      _ = C₁ * (Real.log N) ^ (m + 1) := by rw [mul_pow]; dsimp only [C₁]; ring
  have hsmall_real : (S_small.card : ℝ) ≤ C₀ * (Real.log N) ^ (m + 1) :=
    le_trans (by exact_mod_cast hsmall) (hC₀ N hN)
  have hsplit_real : (S.card : ℝ) ≤ (S_small.card : ℝ) + (S_large.card : ℝ) := by
    exact_mod_cast hcard_split
  nlinarith [pow_nonneg hlogN_pos.le (m + 1)]

private lemma dominated_of_large_gap {s : ℕ} (c : Fin (s + 2) → ℂ) {lam : ℂ} (hlam : 1 < ‖lam‖)
    {Δ : ℕ} (hΔ : ∑ i : Fin (s + 1), ‖c i.castSucc‖ ≤ (‖c (Fin.last (s + 1))‖ / 2) * ‖lam‖ ^ Δ)
    {k : Fin (s + 2) → ℕ} (hk : Monotone k)
    (hgap : k (Fin.last s).castSucc + Δ ≤ k (Fin.last (s + 1))) :
    (‖c (Fin.last (s + 1))‖ / 2) * ‖lam‖ ^ (k (Fin.last (s + 1))) ≤
      ‖∑ i : Fin (s + 2), c i * lam ^ (k i)‖ := by
  rw [Fin.sum_univ_castSucc]
  have hmul_le :
      (∑ i : Fin (s + 1), ‖c i.castSucc‖ * ‖lam‖ ^ (k i.castSucc)) * ‖lam‖ ^ Δ ≤
        ((‖c (Fin.last (s + 1))‖ / 2) * ‖lam‖ ^ (k (Fin.last (s + 1)))) * ‖lam‖ ^ Δ := by
    calc (∑ i : Fin (s + 1), ‖c i.castSucc‖ * ‖lam‖ ^ (k i.castSucc)) * ‖lam‖ ^ Δ
        = ∑ i : Fin (s + 1), ‖c i.castSucc‖ * ‖lam‖ ^ (k i.castSucc + Δ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
      _ ≤ ∑ i : Fin (s + 1), ‖c i.castSucc‖ * ‖lam‖ ^ (k (Fin.last (s + 1))) :=
          Finset.sum_le_sum fun i _ ↦ by
            have := hk (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam.le (by omega)) (norm_nonneg _)
      _ = (∑ i : Fin (s + 1), ‖c i.castSucc‖) * ‖lam‖ ^ (k (Fin.last (s + 1))) :=
          (Finset.sum_mul ..).symm
      _ ≤ ((‖c (Fin.last (s + 1))‖ / 2) * ‖lam‖ ^ Δ) * ‖lam‖ ^ (k (Fin.last (s + 1))) := by gcongr
      _ = ((‖c (Fin.last (s + 1))‖ / 2) * ‖lam‖ ^ (k (Fin.last (s + 1)))) * ‖lam‖ ^ Δ := by ring
  have htail : ‖∑ i : Fin (s + 1), c i.castSucc * lam ^ (k i.castSucc)‖ ≤
      (‖c (Fin.last (s + 1))‖ / 2) * ‖lam‖ ^ (k (Fin.last (s + 1))) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow]]
    exact le_of_mul_le_mul_right hmul_le (by positivity)
  have hrev := norm_sub_norm_le (c (Fin.last (s + 1)) * lam ^ (k (Fin.last (s + 1))))
    (-(∑ i : Fin (s + 1), c i.castSucc * lam ^ (k i.castSucc)))
  simp only [sub_neg_eq_add, norm_neg, norm_mul, norm_pow] at hrev
  rw [add_comm (c (Fin.last (s + 1)) * lam ^ (k (Fin.last (s + 1))))] at hrev; linarith

private lemma card_polyExpNatApprox_le :
    ∀ {m : ℕ} (Q : Polynomial ℂ) (_hQ : 0 < Q.natDegree) (c : Fin m → ℂ) (lam : ℂ)
      (_hlam : 1 < ‖lam‖) (B : ℝ),
      ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
        ((polyExpNatFinset Q c lam B N).card : ℝ) ≤ C * (Real.log N) ^ m
  | 0, Q, hQ, c, lam, _, B => by
    obtain ⟨M₀, hM₀⟩ := exists_poly_norm_gt hQ B
    obtain ⟨C, hC_pos, hC⟩ := exists_pos_const_of_bdd (m := 0) (M₀ : ℝ)
    refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
    classical
    have hsub : polyExpNatFinset Q c lam B N ⊆ Finset.range M₀ := fun n hn ↦ by
      simp only [polyExpNatFinset, Finset.mem_filter] at hn
      obtain ⟨_, k, hk⟩ := hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hk
      refine Finset.mem_range.mpr ?_; by_contra hlt; push Not at hlt; linarith [hM₀ n hlt]
    exact le_trans (by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)) (hC N hN)
  | m + 1, Q, hQ, c, lam, hlam, B => by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hzero : ∃ j : Fin (m + 1), c j = 0
    · obtain ⟨j, hj⟩ := hzero
      obtain ⟨C', hC'_pos, hC'⟩ := card_polyExpNatApprox_le Q hQ (c ∘ j.succAbove) lam hlam B
      refine ⟨C' / Real.log 2, div_pos hC'_pos hlog2, fun N hN ↦ ?_⟩
      classical
      have hsub : polyExpNatFinset Q c lam B N ⊆ polyExpNatFinset Q (c ∘ j.succAbove) lam B N :=
        fun n hn ↦ by
          have ⟨hn_r, k, hk⟩ := Finset.mem_filter.mp hn
          rw [Fin.sum_univ_succAbove _ j, hj, zero_mul, zero_add] at hk
          exact Finset.mem_filter.mpr ⟨hn_r, k ∘ j.succAbove, hk⟩
      have hlogN : Real.log 2 ≤ Real.log N :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN)
      calc ((polyExpNatFinset Q c lam B N).card : ℝ) ≤ C' * (Real.log N) ^ m :=
            le_trans (by exact_mod_cast Finset.card_le_card hsub) (hC' N hN)
        _ = (C' / Real.log 2) * ((Real.log N) ^ m * Real.log 2) := by field_simp [hlog2.ne']
        _ ≤ (C' / Real.log 2) * ((Real.log N) ^ m * Real.log N) := by gcongr
        _ = (C' / Real.log 2) * (Real.log N) ^ (m + 1) := by rw [pow_succ]
    · push Not at hzero
      have hmono_bound : ∀ σ : Equiv.Perm (Fin (m + 1)),
          ∃ Cσ > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
            ((polyExpMonoFinset Q (c ∘ σ) lam B N).card : ℝ) ≤ Cσ * (Real.log N) ^ (m + 1) := by
        intro σ
        let cσ : Fin (m + 1) → ℂ := c ∘ σ
        have hcσ_ne : ∀ i : Fin (m + 1), cσ i ≠ 0 := fun i ↦ hzero (σ i)
        cases m with
        | zero =>
          obtain ⟨C, hC_pos, hC⟩ :=
            card_polyExpDominated_le Q hQ cσ (hcσ_ne (Fin.last 0)) lam hlam B
          refine ⟨C, hC_pos, fun N hN ↦ le_trans ?_ (hC N hN)⟩
          classical
          exact_mod_cast Finset.card_le_card (s := polyExpMonoFinset Q cσ lam B N)
            (t := polyExpDomFinset Q cσ lam B N) fun n hn ↦ by
              have ⟨hn_r, k, hk_mono, hk_approx⟩ := Finset.mem_filter.mp hn
              refine Finset.mem_filter.mpr ⟨hn_r, k, hk_mono, hk_approx, ?_⟩
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add, Fin.last_zero, norm_mul,
                norm_pow]
              linarith [show 0 ≤ ‖cσ 0‖ * ‖lam‖ ^ (k 0) by positivity]
        | succ s =>
          have hclast : 0 < ‖cσ (Fin.last (s + 1))‖ := norm_pos_iff.mpr (hcσ_ne (Fin.last (s + 1)))
          obtain ⟨Δ, hΔ⟩ := pow_unbounded_of_one_lt
            (2 * (∑ i : Fin (s + 1), ‖cσ i.castSucc‖) / ‖cσ (Fin.last (s + 1))‖) hlam
          have hΔ_bd : ∑ i : Fin (s + 1), ‖cσ i.castSucc‖ ≤
              (‖cσ (Fin.last (s + 1))‖ / 2) * ‖lam‖ ^ Δ := by
            linarith [(div_lt_iff₀ hclast).mp hΔ]
          let cMerge (r : ℕ) : Fin (s + 1) → ℂ := fun i ↦
            if i = Fin.last s then cσ (Fin.last s).castSucc + cσ (Fin.last (s + 1)) * lam ^ r
            else cσ i.castSucc
          choose Cr hCr_pos hCr using fun r ↦ card_polyExpNatApprox_le Q hQ (cMerge r) lam hlam B
          obtain ⟨C_dom, hC_dom_pos, hC_dom⟩ :=
            card_polyExpDominated_le Q hQ cσ (hcσ_ne (Fin.last (s + 1))) lam hlam B
          set C_small : ℝ := (∑ r ∈ Finset.range Δ, Cr r) / Real.log 2
          have hsum_nn : 0 ≤ ∑ r ∈ Finset.range Δ, Cr r :=
            Finset.sum_nonneg fun r _ ↦ (hCr_pos r).le
          have hC_small_nn : 0 ≤ C_small := by positivity
          refine ⟨C_small + C_dom, by linarith, fun N hN ↦ ?_⟩
          classical
          set S_small := (Finset.range Δ).biUnion fun r ↦ polyExpNatFinset Q (cMerge r) lam B N
          have hcover : polyExpMonoFinset Q cσ lam B N ⊆
              S_small ∪ polyExpDomFinset Q cσ lam B N := fun n hn ↦ by
            have ⟨hn_r, k, hk_mono, hk_approx⟩ := Finset.mem_filter.mp hn
            by_cases hgap : k (Fin.last (s + 1)) < k (Fin.last s).castSucc + Δ
            · refine Finset.mem_union_left _ ?_
              have hle_last := hk_mono (Fin.le_last (Fin.last s).castSucc)
              set r := k (Fin.last (s + 1)) - k (Fin.last s).castSucc
              refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega),
                Finset.mem_filter.mpr ⟨hn_r, fun i ↦ k i.castSucc, ?_⟩⟩
              have hsum_eq : ∑ i : Fin (s + 1), cMerge r i * lam ^ (k i.castSucc) =
                  ∑ i : Fin (s + 2), cσ i * lam ^ (k i) := by
                rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
                have hleft : ∑ i : Fin s, cMerge r i.castSucc * lam ^ (k i.castSucc.castSucc) =
                    ∑ i : Fin s, cσ i.castSucc.castSucc * lam ^ (k i.castSucc.castSucc) :=
                  Finset.sum_congr rfl fun i _ ↦ by
                    dsimp only [cMerge]; rw [ite_eq_right (Fin.castSucc_ne_last i)]
                rw [hleft]; dsimp only [cMerge]
                rw [ite_eq_left rfl, add_mul, mul_assoc, ← pow_add, add_comm r,
                  Nat.add_sub_of_le hle_last, add_assoc]
              rwa [hsum_eq]
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn_r, k, hk_mono, hk_approx,
                dominated_of_large_gap cσ hlam hΔ_bd hk_mono (Nat.le_of_not_lt hgap)⟩)
          have hsmall_card : (S_small.card : ℝ) ≤ C_small * (Real.log N) ^ (s + 2) := by
            have h1 : (S_small.card : ℝ) ≤
                ∑ r ∈ Finset.range Δ, ((polyExpNatFinset Q (cMerge r) lam B N).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
            have h2 : ∑ r ∈ Finset.range Δ, ((polyExpNatFinset Q (cMerge r) lam B N).card : ℝ) ≤
                (∑ r ∈ Finset.range Δ, Cr r) * (Real.log N) ^ (s + 1) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun r _ ↦ hCr r N hN
            have hlogN : Real.log 2 ≤ Real.log N :=
              Real.log_le_log (by norm_num) (by exact_mod_cast hN)
            calc (S_small.card : ℝ) ≤ (∑ r ∈ Finset.range Δ, Cr r) * (Real.log N) ^ (s + 1) :=
                  h1.trans h2
              _ = C_small * ((Real.log N) ^ (s + 1) * Real.log 2) := by
                  dsimp only [C_small]; field_simp [hlog2.ne']
              _ ≤ C_small * ((Real.log N) ^ (s + 1) * Real.log N) := by gcongr
              _ = C_small * (Real.log N) ^ (s + 2) := by rw [← pow_succ]
          have hle : ((polyExpMonoFinset Q cσ lam B N).card : ℝ) ≤
              (S_small.card : ℝ) + ((polyExpDomFinset Q cσ lam B N).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
          linarith [hC_dom N hN]
      choose Cσ hCσ_pos hCσ using hmono_bound
      refine ⟨(∑ σ : Equiv.Perm (Fin (m + 1)), Cσ σ) + 1,
        by have := Finset.sum_nonneg fun σ (_ : σ ∈ Finset.univ) ↦ (hCσ_pos σ).le; linarith,
        fun N hN ↦ ?_⟩
      classical
      have hcover : polyExpNatFinset Q c lam B N ⊆
          (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))).biUnion fun σ ↦
            polyExpMonoFinset Q (c ∘ σ) lam B N := fun n hn ↦ by
        have ⟨hn_r, k, hk⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_biUnion.mpr ⟨Tuple.sort k, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hn_r, k ∘ Tuple.sort k, Tuple.monotone_sort k, ?_⟩⟩
        change ‖Q.eval (n : ℂ) -
          ∑ i : Fin (m + 1), c (Tuple.sort k i) * lam ^ (k (Tuple.sort k i))‖ ≤ B
        rwa [Equiv.sum_comp (Tuple.sort k) fun i ↦ c i * lam ^ (k i)]
      have h1 : ((polyExpNatFinset Q c lam B N).card : ℝ) ≤
          ∑ σ : Equiv.Perm (Fin (m + 1)), ((polyExpMonoFinset Q (c ∘ σ) lam B N).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      have h2 : ∑ σ : Equiv.Perm (Fin (m + 1)), ((polyExpMonoFinset Q (c ∘ σ) lam B N).card : ℝ) ≤
          (∑ σ : Equiv.Perm (Fin (m + 1)), Cσ σ) * (Real.log N) ^ (m + 1) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun σ _ ↦ hCσ σ N hN
      have hlogN : Real.log 2 ≤ Real.log N :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN)
      nlinarith [pow_nonneg (lt_of_lt_of_le hlog2 hlogN).le (m + 1)]

private lemma card_polyExpApproxFinset_le_of_one_lt {m : ℕ} (c : Fin m → ℂ) {lam : ℂ}
    (hlam : 1 < ‖lam‖) (B : ℝ) {Q : Polynomial ℂ} (hQ : 0 < Q.natDegree) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      ((polyExpApproxFinset Q c lam B N).card : ℝ) ≤ C * (Real.log N) ^ m := by
  set B' : ℝ := B + 2 * ∑ i : Fin m, ‖c i‖
  obtain ⟨C, hC_pos, hC⟩ := card_polyExpNatApprox_le Q hQ c lam hlam B'
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  classical
  have hsub : polyExpApproxFinset Q c lam B N ⊆ polyExpNatFinset Q c lam B' N := fun n hn ↦ by
    have ⟨hnN, k, hk⟩ := (mem_polyExpApproxFinset_iff Q c lam B N n).mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnN),
      fun i ↦ (k i).toNat, ?_⟩
    have hdiff : ‖∑ i : Fin m, (c i * lam ^ (k i) - c i * lam ^ ((k i).toNat))‖ ≤
        2 * ∑ i : Fin m, ‖c i‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hki : 0 ≤ k i
      · rw [← zpow_natCast, Int.toNat_of_nonneg hki, sub_self, norm_zero]; positivity
      · have hneg : k i ≤ 0 := by omega
        rw [Int.toNat_of_nonpos hneg, pow_zero, mul_one]
        have hpow_le : ‖lam ^ (k i)‖ ≤ 1 := by
          rw [norm_zpow]; exact zpow_le_one_of_nonpos₀ hlam.le hneg
        calc ‖c i * lam ^ (k i) - c i‖ ≤ ‖c i‖ * ‖lam ^ (k i)‖ + ‖c i‖ := by
              rw [← norm_mul]; exact norm_sub_le _ _
          _ ≤ 2 * ‖c i‖ := by nlinarith [norm_nonneg (c i)]
    rw [show Q.eval (n : ℂ) - ∑ i : Fin m, c i * lam ^ ((k i).toNat) =
      (Q.eval (n : ℂ) - ∑ i : Fin m, c i * lam ^ (k i)) +
        ∑ i : Fin m, (c i * lam ^ (k i) - c i * lam ^ ((k i).toNat)) by
          rw [Finset.sum_sub_distrib]; ring]
    exact (norm_add_le _ _).trans (add_le_add hk hdiff)
  have hle : ((polyExpApproxFinset Q c lam B N).card : ℝ) ≤
      ((polyExpNatFinset Q c lam B' N).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  exact hle.trans (hC N hN)

private lemma card_polyExpApproxFinset_le_of_zpow_bdd {m : ℕ} (c : Fin m → ℂ) {lam : ℂ}
    (hlam : ∀ k : ℤ, ‖lam ^ k‖ ≤ 1) (B : ℝ) {Q : Polynomial ℂ} (hQ : 0 < Q.natDegree) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      ((polyExpApproxFinset Q c lam B N).card : ℝ) ≤ C * (Real.log N) ^ m := by
  obtain ⟨M₀, hM₀⟩ := exists_poly_norm_gt hQ (B + ∑ i : Fin m, ‖c i‖)
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_const_of_bdd (m := m) (M₀ : ℝ)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hsub : polyExpApproxFinset Q c lam B N ⊆ Finset.range M₀ := fun n hn ↦ by
    have ⟨_, k, hk⟩ := (mem_polyExpApproxFinset_iff Q c lam B N n).mp hn
    have hsum : ‖∑ i : Fin m, c i * lam ^ (k i)‖ ≤ ∑ i : Fin m, ‖c i‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin m, ‖c i * lam ^ (k i)‖ ≤ ∑ i : Fin m, ‖c i‖ * 1 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hlam (k i)) (norm_nonneg _)
        _ = ∑ i : Fin m, ‖c i‖ := by simp
    refine Finset.mem_range.mpr ?_; by_contra hlt; push Not at hlt
    linarith [hM₀ n hlt, norm_sub_norm_le (Q.eval (n : ℂ)) (∑ i : Fin m, c i * lam ^ (k i))]
  exact le_trans (by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)) (hC N hN)

/-- Sparsity of polynomial approximations by exponential sums: for any non-constant polynomial
`Q ∈ ℂ[X]`, complex coefficients `c : Fin m → ℂ`, base `lam : ℂ`, and bound `B : ℝ`, there exists
`C > 0` such that for all `N ≥ 2`, the number of `n ≤ N` admitting `k : Fin m → ℤ` with
`‖Q(n) - ∑ i, c i * lam ^ (k i)‖ ≤ B` is at most `C * (Real.log N) ^ m`. -/
theorem card_polyExpApproxFinset_le {m : ℕ} (c : Fin m → ℂ) (lam : ℂ) (B : ℝ)
    {Q : Polynomial ℂ} (hQ : 0 < Q.natDegree) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      ((polyExpApproxFinset Q c lam B N).card : ℝ) ≤ C * (Real.log N) ^ m := by
  rcases lt_trichotomy ‖lam‖ 1 with hlt | heq | hgt
  · by_cases h0 : lam = 0
    · refine card_polyExpApproxFinset_le_of_zpow_bdd c (fun k ↦ ?_) B hQ
      rw [h0]; rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [zero_zpow k hk, norm_zero]; exact zero_le_one
    · have hinv : 1 < ‖lam⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr hlt
      obtain ⟨C, hC_pos, hC⟩ := card_polyExpApproxFinset_le_of_one_lt c hinv B hQ
      refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
      have heq_set : polyExpApproxFinset Q c lam B N = polyExpApproxFinset Q c lam⁻¹ B N := by
        ext n; simp only [mem_polyExpApproxFinset_iff, hasPolyExpApprox_iff]
        constructor <;> rintro ⟨hn, k, hk⟩ <;>
          exact ⟨hn, fun i ↦ -k i, by simpa [inv_zpow'] using hk⟩
      rw [heq_set]; exact hC N hN
  · exact card_polyExpApproxFinset_le_of_zpow_bdd c
      (fun k ↦ by rw [norm_zpow, heq, one_zpow]) B hQ
  · exact card_polyExpApproxFinset_le_of_one_lt c hgt B hQ

/-- Positive-integer variant of `card_polyExpApproxFinset_le`, counting solutions in
`Finset.Icc 1 N`. -/
theorem card_polyExpApproxFinset_pos_le {m : ℕ} (c : Fin m → ℂ) (lam : ℂ) (B : ℝ)
    {Q : Polynomial ℂ} (hQ : 0 < Q.natDegree) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      ((polyExpApproxFinset Q c lam B N ∩ Finset.Icc 1 N).card : ℝ) ≤ C * (Real.log N) ^ m := by
  obtain ⟨C, hC_pos, hC⟩ := card_polyExpApproxFinset_le c lam B hQ
  exact ⟨C, hC_pos, fun N hN ↦
    le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (hC N hN)⟩

/-- `HasIntPolyExpEq Q c g n` states that `Q(n)` equals `∑ i, c i * g ^ (k i)` in `ℚ` for some
integer exponents `k : Fin m → ℤ`. -/
def HasIntPolyExpEq {m : ℕ} (Q : Polynomial ℤ) (c : Fin m → ℤ) (g : ℕ) (n : ℕ) : Prop :=
  ∃ k : Fin m → ℤ, ((Q.eval (n : ℤ) : ℤ) : ℚ) = ∑ i : Fin m, (c i : ℚ) * (g : ℚ) ^ (k i)

/-- Definitional unfolding of `HasIntPolyExpEq`. -/
theorem hasIntPolyExpEq_def {m : ℕ} (Q : Polynomial ℤ) (c : Fin m → ℤ) (g : ℕ) (n : ℕ) :
    HasIntPolyExpEq Q c g n ↔
      ∃ k : Fin m → ℤ, ((Q.eval (n : ℤ) : ℤ) : ℚ) = ∑ i : Fin m, (c i : ℚ) * (g : ℚ) ^ (k i) := by
  rfl

@[simp, grind =]
theorem hasIntPolyExpEq_iff {m : ℕ} (Q : Polynomial ℤ) (c : Fin m → ℤ) (g : ℕ) (n : ℕ) :
    HasIntPolyExpEq Q c g n ↔
      ∃ k : Fin m → ℤ, ((Q.eval (n : ℤ) : ℤ) : ℚ) = ∑ i : Fin m, (c i : ℚ) * (g : ℚ) ^ (k i) := by
  rfl

/-- The finite set of natural numbers `n ≤ N` satisfying `HasIntPolyExpEq Q c g n`. -/
noncomputable def intPolyExpEqFinset {m : ℕ} (Q : Polynomial ℤ) (c : Fin m → ℤ) (g : ℕ)
    (N : ℕ) : Finset ℕ := by
  classical exact (Finset.range (N + 1)).filter (HasIntPolyExpEq Q c g)

/-- Definitional unfolding of `intPolyExpEqFinset`. -/
theorem intPolyExpEqFinset_def {m : ℕ} (Q : Polynomial ℤ) (c : Fin m → ℤ) (g : ℕ) (N : ℕ) :
    intPolyExpEqFinset Q c g N =
      (by classical exact (Finset.range (N + 1)).filter (HasIntPolyExpEq Q c g)) := by rfl

@[simp, grind =]
theorem mem_intPolyExpEqFinset_iff {m : ℕ} (Q : Polynomial ℤ) (c : Fin m → ℤ) (g : ℕ)
    (N n : ℕ) :
    n ∈ intPolyExpEqFinset Q c g N ↔ n ≤ N ∧ HasIntPolyExpEq Q c g n := by
  classical simp [intPolyExpEqFinset]

/-- Exact integer-polynomial specialization of `card_polyExpApproxFinset_le`: for any non-constant
`Q ∈ ℤ[X]`, coefficients `c : Fin m → ℤ`, and natural base `g` (in particular any `g ≥ 2`), the
number of `n ≤ N` with `(Q(n) : ℚ) = ∑ i, (c i : ℚ) * (g : ℚ) ^ (k i)` for some `k : Fin m → ℤ`
is `O((Real.log N) ^ m)` for all `N ≥ 2`. -/
theorem card_intPolyExpEq_le {m : ℕ} (c : Fin m → ℤ) (g : ℕ)
    {Q : Polynomial ℤ} (hQ : 0 < Q.natDegree) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      ((intPolyExpEqFinset Q c g N).card : ℝ) ≤ C * (Real.log N) ^ m := by
  let Qℂ : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  have hQℂ : 0 < Qℂ.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact hQ
  obtain ⟨C, hC_pos, hC⟩ :=
    card_polyExpApproxFinset_le (fun i : Fin m ↦ (c i : ℂ)) (g : ℂ) 0 hQℂ
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hsub : intPolyExpEqFinset Q c g N ⊆
      polyExpApproxFinset Qℂ (fun i : Fin m ↦ (c i : ℂ)) (g : ℂ) 0 N := fun n hn ↦ by
    have ⟨hnN, k, hk⟩ := (mem_intPolyExpEqFinset_iff Q c g N n).mp hn
    refine (mem_polyExpApproxFinset_iff ..).mpr ⟨hnN, k, ?_⟩
    have hcast : ((((Q.eval (n : ℤ) : ℤ) : ℚ) : ℂ)) =
        ((∑ i : Fin m, (c i : ℚ) * (g : ℚ) ^ (k i) : ℚ) : ℂ) := congrArg Rat.cast hk
    have hL : ((((Q.eval (n : ℤ) : ℤ) : ℚ) : ℂ)) = Qℂ.eval (n : ℂ) := by
      rw [Rat.cast_intCast]; dsimp only [Qℂ]; rw [Polynomial.eval_map]; simp
    have hR : ((∑ i : Fin m, (c i : ℚ) * (g : ℚ) ^ (k i) : ℚ) : ℂ) =
        ∑ i : Fin m, (c i : ℂ) * (g : ℂ) ^ (k i) := by push_cast; rfl
    rw [hL, hR] at hcast; rw [hcast, sub_self, norm_zero]
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hC N hN)

end Papers.arxiv_2102_01949

end
