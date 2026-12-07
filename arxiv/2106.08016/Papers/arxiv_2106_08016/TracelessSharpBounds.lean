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

public import Papers.arxiv_2106_08016.SharpBounds

import Mathlib.Algebra.Order.Chebyshev

/-!
# Sharp Traceless Bounds for the Relaxation Functional

This module proves the tightened dimension-dependent sharp bounds
$$\frac{1 - \sqrt{2(1 - 1 / n)}}{2} \|A\|^2 \|B\|^2 \le r(A, B)
  \le \frac{1 + \sqrt{2(1 - 1 / n)}}{2} \|A\|^2 \|B\|^2$$
for traceless complex square matrices $\mathrm{tr}(A) = 0$ ($n \ge 1$), together with the $n = 2$
specialization $0 \le r(A, B) \le \|A\|^2 \|B\|^2$, strict tightness against the general bounds and
the Böttcher–Wenzel constant, and the $n \to \infty$ asymptotic convergence, from Sections 1 and 4
of Chruściński–Fujii–Kimura–Ohno, *Constraints for the spectra of generators of quantum dynamical
semigroups* (`RFunctDynamicalSemigroup_LAA.tex`), strictly inside
`namespace Papers.arxiv_2106_08016`.

## Main declarations

- **Subsingleton traceless impossibility**:
  `eq_zero_of_trace_eq_zero_of_subsingleton`,
  `not_exists_trace_eq_zero_ne_zero_of_subsingleton`.
- **Traceless Hermitian sharp bounds (`Proposition \ref{Prop:2}`, ``)**:
  `relaxationFunctional_bounds_of_trace_eq_zero_of_isHermitian`,
  `relaxationFunctional_ge_of_trace_eq_zero_of_isHermitian`,
  `relaxationFunctional_le_of_trace_eq_zero_of_isHermitian`.
- **Traceless sharp bounds and $n = 2$ specialization (`Theorem \ref{Thm:Main2New}`,
  ``, ``)**:
  `relaxationFunctional_bounds_of_trace_eq_zero`,
  `relaxationFunctional_ge_of_trace_eq_zero`,
  `relaxationFunctional_le_of_trace_eq_zero`,
  `relaxationFunctional_bounds_of_trace_eq_zero_of_card_eq_two`,
  `relaxationFunctional_bounds_fin_two_of_trace_eq_zero`.
- **Sharpness witnesses and `IsLeast` / `IsGreatest` optimality**:
  `exists_isHermitian_trace_eq_zero_ne_zero_relaxationFunctional_eq_upper`,
  `exists_isHermitian_trace_eq_zero_ne_zero_relaxationFunctional_eq_lower`,
  `exists_trace_eq_zero_ne_zero_relaxationFunctional_eq_upper`,
  `exists_trace_eq_zero_ne_zero_relaxationFunctional_eq_lower`,
  `isLeast_relaxationFunctional_isHermitian_trace_eq_zero_upper_const`,
  `isGreatest_relaxationFunctional_isHermitian_trace_eq_zero_lower_const`,
  `isLeast_relaxationFunctional_trace_eq_zero_upper_const`,
  `isGreatest_relaxationFunctional_trace_eq_zero_lower_const`,
  `not_isLeast_relaxationFunctional_trace_eq_zero_upper_const_of_subsingleton`,
  `not_isGreatest_relaxationFunctional_trace_eq_zero_lower_const_of_subsingleton`.
- **Strict tightness and $n \to \infty$ asymptotics**:
  `relaxationGeneralLower_lt_tracelessLower`,
  `relaxationTracelessUpper_lt_generalUpper`,
  `relaxationGeneralUpper_lt_sqrt_two`,
  `tendsto_relaxationTracelessUpper_atTop`,
  `tendsto_relaxationTracelessLower_atTop`.

## Source correspondence

- `RFunctDynamicalSemigroup_LAA.tex`:
  - Section 1: Theorem `` (``, ``), and
    strict tightness / $n \to \infty$ remarks (lines 139–141).
  - Section 4 (``): Proposition `` (``).

## Formalization notes

- For $n = 1$ (`[Subsingleton n]`), Proposition `\ref{Prop:2}` (``) and
  Theorem `\ref{Thm:Main2New}` (``) state sharpness without explicitly noting the
  $n = 1$ degeneracy: every traceless matrix is zero when $n = 1$
  (`eq_zero_of_trace_eq_zero_of_subsingleton` and
  `not_exists_trace_eq_zero_ne_zero_of_subsingleton`), the $1 / n$ term in
  $\frac{1 \pm \sqrt{2(1 - 1 / n)}}{2}$ requires $n \ge 1$ (`[Nonempty n]`), and at $n = 1$
  (`1 / 2`) neither constant is optimal as `IsLeast` / `IsGreatest`
  (`not_isLeast_relaxationFunctional_trace_eq_zero_upper_const_of_subsingleton` and
  `not_isGreatest_relaxationFunctional_trace_eq_zero_lower_const_of_subsingleton`).
- Nonzero attainment and `IsLeast` / `IsGreatest` optimality of both traceless bounds hold for all
  $n \ge 2$ (`[Nontrivial n]`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_08016

open Matrix

/-! ### 1. Subsingleton Impossibility and Traceless Completing-the-Square Helpers -/

section SubsingletonAndAlgebra

/-- On a subsingleton index type, every traceless square matrix is zero. -/
theorem eq_zero_of_trace_eq_zero_of_subsingleton {n : Type*} [Fintype n] [Subsingleton n]
    {A : Matrix n n ℂ} (hA : A.trace = 0) :
    A = 0 := by
  ext i j
  have hij : j = i := Subsingleton.elim j i
  have huniv : (Finset.univ : Finset n) = {i} := by ext k; simp [Subsingleton.elim k i]
  have htr : A.trace = A i i := by simp [trace, huniv]
  rw [hij, ← htr, hA]
  rfl

/-- On a subsingleton index type, no nonzero traceless square matrix exists. -/
theorem not_exists_trace_eq_zero_ne_zero_of_subsingleton {n : Type*} [Fintype n] [Subsingleton n] :
    ¬ ∃ A : Matrix n n ℂ, A.trace = 0 ∧ A ≠ 0 := by
  rintro ⟨A, htr, hne⟩
  exact hne (eq_zero_of_trace_eq_zero_of_subsingleton htr)

private lemma one_lt_sqrt_traceless_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    (1 : ℝ) < √(2 * (1 - 1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hdiv : 1 / (d : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hd_pos two_pos]; linarith
  have hsq : (1 : ℝ) ^ 2 < (√(2 * (1 - 1 / (d : ℝ)))) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]; linarith
  nlinarith [Real.sqrt_nonneg (2 * (1 - 1 / (d : ℝ)))]

private lemma traceless_quad_eq {d : ℕ} (hd : 1 ≤ d) :
    let r : ℝ := (d : ℝ)
    let c_hi : ℝ := (1 + √(2 * (1 - 1 / r))) / 2
    let c_lo : ℝ := (1 - √(2 * (1 - 1 / r))) / 2
    4 * r * c_hi * (c_hi - 1) = r - 2 ∧ 4 * r * c_lo * (c_lo - 1) = r - 2 := by
  intro r c_hi c_lo
  have hr_pos : 0 < r := Nat.cast_pos.mpr hd
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have h1 : 1 ≤ r := Nat.one_le_cast.mpr hd
  have hle : 1 / r ≤ 1 := (div_le_one hr_pos).mpr h1
  have hsq : (√(2 * (1 - 1 / r))) ^ 2 = 2 * (1 - 1 / r) := Real.sq_sqrt (by linarith)
  constructor
  · have hc : 4 * c_hi * (c_hi - 1) = 1 - 2 / r := by dsimp only [c_hi]; linear_combination hsq
    calc
      4 * r * c_hi * (c_hi - 1) = r * (4 * c_hi * (c_hi - 1)) := by ring
      _ = r * (1 - 2 / r) := by rw [hc]
      _ = r - 2 := by field_simp [hr_ne]
  · have hc : 4 * c_lo * (c_lo - 1) = 1 - 2 / r := by dsimp only [c_lo]; linear_combination hsq
    calc
      4 * r * c_lo * (c_lo - 1) = r * (4 * c_lo * (c_lo - 1)) := by ring
      _ = r * (1 - 2 / r) := by rw [hc]
      _ = r - 2 := by field_simp [hr_ne]

private lemma traceless_upper_complete_sq {d : ℕ} (hd : 3 ≤ d) (x y : ℝ) :
    let r : ℝ := (d : ℝ)
    let c : ℝ := (1 + √(2 * (1 - 1 / r))) / 2
    ((c - 1) * x ^ 2 + c * y ^ 2 + x * y + c * ((x + y) ^ 2 / (r - 2))) =
      (√(c + c / (r - 2) - 1) * x + √(c + c / (r - 2)) * y) ^ 2 := by
  intro r c
  have hr3 : (3 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hd
  have hr2_pos : 0 < r - 2 := by linarith
  have hr2_ne : r - 2 ≠ 0 := ne_of_gt hr2_pos
  have hc_gt : 1 < c := by dsimp only [c, r]; linarith [one_lt_sqrt_traceless_of_three_le hd]
  have hc_nn : 0 ≤ c := by linarith
  have hdiv : 0 ≤ c / (r - 2) := div_nonneg hc_nn hr2_pos.le
  have hquad : 4 * r * c * (c - 1) = r - 2 := (traceless_quad_eq (by omega : 1 ≤ d)).1
  have h4 : 4 * (c + c / (r - 2) - 1) * (c + c / (r - 2)) = (1 + 2 * c / (r - 2)) ^ 2 := by
    field_simp [hr2_ne]; linear_combination (r - 2) * hquad
  have hid := (complete_sq_of_sq_prod (by linarith) (by linarith) (by positivity) h4 x y).1
  rw [← hid]
  field_simp [hr2_ne]
  ring

private lemma traceless_lower_complete_sq {d : ℕ} (hd : 3 ≤ d) (x y : ℝ) :
    let r : ℝ := (d : ℝ)
    let c : ℝ := (1 - √(2 * (1 - 1 / r))) / 2
    ((1 - c) * x ^ 2 + (-c) * y ^ 2 - x * y + (-c) * ((x + y) ^ 2 / (r - 2))) =
      (√(1 - c - c / (r - 2)) * x - √(-c - c / (r - 2)) * y) ^ 2 := by
  intro r c
  have hr3 : (3 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hd
  have hr2_pos : 0 < r - 2 := by linarith
  have hr2_ne : r - 2 ≠ 0 := ne_of_gt hr2_pos
  have hc_lt : c < 0 := by dsimp only [c, r]; linarith [one_lt_sqrt_traceless_of_three_le hd]
  have hq : 0 ≤ -c - c / (r - 2) := by
    rw [show -c - c / (r - 2) = (-c) * (1 + 1 / (r - 2)) by ring]
    exact mul_nonneg (by linarith) (by positivity)
  have hquad : 4 * r * c * (c - 1) = r - 2 := (traceless_quad_eq (by omega : 1 ≤ d)).2
  have hcross_pos : 0 ≤ 1 + 2 * c / (r - 2) := by
    have hinv : 0 < 1 / r := div_pos one_pos (by linarith)
    have hsqrt_lt : √(2 * (1 - 1 / r)) < r - 1 :=
      (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
    have hnum : 0 < r - 2 + 2 * c := by dsimp only [c]; linarith
    rw [show 1 + 2 * c / (r - 2) = (r - 2 + 2 * c) / (r - 2) by field_simp [hr2_ne]]
    exact div_nonneg hnum.le hr2_pos.le
  have h4 : 4 * (1 - c - c / (r - 2)) * (-c - c / (r - 2)) = (1 + 2 * c / (r - 2)) ^ 2 := by
    field_simp [hr2_ne]; linear_combination (r - 2) * hquad
  have hid := (complete_sq_of_sq_prod (by linarith) hq hcross_pos h4 x y).2
  rw [← hid]
  field_simp [hr2_ne]
  ring

private lemma sum_compl_pair_sq_ge {n : Type*} [Fintype n] [DecidableEq n]
    (hd : 3 ≤ Fintype.card n) {a : n → ℝ} (ha : ∑ k : n, a k = 0) {i j : n}
    (hj : j ∈ Finset.univ.erase i) :
    a i ^ 2 + a j ^ 2 + (a i + a j) ^ 2 / ((Fintype.card n : ℝ) - 2) ≤ ∑ k : n, a k ^ 2 := by
  let s : Finset n := (Finset.univ.erase i).erase j
  have hcard_s : s.card = Fintype.card n - 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]
    omega
  have hcard_real : (s.card : ℝ) = (Fintype.card n : ℝ) - 2 := by
    rw [hcard_s]
    exact Nat.cast_sub (by omega : 2 ≤ Fintype.card n)
  have hr2_pos : 0 < (Fintype.card n : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ (Fintype.card n : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hsplit (f : n → ℝ) : ∑ k : n, f k = f i + f j + ∑ k ∈ s, f k := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f hj, ← add_assoc]
  have hsum_s : ∑ k ∈ s, a k = -(a i + a j) := by linarith [hsplit a, ha]
  have hcheb : (∑ k ∈ s, a k) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, a k ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [hsum_s, hcard_real] at hcheb
  have hdiv : (a i + a j) ^ 2 / ((Fintype.card n : ℝ) - 2) ≤ ∑ k ∈ s, a k ^ 2 :=
    (div_le_iff₀ hr2_pos).mpr (by linarith)
  rw [hsplit (fun k ↦ a k ^ 2)]
  linarith

private lemma relaxationFunctional_diagonal_real_bounds_of_sum_eq_zero {n : Type*} [Fintype n]
    [Nonempty n] [DecidableEq n] {a : n → ℝ} (ha : ∑ k : n, a k = 0) (B : Matrix n n ℂ) :
    ((1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) *
        ‖diagonal fun i ↦ (a i : ℂ)‖ ^ 2 * ‖B‖ ^ 2 ≤
      relaxationFunctional (diagonal fun i ↦ (a i : ℂ)) B ∧
    relaxationFunctional (diagonal fun i ↦ (a i : ℂ)) B ≤
      ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) *
        ‖diagonal fun i ↦ (a i : ℂ)‖ ^ 2 * ‖B‖ ^ 2 := by
  have hd_pos : 1 ≤ Fintype.card n := Fintype.card_pos
  rcases lt_trichotomy (Fintype.card n) 2 with hd1 | hd2 | hd3
  · have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have htr : (diagonal fun i ↦ (a i : ℂ)).trace = 0 := by
      rw [trace_diagonal, ← Complex.ofReal_sum, ha, Complex.ofReal_zero]
    simp [eq_zero_of_trace_eq_zero_of_subsingleton htr]
  · have hr2 : (Fintype.card n : ℝ) = 2 := by exact_mod_cast hd2
    have hsqrt1 : √(2 * (1 - 1 / (Fintype.card n : ℝ))) = 1 := by rw [hr2]; norm_num
    rw [hsqrt1, frobenius_norm_sq_diagonal_ofReal, frobenius_norm_sq_eq_sum_swap,
      relaxationFunctional_diagonal_real]
    have hpair_eq (i j : n) (hj : j ∈ Finset.univ.erase i) :
        a i ^ 2 - a i * a j = ∑ k : n, a k ^ 2 := by
      have hij : j ≠ i := Finset.ne_of_mem_erase hj
      have huniv : ({i, j} : Finset n) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp [Finset.card_pair hij.symm, hd2])
      have hsum0 : a i + a j = 0 := by rw [← Finset.sum_pair hij.symm, huniv, ha]
      have hsum_sq : a i ^ 2 + a j ^ 2 = ∑ k : n, a k ^ 2 := by
        rw [← Finset.sum_pair (f := fun k ↦ a k ^ 2) hij.symm, huniv]
      rw [← hsum_sq, show a j = -a i by linarith]
      ring
    have hr_simp : ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * (a i ^ 2 - a i * a j) =
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * (∑ k : n, a k ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by rw [hpair_eq i j hj]
    rw [hr_simp]
    refine ⟨?_, ?_⟩
    · rw [show ((1 - 1) / 2 : ℝ) * (∑ i : n, a i ^ 2) * (∑ i : n, ∑ j : n, ‖B j i‖ ^ 2) = 0 by
        ring]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have h1 := weighted_erase_le zero_le_one a B (f := fun _ _ ↦ ∑ k : n, a k ^ 2)
        fun _ _ _ ↦ le_rfl
      simpa only [one_mul, show ((1 + 1) / 2 : ℝ) = 1 by norm_num] using h1
  · have hd_ge3 : 3 ≤ Fintype.card n := by omega
    let r : ℝ := (Fintype.card n : ℝ)
    let c_hi : ℝ := (1 + √(2 * (1 - 1 / r))) / 2
    let c_lo : ℝ := (1 - √(2 * (1 - 1 / r))) / 2
    have hc_hi_pos : 0 ≤ c_hi := by
      dsimp only [c_hi, r]; linarith [one_lt_sqrt_traceless_of_three_le hd_ge3]
    have hc_lo_neg : 0 ≤ -c_lo := by
      dsimp only [c_lo, r]; linarith [one_lt_sqrt_traceless_of_three_le hd_ge3]
    rw [frobenius_norm_sq_diagonal_ofReal, frobenius_norm_sq_eq_sum_swap,
      relaxationFunctional_diagonal_real]
    let f : n → n → ℝ := fun i j ↦ a i ^ 2 + a j ^ 2 + (a i + a j) ^ 2 / (r - 2)
    constructor
    · have hlo := weighted_erase_le hc_lo_neg a B (f := f) fun _ _ hj ↦
        sum_compl_pair_sq_ge hd_ge3 ha hj
      have hsq_sum : 0 ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i,
          ‖B j i‖ ^ 2 *
            ((1 - c_lo) * a i ^ 2 + (-c_lo) * a j ^ 2 - a i * a j +
              (-c_lo) * ((a i + a j) ^ 2 / (r - 2))) := by
        refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
        rw [traceless_lower_complete_sq hd_ge3 (a i) (a j)]
        positivity
      have hcomb : ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * (a i ^ 2 - a i * a j) +
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * ((-c_lo) * f i j) =
          ∑ i : n, ∑ j ∈ Finset.univ.erase i,
            ‖B j i‖ ^ 2 * ((1 - c_lo) * a i ^ 2 + (-c_lo) * a j ^ 2 - a i * a j +
              (-c_lo) * ((a i + a j) ^ 2 / (r - 2))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; ring
      change c_lo * (∑ i : n, a i ^ 2) * (∑ i : n, ∑ j : n, ‖B j i‖ ^ 2) ≤ _
      linarith
    · have hhi := weighted_erase_le hc_hi_pos a B (f := f) fun _ _ hj ↦
        sum_compl_pair_sq_ge hd_ge3 ha hj
      have hsq_sum : 0 ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i,
          ‖B j i‖ ^ 2 *
            ((c_hi - 1) * a i ^ 2 + c_hi * a j ^ 2 + a i * a j +
              c_hi * ((a i + a j) ^ 2 / (r - 2))) := by
        refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
        rw [traceless_upper_complete_sq hd_ge3 (a i) (a j)]
        positivity
      have hcomb : ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * (c_hi * f i j) -
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * (a i ^ 2 - a i * a j) =
          ∑ i : n, ∑ j ∈ Finset.univ.erase i,
            ‖B j i‖ ^ 2 * ((c_hi - 1) * a i ^ 2 + c_hi * a j ^ 2 + a i * a j +
              c_hi * ((a i + a j) ^ 2 / (r - 2))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; ring
      change _ ≤ c_hi * (∑ i : n, a i ^ 2) * (∑ i : n, ∑ j : n, ‖B j i‖ ^ 2)
      linarith

end SubsingletonAndAlgebra

/-! ### 2. Traceless Hermitian and Arbitrary Bounds, and Two-Level Specialization -/

section TracelessMainBounds

/-- Two-sided sharp bounds on `relaxationFunctional` for Hermitian traceless matrices `A`
over a nonempty finite index type `n`. -/
theorem relaxationFunctional_bounds_of_trace_eq_zero_of_isHermitian {n : Type*} [Fintype n]
    [Nonempty n] {A : Matrix n n ℂ} (hA_herm : A.IsHermitian) (hA_tr : A.trace = 0)
    (B : Matrix n n ℂ) :
    ((1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤
        relaxationFunctional A B ∧
      relaxationFunctional A B ≤
        ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  obtain ⟨a, B', hr, hAn, hBn, hsum_tr⟩ := exists_diagonal_real_of_isHermitian hA_herm B
  have ha : ∑ i : n, a i = 0 := by
    rw [hA_tr] at hsum_tr
    exact Complex.ofReal_injective (by simpa using hsum_tr)
  rw [hr, hAn, hBn]
  exact relaxationFunctional_diagonal_real_bounds_of_sum_eq_zero ha B'

/-- Sharp lower bound on `relaxationFunctional` for Hermitian traceless matrices `A` over a
nonempty finite index type `n`. -/
theorem relaxationFunctional_ge_of_trace_eq_zero_of_isHermitian {n : Type*} [Fintype n]
    [Nonempty n] {A : Matrix n n ℂ} (hA_herm : A.IsHermitian) (hA_tr : A.trace = 0)
    (B : Matrix n n ℂ) :
    ((1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤
      relaxationFunctional A B :=
  (relaxationFunctional_bounds_of_trace_eq_zero_of_isHermitian hA_herm hA_tr B).1

/-- Sharp upper bound on `relaxationFunctional` for Hermitian traceless matrices `A` over a
nonempty finite index type `n`. -/
theorem relaxationFunctional_le_of_trace_eq_zero_of_isHermitian {n : Type*} [Fintype n]
    [Nonempty n] {A : Matrix n n ℂ} (hA_herm : A.IsHermitian) (hA_tr : A.trace = 0)
    (B : Matrix n n ℂ) :
    relaxationFunctional A B ≤
      ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  (relaxationFunctional_bounds_of_trace_eq_zero_of_isHermitian hA_herm hA_tr B).2

/-- **Sharp traceless two-sided bounds** on `relaxationFunctional`: for any nonempty finite
index type `n`, any traceless matrix `A : Matrix n n ℂ`, and any `B : Matrix n n ℂ`,
$$\frac{1 - \sqrt{2(1 - 1 / n)}}{2} \|A\|^2 \|B\|^2 \le r(A, B)
  \le \frac{1 + \sqrt{2(1 - 1 / n)}}{2} \|A\|^2 \|B\|^2.$$ -/
theorem relaxationFunctional_bounds_of_trace_eq_zero {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.trace = 0) (B : Matrix n n ℂ) :
    ((1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤
        relaxationFunctional A B ∧
      relaxationFunctional A B ≤
        ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  cartesian_lift_bounds
    (relaxationFunctional_bounds_of_trace_eq_zero_of_isHermitian (isHermitian_hermitianPart A)
      (trace_hermitianPart_eq_zero_of_trace_eq_zero hA) B)
    (relaxationFunctional_bounds_of_trace_eq_zero_of_isHermitian
      (isHermitian_skewHermitianPart A)
      (trace_skewHermitianPart_eq_zero_of_trace_eq_zero hA) B)

/-- **Sharp traceless lower bound** on `relaxationFunctional` over a nonempty finite index
type `n`. -/
theorem relaxationFunctional_ge_of_trace_eq_zero {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.trace = 0) (B : Matrix n n ℂ) :
    ((1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤
      relaxationFunctional A B :=
  (relaxationFunctional_bounds_of_trace_eq_zero hA B).1

/-- **Sharp traceless upper bound** on `relaxationFunctional` over a nonempty finite index
type `n`. -/
theorem relaxationFunctional_le_of_trace_eq_zero {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.trace = 0) (B : Matrix n n ℂ) :
    relaxationFunctional A B ≤
      ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  (relaxationFunctional_bounds_of_trace_eq_zero hA B).2

/-- Two-dimensional specialization of the traceless bounds: when `Fintype.card n = 2` and
`A.trace = 0`, `0 ≤ relaxationFunctional A B ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem relaxationFunctional_bounds_of_trace_eq_zero_of_card_eq_two {n : Type*} [Fintype n]
    (hn : Fintype.card n = 2) {A : Matrix n n ℂ} (hA : A.trace = 0) (B : Matrix n n ℂ) :
    0 ≤ relaxationFunctional A B ∧ relaxationFunctional A B ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hb := relaxationFunctional_bounds_of_trace_eq_zero hA B
  have hr2 : (Fintype.card n : ℝ) = 2 := by exact_mod_cast hn
  have hsqrt : √(2 * (1 - 1 / (2 : ℝ))) = 1 := by norm_num
  rw [hr2, hsqrt] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Two-by-two specialization of the traceless bounds on `Matrix (Fin 2) (Fin 2) ℂ`: when
`A.trace = 0`, `0 ≤ relaxationFunctional A B ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem relaxationFunctional_bounds_fin_two_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.trace = 0) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ relaxationFunctional A B ∧ relaxationFunctional A B ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  relaxationFunctional_bounds_of_trace_eq_zero_of_card_eq_two (Fintype.card_fin 2) hA B

end TracelessMainBounds

/-! ### 3. Traceless Sharpness Witnesses and Optimality -/

section TracelessSharpness

private lemma traceless_two_profile {n : Type*} [Fintype n] [DecidableEq n]
    (hd2 : Fintype.card n = 2) {i₁ i₂ : n} (hij : i₁ ≠ i₂) :
    let a : n → ℝ := fun k ↦ if k = i₁ then 1 else -1
    let A : Matrix n n ℂ := diagonal fun i ↦ (a i : ℂ)
    A ≠ 0 ∧ A.IsHermitian ∧ A.trace = 0 ∧ ‖A‖ ^ 2 = 2 := by
  intro a A
  have huniv : ({i₁, i₂} : Finset n) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [Finset.card_pair hij, hd2])
  have ha₁ : a i₁ = 1 := by simp [a]
  have ha₂ : a i₂ = -1 := by simp [a, hij.symm]
  have htr : A.trace = 0 := by
    dsimp only [A]
    rw [trace_diagonal, ← Complex.ofReal_sum, ← huniv, Finset.sum_pair hij, ha₁, ha₂]
    norm_num
  have hAn : ‖A‖ ^ 2 = 2 := by
    dsimp only [A]
    rw [frobenius_norm_sq_diagonal_ofReal, ← huniv, Finset.sum_pair (f := fun k ↦ a k ^ 2) hij,
      ha₁, ha₂]
    norm_num
  exact ⟨diagonal_real_ne_zero_of_apply_ne_zero (i₀ := i₁) (by rw [ha₁]; exact one_ne_zero),
    isHermitian_diagonal_real a, htr, hAn⟩

private lemma traceless_three_le_profile {n : Type*} [Fintype n] [DecidableEq n]
    (hd : 3 ≤ Fintype.card n) {i₁ i₂ : n} (hij : i₁ ≠ i₂) (x y : ℝ) (hx : x ≠ 0) :
    let r : ℝ := (Fintype.card n : ℝ)
    let a : n → ℝ := fun k ↦ if k = i₁ then x else if k = i₂ then y else -(x + y) / (r - 2)
    let A : Matrix n n ℂ := diagonal fun i ↦ (a i : ℂ)
    let B : Matrix n n ℂ := Matrix.single i₂ i₁ 1
    A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧ A.trace = 0 ∧
      ‖A‖ ^ 2 = x ^ 2 + y ^ 2 + (x + y) ^ 2 / (r - 2) ∧ ‖B‖ ^ 2 = 1 ∧
      relaxationFunctional A B = x ^ 2 - x * y := by
  intro r a A B
  have h3 : (3 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hd
  have hr2_ne : r - 2 ≠ 0 := by linarith
  let s : Finset n := (Finset.univ.erase i₁).erase i₂
  have hj_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₂⟩
  have hcard_s : (s.card : ℝ) = r - 2 := by
    have hcs : s.card = Fintype.card n - 2 := by
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
        Finset.card_univ]
      omega
    rw [hcs]
    exact Nat.cast_sub (by omega : 2 ≤ Fintype.card n)
  have ha₁ : a i₁ = x := by simp [a]
  have ha₂ : a i₂ = y := by simp [a, hij.symm]
  have ha_s (k : n) (hk : k ∈ s) : a k = -(x + y) / (r - 2) := by
    have hk2 : k ≠ i₂ := (Finset.mem_erase.mp hk).1
    have hk1 : k ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [a, hk1, hk2]
  have hsplit (f : n → ℝ) : ∑ k : n, f k = f i₁ + f i₂ + ∑ k ∈ s, f k := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₁),
      ← Finset.add_sum_erase (Finset.univ.erase i₁) f hj_mem, ← add_assoc]
  have hsum_a : ∑ k : n, a k = 0 := by
    rw [hsplit a, ha₁, ha₂, Finset.sum_congr rfl fun k hk ↦ ha_s k hk, Finset.sum_const,
      nsmul_eq_mul, hcard_s]
    field_simp [hr2_ne]
    ring
  have hsum_sq : ∑ k : n, a k ^ 2 = x ^ 2 + y ^ 2 + (x + y) ^ 2 / (r - 2) := by
    rw [hsplit (fun k ↦ a k ^ 2), ha₁, ha₂,
      Finset.sum_congr rfl fun k hk ↦ congrArg (· ^ 2) (ha_s k hk), Finset.sum_const,
      nsmul_eq_mul, hcard_s]
    field_simp [hr2_ne]
  have htr : A.trace = 0 := by
    dsimp only [A]
    rw [trace_diagonal, ← Complex.ofReal_sum, hsum_a, Complex.ofReal_zero]
  refine ⟨diagonal_real_ne_zero_of_apply_ne_zero (i₀ := i₁) (by rw [ha₁]; exact hx),
    single_one_ne_zero i₂ i₁, isHermitian_diagonal_real a, htr,
    (frobenius_norm_sq_diagonal_ofReal a).trans hsum_sq,
    frobenius_norm_sq_single_one_complex i₂ i₁, ?_⟩
  rw [relaxationFunctional_diagonal_real_single_one hij.symm a, ha₁, ha₂]

/-- On any nontrivial finite index type, there exist nonzero matrices `A, B` with `A` Hermitian
and traceless attaining the traceless upper bound
`relaxationFunctional A B = ((1 + √(2 * (1 - 1 / n))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem exists_isHermitian_trace_eq_zero_ne_zero_relaxationFunctional_eq_upper {n : Type*}
    [Fintype n] [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧ A.trace = 0 ∧
        relaxationFunctional A B =
          ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  obtain ⟨i₁, i₂, hij⟩ := exists_pair_ne n
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.one_lt_card (α := n))) with hd2 | hd3
  · obtain ⟨hA_ne, hA_herm, htr, hAn⟩ := traceless_two_profile hd2.symm hij
    refine ⟨_, Matrix.single i₂ i₁ 1, hA_ne, single_one_ne_zero i₂ i₁, hA_herm, htr, ?_⟩
    have hr2 : (Fintype.card n : ℝ) = 2 := by exact_mod_cast hd2.symm
    rw [relaxationFunctional_diagonal_real_single_one hij.symm, hAn,
      frobenius_norm_sq_single_one_complex, hr2]
    simp [hij.symm]
    norm_num
  · have hd_ge3 : 3 ≤ Fintype.card n := by omega
    let r : ℝ := (Fintype.card n : ℝ)
    let c : ℝ := (1 + √(2 * (1 - 1 / r))) / 2
    let u : ℝ := √(c + c / (r - 2))
    let v : ℝ := √(c + c / (r - 2) - 1)
    have hr3 : (3 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hd_ge3
    have hc_gt : 1 < c := by dsimp only [c, r]; linarith [one_lt_sqrt_traceless_of_three_le hd_ge3]
    have hdiv : 0 < c / (r - 2) := div_pos (by linarith) (by linarith)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
    obtain ⟨hA_ne, hB_ne, hA_herm, hA_tr, hAn, hBn, hr⟩ :=
      traceless_three_le_profile hd_ge3 hij u (-v) (ne_of_gt hu_pos)
    refine ⟨_, _, hA_ne, hB_ne, hA_herm, hA_tr, ?_⟩
    rw [hr, hAn, hBn, mul_one]
    have hgap := traceless_upper_complete_sq hd_ge3 u (-v)
    have hzero : (v * u + u * (-v)) ^ 2 = 0 := by ring
    dsimp only [u, v, c, r] at hzero
    dsimp only [r, c] at hgap ⊢
    rw [hzero] at hgap
    linarith

/-- On any nontrivial finite index type, there exist nonzero matrices `A, B` with `A` Hermitian
and traceless attaining the traceless lower bound
`relaxationFunctional A B = ((1 - √(2 * (1 - 1 / n))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem exists_isHermitian_trace_eq_zero_ne_zero_relaxationFunctional_eq_lower {n : Type*}
    [Fintype n] [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.IsHermitian ∧ A.trace = 0 ∧
        relaxationFunctional A B =
          ((1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  obtain ⟨i₁, i₂, hij⟩ := exists_pair_ne n
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.one_lt_card (α := n))) with hd2 | hd3
  · obtain ⟨hA_ne, hA_herm, htr, _⟩ := traceless_two_profile hd2.symm hij
    refine ⟨_, Matrix.single i₁ i₁ 1, hA_ne, single_one_ne_zero i₁ i₁, hA_herm, htr, ?_⟩
    have hr0 : relaxationFunctional
        (diagonal fun i : n ↦ (((if i = i₁ then (1 : ℝ) else -1) : ℝ) : ℂ))
        (Matrix.single i₁ i₁ 1) = 0 := by
      rw [relaxationFunctional_diagonal_real]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      by_cases hii₁ : i = i₁
      · subst hii₁; simp [hji.symm]
      · simp [Ne.symm hii₁]
    have hr2 : (Fintype.card n : ℝ) = 2 := by exact_mod_cast hd2.symm
    rw [hr0, hr2]
    norm_num
  · have hd_ge3 : 3 ≤ Fintype.card n := by omega
    let r : ℝ := (Fintype.card n : ℝ)
    let c : ℝ := (1 - √(2 * (1 - 1 / r))) / 2
    let u : ℝ := √(-c - c / (r - 2))
    let v : ℝ := √(1 - c - c / (r - 2))
    have hr3 : (3 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hd_ge3
    have hr2_pos : 0 < r - 2 := by linarith
    have hc_lt : c < 0 := by dsimp only [c, r]; linarith [one_lt_sqrt_traceless_of_three_le hd_ge3]
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by
      rw [show -c - c / (r - 2) = (-c) * (1 + 1 / (r - 2)) by ring]
      exact mul_pos (by linarith) (by positivity))
    obtain ⟨hA_ne, hB_ne, hA_herm, hA_tr, hAn, hBn, hr⟩ :=
      traceless_three_le_profile hd_ge3 hij u v (ne_of_gt hu_pos)
    refine ⟨_, _, hA_ne, hB_ne, hA_herm, hA_tr, ?_⟩
    rw [hr, hAn, hBn, mul_one]
    have hgap := traceless_lower_complete_sq hd_ge3 u v
    have hzero : (v * u - u * v) ^ 2 = 0 := by ring
    dsimp only [u, v, c, r] at hzero
    dsimp only [r, c] at hgap ⊢
    rw [hzero] at hgap
    linarith

/-- Nonzero sharpness witness for the traceless upper bound over general traceless matrices when
`n` is nontrivial. -/
theorem exists_trace_eq_zero_ne_zero_relaxationFunctional_eq_upper {n : Type*} [Fintype n]
    [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.trace = 0 ∧
        relaxationFunctional A B =
          ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨A, B, hA_ne, hB_ne, _, htr, heq⟩ :=
    exists_isHermitian_trace_eq_zero_ne_zero_relaxationFunctional_eq_upper (n := n)
  exact ⟨A, B, hA_ne, hB_ne, htr, heq⟩

/-- Nonzero sharpness witness for the traceless lower bound over general traceless matrices when
`n` is nontrivial. -/
theorem exists_trace_eq_zero_ne_zero_relaxationFunctional_eq_lower {n : Type*} [Fintype n]
    [Nontrivial n] :
    ∃ A B : Matrix n n ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.trace = 0 ∧
        relaxationFunctional A B =
          ((1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨A, B, hA_ne, hB_ne, _, htr, heq⟩ :=
    exists_isHermitian_trace_eq_zero_ne_zero_relaxationFunctional_eq_lower (n := n)
  exact ⟨A, B, hA_ne, hB_ne, htr, heq⟩

/-- Optimality (`IsLeast`) of the traceless upper constant `(1 + √(2 * (1 - 1 / n))) / 2` over
Hermitian traceless matrices when `n` is nontrivial. -/
theorem isLeast_relaxationFunctional_isHermitian_trace_eq_zero_upper_const {n : Type*} [Fintype n]
    [Nontrivial n] :
    IsLeast
      {c : ℝ | ∀ A B : Matrix n n ℂ, A.IsHermitian ∧ A.trace = 0 →
        relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2}
      ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) :=
  isLeast_const_of_witness
    (fun _ B ⟨hAh, hAtr⟩ ↦ relaxationFunctional_le_of_trace_eq_zero_of_isHermitian hAh hAtr B)
    (let ⟨A, B, hA, hB, hAh, hAtr, heq⟩ :=
      exists_isHermitian_trace_eq_zero_ne_zero_relaxationFunctional_eq_upper (n := n)
     ⟨A, B, hA, hB, ⟨hAh, hAtr⟩, heq⟩)

/-- Optimality (`IsGreatest`) of the traceless lower constant `(1 - √(2 * (1 - 1 / n))) / 2` over
Hermitian traceless matrices when `n` is nontrivial. -/
theorem isGreatest_relaxationFunctional_isHermitian_trace_eq_zero_lower_const {n : Type*}
    [Fintype n] [Nontrivial n] :
    IsGreatest
      {c : ℝ | ∀ A B : Matrix n n ℂ, A.IsHermitian ∧ A.trace = 0 →
        c * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B}
      ((1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) :=
  isGreatest_const_of_witness
    (fun _ B ⟨hAh, hAtr⟩ ↦ relaxationFunctional_ge_of_trace_eq_zero_of_isHermitian hAh hAtr B)
    (let ⟨A, B, hA, hB, hAh, hAtr, heq⟩ :=
      exists_isHermitian_trace_eq_zero_ne_zero_relaxationFunctional_eq_lower (n := n)
     ⟨A, B, hA, hB, ⟨hAh, hAtr⟩, heq⟩)

/-- Optimality (`IsLeast`) of the traceless upper constant `(1 + √(2 * (1 - 1 / n))) / 2` over all
traceless matrices when `n` is nontrivial. -/
theorem isLeast_relaxationFunctional_trace_eq_zero_upper_const {n : Type*} [Fintype n]
    [Nontrivial n] :
    IsLeast
      {c : ℝ | ∀ A B : Matrix n n ℂ, A.trace = 0 →
        relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2}
      ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) :=
  isLeast_const_of_witness (fun _ B hAtr ↦ relaxationFunctional_le_of_trace_eq_zero hAtr B)
    exists_trace_eq_zero_ne_zero_relaxationFunctional_eq_upper

/-- Optimality (`IsGreatest`) of the traceless lower constant `(1 - √(2 * (1 - 1 / n))) / 2` over
all traceless matrices when `n` is nontrivial. -/
theorem isGreatest_relaxationFunctional_trace_eq_zero_lower_const {n : Type*} [Fintype n]
    [Nontrivial n] :
    IsGreatest
      {c : ℝ | ∀ A B : Matrix n n ℂ, A.trace = 0 →
        c * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B}
      ((1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) :=
  isGreatest_const_of_witness (fun _ B hAtr ↦ relaxationFunctional_ge_of_trace_eq_zero hAtr B)
    exists_trace_eq_zero_ne_zero_relaxationFunctional_eq_lower

/-- On a nonempty subsingleton index type, `(1 + √(2 * (1 - 1 / n))) / 2` (which equals `1 / 2`)
is not the least upper constant for `relaxationFunctional` over traceless `A`, since `0` belongs
to the feasible constant set while `0 < 1 / 2`. -/
theorem not_isLeast_relaxationFunctional_trace_eq_zero_upper_const_of_subsingleton {n : Type*}
    [Fintype n] [Subsingleton n] [Nonempty n] :
    ¬ IsLeast
      {c : ℝ | ∀ A B : Matrix n n ℂ, A.trace = 0 →
        relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2}
      ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) := by
  intro h
  have h0 : (0 : ℝ) ∈
      {c : ℝ | ∀ A B : Matrix n n ℂ, A.trace = 0 →
        relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2} := by
    intro A B _
    rw [relaxationFunctional_eq_zero_of_subsingleton]
    simp
  have hle := h.2 h0
  have hcard : Fintype.card n = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) Fintype.card_pos
  have hr1 : (Fintype.card n : ℝ) = 1 := by exact_mod_cast hcard
  rw [hr1] at hle
  norm_num at hle

/-- On a nonempty subsingleton index type, `(1 - √(2 * (1 - 1 / n))) / 2` (which equals `1 / 2`)
is not the greatest lower constant for `relaxationFunctional` over traceless `A`, since `1` belongs
to the feasible constant set (as `A.trace = 0` forces `A = 0`) while `1 / 2 < 1`. -/
theorem not_isGreatest_relaxationFunctional_trace_eq_zero_lower_const_of_subsingleton {n : Type*}
    [Fintype n] [Subsingleton n] [Nonempty n] :
    ¬ IsGreatest
      {c : ℝ | ∀ A B : Matrix n n ℂ, A.trace = 0 →
        c * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B}
      ((1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2) := by
  intro h
  have h1 : (1 : ℝ) ∈
      {c : ℝ | ∀ A B : Matrix n n ℂ, A.trace = 0 →
        c * ‖A‖ ^ 2 * ‖B‖ ^ 2 ≤ relaxationFunctional A B} := by
    intro A B hAtr
    rw [eq_zero_of_trace_eq_zero_of_subsingleton hAtr]
    simp [relaxationFunctional_eq_zero_of_subsingleton]
  have hle := h.2 h1
  have hcard : Fintype.card n = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) Fintype.card_pos
  have hr1 : (Fintype.card n : ℝ) = 1 := by exact_mod_cast hcard
  rw [hr1] at hle
  norm_num at hle

end TracelessSharpness

/-! ### 4. Strict Tightness and $n \to \infty$ Asymptotics -/

section TightnessAndAsymptotics

private lemma sqrt_traceless_lt_sqrt_two {n : Type*} [Fintype n] [Nonempty n] :
    √(2 * (1 - 1 / (Fintype.card n : ℝ))) < √2 := by
  have hd_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hinv_pos : 0 < 1 / (Fintype.card n : ℝ) := div_pos one_pos hd_pos
  have hinv_le1 : 1 / (Fintype.card n : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hd_ge1
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- For every nonempty finite index type `n`, the traceless lower bound constant
`(1 - √(2 * (1 - 1 / n))) / 2` is strictly larger than the general lower bound constant
`(1 - √2) / 2`. -/
theorem relaxationGeneralLower_lt_tracelessLower {n : Type*} [Fintype n] [Nonempty n] :
    (1 - √2) / 2 < (1 - √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2 := by
  linarith [sqrt_traceless_lt_sqrt_two (n := n)]

/-- For every nonempty finite index type `n`, the traceless upper bound constant
`(1 + √(2 * (1 - 1 / n))) / 2` is strictly smaller than the general upper bound constant
`(1 + √2) / 2`. -/
theorem relaxationTracelessUpper_lt_generalUpper {n : Type*} [Fintype n] [Nonempty n] :
    (1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / 2 < (1 + √2) / 2 := by
  linarith [sqrt_traceless_lt_sqrt_two (n := n)]

/-- The sharp general upper bound constant `(1 + √2) / 2` is strictly smaller than the
Böttcher–Wenzel upper bound constant `√2`. -/
theorem relaxationGeneralUpper_lt_sqrt_two :
    (1 + √2) / 2 < √2 := by
  linarith [one_lt_sqrt_two]

private lemma tendsto_tracelessConst_aux (s : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ (1 + s * √(2 * (1 - 1 / (m : ℝ)))) / 2)
      Filter.atTop (nhds ((1 + s * √2) / 2)) := by
  have hcont : Continuous (fun x : ℝ ↦ (1 + s * √(2 * (1 - x))) / 2) := by fun_prop
  have hlim := (hcont.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  rw [show (1 + s * √(2 * (1 - (0 : ℝ)))) / 2 = (1 + s * √2) / 2 by norm_num] at hlim
  exact hlim

/-- As the dimension `m → ∞`, the traceless upper bound constant `(1 + √(2 * (1 - 1 / m))) / 2`
converges to the general upper bound constant `(1 + √2) / 2`. -/
theorem tendsto_relaxationTracelessUpper_atTop :
    Filter.Tendsto (fun m : ℕ ↦ (1 + √(2 * (1 - 1 / (m : ℝ)))) / 2)
      Filter.atTop (nhds ((1 + √2) / 2)) := by
  simpa only [one_mul] using tendsto_tracelessConst_aux 1

/-- As the dimension `m → ∞`, the traceless lower bound constant `(1 - √(2 * (1 - 1 / m))) / 2`
converges to the general lower bound constant `(1 - √2) / 2`. -/
theorem tendsto_relaxationTracelessLower_atTop :
    Filter.Tendsto (fun m : ℕ ↦ (1 - √(2 * (1 - 1 / (m : ℝ)))) / 2)
      Filter.atTop (nhds ((1 - √2) / 2)) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using tendsto_tracelessConst_aux (-1)

end TightnessAndAsymptotics

end Papers.arxiv_2106_08016
