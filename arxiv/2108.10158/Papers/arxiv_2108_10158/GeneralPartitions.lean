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

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2108_10158.Basic
public import Papers.arxiv_2108_10158.DiscreteTransforms
public import TauCeti.Probability.Distributions.Multinomial.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort

/-!
# General Ordered Alternating Partitions and Multinomial Expansions

This module formalizes Section 4 (`main.tex:858–1025`) and Proposition 2
(`Eq. (22)`) of Pavle Saksida's *Nonlinear Fourier transform and probability distributions*
(`arXiv:2108.10158v1`).

## Main declarations

* `Papers.arxiv_2108_10158.parity`, `oddCount`, `alt`, `AP`: parity `p(k) = k mod 2`, odd-entry
  count `\mathrm{odd}(\vec{k})`, alternating index sum `\mathrm{alt}(\vec{k})`, and the count
  `AP_N(l, d)` of ordered alternating partitions of `l` into `d` non-distinct parts in
  `{0, ..., N - 1}`.
* `Papers.arxiv_2108_10158.alt_eq_of_even_zero`, `alt_replace_odd_one`,
  `card_piAntidiag_filter_alt_eq_AP`: Proposition 5 characterizing `\mathrm{alt}` and
  relating its fibers on the `L^1`-sphere `S^d_1` to `AP_N(l, d)`.
* `Papers.arxiv_2108_10158.dirDerivG`, `dirDerivG_eq_sum_piAntidiag`: `d`-th directional
  derivative `D^d \mathcal{G}_N[\vec{u}](n)` of Definition 2's transform `discreteG` and its
  multinomial expansion (`Eq. (19)`, `Eq. (20)`).
* `Papers.arxiv_2108_10158.inv_dft_dirDerivG`, `inv_dft_dirDerivG_simplex`: Proposition 2
  expressing the event probability `P_{\mathrm{alt}}(l)` of the multinomial
  distribution on `Convexity.StdSimplex NNReal (Fin N)` as the inverse discrete Fourier transform
  of `D^d \mathcal{G}_N[\vec{u}](n) J^{-d}` scaled by `N^{d - 1}`.
-/

public section

namespace Papers.arxiv_2108_10158

open Complex Matrix
open scoped Matrix.Norms.Operator

/-! ### Parity, Odd-Component Count, Alternating Sum, and Non-Distinct Partitions -/

/-- Parity `p(k) = k mod 2` of a natural number. -/
@[expose] def parity (k : ℕ) : ℕ :=
  k % 2

@[simp] theorem parity_zero : parity 0 = 0 := rfl
@[simp] theorem parity_one : parity 1 = 1 := rfl
@[simp] theorem parity_two_mul (m : ℕ) : parity (2 * m) = 0 := Nat.mul_mod_right 2 m
@[simp] theorem parity_two_mul_add_one (m : ℕ) : parity (2 * m + 1) = 1 := by simp [parity]

theorem parity_eq_one_iff_odd {k : ℕ} : parity k = 1 ↔ Odd k := Nat.odd_iff.symm
theorem parity_eq_zero_iff_even {k : ℕ} : parity k = 0 ↔ Even k := Nat.even_iff.symm

/-- Number of odd components in `k : Fin N → ℕ`. -/
def oddCount {N : ℕ} (k : Fin N → ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin N ↦ Odd (k j)).card

/-- The number of odd components is at most the `L¹`-norm `∑ j, k j`. -/
theorem oddCount_le_sum {N : ℕ} (k : Fin N → ℕ) :
    oddCount k ≤ ∑ j : Fin N, k j := by
  have h1 : oddCount k = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Odd (k j)), 1 := by
    simp [oddCount]
  rw [h1]
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Odd (k j)), 1
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Odd (k j)), k j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hj).2
        omega
    _ ≤ ∑ j : Fin N, k j :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- `oddCount k = ∑ j, k j` if and only if every coordinate `k j` is either `0` or `1`. -/
theorem oddCount_eq_sum_iff {N : ℕ} (k : Fin N → ℕ) :
    oddCount k = ∑ j : Fin N, k j ↔ ∀ j : Fin N, k j = 0 ∨ k j = 1 := by
  constructor
  · intro heq j
    by_contra hj
    have hge2 : 2 ≤ k j := by omega
    have hsplit : ∑ i : Fin N, k i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ Odd (k i)), k i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬Odd (k i)), k i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ k).symm
    by_cases hjodd : Odd (k j)
    · have hgt : oddCount k < ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ Odd (k i)), k i := by
        rw [oddCount, Finset.card_eq_sum_ones]
        refine Finset.sum_lt_sum (fun i hi ↦ ?_)
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjodd⟩, by omega⟩
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hi).2
        omega
      omega
    · have hodd_le : oddCount k ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ Odd (k i)), k i := by
        rw [oddCount, Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hi).2
        omega
      have heven_pos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬Odd (k i)), k i :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjodd⟩, by omega⟩
      omega
  · intro h01
    have hfilt : (Finset.univ.filter fun j : Fin N ↦ Odd (k j)) =
        Finset.univ.filter fun j : Fin N ↦ k j = 1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h01 j with h | h <;> simp [h]
    rw [oddCount, hfilt, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ k j = 1) k]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬k j = 1), k j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne1 : k j ≠ 1 := (Finset.mem_filter.mp hj).2
      rcases h01 j with h | h
      · exact h
      · exact absurd h hne1
    rw [hzero, add_zero, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun j hj ↦ ((Finset.mem_filter.mp hj).2).symm

/-- Alternating index sum `alt(k)` of the descending indices `j ∈ Fin N` where `k j` is odd. -/
@[expose] def alt : {N : ℕ} → (Fin N → ℕ) → ℕ
  | 0, _ => 0
  | M + 1, k =>
    let rest := alt (fun i : Fin M ↦ k i.castSucc)
    if parity (k (Fin.last M)) = 1 then M - rest else rest

@[simp] theorem alt_zero (k : Fin 0 → ℕ) : alt k = 0 := rfl

theorem alt_succ {M : ℕ} (k : Fin (M + 1) → ℕ) :
    alt k = if parity (k (Fin.last M)) = 1 then
      M - alt (fun i : Fin M ↦ k i.castSucc)
    else
      alt (fun i : Fin M ↦ k i.castSucc) := rfl

/-- Upper bound `alt k ≤ N - 1`. -/
theorem alt_le_pred : ∀ {N : ℕ} (k : Fin N → ℕ), alt k ≤ N - 1
  | 0, _ => le_rfl
  | M + 1, k => by
    rw [alt_succ]
    have hrest : alt (fun i : Fin M ↦ k i.castSucc) ≤ M := by
      have h := alt_le_pred (fun i : Fin M ↦ k i.castSucc)
      omega
    split_ifs <;> omega

/-- Strict upper bound `alt k < N` whenever `0 < N`. -/
theorem alt_lt {N : ℕ} (hN : 0 < N) (k : Fin N → ℕ) : alt k < N := by
  have h := alt_le_pred k
  omega

/-- Worked example 1: for `N = 6` and `k = (1, 1, 1, 1, 0, 0)`, `alt(k) = 2` and `odd(k) = 4`. -/
theorem alt_example_one : alt (![1, 1, 1, 1, 0, 0] : Fin 6 → ℕ) = 2 := by decide

/-- Worked example 1 odd-component count: `odd(1, 1, 1, 1, 0, 0) = 4`. -/
theorem oddCount_example_one : oddCount (![1, 1, 1, 1, 0, 0] : Fin 6 → ℕ) = 4 := by decide

/-- Worked example 2: for `N = 6` and `k = (0, 1, 2, 2, 3, 0)`, `alt(k) = 3` and `odd(k) = 2`. -/
theorem alt_example_two : alt (![0, 1, 2, 2, 3, 0] : Fin 6 → ℕ) = 3 := by decide

/-- Worked example 2 odd-component count: `odd(0, 1, 2, 2, 3, 0) = 2`. -/
theorem oddCount_example_two : oddCount (![0, 1, 2, 2, 3, 0] : Fin 6 → ℕ) = 2 := by decide

/-- `alt k` depends only on the componentwise parities `parity (k j)`. -/
theorem alt_congr_parity : ∀ {N : ℕ} {k₁ k₂ : Fin N → ℕ},
    (∀ j : Fin N, parity (k₁ j) = parity (k₂ j)) → alt k₁ = alt k₂
  | 0, _, _, _ => rfl
  | M + 1, k₁, k₂, h => by
    simp only [alt_succ, h (Fin.last M)]
    rw [alt_congr_parity fun i : Fin M ↦ h i.castSucc]

/-- Even components of `k` do not contribute to `alt k`. -/
theorem alt_eq_of_even_zero {N : ℕ} (k : Fin N → ℕ) :
    alt (fun j : Fin N ↦ if Even (k j) then 0 else k j) = alt k := by
  refine alt_congr_parity fun j ↦ ?_
  split_ifs with he
  · simp [parity_eq_zero_iff_even.mpr he]
  · rfl

/-- Replacing every odd component of `k` by `1` does not change `alt k`. -/
theorem alt_replace_odd_one {N : ℕ} (k : Fin N → ℕ) :
    alt (fun j : Fin N ↦ if Odd (k j) then 1 else k j) = alt k := by
  refine alt_congr_parity fun j ↦ ?_
  split_ifs with ho
  · simp [parity_eq_one_iff_odd.mpr ho]
  · rfl

private lemma sum_neg_one_pow_range (m : ℕ) :
    ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i = if parity m = 1 then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hp0 : parity (r + r) = 0 := by rw [← two_mul]; exact parity_two_mul r
      have hp1 : parity (r + r + 1) = 1 := by rw [← two_mul]; exact parity_two_mul_add_one r
      rw [hp0, hp1, ← two_mul, pow_mul]; norm_num
    · have hp1 : parity (2 * r + 1) = 1 := parity_two_mul_add_one r
      have hp0 : parity (2 * r + 1 + 1) = 0 := by
        have : 2 * r + 1 + 1 = 2 * (r + 1) := by ring
        rw [this]; exact parity_two_mul (r + 1)
      rw [hp1, hp0, pow_succ, pow_mul]; norm_num

/-- Explicit parity-weighted alternating sum formula for `alt k`. -/
theorem alt_eq_paper_sum : ∀ {N : ℕ} (k : Fin N → ℕ),
    (alt k : ℤ) =
      ∑ j : Fin N,
        (-1 : ℤ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ j < i), parity (k i)) *
          (∑ i ∈ Finset.range (k j), (-1 : ℤ) ^ i * (j : ℤ))
  | 0, _ => by simp
  | M + 1, k => by
    rw [Fin.sum_univ_castSucc, alt_succ]
    have hrest_le : alt (fun i : Fin M ↦ k i.castSucc) ≤ M := by
      have h := alt_le_pred (fun i : Fin M ↦ k i.castSucc)
      omega
    have hlast_filter :
        (Finset.univ.filter fun i : Fin (M + 1) ↦ Fin.last M < i) = ∅ := by
      ext i; simp [not_lt.mpr (Fin.le_last i)]
    have hlast_term :
        (-1 : ℤ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ Fin.last M < i), parity (k i)) *
          (∑ i ∈ Finset.range (k (Fin.last M)),
            (-1 : ℤ) ^ i * ((Fin.last M : Fin (M + 1)) : ℤ)) =
        if parity (k (Fin.last M)) = 1 then (M : ℤ) else 0 := by
      rw [hlast_filter, Finset.sum_empty, pow_zero, one_mul, ← Finset.sum_mul,
        sum_neg_one_pow_range, Fin.val_last]
      split_ifs <;> simp
    have hcast_term : ∀ j : Fin M,
        (-1 : ℤ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ j.castSucc < i),
          parity (k i)) *
          (∑ i ∈ Finset.range (k j.castSucc),
            (-1 : ℤ) ^ i * ((j.castSucc : Fin (M + 1)) : ℤ)) =
        (-1 : ℤ) ^ (parity (k (Fin.last M))) *
          ((-1 : ℤ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ j < i), parity (k i.castSucc)) *
            (∑ i ∈ Finset.range (k j.castSucc), (-1 : ℤ) ^ i * (j : ℤ))) := by
      intro j
      have hfilt :
          (Finset.univ.filter fun i : Fin (M + 1) ↦ j.castSucc < i) =
          insert (Fin.last M)
            ((Finset.univ.filter fun i : Fin M ↦ j < i).map
              ⟨Fin.castSucc, Fin.castSucc_injective M⟩) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.castSucc_lt_last]
        · intro r; simp [Fin.castSucc_lt_castSucc_iff]
      rw [hfilt, Finset.sum_insert (by simp), Finset.sum_map, pow_add, mul_assoc]
      rfl
    simp_rw [hcast_term]
    rw [← Finset.mul_sum, ← alt_eq_paper_sum (fun i : Fin M ↦ k i.castSucc), hlast_term]
    rcases Nat.mod_two_eq_zero_or_one (k (Fin.last M)) with hp0 | hp1
    · simp [parity, hp0]
    · simp [parity, hp1, Int.ofNat_sub hrest_le, sub_eq_add_neg, add_comm]

/-- Number `AP_N(l, d)` of ordered alternating partitions of `l` into `d` non-distinct parts
in `{0, ..., N - 1}`, i.e., weakly decreasing tuples `N - 1 ≥ l_1 ≥ l_2 ≥ ... ≥ l_d ≥ 0`
satisfying `∑_{j=1}^d (-1)^{j-1} l_j = l`. -/
def AP (N l d : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin d → Fin N ↦
    Antitone w ∧ ∑ j : Fin d, (-1 : ℤ) ^ (j : ℕ) * (w j : ℤ) = (l : ℤ)).card

private def antitoneTuples (N d : ℕ) : Finset (Fin d → Fin N) :=
  Finset.univ.filter fun w : Fin d → Fin N ↦ Antitone w

private def altTupleSum {N d : ℕ} (w : Fin d → Fin N) : ℤ :=
  ∑ j : Fin d, (-1 : ℤ) ^ (j : ℕ) * (w j : ℤ)

private def prependLast (M d a : ℕ) (ha : a ≤ d) (w' : Fin (d - a) → Fin M) :
    Fin d → Fin (M + 1) :=
  fun j ↦ if hj : (j : ℕ) < a then Fin.last M else (w' ⟨(j : ℕ) - a, by omega⟩).castSucc

private lemma prependLast_antitone {M d a : ℕ} (ha : a ≤ d) {w' : Fin (d - a) → Fin M}
    (hw' : Antitone w') : Antitone (prependLast M d a ha w') := by
  intro j₁ j₂ hj
  have hj_le : (j₁ : ℕ) ≤ (j₂ : ℕ) := Fin.val_fin_le.mpr hj
  simp only [prependLast]
  split_ifs with h₂ h₁ h₁
  · exact le_rfl
  · omega
  · exact Fin.le_last _
  · exact Fin.castSucc_le_castSucc_iff.mpr (hw' (Fin.mk_le_mk.mpr (by omega)))

private lemma card_fin_lt (d a : ℕ) (ha : a ≤ d) :
    (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < a).card = a := by
  have hbij : (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < a) =
      Finset.univ.image fun r : Fin a ↦ (⟨r.1, lt_of_lt_of_le r.2 ha⟩ : Fin d) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    constructor
    · intro hj
      exact ⟨⟨(j : ℕ), hj⟩, rfl⟩
    · rintro ⟨r, h⟩
      exact h ▸ r.2
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h
    exact Fin.ext (Fin.mk.inj h)

private lemma prependLast_count_last {M d a : ℕ} (ha : a ≤ d) (w' : Fin (d - a) → Fin M) :
    (Finset.univ.filter fun j : Fin d ↦ prependLast M d a ha w' j = Fin.last M).card = a := by
  have hfilt : (Finset.univ.filter fun j : Fin d ↦ prependLast M d a ha w' j = Fin.last M) =
      Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < a := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prependLast]
    by_cases hj : (j : ℕ) < a <;> simp [hj, Fin.castSucc_ne_last]
  rw [hfilt, card_fin_lt d a ha]

private lemma altTupleSum_prependLast {M d a : ℕ} (ha : a ≤ d) (w' : Fin (d - a) → Fin M) :
    altTupleSum (prependLast M d a ha w') =
      if parity a = 1 then (M : ℤ) - altTupleSum w' else altTupleSum w' := by
  let f : ℕ → ℤ := fun i ↦
    if h : i < d then (-1 : ℤ) ^ i * (prependLast M d a ha w' ⟨i, h⟩ : ℤ) else 0
  have hf_eq : altTupleSum (prependLast M d a ha w') = ∑ i ∈ Finset.range d, f i := by
    rw [← Fin.sum_univ_eq_sum_range f d, altTupleSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f, j.isLt]
  rw [hf_eq]
  have hd : d = a + (d - a) := (Nat.add_sub_of_le ha).symm
  have hsplit : ∑ i ∈ Finset.range d, f i =
      (∑ i ∈ Finset.range a, (-1 : ℤ) ^ i * (M : ℤ)) +
      (∑ r ∈ Finset.range (d - a), (-1 : ℤ) ^ (a + r) *
        (if hr : r < d - a then (w' ⟨r, hr⟩ : ℤ) else 0)) := by
    conv_lhs => rw [hd]
    rw [Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < a := Finset.mem_range.mp hi
      have hid : i < d := lt_of_lt_of_le hi_lt ha
      simp [f, hid, prependLast, hi_lt]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt : r < d - a := Finset.mem_range.mp hr
      have hard : a + r < d := by omega
      have hnot : ¬(a + r < a) := by omega
      have hidx : (⟨a + r - a, by omega⟩ : Fin (d - a)) = ⟨r, hr_lt⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [f, hard, hr_lt, ↓reduceDIte, prependLast, hnot, Fin.val_castSucc, hidx]
  have hhead : ∑ i ∈ Finset.range a, (-1 : ℤ) ^ i * (M : ℤ) =
      if parity a = 1 then (M : ℤ) else 0 := by
    rw [← Finset.sum_mul, sum_neg_one_pow_range]
    split_ifs <;> simp
  have htail : (∑ r ∈ Finset.range (d - a),
      (-1 : ℤ) ^ (a + r) * (if hr : r < d - a then (w' ⟨r, hr⟩ : ℤ) else 0)) =
      (-1 : ℤ) ^ a * altTupleSum w' := by
    let g : ℕ → ℤ := fun r ↦
      if hr : r < d - a then (-1 : ℤ) ^ r * (w' ⟨r, hr⟩ : ℤ) else 0
    have hg_eq : altTupleSum w' = ∑ r ∈ Finset.range (d - a), g r := by
      rw [← Fin.sum_univ_eq_sum_range g (d - a), altTupleSum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [g, r.isLt]
    rw [hg_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < d - a := Finset.mem_range.mp hr
    simp only [g, hr_lt, ↓reduceDIte, pow_add]
    ring
  rw [hsplit, hhead, htail]
  rcases Nat.mod_two_eq_zero_or_one a with hp0 | hp1
  · have hev : Even a := parity_eq_zero_iff_even.mp hp0
    simp [parity, hp0, hev.neg_one_pow]
  · have hodd : Odd a := parity_eq_one_iff_odd.mp hp1
    simp [parity, hp1, hodd.neg_one_pow, sub_eq_add_neg]

private lemma altTupleSum_nonneg : ∀ {M k : ℕ} (w : Fin k → Fin M),
    Antitone w → 0 ≤ altTupleSum w
  | _, 0, _, _ => by simp [altTupleSum]
  | _, 1, w, _ => by
    simp only [altTupleSum, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul]
    exact Nat.cast_nonneg _
  | M, k + 2, w, hw => by
    rw [altTupleSum, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one, neg_one_mul]
    have h01 : (w (Fin.succ 0) : ℤ) ≤ (w 0 : ℤ) :=
      Nat.cast_le.mpr (Fin.val_fin_le.mpr (hw (Fin.zero_le _)))
    have htail : 0 ≤ altTupleSum (fun i : Fin k ↦ w i.succ.succ) :=
      altTupleSum_nonneg _ fun i j hij ↦
        hw (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr hij))
    have hrest : ∑ i : Fin k, (-1 : ℤ) ^ ((i : ℕ) + 1 + 1) * (w i.succ.succ : ℤ) =
        altTupleSum (fun i : Fin k ↦ w i.succ.succ) := by
      rw [altTupleSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp : (-1 : ℤ) ^ ((i : ℕ) + 1 + 1) = (-1 : ℤ) ^ (i : ℕ) := by
        rw [pow_succ, pow_succ]; ring
      rw [hp]
    rw [hrest]
    linarith

private lemma card_antitoneTuples_filter_altTupleSum :
    ∀ (N d l : ℕ),
      ((antitoneTuples N d).filter fun w ↦ altTupleSum w = (l : ℤ)).card =
      ((Finset.piAntidiag (Finset.univ : Finset (Fin N)) d).filter fun k ↦ alt k = l).card
  | 0, 0, l => by
    have hL : antitoneTuples 0 0 = {Fin.elim0} := by
      ext w
      simp only [antitoneTuples, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
    have hR : Finset.piAntidiag (Finset.univ : Finset (Fin 0)) 0 = {0} := by
      ext k; simp [funext_iff]
    rw [hL, hR]
    by_cases hl : l = 0
    · subst hl; simp [altTupleSum]
    · have hne : (0 : ℤ) ≠ (l : ℤ) := (Int.ofNat_ne_zero.mpr hl).symm
      have hne0 : 0 ≠ l := Ne.symm hl
      simp [altTupleSum, hne, hne0]
  | 0, d + 1, l => by
    have hL : antitoneTuples 0 (d + 1) = ∅ := by
      ext w
      simp only [antitoneTuples, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      exact fun _ ↦ Fin.elim0 (w 0)
    simp [hL]
  | M + 1, d, l => by
    have hL_decomp : ((antitoneTuples (M + 1) d).filter fun w ↦ altTupleSum w = (l : ℤ)).card =
        ∑ a ∈ Finset.range (d + 1),
          ((antitoneTuples M (d - a)).filter fun w' ↦
            (if parity a = 1 then (M : ℤ) - altTupleSum w' else altTupleSum w') =
              (l : ℤ)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin d → Fin (M + 1) ↦
          (Finset.univ.filter fun j : Fin d ↦ w j = Fin.last M).card)
        (t := Finset.range (d + 1))]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        symm
        refine Finset.card_bij
          (fun w' _ ↦ prependLast M d a ha_le w')
          (fun w' hw' ↦ ?_)
          (fun w₁ _ w₂ _ h ↦ ?_)
          (fun w hw ↦ ?_)
        · simp only [Finset.mem_filter, antitoneTuples, Finset.mem_univ, true_and] at hw' ⊢
          refine ⟨⟨prependLast_antitone ha_le hw'.1, ?_⟩, prependLast_count_last ha_le w'⟩
          rw [altTupleSum_prependLast]
          exact hw'.2
        · ext r
          have hval := congr_fun h ⟨a + (r : ℕ), by omega⟩
          have hnot : ¬(a + (r : ℕ) < a) := by omega
          have hidx : (⟨a + (r : ℕ) - a, by omega⟩ : Fin (d - a)) = r := by ext; dsimp; omega
          have hval' : (w₁ r).castSucc = (w₂ r).castSucc := by
            simpa [prependLast, hnot, hidx] using hval
          exact congr_arg Fin.val (Fin.castSucc_injective M hval')
        · simp only [Finset.mem_filter, antitoneTuples, Finset.mem_univ, true_and] at hw
          obtain ⟨⟨hw_anti, hw_sum⟩, hw_card⟩ := hw
          have hset : (Finset.univ.filter fun j : Fin d ↦ w j = Fin.last M) =
              Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < a := by
            refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              by_contra hge
              have hj_lt : (j : ℕ) < d := j.isLt
              have had : a + 1 ≤ d := by omega
              have hsub : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) ≤ (j : ℕ)) ⊆
                  Finset.univ.filter fun i : Fin d ↦ w i = Fin.last M := by
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact le_antisymm (Fin.le_last _) (hj ▸ hw_anti (Fin.mk_le_mk.mpr hi))
              have hcard_le := Finset.card_le_card hsub
              have hcard_gt : a + 1 ≤
                  (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) ≤ (j : ℕ)).card := by
                have hsub2 : ((Finset.range (a + 1)).attach.image fun r ↦
                    (⟨r.1, lt_of_lt_of_le (Finset.mem_range.mp r.2) had⟩ : Fin d)) ⊆
                    Finset.univ.filter fun i : Fin d ↦ (i : ℕ) ≤ (j : ℕ) := by
                  intro i hi
                  rcases Finset.mem_image.mp hi with ⟨⟨r, hr⟩, -, rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hr_lt : r < a + 1 := Finset.mem_range.mp hr
                  omega
                calc a + 1 = ((Finset.range (a + 1)).attach.image fun r ↦
                      (⟨r.1, lt_of_lt_of_le (Finset.mem_range.mp r.2) had⟩ : Fin d)).card := by
                      rw [Finset.card_image_of_injective]
                      · simp
                      · intro r₁ r₂ h; exact Subtype.ext (Fin.mk.inj h)
                  _ ≤ (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) ≤ (j : ℕ)).card :=
                      Finset.card_le_card hsub2
              omega
            · rw [hw_card, card_fin_lt d a ha_le]
          have hnot_last : ∀ r : Fin (d - a), w ⟨a + (r : ℕ), by omega⟩ ≠ Fin.last M := by
            intro r hlast
            have hmem : (⟨a + (r : ℕ), by omega⟩ : Fin d) ∈
                Finset.univ.filter fun j : Fin d ↦ w j = Fin.last M :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
            rw [hset] at hmem
            have hlt_a : a + (r : ℕ) < a := (Finset.mem_filter.mp hmem).2
            omega
          let w' : Fin (d - a) → Fin M := fun r ↦
            Fin.castPred (w ⟨a + (r : ℕ), by omega⟩) (hnot_last r)
          have hw_eq : prependLast M d a ha_le w' = w := by
            ext j
            simp only [prependLast]
            split_ifs with hj
            · have hmem : j ∈ Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < a :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
              rw [← hset] at hmem
              have hwj : w j = Fin.last M := (Finset.mem_filter.mp hmem).2
              exact congr_arg Fin.val hwj.symm
            · have hidx : (⟨a + ((j : ℕ) - a), by omega⟩ : Fin d) = j := by ext; dsimp; omega
              simp only [w', Fin.castSucc_castPred, hidx]
          refine ⟨w', ?_, hw_eq⟩
          simp only [Finset.mem_filter, antitoneTuples, Finset.mem_univ, true_and]
          refine ⟨fun r₁ r₂ hr ↦ ?_, ?_⟩
          · rw [← Fin.castSucc_le_castSucc_iff]
            simp only [w', Fin.castSucc_castPred]
            exact hw_anti (Fin.mk_le_mk.mpr (by omega))
          · rw [← altTupleSum_prependLast ha_le w', hw_eq]
            exact hw_sum
      · intro w _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (le_trans (Finset.card_filter_le _ _) (by simp)))
    have hR_decomp :
        ((Finset.piAntidiag (Finset.univ : Finset (Fin (M + 1))) d).filter
          fun k ↦ alt k = l).card =
        ∑ a ∈ Finset.range (d + 1),
          ((Finset.piAntidiag (Finset.univ : Finset (Fin M)) (d - a)).filter fun k' ↦
            (if parity a = 1 then M - alt k' else alt k') = l).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun k : Fin (M + 1) → ℕ ↦ k (Fin.last M))
        (t := Finset.range (d + 1))]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        symm
        refine Finset.card_bij
          (fun k' _ ↦ Fin.snoc (α := fun _ ↦ ℕ) k' a)
          (fun k' hk' ↦ ?_)
          (fun k₁ _ k₂ _ h ↦ ?_)
          (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ,
            implies_true, and_true] at hk' ⊢
          have hk'_sum : ∑ i : Fin M, k' i = d - a := hk'.1
          refine ⟨⟨?_, ?_⟩, by simp⟩
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            omega
          · rw [alt_succ]
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact hk'.2
        · ext i
          simpa using congr_fun h i.castSucc
        · simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ,
            implies_true, and_true] at hk
          refine ⟨fun i : Fin M ↦ k i.castSucc, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ,
              implies_true, and_true]
            have hsum : ∑ j : Fin (M + 1), k j = d := hk.1.1
            rw [Fin.sum_univ_castSucc, hk.2] at hsum
            refine ⟨by omega, ?_⟩
            have halt := hk.1.2
            rw [alt_succ, hk.2] at halt
            exact halt
          · rw [← hk.2]
            ext j
            refine Fin.lastCases ?_ ?_ j
            · exact Fin.snoc_last (α := fun _ ↦ ℕ) (k (Fin.last M)) (fun i : Fin M ↦ k i.castSucc)
            · intro i
              exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) (k (Fin.last M))
                (fun i : Fin M ↦ k i.castSucc) i
      · intro k hk
        have hk' := Finset.mem_piAntidiag.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1
        have hsum : ∑ j : Fin (M + 1), k j = d := hk'.1
        rw [Fin.sum_univ_castSucc] at hsum
        exact Finset.mem_range.mpr (by dsimp only; omega)
    rw [hL_decomp, hR_decomp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases Nat.mod_two_eq_zero_or_one a with hp0 | hp1
    · simp only [parity, hp0, zero_ne_one, ↓reduceIte]
      exact card_antitoneTuples_filter_altTupleSum M (d - a) l
    · simp only [parity, hp1, ↓reduceIte]
      by_cases hlM : l ≤ M
      · have hfiltL :
            ((antitoneTuples M (d - a)).filter fun w' ↦ (M : ℤ) - altTupleSum w' = (l : ℤ)) =
            ((antitoneTuples M (d - a)).filter fun w' ↦ altTupleSum w' = ((M - l : ℕ) : ℤ)) := by
          ext w'
          simp only [Finset.mem_filter, Int.ofNat_sub hlM]
          constructor <;> rintro ⟨hw', heq⟩ <;> exact ⟨hw', by omega⟩
        have hfiltR :
            ((Finset.piAntidiag (Finset.univ : Finset (Fin M)) (d - a)).filter
              fun k' ↦ M - alt k' = l) =
            ((Finset.piAntidiag (Finset.univ : Finset (Fin M)) (d - a)).filter
              fun k' ↦ alt k' = M - l) := by
          ext k'
          simp only [Finset.mem_filter]
          have hle : alt k' ≤ M := by
            have := alt_le_pred k'
            omega
          constructor <;> rintro ⟨hk', heq⟩ <;> exact ⟨hk', by omega⟩
        rw [hfiltL, hfiltR]
        exact card_antitoneTuples_filter_altTupleSum M (d - a) (M - l)
      · have hfiltL :
            ((antitoneTuples M (d - a)).filter
              fun w' ↦ (M : ℤ) - altTupleSum w' = (l : ℤ)) = ∅ := by
          ext w'
          simp only [Finset.mem_filter, antitoneTuples, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨hw_anti, heq⟩
          have hnonneg : 0 ≤ altTupleSum w' := altTupleSum_nonneg w' hw_anti
          omega
        have hfiltR :
            ((Finset.piAntidiag (Finset.univ : Finset (Fin M)) (d - a)).filter
              fun k' ↦ M - alt k' = l) = ∅ := by
          ext k'
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, heq⟩
          omega
        rw [hfiltL, hfiltR]
        rfl

/-- Proposition 5 (`main.tex:943–954`, part 3): the number of vectors `k` in the
`L^1`-sphere `S^d_1` with `alt k = l` equals `AP N l d`. -/
theorem card_piAntidiag_filter_alt_eq_AP (N l d : ℕ) :
    ((Finset.piAntidiag (Finset.univ : Finset (Fin N)) d).filter fun k ↦ alt k = l).card =
      AP N l d := by
  rw [← card_antitoneTuples_filter_altTupleSum N d l]
  unfold AP antitoneTuples altTupleSum
  congr 1
  ext w
  simp

/-! ### Directional Derivative `D^d \mathcal{G}_N` of Definition 2's Transform `discreteG` -/

private lemma finRange_succ_reverse (r : ℕ) :
    (List.finRange (r + 1)).reverse =
      Fin.last r :: (List.finRange r).reverse.map Fin.castSucc := by
  have h1 : List.finRange (r + 1) =
      (List.finRange r).map Fin.castSucc ++ [Fin.last r] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_finRange]
      by_cases hir : i < r
      · simp [List.getElem_append_left, hir]
      · have hi_eq : i = r := by
          simp only [List.length_finRange] at hi1
          omega
        subst hi_eq
        simp only [List.length_map, List.length_finRange, le_refl, List.getElem_append_right,
          Nat.sub_self, List.getElem_singleton]
        rfl
  rw [h1, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_reverse]

private lemma univ_finRange_sort (N : ℕ) :
    (Finset.univ : Finset (Fin N)).sort (· ≥ ·) = (List.finRange N).reverse := by
  have hperm : ((Finset.univ : Finset (Fin N)).sort (· ≥ ·)).Perm (List.finRange N).reverse :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (List.nodup_reverse.mpr (List.nodup_finRange N))).mpr fun x ↦ by simp
  have hsorted : ((Finset.univ : Finset (Fin N)).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Finset.pairwise_sort _ _
  have hrev : ((List.finRange N).reverse).Pairwise (· ≥ ·) := by
    rw [List.pairwise_reverse]
    refine List.Pairwise.imp (fun h ↦ le_of_lt h) ?_
    simp [List.pairwise_iff_getElem]
  exact hperm.eq_of_pairwise' hsorted hrev

private noncomputable def discreteGConj (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.finRange N).reverse.map fun l : Fin N ↦
    (Real.cos (u l / (N : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Real.sin (u l / (N : ℝ)) : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)).prod

private lemma discreteG_eq_E_delta_mul_discreteGConj (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    discreteG N u n = E_delta N (N : ℝ) (n : ℝ) * discreteGConj N u n := by
  rw [discreteG_eq_prod_cos_sin, univ_finRange_sort]
  rfl

/-- Directional derivative `D^d \mathcal{G}_N[\vec{u}](n) =
(d/ds)^d|_{s = 0} \mathcal{G}_N[s \vec{u}](n)` of Definition 2's transform `discreteG`. -/
noncomputable def dirDerivG (N d : ℕ) (u : Fin N → ℝ) (n : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  iteratedDeriv d (fun s : ℝ ↦ discreteG N (s • u) n) 0

private lemma iteratedDeriv_const_mul_mat :
    ∀ (d : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) {g : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
      (_hg : ContDiff ℝ d g) (x : ℝ),
      iteratedDeriv d (fun s : ℝ ↦ A * g s) x = A * iteratedDeriv d g x
  | 0, _, _, _, _ => by simp
  | d + 1, A, g, hg, x => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hcd1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 d)
    have hderiv : deriv (fun s : ℝ ↦ A * g s) = fun s : ℝ ↦ A * deriv g s := by
      funext s
      have hd : HasDerivAt g (deriv g s) s :=
        (hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt
      exact (hd.const_mul A).deriv
    exact (congrArg (fun h ↦ iteratedDeriv d h x) hderiv).trans
      (iteratedDeriv_const_mul_mat d A (contDiff_succ_iff_deriv.mp hg).2.2 x)

private lemma nat_multinomial_snoc {M d a : ℕ} (ha : a ≤ d) {k' : Fin M → ℕ}
    (hk' : ∑ i : Fin M, k' i = d - a) :
    Nat.multinomial (Finset.univ : Finset (Fin (M + 1)))
        (Fin.snoc (α := fun _ ↦ ℕ) k' a) =
      d.choose a * Nat.multinomial (Finset.univ : Finset (Fin M)) k' := by
  have hsum : ∑ j : Fin (M + 1), Fin.snoc (α := fun _ ↦ ℕ) k' a j = d := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
  have hprod : ∏ j : Fin (M + 1), Nat.factorial (Fin.snoc (α := fun _ ↦ ℕ) k' a j) =
      (∏ i : Fin M, Nat.factorial (k' i)) * Nat.factorial a := by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hpos : 0 < (∏ i : Fin M, Nat.factorial (k' i)) *
      Nat.factorial a * Nat.factorial (d - a) := by positivity
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc ((∏ i : Fin M, Nat.factorial (k' i)) * Nat.factorial a * Nat.factorial (d - a)) *
        Nat.multinomial (Finset.univ : Finset (Fin (M + 1)))
          (Fin.snoc (α := fun _ ↦ ℕ) k' a)
      = Nat.factorial (d - a) *
          ((∏ j : Fin (M + 1), Nat.factorial (Fin.snoc (α := fun _ ↦ ℕ) k' a j)) *
            Nat.multinomial (Finset.univ : Finset (Fin (M + 1)))
              (Fin.snoc (α := fun _ ↦ ℕ) k' a)) := by rw [hprod]; ring
    _ = Nat.factorial d * Nat.factorial (d - a) := by
        rw [Nat.multinomial_spec, hsum, mul_comm]
    _ = (d.choose a * (Nat.factorial a * Nat.factorial (d - a))) * Nat.factorial (d - a) := by
        rw [← mul_assoc (d.choose a), Nat.choose_mul_factorial_mul_factorial ha]
    _ = ((∏ i : Fin M, Nat.factorial (k' i)) * Nat.factorial a * Nat.factorial (d - a)) *
          (d.choose a * Nat.multinomial (Finset.univ : Finset (Fin M)) k') := by
        have hm := Nat.multinomial_spec (s := Finset.univ) (f := k')
        rw [hk'] at hm
        rw [← hm]
        ring

private lemma contDiff_prod_list
    (L : List (ℝ → Matrix (Fin 2) (Fin 2) ℂ))
    (hL : ∀ f ∈ L, ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ (L.map fun f ↦ f s).prod) := by
  induction L with
  | nil => simp [contDiff_const]
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hL f (List.mem_cons_self ..)).mul
      (ih fun g hg ↦ hL g (List.mem_cons_of_mem _ hg))

/-- Generalized Leibniz rule for a descending product of `N` smooth matrix-valued functions. -/
private lemma iteratedDeriv_prod_reverse_finRange :
    ∀ {N : ℕ} (d : ℕ) (f : Fin N → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ l : Fin N, ContDiff ℝ ⊤ (f l)) →
      iteratedDeriv d (fun s : ℝ ↦ ((List.finRange N).reverse.map fun l ↦ f l s).prod) 0 =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d,
          (Nat.multinomial (Finset.univ : Finset (Fin N)) k : ℂ) •
            ((List.finRange N).reverse.map fun l ↦ iteratedDeriv (k l) (f l) 0).prod
  | 0, d, _, _ => by
    rcases d with _ | d
    · simp
    · rw [iteratedDeriv_succ']; simp
  | M + 1, d, f, hf => by
    let L_cast : List (ℝ → Matrix (Fin 2) (Fin 2) ℂ) :=
      (List.finRange M).reverse.map fun i : Fin M ↦ f i.castSucc
    let g : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ (L_cast.map fun h ↦ h s).prod
    have hg : ContDiff ℝ ⊤ g :=
      contDiff_prod_list L_cast fun h hh ↦ by
        rcases List.mem_map.mp hh with ⟨i, _, rfl⟩
        exact hf i.castSucc
    have hprod_eq : (fun s : ℝ ↦ ((List.finRange (M + 1)).reverse.map fun l ↦ f l s).prod) =
        fun s ↦ f (Fin.last M) s * g s := by
      funext s
      simp [finRange_succ_reverse M, g, L_cast, List.map_map, Function.comp_def]
    have hcd1 : ContDiffAt ℝ d (f (Fin.last M)) 0 :=
      ((hf (Fin.last M)).of_le le_top).contDiffAt
    have hcd2 : ContDiffAt ℝ d g 0 :=
      (hg.of_le le_top).contDiffAt
    rw [hprod_eq, iteratedDeriv_fun_mul hcd1 hcd2]
    have hih : ∀ a ∈ Finset.range (d + 1),
        iteratedDeriv (d - a) g 0 =
          ∑ k' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin M)) (d - a),
            (Nat.multinomial (Finset.univ : Finset (Fin M)) k' : ℂ) •
              ((List.finRange M).reverse.map fun i : Fin M ↦
                iteratedDeriv (k' i) (f i.castSucc) 0).prod := by
      intro a _
      have hg_eq : g =
          fun s ↦ ((List.finRange M).reverse.map fun i : Fin M ↦ f i.castSucc s).prod := by
        funext s; simp [g, L_cast, List.map_map, Function.comp_def]
      rw [hg_eq]
      exact iteratedDeriv_prod_reverse_finRange (d - a) (fun i ↦ f i.castSucc)
        (fun i ↦ hf i.castSucc)
    have hsum1 :
        ∑ a ∈ Finset.range (d + 1),
          (d.choose a : Matrix (Fin 2) (Fin 2) ℂ) *
            iteratedDeriv a (f (Fin.last M)) 0 * iteratedDeriv (d - a) g 0 =
        ∑ a ∈ Finset.range (d + 1),
          ∑ k' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin M)) (d - a),
            (Nat.multinomial (Finset.univ : Finset (Fin (M + 1)))
              (Fin.snoc (α := fun _ ↦ ℕ) k' a) : ℂ) •
              ((List.finRange (M + 1)).reverse.map fun l : Fin (M + 1) ↦
                iteratedDeriv (Fin.snoc (α := fun _ ↦ ℕ) k' a l) (f l) 0).prod := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hcast_choose : (d.choose a : Matrix (Fin 2) (Fin 2) ℂ) *
          iteratedDeriv a (f (Fin.last M)) 0 * iteratedDeriv (d - a) g 0 =
          (d.choose a : ℂ) • (iteratedDeriv a (f (Fin.last M)) 0 * iteratedDeriv (d - a) g 0) := by
        rw [mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]
      rw [hcast_choose, hih a ha, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      have hk'_sum : ∑ i : Fin M, k' i = d - a := by
        simpa [Finset.mem_piAntidiag] using hk'
      rw [mul_smul_comm, nat_multinomial_snoc ha_le hk'_sum, finRange_succ_reverse M]
      simp only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
        Fin.snoc_last, Fin.snoc_castSucc, Nat.cast_mul, mul_smul]
    rw [hsum1]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun k : Fin (M + 1) → ℕ ↦ k (Fin.last M))
      (t := Finset.range (d + 1))
      (fun k hk ↦ by
        simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true] at hk
        rw [Fin.sum_univ_castSucc] at hk
        exact Finset.mem_range.mpr (by omega))]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    symm
    refine Finset.sum_bij
      (fun k' _ ↦ Fin.snoc (α := fun _ ↦ ℕ) k' a)
      (fun k' hk' ↦ ?_)
      (fun k₁ _ k₂ _ h ↦ ?_)
      (fun k hk ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ,
        implies_true, and_true] at hk' ⊢
      have hk'_sum : ∑ i : Fin M, k' i = d - a := hk'
      refine ⟨?_, by simp⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · ext i
      simpa using congr_fun h i.castSucc
    · simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ,
        implies_true, and_true] at hk
      refine ⟨fun i : Fin M ↦ k i.castSucc, ?_, ?_⟩
      · simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
        have hsum : ∑ j : Fin (M + 1), k j = d := hk.1
        rw [Fin.sum_univ_castSucc, hk.2] at hsum
        omega
      · rw [← hk.2]
        ext j
        refine Fin.lastCases ?_ ?_ j
        · exact Fin.snoc_last (α := fun _ ↦ ℕ) (k (Fin.last M)) (fun i : Fin M ↦ k i.castSucc)
        · intro i
          exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) (k (Fin.last M))
            (fun i : Fin M ↦ k i.castSucc) i

private lemma iteratedDeriv_cos_sin_zero (m : ℕ) :
    iteratedDeriv m Real.cos 0 = (if Even m then (-1 : ℝ) ^ (m / 2) else 0) ∧
    iteratedDeriv m Real.sin 0 = (if Odd m then (-1 : ℝ) ^ (m / 2) else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcos : iteratedDeriv (m + 1) Real.cos = -iteratedDeriv m Real.sin := by
      rw [iteratedDeriv_succ']
      congr 1 with x
      simp
    have hsin : iteratedDeriv (m + 1) Real.sin = iteratedDeriv m Real.cos := by
      rw [iteratedDeriv_succ']
      congr 1 with x
      simp
    rcases ih with ⟨ihc, ihs⟩
    rw [hcos, hsin, Pi.neg_apply, ihs, ihc]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hev : Even (r + r) := ⟨r, rfl⟩
      have hodd_succ : Odd (r + r + 1) := ⟨r, by ring⟩
      have hnot_even : ¬Even (r + r + 1) := Nat.not_even_iff_odd.mpr hodd_succ
      have hnot_odd : ¬Odd (r + r) := Nat.not_odd_iff_even.mpr hev
      have hdiv1 : (r + r) / 2 = r := by omega
      have hdiv2 : (r + r + 1) / 2 = r := by omega
      simp [hev, hodd_succ, hnot_even, hnot_odd, hdiv1, hdiv2]
    · have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
      have hev_succ : Even (2 * r + 1 + 1) := ⟨r + 1, by ring⟩
      have hnot_odd : ¬Odd (2 * r + 1 + 1) := Nat.not_odd_iff_even.mpr hev_succ
      have hnot_even : ¬Even (2 * r + 1) := Nat.not_even_iff_odd.mpr hodd
      have hdiv1 : (2 * r + 1) / 2 = r := by omega
      have hdiv2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      simp [hodd, hev_succ, hnot_odd, hnot_even, hdiv1, hdiv2, pow_succ']

private lemma iteratedDeriv_ofReal_smul_const (A : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ) :
    ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (x : ℝ),
      iteratedDeriv m (fun s : ℝ ↦ (f s : ℂ) • A) x =
        ((iteratedDeriv m f x : ℝ) : ℂ) • A := by
  induction m with
  | zero => intro f _ x; simp
  | succ m ih =>
    intro f hf x
    have hderiv_cd : ContDiff ℝ ⊤ (deriv f) := ContDiff.deriv' (n := ⊤) hf
    rw [iteratedDeriv_succ', iteratedDeriv_succ', ← ih (deriv f) hderiv_cd x]
    congr 1
    funext s
    have h1 : HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) ((deriv f s : ℝ) : ℂ) s :=
      (hf.differentiable (by simp) s).hasDerivAt.ofReal_comp
    exact (h1.smul_const A).deriv

private lemma contDiff_ofReal_smul_const {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ (f s : ℂ) • A) :=
  ((Complex.ofRealCLM.contDiff.comp hf).smul contDiff_const)

private lemma iteratedDeriv_cos_sin_factor_zero (N : ℕ) (u_l : ℝ) (l : Fin N) (n : Fin N) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ ↦
      (Real.cos (s * u_l / (N : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sin (s * u_l / (N : ℝ)) : ℂ) •
          (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)) 0 =
      ((u_l / (N : ℝ) : ℂ) ^ m) •
        ((E_delta N (-2 * (l : ℝ)) (n : ℝ)) ^ (parity m) * J ^ m) := by
  let c : ℝ := u_l / (N : ℝ)
  let B : Matrix (Fin 2) (Fin 2) ℂ := E_delta N (-2 * (l : ℝ)) (n : ℝ) * J
  have hfn : (fun s : ℝ ↦
      (Real.cos (s * u_l / (N : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sin (s * u_l / (N : ℝ)) : ℂ) • B) =
      (fun s : ℝ ↦ (Real.cos (c * s) : ℂ) • 1) + (fun s : ℝ ↦ (Real.sin (c * s) : ℂ) • B) := by
    ext s
    simp only [Pi.add_apply, c]
    ring_nf
  have hcos_cd : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.cos (c * s)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin_cd : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.sin (c * s)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hcd1 : ContDiffAt ℝ m (fun s : ℝ ↦ (Real.cos (c * s) : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 :=
    ((contDiff_ofReal_smul_const hcos_cd 1).of_le le_top).contDiffAt
  have hcd2 : ContDiffAt ℝ m (fun s : ℝ ↦ (Real.sin (c * s) : ℂ) • B) 0 :=
    ((contDiff_ofReal_smul_const hsin_cd B).of_le le_top).contDiffAt
  rw [hfn, iteratedDeriv_add hcd1 hcd2,
    iteratedDeriv_ofReal_smul_const 1 m _ hcos_cd 0,
    iteratedDeriv_ofReal_smul_const B m _ hsin_cd 0,
    iteratedDeriv_comp_const_mul Real.contDiff_cos c,
    iteratedDeriv_comp_const_mul Real.contDiff_sin c]
  simp only [mul_zero, (iteratedDeriv_cos_sin_zero m).1, (iteratedDeriv_cos_sin_zero m).2]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hev : Even (r + r) := ⟨r, rfl⟩
    have hnot_odd : ¬Odd (r + r) := Nat.not_odd_iff_even.mpr hev
    have hdiv : (r + r) / 2 = r := by omega
    have hp : parity (r + r) = 0 := by rw [← two_mul]; exact parity_two_mul r
    simp only [hev, hnot_odd, ↓reduceIte, hdiv, hp, pow_zero, one_mul, mul_zero,
      Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, c]
    rw [← two_mul, J_pow_two_mul, smul_smul]
  · have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
    have hnot_even : ¬Even (2 * r + 1) := Nat.not_even_iff_odd.mpr hodd
    have hdiv : (2 * r + 1) / 2 = r := by omega
    have hp : parity (2 * r + 1) = 1 := parity_two_mul_add_one r
    simp only [hodd, hnot_even, ↓reduceIte, hdiv, hp, pow_one, mul_zero,
      Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, B, c]
    rw [J_pow_two_mul_add_one, mul_smul_comm, smul_smul]

private lemma J_pow_mul_E_delta (N : ℕ) (r : ℕ) (x n : ℝ) :
    J ^ r * E_delta N x n = E_delta N ((-1 : ℝ) ^ r * x) n * J ^ r := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    calc J ^ (r + 1) * E_delta N x n
        = J ^ r * (J * E_delta N x n) := by rw [pow_succ, mul_assoc]
      _ = J ^ r * (E_delta N (-x) n * J) := by rw [J_mul_E_delta]
      _ = (J ^ r * E_delta N (-x) n) * J := by rw [mul_assoc]
      _ = (E_delta N ((-1 : ℝ) ^ r * (-x)) n * J ^ r) * J := by rw [ih]
      _ = E_delta N ((-1 : ℝ) ^ (r + 1) * x) n * J ^ (r + 1) := by
          rw [mul_assoc, ← pow_succ]
          congr 2; rw [pow_succ]; ring

private lemma E_delta_zero_left' (M_grid : ℕ) (n : ℝ) : E_delta M_grid 0 n = 1 := by
  have hu : E_delta M_grid 0 n * star (E_delta M_grid 0 n) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp
      (Matrix.mem_specialUnitaryGroup_iff.mp (E_delta_mem_specialUnitaryGroup M_grid 0 n)).1
  have hidemp : E_delta M_grid 0 n * E_delta M_grid 0 n = E_delta M_grid 0 n := by
    simpa using (E_delta_add_left M_grid 0 0 n).symm
  calc E_delta M_grid 0 n
      = E_delta M_grid 0 n * (E_delta M_grid 0 n * star (E_delta M_grid 0 n)) := by
        rw [hu, mul_one]
    _ = (E_delta M_grid 0 n * E_delta M_grid 0 n) * star (E_delta M_grid 0 n) := by rw [mul_assoc]
    _ = E_delta M_grid 0 n * star (E_delta M_grid 0 n) := by rw [hidemp]
    _ = 1 := hu

private lemma prod_E_delta_parity_mul_J_pow :
    ∀ {N : ℕ} (M_grid : ℕ) (n : ℝ) (k : Fin N → ℕ),
      ((List.finRange N).reverse.map fun l : Fin N ↦
        (E_delta M_grid (-2 * (l : ℝ)) n) ^ (parity (k l)) * J ^ (k l)).prod =
        E_delta M_grid (-2 * (alt k : ℝ)) n * J ^ (∑ l : Fin N, k l)
  | 0, M_grid, n, _ => by
    simp [E_delta_zero_left']
  | M + 1, M_grid, n, k => by
    let k' : Fin M → ℕ := fun i ↦ k i.castSucc
    simp only [finRange_succ_reverse M, List.map_cons, List.prod_cons, List.map_map,
      Function.comp_def, Fin.val_last, Fin.val_castSucc]
    rw [prod_E_delta_parity_mul_J_pow M_grid n k', Fin.sum_univ_castSucc, alt_succ]
    have hrest_le : alt k' ≤ M := by
      have := alt_le_pred k'
      omega
    have hshift :
        ((E_delta M_grid (-2 * (M : ℝ)) n) ^ (parity (k (Fin.last M))) * J ^ (k (Fin.last M))) *
          (E_delta M_grid (-2 * (alt k' : ℝ)) n * J ^ (∑ i : Fin M, k' i)) =
        ((E_delta M_grid (-2 * (M : ℝ)) n) ^ (parity (k (Fin.last M))) *
          E_delta M_grid ((-1 : ℝ) ^ (k (Fin.last M)) * (-2 * (alt k' : ℝ))) n) *
          J ^ ((∑ i : Fin M, k' i) + k (Fin.last M)) := by
      calc ((E_delta M_grid (-2 * (M : ℝ)) n) ^ (parity (k (Fin.last M))) * J ^ (k (Fin.last M))) *
            (E_delta M_grid (-2 * (alt k' : ℝ)) n * J ^ (∑ i : Fin M, k' i))
          = (E_delta M_grid (-2 * (M : ℝ)) n) ^ (parity (k (Fin.last M))) *
              ((J ^ (k (Fin.last M)) * E_delta M_grid (-2 * (alt k' : ℝ)) n) *
                J ^ (∑ i : Fin M, k' i)) := by
              simp only [mul_assoc]
        _ = (E_delta M_grid (-2 * (M : ℝ)) n) ^ (parity (k (Fin.last M))) *
              ((E_delta M_grid ((-1 : ℝ) ^ (k (Fin.last M)) * (-2 * (alt k' : ℝ))) n *
                J ^ (k (Fin.last M))) * J ^ (∑ i : Fin M, k' i)) := by
              rw [J_pow_mul_E_delta]
        _ = ((E_delta M_grid (-2 * (M : ℝ)) n) ^ (parity (k (Fin.last M))) *
              E_delta M_grid ((-1 : ℝ) ^ (k (Fin.last M)) * (-2 * (alt k' : ℝ))) n) *
              J ^ ((∑ i : Fin M, k' i) + k (Fin.last M)) := by
              rw [add_comm (∑ i : Fin M, k' i), pow_add]
              simp only [mul_assoc]
    rw [hshift]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (k (Fin.last M)) with hp0 | hp1
    · have hev : Even (k (Fin.last M)) := parity_eq_zero_iff_even.mp hp0
      simp [parity, hp0, hev.neg_one_pow, k']
    · have hodd : Odd (k (Fin.last M)) := parity_eq_one_iff_odd.mp hp1
      simp only [parity, hp1, pow_one, ↓reduceIte, hodd.neg_one_pow, Nat.cast_sub hrest_le, k']
      rw [← E_delta_add_left]
      congr 1
      ring

private lemma prod_smul_list_finRange :
    ∀ {N : ℕ} (c : Fin N → ℂ) (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ),
      ((List.finRange N).reverse.map fun l : Fin N ↦ c l • A l).prod =
        (∏ l : Fin N, c l) • ((List.finRange N).reverse.map fun l : Fin N ↦ A l).prod
  | 0, _, _ => by simp
  | M + 1, c, A => by
    simp only [finRange_succ_reverse M, List.map_cons, List.prod_cons, List.map_map,
      Function.comp_def, Fin.prod_univ_castSucc]
    rw [prod_smul_list_finRange (fun i : Fin M ↦ c i.castSucc) (fun i : Fin M ↦ A i.castSucc),
      smul_mul_smul_comm, mul_comm (c (Fin.last M))]

/-- Multinomial expansion (`Eq. (19)`, `Eq. (20)`) of `D^d \mathcal{G}_N[\vec{u}](n)`
for Definition 2's transform `discreteG`. -/
theorem dirDerivG_eq_sum_piAntidiag (N d : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    dirDerivG N d u n =
      E_delta N (N : ℝ) (n : ℝ) *
        ((∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d,
          (((1 : ℂ) / (N : ℂ)) ^ d * (Nat.multinomial (Finset.univ : Finset (Fin N)) k : ℂ) *
            (∏ j : Fin N, (u j : ℂ) ^ k j)) •
            E_delta N (-2 * (alt k : ℝ)) (n : ℝ)) * J ^ d) := by
  let f : Fin N → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun l s ↦
    (Real.cos (s * u l / (N : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Real.sin (s * u l / (N : ℝ)) : ℂ) •
        (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)
  have hf : ∀ l : Fin N, ContDiff ℝ ⊤ (f l) := by
    intro l
    have hcos_cd : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.cos ((u l / (N : ℝ)) * s)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hsin_cd : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.sin ((u l / (N : ℝ)) * s)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have heq : f l =
        (fun s : ℝ ↦ (Real.cos ((u l / (N : ℝ)) * s) : ℂ) • 1) +
        (fun s : ℝ ↦ (Real.sin ((u l / (N : ℝ)) * s) : ℂ) •
          (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)) := by
      ext s; simp only [f, Pi.add_apply]; ring_nf
    rw [heq]
    exact (contDiff_ofReal_smul_const hcos_cd 1).add (contDiff_ofReal_smul_const hsin_cd _)
  have hprod_cd : ContDiff ℝ d (fun s : ℝ ↦ discreteGConj N (s • u) n) := by
    have hcd_top : ContDiff ℝ ⊤
        (fun s : ℝ ↦
          (((List.finRange N).reverse.map fun l : Fin N ↦ f l).map fun h ↦ h s).prod) := by
      refine contDiff_prod_list _ fun h hh ↦ ?_
      rcases List.mem_map.mp hh with ⟨l, _, rfl⟩
      exact hf l
    have heq_g : (fun s : ℝ ↦ discreteGConj N (s • u) n) =
        fun s : ℝ ↦
          (((List.finRange N).reverse.map fun l : Fin N ↦ f l).map fun h ↦ h s).prod := by
      funext s; simp [discreteGConj, f, List.map_map, Function.comp_def]
    rw [heq_g]
    exact hcd_top.of_le le_top
  have hdir_eq : dirDerivG N d u n =
      E_delta N (N : ℝ) (n : ℝ) *
        iteratedDeriv d (fun s : ℝ ↦ ((List.finRange N).reverse.map fun l ↦ f l s).prod) 0 := by
    have hfun : (fun s : ℝ ↦ discreteG N (s • u) n) =
        fun s : ℝ ↦ E_delta N (N : ℝ) (n : ℝ) * discreteGConj N (s • u) n := by
      funext s; exact discreteG_eq_E_delta_mul_discreteGConj N (s • u) n
    rw [dirDerivG, hfun, iteratedDeriv_const_mul_mat d (E_delta N (N : ℝ) (n : ℝ)) hprod_cd 0]
    rfl
  rw [hdir_eq, iteratedDeriv_prod_reverse_finRange d f hf, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_sum : ∑ l : Fin N, k l = d := by
    simpa [Finset.mem_piAntidiag] using hk
  dsimp only [f]
  simp_rw [iteratedDeriv_cos_sin_factor_zero]
  rw [prod_smul_list_finRange, prod_E_delta_parity_mul_J_pow, hk_sum, smul_smul, smul_mul_assoc]
  congr 1
  have hprod_scalar :
      ∏ l : Fin N, ((u l / (N : ℝ) : ℂ) ^ k l) =
        ((1 : ℂ) / (N : ℂ)) ^ d * (∏ j : Fin N, (u j : ℂ) ^ k j) := by
    have hterm : ∀ l : Fin N, ((u l / (N : ℝ) : ℂ) ^ k l) =
        ((1 : ℂ) / (N : ℂ)) ^ k l * (u l : ℂ) ^ k l := by
      intro l
      rw [← mul_pow]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk_sum]
  rw [hprod_scalar]
  ring

/-! ### Multinomial Distribution Formula (`Proposition multinomial`) -/

/-- Multinomial term `P_{N, d}(\vec{u}, \vec{k}) =
\binom{d}{k_0, \ldots, k_{N-1}} u_0^{k_0} \cdots u_{N-1}^{k_{N-1}}`. -/
def multinomialTerm {N : ℕ} (u : Fin N → ℝ) (k : Fin N → ℕ) : ℝ :=
  (Nat.multinomial (Finset.univ : Finset (Fin N)) k : ℝ) * ∏ j : Fin N, u j ^ k j

@[simp]
theorem multinomialTerm_apply {N : ℕ} (u : Fin N → ℝ) (k : Fin N → ℕ) :
    multinomialTerm u k =
      (Nat.multinomial (Finset.univ : Finset (Fin N)) k : ℝ) * ∏ j : Fin N, u j ^ k j := by
  simp [multinomialTerm]

/-- Proposition 2 (`main.tex:341–362`, `Eq. (22)`) for general real vectors `u : Fin N → ℝ`
(`1 ≤ d`, `l : Fin N`): scaling the inverse discrete Fourier transform of
`D^d \mathcal{G}_N[\vec{u}](n) J^{-d}` (with phase `E_δ(2l - N, n)` cancelling `E_δ(N, n)`) by
`N^{d - 1}` isolates the sum of `P_{N, d}(\vec{u}, \vec{k})` over `k ∈ S^d_1` with `alt k = l`. -/
theorem inv_dft_dirDerivG {N : ℕ} (d : ℕ) (hd : 1 ≤ d) (u : Fin N → ℝ) (l : Fin N) :
    ((N : ℂ) ^ (d - 1) •
      (∑ n : Fin N,
        E_delta N (2 * (l : ℝ) - (N : ℝ)) (n : ℝ) * dirDerivG N d u n * J_inv_pow d)) 0 0 =
      ((∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin N)) d).filter
          (fun k ↦ alt k = (l : ℕ)),
        multinomialTerm u k : ℝ) : ℂ) := by
  have hN : 0 < N := l.pos
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hphase : ∀ n : Fin N,
      E_delta N (2 * (l : ℝ) - (N : ℝ)) (n : ℝ) * E_delta N (N : ℝ) (n : ℝ) =
        E_delta N (2 * (l : ℝ)) (n : ℝ) := by
    intro n
    rw [← E_delta_add_left, sub_add_cancel]
  have hterm : ∀ n : Fin N,
      E_delta N (2 * (l : ℝ) - (N : ℝ)) (n : ℝ) * dirDerivG N d u n * J_inv_pow d =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d,
          (((1 : ℂ) / (N : ℂ)) ^ d * (multinomialTerm u k : ℂ)) •
            (E_delta N (2 * (l : ℝ)) (n : ℝ) * E_delta N (-2 * (alt k : ℝ)) (n : ℝ)) := by
    intro n
    rw [dirDerivG_eq_sum_piAntidiag]
    set S : Matrix (Fin 2) (Fin 2) ℂ :=
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d,
        (((1 : ℂ) / (N : ℂ)) ^ d * (Nat.multinomial (Finset.univ : Finset (Fin N)) k : ℂ) *
          (∏ j : Fin N, (u j : ℂ) ^ k j)) •
          E_delta N (-2 * (alt k : ℝ)) (n : ℝ)
    calc E_delta N (2 * (l : ℝ) - (N : ℝ)) (n : ℝ) *
          (E_delta N (N : ℝ) (n : ℝ) * (S * J ^ d)) * J_inv_pow d
        = (E_delta N (2 * (l : ℝ) - (N : ℝ)) (n : ℝ) * E_delta N (N : ℝ) (n : ℝ)) *
            S * (J ^ d * J_inv_pow d) := by
          simp only [mul_assoc]
      _ = E_delta N (2 * (l : ℝ)) (n : ℝ) * S := by
          rw [hphase n, J_pow_mul_J_inv_pow, mul_one]
      _ = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d,
            (((1 : ℂ) / (N : ℂ)) ^ d * (multinomialTerm u k : ℂ)) •
              (E_delta N (2 * (l : ℝ)) (n : ℝ) * E_delta N (-2 * (alt k : ℝ)) (n : ℝ)) := by
          simp only [S, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_smul_comm]
          congr 1
          simp [multinomialTerm, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d,
      (∑ n : Fin N,
        (((1 : ℂ) / (N : ℂ)) ^ d * (multinomialTerm u k : ℂ)) •
          (E_delta N (2 * (l : ℝ)) (n : ℝ) * E_delta N (-2 * (alt k : ℝ)) (n : ℝ))) =
      if alt k = (l : ℕ) then
        (((1 : ℂ) / (N : ℂ)) ^ d * (multinomialTerm u k : ℂ) * (N : ℂ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)
      else 0 := by
    intro k _
    rw [← Finset.smul_sum]
    let l' : Fin N := ⟨alt k, alt_lt hN k⟩
    have horth := sum_E_delta_mul_E_delta_neg hN l l'
    have hcast_eq : (-2 * ((l' : ℕ) : ℝ)) = -2 * (alt k : ℝ) := rfl
    rw [← hcast_eq, horth]
    have hiff : l = l' ↔ alt k = (l : ℕ) := by
      simp [l', Fin.ext_iff, eq_comm]
    split_ifs with h1 h2 h2
    · rw [smul_smul]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.smul_sum]
  have hcancel : ∀ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin N)) d).filter
      (fun k ↦ alt k = (l : ℕ)),
      (N : ℂ) ^ (d - 1) •
        ((((1 : ℂ) / (N : ℂ)) ^ d * (multinomialTerm u k : ℂ) * (N : ℂ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (multinomialTerm u k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro k _
    rw [smul_smul]
    congr 1
    have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
    calc (N : ℂ) ^ (d - 1) * (((1 : ℂ) / (N : ℂ)) ^ d * (multinomialTerm u k : ℂ) * (N : ℂ))
        = ((N : ℂ) ^ (d - 1) * (N : ℂ)) * ((1 : ℂ) / (N : ℂ)) ^ d * (multinomialTerm u k : ℂ) := by
          ring
      _ = (N : ℂ) ^ d * ((1 : ℂ) / (N : ℂ)) ^ d * (multinomialTerm u k : ℂ) := by
          rw [← pow_succ, hd1]
      _ = ((N : ℂ) * ((1 : ℂ) / (N : ℂ))) ^ d * (multinomialTerm u k : ℂ) := by
          rw [mul_pow]
      _ = (multinomialTerm u k : ℂ) := by
          rw [mul_one_div_cancel hN0, one_pow, one_mul]
  rw [Finset.sum_congr rfl hcancel, ← Finset.sum_smul]
  simp [Matrix.smul_apply, one_eq_mat2]

/-- Proposition 2 (`main.tex:341–362`, `Eq. (22)`) specialized to a probability vector
`p : Convexity.StdSimplex NNReal (Fin N)` and `TauCeti.Probability.multinomialWeightReal`. -/
theorem inv_dft_dirDerivG_simplex {N : ℕ} (d : ℕ) (hd : 1 ≤ d)
    (p : Convexity.StdSimplex NNReal (Fin N)) (l : Fin N) :
    ((N : ℂ) ^ (d - 1) •
      (∑ n : Fin N,
        E_delta N (2 * (l : ℝ) - (N : ℝ)) (n : ℝ) *
          dirDerivG N d (fun j : Fin N ↦ (p.weights j : ℝ)) n * J_inv_pow d)) 0 0 =
      ((∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin N)) d).filter
          (fun k ↦ alt k = (l : ℕ)),
        TauCeti.Probability.multinomialWeightReal p.weights k : ℝ) : ℂ) := by
  rw [inv_dft_dirDerivG d hd (fun j : Fin N ↦ (p.weights j : ℝ)) l]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.Probability.multinomialWeightReal_def]
  rfl

end Papers.arxiv_2108_10158
