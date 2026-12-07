module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q Le, Edward Smith, "Observations on cycles
   in a variant of the Collatz Graph", arXiv:2109.01180 (v4), https://arxiv.org/abs/2109.01180.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Collatz.StoppingTime
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Loosened Collatz Graph and Loosened Collatz Function (`arXiv:2109.01180v4`)

This module formalizes Section 1 and Section 2.1 of Q Le and Edward Smith,
*Observations on cycles in a variant of the Collatz Graph* (`arXiv:2109.01180v4`):

1. **Elementary Collatz maps and graph-generating relations** (Section 1 & Section 2):
   - Rational maps $f(x) = x / 2$ (`collatzForwardF`) and $g(x) = 3x + 1$ (`collatzForwardG`).
   - Classical Collatz inverse graph relation $C(n)$ (`classicGraphNeighbors`) alongside
     `Nat.collatzClassicStep`.
   - Loosened Collatz graph relation $L(n)$ (`loosenedGraphNeighbors`, with $L(1) = \{2\}$ to
     avoid $0$ as a vertex) and its inverse generating relation $l(n)$ (`loosenedInverseNeighbors`),
     together with the exact edge-duality equivalence $m \in L(n) \iff n \in l(m)$ for $m, n \ge 1$
     (`mem_loosenedGraphNeighbors_iff_mem_loosenedInverseNeighbors`).
2. **The Loosened Collatz Function $F_L(Y)$** (Section 1 & Section 2.1):
   - Numerator `loosenedCollatzNumerator`, denominator `loosenedCollatzDenom` (proved nonzero for
     every nonempty tuple in `loosenedCollatzDenom_ne_zero`), and rational value
     `loosenedCollatzFunction` ($F_L(Y)$), with equivalence to the 1-indexed formula
     (`loosenedCollatzFunction_eq_one_indexed`).
   - Satisfaction predicate `SatisfiesLCF` ($Y \ne []$ and $F_L(Y) \in \mathbb{N}_1$) and extracted
     integer output `lcfValue`.
3. **Closed-form trajectory formula and cycle characterization** (Section 2.1):
   - **Lemma 1** (`miniCycleLemma`): closed-form formula for $x_k = f^{y_{k-1}}(g(x_{k-1}))$.
   - **Theorem 1** (`thm1_lcf_of_cycle`, `thm1_cycle_of_lcf`, `thm1_lcf_iff_circuit`): a nonempty
     tuple $Y$ of $f$-counts between consecutive $g$-applications realizes a closed circuit in
     the Loosened Collatz graph if and only if $Y$ satisfies the LCF, with $F_L(Y)$ equal to the
     initial $g$-application vertex.
   - Simple cycles `IsLoosenedCycle`, non-membership of multiples of $3$
     (`not_three_dvd_of_isLoosenedCycle`), **Conjecture 1** (`LoosenedCollatzCycleConjecture`),
     and concrete cycle/tuple witnesses (`[2]`, `[0, 3, 2]`, `[2, 0, 3]`, `[3, 2, 0]`).

## Main declarations

- `collatzForwardF`, `collatzForwardG`, `classicGraphNeighbors`, `loosenedGraphNeighbors`,
  `loosenedInverseNeighbors`, `mem_loosenedGraphNeighbors_iff_mem_loosenedInverseNeighbors`.
- `loosenedCollatzNumerator`, `loosenedCollatzDenom`, `loosenedCollatzDenom_ne_zero`,
  `loosenedCollatzFunction`, `loosenedCollatzFunction_eq_one_indexed`, `SatisfiesLCF`, `lcfValue`.
- `lcfBlockStep`, `lcfOrbit`, `miniCycleLemma` (Lemma 1), `thm1_lcf_of_cycle`,
  `thm1_cycle_of_lcf`, `thm1_lcf_iff_circuit` (Theorem 1).
- `IsLoosenedCycle`, `not_three_dvd_of_isLoosenedCycle`, `LoosenedCollatzCycleConjecture`
  (Conjecture 1), and concrete witnesses `satisfiesLCF_two`, `satisfiesLCF_zero_three_two`,
  `satisfiesLCF_two_zero_three`, `satisfiesLCF_three_two_zero`,
  `isLoosenedCycle_four_thirteen_five`.

## Source correspondence

- Section 1 (Introduction): `collatzForwardF`, `collatzForwardG`, `classicGraphNeighbors`,
  `loosenedGraphNeighbors`, `loosenedInverseNeighbors`, `loosenedCollatzFunction`, `SatisfiesLCF`.
- Section 2.1, Lemma 1: `miniCycleLemma`.
- Section 2.1, Theorem 1: `thm1_lcf_of_cycle`, `thm1_cycle_of_lcf`,
  `thm1_lcf_iff_circuit`.
- Section 2.1, Conjecture 1: `LoosenedCollatzCycleConjecture`,
  `not_three_dvd_of_isLoosenedCycle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01180

/-! ### 1. Elementary Maps and Graph-Generating Relations -/

/-- The halving map $f(x) = x / 2$ on $\mathbb{Q}$. -/
def collatzForwardF (x : ℚ) : ℚ :=
  x / 2

/-- Definitional unfolding of `collatzForwardF`. -/
lemma collatzForwardF_def (x : ℚ) : collatzForwardF x = x / 2 :=
  rfl

/-- The affine map $g(x) = 3x + 1$ on $\mathbb{Q}$. -/
def collatzForwardG (x : ℚ) : ℚ :=
  3 * x + 1

/-- Definitional unfolding of `collatzForwardG`. -/
lemma collatzForwardG_def (x : ℚ) : collatzForwardG x = 3 * x + 1 :=
  rfl

@[simp, grind =]
lemma collatzForwardF_apply (x : ℚ) : collatzForwardF x = x / 2 :=
  rfl

@[simp, grind =]
lemma collatzForwardG_apply (x : ℚ) : collatzForwardG x = 3 * x + 1 :=
  rfl

/-- Iterated halving on $\mathbb{Q}$: $f^y(x) = x / 2^y$. -/
theorem iterate_collatzForwardF (y : ℕ) (x : ℚ) :
    collatzForwardF^[y] x = x / (2 : ℚ) ^ y := by
  induction y generalizing x with
  | zero => simp
  | succ y ih =>
    rw [Function.iterate_succ_apply, collatzForwardF_apply, ih, div_div, pow_succ']

/-- The classical Collatz inverse graph relation $C(n)$ on positive integers $n \ge 1$:
$C(n) = \{2n, (n - 1) / 3\}$ if $n \equiv 4 \pmod 6$, and $\{2n\}$ otherwise. -/
def classicGraphNeighbors (n : ℕ) : Finset ℕ :=
  if n % 6 = 4 then {2 * n, (n - 1) / 3} else {2 * n}

/-- Definitional unfolding of `classicGraphNeighbors`. -/
lemma classicGraphNeighbors_def (n : ℕ) :
    classicGraphNeighbors n = if n % 6 = 4 then {2 * n, (n - 1) / 3} else {2 * n} :=
  rfl

/-- The Loosened Collatz graph relation $L(n)$ on positive integers $n \ge 1$:
$L(1) = \{2\}$, $L(n) = \{2n, (n - 1) / 3\}$ if $n \equiv 1 \pmod 3$ and $n \ne 1$, and
$L(n) = \{2n\}$ otherwise. -/
def loosenedGraphNeighbors (n : ℕ) : Finset ℕ :=
  if n % 3 = 1 ∧ n ≠ 1 then {2 * n, (n - 1) / 3} else {2 * n}

/-- Definitional unfolding of `loosenedGraphNeighbors`. -/
lemma loosenedGraphNeighbors_def (n : ℕ) :
    loosenedGraphNeighbors n =
      if n % 3 = 1 ∧ n ≠ 1 then {2 * n, (n - 1) / 3} else {2 * n} :=
  rfl

@[simp]
theorem loosenedGraphNeighbors_one : loosenedGraphNeighbors 1 = {2} := by
  simp [loosenedGraphNeighbors_def]

/-- The inverse Loosened Collatz graph-generating relation $l(n)$ on positive integers $n \ge 1$:
$l(n) = \{n / 2, 3n + 1\}$ if $n$ is even, and $l(n) = \{3n + 1\}$ if $n$ is odd. -/
def loosenedInverseNeighbors (n : ℕ) : Finset ℕ :=
  if Even n then {n / 2, 3 * n + 1} else {3 * n + 1}

/-- Definitional unfolding of `loosenedInverseNeighbors`. -/
lemma loosenedInverseNeighbors_def (n : ℕ) :
    loosenedInverseNeighbors n =
      if Even n then {n / 2, 3 * n + 1} else {3 * n + 1} :=
  rfl

/-- Membership characterization for `loosenedInverseNeighbors` when $n \ge 1$. -/
theorem mem_loosenedInverseNeighbors_iff {n m : ℕ} (hn : 1 ≤ n) :
    m ∈ loosenedInverseNeighbors n ↔ 2 * m = n ∨ m = 3 * n + 1 := by
  rw [loosenedInverseNeighbors_def]
  split_ifs with hev
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hev with ⟨k, rfl⟩
    omega
  · simp only [Finset.mem_singleton]
    have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨k, rfl⟩
    omega

/-- Edge-duality between the Loosened Collatz graph relation $L$ and its inverse generating
relation $l$ on positive integers: for all $m, n \ge 1$, $m \in L(n) \iff n \in l(m)$. -/
theorem mem_loosenedGraphNeighbors_iff_mem_loosenedInverseNeighbors
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m ∈ loosenedGraphNeighbors n ↔ n ∈ loosenedInverseNeighbors m := by
  rw [mem_loosenedInverseNeighbors_iff hm, loosenedGraphNeighbors_def]
  split_ifs with hmod
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · simp only [Finset.mem_singleton]
    omega

/-! ### 2. The Loosened Collatz Function $F_L(Y)$ -/

/-- Numerator of the Loosened Collatz Function for a tuple $Y = [y_0, \dots, y_{n-1}]$:
$\sum_{i=0}^{n-1} 3^{n - 1 - i} \cdot 2^{\sum_{j < i} y_j}$. -/
def loosenedCollatzNumerator (Y : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range Y.length, 3 ^ (Y.length - 1 - i) * 2 ^ (Y.take i).sum

/-- Definitional unfolding of `loosenedCollatzNumerator`. -/
lemma loosenedCollatzNumerator_def (Y : List ℕ) :
    loosenedCollatzNumerator Y =
      ∑ i ∈ Finset.range Y.length, 3 ^ (Y.length - 1 - i) * 2 ^ (Y.take i).sum :=
  rfl

@[simp]
theorem loosenedCollatzNumerator_nil : loosenedCollatzNumerator [] = 0 := by
  simp [loosenedCollatzNumerator_def]

@[simp]
theorem loosenedCollatzNumerator_singleton (y : ℕ) : loosenedCollatzNumerator [y] = 1 := by
  simp [loosenedCollatzNumerator_def]

/-- Right-append recurrence for `loosenedCollatzNumerator`:
$N(Y \mathbin{++} [y]) = 3 \cdot N(Y) + 2^{\sum Y}$. -/
theorem loosenedCollatzNumerator_append_singleton (Y : List ℕ) (y : ℕ) :
    loosenedCollatzNumerator (Y ++ [y]) = 3 * loosenedCollatzNumerator Y + 2 ^ Y.sum := by
  rw [loosenedCollatzNumerator_def, loosenedCollatzNumerator_def, List.length_append,
    List.length_singleton, Finset.sum_range_succ, Finset.mul_sum]
  have htake_last : ((Y ++ [y]).take Y.length).sum = Y.sum := by
    simp
  rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, htake_last]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have htake : (Y ++ [y]).take i = Y.take i := List.take_append_of_le_length (Nat.le_of_lt hi)
  have hexp : Y.length - i = (Y.length - 1 - i) + 1 := by omega
  rw [htake, hexp, pow_succ', mul_assoc]

/-- Left-cons recurrence for `loosenedCollatzNumerator`:
$N(y :: Y) = 3^{|Y|} + 2^y \cdot N(Y)$. -/
theorem loosenedCollatzNumerator_cons (y : ℕ) (Y : List ℕ) :
    loosenedCollatzNumerator (y :: Y) = 3 ^ Y.length + 2 ^ y * loosenedCollatzNumerator Y := by
  rw [loosenedCollatzNumerator_def, loosenedCollatzNumerator_def, List.length_cons,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, List.take_zero, List.sum_nil, pow_zero, mul_one,
    List.take_succ_cons, List.sum_cons, pow_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : Y.length - (i + 1) = Y.length - 1 - i := by omega
  rw [hexp]
  ring

/-- Positivity of `loosenedCollatzNumerator` on every nonempty tuple. -/
theorem loosenedCollatzNumerator_pos {Y : List ℕ} (hY : Y ≠ []) :
    0 < loosenedCollatzNumerator Y := by
  cases Y with
  | nil => exact absurd rfl hY
  | cons y Y' =>
    rw [loosenedCollatzNumerator_cons]
    positivity

/-- Denominator $2^{\sum_{i=1}^n y_i} - 3^n$ of the Loosened Collatz Function in $\mathbb{Z}$. -/
def loosenedCollatzDenom (Y : List ℕ) : ℤ :=
  (2 : ℤ) ^ Y.sum - (3 : ℤ) ^ Y.length

/-- Definitional unfolding of `loosenedCollatzDenom`. -/
lemma loosenedCollatzDenom_def (Y : List ℕ) :
    loosenedCollatzDenom Y = (2 : ℤ) ^ Y.sum - (3 : ℤ) ^ Y.length :=
  rfl

@[simp]
theorem loosenedCollatzDenom_nil : loosenedCollatzDenom [] = 0 := by
  simp [loosenedCollatzDenom_def]

/-- For every nonempty tuple $Y \ne []$, $2^{\sum Y} \ne 3^{|Y|}$ (as $2^S \bmod 2 \in \{0, 1\}$
while $3^n \ge 3$ is odd), so the denominator of $F_L(Y)$ is nonzero. -/
theorem loosenedCollatzDenom_ne_zero {Y : List ℕ} (hY : Y ≠ []) :
    loosenedCollatzDenom Y ≠ 0 := by
  rw [loosenedCollatzDenom_def, sub_ne_zero]
  intro heq
  have hnat : (2 : ℕ) ^ Y.sum = 3 ^ Y.length := by exact_mod_cast heq
  have hlen : 1 ≤ Y.length := List.length_pos_iff.mpr hY
  have h3_odd : (3 ^ Y.length) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rcases Nat.eq_zero_or_pos Y.sum with hsum | hsum
  · rw [hsum, pow_zero] at hnat
    have h3_ge : 3 ≤ 3 ^ Y.length := by
      calc
        3 = 3 ^ 1 := by ring
        _ ≤ 3 ^ Y.length := Nat.pow_le_pow_right (by omega) hlen
    omega
  · have h2_even : ((2 : ℕ) ^ Y.sum) % 2 = 0 := by
      have hdvd : 2 ∣ (2 : ℕ) ^ Y.sum := dvd_pow_self 2 (Nat.ne_of_gt hsum)
      exact Nat.mod_eq_zero_of_dvd hdvd
    omega

/-- The Loosened Collatz Function (LCF):
$$F_L(Y) = \frac{\sum_{i=1}^{n} 3^{n-i} \cdot 2^{\sum_{j=0}^{i-1} y_j}}
{2^{\sum_{i=1}^{n} y_i} - 3^n}$$
with $y_0 = 0$, indexed over `Y : List ℕ` (defaulting to `0` on `[]`). -/
def loosenedCollatzFunction (Y : List ℕ) : ℚ :=
  (loosenedCollatzNumerator Y : ℚ) / (loosenedCollatzDenom Y : ℚ)

/-- Definitional unfolding of `loosenedCollatzFunction`. -/
lemma loosenedCollatzFunction_def (Y : List ℕ) :
    loosenedCollatzFunction Y =
      (loosenedCollatzNumerator Y : ℚ) / (loosenedCollatzDenom Y : ℚ) :=
  rfl

@[simp]
theorem loosenedCollatzFunction_nil : loosenedCollatzFunction [] = 0 := by
  simp [loosenedCollatzFunction_def]

private lemma sum_take_eq_range_sum (Y : List ℕ) (k : ℕ) (hk : k ≤ Y.length) :
    (Y.take k).sum = ∑ j ∈ Finset.range k, Y[j]! := by
  induction k generalizing Y with
  | zero => simp
  | succ k ih =>
    cases Y with
    | nil => simp at hk
    | cons a Y' =>
      simp only [List.take_succ_cons, List.sum_cons, Finset.sum_range_succ',
        List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [ih Y' (by simpa using hk), add_comm]

/-- Exact equivalence between `loosenedCollatzFunction` and the 1-indexed formula
$\frac{\sum_{i=1}^{n} 3^{n-i} \cdot 2^{\sum_{j=0}^{i-1} y_j}}{2^{\sum_{i=1}^{n} y_i} - 3^n}$
with $y_0 = 0$ and $y_j = Y[j - 1]$ for $1 \le j \le n$. -/
theorem loosenedCollatzFunction_eq_one_indexed (Y : List ℕ) :
    let y : ℕ → ℕ := fun j ↦ if hj : 1 ≤ j ∧ j ≤ Y.length then Y[j - 1] else 0
    loosenedCollatzFunction Y =
      ((∑ i ∈ Finset.Icc 1 Y.length,
          3 ^ (Y.length - i) * 2 ^ (∑ j ∈ Finset.range i, y j) : ℕ) : ℚ) /
        (((2 : ℤ) ^ (∑ i ∈ Finset.Icc 1 Y.length, y i) -
          (3 : ℤ) ^ Y.length : ℤ) : ℚ) := by
  intro y
  have hIcc : Finset.Icc 1 Y.length = Finset.Ico 1 (Y.length + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [loosenedCollatzFunction_def, hIcc]
  congr 1
  · congr 1
    rw [loosenedCollatzNumerator_def, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hexp : Y.length - (1 + k) = Y.length - 1 - k := by omega
    rw [hexp]
    congr 2
    rw [Nat.add_comm 1 k, Finset.sum_range_succ',
      show y 0 = 0 by dsimp only [y]; split_ifs <;> omega, add_zero,
      sum_take_eq_range_sum Y k (by omega)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj_bound : 1 ≤ j + 1 ∧ j + 1 ≤ Y.length := ⟨by omega, by omega⟩
    dsimp only [y]
    rw [dite_eq_left hj_bound]
    simp [List.getElem?_eq_getElem (show j < Y.length by omega)]
  · congr 1
    rw [loosenedCollatzDenom_def, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have hsum : (∑ x ∈ Finset.range Y.length, y (1 + x)) = Y.sum := by
      conv_rhs => rw [← List.take_length (l := Y), sum_take_eq_range_sum Y Y.length le_rfl]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj_bound : 1 ≤ 1 + j ∧ 1 + j ≤ Y.length := ⟨by omega, by omega⟩
      dsimp only [y]
      rw [dite_eq_left hj_bound]
      simp [List.getElem?_eq_getElem hj]
    rw [hsum]

/-- A tuple $Y$ of non-negative integers satisfies the Loosened Collatz Function if $Y$ is
nonempty and $F_L(Y)$ is a positive integer $k \ge 1$. -/
def SatisfiesLCF (Y : List ℕ) : Prop :=
  Y ≠ [] ∧ ∃ k : ℕ, 1 ≤ k ∧ loosenedCollatzFunction Y = (k : ℚ)

/-- Definitional unfolding of `SatisfiesLCF`. -/
lemma satisfiesLCF_def (Y : List ℕ) :
    SatisfiesLCF Y = (Y ≠ [] ∧ ∃ k : ℕ, 1 ≤ k ∧ loosenedCollatzFunction Y = (k : ℚ)) :=
  rfl

/-- Whenever `SatisfiesLCF Y` holds, the denominator $2^{\sum Y} - 3^{|Y|}$ is strictly positive. -/
theorem loosenedCollatzDenom_pos_of_satisfiesLCF {Y : List ℕ} (h : SatisfiesLCF Y) :
    0 < loosenedCollatzDenom Y := by
  rcases h with ⟨hY, k, hk1, hfl⟩
  rw [loosenedCollatzFunction_def] at hfl
  have hden_ne : (loosenedCollatzDenom Y : ℚ) ≠ 0 := by
    exact_mod_cast loosenedCollatzDenom_ne_zero hY
  have hnum_pos : (0 : ℚ) < (loosenedCollatzNumerator Y : ℚ) := by
    exact_mod_cast loosenedCollatzNumerator_pos hY
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk1
  have hmul : (loosenedCollatzNumerator Y : ℚ) = (k : ℚ) * (loosenedCollatzDenom Y : ℚ) := by
    exact (div_eq_iff hden_ne).mp hfl
  have hden_q_pos : (0 : ℚ) < (loosenedCollatzDenom Y : ℚ) := by
    by_contra! hle
    have hprod : (k : ℚ) * (loosenedCollatzDenom Y : ℚ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk_pos) hle
    linarith
  exact_mod_cast hden_q_pos

/-- Positive integer output $F_L(Y) \in \mathbb{N}_1$ when `SatisfiesLCF Y` holds (and `0`
otherwise). -/
noncomputable def lcfValue (Y : List ℕ) : ℕ := by
  classical exact if h : SatisfiesLCF Y then Classical.choose h.2 else 0

/-- Specification of `lcfValue`: when `SatisfiesLCF Y` holds, `1 ≤ lcfValue Y` and
`loosenedCollatzFunction Y = lcfValue Y`. -/
theorem lcfValue_spec {Y : List ℕ} (h : SatisfiesLCF Y) :
    1 ≤ lcfValue Y ∧ loosenedCollatzFunction Y = (lcfValue Y : ℚ) := by
  classical
  simp only [lcfValue, dite_eq_left h]
  exact Classical.choose_spec h.2

/-- Characterization of `lcfValue` when `loosenedCollatzFunction Y = k` with `1 ≤ k`
and `Y ≠ []`. -/
theorem lcfValue_eq_of_eq {Y : List ℕ} (hY : Y ≠ []) {k : ℕ} (hk : 1 ≤ k)
    (hfl : loosenedCollatzFunction Y = (k : ℚ)) :
    lcfValue Y = k := by
  have hsat : SatisfiesLCF Y := ⟨hY, k, hk, hfl⟩
  have hspec := (lcfValue_spec hsat).2
  rw [hfl] at hspec
  exact_mod_cast hspec.symm

/-! ### 3. Lemma 1 and Theorem 1: Orbit Formula and Cycle Characterization -/

/-- One block step $x \mapsto f^y(g(x)) = (3x + 1) / 2^y$ on $\mathbb{Q}$. -/
def lcfBlockStep (x : ℚ) (y : ℕ) : ℚ :=
  collatzForwardF^[y] (collatzForwardG x)

/-- Closed-form formula for `lcfBlockStep`: $f^y(g(x)) = (3x + 1) / 2^y$. -/
theorem lcfBlockStep_eq (x : ℚ) (y : ℕ) :
    lcfBlockStep x y = (3 * x + 1) / (2 : ℚ) ^ y := by
  rw [lcfBlockStep, collatzForwardG_apply, iterate_collatzForwardF]

/-- Rational orbit along a tuple $Y$ starting at $x_1$, obtained by folding `lcfBlockStep`. -/
def lcfOrbit (x₁ : ℚ) (Y : List ℕ) : ℚ :=
  Y.foldl lcfBlockStep x₁

@[simp]
theorem lcfOrbit_nil (x₁ : ℚ) : lcfOrbit x₁ [] = x₁ :=
  rfl

@[simp]
theorem lcfOrbit_cons (x₁ : ℚ) (y : ℕ) (Y : List ℕ) :
    lcfOrbit x₁ (y :: Y) = lcfOrbit (lcfBlockStep x₁ y) Y :=
  rfl

@[simp]
theorem lcfOrbit_append (x₁ : ℚ) (X Y : List ℕ) :
    lcfOrbit x₁ (X ++ Y) = lcfOrbit (lcfOrbit x₁ X) Y :=
  List.foldl_append

/-- **Lemma 1 (`MiniCycleLemma`)**: After applying the first $k \le |Y|$ blocks of $Y$ starting
from $x_1$, the rational value $x_{k+1} = \mathrm{lcfOrbit}\,x_1\,(Y.\mathrm{take}\,k)$ equals
$$\frac{3^k x_1 + \sum_{i=0}^{k-1} 3^{k - 1 - i} 2^{\sum_{j < i} y_j}}{2^{\sum_{i < k} y_i}}.$$ -/
theorem miniCycleLemma (x₁ : ℚ) (Y : List ℕ) {k : ℕ} (hk : k ≤ Y.length) :
    lcfOrbit x₁ (Y.take k) =
      ((3 : ℚ) ^ k * x₁ + (loosenedCollatzNumerator (Y.take k) : ℚ)) /
        (2 : ℚ) ^ (Y.take k).sum := by
  have hlen : (Y.take k).length = k := List.length_take_of_le hk
  suffices hgen : ∀ Z : List ℕ,
      lcfOrbit x₁ Z =
        ((3 : ℚ) ^ Z.length * x₁ + (loosenedCollatzNumerator Z : ℚ)) / (2 : ℚ) ^ Z.sum by
    rw [hgen (Y.take k), hlen]
  intro Z
  induction Z using List.reverseRecOn with
  | nil => simp
  | append_singleton Z y ih =>
    rw [lcfOrbit_append, lcfOrbit_cons, lcfOrbit_nil, ih, lcfBlockStep_eq,
      loosenedCollatzNumerator_append_singleton, List.length_append, List.length_singleton,
      List.sum_append, List.sum_singleton]
    push_cast
    have h2 : ((2 : ℚ) ^ Z.sum) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2y : ((2 : ℚ) ^ y) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_add, pow_succ']
    field_simp [h2, h2y]
    ring

/-- Full-tuple specialization of Lemma 1:
$\mathrm{lcfOrbit}\,x_1\,Y = (3^{|Y|} x_1 + N(Y)) / 2^{\sum Y}$. -/
theorem lcfOrbit_eq_closed_form (x₁ : ℚ) (Y : List ℕ) :
    lcfOrbit x₁ Y =
      ((3 : ℚ) ^ Y.length * x₁ + (loosenedCollatzNumerator Y : ℚ)) / (2 : ℚ) ^ Y.sum := by
  have h := miniCycleLemma x₁ Y le_rfl
  simpa using h

/-- Closed-orbit equation: for $Y \ne []$, $\mathrm{lcfOrbit}\,x_1\,Y = x_1$ holds if and only
if $x_1 = F_L(Y)$. -/
theorem lcfOrbit_eq_self_iff {x₁ : ℚ} {Y : List ℕ} (hY : Y ≠ []) :
    lcfOrbit x₁ Y = x₁ ↔ x₁ = loosenedCollatzFunction Y := by
  have hden0 : loosenedCollatzDenom Y ≠ 0 := loosenedCollatzDenom_ne_zero hY
  rw [loosenedCollatzDenom_def] at hden0
  have hden_ne : (((2 : ℤ) ^ Y.sum - (3 : ℤ) ^ Y.length : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast hden0
  rw [lcfOrbit_eq_closed_form, loosenedCollatzFunction_def, loosenedCollatzDenom_def]
  have h2_ne : ((2 : ℚ) ^ Y.sum) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_eq_iff h2_ne, eq_div_iff hden_ne]
  push_cast
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- **Theorem 1 (`LCF`, necessity direction)**: If a nonempty tuple $Y$ of $f$-application counts
between consecutive $g$-applications closes up at a positive integer $x_1 \ge 1$
($\mathrm{lcfOrbit}\,(x_1 : \mathbb{Q})\,Y = x_1$), then $Y$ satisfies the Loosened Collatz
Function and $F_L(Y) = x_1$. -/
theorem thm1_lcf_of_cycle {x₁ : ℕ} (hx₁ : 1 ≤ x₁) {Y : List ℕ} (hY : Y ≠ [])
    (hclosed : lcfOrbit (x₁ : ℚ) Y = (x₁ : ℚ)) :
    SatisfiesLCF Y ∧ loosenedCollatzFunction Y = (x₁ : ℚ) := by
  have hfl : loosenedCollatzFunction Y = (x₁ : ℚ) :=
    ((lcfOrbit_eq_self_iff hY).mp hclosed).symm
  exact ⟨⟨hY, x₁, hx₁, hfl⟩, hfl⟩

/-- Halving preserves positivity and integrality when the numerator is a multiple of $2^y$. -/
theorem two_pow_dvd_of_lcfBlockStep_int {x : ℕ} {y : ℕ} {z : ℕ}
    (hstep : lcfBlockStep (x : ℚ) y = (z : ℚ)) :
    2 ^ y ∣ 3 * x + 1 ∧ 3 * x + 1 = 2 ^ y * z := by
  rw [lcfBlockStep_eq] at hstep
  have h2y : ((2 : ℚ) ^ y) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hq : (3 * (x : ℚ) + 1) = (z : ℚ) * (2 : ℚ) ^ y := (div_eq_iff h2y).mp hstep
  have hnat : 3 * x + 1 = 2 ^ y * z := by
    have : 3 * x + 1 = z * 2 ^ y := by exact_mod_cast hq
    linarith
  exact ⟨⟨z, hnat⟩, hnat⟩

/-- **Theorem 1 (`LCF`, sufficiency direction)**: If $Y$ satisfies the Loosened Collatz Function
with output $x_1 = \mathrm{lcfValue}\,Y \ge 1$, then starting from $x_1$, the block orbit closes
back at $x_1$ (`lcfOrbit (x₁ : ℚ) Y = x₁`). -/
theorem thm1_cycle_of_lcf {Y : List ℕ} (h : SatisfiesLCF Y) :
    lcfOrbit (lcfValue Y : ℚ) Y = (lcfValue Y : ℚ) := by
  rcases h with ⟨hY, k, hk1, hfl⟩
  have hval : lcfValue Y = k := lcfValue_eq_of_eq hY hk1 hfl
  rw [hval, lcfOrbit_eq_self_iff hY]
  exact hfl.symm

/-- **Theorem 1 (`LCF`, full equivalence)**: For any nonempty tuple $Y \ne []$ and positive
integer $x_1 \ge 1$, $Y$ realizes a closed circuit starting at $x_1$ in the Loosened Collatz
graph if and only if $F_L(Y) = x_1$ (in particular, `SatisfiesLCF Y`). -/
theorem thm1_lcf_iff_circuit {x₁ : ℕ} (hx₁ : 1 ≤ x₁) {Y : List ℕ} (hY : Y ≠ []) :
    lcfOrbit (x₁ : ℚ) Y = (x₁ : ℚ) ↔
      SatisfiesLCF Y ∧ loosenedCollatzFunction Y = (x₁ : ℚ) := by
  constructor
  · exact thm1_lcf_of_cycle hx₁ hY
  · rintro ⟨-, hfl⟩
    exact (lcfOrbit_eq_self_iff hY).mpr hfl.symm

/-! ### 4. Simple Cycles, Non-Divisibility by 3, Conjecture 1, and Examples -/

/-- A simple directed cycle in the Loosened Collatz graph generated by $l(n)$: a nonempty
duplicate-free list `xs` of positive integers where every consecutive pair (wrapping around from
the last vertex to the head) is an edge of `loosenedInverseNeighbors`. -/
def IsLoosenedCycle (xs : List ℕ) : Prop :=
  xs ≠ [] ∧ xs.Nodup ∧ (∀ x ∈ xs, 1 ≤ x) ∧
    ∀ i (hi : i < xs.length),
      xs[(i + 1) % xs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr (by
        rintro rfl; simp at hi))) ∈ loosenedInverseNeighbors (xs[i]'hi)

/-- Every vertex in a cycle of the Loosened Collatz graph satisfies $n \not\equiv 0 \pmod 3$:
since $3x + 1 \equiv 1 \pmod 3$ is never divisible by $3$, any step out of a multiple of $3$ in
$l(n)$ must be $n \mapsto n / 2$, which would strictly decrease positive integers around the
entire cycle. -/
theorem not_three_dvd_of_isLoosenedCycle {xs : List ℕ} (hcyc : IsLoosenedCycle xs)
    {x : ℕ} (hx : x ∈ xs) :
    ¬ (3 ∣ x) := by
  intro hdvd
  rcases hcyc with ⟨hne, -, hpos, hedge⟩
  have hlen : 0 < xs.length := List.length_pos_iff.mpr hne
  obtain ⟨i₀, hi₀, hx_eq⟩ := List.mem_iff_getElem.mp hx
  rw [← hx_eq] at hdvd
  have hstep_dvd : ∀ i (hi : i < xs.length),
      3 ∣ xs[(i + 1) % xs.length]'(Nat.mod_lt _ hlen) →
      3 ∣ xs[i] ∧ 2 * xs[(i + 1) % xs.length]'(Nat.mod_lt _ hlen) = xs[i] := by
    intro i hi h3
    rcases h3 with ⟨m, hm⟩
    have hmem := hedge i hi
    have hxi_pos : 1 ≤ xs[i] := hpos _ (List.getElem_mem hi)
    rw [mem_loosenedInverseNeighbors_iff hxi_pos] at hmem
    rcases hmem with hhalf | hg
    · exact ⟨⟨2 * m, by omega⟩, hhalf⟩
    · omega
  have hall_dvd : ∀ k : ℕ, 3 ∣ xs[(i₀ + k * (xs.length - 1)) % xs.length]'(Nat.mod_lt _ hlen) := by
    intro k
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt hi₀] using hdvd
    | succ k ih =>
      set idx := (i₀ + (k + 1) * (xs.length - 1)) % xs.length
      have hidx_next : (idx + 1) % xs.length =
          (i₀ + k * (xs.length - 1)) % xs.length := by
        dsimp only [idx]
        have hstep : i₀ + (k + 1) * (xs.length - 1) + 1 =
            i₀ + k * (xs.length - 1) + xs.length := by
          have : 1 ≤ xs.length := hlen
          zify [this]
          ring
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hstep, Nat.add_mod_right]
      have h3_next : 3 ∣ xs[(idx + 1) % xs.length]'(Nat.mod_lt _ hlen) := by
        simpa only [hidx_next] using ih
      exact (hstep_dvd idx (Nat.mod_lt _ hlen) h3_next).1
  have hall_lt : ∀ k : ℕ,
      xs[(i₀ + k * (xs.length - 1)) % xs.length]'(Nat.mod_lt _ hlen) <
        xs[(i₀ + (k + 1) * (xs.length - 1)) % xs.length]'(Nat.mod_lt _ hlen) := by
    intro k
    set idx := (i₀ + (k + 1) * (xs.length - 1)) % xs.length
    have hidx_next : (idx + 1) % xs.length =
        (i₀ + k * (xs.length - 1)) % xs.length := by
      dsimp only [idx]
      have hstep : i₀ + (k + 1) * (xs.length - 1) + 1 =
          i₀ + k * (xs.length - 1) + xs.length := by
        have : 1 ≤ xs.length := hlen
        zify [this]
        ring
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hstep, Nat.add_mod_right]
    have h3_next : 3 ∣ xs[(idx + 1) % xs.length]'(Nat.mod_lt _ hlen) := by
      simpa only [hidx_next] using hall_dvd k
    have h2 := (hstep_dvd idx (Nat.mod_lt _ hlen) h3_next).2
    have hpos_next : 1 ≤ xs[(idx + 1) % xs.length]'(Nat.mod_lt _ hlen) :=
      hpos _ (List.getElem_mem _)
    have h2' : 2 * xs[(i₀ + k * (xs.length - 1)) % xs.length]'(Nat.mod_lt _ hlen) =
        xs[idx]'(Nat.mod_lt _ hlen) := by
      simpa only [hidx_next] using h2
    dsimp only [idx] at h2'
    have hpos_next' : 1 ≤ xs[(i₀ + k * (xs.length - 1)) % xs.length]'(Nat.mod_lt _ hlen) := by
      simpa only [hidx_next] using hpos_next
    omega
  have hmono : ∀ k : ℕ, 1 ≤ k →
      xs[(i₀ + 0 * (xs.length - 1)) % xs.length]'(Nat.mod_lt _ hlen) <
        xs[(i₀ + k * (xs.length - 1)) % xs.length]'(Nat.mod_lt _ hlen) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hall_lt 0
    | succ k _ ih => exact Nat.lt_trans ih (hall_lt k)
  have hwrap : (i₀ + xs.length * (xs.length - 1)) % xs.length =
      (i₀ + 0 * (xs.length - 1)) % xs.length := by
    rw [zero_mul, add_zero, Nat.add_mul_mod_self_left]
  have hcontra := hmono xs.length hlen
  simp only [hwrap] at hcontra
  exact Nat.lt_irrefl _ hcontra

/-- **Conjecture 1 (`LCC`)**: Every positive integer $n \ge 1$ with $n \not\equiv 0 \pmod 3$
belongs to at least one cycle in the Loosened Collatz graph. -/
def LoosenedCollatzCycleConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 3 ≠ 0 → ∃ xs : List ℕ, IsLoosenedCycle xs ∧ n ∈ xs

/-- Definitional unfolding of `LoosenedCollatzCycleConjecture`. -/
lemma loosenedCollatzCycleConjecture_def :
    LoosenedCollatzCycleConjecture =
      (∀ n : ℕ, 1 ≤ n → n % 3 ≠ 0 → ∃ xs : List ℕ, IsLoosenedCycle xs ∧ n ∈ xs) :=
  rfl

/-- Concrete witness from Section 1: $F_L([2]) = 1$, so `[2]` satisfies the LCF. -/
theorem satisfiesLCF_two :
    SatisfiesLCF [2] ∧ loosenedCollatzFunction [2] = 1 := by
  have hfl : loosenedCollatzFunction [2] = 1 := by
    norm_num [loosenedCollatzFunction_def, loosenedCollatzNumerator_def, loosenedCollatzDenom_def]
  exact ⟨⟨by decide, 1, le_rfl, hfl⟩, hfl⟩

/-- Concrete witness from Section 1: $F_L([0, 3, 2]) = 4$, so `[0, 3, 2]` satisfies the LCF. -/
theorem satisfiesLCF_zero_three_two :
    SatisfiesLCF [0, 3, 2] ∧ loosenedCollatzFunction [0, 3, 2] = 4 := by
  have hfl : loosenedCollatzFunction [0, 3, 2] = 4 := by
    norm_num [loosenedCollatzFunction_def, loosenedCollatzNumerator_def, loosenedCollatzDenom_def,
      Finset.sum_range_succ]
  exact ⟨⟨by decide, 4, by decide, hfl⟩, hfl⟩

/-- Concrete witness from Section 1: $F_L([2, 0, 3]) = 5$, so `[2, 0, 3]` satisfies the LCF. -/
theorem satisfiesLCF_two_zero_three :
    SatisfiesLCF [2, 0, 3] ∧ loosenedCollatzFunction [2, 0, 3] = 5 := by
  have hfl : loosenedCollatzFunction [2, 0, 3] = 5 := by
    norm_num [loosenedCollatzFunction_def, loosenedCollatzNumerator_def, loosenedCollatzDenom_def,
      Finset.sum_range_succ]
  exact ⟨⟨by decide, 5, by decide, hfl⟩, hfl⟩

/-- Concrete witness from Section 1: $F_L([3, 2, 0]) = 13$, so `[3, 2, 0]` satisfies the LCF. -/
theorem satisfiesLCF_three_two_zero :
    SatisfiesLCF [3, 2, 0] ∧ loosenedCollatzFunction [3, 2, 0] = 13 := by
  have hfl : loosenedCollatzFunction [3, 2, 0] = 13 := by
    norm_num [loosenedCollatzFunction_def, loosenedCollatzNumerator_def, loosenedCollatzDenom_def,
      Finset.sum_range_succ]
  exact ⟨⟨by decide, 13, by decide, hfl⟩, hfl⟩

/-- Concrete simple cycle from Section 1: $4 \to 13 \to 40 \to 20 \to 10 \to 5 \to 16 \to 8 \to 4$
is a valid cycle in the Loosened Collatz graph. -/
theorem isLoosenedCycle_four_thirteen_five :
    IsLoosenedCycle [4, 13, 40, 20, 10, 5, 16, 8] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
      Nat.reduceMod, List.getElem_cons_zero, List.getElem_cons_succ] at hi ⊢
  · clear hi; decide
  · clear hi; decide
  · clear hi; decide
  · clear hi; decide
  · clear hi; decide
  · clear hi; decide
  · clear hi; decide
  · clear hi; decide
  · omega

end Papers.arxiv_2109_01180
