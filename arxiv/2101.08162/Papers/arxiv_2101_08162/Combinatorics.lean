module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Clark, Alex Gonye, Steven J Miller,
   "Lessons from the German Tank Problem", arXiv:2101.08162 (v2),
   https://arxiv.org/abs/2101.08162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Identities and Sample Spaces for the German Tank Problem

This module formalizes the combinatorial prerequisites and uniform sampling spaces from Section 2
and Section 3 of Clark, Gonye, and Miller, *Lessons from the German Tank Problem*
(`arXiv:2101.08162v2`).

## Main declarations

- `Papers.arxiv_2101_08162.pascal_identity`: Pascal's identity
  $\binom{n + 1}{r} = \binom{n}{r} + \binom{n}{r - 1}$ for $1 \le r$, together with its
  subset-partition proof via `Finset.powersetCard`.
- `Papers.arxiv_2101_08162.hockey_stick_identity`: The hockey-stick binomial sum identity
  $\sum_{m = k}^{N} \binom{m}{k} = \binom{N + 1}{k + 1}$ proved by induction on $N$ from
  Pascal's identity.
- `Papers.arxiv_2101_08162.hockey_stick_identity_general`: The relabeled hockey-stick identity
  $\sum_{\ell = a}^{b} \binom{\ell}{a} = \binom{b + 1}{a + 1}$.
- `Papers.arxiv_2101_08162.knownMinSampleSpace`: The sample space of $k$-element subsets of
  $\{1, \dots, N\}$ with cardinality $\binom{N}{k}$ and uniform probability measure
  `knownMinUniformMeasure`.
- `Papers.arxiv_2101_08162.unknownMinSampleSpace`: The sample space of $k$-element subsets of
  $\{N_1, \dots, N_2\}$ with cardinality $\binom{N}{k}$ ($N = N_2 - N_1 + 1$) and uniform
  probability measure `unknownMinUniformMeasure`.

## Source correspondence

- `GTPv10.tex`: Section 2 (``, lines
  352–367), equations `\eqref{eq:pascalidentity}`, `\eqref{eq:secondcombidentity}`,
  `\eqref{eq:secondcombidentitygeneralized}`, and `\eqref{eq:secondcombidentitygeneralizednew}`
  (line 438).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_08162

open Finset MeasureTheory
open scoped ENNReal

/-! ### Pascal's identity and combinatorial subset-partition proof -/

/-- Pascal's identity: for $1 \le r$, $\binom{n + 1}{r} = \binom{n}{r} + \binom{n}{r - 1}$. -/
theorem pascal_identity (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Nat.choose (n + 1) r = Nat.choose n r + Nat.choose n (r - 1) := by
  cases r with
  | zero => omega
  | succ r' =>
    simp only [Nat.succ_sub_one, Nat.choose_succ_succ']
    ring

/-- Combinatorial proof of Pascal's identity by partitioning the $r$-element subsets of
`Finset.range (n + 1)` into those avoiding `n` and those containing `n`, written in the
paper's form $\binom{n+1}{r} = \binom{1}{0}\binom{n}{r} + \binom{1}{1}\binom{n}{r-1}$. -/
theorem pascal_identity_combinatorial (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Nat.choose (n + 1) r =
      Nat.choose 1 0 * Nat.choose n r + Nat.choose 1 1 * Nat.choose n (r - 1) := by
  classical
  cases r with
  | zero => omega
  | succ r' =>
    have hcard :
        ((Finset.range (n + 1)).powersetCard (r' + 1)).card =
          ((Finset.range n).powersetCard (r' + 1)).card +
            ((Finset.range n).powersetCard r').card := by
      rw [Finset.range_add_one, Finset.powersetCard_succ_insert Finset.notMem_range_self,
        Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Nat.add_comm]
      · intro A hA B hB hEq
        rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
        have hAn : n ∉ A := fun h ↦ Finset.notMem_range_self (hA.1 h)
        have hBn : n ∉ B := fun h ↦ Finset.notMem_range_self (hB.1 h)
        calc
          A = (insert n A).erase n := (Finset.erase_insert hAn).symm
          _ = (insert n B).erase n := by rw [hEq]
          _ = B := Finset.erase_insert hBn
      · rw [Finset.disjoint_left]
        intro S hS₁ hS₂
        rw [Finset.mem_powersetCard] at hS₁
        rw [Finset.mem_image] at hS₂
        rcases hS₂ with ⟨A, _, rfl⟩
        exact Finset.notMem_range_self (hS₁.1 (Finset.mem_insert_self n A))
    simpa [Finset.card_powersetCard, Finset.card_range] using hcard

/-! ### Hockey-stick binomial sum identities -/

/-- Hockey-stick binomial identity:
$\sum_{m = k}^{N} \binom{m}{k} = \binom{N + 1}{k + 1}$.

Proved by induction on $N$ starting from $N = k$ and applying Pascal's identity at each step. -/
theorem hockey_stick_identity (k N : ℕ) :
    (∑ m ∈ Finset.Icc k N, Nat.choose m k) = Nat.choose (N + 1) (k + 1) := by
  induction N with
  | zero =>
    cases k with
    | zero => simp
    | succ k' =>
      simp [Nat.choose_eq_zero_of_lt (show 1 < k' + 1 + 1 by omega)]
  | succ N ih =>
    by_cases hkN : k ≤ N
    · rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_comm,
        ← Nat.choose_succ_succ' (N + 1) k]
    · by_cases hkN1 : k = N + 1
      · subst hkN1
        simp
      · have hemp : Finset.Icc k (N + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        have hzero : Nat.choose (N + 1 + 1) (k + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        rw [hemp, Finset.sum_empty, hzero]

/-- Generalized hockey-stick binomial identity:
$\sum_{\ell = a}^{b} \binom{\ell}{a} = \binom{b + 1}{a + 1}$. -/
theorem hockey_stick_identity_general (a b : ℕ) :
    (∑ l ∈ Finset.Icc a b, Nat.choose l a) = Nat.choose (b + 1) (a + 1) :=
  hockey_stick_identity a b

/-! ### Sample spaces and uniform probability measures -/

/-- The sample space of $k$-element subsets of $\{1, \dots, N\}$ for the known-minimum German
Tank Problem. -/
@[expose] def knownMinSampleSpace (N k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powersetCard k

lemma knownMinSampleSpace_def (N k : ℕ) :
    knownMinSampleSpace N k = (Finset.Icc 1 N).powersetCard k := rfl

@[simp]
lemma mem_knownMinSampleSpace {N k : ℕ} {A : Finset ℕ} :
    A ∈ knownMinSampleSpace N k ↔ A ⊆ Finset.Icc 1 N ∧ A.card = k := by
  simp [knownMinSampleSpace_def, Finset.mem_powersetCard]

/-- The cardinality of `knownMinSampleSpace N k` is $\binom{N}{k}$. -/
@[simp]
theorem card_knownMinSampleSpace (N k : ℕ) :
    (knownMinSampleSpace N k).card = Nat.choose N k := by
  simp [knownMinSampleSpace_def, Finset.card_powersetCard, Nat.card_Icc]

/-- When $k \le N$, `knownMinSampleSpace N k` is nonempty. -/
theorem knownMinSampleSpace_nonempty {N k : ℕ} (hk : k ≤ N) :
    (knownMinSampleSpace N k).Nonempty := by
  rw [← Finset.card_pos, card_knownMinSampleSpace]
  exact Nat.choose_pos hk

/-- Uniform probability measure on the $k$-element subsets of $\{1, \dots, N\}$. -/
@[expose] noncomputable def knownMinUniformMeasure (N k : ℕ) : Measure (Finset ℕ) :=
  Measure.uniformOfFinset (knownMinSampleSpace N k)

lemma knownMinUniformMeasure_def (N k : ℕ) :
    knownMinUniformMeasure N k = Measure.uniformOfFinset (knownMinSampleSpace N k) := rfl

/-- The uniform probability of an event $E$ in `knownMinSampleSpace N k` is
$\#\{A \in \text{knownMinSampleSpace } N\ k \mid A \in E\} / \binom{N}{k}$. -/
theorem knownMinUniformMeasure_apply (N k : ℕ) (E : Set (Finset ℕ))
    [DecidablePred (· ∈ E)] :
    knownMinUniformMeasure N k E =
      (((knownMinSampleSpace N k).filter (fun A ↦ A ∈ E)).card : ℝ≥0∞) /
        (Nat.choose N k : ℝ≥0∞) := by
  rw [knownMinUniformMeasure_def, Measure.uniformOfFinset_apply, card_knownMinSampleSpace]
  congr 3
  ext A
  simp

/-- The sample space of $k$-element subsets of $\{N_1, \dots, N_2\}$ for the unknown-minimum
German Tank Problem. -/
@[expose] def unknownMinSampleSpace (N₁ N₂ : ℤ) (k : ℕ) : Finset (Finset ℤ) :=
  (Finset.Icc N₁ N₂).powersetCard k

lemma unknownMinSampleSpace_def (N₁ N₂ : ℤ) (k : ℕ) :
    unknownMinSampleSpace N₁ N₂ k = (Finset.Icc N₁ N₂).powersetCard k := rfl

@[simp]
lemma mem_unknownMinSampleSpace {N₁ N₂ : ℤ} {k : ℕ} {A : Finset ℤ} :
    A ∈ unknownMinSampleSpace N₁ N₂ k ↔ A ⊆ Finset.Icc N₁ N₂ ∧ A.card = k := by
  simp [unknownMinSampleSpace_def, Finset.mem_powersetCard]

/-- The cardinality of `unknownMinSampleSpace N₁ N₂ k` is $\binom{N}{k}$ where
$N = (N_2 - N_1 + 1).\text{toNat}$. -/
@[simp]
theorem card_unknownMinSampleSpace (N₁ N₂ : ℤ) (k : ℕ) :
    (unknownMinSampleSpace N₁ N₂ k).card = Nat.choose (N₂ - N₁ + 1).toNat k := by
  simp only [unknownMinSampleSpace_def, Finset.card_powersetCard, Int.card_Icc]
  congr 2
  omega

/-- When $k \le (N_2 - N_1 + 1).\text{toNat}$, `unknownMinSampleSpace N₁ N₂ k` is nonempty. -/
theorem unknownMinSampleSpace_nonempty {N₁ N₂ : ℤ} {k : ℕ}
    (hk : k ≤ (N₂ - N₁ + 1).toNat) :
    (unknownMinSampleSpace N₁ N₂ k).Nonempty := by
  rw [← Finset.card_pos, card_unknownMinSampleSpace]
  exact Nat.choose_pos hk

/-- Uniform probability measure on the $k$-element subsets of $\{N_1, \dots, N_2\}$. -/
@[expose] noncomputable def unknownMinUniformMeasure (N₁ N₂ : ℤ) (k : ℕ) : Measure (Finset ℤ) :=
  Measure.uniformOfFinset (unknownMinSampleSpace N₁ N₂ k)

lemma unknownMinUniformMeasure_def (N₁ N₂ : ℤ) (k : ℕ) :
    unknownMinUniformMeasure N₁ N₂ k =
      Measure.uniformOfFinset (unknownMinSampleSpace N₁ N₂ k) := rfl

/-- The uniform probability of an event $E$ in `unknownMinSampleSpace N₁ N₂ k` is
$\#\{A \in \text{unknownMinSampleSpace } N_1\ N_2\ k \mid A \in E\} / \binom{N}{k}$. -/
theorem unknownMinUniformMeasure_apply (N₁ N₂ : ℤ) (k : ℕ) (E : Set (Finset ℤ))
    [DecidablePred (· ∈ E)] :
    unknownMinUniformMeasure N₁ N₂ k E =
      (((unknownMinSampleSpace N₁ N₂ k).filter (fun A ↦ A ∈ E)).card : ℝ≥0∞) /
        (Nat.choose (N₂ - N₁ + 1).toNat k : ℝ≥0∞) := by
  rw [unknownMinUniformMeasure_def, Measure.uniformOfFinset_apply, card_unknownMinSampleSpace]
  congr 3
  ext A
  simp

end Papers.arxiv_2101_08162
