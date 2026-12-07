module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seong-Joon Park, Yongwoo Lee, Jong-Seon No,
   "Iterative DNA Coding Scheme With GC Balance and Run-Length Constraints Using a Greedy
   Algorithm", arXiv:2103.03540 (v3), https://arxiv.org/abs/2103.03540, DOI:
   https://doi.org/10.23919/JCN.2022.000008. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03540.GreedyMapping

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Single-Nucleotide Substitution Bit-Error Analysis (Table 1 and Section IV-A)

This module formalizes the single-nucleotide substitution bit-error analysis of Seong-Joon Park,
Yongwoo Lee, and Jong-Seon No, *"Iterative DNA Coding Scheme With GC Balance and Run-Length
Constraints Using a Greedy Algorithm"* (`arXiv:2103.03540v3`), covering Section III-B.1 Table 1
(`main.tex:636–650`) and Section IV-A (`main.tex:949–953`):

1. **Valid single-nucleotide substitutions in $\mathbf{X}_2$**:
   - Single-nucleotide substitution `substituteDNA3` and the set `validSingleSubstitutions b₁ b₂`
     of all $28$ valid single-nucleotide transitions from base `b₁` to base `b₂` within the
     constrained 48-element block set $\mathbf{X}_2$ (`card_validSingleSubstitutions`).
2. **Exact average bit errors across all 12 directed base substitutions (Table 1)**:
   - Exact rational computation of `avgSubstitutionBitError b₁ b₂` for all $12$ directed pairs of
     distinct nucleotides ($2$, $33/14 \approx 2.357$, $31/14 \approx 2.214$, $5/2 = 2.5$, and
     $20/7 \approx 2.857$), verifying every entry of the third row of Table 1.
3. **Weighted average bit-error reduction vs. random mapping (Section IV-A)**:
   - Experimental base-to-base substitution error probabilities `subErrorProbPercent` (second row
     of Table 1, summing to $99.997\%$), the proposed weighted average bit error
     `proposedAvgBitError = 656717 / 280000` ($\approx 2.3454$ bits) and its normalized value
     `proposedAvgBitErrorNormalized = 65671700 / 27999160` ($\approx 2.3455$ bits), the random
     mapping average bit error `randomAvgBitError = 416 / 141` ($\approx 2.9504$ bits) over all
     $\binom{48}{2} = 1128$ distinct symbol pairs, and the resulting $0.6049$-bit ($20.5\%$)
     reduction.

## Main declarations

- `Papers.arxiv_2103_03540.substituteDNA3`,
  `Papers.arxiv_2103_03540.validSingleSubstitutions`,
  `Papers.arxiv_2103_03540.card_validSingleSubstitutions`,
  `Papers.arxiv_2103_03540.totalSubstitutionBitError`,
  `Papers.arxiv_2103_03540.avgSubstitutionBitError`
- `Papers.arxiv_2103_03540.subErrorProbPercent`,
  `Papers.arxiv_2103_03540.sum_subErrorProbPercent`,
  `Papers.arxiv_2103_03540.proposedAvgBitError`,
  `Papers.arxiv_2103_03540.proposedAvgBitErrorNormalized`,
  `Papers.arxiv_2103_03540.distinctSymbolPairs`,
  `Papers.arxiv_2103_03540.totalRandomBitError`,
  `Papers.arxiv_2103_03540.randomAvgBitError`,
  `Papers.arxiv_2103_03540.proposedAvgBitError_lt_randomAvgBitError`,
  `Papers.arxiv_2103_03540.abs_sub_randomAvgBitError_proposedAvgBitError`,
  `Papers.arxiv_2103_03540.abs_relativeBitErrorReduction`

## Source correspondence

- `arXiv:2103.03540v3`, Section III-B.1, Table 1 (`main.tex:636–650`), `main.tex:740–774`, and
  Section IV-A (`main.tex:949–953`) — `substituteDNA3`, `validSingleSubstitutions`,
  `card_validSingleSubstitutions`, `totalSubstitutionBitError`, `avgSubstitutionBitError`,
  `subErrorProbPercent`, `sum_subErrorProbPercent`, `proposedAvgBitError`,
  `proposedAvgBitErrorNormalized`, `distinctSymbolPairs`, `totalRandomBitError`,
  `randomAvgBitError`, `proposedAvgBitError_lt_randomAvgBitError`,
  `abs_sub_randomAvgBitError_proposedAvgBitError`, `abs_relativeBitErrorReduction`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_03540

open scoped BigOperators Matrix

/-! ## Section III-B.1 & Section IV-A: Single-Nucleotide Substitution Bit Error Analysis -/

/-- Single-nucleotide substitution at position `pos : Fin 3` of a 3-nt block `w`, replacing
`w pos` with `b`. -/
def substituteDNA3 (w : Fin 3 → Nucleotide) (pos : Fin 3) (b : Nucleotide) :
    Fin 3 → Nucleotide :=
  Function.update w pos b

lemma substituteDNA3_def (w : Fin 3 → Nucleotide) (pos : Fin 3) (b : Nucleotide) :
    substituteDNA3 w pos b = Function.update w pos b := by rfl

@[simp, grind =] lemma substituteDNA3_self (w : Fin 3 → Nucleotide) (pos : Fin 3)
    (b : Nucleotide) :
    substituteDNA3 w pos b pos = b := by
  simp [substituteDNA3]

@[simp, grind =] lemma substituteDNA3_ne (w : Fin 3 → Nucleotide) {pos i : Fin 3}
    (b : Nucleotide) (h : i ≠ pos) :
    substituteDNA3 w pos b i = w i := by
  simp [substituteDNA3, h]

/-- The finite set of valid single-nucleotide substitution events `(s, pos, s')` in the 48-ary
mapping table from base `b₁` to base `b₂`: symbol `s` has base `b₁` at coordinate `pos`, and
substituting `b₂` at `pos` produces the valid 3-nt codeword of symbol `s'`. -/
def validSingleSubstitutions (b₁ b₂ : Nucleotide) : Finset (Symbol48 × Fin 3 × Symbol48) :=
  Finset.univ.filter fun e ↦
    greedyDNAMap e.1 e.2.1 = b₁ ∧
      substituteDNA3 (greedyDNAMap e.1) e.2.1 b₂ = greedyDNAMap e.2.2

lemma validSingleSubstitutions_def (b₁ b₂ : Nucleotide) :
    validSingleSubstitutions b₁ b₂ =
      Finset.univ.filter fun e ↦
        greedyDNAMap e.1 e.2.1 = b₁ ∧
          substituteDNA3 (greedyDNAMap e.1) e.2.1 b₂ = greedyDNAMap e.2.2 := by rfl

@[simp, grind =] lemma mem_validSingleSubstitutions_iff {b₁ b₂ : Nucleotide}
    {e : Symbol48 × Fin 3 × Symbol48} :
    e ∈ validSingleSubstitutions b₁ b₂ ↔
      greedyDNAMap e.1 e.2.1 = b₁ ∧
        substituteDNA3 (greedyDNAMap e.1) e.2.1 b₂ = greedyDNAMap e.2.2 := by
  simp [validSingleSubstitutions]

/-- Explicit inverse lookup for `greedyDNAMap`, mapping each 3-nt block `w ∈ runLengthBlockSet 3 1`
(encoded via $16 w_0 + 4 w_1 + w_2 \in \{0, \dots, 63\}$) to `some s` where
`greedyDNAMap s = w`, and blocks with $w_1 = w_2$ to `none`. -/
private def invGreedyDNAMap (w : Fin 3 → Nucleotide) : Option Symbol48 :=
  match 16 * (w 0).val + 4 * (w 1).val + (w 2).val with
  | 1  => some 0
  | 2  => some 24
  | 3  => some 1
  | 4  => some 10
  | 6  => some 11
  | 7  => some 9
  | 8  => some 46
  | 9  => some 4
  | 11 => some 5
  | 12 => some 13
  | 13 => some 12
  | 14 => some 42
  | 17 => some 20
  | 18 => some 29
  | 19 => some 28
  | 20 => some 30
  | 22 => some 31
  | 23 => some 26
  | 24 => some 47
  | 25 => some 37
  | 27 => some 7
  | 28 => some 45
  | 29 => some 39
  | 30 => some 41
  | 33 => some 34
  | 34 => some 8
  | 35 => some 3
  | 36 => some 14
  | 38 => some 32
  | 39 => some 25
  | 40 => some 44
  | 41 => some 35
  | 43 => some 33
  | 44 => some 15
  | 45 => some 38
  | 46 => some 40
  | 49 => some 21
  | 50 => some 16
  | 51 => some 2
  | 52 => some 19
  | 54 => some 17
  | 55 => some 27
  | 56 => some 36
  | 57 => some 23
  | 59 => some 6
  | 60 => some 18
  | 61 => some 22
  | 62 => some 43
  | _  => none

private lemma invGreedyDNAMap_greedyDNAMap (s : Symbol48) :
    invGreedyDNAMap (greedyDNAMap s) = some s := by
  revert s; decide

private lemma greedyDNAMap_of_invGreedyDNAMap (w : Fin 3 → Nucleotide) :
    ((invGreedyDNAMap w).all fun s' ↦ decide (w = greedyDNAMap s')) = true := by
  revert w; decide

private lemma invGreedyDNAMap_eq_some_iff (w : Fin 3 → Nucleotide) (s' : Symbol48) :
    invGreedyDNAMap w = some s' ↔ w = greedyDNAMap s' := by
  constructor
  · intro h
    have hw := greedyDNAMap_of_invGreedyDNAMap w
    simpa [h] using hw
  · rintro rfl
    exact invGreedyDNAMap_greedyDNAMap s'

private lemma sum_ite_eq_greedyDNAMap (P : Prop) [Decidable P]
    (w : Fin 3 → Nucleotide) (f : Symbol48 → ℕ) :
    (∑ s' : Symbol48, if P ∧ w = greedyDNAMap s' then f s' else 0) =
      if P then (invGreedyDNAMap w).elim 0 f else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, ↓reduceIte, ← invGreedyDNAMap_eq_some_iff]
    cases h : invGreedyDNAMap w with
    | none => simp
    | some s₀ => simp
  · simp [hP]

private lemma card_validSingleSubstitutions_eq_sum (b₁ b₂ : Nucleotide) :
    (validSingleSubstitutions b₁ b₂).card =
      ∑ s : Symbol48, ∑ pos : Fin 3,
        if greedyDNAMap s pos = b₁ then
          (invGreedyDNAMap (substituteDNA3 (greedyDNAMap s) pos b₂)).elim 0 (fun _ ↦ 1)
        else 0 := by
  rw [validSingleSubstitutions_def, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pos _ ↦ ?_
  exact sum_ite_eq_greedyDNAMap (greedyDNAMap s pos = b₁)
    (substituteDNA3 (greedyDNAMap s) pos b₂) (fun _ ↦ 1)

/-- For every pair of distinct nucleotides `b₁ ≠ b₂`, there are exactly $28$ valid
single-nucleotide substitution transitions from `b₁` to `b₂` within the 48-element block set
$\mathbf{X}_2$ ($12$ at position $0$, $8$ at position $1$, and $8$ at position $2$). -/
theorem card_validSingleSubstitutions {b₁ b₂ : Nucleotide} (h : b₁ ≠ b₂) :
    (validSingleSubstitutions b₁ b₂).card = 28 := by
  rw [card_validSingleSubstitutions_eq_sum]
  revert h; revert b₁ b₂; decide

/-- When `b₁ = b₂`, the valid single-nucleotide transitions correspond to the $36$ occurrences of
base `b` across the 48 trinucleotide blocks. -/
theorem card_validSingleSubstitutions_self (b : Nucleotide) :
    (validSingleSubstitutions b b).card = 36 := by
  rw [card_validSingleSubstitutions_eq_sum]
  revert b; decide

/-- The sum of 6-bit Hamming distances between the original 48-ary symbol `s` and the substituted
48-ary symbol `s'` across all valid single-nucleotide substitutions from `b₁` to `b₂`. -/
def totalSubstitutionBitError (b₁ b₂ : Nucleotide) : ℕ :=
  ∑ e ∈ validSingleSubstitutions b₁ b₂, hammingDist (symbolToBits e.1) (symbolToBits e.2.2)

lemma totalSubstitutionBitError_def (b₁ b₂ : Nucleotide) :
    totalSubstitutionBitError b₁ b₂ =
      ∑ e ∈ validSingleSubstitutions b₁ b₂,
        hammingDist (symbolToBits e.1) (symbolToBits e.2.2) := by rfl

private lemma totalSubstitutionBitError_eq_sum (b₁ b₂ : Nucleotide) :
    totalSubstitutionBitError b₁ b₂ =
      ∑ s : Symbol48, ∑ pos : Fin 3,
        if greedyDNAMap s pos = b₁ then
          (invGreedyDNAMap (substituteDNA3 (greedyDNAMap s) pos b₂)).elim 0
            (fun s' ↦ hammingDist (symbolToBits s) (symbolToBits s'))
        else 0 := by
  rw [totalSubstitutionBitError_def, validSingleSubstitutions_def, Finset.sum_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pos _ ↦ ?_
  exact sum_ite_eq_greedyDNAMap (greedyDNAMap s pos = b₁)
    (substituteDNA3 (greedyDNAMap s) pos b₂)
    (fun s' ↦ hammingDist (symbolToBits s) (symbolToBits s'))

/-- Total bit error is symmetric under swapping the source and target bases `b₁` and `b₂`. -/
theorem totalSubstitutionBitError_comm (b₁ b₂ : Nucleotide) :
    totalSubstitutionBitError b₁ b₂ = totalSubstitutionBitError b₂ b₁ := by
  rw [totalSubstitutionBitError_eq_sum, totalSubstitutionBitError_eq_sum]
  revert b₁ b₂; decide

@[simp, grind =] lemma totalSubstitutionBitError_self (b : Nucleotide) :
    totalSubstitutionBitError b b = 0 := by
  rw [totalSubstitutionBitError_eq_sum]
  revert b; decide

@[simp, grind =] lemma totalSubstitutionBitError_G_A :
    totalSubstitutionBitError nucleotideG nucleotideA = 56 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_G_T :
    totalSubstitutionBitError nucleotideG nucleotideT = 66 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_C_A :
    totalSubstitutionBitError nucleotideC nucleotideA = 62 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_C_T :
    totalSubstitutionBitError nucleotideC nucleotideT = 66 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_T_C :
    totalSubstitutionBitError nucleotideT nucleotideC = 66 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_A_G :
    totalSubstitutionBitError nucleotideA nucleotideG = 56 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_T_A :
    totalSubstitutionBitError nucleotideT nucleotideA = 70 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_A_T :
    totalSubstitutionBitError nucleotideA nucleotideT = 70 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_T_G :
    totalSubstitutionBitError nucleotideT nucleotideG = 66 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_G_C :
    totalSubstitutionBitError nucleotideG nucleotideC = 80 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_A_C :
    totalSubstitutionBitError nucleotideA nucleotideC = 62 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

@[simp, grind =] lemma totalSubstitutionBitError_C_G :
    totalSubstitutionBitError nucleotideC nucleotideG = 80 := by
  rw [totalSubstitutionBitError_eq_sum]; decide

/-- The average number of bit errors caused by a single-nucleotide substitution from base `b₁` to
base `b₂` across all valid transitions in the 48-ary greedy mapping table. -/
def avgSubstitutionBitError (b₁ b₂ : Nucleotide) : ℚ :=
  (totalSubstitutionBitError b₁ b₂ : ℚ) / ((validSingleSubstitutions b₁ b₂).card : ℚ)

lemma avgSubstitutionBitError_def (b₁ b₂ : Nucleotide) :
    avgSubstitutionBitError b₁ b₂ =
      (totalSubstitutionBitError b₁ b₂ : ℚ) / ((validSingleSubstitutions b₁ b₂).card : ℚ) := by rfl

/-- Average substitution bit error is symmetric under swapping `b₁` and `b₂`. -/
theorem avgSubstitutionBitError_comm (b₁ b₂ : Nucleotide) :
    avgSubstitutionBitError b₁ b₂ = avgSubstitutionBitError b₂ b₁ := by
  by_cases h : b₁ = b₂
  · subst h; rfl
  · rw [avgSubstitutionBitError_def, avgSubstitutionBitError_def,
      totalSubstitutionBitError_comm, card_validSingleSubstitutions h,
      card_validSingleSubstitutions (Ne.symm h)]

@[simp, grind =] lemma avgSubstitutionBitError_self (b : Nucleotide) :
    avgSubstitutionBitError b b = 0 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_self]
  simp

/-- Average bit error for a $G \to A$ single-nucleotide substitution: $56 / 28 = 2$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_G_A :
    avgSubstitutionBitError nucleotideG nucleotideA = 2 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_G_A,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for a $G \to T$ single-nucleotide substitution:
$66 / 28 = 33 / 14 \approx 2.357$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_G_T :
    avgSubstitutionBitError nucleotideG nucleotideT = 33 / 14 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_G_T,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for a $C \to A$ single-nucleotide substitution:
$62 / 28 = 31 / 14 \approx 2.214$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_C_A :
    avgSubstitutionBitError nucleotideC nucleotideA = 31 / 14 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_C_A,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for a $C \to T$ single-nucleotide substitution:
$66 / 28 = 33 / 14 \approx 2.357$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_C_T :
    avgSubstitutionBitError nucleotideC nucleotideT = 33 / 14 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_C_T,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for a $T \to C$ single-nucleotide substitution:
$66 / 28 = 33 / 14 \approx 2.357$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_T_C :
    avgSubstitutionBitError nucleotideT nucleotideC = 33 / 14 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_T_C,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for an $A \to G$ single-nucleotide substitution: $56 / 28 = 2$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_A_G :
    avgSubstitutionBitError nucleotideA nucleotideG = 2 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_A_G,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for a $T \to A$ single-nucleotide substitution:
$70 / 28 = 5 / 2 = 2.5$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_T_A :
    avgSubstitutionBitError nucleotideT nucleotideA = 5 / 2 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_T_A,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for an $A \to T$ single-nucleotide substitution:
$70 / 28 = 5 / 2 = 2.5$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_A_T :
    avgSubstitutionBitError nucleotideA nucleotideT = 5 / 2 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_A_T,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for a $T \to G$ single-nucleotide substitution:
$66 / 28 = 33 / 14 \approx 2.357$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_T_G :
    avgSubstitutionBitError nucleotideT nucleotideG = 33 / 14 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_T_G,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for a $G \to C$ single-nucleotide substitution:
$80 / 28 = 20 / 7 \approx 2.857$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_G_C :
    avgSubstitutionBitError nucleotideG nucleotideC = 20 / 7 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_G_C,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for an $A \to C$ single-nucleotide substitution:
$62 / 28 = 31 / 14 \approx 2.214$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_A_C :
    avgSubstitutionBitError nucleotideA nucleotideC = 31 / 14 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_A_C,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- Average bit error for a $C \to G$ single-nucleotide substitution:
$80 / 28 = 20 / 7 \approx 2.857$ bits. -/
@[simp, grind =] theorem avgSubstitutionBitError_C_G :
    avgSubstitutionBitError nucleotideC nucleotideG = 20 / 7 := by
  rw [avgSubstitutionBitError_def, totalSubstitutionBitError_C_G,
    card_validSingleSubstitutions (by decide)]
  norm_num

/-- The 3-decimal values $2.357$, $2.214$, and $2.857$ reported in the average bit error row match
the exact rational values $33/14$, $31/14$, and $20/7$ to within $10^{-3}$. -/
theorem avgSubstitutionBitError_decimal_approximations :
    |avgSubstitutionBitError nucleotideG nucleotideT - 2357 / 1000| < 1 / 1000 ∧
      |avgSubstitutionBitError nucleotideC nucleotideA - 2214 / 1000| < 1 / 1000 ∧
      |avgSubstitutionBitError nucleotideG nucleotideC - 2857 / 1000| < 1 / 1000 := by
  rw [avgSubstitutionBitError_G_T, avgSubstitutionBitError_C_A, avgSubstitutionBitError_G_C]
  norm_num

/-- Experimental base-to-base substitution error probability percentages ($\%$) across the 12
directed base pairs from Table 1 (`main.tex:636–650`). -/
def subErrorProbPercent (b₁ b₂ : Nucleotide) : ℚ :=
  match b₁.val, b₂.val with
  | 2, 0 => 14133 / 1000 -- G to A (14.133%)
  | 2, 3 => 13773 / 1000 -- G to T (13.773%)
  | 1, 0 => 8894 / 1000  -- C to A (8.894%)
  | 1, 3 => 7842 / 1000  -- C to T (7.842%)
  | 3, 1 => 7142 / 1000  -- T to C (7.142%)
  | 0, 2 => 7067 / 1000  -- A to G (7.067%)
  | 3, 0 => 7050 / 1000  -- T to A (7.050%)
  | 0, 3 => 7046 / 1000  -- A to T (7.046%)
  | 3, 2 => 6948 / 1000  -- T to G (6.948%)
  | 2, 1 => 6889 / 1000  -- G to C (6.889%)
  | 0, 1 => 6826 / 1000  -- A to C (6.826%)
  | 1, 2 => 6387 / 1000  -- C to G (6.387%)
  | _, _ => 0

@[simp, grind =] lemma subErrorProbPercent_self (b : Nucleotide) :
    subErrorProbPercent b b = 0 := by
  fin_cases b <;> rfl

@[simp, grind =] lemma subErrorProbPercent_G_A :
    subErrorProbPercent nucleotideG nucleotideA = 14133 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_G_T :
    subErrorProbPercent nucleotideG nucleotideT = 13773 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_C_A :
    subErrorProbPercent nucleotideC nucleotideA = 8894 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_C_T :
    subErrorProbPercent nucleotideC nucleotideT = 7842 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_T_C :
    subErrorProbPercent nucleotideT nucleotideC = 7142 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_A_G :
    subErrorProbPercent nucleotideA nucleotideG = 7067 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_T_A :
    subErrorProbPercent nucleotideT nucleotideA = 7050 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_A_T :
    subErrorProbPercent nucleotideA nucleotideT = 7046 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_T_G :
    subErrorProbPercent nucleotideT nucleotideG = 6948 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_G_C :
    subErrorProbPercent nucleotideG nucleotideC = 6889 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_A_C :
    subErrorProbPercent nucleotideA nucleotideC = 6826 / 1000 := by rfl

@[simp, grind =] lemma subErrorProbPercent_C_G :
    subErrorProbPercent nucleotideC nucleotideG = 6387 / 1000 := by rfl

/-- The rounded 3-decimal substitution percentages in Table 1 sum to $99.997\%$. -/
theorem sum_subErrorProbPercent :
    ∑ b₁ : Nucleotide, ∑ b₂ : Nucleotide, subErrorProbPercent b₁ b₂ = 99997 / 1000 := by
  simp only [Fin.sum_univ_four]
  change subErrorProbPercent nucleotideA nucleotideA + subErrorProbPercent nucleotideA nucleotideC +
      subErrorProbPercent nucleotideA nucleotideG + subErrorProbPercent nucleotideA nucleotideT +
      (subErrorProbPercent nucleotideC nucleotideA + subErrorProbPercent nucleotideC nucleotideC +
        subErrorProbPercent nucleotideC nucleotideG + subErrorProbPercent nucleotideC nucleotideT) +
      (subErrorProbPercent nucleotideG nucleotideA + subErrorProbPercent nucleotideG nucleotideC +
        subErrorProbPercent nucleotideG nucleotideG + subErrorProbPercent nucleotideG nucleotideT) +
      (subErrorProbPercent nucleotideT nucleotideA + subErrorProbPercent nucleotideT nucleotideC +
        subErrorProbPercent nucleotideT nucleotideG + subErrorProbPercent nucleotideT nucleotideT) =
      99997 / 1000
  rw [subErrorProbPercent_self, subErrorProbPercent_A_C, subErrorProbPercent_A_G,
    subErrorProbPercent_A_T, subErrorProbPercent_C_A, subErrorProbPercent_self,
    subErrorProbPercent_C_G, subErrorProbPercent_C_T, subErrorProbPercent_G_A,
    subErrorProbPercent_G_C, subErrorProbPercent_self, subErrorProbPercent_G_T,
    subErrorProbPercent_T_A, subErrorProbPercent_T_C, subErrorProbPercent_T_G,
    subErrorProbPercent_self]
  norm_num

/-- Every directed substitution between distinct bases has strictly positive experimental error
probability percentage. -/
lemma subErrorProbPercent_pos {b₁ b₂ : Nucleotide} (h : b₁ ≠ b₂) :
    0 < subErrorProbPercent b₁ b₂ := by
  fin_cases b₁ <;> fin_cases b₂ <;>
    first | exact False.elim (h rfl) | norm_num [subErrorProbPercent]

/-- A substitution error from $G$ to $A$ ($14.133\%$) has the highest probability among all base
pairs. -/
theorem subErrorProbPercent_le_G_A (b₁ b₂ : Nucleotide) :
    subErrorProbPercent b₁ b₂ ≤ subErrorProbPercent nucleotideG nucleotideA := by
  rw [subErrorProbPercent_G_A]
  fin_cases b₁ <;> fin_cases b₂ <;> norm_num [subErrorProbPercent]

/-- A substitution error from $C$ to $G$ ($6.387\%$) has the lowest probability among all pairs of
distinct bases. -/
theorem subErrorProbPercent_C_G_le {b₁ b₂ : Nucleotide} (h : b₁ ≠ b₂) :
    subErrorProbPercent nucleotideC nucleotideG ≤ subErrorProbPercent b₁ b₂ := by
  rw [subErrorProbPercent_C_G]
  fin_cases b₁ <;> fin_cases b₂ <;>
    first | exact False.elim (h rfl) | norm_num [subErrorProbPercent]

/-- The weighted average number of bit errors per single-nucleotide substitution for the proposed
greedy 48-ary mapping table. -/
def proposedAvgBitError : ℚ :=
  ∑ b₁ : Nucleotide, ∑ b₂ : Nucleotide,
    (subErrorProbPercent b₁ b₂ / 100) * avgSubstitutionBitError b₁ b₂

lemma proposedAvgBitError_def :
    proposedAvgBitError =
      ∑ b₁ : Nucleotide, ∑ b₂ : Nucleotide,
        (subErrorProbPercent b₁ b₂ / 100) * avgSubstitutionBitError b₁ b₂ := by rfl

/-- Exact rational evaluation of `proposedAvgBitError`: $656717 / 280000 \approx 2.3454179$
bits. -/
theorem proposedAvgBitError_eq :
    proposedAvgBitError = 656717 / 280000 := by
  rw [proposedAvgBitError_def]
  simp only [Fin.sum_univ_four]
  change
    (subErrorProbPercent nucleotideA nucleotideA / 100) *
        avgSubstitutionBitError nucleotideA nucleotideA +
      (subErrorProbPercent nucleotideA nucleotideC / 100) *
        avgSubstitutionBitError nucleotideA nucleotideC +
      (subErrorProbPercent nucleotideA nucleotideG / 100) *
        avgSubstitutionBitError nucleotideA nucleotideG +
      (subErrorProbPercent nucleotideA nucleotideT / 100) *
        avgSubstitutionBitError nucleotideA nucleotideT +
      ((subErrorProbPercent nucleotideC nucleotideA / 100) *
          avgSubstitutionBitError nucleotideC nucleotideA +
        (subErrorProbPercent nucleotideC nucleotideC / 100) *
          avgSubstitutionBitError nucleotideC nucleotideC +
        (subErrorProbPercent nucleotideC nucleotideG / 100) *
          avgSubstitutionBitError nucleotideC nucleotideG +
        (subErrorProbPercent nucleotideC nucleotideT / 100) *
          avgSubstitutionBitError nucleotideC nucleotideT) +
      ((subErrorProbPercent nucleotideG nucleotideA / 100) *
          avgSubstitutionBitError nucleotideG nucleotideA +
        (subErrorProbPercent nucleotideG nucleotideC / 100) *
          avgSubstitutionBitError nucleotideG nucleotideC +
        (subErrorProbPercent nucleotideG nucleotideG / 100) *
          avgSubstitutionBitError nucleotideG nucleotideG +
        (subErrorProbPercent nucleotideG nucleotideT / 100) *
          avgSubstitutionBitError nucleotideG nucleotideT) +
      ((subErrorProbPercent nucleotideT nucleotideA / 100) *
          avgSubstitutionBitError nucleotideT nucleotideA +
        (subErrorProbPercent nucleotideT nucleotideC / 100) *
          avgSubstitutionBitError nucleotideT nucleotideC +
        (subErrorProbPercent nucleotideT nucleotideG / 100) *
          avgSubstitutionBitError nucleotideT nucleotideG +
        (subErrorProbPercent nucleotideT nucleotideT / 100) *
          avgSubstitutionBitError nucleotideT nucleotideT) =
      656717 / 280000
  rw [subErrorProbPercent_self, subErrorProbPercent_A_C, subErrorProbPercent_A_G,
    subErrorProbPercent_A_T, subErrorProbPercent_C_A, subErrorProbPercent_self,
    subErrorProbPercent_C_G, subErrorProbPercent_C_T, subErrorProbPercent_G_A,
    subErrorProbPercent_G_C, subErrorProbPercent_self, subErrorProbPercent_G_T,
    subErrorProbPercent_T_A, subErrorProbPercent_T_C, subErrorProbPercent_T_G,
    subErrorProbPercent_self, avgSubstitutionBitError_self, avgSubstitutionBitError_A_C,
    avgSubstitutionBitError_A_G, avgSubstitutionBitError_A_T, avgSubstitutionBitError_C_A,
    avgSubstitutionBitError_self, avgSubstitutionBitError_C_G, avgSubstitutionBitError_C_T,
    avgSubstitutionBitError_G_A, avgSubstitutionBitError_G_C, avgSubstitutionBitError_self,
    avgSubstitutionBitError_G_T, avgSubstitutionBitError_T_A, avgSubstitutionBitError_T_C,
    avgSubstitutionBitError_T_G, avgSubstitutionBitError_self]
  norm_num

/-- Normalized weighted average bit error dividing by the Table 1 probability sum $99.997\%$,
which rounds directly to $2.3455$ bits ($2.345488\dots$). -/
def proposedAvgBitErrorNormalized : ℚ :=
  proposedAvgBitError /
    ((∑ b₁ : Nucleotide, ∑ b₂ : Nucleotide, subErrorProbPercent b₁ b₂) / 100)

/-- The proposed weighted average bit error matches $2.3455$ bits to within $10^{-4}$ (and its
normalized value matches $2.3455$ to within $2 \cdot 10^{-5}$). -/
theorem abs_proposedAvgBitError_sub :
    |proposedAvgBitError - 23455 / 10000| < 1 / 10000 ∧
      |proposedAvgBitErrorNormalized - 23455 / 10000| < 2 / 100000 := by
  unfold proposedAvgBitErrorNormalized
  rw [proposedAvgBitError_eq, sum_subErrorProbPercent]
  norm_num

/-- The set of all $\binom{48}{2} = 1128$ ordered pairs `(s₁, s₂)` of distinct 48-ary symbols
with `s₁ < s₂`, used to compute the average bit error of a randomly generated mapping table. -/
def distinctSymbolPairs : Finset (Symbol48 × Symbol48) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

lemma distinctSymbolPairs_def :
    distinctSymbolPairs = Finset.univ.filter fun p ↦ p.1 < p.2 := by rfl

@[simp, grind =] lemma mem_distinctSymbolPairs_iff {p : Symbol48 × Symbol48} :
    p ∈ distinctSymbolPairs ↔ p.1 < p.2 := by
  simp [distinctSymbolPairs]

private lemma card_distinctSymbolPairs_eq_sum :
    distinctSymbolPairs.card =
      ∑ s₁ : Symbol48, ∑ s₂ : Symbol48, if s₁ < s₂ then 1 else 0 := by
  rw [distinctSymbolPairs_def, Finset.card_filter, Fintype.sum_prod_type]

/-- There are $\binom{48}{2} = 1128$ pairs of distinct symbols `(s₁, s₂)` with `s₁ < s₂`. -/
@[simp, grind =] theorem card_distinctSymbolPairs :
    distinctSymbolPairs.card = 1128 := by
  rw [card_distinctSymbolPairs_eq_sum]
  decide

/-- The sum of 6-bit Hamming distances over all $\binom{48}{2} = 1128$ unordered pairs of distinct
48-ary symbols. -/
def totalRandomBitError : ℕ :=
  ∑ p ∈ distinctSymbolPairs, hammingDist (symbolToBits p.1) (symbolToBits p.2)

lemma totalRandomBitError_def :
    totalRandomBitError =
      ∑ p ∈ distinctSymbolPairs, hammingDist (symbolToBits p.1) (symbolToBits p.2) := by rfl

private lemma totalRandomBitError_eq_sum :
    totalRandomBitError =
      ∑ s₁ : Symbol48, ∑ s₂ : Symbol48,
        if s₁ < s₂ then hammingDist (symbolToBits s₁) (symbolToBits s₂) else 0 := by
  rw [totalRandomBitError_def, distinctSymbolPairs_def, Finset.sum_filter, Fintype.sum_prod_type]

/-- The total 6-bit Hamming distance summed over all $1128$ pairs `(s₁, s₂)` with `s₁ < s₂` is
$3328$. -/
@[simp, grind =] theorem totalRandomBitError_eq :
    totalRandomBitError = 3328 := by
  rw [totalRandomBitError_eq_sum]
  decide

/-- The average number of bit errors under a randomly generated 48-ary mapping table, where any
48-ary symbol is equally likely to be converted to any other 48-ary symbol. -/
def randomAvgBitError : ℚ :=
  (totalRandomBitError : ℚ) / (distinctSymbolPairs.card : ℚ)

lemma randomAvgBitError_def :
    randomAvgBitError = (totalRandomBitError : ℚ) / (distinctSymbolPairs.card : ℚ) := by rfl

/-- Exact rational evaluation of `randomAvgBitError`: $3328 / 1128 = 416 / 141$ bits. -/
theorem randomAvgBitError_eq :
    randomAvgBitError = 416 / 141 := by
  rw [randomAvgBitError_def, totalRandomBitError_eq, card_distinctSymbolPairs]
  norm_num

/-- The random mapping table average bit error $416 / 141 \approx 2.9503546$ matches the reported
value $2.9504$ bits to within $10^{-4}$. -/
theorem abs_randomAvgBitError_sub :
    |randomAvgBitError - 29504 / 10000| < 1 / 10000 := by
  rw [randomAvgBitError_eq]
  norm_num

/-- The proposed greedy 48-ary mapping table strictly reduces the average single-nucleotide
substitution bit error compared to a randomly generated mapping table. -/
theorem proposedAvgBitError_lt_randomAvgBitError :
    proposedAvgBitError < randomAvgBitError := by
  rw [proposedAvgBitError_eq, randomAvgBitError_eq]
  norm_num

/-- The absolute reduction in average bit error `randomAvgBitError - proposedAvgBitError` matches
$0.6049$ bits to within $10^{-4}$. -/
theorem abs_sub_randomAvgBitError_proposedAvgBitError :
    |(randomAvgBitError - proposedAvgBitError) - 6049 / 10000| < 1 / 10000 := by
  rw [randomAvgBitError_eq, proposedAvgBitError_eq]
  norm_num

/-- The relative reduction in average bit error
`(randomAvgBitError - proposedAvgBitError) / randomAvgBitError` matches $20.5\%$ ($205 / 1000$) to
within $10^{-3}$. -/
theorem abs_relativeBitErrorReduction :
    |(randomAvgBitError - proposedAvgBitError) / randomAvgBitError - 205 / 1000| < 1 / 1000 := by
  rw [randomAvgBitError_eq, proposedAvgBitError_eq]
  norm_num

end Papers.arxiv_2103_03540
