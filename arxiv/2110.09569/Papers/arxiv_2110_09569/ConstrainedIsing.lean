module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore P. Papalexopoulos, Christian
   Tjandraatmadja, Ross Anderson, Juan Pablo Vielma, and David Belanger, "Constrained Discrete
   Black-Box Optimization using Mixed-Integer Programming", arXiv:2110.09569 (v3),
   https://arxiv.org/abs/2110.09569. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FinCases

/-!
# Constrained Ising Model, Fine-Balance Constraints, ConEvo Mutator, and Rejection Probability

Formalization of the constrained binary Ising black-box optimization benchmark from Papalexopoulos
et al. (`arXiv:2110.09569v3`), covering the fully-connected binary Ising negative-energy
objective, fine-balance (subset-equality) constraints, well-definedness and feasibility
preservation of the `ConEvo` procedural mutator, exact combinatorial counting of the feasible set
via Vandermonde's identity, and the `< 10^{-6}` rejection-sampling probability bound at
`n = 100, k = 10` (and for all `k ≥ 10`).

## Main declarations

- **Ising model negative-energy objective**: `isingObj`, `boolToRealVec`, `realToBoolVec`,
  `isBinaryVec_boolToRealVec`, `realToBoolVec_boolToRealVec`, `boolToRealVec_realToBoolVec`,
  `binaryVecBoolEquiv`, `isingObjReal`, `isingObjReal_boolToRealVec`,
  `isingObjReal_eq_isingObj_of_isBinaryVec`, `isingObjReal_eq_multilinear_of_isBinaryVec`.
- **Fine-balance (subset-equality) constraints**: `IsFineBalanced`, `countOnes`,
  `countOnes_le_card`, `countOnes_congr`, `countOnes_boolToRealVec`,
  `sum_eq_countOnes_of_isBinaryVec`, `isFineBalanced_iff_countOnes`,
  `isFineBalanced_boolToRealVec_iff`.
- **`ConEvo` mutator well-definedness and feasibility preservation**: `conEvoPosFlip`,
  `conEvoNetChange`, `zeroCands`, `oneCands`, `conEvoPairMutate`, `conEvoPair`, `conEvoMutate`,
  `isBinaryVec_conEvoPosFlip`, `isBinaryVec_conEvoPairMutate`,
  `conEvoNetChange_nonneg_le_card_zeroCands`, `neg_conEvoNetChange_le_card_oneCands`,
  `exists_conEvoCounterFlip`, `conEvoPairMutate_preserves_balance`,
  `conEvoMutate_preserves_isFineBalanced`, `exists_conEvoMutate_isFineBalanced`.
- **Exact feasible-set cardinality and rejection-sampling bound**: `card_boolVec_filter_eq`,
  `card_pair_balanced_eq_sum`, `card_pair_balanced_eq_choose`, `card_universe_eq_mul_of_partition`,
  `card_fineBalanced_partition_eq_pow`, `rejection_prob_lt_ten_neg_six_n100_k10`,
  `rejection_prob_antitone_of_m_five`, `rejection_prob_lt_ten_neg_six_of_ten_le`,
  `card_fineBalanced_prob_lt_ten_neg_six`.
- **Non-vacuity and separation witnesses**: `exists_constrained_ising_witnesses`.

## Source correspondence

Corresponds to `ms.tex` (`arXiv:2110.09569v3`):
- Section 4.3 (`\label{sec:exp_constr}`, `ms.tex:365-384`): fine-balance subset-equality
  constraints (`IsFineBalanced`, `isFineBalanced_iff_countOnes`).
- Appendix B.4 (`\label{sec:appendix_tasks_ising}`, `ms.tex:526-532`): fully-connected binary
  Ising model negative energy (`isingObj`, `isingObjReal`,
  `isingObjReal_eq_isingObj_of_isBinaryVec`, `isingObjReal_eq_multilinear_of_isBinaryVec`).
- Appendix C.6 (`\label{sec:appendix_solvers_conevo}`, `ms.tex:582-598`): `ConEvo` mutator
  well-definedness (`conEvoNetChange_nonneg_le_card_zeroCands`,
  `neg_conEvoNetChange_le_card_oneCands`, `exists_conEvoCounterFlip`) and feasibility preservation
  (`conEvoPairMutate_preserves_balance`, `conEvoMutate_preserves_isFineBalanced`,
  `exists_conEvoMutate_isFineBalanced`).
- Appendix E.2.3 (`\label{sec:appendix_results_constr}`, `ms.tex:674-682`, line 678): exact
  feasible-set cardinality `(Nat.choose (2 * m) m) ^ k` and uniform rejection-sampling probability
  `< 10^{-6}` at `n = 100, k = 10` and `k ≥ 10` (`card_pair_balanced_eq_sum`,
  `card_pair_balanced_eq_choose`, `card_fineBalanced_partition_eq_pow`,
  `rejection_prob_lt_ten_neg_six_n100_k10`, `rejection_prob_lt_ten_neg_six_of_ten_le`,
  `card_fineBalanced_prob_lt_ten_neg_six`).
-/

@[expose] public section

open Optimization

namespace Papers.arxiv_2110_09569

/-! ### 1. Ising model negative-energy objective -/

section IsingObjective

/-- Negative energy objective of a fully-connected binary Ising model on `n` particles with
pairwise `2 × 2` score tables `score i j : Bool → Bool → ℝ` summed over unordered pairs
`i < j`. -/
def isingObj {n : ℕ} (score : Fin n → Fin n → Bool → Bool → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then score i j (x i) (x j) else 0

lemma isingObj_def {n : ℕ} (score : Fin n → Fin n → Bool → Bool → ℝ) (x : Fin n → Bool) :
    isingObj score x =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then score i j (x i) (x j) else 0 := rfl

@[simp, grind =] lemma isingObj_apply {n : ℕ} (score : Fin n → Fin n → Bool → Bool → ℝ)
    (x : Fin n → Bool) :
    isingObj score x =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then score i j (x i) (x j) else 0 := rfl

/-- Embed a Boolean vector `b : Fin n → Bool` into `{0, 1}^n ⊆ ℝ^n` via `true ↦ 1`,
`false ↦ 0`. -/
def boolToRealVec {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if b i then 1 else 0

lemma boolToRealVec_def {n : ℕ} (b : Fin n → Bool) :
    boolToRealVec b = fun i ↦ if b i then 1 else 0 := rfl

@[simp, grind =] lemma boolToRealVec_apply {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    boolToRealVec b i = if b i then 1 else 0 := rfl

/-- Every embedded Boolean vector `boolToRealVec b` is binary. -/
theorem isBinaryVec_boolToRealVec {n : ℕ} (b : Fin n → Bool) :
    IsBinaryVec (boolToRealVec b) := fun i ↦ by
  simp only [boolToRealVec_apply]
  cases b i <;> simp [isBinary_iff]

/-- Map a real vector `x : Fin n → ℝ` to a Boolean vector via `i ↦ decide (x i = 1)`. -/
noncomputable def realToBoolVec {n : ℕ} (x : Fin n → ℝ) : Fin n → Bool :=
  fun i ↦ @decide (x i = 1) (Classical.propDecidable _)

lemma realToBoolVec_def {n : ℕ} (x : Fin n → ℝ) :
    realToBoolVec x = fun i ↦ @decide (x i = 1) (Classical.propDecidable _) := rfl

@[simp, grind =] lemma realToBoolVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    realToBoolVec x i = @decide (x i = 1) (Classical.propDecidable _) := rfl

/-- Round-tripping `b : Fin n → Bool` through `boolToRealVec` and `realToBoolVec` recovers `b`. -/
theorem realToBoolVec_boolToRealVec {n : ℕ} (b : Fin n → Bool) :
    realToBoolVec (boolToRealVec b) = b := by
  ext i
  simp only [realToBoolVec_apply, boolToRealVec_apply]
  by_cases hbi : b i = true
  · simp [hbi]
  · have hbf : b i = false := Bool.eq_false_iff.mpr hbi
    simp [hbf]

/-- Round-tripping any binary real vector `x : Fin n → ℝ` through `realToBoolVec` and
`boolToRealVec` recovers `x`. -/
theorem boolToRealVec_realToBoolVec {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x) :
    boolToRealVec (realToBoolVec x) = x := by
  ext i
  simp only [boolToRealVec_apply, realToBoolVec_apply]
  rcases hx i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Canonical equivalence between real `{0, 1}` vectors `Fin n → ℝ` and Boolean vectors
`Fin n → Bool`. -/
noncomputable def binaryVecBoolEquiv (n : ℕ) :
    {x : Fin n → ℝ // IsBinaryVec x} ≃ (Fin n → Bool) where
  toFun x := realToBoolVec x.1
  invFun b := ⟨boolToRealVec b, isBinaryVec_boolToRealVec b⟩
  left_inv x := Subtype.ext (boolToRealVec_realToBoolVec x.2)
  right_inv b := realToBoolVec_boolToRealVec b

@[simp] lemma binaryVecBoolEquiv_apply {n : ℕ} (x : {x : Fin n → ℝ // IsBinaryVec x}) :
    binaryVecBoolEquiv n x = realToBoolVec x.1 := rfl

@[simp] lemma binaryVecBoolEquiv_symm_apply {n : ℕ} (b : Fin n → Bool) :
    (binaryVecBoolEquiv n).symm b = ⟨boolToRealVec b, isBinaryVec_boolToRealVec b⟩ := rfl

/-- Ising model negative-energy objective evaluated on a real vector `x : Fin n → ℝ` via
`i ↦ decide (x i = 1)`. -/
noncomputable def isingObjReal {n : ℕ} (score : Fin n → Fin n → Bool → Bool → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then
      score i j (@decide (x i = 1) (Classical.propDecidable _))
        (@decide (x j = 1) (Classical.propDecidable _))
    else 0

lemma isingObjReal_def {n : ℕ} (score : Fin n → Fin n → Bool → Bool → ℝ) (x : Fin n → ℝ) :
    isingObjReal score x = ∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        score i j (@decide (x i = 1) (Classical.propDecidable _))
          (@decide (x j = 1) (Classical.propDecidable _))
      else 0 := rfl

@[simp, grind =] lemma isingObjReal_apply {n : ℕ}
    (score : Fin n → Fin n → Bool → Bool → ℝ) (x : Fin n → ℝ) :
    isingObjReal score x = ∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        score i j (@decide (x i = 1) (Classical.propDecidable _))
          (@decide (x j = 1) (Classical.propDecidable _))
      else 0 := rfl

/-- Evaluating `isingObjReal` on `boolToRealVec b` coincides with `isingObj score b`. -/
theorem isingObjReal_boolToRealVec {n : ℕ} (score : Fin n → Fin n → Bool → Bool → ℝ)
    (b : Fin n → Bool) :
    isingObjReal score (boolToRealVec b) = isingObj score b := by
  simp only [isingObjReal_apply, isingObj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · have hi : (@decide (boolToRealVec b i = 1) (Classical.propDecidable _)) = b i := by
      cases hbi : b i <;> simp [hbi]
    have hj : (@decide (boolToRealVec b j = 1) (Classical.propDecidable _)) = b j := by
      cases hbj : b j <;> simp [hbj]
    rw [hi, hj]
  · rfl

/-- For any binary vector `x : Fin n → ℝ` matching `b : Fin n → Bool` at zero coordinates
(`b i = false ↔ x i = 0`), `isingObjReal score x` equals `isingObj score b`. -/
theorem isingObjReal_eq_isingObj_of_isBinaryVec {n : ℕ}
    (score : Fin n → Fin n → Bool → Bool → ℝ) {x : Fin n → ℝ} {b : Fin n → Bool}
    (hx : IsBinaryVec x) (hb : ∀ i : Fin n, b i = false ↔ x i = 0) :
    isingObjReal score x = isingObj score b := by
  have hEq : realToBoolVec x = b := by
    ext i
    simp only [realToBoolVec_apply]
    rcases hx i with h0 | h1
    · have hbf : b i = false := (hb i).mpr h0
      simp [h0, hbf]
    · have hbt : b i ≠ false := fun hf ↦ by
        have hx0 := (hb i).mp hf
        linarith
      have htrue : b i = true := Bool.eq_true_of_not_eq_false hbt
      simp [h1, htrue]
  calc
    isingObjReal score x = isingObj score (realToBoolVec x) := rfl
    _ = isingObj score b := by rw [hEq]

/-- Multilinear polynomial equivalence on binary vectors: when `IsBinaryVec x`, each edge score
table `score i j` expands into the four `{0, 1}` indicator products. -/
theorem isingObjReal_eq_multilinear_of_isBinaryVec {n : ℕ}
    (score : Fin n → Fin n → Bool → Bool → ℝ) {x : Fin n → ℝ} (hx : IsBinaryVec x) :
    isingObjReal score x = ∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        (1 - x i) * (1 - x j) * score i j false false +
        (1 - x i) * x j * score i j false true +
        x i * (1 - x j) * score i j true false +
        x i * x j * score i j true true
      else 0 := by
  simp only [isingObjReal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rcases hx i with hi0 | hi1 <;> rcases hx j with hj0 | hj1 <;> simp [*]
  · rfl

end IsingObjective

/-! ### 2. Fine-balance (subset-equality) constraints -/

section FineBalance

/-- Fine-balance (subset-equality) constraint: `x : Fin n → ℝ` is binary and has equal
coordinate sums across each of the `k` paired subsets `(S_{2j}, S_{2j+1})`. -/
def IsFineBalanced {n k : ℕ} (S : Fin (2 * k) → Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  IsBinaryVec x ∧ ∀ j : Fin k,
    ∑ i ∈ S ⟨2 * j.1, by omega⟩, x i = ∑ i ∈ S ⟨2 * j.1 + 1, by omega⟩, x i

lemma isFineBalanced_def {n k : ℕ} (S : Fin (2 * k) → Finset (Fin n)) (x : Fin n → ℝ) :
    IsFineBalanced S x = (IsBinaryVec x ∧ ∀ j : Fin k,
      ∑ i ∈ S ⟨2 * j.1, by omega⟩, x i = ∑ i ∈ S ⟨2 * j.1 + 1, by omega⟩, x i) := rfl

@[simp, grind =] lemma isFineBalanced_iff {n k : ℕ} (S : Fin (2 * k) → Finset (Fin n))
    (x : Fin n → ℝ) :
    IsFineBalanced S x ↔ IsBinaryVec x ∧ ∀ j : Fin k,
      ∑ i ∈ S ⟨2 * j.1, by omega⟩, x i = ∑ i ∈ S ⟨2 * j.1 + 1, by omega⟩, x i := Iff.rfl

/-- Number of coordinates `i ∈ A` at which `x i = 1`. -/
noncomputable def countOnes {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) : ℕ :=
  (@Finset.filter (Fin n) (fun i ↦ x i = 1) (Classical.decPred _) A).card

lemma countOnes_def {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) :
    countOnes x A =
      (@Finset.filter (Fin n) (fun i ↦ x i = 1) (Classical.decPred _) A).card := rfl

@[simp, grind =] lemma countOnes_empty {n : ℕ} (x : Fin n → ℝ) : countOnes x ∅ = 0 := by
  simp [countOnes]

/-- The number of `1`-valued coordinates in `A` is at most `A.card`. -/
theorem countOnes_le_card {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) :
    countOnes x A ≤ A.card := by
  rw [countOnes_def]
  exact Finset.card_filter_le _ _

/-- If `x` and `y` agree pointwise on `A`, then `countOnes x A = countOnes y A`. -/
theorem countOnes_congr {n : ℕ} {x y : Fin n → ℝ} {A : Finset (Fin n)}
    (h : ∀ i ∈ A, x i = y i) : countOnes x A = countOnes y A := by
  rw [countOnes_def, countOnes_def]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  exact and_congr_right fun hi ↦ by rw [h i hi]

/-- On `boolToRealVec b`, `countOnes (boolToRealVec b) A` equals the count of `true` entries in
`A`. -/
theorem countOnes_boolToRealVec {n : ℕ} (b : Fin n → Bool) (A : Finset (Fin n)) :
    countOnes (boolToRealVec b) A = (A.filter fun i ↦ b i = true).card := by
  classical
  rw [countOnes_def]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter, boolToRealVec_apply]
  refine and_congr_right fun _ ↦ ?_
  cases hbi : b i <;> simp

/-- For any binary vector `x : Fin n → ℝ` and subset `A : Finset (Fin n)`, the sum of `x` over
`A` equals `(countOnes x A : ℝ)`. -/
theorem sum_eq_countOnes_of_isBinaryVec {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x)
    (A : Finset (Fin n)) :
    ∑ i ∈ A, x i = (countOnes x A : ℝ) := by
  classical
  have hSplit := (Finset.sum_filter_add_sum_filter_not A (fun i ↦ x i = 1) x).symm
  have hOnes : ∑ i ∈ A.filter (fun i ↦ x i = 1), x i = (countOnes x A : ℝ) := by
    calc
      ∑ i ∈ A.filter (fun i ↦ x i = 1), x i
        = ∑ _i ∈ A.filter (fun i ↦ x i = 1), (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = ((A.filter (fun i ↦ x i = 1)).card : ℝ) := by simp
      _ = (countOnes x A : ℝ) := by
          rw [countOnes_def]
  have hZeros : ∑ i ∈ A.filter (fun i ↦ ¬ x i = 1), x i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact (hx i).eq_zero_of_ne_one (Finset.mem_filter.mp hi).2
  linarith

/-- Binary fine-balance characterization in terms of `countOnes`: `x` satisfies
`IsFineBalanced S x` if and only if `x` is binary and `countOnes x` agrees on every pair
`(S_{2j}, S_{2j+1})`. -/
theorem isFineBalanced_iff_countOnes {n k : ℕ} (S : Fin (2 * k) → Finset (Fin n))
    (x : Fin n → ℝ) :
    IsFineBalanced S x ↔ IsBinaryVec x ∧ ∀ j : Fin k,
      countOnes x (S ⟨2 * j.1, by omega⟩) = countOnes x (S ⟨2 * j.1 + 1, by omega⟩) := by
  rw [isFineBalanced_iff]
  refine and_congr_right fun hx ↦ forall_congr' fun j ↦ ?_
  rw [sum_eq_countOnes_of_isBinaryVec hx, sum_eq_countOnes_of_isBinaryVec hx, Nat.cast_inj]

/-- Fine-balance of `boolToRealVec b` expressed directly in terms of `Bool`-filter counts. -/
theorem isFineBalanced_boolToRealVec_iff {n k : ℕ} (S : Fin (2 * k) → Finset (Fin n))
    (b : Fin n → Bool) :
    IsFineBalanced S (boolToRealVec b) ↔ ∀ j : Fin k,
      ((S ⟨2 * j.1, by omega⟩).filter fun i ↦ b i = true).card =
        ((S ⟨2 * j.1 + 1, by omega⟩).filter fun i ↦ b i = true).card := by
  rw [isFineBalanced_iff_countOnes]
  simp only [isBinaryVec_boolToRealVec b, true_and, countOnes_boolToRealVec]

end FineBalance

/-! ### 3. `ConEvo` mutator well-definedness and feasibility preservation -/

section ConEvoMutator

/-- Flip coordinates in `Fpos` on `x : Fin n → ℝ`: `i ↦ if i ∈ Fpos then 1 - x i else x i`. -/
def conEvoPosFlip {n : ℕ} (x : Fin n → ℝ) (Fpos : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ Fpos then 1 - x i else x i

lemma conEvoPosFlip_def {n : ℕ} (x : Fin n → ℝ) (Fpos : Finset (Fin n)) :
    conEvoPosFlip x Fpos = fun i ↦ if i ∈ Fpos then 1 - x i else x i := rfl

@[simp, grind =] lemma conEvoPosFlip_apply {n : ℕ} (x : Fin n → ℝ) (Fpos : Finset (Fin n))
    (i : Fin n) :
    conEvoPosFlip x Fpos i = if i ∈ Fpos then 1 - x i else x i := rfl

/-- Binarity is preserved by `conEvoPosFlip`. -/
theorem isBinaryVec_conEvoPosFlip {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x)
    (Fpos : Finset (Fin n)) : IsBinaryVec (conEvoPosFlip x Fpos) := fun i ↦ by
  simp only [conEvoPosFlip_apply]
  split_ifs
  · exact (hx i).one_sub
  · exact hx i

/-- Net number of `0`-to-`1` conversions in `Ipos` caused by flipping `Fpos`. -/
noncomputable def conEvoNetChange {n : ℕ} (Ipos : Finset (Fin n)) (x : Fin n → ℝ)
    (Fpos : Finset (Fin n)) : ℤ :=
  (countOnes (conEvoPosFlip x Fpos) Ipos : ℤ) - (countOnes x Ipos : ℤ)

lemma conEvoNetChange_def {n : ℕ} (Ipos : Finset (Fin n)) (x : Fin n → ℝ)
    (Fpos : Finset (Fin n)) :
    conEvoNetChange Ipos x Fpos =
      (countOnes (conEvoPosFlip x Fpos) Ipos : ℤ) - (countOnes x Ipos : ℤ) := rfl

@[simp, grind =] lemma conEvoNetChange_apply {n : ℕ} (Ipos : Finset (Fin n)) (x : Fin n → ℝ)
    (Fpos : Finset (Fin n)) :
    conEvoNetChange Ipos x Fpos =
      (countOnes (conEvoPosFlip x Fpos) Ipos : ℤ) - (countOnes x Ipos : ℤ) := rfl

/-- Candidate coordinates in `Ineg` with `x i = 0` available for `0`-to-`1` counter-flips. -/
noncomputable def zeroCands {n : ℕ} (x : Fin n → ℝ) (Ineg : Finset (Fin n)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ x i = 0) (Classical.decPred _) Ineg

lemma zeroCands_def {n : ℕ} (x : Fin n → ℝ) (Ineg : Finset (Fin n)) :
    zeroCands x Ineg =
      @Finset.filter (Fin n) (fun i ↦ x i = 0) (Classical.decPred _) Ineg := rfl

@[simp, grind =] lemma mem_zeroCands_iff {n : ℕ} {x : Fin n → ℝ} {Ineg : Finset (Fin n)}
    {i : Fin n} : i ∈ zeroCands x Ineg ↔ i ∈ Ineg ∧ x i = 0 := by
  simp [zeroCands]

/-- Candidate coordinates in `Ineg` with `x i = 1` available for `1`-to-`0` counter-flips. -/
noncomputable def oneCands {n : ℕ} (x : Fin n → ℝ) (Ineg : Finset (Fin n)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ x i = 1) (Classical.decPred _) Ineg

lemma oneCands_def {n : ℕ} (x : Fin n → ℝ) (Ineg : Finset (Fin n)) :
    oneCands x Ineg =
      @Finset.filter (Fin n) (fun i ↦ x i = 1) (Classical.decPred _) Ineg := rfl

@[simp, grind =] lemma mem_oneCands_iff {n : ℕ} {x : Fin n → ℝ} {Ineg : Finset (Fin n)}
    {i : Fin n} : i ∈ oneCands x Ineg ↔ i ∈ Ineg ∧ x i = 1 := by
  simp [oneCands]

private lemma zeroCands_subset {n : ℕ} (x : Fin n → ℝ) (Ineg : Finset (Fin n)) :
    zeroCands x Ineg ⊆ Ineg := fun _ hi ↦ (mem_zeroCands_iff.mp hi).1

private lemma oneCands_subset {n : ℕ} (x : Fin n → ℝ) (Ineg : Finset (Fin n)) :
    oneCands x Ineg ⊆ Ineg := fun _ hi ↦ (mem_oneCands_iff.mp hi).1

private lemma card_oneCands_eq_countOnes {n : ℕ} (x : Fin n → ℝ) (Ineg : Finset (Fin n)) :
    (oneCands x Ineg).card = countOnes x Ineg := rfl

private lemma card_zeroCands_add_countOnes_of_isBinaryVec {n : ℕ} {x : Fin n → ℝ}
    (hx : IsBinaryVec x) (Ineg : Finset (Fin n)) :
    (zeroCands x Ineg).card + countOnes x Ineg = Ineg.card := by
  rw [← card_oneCands_eq_countOnes]
  have hDisj : Disjoint (zeroCands x Ineg) (oneCands x Ineg) :=
    Finset.disjoint_left.mpr fun i h0 h1 ↦ by
      have hx0 := (mem_zeroCands_iff.mp h0).2
      have hx1 := (mem_oneCands_iff.mp h1).2
      linarith
  have hUnion : zeroCands x Ineg ∪ oneCands x Ineg = Ineg := by
    ext i
    simp only [Finset.mem_union, mem_zeroCands_iff, mem_oneCands_iff]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
    rcases hx i with h0 | h1
    · exact Or.inl ⟨hi, h0⟩
    · exact Or.inr ⟨hi, h1⟩
  rw [← Finset.card_union_of_disjoint hDisj, hUnion]

/-- Single-pair `ConEvo` well-definedness (positive net change): when `0 ≤ c`, the required
counter-flip count `c.toNat` never exceeds the number of zero candidates in `Ineg`. -/
theorem conEvoNetChange_nonneg_le_card_zeroCands {n : ℕ} {Ipos Ineg : Finset (Fin n)}
    {x : Fin n → ℝ} (hx : IsBinaryVec x) (hCard : Ipos.card = Ineg.card)
    (hEq : countOnes x Ipos = countOnes x Ineg) (Fpos : Finset (Fin n))
    (hc : 0 ≤ conEvoNetChange Ipos x Fpos) :
    (conEvoNetChange Ipos x Fpos).toNat ≤ (zeroCands x Ineg).card := by
  have hBound : countOnes (conEvoPosFlip x Fpos) Ipos ≤ Ipos.card :=
    countOnes_le_card (conEvoPosFlip x Fpos) Ipos
  have hPart := card_zeroCands_add_countOnes_of_isBinaryVec hx Ineg
  rw [conEvoNetChange_apply] at hc ⊢
  omega

/-- Single-pair `ConEvo` well-definedness (negative net change): when `c < 0`, the required
counter-flip count `(-c).toNat` never exceeds the number of one candidates in `Ineg`. -/
theorem neg_conEvoNetChange_le_card_oneCands {n : ℕ} {Ipos Ineg : Finset (Fin n)}
    {x : Fin n → ℝ} (hEq : countOnes x Ipos = countOnes x Ineg) (Fpos : Finset (Fin n))
    (hc : conEvoNetChange Ipos x Fpos < 0) :
    (-conEvoNetChange Ipos x Fpos).toNat ≤ (oneCands x Ineg).card := by
  rw [card_oneCands_eq_countOnes]
  rw [conEvoNetChange_apply] at hc ⊢
  omega

/-- Existence of a valid `ConEvo` counter-flip subset `Fneg` in `Ineg` for any flip subset
`Fpos` of `Ipos`. -/
theorem exists_conEvoCounterFlip {n : ℕ} {Ipos Ineg : Finset (Fin n)} {x : Fin n → ℝ}
    (hx : IsBinaryVec x) (hCard : Ipos.card = Ineg.card)
    (hEq : countOnes x Ipos = countOnes x Ineg) (Fpos : Finset (Fin n)) :
    ∃ Fneg : Finset (Fin n),
      Fneg ⊆ (if 0 ≤ conEvoNetChange Ipos x Fpos
        then zeroCands x Ineg else oneCands x Ineg) ∧
      Fneg.card = Int.natAbs (conEvoNetChange Ipos x Fpos) := by
  by_cases hc : 0 ≤ conEvoNetChange Ipos x Fpos
  · have hLe : Int.natAbs (conEvoNetChange Ipos x Fpos) ≤ (zeroCands x Ineg).card := by
      have hNat : (conEvoNetChange Ipos x Fpos).toNat ≤ (zeroCands x Ineg).card :=
        conEvoNetChange_nonneg_le_card_zeroCands hx hCard hEq Fpos hc
      omega
    obtain ⟨Fneg, hSub, hFCard⟩ := Finset.exists_subset_card_eq hLe
    exact ⟨Fneg, by simp only [hc, ↓reduceIte]; exact hSub, hFCard⟩
  · have hcLt : conEvoNetChange Ipos x Fpos < 0 := lt_of_not_ge hc
    have hLe : Int.natAbs (conEvoNetChange Ipos x Fpos) ≤ (oneCands x Ineg).card := by
      have hNat : (-conEvoNetChange Ipos x Fpos).toNat ≤ (oneCands x Ineg).card :=
        neg_conEvoNetChange_le_card_oneCands hEq Fpos hcLt
      omega
    obtain ⟨Fneg, hSub, hFCard⟩ := Finset.exists_subset_card_eq hLe
    exact ⟨Fneg, by simp only [hc, ↓reduceIte]; exact hSub, hFCard⟩

/-- Apply a pair mutation flipping `Fpos ∪ Fneg` on `x : Fin n → ℝ`. -/
def conEvoPairMutate {n : ℕ} (x : Fin n → ℝ) (Fpos Fneg : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ Fpos ∪ Fneg then 1 - x i else x i

lemma conEvoPairMutate_def {n : ℕ} (x : Fin n → ℝ) (Fpos Fneg : Finset (Fin n)) :
    conEvoPairMutate x Fpos Fneg = fun i ↦ if i ∈ Fpos ∪ Fneg then 1 - x i else x i := rfl

@[simp, grind =] lemma conEvoPairMutate_apply {n : ℕ} (x : Fin n → ℝ)
    (Fpos Fneg : Finset (Fin n)) (i : Fin n) :
    conEvoPairMutate x Fpos Fneg i = if i ∈ Fpos ∪ Fneg then 1 - x i else x i := rfl

/-- Binarity is preserved by `conEvoPairMutate`. -/
theorem isBinaryVec_conEvoPairMutate {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x)
    (Fpos Fneg : Finset (Fin n)) : IsBinaryVec (conEvoPairMutate x Fpos Fneg) := fun i ↦ by
  simp only [conEvoPairMutate_apply]
  split_ifs
  · exact (hx i).one_sub
  · exact hx i

/-- Single-pair `ConEvo` feasibility preservation: applying `conEvoPairMutate x Fpos Fneg` with a
valid counter-flip set `Fneg ⊆ (if 0 ≤ c then zeroCands x Ineg else oneCands x Ineg)` of size
`Int.natAbs c` preserves binarity and equal ones counts on `(Ipos, Ineg)`. -/
theorem conEvoPairMutate_preserves_balance {n : ℕ} {Ipos Ineg Fpos Fneg : Finset (Fin n)}
    {x : Fin n → ℝ} (hx : IsBinaryVec x) (hDisj : Disjoint Ipos Ineg)
    (hFpos : Fpos ⊆ Ipos) (hEq : countOnes x Ipos = countOnes x Ineg)
    (hSub : Fneg ⊆ if 0 ≤ conEvoNetChange Ipos x Fpos
      then zeroCands x Ineg else oneCands x Ineg)
    (hCard : Fneg.card = Int.natAbs (conEvoNetChange Ipos x Fpos)) :
    IsBinaryVec (conEvoPairMutate x Fpos Fneg) ∧
      countOnes (conEvoPairMutate x Fpos Fneg) Ipos =
        countOnes (conEvoPairMutate x Fpos Fneg) Ineg := by
  classical
  refine ⟨isBinaryVec_conEvoPairMutate hx Fpos Fneg, ?_⟩
  have hFnegIneg : Fneg ⊆ Ineg := by
    split_ifs at hSub
    · exact hSub.trans (zeroCands_subset x Ineg)
    · exact hSub.trans (oneCands_subset x Ineg)
  have hPosCount :
      countOnes (conEvoPairMutate x Fpos Fneg) Ipos = countOnes (conEvoPosFlip x Fpos) Ipos := by
    refine countOnes_congr fun i hi ↦ ?_
    have hiNot : i ∉ Fneg := fun hiF ↦ Finset.disjoint_left.mp hDisj hi (hFnegIneg hiF)
    simp only [conEvoPairMutate_apply, conEvoPosFlip_apply, Finset.mem_union, hiNot, or_false]
  rw [hPosCount]
  by_cases hc : 0 ≤ conEvoNetChange Ipos x Fpos
  · have hSubZero : Fneg ⊆ zeroCands x Ineg := by
      simpa only [hc, ↓reduceIte] using hSub
    have hDisjOne : Disjoint (oneCands x Ineg) Fneg :=
      Finset.disjoint_right.mpr fun i hiF hiOne ↦ by
        have hx0 := (mem_zeroCands_iff.mp (hSubZero hiF)).2
        have hx1 := (mem_oneCands_iff.mp hiOne).2
        linarith
    have hFilterEq :
        @Finset.filter (Fin n) (fun i ↦ conEvoPairMutate x Fpos Fneg i = 1)
            (Classical.decPred _) Ineg =
          oneCands x Ineg ∪ Fneg := by
      ext i
      rw [Finset.mem_filter, Finset.mem_union, mem_oneCands_iff, conEvoPairMutate_apply]
      constructor
      · rintro ⟨hiIneg, hy1⟩
        have hiNotPos : i ∉ Fpos := fun hiF ↦ Finset.disjoint_right.mp hDisj hiIneg (hFpos hiF)
        by_cases hiNeg : i ∈ Fneg
        · exact Or.inr hiNeg
        · have hx1 : x i = 1 := by simpa [hiNotPos, hiNeg] using hy1
          exact Or.inl ⟨hiIneg, hx1⟩
      · rintro (⟨hiIneg, hx1⟩ | hiNeg)
        · have hiNotPos : i ∉ Fpos := fun hiF ↦ Finset.disjoint_right.mp hDisj hiIneg (hFpos hiF)
          have hiNotNeg : i ∉ Fneg :=
            Finset.disjoint_left.mp hDisjOne (mem_oneCands_iff.mpr ⟨hiIneg, hx1⟩)
          refine ⟨hiIneg, ?_⟩
          simp [hiNotPos, hiNotNeg, hx1]
        · have hz := mem_zeroCands_iff.mp (hSubZero hiNeg)
          refine ⟨hz.1, ?_⟩
          simp [hiNeg, hz.2]
    have hNegCount : countOnes (conEvoPairMutate x Fpos Fneg) Ineg =
        countOnes x Ineg + Fneg.card := by
      rw [countOnes_def, hFilterEq, Finset.card_union_of_disjoint hDisjOne,
        card_oneCands_eq_countOnes]
    rw [hNegCount, hCard]
    rw [conEvoNetChange_apply] at hc ⊢
    omega
  · have hSubOne : Fneg ⊆ oneCands x Ineg := by
      simpa only [hc, ↓reduceIte] using hSub
    have hFilterEq :
        @Finset.filter (Fin n) (fun i ↦ conEvoPairMutate x Fpos Fneg i = 1)
            (Classical.decPred _) Ineg =
          oneCands x Ineg \ Fneg := by
      ext i
      rw [Finset.mem_filter, Finset.mem_sdiff, mem_oneCands_iff, conEvoPairMutate_apply]
      constructor
      · rintro ⟨hiIneg, hy1⟩
        have hiNotPos : i ∉ Fpos := fun hiF ↦ Finset.disjoint_right.mp hDisj hiIneg (hFpos hiF)
        by_cases hiNeg : i ∈ Fneg
        · have hx1 := (mem_oneCands_iff.mp (hSubOne hiNeg)).2
          simp only [hiNeg, Finset.mem_union, or_true, ↓reduceIte, hx1, sub_self] at hy1
          norm_num at hy1
        · have hx1 : x i = 1 := by simpa [hiNotPos, hiNeg] using hy1
          exact ⟨⟨hiIneg, hx1⟩, hiNeg⟩
      · rintro ⟨⟨hiIneg, hx1⟩, hiNotNeg⟩
        have hiNotPos : i ∉ Fpos := fun hiF ↦ Finset.disjoint_right.mp hDisj hiIneg (hFpos hiF)
        refine ⟨hiIneg, ?_⟩
        simp [hiNotPos, hiNotNeg, hx1]
    have hNegCount : countOnes (conEvoPairMutate x Fpos Fneg) Ineg =
        countOnes x Ineg - Fneg.card := by
      rw [countOnes_def, hFilterEq, Finset.card_sdiff_of_subset hSubOne, card_oneCands_eq_countOnes]
    rw [hNegCount, hCard]
    rw [conEvoNetChange_apply] at hc ⊢
    omega

/-- Ordered pair `(Ipos, Ineg)` selected from `(S_{2j}, S_{2j+1})` according to the orientation
flag `swap`. -/
def conEvoPair {n k : ℕ} (S : Fin (2 * k) → Finset (Fin n)) (swap : Bool) (j : Fin k) :
    Finset (Fin n) × Finset (Fin n) :=
  if swap then (S ⟨2 * j.1 + 1, by omega⟩, S ⟨2 * j.1, by omega⟩)
  else (S ⟨2 * j.1, by omega⟩, S ⟨2 * j.1 + 1, by omega⟩)

lemma conEvoPair_def {n k : ℕ} (S : Fin (2 * k) → Finset (Fin n)) (swap : Bool) (j : Fin k) :
    conEvoPair S swap j =
      if swap then (S ⟨2 * j.1 + 1, by omega⟩, S ⟨2 * j.1, by omega⟩)
      else (S ⟨2 * j.1, by omega⟩, S ⟨2 * j.1 + 1, by omega⟩) := rfl

@[simp, grind =] lemma conEvoPair_apply {n k : ℕ} (S : Fin (2 * k) → Finset (Fin n))
    (swap : Bool) (j : Fin k) :
    conEvoPair S swap j =
      if swap then (S ⟨2 * j.1 + 1, by omega⟩, S ⟨2 * j.1, by omega⟩)
      else (S ⟨2 * j.1, by omega⟩, S ⟨2 * j.1 + 1, by omega⟩) := rfl

private lemma conEvoPair_disjoint {n k : ℕ} {S : Fin (2 * k) → Finset (Fin n)}
    (hDisj : ∀ a b : Fin (2 * k), a ≠ b → Disjoint (S a) (S b))
    (swap : Bool) (j : Fin k) :
    Disjoint (conEvoPair S swap j).1 (conEvoPair S swap j).2 := by
  have hNe : (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * j.1 + 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  cases swap <;> simp only [conEvoPair_apply, Bool.false_eq_true, ↓reduceIte]
  · exact hDisj _ _ hNe
  · exact hDisj _ _ hNe.symm

private lemma conEvoPair_union_eq {n k : ℕ} (S : Fin (2 * k) → Finset (Fin n))
    (swap : Bool) (j : Fin k) :
    (conEvoPair S swap j).1 ∪ (conEvoPair S swap j).2 =
      S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩ := by
  cases swap
  · simp [conEvoPair_apply]
  · simp [conEvoPair_apply, Finset.union_comm]

/-- Full `ConEvo` multi-pair mutation: concurrently flips `Fpos j ∪ Fneg j` across all `k`
pairs `j : Fin k`. -/
def conEvoMutate {n k : ℕ} (x : Fin n → ℝ) (Fpos Fneg : Fin k → Finset (Fin n)) :
    Fin n → ℝ :=
  fun i ↦ if i ∈ Finset.univ.biUnion (fun j ↦ Fpos j ∪ Fneg j) then 1 - x i else x i

lemma conEvoMutate_def {n k : ℕ} (x : Fin n → ℝ) (Fpos Fneg : Fin k → Finset (Fin n)) :
    conEvoMutate x Fpos Fneg =
      fun i ↦ if i ∈ Finset.univ.biUnion (fun j ↦ Fpos j ∪ Fneg j) then 1 - x i else x i := rfl

@[simp, grind =] lemma conEvoMutate_apply {n k : ℕ} (x : Fin n → ℝ)
    (Fpos Fneg : Fin k → Finset (Fin n)) (i : Fin n) :
    conEvoMutate x Fpos Fneg i =
      if i ∈ Finset.univ.biUnion (fun j ↦ Fpos j ∪ Fneg j) then 1 - x i else x i := rfl

/-- Multi-pair `ConEvo` feasibility preservation: applying valid counter-balanced pair mutations
across all `k` pairwise-disjoint pairs preserves `IsFineBalanced S`. -/
theorem conEvoMutate_preserves_isFineBalanced {n k : ℕ}
    {S : Fin (2 * k) → Finset (Fin n)}
    (hDisj : ∀ a b : Fin (2 * k), a ≠ b → Disjoint (S a) (S b))
    {x : Fin n → ℝ} (hx : IsFineBalanced S x) (swap : Fin k → Bool)
    (Fpos Fneg : Fin k → Finset (Fin n))
    (hFpos : ∀ j : Fin k, Fpos j ⊆ (conEvoPair S (swap j) j).1)
    (hFnegSub : ∀ j : Fin k, Fneg j ⊆
      if 0 ≤ conEvoNetChange (conEvoPair S (swap j) j).1 x (Fpos j)
      then zeroCands x (conEvoPair S (swap j) j).2
      else oneCands x (conEvoPair S (swap j) j).2)
    (hFnegCard : ∀ j : Fin k,
      (Fneg j).card = Int.natAbs (conEvoNetChange (conEvoPair S (swap j) j).1 x (Fpos j))) :
    IsFineBalanced S (conEvoMutate x Fpos Fneg) := by
  rw [isFineBalanced_iff_countOnes]
  obtain ⟨hxBin, hxBal⟩ := (isFineBalanced_iff_countOnes S x).mp hx
  refine ⟨fun i ↦ by
    simp only [conEvoMutate_apply]
    split_ifs
    · exact (hxBin i).one_sub
    · exact hxBin i, fun j ↦ ?_⟩
  let Ipos := (conEvoPair S (swap j) j).1
  let Ineg := (conEvoPair S (swap j) j).2
  have hPairDisj : Disjoint Ipos Ineg := conEvoPair_disjoint hDisj (swap j) j
  have hEqPair : countOnes x Ipos = countOnes x Ineg := by
    cases hsw : swap j
    · simp only [Ipos, Ineg, hsw, conEvoPair_apply, Bool.false_eq_true, ↓reduceIte]
      exact hxBal j
    · simp only [Ipos, Ineg, hsw, conEvoPair_apply, ↓reduceIte]
      exact (hxBal j).symm
  have hPairBal := conEvoPairMutate_preserves_balance hxBin hPairDisj (hFpos j) hEqPair
    (hFnegSub j) (hFnegCard j)
  have hFnegSubIneg : ∀ j' : Fin k, Fneg j' ⊆ (conEvoPair S (swap j') j').2 := by
    intro j'
    have hs := hFnegSub j'
    split_ifs at hs
    · exact hs.trans (zeroCands_subset x _)
    · exact hs.trans (oneCands_subset x _)
  have hAgree : ∀ i ∈ Ipos ∪ Ineg,
      conEvoMutate x Fpos Fneg i = conEvoPairMutate x (Fpos j) (Fneg j) i := by
    intro i hi
    have hIff : (∃ j' : Fin k, i ∈ Fpos j' ∪ Fneg j') ↔ i ∈ Fpos j ∪ Fneg j := by
      refine ⟨?_, fun h ↦ ⟨j, h⟩⟩
      rintro ⟨j', hj'⟩
      have hiJ : i ∈ S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩ := by
        dsimp [Ipos, Ineg] at hi
        rwa [← conEvoPair_union_eq S (swap j) j]
      have hiJ' : i ∈ S ⟨2 * j'.1, by omega⟩ ∪ S ⟨2 * j'.1 + 1, by omega⟩ := by
        have hSubU : Fpos j' ∪ Fneg j' ⊆
            (conEvoPair S (swap j') j').1 ∪ (conEvoPair S (swap j') j').2 :=
          Finset.union_subset_union (hFpos j') (hFnegSubIneg j')
        rw [conEvoPair_union_eq] at hSubU
        exact hSubU hj'
      by_cases hjEq : j' = j
      · rwa [← hjEq]
      · exfalso
        have hIdxNe : ∀ {a b : Fin (2 * k)},
            (a.1 = 2 * j.1 ∨ a.1 = 2 * j.1 + 1) →
            (b.1 = 2 * j'.1 ∨ b.1 = 2 * j'.1 + 1) → a ≠ b :=
          fun ha hb hEq ↦ hjEq (Fin.ext (by have := congrArg Fin.val hEq; omega))
        have hDisjU : Disjoint
            (S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩)
            (S ⟨2 * j'.1, by omega⟩ ∪ S ⟨2 * j'.1 + 1, by omega⟩) := by
          refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩ <;>
            refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
          · exact hDisj _ _ (hIdxNe (Or.inl rfl) (Or.inl rfl))
          · exact hDisj _ _ (hIdxNe (Or.inl rfl) (Or.inr rfl))
          · exact hDisj _ _ (hIdxNe (Or.inr rfl) (Or.inl rfl))
          · exact hDisj _ _ (hIdxNe (Or.inr rfl) (Or.inr rfl))
        exact Finset.disjoint_left.mp hDisjU hiJ hiJ'
    simp only [conEvoMutate_apply, conEvoPairMutate_apply, Finset.mem_biUnion, Finset.mem_univ,
      true_and, hIff]
  have hCountIpos : countOnes (conEvoMutate x Fpos Fneg) Ipos =
      countOnes (conEvoPairMutate x (Fpos j) (Fneg j)) Ipos :=
    countOnes_congr fun i hi ↦ hAgree i (Finset.mem_union_left Ineg hi)
  have hCountIneg : countOnes (conEvoMutate x Fpos Fneg) Ineg =
      countOnes (conEvoPairMutate x (Fpos j) (Fneg j)) Ineg :=
    countOnes_congr fun i hi ↦ hAgree i (Finset.mem_union_right Ipos hi)
  have hBalPair : countOnes (conEvoMutate x Fpos Fneg) Ipos =
      countOnes (conEvoMutate x Fpos Fneg) Ineg := by
    rw [hCountIpos, hCountIneg]
    exact hPairBal.2
  cases hsw : swap j
  · simpa [Ipos, Ineg, hsw, conEvoPair_apply] using hBalPair
  · simpa [Ipos, Ineg, hsw, conEvoPair_apply] using hBalPair.symm

/-- Existence and feasibility preservation combined for multi-pair `ConEvo`: for any balanced
parent `x`, orientation `swap`, and positive-half flip choices `Fpos`, there exist counter-flip
choices `Fneg` making `conEvoMutate x Fpos Fneg` fine-balanced. -/
theorem exists_conEvoMutate_isFineBalanced {n k : ℕ}
    {S : Fin (2 * k) → Finset (Fin n)}
    (hDisj : ∀ a b : Fin (2 * k), a ≠ b → Disjoint (S a) (S b))
    (hCard : ∀ j : Fin k, (S ⟨2 * j.1, by omega⟩).card = (S ⟨2 * j.1 + 1, by omega⟩).card)
    {x : Fin n → ℝ} (hx : IsFineBalanced S x) (swap : Fin k → Bool)
    (Fpos : Fin k → Finset (Fin n))
    (hFpos : ∀ j : Fin k, Fpos j ⊆ (conEvoPair S (swap j) j).1) :
    ∃ Fneg : Fin k → Finset (Fin n),
      (∀ j : Fin k, Fneg j ⊆
        if 0 ≤ conEvoNetChange (conEvoPair S (swap j) j).1 x (Fpos j)
        then zeroCands x (conEvoPair S (swap j) j).2
        else oneCands x (conEvoPair S (swap j) j).2) ∧
      (∀ j : Fin k,
        (Fneg j).card = Int.natAbs (conEvoNetChange (conEvoPair S (swap j) j).1 x (Fpos j))) ∧
      IsFineBalanced S (conEvoMutate x Fpos Fneg) := by
  obtain ⟨hxBin, hxBal⟩ := (isFineBalanced_iff_countOnes S x).mp hx
  have hEx : ∀ j : Fin k, ∃ Fneg : Finset (Fin n),
      Fneg ⊆ (if 0 ≤ conEvoNetChange (conEvoPair S (swap j) j).1 x (Fpos j)
        then zeroCands x (conEvoPair S (swap j) j).2
        else oneCands x (conEvoPair S (swap j) j).2) ∧
      Fneg.card = Int.natAbs (conEvoNetChange (conEvoPair S (swap j) j).1 x (Fpos j)) := by
    intro j
    refine exists_conEvoCounterFlip hxBin ?_ ?_ (Fpos j)
    · cases hsw : swap j
      · simpa [hsw, conEvoPair_apply] using hCard j
      · simpa [hsw, conEvoPair_apply] using (hCard j).symm
    · cases hsw : swap j
      · simpa [hsw, conEvoPair_apply] using hxBal j
      · simpa [hsw, conEvoPair_apply] using (hxBal j).symm
  refine ⟨fun j ↦ (hEx j).choose, fun j ↦ (hEx j).choose_spec.1,
    fun j ↦ (hEx j).choose_spec.2, ?_⟩
  exact conEvoMutate_preserves_isFineBalanced hDisj hx swap Fpos
    (fun j ↦ (hEx j).choose) hFpos (fun j ↦ (hEx j).choose_spec.1)
    (fun j ↦ (hEx j).choose_spec.2)

end ConEvoMutator

/-! ### 4. Exact feasible-set cardinality and rejection-sampling bound -/

section FeasibleCardinality

/-- Number of Boolean assignments on any finite type `α` having exactly `r` `true` entries is
`Nat.choose (Fintype.card α) r`. -/
theorem card_boolVec_filter_eq {α : Type*} [Fintype α] [DecidableEq α] (r : ℕ) :
    Fintype.card {f : α → Bool // (Finset.univ.filter fun a ↦ f a = true).card = r} =
      Nat.choose (Fintype.card α) r := by
  let e : {f : α → Bool // (Finset.univ.filter fun a ↦ f a = true).card = r} ≃
      {T : Finset α // T ∈ Finset.univ.powersetCard r} :=
    { toFun := fun f ↦
        ⟨Finset.univ.filter fun a ↦ f.1 a = true,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.2⟩⟩
      invFun := fun T ↦
        ⟨fun a ↦ decide (a ∈ T.1), by
          have hFilt : (Finset.univ.filter fun a ↦ decide (a ∈ T.1) = true) = T.1 := by
            ext a
            simp
          rw [hFilt]
          exact (Finset.mem_powersetCard.mp T.2).2⟩
      left_inv := fun f ↦ by
        ext a
        simp
      right_inv := fun T ↦ by
        ext a
        simp }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Number of balanced Boolean assignments on a disjoint equal-size pair `A ∪ B` expressed as the
Vandermonde sum `∑ r ∈ Finset.range (m + 1), Nat.choose m r * Nat.choose m r`. -/
theorem card_pair_balanced_eq_sum {n m : ℕ} {A B : Finset (Fin n)}
    (hDisj : Disjoint A B) (hA : A.card = m) (hB : B.card = m) :
    Fintype.card {f : ↑(A ∪ B) → Bool //
      (Finset.univ.filter fun i : ↑(A ∪ B) ↦ i.1 ∈ A ∧ f i = true).card =
        (Finset.univ.filter fun i : ↑(A ∪ B) ↦ i.1 ∈ B ∧ f i = true).card} =
      ∑ r ∈ Finset.range (m + 1), Nat.choose m r * Nat.choose m r := by
  have hCountA : ∀ f : ↑(A ∪ B) → Bool,
      (Finset.univ.filter fun i : ↑(A ∪ B) ↦ i.1 ∈ A ∧ f i = true).card =
        (Finset.univ.filter fun a : ↑A ↦ f ⟨a.1, Finset.mem_union_left B a.2⟩ = true).card := by
    intro f
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    · intro i₁ _ i₂ _ h
      exact Subtype.ext (Subtype.mk.inj h)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨⟨a.1, Finset.mem_union_left B a.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a.2, ha⟩
  have hCountB : ∀ f : ↑(A ∪ B) → Bool,
      (Finset.univ.filter fun i : ↑(A ∪ B) ↦ i.1 ∈ B ∧ f i = true).card =
        (Finset.univ.filter fun b : ↑B ↦ f ⟨b.1, Finset.mem_union_right A b.2⟩ = true).card := by
    intro f
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    · intro i₁ _ i₂ _ h
      exact Subtype.ext (Subtype.mk.inj h)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨⟨b.1, Finset.mem_union_right A b.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b.2, hb⟩
  let e1 :
      {f : ↑(A ∪ B) → Bool //
        (Finset.univ.filter fun i : ↑(A ∪ B) ↦ i.1 ∈ A ∧ f i = true).card =
          (Finset.univ.filter fun i : ↑(A ∪ B) ↦ i.1 ∈ B ∧ f i = true).card} ≃
      {p : (↑A → Bool) × (↑B → Bool) //
        (Finset.univ.filter fun a : ↑A ↦ p.1 a = true).card =
          (Finset.univ.filter fun b : ↑B ↦ p.2 b = true).card} :=
    { toFun := fun f ↦
        ⟨(fun a ↦ f.1 ⟨a.1, Finset.mem_union_left B a.2⟩,
          fun b ↦ f.1 ⟨b.1, Finset.mem_union_right A b.2⟩), by
          rw [← hCountA f.1, ← hCountB f.1, f.2]⟩
      invFun := fun p ↦
        ⟨fun i ↦ if hA' : i.1 ∈ A then p.1.1 ⟨i.1, hA'⟩
          else p.1.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hA'⟩, by
          rw [hCountA, hCountB]
          have hFiltA : (Finset.univ.filter fun a : ↑A ↦
              (if hA' : a.1 ∈ A then p.1.1 ⟨a.1, hA'⟩
               else p.1.2 ⟨a.1, (Finset.mem_union.mp (Finset.mem_union_left B a.2)).resolve_left
                 hA'⟩) = true) = Finset.univ.filter fun a ↦ p.1.1 a = true := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left a.2]
          have hFiltB : (Finset.univ.filter fun b : ↑B ↦
              (if hA' : b.1 ∈ A then p.1.1 ⟨b.1, hA'⟩
               else p.1.2 ⟨b.1, (Finset.mem_union.mp (Finset.mem_union_right A b.2)).resolve_left
                 hA'⟩) = true) = Finset.univ.filter fun b ↦ p.1.2 b = true := by
            ext b
            have hbNot : b.1 ∉ A := Finset.disjoint_right.mp hDisj b.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_right hbNot]
          rw [hFiltA, hFiltB, p.2]⟩
      left_inv := fun f ↦ by
        ext i
        dsimp only
        split_ifs <;> rfl
      right_inv := fun p ↦ by
        ext x
        · dsimp only
          exact congrArg (fun g ↦ g) (dite_eq_left x.2)
        · dsimp only
          have hxNot : x.1 ∉ A := Finset.disjoint_right.mp hDisj x.2
          exact congrArg (fun g ↦ g) (dite_eq_right hxNot) }
  let e2 :
      {p : (↑A → Bool) × (↑B → Bool) //
        (Finset.univ.filter fun a : ↑A ↦ p.1 a = true).card =
          (Finset.univ.filter fun b : ↑B ↦ p.2 b = true).card} ≃
      Σ r : Fin (m + 1),
        {fA : ↑A → Bool // (Finset.univ.filter fun a ↦ fA a = true).card = r.1} ×
        {fB : ↑B → Bool // (Finset.univ.filter fun b ↦ fB b = true).card = r.1} :=
    { toFun := fun p ↦
        let rVal := (Finset.univ.filter fun a : ↑A ↦ p.1.1 a = true).card
        have hrLt : rVal < m + 1 := by
          have hLe : rVal ≤ Fintype.card ↑A := Finset.card_filter_le _ _
          rw [Fintype.card_coe, hA] at hLe
          omega
        ⟨⟨rVal, hrLt⟩, ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩
      invFun := fun ⟨_r, fA, fB⟩ ↦ ⟨(fA.1, fB.1), fA.2.trans fB.2.symm⟩
      left_inv := fun _p ↦ rfl
      right_inv := by
        rintro ⟨⟨rVal, hrLt⟩, ⟨fA, hfa⟩, ⟨fB, hfb⟩⟩
        dsimp only at hfa hfb ⊢
        subst hfa
        rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_sigma]
  simp only [Fintype.card_prod, card_boolVec_filter_eq, Fintype.card_coe, hA, hB]
  exact Fin.sum_univ_eq_sum_range (fun r ↦ Nat.choose m r * Nat.choose m r) m.succ

/-- By Vandermonde's identity, the number of balanced Boolean assignments on a disjoint
equal-size pair `A ∪ B` with `A.card = B.card = m` equals `Nat.choose (2 * m) m`. -/
theorem card_pair_balanced_eq_choose {n m : ℕ} {A B : Finset (Fin n)}
    (hDisj : Disjoint A B) (hA : A.card = m) (hB : B.card = m) :
    Fintype.card {f : ↑(A ∪ B) → Bool //
      (Finset.univ.filter fun i : ↑(A ∪ B) ↦ i.1 ∈ A ∧ f i = true).card =
        (Finset.univ.filter fun i : ↑(A ∪ B) ↦ i.1 ∈ B ∧ f i = true).card} =
      Nat.choose (2 * m) m := by
  rw [card_pair_balanced_eq_sum hDisj hA hB]
  simpa [sq] using Nat.sum_range_choose_sq m

/-- A pairwise-disjoint partition of `Fin n` into `2 * k` subsets of size `m` forces
`n = 2 * m * k`. -/
theorem card_universe_eq_mul_of_partition {n m k : ℕ}
    {S : Fin (2 * k) → Finset (Fin n)}
    (hDisj : ∀ a b : Fin (2 * k), a ≠ b → Disjoint (S a) (S b))
    (hCard : ∀ r : Fin (2 * k), (S r).card = m)
    (hCover : Finset.univ.biUnion S = Finset.univ) :
    n = 2 * m * k := by
  have hUniv : (Finset.univ : Finset (Fin n)).card = (Finset.univ.biUnion S).card := by
    rw [hCover]
  rw [Finset.card_univ, Fintype.card_fin,
    Finset.card_biUnion (fun a _ b _ hab ↦ hDisj a b hab)] at hUniv
  simp only [hCard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hUniv
  linarith

/-- Exact cardinality of the fine-balanced Boolean feasible set over `k` pairwise-disjoint pairs
`(S_{2j}, S_{2j+1})` of size `m` covering `Fin n`: `Fintype.card = (Nat.choose (2 * m) m) ^ k`. -/
theorem card_fineBalanced_partition_eq_pow {n m k : ℕ}
    {S : Fin (2 * k) → Finset (Fin n)}
    (hDisj : ∀ a b : Fin (2 * k), a ≠ b → Disjoint (S a) (S b))
    (hCard : ∀ r : Fin (2 * k), (S r).card = m)
    (hCover : Finset.univ.biUnion S = Finset.univ) :
    Fintype.card {x : Fin n → Bool // ∀ j : Fin k,
      ((S ⟨2 * j.1, by omega⟩).filter fun i ↦ x i = true).card =
        ((S ⟨2 * j.1 + 1, by omega⟩).filter fun i ↦ x i = true).card} =
      (Nat.choose (2 * m) m) ^ k := by
  classical
  have hEx : ∀ i : Fin n,
      ∃ j : Fin k, i ∈ S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩ := by
    intro i
    have hi : i ∈ Finset.univ.biUnion S := by
      rw [hCover]
      exact Finset.mem_univ i
    rcases Finset.mem_biUnion.mp hi with ⟨r, _, hr⟩
    refine ⟨⟨r.1 / 2, by omega⟩, ?_⟩
    by_cases hEven : r.1 % 2 = 0
    · have hrEq : r = ⟨2 * (r.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      exact Finset.mem_union_left _ (hrEq ▸ hr)
    · have hrEq : r = ⟨2 * (r.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact Finset.mem_union_right _ (hrEq ▸ hr)
  have hUniq : ∀ {j₁ j₂ : Fin k} {i : Fin n},
      i ∈ S ⟨2 * j₁.1, by omega⟩ ∪ S ⟨2 * j₁.1 + 1, by omega⟩ →
      i ∈ S ⟨2 * j₂.1, by omega⟩ ∪ S ⟨2 * j₂.1 + 1, by omega⟩ →
      j₁ = j₂ := by
    intro j₁ j₂ i h₁ h₂
    by_contra hNe
    have hDisjPair : Disjoint
        (S ⟨2 * j₁.1, by omega⟩ ∪ S ⟨2 * j₁.1 + 1, by omega⟩)
        (S ⟨2 * j₂.1, by omega⟩ ∪ S ⟨2 * j₂.1 + 1, by omega⟩) := by
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩ <;>
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact hDisj _ _ fun h ↦ hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      · exact hDisj _ _ fun h ↦ hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      · exact hDisj _ _ fun h ↦ hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      · exact hDisj _ _ fun h ↦ hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    exact Finset.disjoint_left.mp hDisjPair h₁ h₂
  have hRestrictCount : ∀ (y : Fin n → Bool) (j : Fin k) (A : Finset (Fin n))
      (hSub : A ⊆ S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩),
      (A.filter fun i ↦ y i = true).card =
        (Finset.univ.filter fun i : ↑(S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩) ↦
          i.1 ∈ A ∧ y i.1 = true).card := by
    intro y j A hSub
    refine Finset.card_bij (fun i hi ↦ ⟨i, hSub (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact congrArg Subtype.val h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i.1, Finset.mem_filter.mpr hi, Subtype.ext rfl⟩
  let e :
      {x : Fin n → Bool // ∀ j : Fin k,
        ((S ⟨2 * j.1, by omega⟩).filter fun i ↦ x i = true).card =
          ((S ⟨2 * j.1 + 1, by omega⟩).filter fun i ↦ x i = true).card} ≃
      ((j : Fin k) →
        {f : ↑(S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩) → Bool //
          (Finset.univ.filter fun i : ↑(S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩) ↦
            i.1 ∈ S ⟨2 * j.1, by omega⟩ ∧ f i = true).card =
          (Finset.univ.filter fun i : ↑(S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩) ↦
            i.1 ∈ S ⟨2 * j.1 + 1, by omega⟩ ∧ f i = true).card}) :=
    { toFun := fun x j ↦
        ⟨fun i ↦ x.1 i.1, by
          rw [← hRestrictCount x.1 j _ Finset.subset_union_left,
            ← hRestrictCount x.1 j _ Finset.subset_union_right]
          exact x.2 j⟩
      invFun := fun g ↦
        let y : Fin n → Bool := fun i ↦ (g (hEx i).choose).1 ⟨i, (hEx i).choose_spec⟩
        have hEval : ∀ {j : Fin k} {i : Fin n}
            (hi : i ∈ S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩),
            y i = (g j).1 ⟨i, hi⟩ := by
          intro j i hi
          have hjEq : (hEx i).choose = j := hUniq (hEx i).choose_spec hi
          have hStep : ∀ {j₁ j₂ : Fin k}
              (h₁ : i ∈ S ⟨2 * j₁.1, by omega⟩ ∪ S ⟨2 * j₁.1 + 1, by omega⟩)
              (h₂ : i ∈ S ⟨2 * j₂.1, by omega⟩ ∪ S ⟨2 * j₂.1 + 1, by omega⟩),
              j₁ = j₂ → (g j₁).1 ⟨i, h₁⟩ = (g j₂).1 ⟨i, h₂⟩ := by
            rintro j₁ _ h₁ h₂ rfl
            rfl
          exact hStep (hEx i).choose_spec hi hjEq
        ⟨y, fun j ↦ by
          rw [hRestrictCount y j _ Finset.subset_union_left,
            hRestrictCount y j _ Finset.subset_union_right]
          have hEqA : (Finset.univ.filter fun i :
              ↑(S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩) ↦
                i.1 ∈ S ⟨2 * j.1, by omega⟩ ∧ y i.1 = true) =
              Finset.univ.filter fun i ↦
                i.1 ∈ S ⟨2 * j.1, by omega⟩ ∧ (g j).1 i = true := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hEval i.2]
          have hEqB : (Finset.univ.filter fun i :
              ↑(S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩) ↦
                i.1 ∈ S ⟨2 * j.1 + 1, by omega⟩ ∧ y i.1 = true) =
              Finset.univ.filter fun i ↦
                i.1 ∈ S ⟨2 * j.1 + 1, by omega⟩ ∧ (g j).1 i = true := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hEval i.2]
          rw [hEqA, hEqB]
          exact (g j).2⟩
      left_inv := fun _x ↦ rfl
      right_inv := fun g ↦ by
        ext j i
        dsimp only
        have hjEq : (hEx i.1).choose = j := hUniq (hEx i.1).choose_spec i.2
        have hStep : ∀ {j₁ j₂ : Fin k}
            (h₁ : i.1 ∈ S ⟨2 * j₁.1, by omega⟩ ∪ S ⟨2 * j₁.1 + 1, by omega⟩)
            (h₂ : i.1 ∈ S ⟨2 * j₂.1, by omega⟩ ∪ S ⟨2 * j₂.1 + 1, by omega⟩),
            j₁ = j₂ → (g j₁).1 ⟨i.1, h₁⟩ = (g j₂).1 ⟨i.1, h₂⟩ := by
          rintro j₁ _ h₁ h₂ rfl
          rfl
        exact hStep (hEx i.1).choose_spec i.2 hjEq }
  rw [Fintype.card_congr e, Fintype.card_pi]
  have hPairCard : ∀ j : Fin k,
      Fintype.card {f : ↑(S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩) → Bool //
        (Finset.univ.filter fun i : ↑(S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩) ↦
          i.1 ∈ S ⟨2 * j.1, by omega⟩ ∧ f i = true).card =
        (Finset.univ.filter fun i : ↑(S ⟨2 * j.1, by omega⟩ ∪ S ⟨2 * j.1 + 1, by omega⟩) ↦
          i.1 ∈ S ⟨2 * j.1 + 1, by omega⟩ ∧ f i = true).card} =
        Nat.choose (2 * m) m := by
    intro j
    have hPairDisj : Disjoint (S ⟨2 * j.1, by omega⟩) (S ⟨2 * j.1 + 1, by omega⟩) :=
      hDisj _ _ fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    exact card_pair_balanced_eq_choose hPairDisj (hCard _) (hCard _)
  simp only [hPairCard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma choose_ten_five_eq : Nat.choose 10 5 = 252 := by
  decide

/-- Monotonicity of the uniform rejection-sampling probability for block size `m = 5`:
increasing `k` decreases `(choose 10 5)^k / 2^(10 * k)`. -/
theorem rejection_prob_antitone_of_m_five {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ((Nat.choose 10 5 : ℝ) ^ k₂) / ((2 : ℝ) ^ (10 * k₂)) ≤
      ((Nat.choose 10 5 : ℝ) ^ k₁) / ((2 : ℝ) ^ (10 * k₁)) := by
  have hStep : ∀ k : ℕ, ((Nat.choose 10 5 : ℝ) ^ k) / ((2 : ℝ) ^ (10 * k)) =
      ((Nat.choose 10 5 : ℝ) / ((2 : ℝ) ^ 10)) ^ k := fun k ↦ by
    rw [pow_mul, div_pow]
  rw [hStep k₁, hStep k₂]
  have hChoose : Nat.choose 10 5 = 252 := choose_ten_five_eq
  rw [hChoose]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

/-- Uniform rejection-sampling probability bound for `m = 5` and any `k ≥ 10`:
`((Nat.choose 10 5 : ℝ) ^ k) / ((2 : ℝ) ^ (10 * k)) < 10 ^ (-6 : ℤ)`. -/
theorem rejection_prob_lt_ten_neg_six_of_ten_le {k : ℕ} (hk : 10 ≤ k) :
    ((Nat.choose 10 5 : ℝ) ^ k) / ((2 : ℝ) ^ (10 * k)) < (10 : ℝ) ^ (-6 : ℤ) := by
  have hAnti := rejection_prob_antitone_of_m_five hk
  have hBase : ((Nat.choose 10 5 : ℝ) ^ 10) / ((2 : ℝ) ^ (10 * 10)) < (10 : ℝ) ^ (-6 : ℤ) := by
    rw [pow_mul, ← div_pow, choose_ten_five_eq]
    have hBaseLe : ((252 : ℝ) / ((2 : ℝ) ^ 10)) ^ 10 ≤ (1 / 4 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 10
    have hQuarterLt : (1 / 4 : ℝ) ^ 10 < (10 : ℝ) ^ (-6 : ℤ) := by norm_num
    linarith
  exact lt_of_le_of_lt hAnti hBase

/-- Uniform rejection-sampling probability bound at `n = 100, k = 10, m = 5`:
`((Nat.choose 10 5 : ℝ) ^ 10) / ((2 : ℝ) ^ 100) < 10 ^ (-6 : ℤ)`. -/
theorem rejection_prob_lt_ten_neg_six_n100_k10 :
    ((Nat.choose 10 5 : ℝ) ^ 10) / ((2 : ℝ) ^ 100) < (10 : ℝ) ^ (-6 : ℤ) := by
  simpa using rejection_prob_lt_ten_neg_six_of_ten_le (k := 10) le_rfl

/-- Rejection-sampling probability bound directly in terms of `Fintype.card`: for any partition
`S : Fin (2 * k) → Finset (Fin n)` into `2 * k` pairwise-disjoint subsets of size `5` with
`10 ≤ k`, the fraction of uniform random `x : Fin n → Bool` that are fine-balanced is strictly
less than `10 ^ (-6 : ℤ)`. -/
theorem card_fineBalanced_prob_lt_ten_neg_six {n k : ℕ} (hk : 10 ≤ k)
    {S : Fin (2 * k) → Finset (Fin n)}
    (hDisj : ∀ a b : Fin (2 * k), a ≠ b → Disjoint (S a) (S b))
    (hCard : ∀ r : Fin (2 * k), (S r).card = 5)
    (hCover : Finset.univ.biUnion S = Finset.univ) :
    (Fintype.card {x : Fin n → Bool // ∀ j : Fin k,
        ((S ⟨2 * j.1, by omega⟩).filter fun i ↦ x i = true).card =
          ((S ⟨2 * j.1 + 1, by omega⟩).filter fun i ↦ x i = true).card} : ℝ) /
      (Fintype.card (Fin n → Bool) : ℝ) < (10 : ℝ) ^ (-6 : ℤ) := by
  have hn : n = 10 * k := by
    have h := card_universe_eq_mul_of_partition hDisj hCard hCover
    omega
  rw [card_fineBalanced_partition_eq_pow hDisj hCard hCover]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [hn]
  exact rejection_prob_lt_ten_neg_six_of_ten_le hk

end FeasibleCardinality

/-! ### 5. Non-vacuity and separation witnesses (`n = 4, k = 1, m = 2`) -/

section Witnesses

/-- Concrete `n = 4, k = 1, m = 2` non-vacuity and separation witness:
1. A partition `S : Fin 2 → Finset (Fin 4)` with `S 0 = {0, 1}`, `S 1 = {2, 3}` satisfying
   pairwise disjointness, equal size `2`, and full coverage, with feasible Boolean count `6`;
2. A fine-balanced binary vector `x` (`![1, 0, 0, 1]`) and nontrivial `ConEvo` mutation `y`
   (`Fpos = {1}`, `Fneg = {2}`, net change `1`) preserving `IsFineBalanced S`;
3. An unbalanced binary negative witness `xBad` (`![1, 1, 0, 0]`) failing `IsFineBalanced S`;
4. A pairwise Ising score table distinguishing `isingObjReal score x` from
   `isingObjReal score y`. -/
theorem exists_constrained_ising_witnesses :
    ∃ (S : Fin 2 → Finset (Fin 4)) (x y xBad : Fin 4 → ℝ)
      (score : Fin 4 → Fin 4 → Bool → Bool → ℝ),
      (∀ a b : Fin 2, a ≠ b → Disjoint (S a) (S b)) ∧
      (∀ r : Fin 2, (S r).card = 2) ∧
      (Finset.univ.biUnion S = Finset.univ) ∧
      Fintype.card {b : Fin 4 → Bool // ∀ j : Fin 1,
        ((S ⟨2 * j.1, by omega⟩).filter fun i ↦ b i = true).card =
          ((S ⟨2 * j.1 + 1, by omega⟩).filter fun i ↦ b i = true).card} = 6 ∧
      IsFineBalanced (k := 1) S x ∧
      conEvoNetChange (S 0) x {1} = 1 ∧
      ({2} ⊆ zeroCands x (S 1) ∧ ({2} : Finset (Fin 4)).card =
        Int.natAbs (conEvoNetChange (S 0) x {1})) ∧
      y = conEvoMutate (k := 1) x (fun _ ↦ {1}) (fun _ ↦ {2}) ∧
      y ≠ x ∧
      IsFineBalanced (k := 1) S y ∧
      IsBinaryVec xBad ∧
      ¬ IsFineBalanced (k := 1) S xBad ∧
      isingObjReal score x ≠ isingObjReal score y := by
  let S : Fin 2 → Finset (Fin 4) := fun r ↦ if r = 0 then {0, 1} else {2, 3}
  let x : Fin 4 → ℝ := fun i ↦ if i = 0 ∨ i = 3 then 1 else 0
  let Fpos : Fin 1 → Finset (Fin 4) := fun _ ↦ {1}
  let Fneg : Fin 1 → Finset (Fin 4) := fun _ ↦ {2}
  let y : Fin 4 → ℝ := conEvoMutate x Fpos Fneg
  let xBad : Fin 4 → ℝ := fun i ↦ if i = 0 ∨ i = 1 then 1 else 0
  let score : Fin 4 → Fin 4 → Bool → Bool → ℝ :=
    fun _ _ b₁ b₂ ↦ if b₁ && b₂ then 1 else 0
  have hDisj : ∀ a b : Fin 2, a ≠ b → Disjoint (S a) (S b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [S]
  have hCard : ∀ r : Fin 2, (S r).card = 2 := by
    intro r
    fin_cases r <;> decide
  have hCover : Finset.univ.biUnion S = Finset.univ := by
    ext i
    fin_cases i <;> simp [S]
  have hCountFeas :
      Fintype.card {b : Fin 4 → Bool // ∀ j : Fin 1,
        ((S ⟨2 * j.1, by omega⟩).filter fun i ↦ b i = true).card =
          ((S ⟨2 * j.1 + 1, by omega⟩).filter fun i ↦ b i = true).card} = 6 := by
    rw [card_fineBalanced_partition_eq_pow hDisj hCard hCover]
    decide
  have hxBin : IsBinaryVec x := fun i ↦ by
    dsimp [x]
    split_ifs <;> simp [isBinary_iff]
  have hxBal : IsFineBalanced (k := 1) S x := by
    rw [isFineBalanced_iff]
    refine ⟨hxBin, fun j ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have h0 : (⟨2 * (0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨2 * (0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
    have hS0 : S 0 = {0, 1} := rfl
    have hS1 : S 1 = {2, 3} := rfl
    rw [h0, h1, hS0, hS1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    norm_num [x]
  have hNet : conEvoNetChange (S 0) x {1} = 1 := by
    have h0 : countOnes x (S 0) = 1 := by
      have hF : @Finset.filter (Fin 4) (fun i ↦ x i = 1) (Classical.decPred _) (S 0) =
          {0} := by
        ext i
        fin_cases i <;> simp [S, x]
      rw [countOnes_def, hF]
      decide
    have h1 : countOnes (conEvoPosFlip x {1}) (S 0) = 2 := by
      have hF : @Finset.filter (Fin 4) (fun i ↦ conEvoPosFlip x {1} i = 1)
          (Classical.decPred _) (S 0) = {0, 1} := by
        ext i
        fin_cases i <;> simp [S, x, conEvoPosFlip_apply]
      rw [countOnes_def, hF]
      decide
    rw [conEvoNetChange_apply, h0, h1]
    norm_num
  have hSubFneg : ({2} : Finset (Fin 4)) ⊆ zeroCands x (S 1) := by
    intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    simp [mem_zeroCands_iff, S, x]
  have hCardFneg : ({2} : Finset (Fin 4)).card =
      Int.natAbs (conEvoNetChange (S 0) x {1}) := by
    rw [hNet]
    decide
  have hyBal : IsFineBalanced (k := 1) S y := by
    refine conEvoMutate_preserves_isFineBalanced hDisj hxBal (fun _ ↦ false) Fpos Fneg ?_ ?_ ?_
    · intro j i hi
      fin_cases j
      simp only [Fpos, Finset.mem_singleton] at hi
      simp [conEvoPair_apply, S, hi]
    · intro j
      fin_cases j
      change Fneg 0 ⊆ if 0 ≤ conEvoNetChange (S 0) x {1}
        then zeroCands x (S 1) else oneCands x (S 1)
      split_ifs with hCond
      · exact hSubFneg
      · exact absurd (by omega : 0 ≤ conEvoNetChange (S 0) x {1}) hCond
    · intro j
      fin_cases j
      simpa [conEvoPair_apply, Fpos, Fneg] using hCardFneg
  have hyNe : y ≠ x := by
    intro hEq
    have h1 := congrFun hEq 1
    simp [y, conEvoMutate_apply, Fpos, Fneg, x] at h1
  have hxBadBin : IsBinaryVec xBad := fun i ↦ by
    dsimp [xBad]
    split_ifs <;> simp [isBinary_iff]
  have hxBadNot : ¬ IsFineBalanced (k := 1) S xBad := by
    intro hBal
    have hEq := ((isFineBalanced_iff (k := 1) S xBad).mp hBal).2 0
    have h0 : (⟨2 * (0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨2 * (0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
    have hS0 : S 0 = {0, 1} := rfl
    have hS1 : S 1 = {2, 3} := rfl
    rw [h0, h1, hS0, hS1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hEq
    norm_num [xBad] at hEq
  have hObjNe : isingObjReal score x ≠ isingObjReal score y := by
    have hObjX : isingObjReal score x = 1 := by
      simp only [isingObjReal_apply, score, x, Fin.sum_univ_four]
      norm_num
    have hObjY : isingObjReal score y = 6 := by
      have hyAll : ∀ i : Fin 4, y i = 1 := by
        intro i
        fin_cases i <;> simp [y, conEvoMutate_apply, Fpos, Fneg, x]
      simp only [isingObjReal_apply, score, hyAll, Fin.sum_univ_four]
      norm_num
    rw [hObjX, hObjY]
    norm_num
  exact ⟨S, x, y, xBad, score, hDisj, hCard, hCover, hCountFeas, hxBal, hNet,
    ⟨hSubFneg, hCardFneg⟩, rfl, hyNe, hyBal, hxBadBin, hxBadNot, hObjNe⟩

end Witnesses

end Papers.arxiv_2110_09569
