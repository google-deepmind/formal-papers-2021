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

public import PaperLib.Combinatorics.Words.RunLength
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DNA Storage Preliminaries and Run-Length Constrained Block Sets

This module formalizes the foundational definitions and general run-length constraint theorems of
Seong-Joon Park, Yongwoo Lee, and Jong-Seon No, *"Iterative DNA Coding Scheme With GC Balance and
Run-Length Constraints Using a Greedy Algorithm"* (`arXiv:2103.03540v3`), covering Section II and
the general run-length theory of Section III-B.1:

1. **Quaternary nucleotides and GC balance ratio (Section II, Definition 1)**:
   - The quaternary nucleotide alphabet `Nucleotide := Fin 4` with bases `A = 0`, `C = 1`,
     `G = 2`, `T = 3` (`nucleotideA`, `nucleotideC`, `nucleotideG`, `nucleotideT`).
   - The GC base indicator `isGCBase`, the GC base count `gcCount` ($\eta(G, C)$) on strands
     `List Nucleotide` and fixed-length tuples `tupleGCCount`, the GC balance ratio
     `gcBalanceRatio` ($r_{GC} = \eta(G, C) / n$) and `tupleGCBalanceRatio`, and the
     $\alpha$-balanced predicate `IsGCBalanced α v` ($0.5 - \alpha \le r_{GC} \le 0.5 + \alpha$).
2. **Maximum run-length constraint (Section II, Definition 2)**:
   - The maximum contiguous homopolymer run length `maxRunLength` across all four nucleotides,
     built on `List.leadingRun`, `List.longestRun`, and `List.HasMaxRun` from
     `PaperLib.Combinatorics.Words.RunLength`.
   - The maximum run-length constraint predicate `SatisfiesMaxRunLength m v` (`maxRunLength v ≤ m`)
     and its equivalence with the absence of `m + 1` consecutive identical nucleotides at any
     starting position in `v`.
3. **Constrained block sets $\mathbf{X}_i$ and run-length preservation (Section III-B.1, Lemma 1
   and Theorem 1)**:
   - The length-$m$ nucleotide block set
     $\mathbf{X}_i = \{\mathbf{x} \in \{0, 1, 2, 3\}^m \mid x_i \neq x_{i+1}\}$
     (`runLengthBlockSet m i`) and block concatenation `concatBlocks`.
   - **Lemma 1** (`satisfiesMaxRunLength_of_mem_runLengthBlockSet`,
     `satisfiesMaxRunLength_append_of_mem_runLengthBlockSet`,
     `satisfiesMaxRunLength_sub_one_append_of_ne`,
     `exists_maxRunLength_append_eq_of_mem_runLengthBlockSet`,
     `satisfiesMaxRunLength_concatBlocks_of_mem_runLengthBlockSet`): any finite concatenation of
     blocks drawn from $\mathbf{X}_i$ has maximum run-length at most $m$, with the exact two-case
     analysis of the proof (maximum run-length $\le m - 1$ when $u_{i+1} \neq v_i$, and attainment
     of $m$ when $u_{i+1} = v_i$).
   - **Theorem 1** (`card_runLengthBlockSet`,
     `exists_block_set_card_ge_three_mul_four_pow_satisfiesMaxRunLength`,
     `not_exists_nonempty_block_set_satisfiesMaxRunLength_one`): for $m \ge 2$ and $i + 1 < m$,
     $|\mathbf{X}_i| = 3 \cdot 4^{m-1}$, providing at least $3 \cdot 4^{m-1}$ blocks of length $m$
     whose arbitrary concatenations satisfy maximum run-length $m$ (with sharpness showing $m \ge 2$
     is necessary).

## Main declarations

- `Papers.arxiv_2103_03540.Nucleotide`, `Papers.arxiv_2103_03540.nucleotideA`,
  `Papers.arxiv_2103_03540.nucleotideC`, `Papers.arxiv_2103_03540.nucleotideG`,
  `Papers.arxiv_2103_03540.nucleotideT`, `Papers.arxiv_2103_03540.isGCBase`
- `Papers.arxiv_2103_03540.gcCount`, `Papers.arxiv_2103_03540.tupleGCCount`,
  `Papers.arxiv_2103_03540.gcBalanceRatio`, `Papers.arxiv_2103_03540.tupleGCBalanceRatio`,
  `Papers.arxiv_2103_03540.IsGCBalanced`, `Papers.arxiv_2103_03540.IsTupleGCBalanced`
- `Papers.arxiv_2103_03540.maxRunLength`, `Papers.arxiv_2103_03540.SatisfiesMaxRunLength`,
  `Papers.arxiv_2103_03540.satisfiesMaxRunLength_iff_forall_getElem`
- `Papers.arxiv_2103_03540.runLengthBlockSet`, `Papers.arxiv_2103_03540.concatBlocks`,
  `Papers.arxiv_2103_03540.satisfiesMaxRunLength_sub_one_append_of_ne`,
  `Papers.arxiv_2103_03540.satisfiesMaxRunLength_concatBlocks_of_mem_runLengthBlockSet`,
  `Papers.arxiv_2103_03540.card_runLengthBlockSet`,
  `Papers.arxiv_2103_03540.exists_block_set_card_ge_three_mul_four_pow_satisfiesMaxRunLength`

## Source correspondence

- `arXiv:2103.03540v3`, Section II (`main.tex:608–619`) and Definition 1 (`main.tex:613–619`)
  — `Nucleotide`, `nucleotideA`, `nucleotideC`, `nucleotideG`, `nucleotideT`, `isGCBase`,
  `gcCount`, `tupleGCCount`, `gcBalanceRatio`, `tupleGCBalanceRatio`, `IsGCBalanced`,
  `IsTupleGCBalanced`.
- `arXiv:2103.03540v3`, Section II (`main.tex:622–624`), Definition 2 (`main.tex:622–624`) —
  `maxRunLength`, `SatisfiesMaxRunLength`, `satisfiesMaxRunLength_iff_forall_hasMaxRun`,
  `satisfiesMaxRunLength_iff_forall_getElem`.
- `arXiv:2103.03540v3`, Section III-B.1 (`main.tex:672–699`), Lemma 1 (`main.tex:679–699`) —
  `runLengthBlockSet`, `concatBlocks`, `satisfiesMaxRunLength_of_mem_runLengthBlockSet`,
  `satisfiesMaxRunLength_sub_one_append_of_ne`,
  `exists_maxRunLength_append_eq_of_mem_runLengthBlockSet`,
  `satisfiesMaxRunLength_append_of_mem_runLengthBlockSet`,
  `satisfiesMaxRunLength_concatBlocks_of_mem_runLengthBlockSet`.
- `arXiv:2103.03540v3`, Section III-B.1 (`main.tex:702–710`), Theorem 1 (`main.tex:702–710`) —
  `card_runLengthBlockSet`,
  `exists_block_set_card_ge_three_mul_four_pow_satisfiesMaxRunLength`,
  `not_exists_nonempty_block_set_satisfiesMaxRunLength_one`.

## Formalization notes

In Theorem 1 (`main.tex:702–710`, `arXiv:2103.03540v3`), the vector notation
$\mathbf{v} = (v_1, \dots, v_m)$ and integer cardinality formula $3 \cdot 4^{m-1}$ assume positive
block length $m \ge 1$ (since $3 \cdot 4^{0-1} = 3/4 \notin \mathbb{N}$), while the source statement
omits the lower bound $m \ge 2$ required among $m \ge 1$: no nonempty subset of $\{0,1,2,3\}^1$
has all concatenations of run-length at most $1$ (repeating any element yields a run of length
$2$, proved in `not_exists_nonempty_block_set_satisfiesMaxRunLength_one`). Accordingly,
`exists_block_set_card_ge_three_mul_four_pow_satisfiesMaxRunLength` includes the explicit boundary
guard `2 ≤ m`.
-/

public section

namespace Papers.arxiv_2103_03540

open scoped BigOperators Matrix

/-! ## Section II: Quaternary Nucleotides and GC Balance Ratio (Definition 1) -/

/-- The quaternary nucleotide alphabet $\{0, 1, 2, 3\}$ representing $\{A, C, G, T\}$. -/
abbrev Nucleotide : Type := Fin 4

/-- Adenine ($A = 0$). -/
@[expose] def nucleotideA : Nucleotide := 0

/-- Cytosine ($C = 1$). -/
@[expose] def nucleotideC : Nucleotide := 1

/-- Guanine ($G = 2$). -/
@[expose] def nucleotideG : Nucleotide := 2

/-- Thymine ($T = 3$). -/
@[expose] def nucleotideT : Nucleotide := 3

lemma nucleotideA_def : nucleotideA = 0 := rfl
lemma nucleotideC_def : nucleotideC = 1 := rfl
lemma nucleotideG_def : nucleotideG = 2 := rfl
lemma nucleotideT_def : nucleotideT = 3 := rfl

@[simp, grind =] lemma val_nucleotideA : nucleotideA.val = 0 := rfl
@[simp, grind =] lemma val_nucleotideC : nucleotideC.val = 1 := rfl
@[simp, grind =] lemma val_nucleotideG : nucleotideG.val = 2 := rfl
@[simp, grind =] lemma val_nucleotideT : nucleotideT.val = 3 := rfl

@[simp] lemma nucleotideA_ne_nucleotideC : nucleotideA ≠ nucleotideC := by decide
@[simp] lemma nucleotideA_ne_nucleotideG : nucleotideA ≠ nucleotideG := by decide
@[simp] lemma nucleotideA_ne_nucleotideT : nucleotideA ≠ nucleotideT := by decide
@[simp] lemma nucleotideC_ne_nucleotideG : nucleotideC ≠ nucleotideG := by decide
@[simp] lemma nucleotideC_ne_nucleotideT : nucleotideC ≠ nucleotideT := by decide
@[simp] lemma nucleotideG_ne_nucleotideT : nucleotideG ≠ nucleotideT := by decide

/-- Exhaustive case split on a quaternary nucleotide into $A, C, G, T$. -/
lemma nucleotide_cases (b : Nucleotide) :
    b = nucleotideA ∨ b = nucleotideC ∨ b = nucleotideG ∨ b = nucleotideT := by
   revert b; decide

/-- Boolean predicate identifying the GC nucleotides $C = 1$ and $G = 2$. -/
@[expose] def isGCBase (b : Nucleotide) : Bool :=
  b == 1 || b == 2

lemma isGCBase_def (b : Nucleotide) : isGCBase b = (b == 1 || b == 2) := rfl

@[simp, grind =] lemma isGCBase_nucleotideA : isGCBase nucleotideA = false := rfl
@[simp, grind =] lemma isGCBase_nucleotideC : isGCBase nucleotideC = true := rfl
@[simp, grind =] lemma isGCBase_nucleotideG : isGCBase nucleotideG = true := rfl
@[simp, grind =] lemma isGCBase_nucleotideT : isGCBase nucleotideT = false := rfl

@[simp, grind =] lemma isGCBase_zero : isGCBase 0 = false := rfl
@[simp, grind =] lemma isGCBase_one : isGCBase 1 = true := rfl
@[simp, grind =] lemma isGCBase_two : isGCBase 2 = true := rfl
@[simp, grind =] lemma isGCBase_three : isGCBase 3 = false := rfl

/-- A nucleotide satisfies `isGCBase` if and only if it is $C$ ($1$) or $G$ ($2$). -/
lemma isGCBase_eq_true_iff (b : Nucleotide) :
    isGCBase b = true ↔ b = nucleotideC ∨ b = nucleotideG := by
  revert b; decide

/-- A nucleotide fails `isGCBase` if and only if it is $A$ ($0$) or $T$ ($3$). -/
lemma isGCBase_eq_false_iff (b : Nucleotide) :
    isGCBase b = false ↔ b = nucleotideA ∨ b = nucleotideT := by
  revert b; decide

/-- The number $\eta(G, C)$ of $C$ ($1$) and $G$ ($2$) bases in a DNA strand `v`. -/
@[expose] def gcCount (v : List Nucleotide) : ℕ :=
  v.countP isGCBase

lemma gcCount_def (v : List Nucleotide) : gcCount v = v.countP isGCBase := rfl

@[simp, grind =] lemma gcCount_nil : gcCount [] = 0 := rfl

@[simp, grind =] lemma gcCount_cons (b : Nucleotide) (v : List Nucleotide) :
    gcCount (b :: v) = gcCount v + if isGCBase b then 1 else 0 := by
  simp [gcCount, List.countP_cons]

@[simp, grind =] lemma gcCount_append (u v : List Nucleotide) :
    gcCount (u ++ v) = gcCount u + gcCount v := by
  simp [gcCount, List.countP_append]

@[simp, grind =] lemma gcCount_replicate (n : ℕ) (b : Nucleotide) :
    gcCount (List.replicate n b) = if isGCBase b then n else 0 := by
  simp [gcCount, List.countP_replicate]

/-- The GC count $\eta(G, C)$ of a DNA strand never exceeds its length. -/
lemma gcCount_le_length (v : List Nucleotide) : gcCount v ≤ v.length :=
  List.countP_le_length

/-- The GC count $\eta(G, C)$ equals the sum of the counts of $C$ and $G$. -/
lemma gcCount_eq_count_C_add_count_G (v : List Nucleotide) :
    gcCount v = v.count nucleotideC + v.count nucleotideG := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    have hb :
        (if isGCBase b = true then 1 else 0) =
          (if (b == nucleotideC) = true then 1 else 0) +
            (if (b == nucleotideG) = true then 1 else 0) := by
      revert b; decide
    rw [gcCount_cons, List.count_cons, List.count_cons, ih]
    omega

/-- The GC count $\eta(G, C)$ of a fixed-length nucleotide tuple `v : Fin n → Nucleotide`. -/
@[expose] def tupleGCCount {n : ℕ} (v : Fin n → Nucleotide) : ℕ :=
  gcCount (List.ofFn v)

lemma tupleGCCount_def {n : ℕ} (v : Fin n → Nucleotide) :
    tupleGCCount v = gcCount (List.ofFn v) := rfl

lemma gcCount_ofFn {n : ℕ} (v : Fin n → Nucleotide) :
    gcCount (List.ofFn v) = tupleGCCount v := rfl

/-- The GC count of an $n$-tuple never exceeds $n$. -/
lemma tupleGCCount_le {n : ℕ} (v : Fin n → Nucleotide) : tupleGCCount v ≤ n := by
  simpa [tupleGCCount_def] using gcCount_le_length (List.ofFn v)

/-- Finite-sum representation of `tupleGCCount`. -/
lemma tupleGCCount_eq_sum {n : ℕ} (v : Fin n → Nucleotide) :
    tupleGCCount v = ∑ i : Fin n, if isGCBase (v i) then 1 else 0 := by
  unfold tupleGCCount
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, gcCount_cons, ih, Fin.sum_univ_succ]
    omega

/-- The GC count of an $n$-tuple equals the cardinality of the set of indices carrying a GC base. -/
lemma tupleGCCount_eq_card_filter {n : ℕ} (v : Fin n → Nucleotide) :
    tupleGCCount v = (Finset.univ.filter (fun i : Fin n ↦ isGCBase (v i) = true)).card := by
  rw [tupleGCCount_eq_sum, Finset.card_filter]

/-- Definition 1 (`main.tex:613–619`): the GC balance ratio $r_{GC} = \eta(G, C) / n$ of a DNA
strand `v` (with $r_{GC}([]) = 0$ on the empty strand). -/
noncomputable def gcBalanceRatio (v : List Nucleotide) : ℝ :=
  (gcCount v : ℝ) / (v.length : ℝ)

lemma gcBalanceRatio_def (v : List Nucleotide) :
    gcBalanceRatio v = (gcCount v : ℝ) / (v.length : ℝ) := by rfl

@[simp, grind =] lemma gcBalanceRatio_nil : gcBalanceRatio [] = 0 := by
  simp [gcBalanceRatio]

/-- The GC balance ratio is nonnegative for every DNA strand. -/
lemma gcBalanceRatio_nonneg (v : List Nucleotide) : 0 ≤ gcBalanceRatio v := by
  unfold gcBalanceRatio
  positivity

/-- The GC balance ratio is at most $1$ for every DNA strand. -/
lemma gcBalanceRatio_le_one (v : List Nucleotide) : gcBalanceRatio v ≤ 1 := by
  unfold gcBalanceRatio
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (gcCount_le_length v)) (Nat.cast_nonneg _)

/-- The GC balance ratio $r_{GC} = \eta(G, C) / n$ of an $n$-tuple `v : Fin n → Nucleotide`. -/
noncomputable def tupleGCBalanceRatio {n : ℕ} (v : Fin n → Nucleotide) : ℝ :=
  (tupleGCCount v : ℝ) / (n : ℝ)

lemma tupleGCBalanceRatio_def {n : ℕ} (v : Fin n → Nucleotide) :
    tupleGCBalanceRatio v = (tupleGCCount v : ℝ) / (n : ℝ) := by rfl

/-- The tuple GC balance ratio coincides with the list GC balance ratio of `List.ofFn v`. -/
lemma tupleGCBalanceRatio_eq_gcBalanceRatio_ofFn {n : ℕ} (v : Fin n → Nucleotide) :
    tupleGCBalanceRatio v = gcBalanceRatio (List.ofFn v) := by
  rw [tupleGCBalanceRatio_def, gcBalanceRatio_def, tupleGCCount_def, List.length_ofFn]

lemma tupleGCBalanceRatio_nonneg {n : ℕ} (v : Fin n → Nucleotide) :
    0 ≤ tupleGCBalanceRatio v := by
  rw [tupleGCBalanceRatio_eq_gcBalanceRatio_ofFn]
  exact gcBalanceRatio_nonneg _

lemma tupleGCBalanceRatio_le_one {n : ℕ} (v : Fin n → Nucleotide) :
    tupleGCBalanceRatio v ≤ 1 := by
  rw [tupleGCBalanceRatio_eq_gcBalanceRatio_ofFn]
  exact gcBalanceRatio_le_one _

/-- Definition 1 (`main.tex:613–619`): a DNA strand `v` is $\alpha$-GC-balanced if
$1/2 - \alpha \le r_{GC}(v) \le 1/2 + \alpha$. -/
def IsGCBalanced (α : ℝ) (v : List Nucleotide) : Prop :=
  1 / 2 - α ≤ gcBalanceRatio v ∧ gcBalanceRatio v ≤ 1 / 2 + α

lemma isGCBalanced_def (α : ℝ) (v : List Nucleotide) :
    IsGCBalanced α v ↔ 1 / 2 - α ≤ gcBalanceRatio v ∧ gcBalanceRatio v ≤ 1 / 2 + α :=
  Iff.rfl

/-- An $n$-tuple `v : Fin n → Nucleotide` is $\alpha$-GC-balanced if
$1/2 - \alpha \le r_{GC}(v) \le 1/2 + \alpha$. -/
def IsTupleGCBalanced {n : ℕ} (α : ℝ) (v : Fin n → Nucleotide) : Prop :=
  1 / 2 - α ≤ tupleGCBalanceRatio v ∧ tupleGCBalanceRatio v ≤ 1 / 2 + α

lemma isTupleGCBalanced_def {n : ℕ} (α : ℝ) (v : Fin n → Nucleotide) :
    IsTupleGCBalanced α v ↔
      1 / 2 - α ≤ tupleGCBalanceRatio v ∧ tupleGCBalanceRatio v ≤ 1 / 2 + α :=
  Iff.rfl

@[simp] lemma isTupleGCBalanced_iff_isGCBalanced_ofFn {n : ℕ} (α : ℝ) (v : Fin n → Nucleotide) :
    IsTupleGCBalanced α v ↔ IsGCBalanced α (List.ofFn v) := by
  simp [IsTupleGCBalanced, IsGCBalanced, tupleGCBalanceRatio_eq_gcBalanceRatio_ofFn]

/-- Characterization of `IsGCBalanced α v` via $|r_{GC}(v) - 1/2| \le \alpha$. -/
lemma isGCBalanced_iff_abs_sub_le (α : ℝ) (v : List Nucleotide) :
    IsGCBalanced α v ↔ |gcBalanceRatio v - 1 / 2| ≤ α := by
  rw [isGCBalanced_def, abs_sub_le_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For a nonempty DNA strand `v`, `IsGCBalanced α v` is equivalent to the linear count bounds
$(1/2 - \alpha) |v| \le \eta(G, C) \le (1/2 + \alpha) |v|$. -/
lemma isGCBalanced_iff_gcCount_bounds (α : ℝ) {v : List Nucleotide} (hv : v ≠ []) :
    IsGCBalanced α v ↔
      (1 / 2 - α) * (v.length : ℝ) ≤ (gcCount v : ℝ) ∧
        (gcCount v : ℝ) ≤ (1 / 2 + α) * (v.length : ℝ) := by
  have hlen : (0 : ℝ) < (v.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hv)
  rw [isGCBalanced_def, gcBalanceRatio_def, le_div_iff₀ hlen, div_le_iff₀ hlen]

/-- Monotonicity of `IsGCBalanced` in the tolerance parameter $\alpha$. -/
lemma IsGCBalanced.mono {α₁ α₂ : ℝ} {v : List Nucleotide} (hα : α₁ ≤ α₂)
    (h : IsGCBalanced α₁ v) : IsGCBalanced α₂ v :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The canonical 4-nt strand `[A, C, G, T]` has exact GC balance ratio $1/2$. -/
lemma gcBalanceRatio_acgt :
    gcBalanceRatio [nucleotideA, nucleotideC, nucleotideG, nucleotideT] = 1 / 2 := by
  have hcount : gcCount [nucleotideA, nucleotideC, nucleotideG, nucleotideT] = 2 := rfl
  simp only [gcBalanceRatio_def, hcount, List.length_cons, List.length_nil]
  norm_num

/-- The canonical 4-nt strand `[A, C, G, T]` is $\alpha$-GC-balanced for every $\alpha \ge 0$. -/
lemma isGCBalanced_acgt {α : ℝ} (hα : 0 ≤ α) :
    IsGCBalanced α [nucleotideA, nucleotideC, nucleotideG, nucleotideT] := by
  rw [isGCBalanced_def, gcBalanceRatio_acgt]
  exact ⟨by linarith, by linarith⟩

/-- The homopolymer strand `[A, A, A, A]` has GC balance ratio $0$. -/
lemma gcBalanceRatio_aaaa :
    gcBalanceRatio [nucleotideA, nucleotideA, nucleotideA, nucleotideA] = 0 := by
  have hcount : gcCount [nucleotideA, nucleotideA, nucleotideA, nucleotideA] = 0 := rfl
  simp [gcBalanceRatio_def, hcount]

/-- The homopolymer strand `[A, A, A, A]` fails $\alpha$-GC-balance at $\alpha = 0.05 = 1/20$. -/
lemma not_isGCBalanced_aaaa :
    ¬ IsGCBalanced (1 / 20) [nucleotideA, nucleotideA, nucleotideA, nucleotideA] := by
  rw [isGCBalanced_def, gcBalanceRatio_aaaa]
  intro h
  linarith [h.1]

/-! ## Section II: Maximum Run-Length (Definition 2) -/

/-- Definition 2 (`main.tex:622–624`): the maximum contiguous run length of identical nucleotides in
a DNA strand `v`. -/
@[expose] def maxRunLength (v : List Nucleotide) : ℕ :=
  (Finset.univ : Finset Nucleotide).sup (fun a ↦ List.longestRun a v)

lemma maxRunLength_def (v : List Nucleotide) :
    maxRunLength v = (Finset.univ : Finset Nucleotide).sup (fun a ↦ List.longestRun a v) := rfl

@[simp, grind =] lemma maxRunLength_nil : maxRunLength [] = 0 := by
  simp [maxRunLength]

/-- For every nucleotide `a`, `List.longestRun a v` is bounded by `maxRunLength v`. -/
lemma longestRun_le_maxRunLength (a : Nucleotide) (v : List Nucleotide) :
    List.longestRun a v ≤ maxRunLength v :=
  Finset.le_sup (f := fun a ↦ List.longestRun a v) (Finset.mem_univ a)

/-- The maximum run length of a DNA strand never exceeds its length. -/
lemma maxRunLength_le_length (v : List Nucleotide) : maxRunLength v ≤ v.length := by
  unfold maxRunLength
  exact Finset.sup_le fun a _ ↦ List.longestRun_le_length a v

/-- `maxRunLength v ≤ m` holds if and only if every nucleotide has longest run at most `m`. -/
lemma maxRunLength_le_iff (v : List Nucleotide) (m : ℕ) :
    maxRunLength v ≤ m ↔ ∀ a : Nucleotide, List.longestRun a v ≤ m := by
  unfold maxRunLength
  simp

/-- Definition 2 (`main.tex:622–624`): predicate asserting that a DNA strand `v` satisfies maximum
run-length limit `m`. -/
@[expose] def SatisfiesMaxRunLength (m : ℕ) (v : List Nucleotide) : Prop :=
  maxRunLength v ≤ m

lemma satisfiesMaxRunLength_def (m : ℕ) (v : List Nucleotide) :
    SatisfiesMaxRunLength m v ↔ maxRunLength v ≤ m := Iff.rfl

/-- Decidability of `SatisfiesMaxRunLength`. -/
instance instDecidableSatisfiesMaxRunLength (m : ℕ) (v : List Nucleotide) :
    Decidable (SatisfiesMaxRunLength m v) :=
  inferInstanceAs (Decidable (maxRunLength v ≤ m))

@[simp] lemma satisfiesMaxRunLength_nil (m : ℕ) : SatisfiesMaxRunLength m [] := by
  simp [SatisfiesMaxRunLength]

/-- `SatisfiesMaxRunLength m v` is equivalent to `List.HasMaxRun a m v` for every nucleotide `a`. -/
lemma satisfiesMaxRunLength_iff_forall_hasMaxRun (m : ℕ) (v : List Nucleotide) :
    SatisfiesMaxRunLength m v ↔ ∀ a : Nucleotide, List.HasMaxRun a m v := by
  rw [satisfiesMaxRunLength_def, maxRunLength_le_iff]
  rfl

/-- Monotonicity of `SatisfiesMaxRunLength` in the run-length bound `m`. -/
lemma SatisfiesMaxRunLength.mono {m₁ m₂ : ℕ} {v : List Nucleotide} (hm : m₁ ≤ m₂)
    (h : SatisfiesMaxRunLength m₁ v) : SatisfiesMaxRunLength m₂ v :=
  le_trans h hm

/-- Every DNA strand of length at most `m` satisfies maximum run-length limit `m`. -/
lemma satisfiesMaxRunLength_of_length_le {m : ℕ} {v : List Nucleotide} (h : v.length ≤ m) :
    SatisfiesMaxRunLength m v :=
  le_trans (maxRunLength_le_length v) h

/-- Exact formula for `List.leadingRun` on a concatenation `u ++ v`. -/
lemma leadingRun_append {α : Type*} [DecidableEq α] (a : α) (u v : List α) :
    List.leadingRun a (u ++ v) =
      if List.leadingRun a u = u.length then u.length + List.leadingRun a v
      else List.leadingRun a u := by
  induction u with
  | nil => simp
  | cons b u ih =>
    by_cases hba : b = a
    · subst hba
      simp only [List.cons_append, List.leadingRun_cons, ↓reduceIte, List.length_cons, ih]
      split_ifs with h₁ h₂ <;> omega
    · simp [hba]

/-- Subadditivity of `List.leadingRun` under list concatenation. -/
lemma leadingRun_append_le {α : Type*} [DecidableEq α] (a : α) (u v : List α) :
    List.leadingRun a (u ++ v) ≤ List.leadingRun a u + List.leadingRun a v := by
  rw [leadingRun_append]
  split_ifs with h
  · rw [h]
  · exact Nat.le_add_right _ _

/-- Upper bound for `List.longestRun` on a concatenation `u ++ v`. -/
lemma longestRun_append_le {α : Type*} [DecidableEq α] (a : α) (u v : List α) :
    List.longestRun a (u ++ v) ≤
      max (List.longestRun a u + List.leadingRun a v) (List.longestRun a v) := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [List.cons_append, List.longestRun_cons]
    have h₁ : List.leadingRun a (b :: (u ++ v)) ≤
        List.longestRun a (b :: u) + List.leadingRun a v := by
      calc List.leadingRun a ((b :: u) ++ v)
        _ ≤ List.leadingRun a (b :: u) + List.leadingRun a v := leadingRun_append_le a (b :: u) v
        _ ≤ List.longestRun a (b :: u) + List.leadingRun a v :=
          Nat.add_le_add_right (List.leadingRun_le_longestRun a (b :: u)) _
    have h₂ : List.longestRun a (u ++ v) ≤
        max (List.longestRun a (b :: u) + List.leadingRun a v) (List.longestRun a v) := by
      refine le_trans ih (max_le_max ?_ (le_refl _))
      exact Nat.add_le_add_right (le_max_right _ _) _
    exact max_le (le_trans h₁ (le_max_left _ _)) h₂

/-- Index characterization of `k ≤ List.leadingRun a w`: the first `k` entries of `w` exist and
are all equal to `a`. -/
lemma le_leadingRun_iff_forall_getElem {α : Type*} [DecidableEq α] (a : α) (w : List α) (k : ℕ) :
    k ≤ List.leadingRun a w ↔
      ∃ h : k ≤ w.length, ∀ r (hr : r < k), w[r]'(Nat.lt_of_lt_of_le hr h) = a := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil => simp
    | cons b w =>
      constructor
      · intro h
        rw [List.leadingRun_cons] at h
        split_ifs at h with hba
        · subst hba
          obtain ⟨hlen, hget⟩ := (ih w).mp (Nat.le_of_succ_le_succ h)
          refine ⟨Nat.succ_le_succ hlen, fun r hr ↦ ?_⟩
          cases r with
          | zero => rfl
          | succ r => exact hget r (Nat.lt_of_succ_lt_succ hr)
        · omega
      · rintro ⟨hlen, hget⟩
        have hb : b = a := hget 0 (Nat.zero_lt_succ k)
        subst hb
        rw [List.leadingRun_cons_self]
        refine Nat.succ_le_succ ((ih w).mpr ⟨Nat.le_of_succ_le_succ hlen, fun r hr ↦ ?_⟩)
        exact hget (r + 1) (Nat.succ_lt_succ hr)

/-- The leading `a`-run of any suffix `v.drop j` is bounded by `List.longestRun a v`. -/
lemma leadingRun_drop_le_longestRun {α : Type*} [DecidableEq α] (a : α) (v : List α) (j : ℕ) :
    List.leadingRun a (v.drop j) ≤ List.longestRun a v := by
  induction v generalizing j with
  | nil => simp
  | cons b v ih =>
    cases j with
    | zero => exact List.leadingRun_le_longestRun a (b :: v)
    | succ j =>
      simp only [List.drop_succ_cons, List.longestRun_cons]
      exact le_trans (ih j) (le_max_right _ _)

/-- `List.longestRun a v ≤ m` holds if and only if every suffix `v.drop j` has leading `a`-run
at most `m`. -/
lemma longestRun_le_iff_forall_leadingRun_drop {α : Type*} [DecidableEq α] (a : α) (v : List α)
    (m : ℕ) :
    List.longestRun a v ≤ m ↔ ∀ j : ℕ, List.leadingRun a (v.drop j) ≤ m := by
  constructor
  · intro h j
    exact le_trans (leadingRun_drop_le_longestRun a v j) h
  · induction v with
    | nil => simp
    | cons b v ih =>
      intro h
      rw [List.longestRun_cons]
      exact max_le (h 0) (ih fun j ↦ h (j + 1))

/-- Subword/index characterization of `List.longestRun a v ≤ m`: no window of `m + 1` consecutive
positions in `v` consists entirely of `a`. -/
theorem longestRun_le_iff_forall_getElem {α : Type*} [DecidableEq α] (a : α) (v : List α)
    (m : ℕ) :
    List.longestRun a v ≤ m ↔
      ∀ j (hj : j + m < v.length),
        ∃ k, ∃ hk : k ≤ m, v[j + k]'(Nat.lt_of_le_of_lt (Nat.add_le_add_left hk j) hj) ≠ a := by
  rw [longestRun_le_iff_forall_leadingRun_drop]
  constructor
  · intro h j hj
    have hnot : ¬ (m + 1 ≤ List.leadingRun a (v.drop j)) := by
      have := h j
      omega
    rw [le_leadingRun_iff_forall_getElem] at hnot
    push Not at hnot
    have hlen : m + 1 ≤ (v.drop j).length := by
      simp only [List.length_drop]
      omega
    obtain ⟨k, hk, hne⟩ := hnot hlen
    refine ⟨k, Nat.le_of_lt_succ hk, ?_⟩
    simpa [List.getElem_drop] using hne
  · intro h j
    by_contra hnot
    have hle : m + 1 ≤ List.leadingRun a (v.drop j) := by omega
    obtain ⟨hlen, hget⟩ := (le_leadingRun_iff_forall_getElem a (v.drop j) (m + 1)).mp hle
    have hj : j + m < v.length := by
      simp only [List.length_drop] at hlen
      omega
    obtain ⟨k, hk, hne⟩ := h j hj
    have hgetk := hget k (Nat.lt_succ_of_le hk)
    rw [List.getElem_drop] at hgetk
    exact hne hgetk

/-- Subword/index characterization of `SatisfiesMaxRunLength m v`: no window of `m + 1`
consecutive positions in `v` consists of identical nucleotides. -/
theorem satisfiesMaxRunLength_iff_forall_getElem (m : ℕ) (v : List Nucleotide) :
    SatisfiesMaxRunLength m v ↔
      ∀ j (hj : j + m < v.length),
        ∃ k, ∃ hk : k ≤ m,
          v[j + k]'(Nat.lt_of_le_of_lt (Nat.add_le_add_left hk j) hj) ≠
            v[j]'(Nat.lt_of_le_of_lt (Nat.le_add_right j m) hj) := by
  rw [satisfiesMaxRunLength_def, maxRunLength_le_iff]
  constructor
  · intro h j hj
    let a := v[j]'(Nat.lt_of_le_of_lt (Nat.le_add_right j m) hj)
    exact (longestRun_le_iff_forall_getElem a v m).mp (h a) j hj
  · intro h a
    rw [longestRun_le_iff_forall_getElem]
    intro j hj
    by_cases hja : v[j]'(Nat.lt_of_le_of_lt (Nat.le_add_right j m) hj) = a
    · obtain ⟨k, hk, hne⟩ := h j hj
      exact ⟨k, hk, hja ▸ hne⟩
    · exact ⟨0, Nat.zero_le m, by simpa using hja⟩

/-! ## Section III-B.1: Constrained Block Set $\mathbf{X}_i$, Lemma 1, and Theorem 1 -/

/-- Lemma 1 (`main.tex:679–687`): the constrained block set
$\mathbf{X}_i = \{\mathbf{x} \in \{0, 1, 2, 3\}^m \mid x_i \neq x_{i+1}\}$, indexed using 0-based
position `i` with `i + 1 < m` (corresponding to 1-based index $1 \le i \le m - 1$). -/
@[expose] def runLengthBlockSet (m i : ℕ) : Finset (Fin m → Nucleotide) :=
  Finset.univ.filter fun x ↦ ∃ h : i + 1 < m, x ⟨i, Nat.lt_of_succ_lt h⟩ ≠ x ⟨i + 1, h⟩

lemma runLengthBlockSet_def (m i : ℕ) :
    runLengthBlockSet m i =
      Finset.univ.filter fun x ↦ ∃ h : i + 1 < m, x ⟨i, Nat.lt_of_succ_lt h⟩ ≠ x ⟨i + 1, h⟩ :=
  rfl

@[simp, grind =] lemma mem_runLengthBlockSet_iff {m i : ℕ} {x : Fin m → Nucleotide} :
    x ∈ runLengthBlockSet m i ↔
      ∃ h : i + 1 < m, x ⟨i, Nat.lt_of_succ_lt h⟩ ≠ x ⟨i + 1, h⟩ := by
  simp [runLengthBlockSet]

/-- When `hi : i + 1 < m`, membership in `runLengthBlockSet m i` simplifies to
`x ⟨i, _⟩ ≠ x ⟨i + 1, hi⟩`. -/
lemma mem_runLengthBlockSet_of_lt {m i : ℕ} (hi : i + 1 < m) {x : Fin m → Nucleotide} :
    x ∈ runLengthBlockSet m i ↔ x ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ x ⟨i + 1, hi⟩ := by
  simp [hi]

/-- Concrete witnesses for $m = 3$ and 0-indexed transition position $i = 1$:
`(0, 0, 1)`, `(0, 0, 2)`, `(3, 3, 1)`, and `(3, 3, 2)` belong to `runLengthBlockSet 3 1`. -/
lemma lemma1_example_mem_runLengthBlockSet :
    (![0, 0, 1] : Fin 3 → Nucleotide) ∈ runLengthBlockSet 3 1 ∧
      (![0, 0, 2] : Fin 3 → Nucleotide) ∈ runLengthBlockSet 3 1 ∧
      (![3, 3, 1] : Fin 3 → Nucleotide) ∈ runLengthBlockSet 3 1 ∧
      (![3, 3, 2] : Fin 3 → Nucleotide) ∈ runLengthBlockSet 3 1 := by
  decide

/-- Concatenation of a list of length-$m$ nucleotide blocks into a single DNA strand. -/
@[expose] def concatBlocks {m : ℕ} (xs : List (Fin m → Nucleotide)) : List Nucleotide :=
  (xs.map List.ofFn).flatten

lemma concatBlocks_def {m : ℕ} (xs : List (Fin m → Nucleotide)) :
    concatBlocks xs = (xs.map List.ofFn).flatten := rfl

@[simp, grind =] lemma concatBlocks_nil {m : ℕ} :
    concatBlocks ([] : List (Fin m → Nucleotide)) = [] := rfl

@[simp, grind =] lemma concatBlocks_cons {m : ℕ} (x : Fin m → Nucleotide)
    (xs : List (Fin m → Nucleotide)) :
    concatBlocks (x :: xs) = List.ofFn x ++ concatBlocks xs := rfl

lemma concatBlocks_singleton {m : ℕ} (x : Fin m → Nucleotide) :
    concatBlocks [x] = List.ofFn x := by
  simp [concatBlocks]

@[simp, grind =] lemma concatBlocks_append {m : ℕ} (xs ys : List (Fin m → Nucleotide)) :
    concatBlocks (xs ++ ys) = concatBlocks xs ++ concatBlocks ys := by
  simp [concatBlocks, List.flatten_append]

@[simp, grind =] lemma length_concatBlocks {m : ℕ} (xs : List (Fin m → Nucleotide)) :
    (concatBlocks xs).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [concatBlocks_cons, List.length_append, List.length_ofFn, ih, List.length_cons]
    ring

/-- Indexing into `concatBlocks xs` at block `q < xs.length` and intra-block offset `r < m`. -/
lemma getElem_concatBlocks {m : ℕ} (xs : List (Fin m → Nucleotide)) {q r : ℕ}
    (hq : q < xs.length) (hr : r < m) (hidx : q * m + r < (concatBlocks xs).length) :
    (concatBlocks xs)[q * m + r]'hidx = (xs[q]'hq) ⟨r, hr⟩ := by
  induction xs generalizing q with
  | nil => simp at hq
  | cons x xs ih =>
    cases q with
    | zero =>
      simp only [concatBlocks_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa using hr)]
      simp
    | succ q =>
      have hq' : q < xs.length := Nat.lt_of_succ_lt_succ hq
      have hlen_x : (List.ofFn x).length = m := List.length_ofFn
      have hle : (List.ofFn x).length ≤ (q + 1) * m + r := by
        rw [hlen_x]
        have : 1 * m ≤ (q + 1) * m := Nat.mul_le_mul_right m (Nat.succ_le_succ (Nat.zero_le q))
        omega
      have hsub : (q + 1) * m + r - m = q * m + r := by
        rw [Nat.succ_mul]
        omega
      have hidx' : q * m + r < (concatBlocks xs).length := by
        rw [length_concatBlocks]
        have : (q + 1) * m ≤ xs.length * m := Nat.mul_le_mul_right m hq'
        omega
      simp only [concatBlocks_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right hle]
      simpa [hsub] using ih hq' hidx'

/-- Lemma 1 (`main.tex:679–699`): if every block in `xs` belongs to `runLengthBlockSet m i`, then
`concatBlocks xs` satisfies maximum run-length limit `m`. -/
theorem satisfiesMaxRunLength_concatBlocks_of_mem_runLengthBlockSet {m i : ℕ}
    {xs : List (Fin m → Nucleotide)}
    (hxs : ∀ x ∈ xs, x ∈ runLengthBlockSet m i) :
    SatisfiesMaxRunLength m (concatBlocks xs) := by
  rw [satisfiesMaxRunLength_iff_forall_getElem]
  intro j hj
  have hxs_ne : xs ≠ [] := by
    rintro rfl
    simp at hj
  have hx0 : xs[0]'(List.length_pos_iff.mpr hxs_ne) ∈ runLengthBlockSet m i :=
    hxs _ (List.getElem_mem _)
  obtain ⟨hi, _⟩ := mem_runLengthBlockSet_iff.mp hx0
  have hm_pos : 0 < m := by omega
  have hmod : j % m < m := Nat.mod_lt j hm_pos
  have hdiv : m * (j / m) + j % m = j := Nat.div_add_mod j m
  let d : ℕ := if j % m ≤ i then i - j % m else m + i - j % m
  let q : ℕ := if j % m ≤ i then j / m else j / m + 1
  have hd_lt : d < m := by
    dsimp [d]
    split_ifs <;> omega
  have hjd : j + d = q * m + i := by
    dsimp [d, q]
    split_ifs with hle
    · have : (j / m) * m = m * (j / m) := Nat.mul_comm _ _
      omega
    · have : (j / m + 1) * m = m * (j / m) + m := by ring
      omega
  have hjd1 : j + (d + 1) = q * m + (i + 1) := by omega
  have hq : q < xs.length := by
    by_contra hnot
    have hle : xs.length ≤ q := Nat.le_of_not_lt hnot
    have hmul : xs.length * m ≤ q * m := Nat.mul_le_mul_right m hle
    rw [length_concatBlocks] at hj
    omega
  have hidx_d : q * m + i < (concatBlocks xs).length := by omega
  have hidx_d1 : q * m + (i + 1) < (concatBlocks xs).length := by omega
  have hxq : xs[q]'hq ∈ runLengthBlockSet m i := hxs _ (List.getElem_mem _)
  have hne_block : (xs[q]'hq) ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ (xs[q]'hq) ⟨i + 1, hi⟩ :=
    (mem_runLengthBlockSet_of_lt hi).mp hxq
  have hget_d :
      (concatBlocks xs)[j + d]'(by omega) = (xs[q]'hq) ⟨i, Nat.lt_of_succ_lt hi⟩ := by
    have hEq := getElem_concatBlocks xs hq (Nat.lt_of_succ_lt hi) hidx_d
    simpa [hjd] using hEq
  have hget_d1 :
      (concatBlocks xs)[j + (d + 1)]'(by omega) = (xs[q]'hq) ⟨i + 1, hi⟩ := by
    have hEq := getElem_concatBlocks xs hq hi hidx_d1
    simpa [hjd1] using hEq
  have hne_concat :
      (concatBlocks xs)[j + d]'(by omega) ≠ (concatBlocks xs)[j + (d + 1)]'(by omega) := by
    rw [hget_d, hget_d1]
    exact hne_block
  by_cases hjeq :
      (concatBlocks xs)[j + d]'(by omega) =
        (concatBlocks xs)[j]'(Nat.lt_of_le_of_lt (Nat.le_add_right j m) hj)
  · refine ⟨d + 1, by omega, ?_⟩
    intro hjeq1
    exact hne_concat (hjeq.trans hjeq1.symm)
  · exact ⟨d, by omega, hjeq⟩

/-- Every single block `x ∈ runLengthBlockSet m i` has maximum run-length at most `m - 1`. -/
lemma satisfiesMaxRunLength_sub_one_of_mem_runLengthBlockSet {m i : ℕ} {x : Fin m → Nucleotide}
    (hx : x ∈ runLengthBlockSet m i) :
    SatisfiesMaxRunLength (m - 1) (List.ofFn x) := by
  obtain ⟨hi, hne⟩ := mem_runLengthBlockSet_iff.mp hx
  rw [satisfiesMaxRunLength_iff_forall_getElem]
  intro j hj
  rw [List.length_ofFn] at hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hget_i : (List.ofFn x)[0 + i]'(by simp; omega) = x ⟨i, Nat.lt_of_succ_lt hi⟩ := by simp
  have hget_i1 : (List.ofFn x)[0 + (i + 1)]'(by simp; omega) = x ⟨i + 1, hi⟩ := by simp
  by_cases h0 : (List.ofFn x)[0 + i]'(by simp; omega) = (List.ofFn x)[0]'(by simp; omega)
  · refine ⟨i + 1, by omega, ?_⟩
    intro h1
    apply hne
    rw [← hget_i, ← hget_i1, h0, h1]
  · exact ⟨i, by omega, h0⟩

/-- Every single block `x ∈ runLengthBlockSet m i` satisfies maximum run-length limit `m`. -/
lemma satisfiesMaxRunLength_of_mem_runLengthBlockSet {m i : ℕ} {x : Fin m → Nucleotide}
    (hx : x ∈ runLengthBlockSet m i) :
    SatisfiesMaxRunLength m (List.ofFn x) :=
  (satisfiesMaxRunLength_sub_one_of_mem_runLengthBlockSet hx).mono (Nat.sub_le m 1)

/-- Appending any two vectors `u, v ∈ runLengthBlockSet m i` produces a DNA strand with maximum
run-length at most `m`. -/
theorem satisfiesMaxRunLength_append_of_mem_runLengthBlockSet {m i : ℕ}
    {u v : Fin m → Nucleotide} (hu : u ∈ runLengthBlockSet m i)
    (hv : v ∈ runLengthBlockSet m i) :
    SatisfiesMaxRunLength m (List.ofFn u ++ List.ofFn v) := by
  have hconcat : List.ofFn u ++ List.ofFn v = concatBlocks [u, v] := by simp [concatBlocks]
  rw [hconcat]
  refine satisfiesMaxRunLength_concatBlocks_of_mem_runLengthBlockSet (i := i) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact hu
  · exact hv

/-- Lemma 1, Case (i) (`main.tex:694`): when `u, v ∈ runLengthBlockSet m i` satisfy
`u ⟨i + 1, hi⟩ ≠ v ⟨i, _⟩`, appending `u` and `v` has maximum run-length at most `m - 1`. -/
theorem satisfiesMaxRunLength_sub_one_append_of_ne {m i : ℕ} (hi : i + 1 < m)
    {u v : Fin m → Nucleotide} (hu : u ∈ runLengthBlockSet m i)
    (hv : v ∈ runLengthBlockSet m i)
    (huv : u ⟨i + 1, hi⟩ ≠ v ⟨i, Nat.lt_of_succ_lt hi⟩) :
    SatisfiesMaxRunLength (m - 1) (List.ofFn u ++ List.ofFn v) := by
  have hu_ne : u ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ u ⟨i + 1, hi⟩ := (mem_runLengthBlockSet_of_lt hi).mp hu
  have hv_ne : v ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ v ⟨i + 1, hi⟩ := (mem_runLengthBlockSet_of_lt hi).mp hv
  rw [satisfiesMaxRunLength_iff_forall_getElem]
  intro j hj
  rw [List.length_append, List.length_ofFn, List.length_ofFn] at hj
  have hget_left : ∀ r (hr : r < m),
      (List.ofFn u ++ List.ofFn v)[r]'(by simp; omega) = u ⟨r, hr⟩ := by
    intro r hr
    rw [List.getElem_append_left (by simp [hr])]
    simp
  have hget_right : ∀ r (hr : r < m),
      (List.ofFn u ++ List.ofFn v)[m + r]'(by simp; omega) = v ⟨r, hr⟩ := by
    intro r hr
    rw [List.getElem_append_right (by simp)]
    simp
  by_cases hlt : j ≤ i
  · by_cases hEq :
        (List.ofFn u ++ List.ofFn v)[i]'(by simp; omega) =
          (List.ofFn u ++ List.ofFn v)[j]'(by simp; omega)
    · refine ⟨i + 1 - j, by omega, ?_⟩
      intro hEq1
      apply hu_ne
      have hi_eq : j + (i + 1 - j) = i + 1 := by omega
      have h1 : (List.ofFn u ++ List.ofFn v)[i + 1]'(by simp; omega) =
          (List.ofFn u ++ List.ofFn v)[j]'(by simp; omega) := by simpa [hi_eq] using hEq1
      rw [← hget_left i (Nat.lt_of_succ_lt hi), ← hget_left (i + 1) hi, hEq, h1]
    · refine ⟨i - j, by omega, ?_⟩
      have hi_eq : j + (i - j) = i := by omega
      simpa [hi_eq] using hEq
  · by_cases hEq_j : j = i + 1
    · subst hEq_j
      refine ⟨m - 1, le_refl _, ?_⟩
      have hidx : i + 1 + (m - 1) = m + i := by omega
      intro hcontra
      apply huv
      have h1 : (List.ofFn u ++ List.ofFn v)[m + i]'(by simp; omega) =
          (List.ofFn u ++ List.ofFn v)[i + 1]'(by simp; omega) := by simpa [hidx] using hcontra
      rw [hget_right i (Nat.lt_of_succ_lt hi), hget_left (i + 1) hi] at h1
      exact h1.symm
    · have hj_ge : i + 2 ≤ j := by omega
      have hmi : m + i < j + (m - 1) := by omega
      by_cases hEq :
          (List.ofFn u ++ List.ofFn v)[m + i]'(by simp; omega) =
            (List.ofFn u ++ List.ofFn v)[j]'(by simp; omega)
      · refine ⟨m + i + 1 - j, by omega, ?_⟩
        intro hEq1
        apply hv_ne
        have hi_eq : j + (m + i + 1 - j) = m + (i + 1) := by omega
        have h1 : (List.ofFn u ++ List.ofFn v)[m + (i + 1)]'(by simp; omega) =
            (List.ofFn u ++ List.ofFn v)[j]'(by simp; omega) := by simpa [hi_eq] using hEq1
        rw [← hget_right i (Nat.lt_of_succ_lt hi), ← hget_right (i + 1) hi, hEq, h1]
      · refine ⟨m + i - j, by omega, ?_⟩
        have hi_eq : j + (m + i - j) = m + i := by omega
        simpa [hi_eq] using hEq

/-- Lemma 1, Case (ii) attainment (`main.tex:695`): for every `i + 1 < m`, there exist
`u, v ∈ runLengthBlockSet m i` with `u ⟨i + 1, hi⟩ = v ⟨i, _⟩` whose concatenation attains exact
maximum run-length `m`. -/
theorem exists_maxRunLength_append_eq_of_mem_runLengthBlockSet {m i : ℕ} (hi : i + 1 < m) :
    ∃ u ∈ runLengthBlockSet m i, ∃ v ∈ runLengthBlockSet m i,
      u ⟨i + 1, hi⟩ = v ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
        maxRunLength (List.ofFn u ++ List.ofFn v) = m := by
  let u : Fin m → Nucleotide := fun j ↦ if j.val ≤ i then nucleotideA else nucleotideC
  let v : Fin m → Nucleotide := fun j ↦ if j.val ≤ i then nucleotideC else nucleotideA
  have hu : u ∈ runLengthBlockSet m i := by
    rw [mem_runLengthBlockSet_of_lt hi]
    have hnot : ¬ (i + 1 ≤ i) := by omega
    simp [u, hnot]
  have hv : v ∈ runLengthBlockSet m i := by
    rw [mem_runLengthBlockSet_of_lt hi]
    have hnot : ¬ (i + 1 ≤ i) := by omega
    simp [v, hnot, Ne.symm nucleotideA_ne_nucleotideC]
  have huv : u ⟨i + 1, hi⟩ = v ⟨i, Nat.lt_of_succ_lt hi⟩ := by
    have hnot : ¬ (i + 1 ≤ i) := by omega
    simp [u, v, hnot]
  refine ⟨u, hu, v, hv, huv, le_antisymm
    (satisfiesMaxRunLength_append_of_mem_runLengthBlockSet hu hv) ?_⟩
  refine le_trans ?_ (longestRun_le_maxRunLength nucleotideC (List.ofFn u ++ List.ofFn v))
  refine le_trans ?_
    (leadingRun_drop_le_longestRun nucleotideC (List.ofFn u ++ List.ofFn v) (i + 1))
  rw [le_leadingRun_iff_forall_getElem]
  refine ⟨by simp; omega, fun r hr ↦ ?_⟩
  rw [List.getElem_drop]
  by_cases hlt : i + 1 + r < m
  · rw [List.getElem_append_left (by simp [hlt])]
    simp only [List.getElem_ofFn, u]
    have hnot : ¬ (i + 1 + r ≤ i) := by omega
    simp [hnot]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn, v]
    have hle : i + 1 + r - m ≤ i := by omega
    simp [hle]

/-- Auxiliary duplicating map `(Fin (m - 1) → Nucleotide) → (Fin m → Nucleotide)` repeating the
coordinate at position `i` into positions `i` and `i + 1`. -/
private def duplicateCoordAt (m i : ℕ) (hi : i + 1 < m) (y : Fin (m - 1) → Nucleotide) :
    Fin m → Nucleotide :=
  fun j ↦ if h : j.val ≤ i then y ⟨j.val, by omega⟩ else y ⟨j.val - 1, by omega⟩

/-- Auxiliary projection `(Fin m → Nucleotide) → (Fin (m - 1) → Nucleotide)` dropping position
`i + 1`. -/
private def dropSuccCoordAt (m i : ℕ) (hi : i + 1 < m) (x : Fin m → Nucleotide) :
    Fin (m - 1) → Nucleotide :=
  fun j ↦ if h : j.val ≤ i then x ⟨j.val, by omega⟩ else x ⟨j.val + 1, by omega⟩

private lemma dropSuccCoordAt_duplicateCoordAt {m i : ℕ} (hi : i + 1 < m)
    (y : Fin (m - 1) → Nucleotide) :
    dropSuccCoordAt m i hi (duplicateCoordAt m i hi y) = y := by
  ext ⟨j, hj⟩
  dsimp [dropSuccCoordAt, duplicateCoordAt]
  by_cases h : j ≤ i
  · simp [h]
  · have h1 : ¬ (j + 1 ≤ i) := by omega
    simp [h, h1]

private lemma duplicateCoordAt_injective {m i : ℕ} (hi : i + 1 < m) :
    Function.Injective (duplicateCoordAt m i hi) :=
  Function.LeftInverse.injective (dropSuccCoordAt_duplicateCoordAt hi)

private lemma duplicateCoordAt_eq_at_succ {m i : ℕ} (hi : i + 1 < m)
    (y : Fin (m - 1) → Nucleotide) :
    duplicateCoordAt m i hi y ⟨i, Nat.lt_of_succ_lt hi⟩ =
      duplicateCoordAt m i hi y ⟨i + 1, hi⟩ := by
  dsimp [duplicateCoordAt]
  have h1 : ¬ (i + 1 ≤ i) := by omega
  simp [h1]

private lemma duplicateCoordAt_dropSuccCoordAt_of_eq {m i : ℕ} (hi : i + 1 < m)
    {x : Fin m → Nucleotide} (hx : x ⟨i, Nat.lt_of_succ_lt hi⟩ = x ⟨i + 1, hi⟩) :
    duplicateCoordAt m i hi (dropSuccCoordAt m i hi x) = x := by
  ext ⟨j, hj⟩
  dsimp [duplicateCoordAt, dropSuccCoordAt]
  by_cases h1 : j ≤ i
  · simp [h1]
  · by_cases h2 : j - 1 ≤ i
    · have hji : j = i + 1 := by omega
      subst hji
      simp [h1, ← hx]
    · have hsub : j - 1 + 1 = j := by omega
      simp [h1, h2, hsub]

/-- Theorem 1 (`main.tex:702–710`): for every `i` with `i + 1 < m`, the constrained block set
$\mathbf{X}_i$ has exact cardinality $|\mathbf{X}_i| = 3 \cdot 4^{m-1}$. -/
theorem card_runLengthBlockSet {m i : ℕ} (hi : i + 1 < m) :
    (runLengthBlockSet m i).card = 3 * 4 ^ (m - 1) := by
  let p : (Fin m → Nucleotide) → Prop :=
    fun x ↦ x ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ x ⟨i + 1, hi⟩
  have hfilter : runLengthBlockSet m i = Finset.univ.filter p := by
    ext x
    simp [p, mem_runLengthBlockSet_of_lt hi]
  have hcompl :
      Finset.univ.filter (fun x : Fin m → Nucleotide ↦ ¬ p x) =
        Finset.univ.image (duplicateCoordAt m i hi) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, p, not_ne_iff]
    constructor
    · intro hx
      exact ⟨dropSuccCoordAt m i hi x, duplicateCoordAt_dropSuccCoordAt_of_eq hi hx⟩
    · rintro ⟨y, rfl⟩
      exact duplicateCoordAt_eq_at_succ hi y
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  rw [← hfilter, hcompl,
    Finset.card_image_of_injective _ (duplicateCoordAt_injective hi)] at hsum
  have hcard_m : (Finset.univ : Finset (Fin m → Nucleotide)).card = 4 ^ m := by
    simp
  have hcard_m1 : (Finset.univ : Finset (Fin (m - 1) → Nucleotide)).card = 4 ^ (m - 1) := by
    simp
  rw [hcard_m, hcard_m1] at hsum
  have hpow : 4 ^ m = 3 * 4 ^ (m - 1) + 4 ^ (m - 1) := by
    have hm : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm, pow_succ]
    ring
  omega

/-- Theorem 1 (`main.tex:702–710`): for every block length $m \ge 2$, there exists a subset
$S \subseteq \{0, 1, 2, 3\}^m$ of size at least $3 \cdot 4^{m-1}$ such that any DNA strand formed by
concatenating vectors from $S$ has maximum run-length at most $m$. -/
theorem exists_block_set_card_ge_three_mul_four_pow_satisfiesMaxRunLength {m : ℕ} (hm : 2 ≤ m) :
    ∃ S : Finset (Fin m → Nucleotide),
      3 * 4 ^ (m - 1) ≤ S.card ∧
        ∀ xs : List (Fin m → Nucleotide), (∀ x ∈ xs, x ∈ S) →
          SatisfiesMaxRunLength m (concatBlocks xs) := by
  have hi : 0 + 1 < m := by omega
  refine ⟨runLengthBlockSet m 0, ?_, ?_⟩
  · rw [card_runLengthBlockSet hi]
  · intro xs hxs
    exact satisfiesMaxRunLength_concatBlocks_of_mem_runLengthBlockSet hxs

/-- Sharpness of Theorem 1 (`main.tex:702–710`) at $m = 1$: no nonempty subset
$S \subseteq \{0, 1, 2, 3\}^1$ has the property that arbitrary concatenations of elements from $S$
satisfy maximum run-length $1$ (since repeating any element `x ∈ S` produces a homopolymer run of
length $2$). -/
theorem not_exists_nonempty_block_set_satisfiesMaxRunLength_one :
    ¬ ∃ S : Finset (Fin 1 → Nucleotide),
      S.Nonempty ∧
        ∀ xs : List (Fin 1 → Nucleotide), (∀ x ∈ xs, x ∈ S) →
          SatisfiesMaxRunLength 1 (concatBlocks xs) := by
  rintro ⟨S, ⟨x, hx⟩, hS⟩
  have hrun := hS [x, x] (by simp [hx])
  have hconcat : concatBlocks [x, x] = [x 0, x 0] := by simp [concatBlocks]
  rw [hconcat] at hrun
  have h2 : 2 ≤ maxRunLength [x 0, x 0] := by
    refine le_trans ?_ (longestRun_le_maxRunLength (x 0) [x 0, x 0])
    have hrep : [x 0, x 0] = List.replicate 2 (x 0) := rfl
    rw [hrep, List.longestRun_replicate]
  exact absurd (le_trans h2 hrun) (by decide)

end Papers.arxiv_2103_03540
