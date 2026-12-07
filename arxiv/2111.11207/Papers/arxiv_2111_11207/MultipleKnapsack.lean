module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria-Florina Balcan, Siddharth Prasad,
   Tuomas Sandholm, Ellen Vitercik, "Improved Sample Complexity Bounds for Branch-and-Cut",
   arXiv:2111.11207 (v2), https://arxiv.org/abs/2111.11207. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Between
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiple Knapsack Cover Cuts and Cut-Selection Scoring Rules

Formalization under standard Lean axioms of Balcan, Prasad, Sandholm, and Vitercik,
"Improved Sample Complexity Bounds for Branch-and-Cut" (`arXiv:2111.11207v2`), Sections 2.1 and
4.2.1:

## Main declarations

- **Multiple knapsack IP and cover cuts**: `MultipleKnapsack`, `IsFeasiblePacking`,
  `IsLPFeasiblePacking`, `packingValue`, `IsCover`, `IsMinimalCover`, `coverCut_valid`,
  `contiguousCover`, `extendedCover`, `contiguousCover_isMinimalCover`, `extendedCoverCut_valid`,
  `extendedCoverCut_dominates_coverCut`, `chvatalKnapsack`, `reverseChvatalKnapsack`,
  `exists_nontrivial_knapsack_cover_witness`.
- **Cutting-plane scoring rules and step-function structure**: `cutEfficacy`, `cutParallelism`,
  `cutDirectedCutoff`, `cutParallelism_nonneg`, `cutParallelism_le_one`, `cutEfficacy_smul`,
  `cutParallelism_smul`, `cutDirectedCutoff_smul`, `combinedCutScore`, `maxCombinedCutScore`,
  `maxCombinedCutScore_convexOn`, `cutWinnerRegion`, `cutWinnerRegion_convex`,
  `cutWinnerRegion_biUnion_eq`, `maxCombinedCutScore_eq_on_winnerRegion`, `selectBestCut`,
  `CutSearchTree`, `buildCutSearchTree`, `cutSearchTree_stepFunction_on_unitInterval`.

## Source correspondence

- `arxiv.tex`, Section 2.1 (lines 71–74): cutting-plane scoring
  rules (`cutEfficacy`, `cutParallelism`, `cutDirectedCutoff`).
- `arxiv.tex`, Section 4.2.1 and `cp/*.png` (lines 227–345):
  multiple knapsack IP, cover cuts, extended cover cuts, Chvátal and reverse Chvátal instances,
  scoring-rule combinations, and step-function tree-size structure.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2111_11207

/-! ### Part 2: Multiple Knapsack IP, Cover Cuts, and Extended Cover Cuts -/

section MultipleKnapsack

/-- An instance of the multiple knapsack problem with `n` items (ordered in nonincreasing weight
order $w_0 \ge w_1 \ge \dots \ge w_{n-1}$) and `m` knapsacks. -/
structure MultipleKnapsack (n m : ℕ) where
  /-- Item profits. -/
  p : Fin n → ℝ
  /-- Item weights in nonincreasing order. -/
  w : Fin n → ℝ
  /-- Knapsack capacities. -/
  W : Fin m → ℝ
  p_nonneg : ∀ i, 0 ≤ p i
  w_nonneg : ∀ i, 0 ≤ w i
  W_nonneg : ∀ k, 0 ≤ W k
  w_antitone : Antitone w

/-- Binary feasible packing `x k i ∈ {0, 1}` for a multiple knapsack instance `mk`. -/
def IsFeasiblePacking {n m : ℕ} (mk : MultipleKnapsack n m) (x : Fin m → Fin n → ℝ) : Prop :=
  (∀ k, ∑ i, mk.w i * x k i ≤ mk.W k) ∧
    (∀ i, ∑ k, x k i ≤ 1) ∧ (∀ k i, x k i = 0 ∨ x k i = 1)

lemma isFeasiblePacking_iff {n m : ℕ} (mk : MultipleKnapsack n m) (x : Fin m → Fin n → ℝ) :
    IsFeasiblePacking mk x ↔
      (∀ k, ∑ i, mk.w i * x k i ≤ mk.W k) ∧
        (∀ i, ∑ k, x k i ≤ 1) ∧ (∀ k i, x k i = 0 ∨ x k i = 1) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Linear programming relaxation feasibility `0 ≤ x k i ≤ 1` for a multiple knapsack instance. -/
def IsLPFeasiblePacking {n m : ℕ} (mk : MultipleKnapsack n m) (x : Fin m → Fin n → ℝ) : Prop :=
  (∀ k, ∑ i, mk.w i * x k i ≤ mk.W k) ∧
    (∀ i, ∑ k, x k i ≤ 1) ∧ (∀ k i, 0 ≤ x k i ∧ x k i ≤ 1)

lemma isLPFeasiblePacking_iff {n m : ℕ} (mk : MultipleKnapsack n m) (x : Fin m → Fin n → ℝ) :
    IsLPFeasiblePacking mk x ↔
      (∀ k, ∑ i, mk.w i * x k i ≤ mk.W k) ∧
        (∀ i, ∑ k, x k i ≤ 1) ∧ (∀ k i, 0 ≤ x k i ∧ x k i ≤ 1) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Total objective value $\sum_{i} \sum_{k} p_i x_{k, i}$ of a packing `x`. -/
def packingValue {n m : ℕ} (mk : MultipleKnapsack n m) (x : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ k, mk.p i * x k i

lemma packingValue_def {n m : ℕ} (mk : MultipleKnapsack n m) (x : Fin m → Fin n → ℝ) :
    packingValue mk x = ∑ i, ∑ k, mk.p i * x k i := by rw [packingValue]

lemma IsFeasiblePacking.lpFeasible {n m : ℕ} {mk : MultipleKnapsack n m}
    {x : Fin m → Fin n → ℝ} (hx : IsFeasiblePacking mk x) : IsLPFeasiblePacking mk x := by
  refine ⟨hx.1, hx.2.1, fun k i ↦ ?_⟩
  rcases hx.2.2 k i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num

lemma IsFeasiblePacking.nonneg {n m : ℕ} {mk : MultipleKnapsack n m}
    {x : Fin m → Fin n → ℝ} (hx : IsFeasiblePacking mk x) (k : Fin m) (i : Fin n) : 0 ≤ x k i :=
  (hx.lpFeasible.2.2 k i).1

/-- A subset `C` of items is a cover for knapsack `k` if its total weight exceeds `mk.W k`. -/
def IsCover {n m : ℕ} (mk : MultipleKnapsack n m) (k : Fin m) (C : Finset (Fin n)) : Prop :=
  mk.W k < ∑ i ∈ C, mk.w i

lemma isCover_iff {n m : ℕ} (mk : MultipleKnapsack n m) (k : Fin m) (C : Finset (Fin n)) :
    IsCover mk k C ↔ mk.W k < ∑ i ∈ C, mk.w i :=
  show IsCover mk k C ↔ mk.W k < ∑ i ∈ C, mk.w i from Iff.rfl

/-- A cover `C` for knapsack `k` is minimal if removing any element yields a non-cover. -/
def IsMinimalCover {n m : ℕ} (mk : MultipleKnapsack n m) (k : Fin m)
    (C : Finset (Fin n)) : Prop :=
  IsCover mk k C ∧ ∀ i ∈ C, ¬ IsCover mk k (C.erase i)

lemma isMinimalCover_iff {n m : ℕ} (mk : MultipleKnapsack n m) (k : Fin m)
    (C : Finset (Fin n)) :
    IsMinimalCover mk k C ↔ IsCover mk k C ∧ ∀ i ∈ C, ¬ IsCover mk k (C.erase i) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

lemma IsCover.nonempty {n m : ℕ} {mk : MultipleKnapsack n m} {k : Fin m}
    {C : Finset (Fin n)} (hC : IsCover mk k C) : C.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; rintro rfl
  have hW := mk.W_nonneg k; simp [IsCover] at hC; linarith

/-- Validity of cover cuts: for any cover `C` of knapsack `k` and any binary feasible packing `x`,
$\sum_{i \in C} x_{k, i} \le |C| - 1$. -/
theorem coverCut_valid {n m : ℕ} (mk : MultipleKnapsack n m) (k : Fin m)
    (C : Finset (Fin n)) (hC : IsCover mk k C) (x : Fin m → Fin n → ℝ)
    (hx : IsFeasiblePacking mk x) : ∑ i ∈ C, x k i ≤ (C.card : ℝ) - 1 := by
  by_cases hall : ∀ i ∈ C, x k i = 1
  · exfalso
    have hsum_w : ∑ i ∈ C, mk.w i = ∑ i ∈ C, mk.w i * x k i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hall i hi, mul_one]
    have hle_univ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      fun i _ _ ↦ mul_nonneg (mk.w_nonneg i) (hx.nonneg k i)
    have hcap := hx.1 k; have hcov : mk.W k < ∑ i ∈ C, mk.w i := hC; linarith
  · push Not at hall
    obtain ⟨i₀, hi₀, hne1⟩ := hall
    have hzero : x k i₀ = 0 := (hx.2.2 k i₀).resolve_right hne1
    have hsplit := Finset.add_sum_erase C (fun i ↦ x k i) hi₀
    have hle_one : ∑ i ∈ C.erase i₀, x k i ≤ ∑ _i ∈ C.erase i₀, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (hx.lpFeasible.2.2 k i).2
    have hcard_erase : ((C.erase i₀).card : ℝ) = (C.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi₀]; push_cast [hC.nonempty.card_pos]; rfl
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase] at hle_one; linarith

/-- Contiguous item interval $\{t \in \mathrm{Fin}\,n : i \le t \le j\}$. -/
def contiguousCover {n : ℕ} (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun t ↦ i ≤ t ∧ t ≤ j

/-- Extended cover prefix $\{t \in \mathrm{Fin}\,n : t \le j\}$. -/
def extendedCover {n : ℕ} (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun t ↦ t ≤ j

lemma mem_contiguousCover {n : ℕ} (i j t : Fin n) :
    t ∈ contiguousCover i j ↔ i ≤ t ∧ t ≤ j := by simp [contiguousCover]

@[simp]
lemma mem_extendedCover {n : ℕ} (j t : Fin n) :
    t ∈ extendedCover j ↔ t ≤ j := by simp [extendedCover]

lemma contiguousCover_subset_extendedCover {n : ℕ} (i j : Fin n) :
    contiguousCover i j ⊆ extendedCover j := fun t ht ↦
  (mem_extendedCover j t).2 ((mem_contiguousCover i j t).1 ht).2

/-- If `i < j`, `contiguousCover i j` is a cover of knapsack `k`, and its proper prefix
`{t | i ≤ t ∧ t < j}` is not a cover, then `contiguousCover i j` is a minimal cover by weight
antitonicity. -/
theorem contiguousCover_isMinimalCover {n m : ℕ} (mk : MultipleKnapsack n m) (k : Fin m)
    (i j : Fin n) (hij : i < j) (hcov : IsCover mk k (contiguousCover i j))
    (hmin : ¬ IsCover mk k (Finset.univ.filter fun t ↦ i ≤ t ∧ t < j)) :
    IsMinimalCover mk k (contiguousCover i j) := by
  refine ⟨hcov, fun u hu ↦ ?_⟩
  rw [mem_contiguousCover] at hu
  have hj_mem : j ∈ contiguousCover i j := (mem_contiguousCover i j j).2 ⟨hij.le, le_rfl⟩
  have hu_mem : u ∈ contiguousCover i j := (mem_contiguousCover i j u).2 hu
  have herase_j : (contiguousCover i j).erase j = Finset.univ.filter fun t ↦ i ≤ t ∧ t < j := by
    ext t; simp only [Finset.mem_erase, mem_contiguousCover, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨hne, hi, hj⟩ ↦ ⟨hi, lt_of_le_of_ne hj hne⟩, fun ⟨hi, hj⟩ ↦ ⟨hj.ne, hi, hj.le⟩⟩
  have hsum_j : ∑ t ∈ (contiguousCover i j).erase j, mk.w t ≤ mk.W k := by
    rw [herase_j]; exact le_of_not_gt hmin
  have hsplit_u := Finset.add_sum_erase (contiguousCover i j) mk.w hu_mem
  have hsplit_j := Finset.add_sum_erase (contiguousCover i j) mk.w hj_mem
  have hw_le : mk.w j ≤ mk.w u := mk.w_antitone hu.2
  simp only [IsCover]; linarith

/-- Validity of extended cover cuts: under the minimal contiguous cover hypotheses for `i < j`,
every binary feasible packing `x` satisfies
$\sum_{t \le j} x_{k, t} \le |\mathrm{contiguousCover}(i, j)| - 1$. -/
theorem extendedCoverCut_valid {n m : ℕ} (mk : MultipleKnapsack n m) (k : Fin m)
    (i j : Fin n) (hij : i < j) (hcov : IsCover mk k (contiguousCover i j))
    (hmin : ¬ IsCover mk k (Finset.univ.filter fun t ↦ i ≤ t ∧ t < j))
    (x : Fin m → Fin n → ℝ) (hx : IsFeasiblePacking mk x) :
    ∑ t ∈ extendedCover j, x k t ≤ ((contiguousCover i j).card : ℝ) - 1 := by
  classical
  let C : Finset (Fin n) := contiguousCover i j
  let E : Finset (Fin n) := extendedCover j
  let S : Finset (Fin n) := E.filter fun t ↦ x k t = 1
  have hminCover : IsMinimalCover mk k C :=
    contiguousCover_isMinimalCover mk k i j hij hcov hmin
  have hdisj_ES : Disjoint S (E \ S) := Finset.disjoint_left.mpr fun t htS htES ↦
    (Finset.mem_sdiff.mp htES).2 htS
  have hsum_S : ∑ t ∈ E, x k t = (S.card : ℝ) := by
    have hsplit : ∑ t ∈ E, x k t = (∑ t ∈ S, x k t) + ∑ t ∈ E \ S, x k t := by
      rw [← Finset.sum_union hdisj_ES, Finset.union_sdiff_of_subset (Finset.filter_subset _ E)]
    have h1 : ∑ t ∈ S, x k t = (S.card : ℝ) := by
      calc ∑ t ∈ S, x k t = ∑ _t ∈ S, (1 : ℝ) :=
            Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
        _ = (S.card : ℝ) := by simp
    have h0 : ∑ t ∈ E \ S, x k t = 0 := Finset.sum_eq_zero fun t ht ↦
      (hx.2.2 k t).resolve_right fun h1' ↦
        (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1, h1'⟩)
    linarith
  have hC_pos : 1 ≤ C.card :=
    Finset.card_pos.mpr ⟨i, (mem_contiguousCover i j i).2 ⟨le_rfl, hij.le⟩⟩
  by_contra hlt
  push Not at hlt; rw [hsum_S] at hlt
  have hCS_card : C.card ≤ S.card :=
    Nat.lt_succ_iff.mp (Nat.cast_lt.mp (by rw [Nat.cast_succ]; linarith :
      ((C.card : ℕ) : ℝ) < ((S.card.succ : ℕ) : ℝ)))
  have hC_split := (Finset.card_inter_add_card_sdiff C S).symm
  have hS_split := (Finset.card_inter_add_card_sdiff S C).symm
  have hdiff_card : (C \ S).card ≤ (S \ C).card := by
    rw [Finset.inter_comm S C] at hS_split; omega
  have hlow : (S \ C).card • mk.w i ≤ ∑ t ∈ S \ C, mk.w t := by
    refine Finset.card_nsmul_le_sum (S \ C) mk.w (mk.w i) fun t ht ↦ ?_
    obtain ⟨htS, htC⟩ := Finset.mem_sdiff.mp ht
    have htE : t ≤ j := (mem_extendedCover j t).1 (Finset.filter_subset _ _ htS)
    rw [mem_contiguousCover, not_and] at htC
    exact mk.w_antitone (lt_of_not_ge fun hle ↦ htC hle htE).le
  have hhigh : ∑ t ∈ C \ S, mk.w t ≤ (C \ S).card • mk.w i :=
    Finset.sum_le_card_nsmul (C \ S) mk.w (mk.w i) fun t ht ↦
      mk.w_antitone ((mem_contiguousCover i j t).1 (Finset.mem_sdiff.mp ht).1).1
  have hmid := nsmul_le_nsmul_left (mk.w_nonneg i) hdiff_card
  have hdisj_CS : Disjoint (C ∩ S) (C \ S) := Finset.disjoint_left.mpr fun t ht1 ht2 ↦
    (Finset.mem_sdiff.mp ht2).2 (Finset.mem_inter.mp ht1).2
  have hdisj_SC : Disjoint (S ∩ C) (S \ C) := Finset.disjoint_left.mpr fun t ht1 ht2 ↦
    (Finset.mem_sdiff.mp ht2).2 (Finset.mem_inter.mp ht1).2
  have hC_le_S_w : ∑ t ∈ C, mk.w t ≤ ∑ t ∈ S, mk.w t := by
    have hCu : (C ∩ S) ∪ (C \ S) = C := by
      ext t; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hSu : (S ∩ C) ∪ (S \ C) = S := by
      ext t; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hCsum : ∑ t ∈ C, mk.w t = (∑ t ∈ C ∩ S, mk.w t) + ∑ t ∈ C \ S, mk.w t := by
      trans ∑ t ∈ (C ∩ S) ∪ (C \ S), mk.w t
      · rw [hCu]
      · exact Finset.sum_union hdisj_CS
    have hSsum : ∑ t ∈ S, mk.w t = (∑ t ∈ S ∩ C, mk.w t) + ∑ t ∈ S \ C, mk.w t := by
      trans ∑ t ∈ (S ∩ C) ∪ (S \ C), mk.w t
      · rw [hSu]
      · exact Finset.sum_union hdisj_SC
    rw [hCsum, hSsum, Finset.inter_comm S C]; linarith
  have hS_le_W : ∑ t ∈ S, mk.w t ≤ mk.W k := by
    have hmul : ∑ t ∈ S, mk.w t = ∑ t ∈ S, mk.w t * x k t :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2, mul_one]
    have huniv := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun t _ _ ↦ mul_nonneg (mk.w_nonneg t) (hx.nonneg k t)
    exact (hmul ▸ huniv).trans (hx.1 k)
  have hcov' : mk.W k < ∑ t ∈ C, mk.w t := hminCover.1
  linarith

/-- Dominance of the extended cover cut over the basic cover cut: for every nonnegative vector
`x k`, $\sum_{t \in \mathrm{contiguousCover}(i, j)} x_{k, t} \le \sum_{t \le j} x_{k, t}$, with
strict inequality whenever $i \le j$ and some item $t < i$ has $x_{k, t} > 0$. -/
theorem extendedCoverCut_dominates_coverCut {n m : ℕ} (i j : Fin n)
    (x : Fin m → Fin n → ℝ) (k : Fin m) :
    ((∀ t, 0 ≤ x k t) →
      ∑ t ∈ contiguousCover i j, x k t ≤ ∑ t ∈ extendedCover j, x k t) ∧
    (i ≤ j → (∀ t, 0 ≤ x k t) → (∃ t < i, 0 < x k t) →
      ∑ t ∈ contiguousCover i j, x k t < ∑ t ∈ extendedCover j, x k t) := by
  refine ⟨fun hx_nonneg ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (contiguousCover_subset_extendedCover i j) fun t _ _ ↦ hx_nonneg t,
    fun hij hx_nonneg ⟨t₀, ht₀_lt, ht₀_pos⟩ ↦ ?_⟩
  have ht₀_diff : t₀ ∈ extendedCover j \ contiguousCover i j :=
    Finset.mem_sdiff.mpr ⟨(mem_extendedCover j t₀).2 (ht₀_lt.le.trans hij),
      fun h ↦ (not_le_of_gt ht₀_lt) ((mem_contiguousCover i j t₀).1 h).1⟩
  have hdisj : Disjoint (contiguousCover i j) (extendedCover j \ contiguousCover i j) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
  have hsplit : ∑ t ∈ extendedCover j, x k t =
      (∑ t ∈ contiguousCover i j, x k t) +
        ∑ t ∈ extendedCover j \ contiguousCover i j, x k t := by
    rw [← Finset.sum_union hdisj,
      Finset.union_sdiff_of_subset (contiguousCover_subset_extendedCover i j)]
  have hsplit_t₀ := Finset.add_sum_erase (extendedCover j \ contiguousCover i j)
    (fun t ↦ x k t) ht₀_diff
  have hrest_nonneg : 0 ≤ ∑ t ∈ (extendedCover j \ contiguousCover i j).erase t₀, x k t :=
    Finset.sum_nonneg fun t _ ↦ hx_nonneg t
  linarith

/-- Chvátal multiple knapsack instance with $p_i = w_i$ and
$W_k = \lfloor (\sum_i w_i) / (2m) \rfloor + k$ (for 0-based $k \in \{0, \dots, m-1\}$). -/
noncomputable def chvatalKnapsack (n m : ℕ) (w : Fin n → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_anti : Antitone w) : MultipleKnapsack n m where
  p := w
  w := w
  W := fun k ↦ (⌊(∑ i, w i) / (2 * (m : ℝ))⌋ : ℝ) + (k.val : ℝ)
  p_nonneg := hw_nonneg
  w_nonneg := hw_nonneg
  W_nonneg := fun k ↦ by
    have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ ↦ hw_nonneg i
    have hfl : 0 ≤ ⌊(∑ i, w i) / (2 * (m : ℝ))⌋ :=
      Int.floor_nonneg.mpr (div_nonneg hsum (by positivity))
    positivity
  w_antitone := hw_anti

/-- Reverse Chvátal multiple knapsack instance with $p_i = w_{n - 1 - i}$ (most valuable item is
lightest) and $W_k = \lfloor (\sum_i w_i) / (2m) \rfloor + k$. -/
noncomputable def reverseChvatalKnapsack (n m : ℕ) (w : Fin n → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_anti : Antitone w) : MultipleKnapsack n m where
  p := fun i ↦ w i.rev
  w := w
  W := fun k ↦ (⌊(∑ i, w i) / (2 * (m : ℝ))⌋ : ℝ) + (k.val : ℝ)
  p_nonneg := fun i ↦ hw_nonneg i.rev
  w_nonneg := hw_nonneg
  W_nonneg := fun k ↦ by
    have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ ↦ hw_nonneg i
    have hfl : 0 ≤ ⌊(∑ i, w i) / (2 * (m : ℝ))⌋ :=
      Int.floor_nonneg.mpr (div_nonneg hsum (by positivity))
    positivity
  w_antitone := hw_anti

@[simp]
lemma chvatalKnapsack_p (n m : ℕ) (w : Fin n → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_anti : Antitone w) : (chvatalKnapsack n m w hw_nonneg hw_anti).p = w := by
  rw [chvatalKnapsack]

@[simp]
lemma reverseChvatalKnapsack_p (n m : ℕ) (w : Fin n → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_anti : Antitone w) :
    (reverseChvatalKnapsack n m w hw_nonneg hw_anti).p = fun i ↦ w i.rev := by
  rw [reverseChvatalKnapsack]

/-- Concrete non-degenerate 4-item, 2-knapsack witness where the LP-feasible fractional packing
`(0, 0, 0, 1)` on knapsack `0` and `(1/2, 1/2, 1/2, 0)` on knapsack `1` satisfies the basic
minimal cover cut on `{1, 2}` (`1 ≤ 1`) yet strictly violates the extended cover cut on `{0, 1, 2}`
(`3/2 > 1`), which holds for every integral feasible packing. -/
theorem exists_nontrivial_knapsack_cover_witness :
    ∃ (mk : MultipleKnapsack 4 2) (k : Fin 2) (i j : Fin 4) (xLP : Fin 2 → Fin 4 → ℝ),
      i < j ∧
      IsMinimalCover mk k (contiguousCover i j) ∧
      IsLPFeasiblePacking mk xLP ∧
      ∑ t ∈ contiguousCover i j, xLP k t ≤ ((contiguousCover i j).card : ℝ) - 1 ∧
      ((contiguousCover i j).card : ℝ) - 1 < ∑ t ∈ extendedCover j, xLP k t ∧
      ∀ x, IsFeasiblePacking mk x →
        ∑ t ∈ extendedCover j, x k t ≤ ((contiguousCover i j).card : ℝ) - 1 := by
  let w : Fin 4 → ℝ := ![3, 3, 2, 1]
  have hw_nonneg : ∀ t : Fin 4, 0 ≤ w t := fun t ↦ by fin_cases t <;> simp [w]
  have hw_anti : Antitone w := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [w] at hab ⊢ <;> norm_num
  let mk : MultipleKnapsack 4 2 :=
    { p := w, w := w, W := ![4, 4], p_nonneg := hw_nonneg, w_nonneg := hw_nonneg,
      W_nonneg := fun k ↦ by fin_cases k <;> simp, w_antitone := hw_anti }
  let xLP : Fin 2 → Fin 4 → ℝ := ![ ![0, 0, 0, 1], ![1 / 2, 1 / 2, 1 / 2, 0] ]
  have hcov_eq : contiguousCover (1 : Fin 4) (2 : Fin 4) = {1, 2} := by
    ext t; fin_cases t <;> decide
  have hext_eq : extendedCover (2 : Fin 4) = {0, 1, 2} := by
    ext t; fin_cases t <;> decide
  have hprefix_eq : (Finset.univ.filter fun t : Fin 4 ↦ (1 : Fin 4) ≤ t ∧ t < 2) = {1} := by
    ext t; fin_cases t <;> decide
  have hcov : IsCover mk 1 (contiguousCover 1 2) := by
    rw [IsCover, hcov_eq]; simp [mk, w]; norm_num
  have hnot_cov : ¬ IsCover mk 1 (Finset.univ.filter fun t : Fin 4 ↦ (1 : Fin 4) ≤ t ∧ t < 2) := by
    rw [IsCover, hprefix_eq]; simp [mk, w]; norm_num
  have hmin : IsMinimalCover mk 1 (contiguousCover 1 2) :=
    contiguousCover_isMinimalCover mk 1 1 2 (by decide) hcov hnot_cov
  have hLP : IsLPFeasiblePacking mk xLP := by
    refine ⟨fun k ↦ ?_, fun t ↦ ?_, fun k t ↦ ?_⟩
    · fin_cases k
      · simp [mk, w, xLP, Fin.sum_univ_four]
      · simp [mk, w, xLP, Fin.sum_univ_four]; norm_num
    · fin_cases t <;> simp [xLP, Fin.sum_univ_two] <;> norm_num
    · fin_cases k <;> fin_cases t <;> simp [xLP] <;> norm_num
  have hbasic_le : ∑ t ∈ contiguousCover 1 2, xLP 1 t ≤
      ((contiguousCover (1 : Fin 4) (2 : Fin 4)).card : ℝ) - 1 := by
    rw [hcov_eq]; simp [xLP]; norm_num
  have hext_viol : ((contiguousCover (1 : Fin 4) (2 : Fin 4)).card : ℝ) - 1 <
      ∑ t ∈ extendedCover 2, xLP 1 t := by
    rw [hcov_eq, hext_eq]; simp [xLP]; norm_num
  exact ⟨mk, 1, 1, 2, xLP, by decide, hmin, hLP, hbasic_le, hext_viol,
    fun x hx ↦ extendedCoverCut_valid mk 1 1 2 (by decide) hcov hnot_cov x hx⟩

/-- Non-degenerate 3-item, 2-knapsack witness instantiating `chvatalKnapsack`,
`reverseChvatalKnapsack`, and `packingValue` on a binary feasible packing. -/
theorem exists_chvatal_and_reverseChvatal_packing :
    ∃ (w : Fin 3 → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_anti : Antitone w)
      (x : Fin 2 → Fin 3 → ℝ),
      let mkC := chvatalKnapsack 3 2 w hw_nonneg hw_anti
      let mkR := reverseChvatalKnapsack 3 2 w hw_nonneg hw_anti
      IsFeasiblePacking mkC x ∧ IsFeasiblePacking mkR x ∧
        packingValue mkC x = 5 ∧ packingValue mkR x = 7 := by
  let w : Fin 3 → ℝ := ![4, 3, 2]
  have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by fin_cases i <;> simp [w]
  have hw_anti : Antitone w := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [w] at hab ⊢ <;> norm_num
  let x : Fin 2 → Fin 3 → ℝ := ![ ![0, 0, 1], ![0, 1, 0] ]
  have hfl : ⌊(∑ i : Fin 3, w i) / (2 * ((2 : ℕ) : ℝ))⌋ = (2 : ℤ) := by
    have hsum : ∑ i : Fin 3, w i = 9 := by simp [w, Fin.sum_univ_three]; norm_num
    rw [hsum, Int.floor_eq_iff]; norm_num
  refine ⟨w, hw_nonneg, hw_anti, x, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun k ↦ ?_, fun i ↦ ?_, fun k i ↦ ?_⟩
    · fin_cases k
      · simp only [chvatalKnapsack]; rw [hfl]; simp [w, x, Fin.sum_univ_three]
      · simp only [chvatalKnapsack]; rw [hfl]; simp [w, x, Fin.sum_univ_three]; norm_num
    · fin_cases i <;> simp [x, Fin.sum_univ_two]
    · fin_cases k <;> fin_cases i <;> simp [x]
  · refine ⟨fun k ↦ ?_, fun i ↦ ?_, fun k i ↦ ?_⟩
    · fin_cases k
      · simp only [reverseChvatalKnapsack]; rw [hfl]; simp [w, x, Fin.sum_univ_three]
      · simp only [reverseChvatalKnapsack]; rw [hfl]; simp [w, x, Fin.sum_univ_three]; norm_num
    · fin_cases i <;> simp [x, Fin.sum_univ_two]
    · fin_cases k <;> fin_cases i <;> simp [x]
  · simp [packingValue, chvatalKnapsack, w, x, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
  · simp [packingValue, reverseChvatalKnapsack, w, x, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num

end MultipleKnapsack

/-! ### Part 3: Cutting-Plane Scoring Rules and Piecewise-Constant Step-Function Structure -/

section CutScoring

/-- Efficacy of a cutting plane $\alpha^T x \le \beta$ at LP point $x_{\mathrm{LP}}$:
$(\alpha^T x_{\mathrm{LP}} - \beta) / \|\alpha\|_2$. -/
noncomputable def cutEfficacy {n : ℕ} (α : Fin n → ℝ) (β : ℝ) (xLP : Fin n → ℝ) : ℝ :=
  (∑ i, α i * xLP i - β) / √(∑ i, α i ^ 2)

/-- Objective parallelism of a cutting plane with normal $\alpha$ relative to objective $c$:
$|c^T \alpha| / (\|c\|_2 \|\alpha\|_2)$. -/
noncomputable def cutParallelism {n : ℕ} (α c : Fin n → ℝ) : ℝ :=
  |∑ i, c i * α i| / (√(∑ i, c i ^ 2) * √(∑ i, α i ^ 2))

/-- Directed cutoff distance of $\alpha^T x \le \beta$ from $x_{\mathrm{LP}}$ toward incumbent
$x_{\mathrm{inc}}$. -/
noncomputable def cutDirectedCutoff {n : ℕ} (α : Fin n → ℝ) (β : ℝ)
    (xLP xInc : Fin n → ℝ) : ℝ :=
  ((∑ i, α i * xLP i - β) / (∑ i, α i * (xLP i - xInc i))) *
    √(∑ i, (xLP i - xInc i) ^ 2)

lemma cutEfficacy_def {n : ℕ} (α : Fin n → ℝ) (β : ℝ) (xLP : Fin n → ℝ) :
    cutEfficacy α β xLP = (∑ i, α i * xLP i - β) / √(∑ i, α i ^ 2) := by
  rw [cutEfficacy]

lemma cutParallelism_def {n : ℕ} (α c : Fin n → ℝ) :
    cutParallelism α c = |∑ i, c i * α i| / (√(∑ i, c i ^ 2) * √(∑ i, α i ^ 2)) := by
  rw [cutParallelism]

lemma cutDirectedCutoff_def {n : ℕ} (α : Fin n → ℝ) (β : ℝ) (xLP xInc : Fin n → ℝ) :
    cutDirectedCutoff α β xLP xInc =
      ((∑ i, α i * xLP i - β) / (∑ i, α i * (xLP i - xInc i))) *
        √(∑ i, (xLP i - xInc i) ^ 2) := by
  rw [cutDirectedCutoff]

/-- Objective parallelism is always nonnegative. -/
theorem cutParallelism_nonneg {n : ℕ} (α c : Fin n → ℝ) : 0 ≤ cutParallelism α c := by
  rw [cutParallelism]; positivity

/-- Objective parallelism is bounded above by $1$ via the Cauchy–Schwarz inequality. -/
theorem cutParallelism_le_one {n : ℕ} (α c : Fin n → ℝ) : cutParallelism α c ≤ 1 := by
  rw [cutParallelism]
  let sc := ∑ i, c i ^ 2
  let sa := ∑ i, α i ^ 2
  have hsc : 0 ≤ sc := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  have hsa : 0 ≤ sa := Finset.sum_nonneg fun i _ ↦ sq_nonneg (α i)
  have hden_nonneg : 0 ≤ √sc * √sa := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le hden_nonneg with hzero | hpos
  · rw [← hzero, div_zero]; norm_num
  · refine (div_le_one hpos).mpr ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c α
    have hsq_den : (√sc * √sa) ^ 2 = sc * sa := by
      rw [mul_pow, Real.sq_sqrt hsc, Real.sq_sqrt hsa]
    have habs : |∑ i, c i * α i| = √((∑ i, c i * α i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    have hden_eq : √sc * √sa = √(sc * sa) := by rw [← hsq_den, Real.sqrt_sq hden_nonneg]
    rw [habs, hden_eq]; exact Real.sqrt_le_sqrt hcs

private lemma sqrt_sum_smul_sq {n : ℕ} {r : ℝ} (hr : 0 < r) (α : Fin n → ℝ) :
    √(∑ i, (r * α i) ^ 2) = r * √(∑ i, α i ^ 2) := by
  have hsum : ∑ i, (r * α i) ^ 2 = r ^ 2 * ∑ i, α i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- Efficacy is invariant under positive scaling $(\alpha, \beta) \mapsto (r\alpha, r\beta)$
for $r > 0$. -/
theorem cutEfficacy_smul {n : ℕ} (r : ℝ) (hr : 0 < r) (α : Fin n → ℝ) (β : ℝ)
    (xLP : Fin n → ℝ) : cutEfficacy (r • α) (r * β) xLP = cutEfficacy α β xLP := by
  simp only [cutEfficacy, Pi.smul_apply, smul_eq_mul]
  have hnum : ∑ i, r * α i * xLP i - r * β = r * (∑ i, α i * xLP i - β) := by
    rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, sqrt_sum_smul_sq hr α, mul_div_mul_left _ _ hr.ne']

/-- Objective parallelism is invariant under positive scaling $\alpha \mapsto r\alpha$
for $r > 0$. -/
theorem cutParallelism_smul {n : ℕ} (r : ℝ) (hr : 0 < r) (α c : Fin n → ℝ) :
    cutParallelism (r • α) c = cutParallelism α c := by
  simp only [cutParallelism, Pi.smul_apply, smul_eq_mul]
  have hnum : |∑ i, c i * (r * α i)| = r * |∑ i, c i * α i| := by
    have hmul : ∑ i, c i * (r * α i) = r * ∑ i, c i * α i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, abs_mul, abs_of_pos hr]
  have hden : √(∑ i, c i ^ 2) * √(∑ i, (r * α i) ^ 2) =
      r * (√(∑ i, c i ^ 2) * √(∑ i, α i ^ 2)) := by
    rw [sqrt_sum_smul_sq hr α]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hr.ne']

/-- Directed cutoff distance is invariant under positive scaling
$(\alpha, \beta) \mapsto (r\alpha, r\beta)$ for $r > 0$. -/
theorem cutDirectedCutoff_smul {n : ℕ} (r : ℝ) (hr : 0 < r) (α : Fin n → ℝ) (β : ℝ)
    (xLP xInc : Fin n → ℝ) :
    cutDirectedCutoff (r • α) (r * β) xLP xInc = cutDirectedCutoff α β xLP xInc := by
  simp only [cutDirectedCutoff, Pi.smul_apply, smul_eq_mul]
  have hnum : ∑ i, r * α i * xLP i - r * β = r * (∑ i, α i * xLP i - β) := by
    rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hden : ∑ i, r * α i * (xLP i - xInc i) = r * ∑ i, α i * (xLP i - xInc i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, hden, mul_div_mul_left _ _ hr.ne']

/-- Convex combination $\mu s_1(a) + (1 - \mu) s_2(a)$ of two cutting-plane scoring rules. -/
def combinedCutScore {α : Type*} (s₁ s₂ : α → ℝ) (μ : ℝ) (a : α) : ℝ :=
  μ * s₁ a + (1 - μ) * s₂ a

/-- Affine-linearity of `combinedCutScore` in the tuning parameter $\mu$. -/
theorem combinedCutScore_affine {α : Type*} (s₁ s₂ : α → ℝ) (a : α) (t μ₁ μ₂ : ℝ) :
    combinedCutScore s₁ s₂ ((1 - t) * μ₁ + t * μ₂) a =
      (1 - t) * combinedCutScore s₁ s₂ μ₁ a + t * combinedCutScore s₁ s₂ μ₂ a := by
  simp only [combinedCutScore]; ring

/-- Convexity of `fun μ ↦ combinedCutScore s₁ s₂ μ a` on $\mathbb{R}$. -/
theorem combinedCutScore_convexOn {α : Type*} (s₁ s₂ : α → ℝ) (a : α) :
    ConvexOn ℝ Set.univ (fun μ ↦ combinedCutScore s₁ s₂ μ a) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ u v _ _ huv ↦ ?_⟩
  have hu : u = 1 - v := by linarith
  subst hu; simp only [smul_eq_mul]; rw [combinedCutScore_affine]

/-- Pointwise maximum of `combinedCutScore s₁ s₂ μ` over a nonempty finite set of candidate cuts
`C`. -/
def maxCombinedCutScore {α : Type*} (s₁ s₂ : α → ℝ) (C : Finset α) (hC : C.Nonempty)
    (μ : ℝ) : ℝ :=
  C.sup' hC (fun a ↦ combinedCutScore s₁ s₂ μ a)

/-- Convexity of the maximum combined cut score as a function of $\mu \in \mathbb{R}$. -/
theorem maxCombinedCutScore_convexOn {α : Type*} (s₁ s₂ : α → ℝ) (C : Finset α)
    (hC : C.Nonempty) : ConvexOn ℝ Set.univ (maxCombinedCutScore s₁ s₂ C hC) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ u v hu hv huv ↦ Finset.sup'_le hC _ fun a ha ↦ ?_⟩
  calc combinedCutScore s₁ s₂ (u • μ₁ + v • μ₂) a
      ≤ u * combinedCutScore s₁ s₂ μ₁ a + v * combinedCutScore s₁ s₂ μ₂ a :=
        (combinedCutScore_convexOn s₁ s₂ a).2 (Set.mem_univ μ₁) (Set.mem_univ μ₂) hu hv huv
    _ ≤ u * maxCombinedCutScore s₁ s₂ C hC μ₁ + v * maxCombinedCutScore s₁ s₂ C hC μ₂ := by
        gcongr <;> exact Finset.le_sup' (fun x ↦ combinedCutScore s₁ s₂ _ x) ha

/-- Optimality region in $[0, 1]$ where candidate cut `a ∈ C` achieves the highest combined score
(with deterministic tie-breaking by the linear order on `α`). -/
def cutWinnerRegion {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ) (C : Finset α)
    (a : α) : Set ℝ :=
  {μ ∈ Set.Icc (0 : ℝ) 1 | a ∈ C ∧ ∀ b ∈ C,
    combinedCutScore s₁ s₂ μ b < combinedCutScore s₁ s₂ μ a ∨
      (combinedCutScore s₁ s₂ μ b = combinedCutScore s₁ s₂ μ a ∧ a ≤ b)}

private lemma convex_pairwise_winner {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (a b : α) :
    Convex ℝ {μ : ℝ | combinedCutScore s₁ s₂ μ b < combinedCutScore s₁ s₂ μ a ∨
      (combinedCutScore s₁ s₂ μ b = combinedCutScore s₁ s₂ μ a ∧ a ≤ b)} := by
  intro μ₁ h₁ μ₂ h₂ u v hu hv huv
  have h1' : combinedCutScore s₁ s₂ μ₁ b < combinedCutScore s₁ s₂ μ₁ a ∨
      (combinedCutScore s₁ s₂ μ₁ b = combinedCutScore s₁ s₂ μ₁ a ∧ a ≤ b) := h₁
  have h2' : combinedCutScore s₁ s₂ μ₂ b < combinedCutScore s₁ s₂ μ₂ a ∨
      (combinedCutScore s₁ s₂ μ₂ b = combinedCutScore s₁ s₂ μ₂ a ∧ a ≤ b) := h₂
  have hu_eq : u = 1 - v := by linarith
  subst hu_eq
  simp only [Set.mem_ofPred_eq, smul_eq_mul, combinedCutScore_affine]
  rcases h1' with hlt1 | ⟨heq1, hab⟩ <;> rcases h2' with hlt2 | ⟨heq2, hab2⟩
  · refine Or.inl ?_
    rcases eq_or_lt_of_le hv with rfl | hv_pos
    · simpa using hlt1
    · have hle1 := mul_le_mul_of_nonneg_left hlt1.le hu
      have hlt2' := mul_lt_mul_of_pos_left hlt2 hv_pos
      linarith
  · rcases eq_or_lt_of_le hu with hu0 | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; exact Or.inr ⟨by simp [heq2], hab2⟩
    · have hlt1' := mul_lt_mul_of_pos_left hlt1 hu_pos
      exact Or.inl (by rw [heq2]; linarith)
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · exact Or.inr ⟨by simp [heq1], hab⟩
    · have hlt2' := mul_lt_mul_of_pos_left hlt2 hv_pos
      exact Or.inl (by rw [heq1]; linarith)
  · exact Or.inr ⟨by rw [heq1, heq2], hab⟩

/-- Every cut optimality region `cutWinnerRegion s₁ s₂ C a` is convex in $\mathbb{R}$. -/
theorem cutWinnerRegion_convex {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (C : Finset α) (a : α) : Convex ℝ (cutWinnerRegion s₁ s₂ C a) := by
  have hEq : cutWinnerRegion s₁ s₂ C a =
      Set.Icc (0 : ℝ) 1 ∩ {μ : ℝ | a ∈ C} ∩
        ⋂ b ∈ C, {μ : ℝ | combinedCutScore s₁ s₂ μ b < combinedCutScore s₁ s₂ μ a ∨
          (combinedCutScore s₁ s₂ μ b = combinedCutScore s₁ s₂ μ a ∧ a ≤ b)} := by
    ext μ; simp [cutWinnerRegion]; tauto
  rw [hEq]
  refine ((convex_Icc (0 : ℝ) 1).inter ?_).inter
    (convex_iInter fun b ↦ convex_iInter fun _ ↦ convex_pairwise_winner s₁ s₂ a b)
  by_cases ha : a ∈ C
  · simp [ha, convex_univ]
  · simp [ha, convex_empty]

/-- Every cut optimality region `cutWinnerRegion s₁ s₂ C a` is an interval (`Set.OrdConnected`). -/
theorem cutWinnerRegion_ordConnected {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (C : Finset α) (a : α) : Set.OrdConnected (cutWinnerRegion s₁ s₂ C a) :=
  (cutWinnerRegion_convex s₁ s₂ C a).ordConnected

/-- Distinct candidate cuts have pairwise disjoint optimality regions in $[0, 1]$. -/
theorem cutWinnerRegion_pairwiseDisjoint {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (C : Finset α) : (C : Set α).PairwiseDisjoint (cutWinnerRegion s₁ s₂ C) := by
  intro a ha b hb hab
  rw [Function.onFun, Set.disjoint_left]
  rintro μ ⟨_, _, ha_win⟩ ⟨_, _, hb_win⟩
  rcases ha_win b hb with hlt | ⟨heq, hle⟩ <;> rcases hb_win a ha with hlt' | ⟨heq', hle'⟩
  · exact lt_asymm hlt hlt'
  · linarith
  · linarith
  · exact hab (le_antisymm hle hle')

/-- For any nonempty finite candidate set `C`, the optimality regions `{cutWinnerRegion s₁ s₂ C a}`
partition the entire tuning interval $[0, 1]$. -/
theorem cutWinnerRegion_biUnion_eq {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (C : Finset α) (hC : C.Nonempty) :
    (⋃ a ∈ C, cutWinnerRegion s₁ s₂ C a) = Set.Icc (0 : ℝ) 1 := by
  classical
  ext μ
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨_, _, hμ⟩ ↦ hμ.1, fun hμ ↦ ?_⟩
  let W := C.filter fun a ↦
    C.sup' hC (fun x ↦ combinedCutScore s₁ s₂ μ x) ≤ combinedCutScore s₁ s₂ μ a
  obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := Finset.exists_mem_eq_sup' hC (fun a ↦ combinedCutScore s₁ s₂ μ a)
  have hW_ne : W.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀_mem, by rw [← ha₀_eq]⟩⟩
  let a := W.min' hW_ne
  have ha_W := Finset.min'_mem W hW_ne
  have ha_C := (Finset.mem_filter.mp ha_W).1
  have ha_M := (Finset.mem_filter.mp ha_W).2
  refine ⟨a, ha_C, hμ, ha_C, fun b hb ↦ ?_⟩
  have hb_le : combinedCutScore s₁ s₂ μ b ≤ C.sup' hC (fun x ↦ combinedCutScore s₁ s₂ μ x) :=
    Finset.le_sup' (fun x ↦ combinedCutScore s₁ s₂ μ x) hb
  rcases lt_or_eq_of_le (hb_le.trans ha_M) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Finset.min'_le W b (Finset.mem_filter.mpr ⟨hb, heq ▸ ha_M⟩)⟩

/-- On each optimality region `cutWinnerRegion s₁ s₂ C a`, the maximum combined cut score is
affine-linear in $\mu$ and equals $\mu s_1(a) + (1 - \mu) s_2(a)$. -/
theorem maxCombinedCutScore_eq_on_winnerRegion {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (C : Finset α) (hC : C.Nonempty) {a : α} {μ : ℝ}
    (hμ : μ ∈ cutWinnerRegion s₁ s₂ C a) :
    maxCombinedCutScore s₁ s₂ C hC μ = μ * s₁ a + (1 - μ) * s₂ a := by
  rcases hμ with ⟨_, haC, hwin⟩
  refine le_antisymm (Finset.sup'_le hC _ fun b hb ↦ ?_)
    (Finset.le_sup' (fun x ↦ combinedCutScore s₁ s₂ μ x) haC)
  rcases hwin b hb with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Canonical deterministic cut selector maximizing `combinedCutScore s₁ s₂ μ` over a nonempty
finite candidate set `C`. -/
noncomputable def selectBestCut {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (C : Finset α) (hC : C.Nonempty) (μ : ℝ) : α := by
  classical
  let W := C.filter fun a ↦
    C.sup' hC (fun x ↦ combinedCutScore s₁ s₂ μ x) ≤ combinedCutScore s₁ s₂ μ a
  have hW : W.Nonempty := by
    obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ :=
      Finset.exists_mem_eq_sup' hC (fun a ↦ combinedCutScore s₁ s₂ μ a)
    exact ⟨a₀, Finset.mem_filter.mpr ⟨ha₀_mem, by rw [← ha₀_eq]⟩⟩
  exact W.min' hW

/-- On `cutWinnerRegion s₁ s₂ C a`, `selectBestCut` is constant and equal to `a`. -/
theorem selectBestCut_eq_of_mem_winnerRegion {α : Type*} [LinearOrder α] (s₁ s₂ : α → ℝ)
    (C : Finset α) (hC : C.Nonempty) {a : α} {μ : ℝ}
    (hμ : μ ∈ cutWinnerRegion s₁ s₂ C a) :
    selectBestCut s₁ s₂ C hC μ = a := by
  classical
  rcases hμ with ⟨_, haC, hwin⟩
  simp only [selectBestCut]
  have haM : C.sup' hC (fun x ↦ combinedCutScore s₁ s₂ μ x) ≤ combinedCutScore s₁ s₂ μ a :=
    Finset.sup'_le hC _ fun b hb ↦ by
      rcases hwin b hb with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
  refine le_antisymm (Finset.min'_le _ a (Finset.mem_filter.mpr ⟨haC, haM⟩))
    (Finset.le_min' _ _ _ fun b hb ↦ ?_)
  obtain ⟨hbC, hbM⟩ := Finset.mem_filter.mp hb
  have haM' : combinedCutScore s₁ s₂ μ a ≤ C.sup' hC (fun x ↦ combinedCutScore s₁ s₂ μ x) :=
    Finset.le_sup' (fun x ↦ combinedCutScore s₁ s₂ μ x) haC
  rcases hwin b hbC with hlt | ⟨_, hab⟩
  · linarith
  · exact hab

/-- Binary branch-and-cut search tree trace recording selected cuts `a : α` at internal nodes. -/
inductive CutSearchTree (Q α : Type*) : Type _
  | leaf (node : Q) : CutSearchTree Q α
  | internal (node : Q) (cut : α) (left right : CutSearchTree Q α) : CutSearchTree Q α
  deriving DecidableEq

/-- Total number of nodes in a `CutSearchTree`. -/
@[expose, simp]
def CutSearchTree.nodeCount {Q α : Type*} : CutSearchTree Q α → ℕ
  | .leaf _ => 1
  | .internal _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- Depth-bounded path-wise branch-and-cut search tree driven by convex combination
$\mu s_1 + (1 - \mu) s_2$ of two cut-selection scoring rules. -/
noncomputable def buildCutSearchTree {Q α : Type*} [LinearOrder α]
    (shouldFathom : Q → Bool) (actions : Q → Finset α)
    (s₁ s₂ : Q → α → ℝ) (children : Q → α → Q × Q) :
    ℕ → Q → ℝ → CutSearchTree Q α
  | 0, q, _ => .leaf q
  | Δ + 1, q, μ =>
      if shouldFathom q then .leaf q
      else if hC : (actions q).Nonempty then
        let a := selectBestCut (s₁ q) (s₂ q) (actions q) hC μ
        let ch := children q a
        .internal q a
          (buildCutSearchTree shouldFathom actions s₁ s₂ children Δ ch.1 μ)
          (buildCutSearchTree shouldFathom actions s₁ s₂ children Δ ch.2 μ)
      else .leaf q

/-- Step-function theorem for parameterized cut selection (explaining the piecewise-constant tree
size curves in `cp/*.png` of `arXiv:2111.11207v2`): for any depth limit $\Delta$ and uniform
action-set bound $b \ge 1$, the tuning interval $[0, 1]$ is covered by at most $b^{2^{\Delta} - 1}$
convex subintervals on each of which `buildCutSearchTree`—and hence its node count—is constant. -/
theorem cutSearchTree_stepFunction_on_unitInterval {Q α : Type*} [LinearOrder α]
    (shouldFathom : Q → Bool) (actions : Q → Finset α)
    (s₁ s₂ : Q → α → ℝ) (children : Q → α → Q × Q)
    (b : ℕ) (hb1 : 1 ≤ b) (hb : ∀ q, (actions q).card ≤ b) :
    ∀ (Δ : ℕ) (q : Q),
      ∃ P : Finset (Set ℝ),
        P.card ≤ b ^ (2 ^ Δ - 1) ∧
        (∀ I ∈ P, Convex ℝ I) ∧
        Set.Icc (0 : ℝ) 1 ⊆ (⋃ I ∈ P, I) ∧
        ∀ I ∈ P, ∀ μ₁ ∈ I, ∀ μ₂ ∈ I,
          buildCutSearchTree shouldFathom actions s₁ s₂ children Δ q μ₁ =
            buildCutSearchTree shouldFathom actions s₁ s₂ children Δ q μ₂ ∧
          (buildCutSearchTree shouldFathom actions s₁ s₂ children Δ q μ₁).nodeCount =
            (buildCutSearchTree shouldFathom actions s₁ s₂ children Δ q μ₂).nodeCount := by
  classical
  intro Δ
  induction Δ with
  | zero =>
      intro q
      refine ⟨{Set.Icc (0 : ℝ) 1}, by simp, fun I hI ↦ ?_, fun μ hμ ↦ ?_,
        fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
      · rw [Finset.mem_singleton.mp hI]; exact convex_Icc 0 1
      · exact Set.mem_iUnion₂.mpr ⟨Set.Icc 0 1, Finset.mem_singleton_self _, hμ⟩
  | succ Δ ih =>
      intro q
      by_cases hfath : shouldFathom q = true
      · refine ⟨{Set.Icc (0 : ℝ) 1}, ?_, fun I hI ↦ ?_, fun μ hμ ↦ ?_,
          fun _ _ μ₁ _ μ₂ _ ↦ ?_⟩
        · simp [Nat.one_le_pow _ _ hb1]
        · rw [Finset.mem_singleton.mp hI]; exact convex_Icc 0 1
        · exact Set.mem_iUnion₂.mpr ⟨Set.Icc 0 1, Finset.mem_singleton_self _, hμ⟩
        · dsimp only [buildCutSearchTree]; split_ifs; exact ⟨rfl, rfl⟩
      · by_cases hC : (actions q).Nonempty
        · let reg : α → Set ℝ := cutWinnerRegion (s₁ q) (s₂ q) (actions q)
          have hbranch : ∀ a : α, ∃ Pa : Finset (Set ℝ),
              Pa.card ≤ b ^ (2 ^ Δ - 1) * b ^ (2 ^ Δ - 1) ∧
              (∀ I ∈ Pa, Convex ℝ I) ∧
              (Set.Icc (0 : ℝ) 1 ∩ reg a) ⊆ (⋃ I ∈ Pa, I) ∧
              ∀ I ∈ Pa, ∀ μ₁ ∈ I, ∀ μ₂ ∈ I,
                buildCutSearchTree shouldFathom actions s₁ s₂ children (Δ + 1) q μ₁ =
                  buildCutSearchTree shouldFathom actions s₁ s₂ children (Δ + 1) q μ₂ := by
            intro a
            obtain ⟨PL, hPL_card, hPL_conv, hPL_cov, hPL_const⟩ := ih (children q a).1
            obtain ⟨PR, hPR_card, hPR_conv, hPR_cov, hPR_const⟩ := ih (children q a).2
            refine ⟨PL.biUnion fun IL ↦ PR.image fun IR ↦ reg a ∩ (IL ∩ IR), ?_, ?_, ?_, ?_⟩
            · calc (PL.biUnion fun IL ↦ PR.image fun IR ↦ reg a ∩ (IL ∩ IR)).card
                  ≤ ∑ _IL ∈ PL, (PR.image fun IR ↦ reg a ∩ (_IL ∩ IR)).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _IL ∈ PL, PR.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
                _ = PL.card * PR.card := by simp only [Finset.sum_const, smul_eq_mul]
                _ ≤ b ^ (2 ^ Δ - 1) * b ^ (2 ^ Δ - 1) := Nat.mul_le_mul hPL_card hPR_card
            · intro I hI
              obtain ⟨IL, hIL, IR, hIR, rfl⟩ := by
                simpa only [Finset.mem_biUnion, Finset.mem_image] using hI
              exact (cutWinnerRegion_convex (s₁ q) (s₂ q) (actions q) a).inter
                ((hPL_conv IL hIL).inter (hPR_conv IR hIR))
            · rintro μ ⟨hμ_icc, hμ_a⟩
              obtain ⟨IL, hIL, hμL⟩ := Set.mem_iUnion₂.mp (hPL_cov hμ_icc)
              obtain ⟨IR, hIR, hμR⟩ := Set.mem_iUnion₂.mp (hPR_cov hμ_icc)
              exact Set.mem_iUnion₂.mpr ⟨reg a ∩ (IL ∩ IR),
                Finset.mem_biUnion.mpr ⟨IL, hIL, Finset.mem_image_of_mem _ hIR⟩,
                hμ_a, hμL, hμR⟩
            · intro I hI μ₁ hμ₁ μ₂ hμ₂
              obtain ⟨IL, hIL, IR, hIR, rfl⟩ := by
                simpa only [Finset.mem_biUnion, Finset.mem_image] using hI
              rcases hμ₁ with ⟨hμ₁a, hμ₁L, hμ₁R⟩
              rcases hμ₂ with ⟨hμ₂a, hμ₂L, hμ₂R⟩
              have hsel1 := selectBestCut_eq_of_mem_winnerRegion (s₁ q) (s₂ q) (actions q) hC hμ₁a
              have hsel2 := selectBestCut_eq_of_mem_winnerRegion (s₁ q) (s₂ q) (actions q) hC hμ₂a
              have hL := (hPL_const IL hIL μ₁ hμ₁L μ₂ hμ₂L).1
              have hR := (hPR_const IR hIR μ₁ hμ₁R μ₂ hμ₂R).1
              dsimp only [buildCutSearchTree]
              split_ifs
              rw [hsel1, hsel2, hL, hR]
          choose Pa hPa_card hPa_conv hPa_cov hPa_const using hbranch
          refine ⟨(actions q).biUnion Pa, ?_, ?_, ?_, ?_⟩
          · have hexp : 1 + (2 ^ Δ - 1) + (2 ^ Δ - 1) = 2 ^ (Δ + 1) - 1 := by
              have hpow : 1 ≤ 2 ^ Δ := Nat.one_le_two_pow
              have hpow2 : 2 ^ (Δ + 1) = 2 * 2 ^ Δ := by ring
              omega
            calc ((actions q).biUnion Pa).card
                ≤ ∑ a ∈ actions q, (Pa a).card := Finset.card_biUnion_le
              _ ≤ ∑ _a ∈ actions q, b ^ (2 ^ Δ - 1) * b ^ (2 ^ Δ - 1) :=
                  Finset.sum_le_sum fun a _ ↦ hPa_card a
              _ = (actions q).card * (b ^ (2 ^ Δ - 1) * b ^ (2 ^ Δ - 1)) := by
                  simp only [Finset.sum_const, smul_eq_mul]
              _ ≤ b * (b ^ (2 ^ Δ - 1) * b ^ (2 ^ Δ - 1)) := Nat.mul_le_mul_right _ (hb q)
              _ = b ^ (1 + (2 ^ Δ - 1) + (2 ^ Δ - 1)) := by ring
              _ = b ^ (2 ^ (Δ + 1) - 1) := by rw [hexp]
          · intro I hI
            obtain ⟨a, _, hIa⟩ := Finset.mem_biUnion.mp hI
            exact hPa_conv a I hIa
          · intro μ hμ
            have hunion := cutWinnerRegion_biUnion_eq (s₁ q) (s₂ q) (actions q) hC
            obtain ⟨a, ha, hμa⟩ := Set.mem_iUnion₂.mp (hunion ▸ hμ)
            obtain ⟨I, hIa, hμI⟩ := Set.mem_iUnion₂.mp (hPa_cov a ⟨hμ, hμa⟩)
            exact Set.mem_iUnion₂.mpr ⟨I, Finset.mem_biUnion.mpr ⟨a, ha, hIa⟩, hμI⟩
          · intro I hI μ₁ hμ₁ μ₂ hμ₂
            obtain ⟨a, _, hIa⟩ := Finset.mem_biUnion.mp hI
            have htree := hPa_const a I hIa μ₁ hμ₁ μ₂ hμ₂
            exact ⟨htree, congrArg CutSearchTree.nodeCount htree⟩
        · refine ⟨{Set.Icc (0 : ℝ) 1}, ?_, fun I hI ↦ ?_, fun μ hμ ↦ ?_,
            fun _ _ μ₁ _ μ₂ _ ↦ ?_⟩
          · simp [Nat.one_le_pow _ _ hb1]
          · rw [Finset.mem_singleton.mp hI]; exact convex_Icc 0 1
          · exact Set.mem_iUnion₂.mpr ⟨Set.Icc 0 1, Finset.mem_singleton_self _, hμ⟩
          · dsimp only [buildCutSearchTree]; split_ifs; exact ⟨rfl, rfl⟩

end CutScoring

end Papers.arxiv_2111_11207
