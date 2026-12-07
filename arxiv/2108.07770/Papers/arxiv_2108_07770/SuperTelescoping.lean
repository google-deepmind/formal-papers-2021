module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javad Latifi Jebelli, "Lattice
   models and super telescoping formula", arXiv:2108.07770 (v2),
   https://arxiv.org/abs/2108.07770. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07770.IntegerSubsets
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Super Telescoping Formula

Proves the parameterized finite-length super telescoping identity (`main.tex`, Equation
`\ref{eq:var-formula}`), the full super telescoping generating-function formula (`main.tex`,
Theorem `\ref{thm:supertel}` / Equation `\ref{eq:super_tel}`), and the normalized probability
distribution on $\mathcal{A}$ (`main.tex`, Equation `\ref{eq:measure-super-telescop}`).

Instead of appealing to external random-matrix / Gaussian-free-field theorems, this module gives
a direct, self-contained proof via the exact $2 \times 2$ finite-cutoff transfer recurrence for
even- and odd-boundary subsets of $[0, M]$.

## Main declarations

* `Papers.arxiv_2108_07770.cutoffEvenSum`, `Papers.arxiv_2108_07770.cutoffOddSum`:
  finite-cutoff sums over even- and odd-boundary subsets in $[0, M]$.
* `Papers.arxiv_2108_07770.cutoffEvenSum_eq`: closed-form rational evaluation of
  `cutoffEvenSum`.
* `Papers.arxiv_2108_07770.hasSum_paramWeight_lengthClass`,
  `Papers.arxiv_2108_07770.tsum_paramWeight_lengthClass`,
  `Papers.arxiv_2108_07770.hasSum_realWeight_lengthClass`,
  `Papers.arxiv_2108_07770.hasSum_weight_lengthClass`: the parameterized fixed-length identity
  $\sum_{S \in \mathcal{A}_n} w_\beta(S) = \binom{\beta^{-1} + n - 1}{n}$ (`eq:var-formula`)
  and $\beta = 1$ specialization $\sum_{S \in \mathcal{A}_n} w(S) = 1$.
* `Papers.arxiv_2108_07770.hasSum_superTelescoping`,
  `Papers.arxiv_2108_07770.tsum_superTelescoping`,
  `Papers.arxiv_2108_07770.hasSum_superTelescoping_real`: Theorem `thm:supertel`
  (`eq:super_tel`), $\sum_{S \in \mathcal{A}} w_\beta(S) x^{|S|} = (1 - x)^{-1/\beta}$.
* `Papers.arxiv_2108_07770.superTelescopingWeight`,
  `Papers.arxiv_2108_07770.superTelescopingMeasure`,
  `Papers.arxiv_2108_07770.isProbabilityMeasure_superTelescopingMeasure`: normalized probability
  measure on $\mathcal{A}$ for $0 < \beta$ and $0 \le x < 1$ (plus negative-weight witness for
  $x < 0$).

## Source correspondence

* `main.tex:96-100` (§1): `hasSum_weight_lengthClass`.
* `main.tex:126-128, 199` (§1, `eq:var-formula`): `hasSum_paramWeight_lengthClass`,
  `hasSum_realWeight_lengthClass`.
* `main.tex:164-208` (§1, `thm:supertel`, `eq:super_tel`): `hasSum_superTelescoping`,
  `hasSum_superTelescoping_real`.
* `main.tex:213-217` (§1, `eq:measure-super-telescop`): `superTelescopingWeight`,
  `superTelescopingMeasure`, `superTelescopingWeight_neg_witness`.

## Formalization Notes

At `main.tex:213-217`, the text states that for any real $|x| < 1$ the normalized formula defines
a probability measure on $\mathcal{A}$; when $x \in (-1, 0)$ (and $\beta > 0$) the weight is
negative on odd-length sets (for example $x = -1/2$, $\beta = 1$, $S = [0, 1]$), so it is a
normalized signed weight on $|x| < 1$ and a genuine probability measure on $0 \le x < 1$.
-/

public section

namespace Papers.arxiv_2108_07770

open Finset MeasureTheory
open scoped ENNReal

instance : MeasurableSpace IntegerSubset := ⊤

/-- Total length of a sorted odd-length boundary list truncated at upper endpoint `M`. -/
@[expose] def oddIntervalLength (M : ℕ) : List ℕ → ℕ
  | [] => 0
  | [a] => M - a
  | a :: b :: rest => (b - a) + oddIntervalLength M rest

@[simp]
theorem oddIntervalLength_nil (M : ℕ) : oddIntervalLength M [] = 0 := rfl

@[simp]
theorem oddIntervalLength_singleton (M a : ℕ) : oddIntervalLength M [a] = M - a := rfl

@[simp]
theorem oddIntervalLength_cons_cons (M a b : ℕ) (rest : List ℕ) :
    oddIntervalLength M (a :: b :: rest) = (b - a) + oddIntervalLength M rest := rfl

private lemma list_eq_of_sortedLT_of_mem_iff {l₁ l₂ : List ℕ} (h₁ : l₁.SortedLT)
    (h₂ : l₂.SortedLT) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
    | cons b bs =>
      have ha_lt := (List.sortedLT_cons.mp h₁).1
      have h₁' := (List.sortedLT_cons.mp h₁).2
      have hb_lt := (List.sortedLT_cons.mp h₂).1
      have h₂' := (List.sortedLT_cons.mp h₂).2
      have hab_eq : a = b := by
        have ha_mem : a ∈ b :: bs := (hmem a).mp (by simp)
        have hb_mem : b ∈ a :: as := (hmem b).mpr (by simp)
        rcases List.mem_cons.mp ha_mem with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_mem with hba | hb_as
          · exact hba.symm
          · have h1 := ha_lt b hb_as
            have h2 := hb_lt a ha_bs
            omega
      subst hab_eq
      congr 1
      refine ih h₁' h₂' fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        rcases hx.mp (Or.inr hxa) with hxeq | hxb
        · subst hxeq; exact absurd (ha_lt x hxa) (lt_irrefl _)
        · exact hxb
      · intro hxb
        rcases hx.mpr (Or.inr hxb) with hxeq | hxa
        · subst hxeq; exact absurd (hb_lt x hxb) (lt_irrefl _)
        · exact hxa

private lemma sort_insert_of_lt {B : Finset ℕ} {M : ℕ} (hlt : ∀ x ∈ B, x < M) :
    (insert M B).sort (· ≤ ·) = B.sort (· ≤ ·) ++ [M] := by
  refine list_eq_of_sortedLT_of_mem_iff (Finset.sortedLT_sort _) ?_ ?_
  · rw [List.sortedLT_append]
    refine ⟨Finset.sortedLT_sort B, ?_, fun a ha b hb ↦ ?_⟩
    · simp [List.sortedLT_cons, List.sortedLT_nil]
    · simp only [List.mem_singleton] at hb
      subst hb
      exact hlt a ((Finset.mem_sort _).mp ha)
  · intro x
    simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_singleton]
    tauto

private lemma intervalListLength_append_singleton {l : List ℕ} (hodd : Odd l.length) (M : ℕ) :
    intervalListLength (l ++ [M]) = oddIntervalLength M l := by
  match l with
  | [] => simp at hodd
  | [a] => simp
  | a :: b :: rest =>
    have hodd_rest : Odd rest.length := by
      rcases hodd with ⟨k, hk⟩
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    rw [List.cons_append, List.cons_append, intervalListLength_cons_cons,
      oddIntervalLength_cons_cons, intervalListLength_append_singleton hodd_rest M]

private lemma oddIntervalLength_append_singleton {l : List ℕ} (heven : Even l.length) (M : ℕ) :
    oddIntervalLength M (l ++ [M]) = intervalListLength l := by
  match l with
  | [] => simp
  | [a] => simp at heven
  | a :: b :: rest =>
    have heven_rest : Even rest.length := by
      rcases heven with ⟨k, hk⟩
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    rw [List.cons_append, List.cons_append, oddIntervalLength_cons_cons,
      intervalListLength_cons_cons, oddIntervalLength_append_singleton heven_rest M]

private lemma oddIntervalLength_succ {M : ℕ} {l : List ℕ} (hodd : Odd l.length)
    (hle : ∀ x ∈ l, x ≤ M) :
    oddIntervalLength (M + 1) l = oddIntervalLength M l + 1 := by
  match l with
  | [] => simp at hodd
  | [a] =>
    have ha : a ≤ M := hle a (by simp)
    simp only [oddIntervalLength_singleton]
    omega
  | a :: b :: rest =>
    have hodd_rest : Odd rest.length := by
      rcases hodd with ⟨k, hk⟩
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    rw [oddIntervalLength_cons_cons, oddIntervalLength_cons_cons,
      oddIntervalLength_succ hodd_rest (fun z hz ↦ hle z (by simp [hz]))]
    omega

private lemma intervalListLength_append_pos {M : ℕ} {l : List ℕ} (hodd : Odd l.length)
    (hle : ∀ x ∈ l, x ≤ M) :
    0 < intervalListLength (l ++ [M + 1]) := by
  rw [intervalListLength_append_singleton hodd (M + 1), oddIntervalLength_succ hodd hle]
  omega

private lemma oddIntervalLength_succ_pos {M : ℕ} {l : List ℕ} (hodd : Odd l.length)
    (hle : ∀ x ∈ l, x ≤ M) :
    0 < oddIntervalLength (M + 1) l := by
  rw [oddIntervalLength_succ hodd hle]
  omega

/-- Odd-cardinality boundary finsets inside `[0, M]` of truncated length `n`. -/
@[expose] def boundedOddFinset (n M : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (M + 1)).powerset.filter fun B : Finset ℕ ↦
    B.card % 2 = 1 ∧ oddIntervalLength M (B.sort (· ≤ ·)) = n

/-- Definitional unfolding of `boundedOddFinset`. -/
theorem boundedOddFinset_def (n M : ℕ) :
    boundedOddFinset n M =
      (Finset.range (M + 1)).powerset.filter fun B : Finset ℕ ↦
        B.card % 2 = 1 ∧ oddIntervalLength M (B.sort (· ≤ ·)) = n := rfl

@[simp]
theorem mem_boundedOddFinset_iff {n M : ℕ} {B : Finset ℕ} :
    B ∈ boundedOddFinset n M ↔
      (∀ i ∈ B, i ≤ M) ∧ Odd B.card ∧ oddIntervalLength M (B.sort (· ≤ ·)) = n := by
  simp only [boundedOddFinset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_range, Nat.lt_succ_iff, Nat.odd_iff]

/-- Finite-cutoff sum over even-boundary subsets in $\mathcal{A}_{n, M}$. -/
@[expose] noncomputable def cutoffEvenSum (β : ℂ) (M n : ℕ) : ℂ :=
  ∑ B ∈ boundedBoundaryFinset n M, ∏ i ∈ B, ((i : ℂ) * β + 1)⁻¹

/-- Definitional unfolding of `cutoffEvenSum`. -/
theorem cutoffEvenSum_def (β : ℂ) (M n : ℕ) :
    cutoffEvenSum β M n =
      ∑ B ∈ boundedBoundaryFinset n M, ∏ i ∈ B, ((i : ℂ) * β + 1)⁻¹ := rfl

/-- Finite-cutoff sum over odd-boundary subsets in $[0, M]$ of truncated length $n$. -/
@[expose] noncomputable def cutoffOddSum (β : ℂ) (M n : ℕ) : ℂ :=
  ∑ B ∈ boundedOddFinset n M, ∏ i ∈ B, ((i : ℂ) * β + 1)⁻¹

/-- Definitional unfolding of `cutoffOddSum`. -/
theorem cutoffOddSum_def (β : ℂ) (M n : ℕ) :
    cutoffOddSum β M n =
      ∑ B ∈ boundedOddFinset n M, ∏ i ∈ B, ((i : ℂ) * β + 1)⁻¹ := rfl

/-- `cutoffEvenSum` equals the sum of `IntegerSubset.paramWeight` over `boundedLengthClass n M`. -/
theorem cutoffEvenSum_eq_sum_boundedLengthClass (β : ℂ) (M n : ℕ) :
    cutoffEvenSum β M n = ∑ S ∈ boundedLengthClass n M, S.paramWeight β := by
  rw [cutoffEvenSum, boundedLengthClass_def, Finset.sum_image]
  · refine (Finset.sum_attach (boundedBoundaryFinset n M)
      (fun B ↦ ∏ i ∈ B, ((i : ℂ) * β + 1)⁻¹)).symm.trans ?_
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [IntegerSubset.paramWeight_def, IntegerSubset.boundary_ofBoundary]
  · intro B₁ _ B₂ _ h
    apply Subtype.ext
    have hb := congrArg IntegerSubset.boundary h
    simpa [IntegerSubset.boundary_ofBoundary] using hb

private lemma cutoffEvenSum_zero_left (β : ℂ) (n : ℕ) :
    cutoffEvenSum β 0 n = if n = 0 then 1 else 0 := by
  have hsub : boundedBoundaryFinset n 0 = if n = 0 then {∅} else ∅ := by
    ext B
    rw [mem_boundedBoundaryFinset_iff]
    split_ifs with hn
    · subst hn
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hle, heven, _⟩
        by_contra hne
        have h0 : B = {0} := by
          ext i
          simp only [Finset.mem_singleton]
          constructor
          · intro hi; exact Nat.le_zero.mp (hle i hi)
          · rintro rfl
            rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
            have := Nat.le_zero.mp (hle x hx)
            subst this; exact hx
        subst h0; simp at heven
      · rintro rfl; simp
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hle, heven, hlen⟩
      have hB : B ⊆ {0} := fun i hi ↦ Finset.mem_singleton.mpr (Nat.le_zero.mp (hle i hi))
      rcases Finset.subset_singleton_iff.mp hB with rfl | rfl
      · simp at hlen; exact hn hlen.symm
      · simp at heven
  rw [cutoffEvenSum, hsub]
  split_ifs <;> simp

private lemma cutoffOddSum_zero_left (β : ℂ) (n : ℕ) :
    cutoffOddSum β 0 n = if n = 0 then 1 else 0 := by
  have hsub : boundedOddFinset n 0 = if n = 0 then {{0}} else ∅ := by
    ext B
    rw [mem_boundedOddFinset_iff]
    split_ifs with hn
    · subst hn
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hle, hodd, _⟩
        have hB : B ⊆ {0} := fun i hi ↦ Finset.mem_singleton.mpr (Nat.le_zero.mp (hle i hi))
        rcases Finset.subset_singleton_iff.mp hB with rfl | rfl
        · simp at hodd
        · rfl
      · rintro rfl; simp
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hle, hodd, hlen⟩
      have hB : B ⊆ {0} := fun i hi ↦ Finset.mem_singleton.mpr (Nat.le_zero.mp (hle i hi))
      rcases Finset.subset_singleton_iff.mp hB with rfl | rfl
      · simp at hodd
      · simp at hlen; exact hn hlen.symm
  rw [cutoffOddSum, hsub]
  split_ifs <;> simp

private lemma cutoffEvenSum_succ_zero (β : ℂ) (M : ℕ) :
    cutoffEvenSum β (M + 1) 0 = cutoffEvenSum β M 0 := by
  have hsub : boundedBoundaryFinset 0 (M + 1) = boundedBoundaryFinset 0 M := by
    ext B
    simp only [mem_boundedBoundaryFinset_iff]
    constructor
    · rintro ⟨hle, heven, hlen⟩
      refine ⟨fun i hi ↦ ?_, heven, hlen⟩
      by_contra hgt
      have hiM : i = M + 1 := by have := hle i hi; omega
      subst hiM
      let B' := B.erase (M + 1)
      have hB'_sub : ∀ x ∈ B', x < M + 1 := fun x hx ↦ by
        have hxB := Finset.mem_of_mem_erase hx
        have hne := (Finset.mem_erase.mp hx).1
        have := hle x hxB
        omega
      have hB_eq : B = insert (M + 1) B' := (Finset.insert_erase hi).symm
      have hodd' : Odd B'.card := by
        change Odd (B.erase (M + 1)).card
        have hcard := Finset.card_erase_add_one hi
        rcases heven with ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k => exact ⟨k, by omega⟩
      have hsort : B.sort (· ≤ ·) = B'.sort (· ≤ ·) ++ [M + 1] := by
        rw [hB_eq]; exact sort_insert_of_lt hB'_sub
      have hpos := intervalListLength_append_pos
        (by rw [Finset.length_sort (· ≤ ·)]; exact hodd')
        (fun x hx ↦ Nat.lt_succ_iff.mp (hB'_sub x ((Finset.mem_sort _).mp hx)))
      rw [← hsort] at hpos
      omega
    · rintro ⟨hle, heven, hlen⟩
      exact ⟨fun i hi ↦ le_trans (hle i hi) (Nat.le_succ M), heven, hlen⟩
  rw [cutoffEvenSum, cutoffEvenSum, hsub]

private lemma cutoffEvenSum_succ_succ (β : ℂ) (M n : ℕ) :
    cutoffEvenSum β (M + 1) (n + 1) =
      cutoffEvenSum β M (n + 1) +
        (((M + 1 : ℕ) : ℂ) * β + 1)⁻¹ * cutoffOddSum β M n := by
  classical
  let w : Finset ℕ → ℂ := fun B ↦ ∏ i ∈ B, ((i : ℂ) * β + 1)⁻¹
  change ∑ B ∈ boundedBoundaryFinset (n + 1) (M + 1), w B =
    ∑ B ∈ boundedBoundaryFinset (n + 1) M, w B +
      (((M + 1 : ℕ) : ℂ) * β + 1)⁻¹ * ∑ B ∈ boundedOddFinset n M, w B
  rw [← Finset.sum_filter_add_sum_filter_not (boundedBoundaryFinset (n + 1) (M + 1))
    (fun B ↦ M + 1 ∈ B), add_comm]
  have hnot : (boundedBoundaryFinset (n + 1) (M + 1)).filter (fun B ↦ M + 1 ∉ B) =
      boundedBoundaryFinset (n + 1) M := by
    ext B
    simp only [Finset.mem_filter, mem_boundedBoundaryFinset_iff]
    constructor
    · rintro ⟨⟨hle, heven, hlen⟩, hnotin⟩
      refine ⟨fun i hi ↦ ?_, heven, hlen⟩
      have hi1 := hle i hi
      have hne : i ≠ M + 1 := fun h ↦ hnotin (h ▸ hi)
      omega
    · rintro ⟨hle, heven, hlen⟩
      exact ⟨⟨fun i hi ↦ le_trans (hle i hi) (Nat.le_succ M), heven, hlen⟩,
        fun hmem ↦ by have := hle (M + 1) hmem; omega⟩
  rw [hnot]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun B ↦ B.erase (M + 1)) (fun B' ↦ insert (M + 1) B')
    ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, mem_boundedBoundaryFinset_iff] at hB
    rcases hB with ⟨⟨hle, heven, hlen⟩, hmem⟩
    have hlt : ∀ x ∈ B.erase (M + 1), x < M + 1 := fun x hx ↦ by
      have hxB := Finset.mem_of_mem_erase hx
      have hne := (Finset.mem_erase.mp hx).1
      have := hle x hxB
      omega
    have hodd : Odd (B.erase (M + 1)).card := by
      have hcard := Finset.card_erase_add_one hmem
      rcases heven with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k => exact ⟨k, by omega⟩
    have hsort : B.sort (· ≤ ·) = (B.erase (M + 1)).sort (· ≤ ·) ++ [M + 1] := by
      conv_lhs => rw [← Finset.insert_erase hmem]
      exact sort_insert_of_lt hlt
    rw [mem_boundedOddFinset_iff]
    refine ⟨fun x hx ↦ Nat.lt_succ_iff.mp (hlt x hx), hodd, ?_⟩
    rw [hsort, intervalListLength_append_singleton
      (by rw [Finset.length_sort]; exact hodd) (M + 1)] at hlen
    have hsucc := oddIntervalLength_succ (M := M) (by rw [Finset.length_sort (· ≤ ·)]; exact hodd)
      (fun x hx ↦ Nat.lt_succ_iff.mp (hlt x ((Finset.mem_sort _).mp hx)))
    omega
  · intro B' hB'
    rw [mem_boundedOddFinset_iff] at hB'
    rcases hB' with ⟨hle, hodd, hlen⟩
    have hlt : ∀ x ∈ B', x < M + 1 := fun x hx ↦ Nat.lt_succ_of_le (hle x hx)
    have hnotin : M + 1 ∉ B' := fun h ↦ absurd (hle (M + 1) h) (by omega)
    simp only [Finset.mem_filter, mem_boundedBoundaryFinset_iff]
    refine ⟨⟨fun i hi ↦ ?_, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact le_rfl
      · exact le_trans (hle i hi') (Nat.le_succ M)
    · rw [Finset.card_insert_of_notMem hnotin]
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · rw [sort_insert_of_lt hlt, intervalListLength_append_singleton
        (by rw [Finset.length_sort]; exact hodd) (M + 1),
        oddIntervalLength_succ (M := M) (by rw [Finset.length_sort (· ≤ ·)]; exact hodd)
          (fun x hx ↦ hle x ((Finset.mem_sort _).mp hx)),
        hlen]
  · intro B hB
    exact Finset.insert_erase (Finset.mem_filter.mp hB).2
  · intro B' hB'
    rw [mem_boundedOddFinset_iff] at hB'
    have hnotin : M + 1 ∉ B' := fun h ↦ absurd (hB'.1 (M + 1) h) (by omega)
    exact Finset.erase_insert hnotin
  · intro B hB
    have hmem := (Finset.mem_filter.mp hB).2
    symm
    exact Finset.mul_prod_erase B (fun i ↦ ((i : ℂ) * β + 1)⁻¹) hmem

private lemma cutoffOddSum_succ_zero (β : ℂ) (M : ℕ) :
    cutoffOddSum β (M + 1) 0 =
      (((M + 1 : ℕ) : ℂ) * β + 1)⁻¹ * cutoffEvenSum β M 0 := by
  classical
  let w : Finset ℕ → ℂ := fun B ↦ ∏ i ∈ B, ((i : ℂ) * β + 1)⁻¹
  change ∑ B ∈ boundedOddFinset 0 (M + 1), w B =
    (((M + 1 : ℕ) : ℂ) * β + 1)⁻¹ * ∑ B ∈ boundedBoundaryFinset 0 M, w B
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun B ↦ B.erase (M + 1)) (fun B' ↦ insert (M + 1) B')
    ?_ ?_ ?_ ?_ ?_
  · intro B hB
    rw [mem_boundedOddFinset_iff] at hB
    rcases hB with ⟨hle, hodd, hlen⟩
    have hmem : M + 1 ∈ B := by
      by_contra hnotin
      have hleM : ∀ x ∈ B, x ≤ M := fun x hx ↦ by
        have := hle x hx
        have hne : x ≠ M + 1 := fun h ↦ hnotin (h ▸ hx)
        omega
      have hpos := oddIntervalLength_succ_pos (M := M)
        (by rw [Finset.length_sort (· ≤ ·)]; exact hodd)
        (fun x hx ↦ hleM x ((Finset.mem_sort _).mp hx))
      omega
    have hlt : ∀ x ∈ B.erase (M + 1), x < M + 1 := fun x hx ↦ by
      have hxB := Finset.mem_of_mem_erase hx
      have hne := (Finset.mem_erase.mp hx).1
      have := hle x hxB
      omega
    have heven : Even (B.erase (M + 1)).card := by
      have hcard := Finset.card_erase_add_one hmem
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hsort : B.sort (· ≤ ·) = (B.erase (M + 1)).sort (· ≤ ·) ++ [M + 1] := by
      conv_lhs => rw [← Finset.insert_erase hmem]
      exact sort_insert_of_lt hlt
    rw [mem_boundedBoundaryFinset_iff]
    refine ⟨fun x hx ↦ Nat.lt_succ_iff.mp (hlt x hx), heven, ?_⟩
    rw [hsort, oddIntervalLength_append_singleton
      (by rw [Finset.length_sort]; exact heven) (M + 1)] at hlen
    exact hlen
  · intro B' hB'
    rw [mem_boundedBoundaryFinset_iff] at hB'
    rcases hB' with ⟨hle, heven, hlen⟩
    have hlt : ∀ x ∈ B', x < M + 1 := fun x hx ↦ Nat.lt_succ_of_le (hle x hx)
    have hnotin : M + 1 ∉ B' := fun h ↦ absurd (hle (M + 1) h) (by omega)
    rw [mem_boundedOddFinset_iff]
    refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact le_rfl
      · exact le_trans (hle i hi') (Nat.le_succ M)
    · rw [Finset.card_insert_of_notMem hnotin]
      exact Even.add_one heven
    · rw [sort_insert_of_lt hlt, oddIntervalLength_append_singleton
        (by rw [Finset.length_sort]; exact heven) (M + 1), hlen]
  · intro B hB
    rw [mem_boundedOddFinset_iff] at hB
    rcases hB with ⟨hle, hodd, hlen⟩
    have hmem : M + 1 ∈ B := by
      by_contra hnotin
      have hleM : ∀ x ∈ B, x ≤ M := fun x hx ↦ by
        have := hle x hx
        have hne : x ≠ M + 1 := fun h ↦ hnotin (h ▸ hx)
        omega
      have hpos := oddIntervalLength_succ_pos (M := M)
        (by rw [Finset.length_sort (· ≤ ·)]; exact hodd)
        (fun x hx ↦ hleM x ((Finset.mem_sort _).mp hx))
      omega
    exact Finset.insert_erase hmem
  · intro B' hB'
    rw [mem_boundedBoundaryFinset_iff] at hB'
    have hnotin : M + 1 ∉ B' := fun h ↦ absurd (hB'.1 (M + 1) h) (by omega)
    exact Finset.erase_insert hnotin
  · intro B hB
    rw [mem_boundedOddFinset_iff] at hB
    rcases hB with ⟨hle, hodd, hlen⟩
    have hmem : M + 1 ∈ B := by
      by_contra hnotin
      have hleM : ∀ x ∈ B, x ≤ M := fun x hx ↦ by
        have := hle x hx
        have hne : x ≠ M + 1 := fun h ↦ hnotin (h ▸ hx)
        omega
      have hpos := oddIntervalLength_succ_pos (M := M)
        (by rw [Finset.length_sort (· ≤ ·)]; exact hodd)
        (fun x hx ↦ hleM x ((Finset.mem_sort _).mp hx))
      omega
    symm
    exact Finset.mul_prod_erase B (fun i ↦ ((i : ℂ) * β + 1)⁻¹) hmem

private lemma cutoffOddSum_succ_succ (β : ℂ) (M n : ℕ) :
    cutoffOddSum β (M + 1) (n + 1) =
      cutoffOddSum β M n +
        (((M + 1 : ℕ) : ℂ) * β + 1)⁻¹ * cutoffEvenSum β M (n + 1) := by
  classical
  let w : Finset ℕ → ℂ := fun B ↦ ∏ i ∈ B, ((i : ℂ) * β + 1)⁻¹
  change ∑ B ∈ boundedOddFinset (n + 1) (M + 1), w B =
    ∑ B ∈ boundedOddFinset n M, w B +
      (((M + 1 : ℕ) : ℂ) * β + 1)⁻¹ * ∑ B ∈ boundedBoundaryFinset (n + 1) M, w B
  rw [← Finset.sum_filter_add_sum_filter_not (boundedOddFinset (n + 1) (M + 1))
    (fun B ↦ M + 1 ∈ B), add_comm]
  have hnot : (boundedOddFinset (n + 1) (M + 1)).filter (fun B ↦ M + 1 ∉ B) =
      boundedOddFinset n M := by
    ext B
    simp only [Finset.mem_filter, mem_boundedOddFinset_iff]
    constructor
    · rintro ⟨⟨hle, hodd, hlen⟩, hnotin⟩
      have hleM : ∀ x ∈ B, x ≤ M := fun x hx ↦ by
        have := hle x hx
        have hne : x ≠ M + 1 := fun h ↦ hnotin (h ▸ hx)
        omega
      refine ⟨hleM, hodd, ?_⟩
      have hsucc := oddIntervalLength_succ (M := M)
        (by rw [Finset.length_sort (· ≤ ·)]; exact hodd)
        (fun x hx ↦ hleM x ((Finset.mem_sort _).mp hx))
      omega
    · rintro ⟨hle, hodd, hlen⟩
      have hsucc := oddIntervalLength_succ (M := M)
        (by rw [Finset.length_sort (· ≤ ·)]; exact hodd)
        (fun x hx ↦ hle x ((Finset.mem_sort _).mp hx))
      refine ⟨⟨fun i hi ↦ le_trans (hle i hi) (Nat.le_succ M), hodd, ?_⟩,
        fun hmem ↦ by have := hle (M + 1) hmem; omega⟩
      omega
  rw [hnot]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun B ↦ B.erase (M + 1)) (fun B' ↦ insert (M + 1) B')
    ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, mem_boundedOddFinset_iff] at hB
    rcases hB with ⟨⟨hle, hodd, hlen⟩, hmem⟩
    have hlt : ∀ x ∈ B.erase (M + 1), x < M + 1 := fun x hx ↦ by
      have hxB := Finset.mem_of_mem_erase hx
      have hne := (Finset.mem_erase.mp hx).1
      have := hle x hxB
      omega
    have heven : Even (B.erase (M + 1)).card := by
      have hcard := Finset.card_erase_add_one hmem
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hsort : B.sort (· ≤ ·) = (B.erase (M + 1)).sort (· ≤ ·) ++ [M + 1] := by
      conv_lhs => rw [← Finset.insert_erase hmem]
      exact sort_insert_of_lt hlt
    rw [mem_boundedBoundaryFinset_iff]
    refine ⟨fun x hx ↦ Nat.lt_succ_iff.mp (hlt x hx), heven, ?_⟩
    rw [hsort, oddIntervalLength_append_singleton
      (by rw [Finset.length_sort]; exact heven) (M + 1)] at hlen
    exact hlen
  · intro B' hB'
    rw [mem_boundedBoundaryFinset_iff] at hB'
    rcases hB' with ⟨hle, heven, hlen⟩
    have hlt : ∀ x ∈ B', x < M + 1 := fun x hx ↦ Nat.lt_succ_of_le (hle x hx)
    have hnotin : M + 1 ∉ B' := fun h ↦ absurd (hle (M + 1) h) (by omega)
    simp only [Finset.mem_filter, mem_boundedOddFinset_iff]
    refine ⟨⟨fun i hi ↦ ?_, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact le_rfl
      · exact le_trans (hle i hi') (Nat.le_succ M)
    · rw [Finset.card_insert_of_notMem hnotin]
      exact Even.add_one heven
    · rw [sort_insert_of_lt hlt, oddIntervalLength_append_singleton
        (by rw [Finset.length_sort]; exact heven) (M + 1), hlen]
  · intro B hB
    exact Finset.insert_erase (Finset.mem_filter.mp hB).2
  · intro B' hB'
    rw [mem_boundedBoundaryFinset_iff] at hB'
    have hnotin : M + 1 ∉ B' := fun h ↦ absurd (hB'.1 (M + 1) h) (by omega)
    exact Finset.erase_insert hnotin
  · intro B hB
    have hmem := (Finset.mem_filter.mp hB).2
    symm
    exact Finset.mul_prod_erase B (fun i ↦ ((i : ℂ) * β + 1)⁻¹) hmem

private noncomputable def closedEven (β : ℂ) (M n : ℕ) : ℂ :=
  (Nat.choose M n : ℂ) * (∏ j ∈ Finset.range n, ((j : ℂ) * β + 1)) /
    (∏ j ∈ Finset.range n, (((M - j : ℕ) : ℂ) * β + 1))

private noncomputable def closedOdd (β : ℂ) (M n : ℕ) : ℂ :=
  (Nat.choose M n : ℂ) * (∏ j ∈ Finset.range n, (((j + 1 : ℕ) : ℂ) * β + 1)) /
    (∏ j ∈ Finset.range (n + 1), (((M - j : ℕ) : ℂ) * β + 1))

private lemma closedEven_gt {β : ℂ} {M n : ℕ} (h : M < n) : closedEven β M n = 0 := by
  simp [closedEven, Nat.choose_eq_zero_of_lt h]

private lemma closedOdd_gt {β : ℂ} {M n : ℕ} (h : M < n) : closedOdd β M n = 0 := by
  simp [closedOdd, Nat.choose_eq_zero_of_lt h]

private lemma closedOdd_self (β : ℂ) (M : ℕ)
    (hβ : ∀ k : ℕ, 1 ≤ k → k ≤ M → (k : ℂ) * β + 1 ≠ 0) :
    closedOdd β M M = 1 := by
  rw [closedOdd, Nat.choose_self, Nat.cast_one, one_mul]
  have hnum : (∏ j ∈ Finset.range M, (((j + 1 : ℕ) : ℂ) * β + 1)) =
      ∏ j ∈ Finset.range (M + 1), (((M - j : ℕ) : ℂ) * β + 1) := by
    rw [Finset.prod_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, mul_one]
    rw [← Finset.prod_range_reflect (fun j ↦ ((j + 1 : ℕ) : ℂ) * β + 1) M]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjM : j < M := Finset.mem_range.mp hj
    have hsub : M - 1 - j + 1 = M - j := by omega
    rw [hsub]
  rw [hnum, div_self]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hjM : j < M + 1 := Finset.mem_range.mp hj
  by_cases hjm : j = M
  · subst hjm; simp
  · exact hβ (M - j) (by omega) (by omega)

private lemma prod_num_succ (β : ℂ) (m : ℕ) :
    (∏ j ∈ Finset.range (m + 1), ((j : ℂ) * β + 1)) =
      ∏ j ∈ Finset.range m, (((j + 1 : ℕ) : ℂ) * β + 1) := by
  rw [Finset.prod_range_succ', Nat.cast_zero, zero_mul, zero_add, mul_one]

private lemma prod_den_succ_left (β : ℂ) (M m : ℕ) :
    (∏ j ∈ Finset.range (m + 1), (((M + 1 - j : ℕ) : ℂ) * β + 1)) =
      (∏ j ∈ Finset.range m, (((M - j : ℕ) : ℂ) * β + 1)) *
        (((M + 1 : ℕ) : ℂ) * β + 1) := by
  rw [Finset.prod_range_succ', Nat.sub_zero]
  refine congrArg (· * (((M + 1 : ℕ) : ℂ) * β + 1)) ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsub : M + 1 - (j + 1) = M - j := by omega
  rw [hsub]

private lemma rec_step_even {a b c P Q R S : ℂ} (hQ : Q ≠ 0) (hR : R ≠ 0) (hS : S ≠ 0)
    (h : a * S + b = c * R) :
    a * P / (Q * R) + S⁻¹ * (b * P / (Q * R)) = c * P / (Q * S) := by
  field_simp [hQ, hR, hS]
  rw [h]
  ring

private lemma rec_step_odd {a b c P Q R S : ℂ} (hQ : Q ≠ 0) (hS : S ≠ 0)
    (h : a * S + b = c * R) :
    a * P / Q + S⁻¹ * (b * P / Q) = c * (P * R) / (Q * S) := by
  field_simp [hQ, hS]
  rw [h]
  ring

private lemma cutoff_closed_rec (β : ℂ) (M : ℕ)
    (hβ : ∀ k : ℕ, 1 ≤ k → k ≤ M → (k : ℂ) * β + 1 ≠ 0) :
    (∀ n, cutoffEvenSum β M n = closedEven β M n) ∧
    (∀ n, cutoffOddSum β M n = closedOdd β M n) := by
  induction M with
  | zero =>
    constructor
    · intro n
      rw [cutoffEvenSum_zero_left]
      cases n <;> simp [closedEven]
    · intro n
      rw [cutoffOddSum_zero_left]
      cases n <;> simp [closedOdd]
  | succ M ih =>
    have hβM : ∀ k : ℕ, 1 ≤ k → k ≤ M → (k : ℂ) * β + 1 ≠ 0 :=
      fun k hk1 hkM ↦ hβ k hk1 (Nat.le_succ_of_le hkM)
    obtain ⟨ihE, ihO⟩ := ih hβM
    have hM1 : ((M + 1 : ℕ) : ℂ) * β + 1 ≠ 0 := hβ (M + 1) (by omega) le_rfl
    have hdenE : ∀ n ≤ M, (∏ j ∈ Finset.range n, (((M - j : ℕ) : ℂ) * β + 1)) ≠ 0 := by
      intro n hn
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      exact hβM (M - j) (by omega) (by omega)
    constructor
    · intro n
      cases n with
      | zero =>
        rw [cutoffEvenSum_succ_zero, ihE 0]
        simp [closedEven]
      | succ m =>
        rw [cutoffEvenSum_succ_succ, ihE (m + 1), ihO m]
        by_cases hm : m + 1 ≤ M + 1
        · by_cases htop : m + 1 = M + 1
          · have hm_eq : m = M := by omega
            rw [hm_eq, closedEven_gt (Nat.lt_succ_self M), closedOdd_self β M hβM, zero_add,
              mul_one, closedEven, Nat.choose_self, Nat.cast_one, one_mul, prod_num_succ,
              prod_den_succ_left]
            have hnum_eq : (∏ j ∈ Finset.range M, (((j + 1 : ℕ) : ℂ) * β + 1)) =
                ∏ j ∈ Finset.range M, (((M - j : ℕ) : ℂ) * β + 1) := by
              rw [← Finset.prod_range_reflect (fun j ↦ ((j + 1 : ℕ) : ℂ) * β + 1) M]
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hjM := Finset.mem_range.mp hj
              have hsub : M - 1 - j + 1 = M - j := by omega
              rw [hsub]
            rw [hnum_eq, div_mul_eq_div_div, div_self (hdenE M le_rfl), one_div]
          · have hmM : m + 1 ≤ M := by omega
            have hQ : (∏ j ∈ Finset.range m, (((M - j : ℕ) : ℂ) * β + 1)) ≠ 0 :=
              hdenE m (by omega)
            have hMm : (((M - m : ℕ) : ℂ) * β + 1) ≠ 0 :=
              hβM (M - m) (by omega) (by omega)
            have hc1 : (Nat.choose M (m + 1) : ℂ) * ((M + 1 : ℕ) : ℂ) =
                (Nat.choose (M + 1) (m + 1) : ℂ) * ((M - m : ℕ) : ℂ) := by
              have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul_succ_eq M (m + 1))
              have hsub : M + 1 - (m + 1) = M - m := by omega
              simpa [hsub, Nat.cast_mul] using h
            have hc2 : (Nat.choose M (m + 1) : ℂ) + (Nat.choose M m : ℂ) =
                (Nat.choose (M + 1) (m + 1) : ℂ) := by
              have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_succ M m).symm
              simpa [add_comm, Nat.cast_add] using h
            have halg : (Nat.choose M (m + 1) : ℂ) * (((M + 1 : ℕ) : ℂ) * β + 1) +
                (Nat.choose M m : ℂ) =
                (Nat.choose (M + 1) (m + 1) : ℂ) * (((M - m : ℕ) : ℂ) * β + 1) := by
              calc
                (Nat.choose M (m + 1) : ℂ) * (((M + 1 : ℕ) : ℂ) * β + 1) + (Nat.choose M m : ℂ)
                    = ((Nat.choose M (m + 1) : ℂ) * ((M + 1 : ℕ) : ℂ)) * β +
                        ((Nat.choose M (m + 1) : ℂ) + (Nat.choose M m : ℂ)) := by ring
                _ = ((Nat.choose (M + 1) (m + 1) : ℂ) * ((M - m : ℕ) : ℂ)) * β +
                        (Nat.choose (M + 1) (m + 1) : ℂ) := by rw [hc1, hc2]
                _ = (Nat.choose (M + 1) (m + 1) : ℂ) * (((M - m : ℕ) : ℂ) * β + 1) := by ring
            rw [closedEven, closedOdd, closedEven, prod_num_succ, prod_den_succ_left,
              Finset.prod_range_succ (fun j ↦ (((M - j : ℕ) : ℂ) * β + 1)) m]
            exact rec_step_even hQ hMm hM1 halg
        · have hgt : M + 1 < m + 1 := by omega
          rw [closedEven_gt (by omega), closedOdd_gt (by omega), closedEven_gt hgt]
          ring
    · intro n
      cases n with
      | zero =>
        rw [cutoffOddSum_succ_zero, ihE 0]
        simp [closedEven, closedOdd]
      | succ m =>
        rw [cutoffOddSum_succ_succ, ihO m, ihE (m + 1)]
        by_cases hm : m + 1 ≤ M + 1
        · by_cases htop : m + 1 = M + 1
          · have hm_eq : m = M := by omega
            rw [hm_eq, closedOdd_self β M hβM, closedEven_gt (Nat.lt_succ_self M), mul_zero,
              add_zero, closedOdd_self β (M + 1) hβ]
          · have hmM : m + 1 ≤ M := by omega
            have hQ1 : (∏ j ∈ Finset.range (m + 1), (((M - j : ℕ) : ℂ) * β + 1)) ≠ 0 :=
              hdenE (m + 1) hmM
            have hc1 : ((M + 1 : ℕ) : ℂ) * (Nat.choose M m : ℂ) =
                ((m + 1 : ℕ) : ℂ) * (Nat.choose (M + 1) (m + 1) : ℂ) := by
              have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.add_one_mul_choose_eq M m)
              simpa [Nat.cast_mul, mul_comm] using h
            have hc2 : (Nat.choose M m : ℂ) + (Nat.choose M (m + 1) : ℂ) =
                (Nat.choose (M + 1) (m + 1) : ℂ) := by
              have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_succ M m).symm
              simpa [Nat.cast_add] using h
            have halg : (Nat.choose M m : ℂ) * (((M + 1 : ℕ) : ℂ) * β + 1) +
                (Nat.choose M (m + 1) : ℂ) =
                (Nat.choose (M + 1) (m + 1) : ℂ) * (((m + 1 : ℕ) : ℂ) * β + 1) := by
              calc
                (Nat.choose M m : ℂ) * (((M + 1 : ℕ) : ℂ) * β + 1) + (Nat.choose M (m + 1) : ℂ)
                    = (((M + 1 : ℕ) : ℂ) * (Nat.choose M m : ℂ)) * β +
                        ((Nat.choose M m : ℂ) + (Nat.choose M (m + 1) : ℂ)) := by ring
                _ = (((m + 1 : ℕ) : ℂ) * (Nat.choose (M + 1) (m + 1) : ℂ)) * β +
                        (Nat.choose (M + 1) (m + 1) : ℂ) := by rw [hc1, hc2]
                _ = (Nat.choose (M + 1) (m + 1) : ℂ) * (((m + 1 : ℕ) : ℂ) * β + 1) := by ring
            rw [closedOdd, closedEven, closedOdd, prod_num_succ,
              Finset.prod_range_succ (fun j ↦ (((j + 1 : ℕ) : ℂ) * β + 1)) m,
              prod_den_succ_left]
            exact rec_step_odd hQ1 hM1 halg
        · have hgt : M + 1 < m + 1 := by omega
          rw [closedOdd_gt (by omega), closedEven_gt (by omega), closedOdd_gt hgt]
          ring

/-- Exact closed-form evaluation of the finite-cutoff sum over $\mathcal{A}_{n, M}$:
$\sum_{S \in \mathcal{A}_{n, M}} w_\beta(S) = \binom{M}{n}
\frac{\prod_{j=0}^{n-1}(j\beta + 1)}{\prod_{j=0}^{n-1}((M-j)\beta + 1)}$. -/
theorem cutoffEvenSum_eq {β : ℂ} {M n : ℕ}
    (hβ : ∀ k : ℕ, 1 ≤ k → k ≤ M → (k : ℂ) * β + 1 ≠ 0) :
    cutoffEvenSum β M n =
      (Nat.choose M n : ℂ) * (∏ j ∈ Finset.range n, ((j : ℂ) * β + 1)) /
        (∏ j ∈ Finset.range n, (((M - j : ℕ) : ℂ) * β + 1)) :=
  (cutoff_closed_rec β M hβ).1 n

private lemma card_le_two_mul_intervalListLength {l : List ℕ} (hl : l.SortedLT)
    (heven : Even l.length) : l.length ≤ 2 * intervalListLength l := by
  match l with
  | [] => simp
  | [x] => simp at heven
  | a :: b :: rest =>
    have hcons := List.sortedLT_cons.mp hl
    have hcons2 := List.sortedLT_cons.mp hcons.2
    have hab : a < b := hcons.1 b (by simp)
    have heven_rest : Even rest.length := by
      rcases heven with ⟨k, hk⟩
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    have ih := card_le_two_mul_intervalListLength hcons2.2 heven_rest
    rw [List.length_cons, List.length_cons, intervalListLength_cons_cons]
    omega

private lemma card_boundary_le_two_mul_length (S : IntegerSubset) :
    S.boundary.card ≤ 2 * S.length := by
  rw [IntegerSubset.length_def, ← Finset.length_sort (· ≤ ·)]
  exact card_le_two_mul_intervalListLength (Finset.sortedLT_sort S.boundary)
    (by simpa using S.even_card_boundary)

private lemma cutoffEvenSum_one_le (M n : ℕ) : (cutoffEvenSum 1 M n).re ≤ 1 := by
  have h1 : ∀ k : ℕ, 1 ≤ k → k ≤ M → (k : ℂ) * (1 : ℂ) + 1 ≠ 0 := fun k _ _ ↦ by
    norm_cast
  rw [cutoffEvenSum_eq h1]
  by_cases hn : n ≤ M
  · have hdesc : (Nat.choose M n : ℂ) * (∏ j ∈ Finset.range n, ((j : ℂ) * 1 + 1)) =
        ∏ j ∈ Finset.range n, ((M - j : ℕ) : ℂ) := by
      have hfac : ∀ k : ℕ, (∏ j ∈ Finset.range k, ((j : ℂ) * 1 + 1)) = (Nat.factorial k : ℂ) := by
        intro k
        norm_cast
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.prod_range_succ, Nat.factorial_succ, ih, mul_comm]; ring
      rw [hfac n]
      norm_cast
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    rw [hdesc]
    have hprod_re :
        ((∏ j ∈ Finset.range n, ((M - j : ℕ) : ℂ)) /
          (∏ j ∈ Finset.range n, (((M - j : ℕ) : ℂ) * 1 + 1))).re =
        (∏ j ∈ Finset.range n, ((M - j : ℕ) : ℝ)) /
          (∏ j ∈ Finset.range n, (((M - j : ℕ) : ℝ) + 1)) := by
      simp only [mul_one]
      norm_cast
      simp_rw [← Complex.ofReal_natCast]
      rw [← Complex.ofReal_div, Complex.ofReal_re]
    rw [hprod_re]
    refine div_le_one_of_le₀ ?_ ?_
    · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ by linarith
    · refine Finset.prod_nonneg fun j _ ↦ by positivity
  · have hlt : M < n := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma ascPochhammer_eval_eq_prod {S : Type*} [CommSemiring S] (n : ℕ) (x : S) :
    (_root_.ascPochhammer S n).eval x = ∏ j ∈ Finset.range n, (x + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [_root_.ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

private lemma tendsto_cutoffEvenSum {β : ℂ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) (n : ℕ) :
    Filter.Tendsto (fun M ↦ cutoffEvenSum β M n) Filter.atTop
      (nhds (Ring.choose (β⁻¹ + (n : ℂ) - 1) n)) := by
  have h_ev : ∀ᶠ M in Filter.atTop, cutoffEvenSum β M n =
      ((Nat.factorial n : ℂ)⁻¹ * ∏ j ∈ Finset.range n, ((j : ℂ) * β + 1)) *
        ∏ j ∈ Finset.range n, (((M - j : ℕ) : ℂ) / (((M - j : ℕ) : ℂ) * β + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop n] with M hMn
    rw [cutoffEvenSum_eq fun k hk _ ↦ hβ k hk]
    have hfac : (Nat.choose M n : ℂ) =
        (∏ j ∈ Finset.range n, ((M - j : ℕ) : ℂ)) * (Nat.factorial n : ℂ)⁻¹ := by
      have hne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [eq_mul_inv_iff_mul_eq₀ hne]
      norm_cast
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    rw [hfac, show ((∏ j ∈ Finset.range n, ((M - j : ℕ) : ℂ)) * (Nat.factorial n : ℂ)⁻¹) *
        (∏ j ∈ Finset.range n, ((j : ℂ) * β + 1)) /
        (∏ j ∈ Finset.range n, (((M - j : ℕ) : ℂ) * β + 1)) =
      ((Nat.factorial n : ℂ)⁻¹ * ∏ j ∈ Finset.range n, ((j : ℂ) * β + 1)) *
        ((∏ j ∈ Finset.range n, ((M - j : ℕ) : ℂ)) /
          (∏ j ∈ Finset.range n, (((M - j : ℕ) : ℂ) * β + 1))) by ring,
      ← Finset.prod_div_distrib]
  have h_fac_lim : ∀ j ∈ Finset.range n,
      Filter.Tendsto (fun M : ℕ ↦ (((M - j : ℕ) : ℂ) / (((M - j : ℕ) : ℂ) * β + 1)))
        Filter.atTop (nhds β⁻¹) := fun j _ ↦ by
    have h_inv : Filter.Tendsto (fun k : ℕ ↦ (k : ℂ) / ((k : ℂ) * β + 1))
        Filter.atTop (nhds β⁻¹) := by
      have h_eq : ∀ᶠ k : ℕ in Filter.atTop,
          (k : ℂ) / ((k : ℂ) * β + 1) = (β + ((k : ℂ))⁻¹)⁻¹ := by
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk0]
      refine Filter.Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
      have h0 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℂ))⁻¹) Filter.atTop (nhds (0 : ℂ)) := by
        have hr : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
        simp only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
          Complex.ofReal_zero] at hc
        exact hc
      have hlim : Filter.Tendsto (fun k : ℕ ↦ β + ((k : ℂ))⁻¹) Filter.atTop (nhds (β + 0)) :=
        tendsto_const_nhds.add h0
      simpa using hlim.inv₀ (by simpa using hβ0)
    exact h_inv.comp (Filter.tendsto_sub_atTop_nat j)
  have hprod_lim : Filter.Tendsto
      (fun M : ℕ ↦ ∏ j ∈ Finset.range n, (((M - j : ℕ) : ℂ) / (((M - j : ℕ) : ℂ) * β + 1)))
      Filter.atTop (nhds (∏ _j ∈ Finset.range n, β⁻¹)) :=
    tendsto_finsetProd (Finset.range n) h_fac_lim
  have htarget : ((Nat.factorial n : ℂ)⁻¹ * ∏ j ∈ Finset.range n, ((j : ℂ) * β + 1)) *
      (∏ _j ∈ Finset.range n, β⁻¹) = Ring.choose (β⁻¹ + (n : ℂ) - 1) n := by
    rw [← Ring.multichoose_eq]
    have hpoch := congrArg (fun x : ℂ ↦ (Nat.factorial n : ℂ)⁻¹ * x)
      (Ring.factorial_nsmul_multichoose_eq_ascPochhammer (β⁻¹) n)
    have hne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
      Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_eval_eq_prod] at hpoch
    rw [hpoch, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hβ0]
    ring
  rw [← htarget]
  exact Filter.Tendsto.congr' (h_ev.mono fun _ h ↦ h.symm) (tendsto_const_nhds.mul hprod_lim)

private lemma summable_weight_lengthClass (n : ℕ) :
    Summable (fun S : lengthClass n ↦ S.1.weight) := by
  refine summable_of_sum_le (fun S ↦ by
      rw [IntegerSubset.weight_def]
      exact Finset.prod_nonneg fun i _ ↦ by positivity) (c := 1) fun F ↦ ?_
  let M : ℕ := F.sup fun S ↦ S.1.boundary.sup id
  have hsub : F.image Subtype.val ⊆ boundedLengthClass n M := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨⟨S', hS'⟩, hF, rfl⟩
    rw [mem_boundedLengthClass_iff]
    refine ⟨hS', IntegerSubset.toSet_subset_Icc_iff.mpr fun i hi ↦ ?_⟩
    exact le_trans (Finset.le_sup (f := id) hi)
      (Finset.le_sup (f := fun T : lengthClass n ↦ T.1.boundary.sup id) hF)
  have hsum1 : ∑ S ∈ F, S.1.weight = ∑ S ∈ F.image Subtype.val, S.weight := by
    rw [Finset.sum_image]
    intro a _ b _ h; exact Subtype.ext h
  have hsum2 : ∑ S ∈ F.image Subtype.val, S.weight ≤
      ∑ S ∈ boundedLengthClass n M, S.weight :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ ↦ by
      rw [IntegerSubset.weight_def]
      exact Finset.prod_nonneg fun i _ ↦ by positivity
  have hre : (∑ S ∈ boundedLengthClass n M, S.weight) = (cutoffEvenSum 1 M n).re := by
    rw [cutoffEvenSum_eq_sum_boundedLengthClass]
    have hc : ∑ S ∈ boundedLengthClass n M, S.paramWeight 1 =
        ((∑ S ∈ boundedLengthClass n M, S.weight : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← S.realWeight_one, ← Complex.ofReal_one, S.paramWeight_ofReal]
    rw [hc, Complex.ofReal_re]
  linarith [cutoffEvenSum_one_le M n]

private lemma realWeight_pos_le_weight {r : ℝ} (hr : 0 < r) (S : IntegerSubset) :
    S.realWeight r ≤ (max 1 r⁻¹) ^ (2 * S.length) * S.weight := by
  let C : ℝ := max 1 r⁻¹
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCr : r⁻¹ ≤ C := le_max_right _ _
  have hfac : ∀ i : ℕ, ((i : ℝ) * r + 1)⁻¹ ≤ C * ((i : ℝ) + 1)⁻¹ := fun i ↦ by
    have hpos1 : 0 < (i : ℝ) * r + 1 := by positivity
    have hpos2 : 0 < (i : ℝ) + 1 := by positivity
    rw [inv_le_iff_one_le_mul₀ hpos1]
    have hmul : C * ((i : ℝ) + 1)⁻¹ * ((i : ℝ) * r + 1) =
        (C * ((i : ℝ) * r + 1)) / ((i : ℝ) + 1) := by ring
    rw [hmul, one_le_div hpos2]
    have hi1 : (i : ℝ) ≤ C * ((i : ℝ) * r) := by
      calc
        (i : ℝ) = ((i : ℝ) * r) * r⁻¹ := by field_simp [hr.ne']
        _ ≤ ((i : ℝ) * r) * C := mul_le_mul_of_nonneg_left hCr (by positivity)
        _ = C * ((i : ℝ) * r) := mul_comm _ _
    linarith
  calc
    S.realWeight r = ∏ i ∈ S.boundary, ((i : ℝ) * r + 1)⁻¹ := S.realWeight_def r
    _ ≤ ∏ i ∈ S.boundary, (C * ((i : ℝ) + 1)⁻¹) :=
        Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ hfac i
    _ = C ^ S.boundary.card * S.weight := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, S.weight_def]
    _ ≤ C ^ (2 * S.length) * S.weight := by
        refine mul_le_mul_of_nonneg_right ?_ ?_
        · exact pow_le_pow_right₀ hC1 (card_boundary_le_two_mul_length S)
        · rw [S.weight_def]; exact Finset.prod_nonneg fun _ _ ↦ by positivity

private lemma paramWeight_norm_le_realWeight {β : ℂ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) :
    ∃ (r K : ℝ), 0 < r ∧ 0 < K ∧
      ∀ S : IntegerSubset, ‖S.paramWeight β‖ ≤ K * S.realWeight r := by
  let r : ℝ := min 1 (‖β‖ / 2)
  have hr : 0 < r := lt_min one_pos (by positivity)
  let I₀ : ℕ := Nat.ceil (4 / ‖β‖) + 1
  have hI₀ : ∀ i : ℕ, I₀ ≤ i → (i : ℝ) * r + 1 ≤ ‖(i : ℂ) * β + 1‖ := fun i hi ↦ by
    have h4 : (4 / ‖β‖ : ℝ) ≤ I₀ := le_trans (Nat.le_ceil _) (by norm_cast; omega)
    have hi_real : (4 / ‖β‖ : ℝ) ≤ i := le_trans h4 (Nat.cast_le.mpr hi)
    have h_norm : (4 : ℝ) ≤ (i : ℝ) * ‖β‖ := by
      have := mul_le_mul_of_nonneg_right hi_real (norm_nonneg β)
      rwa [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hβ0)] at this
    have h_tri : (i : ℝ) * ‖β‖ - 1 ≤ ‖(i : ℂ) * β + 1‖ := by
      have hsub := norm_sub_norm_le ((i : ℂ) * β) (-1 : ℂ)
      simpa [sub_neg_eq_add, norm_mul] using hsub
    have h_r : r ≤ ‖β‖ / 2 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h_r (Nat.cast_nonneg (α := ℝ) i)]
  let f : ℕ → ℝ := fun i ↦ max 1 (((i : ℝ) * r + 1) / ‖(i : ℂ) * β + 1‖)
  let K : ℝ := ∏ i ∈ Finset.range I₀, f i
  have hf_ge1 : ∀ i, 1 ≤ f i := fun i ↦ le_max_left _ _
  have hK : 0 < K := Finset.prod_pos fun i _ ↦ lt_of_lt_of_le one_pos (hf_ge1 i)
  refine ⟨r, K, hr, hK, fun S ↦ ?_⟩
  have h_term : ∀ i : ℕ, ‖((i : ℂ) * β + 1)⁻¹‖ ≤
      (if i < I₀ then f i else 1) * ((i : ℝ) * r + 1)⁻¹ := fun i ↦ by
    rw [norm_inv]
    have hnz : ‖(i : ℂ) * β + 1‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      cases i with
      | zero => simp
      | succ k => exact hβ (k + 1) (by omega)
    have hpos : 0 < ‖(i : ℂ) * β + 1‖ := lt_of_le_of_ne (norm_nonneg _) hnz.symm
    have hrpos : 0 < (i : ℝ) * r + 1 := by positivity
    split_ifs with hi
    · have hle : ((i : ℝ) * r + 1) / ‖(i : ℂ) * β + 1‖ ≤ f i := le_max_right _ _
      calc
        ‖(i : ℂ) * β + 1‖⁻¹ = (((i : ℝ) * r + 1) / ‖(i : ℂ) * β + 1‖) * ((i : ℝ) * r + 1)⁻¹ := by
          field_simp [hrpos.ne', hpos.ne']
        _ ≤ f i * ((i : ℝ) * r + 1)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
    · rw [one_mul]
      exact inv_anti₀ hrpos (hI₀ i (Nat.le_of_not_lt hi))
  have h_prod : ‖S.paramWeight β‖ ≤
      (∏ i ∈ S.boundary, if i < I₀ then f i else 1) * S.realWeight r := by
    rw [IntegerSubset.paramWeight_def, norm_prod, S.realWeight_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ h_term i
  have h_K : (∏ i ∈ S.boundary, if i < I₀ then f i else 1) ≤ K := by
    calc
      (∏ i ∈ S.boundary, if i < I₀ then f i else 1)
          = ∏ i ∈ S.boundary ∩ Finset.range I₀, f i := by
            rw [← Finset.prod_filter]
            refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
            simp
      _ ≤ ∏ i ∈ Finset.range I₀, f i :=
            Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
              (fun _ _ ↦ by positivity) fun i _ _ ↦ hf_ge1 i
  exact le_trans h_prod (mul_le_mul_of_nonneg_right h_K (by
    rw [S.realWeight_def]; exact Finset.prod_nonneg fun _ _ ↦ by positivity))

private lemma summable_paramWeight_lengthClass {β : ℂ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) (n : ℕ) :
    Summable (fun S : lengthClass n ↦ S.1.paramWeight β) := by
  obtain ⟨r, K, hr, hKpos, hK⟩ := paramWeight_norm_le_realWeight hβ0 hβ
  refine Summable.of_norm_bounded (g := fun S : lengthClass n ↦
      K * ((max 1 r⁻¹) ^ (2 * n) * S.1.weight)) ?_ fun S ↦ ?_
  · exact ((summable_weight_lengthClass n).mul_left _).mul_left K
  · have h1 := hK S.1
    have h2 := realWeight_pos_le_weight hr S.1
    rw [S.2] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hKpos.le)

/-- Parameterized fixed-length super telescoping identity (`main.tex`, Equation
`\ref{eq:var-formula}` and line 199):
$\sum_{S \in \mathcal{A}_n} \prod_{i \in \partial S} \frac{1}{i\beta + 1} =
\binom{\beta^{-1} + n - 1}{n}$. -/
theorem hasSum_paramWeight_lengthClass {β : ℂ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) (n : ℕ) :
    HasSum (fun S : lengthClass n ↦ S.1.paramWeight β)
      (Ring.choose (β⁻¹ + (n : ℂ) - 1) n) := by
  have hs := summable_paramWeight_lengthClass hβ0 hβ n
  let b : ℕ → Finset (lengthClass n) := fun M ↦
    (boundedLengthClass n M).attach.map
      ⟨fun S : {S : IntegerSubset // S ∈ boundedLengthClass n M} ↦
          (⟨S.1, (mem_boundedLengthClass_iff.mp S.2).1⟩ : lengthClass n),
        fun a b h ↦ Subtype.ext (congrArg (fun x : lengthClass n ↦ x.1) h)⟩
  have hb_mono : Monotone b := by
    intro M₁ M₂ hM S hS
    simp only [b, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hS ⊢
    rcases hS with ⟨T, hT, rfl⟩
    have hT' := mem_boundedLengthClass_iff.mp hT
    refine ⟨T, mem_boundedLengthClass_iff.mpr ⟨hT'.1, hT'.2.trans ?_⟩, rfl⟩
    exact Set.Icc_subset_Icc_right (Nat.cast_le.mpr hM)
  have hb_cov : ∀ S : lengthClass n, ∃ M, S ∈ b M := fun ⟨S, hS⟩ ↦ by
    let M : ℕ := S.boundary.sup id
    refine ⟨M, ?_⟩
    simp only [b, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨S, mem_boundedLengthClass_iff.mpr ⟨hS, IntegerSubset.toSet_subset_Icc_iff.mpr
      fun i hi ↦ Finset.le_sup (f := id) hi⟩, rfl⟩
  have h_sum_eq : ∀ M, ∑ S ∈ b M, S.1.paramWeight β = cutoffEvenSum β M n := fun M ↦ by
    rw [cutoffEvenSum_eq_sum_boundedLengthClass]
    simp only [b, Finset.sum_map]
    exact Finset.sum_attach (boundedLengthClass n M) (fun S ↦ S.paramWeight β)
  have hb_top : Filter.Tendsto b Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun s ↦ ?_
    choose M hM using hb_cov
    exact ⟨s.sup M, fun k hk S hS ↦ hb_mono (le_trans (Finset.le_sup (f := M) hS) hk) (hM S)⟩
  have hlim_sum : Filter.Tendsto (fun M ↦ ∑ S ∈ b M, S.1.paramWeight β) Filter.atTop
      (nhds (∑' S : lengthClass n, S.1.paramWeight β)) :=
    hs.hasSum.comp hb_top
  simp_rw [h_sum_eq] at hlim_sum
  have heq : ∑' S : lengthClass n, S.1.paramWeight β = Ring.choose (β⁻¹ + (n : ℂ) - 1) n :=
    tendsto_nhds_unique hlim_sum (tendsto_cutoffEvenSum hβ0 hβ n)
  rw [← heq]
  exact hs.hasSum

/-- `tsum` form of `hasSum_paramWeight_lengthClass` (`main.tex`, Equation `\ref{eq:var-formula}`).
-/
theorem tsum_paramWeight_lengthClass {β : ℂ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) (n : ℕ) :
    (∑' S : lengthClass n, S.1.paramWeight β) = Ring.choose (β⁻¹ + (n : ℂ) - 1) n :=
  (hasSum_paramWeight_lengthClass hβ0 hβ n).tsum_eq

/-- Real-valued fixed-length super telescoping identity
(`main.tex`, Equation `\ref{eq:var-formula}`). -/
theorem hasSum_realWeight_lengthClass {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℝ) * β + 1 ≠ 0) (n : ℕ) :
    HasSum (fun S : lengthClass n ↦ S.1.realWeight β) (Ring.choose (β⁻¹ + (n : ℝ) - 1) n) := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0
  have hβci : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * (β : ℂ) + 1 ≠ 0 := fun i hi ↦ by
    have := hβ i hi
    exact_mod_cast this
  have hc := hasSum_paramWeight_lengthClass hβc hβci n
  have hcast : Ring.choose ((β : ℂ)⁻¹ + (n : ℂ) - 1) n =
      ((Ring.choose (β⁻¹ + (n : ℝ) - 1) n : ℝ) : ℂ) := by
    rw [Complex.ofReal_choose]; push_cast; rfl
  rw [hcast] at hc
  have hc' : HasSum (fun S : lengthClass n ↦ ((S.1.realWeight β : ℝ) : ℂ))
      ((Ring.choose (β⁻¹ + (n : ℝ) - 1) n : ℝ) : ℂ) := by
    simpa [IntegerSubset.paramWeight_ofReal] using hc
  exact Complex.hasSum_ofReal.mp hc'

/-- For $\beta = 1$ and every $n \in \mathbb{N}$, $\sum_{S \in \mathcal{A}_n} w(S) = 1$
(`main.tex:96-100`). -/
theorem hasSum_weight_lengthClass (n : ℕ) :
    HasSum (fun S : lengthClass n ↦ S.1.weight) 1 := by
  have h := hasSum_realWeight_lengthClass (β := 1) one_ne_zero (fun i _ ↦ by positivity) n
  have hchoose : Ring.choose ((1 : ℝ)⁻¹ + (n : ℝ) - 1) n = 1 := by
    rw [inv_one, add_comm, add_sub_assoc, sub_self, add_zero, Ring.choose_natCast,
      Nat.choose_self, Nat.cast_one]
  rw [hchoose] at h
  simpa [IntegerSubset.realWeight_one] using h

private lemma summable_superTelescoping {β x : ℂ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) (hx : ‖x‖ < 1) :
    Summable (fun S : IntegerSubset ↦ S.paramWeight β * x ^ S.length) := by
  obtain ⟨r, K, hr, hK, hbound⟩ := paramWeight_norm_le_realWeight hβ0 hβ
  have hr_pos : ∀ i : ℕ, 1 ≤ i → (i : ℝ) * r + 1 ≠ 0 := fun i _ ↦ by positivity
  have hbin : HasSum (fun n : ℕ ↦ (Ring.choose (r⁻¹ + (n : ℝ) - 1) n) * ‖x‖ ^ n)
      (1 / (1 - ‖x‖) ^ r⁻¹) := by
    have hps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero r⁻¹).hasSum
      (y := ‖x‖) (by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_of_nonneg (norm_nonneg x),
          ENNReal.ofReal_lt_one]
        exact hx)
    simpa [zero_add, smul_eq_mul, mul_comm (‖x‖ ^ _)] using hps
  have hreal_sum : Summable (fun S : IntegerSubset ↦ S.realWeight r * ‖x‖ ^ S.length) := by
    refine summable_of_sum_le (fun S ↦ mul_nonneg (by
        rw [S.realWeight_def]; exact Finset.prod_nonneg fun _ _ ↦ by positivity)
      (pow_nonneg (norm_nonneg _) _)) (c := 1 / (1 - ‖x‖) ^ r⁻¹) fun F ↦ ?_
    let N : ℕ := F.sup IntegerSubset.length + 1
    have hrhs : (∑ n ∈ Finset.range N,
          ∑ S ∈ F.filter (fun S ↦ S.length = n), S.realWeight r * ‖x‖ ^ n) =
        ∑ n ∈ Finset.range N,
          ∑ S ∈ F.filter (fun S ↦ S.length = n), S.realWeight r * ‖x‖ ^ S.length :=
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun S hS ↦ by
        rw [(Finset.mem_filter.mp hS).2]
    have hF_split : ∑ S ∈ F, S.realWeight r * ‖x‖ ^ S.length =
        ∑ n ∈ Finset.range N,
          ∑ S ∈ F.filter (fun S ↦ S.length = n), S.realWeight r * ‖x‖ ^ n := by
      rw [hrhs, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun S _ ↦ rfl
        ext S
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hS
          exact ⟨S.length, Nat.lt_succ_of_le (Finset.le_sup hS), hS, rfl⟩
        · rintro ⟨_, _, hS, _⟩; exact hS
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro S hSa hSb
        exact hab ((Finset.mem_filter.mp hSa).2.symm.trans (Finset.mem_filter.mp hSb).2)
    rw [hF_split]
    have h_each : ∀ n ∈ Finset.range N,
        (∑ S ∈ F.filter (fun S ↦ S.length = n), S.realWeight r * ‖x‖ ^ n) ≤
          Ring.choose (r⁻¹ + (n : ℝ) - 1) n * ‖x‖ ^ n := fun n _ ↦ by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
      have hs_r := hasSum_realWeight_lengthClass hr.ne' hr_pos n
      let Fn : Finset (lengthClass n) := (F.filter (fun S ↦ S.length = n)).attach.map
        ⟨fun S : {S : IntegerSubset // S ∈ F.filter (fun S ↦ S.length = n)} ↦
            (⟨S.1, mem_lengthClass_iff.mpr (Finset.mem_filter.mp S.2).2⟩ : lengthClass n),
          fun a b h ↦ Subtype.ext (congrArg (fun y : lengthClass n ↦ y.1) h)⟩
      have h_eq : ∑ S ∈ F.filter (fun S ↦ S.length = n), S.realWeight r =
          ∑ S ∈ Fn, S.1.realWeight r := by
        dsimp only [Fn]
        rw [Finset.sum_map]
        exact (Finset.sum_attach (F.filter (fun S ↦ S.length = n))
          (fun S : IntegerSubset ↦ S.realWeight r)).symm
      rw [h_eq]
      exact (hs_r.summable.sum_le_tsum Fn (fun S _ ↦ by
        rw [S.1.realWeight_def]; exact Finset.prod_nonneg fun _ _ ↦ by positivity)).trans
        hs_r.tsum_eq.le
    exact (Finset.sum_le_sum h_each).trans
      ((hbin.summable.sum_le_tsum (Finset.range N) (fun n _ ↦ by
        refine mul_nonneg ?_ (pow_nonneg (norm_nonneg _) _)
        have hs_r := hasSum_realWeight_lengthClass hr.ne' hr_pos n
        rw [← hs_r.tsum_eq]
        exact tsum_nonneg fun S ↦ by
          rw [S.1.realWeight_def]; exact Finset.prod_nonneg fun _ _ ↦ by positivity)).trans
        hbin.tsum_eq.le)
  refine Summable.of_norm_bounded
    (g := fun S : IntegerSubset ↦ K * (S.realWeight r * ‖x‖ ^ S.length))
    (hreal_sum.mul_left K) fun S ↦ ?_
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound S) (pow_nonneg (norm_nonneg _) _)

/-- **Super telescoping formula** (`main.tex`, Theorem `\ref{thm:supertel}` / Equation
`\ref{eq:super_tel}`):
$\sum_{S \in \mathcal{A}} \left(\prod_{i \in \partial S} \frac{1}{i\beta + 1}\right) x^{|S|} =
(1 - x)^{-1/\beta}$. -/
theorem hasSum_superTelescoping {β x : ℂ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) (hx : ‖x‖ < 1) :
    HasSum (fun S : IntegerSubset ↦ S.paramWeight β * x ^ S.length)
      (1 / (1 - x) ^ (β⁻¹)) := by
  have hs := summable_superTelescoping hβ0 hβ hx
  have hsigma := hs.hasSum.tsum_fiberwise IntegerSubset.length
  have h_fiber : ∀ n : ℕ,
      (∑' S : ↑(IntegerSubset.length ⁻¹' {n}), S.1.paramWeight β * x ^ S.1.length) =
        Ring.choose (β⁻¹ + (n : ℂ) - 1) n * x ^ n := fun n ↦ by
    change (∑' S : lengthClass n, S.1.paramWeight β * x ^ S.1.length) = _
    have h_eq : (fun S : lengthClass n ↦ S.1.paramWeight β * x ^ S.1.length) =
        fun S : lengthClass n ↦ S.1.paramWeight β * x ^ n := by
      ext S; rw [S.2]
    rw [h_eq, tsum_mul_right, tsum_paramWeight_lengthClass hβ0 hβ n]
  have hbin : HasSum (fun n : ℕ ↦ Ring.choose (β⁻¹ + (n : ℂ) - 1) n * x ^ n)
      (1 / (1 - x) ^ (β⁻¹)) := by
    have hps := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero β⁻¹).hasSum
      (y := x) (by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff]
        exact hx)
    simpa [zero_add, smul_eq_mul, mul_comm (x ^ _)] using hps
  simp_rw [h_fiber] at hsigma
  have heq : ∑' S : IntegerSubset, S.paramWeight β * x ^ S.length = 1 / (1 - x) ^ (β⁻¹) :=
    tendsto_nhds_unique hsigma.tendsto_sum_nat hbin.tendsto_sum_nat
  rw [← heq]
  exact hs.hasSum

/-- `tsum` form of Theorem `thm:supertel` (`main.tex`, Equation `\ref{eq:super_tel}`). -/
theorem tsum_superTelescoping {β x : ℂ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) (hx : ‖x‖ < 1) :
    (∑' S : IntegerSubset, S.paramWeight β * x ^ S.length) = 1 / (1 - x) ^ (β⁻¹) :=
  (hasSum_superTelescoping hβ0 hβ hx).tsum_eq

/-- Real-valued **Super telescoping formula** (`main.tex`, Theorem `\ref{thm:supertel}`):
for real $\beta \neq 0$ (avoiding $-1/i$) and $|x| < 1$,
$\sum_{S \in \mathcal{A}} w_\beta(S) x^{|S|} = (1 - x)^{-1/\beta}$. -/
theorem hasSum_superTelescoping_real {β x : ℝ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℝ) * β + 1 ≠ 0) (hx : |x| < 1) :
    HasSum (fun S : IntegerSubset ↦ S.realWeight β * x ^ S.length)
      (1 / (1 - x) ^ (β⁻¹)) := by
  have h1x : 0 < 1 - x := by linarith [abs_lt.mp hx]
  have hc := hasSum_superTelescoping (β := (β : ℂ)) (x := (x : ℂ))
    (Complex.ofReal_ne_zero.mpr hβ0)
    (fun i hi ↦ by have := hβ i hi; exact_mod_cast this)
    (by simpa [Complex.norm_real] using hx)
  have hcast : (1 : ℂ) / (1 - (x : ℂ)) ^ ((β : ℂ)⁻¹) = ((1 / (1 - x) ^ (β⁻¹) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
      ← Complex.ofReal_cpow h1x.le, ← Complex.ofReal_div]
  rw [hcast] at hc
  have hc' : HasSum (fun S : IntegerSubset ↦ ((S.realWeight β * x ^ S.length : ℝ) : ℂ))
      ((1 / (1 - x) ^ (β⁻¹) : ℝ) : ℂ) := by
    simpa [IntegerSubset.paramWeight_ofReal] using hc
  exact Complex.hasSum_ofReal.mp hc'

/-- Normalized density weight at $S \in \mathcal{A}$ (`main.tex`, Equation
`\ref{eq:measure-super-telescop}`): $(1 - x)^{1/\beta} w_\beta(S) x^{|S|}$. -/
@[expose] noncomputable def superTelescopingWeight (β x : ℝ) (S : IntegerSubset) : ℝ :=
  (1 - x) ^ (β⁻¹) * (S.realWeight β * x ^ S.length)

/-- Definitional unfolding of `superTelescopingWeight`. -/
theorem superTelescopingWeight_def (β x : ℝ) (S : IntegerSubset) :
    superTelescopingWeight β x S = (1 - x) ^ (β⁻¹) * (S.realWeight β * x ^ S.length) := rfl

/-- Nonnegativity of `superTelescopingWeight` for $0 \le x < 1$. -/
theorem superTelescopingWeight_nonneg {β x : ℝ} (hβ : 0 < β) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (S : IntegerSubset) : 0 ≤ superTelescopingWeight β x S := by
  rw [superTelescopingWeight]
  refine mul_nonneg (Real.rpow_nonneg (by linarith) _) (mul_nonneg ?_ (pow_nonneg hx0 _))
  rw [S.realWeight_def]
  exact Finset.prod_nonneg fun i _ ↦ by positivity

/-- Total normalized weight sums to `1` for all real $|x| < 1$ and $\beta \notin \{0\} \cup
\{-1/i : i \ge 1\}$. -/
theorem hasSum_superTelescopingWeight {β x : ℝ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℝ) * β + 1 ≠ 0) (hx : |x| < 1) :
    HasSum (superTelescopingWeight β x) 1 := by
  have h1x : 0 < 1 - x := by linarith [abs_lt.mp hx]
  have hpow_ne : (1 - x) ^ (β⁻¹) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
  have h := (hasSum_superTelescoping_real hβ0 hβ hx).mul_left ((1 - x) ^ (β⁻¹))
  have h1 : superTelescopingWeight β x =
      fun S ↦ (1 - x) ^ (β⁻¹) * (S.realWeight β * x ^ S.length) := rfl
  have h2 : (1 - x) ^ (β⁻¹) * (1 / (1 - x) ^ (β⁻¹)) = 1 := by
    rw [one_div, mul_inv_cancel₀ hpow_ne]
  rw [h2] at h
  exact h

/-- Counterexample showing `superTelescopingWeight` is negative for $x \in (-1, 0)$ (e.g.
$x = -1/2$, $\beta = 1$, $S = [0, 1]$), so Equation `\ref{eq:measure-super-telescop}` yields a
probability measure only on $0 \le x < 1$ (`main.tex:213-217`). -/
theorem superTelescopingWeight_neg_witness :
    superTelescopingWeight 1 (-1 / 2) (IntegerSubset.unitInterval 0) < 0 := by
  rw [superTelescopingWeight, IntegerSubset.length_unitInterval, IntegerSubset.realWeight_one,
    IntegerSubset.weight_def, IntegerSubset.boundary_unitInterval, Finset.prod_pair (by omega)]
  norm_num

/-- Normalized probability measure on `IntegerSubset` (`main.tex`, Equation
`\ref{eq:measure-super-telescop}`). -/
@[expose] noncomputable def superTelescopingMeasure (β x : ℝ) : Measure IntegerSubset :=
  Measure.sum (fun S : IntegerSubset ↦
    ENNReal.ofReal (superTelescopingWeight β x S) • Measure.dirac S)

/-- Definitional unfolding of `superTelescopingMeasure`. -/
theorem superTelescopingMeasure_def (β x : ℝ) :
    superTelescopingMeasure β x =
      Measure.sum (fun S : IntegerSubset ↦
        ENNReal.ofReal (superTelescopingWeight β x S) • Measure.dirac S) := rfl

/-- `superTelescopingMeasure` is a probability measure for $0 < \beta$ and $0 \le x < 1$. -/
theorem isProbabilityMeasure_superTelescopingMeasure {β x : ℝ} (hβ : 0 < β) (hx0 : 0 ≤ x)
    (hx1 : x < 1) : IsProbabilityMeasure (superTelescopingMeasure β x) := by
  refine ⟨?_⟩
  rw [superTelescopingMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hsum : HasSum (superTelescopingWeight β x) 1 :=
    hasSum_superTelescopingWeight hβ.ne' (fun i _ ↦ by positivity) (abs_lt.mpr ⟨by linarith, hx1⟩)
  have htsum : (∑' S : IntegerSubset, ENNReal.ofReal (superTelescopingWeight β x S)) =
      ENNReal.ofReal (∑' S : IntegerSubset, superTelescopingWeight β x S) :=
    (ENNReal.ofReal_tsum_of_nonneg (superTelescopingWeight_nonneg hβ hx0 hx1)
      hsum.summable).symm
  simpa [Measure.dirac_apply' _ MeasurableSet.univ, mul_one, hsum.tsum_eq] using htsum

end Papers.arxiv_2108_07770
