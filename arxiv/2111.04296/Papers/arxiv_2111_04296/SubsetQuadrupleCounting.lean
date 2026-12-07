module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Yaskov, "Marchenko-Pastur law for a
   random tensor model", arXiv:2111.04296, https://arxiv.org/abs/2111.04296, DOI:
   https://doi.org/10.1214/23-ecp527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04296.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.Perm.Basic

/-!
# Subset Quadruple Counting for the Random Tensor Model (`arXiv:2111.04296`)

This module formalizes the combinatorial quadruple-counting definitions and upper bound underlying
the off-diagonal quadratic-form variance estimate for the symmetric random tensor model in Yaskov
(*Electron. Commun. Probab.* **28**, 2023, `arXiv:2111.04296`).

For `i, j, k, l ∈ [n]_d`, we define the exact coverage multiplicity `coverCount`, the multiplicity
level sets `Λ_c(i, j, k, l)` (`lambdaSet`), the quadruple family `Γ(s, t)` (`quadrupleSet`), its
`(i, j)`-fibers (`quadrupleSlice`), and their common cardinality `γ(s, t)` (`gammaCount`) via
`Equiv.Perm (Fin n)` symmetry, then establish the exact combinatorial sum formula and the upper
bound of Lemma 3.1.

## Main declarations

* `Papers.arxiv_2111_04296.coverCount`: multiplicity of `α ∈ Fin n` across `i, j, k, l ∈ [n]_d`.
* `Papers.arxiv_2111_04296.lambdaSet`: level set `Λ_c(i, j, k, l)` of elements covered with
  exact multiplicity `c`.
* `Papers.arxiv_2111_04296.quadrupleSet`: quadruple set `Γ(s, t) ⊆ [n]_d^4`.
* `Papers.arxiv_2111_04296.quadrupleSlice`: fiber `{(k, l) : (i, j, k, l) ∈ Γ(s, t)}`.
* `Papers.arxiv_2111_04296.gammaCount`: common fiber cardinality `γ(s, t)`.
* `Papers.arxiv_2111_04296.card_quadrupleSlice_eq_gammaCount`: `Equiv.Perm (Fin n)` invariance
  showing every `(i, j)`-fiber with `|i ∩ j| = t` has cardinality `γ(s, t)`.
* `Papers.arxiv_2111_04296.card_quadrupleSet_eq`: fiber-counting identity for `|Γ(s, t)|`.
* `Papers.arxiv_2111_04296.lemma_3_1`: upper bound on `γ(s, t)` (Lemma 3.1).

## Source correspondence

* `main.tex`:
  * Multiplicity sets `Λ_c`, quadruple family `Γ(s, t)`, and fiber cardinality `γ(s, t)`
    (lines 190–200): `coverCount`, `lambdaSet`, `quadrupleSet`, `quadrupleSlice`, `gammaCount`,
    `symmetricTensorVector_mul_four_eq_prod_lambdaSet`, `card_quadrupleSlice_eq_gammaCount`,
    `card_quadrupleSet_eq`, `sum_quadrupleSet_fst_eq`.
  * Lemma 3.1 (lines 203–205) and its proof (equation (15), lines 422–459):
    `gammaCount_eq_sum`, `lemma_3_1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_04296

/-! ### Coverage multiplicities, level sets `Λ_c`, `Γ(s, t)`, slices, and `γ(s, t)` -/

/-- Number of subsets among `i, j, k, l ∈ [n]_d` that contain `α ∈ Fin n`. -/
def coverCount {n d : ℕ} (i j k l : tensorProductIndex n d) (α : Fin n) : ℕ :=
  (if α ∈ i.1 then 1 else 0) + (if α ∈ j.1 then 1 else 0) +
    (if α ∈ k.1 then 1 else 0) + (if α ∈ l.1 then 1 else 0)

lemma coverCount_def {n d : ℕ} (i j k l : tensorProductIndex n d) :
    coverCount i j k l = fun α ↦
      (if α ∈ i.1 then 1 else 0) + (if α ∈ j.1 then 1 else 0) +
        (if α ∈ k.1 then 1 else 0) + (if α ∈ l.1 then 1 else 0) := by rfl

@[simp]
lemma coverCount_apply {n d : ℕ} (i j k l : tensorProductIndex n d) (α : Fin n) :
    coverCount i j k l α =
      (if α ∈ i.1 then 1 else 0) + (if α ∈ j.1 then 1 else 0) +
        (if α ∈ k.1 then 1 else 0) + (if α ∈ l.1 then 1 else 0) := by rfl

/-- Set `Λ_c(i, j, k, l)` of indices `α ∈ Fin n` covered with exact multiplicity `c` among
`i, j, k, l ∈ [n]_d`. -/
def lambdaSet {n d : ℕ} (c : ℕ) (i j k l : tensorProductIndex n d) : Finset (Fin n) :=
  Finset.univ.filter fun α ↦ coverCount i j k l α = c

lemma lambdaSet_def {n d : ℕ} (c : ℕ) (i j k l : tensorProductIndex n d) :
    lambdaSet c i j k l = Finset.univ.filter fun α ↦ coverCount i j k l α = c := by rfl

@[simp]
lemma mem_lambdaSet {n d c : ℕ} {i j k l : tensorProductIndex n d} {α : Fin n} :
    α ∈ lambdaSet c i j k l ↔ coverCount i j k l α = c := by simp [lambdaSet_def]

/-- For nonzero multiplicity `c`, `Λ_c(i, j, k, l)` coincides with the subset of
`i ∪ j ∪ k ∪ l` of exact coverage multiplicity `c`. -/
lemma lambdaSet_eq_union_filter {n d c : ℕ} (hc : c ≠ 0) (i j k l : tensorProductIndex n d) :
    lambdaSet c i j k l = (i.1 ∪ j.1 ∪ k.1 ∪ l.1).filter fun α ↦ coverCount i j k l α = c := by
  ext α
  simp only [mem_lambdaSet, Finset.mem_filter, Finset.mem_union]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨⟨hi, hj⟩, hk⟩, hl⟩
  exact hc (h.symm.trans (by simp [hi, hj, hk, hl]))

/-- Quadruple set `Γ(s, t)` of tuples `(i, j, k, l) ∈ [n]_d^4` satisfying `|i ∩ j| = |k ∩ l| = t`,
`|Λ_1(i, j, k, l)| = 0`, and `|Λ_3(i, j, k, l)| + 2 |Λ_4(i, j, k, l)| = 2 s`. -/
def quadrupleSet (n d s t : ℕ) :
    Finset (tensorProductIndex n d × tensorProductIndex n d ×
      tensorProductIndex n d × tensorProductIndex n d) :=
  Finset.univ.filter fun q ↦
    (q.1.1 ∩ q.2.1.1).card = t ∧
    (q.2.2.1.1 ∩ q.2.2.2.1).card = t ∧
    (lambdaSet 1 q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
    (lambdaSet 3 q.1 q.2.1 q.2.2.1 q.2.2.2).card +
      2 * (lambdaSet 4 q.1 q.2.1 q.2.2.1 q.2.2.2).card = 2 * s

lemma quadrupleSet_def (n d s t : ℕ) :
    quadrupleSet n d s t =
      Finset.univ.filter fun q ↦
        (q.1.1 ∩ q.2.1.1).card = t ∧
        (q.2.2.1.1 ∩ q.2.2.2.1).card = t ∧
        (lambdaSet 1 q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (lambdaSet 3 q.1 q.2.1 q.2.2.1 q.2.2.2).card +
          2 * (lambdaSet 4 q.1 q.2.1 q.2.2.1 q.2.2.2).card = 2 * s := by rfl

@[simp]
lemma mem_quadrupleSet {n d s t : ℕ}
    {q : tensorProductIndex n d × tensorProductIndex n d ×
      tensorProductIndex n d × tensorProductIndex n d} :
    q ∈ quadrupleSet n d s t ↔
      (q.1.1 ∩ q.2.1.1).card = t ∧
      (q.2.2.1.1 ∩ q.2.2.2.1).card = t ∧
      (lambdaSet 1 q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
      (lambdaSet 3 q.1 q.2.1 q.2.2.1 q.2.2.2).card +
        2 * (lambdaSet 4 q.1 q.2.1 q.2.2.1 q.2.2.2).card = 2 * s := by simp [quadrupleSet_def]

lemma mk_mem_quadrupleSet {n d s t : ℕ} {i j k l : tensorProductIndex n d} :
    (i, j, k, l) ∈ quadrupleSet n d s t ↔
      (i.1 ∩ j.1).card = t ∧
      (k.1 ∩ l.1).card = t ∧
      (lambdaSet 1 i j k l).card = 0 ∧
      (lambdaSet 3 i j k l).card + 2 * (lambdaSet 4 i j k l).card = 2 * s := by simp

/-- Fiber `{(k, l) ∈ [n]_d^2 : (i, j, k, l) ∈ Γ(s, t)}` over a fixed pair `(i, j) ∈ [n]_d^2`. -/
def quadrupleSlice {n d : ℕ} (i j : tensorProductIndex n d) (s t : ℕ) :
    Finset (tensorProductIndex n d × tensorProductIndex n d) :=
  Finset.univ.filter fun p ↦
    (i.1 ∩ j.1).card = t ∧
    (p.1.1 ∩ p.2.1).card = t ∧
    (lambdaSet 1 i j p.1 p.2).card = 0 ∧
    (lambdaSet 3 i j p.1 p.2).card + 2 * (lambdaSet 4 i j p.1 p.2).card = 2 * s

lemma quadrupleSlice_def {n d : ℕ} (i j : tensorProductIndex n d) (s t : ℕ) :
    quadrupleSlice i j s t =
      Finset.univ.filter fun p ↦
        (i.1 ∩ j.1).card = t ∧
        (p.1.1 ∩ p.2.1).card = t ∧
        (lambdaSet 1 i j p.1 p.2).card = 0 ∧
        (lambdaSet 3 i j p.1 p.2).card + 2 * (lambdaSet 4 i j p.1 p.2).card = 2 * s := by rfl

@[simp]
lemma mem_quadrupleSlice {n d : ℕ} {i j : tensorProductIndex n d} {s t : ℕ}
    {p : tensorProductIndex n d × tensorProductIndex n d} :
    p ∈ quadrupleSlice i j s t ↔ (i, j, p.1, p.2) ∈ quadrupleSet n d s t := by
  simp [quadrupleSlice_def, quadrupleSet_def]

lemma mk_mem_quadrupleSlice {n d : ℕ} {i j k l : tensorProductIndex n d} {s t : ℕ} :
    (k, l) ∈ quadrupleSlice i j s t ↔ (i, j, k, l) ∈ quadrupleSet n d s t := by
  rw [mem_quadrupleSlice]

/-- Common cardinality `γ(s, t)` of the fiber `quadrupleSlice i j s t` across all pairs
`(i, j) ∈ [n]_d^2` satisfying `|i ∩ j| = t`, equal to `0` if no such pair exists. -/
def gammaCount (n d s t : ℕ) : ℕ :=
  if h : ∃ p : tensorProductIndex n d × tensorProductIndex n d, (p.1.1 ∩ p.2.1).card = t then
    (quadrupleSlice h.choose.1 h.choose.2 s t).card
  else 0

lemma gammaCount_def (n d s t : ℕ) :
    gammaCount n d s t =
      if h : ∃ p : tensorProductIndex n d × tensorProductIndex n d, (p.1.1 ∩ p.2.1).card = t then
        (quadrupleSlice h.choose.1 h.choose.2 s t).card
      else 0 := by rfl

/-! ### Basic multiplicity, parity, product factorization, and symmetry properties -/

lemma coverCount_le_four {n d : ℕ} (i j k l : tensorProductIndex n d) (α : Fin n) :
    coverCount i j k l α ≤ 4 := by rw [coverCount_apply]; split_ifs <;> omega

lemma disjoint_lambdaSet {n d c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) (i j k l : tensorProductIndex n d) :
    Disjoint (lambdaSet c₁ i j k l) (lambdaSet c₂ i j k l) := by
  rw [Finset.disjoint_left]
  exact fun _ h₁ h₂ ↦ hne ((mem_lambdaSet.1 h₁).symm.trans (mem_lambdaSet.1 h₂))

private lemma sum_ite_mem_index {n d : ℕ} (i : tensorProductIndex n d) :
    (∑ α : Fin n, if α ∈ i.1 then (1 : ℕ) else 0) = d := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.card_eq_sum_ones, i.2]

lemma sum_coverCount {n d : ℕ} (i j k l : tensorProductIndex n d) :
    (∑ α : Fin n, coverCount i j k l α) = 4 * d := by
  simp only [coverCount_apply, Finset.sum_add_distrib, sum_ite_mem_index]; omega

/-- Total multiplicity identity `|Λ_1| + 2 |Λ_2| + 3 |Λ_3| + 4 |Λ_4| = 4 d` for
`i, j, k, l ∈ [n]_d`. -/
lemma card_lambdaSet_weighted_sum {n d : ℕ} (i j k l : tensorProductIndex n d) :
    (lambdaSet 1 i j k l).card + 2 * (lambdaSet 2 i j k l).card +
      3 * (lambdaSet 3 i j k l).card + 4 * (lambdaSet 4 i j k l).card = 4 * d := by
  have hmaps : ∀ α ∈ (Finset.univ : Finset (Fin n)), coverCount i j k l α ∈ Finset.range 5 :=
    fun α _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (coverCount_le_four i j k l α))
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun α ↦ coverCount i j k l α)
  have hstep : ∀ c : ℕ,
      (∑ α ∈ Finset.univ.filter (fun α ↦ coverCount i j k l α = c), coverCount i j k l α) =
        c * (lambdaSet c i j k l).card := fun c ↦ by
    rw [← lambdaSet_def, Finset.sum_congr rfl fun _ hα ↦ mem_lambdaSet.1 hα, Finset.sum_const,
      smul_eq_mul, mul_comm]
  simp only [hstep, Finset.sum_range_succ, Finset.sum_range_zero, zero_mul, one_mul, zero_add,
    sum_coverCount] at hfib
  omega

/-- When `|Λ_1(i, j, k, l)| = 0`, the cardinality `|Λ_3(i, j, k, l)|` is even. -/
lemma even_card_lambdaSet_three {n d : ℕ} {i j k l : tensorProductIndex n d}
    (h1 : (lambdaSet 1 i j k l).card = 0) :
    Even (lambdaSet 3 i j k l).card := by
  have hsum := card_lambdaSet_weighted_sum i j k l
  rw [Nat.even_iff]; omega

/-- Equivalence of the defining relation of `Γ(s, t)` with `|Λ_3| / 2 + |Λ_4| = s`. -/
lemma mem_quadrupleSet_iff_div {n d s t : ℕ} {i j k l : tensorProductIndex n d} :
    (i, j, k, l) ∈ quadrupleSet n d s t ↔
      (i.1 ∩ j.1).card = t ∧
      (k.1 ∩ l.1).card = t ∧
      (lambdaSet 1 i j k l).card = 0 ∧
      (lambdaSet 3 i j k l).card / 2 + (lambdaSet 4 i j k l).card = s := by
  rw [mk_mem_quadrupleSet]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun h1 ↦ ?_
  have heven : (lambdaSet 3 i j k l).card % 2 = 0 := Nat.even_iff.1 (even_card_lambdaSet_three h1)
  omega

/-- Factorization of a product of four symmetric tensor entries `x_i x_j x_k x_l` over the
multiplicity level sets `Λ_1, Λ_2, Λ_3, Λ_4`. -/
theorem symmetricTensorVector_mul_four_eq_prod_lambdaSet {n d : ℕ} (X : Fin n → ℝ)
    (i j k l : tensorProductIndex n d) :
    symmetricTensorVector X i * symmetricTensorVector X j *
        symmetricTensorVector X k * symmetricTensorVector X l =
      (∏ α ∈ lambdaSet 1 i j k l, X α) *
      (∏ β ∈ lambdaSet 2 i j k l, X β ^ 2) *
      (∏ γ ∈ lambdaSet 3 i j k l, X γ ^ 3) *
      (∏ δ ∈ lambdaSet 4 i j k l, X δ ^ 4) := by
  have hsingle : ∀ m : tensorProductIndex n d,
      symmetricTensorVector X m = ∏ α : Fin n, X α ^ (if α ∈ m.1 then 1 else 0) := fun m ↦ by
    rw [symmetricTensorVector_apply, ← Finset.univ_inter m.1, ← Finset.prod_ite_mem]
    exact Finset.prod_congr rfl fun α _ ↦ by by_cases hα : α ∈ m.1 <;> simp [hα]
  rw [hsingle i, hsingle j, hsingle k, hsingle l]
  simp only [← Finset.prod_mul_distrib, ← pow_add, ← coverCount_apply]
  have hmaps : ∀ α ∈ (Finset.univ : Finset (Fin n)), coverCount i j k l α ∈ Finset.range 5 :=
    fun α _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (coverCount_le_four i j k l α))
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hstep : ∀ c : ℕ,
      (∏ α ∈ Finset.univ.filter (fun α ↦ coverCount i j k l α = c),
        X α ^ coverCount i j k l α) = ∏ α ∈ lambdaSet c i j k l, X α ^ c := fun c ↦ by
    rw [← lambdaSet_def]
    exact Finset.prod_congr rfl fun α hα ↦ by rw [mem_lambdaSet.1 hα]
  simp only [hstep, Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, Finset.prod_const_one,
    pow_one, one_mul]

lemma coverCount_swap_pairs {n d : ℕ} (i j k l : tensorProductIndex n d) (α : Fin n) :
    coverCount k l i j α = coverCount i j k l α := by simp only [coverCount_apply]; omega

lemma lambdaSet_swap_pairs {n d c : ℕ} (i j k l : tensorProductIndex n d) :
    lambdaSet c k l i j = lambdaSet c i j k l := by
  ext α; simp only [mem_lambdaSet, coverCount_swap_pairs]

lemma swap_mem_quadrupleSet {n d s t : ℕ} {i j k l : tensorProductIndex n d} :
    (k, l, i, j) ∈ quadrupleSet n d s t ↔ (i, j, k, l) ∈ quadrupleSet n d s t := by
  simp only [mk_mem_quadrupleSet, lambdaSet_swap_pairs]; tauto

/-! ### Permutation symmetry and fiber counting (`card_quadrupleSlice_eq_gammaCount`) -/

private def permIndex {n d : ℕ} (σ : Equiv.Perm (Fin n)) (i : tensorProductIndex n d) :
    tensorProductIndex n d :=
  ⟨i.1.map σ.toEmbedding, by rw [Finset.card_map, i.2]⟩

private lemma mem_permIndex_iff {n d : ℕ} (σ : Equiv.Perm (Fin n)) (i : tensorProductIndex n d)
    (α : Fin n) : σ α ∈ (permIndex σ i).1 ↔ α ∈ i.1 := by simp [permIndex]

private lemma permIndex_symm_apply {n d : ℕ} (σ : Equiv.Perm (Fin n))
    (i : tensorProductIndex n d) : permIndex σ.symm (permIndex σ i) = i := by
  apply Subtype.ext; ext α; simp [permIndex]

private lemma permIndex_apply_symm {n d : ℕ} (σ : Equiv.Perm (Fin n))
    (i : tensorProductIndex n d) : permIndex σ (permIndex σ.symm i) = i := by
  apply Subtype.ext; ext α; simp [permIndex]

private lemma card_inter_permIndex {n d : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : tensorProductIndex n d) :
    ((permIndex σ i).1 ∩ (permIndex σ j).1).card = (i.1 ∩ j.1).card := by
  have heq : (permIndex σ i).1 ∩ (permIndex σ j).1 = (i.1 ∩ j.1).map σ.toEmbedding := by
    ext β; obtain ⟨α, rfl⟩ := σ.surjective β; simp [permIndex]
  rw [heq, Finset.card_map]

private lemma coverCount_permIndex {n d : ℕ} (σ : Equiv.Perm (Fin n))
    (i j k l : tensorProductIndex n d) (α : Fin n) :
    coverCount (permIndex σ i) (permIndex σ j) (permIndex σ k) (permIndex σ l) (σ α) =
      coverCount i j k l α := by simp only [coverCount_apply, mem_permIndex_iff]

private lemma card_lambdaSet_permIndex {n d c : ℕ} (σ : Equiv.Perm (Fin n))
    (i j k l : tensorProductIndex n d) :
    (lambdaSet c (permIndex σ i) (permIndex σ j) (permIndex σ k) (permIndex σ l)).card =
      (lambdaSet c i j k l).card := by
  have heq : lambdaSet c (permIndex σ i) (permIndex σ j) (permIndex σ k) (permIndex σ l) =
      (lambdaSet c i j k l).map σ.toEmbedding := by
    ext β; obtain ⟨α, rfl⟩ := σ.surjective β; rw [mem_lambdaSet, coverCount_permIndex]; simp
  rw [heq, Finset.card_map]

private lemma mem_quadrupleSet_permIndex {n d s t : ℕ} (σ : Equiv.Perm (Fin n))
    (i j k l : tensorProductIndex n d) :
    (permIndex σ i, permIndex σ j, permIndex σ k, permIndex σ l) ∈ quadrupleSet n d s t ↔
      (i, j, k, l) ∈ quadrupleSet n d s t := by
  simp only [mk_mem_quadrupleSet, card_inter_permIndex, card_lambdaSet_permIndex]

private lemma card_quadrupleSlice_permIndex {n d : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : tensorProductIndex n d) (s t : ℕ) :
    (quadrupleSlice (permIndex σ i) (permIndex σ j) s t).card =
      (quadrupleSlice i j s t).card := by
  symm
  refine Finset.card_bij (fun p _ ↦ (permIndex σ p.1, permIndex σ p.2))
    (fun p hp ↦ mem_quadrupleSlice.2 ((mem_quadrupleSet_permIndex σ i j p.1 p.2).2
      (mem_quadrupleSlice.1 hp)))
    (fun p₁ _ p₂ _ h ↦ ?_)
    (fun q hq ↦ ⟨(permIndex σ.symm q.1, permIndex σ.symm q.2), ?_, by simp [permIndex_apply_symm]⟩)
  · rcases Prod.ext_iff.1 h with ⟨h1, h2⟩
    dsimp only at h1 h2
    exact Prod.ext (by rw [← permIndex_symm_apply σ p₁.1, h1, permIndex_symm_apply])
      (by rw [← permIndex_symm_apply σ p₁.2, h2, permIndex_symm_apply])
  · rw [mem_quadrupleSlice] at hq ⊢
    rw [← mem_quadrupleSet_permIndex σ]
    simpa [permIndex_apply_symm] using hq

private lemma card_sdiff_of_inter_eq {n d t : ℕ} {i j : tensorProductIndex n d}
    (hij : (i.1 ∩ j.1).card = t) :
    (i.1 \ j.1).card = d - t ∧ (j.1 \ i.1).card = d - t ∧ (i.1 ∪ j.1).card = 2 * d - t := by
  have h1 := Finset.card_sdiff_add_card_inter i.1 j.1
  have h2 := Finset.card_sdiff_add_card_inter j.1 i.1
  have h3 := Finset.card_union_add_card_inter i.1 j.1
  rw [i.2, hij] at h1; rw [j.2, Finset.inter_comm, hij] at h2; rw [i.2, j.2, hij] at h3
  omega

private lemma exists_perm_pair {n d t : ℕ} {i₁ j₁ i₂ j₂ : tensorProductIndex n d}
    (h₁ : (i₁.1 ∩ j₁.1).card = t) (h₂ : (i₂.1 ∩ j₂.1).card = t) :
    ∃ σ : Equiv.Perm (Fin n), permIndex σ i₁ = i₂ ∧ permIndex σ j₁ = j₂ := by
  rcases card_sdiff_of_inter_eq h₁ with ⟨ha1, hb1, hun1⟩
  rcases card_sdiff_of_inter_eq h₂ with ⟨ha2, hb2, hun2⟩
  have hc : (Finset.univ \ (i₁.1 ∪ j₁.1)).card = (Finset.univ \ (i₂.1 ∪ j₂.1)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hun1, hun2]
  let eu : ↥(i₁.1 ∩ j₁.1) ≃ ↥(i₂.1 ∩ j₂.1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h₁, h₂])
  let ea : ↥(i₁.1 \ j₁.1) ≃ ↥(i₂.1 \ j₂.1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, ha1, ha2])
  let eb : ↥(j₁.1 \ i₁.1) ≃ ↥(j₂.1 \ i₂.1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hb1, hb2])
  let ec : ↥(Finset.univ \ (i₁.1 ∪ j₁.1)) ≃ ↥(Finset.univ \ (i₂.1 ∪ j₂.1)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc])
  let f : Fin n → Fin n := fun x ↦
    if hi : x ∈ i₁.1 then
      if hj : x ∈ j₁.1 then (eu ⟨x, Finset.mem_inter.2 ⟨hi, hj⟩⟩).1
      else (ea ⟨x, Finset.mem_sdiff.2 ⟨hi, hj⟩⟩).1
    else
      if hj : x ∈ j₁.1 then (eb ⟨x, Finset.mem_sdiff.2 ⟨hj, hi⟩⟩).1
      else (ec ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, by simp [hi, hj]⟩⟩).1
  have hfi : ∀ x, f x ∈ i₂.1 ↔ x ∈ i₁.1 := fun x ↦ by
    by_cases hi : x ∈ i₁.1 <;> by_cases hj : x ∈ j₁.1
    · simp [f, hi, hj, (Finset.mem_inter.1 (eu _).2).1]
    · simp [f, hi, hj, (Finset.mem_sdiff.1 (ea _).2).1]
    · simp [f, hi, hj, (Finset.mem_sdiff.1 (eb _).2).2]
    · have hnot := (Finset.mem_sdiff.1 (ec ⟨x, Finset.mem_sdiff.2
        ⟨Finset.mem_univ x, by simp [hi, hj]⟩⟩).2).2
      rw [Finset.mem_union, not_or] at hnot; simp [f, hi, hj, hnot.1]
  have hfj : ∀ x, f x ∈ j₂.1 ↔ x ∈ j₁.1 := fun x ↦ by
    by_cases hi : x ∈ i₁.1 <;> by_cases hj : x ∈ j₁.1
    · simp [f, hi, hj, (Finset.mem_inter.1 (eu _).2).2]
    · simp [f, hi, hj, (Finset.mem_sdiff.1 (ea _).2).2]
    · simp [f, hi, hj, (Finset.mem_sdiff.1 (eb _).2).1]
    · have hnot := (Finset.mem_sdiff.1 (ec ⟨x, Finset.mem_sdiff.2
        ⟨Finset.mem_univ x, by simp [hi, hj]⟩⟩).2).2
      rw [Finset.mem_union, not_or] at hnot; simp [f, hi, hj, hnot.2]
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hxi : x ∈ i₁.1 ↔ y ∈ i₁.1 := by rw [← hfi x, hxy, hfi y]
    have hxj : x ∈ j₁.1 ↔ y ∈ j₁.1 := by rw [← hfj x, hxy, hfj y]
    by_cases hi : x ∈ i₁.1 <;> by_cases hj : x ∈ j₁.1
    · have hyi := hxi.1 hi; have hyj := hxj.1 hj
      simp only [f, hi, hj, hyi, hyj, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (eu.injective (Subtype.ext hxy))
    · have hyi := hxi.1 hi; have hyj := mt hxj.2 hj
      simp only [f, hi, hj, hyi, hyj, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (ea.injective (Subtype.ext hxy))
    · have hyi := mt hxi.2 hi; have hyj := hxj.1 hj
      simp only [f, hi, hj, hyi, hyj, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (eb.injective (Subtype.ext hxy))
    · have hyi := mt hxi.2 hi; have hyj := mt hxj.2 hj
      simp only [f, hi, hj, hyi, hyj, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (ec.injective (Subtype.ext hxy))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  refine ⟨σ, Subtype.ext ?_, Subtype.ext ?_⟩
  · refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [(permIndex σ i₁).2, i₂.2])
    rcases Finset.mem_map.1 hy with ⟨x, hx, rfl⟩; exact (hfi x).2 hx
  · refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [(permIndex σ j₁).2, j₂.2])
    rcases Finset.mem_map.1 hy with ⟨x, hx, rfl⟩; exact (hfj x).2 hx

/-- Every pair `(i, j) ∈ [n]_d^2` with `|i ∩ j| = t` has fiber cardinality
`|quadrupleSlice i j s t| = γ(s, t)`. -/
theorem card_quadrupleSlice_eq_gammaCount {n d : ℕ} {i j : tensorProductIndex n d}
    (s : ℕ) {t : ℕ} (hij : (i.1 ∩ j.1).card = t) :
    (quadrupleSlice i j s t).card = gammaCount n d s t := by
  rw [gammaCount_def]
  split_ifs with hex
  · obtain ⟨σ, hσi, hσj⟩ := exists_perm_pair hex.choose_spec hij
    rw [← hσi, ← hσj, card_quadrupleSlice_permIndex]
  · exact False.elim (hex ⟨(i, j), hij⟩)

/-- Weighted sum over `(i, j, k, l) ∈ Γ(s, t)` of a function depending only on `(i, j)` factors as
`γ(s, t)` times the sum over `(i, j) ∈ [n]_d^2` with `|i ∩ j| = t`. -/
theorem sum_quadrupleSet_fst_eq {R : Type*} [CommSemiring R] (n d s t : ℕ)
    (f : tensorProductIndex n d → tensorProductIndex n d → R) :
    (∑ q ∈ quadrupleSet n d s t, f q.1 q.2.1) =
      (gammaCount n d s t : R) *
        ∑ p ∈ Finset.univ.filter
          (fun p : tensorProductIndex n d × tensorProductIndex n d ↦ (p.1.1 ∩ p.2.1).card = t),
          f p.1 p.2 := by
  let P := Finset.univ.filter
    fun p : tensorProductIndex n d × tensorProductIndex n d ↦ (p.1.1 ∩ p.2.1).card = t
  have hmaps : ∀ q ∈ quadrupleSet n d s t, (q.1, q.2.1) ∈ P := fun q hq ↦ by
    simp [P, (mem_quadrupleSet.1 hq).1]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_card : (p.1.1 ∩ p.2.1).card = t := (Finset.mem_filter.1 hp).2
  have hfib_card :
      ((quadrupleSet n d s t).filter (fun q ↦ (q.1, q.2.1) = p)).card =
        (quadrupleSlice p.1 p.2 s t).card := by
    refine Finset.card_bij (fun q _ ↦ (q.2.2.1, q.2.2.2)) (fun q hq ↦ ?_)
      (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      (fun r hr ↦ ⟨(p.1, p.2, r.1, r.2),
        Finset.mem_filter.2 ⟨mem_quadrupleSlice.1 hr, Prod.eta p⟩, rfl⟩)
    · rcases Finset.mem_filter.1 hq with ⟨hq_mem, hqp⟩
      rw [mem_quadrupleSlice, ← congrArg Prod.fst hqp, ← congrArg Prod.snd hqp]
      exact hq_mem
    · have hqp₁ := (Finset.mem_filter.1 hq₁).2
      have hqp₂ := (Finset.mem_filter.1 hq₂).2
      exact Prod.ext ((congrArg Prod.fst hqp₁).trans (congrArg Prod.fst hqp₂).symm)
        (Prod.ext ((congrArg Prod.snd hqp₁).trans (congrArg Prod.snd hqp₂).symm)
          (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
  calc
    (∑ q ∈ (quadrupleSet n d s t).filter (fun q ↦ (q.1, q.2.1) = p), f q.1 q.2.1) =
        ∑ _q ∈ (quadrupleSet n d s t).filter (fun q ↦ (q.1, q.2.1) = p), f p.1 p.2 :=
      Finset.sum_congr rfl fun q hq ↦ by
        have hqp := (Finset.mem_filter.1 hq).2
        rw [← congrArg Prod.fst hqp, ← congrArg Prod.snd hqp]
    _ = ((quadrupleSlice p.1 p.2 s t).card : R) * f p.1 p.2 := by
      rw [Finset.sum_const, hfib_card, nsmul_eq_mul]
    _ = (gammaCount n d s t : R) * f p.1 p.2 := by
      rw [card_quadrupleSlice_eq_gammaCount s hp_card]

/-- Weighted sum over `(i, j, k, l) ∈ Γ(s, t)` of a function depending only on `(k, l)` factors as
`γ(s, t)` times the sum over `(k, l) ∈ [n]_d^2` with `|k ∩ l| = t`. -/
theorem sum_quadrupleSet_snd_eq {R : Type*} [CommSemiring R] (n d s t : ℕ)
    (f : tensorProductIndex n d → tensorProductIndex n d → R) :
    (∑ q ∈ quadrupleSet n d s t, f q.2.2.1 q.2.2.2) =
      (gammaCount n d s t : R) *
        ∑ p ∈ Finset.univ.filter
          (fun p : tensorProductIndex n d × tensorProductIndex n d ↦ (p.1.1 ∩ p.2.1).card = t),
          f p.1 p.2 := by
  rw [← sum_quadrupleSet_fst_eq n d s t f]
  exact Finset.sum_bij (fun q _ ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1))
    (fun _ hq ↦ swap_mem_quadrupleSet.2 hq)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg (fun x ↦ x.2.2.1) h)
      (Prod.ext (congrArg (fun x ↦ x.2.2.2) h)
        (Prod.ext (congrArg (fun x ↦ x.1) h) (congrArg (fun x ↦ x.2.1) h))))
    (fun q hq ↦ ⟨(q.2.2.1, q.2.2.2, q.1, q.2.1), swap_mem_quadrupleSet.2 hq, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Cardinality of `Γ(s, t)` equals `γ(s, t)` times the number of pairs `(i, j) ∈ [n]_d^2` with
`|i ∩ j| = t`. -/
theorem card_quadrupleSet_eq (n d s t : ℕ) :
    (quadrupleSet n d s t).card =
      gammaCount n d s t *
        (Finset.univ.filter fun p : tensorProductIndex n d × tensorProductIndex n d ↦
          (p.1.1 ∩ p.2.1).card = t).card := by
  simpa using sum_quadrupleSet_fst_eq (R := ℕ) n d s t (fun _ _ ↦ 1)

/-! ### Disjoint-piece decomposition and exact counting formula for `γ(s, t)` -/

private lemma lambdaSet_one_eq_empty_iff_subset {n d : ℕ}
    (i₀ j₀ k₀ l₀ : tensorProductIndex n d) :
    (lambdaSet 1 i₀ j₀ k₀ l₀).card = 0 ↔
      (i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1) ⊆
        ((k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1)) ∪ (k₀.1 ∩ l₀.1) ∧
      (k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1) ⊆
        ((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) ∪ (i₀.1 ∩ j₀.1) := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_lambdaSet, coverCount_apply]
  constructor
  · intro h
    refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩ <;>
    · have hnot := h α
      by_cases hi : α ∈ i₀.1 <;> by_cases hj : α ∈ j₀.1 <;>
        by_cases hk : α ∈ k₀.1 <;> by_cases hl : α ∈ l₀.1 <;> simp_all
  · rintro ⟨hsub1, hsub2⟩ α
    have h1 := @hsub1 α; have h2 := @hsub2 α
    by_cases hi : α ∈ i₀.1 <;> by_cases hj : α ∈ j₀.1 <;>
      by_cases hk : α ∈ k₀.1 <;> by_cases hl : α ∈ l₀.1 <;> simp_all

private lemma card_lambdaSet_three_decomp {n d : ℕ} (i₀ j₀ k₀ l₀ : tensorProductIndex n d) :
    (lambdaSet 3 i₀ j₀ k₀ l₀).card =
      (((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) ∩ (k₀.1 ∩ l₀.1)).card +
      ((i₀.1 ∩ j₀.1) ∩ ((k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1))).card := by
  have heq : lambdaSet 3 i₀ j₀ k₀ l₀ =
      (((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) ∩ (k₀.1 ∩ l₀.1)) ∪
      ((i₀.1 ∩ j₀.1) ∩ ((k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1))) := by
    ext α
    simp only [mem_lambdaSet, coverCount_apply, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff]
    by_cases hi : α ∈ i₀.1 <;> by_cases hj : α ∈ j₀.1 <;>
      by_cases hk : α ∈ k₀.1 <;> by_cases hl : α ∈ l₀.1 <;> simp [hi, hj, hk, hl]
  have hdisj : Disjoint (((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) ∩ (k₀.1 ∩ l₀.1))
      ((i₀.1 ∩ j₀.1) ∩ ((k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1))) := by
    rw [Finset.disjoint_left]
    intro α h₁ h₂
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at h₁ h₂; tauto
  rw [heq, Finset.card_union_of_disjoint hdisj]

private lemma card_lambdaSet_four_decomp {n d : ℕ} (i₀ j₀ k₀ l₀ : tensorProductIndex n d) :
    (lambdaSet 4 i₀ j₀ k₀ l₀).card = ((i₀.1 ∩ j₀.1) ∩ (k₀.1 ∩ l₀.1)).card := by
  have heq : lambdaSet 4 i₀ j₀ k₀ l₀ = (i₀.1 ∩ j₀.1) ∩ (k₀.1 ∩ l₀.1) := by
    ext α; simp only [mem_lambdaSet, coverCount_apply, Finset.mem_inter]
    by_cases hi : α ∈ i₀.1 <;> by_cases hj : α ∈ j₀.1 <;>
      by_cases hk : α ∈ k₀.1 <;> by_cases hl : α ∈ l₀.1 <;> simp [hi, hj, hk, hl]
  rw [heq]

private lemma sdiff_symmDiff_eq_of_lambdaSet_one_zero {n d : ℕ}
    {i₀ j₀ k₀ l₀ : tensorProductIndex n d} (h1 : (lambdaSet 1 i₀ j₀ k₀ l₀).card = 0) :
    ((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) \ (k₀.1 ∩ l₀.1) =
      ((k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1)) \ (i₀.1 ∩ j₀.1) := by
  rcases (lambdaSet_one_eq_empty_iff_subset i₀ j₀ k₀ l₀).1 h1 with ⟨hsub1, hsub2⟩
  ext α
  have h1' := @hsub1 α; have h2' := @hsub2 α
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at h1' h2' ⊢; tauto

private lemma symmDiff_eq_sdiff_union_inter {n d : ℕ}
    {i₀ j₀ k₀ l₀ : tensorProductIndex n d} (h1 : (lambdaSet 1 i₀ j₀ k₀ l₀).card = 0) :
    (k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1) =
      (((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) \ ((k₀.1 ∩ l₀.1) ∩ ((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)))) ∪
        (((k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1)) ∩ (i₀.1 ∩ j₀.1)) := by
  rw [Finset.sdiff_inter_self_right, sdiff_symmDiff_eq_of_lambdaSet_one_zero h1,
    Finset.sdiff_union_inter]

private lemma card_symmDiff_pair {n d t : ℕ} {i₀ j₀ : tensorProductIndex n d}
    (hij : (i₀.1 ∩ j₀.1).card = t) :
    ((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)).card = 2 * (d - t) := by
  rcases card_sdiff_of_inter_eq hij with ⟨ha, hb, _⟩
  have hdisj : Disjoint (i₀.1 \ j₀.1) (j₀.1 \ i₀.1) :=
    Finset.disjoint_left.2 fun _ h₁ h₂ ↦ (Finset.mem_sdiff.1 h₂).2 (Finset.mem_sdiff.1 h₁).1
  rw [Finset.card_union_of_disjoint hdisj, ha, hb]; omega

private lemma card_inter_symmDiff_eq_of_mem_quadrupleSet {n d s t : ℕ}
    {i₀ j₀ k₀ l₀ : tensorProductIndex n d}
    (hq : (i₀, j₀, k₀, l₀) ∈ quadrupleSet n d s t) :
    (((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) ∩ (k₀.1 ∩ l₀.1)).card =
      (((k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1)) ∩ (i₀.1 ∩ j₀.1)).card ∧
    (((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) ∩ (k₀.1 ∩ l₀.1)).card +
      ((i₀.1 ∩ j₀.1) ∩ (k₀.1 ∩ l₀.1)).card = s ∧
    s ≤ t := by
  rcases mk_mem_quadrupleSet.1 hq with ⟨hij, hkl, h1, hs⟩
  have hinter1 := Finset.card_sdiff_add_card_inter
    ((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) (k₀.1 ∩ l₀.1)
  have hinter2 := Finset.card_sdiff_add_card_inter
    ((k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1)) (i₀.1 ∩ j₀.1)
  rw [sdiff_symmDiff_eq_of_lambdaSet_one_zero h1, card_symmDiff_pair hij] at hinter1
  rw [card_symmDiff_pair hkl] at hinter2
  have hq_eq : (((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) ∩ (k₀.1 ∩ l₀.1)).card =
      (((k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1)) ∩ (i₀.1 ∩ j₀.1)).card := by omega
  have h3 := card_lambdaSet_three_decomp i₀ j₀ k₀ l₀
  rw [Finset.inter_comm (i₀.1 ∩ j₀.1), ← hq_eq] at h3
  have h4 := card_lambdaSet_four_decomp i₀ j₀ k₀ l₀
  have hsum_s : (((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) ∩ (k₀.1 ∩ l₀.1)).card +
      ((i₀.1 ∩ j₀.1) ∩ (k₀.1 ∩ l₀.1)).card = s := by omega
  have hdisj : Disjoint (((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) ∩ (k₀.1 ∩ l₀.1))
      ((i₀.1 ∩ j₀.1) ∩ (k₀.1 ∩ l₀.1)) := by
    rw [Finset.disjoint_left]
    intro α hα hβ
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hα hβ; tauto
  have hle : s ≤ t := by
    calc
      s = ((((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) ∩ (k₀.1 ∩ l₀.1)) ∪
            ((i₀.1 ∩ j₀.1) ∩ (k₀.1 ∩ l₀.1))).card := by
        rw [Finset.card_union_of_disjoint hdisj, hsum_s]
      _ ≤ (k₀.1 ∩ l₀.1).card := Finset.card_le_card
          (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      _ = t := hkl
  exact ⟨hq_eq, hsum_s, hle⟩

/-- Any tuple in `Γ(s, t)` satisfies `s ≤ t`. -/
lemma le_of_mem_quadrupleSet {n d s t : ℕ}
    {q : tensorProductIndex n d × tensorProductIndex n d ×
      tensorProductIndex n d × tensorProductIndex n d}
    (hq : q ∈ quadrupleSet n d s t) : s ≤ t :=
  (card_inter_symmDiff_eq_of_mem_quadrupleSet (i₀ := q.1) (j₀ := q.2.1)
    (k₀ := q.2.2.1) (l₀ := q.2.2.2) hq).2.2

/-- `Γ(s, t)` is empty whenever `t < s`. -/
theorem quadrupleSet_eq_empty_of_gt {n d s t : ℕ} (hst : t < s) :
    quadrupleSet n d s t = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2 fun _ hq ↦ Nat.not_le_of_gt hst (le_of_mem_quadrupleSet hq)

/-- `γ(s, t) = 0` whenever `t < s`. -/
theorem gammaCount_eq_zero_of_gt {n d s t : ℕ} (hst : t < s) :
    gammaCount n d s t = 0 := by
  rw [gammaCount_def]
  split_ifs
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_quadrupleSlice, quadrupleSet_eq_empty_of_gt hst] at hp
    exact Finset.notMem_empty _ hp
  · rfl

/-- Existence of a pair `(i, j) ∈ [n]_d^2` with `|i ∩ j| = t` whenever `t ≤ d` and
`2 d ≤ n + t`. -/
theorem exists_pair_card_inter_eq {n d t : ℕ} (htd : t ≤ d) (hn : 2 * d ≤ n + t) :
    ∃ i j : tensorProductIndex n d, (i.1 ∩ j.1).card = t := by
  obtain ⟨u, -, hu⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simp; omega : t ≤ Finset.univ.card)
  obtain ⟨a, ha_sub, ha⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ u)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ u), Finset.card_univ, Fintype.card_fin,
      hu]; omega : d - t ≤ (Finset.univ \ u).card)
  obtain ⟨b, hb_sub, hb⟩ := Finset.exists_subset_card_eq (s := (Finset.univ \ u) \ a)
    (by rw [Finset.card_sdiff_of_subset ha_sub, Finset.card_sdiff_of_subset (Finset.subset_univ u),
      Finset.card_univ, Fintype.card_fin, hu, ha]; omega : d - t ≤ ((Finset.univ \ u) \ a).card)
  have hau : Disjoint a u := Finset.disjoint_of_subset_left ha_sub Finset.sdiff_disjoint
  have hbu : Disjoint b u :=
    Finset.disjoint_of_subset_left (hb_sub.trans Finset.sdiff_subset) Finset.sdiff_disjoint
  have hab : Disjoint a b := (Finset.disjoint_of_subset_left hb_sub Finset.sdiff_disjoint).symm
  refine ⟨⟨a ∪ u, by rw [Finset.card_union_of_disjoint hau, ha, hu]; omega⟩,
    ⟨b ∪ u, by rw [Finset.card_union_of_disjoint hbu, hb, hu]; omega⟩, ?_⟩
  change ((a ∪ u) ∩ (b ∪ u)).card = t
  rw [← Finset.inter_union_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hab,
    Finset.empty_union, hu]

/-- Diagonal witness `(i, j, i, j) ∈ Γ(t, t)` showing `1 ≤ γ(t, t)` whenever `|i ∩ j| = t`. -/
theorem one_le_gammaCount_self {n d t : ℕ} {i j : tensorProductIndex n d}
    (hij : (i.1 ∩ j.1).card = t) :
    1 ≤ gammaCount n d t t := by
  rw [← card_quadrupleSlice_eq_gammaCount t hij]
  refine Finset.one_le_card.2 ⟨(i, j), mk_mem_quadrupleSlice.2 (mk_mem_quadrupleSet.2 ?_)⟩
  refine ⟨hij, hij, ?_, ?_⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro α
    rw [mem_lambdaSet, coverCount_apply]
    by_cases hi : α ∈ i.1 <;> by_cases hj : α ∈ j.1 <;> simp [hi, hj]
  · have h3 : (lambdaSet 3 i j i j).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro α; rw [mem_lambdaSet, coverCount_apply]
      by_cases hi : α ∈ i.1 <;> by_cases hj : α ∈ j.1 <;> simp [hi, hj]
    rw [h3, card_lambdaSet_four_decomp, Finset.inter_self, hij, zero_add]

private def sliceParamSet {n : ℕ} (u ij : Finset (Fin n)) (d t s r : ℕ) :
    Finset ((_ : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) ×
      (_ : Finset (Fin n)) × Finset (Fin n)) :=
  (u.powersetCard r ×ˢ ij.powersetCard (s - r) ×ˢ
    (Finset.univ \ (ij ∪ u)).powersetCard (t - s)).sigma fun a ↦
      ((u \ a.1).powersetCard (s - r)).sigma fun w ↦
        ((ij \ a.2.1) ∪ w).powersetCard (d - t)

private lemma card_sliceParamSet {n d t s r : ℕ} {i₀ j₀ : tensorProductIndex n d}
    (hij : (i₀.1 ∩ j₀.1).card = t) :
    (sliceParamSet (i₀.1 ∩ j₀.1) ((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) d t s r).card =
      t.choose r * (2 * (d - t)).choose (s - r) * (t - r).choose (s - r) *
        (n - (2 * d - t)).choose (t - s) * (2 * (d - t)).choose (d - t) := by
  let u := i₀.1 ∩ j₀.1
  let ij := (i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)
  have hu_card : u.card = t := hij
  have hij_card : ij.card = 2 * (d - t) := card_symmDiff_pair hij
  have hij_u_disj : Disjoint ij u := by
    rw [Finset.disjoint_left]
    intro α hα hβ
    simp only [ij, u, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hα hβ; tauto
  have hiju_eq : ij ∪ u = i₀.1 ∪ j₀.1 := by
    ext α; simp only [ij, u, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hi : α ∈ i₀.1 <;> by_cases hj : α ∈ j₀.1 <;> simp [hi, hj]
  have hrest_card : (Finset.univ \ (ij ∪ u)).card = n - (2 * d - t) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hiju_eq, (card_sdiff_of_inter_eq hij).2.2]
  rw [sliceParamSet, Finset.card_sigma]
  have hinner : ∀ a ∈ u.powersetCard r ×ˢ ij.powersetCard (s - r) ×ˢ
      (Finset.univ \ (ij ∪ u)).powersetCard (t - s),
      (((u \ a.1).powersetCard (s - r)).sigma fun w ↦
        ((ij \ a.2.1) ∪ w).powersetCard (d - t)).card =
        (t - r).choose (s - r) * (2 * (d - t)).choose (d - t) := by
    intro a ha
    rcases Finset.mem_product.1 ha with ⟨ha1, ha23⟩
    rcases Finset.mem_powersetCard.1 ha1 with ⟨ha1_sub, ha1_card⟩
    rcases Finset.mem_powersetCard.1 (Finset.mem_product.1 ha23).1 with ⟨ha2_sub, ha2_card⟩
    have ha2_le : s - r ≤ 2 * (d - t) := by
      rw [← ha2_card, ← hij_card]; exact Finset.card_le_card ha2_sub
    rw [Finset.card_sigma]
    have hstep_w : ∀ w ∈ (u \ a.1).powersetCard (s - r),
        (((ij \ a.2.1) ∪ w).powersetCard (d - t)).card = (2 * (d - t)).choose (d - t) := by
      intro w hw
      rcases Finset.mem_powersetCard.1 hw with ⟨hw_sub, hw_card⟩
      have hdisj_sw : Disjoint (ij \ a.2.1) w :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right (hw_sub.trans Finset.sdiff_subset) hij_u_disj)
      rw [Finset.card_powersetCard, Finset.card_union_of_disjoint hdisj_sw,
        Finset.card_sdiff_of_subset ha2_sub, hij_card, ha2_card, hw_card]
      congr 1; omega
    rw [Finset.sum_congr rfl hstep_w, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset ha1_sub, hu_card, ha1_card]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  simp only [Finset.card_product, Finset.card_powersetCard, hu_card, hij_card, hrest_card]
  ring

private def sliceParamOfPair {n d : ℕ} (u ij : Finset (Fin n))
    (p : tensorProductIndex n d × tensorProductIndex n d) :
    (_ : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) ×
      (_ : Finset (Fin n)) × Finset (Fin n) :=
  let v := p.1.1 ∩ p.2.1
  let kl := (p.1.1 \ p.2.1) ∪ (p.2.1 \ p.1.1)
  ⟨(v ∩ u, v ∩ ij, v \ (ij ∪ u)), ⟨kl ∩ u, p.1.1 \ p.2.1⟩⟩

private lemma exists_quadrupleSlice_fiber_preimage {n d t s r : ℕ}
    {i₀ j₀ : tensorProductIndex n d} (hij : (i₀.1 ∩ j₀.1).card = t) (hs : s ≤ t) (hrs : r ≤ s)
    {x : (_ : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) ×
      (_ : Finset (Fin n)) × Finset (Fin n)}
    (hx : x ∈ sliceParamSet (i₀.1 ∩ j₀.1) ((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) d t s r) :
    ∃ p ∈ {p ∈ quadrupleSlice i₀ j₀ s t | ((i₀.1 ∩ j₀.1) ∩ (p.1.1 ∩ p.2.1)).card = r},
      sliceParamOfPair (i₀.1 ∩ j₀.1) ((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) p = x := by
  have htd : t ≤ d :=
    (hij.symm.trans_le (Finset.card_le_card Finset.inter_subset_left)).trans_eq i₀.2
  let u := i₀.1 ∩ j₀.1
  let ij := (i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)
  let iju := ij ∪ u
  have hij_card : ij.card = 2 * (d - t) := card_symmDiff_pair hij
  have hij_u_disj : Disjoint ij u := by
    rw [Finset.disjoint_left]
    intro α hα hβ
    simp only [ij, u, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hα hβ; tauto
  rcases x with ⟨⟨v₁, v₂, v₃⟩, ⟨w, k⟩⟩
  rcases Finset.mem_sigma.1 hx with ⟨ha_mem, hx2⟩
  rcases Finset.mem_sigma.1 hx2 with ⟨hw_mem, hk_mem⟩
  rcases Finset.mem_product.1 ha_mem with ⟨hv₁_mem, hv23_mem⟩
  rcases Finset.mem_product.1 hv23_mem with ⟨hv₂_mem, hv₃_mem⟩
  rcases Finset.mem_powersetCard.1 hv₁_mem with ⟨hv₁_sub, hv₁_card⟩
  rcases Finset.mem_powersetCard.1 hv₂_mem with ⟨hv₂_sub, hv₂_card⟩
  rcases Finset.mem_powersetCard.1 hv₃_mem with ⟨hv₃_sub, hv₃_card⟩
  rcases Finset.mem_powersetCard.1 hw_mem with ⟨hw_sub, hw_card⟩
  rcases Finset.mem_powersetCard.1 hk_mem with ⟨hk_sub, hk_card⟩
  have hv₂_le : s - r ≤ 2 * (d - t) := by
    rw [← hv₂_card, ← hij_card]; exact Finset.card_le_card hv₂_sub
  let v := v₁ ∪ v₂ ∪ v₃
  let S := (ij \ v₂) ∪ w
  have hw_u : w ⊆ u := hw_sub.trans Finset.sdiff_subset
  have hv₃_disj_iju : Disjoint v₃ iju :=
    Finset.disjoint_of_subset_left hv₃_sub Finset.sdiff_disjoint
  have hv₃_disj_ij : Disjoint v₃ ij :=
    Finset.disjoint_of_subset_right Finset.subset_union_left hv₃_disj_iju
  have hv₃_disj_u : Disjoint v₃ u :=
    Finset.disjoint_of_subset_right Finset.subset_union_right hv₃_disj_iju
  have hv12_disj : Disjoint v₁ v₂ :=
    Finset.disjoint_of_subset_left hv₁_sub
      (Finset.disjoint_of_subset_right hv₂_sub hij_u_disj.symm)
  have hv12_3_disj : Disjoint (v₁ ∪ v₂) v₃ :=
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_of_subset_left hv₁_sub hv₃_disj_u.symm,
        Finset.disjoint_of_subset_left hv₂_sub hv₃_disj_ij.symm⟩
  have hv_card : v.card = t := by
    rw [Finset.card_union_of_disjoint hv12_3_disj, Finset.card_union_of_disjoint hv12_disj,
      hv₁_card, hv₂_card, hv₃_card]; omega
  have hdisj_sw : Disjoint (ij \ v₂) w :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right hw_u hij_u_disj)
  have hS_card : S.card = 2 * (d - t) := by
    rw [Finset.card_union_of_disjoint hdisj_sw, Finset.card_sdiff_of_subset hv₂_sub, hij_card,
      hv₂_card, hw_card]; omega
  have hl_card : (S \ k).card = d - t := by
    rw [Finset.card_sdiff_of_subset hk_sub, hS_card, hk_card]; omega
  have hS_v_disj : Disjoint S v :=
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
        ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right hv₁_sub hij_u_disj), Finset.sdiff_disjoint⟩,
        Finset.disjoint_of_subset_left Finset.sdiff_subset hv₃_disj_ij.symm⟩,
      Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
        ⟨Finset.disjoint_of_subset_left hw_sub Finset.sdiff_disjoint,
          Finset.disjoint_of_subset_left hw_u
            (Finset.disjoint_of_subset_right hv₂_sub hij_u_disj.symm)⟩,
        Finset.disjoint_of_subset_left hw_u hv₃_disj_u.symm⟩⟩
  have hk_v_disj : Disjoint k v := Finset.disjoint_of_subset_left hk_sub hS_v_disj
  have hl_v_disj : Disjoint (S \ k) v :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset hS_v_disj
  let k₀ : tensorProductIndex n d :=
    ⟨k ∪ v, by rw [Finset.card_union_of_disjoint hk_v_disj, hk_card, hv_card]; omega⟩
  let l₀ : tensorProductIndex n d :=
    ⟨(S \ k) ∪ v, by rw [Finset.card_union_of_disjoint hl_v_disj, hl_card, hv_card]; omega⟩
  have hk₀_inter_l₀ : k₀.1 ∩ l₀.1 = v := by
    change (k ∪ v) ∩ ((S \ k) ∪ v) = v
    rw [← Finset.inter_union_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.1 Finset.disjoint_sdiff, Finset.empty_union]
  have hk₀_sdiff_l₀ : k₀.1 \ l₀.1 = k := by
    change (k ∪ v) \ ((S \ k) ∪ v) = k
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hk_v_disj⟩),
      Finset.sdiff_eq_empty_iff_subset.2 Finset.subset_union_right, Finset.union_empty]
  have hl₀_sdiff_k₀ : l₀.1 \ k₀.1 = S \ k := by
    change ((S \ k) ∪ v) \ (k ∪ v) = S \ k
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff.symm, hl_v_disj⟩),
      Finset.sdiff_eq_empty_iff_subset.2 Finset.subset_union_right, Finset.union_empty]
  have hkl_union_eq_S : (k₀.1 \ l₀.1) ∪ (l₀.1 \ k₀.1) = S := by
    rw [hk₀_sdiff_l₀, hl₀_sdiff_k₀, Finset.union_sdiff_of_subset hk_sub]
  have hv_inter_u : v ∩ u = v₁ := by
    change (v₁ ∪ v₂ ∪ v₃) ∩ u = v₁
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.inter_eq_left.2 hv₁_sub,
      Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left hv₂_sub hij_u_disj),
      Finset.disjoint_iff_inter_eq_empty.1 hv₃_disj_u, Finset.union_empty, Finset.union_empty]
  have hv_inter_ij : v ∩ ij = v₂ := by
    change (v₁ ∪ v₂ ∪ v₃) ∩ ij = v₂
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left hv₁_sub hij_u_disj.symm),
      Finset.inter_eq_left.2 hv₂_sub,
      Finset.disjoint_iff_inter_eq_empty.1 hv₃_disj_ij, Finset.empty_union, Finset.union_empty]
  have hv_sdiff_iju : v \ iju = v₃ := by
    change (v₁ ∪ v₂ ∪ v₃) \ iju = v₃
    rw [Finset.union_sdiff_distrib, Finset.union_sdiff_distrib,
      Finset.sdiff_eq_empty_iff_subset.2 (hv₁_sub.trans Finset.subset_union_right),
      Finset.sdiff_eq_empty_iff_subset.2 (hv₂_sub.trans Finset.subset_union_left),
      Finset.sdiff_eq_self_of_disjoint hv₃_disj_iju, Finset.empty_union, Finset.empty_union]
  have hS_inter_u : S ∩ u = w := by
    change ((ij \ v₂) ∪ w) ∩ u = w
    rw [Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left Finset.sdiff_subset hij_u_disj),
      Finset.inter_eq_left.2 hw_u, Finset.empty_union]
  refine ⟨(k₀, l₀), Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
  · rw [mk_mem_quadrupleSlice, mk_mem_quadrupleSet]
    refine ⟨hij, by rw [hk₀_inter_l₀, hv_card], ?_, ?_⟩
    · rw [lambdaSet_one_eq_empty_iff_subset, hk₀_inter_l₀, hkl_union_eq_S]
      refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
      · by_cases hv₂α : α ∈ v₂
        · exact Finset.subset_union_right
            (Finset.subset_union_left (Finset.subset_union_right hv₂α))
        · exact Finset.subset_union_left
            (Finset.subset_union_left (Finset.mem_sdiff.2 ⟨hα, hv₂α⟩))
      · rcases Finset.mem_union.1 hα with hα_ij | hα_w
        · exact Finset.mem_union.2 (Or.inl (Finset.mem_sdiff.1 hα_ij).1)
        · exact Finset.mem_union.2 (Or.inr (hw_u hα_w))
    · rw [card_lambdaSet_three_decomp, card_lambdaSet_four_decomp, hk₀_inter_l₀, hkl_union_eq_S]
      change (ij ∩ v).card + (u ∩ S).card + 2 * (u ∩ v).card = 2 * s
      rw [Finset.inter_comm ij v, hv_inter_ij, Finset.inter_comm u S, hS_inter_u,
        Finset.inter_comm u v, hv_inter_u, hv₂_card, hw_card, hv₁_card]; omega
  · change (u ∩ (k₀.1 ∩ l₀.1)).card = r
    rw [hk₀_inter_l₀, Finset.inter_comm u v, hv_inter_u, hv₁_card]
  · dsimp only [sliceParamOfPair]
    rw [hk₀_inter_l₀, hv_inter_u, hv_inter_ij, hv_sdiff_iju, hkl_union_eq_S, hS_inter_u,
      hk₀_sdiff_l₀]

private lemma card_quadrupleSlice_fiber_eq {n d t s r : ℕ} {i₀ j₀ : tensorProductIndex n d}
    (hij : (i₀.1 ∩ j₀.1).card = t) (hs : s ≤ t) (hrs : r ≤ s) :
    ({p ∈ quadrupleSlice i₀ j₀ s t | ((i₀.1 ∩ j₀.1) ∩ (p.1.1 ∩ p.2.1)).card = r}).card =
      (sliceParamSet (i₀.1 ∩ j₀.1) ((i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)) d t s r).card := by
  let u := i₀.1 ∩ j₀.1
  let ij := (i₀.1 \ j₀.1) ∪ (j₀.1 \ i₀.1)
  let iju := ij ∪ u
  have hij_u_disj : Disjoint ij u := by
    rw [Finset.disjoint_left]
    intro α hα hβ
    simp only [ij, u, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hα hβ; tauto
  refine Finset.card_bij (fun p _ ↦ sliceParamOfPair u ij p)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun _ hx ↦ let ⟨p, hp, hp_eq⟩ := exists_quadrupleSlice_fiber_preimage hij hs hrs hx
      ⟨p, hp, hp_eq⟩)
  · rcases Finset.mem_filter.1 hp with ⟨hp_slice, hp_r⟩
    have hq := mem_quadrupleSlice.1 hp_slice
    rcases mk_mem_quadrupleSet.1 hq with ⟨_, hkl_t, h1, _⟩
    rcases card_inter_symmDiff_eq_of_mem_quadrupleSet hq with ⟨hq_eq, hsum_s, _⟩
    let v := p.1.1 ∩ p.2.1
    let kl := (p.1.1 \ p.2.1) ∪ (p.2.1 \ p.1.1)
    have hvu_card : (v ∩ u).card = r := by simpa [v, u, Finset.inter_comm] using hp_r
    have hvij_card : (v ∩ ij).card = s - r := by
      have h : (ij ∩ v).card + (u ∩ v).card = s := hsum_s
      rw [Finset.inter_comm ij v, Finset.inter_comm u v, hvu_card] at h; omega
    have hv_decomp : (v ∩ u) ∪ (v ∩ ij) = v ∩ iju := by
      ext α; simp only [iju, Finset.mem_union, Finset.mem_inter]; tauto
    have hv_disj12 : Disjoint (v ∩ u) (v ∩ ij) :=
      Finset.disjoint_left.2 fun _ h₁ h₂ ↦
        Finset.disjoint_left.1 hij_u_disj (Finset.mem_inter.1 h₂).2 (Finset.mem_inter.1 h₁).2
    have hv3_card : (v \ iju).card = t - s := by
      have h := Finset.card_sdiff_add_card_inter v iju
      rw [hkl_t, ← hv_decomp, Finset.card_union_of_disjoint hv_disj12, hvu_card, hvij_card] at h
      omega
    have ha_mem : (v ∩ u, v ∩ ij, v \ iju) ∈ u.powersetCard r ×ˢ ij.powersetCard (s - r) ×ˢ
        (Finset.univ \ iju).powersetCard (t - s) := by
      simp only [Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨Finset.inter_subset_right, hvu_card⟩, ⟨Finset.inter_subset_right, hvij_card⟩,
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ v) (Finset.Subset.refl iju), hv3_card⟩⟩
    have hkl_u_sub : kl ∩ u ⊆ u \ (v ∩ u) := fun α hα ↦ by
      simp only [kl, v, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hα ⊢; tauto
    have hw_mem : kl ∩ u ∈ (u \ (v ∩ u)).powersetCard (s - r) :=
      Finset.mem_powersetCard.2 ⟨hkl_u_sub, by
        have h : (ij ∩ v).card = (kl ∩ u).card := hq_eq
        rw [← h, Finset.inter_comm, hvij_card]⟩
    have hk_sub : p.1.1 \ p.2.1 ⊆ (ij \ (v ∩ ij)) ∪ (kl ∩ u) := by
      rw [← symmDiff_eq_sdiff_union_inter h1]; exact Finset.subset_union_left
    exact Finset.mem_sigma.2 ⟨ha_mem, Finset.mem_sigma.2
      ⟨hw_mem, Finset.mem_powersetCard.2 ⟨hk_sub, (card_sdiff_of_inter_eq hkl_t).1⟩⟩⟩
  · have h1_₁ := (mk_mem_quadrupleSet.1 (mem_quadrupleSlice.1 (Finset.mem_filter.1 hp₁).1)).2.2.1
    have h1_₂ := (mk_mem_quadrupleSet.1 (mem_quadrupleSlice.1 (Finset.mem_filter.1 hp₂).1)).2.2.1
    dsimp only [sliceParamOfPair] at heq
    rcases Sigma.mk.inj_iff.1 heq with ⟨ha_eq, hwk_heq⟩
    rcases Sigma.mk.inj_iff.1 (eq_of_heq hwk_heq) with ⟨hw_eq, hk_heq⟩
    have hk_eq := eq_of_heq hk_heq
    rcases Prod.ext_iff.1 ha_eq with ⟨hv1_eq, hv23_eq⟩
    rcases Prod.ext_iff.1 hv23_eq with ⟨hv2_eq, hv3_eq⟩
    dsimp only at hv1_eq hv2_eq hv3_eq hw_eq hk_eq
    have hv_eq : p₁.1.1 ∩ p₁.2.1 = p₂.1.1 ∩ p₂.2.1 := by
      have hv_union : ∀ q : tensorProductIndex n d × tensorProductIndex n d,
          q.1.1 ∩ q.2.1 = ((q.1.1 ∩ q.2.1) ∩ u) ∪ ((q.1.1 ∩ q.2.1) ∩ ij) ∪
            ((q.1.1 ∩ q.2.1) \ iju) := fun q ↦ by
        ext α; simp only [iju, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hα : α ∈ q.1.1 ∩ q.2.1
        · rw [Finset.mem_inter] at hα
          by_cases huα : α ∈ u <;> by_cases hijα : α ∈ ij <;> simp [hα, huα, hijα]
        · rw [Finset.mem_inter] at hα; simp [hα]
      rw [hv_union p₁, hv_union p₂, hv1_eq, hv2_eq, hv3_eq]
    have hkl_eq : (p₁.1.1 \ p₁.2.1) ∪ (p₁.2.1 \ p₁.1.1) =
        (p₂.1.1 \ p₂.2.1) ∪ (p₂.2.1 \ p₂.1.1) := by
      rw [symmDiff_eq_sdiff_union_inter h1_₁, symmDiff_eq_sdiff_union_inter h1_₂]
      change (ij \ ((p₁.1.1 ∩ p₁.2.1) ∩ ij)) ∪ (((p₁.1.1 \ p₁.2.1) ∪ (p₁.2.1 \ p₁.1.1)) ∩ u) =
        (ij \ ((p₂.1.1 ∩ p₂.2.1) ∩ ij)) ∪ (((p₂.1.1 \ p₂.2.1) ∪ (p₂.2.1 \ p₂.1.1)) ∩ u)
      rw [hv2_eq, hw_eq]
    have hl_eq : p₁.2.1 \ p₁.1.1 = p₂.2.1 \ p₂.1.1 := by
      have hl_sdiff : ∀ q : tensorProductIndex n d × tensorProductIndex n d,
          q.2.1 \ q.1.1 = ((q.1.1 \ q.2.1) ∪ (q.2.1 \ q.1.1)) \ (q.1.1 \ q.2.1) := fun _ ↦ by
        ext α; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      rw [hl_sdiff p₁, hl_sdiff p₂, hkl_eq, hk_eq]
    apply Prod.ext <;> apply Subtype.ext
    · rw [← Finset.sdiff_union_inter p₁.1.1 p₁.2.1, ← Finset.sdiff_union_inter p₂.1.1 p₂.2.1,
        hk_eq, hv_eq]
    · rw [← Finset.sdiff_union_inter p₁.2.1 p₁.1.1, ← Finset.sdiff_union_inter p₂.2.1 p₂.1.1,
        Finset.inter_comm p₁.2.1, Finset.inter_comm p₂.2.1, hl_eq, hv_eq]

/-- Exact combinatorial sum formula for `γ(s, t)` whenever `[n]_d^2` contains a pair `(i₀, j₀)`
with `|i₀ ∩ j₀| = t`. -/
theorem gammaCount_eq_sum {n d : ℕ} {i₀ j₀ : tensorProductIndex n d} {t : ℕ}
    (hij : (i₀.1 ∩ j₀.1).card = t) (s : ℕ) :
    gammaCount n d s t =
      if s ≤ t then
        ∑ r ∈ Finset.range (s + 1),
          t.choose r * (2 * (d - t)).choose (s - r) * (t - r).choose (s - r) *
            (n - (2 * d - t)).choose (t - s) * (2 * (d - t)).choose (d - t)
      else 0 := by
  split_ifs with hs
  · rw [← card_quadrupleSlice_eq_gammaCount s hij]
    have hmaps_r :
        Set.MapsTo (fun p : tensorProductIndex n d × tensorProductIndex n d ↦
          ((i₀.1 ∩ j₀.1) ∩ (p.1.1 ∩ p.2.1)).card)
          (quadrupleSlice i₀ j₀ s t) (Finset.range (s + 1)) := by
      intro p hp
      have hsum_s := (card_inter_symmDiff_eq_of_mem_quadrupleSet
        (mem_quadrupleSlice.1 (Finset.mem_coe.1 hp))).2.1
      rw [Finset.mem_coe, Finset.mem_range]; dsimp only; omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps_r]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [card_quadrupleSlice_fiber_eq hij hs (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)),
      card_sliceParamSet hij]
  · exact gammaCount_eq_zero_of_gt (Nat.lt_of_not_ge hs)

/-! ### Binomial inequalities and the upper bound on `γ(s, t)` -/

private lemma choose_le_two_pow (N m : ℕ) : N.choose m ≤ 2 ^ N := by
  by_cases hm : m ≤ N
  · rw [← Nat.sum_range_choose N]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]; exact Nat.zero_le _

private lemma sum_choose_mul_choose_sub (t s : ℕ) :
    (∑ r ∈ Finset.range (s + 1), t.choose r * (t - r).choose (s - r)) = t.choose s * 2 ^ s := by
  calc
    (∑ r ∈ Finset.range (s + 1), t.choose r * (t - r).choose (s - r)) =
        ∑ r ∈ Finset.range (s + 1), t.choose s * s.choose r :=
      Finset.sum_congr rfl fun _ hr ↦
        (Nat.choose_mul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))).symm
    _ = t.choose s * ∑ r ∈ Finset.range (s + 1), s.choose r := (Finset.mul_sum _ _ _).symm
    _ = t.choose s * 2 ^ s := by rw [Nat.sum_range_choose]

private lemma descFactorial_mul_pow_le {d n : ℕ} (hd : d ≤ n) (b : ℕ) :
    d.descFactorial b * n ^ b ≤ d ^ b * n.descFactorial b := by
  have hnb : n ^ b = ∏ _m ∈ Finset.range b, n := by simp
  have hdb : d ^ b = ∏ _m ∈ Finset.range b, d := by simp
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, hnb, hdb,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun m _ ↦ ?_
  by_cases hmd : m ≤ d
  · have hmn : m ≤ n := hmd.trans hd
    zify [hmd, hmn]; nlinarith
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hmd), zero_mul]; exact Nat.zero_le _

private lemma choose_sub_two_mul_pow_le {n d t s : ℕ} (hs : s ≤ t) (ht : t < d) (hd : d ≤ n) :
    (n - (2 * d - t)).choose (t - s) * n ^ (d - (t - s)) ≤ n.choose d * d ^ (d - (t - s)) := by
  let a := t - s
  let b := d - a
  have hbd : b ≤ d := Nat.sub_le d a
  have hdb : d - b = a := by omega
  have hdesc1 : (n - (2 * d - t)).descFactorial a ≤ (n - b).descFactorial a :=
    Nat.descFactorial_le a (Nat.sub_le_sub_left (by omega) n)
  have hdesc2 : d.descFactorial b * n ^ b ≤ d ^ b * n.descFactorial b :=
    descFactorial_mul_pow_le hd b
  have hfact_d : a.factorial * d.descFactorial b = d.factorial := by
    rw [← hdb]; exact Nat.factorial_mul_descFactorial hbd
  have hmul :
      d.factorial * ((n - (2 * d - t)).choose a * n ^ b) ≤
        d.factorial * (n.choose d * d ^ b) := by
    calc
      d.factorial * ((n - (2 * d - t)).choose a * n ^ b)
          = (a.factorial * (n - (2 * d - t)).choose a) * (d.descFactorial b * n ^ b) := by
        rw [← hfact_d]; ring
      _ = (n - (2 * d - t)).descFactorial a * (d.descFactorial b * n ^ b) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ (n - b).descFactorial a * (d ^ b * n.descFactorial b) := Nat.mul_le_mul hdesc1 hdesc2
      _ = ((n - b).descFactorial (d - b) * n.descFactorial b) * d ^ b := by rw [hdb]; ring
      _ = n.descFactorial d * d ^ b := by rw [Nat.descFactorial_mul_descFactorial hbd]
      _ = d.factorial * (n.choose d * d ^ b) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos d)

private lemma choose_sub_two_mul_le_choose_mul_div_pow {n d t s : ℕ}
    (hs : s ≤ t) (ht : t < d) (hd : d ≤ n) :
    ((n - (2 * d - t)).choose (t - s) : ℝ) ≤
      (n.choose d : ℝ) * ((d : ℝ) / (n : ℝ)) ^ (d - (t - s)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt (ht.trans_le hd))
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hn_pos _)]
  exact_mod_cast choose_sub_two_mul_pow_le hs ht hd

/-- Upper bound on the fiber cardinality `γ(s, t)` for all `t < d ≤ n` and `s : ℕ`:
`γ(s, t) ≤ 2^{4(d - t)} \binom{n}{d} \binom{t}{s} 2^s (d / n)^{d - (t - s)} \mathbf{1}_{s ≤ t}`. -/
theorem lemma_3_1 {n d t : ℕ} (ht : t < d) (hd : d ≤ n) (s : ℕ) :
    (gammaCount n d s t : ℝ) ≤
      (2 : ℝ) ^ (4 * (d - t)) * (n.choose d : ℝ) * (t.choose s : ℝ) * (2 : ℝ) ^ s *
        ((d : ℝ) / (n : ℝ)) ^ (d - (t - s)) * (if s ≤ t then 1 else 0) := by
  split_ifs with hs
  · rw [mul_one]
    by_cases hex : ∃ p : tensorProductIndex n d × tensorProductIndex n d, (p.1.1 ∩ p.2.1).card = t
    · rcases hex with ⟨⟨i₀, j₀⟩, hij⟩
      have hsum := gammaCount_eq_sum hij s
      simp only [hs, ↓reduceIte] at hsum
      rw [hsum]
      have hnat :
          (∑ r ∈ Finset.range (s + 1),
            t.choose r * (2 * (d - t)).choose (s - r) * (t - r).choose (s - r) *
              (n - (2 * d - t)).choose (t - s) * (2 * (d - t)).choose (d - t)) ≤
          2 ^ (4 * (d - t)) * t.choose s * 2 ^ s * (n - (2 * d - t)).choose (t - s) := by
        calc
          (∑ r ∈ Finset.range (s + 1),
            t.choose r * (2 * (d - t)).choose (s - r) * (t - r).choose (s - r) *
              (n - (2 * d - t)).choose (t - s) * (2 * (d - t)).choose (d - t))
              ≤ ∑ r ∈ Finset.range (s + 1),
                  t.choose r * 2 ^ (2 * (d - t)) * (t - r).choose (s - r) *
                    (n - (2 * d - t)).choose (t - s) * 2 ^ (2 * (d - t)) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hb1 := choose_le_two_pow (2 * (d - t)) (s - r)
            have hb2 := choose_le_two_pow (2 * (d - t)) (d - t)
            gcongr
          _ = 2 ^ (2 * (d - t)) * 2 ^ (2 * (d - t)) * (n - (2 * d - t)).choose (t - s) *
                ∑ r ∈ Finset.range (s + 1), t.choose r * (t - r).choose (s - r) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 2 ^ (4 * (d - t)) * t.choose s * 2 ^ s * (n - (2 * d - t)).choose (t - s) := by
            rw [sum_choose_mul_choose_sub, ← pow_add]
            have hexp : 2 * (d - t) + 2 * (d - t) = 4 * (d - t) := by omega
            rw [hexp]; ring
      have hchoose := choose_sub_two_mul_le_choose_mul_div_pow hs ht hd
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * (d - t)) * (t.choose s : ℝ) * (2 : ℝ) ^ s := by
        positivity
      calc
        ((∑ r ∈ Finset.range (s + 1),
          t.choose r * (2 * (d - t)).choose (s - r) * (t - r).choose (s - r) *
            (n - (2 * d - t)).choose (t - s) * (2 * (d - t)).choose (d - t) : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ (4 * (d - t)) * (t.choose s : ℝ) * (2 : ℝ) ^ s *
                ((n - (2 * d - t)).choose (t - s) : ℝ) := by exact_mod_cast hnat
        _ ≤ (2 : ℝ) ^ (4 * (d - t)) * (t.choose s : ℝ) * (2 : ℝ) ^ s *
              ((n.choose d : ℝ) * ((d : ℝ) / (n : ℝ)) ^ (d - (t - s))) :=
          mul_le_mul_of_nonneg_left hchoose hnonneg
        _ = (2 : ℝ) ^ (4 * (d - t)) * (n.choose d : ℝ) * (t.choose s : ℝ) * (2 : ℝ) ^ s *
              ((d : ℝ) / (n : ℝ)) ^ (d - (t - s)) := by ring
    · have hzero : gammaCount n d s t = 0 := by simp [gammaCount_def, hex]
      rw [hzero, Nat.cast_zero]; positivity
  · rw [gammaCount_eq_zero_of_gt (Nat.lt_of_not_ge hs), Nat.cast_zero, mul_zero]

end Papers.arxiv_2111_04296
