module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky, "Random
   and quasi-random designs in group testing", arXiv:2101.06130,
   https://arxiv.org/abs/2101.06130. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subset Families, Group Testing Observation Functions, and Multinomial Tools

This module formalizes the basic combinatorial set families and observation functions on an `n`-item
universe `Fin n` for `arXiv:2101.06130v2`, together with guarded integer-argument binomial and
4-part multinomial coefficients used throughout the intersection-profile and Rényi computations.

## Main declarations

- `Papers.«arxiv-2101.06130».subsetsOfCard`, `Papers.«arxiv-2101.06130».subsetsLeCard`,
  `Papers.«arxiv-2101.06130».subsetsInSizes`:
  the families $\mathcal{P}_n^k$, $\mathcal{P}_n^{\le k}$, and $\bigcup_{j \in B} \mathcal{P}_n^j$
  of subsets of `Fin n` with prescribed cardinalities.
- `Papers.«arxiv-2101.06130».truncTestFun`, `Papers.«arxiv-2101.06130».additiveTestFun`,
  `Papers.«arxiv-2101.06130».binaryTestFun`:
  the $\bar{h}$-truncated observation $f_{\bar{h}}(X, T) = \min(\bar{h}, |X \cap T|)$ and its
  additive ($f_\infty$) and binary ($f_1$) specializations, together with single-test separation
  theorems `Papers.«arxiv-2101.06130».exists_mem_subsetsOfCard_additiveTestFun_ne` and
  `Papers.«arxiv-2101.06130».exists_mem_subsetsOfCard_binaryTestFun_ne_of_mem_subsetsLeCard`.
- `Papers.«arxiv-2101.06130».intChoose`, `Papers.«arxiv-2101.06130».fourMultinomial`:
  guarded integer-argument binomial coefficients and 4-part multinomial coefficients, with
  Vandermonde convolution `Papers.«arxiv-2101.06130».sum_choose_mul_intChoose` and binomial
  decomposition `Papers.«arxiv-2101.06130».fourMultinomial_eq_choose_mul`.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 1, `\label{eq:f(X,T)}` and Section 4.1, `\label{eq:f(X,T)b}` — `truncTestFun`,
  `additiveTestFun`, `binaryTestFun`, `truncTestFun_one_eq_binaryTestFun`,
  `truncTestFun_eq_additiveTestFun_of_ge`.
- Section 2.4 (`\label{sec:typ_ass}`), `\label{eq:G_k}` — `subsetsOfCard`, `subsetsLeCard`,
  `subsetsInSizes`.
- Section 2.5 (`\label{sec:2.5}`), `\label{eq:Q}` — `fourMultinomial`, `intChoose`.
-/

@[expose] public section

namespace Papers.arxiv_2101_06130

/-! ### Subset families and group testing observation functions -/

/-- The family $\mathcal{P}_n^k$ of all subsets of `Fin n` of cardinality `k`. -/
def subsetsOfCard (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

lemma subsetsOfCard_def (n k : ℕ) :
    subsetsOfCard n k = (Finset.univ : Finset (Fin n)).powersetCard k := rfl

@[simp, grind =]
lemma mem_subsetsOfCard {n k : ℕ} {T : Finset (Fin n)} :
    T ∈ subsetsOfCard n k ↔ T.card = k := by simp [subsetsOfCard]

@[simp, grind =]
lemma card_subsetsOfCard (n k : ℕ) : (subsetsOfCard n k).card = n.choose k := by
  simp [subsetsOfCard]

/-- The constant-weight family $\mathcal{P}_n^k$ is nonempty whenever $k \le n$. -/
lemma subsetsOfCard_nonempty {n k : ℕ} (hk : k ≤ n) : (subsetsOfCard n k).Nonempty := by
  rw [← Finset.card_pos, card_subsetsOfCard]
  exact Nat.choose_pos hk

lemma subsetsOfCard_eq_empty_of_gt {n k : ℕ} (hk : n < k) : subsetsOfCard n k = ∅ := by
  rw [← Finset.card_eq_zero, card_subsetsOfCard]
  exact Nat.choose_eq_zero_of_lt hk

/-- Constant-weight subset families of distinct cardinalities are pairwise disjoint. -/
lemma pairwiseDisjoint_subsetsOfCard (n : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint (subsetsOfCard n) := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro T hTi hTj
  exact hij ((mem_subsetsOfCard.mp hTi).symm.trans (mem_subsetsOfCard.mp hTj))

/-- The family $\mathcal{P}_n^{\le k}$ of all subsets of `Fin n` of cardinality at most `k`. -/
def subsetsLeCard (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter fun T ↦ T.card ≤ k

lemma subsetsLeCard_def (n k : ℕ) :
    subsetsLeCard n k = (Finset.univ : Finset (Fin n)).powerset.filter fun T ↦ T.card ≤ k := rfl

@[simp, grind =]
lemma mem_subsetsLeCard {n k : ℕ} {T : Finset (Fin n)} :
    T ∈ subsetsLeCard n k ↔ T.card ≤ k := by simp [subsetsLeCard]

/-- Decomposition of $\mathcal{P}_n^{\le k}$ as the disjoint union $\bigcup_{j=0}^k
\mathcal{P}_n^j$. -/
lemma subsetsLeCard_eq_biUnion (n k : ℕ) :
    subsetsLeCard n k = (Finset.range (k + 1)).biUnion (subsetsOfCard n) := by
  ext T
  simp

@[simp, grind =]
lemma card_subsetsLeCard (n k : ℕ) :
    (subsetsLeCard n k).card = ∑ j ∈ Finset.range (k + 1), n.choose j := by
  rw [subsetsLeCard_eq_biUnion, Finset.card_biUnion (pairwiseDisjoint_subsetsOfCard n _)]
  simp

lemma subsetsLeCard_nonempty (n k : ℕ) : (subsetsLeCard n k).Nonempty :=
  ⟨∅, mem_subsetsLeCard.mpr (Nat.zero_le k)⟩

@[simp, grind =]
lemma subsetsLeCard_self (n : ℕ) :
    subsetsLeCard n n = (Finset.univ : Finset (Fin n)).powerset := by
  ext T
  simp only [mem_subsetsLeCard, Finset.mem_powerset, Finset.subset_univ, iff_true]
  simpa using T.card_le_univ

/-- The family $\bigcup_{j \in B} \mathcal{P}_n^j$ of subsets of `Fin n` whose cardinalities lie in
`B`. -/
def subsetsInSizes (n : ℕ) (B : Finset ℕ) : Finset (Finset (Fin n)) :=
  B.biUnion (subsetsOfCard n)

lemma subsetsInSizes_def (n : ℕ) (B : Finset ℕ) :
    subsetsInSizes n B = B.biUnion (subsetsOfCard n) := rfl

@[simp, grind =]
lemma mem_subsetsInSizes {n : ℕ} {B : Finset ℕ} {T : Finset (Fin n)} :
    T ∈ subsetsInSizes n B ↔ T.card ∈ B := by simp [subsetsInSizes]

@[simp, grind =]
lemma card_subsetsInSizes (n : ℕ) (B : Finset ℕ) :
    (subsetsInSizes n B).card = ∑ j ∈ B, n.choose j := by
  rw [subsetsInSizes_def, Finset.card_biUnion (pairwiseDisjoint_subsetsOfCard n _)]
  simp

@[simp]
lemma subsetsInSizes_singleton (n d : ℕ) : subsetsInSizes n {d} = subsetsOfCard n d := by
  simp [subsetsInSizes]

lemma subsetsInSizes_range_succ (n d : ℕ) :
    subsetsInSizes n (Finset.range (d + 1)) = subsetsLeCard n d := by
  rw [subsetsInSizes_def, subsetsLeCard_eq_biUnion]

/-- The $\bar{h}$-truncated group testing observation $f_{\bar{h}}(X, T) = \min(\bar{h},
|X \cap T|)$. -/
def truncTestFun (h : ℕ) {n : ℕ} (X T : Finset (Fin n)) : ℕ :=
  min h (X ∩ T).card

lemma truncTestFun_def (h : ℕ) {n : ℕ} (X T : Finset (Fin n)) :
    truncTestFun h X T = min h (X ∩ T).card := rfl

/-- The additive group testing observation $f_\infty(X, T) = |X \cap T|$. -/
def additiveTestFun {n : ℕ} (X T : Finset (Fin n)) : ℕ :=
  (X ∩ T).card

lemma additiveTestFun_def {n : ℕ} (X T : Finset (Fin n)) :
    additiveTestFun X T = (X ∩ T).card := rfl

/-- The binary (disjunctive) group testing observation $f_1(X, T)$, equal to `1` if `X ∩ T` is
nonempty and `0` otherwise. -/
def binaryTestFun {n : ℕ} (X T : Finset (Fin n)) : ℕ :=
  if (X ∩ T).Nonempty then 1 else 0

lemma binaryTestFun_def {n : ℕ} (X T : Finset (Fin n)) :
    binaryTestFun X T = if (X ∩ T).Nonempty then 1 else 0 := rfl

@[simp, grind =]
lemma truncTestFun_zero {n : ℕ} (X T : Finset (Fin n)) : truncTestFun 0 X T = 0 := by
  simp [truncTestFun]

@[simp, grind =]
lemma truncTestFun_one_eq_binaryTestFun {n : ℕ} (X T : Finset (Fin n)) :
    truncTestFun 1 X T = binaryTestFun X T := by
  rw [truncTestFun_def, binaryTestFun_def]
  split_ifs with hne
  · obtain ⟨x, hx⟩ := hne
    have hpos : 1 ≤ (X ∩ T).card := Finset.one_le_card.mpr ⟨x, hx⟩
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Whenever the truncation threshold satisfies $n \le \bar{h}$, the $\bar{h}$-truncated test
function coincides with the additive test function. -/
lemma truncTestFun_eq_additiveTestFun_of_ge {h n : ℕ} (hh : n ≤ h) (X T : Finset (Fin n)) :
    truncTestFun h X T = additiveTestFun X T := by
  rw [truncTestFun_def, additiveTestFun_def, min_eq_right]
  exact le_trans (by simpa using (X ∩ T).card_le_univ) hh

@[simp, grind =]
lemma truncTestFun_empty_left (h : ℕ) {n : ℕ} (T : Finset (Fin n)) :
    truncTestFun h ∅ T = 0 := by simp [truncTestFun]

@[simp, grind =]
lemma truncTestFun_empty_right (h : ℕ) {n : ℕ} (X : Finset (Fin n)) :
    truncTestFun h X ∅ = 0 := by simp [truncTestFun]

@[simp, grind =]
lemma additiveTestFun_empty_left {n : ℕ} (T : Finset (Fin n)) :
    additiveTestFun (n := n) ∅ T = 0 := by simp [additiveTestFun]

@[simp, grind =]
lemma additiveTestFun_empty_right {n : ℕ} (X : Finset (Fin n)) : additiveTestFun X ∅ = 0 := by
  simp [additiveTestFun]

@[simp, grind =]
lemma binaryTestFun_empty_left {n : ℕ} (T : Finset (Fin n)) :
    binaryTestFun (n := n) ∅ T = 0 := by simp [binaryTestFun]

@[simp, grind =]
lemma binaryTestFun_empty_right {n : ℕ} (X : Finset (Fin n)) : binaryTestFun X ∅ = 0 := by
  simp [binaryTestFun]

@[simp, grind =]
lemma binaryTestFun_eq_zero_iff {n : ℕ} {X T : Finset (Fin n)} :
    binaryTestFun X T = 0 ↔ X ∩ T = ∅ := by
  rw [binaryTestFun_def, ← Finset.not_nonempty_iff_eq_empty]
  split_ifs with h <;> simp [h]

@[simp, grind =]
lemma binaryTestFun_eq_one_iff {n : ℕ} {X T : Finset (Fin n)} :
    binaryTestFun X T = 1 ↔ (X ∩ T).Nonempty := by
  rw [binaryTestFun_def]
  split_ifs with h <;> simp [h]

lemma binaryTestFun_le_one {n : ℕ} (X T : Finset (Fin n)) : binaryTestFun X T ≤ 1 := by
  rw [binaryTestFun_def]
  split_ifs <;> omega

private lemma exists_mem_subsetsOfCard_additiveTestFun_ne_of_sdiff {n s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s < n) {T₁ T₂ : Finset (Fin n)} {a : Fin n} (ha : a ∈ T₁ \ T₂) :
    ∃ X ∈ subsetsOfCard n s, additiveTestFun X T₁ ≠ additiveTestFun X T₂ := by
  rw [Finset.mem_sdiff] at ha
  by_cases hAll : ∀ b : Fin n, b ∈ T₁ ∧ b ∉ T₂
  · obtain ⟨X, hX⟩ := subsetsOfCard_nonempty (le_of_lt hs₂)
    refine ⟨X, hX, ?_⟩
    have hX1 : X ∩ T₁ = X := Finset.inter_eq_left.mpr fun x _ ↦ (hAll x).1
    have hX2 : X ∩ T₂ = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
      (hAll x).2 (Finset.mem_inter.mp hx).2
    rw [additiveTestFun_def, additiveTestFun_def, hX1, hX2, Finset.card_empty,
      mem_subsetsOfCard.mp hX]
    omega
  · push Not at hAll
    obtain ⟨b, hb⟩ := hAll
    have hab : a ≠ b := by rintro rfl; exact ha.2 (hb ha.1)
    have hcard_compl : s - 1 ≤ ((Finset.univ : Finset (Fin n)) \ {a, b}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hab]; omega
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hcard_compl
    have haY : a ∉ Y := fun h ↦ by have hmem := hYsub h; simp at hmem
    have hbY : b ∉ Y := fun h ↦ by have hmem := hYsub h; simp at hmem
    have hXa_mem : insert a Y ∈ subsetsOfCard n s := by
      rw [mem_subsetsOfCard, Finset.card_insert_of_notMem haY, hYcard]; omega
    have hXb_mem : insert b Y ∈ subsetsOfCard n s := by
      rw [mem_subsetsOfCard, Finset.card_insert_of_notMem hbY, hYcard]; omega
    by_contra! hEq
    have hEq_a := hEq (insert a Y) hXa_mem
    have hEq_b := hEq (insert b Y) hXb_mem
    rw [additiveTestFun_def, additiveTestFun_def, Finset.insert_inter_of_mem ha.1,
      Finset.insert_inter_of_notMem ha.2,
      Finset.card_insert_of_notMem (fun h ↦ haY (Finset.mem_inter.mp h).1)] at hEq_a
    rw [additiveTestFun_def, additiveTestFun_def] at hEq_b
    by_cases hb1 : b ∈ T₁
    · rw [Finset.insert_inter_of_mem hb1, Finset.insert_inter_of_mem (hb hb1),
        Finset.card_insert_of_notMem (fun h ↦ hbY (Finset.mem_inter.mp h).1),
        Finset.card_insert_of_notMem (fun h ↦ hbY (Finset.mem_inter.mp h).1)] at hEq_b; omega
    · rw [Finset.insert_inter_of_notMem hb1] at hEq_b
      by_cases hb2 : b ∈ T₂
      · rw [Finset.insert_inter_of_mem hb2,
          Finset.card_insert_of_notMem (fun h ↦ hbY (Finset.mem_inter.mp h).1)] at hEq_b; omega
      · rw [Finset.insert_inter_of_notMem hb2] at hEq_b; omega

/-- For any nontrivial group size $1 \le s < n$, every pair of distinct target sets in `Fin n` is
separated by at least one constant-weight test $X \in \mathcal{P}_n^s$ under the additive test
function. -/
theorem exists_mem_subsetsOfCard_additiveTestFun_ne {n s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s < n)
    {T₁ T₂ : Finset (Fin n)} (hne : T₁ ≠ T₂) :
    ∃ X ∈ subsetsOfCard n s, additiveTestFun X T₁ ≠ additiveTestFun X T₂ := by
  by_cases hsub : T₁ ⊆ T₂
  · obtain ⟨a, ha₂, ha₁⟩ := Finset.not_subset.mp fun h₂ ↦ hne (Finset.Subset.antisymm hsub h₂)
    obtain ⟨X, hX, hneX⟩ := exists_mem_subsetsOfCard_additiveTestFun_ne_of_sdiff hs₁ hs₂
      (Finset.mem_sdiff.mpr ⟨ha₂, ha₁⟩)
    exact ⟨X, hX, hneX.symm⟩
  · obtain ⟨a, ha₁, ha₂⟩ := Finset.not_subset.mp hsub
    exact exists_mem_subsetsOfCard_additiveTestFun_ne_of_sdiff hs₁ hs₂
      (Finset.mem_sdiff.mpr ⟨ha₁, ha₂⟩)

private lemma exists_mem_subsetsOfCard_binaryTestFun_ne_of_sdiff {n d s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s ≤ n - d) {T₁ T₂ : Finset (Fin n)} (hT₂ : T₂.card ≤ d) {a : Fin n}
    (ha : a ∈ T₁ \ T₂) :
    ∃ X ∈ subsetsOfCard n s, binaryTestFun X T₁ ≠ binaryTestFun X T₂ := by
  rw [Finset.mem_sdiff] at ha
  have hcard_compl : s - 1 ≤ ((Finset.univ : Finset (Fin n)) \ insert a T₂).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem ha.2]
    omega
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hcard_compl
  have haY : a ∉ Y := fun h ↦
    (Finset.mem_sdiff.mp (hYsub h)).2 (Finset.mem_insert_self a T₂)
  refine ⟨insert a Y, ?_, ?_⟩
  · rw [mem_subsetsOfCard, Finset.card_insert_of_notMem haY, hYcard]; omega
  · have h1 : binaryTestFun (insert a Y) T₁ = 1 :=
      binaryTestFun_eq_one_iff.mpr ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_insert_self a Y, ha.1⟩⟩
    have h2 : binaryTestFun (insert a Y) T₂ = 0 := by
      rw [binaryTestFun_eq_zero_iff]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | hxY) hxT₂
      · exact ha.2 hxT₂
      · exact (Finset.mem_sdiff.mp (hYsub hxY)).2 (Finset.mem_insert_of_mem hxT₂)
    omega

/-- Under the binary test function with $1 \le s \le n - d$, any two distinct target sets in
$\mathcal{P}_n^{\le d}$ are separated by at least one constant-weight test $X \in
\mathcal{P}_n^s$. -/
theorem exists_mem_subsetsOfCard_binaryTestFun_ne_of_mem_subsetsLeCard {n d s : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s ≤ n - d) {T₁ T₂ : Finset (Fin n)}
    (hT₁ : T₁ ∈ subsetsLeCard n d) (hT₂ : T₂ ∈ subsetsLeCard n d) (hne : T₁ ≠ T₂) :
    ∃ X ∈ subsetsOfCard n s, binaryTestFun X T₁ ≠ binaryTestFun X T₂ := by
  rw [mem_subsetsLeCard] at hT₁ hT₂
  by_cases hsub : T₁ ⊆ T₂
  · obtain ⟨a, ha₂, ha₁⟩ := Finset.not_subset.mp fun h₂ ↦ hne (Finset.Subset.antisymm hsub h₂)
    obtain ⟨X, hX, hneX⟩ := exists_mem_subsetsOfCard_binaryTestFun_ne_of_sdiff hs₁ hs₂ hT₁
      (Finset.mem_sdiff.mpr ⟨ha₂, ha₁⟩)
    exact ⟨X, hX, hneX.symm⟩
  · obtain ⟨a, ha₁, ha₂⟩ := Finset.not_subset.mp hsub
    exact exists_mem_subsetsOfCard_binaryTestFun_ne_of_sdiff hs₁ hs₂ hT₂
      (Finset.mem_sdiff.mpr ⟨ha₁, ha₂⟩)

/-- Under the binary test function with $1 \le s \le n - d$, any two distinct target sets in
$\mathcal{P}_n^d$ are separated by at least one constant-weight test $X \in \mathcal{P}_n^s$. -/
theorem exists_mem_subsetsOfCard_binaryTestFun_ne_of_mem_subsetsOfCard {n d s : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s ≤ n - d) {T₁ T₂ : Finset (Fin n)}
    (hT₁ : T₁ ∈ subsetsOfCard n d) (hT₂ : T₂ ∈ subsetsOfCard n d) (hne : T₁ ≠ T₂) :
    ∃ X ∈ subsetsOfCard n s, binaryTestFun X T₁ ≠ binaryTestFun X T₂ :=
  exists_mem_subsetsOfCard_binaryTestFun_ne_of_mem_subsetsLeCard hs₁ hs₂
    (mem_subsetsLeCard.mpr (mem_subsetsOfCard.mp hT₁).le)
    (mem_subsetsLeCard.mpr (mem_subsetsOfCard.mp hT₂).le) hne

/-! ### Guarded binomial and 4-part multinomial coefficients -/

/-- Guarded integer-argument binomial coefficient matching the convention $\binom{b}{a} = 0$ when
$a < 0$ or $a > b$, and agreeing with `Nat.choose` for $0 \le a \le b$. -/
def intChoose (b a : ℤ) : ℕ :=
  if 0 ≤ a ∧ a ≤ b then b.toNat.choose a.toNat else 0

lemma intChoose_def (b a : ℤ) :
    intChoose b a = if 0 ≤ a ∧ a ≤ b then b.toNat.choose a.toNat else 0 := rfl

@[simp, grind =]
lemma intChoose_natCast (b a : ℕ) : intChoose b a = b.choose a := by
  rw [intChoose_def]
  split_ifs with h
  · simp
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

@[simp, grind =]
lemma intChoose_of_neg_right {b a : ℤ} (ha : a < 0) : intChoose b a = 0 := by
  rw [intChoose_def, ite_eq_right (by omega)]

@[simp, grind =]
lemma intChoose_of_lt {b a : ℤ} (h : b < a) : intChoose b a = 0 := by
  rw [intChoose_def, ite_eq_right (by omega)]

@[simp, grind =]
lemma intChoose_of_neg_left {b a : ℤ} (hb : b < 0) : intChoose b a = 0 := by
  rw [intChoose_def, ite_eq_right (by omega)]

@[simp, grind =]
lemma intChoose_zero_right {b : ℤ} (hb : 0 ≤ b) : intChoose b 0 = 1 := by
  rw [intChoose_def, ite_eq_left ⟨le_refl 0, hb⟩]
  simp

/-- Vandermonde's convolution identity extended to integer upper and lower indices via
`intChoose`. -/
theorem sum_choose_mul_intChoose (p b : ℕ) (k : ℤ) :
    ∑ r ∈ Finset.range (p + 1), p.choose r * intChoose b (k - r) = intChoose (p + b) k := by
  by_cases hk : k < 0
  · rw [intChoose_of_neg_right hk]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [intChoose_of_neg_right (by omega), mul_zero]
  · push Not at hk
    lift k to ℕ using hk
    have hcast : ((p : ℤ) + (b : ℤ)) = ((p + b : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, intChoose_natCast, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ r : ℕ, p.choose r * intChoose b ((k : ℤ) - r) =
        if r ≤ k then p.choose r * b.choose (k - r) else 0 := fun r ↦ by
      split_ifs with hr
      · have hsub : ((k : ℤ) - (r : ℤ)) = ((k - r : ℕ) : ℤ) := by omega
        rw [hsub, intChoose_natCast]
      · rw [intChoose_of_neg_right (by omega), mul_zero]
    simp_rw [hterm]
    by_cases hpk : p ≤ k
    · symm
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hpk))]
      · exact Finset.sum_congr rfl fun r hr ↦
          (ite_eq_left (le_trans (Finset.mem_range_succ_iff.mp hr) hpk)).symm
      · intro r _ hnot
        rw [Finset.mem_range_succ_iff] at hnot
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_of_not_ge hpk)))]
      · exact Finset.sum_congr rfl fun r hr ↦ ite_eq_left (Finset.mem_range_succ_iff.mp hr)
      · intro r _ hnot
        exact ite_eq_right (Finset.mem_range_succ_iff.mpr.mt hnot)

/-- Vandermonde's convolution identity over `intChoose` for any nonnegative integer upper argument
`b`. -/
lemma sum_choose_mul_intChoose_of_nonneg (p : ℕ) {b : ℤ} (hb : 0 ≤ b) (k : ℤ) :
    ∑ r ∈ Finset.range (p + 1), p.choose r * intChoose b (k - r) = intChoose (p + b) k := by
  lift b to ℕ using hb
  exact sum_choose_mul_intChoose p b k

/-- Guarded 4-part multinomial coefficient $\binom{n}{p,\; a,\; b,\; n - p - a - b}$, equal to `0`
when $p + a + b > n$. -/
def fourMultinomial (n p a b : ℕ) : ℕ :=
  if p + a + b ≤ n then
    Nat.multinomial (Finset.univ : Finset (Fin 4)) ![p, a, b, n - p - a - b]
  else 0

lemma fourMultinomial_def (n p a b : ℕ) :
    fourMultinomial n p a b =
      if p + a + b ≤ n then
        Nat.multinomial (Finset.univ : Finset (Fin 4)) ![p, a, b, n - p - a - b]
      else 0 := rfl

@[simp, grind =]
lemma fourMultinomial_of_gt {n p a b : ℕ} (h : n < p + a + b) :
    fourMultinomial n p a b = 0 := by
  rw [fourMultinomial_def, ite_eq_right (by omega)]

lemma fourMultinomial_of_le {n p a b : ℕ} (h : p + a + b ≤ n) :
    fourMultinomial n p a b =
      Nat.multinomial (Finset.univ : Finset (Fin 4)) ![p, a, b, n - p - a - b] := by
  rw [fourMultinomial_def, ite_eq_left h]

/-- Defining factorial identity for the 4-part multinomial coefficient when $p + a + b \le n$. -/
theorem fourMultinomial_mul_factorials {n p a b : ℕ} (h : p + a + b ≤ n) :
    fourMultinomial n p a b *
        (p.factorial * a.factorial * b.factorial * (n - p - a - b).factorial) =
      n.factorial := by
  rw [fourMultinomial_of_le h, mul_comm]
  have hspec :=
    Nat.multinomial_spec (Finset.univ : Finset (Fin 4)) ![p, a, b, n - p - a - b]
  rw [Fin.prod_univ_four, Fin.sum_univ_four] at hspec
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hspec
  have hsum : p + a + b + (n - p - a - b) = n := by omega
  rw [hsum] at hspec
  simpa only [mul_assoc] using hspec

lemma fourMultinomial_comm (n p a b : ℕ) :
    fourMultinomial n p a b = fourMultinomial n p b a := by
  by_cases h : p + a + b ≤ n
  · have h' : p + b + a ≤ n := by omega
    have hsub : n - p - b - a = n - p - a - b := by omega
    have hpos : 0 < p.factorial * a.factorial * b.factorial * (n - p - a - b).factorial := by
      positivity
    apply Nat.mul_right_cancel hpos
    rw [fourMultinomial_mul_factorials h]
    have h2 := fourMultinomial_mul_factorials h'
    rw [hsub] at h2
    calc
      n.factorial = fourMultinomial n p b a *
          (p.factorial * b.factorial * a.factorial * (n - p - a - b).factorial) := h2.symm
      _ = fourMultinomial n p b a *
          (p.factorial * a.factorial * b.factorial * (n - p - a - b).factorial) := by ring
  · rw [fourMultinomial_of_gt (by omega), fourMultinomial_of_gt (by omega)]

/-- Product-of-binomials factorization of the 4-part multinomial coefficient, holding whether or not
$p + (m - p) + (\mathrm{bCard} - p) \le n$. -/
theorem fourMultinomial_eq_choose_mul {n bCard : ℕ} (m : ℕ) {p : ℕ} (hp_b : p ≤ bCard)
    (hb_n : bCard ≤ n) :
    fourMultinomial n p (m - p) (bCard - p) =
      n.choose bCard * (bCard.choose p * (n - bCard).choose (m - p)) := by
  by_cases h : p + (m - p) + (bCard - p) ≤ n
  · have hpos :
        0 < p.factorial * (m - p).factorial * (bCard - p).factorial *
          (n - p - (m - p) - (bCard - p)).factorial := by positivity
    apply Nat.mul_right_cancel hpos
    rw [fourMultinomial_mul_factorials h]
    have hsub : n - p - (m - p) - (bCard - p) = n - bCard - (m - p) := by omega
    have hc1 := Nat.choose_mul_factorial_mul_factorial (n := n - bCard) (k := m - p) (by omega)
    have hc2 := Nat.choose_mul_factorial_mul_factorial hp_b
    have hc3 := Nat.choose_mul_factorial_mul_factorial hb_n
    rw [hsub]
    calc
      n.factorial = n.choose bCard * bCard.factorial * (n - bCard).factorial := hc3.symm
      _ = n.choose bCard * (bCard.choose p * p.factorial * (bCard - p).factorial) *
            ((n - bCard).choose (m - p) * (m - p).factorial *
              (n - bCard - (m - p)).factorial) := by rw [← hc2, ← hc1]
      _ = n.choose bCard * (bCard.choose p * (n - bCard).choose (m - p)) *
            (p.factorial * (m - p).factorial * (bCard - p).factorial *
              (n - bCard - (m - p)).factorial) := by ring
  · rw [fourMultinomial_of_gt (by omega),
      Nat.choose_eq_zero_of_lt (n := n - bCard) (k := m - p) (by omega)]
    simp

@[simp, grind =]
lemma fourMultinomial_self (n b : ℕ) (hb : b ≤ n) :
    fourMultinomial n b 0 0 = n.choose b := by
  have h := fourMultinomial_eq_choose_mul (n := n) (bCard := b) b (le_refl b) hb
  simpa using h

end Papers.arxiv_2101_06130
