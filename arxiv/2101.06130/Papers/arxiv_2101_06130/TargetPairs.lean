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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import «Papers».arxiv_2101_06130.SetFamilies

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Target-Pair Profiles and Unordered Pair Counts

This module formalizes ordered and unordered target-pair families $\mathcal{T}(n, l, m, p)$ and
their closed-form cardinality formulas $Q(n, l, m, p)$ on `Fin n`.

## Main declarations

- `Papers.«arxiv-2101.06130».targetPairs`, `Papers.«arxiv-2101.06130».unorderedTargetPairs`:
  ordered and unordered pairs `(T, T')` of subsets of `Fin n` with `|T| = l`, `|T'| = m`, and
  `|T ∩ T'| = p`.
- `Papers.«arxiv-2101.06130».pairProfileCount`:
  closed-form count $Q(n, l, m, p)$ of unordered target pairs in $\mathcal{T}(n, l, m, p)$.
- `Papers.«arxiv-2101.06130».card_filter_subsetsOfCard_inter_eq`,
  `Papers.«arxiv-2101.06130».card_targetPairs`,
  `Papers.«arxiv-2101.06130».card_unorderedTargetPairs`,
  `Papers.«arxiv-2101.06130».pairProfileCount_cast_real`:
  exact enumeration of ordered and unordered target pairs and the $\frac{1}{2}$ factor for
  `m = l`.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 2.5 (`\label{sec:2.5}`), `\label{eq:T}`, Lemma 2 (`\label{th:q}`, `\label{eq:Q}`) —
  `targetPairs`, `unorderedTargetPairs`, `pairProfileCount`, `card_targetPairs`,
  `card_unorderedTargetPairs`, `pairProfileCount_cast_real`.
-/

@[expose] public section

namespace Papers.arxiv_2101_06130

/-- Fiberwise cardinality summation helper over a finite image. -/
lemma card_eq_sum_card_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    s.card = ∑ y ∈ s.image f, (s.filter fun x ↦ f x = y).card := by
  calc
    s.card = ∑ x ∈ s, ∑ y ∈ s.image f, if f x = y then 1 else 0 := by
      refine (Finset.card_eq_sum_ones s).trans (Finset.sum_congr rfl fun x hx ↦ ?_)
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem f hx)]
    _ = ∑ y ∈ s.image f, (s.filter fun x ↦ f x = y).card := by
      rw [Finset.sum_comm]
      congr 1 with y
      rw [Finset.card_filter]

/-- The family $\mathcal{T}(n, l, m, p)$ of ordered target pairs `(T, T')` with `|T| = l`,
`|T'| = m`, and `|T ∩ T'| = p`. -/
def targetPairs (n l m p : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((subsetsOfCard n l) ×ˢ (subsetsOfCard n m)).filter fun P ↦ (P.1 ∩ P.2).card = p

lemma targetPairs_def (n l m p : ℕ) :
    targetPairs n l m p =
      ((subsetsOfCard n l) ×ˢ (subsetsOfCard n m)).filter fun P ↦ (P.1 ∩ P.2).card = p := rfl

@[simp, grind =]
lemma mem_targetPairs {n l m p : ℕ} {P : Finset (Fin n) × Finset (Fin n)} :
    P ∈ targetPairs n l m p ↔ P.1.card = l ∧ P.2.card = m ∧ (P.1 ∩ P.2).card = p := by
  simp [targetPairs, and_assoc]

lemma mem_targetPairs_iff {n l m p : ℕ} {T T' : Finset (Fin n)} :
    (T, T') ∈ targetPairs n l m p ↔ T.card = l ∧ T'.card = m ∧ (T ∩ T').card = p := by
  simp

lemma mem_targetPairs_comm {n l m p : ℕ} {T T' : Finset (Fin n)} :
    (T, T') ∈ targetPairs n l m p ↔ (T', T) ∈ targetPairs n m l p := by
  simp only [mem_targetPairs_iff, Finset.inter_comm T T']
  tauto

/-- Every pair `(T, T') ∈ targetPairs n l m p` with $p < l$ satisfies $T \ne T'$. -/
lemma ne_of_mem_targetPairs {n l m p : ℕ} {T T' : Finset (Fin n)} (hpl : p < l)
    (h : (T, T') ∈ targetPairs n l m p) : T ≠ T' := by
  rintro rfl; rw [mem_targetPairs_iff, Finset.inter_self] at h; omega

lemma le_left_of_mem_targetPairs {n l m p : ℕ} {T T' : Finset (Fin n)}
    (h : (T, T') ∈ targetPairs n l m p) : p ≤ l := by
  obtain ⟨rfl, _, rfl⟩ := mem_targetPairs_iff.mp h
  exact Finset.card_le_card Finset.inter_subset_left

lemma le_right_of_mem_targetPairs {n l m p : ℕ} {T T' : Finset (Fin n)}
    (h : (T, T') ∈ targetPairs n l m p) : p ≤ m := by
  obtain ⟨_, rfl, rfl⟩ := mem_targetPairs_iff.mp h
  exact Finset.card_le_card Finset.inter_subset_right

lemma left_le_of_mem_targetPairs {n l m p : ℕ} {T T' : Finset (Fin n)}
    (h : (T, T') ∈ targetPairs n l m p) : l ≤ n := by
  obtain ⟨rfl, _, _⟩ := mem_targetPairs_iff.mp h; simpa using T.card_le_univ

lemma right_le_of_mem_targetPairs {n l m p : ℕ} {T T' : Finset (Fin n)}
    (h : (T, T') ∈ targetPairs n l m p) : m ≤ n := by
  obtain ⟨_, rfl, _⟩ := mem_targetPairs_iff.mp h; simpa using T'.card_le_univ

/-- Every pair `(T, T') ∈ targetPairs n l m p` satisfies $l + m \le n + p$. -/
lemma le_of_mem_targetPairs {n l m p : ℕ} {T T' : Finset (Fin n)}
    (h : (T, T') ∈ targetPairs n l m p) : l + m ≤ n + p := by
  obtain ⟨hT, hT', hTT'⟩ := mem_targetPairs_iff.mp h
  have hunion : (T ∪ T').card ≤ n := by simpa using (T ∪ T').card_le_univ
  have hcard := Finset.card_union_add_card_inter T T'; omega

lemma sdiff_card_of_mem_targetPairs_left {n l m p : ℕ} {T T' : Finset (Fin n)}
    (h : (T, T') ∈ targetPairs n l m p) : (T \ T').card = l - p := by
  obtain ⟨hT, _, hTT'⟩ := mem_targetPairs_iff.mp h
  have hpart : (T \ T').card + (T ∩ T').card = T.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter T T'),
      Finset.sdiff_union_inter]
  omega

lemma sdiff_card_of_mem_targetPairs_right {n l m p : ℕ} {T T' : Finset (Fin n)}
    (h : (T, T') ∈ targetPairs n l m p) : (T' \ T).card = m - p :=
  sdiff_card_of_mem_targetPairs_left (mem_targetPairs_comm.mp h)

/-- For a fixed target `T ∈ subsetsOfCard n b` and $p \le m$, the number of targets
`T' ∈ subsetsOfCard n m` meeting `T` in `p` items equals $\binom{b}{p}\binom{n - b}{m - p}$ when
$p \le b$ and `0` otherwise. -/
theorem card_filter_subsetsOfCard_inter_eq {n b m p : ℕ} {T : Finset (Fin n)}
    (hT : T ∈ subsetsOfCard n b) (hpm : p ≤ m) :
    ((subsetsOfCard n m).filter fun T' ↦ (T ∩ T').card = p).card =
      if p ≤ b then b.choose p * (n - b).choose (m - p) else 0 := by
  have hTcard : T.card = b := mem_subsetsOfCard.mp hT
  have hrhs : (if p ≤ b then b.choose p * (n - b).choose (m - p) else 0) =
      b.choose p * (n - b).choose (m - p) := by
    split_ifs with hpb
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  let Tc : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ T
  have hTc_card : Tc.card = n - b := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
      hTcard]
  rw [hrhs, ← hTc_card, ← hTcard, ← Finset.card_powersetCard, ← Finset.card_powersetCard,
    ← Finset.card_product]
  symm
  refine Finset.card_bij' (fun Q _ ↦ Q.1 ∪ Q.2) (fun T' _ ↦ (T ∩ T', T' \ T)) ?_ ?_ ?_ ?_
  · intro Q hQ
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hQ
    have hdisj : Disjoint Q.1 Q.2 := Disjoint.mono hQ.1.1 hQ.2.1 disjoint_sdiff_self_right
    have hinter : T ∩ (Q.1 ∪ Q.2) = Q.1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hxT, h⟩ ↦ h.elim id fun hx2 ↦ ((Finset.mem_sdiff.mp (hQ.2.1 hx2)).2 hxT).elim,
        fun hx1 ↦ ⟨hQ.1.1 hx1, Or.inl hx1⟩⟩
    rw [Finset.mem_filter, mem_subsetsOfCard, Finset.card_union_of_disjoint hdisj, hinter,
      hQ.1.2, hQ.2.2]; exact ⟨by omega, rfl⟩
  · intro T' hT'
    rw [Finset.mem_filter, mem_subsetsOfCard] at hT'
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]; dsimp only
    have hpart : (T' \ T).card + (T ∩ T').card = T'.card := by
      rw [Finset.inter_comm T T',
        ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter T' T),
        Finset.sdiff_union_inter]
    exact ⟨⟨Finset.inter_subset_left, hT'.2⟩,
      ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩, by omega⟩⟩
  · intro Q hQ
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hQ
    ext x <;> simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    · exact ⟨fun ⟨hxT, h⟩ ↦ h.elim id fun hx2 ↦ ((Finset.mem_sdiff.mp (hQ.2.1 hx2)).2 hxT).elim,
        fun hx1 ↦ ⟨hQ.1.1 hx1, Or.inl hx1⟩⟩
    · exact ⟨fun ⟨h, hxnT⟩ ↦ h.elim (fun hx1 ↦ (hxnT (hQ.1.1 hx1)).elim) id,
        fun hx2 ↦ ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hQ.2.1 hx2)).2⟩⟩
  · intro T' _; ext x; by_cases hx : x ∈ T <;> simp [hx]

/-- For $p \le m \le l \le n$, the number of ordered pairs in $\mathcal{T}(n, l, m, p)$ equals the
4-part multinomial coefficient $\binom{n}{p,\; m - p,\; l - p,\; n - l - m + p}$. -/
theorem card_targetPairs {n l m p : ℕ} (hpm : p ≤ m) (hml : m ≤ l) (hln : l ≤ n) :
    (targetPairs n l m p).card = fourMultinomial n p (m - p) (l - p) := by
  have hsum : (targetPairs n l m p).card =
      ∑ T ∈ subsetsOfCard n l, ((subsetsOfCard n m).filter fun T' ↦ (T ∩ T').card = p).card := by
    calc
      (targetPairs n l m p).card
          = ∑ P ∈ subsetsOfCard n l ×ˢ subsetsOfCard n m,
              if (P.1 ∩ P.2).card = p then 1 else 0 := by rw [targetPairs_def, Finset.card_filter]
      _ = ∑ T ∈ subsetsOfCard n l, ∑ T' ∈ subsetsOfCard n m,
            if (T ∩ T').card = p then 1 else 0 := Finset.sum_product _ _ _
      _ = ∑ T ∈ subsetsOfCard n l,
            ((subsetsOfCard n m).filter fun T' ↦ (T ∩ T').card = p).card := by
            congr 1 with T; rw [Finset.card_filter]
  rw [hsum]
  have hconst : ∀ T ∈ subsetsOfCard n l,
      ((subsetsOfCard n m).filter fun T' ↦ (T ∩ T').card = p).card =
        l.choose p * (n - l).choose (m - p) := fun T hT ↦ by
    rw [card_filter_subsetsOfCard_inter_eq hT hpm, ite_eq_left (le_trans hpm hml)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_subsetsOfCard, smul_eq_mul,
    fourMultinomial_eq_choose_mul m (le_trans hpm hml) hln]

/-- The family of unordered target pairs formed from $\mathcal{T}(n, l, m, p)$ via `Sym2.mk`. -/
def unorderedTargetPairs (n l m p : ℕ) : Finset (Sym2 (Finset (Fin n))) :=
  (targetPairs n l m p).image fun P ↦ s(P.1, P.2)

lemma unorderedTargetPairs_def (n l m p : ℕ) :
    unorderedTargetPairs n l m p = (targetPairs n l m p).image fun P ↦ s(P.1, P.2) := rfl

@[simp, grind =]
lemma mem_unorderedTargetPairs {n l m p : ℕ} {z : Sym2 (Finset (Fin n))} :
    z ∈ unorderedTargetPairs n l m p ↔
      ∃ P ∈ targetPairs n l m p, s(P.1, P.2) = z := by
  simp [unorderedTargetPairs]

/-- Closed-form count $Q(n, l, m, p)$ of unordered target pairs in $\mathcal{T}(n, l, m, p)$. -/
def pairProfileCount (n l m p : ℕ) : ℕ :=
  if m < l then fourMultinomial n p (m - p) (l - p)
  else if m = l then fourMultinomial n p (m - p) (m - p) / 2
  else 0

lemma pairProfileCount_def (n l m p : ℕ) :
    pairProfileCount n l m p =
      if m < l then fourMultinomial n p (m - p) (l - p)
      else if m = l then fourMultinomial n p (m - p) (m - p) / 2
      else 0 := rfl

@[simp, grind =]
lemma pairProfileCount_of_lt {n l m p : ℕ} (hml : m < l) :
    pairProfileCount n l m p = fourMultinomial n p (m - p) (l - p) := by
  rw [pairProfileCount_def, ite_eq_left hml]

@[simp, grind =]
lemma pairProfileCount_diag (n m p : ℕ) :
    pairProfileCount n m m p = fourMultinomial n p (m - p) (m - p) / 2 := by
  simp [pairProfileCount]

@[simp, grind =]
lemma pairProfileCount_of_gt {n l m p : ℕ} (hlm : l < m) : pairProfileCount n l m p = 0 := by
  rw [pairProfileCount_def, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma two_mul_card_unorderedTargetPairs_diag {n m p : ℕ} (hpm : p < m) :
    2 * (unorderedTargetPairs n m m p).card = (targetPairs n m m p).card := by
  rw [card_eq_sum_card_fiber (targetPairs n m m p) (fun P ↦ s(P.1, P.2)),
    ← unorderedTargetPairs_def]
  have hfiber : ∀ z ∈ unorderedTargetPairs n m m p,
      ((targetPairs n m m p).filter fun P ↦ s(P.1, P.2) = z).card = 2 := by
    intro z hz
    obtain ⟨⟨T, T'⟩, hTT', rfl⟩ := mem_unorderedTargetPairs.mp hz
    dsimp only at *
    have hne : T ≠ T' := ne_of_mem_targetPairs hpm hTT'
    have hpair_ne : (T, T') ≠ (T', T) := fun h ↦ hne (Prod.mk.inj h).1
    have hset : ((targetPairs n m m p).filter fun P ↦ s(P.1, P.2) = s(T, T')) =
        {(T, T'), (T', T)} := by
      ext ⟨A, B⟩
      simp only [Finset.mem_filter, Sym2.eq, Sym2.rel_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim
        (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hTT', Or.inl ⟨h1, h2⟩⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ mem_targetPairs_comm.mp hTT', Or.inr ⟨h1, h2⟩⟩)⟩
    rw [hset, Finset.card_pair hpair_ne]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Whenever $p < m$, the diagonal 4-part multinomial coefficient
$\binom{n}{p,\; m - p,\; m - p,\; n - 2m + p}$ is even. -/
theorem even_fourMultinomial_diag {n m p : ℕ} (hpm : p < m) :
    Even (fourMultinomial n p (m - p) (m - p)) := by
  by_cases hmn : m ≤ n
  · rw [← card_targetPairs hpm.le le_rfl hmn, ← two_mul_card_unorderedTargetPairs_diag hpm]
    exact ⟨(unorderedTargetPairs n m m p).card, by ring⟩
  · rw [fourMultinomial_of_gt (by omega)]
    exact Even.zero

/-- For $0 \le p \le m \le l \le n$ with $p < l$, the number of unordered target pairs in
$\mathcal{T}(n, l, m, p)$ equals `pairProfileCount n l m p`. -/
theorem card_unorderedTargetPairs {n l m p : ℕ} (hpm : p ≤ m) (hml : m ≤ l) (hln : l ≤ n)
    (hpl : p < l) :
    (unorderedTargetPairs n l m p).card = pairProfileCount n l m p := by
  rcases lt_or_eq_of_le hml with hlt | rfl
  · rw [pairProfileCount_of_lt hlt, unorderedTargetPairs_def, Finset.card_image_of_injOn,
      card_targetPairs hpm hml hln]
    intro ⟨T₁, T₁'⟩ h₁ ⟨T₂, T₂'⟩ h₂ heq
    rw [Finset.mem_coe, mem_targetPairs_iff] at h₁ h₂
    dsimp only at heq
    rw [Sym2.eq, Sym2.rel_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · omega
  · rw [pairProfileCount_diag]
    have h2 := two_mul_card_unorderedTargetPairs_diag (n := n) hpl
    rw [card_targetPairs hpm le_rfl hln] at h2
    omega

lemma two_mul_pairProfileCount_diag {n m p : ℕ} (hpm : p < m) :
    2 * pairProfileCount n m m p = fourMultinomial n p (m - p) (m - p) := by
  rw [pairProfileCount_diag]
  obtain ⟨k, hk⟩ := even_fourMultinomial_diag (n := n) hpm
  omega

/-- Real-valued formula for `pairProfileCount n l m p` when $m \le l$ and $p < l$, showing exact
agreement with the $\frac{1}{2}$ factor when $m = l$. -/
theorem pairProfileCount_cast_real {n l m p : ℕ} (hml : m ≤ l) (hpl : p < l) :
    (pairProfileCount n l m p : ℝ) =
      if m < l then (fourMultinomial n p (m - p) (l - p) : ℝ)
      else (1 / 2 : ℝ) * (fourMultinomial n p (m - p) (m - p) : ℝ) := by
  rcases lt_or_eq_of_le hml with hlt | rfl
  · rw [pairProfileCount_of_lt hlt, ite_eq_left hlt]
  · rw [ite_eq_right (lt_irrefl m)]
    have h2 : ((2 * pairProfileCount n m m p : ℕ) : ℝ) =
        (fourMultinomial n p (m - p) (m - p) : ℝ) := by
      exact_mod_cast two_mul_pairProfileCount_diag hpl
    push_cast at h2
    linarith

end Papers.arxiv_2101_06130
