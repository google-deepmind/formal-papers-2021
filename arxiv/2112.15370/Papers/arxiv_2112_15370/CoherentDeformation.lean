module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Subresultant of
   several univariate polynomials", arXiv:2112.15370 (v4), https://arxiv.org/abs/2112.15370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15370.IncrementalGcd
public import Papers.arxiv_2112_15370.RootSubresultant

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Coherent Root Ordering and Generic Polynomial Deformation

This module formalizes the coherent root ordering along the incremental GCD chain and the
generic polynomial deformation over $K[\alpha_1, \dots, \alpha_{d_0}]$ from Hoon Hong and
Jing Yang, *Subresultant of several univariate polynomials* (`arXiv:2112.15370v4`), under
standard Lean axioms:

- **Block indexing and coherent roots**: `finSigmaEquiv_val`, `finSigmaEquiv_lt_iff`,
  `factorFamily`, `blockSizes`, `blockEquiv`, `factorRoot`, and `coherentRoots`, factoring $F_0$
  and each incremental GCD $G_i$ coherently along the incremental cofactor chain.
- **Generic deformation**: `deformedGcd`, `deformedTuple`, `evalToDeformedRing`, and
  `deformedNumMatrix`, specializing via `coherentRoots` back to $F$ and yielding the determinant
  and row-entry identities for the nonvanishing and vanishing lemmas.

## Main declarations

- `Papers.arxiv_2112_15370.finSigmaEquiv_val`,
  `Papers.arxiv_2112_15370.finSigmaEquiv_lt_iff`: value and order characterizations of
  `finSigmaEquiv`.
- `Papers.arxiv_2112_15370.factorFamily`, `Papers.arxiv_2112_15370.blockSizes`,
  `Papers.arxiv_2112_15370.blockEquiv`, `Papers.arxiv_2112_15370.factorRoot`,
  `Papers.arxiv_2112_15370.coherentRoots`: coherent block factorization and root ordering.
- `Papers.arxiv_2112_15370.deformedGcd`, `Papers.arxiv_2112_15370.deformedTuple`,
  `Papers.arxiv_2112_15370.evalToDeformedRing`,
  `Papers.arxiv_2112_15370.deformedNumMatrix`: generic deformation and numerator matrix.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
- , .

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_15370

/-! ### Block-index value and order characterizations -/

/-- Exact natural-number index of `finSigmaEquiv δ ⟨k, r⟩` as the prefix sum of block sizes
below `k` plus `r.1`. -/
theorem finSigmaEquiv_val :
    ∀ {t : ℕ} (δ : Fin t → ℕ) (k : Fin t) (r : Fin (δ k)),
      (finSigmaEquiv δ ⟨k, r⟩).1 = (∑ j ∈ Finset.univ.filter (· < k), δ j) + r.1
  | 0, _, k, _ => Fin.elim0 k
  | t + 1, δ, k, r => by
    revert r
    refine Fin.cases (motive := fun k ↦ ∀ r : Fin (δ k),
        (finSigmaEquiv δ ⟨k, r⟩).1 = (∑ j ∈ Finset.univ.filter (· < k), δ j) + r.1)
      (fun r ↦ ?_) (fun i' r ↦ ?_) k
    · have hfilt : Finset.univ.filter (fun j : Fin (t + 1) ↦ j < 0) = ∅ := by ext j; simp
      rw [hfilt, Finset.sum_empty, zero_add]; rfl
    · have ih := finSigmaEquiv_val (fun j : Fin t ↦ δ j.succ) i' r
      have hval : (finSigmaEquiv δ ⟨i'.succ, r⟩).1 =
          δ 0 + (finSigmaEquiv (fun j : Fin t ↦ δ j.succ) ⟨i', r⟩).1 := rfl
      have hfilt : Finset.univ.filter (fun j : Fin (t + 1) ↦ j < i'.succ) =
          insert 0 ((Finset.univ.filter (fun j : Fin t ↦ j < i')).map (Fin.succEmb t)) := by
        ext j; refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp [Fin.succ_pos, Fin.succ_lt_succ_iff]
      have hnotmem : (0 : Fin (t + 1)) ∉
          (Finset.univ.filter (fun j : Fin t ↦ j < i')).map (Fin.succEmb t) := by simp
      rw [hval, ih, hfilt, Finset.sum_insert hnotmem, Finset.sum_map]
      simp only [Fin.coe_succEmb]; omega

private lemma prefix_sum_add_le_of_lt {t : ℕ} (δ : Fin t → ℕ) {a b : Fin t} (h : a < b) :
    (∑ j ∈ Finset.univ.filter (· < a), δ j) + δ a ≤ ∑ j ∈ Finset.univ.filter (· < b), δ j := by
  have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj <;> [exact h; exact hj.trans h]
  have h1 := Finset.sum_le_sum_of_subset hsub (f := δ)
  rw [Finset.sum_insert (by simp)] at h1
  omega

/-- Lexicographic order characterization of `finSigmaEquiv δ`. -/
theorem finSigmaEquiv_lt_iff {t : ℕ} (δ : Fin t → ℕ) (p q : Σ k : Fin t, Fin (δ k)) :
    finSigmaEquiv δ p < finSigmaEquiv δ q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) := by
  rcases p with ⟨k₁, r₁⟩; rcases q with ⟨k₂, r₂⟩
  rw [Fin.lt_def, finSigmaEquiv_val, finSigmaEquiv_val]
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hsum_le := prefix_sum_add_le_of_lt δ hlt
    have hr₁ : r₁.1 < δ k₁ := r₁.2
    exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ by omega⟩
  · simp
  · have hsum_le := prefix_sum_add_le_of_lt δ hgt
    have hr₂ : r₂.1 < δ k₂ := r₂.2
    have hnot : ¬ k₁ < k₂ := not_lt_of_gt hgt
    have hne : k₁ ≠ k₂ := ne_of_gt hgt
    exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with h | ⟨h, _⟩ <;> contradiction⟩

/-! ### Coherent root ordering along the incremental GCD chain -/

/-- The family of monic factors `(C_0, ..., C_{t-1}, G_t)` whose product equals the monic
normalization of $F_0$. -/
noncomputable def factorFamily {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) : Fin (t + 1) → K[X] :=
  Fin.snoc (incrementalCofactor F) (polyTupleGcd F)

/-- Definitional unfolding of `factorFamily`. -/
theorem factorFamily_def {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    factorFamily F = Fin.snoc (incrementalCofactor F) (polyTupleGcd F) := by rfl

/-- Evaluation of `factorFamily` on `i.castSucc`. -/
@[simp] theorem factorFamily_castSucc {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin t) :
    factorFamily F i.castSucc = incrementalCofactor F i := by simp [factorFamily_def]

/-- Evaluation of `factorFamily` on `Fin.last t`. -/
@[simp] theorem factorFamily_last {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    factorFamily F (Fin.last t) = polyTupleGcd F := by simp [factorFamily_def]

/-- The block-size vector `(icdeg F 0, ..., icdeg F (t-1), deg (polyTupleGcd F))`. -/
noncomputable def blockSizes {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) : Fin (t + 1) → ℕ :=
  Fin.snoc (icdeg F) (polyTupleGcd F).natDegree

/-- Definitional unfolding of `blockSizes`. -/
theorem blockSizes_def {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    blockSizes F = Fin.snoc (icdeg F) (polyTupleGcd F).natDegree := by rfl

/-- Evaluation of `blockSizes` on `i.castSucc`. -/
@[simp] theorem blockSizes_castSucc {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin t) :
    blockSizes F i.castSucc = icdeg F i := by simp [blockSizes_def]

/-- Evaluation of `blockSizes` on `Fin.last t`. -/
@[simp] theorem blockSizes_last {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    blockSizes F (Fin.last t) = (polyTupleGcd F).natDegree := by simp [blockSizes_def]

/-- Each polynomial in `factorFamily F` is monic whenever $F_0 \ne 0$. -/
theorem factorFamily_monic {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (k : Fin (t + 1)) :
    (factorFamily F k).Monic := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [polyTupleGcd_monic F hF₀]
  · simp [incrementalCofactor_monic F hF₀ i]

/-- Degree identity `(factorFamily F k).natDegree = blockSizes F k`. -/
theorem factorFamily_natDegree {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (k : Fin (t + 1)) :
    (factorFamily F k).natDegree = blockSizes F k := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [icdeg_def]

/-- Total block-size sum identity `∑ k, blockSizes F k = (F 0).natDegree` when $F_0 \ne 0$. -/
theorem sum_blockSizes {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    ∑ k : Fin (t + 1), blockSizes F k = (F 0).natDegree := by
  rw [Fin.sum_univ_castSucc]
  simp only [blockSizes_castSucc, blockSizes_last]
  have hle : (polyTupleGcd F).natDegree ≤ (F 0).natDegree := by
    have h := natDegree_incrementalGcd_antitone F hF₀ (Fin.zero_le (Fin.last t))
    dsimp only at h
    rwa [natDegree_incrementalGcd_zero, ← polyTupleGcd_def] at h
  rw [sum_icdeg_eq F hF₀]; omega

/-- Canonical equivalence indexing the `deg F_0` roots coherently by factor block and within-block
position. -/
noncomputable def blockEquiv {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    (Σ k : Fin (t + 1), Fin (blockSizes F k)) ≃ Fin (F 0).natDegree :=
  (finSigmaEquiv (blockSizes F)).trans (finCongr (sum_blockSizes F hF₀))

/-- Definitional unfolding of `blockEquiv`. -/
theorem blockEquiv_def {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    blockEquiv F hF₀ = (finSigmaEquiv (blockSizes F)).trans (finCongr (sum_blockSizes F hF₀)) := by
  rfl

/-- Prefix sum of `blockSizes F j` over `j < k` equals `deg F_0 - deg G_k`. -/
theorem sum_filter_lt_blockSizes {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (k : Fin (t + 1)) :
    (∑ j ∈ Finset.univ.filter (· < k), blockSizes F j) =
      (F 0).natDegree - (incrementalGcd F k).natDegree := by
  have h1 := sum_icdeg_prefix_add_natDegree F hF₀ k
  have hsum_eq :
      ∑ j ∈ Finset.univ.filter (· < k), blockSizes F j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.castSucc < k), icdeg F j := by
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, ?_⟩) (fun j hj ↦ ?_) (fun a _ b _ h ↦ ?_)
      (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have hlt : j < k := (Finset.mem_filter.mp hj).2
      have hk : k.1 ≤ t := Nat.le_of_lt_succ k.2; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · exact Fin.ext (by simpa using congrArg Fin.val h)
    · refine ⟨j.castSucc, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · have hj_ne : j ≠ Fin.last t := by
        intro heq
        have hlt : j < k := (Finset.mem_filter.mp hj).2
        rw [heq] at hlt; exact (not_lt_of_ge (Fin.le_last k)) hlt
      obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.mpr hj_ne
      conv_lhs => rw [← hj', blockSizes_castSucc]
      congr 1; ext; simp [← hj']
  rw [hsum_eq]; omega

/-- Underlying natural-number index of `blockEquiv F hF₀ ⟨k, r⟩`. -/
theorem blockEquiv_val {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0)
    (k : Fin (t + 1)) (r : Fin (blockSizes F k)) :
    (blockEquiv F hF₀ ⟨k, r⟩).1 =
      (F 0).natDegree - (incrementalGcd F k).natDegree + r.1 := by
  dsimp [blockEquiv]
  rw [finSigmaEquiv_val, sum_filter_lt_blockSizes F hF₀ k]

/-- Characterization of `(F 0).natDegree - (incrementalGcd F i).natDegree ≤ (blockEquiv F hF₀ p).1`
in terms of the block index `i ≤ p.1`. -/
theorem blockEquiv_le_iff {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (i : Fin (t + 1))
    (p : Σ k : Fin (t + 1), Fin (blockSizes F k)) :
    (F 0).natDegree - (incrementalGcd F i).natDegree ≤ (blockEquiv F hF₀ p).1 ↔ i ≤ p.1 := by
  rcases p with ⟨k, r⟩
  rw [blockEquiv_val]
  rcases le_or_gt i k with hik | hki
  · have hdeg_le : (incrementalGcd F k).natDegree ≤ (incrementalGcd F i).natDegree := by
      have h := natDegree_incrementalGcd_antitone F hF₀ hik; dsimp only at h; exact h
    have hdeg_le0 : (incrementalGcd F i).natDegree ≤ (F 0).natDegree := by
      have h := natDegree_incrementalGcd_antitone F hF₀ (Fin.zero_le i)
      dsimp only at h; rwa [natDegree_incrementalGcd_zero] at h
    refine ⟨fun _ ↦ hik, fun _ ↦ by omega⟩
  · have h_lt : (F 0).natDegree - (incrementalGcd F k).natDegree + r.1 <
        (F 0).natDegree - (incrementalGcd F i).natDegree := by
      have hsub : insert k (Finset.univ.filter (· < k)) ⊆ Finset.univ.filter (· < i) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with rfl | hj <;> [exact hki; exact hj.trans hki]
      have hsum_le : (∑ j ∈ Finset.univ.filter (· < k), blockSizes F j) + blockSizes F k ≤
          ∑ j ∈ Finset.univ.filter (· < i), blockSizes F j := by
        have h1 := Finset.sum_le_sum_of_subset hsub (f := blockSizes F)
        rw [Finset.sum_insert (by simp)] at h1; omega
      rw [sum_filter_lt_blockSizes F hF₀ k, sum_filter_lt_blockSizes F hF₀ i] at *
      have hr : r.1 < blockSizes F k := r.2
      omega
    refine ⟨fun h ↦ by omega, fun h ↦ absurd h (not_le_of_gt hki)⟩

/-- Order characterization of `blockEquiv F hF₀`. -/
theorem blockEquiv_lt_iff {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0)
    (p q : Σ k : Fin (t + 1), Fin (blockSizes F k)) :
    blockEquiv F hF₀ p < blockEquiv F hF₀ q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) := by
  dsimp [blockEquiv]; exact finSigmaEquiv_lt_iff (blockSizes F) p q

/-- The `r`-th root of the `k`-th factor `factorFamily F k` over an algebraically closed field. -/
noncomputable def factorRoot {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (k : Fin (t + 1)) (r : Fin (blockSizes F k)) : K :=
  rootTupleOfSplits (IsAlgClosed.splits (factorFamily F k))
    (Fin.cast (factorFamily_natDegree F k).symm r)

/-- Definitional unfolding of `factorRoot`. -/
theorem factorRoot_def {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (k : Fin (t + 1)) (r : Fin (blockSizes F k)) :
    factorRoot F k r = rootTupleOfSplits (IsAlgClosed.splits (factorFamily F k))
      (Fin.cast (factorFamily_natDegree F k).symm r) := by rfl

private lemma map_univ_getElem {α : Type*} :
    ∀ (l : List α) {n : ℕ} (hn : l.length = n),
      Finset.univ.val.map (fun j : Fin n ↦ l[j.1]'(hn.symm ▸ j.2)) = (l : Multiset α)
  | [], 0, _ => by simp
  | [], _ + 1, hn => by simp at hn
  | _ :: _, 0, hn => by simp at hn
  | a :: l, m + 1, hn => by
    have hn' : l.length = m := by simpa using hn
    have huniv :
        (Finset.univ : Finset (Fin (m + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
      ext x; refine Fin.cases ?_ ?_ x <;> simp
    rw [huniv, Finset.insert_val_of_notMem (by simp),
      Finset.image_val_of_injOn (Fin.succ_injective m).injOn,
      Multiset.map_cons, Multiset.map_map]
    simp [map_univ_getElem l hn']

/-- Linear factorization of `factorFamily F k` in terms of `factorRoot F k`. -/
theorem factorFamily_eq_prod {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (k : Fin (t + 1)) :
    factorFamily F k =
      ∏ r : Fin (blockSizes F k), (Polynomial.X - Polynomial.C (factorRoot F k r)) := by
  have hsp := IsAlgClosed.splits (factorFamily F k)
  have heq := hsp.eq_prod_roots_of_monic (factorFamily_monic F hF₀ k)
  have hlen : (factorFamily F k).roots.toList.length = (factorFamily F k).natDegree := by
    rw [Multiset.length_toList, hsp.natDegree_eq_card_roots]
  have hmap : Finset.univ.val.map (rootTupleOfSplits hsp) = (factorFamily F k).roots := by
    change Finset.univ.val.map (fun j : Fin (factorFamily F k).natDegree ↦
      (factorFamily F k).roots.toList[j.1]'(hlen.symm ▸ j.2)) = _
    rw [map_univ_getElem _ hlen, Multiset.coe_toList]
  rw [← hmap, Multiset.map_map, Function.comp_def, Finset.prod_map_val] at heq
  rw [heq]
  refine (Finset.prod_equiv (finCongr (factorFamily_natDegree F k).symm)
    (fun _ ↦ by simp) (fun r _ ↦ rfl)).symm

/-- Coherent root tuple of $F_0$ ordered along the incremental GCD chain. -/
noncomputable def coherentRoots {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) : Fin (F 0).natDegree → K :=
  fun c ↦ let p := (blockEquiv F hF₀).symm c; factorRoot F p.1 p.2

/-- Definitional unfolding of `coherentRoots`. -/
theorem coherentRoots_def {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    coherentRoots F hF₀ =
      fun c ↦ let p := (blockEquiv F hF₀).symm c; factorRoot F p.1 p.2 := by rfl

/-- Tail-product representation of `incrementalGcd F i` via `factorFamily`. -/
theorem incrementalGcd_eq_prod_factors {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin (t + 1)) :
    incrementalGcd F i =
      ∏ k ∈ Finset.univ.filter (fun k : Fin (t + 1) ↦ i ≤ k), factorFamily F k := by
  have hrev : ∀ n : ℕ, (hn : n ≤ t) → incrementalGcd F ⟨t - n, by omega⟩ =
      ∏ k ∈ Finset.univ.filter (fun k : Fin (t + 1) ↦ ⟨t - n, by omega⟩ ≤ k),
        factorFamily F k := by
    intro n; induction n with
    | zero =>
      intro _
      have hlast : (⟨t - 0, by omega⟩ : Fin (t + 1)) = Fin.last t := by ext; simp
      have hfilt :
          Finset.univ.filter (fun k : Fin (t + 1) ↦ Fin.last t ≤ k) = {Fin.last t} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ le_antisymm (Fin.le_last k) h, fun h ↦ h ▸ le_rfl⟩
      rw [hlast, hfilt, Finset.prod_singleton, factorFamily_last, polyTupleGcd_def]
    | succ n ih =>
      intro hn
      have hle_n : n ≤ t := Nat.le_of_succ_le hn
      let idx : Fin t := ⟨t - (n + 1), by omega⟩
      have hcast : idx.castSucc = ⟨t - (n + 1), by omega⟩ := by ext; rfl
      have hsucc : idx.succ = ⟨t - n, by omega⟩ := by
        ext; simp only [idx, Fin.val_succ]; omega
      have hfilt : Finset.univ.filter (fun k : Fin (t + 1) ↦ idx.castSucc ≤ k) =
          insert idx.castSucc (Finset.univ.filter (fun k : Fin (t + 1) ↦ idx.succ ≤ k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [Fin.le_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Nat.succ_le_iff,
          le_iff_eq_or_lt, Fin.ext_iff]; tauto
      have hnotmem :
          idx.castSucc ∉ Finset.univ.filter (fun k : Fin (t + 1) ↦ idx.succ ≤ k) := by
        simp [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      have ih' := ih hle_n; rw [← hsucc] at ih'
      rw [← hcast, hfilt, Finset.prod_insert hnotmem, ← ih', factorFamily_castSucc, mul_comm,
        incrementalGcd_mul_incrementalCofactor]
  have hi := hrev (t - i.1) (Nat.sub_le t i.1)
  have hid : (⟨t - (t - i.1), by omega⟩ : Fin (t + 1)) = i := by
    ext; dsimp only; have := Nat.le_of_lt_succ i.2; omega
  rwa [hid] at hi

/-- Factorization of `incrementalGcd F i` as a tail product over `coherentRoots F hF₀`. -/
theorem incrementalGcd_eq_prod_coherentRoots {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (i : Fin (t + 1)) :
    incrementalGcd F i =
      ∏ c ∈ Finset.univ.filter (fun c : Fin (F 0).natDegree ↦
          (F 0).natDegree - (incrementalGcd F i).natDegree ≤ c.1),
        (Polynomial.X - Polynomial.C (coherentRoots F hF₀ c)) := by
  conv_lhs => rw [incrementalGcd_eq_prod_factors]
  have hprod_fac :
      ∏ k ∈ Finset.univ.filter (fun k : Fin (t + 1) ↦ i ≤ k), factorFamily F k =
        ∏ p ∈ Finset.univ.filter
            (fun p : Σ k : Fin (t + 1), Fin (blockSizes F k) ↦ i ≤ p.1),
          (Polynomial.X - Polynomial.C (factorRoot F p.1 p.2)) := by
    have hsigma :
        (Finset.univ.filter (fun p : Σ k : Fin (t + 1), Fin (blockSizes F k) ↦ i ≤ p.1)) =
          (Finset.univ.filter (fun k : Fin (t + 1) ↦ i ≤ k)).sigma (fun _ ↦ Finset.univ) := by
      ext ⟨k, r⟩; simp
    rw [hsigma, Finset.prod_sigma]
    exact Finset.prod_congr rfl fun k _ ↦ factorFamily_eq_prod F hF₀ k
  rw [hprod_fac]
  refine Finset.prod_bij (fun p _ ↦ blockEquiv F hF₀ p) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ (blockEquiv F hF₀).injective h) (fun c hc ↦ ?_) (fun p _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (blockEquiv_le_iff F hF₀ i p).mpr hp
  · refine ⟨(blockEquiv F hF₀).symm c, ?_, (blockEquiv F hF₀).apply_symm_apply c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact (blockEquiv_le_iff F hF₀ i ((blockEquiv F hF₀).symm c)).mp (by simpa using hc)
  · dsimp only [coherentRoots]; rw [Equiv.symm_apply_apply]

/-- Linear factorization of $F_0$ via `coherentRoots F hF₀`. -/
theorem poly_zero_eq_prod_coherentRoots {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    F 0 = Polynomial.C (F 0).leadingCoeff *
      ∏ c : Fin (F 0).natDegree, (Polynomial.X - Polynomial.C (coherentRoots F hF₀ c)) := by
  have h0 := incrementalGcd_eq_prod_coherentRoots F hF₀ 0
  have hfilt : Finset.univ.filter (fun c : Fin (F 0).natDegree ↦
      (F 0).natDegree - (incrementalGcd F 0).natDegree ≤ c.1) = Finset.univ := by
    ext c; rw [natDegree_incrementalGcd_zero, Nat.sub_self]; simp
  rw [hfilt, incrementalGcd_zero_eq] at h0
  have hlc : (F 0).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF₀
  calc F 0 = Polynomial.C (F 0).leadingCoeff * (F 0 * Polynomial.C (F 0).leadingCoeff⁻¹) := by
        rw [mul_left_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hlc, Polynomial.C_1, mul_one]
    _ = _ := by rw [← h0]

/-- Each coherent root in block `i.castSucc` is a root of the cofactor `incrementalCofactor F i`. -/
theorem factor_eval_coherentRoot {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (i : Fin t) (r : Fin (icdeg F i)) :
    (incrementalCofactor F i).eval
        (coherentRoots F hF₀
          (blockEquiv F hF₀ ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)) = 0 := by
  have hprod := factorFamily_eq_prod F hF₀ i.castSucc
  rw [factorFamily_castSucc] at hprod
  let r' : Fin (blockSizes F i.castSucc) := Fin.cast (blockSizes_castSucc F i).symm r
  rw [hprod, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ r') ?_
  dsimp only [coherentRoots]; rw [Equiv.symm_apply_apply]; simp [r']

/-! ### Generic polynomial deformation over $K[\alpha_1, \dots, \alpha_{d_0}]$ -/

/-- Generic deformed monic GCD polynomial over $K[\alpha_1, \dots, \alpha_{d_0}]$ obtained by
replacing coherent roots by multivariate indeterminates. -/
noncomputable def deformedGcd {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin (t + 1)) :
    (MvPolynomial (Fin (F 0).natDegree) K)[X] :=
  ∏ c ∈ Finset.univ.filter (fun c : Fin (F 0).natDegree ↦
      (F 0).natDegree - (incrementalGcd F i).natDegree ≤ c.1),
    (Polynomial.X - Polynomial.C (MvPolynomial.X c))

/-- Definitional unfolding of `deformedGcd`. -/
theorem deformedGcd_def {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin (t + 1)) :
    deformedGcd F i =
      ∏ c ∈ Finset.univ.filter (fun c : Fin (F 0).natDegree ↦
          (F 0).natDegree - (incrementalGcd F i).natDegree ≤ c.1),
        (Polynomial.X - Polynomial.C (MvPolynomial.X c)) := by rfl

/-- Generic deformed polynomial tuple $\tilde{F}$ over $K[\alpha_1, \dots, \alpha_{d_0}]$. -/
noncomputable def deformedTuple {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) :
    Fin (t + 1) → (MvPolynomial (Fin (F 0).natDegree) K)[X] :=
  Fin.cases
    (Polynomial.C (MvPolynomial.C (F 0).leadingCoeff) * deformedGcd F 0)
    (fun i ↦ deformedGcd F i.succ * ((F i.succ / incrementalGcd F i.succ).map MvPolynomial.C))

/-- Definitional unfolding of `deformedTuple`. -/
theorem deformedTuple_def {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    deformedTuple F =
      Fin.cases
        (Polynomial.C (MvPolynomial.C (F 0).leadingCoeff) * deformedGcd F 0)
        (fun i ↦ deformedGcd F i.succ *
          ((F i.succ / incrementalGcd F i.succ).map MvPolynomial.C)) := by rfl

/-- Evaluation of `deformedTuple` at index `0`. -/
theorem deformedTuple_zero {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    deformedTuple F 0 =
      Polynomial.C (MvPolynomial.C (F 0).leadingCoeff) * deformedGcd F 0 := by rfl

/-- Evaluation of `deformedTuple` at successor index `i.succ`. -/
theorem deformedTuple_succ {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin t) :
    deformedTuple F i.succ =
      deformedGcd F i.succ * ((F i.succ / incrementalGcd F i.succ).map MvPolynomial.C) := by rfl

/-- Each `deformedGcd F i` is monic. -/
theorem deformedGcd_monic {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin (t + 1)) : (deformedGcd F i).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- Full product formula for `deformedGcd F 0`. -/
theorem deformedGcd_zero_eq {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    deformedGcd F 0 =
      ∏ c : Fin (F 0).natDegree, (Polynomial.X - Polynomial.C (MvPolynomial.X c)) := by
  rw [deformedGcd_def]
  have hfilt : Finset.univ.filter (fun c : Fin (F 0).natDegree ↦
      (F 0).natDegree - (incrementalGcd F 0).natDegree ≤ c.1) = Finset.univ := by
    ext c; rw [natDegree_incrementalGcd_zero, Nat.sub_self]; simp
  rw [hfilt]

/-- Degree preservation `(deformedTuple F 0).natDegree = (F 0).natDegree` when $F_0 \ne 0$. -/
theorem deformedTuple_zero_natDegree {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    (deformedTuple F 0).natDegree = (F 0).natDegree := by
  rw [deformedTuple_zero, deformedGcd_zero_eq]
  have hlc_ne : MvPolynomial.C (F 0).leadingCoeff ≠
      (0 : MvPolynomial (Fin (F 0).natDegree) K) := by
    simpa [MvPolynomial.C_eq_zero] using Polynomial.leadingCoeff_ne_zero.mpr hF₀
  rw [Polynomial.natDegree_C_mul hlc_ne, Polynomial.natDegree_prod_of_monic _ _
    (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp

/-- Specialization of `deformedTuple F` at `coherentRoots F hF₀` recovers `F`. -/
theorem deformedTuple_map_eval {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (j : Fin (t + 1)) :
    (deformedTuple F j).map (MvPolynomial.eval (coherentRoots F hF₀)) = F j := by
  have hGmap : ∀ i : Fin (t + 1),
      (deformedGcd F i).map (MvPolynomial.eval (coherentRoots F hF₀)) = incrementalGcd F i := by
    intro i; rw [deformedGcd_def, Polynomial.map_prod]
    conv_rhs => rw [incrementalGcd_eq_prod_coherentRoots F hF₀ i]
    exact Finset.prod_congr rfl fun c _ ↦ by simp
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [deformedTuple_zero, Polynomial.map_mul, Polynomial.map_C, hGmap 0]
    simp only [MvPolynomial.eval_C]
    rw [incrementalGcd_zero_eq, ← mul_assoc, mul_comm (Polynomial.C (F 0).leadingCoeff) (F 0),
      mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hF₀),
      Polynomial.C_1, mul_one]
  · rw [deformedTuple_succ, Polynomial.map_mul, hGmap i.succ, Polynomial.map_map]
    have hid : (MvPolynomial.eval (coherentRoots F hF₀)).comp MvPolynomial.C = RingHom.id K := by
      ext x; simp
    rw [hid, Polynomial.map_id]
    exact EuclideanDomain.mul_div_cancel' (incrementalGcd_ne_zero F hF₀ i.succ)
      (incrementalGcd_dvd_succ_poly F i)

/-- Vanishing of `(deformedTuple F i.succ).eval (MvPolynomial.X c)` for tail-block variables `c`. -/
theorem deformedTuple_succ_eval_X_eq_zero {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin t) {c : Fin (F 0).natDegree}
    (hc : (F 0).natDegree - (incrementalGcd F i.succ).natDegree ≤ c.1) :
    (deformedTuple F i.succ).eval (MvPolynomial.X c) = 0 := by
  rw [deformedTuple_succ, Polynomial.eval_mul, deformedGcd_def, Polynomial.eval_prod]
  have hmem : c ∈ Finset.univ.filter (fun c' : Fin (F 0).natDegree ↦
      (F 0).natDegree - (incrementalGcd F i.succ).natDegree ≤ c'.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
  rw [Finset.prod_eq_zero hmem (by simp), zero_mul]

/-- Ring homomorphism substituting the deformed root indeterminates into the generic
`subresVandermondeQuot` ring over `(deformedTuple F 0).natDegree`. -/
noncomputable def evalToDeformedRing {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    MvPolynomial (Fin (deformedTuple F 0).natDegree)
        ((MvPolynomial (Fin (F 0).natDegree) K)[X]) →+*
      (MvPolynomial (Fin (F 0).natDegree) K)[X] :=
  MvPolynomial.eval fun c ↦
    Polynomial.C (MvPolynomial.X (finCongr (deformedTuple_zero_natDegree F hF₀) c))

/-- Definitional unfolding of `evalToDeformedRing`. -/
theorem evalToDeformedRing_def {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    evalToDeformedRing F hF₀ =
      MvPolynomial.eval fun c ↦
        Polynomial.C (MvPolynomial.X (finCongr (deformedTuple_zero_natDegree F hF₀) c)) := by
  rfl

/-- Deformed subresultant numerator matrix over $K[\alpha_1, \dots, \alpha_{d_0}][X]$. -/
noncomputable def deformedNumMatrix {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    Matrix (Fin ((F 0).natDegree + 1)) (Fin ((F 0).natDegree + 1))
      ((MvPolynomial (Fin (F 0).natDegree) K)[X]) :=
  let hdeg₀ := deformedTuple_zero_natDegree F hF₀
  let hδ' : ∑ i : Fin t, δ i ≤ (deformedTuple F 0).natDegree := hdeg₀.symm ▸ hδ
  let e₁ : Fin ((F 0).natDegree + 1) ≃ Fin ((deformedTuple F 0).natDegree + 1) :=
    finCongr (by rw [hdeg₀])
  ((subresNumMatrix (deformedTuple F) δ hδ').map (evalToDeformedRing F hF₀)).submatrix e₁ e₁

/-- Definitional unfolding of `deformedNumMatrix`. -/
theorem deformedNumMatrix_def {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    deformedNumMatrix F hF₀ δ hδ =
      let hdeg₀ := deformedTuple_zero_natDegree F hF₀
      let hδ' : ∑ i : Fin t, δ i ≤ (deformedTuple F 0).natDegree := hdeg₀.symm ▸ hδ
      let e₁ : Fin ((F 0).natDegree + 1) ≃ Fin ((deformedTuple F 0).natDegree + 1) :=
        finCongr (by rw [hdeg₀])
      ((subresNumMatrix (deformedTuple F) δ hδ').map (evalToDeformedRing F hF₀)).submatrix
        e₁ e₁ := by rfl

/-- Specialization of the deformed Vandermonde quotient under `coherentRoots` recovers the
evaluated Vandermonde quotient of `F`. -/
theorem evalToDeformedRing_subresVandermondeQuot_map {K : Type*} [Field K] [IsAlgClosed K]
    {t : ℕ} (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    (evalToDeformedRing F hF₀
        (subresVandermondeQuot (deformedTuple F) δ
          ((deformedTuple_zero_natDegree F hF₀).symm ▸ hδ))).map
        (MvPolynomial.eval (coherentRoots F hF₀)) =
      MvPolynomial.eval (fun c ↦ Polynomial.C (coherentRoots F hF₀ c))
        (subresVandermondeQuot F δ hδ) := by
  let α := coherentRoots F hF₀
  let φ : MvPolynomial (Fin (F 0).natDegree) K →+* K := MvPolynomial.eval α
  have hF_eq : (fun j : Fin (t + 1) ↦ (deformedTuple F j).map φ) = F :=
    funext (deformedTuple_map_eval F hF₀)
  have hdeg₀ := deformedTuple_zero_natDegree F hF₀
  have hdeg_map : ((deformedTuple F 0).map φ).natDegree = (deformedTuple F 0).natDegree := by
    rw [congrFun hF_eq 0, hdeg₀]
  have hδ' : ∑ i : Fin t, δ i ≤ (deformedTuple F 0).natDegree := hdeg₀.symm ▸ hδ
  have hmap := map_subresVandermondeQuot φ (deformedTuple F) δ hδ' hdeg_map
  have hcomm : (Polynomial.mapRingHom φ).comp (evalToDeformedRing F hF₀) =
      (MvPolynomial.eval fun c ↦ Polynomial.C (α (finCongr hdeg₀ c))).comp
        (MvPolynomial.map (Polynomial.mapRingHom φ)) := by
    refine MvPolynomial.ringHom_ext (fun p ↦ ?_) (fun c ↦ ?_)
    · simp [evalToDeformedRing, Polynomial.coe_mapRingHom]
    · simp [evalToDeformedRing, φ, α]
  have h1 := RingHom.congr_fun hcomm (subresVandermondeQuot (deformedTuple F) δ hδ')
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at h1
  rw [h1, hmap, MvPolynomial.eval_rename]
  have heq_quot : ∀ {G : Fin (t + 1) → K[X]} (hGF : G = F)
      (hGδ : ∑ i : Fin t, δ i ≤ (G 0).natDegree)
      (hGdeg : (G 0).natDegree = (deformedTuple F 0).natDegree),
      MvPolynomial.eval (fun c ↦ Polynomial.C (α (finCongr hdeg₀ (finCongr hGdeg c))))
          (subresVandermondeQuot G δ hGδ) =
        MvPolynomial.eval (fun c ↦ Polynomial.C (α c)) (subresVandermondeQuot F δ hδ) := by
    intro G hGF hGδ hGdeg; subst G
    have hidx : ∀ c : Fin (F 0).natDegree, finCongr hdeg₀ (finCongr hGdeg c) = c := fun c ↦ by
      ext; rfl
    simp_rw [hidx]
  exact heq_quot hF_eq (hdeg_map.symm ▸ hδ') hdeg_map

/-- Determinant factorization `(deformedNumMatrix F hF₀ δ hδ).det = Q * V` in
$K[\alpha_1, \dots, \alpha_{d_0}][X]$. -/
theorem det_deformedNumMatrix_eq {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    (deformedNumMatrix F hF₀ δ hδ).det =
      evalToDeformedRing F hF₀
          (subresVandermondeQuot (deformedTuple F) δ
            ((deformedTuple_zero_natDegree F hF₀).symm ▸ hδ)) *
        Polynomial.C
          (Matrix.vandermonde
            (MvPolynomial.X : Fin (F 0).natDegree → MvPolynomial (Fin (F 0).natDegree) K)).det := by
  let hdeg₀ := deformedTuple_zero_natDegree F hF₀
  let hδ' : ∑ i : Fin t, δ i ≤ (deformedTuple F 0).natDegree := hdeg₀.symm ▸ hδ
  let e₁ : Fin ((F 0).natDegree + 1) ≃ Fin ((deformedTuple F 0).natDegree + 1) :=
    finCongr (by rw [hdeg₀])
  have hsub : (deformedNumMatrix F hF₀ δ hδ).det =
      ((subresNumMatrix (deformedTuple F) δ hδ').map (evalToDeformedRing F hF₀)).det :=
    Matrix.det_submatrix_equiv_self e₁ _
  rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← subresVandermondeQuot_mul_det_vandermonde_eq_det_numMatrix (deformedTuple F) δ hδ', map_mul]
  congr 1; rw [RingHom.map_det, RingHom.map_det]
  let e₀ : Fin (deformedTuple F 0).natDegree ≃ Fin (F 0).natDegree := finCongr hdeg₀
  rw [← Matrix.det_submatrix_equiv_self e₀.symm]
  congr 1; ext i j; simp [evalToDeformedRing, e₀]

/-- Evaluation of `evalToDeformedRing` on `Polynomial.aeval` of `p.map Polynomial.C`. -/
theorem evalToDeformedRing_aeval_map_C {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0)
    (c : Fin (F 0).natDegree) (p : (MvPolynomial (Fin (F 0).natDegree) K)[X]) :
    evalToDeformedRing F hF₀
        (Polynomial.aeval
          (MvPolynomial.X ((finCongr (deformedTuple_zero_natDegree F hF₀)).symm c))
          (p.map Polynomial.C)) =
      Polynomial.C (p.eval (MvPolynomial.X c)) := by
  induction p using Polynomial.induction_on with
  | C a => simp [evalToDeformedRing]
  | add p₁ p₂ h₁ h₂ =>
    rw [Polynomial.map_add, map_add, map_add, h₁, h₂, Polynomial.eval_add, map_add]
  | monomial n a _ =>
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Polynomial.aeval_X,
      evalToDeformedRing, MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Equiv.apply_symm_apply]

/-- Transport of `(subresNumRowEquiv δ hm).symm` across degree equality `m = n`. -/
theorem subresNumRowEquiv_cast {t : ℕ} (δ : Fin t → ℕ) {m n : ℕ} (hmn : m = n)
    (hm : ∑ i : Fin t, δ i ≤ m) (hn : ∑ i : Fin t, δ i ≤ n) (row : Fin (m + 1)) :
    (subresNumRowEquiv δ hn).symm (finCongr (by omega) row) =
      match (subresNumRowEquiv δ hm).symm row with
      | Sum.inl p => Sum.inl p
      | Sum.inr r => Sum.inr (finCongr (by omega) r) := by
  obtain ⟨s, hs⟩ := (subresNumRowEquiv δ hm).surjective row
  subst hs; rw [Equiv.symm_apply_apply]
  rcases s with ⟨i, r⟩ | r <;> [rw [Equiv.symm_apply_eq]; rw [Equiv.symm_apply_eq]] <;>
    exact Fin.ext (by simp)

private lemma deformedNumMatrix_apply_eq {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) (row col : Fin ((F 0).natDegree + 1)) :
    deformedNumMatrix F hF₀ δ hδ row col =
      evalToDeformedRing F hF₀
        (subresNumMatrix (deformedTuple F) δ ((deformedTuple_zero_natDegree F hF₀).symm ▸ hδ)
          (finCongr (by rw [deformedTuple_zero_natDegree F hF₀]) row)
          (finCongr (by rw [deformedTuple_zero_natDegree F hF₀]) col)) := rfl

private lemma evalToDeformedRing_X_symm {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (c : Fin (F 0).natDegree) :
    evalToDeformedRing F hF₀
        (MvPolynomial.X ((finCongr (deformedTuple_zero_natDegree F hF₀)).symm c)) =
      Polynomial.C (MvPolynomial.X c) := by
  simp [evalToDeformedRing]

/-- Entry formula for `deformedNumMatrix` on an `inl` row and `c.castSucc` column. -/
theorem deformedNumMatrix_apply_of_inl_castSucc {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) {row : Fin ((F 0).natDegree + 1)}
    {i : Fin t} {r : Fin (δ i)} (hrow : (subresNumRowEquiv δ hδ).symm row = Sum.inl ⟨i, r⟩)
    (c : Fin (F 0).natDegree) :
    deformedNumMatrix F hF₀ δ hδ row c.castSucc =
      Polynomial.C
        (MvPolynomial.X c ^ r.1 * (deformedTuple F i.succ).eval (MvPolynomial.X c)) := by
  let hdeg₀ := deformedTuple_zero_natDegree F hF₀
  have hrow' := subresNumRowEquiv_cast δ hdeg₀.symm hδ (hdeg₀.symm ▸ hδ) row
  rw [hrow] at hrow'
  rw [deformedNumMatrix_apply_eq, subresNumMatrix_apply, hrow',
    show finCongr (by rw [hdeg₀]) c.castSucc = ((finCongr hdeg₀).symm c).castSucc from rfl]
  dsimp only
  rw [Fin.lastCases_castSucc, map_mul, map_pow, evalToDeformedRing_X_symm, ← Polynomial.C_pow,
    evalToDeformedRing_aeval_map_C, Polynomial.C_mul]

/-- Entry formula for `deformedNumMatrix` on an `inl` row and the last column. -/
theorem deformedNumMatrix_apply_of_inl_last {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) {row : Fin ((F 0).natDegree + 1)}
    {i : Fin t} {r : Fin (δ i)} (hrow : (subresNumRowEquiv δ hδ).symm row = Sum.inl ⟨i, r⟩) :
    deformedNumMatrix F hF₀ δ hδ row (Fin.last (F 0).natDegree) = 0 := by
  let hdeg₀ := deformedTuple_zero_natDegree F hF₀
  have hecol : finCongr (by rw [hdeg₀]) (Fin.last (F 0).natDegree) =
      Fin.last (deformedTuple F 0).natDegree := by ext; simp [hdeg₀]
  have hrow' := subresNumRowEquiv_cast δ hdeg₀.symm hδ (hdeg₀.symm ▸ hδ) row
  rw [hrow] at hrow'
  rw [deformedNumMatrix_apply_eq, subresNumMatrix_apply, hrow', hecol]
  dsimp only; rw [Fin.lastCases_last, map_zero]

/-- Entry formula for `deformedNumMatrix` on an `inr` row and `c.castSucc` column. -/
theorem deformedNumMatrix_apply_of_inr_castSucc {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree)
    {row : Fin ((F 0).natDegree + 1)} {r : Fin (1 + (F 0).natDegree - ∑ i : Fin t, δ i)}
    (hrow : (subresNumRowEquiv δ hδ).symm row = Sum.inr r) (c : Fin (F 0).natDegree) :
    deformedNumMatrix F hF₀ δ hδ row c.castSucc = Polynomial.C (MvPolynomial.X c ^ r.1) := by
  let hdeg₀ := deformedTuple_zero_natDegree F hF₀
  have hrow' := subresNumRowEquiv_cast δ hdeg₀.symm hδ (hdeg₀.symm ▸ hδ) row
  rw [hrow] at hrow'
  rw [deformedNumMatrix_apply_eq, subresNumMatrix_apply, hrow',
    show finCongr (by rw [hdeg₀]) c.castSucc = ((finCongr hdeg₀).symm c).castSucc from rfl]
  dsimp only
  rw [Fin.lastCases_castSucc, map_pow, evalToDeformedRing_X_symm, ← Polynomial.C_pow]; rfl

/-- Entry formula for `deformedNumMatrix` on an `inr` row and the last column. -/
theorem deformedNumMatrix_apply_of_inr_last {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree)
    {row : Fin ((F 0).natDegree + 1)} {r : Fin (1 + (F 0).natDegree - ∑ i : Fin t, δ i)}
    (hrow : (subresNumRowEquiv δ hδ).symm row = Sum.inr r) :
    deformedNumMatrix F hF₀ δ hδ row (Fin.last (F 0).natDegree) = Polynomial.X ^ r.1 := by
  let hdeg₀ := deformedTuple_zero_natDegree F hF₀
  have hecol : finCongr (by rw [hdeg₀]) (Fin.last (F 0).natDegree) =
      Fin.last (deformedTuple F 0).natDegree := by ext; simp [hdeg₀]
  have hrow' := subresNumRowEquiv_cast δ hdeg₀.symm hδ (hdeg₀.symm ▸ hδ) row
  rw [hrow] at hrow'
  rw [deformedNumMatrix_apply_eq, subresNumMatrix_apply, hrow', hecol]
  dsimp only; rw [Fin.lastCases_last]; simp [evalToDeformedRing]

end Papers.arxiv_2112_15370

end
