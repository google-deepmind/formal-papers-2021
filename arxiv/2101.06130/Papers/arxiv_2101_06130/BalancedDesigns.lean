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

public import Mathlib.Order.Interval.Finset.Nat
public import «Papers».arxiv_2101_06130.SetFamilies
public import «Papers».arxiv_2101_06130.TargetPairs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Design Sets and Rényi Coefficients in Group Testing

This module formalizes three-region intersection profiles $(u, v, r)$, balanced design sets,
exact constant-weight intersection counts $R(n, l, m, p, u, v, r)$, and closed-form Rényi
collision counts for truncated, additive, and binary group testing observation functions.

## Main declarations

- `Papers.«arxiv-2101.06130».interProfileSet`, `Papers.«arxiv-2101.06130».interProfileCount`,
  `Papers.«arxiv-2101.06130».IsBalancedDesignSet`, `Papers.«arxiv-2101.06130».profileCoeffR`:
  three-region intersection profiles $(u, v, r)$ relative to `(T, T')`, balanced design families,
  and the constant-weight evaluation `interProfileCount_subsetsOfCard`.
- `Papers.«arxiv-2101.06130».renyiCount`, `Papers.«arxiv-2101.06130».renyiCoeffTrunc`,
  `Papers.«arxiv-2101.06130».renyiCoeffAdditive`, `Papers.«arxiv-2101.06130».renyiCoeffBinary`:
  Rényi collision counts and their closed-form constant-weight evaluations
  `renyiCount_truncTestFun_subsetsOfCard`, `renyiCount_additiveTestFun_subsetsOfCard`, and
  `renyiCount_binaryTestFun_subsetsOfCard`.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 2.6 (`\label{sec:2.6}`), `\label{def_R}`, `\label{ae:param_g}`, Lemma 3 (`\label{th:R}`,
  `\label{eq:RR}`) — `interProfileSet`, `interProfileCount`, `IsBalancedDesignSet`,
  `profileCoeffR`, `interProfileCount_subsetsOfCard`, `isBalancedDesignSet_subsetsOfCard`,
  `isBalancedDesignSet_subsetsLeCard`, `sum_profileCoeffR`.
- Section 3.1 (`\label{sec:3.1}`), Theorem 3 (`\label{th:k_ij}`, `\label{eq:k_ij-2}`) and
  Appendix A — `renyiCoeffTrunc`, `renyiCount_truncTestFun_subsetsOfCard`, `renyiCoeffTrunc_diag`.
- Section 3.2 (`\label{sec:3.2}`), Lemma 4 (`\label{th:ak_ij}`) — `renyiCoeffAdditive`,
  `renyiCoeffTrunc_eq_renyiCoeffAdditive`, `renyiCount_additiveTestFun_subsetsOfCard`.
- Section 4.1 (`\label{sec:4.1}`), Theorem 5 (`\label{th:k_ijb2}`, `\label{eq:k_ijb0}`) and
  Appendix A — `renyiCoeffBinary`, `renyiCoeffTrunc_one_eq_renyiCoeffBinary`,
  `renyiCount_binaryTestFun_subsetsOfCard`, `renyiCoeffBinary_cast_real`.

## Formalization notes

- In `arXiv:2101.06130v2`, Section 3.1 (line 1092), following Theorem 3 (`\label{th:k_ij}`), the
  prose states that under the convention of Lemma 3 (`\label{th:R}`), $K(\mathcal{X}, n, d, d, d)
  = 0$ for all $d = 0, \ldots, n$. Evaluating `\eqref{eq:k_ij-2}` and `\eqref{eq:RR}` at
  $l = m = p = d \le n$ yields $\binom{n}{s}$ (`renyiCoeffTrunc_diag`), which is positive whenever
  $s \le n$.
-/

@[expose] public section

namespace Papers.arxiv_2101_06130

/-! ### Balanced design sets and intersection profile counts -/

/-- The subset of tests `X ∈ Dset` meeting `T \ T'`, `T' \ T`, and `T ∩ T'` in `u`, `v`, and `r`
items respectively. -/
def interProfileSet {n : ℕ} (Dset : Finset (Finset (Fin n))) (T T' : Finset (Fin n))
    (u v r : ℕ) : Finset (Finset (Fin n)) :=
  Dset.filter fun X ↦
    (X ∩ (T \ T')).card = u ∧ (X ∩ (T' \ T)).card = v ∧ (X ∩ (T ∩ T')).card = r

lemma interProfileSet_def {n : ℕ} (Dset : Finset (Finset (Fin n))) (T T' : Finset (Fin n))
    (u v r : ℕ) :
    interProfileSet Dset T T' u v r =
      Dset.filter fun X ↦
        (X ∩ (T \ T')).card = u ∧ (X ∩ (T' \ T)).card = v ∧ (X ∩ (T ∩ T')).card = r := rfl

@[simp, grind =]
lemma mem_interProfileSet {n : ℕ} {Dset : Finset (Finset (Fin n))} {T T' X : Finset (Fin n)}
    {u v r : ℕ} :
    X ∈ interProfileSet Dset T T' u v r ↔
      X ∈ Dset ∧ (X ∩ (T \ T')).card = u ∧ (X ∩ (T' \ T)).card = v ∧
        (X ∩ (T ∩ T')).card = r := by
  simp [interProfileSet]

/-- The count $R(n, l, m, p, u, v, r)$ of tests in `Dset` with intersection profile `(u, v, r)`
relative to `(T, T')`. -/
def interProfileCount {n : ℕ} (Dset : Finset (Finset (Fin n))) (T T' : Finset (Fin n))
    (u v r : ℕ) : ℕ :=
  (interProfileSet Dset T T' u v r).card

lemma interProfileCount_def {n : ℕ} (Dset : Finset (Finset (Fin n))) (T T' : Finset (Fin n))
    (u v r : ℕ) :
    interProfileCount Dset T T' u v r = (interProfileSet Dset T T' u v r).card := rfl

@[simp]
lemma interProfileCount_empty {n : ℕ} (T T' : Finset (Fin n)) (u v r : ℕ) :
    interProfileCount ∅ T T' u v r = 0 := by simp [interProfileCount, interProfileSet]

lemma interProfileCount_union_of_disjoint {n : ℕ} {D₁ D₂ : Finset (Finset (Fin n))}
    (hd : Disjoint D₁ D₂) (T T' : Finset (Fin n)) (u v r : ℕ) :
    interProfileCount (D₁ ∪ D₂) T T' u v r =
      interProfileCount D₁ T T' u v r + interProfileCount D₂ T T' u v r := by
  rw [interProfileCount_def, interProfileSet_def, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd), ← interProfileSet_def,
    ← interProfileSet_def, ← interProfileCount_def, ← interProfileCount_def]

/-- A design family `Dset` on `Fin n` is balanced if for every admissible profile `(l, m, p)` with
$0 \le p \le m \le l \le n$ and $p < l$, the intersection profile counts
`interProfileCount Dset T T' u v r` do not depend on the choice of `(T, T') ∈ targetPairs n l m p`.
-/
def IsBalancedDesignSet (n : ℕ) (Dset : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃l m p : ℕ⦄, p ≤ m → m ≤ l → l ≤ n → p < l →
    ∀ ⦃T₁ T₁' T₂ T₂' : Finset (Fin n)⦄,
      (T₁, T₁') ∈ targetPairs n l m p → (T₂, T₂') ∈ targetPairs n l m p →
      ∀ u v r : ℕ, interProfileCount Dset T₁ T₁' u v r = interProfileCount Dset T₂ T₂' u v r

lemma isBalancedDesignSet_def (n : ℕ) (Dset : Finset (Finset (Fin n))) :
    IsBalancedDesignSet n Dset =
      (∀ ⦃l m p : ℕ⦄, p ≤ m → m ≤ l → l ≤ n → p < l →
        ∀ ⦃T₁ T₁' T₂ T₂' : Finset (Fin n)⦄,
          (T₁, T₁') ∈ targetPairs n l m p → (T₂, T₂') ∈ targetPairs n l m p →
          ∀ u v r : ℕ,
            interProfileCount Dset T₁ T₁' u v r = interProfileCount Dset T₂ T₂' u v r) := rfl

@[simp, grind =]
lemma isBalancedDesignSet_iff {n : ℕ} {Dset : Finset (Finset (Fin n))} :
    IsBalancedDesignSet n Dset ↔
      ∀ ⦃l m p : ℕ⦄, p ≤ m → m ≤ l → l ≤ n → p < l →
        ∀ ⦃T₁ T₁' T₂ T₂' : Finset (Fin n)⦄,
          (T₁, T₁') ∈ targetPairs n l m p → (T₂, T₂') ∈ targetPairs n l m p →
          ∀ u v r : ℕ,
            interProfileCount Dset T₁ T₁' u v r = interProfileCount Dset T₂ T₂' u v r := Iff.rfl

lemma isBalancedDesignSet_empty (n : ℕ) : IsBalancedDesignSet n ∅ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp

/-- The union of two disjoint balanced design families is balanced. -/
lemma IsBalancedDesignSet.disjoint_union {n : ℕ} {D₁ D₂ : Finset (Finset (Fin n))}
    (h₁ : IsBalancedDesignSet n D₁) (h₂ : IsBalancedDesignSet n D₂) (hd : Disjoint D₁ D₂) :
    IsBalancedDesignSet n (D₁ ∪ D₂) := by
  intro l m p hpm hml hln hpl T₁ T₁' T₂ T₂' hT₁ hT₂ u v r
  rw [interProfileCount_union_of_disjoint hd, interProfileCount_union_of_disjoint hd,
    h₁ hpm hml hln hpl hT₁ hT₂ u v r, h₂ hpm hml hln hpl hT₁ hT₂ u v r]

/-- A pairwise-disjoint indexed union of balanced design families is balanced. -/
lemma IsBalancedDesignSet.biUnion {ι : Type*} {n : ℕ} {S : Finset ι}
    {F : ι → Finset (Finset (Fin n))} (hbal : ∀ i ∈ S, IsBalancedDesignSet n (F i))
    (hd : (S : Set ι).PairwiseDisjoint F) :
    IsBalancedDesignSet n (S.biUnion F) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert]
    refine (hbal a (Finset.mem_insert_self a s)).disjoint_union
      (ih (fun i hi ↦ hbal i (Finset.mem_insert_of_mem hi))
        (hd.subset fun x hx ↦ Finset.mem_insert_of_mem hx)) ?_
    rw [Finset.disjoint_biUnion_right]
    exact fun b hb ↦ hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
      fun hab ↦ ha (hab ▸ hb)

/-- Closed-form intersection profile count $R(n, l, m, p, u, v, r)$ for the constant-weight design
family $\mathcal{P}_n^s$. -/
def profileCoeffR (n s l m p u v r : ℕ) : ℕ :=
  p.choose r * (l - p).choose u * (m - p).choose v *
    intChoose ((n : ℤ) - l - m + p) ((s : ℤ) - r - u - v)

lemma profileCoeffR_def (n s l m p u v r : ℕ) :
    profileCoeffR n s l m p u v r =
      p.choose r * (l - p).choose u * (m - p).choose v *
        intChoose ((n : ℤ) - l - m + p) ((s : ℤ) - r - u - v) := rfl

/-- For every target pair `(T, T') ∈ targetPairs n l m p` and all parameters `s u v r : ℕ`, the
intersection profile count on $\mathcal{P}_n^s$ equals `profileCoeffR n s l m p u v r`. -/
theorem interProfileCount_subsetsOfCard {n l m p : ℕ} {T T' : Finset (Fin n)}
    (hTT' : (T, T') ∈ targetPairs n l m p) (s u v r : ℕ) :
    interProfileCount (subsetsOfCard n s) T T' u v r = profileCoeffR n s l m p u v r := by
  obtain ⟨hT_card, hT'_card, hA₃_card⟩ := mem_targetPairs_iff.mp hTT'
  have hpl : p ≤ l := le_left_of_mem_targetPairs hTT'
  have hlmp : l + m ≤ n + p := le_of_mem_targetPairs hTT'
  have hA₁_card : (T \ T').card = l - p := sdiff_card_of_mem_targetPairs_left hTT'
  have hA₂_card : (T' \ T).card = m - p := sdiff_card_of_mem_targetPairs_right hTT'
  let A₄ : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ (T ∪ T')
  have hA₄_card : A₄.card = n + p - l - m := by
    have hunion := Finset.card_union_add_card_inter T T'
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ (T ∪ T')), Finset.card_univ,
      Fintype.card_fin]; omega
  by_cases hs : r + u + v ≤ s
  · let w : ℕ := s - r - u - v
    have hcast_n : ((n + p - l - m : ℕ) : ℤ) = (n : ℤ) - l - m + p := by omega
    have hcast_s : ((w : ℕ) : ℤ) = (s : ℤ) - r - u - v := by omega
    rw [profileCoeffR_def, ← hcast_n, ← hcast_s, intChoose_natCast]
    let prodSet :=
      ((T ∩ T').powersetCard r ×ˢ (T \ T').powersetCard u) ×ˢ
        ((T' \ T).powersetCard v ×ˢ A₄.powersetCard w)
    have hprod_card : prodSet.card =
        p.choose r * (l - p).choose u * (m - p).choose v * (n + p - l - m).choose w := by
      simp only [prodSet, Finset.card_product, Finset.card_powersetCard, hA₁_card, hA₂_card,
        hA₃_card, hA₄_card]; ring
    have hrecover : ∀ Q ∈ prodSet,
        (((Q.1.1 ∪ Q.1.2) ∪ (Q.2.1 ∪ Q.2.2)) ∩ (T ∩ T') = Q.1.1) ∧
          (((Q.1.1 ∪ Q.1.2) ∪ (Q.2.1 ∪ Q.2.2)) ∩ (T \ T') = Q.1.2) ∧
          (((Q.1.1 ∪ Q.1.2) ∪ (Q.2.1 ∪ Q.2.2)) ∩ (T' \ T) = Q.2.1) ∧
          (((Q.1.1 ∪ Q.1.2) ∪ (Q.2.1 ∪ Q.2.2)) ∩ A₄ = Q.2.2) := by
      intro Q hQ
      simp only [prodSet, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, A₄] at hQ
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext x; simp [A₄]; grind)
    rw [← hprod_card, interProfileCount_def]
    symm
    refine Finset.card_bij' (fun Q _ ↦ (Q.1.1 ∪ Q.1.2) ∪ (Q.2.1 ∪ Q.2.2))
      (fun X _ ↦ ((X ∩ (T ∩ T'), X ∩ (T \ T')), (X ∩ (T' \ T), X ∩ A₄))) ?_ ?_ ?_ ?_
    · intro Q hQ
      obtain ⟨hi3, hi1, hi2, _⟩ := hrecover Q hQ
      simp only [prodSet, Finset.mem_product, Finset.mem_powersetCard] at hQ
      obtain ⟨⟨⟨hQ3, hQ3c⟩, ⟨hQ1, hQ1c⟩⟩, ⟨⟨hQ2, hQ2c⟩, ⟨hQ4, hQ4c⟩⟩⟩ := hQ
      have hd31 : Disjoint Q.1.1 Q.1.2 := Finset.disjoint_left.mpr fun x hx3 hx1 ↦ by
        have := hQ3 hx3; have := hQ1 hx1; grind
      have hd24 : Disjoint Q.2.1 Q.2.2 := Finset.disjoint_left.mpr fun x hx2 hx4 ↦ by
        have := hQ2 hx2; have := hQ4 hx4; grind
      have hdhalf : Disjoint (Q.1.1 ∪ Q.1.2) (Q.2.1 ∪ Q.2.2) :=
        Finset.disjoint_left.mpr fun x hxL hxR ↦ by
          rcases Finset.mem_union.mp hxL with hx3 | hx1 <;>
            rcases Finset.mem_union.mp hxR with hx2 | hx4
          · have := hQ3 hx3; have := hQ2 hx2; grind
          · have := hQ3 hx3; have := hQ4 hx4; grind
          · have := hQ1 hx1; have := hQ2 hx2; grind
          · have := hQ1 hx1; have := hQ4 hx4; grind
      rw [mem_interProfileSet, mem_subsetsOfCard, Finset.card_union_of_disjoint hdhalf,
        Finset.card_union_of_disjoint hd31, Finset.card_union_of_disjoint hd24, hi1, hi2, hi3,
        hQ3c, hQ1c, hQ2c, hQ4c]
      exact ⟨by omega, rfl, rfl, rfl⟩
    · intro X hX
      obtain ⟨hXs, hXu, hXv, hXr⟩ := by rwa [mem_interProfileSet, mem_subsetsOfCard] at hX
      have hdL : Disjoint (X ∩ (T ∩ T')) (X ∩ (T \ T')) := Finset.disjoint_left.mpr (by grind)
      have hdR : Disjoint (X ∩ (T' \ T)) (X ∩ A₄) := Finset.disjoint_left.mpr (by grind)
      have hdLR : Disjoint ((X ∩ (T ∩ T')) ∪ (X ∩ (T \ T'))) ((X ∩ (T' \ T)) ∪ (X ∩ A₄)) :=
        Finset.disjoint_left.mpr (by grind)
      have hXeq : ((X ∩ (T ∩ T')) ∪ (X ∩ (T \ T'))) ∪ ((X ∩ (T' \ T)) ∪ (X ∩ A₄)) = X := by
        ext x; by_cases hxT : x ∈ T <;> by_cases hxT' : x ∈ T' <;> simp [A₄, hxT, hxT']
      have hcard_sum :
          (X ∩ (T ∩ T')).card + (X ∩ (T \ T')).card + ((X ∩ (T' \ T)).card + (X ∩ A₄).card) =
            X.card := by
        rw [← Finset.card_union_of_disjoint hdL, ← Finset.card_union_of_disjoint hdR,
          ← Finset.card_union_of_disjoint hdLR, hXeq]
      simp only [prodSet, Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨⟨Finset.inter_subset_right, hXr⟩, ⟨Finset.inter_subset_right, hXu⟩⟩,
        ⟨⟨Finset.inter_subset_right, hXv⟩, ⟨Finset.inter_subset_right, by omega⟩⟩⟩
    · intro Q hQ
      obtain ⟨hi3, hi1, hi2, hi4⟩ := hrecover Q hQ
      exact Prod.ext (Prod.ext hi3 hi1) (Prod.ext hi2 hi4)
    · intro X _
      ext x; by_cases hxT : x ∈ T <;> by_cases hxT' : x ∈ T' <;> simp [A₄, hxT, hxT']
  · rw [profileCoeffR_def, intChoose_of_neg_right (by omega), mul_zero, interProfileCount_def,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro X hX
    obtain ⟨hXs, hXu, hXv, hXr⟩ := by rwa [mem_interProfileSet, mem_subsetsOfCard] at hX
    have hd12 : Disjoint (X ∩ (T \ T')) (X ∩ (T' \ T)) := Finset.disjoint_left.mpr (by grind)
    have hd123 : Disjoint ((X ∩ (T \ T')) ∪ (X ∩ (T' \ T))) (X ∩ (T ∩ T')) :=
      Finset.disjoint_left.mpr (by grind)
    have hle := Finset.card_le_card (s := ((X ∩ (T \ T')) ∪ (X ∩ (T' \ T))) ∪ (X ∩ (T ∩ T')))
      (t := X) (fun x hx ↦ by grind)
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hXu, hXv, hXr,
      hXs] at hle
    omega

/-- Constant-weight design families $\mathcal{P}_n^s$ are balanced for all `n` and `s`. -/
theorem isBalancedDesignSet_subsetsOfCard (n s : ℕ) :
    IsBalancedDesignSet n (subsetsOfCard n s) := by
  intro _ _ _ _ _ _ _ _ _ _ _ hT₁ hT₂ u v r
  rw [interProfileCount_subsetsOfCard hT₁, interProfileCount_subsetsOfCard hT₂]

/-- Bounded-weight design families $\mathcal{P}_n^{\le s}$ are balanced for all `n` and `s`. -/
theorem isBalancedDesignSet_subsetsLeCard (n s : ℕ) :
    IsBalancedDesignSet n (subsetsLeCard n s) := by
  rw [subsetsLeCard_eq_biUnion]
  exact IsBalancedDesignSet.biUnion (fun k _ ↦ isBalancedDesignSet_subsetsOfCard n k)
    (pairwiseDisjoint_subsetsOfCard n _)

/-- Size-restricted design families $\bigcup_{j \in B} \mathcal{P}_n^j$ are balanced for all `n`
and `B`. -/
theorem isBalancedDesignSet_subsetsInSizes (n : ℕ) (B : Finset ℕ) :
    IsBalancedDesignSet n (subsetsInSizes n B) :=
  IsBalancedDesignSet.biUnion (fun k _ ↦ isBalancedDesignSet_subsetsOfCard n k)
    (pairwiseDisjoint_subsetsOfCard n _)

/-- Summing `profileCoeffR n s l m p u v r` over all profile indices $(r, u, v)$ recovers the total
number $\binom{n}{s}$ of constant-weight tests whenever $p \le m \le l \le n$ and
$l + m \le n + p$. -/
theorem sum_profileCoeffR {n s l m p : ℕ} (hpm : p ≤ m) (hml : m ≤ l) (hln : l ≤ n)
    (hlmp : l + m ≤ n + p) :
    (∑ r ∈ Finset.range (p + 1), ∑ u ∈ Finset.range (l - p + 1),
      ∑ v ∈ Finset.range (m - p + 1), profileCoeffR n s l m p u v r) = n.choose s := by
  have hstep_v : ∀ r u : ℕ,
      (∑ v ∈ Finset.range (m - p + 1), profileCoeffR n s l m p u v r) =
        p.choose r * (l - p).choose u * intChoose ((n : ℤ) - l) ((s : ℤ) - r - u) := fun r u ↦ by
    have hrew : ∀ v : ℕ, profileCoeffR n s l m p u v r =
        (p.choose r * (l - p).choose u) *
          ((m - p).choose v * intChoose ((n : ℤ) - l - m + p) (((s : ℤ) - r - u) - v)) := fun v ↦ by
      rw [profileCoeffR_def]
      have hsub : (s : ℤ) - r - u - v = ((s : ℤ) - r - u) - v := by ring
      rw [hsub]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [sum_choose_mul_intChoose_of_nonneg (m - p) (by omega) ((s : ℤ) - r - u)]
    have hbase : ((m - p : ℕ) : ℤ) + ((n : ℤ) - l - m + p) = (n : ℤ) - l := by omega
    rw [hbase]
  simp_rw [hstep_v]
  have hstep_u : ∀ r : ℕ,
      (∑ u ∈ Finset.range (l - p + 1),
          p.choose r * (l - p).choose u * intChoose ((n : ℤ) - l) ((s : ℤ) - r - u)) =
        p.choose r * intChoose ((n : ℤ) - p) ((s : ℤ) - r) := fun r ↦ by
    have hrew : ∀ u : ℕ,
        p.choose r * (l - p).choose u * intChoose ((n : ℤ) - l) ((s : ℤ) - r - u) =
          p.choose r * ((l - p).choose u * intChoose ((n : ℤ) - l) (((s : ℤ) - r) - u)) :=
      fun u ↦ by
        have hsub : (s : ℤ) - r - u = ((s : ℤ) - r) - u := by ring
        rw [hsub, mul_assoc]
    simp_rw [hrew, ← Finset.mul_sum]
    rw [sum_choose_mul_intChoose_of_nonneg (l - p) (by omega) ((s : ℤ) - r)]
    have hbase : ((l - p : ℕ) : ℤ) + ((n : ℤ) - l) = (n : ℤ) - p := by omega
    rw [hbase]
  simp_rw [hstep_u]
  rw [sum_choose_mul_intChoose_of_nonneg p (by omega) (s : ℤ)]
  have hbase : (p : ℤ) + ((n : ℤ) - p) = (n : ℤ) := by ring
  rw [hbase, intChoose_natCast]

/-! ### Rényi collision counts and closed-form coefficients -/

/-- The Rényi count $k_{ij} = |\{X \in \mathcal{X} : f(X, T_1) = f(X, T_2)\}|$ of tests in `Dset`
failing to separate targets `T₁` and `T₂` under observation function `f`. -/
def renyiCount {χ τ υ : Type*} [DecidableEq υ] (f : χ → τ → υ) (Dset : Finset χ)
    (T₁ T₂ : τ) : ℕ :=
  (Dset.filter fun X ↦ f X T₁ = f X T₂).card

lemma renyiCount_def {χ τ υ : Type*} [DecidableEq υ] (f : χ → τ → υ) (Dset : Finset χ)
    (T₁ T₂ : τ) :
    renyiCount f Dset T₁ T₂ = (Dset.filter fun X ↦ f X T₁ = f X T₂).card := rfl

@[simp, grind =]
lemma renyiCount_self {χ τ υ : Type*} [DecidableEq υ] (f : χ → τ → υ) (Dset : Finset χ) (T : τ) :
    renyiCount f Dset T T = Dset.card := by simp [renyiCount]

lemma renyiCount_comm {χ τ υ : Type*} [DecidableEq υ] (f : χ → τ → υ) (Dset : Finset χ)
    (T₁ T₂ : τ) :
    renyiCount f Dset T₁ T₂ = renyiCount f Dset T₂ T₁ := by simp only [renyiCount, eq_comm]

lemma renyiCount_le_card {χ τ υ : Type*} [DecidableEq υ] (f : χ → τ → υ) (Dset : Finset χ)
    (T₁ T₂ : τ) :
    renyiCount f Dset T₁ T₂ ≤ Dset.card := Finset.card_filter_le _ _

/-- Closed-form Rényi coefficient $K(\mathcal{P}_n^s, n, l, m, p)$ for the $\bar{h}$-truncated test
function $f_{\bar{h}}(X, T) = \min(\bar{h}, |X \cap T|)$ on $\mathcal{P}_n^s$. -/
def renyiCoeffTrunc (h n s l m p : ℕ) : ℕ :=
  (∑ r ∈ Finset.range (p + 1), ∑ u ∈ Finset.range (m - p + 1), profileCoeffR n s l m p u u r) +
    (∑ r ∈ Finset.range (p + 1), ∑ u ∈ Finset.Ico (h - r) (l - p + 1),
      ∑ v ∈ Finset.Ico (u + 1) (m - p + 1), profileCoeffR n s l m p u v r) +
    (∑ r ∈ Finset.range (p + 1), ∑ v ∈ Finset.Ico (h - r) (m - p + 1),
      ∑ u ∈ Finset.Ico (v + 1) (l - p + 1), profileCoeffR n s l m p u v r)

lemma renyiCoeffTrunc_def (h n s l m p : ℕ) :
    renyiCoeffTrunc h n s l m p =
      (∑ r ∈ Finset.range (p + 1), ∑ u ∈ Finset.range (m - p + 1), profileCoeffR n s l m p u u r) +
        (∑ r ∈ Finset.range (p + 1), ∑ u ∈ Finset.Ico (h - r) (l - p + 1),
          ∑ v ∈ Finset.Ico (u + 1) (m - p + 1), profileCoeffR n s l m p u v r) +
        (∑ r ∈ Finset.range (p + 1), ∑ v ∈ Finset.Ico (h - r) (m - p + 1),
          ∑ u ∈ Finset.Ico (v + 1) (l - p + 1), profileCoeffR n s l m p u v r) := rfl

private lemma sum_Ico_eq_sum_range_ite (c a b : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ u ∈ Finset.range (b + 1), ∑ v ∈ Finset.range (a + 1),
        if c ≤ u ∧ u + 1 ≤ v then f u v else 0) =
      ∑ u ∈ Finset.Ico c (b + 1), ∑ v ∈ Finset.Ico (u + 1) (a + 1), f u v := by
  have hIco1 : Finset.Ico c (b + 1) = (Finset.range (b + 1)).filter (c ≤ ·) := by
    ext u; simp [Finset.mem_Ico, Finset.mem_range, and_comm]
  rw [hIco1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hIco2 : Finset.Ico (u + 1) (a + 1) = (Finset.range (a + 1)).filter (u + 1 ≤ ·) := by
    ext v; simp [Finset.mem_Ico, Finset.mem_range, and_comm]
  rw [hIco2, Finset.sum_filter]
  by_cases hcu : c ≤ u
  · rw [ite_eq_left hcu]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [hcu]
  · rw [ite_eq_right hcu]
    exact Finset.sum_eq_zero fun v _ ↦ by simp [hcu]

private lemma sum_ite_min_eq {h r a b : ℕ} (hab : a ≤ b) (g : ℕ → ℕ → ℕ) :
    (∑ u ∈ Finset.range (b + 1), ∑ v ∈ Finset.range (a + 1),
        if min h (u + r) = min h (v + r) then g u v else 0) =
      (∑ u ∈ Finset.range (a + 1), g u u) +
        (∑ u ∈ Finset.Ico (h - r) (b + 1), ∑ v ∈ Finset.Ico (u + 1) (a + 1), g u v) +
        (∑ v ∈ Finset.Ico (h - r) (a + 1), ∑ u ∈ Finset.Ico (v + 1) (b + 1), g u v) := by
  have hsplit : ∀ u v : ℕ,
      (if min h (u + r) = min h (v + r) then g u v else 0) =
        (if u = v then g u v else 0) +
          (if h - r ≤ u ∧ u + 1 ≤ v then g u v else 0) +
          (if h - r ≤ v ∧ v + 1 ≤ u then g u v else 0) := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · rcases lt_or_gt_of_ne huv with hlt | hgt
      · have h1 : ¬ (h - r ≤ v ∧ v + 1 ≤ u) := by omega
        by_cases hru : h - r ≤ u
        · rw [ite_eq_left (by omega), ite_eq_right huv, ite_eq_left ⟨hru, hlt⟩, ite_eq_right h1]
          omega
        · rw [ite_eq_right (by omega), ite_eq_right huv, ite_eq_right (by omega), ite_eq_right h1]
      · have h1 : ¬ (h - r ≤ u ∧ u + 1 ≤ v) := by omega
        by_cases hrv : h - r ≤ v
        · rw [ite_eq_left (by omega), ite_eq_right huv, ite_eq_right h1, ite_eq_left ⟨hrv, hgt⟩]
          omega
        · rw [ite_eq_right (by omega), ite_eq_right huv, ite_eq_right h1, ite_eq_right (by omega)]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ u ∈ Finset.range (b + 1), ∑ v ∈ Finset.range (a + 1),
      if u = v then g u v else 0) = ∑ u ∈ Finset.range (a + 1), g u u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.sum_ite_eq', ite_eq_left]
    exact Finset.mem_range.mpr (by rw [Finset.mem_range] at hv; omega)
  have h2 := sum_Ico_eq_sum_range_ite (h - r) a b g
  have h3 : (∑ u ∈ Finset.range (b + 1), ∑ v ∈ Finset.range (a + 1),
      if h - r ≤ v ∧ v + 1 ≤ u then g u v else 0) =
      ∑ v ∈ Finset.Ico (h - r) (a + 1), ∑ u ∈ Finset.Ico (v + 1) (b + 1), g u v := by
    rw [Finset.sum_comm]
    exact sum_Ico_eq_sum_range_ite (h - r) b a fun v u ↦ g u v
  rw [h1, h2, h3]

private lemma card_inter_eq_add_sdiff_inter {n : ℕ} (X T T' : Finset (Fin n)) :
    (X ∩ T).card = (X ∩ (T \ T')).card + (X ∩ (T ∩ T')).card := by
  have hd : Disjoint (X ∩ (T \ T')) (X ∩ (T ∩ T')) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2
      (Finset.mem_inter.mp (Finset.mem_inter.mp hx2).2).2
  have hunion : (X ∩ (T \ T')) ∪ (X ∩ (T ∩ T')) = X ∩ T := by
    ext x; by_cases hxT' : x ∈ T' <;> simp [hxT']
  rw [← Finset.card_union_of_disjoint hd, hunion]

private lemma renyiCount_truncTestFun_eq_sum_interProfileCount {h n l m p : ℕ}
    (Dset : Finset (Finset (Fin n))) {T₁ T₂ : Finset (Fin n)}
    (hT : (T₁, T₂) ∈ targetPairs n l m p) :
    renyiCount (truncTestFun h) Dset T₁ T₂ =
      ∑ r ∈ Finset.range (p + 1), ∑ u ∈ Finset.range (l - p + 1), ∑ v ∈ Finset.range (m - p + 1),
        if min h (u + r) = min h (v + r) then interProfileCount Dset T₁ T₂ u v r else 0 := by
  let S := Dset.filter fun X ↦ truncTestFun h X T₁ = truncTestFun h X T₂
  let grid := Finset.range (p + 1) ×ˢ (Finset.range (l - p + 1) ×ˢ Finset.range (m - p + 1))
  let prof : Finset (Fin n) → ℕ × ℕ × ℕ :=
    fun X ↦ ((X ∩ (T₁ ∩ T₂)).card, (X ∩ (T₁ \ T₂)).card, (X ∩ (T₂ \ T₁)).card)
  have hmem_grid : ∀ X : Finset (Fin n), prof X ∈ grid := fun X ↦ by
    have hp : (X ∩ (T₁ ∩ T₂)).card ≤ p :=
      (mem_targetPairs_iff.mp hT).2.2 ▸ Finset.card_le_card Finset.inter_subset_right
    have hu : (X ∩ (T₁ \ T₂)).card ≤ l - p :=
      sdiff_card_of_mem_targetPairs_left hT ▸ Finset.card_le_card Finset.inter_subset_right
    have hv : (X ∩ (T₂ \ T₁)).card ≤ m - p :=
      sdiff_card_of_mem_targetPairs_right hT ▸ Finset.card_le_card Finset.inter_subset_right
    simp only [grid, prof, Finset.mem_product, Finset.mem_range]; omega
  have hpart : S.card = ∑ q ∈ grid, (S.filter fun X ↦ prof X = q).card :=
    (card_eq_sum_card_fiber S prof).trans <| by
      rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun X _ ↦ hmem_grid X)]
      intro q _ hnot
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun X hX hEq ↦ hnot (hEq ▸ Finset.mem_image_of_mem prof hX)
  rw [renyiCount_def, hpart, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hfib : (S.filter fun X ↦ prof X = (r, u, v)) =
      if min h (u + r) = min h (v + r) then interProfileSet Dset T₁ T₂ u v r else ∅ := by
    ext X; dsimp only [S, prof]
    rw [Finset.mem_filter, Finset.mem_filter, Prod.mk.injEq, Prod.mk.injEq, truncTestFun_def,
      truncTestFun_def, card_inter_eq_add_sdiff_inter X T₁ T₂,
      card_inter_eq_add_sdiff_inter X T₂ T₁, Finset.inter_comm T₂ T₁]
    split_ifs with hmin
    · rw [mem_interProfileSet]
      exact ⟨fun ⟨⟨hXD, _⟩, hr, hu, hv⟩ ↦ ⟨hXD, hu, hv, hr⟩,
        fun ⟨hXD, hu, hv, hr⟩ ↦ ⟨⟨hXD, by rw [hu, hv, hr, hmin]⟩, hr, hu, hv⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, hEq⟩ hr hu hv; rw [hu, hv, hr] at hEq; exact hmin hEq
  rw [hfib]; split_ifs <;> simp [interProfileCount]

/-- On any balanced design family `Dset`, the $\bar{h}$-truncated Rényi count
`renyiCount (truncTestFun h) Dset T₁ T₂` depends only on the profile $(l, m, p)$ whenever
$0 \le p \le m \le l \le n$ and $p < l$. -/
theorem IsBalancedDesignSet.renyiCount_truncTestFun_eq {h n l m p : ℕ}
    {Dset : Finset (Finset (Fin n))} (hbal : IsBalancedDesignSet n Dset)
    (hpm : p ≤ m) (hml : m ≤ l) (hln : l ≤ n) (hpl : p < l)
    {T₁ T₁' T₂ T₂' : Finset (Fin n)} (hT₁ : (T₁, T₁') ∈ targetPairs n l m p)
    (hT₂ : (T₂, T₂') ∈ targetPairs n l m p) :
    renyiCount (truncTestFun h) Dset T₁ T₁' = renyiCount (truncTestFun h) Dset T₂ T₂' := by
  rw [renyiCount_truncTestFun_eq_sum_interProfileCount Dset hT₁,
    renyiCount_truncTestFun_eq_sum_interProfileCount Dset hT₂]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hbal hpm hml hln hpl hT₁ hT₂ u v r]

/-- Closed-form evaluation of the $\bar{h}$-truncated Rényi count on the constant-weight design
family $\mathcal{P}_n^s$ for any target pair `(T₁, T₂) ∈ targetPairs n l m p` with $m \le l$. -/
theorem renyiCount_truncTestFun_subsetsOfCard {h n s l m p : ℕ} {T₁ T₂ : Finset (Fin n)}
    (hml : m ≤ l) (hT : (T₁, T₂) ∈ targetPairs n l m p) :
    renyiCount (truncTestFun h) (subsetsOfCard n s) T₁ T₂ = renyiCoeffTrunc h n s l m p := by
  rw [renyiCount_truncTestFun_eq_sum_interProfileCount (subsetsOfCard n s) hT]
  simp_rw [fun r u v ↦ interProfileCount_subsetsOfCard hT s u v r]
  rw [Finset.sum_congr rfl (fun r _ ↦ sum_ite_min_eq (Nat.sub_le_sub_right hml p)
      fun u v ↦ profileCoeffR n s l m p u v r),
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← renyiCoeffTrunc_def]

/-- Diagonal evaluation of `renyiCoeffTrunc`: for every $d \le n$, evaluating the 3-sum expression
at $l = m = p = d$ gives $\binom{n}{s}$. -/
theorem renyiCoeffTrunc_diag (h n s : ℕ) {d : ℕ} (hd : d ≤ n) :
    renyiCoeffTrunc h n s d d d = n.choose s := by
  have hrew : renyiCoeffTrunc h n s d d d =
      ∑ r ∈ Finset.range (d + 1), ∑ u ∈ Finset.range (d - d + 1), ∑ v ∈ Finset.range (d - d + 1),
        if min h (u + r) = min h (v + r) then profileCoeffR n s d d d u v r else 0 := by
    rw [renyiCoeffTrunc_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦
      (sum_ite_min_eq le_rfl fun u v ↦ profileCoeffR n s d d d u v r).symm
  rw [hrew, ← sum_profileCoeffR (s := s) le_rfl le_rfl hd (by omega)]
  exact Finset.sum_congr rfl fun r _ ↦ by simp

/-- Closed-form Rényi coefficient $K(\mathcal{P}_n^s, n, l, m, p)$ for the additive test function
$f_\infty(X, T) = |X \cap T|$ on $\mathcal{P}_n^s$. -/
def renyiCoeffAdditive (n s l m p : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (m - p + 1),
    (l - p).choose u * (m - p).choose u * intChoose ((n : ℤ) - l - m + 2 * p) ((s : ℤ) - 2 * u)

lemma renyiCoeffAdditive_def (n s l m p : ℕ) :
    renyiCoeffAdditive n s l m p =
      ∑ u ∈ Finset.range (m - p + 1),
        (l - p).choose u * (m - p).choose u *
          intChoose ((n : ℤ) - l - m + 2 * p) ((s : ℤ) - 2 * u) := rfl

/-- When $n \le \bar{h}$ and $p \le m \le l \le n$ with $l + m \le n + p$, the truncated Rényi
coefficient simplifies to `renyiCoeffAdditive n s l m p`. -/
theorem renyiCoeffTrunc_eq_renyiCoeffAdditive {h n s l m p : ℕ} (hh : n ≤ h) (hpm : p ≤ m)
    (hml : m ≤ l) (hln : l ≤ n) (hlmp : l + m ≤ n + p) :
    renyiCoeffTrunc h n s l m p = renyiCoeffAdditive n s l m p := by
  rw [renyiCoeffTrunc_def]
  have hzero2 : (∑ r ∈ Finset.range (p + 1), ∑ u ∈ Finset.Ico (h - r) (l - p + 1),
      ∑ v ∈ Finset.Ico (u + 1) (m - p + 1), profileCoeffR n s l m p u v r) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by
      rw [Finset.mem_range] at hr; rw [Finset.mem_Ico] at hu hv; omega
  have hzero3 : (∑ r ∈ Finset.range (p + 1), ∑ v ∈ Finset.Ico (h - r) (m - p + 1),
      ∑ u ∈ Finset.Ico (v + 1) (l - p + 1), profileCoeffR n s l m p u v r) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun u hu ↦ by
      rw [Finset.mem_range] at hr; rw [Finset.mem_Ico] at hu hv; omega
  rw [hzero2, hzero3, add_zero, add_zero, Finset.sum_comm, renyiCoeffAdditive_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hrew : ∀ r : ℕ, profileCoeffR n s l m p u u r = ((l - p).choose u * (m - p).choose u) *
      (p.choose r * intChoose ((n : ℤ) - l - m + p) (((s : ℤ) - 2 * u) - r)) := fun r ↦ by
    rw [profileCoeffR_def]
    have hsub : (s : ℤ) - r - u - u = ((s : ℤ) - 2 * u) - r := by ring
    rw [hsub]; ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [sum_choose_mul_intChoose_of_nonneg p (by omega) ((s : ℤ) - 2 * u)]
  have hbase : (p : ℤ) + ((n : ℤ) - l - m + p) = (n : ℤ) - l - m + 2 * p := by ring
  rw [hbase]

/-- On any balanced design family `Dset`, the additive Rényi count depends only on $(l, m, p)$
whenever $0 \le p \le m \le l \le n$ and $p < l$. -/
theorem IsBalancedDesignSet.renyiCount_additiveTestFun_eq {n l m p : ℕ}
    {Dset : Finset (Finset (Fin n))} (hbal : IsBalancedDesignSet n Dset)
    (hpm : p ≤ m) (hml : m ≤ l) (hln : l ≤ n) (hpl : p < l)
    {T₁ T₁' T₂ T₂' : Finset (Fin n)} (hT₁ : (T₁, T₁') ∈ targetPairs n l m p)
    (hT₂ : (T₂, T₂') ∈ targetPairs n l m p) :
    renyiCount additiveTestFun Dset T₁ T₁' = renyiCount additiveTestFun Dset T₂ T₂' := by
  have heq : (truncTestFun n : Finset (Fin n) → Finset (Fin n) → ℕ) = additiveTestFun := by
    ext X T; exact truncTestFun_eq_additiveTestFun_of_ge le_rfl X T
  rw [← heq]; exact hbal.renyiCount_truncTestFun_eq hpm hml hln hpl hT₁ hT₂

/-- Closed-form evaluation of the additive Rényi count on $\mathcal{P}_n^s$ for any target pair
`(T₁, T₂) ∈ targetPairs n l m p` with $m \le l$. -/
theorem renyiCount_additiveTestFun_subsetsOfCard {n s l m p : ℕ} {T₁ T₂ : Finset (Fin n)}
    (hml : m ≤ l) (hT : (T₁, T₂) ∈ targetPairs n l m p) :
    renyiCount additiveTestFun (subsetsOfCard n s) T₁ T₂ = renyiCoeffAdditive n s l m p := by
  have heq : (truncTestFun n : Finset (Fin n) → Finset (Fin n) → ℕ) = additiveTestFun := by
    ext X T; exact truncTestFun_eq_additiveTestFun_of_ge le_rfl X T
  rw [← heq, renyiCount_truncTestFun_subsetsOfCard hml hT]
  exact renyiCoeffTrunc_eq_renyiCoeffAdditive le_rfl (le_right_of_mem_targetPairs hT) hml
    (left_le_of_mem_targetPairs hT) (le_of_mem_targetPairs hT)

/-- Closed-form Rényi coefficient $K(\mathcal{P}_n^s, n, l, m, p)$ for the binary test function
$f_1$ on $\mathcal{P}_n^s$. -/
def renyiCoeffBinary (n s l m p : ℕ) : ℕ :=
  ((n.choose s : ℤ) - intChoose ((n : ℤ) - l) s - intChoose ((n : ℤ) - m) s +
    2 * intChoose ((n : ℤ) - l - m + p) s).toNat

lemma renyiCoeffBinary_def (n s l m p : ℕ) :
    renyiCoeffBinary n s l m p =
      ((n.choose s : ℤ) - intChoose ((n : ℤ) - l) s - intChoose ((n : ℤ) - m) s +
        2 * intChoose ((n : ℤ) - l - m + p) s).toNat := rfl

private lemma sum_double_ite_zero_ne_zero (a b : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ u ∈ Finset.range (a + 1), ∑ v ∈ Finset.range (b + 1),
        if v = 0 ∧ u ≠ 0 then f u v else 0) + f 0 0 = ∑ u ∈ Finset.range (a + 1), f u 0 := by
  have hin : ∀ u : ℕ, (∑ v ∈ Finset.range (b + 1), if v = 0 ∧ u ≠ 0 then f u v else 0) =
      if u = 0 then 0 else f u 0 := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp
    · rw [Finset.sum_eq_single 0]
      · simp [hu]
      · intro v _ hv0; simp [hv0]
      · simp
  simp_rw [hin]
  rw [Finset.sum_range_succ' (fun u ↦ if u = 0 then 0 else f u 0) a,
    Finset.sum_range_succ' (fun u ↦ f u 0) a]; simp

private lemma renyiCoeffTrunc_one_add_eq {n s l m p : ℕ} (hpm : p ≤ m) (hml : m ≤ l) (hln : l ≤ n)
    (hlmp : l + m ≤ n + p) :
    renyiCoeffTrunc 1 n s l m p + intChoose ((n : ℤ) - l) s + intChoose ((n : ℤ) - m) s =
      n.choose s + 2 * intChoose ((n : ℤ) - l - m + p) s := by
  have htrunc : renyiCoeffTrunc 1 n s l m p =
      ∑ r ∈ Finset.range (p + 1), ∑ u ∈ Finset.range (l - p + 1), ∑ v ∈ Finset.range (m - p + 1),
        if min 1 (u + r) = min 1 (v + r) then profileCoeffR n s l m p u v r else 0 := by
    rw [renyiCoeffTrunc_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦
      (sum_ite_min_eq (Nat.sub_le_sub_right hml p) fun u v ↦ profileCoeffR n s l m p u v r).symm
  let diffSum := ∑ r ∈ Finset.range (p + 1), ∑ u ∈ Finset.range (l - p + 1),
    ∑ v ∈ Finset.range (m - p + 1),
      if min 1 (u + r) ≠ min 1 (v + r) then profileCoeffR n s l m p u v r else 0
  have hpart : renyiCoeffTrunc 1 n s l m p + diffSum = n.choose s := by
    rw [htrunc, ← Finset.sum_add_distrib, ← sum_profileCoeffR hpm hml hln hlmp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hEq : min 1 (u + r) = min 1 (v + r) <;> simp [hEq]
  have hdiff_r : diffSum = ∑ u ∈ Finset.range (l - p + 1), ∑ v ∈ Finset.range (m - p + 1),
      if min 1 u ≠ min 1 v then profileCoeffR n s l m p u v 0 else 0 := by
    dsimp only [diffSum]; rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0
      exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
        ite_eq_right (not_not.mpr (by omega))
    · simp
  have hdiff_uv : (∑ u ∈ Finset.range (l - p + 1), ∑ v ∈ Finset.range (m - p + 1),
        if min 1 u ≠ min 1 v then profileCoeffR n s l m p u v 0 else 0) +
      2 * profileCoeffR n s l m p 0 0 0 =
      (∑ u ∈ Finset.range (l - p + 1), profileCoeffR n s l m p u 0 0) +
        (∑ v ∈ Finset.range (m - p + 1), profileCoeffR n s l m p 0 v 0) := by
    have hcell : ∀ u v : ℕ, (if min 1 u ≠ min 1 v then profileCoeffR n s l m p u v 0 else 0) =
        (if v = 0 ∧ u ≠ 0 then profileCoeffR n s l m p u v 0 else 0) +
          (if u = 0 ∧ v ≠ 0 then profileCoeffR n s l m p u v 0 else 0) := fun u v ↦ by
      by_cases hu : u = 0 <;> by_cases hv : v = 0
      · subst hu; subst hv; simp
      · subst hu
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, hv⟩, zero_add]
      · subst hv
        rw [ite_eq_left (by omega), ite_eq_left ⟨rfl, hu⟩, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right (not_not.mpr (by omega)), ite_eq_right (by omega),
          ite_eq_right (by omega), add_zero]
    simp_rw [hcell, Finset.sum_add_distrib]
    have hL := sum_double_ite_zero_ne_zero (l - p) (m - p) fun u v ↦ profileCoeffR n s l m p u v 0
    have hR : (∑ u ∈ Finset.range (l - p + 1), ∑ v ∈ Finset.range (m - p + 1),
        if u = 0 ∧ v ≠ 0 then profileCoeffR n s l m p u v 0 else 0) +
        profileCoeffR n s l m p 0 0 0 =
        ∑ v ∈ Finset.range (m - p + 1), profileCoeffR n s l m p 0 v 0 := by
      rw [Finset.sum_comm]
      exact sum_double_ite_zero_ne_zero (m - p) (l - p) fun v u ↦ profileCoeffR n s l m p u v 0
    omega
  have hsum_u0 : (∑ u ∈ Finset.range (l - p + 1), profileCoeffR n s l m p u 0 0) =
      intChoose ((n : ℤ) - m) s := by
    have hrew : ∀ u : ℕ, profileCoeffR n s l m p u 0 0 =
        (l - p).choose u * intChoose ((n : ℤ) - l - m + p) ((s : ℤ) - u) :=
      fun u ↦ by simp [profileCoeffR_def]
    simp_rw [hrew]
    rw [sum_choose_mul_intChoose_of_nonneg (l - p) (by omega) (s : ℤ)]
    have hbase : ((l - p : ℕ) : ℤ) + ((n : ℤ) - l - m + p) = (n : ℤ) - m := by omega
    rw [hbase]
  have hsum_v0 : (∑ v ∈ Finset.range (m - p + 1), profileCoeffR n s l m p 0 v 0) =
      intChoose ((n : ℤ) - l) s := by
    have hrew : ∀ v : ℕ, profileCoeffR n s l m p 0 v 0 =
        (m - p).choose v * intChoose ((n : ℤ) - l - m + p) ((s : ℤ) - v) :=
      fun v ↦ by simp [profileCoeffR_def]
    simp_rw [hrew]
    rw [sum_choose_mul_intChoose_of_nonneg (m - p) (by omega) (s : ℤ)]
    have hbase : ((m - p : ℕ) : ℤ) + ((n : ℤ) - l - m + p) = (n : ℤ) - l := by omega
    rw [hbase]
  have h000 : profileCoeffR n s l m p 0 0 0 = intChoose ((n : ℤ) - l - m + p) s := by
    simp [profileCoeffR_def]
  rw [hsum_u0, hsum_v0, h000, ← hdiff_r] at hdiff_uv
  omega

/-- Specializing `renyiCoeffTrunc` to $\bar{h} = 1$ yields the closed-form binary Rényi coefficient
`renyiCoeffBinary n s l m p` whenever $p \le m \le l \le n$ and $l + m \le n + p$. -/
theorem renyiCoeffTrunc_one_eq_renyiCoeffBinary {n s l m p : ℕ} (hpm : p ≤ m) (hml : m ≤ l)
    (hln : l ≤ n) (hlmp : l + m ≤ n + p) :
    renyiCoeffTrunc 1 n s l m p = renyiCoeffBinary n s l m p := by
  have hadd :
      ((renyiCoeffTrunc 1 n s l m p + intChoose ((n : ℤ) - l) s + intChoose ((n : ℤ) - m) s : ℕ) :
        ℤ) = ((n.choose s + 2 * intChoose ((n : ℤ) - l - m + p) s : ℕ) : ℤ) := by
    exact_mod_cast renyiCoeffTrunc_one_add_eq hpm hml hln hlmp
  push_cast at hadd
  have hint :
      (renyiCoeffTrunc 1 n s l m p : ℤ) =
        (n.choose s : ℤ) - intChoose ((n : ℤ) - l) s - intChoose ((n : ℤ) - m) s +
          2 * intChoose ((n : ℤ) - l - m + p) s := by linarith
  rw [renyiCoeffBinary_def, ← hint, Int.toNat_natCast]

/-- Exact `ℤ`-cast formula for `renyiCoeffBinary n s l m p` whenever $p \le m \le l \le n$ and
$l + m \le n + p$. -/
theorem renyiCoeffBinary_cast_int {n s l m p : ℕ} (hpm : p ≤ m) (hml : m ≤ l) (hln : l ≤ n)
    (hlmp : l + m ≤ n + p) :
    (renyiCoeffBinary n s l m p : ℤ) =
      (n.choose s : ℤ) - intChoose ((n : ℤ) - l) s - intChoose ((n : ℤ) - m) s +
        2 * intChoose ((n : ℤ) - l - m + p) s := by
  rw [← renyiCoeffTrunc_one_eq_renyiCoeffBinary hpm hml hln hlmp]
  have hadd :
      ((renyiCoeffTrunc 1 n s l m p + intChoose ((n : ℤ) - l) s + intChoose ((n : ℤ) - m) s : ℕ) :
        ℤ) = ((n.choose s + 2 * intChoose ((n : ℤ) - l - m + p) s : ℕ) : ℤ) := by
    exact_mod_cast renyiCoeffTrunc_one_add_eq hpm hml hln hlmp
  push_cast at hadd
  linarith

/-- Exact `ℝ`-cast formula for `renyiCoeffBinary n s l m p` whenever $p \le m \le l \le n$ and
$l + m \le n + p$. -/
theorem renyiCoeffBinary_cast_real {n s l m p : ℕ} (hpm : p ≤ m) (hml : m ≤ l) (hln : l ≤ n)
    (hlmp : l + m ≤ n + p) :
    (renyiCoeffBinary n s l m p : ℝ) =
      (n.choose s : ℝ) - (intChoose ((n : ℤ) - l) s : ℝ) -
        (intChoose ((n : ℤ) - m) s : ℝ) + 2 * (intChoose ((n : ℤ) - l - m + p) s : ℝ) := by
  have hint :
      ((renyiCoeffBinary n s l m p : ℤ) : ℝ) =
        (((n.choose s : ℤ) - intChoose ((n : ℤ) - l) s - intChoose ((n : ℤ) - m) s +
          2 * intChoose ((n : ℤ) - l - m + p) s : ℤ) : ℝ) := by
    exact_mod_cast renyiCoeffBinary_cast_int hpm hml hln hlmp
  simpa using hint

/-- On any balanced design family `Dset`, the binary Rényi count depends only on $(l, m, p)$
whenever $0 \le p \le m \le l \le n$ and $p < l$. -/
theorem IsBalancedDesignSet.renyiCount_binaryTestFun_eq {n l m p : ℕ}
    {Dset : Finset (Finset (Fin n))} (hbal : IsBalancedDesignSet n Dset)
    (hpm : p ≤ m) (hml : m ≤ l) (hln : l ≤ n) (hpl : p < l)
    {T₁ T₁' T₂ T₂' : Finset (Fin n)} (hT₁ : (T₁, T₁') ∈ targetPairs n l m p)
    (hT₂ : (T₂, T₂') ∈ targetPairs n l m p) :
    renyiCount binaryTestFun Dset T₁ T₁' = renyiCount binaryTestFun Dset T₂ T₂' := by
  have heq : (truncTestFun 1 : Finset (Fin n) → Finset (Fin n) → ℕ) = binaryTestFun := by
    ext X T; exact truncTestFun_one_eq_binaryTestFun X T
  rw [← heq]
  exact hbal.renyiCount_truncTestFun_eq hpm hml hln hpl hT₁ hT₂

/-- Closed-form evaluation of the binary Rényi count on $\mathcal{P}_n^s$ for any target pair
`(T₁, T₂) ∈ targetPairs n l m p` with $m \le l$. -/
theorem renyiCount_binaryTestFun_subsetsOfCard {n s l m p : ℕ} {T₁ T₂ : Finset (Fin n)}
    (hml : m ≤ l) (hT : (T₁, T₂) ∈ targetPairs n l m p) :
    renyiCount binaryTestFun (subsetsOfCard n s) T₁ T₂ = renyiCoeffBinary n s l m p := by
  have heq : (truncTestFun 1 : Finset (Fin n) → Finset (Fin n) → ℕ) = binaryTestFun := by
    ext X T; exact truncTestFun_one_eq_binaryTestFun X T
  rw [← heq, renyiCount_truncTestFun_subsetsOfCard hml hT]
  exact renyiCoeffTrunc_one_eq_renyiCoeffBinary (le_right_of_mem_targetPairs hT) hml
    (left_le_of_mem_targetPairs hT) (le_of_mem_targetPairs hT)

end Papers.arxiv_2101_06130
