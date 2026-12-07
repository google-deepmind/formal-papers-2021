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

public import Papers.arxiv_2108_07770.SuperTelescoping
public import PaperLib.Analysis.Complex.IsolatedSingularity

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.RingTheory.Binomial

/-!
# Telescoping Cancellations and Removable Singularities

Formalizes Section 2 (`main.tex:263-536`) and Theorem `\ref{thm:poles}` plus the polynomial
degree observation (`main.tex:144-148`) of Latifi Jebelli's *Lattice models and super telescoping
formula*: partial fractions (`coeffC`, `paramWeight_eq_sum_coeffC`,
`cutoffEvenSum_eq_sum_coeffC`), $d$-reflection (`dReflectSet`, `dReflect`,
`coeffC_dReflect_eq_neg`), pair cancellations (`sum_coeffC_eq_zero_of_lt_half`,
`minSymmetricGap`, `sum_coeffC_eq_zero_of_le_sub`), and removable singularities / polynomial
representation (`cutoffEvenSum_eq_sum_gt`, `isRemovableSingularityAt_cutoffEvenSum`,
`tsum_paramWeight_eq_polynomial_inv`, `isRemovableSingularityAt_tsum_paramWeight`).

## Main declarations

* `Papers.arxiv_2108_07770.coeffC`, `Papers.arxiv_2108_07770.paramWeight_eq_sum_coeffC`,
  `Papers.arxiv_2108_07770.cutoffEvenSum_eq_sum_coeffC`.
* `Papers.arxiv_2108_07770.dReflectSetLiteral`,
  `Papers.arxiv_2108_07770.not_isIntegerSubset_dReflectSetLiteral`,
  `Papers.arxiv_2108_07770.dReflectSet`, `Papers.arxiv_2108_07770.dReflect`,
  `Papers.arxiv_2108_07770.coeffC_dReflect_eq_neg`.
* `Papers.arxiv_2108_07770.sum_coeffC_eq_zero_of_lt_half`,
  `Papers.arxiv_2108_07770.fullReflectSet`, `Papers.arxiv_2108_07770.minSymmetricGap`,
  `Papers.arxiv_2108_07770.minSymmetricGap_nat_spec`,
  `Papers.arxiv_2108_07770.sum_coeffC_eq_zero_of_le_sub`.
* `Papers.arxiv_2108_07770.cutoffEvenSum_eq_sum_gt`,
  `Papers.arxiv_2108_07770.isRemovableSingularityAt_cutoffEvenSum`,
  `Papers.arxiv_2108_07770.tsum_paramWeight_eq_polynomial_inv`,
  `Papers.arxiv_2108_07770.isRemovableSingularityAt_tsum_paramWeight`.

## Source correspondence

* `main.tex:144-148, 536` (`thm:poles`, degree-$n$ polynomial in $\beta^{-1}$):
  `isRemovableSingularityAt_cutoffEvenSum`, `tsum_paramWeight_eq_polynomial_inv`,
  `isRemovableSingularityAt_tsum_paramWeight`.
* `main.tex:292-318` (§2.1, `c-q-s`, `q-sets-sum`): `coeffC`, `paramWeight_eq_sum_coeffC`,
  `cutoffEvenSum_eq_sum_coeffC`.
* `main.tex:392-398, 469-478` (§2.2–2.3, `gapreflectionlemma`): `dReflectSet`, `dReflect`,
  `dReflect_involutive`, `dReflect_ne_self_of_mem_boundary`, `mem_boundary_dReflect_iff_self`,
  `dReflect_subset_Icc`, `coeffC_dReflect_eq_neg`.
* `main.tex:493-534` (§2.3, $q < M/2$, $g(S)$, $n \le q \le M - n$):
  `sum_coeffC_eq_zero_of_lt_half`, `fullReflectSet`, `minSymmetricGap`,
  `minSymmetricGap_nat_spec`, `sum_coeffC_eq_zero_of_le_sub`, `cutoffEvenSum_eq_sum_gt`.

## Formalization Notes

* At `main.tex:395-397` (Definition 1, `arXiv:2108.07770v2`), $R_d(S)$ uses the closed window
  $[-d, d]$ (`dReflectSetLiteral`). When $q \pm d$ is a one-sided endpoint of $S$ (e.g.
  $S = [2, 3] \cup [4, 5] \in \mathcal{A}_{2, 5}$, $q = d = 2$), $0 \in R_2(S)$ is isolated, so
  `dReflectSetLiteral` fails `IsIntegerSubset` (`not_isIntegerSubset_dReflectSetLiteral`). Using
  the open window $(-d, d)$ (`dReflectSet`) removes isolated endpoints and validates all lemmas.
* At `main.tex:312`, the text requires $q > 0$; for $q = 0$ and $S \ne \emptyset$, $C_0(S) = 0$
  (`coeffC_zero_of_ne_empty`), so the sums remain valid at $q = 0$.
-/

public section

namespace Papers.arxiv_2108_07770

open Finset Filter Set Topology
open scoped Polynomial

section PartialFractions

/-- Partial-fraction coefficient
$C_q(S) = \frac{q^{2L(S)-1}}{\prod_{i \in \partial S \setminus \{q\}} (q - i)}$
associated to a boundary integer $q$ of $S$. -/
@[expose] noncomputable def coeffC (q : ℕ) (S : IntegerSubset) : ℂ :=
  (q : ℂ) ^ (2 * S.numComponents - 1) /
    ∏ i ∈ S.boundary.erase q, ((q : ℂ) - (i : ℂ))

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (q : ℕ) (S : IntegerSubset) :
    coeffC q S = (q : ℂ) ^ (2 * S.numComponents - 1) /
      ∏ i ∈ S.boundary.erase q, ((q : ℂ) - (i : ℂ)) := rfl

/-- At $q = 0$, the partial-fraction coefficient vanishes for every nonempty integer subset. -/
@[simp]
theorem coeffC_zero_of_ne_empty {S : IntegerSubset} (hS : S ≠ ∅) : coeffC 0 S = 0 := by
  have hnc : 1 ≤ S.numComponents :=
    Nat.pos_of_ne_zero fun h ↦ hS (IntegerSubset.numComponents_eq_zero_iff.mp h)
  rw [coeffC_def, Nat.cast_zero, zero_pow (by omega), zero_div]

private lemma partialFraction_finset_nonzero {B : Finset ℕ} (hB : B.Nonempty) (h0 : 0 ∉ B)
    {β : ℂ} (hβ : ∀ i ∈ B, (i : ℂ) * β + 1 ≠ 0) :
    (∏ i ∈ B, ((i : ℂ) * β + 1)⁻¹) =
      ∑ q ∈ B,
        ((q : ℂ) ^ (B.card - 1) / ∏ i ∈ B.erase q, ((q : ℂ) - (i : ℂ))) /
          ((q : ℂ) * β + 1) := by
  classical
  let c : ℕ → ℂ := fun q ↦ (q : ℂ) ^ (B.card - 1) / ∏ i ∈ B.erase q, ((q : ℂ) - (i : ℂ))
  let P : ℂ[X] :=
    ∑ q ∈ B, Polynomial.C (c q) * ∏ i ∈ B.erase q, (Polynomial.C (i : ℂ) * Polynomial.X + 1)
  have hdeg : (P - 1).natDegree ≤ B.card - 1 := by
    refine (Polynomial.natDegree_sub_le P 1).trans ?_
    rw [Polynomial.natDegree_one, max_eq_left (Nat.zero_le _)]
    refine Polynomial.natDegree_sum_le_of_forall_le B _ fun q hq ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    have hsum : ∑ i ∈ B.erase q, (Polynomial.C (i : ℂ) * Polynomial.X + 1).natDegree ≤
        ∑ _i ∈ B.erase q, 1 := Finset.sum_le_sum fun i _ ↦ (Polynomial.natDegree_add_le _ _).trans
      (by rw [Polynomial.natDegree_one, max_eq_left (Nat.zero_le _)]
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    simpa [Finset.card_erase_of_mem hq] using hsum
  have eval_P : ∀ z : ℂ, P.eval z = ∑ q ∈ B, c q * ∏ i ∈ B.erase q, ((i : ℂ) * z + 1) := fun z ↦ by
    change (Polynomial.evalRingHom z) P = _
    simp only [P, map_sum, map_mul, map_prod, map_add, map_one, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  have heval : ∀ r ∈ B, P.eval (-(r : ℂ)⁻¹) = 1 := fun r hr ↦ by
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ h0 (h ▸ hr)
    rw [eval_P, ← Finset.add_sum_erase B _ hr]
    have hrest : ∑ q ∈ B.erase r, c q * ∏ i ∈ B.erase q, ((i : ℂ) * -(r : ℂ)⁻¹ + 1) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        have hr_mem : r ∈ B.erase q := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm, hr⟩
        rw [Finset.prod_eq_zero hr_mem (by rw [mul_neg, mul_inv_cancel₀ hr0, neg_add_cancel]),
          mul_zero]
    have hden : (∏ i ∈ B.erase r, ((r : ℂ) - (i : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦
        sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_erase.mp hi).1.symm)
    have hnum : (∏ i ∈ B.erase r, ((i : ℂ) * -(r : ℂ)⁻¹ + 1)) =
        (∏ i ∈ B.erase r, ((r : ℂ) - (i : ℂ))) / (r : ℂ) ^ (B.card - 1) := by
      have hprod : (∏ i ∈ B.erase r, ((i : ℂ) * -(r : ℂ)⁻¹ + 1)) =
          ∏ i ∈ B.erase r, (((r : ℂ) - (i : ℂ)) / (r : ℂ)) :=
        Finset.prod_congr rfl fun i _ ↦ by field_simp [hr0]; ring
      rw [hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem hr]
    rw [hrest, add_zero, hnum]; dsimp only [c]
    have hrpow : (r : ℂ) ^ (B.card - 1) ≠ 0 := pow_ne_zero _ hr0
    field_simp [hrpow, hden]
  have hP1 : P = 1 := by
    by_contra hne
    have hsub : P - 1 ≠ 0 := sub_ne_zero.mpr hne
    let Z : Finset ℂ := B.image fun r : ℕ ↦ -(r : ℂ)⁻¹
    have hZ_card : Z.card = B.card := Finset.card_image_of_injOn fun r₁ _ r₂ _ h ↦
      Nat.cast_injective (inv_injective (neg_inj.mp h))
    have hZ_roots : Z.val ⊆ (P - 1).roots := fun z hz ↦ by
      rcases Finset.mem_image.mp (Finset.mem_def.mp hz) with ⟨r, hr, rfl⟩
      rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one,
        heval r hr, sub_self]
    have hle := Polynomial.card_le_degree_of_subset_roots hZ_roots
    have hpos : 0 < B.card := hB.card_pos; omega
  have hdiv := congrArg (· / ∏ i ∈ B, ((i : ℂ) * β + 1)) (congrArg (Polynomial.eval β) hP1)
  rw [eval_P, Polynomial.eval_one, one_div, ← Finset.prod_inv_distrib] at hdiv
  rw [← hdiv, Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hsplit : (∏ i ∈ B, ((i : ℂ) * β + 1)) =
      ((q : ℂ) * β + 1) * ∏ i ∈ B.erase q, ((i : ℂ) * β + 1) :=
    (Finset.mul_prod_erase B (fun i ↦ (i : ℂ) * β + 1) hq).symm
  have herase_ne : (∏ i ∈ B.erase q, ((i : ℂ) * β + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ hβ i (Finset.mem_of_mem_erase hi)
  rw [hsplit]; dsimp only [c]; rw [mul_div_mul_right _ _ herase_ne]

/-- Partial fraction expansion of `IntegerSubset.paramWeight` (`main.tex:292-298`) for any
nonempty integer subset $S$ and $\beta \in \mathbb{C}$ avoiding $-1/i$ for $i \in \partial S$. -/
theorem paramWeight_eq_sum_coeffC {S : IntegerSubset} {β : ℂ} (hS : S ≠ ∅)
    (hβ : ∀ i ∈ S.boundary, (i : ℂ) * β + 1 ≠ 0) :
    S.paramWeight β = ∑ q ∈ S.boundary, coeffC q S / ((q : ℂ) * β + 1) := by
  have hnc : 1 ≤ S.numComponents :=
    Nat.pos_of_ne_zero fun h ↦ hS (IntegerSubset.numComponents_eq_zero_iff.mp h)
  have hcard : S.boundary.card = 2 * S.numComponents := S.two_mul_numComponents.symm
  rw [IntegerSubset.paramWeight_def]
  by_cases h0 : 0 ∈ S.boundary
  · let B' := S.boundary.erase 0
    have hB' : B'.Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem h0, hcard]; omega
    have hpf := partialFraction_finset_nonzero hB' (Finset.notMem_erase 0 S.boundary)
      fun i hi ↦ hβ i (Finset.mem_of_mem_erase hi)
    have hprod_eq : (∏ i ∈ S.boundary, ((i : ℂ) * β + 1)⁻¹) = ∏ i ∈ B', ((i : ℂ) * β + 1)⁻¹ := by
      rw [← Finset.mul_prod_erase S.boundary _ h0]; simp [B']
    rw [hprod_eq, hpf, ← Finset.add_sum_erase S.boundary _ h0, coeffC_zero_of_ne_empty hS,
      zero_div, zero_add]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have hpow : (q : ℂ) ^ (2 * S.numComponents - 1) = (q : ℂ) * (q : ℂ) ^ (B'.card - 1) := by
      rw [Finset.card_erase_of_mem h0, hcard, ← pow_succ']; congr 1; omega
    have hden_eq : (∏ i ∈ S.boundary.erase q, ((q : ℂ) - (i : ℂ))) =
        (q : ℂ) * ∏ i ∈ B'.erase q, ((q : ℂ) - (i : ℂ)) := by
      rw [← Finset.mul_prod_erase (S.boundary.erase q) (fun i ↦ (q : ℂ) - (i : ℂ))
        (Finset.mem_erase.mpr ⟨hq0.symm, h0⟩)]
      simp only [Nat.cast_zero, sub_zero]
      congr 2; ext i; simp only [B', Finset.mem_erase]; tauto
    have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    have hdenB' : (∏ i ∈ B'.erase q, ((q : ℂ) - (i : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦
        sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_erase.mp hi).1.symm)
    rw [coeffC_def, hpow, hden_eq]; field_simp [hqc, hdenB']
  · have hB : S.boundary.Nonempty := by rw [← Finset.card_pos, hcard]; omega
    rw [partialFraction_finset_nonzero hB h0 hβ]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [coeffC_def, hcard]

/-- Finite-cutoff sum over $\mathcal{A}_{n, M}$ expressed as a sum over boundary integers
$q \in \{0, \dots, M\}$ (`main.tex:308-311`). -/
theorem cutoffEvenSum_eq_sum_coeffC {β : ℂ} {M n : ℕ} (hn : 1 ≤ n)
    (hβ : ∀ i ≤ M, (i : ℂ) * β + 1 ≠ 0) :
    cutoffEvenSum β M n =
      ∑ q ∈ Finset.range (M + 1),
        (∑ S ∈ (boundedLengthClass n M).filter (fun S ↦ q ∈ S.boundary), coeffC q S) /
          ((q : ℂ) * β + 1) := by
  classical
  rw [cutoffEvenSum_eq_sum_boundedLengthClass]
  have hS_term : ∀ S ∈ boundedLengthClass n M,
      S.paramWeight β = ∑ q ∈ Finset.range (M + 1),
        if q ∈ S.boundary then coeffC q S / ((q : ℂ) * β + 1) else 0 := fun S hS ↦ by
    rw [mem_boundedLengthClass_iff] at hS
    have hSne : S ≠ ∅ := fun h ↦ by have := hS.1; rw [h, IntegerSubset.length_empty] at this; omega
    have hbd_le : ∀ i ∈ S.boundary, i ≤ M := IntegerSubset.toSet_subset_Icc_iff.mp hS.2
    rw [paramWeight_eq_sum_coeffC hSne fun i hi ↦ hβ i (hbd_le i hi), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun q _ ↦ rfl
    ext q; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun hq ↦ ⟨hbd_le q hq, hq⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl hS_term, Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.sum_filter, Finset.sum_div]

end PartialFractions

section UnitIntervalBridge

private def listUnitIntervals : List ℕ → Finset ℕ
  | a :: b :: rest => Finset.Ico a b ∪ listUnitIntervals rest
  | _ => ∅

private lemma even_tail {α : Type*} {a b : α} {rest : List α}
    (h : Even (a :: b :: rest).length) : Even rest.length := by
  rcases h with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩

private lemma Icc_eq_biUnion_Ico {a b : ℕ} (hab : a < b) :
    Set.Icc (a : ℝ) (b : ℝ) =
      ⋃ k ∈ Finset.Ico a b, Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  ext x; simp only [Set.mem_Icc, Set.mem_iUnion, Finset.mem_Ico, exists_prop]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hxb with rfl | hx_lt
    · exact ⟨b - 1, ⟨by omega, by omega⟩, Nat.cast_le.mpr (by omega),
        by rw [Nat.sub_add_cancel (by omega)]⟩
    · refine ⟨Nat.floor x, ⟨Nat.le_floor hax, by_contra fun hge ↦ ?_⟩,
        Nat.floor_le (le_trans (Nat.cast_nonneg a) hax),
        by push_cast; exact (Nat.lt_floor_add_one x).le⟩
      have h1 : (b : ℝ) ≤ (Nat.floor x : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hge)
      linarith [Nat.floor_le (le_trans (Nat.cast_nonneg a) hax)]
  · rintro ⟨k, ⟨hak, hkb⟩, hkx, hxk1⟩
    exact ⟨le_trans (Nat.cast_le.mpr hak) hkx,
      le_trans hxk1 (Nat.cast_le.mpr (Nat.succ_le_of_lt hkb))⟩

private lemma listUnitIntervals_lower_bound {l : List ℕ} (hl : l.SortedLT) {m : ℕ}
    (hm : ∀ x ∈ l, m ≤ x) {k : ℕ} (hk : k ∈ listUnitIntervals l) : m ≤ k := by
  match l with
  | [] | [_] => simp [listUnitIntervals] at hk
  | a :: b :: rest =>
    have hcons2 := List.sortedLT_cons.mp (List.sortedLT_cons.mp hl).2
    simp only [listUnitIntervals, Finset.mem_union, Finset.mem_Ico] at hk
    rcases hk with ⟨hak, _⟩ | hrest
    · exact le_trans (hm a (by simp)) hak
    · exact listUnitIntervals_lower_bound hcons2.2 (fun z hz ↦ hm z (by simp [hz])) hrest

private lemma unionIntervalList_eq_biUnion_listUnitIntervals {l : List ℕ} (hl : l.SortedLT)
    (heven : Even l.length) :
    unionIntervalList l =
      ⋃ k ∈ listUnitIntervals l, Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  match l with
  | [] => simp [listUnitIntervals]
  | [_] => simp at heven
  | a :: b :: rest =>
    have hcons := List.sortedLT_cons.mp hl
    have hcons2 := List.sortedLT_cons.mp hcons.2
    rw [unionIntervalList_cons_cons, listUnitIntervals, Icc_eq_biUnion_Ico (hcons.1 b (by simp)),
      unionIntervalList_eq_biUnion_listUnitIntervals hcons2.2 (even_tail heven)]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union, exists_prop, or_and_right,
      exists_or]

private lemma mem_listUnitIntervals_iff_half {l : List ℕ} (hl : l.SortedLT)
    (heven : Even l.length) (k : ℕ) :
    k ∈ listUnitIntervals l ↔ ((k : ℝ) + 1 / 2) ∈ unionIntervalList l := by
  rw [unionIntervalList_eq_biUnion_listUnitIntervals hl heven]
  simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
  refine ⟨fun hk ↦ ⟨k, hk, by linarith, by push_cast; linarith⟩, fun ⟨m, hm, hm1, hm2⟩ ↦ ?_⟩
  have hm_le : m ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (m : ℝ) < k + 1))
  have hk_le : k ≤ m :=
    Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (k : ℝ) < ((m + 1 : ℕ) : ℝ)))
  rwa [← le_antisymm hm_le hk_le]

private lemma card_listUnitIntervals {l : List ℕ} (hl : l.SortedLT) (heven : Even l.length) :
    (listUnitIntervals l).card = intervalListLength l := by
  match l with
  | [] => simp [listUnitIntervals]
  | [_] => simp at heven
  | a :: b :: rest =>
    have hcons2 := List.sortedLT_cons.mp (List.sortedLT_cons.mp hl).2
    have hdisj : Disjoint (Finset.Ico a b) (listUnitIntervals rest) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have h1 := (Finset.mem_Ico.mp hk1).2
      have h2 := listUnitIntervals_lower_bound hcons2.2
        (fun z hz ↦ Nat.succ_le_of_lt (hcons2.1 z hz)) hk2
      omega
    rw [listUnitIntervals, intervalListLength_cons_cons, Finset.card_union_of_disjoint hdisj,
      Nat.card_Ico, card_listUnitIntervals hcons2.2 (even_tail heven)]

private lemma mem_list_iff_xor_listUnitIntervals {l : List ℕ} (hl : l.SortedLT)
    (heven : Even l.length) (i : ℕ) :
    i ∈ l ↔ Xor (i ∈ listUnitIntervals l) (0 < i ∧ i - 1 ∈ listUnitIntervals l) := by
  match l with
  | [] => simp [listUnitIntervals, Xor]
  | [_] => simp at heven
  | a :: b :: rest =>
    have hcons := List.sortedLT_cons.mp hl
    have hcons2 := List.sortedLT_cons.mp hcons.2
    have hab : a < b := hcons.1 b (by simp)
    have hrest_ge : ∀ z ∈ rest, b + 1 ≤ z := fun z hz ↦ Nat.succ_le_of_lt (hcons2.1 z hz)
    simp only [listUnitIntervals, Finset.mem_union, Finset.mem_Ico, List.mem_cons]
    by_cases hib : i ≤ b
    · have h1 : i ∉ listUnitIntervals rest := fun h ↦ by
        have := listUnitIntervals_lower_bound hcons2.2 hrest_ge h; omega
      have h2 : i - 1 ∉ listUnitIntervals rest := fun h ↦ by
        have := listUnitIntervals_lower_bound hcons2.2 hrest_ge h; omega
      have h3 : i ∉ rest := fun h ↦ by have := hrest_ge i h; omega
      simp only [h1, h2, h3, or_false, Xor]; omega
    · have ih := mem_list_iff_xor_listUnitIntervals hcons2.2 (even_tail heven) i
      simpa only [show ¬ (a ≤ i ∧ i < b) by omega, show ¬ (a ≤ i - 1 ∧ i - 1 < b) by omega,
        false_or, show i ≠ a by omega, show i ≠ b by omega] using ih

private noncomputable def unitIntervals (S : IntegerSubset) : Finset ℕ :=
  listUnitIntervals (S.boundary.sort (· ≤ ·))

private lemma mem_unitIntervals_iff {S : IntegerSubset} {k : ℕ} :
    k ∈ unitIntervals S ↔ ((k : ℝ) + 1 / 2) ∈ S.toSet := by
  rw [unitIntervals, mem_listUnitIntervals_iff_half (Finset.sortedLT_sort S.boundary)
      (by simpa using S.even_card_boundary), ← S.toSet_eq_unionIntervalList_boundary]

private lemma toSet_eq_biUnion_unitIntervals (S : IntegerSubset) :
    S.toSet = ⋃ k ∈ unitIntervals S, Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  rw [unitIntervals, S.toSet_eq_unionIntervalList_boundary]
  exact unionIntervalList_eq_biUnion_listUnitIntervals (Finset.sortedLT_sort S.boundary)
    (by simpa using S.even_card_boundary)

private lemma length_eq_card_unitIntervals (S : IntegerSubset) :
    S.length = (unitIntervals S).card := by
  rw [unitIntervals, IntegerSubset.length_def]
  exact (card_listUnitIntervals (Finset.sortedLT_sort S.boundary)
    (by simpa using S.even_card_boundary)).symm

private lemma mem_boundary_iff_unitIntervals {S : IntegerSubset} {i : ℕ} :
    i ∈ S.boundary ↔ Xor (i ∈ unitIntervals S) (0 < i ∧ i - 1 ∈ unitIntervals S) := by
  rw [unitIntervals]
  simpa [Finset.mem_sort] using mem_list_iff_xor_listUnitIntervals (Finset.sortedLT_sort S.boundary)
    (by simpa using S.even_card_boundary) i

private lemma subset_Icc_iff_unitIntervals {S : IntegerSubset} {M : ℕ} :
    S.toSet ⊆ Set.Icc (0 : ℝ) (M : ℝ) ↔ ∀ k ∈ unitIntervals S, k < M := by
  rw [toSet_eq_biUnion_unitIntervals]
  constructor
  · intro hsub k hk
    have hmem : ((k + 1 : ℕ) : ℝ) ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      ⟨Nat.cast_le.mpr (Nat.le_succ k), le_rfl⟩
    exact Nat.lt_of_succ_le (Nat.cast_le.mp (hsub (Set.mem_biUnion hk hmem)).2)
  · intro hk x hx; simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hx ⊢
    rcases hx with ⟨k, hkU, hkx, hxk1⟩
    exact ⟨le_trans (Nat.cast_nonneg k) hkx, le_trans hxk1 (Nat.cast_le.mpr (hk k hkU))⟩

private noncomputable def boundaryOfUnitIntervals (U : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (U.sup id + 2)).filter fun i ↦ Xor (i ∈ U) (0 < i ∧ i - 1 ∈ U)

private lemma mem_boundaryOfUnitIntervals_iff {U : Finset ℕ} {i : ℕ} :
    i ∈ boundaryOfUnitIntervals U ↔ Xor (i ∈ U) (0 < i ∧ i - 1 ∈ U) := by
  classical
  simp only [boundaryOfUnitIntervals, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨hi, _⟩ | ⟨⟨_, hi1⟩, _⟩
  · have hle : i ≤ U.sup id := Finset.le_sup (f := id) hi; omega
  · have hle : i - 1 ≤ U.sup id := Finset.le_sup (f := id) hi1; omega

private lemma boundaryOfUnitIntervals_insert {U : Finset ℕ} {k : ℕ} (hk : k ∉ U) :
    boundaryOfUnitIntervals (insert k U) = symmDiff (boundaryOfUnitIntervals U) {k, k + 1} := by
  ext i
  rw [Finset.mem_symmDiff, mem_boundaryOfUnitIntervals_iff, mem_boundaryOfUnitIntervals_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Xor]
  have hprev : (0 < i ∧ i - 1 = k) ↔ i = k + 1 := by omega
  by_cases hik : i = k <;> by_cases hik1 : i = k + 1 <;>
    by_cases h0 : 0 < i <;> by_cases hiu : i ∈ U <;> by_cases hi1u : i - 1 ∈ U <;> simp_all

private lemma even_card_boundaryOfUnitIntervals (U : Finset ℕ) :
    Even (boundaryOfUnitIntervals U).card := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    rw [show boundaryOfUnitIntervals ∅ = ∅ by ext i; simp [mem_boundaryOfUnitIntervals_iff, Xor]]
    simp
  | @insert k U hk ih =>
    rw [boundaryOfUnitIntervals_insert hk]
    have hdisj : Disjoint (boundaryOfUnitIntervals U \ {k, k + 1})
        ({k, k + 1} \ boundaryOfUnitIntervals U) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have h1 := Finset.card_sdiff_add_card_inter (boundaryOfUnitIntervals U) {k, k + 1}
    have h2 := Finset.card_sdiff_add_card_inter ({k, k + 1} : Finset ℕ) (boundaryOfUnitIntervals U)
    rw [Finset.inter_comm] at h2
    have hpair : ({k, k + 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
    rcases ih with ⟨a, ha⟩
    exact ⟨a + 1 - (boundaryOfUnitIntervals U ∩ {k, k + 1}).card, by omega⟩

private noncomputable def ofUnitIntervals (U : Finset ℕ) : IntegerSubset :=
  IntegerSubset.ofBoundary (boundaryOfUnitIntervals U) (even_card_boundaryOfUnitIntervals U)

private lemma unitIntervals_ofUnitIntervals (U : Finset ℕ) :
    unitIntervals (ofUnitIntervals U) = U := by
  have h_xor (i : ℕ) : Xor (i ∈ unitIntervals (ofUnitIntervals U))
      (0 < i ∧ i - 1 ∈ unitIntervals (ofUnitIntervals U)) ↔
      Xor (i ∈ U) (0 < i ∧ i - 1 ∈ U) := by
    rw [← mem_boundary_iff_unitIntervals, ofUnitIntervals, IntegerSubset.boundary_ofBoundary,
      mem_boundaryOfUnitIntervals_iff]
  ext i; induction i with
  | zero => simpa [Xor] using h_xor 0
  | succ i ih =>
    have hi := h_xor (i + 1)
    simp only [Nat.succ_pos, Nat.add_sub_cancel, true_and, Xor] at hi; tauto

private lemma toSet_ofUnitIntervals (U : Finset ℕ) :
    (ofUnitIntervals U).toSet = ⋃ k ∈ U, Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  rw [toSet_eq_biUnion_unitIntervals, unitIntervals_ofUnitIntervals]

end UnitIntervalBridge

section DReflection

/-- Literal $d$-reflection set matching `main.tex:395-397` with closed window `[-d, d]`.
Because boundary points at $q \pm d$ can reflect into isolated points, this fails
`IsIntegerSubset` in general (see `not_isIntegerSubset_dReflectSetLiteral`). -/
@[expose] def dReflectSetLiteral (q d : ℝ) (S : Set ℝ) : Set ℝ :=
  closure ({x : ℝ | |x - q| ≤ d ∧ 2 * q - x ∈ S} ∪ {x : ℝ | d < |x - q| ∧ x ∈ S})

/-- Definitional unfolding of `dReflectSetLiteral`. -/
theorem dReflectSetLiteral_def (q d : ℝ) (S : Set ℝ) :
    dReflectSetLiteral q d S =
      closure ({x : ℝ | |x - q| ≤ d ∧ 2 * q - x ∈ S} ∪ {x : ℝ | d < |x - q| ∧ x ∈ S}) := rfl

/-- Counterexample showing `dReflectSetLiteral` (`main.tex:395-397`) does not preserve
`IsIntegerSubset`: for $S = [2, 3] \cup [4, 5] \in \mathcal{A}_{2, 5}$ and $q = d = 2$,
`0` is isolated in `dReflectSetLiteral 2 2 S.toSet`. -/
theorem not_isIntegerSubset_dReflectSetLiteral :
    ∃ S ∈ boundedLengthClass 2 5, 2 ∈ S.boundary ∧
      ¬ IsIntegerSubset (dReflectSetLiteral 2 2 S.toSet) := by
  let S : IntegerSubset := ofUnitIntervals {2, 4}
  have hU : unitIntervals S = {2, 4} := unitIntervals_ofUnitIntervals {2, 4}
  have hS_toSet : S.toSet = Set.Icc (2 : ℝ) 3 ∪ Set.Icc (4 : ℝ) 5 := by
    rw [toSet_ofUnitIntervals]; ext x
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_union,
      Set.mem_Icc, exists_prop, exists_eq_or_imp, exists_eq_left]
    norm_num
  have hS_mem : S ∈ boundedLengthClass 2 5 := by
    rw [mem_boundedLengthClass_iff, length_eq_card_unitIntervals, subset_Icc_iff_unitIntervals, hU]
    refine ⟨Finset.card_pair (by omega), fun k hk ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> omega
  refine ⟨S, hS_mem, by rw [mem_boundary_iff_unitIntervals, hU]; left; simp, fun hInt ↦ ?_⟩
  rcases isIntegerSubset_iff.mp hInt with ⟨B, hBeven, hBeq⟩
  have h0_mem : (0 : ℝ) ∈ dReflectSetLiteral 2 2 S.toSet :=
    subset_closure (Or.inl ⟨by norm_num, by rw [hS_toSet]; right; norm_num⟩)
  have h01_disj : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ dReflectSetLiteral 2 2 S.toSet := fun x hx hxT ↦ by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1)
        ({y : ℝ | |y - 2| ≤ 2 ∧ 2 * 2 - y ∈ S.toSet} ∪
          {y : ℝ | 2 < |y - 2| ∧ y ∈ S.toSet}) := by
      rw [Set.disjoint_left]; rintro y ⟨hy0, hy1⟩ (⟨_, hyS⟩ | ⟨hygt, _⟩)
      · rw [hS_toSet] at hyS; rcases hyS with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      · rcases lt_abs.mp hygt with h | h <;> linarith
    exact (hdisj.closure_right isOpen_Ioo).notMem_of_mem_left hx hxT
  rw [hBeq] at h0_mem h01_disj
  have h0_unit : 0 ∈ listUnitIntervals (B.sort (· ≤ ·)) := by
    rw [unionIntervalList_eq_biUnion_listUnitIntervals (Finset.sortedLT_sort B)
      (by simpa using hBeven)] at h0_mem
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at h0_mem
    rcases h0_mem with ⟨k, hk, hk0, _⟩
    have hle : k ≤ 0 := by exact_mod_cast hk0
    rwa [← show k = 0 by omega]
  rw [mem_listUnitIntervals_iff_half (Finset.sortedLT_sort B) (by simpa using hBeven) 0] at h0_unit
  exact h01_disj (1 / 2) ⟨by norm_num, by norm_num⟩ (by simpa using h0_unit)

/-- Repaired $d$-reflection set with respect to $q$ (`main.tex:395-397`, using the open reflection
window `(-d, d)` prior to closure so boundary endpoints cannot reflect to isolated points). -/
@[expose] def dReflectSet (q d : ℝ) (S : Set ℝ) : Set ℝ :=
  closure ({x : ℝ | |x - q| < d ∧ 2 * q - x ∈ S} ∪ {x : ℝ | d < |x - q| ∧ x ∈ S})

/-- Definitional unfolding of `dReflectSet`. -/
theorem dReflectSet_def (q d : ℝ) (S : Set ℝ) :
    dReflectSet q d S =
      closure ({x : ℝ | |x - q| < d ∧ 2 * q - x ∈ S} ∪ {x : ℝ | d < |x - q| ∧ x ∈ S}) := rfl

private def reflectIdx (q d k : ℕ) : ℕ :=
  if q - d ≤ k ∧ k < q + d then 2 * q - 1 - k else k

private lemma reflectIdx_involutive {q d : ℕ} (hdq : d ≤ q) (k : ℕ) :
    reflectIdx q d (reflectIdx q d k) = k := by
  dsimp only [reflectIdx]; split_ifs <;> omega

private lemma reflectIdx_of_mem {q d k : ℕ} (hk1 : q - d ≤ k) (hk2 : k < q + d) :
    reflectIdx q d k = 2 * q - 1 - k := by
  simp [reflectIdx, hk1, hk2]

private lemma reflectIdx_of_not {q d k : ℕ} (hk : ¬ (q - d ≤ k ∧ k < q + d)) :
    reflectIdx q d k = k := by
  dsimp only [reflectIdx]; rw [ite_eq_right_iff]; exact fun h ↦ absurd h hk

private lemma dReflectSet_eq_biUnion {q d : ℕ} (hdq : d ≤ q) (S : IntegerSubset) :
    dReflectSet (q : ℝ) (d : ℝ) S.toSet =
      ⋃ k ∈ (unitIntervals S).image (reflectIdx q d), Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  let U' : Finset ℕ := (unitIntervals S).image (reflectIdx q d)
  let T : Set ℝ := ⋃ k ∈ U', Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)
  let W : Set ℝ :=
    {x : ℝ | |x - q| < d ∧ 2 * q - x ∈ S.toSet} ∪ {x : ℝ | (d : ℝ) < |x - q| ∧ x ∈ S.toSet}
  change closure W = T
  have hqd : ((q - d : ℕ) : ℝ) = (q : ℝ) - d := Nat.cast_sub hdq
  have hW_sub : W ⊆ T := by
    rintro x (⟨hxabs, hxS⟩ | ⟨hxabs, hxS⟩) <;>
      rw [toSet_eq_biUnion_unitIntervals] at hxS <;>
      simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hxS
    · rcases hxS with ⟨m, hm, hm1, hm2⟩; rw [abs_lt] at hxabs; push_cast at hm2
      have hm_ge : q - d ≤ m := by_contra fun hlt ↦ by
        have : ((m + 1 : ℕ) : ℝ) ≤ ((q - d : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at this; linarith
      have hm_lt : m < q + d := by_contra fun hge ↦ by
        have : ((q + d : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hge)
        push_cast at this; linarith
      have hsum : ((2 * q - 1 - m : ℕ) : ℝ) + m + 1 = 2 * q :=
        by exact_mod_cast (by omega : 2 * q - 1 - m + m + 1 = 2 * q)
      exact Set.mem_biUnion (Finset.mem_image.mpr ⟨m, hm, reflectIdx_of_mem hm_ge hm_lt⟩)
        ⟨by linarith, by push_cast; linarith⟩
    · rcases hxS with ⟨m, hm, hm1, hm2⟩; push_cast at hm2
      have hnot : ¬ (q - d ≤ m ∧ m < q + d) := by
        rcases lt_abs.mp hxabs with h | h
        · exact fun ⟨_, hlt⟩ ↦ absurd (by exact_mod_cast (by linarith : (q : ℝ) + d < m + 1) :
            q + d < m + 1) (by omega)
        · exact fun ⟨hge, _⟩ ↦ absurd (by exact_mod_cast (by linarith :
            (m : ℝ) < ((q - d : ℕ) : ℝ)) : m < q - d) (by omega)
      exact Set.mem_biUnion (Finset.mem_image.mpr ⟨m, hm, reflectIdx_of_not hnot⟩)
        ⟨hm1, by push_cast; linarith⟩
  have hT_closed : IsClosed T := U'.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc
  refine Set.Subset.antisymm (closure_minimal hW_sub hT_closed) (Set.iUnion₂_subset fun k hk ↦ ?_)
  have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [← closure_Ioo hk_lt.ne]
  refine closure_mono fun x ⟨hx1, hx2⟩ ↦ ?_
  rcases Finset.mem_image.mp hk with ⟨m, hm, hkm⟩
  have hmk : reflectIdx q d k = m := by rw [← hkm, reflectIdx_involutive hdq]
  by_cases hwin : q - d ≤ k ∧ k < q + d
  · left
    have hcast1 : ((q - d : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hwin.1
    have hcast2 : ((k + 1 : ℕ) : ℝ) ≤ ((q + d : ℕ) : ℝ) := Nat.cast_le.mpr hwin.2
    push_cast at hcast2 hx2
    refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [toSet_eq_biUnion_unitIntervals]
    have hm_eq : m = 2 * q - 1 - k := by rw [← hmk, reflectIdx_of_mem hwin.1 hwin.2]
    have hsum : (m : ℝ) + k + 1 = 2 * q := by exact_mod_cast (by omega : m + k + 1 = 2 * q)
    exact Set.mem_biUnion hm ⟨by linarith, by push_cast; linarith⟩
  · right
    have hm_eq : m = k := by rw [← hmk, reflectIdx_of_not hwin]
    refine ⟨lt_abs.mpr ?_, ?_⟩
    · by_cases hlt : k < q - d
      · right; have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((q - d : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hcast hx2; linarith
      · left; have hcast : ((q + d : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hcast; linarith
    · rw [toSet_eq_biUnion_unitIntervals]; exact Set.mem_biUnion (hm_eq ▸ hm) ⟨hx1.le, hx2.le⟩

/-- The $d$-reflection of an integer subset (`d ≤ q`) is an integer subset. -/
theorem isIntegerSubset_dReflectSet {q d : ℕ} (hdq : d ≤ q) (S : IntegerSubset) :
    IsIntegerSubset (dReflectSet (q : ℝ) (d : ℝ) S.toSet) := by
  rw [dReflectSet_eq_biUnion hdq S, ← toSet_ofUnitIntervals]
  exact (ofUnitIntervals ((unitIntervals S).image (reflectIdx q d))).isIntegerSubset'

/-- $d$-reflection $R_d(S)$ on `IntegerSubset` (`main.tex:393-398`), defined for `d ≤ q` and
defaulting to `S` when `d > q`. -/
@[expose] noncomputable def dReflect (q d : ℕ) (S : IntegerSubset) : IntegerSubset :=
  if hdq : d ≤ q then
    ⟨dReflectSet (q : ℝ) (d : ℝ) S.toSet, isIntegerSubset_dReflectSet hdq S⟩
  else S

/-- Definitional unfolding of `dReflect`. -/
theorem dReflect_def (q d : ℕ) (S : IntegerSubset) :
    dReflect q d S =
      if hdq : d ≤ q then
        ⟨dReflectSet (q : ℝ) (d : ℝ) S.toSet, isIntegerSubset_dReflectSet hdq S⟩
      else S := rfl

/-- Underlying set of `dReflect q d S` when `d ≤ q`. -/
theorem toSet_dReflect {q d : ℕ} (hdq : d ≤ q) (S : IntegerSubset) :
    (dReflect q d S).toSet = dReflectSet (q : ℝ) (d : ℝ) S.toSet := by
  rw [dReflect_def]; split_ifs; rfl

/-- When `d > q`, `dReflect q d S` reduces to `S`. -/
theorem dReflect_of_not_le {q d : ℕ} (hdq : ¬ d ≤ q) (S : IntegerSubset) :
    dReflect q d S = S := by
  rw [dReflect_def]; split_ifs; rfl

private lemma unitIntervals_dReflect {q d : ℕ} (hdq : d ≤ q) (S : IntegerSubset) :
    unitIntervals (dReflect q d S) = (unitIntervals S).image (reflectIdx q d) := by
  ext k; rw [mem_unitIntervals_iff, toSet_dReflect hdq, dReflectSet_eq_biUnion hdq,
    ← toSet_ofUnitIntervals, ← mem_unitIntervals_iff, unitIntervals_ofUnitIntervals]

private lemma mem_unitIntervals_dReflect_iff {q d : ℕ} (hdq : d ≤ q) (S : IntegerSubset)
    (k : ℕ) : k ∈ unitIntervals (dReflect q d S) ↔ reflectIdx q d k ∈ unitIntervals S := by
  rw [unitIntervals_dReflect hdq, Finset.mem_image]
  exact ⟨fun ⟨m, hm, hmk⟩ ↦ by rwa [← hmk, reflectIdx_involutive hdq],
    fun hk ↦ ⟨reflectIdx q d k, hk, reflectIdx_involutive hdq k⟩⟩

private lemma ext_unitIntervals {A B : IntegerSubset}
    (h : unitIntervals A = unitIntervals B) : A = B := by
  ext x; rw [toSet_eq_biUnion_unitIntervals, toSet_eq_biUnion_unitIntervals, h]

private lemma mem_unitIntervals_dReflect_of_mem {q d k : ℕ} (hdq : d ≤ q) (S : IntegerSubset)
    (hk1 : q - d ≤ k) (hk2 : k < q + d) :
    k ∈ unitIntervals (dReflect q d S) ↔ 2 * q - 1 - k ∈ unitIntervals S := by
  rw [mem_unitIntervals_dReflect_iff hdq, reflectIdx_of_mem hk1 hk2]

private lemma mem_unitIntervals_dReflect_of_not {q d k : ℕ} (hdq : d ≤ q) (S : IntegerSubset)
    (hk : ¬ (q - d ≤ k ∧ k < q + d)) :
    k ∈ unitIntervals (dReflect q d S) ↔ k ∈ unitIntervals S := by
  rw [mem_unitIntervals_dReflect_iff hdq, reflectIdx_of_not hk]

/-- $d$-reflection is an involution (`main.tex:470`). -/
theorem dReflect_involutive (q d : ℕ) (S : IntegerSubset) :
    dReflect q d (dReflect q d S) = S := by
  by_cases hdq : d ≤ q
  · refine ext_unitIntervals ?_; ext k
    rw [mem_unitIntervals_dReflect_iff hdq, mem_unitIntervals_dReflect_iff hdq,
      reflectIdx_involutive hdq]
  · rw [dReflect_of_not_le hdq, dReflect_of_not_le hdq]

/-- Reflecting preserves the total Lebesgue length $|R_d(S)| = |S|$. -/
theorem length_dReflect (q d : ℕ) (S : IntegerSubset) :
    (dReflect q d S).length = S.length := by
  by_cases hdq : d ≤ q
  · rw [length_eq_card_unitIntervals, length_eq_card_unitIntervals, unitIntervals_dReflect hdq]
    refine Finset.card_image_of_injOn fun a _ b _ h ↦ ?_
    have h' := congrArg (reflectIdx q d) h
    rwa [reflectIdx_involutive hdq, reflectIdx_involutive hdq] at h'
  · rw [dReflect_of_not_le hdq]

/-- If $q \in \partial S$ and $1 \le d \le q$, then $R_d(S) \ne S$ (`main.tex:470`). -/
theorem dReflect_ne_self_of_mem_boundary {q d : ℕ} {S : IntegerSubset}
    (hq : q ∈ S.boundary) (hd1 : 1 ≤ d) (hdq : d ≤ q) :
    dReflect q d S ≠ S := by
  intro heq
  have hmem_q : q ∈ unitIntervals (dReflect q d S) ↔ q - 1 ∈ unitIntervals S := by
    rw [mem_unitIntervals_dReflect_of_mem hdq S (by omega) (by omega),
      show 2 * q - 1 - q = q - 1 by omega]
  rw [heq] at hmem_q
  rcases mem_boundary_iff_unitIntervals.mp hq with ⟨hq1, hq2⟩ | ⟨hq2, hq1⟩
  · exact hq2 ⟨by omega, hmem_q.mp hq1⟩
  · exact hq1 (hmem_q.mpr hq2.2)

/-- $q$ stays in the boundary after $d$-reflection (`d ≤ q`). -/
theorem mem_boundary_dReflect_iff_self {q d : ℕ} {S : IntegerSubset} (hdq : d ≤ q) :
    q ∈ (dReflect q d S).boundary ↔ q ∈ S.boundary := by
  by_cases hd0 : d = 0
  · subst hd0; rw [show dReflect q 0 S = S from ext_unitIntervals
      (by ext k; exact mem_unitIntervals_dReflect_of_not (Nat.zero_le q) S (by omega))]
  · have hq0 : 0 < q := by omega
    have h1 : q ∈ unitIntervals (dReflect q d S) ↔ q - 1 ∈ unitIntervals S := by
      rw [mem_unitIntervals_dReflect_of_mem hdq S (by omega) (by omega),
        show 2 * q - 1 - q = q - 1 by omega]
    have h2 : q - 1 ∈ unitIntervals (dReflect q d S) ↔ q ∈ unitIntervals S := by
      rw [mem_unitIntervals_dReflect_of_mem hdq S (by omega) (by omega),
        show 2 * q - 1 - (q - 1) = q by omega]
    rw [mem_boundary_iff_unitIntervals, mem_boundary_iff_unitIntervals]
    simp only [hq0, true_and, h1, h2, Xor]; tauto

/-- If $S \subset [0, M]$, $d \le q$, and $q + d \le M$, then $R_d(S) \subset [0, M]$. -/
theorem dReflect_subset_Icc {q d M : ℕ} {S : IntegerSubset} (hdq : d ≤ q) (hqd : q + d ≤ M)
    (hS : S.toSet ⊆ Set.Icc (0 : ℝ) (M : ℝ)) :
    (dReflect q d S).toSet ⊆ Set.Icc (0 : ℝ) (M : ℝ) := by
  rw [subset_Icc_iff_unitIntervals] at hS ⊢; rw [unitIntervals_dReflect hdq]
  intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
  have hmM := hS m hm; dsimp only [reflectIdx]; split_ifs <;> omega

private lemma mem_boundary_dReflect_in {q d : ℕ} (hdq : d ≤ q) (S : IntegerSubset)
    {i : ℕ} (hi1 : q - d < i) (hi2 : i < q + d) :
    i ∈ (dReflect q d S).boundary ↔ 2 * q - i ∈ S.boundary := by
  have hU1 : i ∈ unitIntervals (dReflect q d S) ↔ 2 * q - i - 1 ∈ unitIntervals S := by
    rw [mem_unitIntervals_dReflect_of_mem hdq S (by omega) hi2,
      show 2 * q - 1 - i = 2 * q - i - 1 by omega]
  have hU2 : i - 1 ∈ unitIntervals (dReflect q d S) ↔ 2 * q - i ∈ unitIntervals S := by
    rw [mem_unitIntervals_dReflect_of_mem hdq S (by omega) (by omega),
      show 2 * q - 1 - (i - 1) = 2 * q - i by omega]
  rw [mem_boundary_iff_unitIntervals, mem_boundary_iff_unitIntervals]
  simp only [show 0 < i by omega, show 0 < 2 * q - i by omega, true_and, hU1, hU2, Xor]; tauto

private lemma mem_boundary_dReflect_out {q d : ℕ} (hdq : d ≤ q) (S : IntegerSubset)
    {i : ℕ} (hi : i < q - d ∨ q + d < i) :
    i ∈ (dReflect q d S).boundary ↔ i ∈ S.boundary := by
  rw [mem_boundary_iff_unitIntervals, mem_boundary_iff_unitIntervals,
    mem_unitIntervals_dReflect_of_not hdq S (by omega),
    and_congr_right fun _ ↦ mem_unitIntervals_dReflect_of_not hdq S (by omega)]

private lemma mem_boundary_dReflect_left_end {q d : ℕ} (hd1 : 1 ≤ d) (hdq : d ≤ q)
    (S : IntegerSubset) :
    q - d ∈ (dReflect q d S).boundary ↔
      Xor (q + d - 1 ∈ unitIntervals S) (0 < q - d ∧ q - d - 1 ∈ unitIntervals S) := by
  have hU1 : q - d ∈ unitIntervals (dReflect q d S) ↔ q + d - 1 ∈ unitIntervals S := by
    rw [mem_unitIntervals_dReflect_of_mem hdq S le_rfl (by omega),
      show 2 * q - 1 - (q - d) = q + d - 1 by omega]
  rw [mem_boundary_iff_unitIntervals, hU1,
    and_congr_right fun _ ↦ mem_unitIntervals_dReflect_of_not hdq S (by omega)]

private lemma mem_boundary_dReflect_right_end {q d : ℕ} (hd1 : 1 ≤ d) (hdq : d ≤ q)
    (S : IntegerSubset) :
    q + d ∈ (dReflect q d S).boundary ↔
      Xor (q + d ∈ unitIntervals S) (q - d ∈ unitIntervals S) := by
  have hU2 : q + d - 1 ∈ unitIntervals (dReflect q d S) ↔ q - d ∈ unitIntervals S := by
    rw [mem_unitIntervals_dReflect_of_mem hdq S (by omega) (by omega),
      show 2 * q - 1 - (q + d - 1) = q - d by omega]
  rw [mem_boundary_iff_unitIntervals, mem_unitIntervals_dReflect_of_not hdq S (by omega)]
  simp only [show 0 < q + d by omega, true_and, hU2]

private lemma card_Ico_xor_mod_two (U : Finset ℕ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ((Finset.Ico a b).filter fun i ↦ Xor (i ∈ U) (i - 1 ∈ U)).card % 2 =
      if (a - 1 ∈ U ↔ b - 1 ∈ U) then 0 else 1 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero => simp
  | @succ m ih =>
    have ih' := ih (by omega)
    have hico : Finset.Ico a (a + (m + 1)) = insert (a + m) (Finset.Ico a (a + m)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : a + m ∉ (Finset.Ico a (a + m)).filter fun i ↦ Xor (i ∈ U) (i - 1 ∈ U) := by
      simp [Finset.mem_filter, Finset.mem_Ico]
    rw [hico, Finset.filter_insert, show a + (m + 1) - 1 = a + m by omega]
    split_ifs with hxor h_goal <;> split_ifs at ih' with h_ih
    all_goals (try rw [Finset.card_insert_of_notMem hnot])
    all_goals first | (exfalso; simp only [Xor] at hxor; tauto) | omega

private lemma prod_filter_eq_singleton {B : Finset ℕ} {q a : ℕ} (f : ℕ → ℂ) (ha : a ≠ q) :
    (∏ i ∈ (B.erase q).filter (· = a), f i) = if a ∈ B then f a else 1 := by
  rw [Finset.filter_eq']
  by_cases hm : a ∈ B <;> simp [Finset.mem_erase, ha, hm]

private lemma card_filter_eq_singleton (B : Finset ℕ) (a : ℕ) :
    (B.filter (· = a)).card = if a ∈ B then 1 else 0 := by
  rw [Finset.filter_eq']
  by_cases hm : a ∈ B <;> simp [hm]

private lemma filter_window_eq (F : Finset ℕ) (q d : ℕ) (hd1 : 1 ≤ d) (hdq : d ≤ q) :
    F.filter (fun i ↦ ¬ (i < q - d ∨ q + d < i)) =
      F.filter (fun i ↦ q - d < i ∧ i < q + d) ∪
        (F.filter (· = q - d) ∪ F.filter (· = q + d)) := by
  ext i; by_cases hi : i ∈ F <;> simp [hi]; omega

private lemma filter_window_disj₁ (F : Finset ℕ) (q d : ℕ) :
    Disjoint (F.filter (fun i ↦ q - d < i ∧ i < q + d))
      (F.filter (· = q - d) ∪ F.filter (· = q + d)) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [Finset.mem_filter, Finset.mem_union] at h1 h2; omega

private lemma filter_window_disj₂ (F : Finset ℕ) (q d : ℕ) (hd1 : 1 ≤ d) (hdq : d ≤ q) :
    Disjoint (F.filter (· = q - d)) (F.filter (· = q + d)) := by
  rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega

private lemma prod_erase_partition (B : Finset ℕ) (q d : ℕ) (hd1 : 1 ≤ d) (hdq : d ≤ q) :
    (∏ i ∈ B.erase q, ((q : ℂ) - (i : ℂ))) =
      ((∏ i ∈ (B.erase q).filter (fun i ↦ i < q - d ∨ q + d < i), ((q : ℂ) - (i : ℂ))) *
        (∏ i ∈ (B.erase q).filter (fun i ↦ q - d < i ∧ i < q + d), ((q : ℂ) - (i : ℂ)))) *
      ((if q - d ∈ B then (d : ℂ) else 1) * (if q + d ∈ B then -(d : ℂ) else 1)) := by
  classical
  let f : ℕ → ℂ := fun i ↦ (q : ℂ) - (i : ℂ)
  rw [← Finset.prod_filter_mul_prod_filter_not (B.erase q) (fun i ↦ i < q - d ∨ q + d < i) f,
    filter_window_eq (B.erase q) q d hd1 hdq,
    Finset.prod_union (filter_window_disj₁ (B.erase q) q d),
    Finset.prod_union (filter_window_disj₂ (B.erase q) q d hd1 hdq),
    prod_filter_eq_singleton f (by omega), prod_filter_eq_singleton f (by omega), mul_assoc]
  have hleft : f (q - d) = (d : ℂ) := by dsimp [f]; rw [Nat.cast_sub hdq]; ring
  have hright : f (q + d) = -(d : ℂ) := by dsimp [f]; push_cast; ring
  rw [hleft, hright]

private lemma card_boundary_partition (B : Finset ℕ) (q d : ℕ) (hd1 : 1 ≤ d) (hdq : d ≤ q) :
    B.card = (B.filter (fun i ↦ i < q - d ∨ q + d < i)).card +
      (B.filter (fun i ↦ q - d < i ∧ i < q + d)).card +
      (if q - d ∈ B then 1 else 0) + (if q + d ∈ B then 1 else 0) := by
  classical
  rw [← @Finset.card_filter_add_card_filter_not ℕ B (fun i ↦ i < q - d ∨ q + d < i) _,
    filter_window_eq B q d hd1 hdq,
    Finset.card_union_of_disjoint (filter_window_disj₁ B q d),
    Finset.card_union_of_disjoint (filter_window_disj₂ B q d hd1 hdq),
    card_filter_eq_singleton, card_filter_eq_singleton, add_assoc, add_assoc]

private lemma prod_in_dReflect {q d : ℕ} {S : IntegerSubset}
    (hq : q ∈ S.boundary) (hd1 : 1 ≤ d) (hdq : d ≤ q) :
    (∏ i ∈ ((dReflect q d S).boundary.erase q).filter (fun i ↦ q - d < i ∧ i < q + d),
        ((q : ℂ) - (i : ℂ))) =
      (if (q - d ∈ unitIntervals S ↔ q + d - 1 ∈ unitIntervals S) then (-1 : ℂ) else 1) *
        (∏ i ∈ (S.boundary.erase q).filter (fun i ↦ q - d < i ∧ i < q + d),
          ((q : ℂ) - (i : ℂ))) := by
  classical
  let f : ℕ → ℂ := fun i ↦ (q : ℂ) - (i : ℂ)
  have hbij :
      (∏ i ∈ ((dReflect q d S).boundary.erase q).filter (fun i ↦ q - d < i ∧ i < q + d), f i) =
        ∏ i ∈ (S.boundary.erase q).filter (fun i ↦ q - d < i ∧ i < q + d), (-f i) := by
    refine Finset.prod_nbij' (fun i ↦ 2 * q - i) (fun i ↦ 2 * q - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_erase] at hi ⊢
      exact ⟨⟨by omega, (mem_boundary_dReflect_in hdq S hi.2.1 hi.2.2).mp hi.1.2⟩,
        by omega, by omega⟩
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_erase] at hi ⊢
      refine ⟨⟨by omega, (mem_boundary_dReflect_in hdq S (by omega) (by omega)).mpr ?_⟩,
        by omega, by omega⟩
      rw [show 2 * q - (2 * q - i) = i by omega]; exact hi.1.2
    · intro i hi; simp only [Finset.mem_filter] at hi; omega
    · intro i hi; simp only [Finset.mem_filter] at hi; omega
    · intro i hi; simp only [Finset.mem_filter] at hi
      dsimp only [f]; rw [Nat.cast_sub (by omega : i ≤ 2 * q), Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [hbij, Finset.prod_neg]; congr 1
  let A := (S.boundary.erase q).filter (fun i ↦ q - d < i ∧ i < q + d)
  have hflt : (Finset.Ico (q - d + 1) (q + d)).filter
      (fun i ↦ Xor (i ∈ unitIntervals S) (i - 1 ∈ unitIntervals S)) = insert q A := by
    ext i; simp only [Finset.mem_insert, A, Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico]
    rw [mem_boundary_iff_unitIntervals]; constructor
    · rintro ⟨⟨hi1, hi2⟩, hxor⟩; by_cases hiq : i = q
      · exact Or.inl hiq
      · exact Or.inr ⟨⟨hiq, by simpa [show 0 < i by omega] using hxor⟩, by omega, hi2⟩
    · rintro (hiq | ⟨⟨_, hxor⟩, hi1, hi2⟩)
      · rw [hiq]; exact ⟨⟨by omega, by omega⟩,
          by simpa [show 0 < q by omega] using mem_boundary_iff_unitIntervals.mp hq⟩
      · exact ⟨⟨by omega, hi2⟩, by simpa [show 0 < i by omega] using hxor⟩
  have hA_card : A.card + 1 = ((Finset.Ico (q - d + 1) (q + d)).filter
      (fun i ↦ Xor (i ∈ unitIntervals S) (i - 1 ∈ unitIntervals S))).card := by
    rw [hflt, Finset.card_insert_of_notMem (by simp [A])]
  have hmod := card_Ico_xor_mod_two (unitIntervals S) (q - d + 1) (q + d) (by omega) (by omega)
  rw [show q - d + 1 - 1 = q - d by omega, ← hA_card] at hmod
  split_ifs with heq <;> simp only [heq, ↓reduceIte] at hmod <;>
    rcases Nat.even_or_odd A.card with ⟨k, hk⟩ | ⟨k, hk⟩ <;> try omega
  · rw [show A.card = 2 * k + 1 by omega, pow_add, pow_mul]; norm_num
  · rw [show A.card = 2 * k by omega, pow_mul]; norm_num

private lemma card_boundary_dReflect_diff {q d : ℕ} (hd1 : 1 ≤ d) (hdq : d ≤ q)
    (S : IntegerSubset) :
    (dReflect q d S).boundary.card +
        ((if q - d ∈ S.boundary then 1 else 0) + (if q + d ∈ S.boundary then 1 else 0)) =
      S.boundary.card +
        ((if q - d ∈ (dReflect q d S).boundary then 1 else 0) +
          (if q + d ∈ (dReflect q d S).boundary then 1 else 0)) := by
  have hout : ((dReflect q d S).boundary.filter (fun i ↦ i < q - d ∨ q + d < i)).card =
      (S.boundary.filter (fun i ↦ i < q - d ∨ q + d < i)).card := by
    congr 1; ext i; simp only [Finset.mem_filter]
    exact and_congr_left fun hi ↦ mem_boundary_dReflect_out hdq S hi
  have hin : ((dReflect q d S).boundary.filter (fun i ↦ q - d < i ∧ i < q + d)).card =
      (S.boundary.filter (fun i ↦ q - d < i ∧ i < q + d)).card := by
    refine Finset.card_nbij' (fun i ↦ 2 * q - i) (fun i ↦ 2 * q - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter] at hi ⊢
      exact ⟨(mem_boundary_dReflect_in hdq S hi.2.1 hi.2.2).mp hi.1, by omega, by omega⟩
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter] at hi ⊢
      refine ⟨(mem_boundary_dReflect_in hdq S (by omega) (by omega)).mpr ?_, by omega, by omega⟩
      rw [show 2 * q - (2 * q - i) = i by omega]; exact hi.1
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter] at hi; dsimp only; omega
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter] at hi; dsimp only; omega
  rw [card_boundary_partition (dReflect q d S).boundary q d hd1 hdq,
    card_boundary_partition S.boundary q d hd1 hdq, hout, hin]; omega

private lemma dReflect_factor_eq_neg (a b c e : Bool) (d : ℂ)
    (h : (if xor b a = true then (1 : ℕ) else 0) + (if xor e c = true then 1 else 0) =
      (if xor c a = true then 1 else 0) + (if xor e b = true then 1 else 0)) :
    (if b = c then (-1 : ℂ) else 1) *
        ((if xor c a = true then d else 1) * (if xor e b = true then -d else 1)) =
      -((if xor b a = true then d else 1) * (if xor e c = true then -d else 1)) := by
  cases a <;> cases b <;> cases c <;> cases e <;>
    first | exact absurd h (by decide) | simp

private lemma xor_bool_iff {x y : Bool} : Xor (x = true) (y = true) ↔ xor x y = true := by
  cases x <;> cases y <;> simp [Xor]

private lemma dReflect_erase_out {q d : ℕ} (hdq : d ≤ q) (S : IntegerSubset) :
    ((dReflect q d S).boundary.erase q).filter (fun i ↦ i < q - d ∨ q + d < i) =
      (S.boundary.erase q).filter (fun i ↦ i < q - d ∨ q + d < i) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_erase]
  exact and_congr_left fun hi ↦ and_congr_right fun _ ↦ mem_boundary_dReflect_out hdq S hi

/-- **Gap reflection lemma** (`main.tex:472-478`, `gapreflectionlemma`): when $q \in \partial S$,
$1 \le d \le q$, and $R_d(S)$ preserves the component count, $C_q(R_d(S)) = -C_q(S)$. -/
theorem coeffC_dReflect_eq_neg {q d : ℕ} {S : IntegerSubset} (hq : q ∈ S.boundary)
    (hd1 : 1 ≤ d) (hdq : d ≤ q) (hL : (dReflect q d S).numComponents = S.numComponents) :
    coeffC q (dReflect q d S) = -coeffC q S := by
  classical
  have hcard : (dReflect q d S).boundary.card = S.boundary.card := by
    rw [← (dReflect q d S).two_mul_numComponents, ← S.two_mul_numComponents, hL]
  have hdiff := card_boundary_dReflect_diff hd1 hdq S; rw [hcard] at hdiff
  have hdenR := prod_erase_partition (dReflect q d S).boundary q d hd1 hdq
  have hdenS := prod_erase_partition S.boundary q d hd1 hdq
  rw [dReflect_erase_out hdq S, prod_in_dReflect hq hd1 hdq] at hdenR
  let a : Bool := decide (0 < q - d ∧ q - d - 1 ∈ unitIntervals S)
  let b : Bool := decide (q - d ∈ unitIntervals S)
  let c : Bool := decide (q + d - 1 ∈ unitIntervals S)
  let e : Bool := decide (q + d ∈ unitIntervals S)
  have hS1 : q - d ∈ S.boundary ↔ xor b a = true := by
    rw [mem_boundary_iff_unitIntervals, ← xor_bool_iff]; simp [a, b]
  have hS2 : q + d ∈ S.boundary ↔ xor e c = true := by
    rw [mem_boundary_iff_unitIntervals, ← xor_bool_iff]; simp [c, e, show 0 < q + d by omega]
  have hR1 : q - d ∈ (dReflect q d S).boundary ↔ xor c a = true := by
    rw [mem_boundary_dReflect_left_end hd1 hdq S, ← xor_bool_iff]; simp [a, c]
  have hR2 : q + d ∈ (dReflect q d S).boundary ↔ xor e b = true := by
    rw [mem_boundary_dReflect_right_end hd1 hdq S, ← xor_bool_iff]; simp [b, e]
  have hbc : (q - d ∈ unitIntervals S ↔ q + d - 1 ∈ unitIntervals S) ↔ (b = c) := by simp [b, c]
  have hcancel : (if xor b a = true then (1 : ℕ) else 0) + (if xor e c = true then 1 else 0) =
      (if xor c a = true then 1 else 0) + (if xor e b = true then 1 else 0) := by
    simp only [hS1, hS2, hR1, hR2] at hdiff; omega
  have hsign : (∏ i ∈ (dReflect q d S).boundary.erase q, ((q : ℂ) - (i : ℂ))) =
      -(∏ i ∈ S.boundary.erase q, ((q : ℂ) - (i : ℂ))) := by
    rw [hdenR, hdenS]; simp only [hS1, hS2, hR1, hR2, hbc]
    have hfac := dReflect_factor_eq_neg a b c e (d : ℂ) hcancel
    calc
      _ = ((∏ i ∈ (S.boundary.erase q).filter (fun i ↦ i < q - d ∨ q + d < i), (q - i : ℂ)) *
            ∏ i ∈ (S.boundary.erase q).filter (fun i ↦ q - d < i ∧ i < q + d), (q - i : ℂ)) *
          ((if b = c then (-1 : ℂ) else 1) *
            ((if xor c a = true then (d : ℂ) else 1) *
              (if xor e b = true then -(d : ℂ) else 1))) := by ring
      _ = _ := by rw [hfac]; ring
  rw [coeffC_def, coeffC_def, hL, hsign, div_neg]

end DReflection

section PairCancellations

private lemma sum_eq_zero_of_involution {α : Type*} (s : Finset α) (f : α → ℂ)
    (g : α → α) (hg_mem : ∀ x ∈ s, g x ∈ s) (hg_inv : ∀ x ∈ s, g (g x) = x)
    (hg_neg : ∀ x ∈ s, f (g x) = -f x) : ∑ x ∈ s, f x = 0 := by
  have hsum_eq : ∑ x ∈ s, f (g x) = ∑ x ∈ s, f x :=
    Finset.sum_nbij' g g hg_mem hg_mem hg_inv hg_inv fun _ _ ↦ rfl
  have hsum_neg : ∑ x ∈ s, f (g x) = -∑ x ∈ s, f x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hg_neg
  have h2 : (2 : ℂ) * ∑ x ∈ s, f x = 0 := by
    rw [two_mul]; nth_rw 1 [← hsum_eq]; rw [hsum_neg, neg_add_cancel]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma coeffC_neg_of_split {q : ℕ} (hq1 : 1 ≤ q) {A B : IntegerSubset}
    (hB : 1 ≤ B.numComponents) (hL : A.numComponents = B.numComponents + 1)
    (hden : (∏ i ∈ A.boundary.erase q, ((q : ℂ) - (i : ℂ))) =
      -(q : ℂ) ^ 2 * ∏ i ∈ B.boundary.erase q, ((q : ℂ) - (i : ℂ))) :
    coeffC q A = -coeffC q B := by
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum : (q : ℂ) ^ (2 * A.numComponents - 1) =
      (q : ℂ) ^ 2 * (q : ℂ) ^ (2 * B.numComponents - 1) := by
    rw [hL, ← pow_add]; congr 1; omega
  rw [coeffC_def, coeffC_def, hnum, hden]; field_simp [hqc]

private lemma coeffC_dReflect_self_eq_neg {q : ℕ} {S : IntegerSubset}
    (hq : q ∈ S.boundary) (hq1 : 1 ≤ q) :
    coeffC q (dReflect q q S) = -coeffC q S := by
  classical
  by_cases hL : (dReflect q q S).numComponents = S.numComponents
  · exact coeffC_dReflect_eq_neg hq hq1 le_rfl hL
  · have hdiff := card_boundary_dReflect_diff (q := q) (d := q) hq1 le_rfl S
    have hdenR := prod_erase_partition (dReflect q q S).boundary q q hq1 le_rfl
    have hdenS := prod_erase_partition S.boundary q q hq1 le_rfl
    rw [dReflect_erase_out le_rfl S, prod_in_dReflect hq hq1 le_rfl] at hdenR
    have hS1 : q - q ∈ S.boundary ↔ 0 ∈ unitIntervals S := by
      rw [mem_boundary_iff_unitIntervals]; simp [Xor]
    have hS2 : q + q ∈ S.boundary ↔
        Xor (2 * q ∈ unitIntervals S) (2 * q - 1 ∈ unitIntervals S) := by
      rw [mem_boundary_iff_unitIntervals]; simp [two_mul, show 0 < q + q by omega]
    have hR1 : q - q ∈ (dReflect q q S).boundary ↔ 2 * q - 1 ∈ unitIntervals S := by
      rw [mem_boundary_dReflect_left_end hq1 le_rfl S]; simp [two_mul, Xor]
    have hR2 : q + q ∈ (dReflect q q S).boundary ↔
        Xor (2 * q ∈ unitIntervals S) (0 ∈ unitIntervals S) := by
      rw [mem_boundary_dReflect_right_end hq1 le_rfl S]; simp [two_mul]
    have hbc : (q - q ∈ unitIntervals S ↔ q + q - 1 ∈ unitIntervals S) ↔
        (0 ∈ unitIntervals S ↔ 2 * q - 1 ∈ unitIntervals S) := by simp [two_mul]
    have hS_ne : S ≠ ∅ := fun h ↦ by simp [h] at hq
    have hR_ne : dReflect q q S ≠ ∅ := fun h ↦ by
      have hqR := (mem_boundary_dReflect_iff_self (S := S) le_rfl).mpr hq; simp [h] at hqR
    have hL_S : 1 ≤ S.numComponents :=
      Nat.pos_of_ne_zero fun h ↦ hS_ne (IntegerSubset.numComponents_eq_zero_iff.mp h)
    have hL_R : 1 ≤ (dReflect q q S).numComponents :=
      Nat.pos_of_ne_zero fun h ↦ hR_ne (IntegerSubset.numComponents_eq_zero_iff.mp h)
    rw [← (dReflect q q S).two_mul_numComponents, ← S.two_mul_numComponents] at hdiff
    by_cases hb : 0 ∈ unitIntervals S <;> by_cases hc : 2 * q - 1 ∈ unitIntervals S <;>
      by_cases he : 2 * q ∈ unitIntervals S
    all_goals
      simp only [hS1, hS2, hR1, hR2, hbc, Xor, hb, hc, he, true_and, false_and, true_or,
        false_or, not_true_eq_false, not_false_eq_true, ↓reduceIte, iff_true, iff_false]
        at hdiff hdenR hdenS
      try omega
    · exact neg_eq_iff_eq_neg.mp
        (coeffC_neg_of_split hq1 hL_R (by omega) (by rw [hdenR, hdenS]; ring)).symm
    · exact coeffC_neg_of_split hq1 hL_S (by omega) (by rw [hdenR, hdenS]; ring)

/-- Vanishing of the summed partial-fraction coefficients for $2q < M$ (`main.tex:493-513`). -/
theorem sum_coeffC_eq_zero_of_lt_half {n M q : ℕ} (hq : 2 * q < M) :
    ∑ S ∈ (boundedLengthClass n M).filter (fun S ↦ q ∈ S.boundary), coeffC q S = 0 := by
  by_cases hq0 : q = 0
  · subst hq0
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hbd : 0 ∈ S.boundary := (Finset.mem_filter.mp hS).2
    exact coeffC_zero_of_ne_empty fun h ↦ by simp [h] at hbd
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    refine sum_eq_zero_of_involution _ (coeffC q) (dReflect q q) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, mem_boundedLengthClass_iff] at hS ⊢
      exact ⟨⟨by rw [length_dReflect, hS.1.1], dReflect_subset_Icc le_rfl (by omega) hS.1.2⟩,
        (mem_boundary_dReflect_iff_self le_rfl).mpr hS.2⟩
    · intro S _; exact dReflect_involutive q q S
    · intro S hS; exact coeffC_dReflect_self_eq_neg (Finset.mem_filter.mp hS).2 hq1

/-- Full reflection of $S \subset \mathbb{R}$ across $q$ (`main.tex:520`):
$R_\infty(S) = \{x \in \mathbb{R} : 2q - x \in S\}$. -/
@[expose] def fullReflectSet (q : ℝ) (S : Set ℝ) : Set ℝ :=
  {x : ℝ | 2 * q - x ∈ S}

/-- Definitional unfolding of `fullReflectSet`. -/
theorem fullReflectSet_def (q : ℝ) (S : Set ℝ) :
    fullReflectSet q S = {x : ℝ | 2 * q - x ∈ S} := rfl

/-- Membership characterization for `fullReflectSet`. -/
@[simp]
theorem mem_fullReflectSet_iff {q x : ℝ} {S : Set ℝ} :
    x ∈ fullReflectSet q S ↔ 2 * q - x ∈ S := Iff.rfl

/-- Minimum symmetric gap $g(S)$ of $S$ at $q$ (`main.tex:517-522`):
$g(S) = \inf \{d > 0 : q + d \notin S \cup R_\infty(S)\}$. -/
@[expose] noncomputable def minSymmetricGap (q : ℕ) (S : IntegerSubset) : ℝ :=
  sInf {d : ℝ | 0 < d ∧ (q : ℝ) + d ∉ S.toSet ∪ fullReflectSet q S.toSet}

/-- Definitional unfolding of `minSymmetricGap`. -/
theorem minSymmetricGap_def (q : ℕ) (S : IntegerSubset) :
    minSymmetricGap q S =
      sInf {d : ℝ | 0 < d ∧ (q : ℝ) + d ∉ S.toSet ∪ fullReflectSet q S.toSet} := rfl

private def coveredStep (q : ℕ) (S : IntegerSubset) (j : ℕ) : Prop :=
  q + j ∈ unitIntervals S ∨ (j < q ∧ q - 1 - j ∈ unitIntervals S)

private lemma minSymmetricGap_eq_of_covered {q g : ℕ} {S : IntegerSubset}
    (hcov : ∀ j < g, coveredStep q S j) (hgap : ¬ coveredStep q S g) :
    minSymmetricGap q S = (g : ℝ) := by
  let D : Set ℝ := {d : ℝ | 0 < d ∧ (q : ℝ) + d ∉ S.toSet ∪ fullReflectSet q S.toSet}
  change sInf D = (g : ℝ)
  have hlower : ∀ d ∈ D, (g : ℝ) ≤ d := by
    intro d hd; by_contra hlt
    let j : ℕ := Nat.floor d
    have hj_lt : j < g := by
      by_contra hge
      have h1 : (g : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hge)
      linarith [Nat.floor_le hd.1.le]
    have hj_le : (j : ℝ) ≤ d := Nat.floor_le hd.1.le
    have hlt_j1 : d < (j : ℝ) + 1 := by simpa using Nat.lt_floor_add_one d
    rcases hcov j hj_lt with h1 | ⟨hjq, h2⟩
    · apply hd.2 (Or.inl ?_); rw [toSet_eq_biUnion_unitIntervals]
      exact Set.mem_biUnion h1 ⟨by push_cast; linarith, by push_cast; linarith⟩
    · apply hd.2 (Or.inr ?_); rw [mem_fullReflectSet_iff, toSet_eq_biUnion_unitIntervals]
      have hq1 : ((q - 1 - j : ℕ) : ℝ) + (j + 1) = q :=
        by exact_mod_cast (by omega : q - 1 - j + (j + 1) = q)
      exact Set.mem_biUnion h2 ⟨by linarith, by push_cast; linarith⟩
  have hopen_sub : ∀ d : ℝ, (g : ℝ) < d → d < (g : ℝ) + 1 → d ∈ D := by
    intro d hd1 hd2; refine ⟨lt_of_le_of_lt (Nat.cast_nonneg g) hd1, ?_⟩
    rintro (hS | hR) <;>
      [rw [toSet_eq_biUnion_unitIntervals] at hS;
       rw [mem_fullReflectSet_iff, toSet_eq_biUnion_unitIntervals] at hR] <;>
      simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at *
    · rcases hS with ⟨m, hm, hm1, hm2⟩; push_cast at hm2
      have hm_ge : q + g ≤ m :=
        Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (q + g : ℝ) < m + 1))
      have hm_le : m ≤ q + g :=
        Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (m : ℝ) < q + g + 1))
      exact hgap (Or.inl (le_antisymm hm_le hm_ge ▸ hm))
    · rcases hR with ⟨m, hm, hm1, hm2⟩; push_cast at hm2
      have hgq : g < q :=
        by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) m] : (g : ℝ) < q)
      have hq1 : ((q - 1 - g : ℕ) : ℝ) + (g + 1) = q :=
        by exact_mod_cast (by omega : q - 1 - g + (g + 1) = q)
      have hm_ge : q - 1 - g ≤ m :=
        Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : ((q - 1 - g : ℕ) : ℝ) < m + 1))
      have hm_le : m ≤ q - 1 - g :=
        Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (m : ℝ) < (q - 1 - g : ℕ) + 1))
      exact hgap (Or.inr ⟨hgq, le_antisymm hm_le hm_ge ▸ hm⟩)
  have hne : D.Nonempty := ⟨(g : ℝ) + 1 / 2, hopen_sub _ (by linarith) (by linarith)⟩
  refine le_antisymm ?_ (le_csInf hne hlower)
  by_contra hlt; have hg_lt : (g : ℝ) < sInf D := lt_of_not_ge hlt
  let d : ℝ := ((g : ℝ) + min (sInf D) ((g : ℝ) + 1)) / 2
  have hmin_gt : (g : ℝ) < min (sInf D) ((g : ℝ) + 1) := lt_min hg_lt (by linarith)
  have hle_inf : sInf D ≤ d := csInf_le ⟨(g : ℝ), hlower⟩
    (hopen_sub d (by dsimp [d]; linarith)
      (by dsimp [d]; linarith [min_le_right (sInf D) ((g : ℝ) + 1)]))
  dsimp [d] at hle_inf; linarith [min_le_left (sInf D) ((g : ℝ) + 1)]

/-- Minimum symmetric gap $g(S)$ for $n \le q$, $S \in \mathcal{A}_n$, and $q \in \partial S$
(`main.tex:517-534`): $g(S)$ is a positive integer $\le n$, $R_{g(S)}(S)$ preserves component
count, and $g(R_{g(S)}(S)) = g(S)$. -/
theorem minSymmetricGap_nat_spec {n q : ℕ} {S : IntegerSubset} (hnq : n ≤ q)
    (hS : S ∈ lengthClass n) (hq : q ∈ S.boundary) :
    ∃ g : ℕ, 1 ≤ g ∧ g ≤ n ∧ minSymmetricGap q S = (g : ℝ) ∧
      (dReflect q g S).numComponents = S.numComponents ∧
      minSymmetricGap q (dReflect q g S) = (g : ℝ) := by
  classical
  have hUcard : (unitIntervals S).card = n := by
    rw [← length_eq_card_unitIntervals, mem_lengthClass_iff.mp hS]
  let J : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦ ¬ coveredStep q S j
  have hJne : J.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ j ∈ Finset.range (n + 1), coveredStep q S j := fun j hj ↦ by
      by_contra hnot; have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨hj, hnot⟩
      rw [hempty] at hjJ; simp at hjJ
    let pick : ℕ → ℕ := fun j ↦ if q + j ∈ unitIntervals S then q + j else q - 1 - j
    have hpick_mem : ∀ j ∈ Finset.range (n + 1), pick j ∈ unitIntervals S := fun j hj ↦ by
      dsimp only [pick]; split_ifs with h <;> [exact h; exact ((hall j hj).resolve_left h).2]
    have hpick_inj : Set.InjOn pick (Finset.range (n + 1)) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      dsimp only [pick] at heq
      rcases hall j₁ hj₁ with _ | ⟨_, _⟩ <;> rcases hall j₂ hj₂ with _ | ⟨_, _⟩ <;>
        split_ifs at heq <;> omega
    have hle := Finset.card_le_card_of_injOn pick hpick_mem hpick_inj
    rw [Finset.card_range, hUcard] at hle; omega
  let g : ℕ := J.min' hJne
  have hg_mem : g ∈ J := Finset.min'_mem J hJne
  have hg_le : g ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hg_mem).1)
  have hgap : ¬ coveredStep q S g := (Finset.mem_filter.mp hg_mem).2
  have hg1 : 1 ≤ g := by
    by_contra hg0; rw [show g = 0 by omega] at hgap; apply hgap
    rcases mem_boundary_iff_unitIntervals.mp hq with ⟨h1, _⟩ | ⟨⟨h0q, h2⟩, _⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h0q, by simpa using h2⟩
  have hcov : ∀ j < g, coveredStep q S j := fun j hj ↦ by_contra fun hnot ↦
    absurd (Finset.min'_le J j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩))
      (by omega)
  have hgq : g ≤ q := le_trans hg_le hnq
  have hminS : minSymmetricGap q S = (g : ℝ) := minSymmetricGap_eq_of_covered hcov hgap
  have hdiff := card_boundary_dReflect_diff hg1 hgq S
  have h_e : q + g ∉ unitIntervals S := fun h ↦ hgap (Or.inl h)
  have h_a : ¬ (0 < q - g ∧ q - g - 1 ∈ unitIntervals S) := fun ⟨_, hm⟩ ↦
    hgap (Or.inr ⟨by omega, by simpa [show q - 1 - g = q - g - 1 by omega] using hm⟩)
  have h_a' : ¬ (g < q ∧ q - g - 1 ∈ unitIntervals S) := fun ⟨hlt, hm⟩ ↦ h_a ⟨by omega, hm⟩
  have hS1 : q - g ∈ S.boundary ↔ q - g ∈ unitIntervals S := by
    rw [mem_boundary_iff_unitIntervals]; simp [Xor, h_a']
  have hS2 : q + g ∈ S.boundary ↔ q + g - 1 ∈ unitIntervals S := by
    rw [mem_boundary_iff_unitIntervals]; simp [Xor, h_e, show 0 < q + g by omega]
  have hR1 : q - g ∈ (dReflect q g S).boundary ↔ q + g - 1 ∈ unitIntervals S := by
    rw [mem_boundary_dReflect_left_end hg1 hgq S]; simp [Xor, h_a']
  have hR2 : q + g ∈ (dReflect q g S).boundary ↔ q - g ∈ unitIntervals S := by
    rw [mem_boundary_dReflect_right_end hg1 hgq S]; simp [Xor, h_e]
  have hcard_eq : (dReflect q g S).boundary.card = S.boundary.card := by
    simp only [hS1, hS2, hR1, hR2] at hdiff; split_ifs at hdiff <;> omega
  have hL : (dReflect q g S).numComponents = S.numComponents := by
    have h1 := (dReflect q g S).two_mul_numComponents; have h2 := S.two_mul_numComponents; omega
  have hcov_R : ∀ j < g, coveredStep q (dReflect q g S) j := fun j hj ↦ by
    rcases hcov j hj with h1 | ⟨_, h2⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rwa [mem_unitIntervals_dReflect_of_mem hgq S (by omega) (by omega),
        show 2 * q - 1 - (q - 1 - j) = q + j by omega]
    · refine Or.inl ?_
      rwa [mem_unitIntervals_dReflect_of_mem hgq S (by omega) (by omega),
        show 2 * q - 1 - (q + j) = q - 1 - j by omega]
  have hgap_R : ¬ coveredStep q (dReflect q g S) g := by
    rintro (h1 | ⟨_, h2⟩)
    · rw [mem_unitIntervals_dReflect_of_not hgq S (by omega)] at h1; exact h_e h1
    · rw [mem_unitIntervals_dReflect_of_not hgq S (by omega)] at h2
      exact h_a ⟨by omega, by simpa [show q - g - 1 = q - 1 - g by omega] using h2⟩
  exact ⟨g, hg1, hg_le, hminS, hL, minSymmetricGap_eq_of_covered hcov_R hgap_R⟩

/-- Vanishing of the summed partial-fraction coefficients for $n \le q \le M - n$
(`main.tex:524-534`). -/
theorem sum_coeffC_eq_zero_of_le_sub {n M q : ℕ} (hnq : n ≤ q) (hqM : q ≤ M - n) :
    ∑ S ∈ (boundedLengthClass n M).filter (fun S ↦ q ∈ S.boundary), coeffC q S = 0 := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hlen := (mem_boundedLengthClass_iff.mp (Finset.mem_filter.mp hS).1).1
    have hbd := (Finset.mem_filter.mp hS).2
    rw [IntegerSubset.length_eq_zero_iff.mp hlen] at hbd; simp at hbd
  · let step : IntegerSubset → IntegerSubset := fun S ↦
      dReflect q (Nat.floor (minSymmetricGap q S)) S
    refine sum_eq_zero_of_involution _ (coeffC q) step ?_ ?_ ?_
    · intro S hS; simp only [Finset.mem_filter, mem_boundedLengthClass_iff] at hS ⊢
      obtain ⟨g, _, hgn, hmin, _, _⟩ :=
        minSymmetricGap_nat_spec hnq (mem_lengthClass_iff.mpr hS.1.1) hS.2
      have hgq : g ≤ q := le_trans hgn hnq
      dsimp only [step]; rw [hmin, Nat.floor_natCast]
      exact ⟨⟨by rw [length_dReflect, hS.1.1], dReflect_subset_Icc hgq (by omega) hS.1.2⟩,
        (mem_boundary_dReflect_iff_self hgq).mpr hS.2⟩
    · intro S hS; simp only [Finset.mem_filter, mem_boundedLengthClass_iff] at hS
      obtain ⟨g, _, _, hminS, _, hminR⟩ :=
        minSymmetricGap_nat_spec hnq (mem_lengthClass_iff.mpr hS.1.1) hS.2
      dsimp only [step]
      rw [hminS, Nat.floor_natCast, hminR, Nat.floor_natCast, dReflect_involutive]
    · intro S hS; simp only [Finset.mem_filter, mem_boundedLengthClass_iff] at hS
      obtain ⟨g, hg1, hgn, hminS, hL, _⟩ :=
        minSymmetricGap_nat_spec hnq (mem_lengthClass_iff.mpr hS.1.1) hS.2
      dsimp only [step]; rw [hminS, Nat.floor_natCast]
      exact coeffC_dReflect_eq_neg hS.2 hg1 (le_trans hgn hnq) hL

end PairCancellations

section RemovableSingularities

/-- For $1 \le n$ and $2n \le M$, all poles $q \le M - n$ cancel in `cutoffEvenSum`, leaving
only $q \in [M - n + 1, M]$ (`main.tex:536`). -/
theorem cutoffEvenSum_eq_sum_gt {β : ℂ} {M n : ℕ} (hn : 1 ≤ n) (hMn : 2 * n ≤ M)
    (hβ : ∀ i ≤ M, (i : ℂ) * β + 1 ≠ 0) :
    cutoffEvenSum β M n =
      ∑ q ∈ Finset.Icc (M - n + 1) M,
        (∑ S ∈ (boundedLengthClass n M).filter (fun S ↦ q ∈ S.boundary), coeffC q S) /
          ((q : ℂ) * β + 1) := by
  rw [cutoffEvenSum_eq_sum_coeffC hn hβ]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro q hq; exact Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hq; omega)
  · intro q hq1 hq2
    rw [Finset.mem_range] at hq1; rw [Finset.mem_Icc, not_and_or] at hq2
    have hq_le : q ≤ M - n := by rcases hq2 with h | h <;> omega
    rcases lt_or_ge q n with hlt | hge
    · rw [sum_coeffC_eq_zero_of_lt_half (by omega), zero_div]
    · rw [sum_coeffC_eq_zero_of_le_sub hge hq_le, zero_div]

private lemma eq_neg_inv_of_mul_add_one_eq_zero {i : ℕ} (hi : 1 ≤ i) {β : ℂ}
    (h : (i : ℂ) * β + 1 = 0) : β = -(i : ℂ)⁻¹ := by
  have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (i : ℂ) * β = -1 := eq_neg_of_add_eq_zero_left h
  calc β = ((i : ℂ) * β) / (i : ℂ) := by field_simp [hi0]
    _ = -(i : ℂ)⁻¹ := by rw [h1]; ring

private lemma mul_inv_nat_add_one_ne_zero {i k : ℕ} (hik : i ≠ k) :
    (i : ℂ) * -(k : ℂ)⁻¹ + 1 ≠ 0 := by
  intro heq
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp at heq
  · exact hik (Nat.cast_injective (inv_injective (neg_inj.mp
      ((eq_neg_inv_of_mul_add_one_eq_zero hpos heq).symm))))

/-- Every sufficiently large finite cutoff ($\max(2n, k + n) \le M$) has a removable singularity
at $\beta = -1/k$ (`main.tex:144-146, 536`). -/
theorem isRemovableSingularityAt_cutoffEvenSum {n k M : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hM : max (2 * n) (k + n) ≤ M) :
    Complex.IsRemovableSingularityAt (fun β ↦ cutoffEvenSum β M n) (-(k : ℂ)⁻¹) := by
  let p : ℂ := -(k : ℂ)⁻¹
  let g : ℂ → ℂ := fun β ↦
    ∑ q ∈ Finset.Icc (M - n + 1) M,
      (∑ S ∈ (boundedLengthClass n M).filter (fun S ↦ q ∈ S.boundary), coeffC q S) /
        ((q : ℂ) * β + 1)
  have hMn : 2 * n ≤ M := le_trans (le_max_left _ _) hM
  have hkM : k + n ≤ M := le_trans (le_max_right _ _) hM
  have hg_an : AnalyticAt ℂ g p := by
    have hsum : AnalyticAt ℂ (∑ q ∈ Finset.Icc (M - n + 1) M, fun β : ℂ ↦
        (∑ S ∈ (boundedLengthClass n M).filter (fun S ↦ q ∈ S.boundary), coeffC q S) /
          ((q : ℂ) * β + 1)) p := by
      refine Finset.analyticAt_sum _ fun q hq ↦ ?_
      have hqk : q ≠ k := by have := (Finset.mem_Icc.mp hq).1; omega
      exact analyticAt_const.div (by fun_prop) (mul_inv_nat_add_one_ne_zero hqk)
    have heq : g = ∑ q ∈ Finset.Icc (M - n + 1) M, fun β : ℂ ↦
        (∑ S ∈ (boundedLengthClass n M).filter (fun S ↦ q ∈ S.boundary), coeffC q S) /
          ((q : ℂ) * β + 1) := by ext β; simp [g]
    rwa [heq]
  have hev_ne : ∀ᶠ β in 𝓝[≠] p, ∀ i ≤ M, (i : ℂ) * β + 1 ≠ 0 := by
    have hfin : ∀ i ∈ Finset.Icc 1 M, ∀ᶠ β in 𝓝[≠] p, (i : ℂ) * β + 1 ≠ 0 := fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      by_cases hik : i = k
      · subst hik; filter_upwards [self_mem_nhdsWithin] with β hβ heq
        exact hβ (eq_neg_inv_of_mul_add_one_eq_zero hi1 heq)
      · have hcont : ContinuousAt (fun β : ℂ ↦ (i : ℂ) * β + 1) p := by fun_prop
        exact nhdsWithin_le_nhds (hcont.eventually_ne (mul_inv_nat_add_one_ne_zero hik))
    filter_upwards [(Finset.eventually_all (Finset.Icc 1 M)).mpr hfin] with β hβ i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · exact hβ i (Finset.mem_Icc.mpr ⟨hpos, hi⟩)
  have hfg : (fun β ↦ cutoffEvenSum β M n) =ᶠ[𝓝[≠] p] g := by
    filter_upwards [hev_ne] with β hβ; exact cutoffEvenSum_eq_sum_gt hn hMn hβ
  exact Complex.isRemovableSingularityAt_iff.mpr ⟨g, hg_an, hfg⟩

/-- Explicit degree-$n$ polynomial representation of $\sum_{S \in \mathcal{A}_n} w_\beta(S)$
in $\beta^{-1}$ (`main.tex:148, 536`). -/
theorem tsum_paramWeight_eq_polynomial_inv (n : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree = n ∧
      ∀ β : ℂ, β ≠ 0 → (∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) →
        (∑' S : lengthClass n, S.1.paramWeight β) = P.eval β⁻¹ := by
  let P : Polynomial ℂ := Ring.choose (Polynomial.X + (n : Polynomial ℂ) - 1) n
  refine ⟨P, ?_, ?_⟩
  · cases n with
    | zero => simp only [P, Ring.choose_zero_right, Polynomial.natDegree_one]
    | succ m =>
      have hfac := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (Polynomial.X : ℂ[X]) (m + 1)
      rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval] at hfac
      have hpoch : ∀ k : ℕ, (ascPochhammer ℂ[X] k).eval Polynomial.X =
          ∏ j ∈ Finset.range k, (Polynomial.X + (j : Polynomial ℂ)) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]
      have hP_smul : (Nat.factorial (m + 1) : ℂ) • P =
          ∏ j ∈ Finset.range (m + 1), (Polynomial.X + (j : Polynomial ℂ)) := by
        rw [Nat.cast_smul_eq_nsmul]; exact hfac.trans (hpoch (m + 1))
      have hne : (Nat.factorial (m + 1) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have hdeg : ∀ j ∈ Finset.range (m + 1), (Polynomial.X + (j : Polynomial ℂ)).natDegree = 1 :=
        fun j _ ↦ by rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_X_add_C (j : ℂ)
      rw [← Polynomial.natDegree_smul P hne, hP_smul, Polynomial.natDegree_prod_of_monic _ _
        fun j _ ↦ by rw [← Polynomial.C_eq_natCast]; exact Polynomial.monic_X_add_C (j : ℂ)]
      simp [Finset.sum_congr rfl hdeg]
  · intro β hβ0 hβ
    rw [tsum_paramWeight_lengthClass hβ0 hβ n]
    have hmap := Ring.map_choose (Polynomial.evalRingHom β⁻¹)
      (Polynomial.X + (n : Polynomial ℂ) - 1) n
    simpa [P, Polynomial.coe_evalRingHom] using hmap.symm

/-- **Removable singularities theorem** (`main.tex:144-146`, Theorem `thm:poles`): for every
$n \in \mathbb{N}$ and $k \ge 1$, the function $\beta \mapsto \sum_{S \in \mathcal{A}_n}
w_\beta(S)$ has a removable singularity at $\beta = -1/k$. -/
theorem isRemovableSingularityAt_tsum_paramWeight (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Complex.IsRemovableSingularityAt
      (fun β ↦ ∑' S : lengthClass n, S.1.paramWeight β) (-(k : ℂ)⁻¹) := by
  obtain ⟨P, _, hP⟩ := tsum_paramWeight_eq_polynomial_inv n
  let p : ℂ := -(k : ℂ)⁻¹
  have hp0 : p ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  let g : ℂ → ℂ := fun β ↦ P.eval β⁻¹
  have hg_an : AnalyticAt ℂ g p := by
    have hsum : AnalyticAt ℂ
        (∑ i ∈ Finset.range (P.natDegree + 1), fun β : ℂ ↦ P.coeff i * (β⁻¹) ^ i) p :=
      Finset.analyticAt_sum _ fun i _ ↦ analyticAt_const.mul ((analyticAt_id.inv hp0).pow i)
    have heq : g = ∑ i ∈ Finset.range (P.natDegree + 1), fun β : ℂ ↦ P.coeff i * (β⁻¹) ^ i := by
      ext β; simp [g, Polynomial.eval_eq_sum_range]
    rwa [heq]
  let r : ℝ := min (‖p‖ / 2) ((k : ℝ) * ((k : ℝ) + 1))⁻¹
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ β in 𝓝[≠] p, (∑' S : lengthClass n, S.1.paramWeight β) = g β := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hr), self_mem_nhdsWithin]
      with β hβ hne
    have hdist : dist β p < r := Metric.mem_ball.mp hβ
    have hβ0 : β ≠ 0 := fun hz ↦ by
      have h1 : ‖p‖ < ‖p‖ / 2 := by
        simpa [hz, dist_zero_left] using lt_of_lt_of_le hdist (min_le_left _ _)
      linarith [norm_nonneg p]
    have hβi : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0 := fun i hi heq ↦ by
      have hβ_eq : β = -(i : ℂ)⁻¹ := eq_neg_inv_of_mul_add_one_eq_zero hi heq
      have hik : i ≠ k := fun h ↦ hne (Set.mem_singleton_iff.mpr (by rw [hβ_eq, h]))
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
      have hdist_eq : dist (-(i : ℂ)⁻¹) p = |(i : ℝ)⁻¹ - (k : ℝ)⁻¹| := by
        dsimp only [p]
        rw [Complex.dist_eq, show -(i : ℂ)⁻¹ - -(k : ℂ)⁻¹ = (((k : ℝ)⁻¹ - (i : ℝ)⁻¹ : ℝ) : ℂ)
          by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have hgap : ((k : ℝ) * ((k : ℝ) + 1))⁻¹ ≤ |(i : ℝ)⁻¹ - (k : ℝ)⁻¹| := by
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · have hik_le : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt.le
          have hsub1 : (1 : ℝ) ≤ (k : ℝ) - (i : ℝ) := by
            rw [← Nat.cast_sub hlt.le]; exact_mod_cast (by omega : 1 ≤ k - i)
          have hden : (i : ℝ) * (k : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
          have hdiv : ((k : ℝ) * ((k : ℝ) + 1))⁻¹ ≤ ((k : ℝ) - (i : ℝ)) / ((i : ℝ) * (k : ℝ)) :=
            (inv_anti₀ (by positivity) hden).trans
              (by rw [← one_div]; exact div_le_div_of_nonneg_right hsub1 (by positivity))
          rw [show ((k : ℝ) - (i : ℝ)) / ((i : ℝ) * (k : ℝ)) = (i : ℝ)⁻¹ - (k : ℝ)⁻¹ by
            field_simp [hi_pos.ne', hk_pos.ne']] at hdiv
          exact hdiv.trans (le_abs_self _)
        · have hinv := inv_anti₀ (by positivity) (by exact_mod_cast hgt : (k : ℝ) + 1 ≤ i)
          have hdiff : (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ = ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
            field_simp [hk_pos.ne']; ring
          have hneg : (k : ℝ)⁻¹ - (i : ℝ)⁻¹ ≤ |(i : ℝ)⁻¹ - (k : ℝ)⁻¹| :=
            (neg_sub (i : ℝ)⁻¹ (k : ℝ)⁻¹).symm ▸ neg_le_abs _
          linarith
      rw [← hdist_eq, ← hβ_eq] at hgap
      linarith [lt_of_lt_of_le hdist (min_le_right _ _)]
    exact hP β hβ0 hβi
  exact Complex.isRemovableSingularityAt_iff.mpr ⟨g, hg_an, hev⟩

end RemovableSingularities

end Papers.arxiv_2108_07770
