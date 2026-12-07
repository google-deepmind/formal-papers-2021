module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Rafael M. Antalan, Jerwin G. De Leon,
   Regine P. Dominguez, "On $k$-dprime Divisor Function Graph", arXiv:2111.02183,
   https://arxiv.org/abs/2111.02183. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import Papers.arxiv_2111_02183.Basic

import Mathlib.Data.Nat.Choose.Sum

/-!
# $k$-dprime Divisor Function Graphs: Edge Count, Distances, Diameter, and Transmissions

This module formalizes (under standard Lean axioms) the edge-count recurrence, exact graph size,
connectedness, shortest-path distances, diameter classification, and vertex transmissions of the
$k$-dprime divisor function graph $G_{D(n)}$ (denoted $\Gamma_k$), following compiled
`CLSUResearch.tex` (`arXiv:2111.02183v2`) Section 2 (lines 280–368).

## Main declarations

- `Papers.arxiv_2111_02183.card_edgeFinset_divisorFunctionGraph_mul_prime`,
  `Papers.arxiv_2111_02183.card_edgeFinset_divisorFunctionGraph_succ`,
  `Papers.arxiv_2111_02183.card_edgeFinset_divisorFunctionGraph_sorted_list`: the recursive
  edge-count formula $|E(\Gamma_{k+1})| = |E(\Gamma_k)| + \sum_{v \in V(\Gamma_k)} (\deg v + 1)$.
- `Papers.arxiv_2111_02183.sum_degree_add_one_divisorFunctionGraph`,
  `Papers.arxiv_2111_02183.sum_degree_add_one_divisorFunctionGraph_eq`: binomial evaluation
  $\sum_{v \in V(\Gamma_k)} (\deg v + 1) = 2 \cdot 3^k - 2^k$.
- `Papers.arxiv_2111_02183.card_edgeFinset_divisorFunctionGraph`: exact size
  $|E(\Gamma_k)| = 3^k - 2^k$, together with concrete evaluations for $k = 3, 4, 5$ and
  $n = 30, 210, 2310$.
- `Papers.arxiv_2111_02183.connected_divisorFunctionGraph`,
  `Papers.arxiv_2111_02183.edist_divisorFunctionGraph_eq`,
  `Papers.arxiv_2111_02183.dist_divisorFunctionGraph_eq`: connectedness of $G_{D(n)}$ for all
  $n \neq 0$ and exact distance characterization ($0$, $1$, or $2$ via $u \to 1 \to v$ and
  $u \to n \to v$).
- `Papers.arxiv_2111_02183.ediam_divisorFunctionGraph_zero`,
  `Papers.arxiv_2111_02183.diam_divisorFunctionGraph_zero`,
  `Papers.arxiv_2111_02183.ediam_divisorFunctionGraph_one`,
  `Papers.arxiv_2111_02183.diam_divisorFunctionGraph_one`,
  `Papers.arxiv_2111_02183.ediam_divisorFunctionGraph_of_two_le`,
  `Papers.arxiv_2111_02183.diam_divisorFunctionGraph_of_two_le`,
  `Papers.arxiv_2111_02183.diam_divisorFunctionGraph_eq`: complete diameter dichotomy
  (`0` for $k = 0$, `1` for $k = 1$, and `2` for $k \ge 2$).
- `Papers.arxiv_2111_02183.transmission_divisorFunctionGraph_eq`,
  `Papers.arxiv_2111_02183.transmission_divisorFunctionGraph_formula`: exact vertex
  transmissions
  $\mathrm{Tr}(u) = 2(2^k - 1) - \deg(u) = 2^{k+1} - 2^{\omega(u)} - 2^{k-\omega(u)}$.

## Source correspondence

Corresponds to compiled `CLSUResearch.tex` (`arXiv:2111.02183v2`), Section 2 (lines 280–368):
- Lemma (``, lines 282–288): `card_edgeFinset_divisorFunctionGraph_mul_prime`,
  `card_edgeFinset_divisorFunctionGraph_succ`,
  `card_edgeFinset_divisorFunctionGraph_sorted_list`.
- Theorem (``, lines 305–308): `sum_degree_add_one_divisorFunctionGraph`,
  `sum_degree_add_one_divisorFunctionGraph_eq`, `card_edgeFinset_divisorFunctionGraph`.
- Remark (lines 342–344): `card_edgeFinset_divisorFunctionGraph_three`,
  `card_edgeFinset_divisorFunctionGraph_four`, `card_edgeFinset_divisorFunctionGraph_five`,
  `card_edgeFinset_divisorFunctionGraph_thirty`, `card_edgeFinset_divisorFunctionGraph_210`,
  `card_edgeFinset_divisorFunctionGraph_2310`.
- Lemma (``, lines 348–359): `connected_divisorFunctionGraph`,
  `IsKDPrime.connected`, `edist_divisorFunctionGraph_eq`, `dist_divisorFunctionGraph_eq`,
  `edist_divisorFunctionGraph_eq_of_isKDPrime`, `dist_divisorFunctionGraph_eq_of_isKDPrime`,
  `ediam_divisorFunctionGraph_le_two`, `diam_divisorFunctionGraph_le_two`.
- Corollary (lines 365–367): `ediam_divisorFunctionGraph_zero`,
  `diam_divisorFunctionGraph_zero`, `ediam_divisorFunctionGraph_one`,
  `diam_divisorFunctionGraph_one`, `ediam_divisorFunctionGraph_of_two_le`,
  `diam_divisorFunctionGraph_of_two_le`, `diam_divisorFunctionGraph_eq`.

## Formalization Notes

- **Diameter Corollary (`CLSUResearch.tex` lines 365–367)**: The source corollary states
  $\mathrm{diam}(\Gamma_k) = 2$ without a lower bound on $k$. For $k = 0$ ($n = 1$), $\Gamma_0$
  has a single vertex so $\mathrm{diam}(\Gamma_0) = 0$; for $k = 1$ ($n = p$ prime), $\Gamma_1$
  is $K_2$ so $\mathrm{diam}(\Gamma_1) = 1$; and $\mathrm{diam}(\Gamma_k) = 2$ holds precisely
  for $k \ge 2$. Here all three cases are formalized separately and combined in
  `diam_divisorFunctionGraph_eq`.
-/

public section

namespace Papers.arxiv_2111_02183

open Finset
open scoped ArithmeticFunction.omega Finset

/-! ### 1. Edge Recurrence via Prime Extension -/

section EdgeRecurrence

private def doubleDivisorGraph (n : ℕ) : SimpleGraph (↥n.divisors ⊕ ↥n.divisors) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => (divisorFunctionGraph n).Adj u v
    | .inl u, .inr v => u.1 ∣ v.1
    | .inr u, .inl v => v.1 ∣ u.1
    | .inr u, .inr v => (divisorFunctionGraph n).Adj u v
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp only at h
    · exact (divisorFunctionGraph n).loopless.irrefl _ h
    · exact (divisorFunctionGraph n).loopless.irrefl _ h⟩

private lemma doubleDivisorGraph_adj_inl_inl (n : ℕ) (u v : ↥n.divisors) :
    (doubleDivisorGraph n).Adj (.inl u) (.inl v) ↔ (divisorFunctionGraph n).Adj u v :=
  Iff.rfl

private lemma doubleDivisorGraph_adj_inl_inr (n : ℕ) (u v : ↥n.divisors) :
    (doubleDivisorGraph n).Adj (.inl u) (.inr v) ↔ u.1 ∣ v.1 :=
  Iff.rfl

private lemma doubleDivisorGraph_adj_inr_inl (n : ℕ) (u v : ↥n.divisors) :
    (doubleDivisorGraph n).Adj (.inr u) (.inl v) ↔ v.1 ∣ u.1 :=
  Iff.rfl

private lemma doubleDivisorGraph_adj_inr_inr (n : ℕ) (u v : ↥n.divisors) :
    (doubleDivisorGraph n).Adj (.inr u) (.inr v) ↔ (divisorFunctionGraph n).Adj u v :=
  Iff.rfl

private instance instDecidableRelDoubleDivisorGraphAdj (n : ℕ) :
    DecidableRel (doubleDivisorGraph n).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable ((divisorFunctionGraph n).Adj u v))
  | .inl u, .inr v => inferInstanceAs (Decidable (u.1 ∣ v.1))
  | .inr u, .inl v => inferInstanceAs (Decidable (v.1 ∣ u.1))
  | .inr u, .inr v => inferInstanceAs (Decidable ((divisorFunctionGraph n).Adj u v))

private def doubleDivisorGraphIsoMulPrime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hndvd : ¬ p ∣ n) :
    doubleDivisorGraph n ≃g divisorFunctionGraph (n * p) where
  toFun x :=
    match x with
    | .inl u => ⟨u.1, Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors u.2) p, mul_ne_zero hn hp.ne_zero⟩⟩
    | .inr u => ⟨u.1 * p, Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors u.2) p, mul_ne_zero hn hp.ne_zero⟩⟩
  invFun y :=
    if hy : p ∣ y.1 then
      .inr ⟨y.1 / p, Nat.mem_divisors.mpr
        ⟨(Nat.mul_dvd_mul_iff_right hp.pos).mp <|
          (Nat.div_mul_cancel hy).symm ▸ Nat.dvd_of_mem_divisors y.2, hn⟩⟩
    else
      .inl ⟨y.1, Nat.mem_divisors.mpr
        ⟨((hp.coprime_iff_not_dvd.mpr hy).symm).dvd_of_dvd_mul_right
          (Nat.dvd_of_mem_divisors y.2), hn⟩⟩
  left_inv x := by
    cases x with
    | inl u =>
      have hu_ndvd : ¬ p ∣ u.1 := fun hpu ↦ hndvd (hpu.trans (Nat.dvd_of_mem_divisors u.2))
      simp [hu_ndvd]
    | inr u =>
      have hp_dvd : p ∣ u.1 * p := dvd_mul_left p u.1
      simp [hp_dvd, Nat.mul_div_cancel _ hp.pos]
  right_inv y := by
    by_cases hy : p ∣ y.1
    · simp [hy, Nat.div_mul_cancel hy]
    · simp [hy]
  map_rel_iff' {x y} := by
    have hndvd_mem : ∀ u : ↥n.divisors, ¬ p ∣ u.1 := fun u hpu ↦
      hndvd (hpu.trans (Nat.dvd_of_mem_divisors u.2))
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        simp only [Equiv.coe_fn_mk, divisorFunctionGraph_adj, doubleDivisorGraph_adj_inl_inl,
          ne_eq, Subtype.mk.injEq, Subtype.coe_inj]
      | inr v =>
        have hne : u.1 ≠ v.1 * p := fun heq ↦ hndvd_mem u ⟨v.1, by rw [heq, mul_comm]⟩
        have hnot : ¬ v.1 * p ∣ u.1 := fun hd ↦ hndvd_mem u ((dvd_mul_left p v.1).trans hd)
        have hcop : u.1.Coprime p := (hp.coprime_iff_not_dvd.mpr (hndvd_mem u)).symm
        simp only [Equiv.coe_fn_mk, divisorFunctionGraph_adj, doubleDivisorGraph_adj_inl_inr,
          ne_eq, Subtype.mk.injEq, hne, not_false_eq_true, hnot, or_false, true_and]
        exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h p⟩
    | inr u =>
      cases y with
      | inl v =>
        have hne : u.1 * p ≠ v.1 := fun heq ↦ hndvd_mem v ⟨u.1, by rw [← heq, mul_comm]⟩
        have hnot : ¬ u.1 * p ∣ v.1 := fun hd ↦ hndvd_mem v ((dvd_mul_left p u.1).trans hd)
        have hcop : v.1.Coprime p := (hp.coprime_iff_not_dvd.mpr (hndvd_mem v)).symm
        simp only [Equiv.coe_fn_mk, divisorFunctionGraph_adj, doubleDivisorGraph_adj_inr_inl,
          ne_eq, Subtype.mk.injEq, hne, not_false_eq_true, hnot, false_or, true_and]
        exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h p⟩
      | inr v =>
        simp only [Equiv.coe_fn_mk, divisorFunctionGraph_adj, doubleDivisorGraph_adj_inr_inr,
          ne_eq, Subtype.mk.injEq, Nat.mul_left_inj hp.ne_zero,
          Nat.mul_dvd_mul_iff_right hp.pos, Subtype.coe_inj]

private lemma degree_doubleDivisorGraph_inl (n : ℕ) (u : ↥n.divisors) :
    (doubleDivisorGraph n).degree (.inl u) =
      (divisorFunctionGraph n).degree u + #{v : ↥n.divisors | u.1 ∣ v.1} := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp only [← Fintype.card_coe]
  let e : {y : ↥n.divisors ⊕ ↥n.divisors //
        y ∈ Finset.univ.filter fun z ↦ (doubleDivisorGraph n).Adj (.inl u) z} ≃
      {v : ↥n.divisors // v ∈ Finset.univ.filter fun w ↦ (divisorFunctionGraph n).Adj u w} ⊕
      {v : ↥n.divisors // v ∈ Finset.univ.filter fun w : ↥n.divisors ↦ u.1 ∣ w.1} :=
    { toFun := fun ⟨y, hy⟩ ↦
        match y with
        | .inl v => .inl ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (doubleDivisorGraph_adj_inl_inl n u v).mp (Finset.mem_filter.mp hy).2⟩⟩
        | .inr v => .inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (doubleDivisorGraph_adj_inl_inr n u v).mp (Finset.mem_filter.mp hy).2⟩⟩
      invFun := fun
        | .inl v => ⟨.inl v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (doubleDivisorGraph_adj_inl_inl n u v.1).mpr (Finset.mem_filter.mp v.2).2⟩⟩
        | .inr v => ⟨.inr v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (doubleDivisorGraph_adj_inl_inr n u v.1).mpr (Finset.mem_filter.mp v.2).2⟩⟩
      left_inv := fun ⟨y, _⟩ ↦ by cases y <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]

private lemma degree_doubleDivisorGraph_inr (n : ℕ) (u : ↥n.divisors) :
    (doubleDivisorGraph n).degree (.inr u) =
      #{v : ↥n.divisors | v.1 ∣ u.1} + (divisorFunctionGraph n).degree u := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp only [← Fintype.card_coe]
  let e : {y : ↥n.divisors ⊕ ↥n.divisors //
        y ∈ Finset.univ.filter fun z ↦ (doubleDivisorGraph n).Adj (.inr u) z} ≃
      {v : ↥n.divisors // v ∈ Finset.univ.filter fun w : ↥n.divisors ↦ w.1 ∣ u.1} ⊕
      {v : ↥n.divisors // v ∈ Finset.univ.filter fun w ↦ (divisorFunctionGraph n).Adj u w} :=
    { toFun := fun ⟨y, hy⟩ ↦
        match y with
        | .inl v => .inl ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (doubleDivisorGraph_adj_inr_inl n u v).mp (Finset.mem_filter.mp hy).2⟩⟩
        | .inr v => .inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (doubleDivisorGraph_adj_inr_inr n u v).mp (Finset.mem_filter.mp hy).2⟩⟩
      invFun := fun
        | .inl v => ⟨.inl v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (doubleDivisorGraph_adj_inr_inl n u v.1).mpr (Finset.mem_filter.mp v.2).2⟩⟩
        | .inr v => ⟨.inr v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (doubleDivisorGraph_adj_inr_inr n u v.1).mpr (Finset.mem_filter.mp v.2).2⟩⟩
      left_inv := fun ⟨y, _⟩ ↦ by cases y <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]

private lemma card_dvd_add_card_dvd_by_eq_degree_add_two (n : ℕ) (u : ↥n.divisors) :
    #{v : ↥n.divisors | v.1 ∣ u.1} + #{v : ↥n.divisors | u.1 ∣ v.1} =
      (divisorFunctionGraph n).degree u + 2 := by
  classical
  let A : Finset ↥n.divisors := Finset.univ.filter fun v : ↥n.divisors ↦ v.1 ∣ u.1
  let B : Finset ↥n.divisors := Finset.univ.filter fun v : ↥n.divisors ↦ u.1 ∣ v.1
  have hAB : A ∩ B = {u} := by
    ext v
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨hvu, huv⟩ ↦ Subtype.ext (Nat.dvd_antisymm hvu huv),
      fun hv ↦ hv ▸ ⟨dvd_rfl, dvd_rfl⟩⟩
  have hnbr : (divisorFunctionGraph n).neighborFinset u = (A ∪ B).erase u := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, divisorFunctionGraph_adj, Finset.mem_erase,
      Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ne_comm, or_comm]
  have huAB : u ∈ A ∪ B :=
    Finset.mem_union_left B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_rfl⟩)
  have hcard : #(A ∪ B) = (divisorFunctionGraph n).degree u + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem huAB]
    have hpos : 0 < #(A ∪ B) := Finset.card_pos.mpr ⟨u, huAB⟩
    omega
  have hunion := Finset.card_union_add_card_inter A B
  rw [hAB, Finset.card_singleton, hcard] at hunion
  exact hunion.symm

private lemma card_edgeFinset_divisorFunctionGraph_mul_prime_of_ne_zero {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hndvd : ¬ p ∣ n) :
    #(divisorFunctionGraph (n * p)).edgeFinset =
      #(divisorFunctionGraph n).edgeFinset +
        ∑ v : ↥n.divisors, ((divisorFunctionGraph n).degree v + 1) := by
  classical
  have hiso : doubleDivisorGraph n ≃g divisorFunctionGraph (n * p) :=
    doubleDivisorGraphIsoMulPrime hn hp hndvd
  rw [← SimpleGraph.Iso.card_edgeFinset_eq hiso]
  have hdouble := (doubleDivisorGraph n).sum_degrees_eq_twice_card_edges
  have hbase := (divisorFunctionGraph n).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hdouble
  simp_rw [degree_doubleDivisorGraph_inl, degree_doubleDivisorGraph_inr,
    Finset.sum_add_distrib] at hdouble
  have hcomb :
      (∑ u : ↥n.divisors, #{v : ↥n.divisors | u.1 ∣ v.1}) +
        ∑ u : ↥n.divisors, #{v : ↥n.divisors | v.1 ∣ u.1} =
      ∑ u : ↥n.divisors, ((divisorFunctionGraph n).degree u + 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [add_comm]
    exact card_dvd_add_card_dvd_by_eq_degree_add_two n u
  have hcomb' :
      (∑ u : ↥n.divisors, #{v : ↥n.divisors | u.1 ∣ v.1}) +
        ∑ u : ↥n.divisors, #{v : ↥n.divisors | v.1 ∣ u.1} =
      2 * #(divisorFunctionGraph n).edgeFinset + 2 * Fintype.card ↥n.divisors := by
    rw [hcomb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hbase]
    ring
  have hdouble' :
      2 * #(divisorFunctionGraph n).edgeFinset +
        ((∑ u : ↥n.divisors, #{v : ↥n.divisors | u.1 ∣ v.1}) +
          ∑ u : ↥n.divisors, #{v : ↥n.divisors | v.1 ∣ u.1}) +
        2 * #(divisorFunctionGraph n).edgeFinset =
      2 * #(doubleDivisorGraph n).edgeFinset := by
    rw [hbase] at hdouble
    omega
  rw [hcomb'] at hdouble'
  have hrhs : ∑ v : ↥n.divisors, ((divisorFunctionGraph n).degree v + 1) =
      2 * #(divisorFunctionGraph n).edgeFinset + Fintype.card ↥n.divisors := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hbase]
  omega

/-- **Edge recurrence under prime extension**: extending a $k$-dprime integer $n$ by a fresh
prime $p \nmid n$ adds $\sum_{v \in V(G_{D(n)})} (\deg(v) + 1)$ edges. -/
theorem card_edgeFinset_divisorFunctionGraph_mul_prime {k n p : ℕ} (h : IsKDPrime k n)
    (hp : p.Prime) (hndvd : ¬ p ∣ n) :
    #(divisorFunctionGraph (n * p)).edgeFinset =
      #(divisorFunctionGraph n).edgeFinset +
        ∑ v : ↥n.divisors, ((divisorFunctionGraph n).degree v + 1) :=
  card_edgeFinset_divisorFunctionGraph_mul_prime_of_ne_zero h.ne_zero hp hndvd

private lemma exists_factor_of_isKDPrime_succ {k m : ℕ} (hm : IsKDPrime (k + 1) m) :
    ∃ n p : ℕ, IsKDPrime k n ∧ p.Prime ∧ ¬ p ∣ n ∧ m = n * p := by
  have hpos : 0 < m.primeFactors.card := by rw [hm.card_primeFactors_eq]; omega
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hpos
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  let n := m / p
  have hmul : m = n * p := (Nat.div_mul_cancel hpm).symm
  have hn_ne : n ≠ 0 := by
    intro h0
    apply hm.ne_zero
    rw [hmul, h0, zero_mul]
  have hndvd : ¬ p ∣ n := by
    intro hpn
    have hp2 : p * p ∣ m := by
      rw [hmul]
      exact mul_dvd_mul_right hpn p
    exact hp.ne_one (Nat.isUnit_iff.mp (hm.squarefree p hp2))
  have hn_sq : Squarefree n := hm.squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hpm)
  have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have homega : ω n = k := by
    have hωm := hm.cardDistinctFactors_eq
    rw [hmul, ArithmeticFunction.cardDistinctFactors_mul hcop,
      ArithmeticFunction.cardDistinctFactors_apply_prime hp] at hωm
    omega
  exact ⟨n, p, (isKDPrime_iff k n).mpr ⟨hn_ne, hn_sq, homega⟩, hp, hndvd, hmul⟩

/-- **Edge recurrence for $(k + 1)$-dprime graphs**: for any $k$-dprime $n$ and $(k + 1)$-dprime
$m$, $|E(G_{D(m)})| = |E(G_{D(n)})| + \sum_{v \in V(G_{D(n)})} (\deg(v) + 1)$. -/
theorem card_edgeFinset_divisorFunctionGraph_succ {k n m : ℕ} (h : IsKDPrime k n)
    (hm : IsKDPrime (k + 1) m) :
    #(divisorFunctionGraph m).edgeFinset =
      #(divisorFunctionGraph n).edgeFinset +
        ∑ v : ↥n.divisors, ((divisorFunctionGraph n).degree v + 1) := by
  obtain ⟨n', p, hn', hp, hndvd, rfl⟩ := exists_factor_of_isKDPrime_succ hm
  rw [card_edgeFinset_divisorFunctionGraph_mul_prime hn' hp hndvd]
  let e : divisorFunctionGraph n' ≃g divisorFunctionGraph n :=
    divisorFunctionGraphIsoOfIsKDPrime hn' h
  rw [SimpleGraph.Iso.card_edgeFinset_eq e]
  congr 1
  exact Fintype.sum_equiv e.toEquiv
    (fun v ↦ (divisorFunctionGraph n').degree v + 1)
    (fun w ↦ (divisorFunctionGraph n).degree w + 1)
    fun v ↦ congrArg (· + 1) (e.degree_eq v).symm

/-- List-sum form of the $(k + 1)$-dprime edge recurrence, summing $\deg(v_i) + 1$ over any
duplicate-free enumeration $L$ of $V(G_{D(n)})$ (for instance, ordered increasingly by $\omega$). -/
theorem card_edgeFinset_divisorFunctionGraph_sorted_list {k n m : ℕ} (h : IsKDPrime k n)
    (hm : IsKDPrime (k + 1) m) (L : List ↥n.divisors) (hnodup : L.Nodup)
    (huniv : L.toFinset = Finset.univ) :
    #(divisorFunctionGraph m).edgeFinset =
      #(divisorFunctionGraph n).edgeFinset +
        (L.map fun v ↦ (divisorFunctionGraph n).degree v + 1).sum := by
  rw [card_edgeFinset_divisorFunctionGraph_succ h hm]
  congr 1
  rw [← List.sum_toFinset _ hnodup, huniv]

end EdgeRecurrence

/-! ### 2. Binomial Degree Sum and Exact Edge Count of $\Gamma_k$ -/

section ExactEdgeCount

private lemma cardDistinctFactors_le_of_isKDPrime {k n : ℕ} (h : IsKDPrime k n)
    (v : ↥n.divisors) : ω v.1 ≤ k := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← h.card_primeFactors_eq]
  exact Finset.card_le_card (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors v.2) h.ne_zero)

/-- Binomial decomposition of $\sum_{v \in V(\Gamma_k)} (\deg(v) + 1)$ by $\omega(v)$. -/
theorem sum_degree_add_one_divisorFunctionGraph {k n : ℕ} (h : IsKDPrime k n) :
    ∑ v : ↥n.divisors, ((divisorFunctionGraph n).degree v + 1) =
      ∑ j ∈ Finset.range (k + 1), k.choose j * (2 ^ j + 2 ^ (k - j) - 1) := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset ↥n.divisors),
      ω v.1 ∈ Finset.range (k + 1) := fun v _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (cardDistinctFactors_le_of_isKDPrime h v))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ v ∈ (Finset.univ : Finset ↥n.divisors).filter (fun v ↦ ω v.1 = j),
      (divisorFunctionGraph n).degree v + 1 = 2 ^ j + 2 ^ (k - j) - 1 := by
    intro v hv
    have hj : ω v.1 = j := (Finset.mem_filter.mp hv).2
    rw [degree_divisorFunctionGraph_eq h v, hj]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (k - j) := Nat.one_le_two_pow
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    card_divisors_cardDistinctFactors_eq_choose h j]

/-- Closed-form evaluation $\sum_{v \in V(\Gamma_k)} (\deg(v) + 1) = 2 \cdot 3^k - 2^k$. -/
theorem sum_degree_add_one_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) :
    ∑ v : ↥n.divisors, ((divisorFunctionGraph n).degree v + 1) = 2 * 3 ^ k - 2 ^ k := by
  rw [sum_degree_add_one_divisorFunctionGraph h]
  have hpow1 : ∑ j ∈ Finset.range (k + 1), k.choose j * 2 ^ j = 3 ^ k := by
    have hp := add_pow 2 1 k
    simpa [one_pow, mul_one, mul_comm] using hp.symm
  have hpow2 : ∑ j ∈ Finset.range (k + 1), k.choose j * 2 ^ (k - j) = 3 ^ k := by
    have hp := add_pow 1 2 k
    simpa [one_pow, one_mul, mul_comm] using hp.symm
  have hchoose : ∑ j ∈ Finset.range (k + 1), k.choose j = 2 ^ k := Nat.sum_range_choose k
  have hadd :
      (∑ j ∈ Finset.range (k + 1), k.choose j * (2 ^ j + 2 ^ (k - j) - 1)) +
        ∑ j ∈ Finset.range (k + 1), k.choose j =
      ∑ j ∈ Finset.range (k + 1), (k.choose j * 2 ^ j + k.choose j * 2 ^ (k - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (k - j) := Nat.one_le_two_pow
    have hsum_ge : 1 ≤ 2 ^ j + 2 ^ (k - j) := by omega
    calc k.choose j * (2 ^ j + 2 ^ (k - j) - 1) + k.choose j
        = k.choose j * ((2 ^ j + 2 ^ (k - j) - 1) + 1) := by rw [mul_add, mul_one]
      _ = k.choose j * (2 ^ j + 2 ^ (k - j)) := by rw [Nat.sub_add_cancel hsum_ge]
      _ = k.choose j * 2 ^ j + k.choose j * 2 ^ (k - j) := by rw [mul_add]
  rw [Finset.sum_add_distrib, hpow1, hpow2, hchoose] at hadd
  omega

/-- Simplified edge-count recurrence $|E(\Gamma_{k+1})| = |E(\Gamma_k)| + 2 \cdot 3^k - 2^k$. -/
theorem card_edgeFinset_divisorFunctionGraph_recurrence {k n m : ℕ} (h : IsKDPrime k n)
    (hm : IsKDPrime (k + 1) m) :
    #(divisorFunctionGraph m).edgeFinset =
      #(divisorFunctionGraph n).edgeFinset + 2 * 3 ^ k - 2 ^ k := by
  rw [card_edgeFinset_divisorFunctionGraph_succ h hm,
    sum_degree_add_one_divisorFunctionGraph_eq h]
  have hpow : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  omega

/-- **Size of $\Gamma_k$**: every $k$-dprime divisor function graph $G_{D(n)}$ has $3^k - 2^k$
edges. -/
theorem card_edgeFinset_divisorFunctionGraph :
    ∀ {k n : ℕ}, IsKDPrime k n → #(divisorFunctionGraph n).edgeFinset = 3 ^ k - 2 ^ k
  | 0, n, h => by
    have hcard : Fintype.card ↥n.divisors = 1 := by
      simpa using card_divisors_of_isKDPrime h
    have : Subsingleton ↥n.divisors := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    have hemp : (divisorFunctionGraph n).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v => simp [Subsingleton.elim u v]
    simp [hemp]
  | k + 1, m, hm => by
    obtain ⟨n, _, hn, -, -, -⟩ := exists_factor_of_isKDPrime_succ hm
    rw [card_edgeFinset_divisorFunctionGraph_recurrence hn hm,
      card_edgeFinset_divisorFunctionGraph hn]
    have hpow : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h3, h2]
    omega

/-- Any $3$-dprime divisor function graph has $19$ edges. -/
theorem card_edgeFinset_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    #(divisorFunctionGraph n).edgeFinset = 19 := by
  rw [card_edgeFinset_divisorFunctionGraph h]
  decide

/-- Any $4$-dprime divisor function graph has $65$ edges. -/
theorem card_edgeFinset_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    #(divisorFunctionGraph n).edgeFinset = 65 := by
  rw [card_edgeFinset_divisorFunctionGraph h]
  decide

/-- Any $5$-dprime divisor function graph has $211$ edges. -/
theorem card_edgeFinset_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    #(divisorFunctionGraph n).edgeFinset = 211 := by
  rw [card_edgeFinset_divisorFunctionGraph h]
  decide

/-- Concrete $3$-dprime edge count: $G_{D(30)}$ has $19$ edges. -/
theorem card_edgeFinset_divisorFunctionGraph_thirty :
    #(divisorFunctionGraph 30).edgeFinset = 19 :=
  card_edgeFinset_divisorFunctionGraph_three isKDPrime_three_thirty

/-- Concrete $4$-dprime edge count: $G_{D(210)}$ has $65$ edges. -/
theorem card_edgeFinset_divisorFunctionGraph_210 :
    #(divisorFunctionGraph 210).edgeFinset = 65 :=
  card_edgeFinset_divisorFunctionGraph_four isKDPrime_four_210

/-- Concrete $5$-dprime edge count: $G_{D(2310)}$ has $211$ edges. -/
theorem card_edgeFinset_divisorFunctionGraph_2310 :
    #(divisorFunctionGraph 2310).edgeFinset = 211 :=
  card_edgeFinset_divisorFunctionGraph_five isKDPrime_five_2310

end ExactEdgeCount

/-! ### 3. Connectedness, Shortest-Path Distances, and Diameter Dichotomy -/

section DistancesAndDiameter

/-- For any $n \neq 0$, the divisor $1$ is universal in $G_{D(n)}$. -/
theorem isUniversal_one_divisorFunctionGraph {n : ℕ} (hn : n ≠ 0) :
    (divisorFunctionGraph n).IsUniversal ⟨1, Nat.one_mem_divisors.mpr hn⟩ := by
  intro v hne
  rw [divisorFunctionGraph_adj]
  exact ⟨hne, Or.inl (one_dvd v.1)⟩

/-- For any $n \neq 0$, the divisor $n$ is universal in $G_{D(n)}$. -/
theorem isUniversal_self_divisorFunctionGraph {n : ℕ} (hn : n ≠ 0) :
    (divisorFunctionGraph n).IsUniversal ⟨n, Nat.mem_divisors_self n hn⟩ := by
  intro v hne
  rw [divisorFunctionGraph_adj]
  exact ⟨hne, Or.inr (Nat.dvd_of_mem_divisors v.2)⟩

/-- For any $n \neq 0$, the divisor function graph $G_{D(n)}$ is connected (since $1$ and $n$ are
universal vertices). -/
theorem connected_divisorFunctionGraph {n : ℕ} (hn : n ≠ 0) :
    (divisorFunctionGraph n).Connected :=
  SimpleGraph.Connected.of_isUniversal (isUniversal_one_divisorFunctionGraph hn)

/-- Every $k$-dprime divisor function graph $G_{D(n)}$ is connected. -/
theorem IsKDPrime.connected {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).Connected :=
  connected_divisorFunctionGraph h.ne_zero

/-- Extended shortest-path distance in $G_{D(n)}$ ($n \neq 0$): $0$ if $u = v$, $1$ if $u \sim v$,
and $2$ otherwise (via $u \to 1 \to v$ and $u \to n \to v$). -/
theorem edist_divisorFunctionGraph_eq {n : ℕ} (hn : n ≠ 0) (u v : ↥n.divisors) :
    (divisorFunctionGraph n).edist u v =
      if u = v then 0 else if (divisorFunctionGraph n).Adj u v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : (divisorFunctionGraph n).Adj u v
    · simp only [huv, ↓reduceIte, hadj, SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
    · simp only [huv, ↓reduceIte, hadj]
      refine SimpleGraph.edist_eq_two_iff.mpr ⟨huv, hadj, ?_⟩
      let oneV : ↥n.divisors := ⟨1, Nat.one_mem_divisors.mpr hn⟩
      have hu1 : u ≠ oneV := fun h1 ↦ by
        have h1' : u = ⟨1, Nat.one_mem_divisors.mpr hn⟩ := h1
        subst h1'
        exact hadj (isUniversal_one_divisorFunctionGraph hn huv)
      have hv1 : v ≠ oneV := fun h1 ↦ by
        have hne : v ≠ u := Ne.symm huv
        have h1' : v = ⟨1, Nat.one_mem_divisors.mpr hn⟩ := h1
        subst h1'
        exact hadj (isUniversal_one_divisorFunctionGraph hn hne).symm
      refine ⟨oneV, ((divisorFunctionGraph n).mem_commonNeighbors).mpr ⟨?_, ?_⟩⟩
      · exact (isUniversal_one_divisorFunctionGraph hn (Ne.symm hu1)).symm
      · exact (isUniversal_one_divisorFunctionGraph hn (Ne.symm hv1)).symm

/-- Shortest-path distance in $G_{D(n)}$ ($n \neq 0$): $0$ if $u = v$, $1$ if $u \sim v$, and $2$
otherwise. -/
theorem dist_divisorFunctionGraph_eq {n : ℕ} (hn : n ≠ 0) (u v : ↥n.divisors) :
    (divisorFunctionGraph n).dist u v =
      if u = v then 0 else if (divisorFunctionGraph n).Adj u v then 1 else 2 := by
  rw [SimpleGraph.dist, edist_divisorFunctionGraph_eq hn u v]
  split_ifs <;> simp

/-- Extended shortest-path distance in a $k$-dprime divisor function graph $G_{D(n)}$. -/
theorem edist_divisorFunctionGraph_eq_of_isKDPrime {k n : ℕ} (h : IsKDPrime k n)
    (u v : ↥n.divisors) :
    (divisorFunctionGraph n).edist u v =
      if u = v then 0 else if (divisorFunctionGraph n).Adj u v then 1 else 2 :=
  edist_divisorFunctionGraph_eq h.ne_zero u v

/-- Shortest-path distance in a $k$-dprime divisor function graph $G_{D(n)}$. -/
theorem dist_divisorFunctionGraph_eq_of_isKDPrime {k n : ℕ} (h : IsKDPrime k n)
    (u v : ↥n.divisors) :
    (divisorFunctionGraph n).dist u v =
      if u = v then 0 else if (divisorFunctionGraph n).Adj u v then 1 else 2 :=
  dist_divisorFunctionGraph_eq h.ne_zero u v

/-- For any $n \neq 0$, the extended diameter of $G_{D(n)}$ is at most $2$. -/
theorem ediam_divisorFunctionGraph_le_two {n : ℕ} (hn : n ≠ 0) :
    (divisorFunctionGraph n).ediam ≤ 2 := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  rw [edist_divisorFunctionGraph_eq hn u v]
  split_ifs <;> decide

/-- For any $n \neq 0$, the diameter of $G_{D(n)}$ is at most $2$. -/
theorem diam_divisorFunctionGraph_le_two {n : ℕ} (hn : n ≠ 0) :
    (divisorFunctionGraph n).diam ≤ 2 := by
  rw [SimpleGraph.diam]
  exact ENat.toNat_le_of_le_natCast (ediam_divisorFunctionGraph_le_two hn)

/-- For $k = 0$ ($n = 1$), $G_{D(n)}$ has a single vertex and extended diameter $0$. -/
theorem ediam_divisorFunctionGraph_zero {n : ℕ} (h : IsKDPrime 0 n) :
    (divisorFunctionGraph n).ediam = 0 := by
  have hcard : Fintype.card ↥n.divisors = 1 := by simpa using card_divisors_of_isKDPrime h
  have : Subsingleton ↥n.divisors := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  exact SimpleGraph.ediam_eq_zero_of_subsingleton

/-- For $k = 0$ ($n = 1$), $G_{D(n)}$ has diameter $0$. -/
theorem diam_divisorFunctionGraph_zero {n : ℕ} (h : IsKDPrime 0 n) :
    (divisorFunctionGraph n).diam = 0 := by
  rw [SimpleGraph.diam, ediam_divisorFunctionGraph_zero h, ENat.toNat_zero]

/-- For $k = 1$ ($n$ prime), $G_{D(n)}$ is isomorphic to $K_2$ and has extended diameter $1$. -/
theorem ediam_divisorFunctionGraph_one {n : ℕ} (h : IsKDPrime 1 n) :
    (divisorFunctionGraph n).ediam = 1 := by
  have hcard : Fintype.card ↥n.divisors = 2 := by simpa using card_divisors_of_isKDPrime h
  have : Nontrivial ↥n.divisors := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, hp_mem⟩ := Finset.card_eq_one.mp h.card_primeFactors_eq
  have hp : p.Prime :=
    Nat.prime_of_mem_primeFactors (by rw [hp_mem]; exact Finset.mem_singleton_self p)
  have hnp : n = p := by
    rw [← h.prod_primeFactors, hp_mem, Finset.prod_singleton]
  have htop : divisorFunctionGraph n = ⊤ := by
    ext u v
    rw [SimpleGraph.top_adj, divisorFunctionGraph_adj]
    refine ⟨fun hadj ↦ hadj.1, fun hne ↦ ⟨hne, ?_⟩⟩
    have hu : u.1 = 1 ∨ u.1 = p := by
      have hum : u.1 ∈ p.divisors := hnp ▸ u.2
      rwa [hp.divisors, Finset.mem_insert, Finset.mem_singleton] at hum
    have hv : v.1 = 1 ∨ v.1 = p := by
      have hvm : v.1 ∈ p.divisors := hnp ▸ v.2
      rwa [hp.divisors, Finset.mem_insert, Finset.mem_singleton] at hvm
    rcases hu with hu1 | hup <;> rcases hv with hv1 | hvp
    · exact Or.inl (by rw [hu1, hv1])
    · exact Or.inl (by rw [hu1]; exact one_dvd _)
    · exact Or.inr (by rw [hv1]; exact one_dvd _)
    · exact Or.inl (by rw [hup, hvp])
  rw [htop]
  exact SimpleGraph.ediam_top

/-- For $k = 1$ ($n$ prime), $G_{D(n)}$ has diameter $1$. -/
theorem diam_divisorFunctionGraph_one {n : ℕ} (h : IsKDPrime 1 n) :
    (divisorFunctionGraph n).diam = 1 := by
  rw [SimpleGraph.diam, ediam_divisorFunctionGraph_one h, ENat.toNat_one]

/-- For $k \ge 2$, $G_{D(n)}$ has extended diameter $2$ (realized by any two distinct prime
divisors $p \neq q$ of $n$). -/
theorem ediam_divisorFunctionGraph_of_two_le {k n : ℕ} (hk : 2 ≤ k) (h : IsKDPrime k n) :
    (divisorFunctionGraph n).ediam = 2 := by
  refine le_antisymm (ediam_divisorFunctionGraph_le_two h.ne_zero) ?_
  have hlt : 1 < n.primeFactors.card := by rw [h.card_primeFactors_eq]; omega
  obtain ⟨p, hp_mem, q, hq_mem, hpq⟩ := Finset.one_lt_card.mp hlt
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  let pv : ↥n.divisors :=
    ⟨p, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp_mem, h.ne_zero⟩⟩
  let qv : ↥n.divisors :=
    ⟨q, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hq_mem, h.ne_zero⟩⟩
  have hne : pv ≠ qv := fun heq ↦ hpq (congrArg Subtype.val heq)
  have hnadj : ¬ (divisorFunctionGraph n).Adj pv qv := by
    rw [divisorFunctionGraph_adj]
    rintro ⟨_, hp_q | hq_p⟩
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_q)
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_p).symm
  have hed : (divisorFunctionGraph n).edist pv qv = 2 := by
    rw [edist_divisorFunctionGraph_eq h.ne_zero pv qv]
    simp only [hne, ↓reduceIte, hnadj]
  exact hed ▸ SimpleGraph.edist_le_ediam

/-- For $k \ge 2$, $G_{D(n)}$ has diameter $2$. -/
theorem diam_divisorFunctionGraph_of_two_le {k n : ℕ} (hk : 2 ≤ k) (h : IsKDPrime k n) :
    (divisorFunctionGraph n).diam = 2 := by
  rw [SimpleGraph.diam, ediam_divisorFunctionGraph_of_two_le hk h]
  rfl

/-- Exact extended diameter dichotomy for $k$-dprime divisor function graphs:
`0` if $k = 0$, `1` if $k = 1$, and `2` if $k \ge 2$. -/
theorem ediam_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).ediam = if k = 0 then 0 else if k = 1 then 1 else 2 := by
  split_ifs with h0 h1
  · subst h0; exact ediam_divisorFunctionGraph_zero h
  · subst h1; exact ediam_divisorFunctionGraph_one h
  · exact ediam_divisorFunctionGraph_of_two_le (by omega) h

/-- Complete diameter dichotomy for $k$-dprime divisor function graphs:
`0` if $k = 0$, `1` if $k = 1$, and `2` if $k \ge 2$. -/
theorem diam_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).diam = if k = 0 then 0 else if k = 1 then 1 else 2 := by
  split_ifs with h0 h1
  · subst h0; exact diam_divisorFunctionGraph_zero h
  · subst h1; exact diam_divisorFunctionGraph_one h
  · exact diam_divisorFunctionGraph_of_two_le (by omega) h

end DistancesAndDiameter

/-! ### 4. Vertex Transmissions in $\Gamma_k$ -/

section Transmissions

/-- Vertex transmission in $G_{D(n)}$ expressed in terms of vertex degree:
$\mathrm{Tr}(u) = 2(2^k - 1) - \deg(u)$. -/
theorem transmission_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) (u : ↥n.divisors) :
    (divisorFunctionGraph n).transmission u =
      2 * (2 ^ k - 1) - (divisorFunctionGraph n).degree u := by
  have hecc : (divisorFunctionGraph n).eccent u ≤ 2 :=
    SimpleGraph.eccent_le_ediam.trans (ediam_divisorFunctionGraph_le_two h.ne_zero)
  have htr := (h.connected.transmission_eq_two_mul_card_sub_two_sub_degree_iff u).mpr hecc
  rwa [card_divisors_of_isKDPrime h] at htr

/-- Closed-form vertex transmission in $G_{D(n)}$:
$\mathrm{Tr}(u) = 2^{k+1} - 2^{\omega(u)} - 2^{k - \omega(u)}$. -/
theorem transmission_divisorFunctionGraph_formula {k n : ℕ} (h : IsKDPrime k n)
    (u : ↥n.divisors) :
    (divisorFunctionGraph n).transmission u = 2 ^ (k + 1) - 2 ^ ω u.1 - 2 ^ (k - ω u.1) := by
  rw [transmission_divisorFunctionGraph_eq h u, degree_divisorFunctionGraph_eq h u]
  have hω_le : ω u.1 ≤ k := cardDistinctFactors_le_of_isKDPrime h u
  have h1 : 1 ≤ 2 ^ ω u.1 := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (k - ω u.1) := Nat.one_le_two_pow
  have hk1 : 2 ^ ω u.1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hω_le
  have hk2 : 2 ^ (k - ω u.1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.sub_le k _)
  have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [hpow]
  omega

end Transmissions

end Papers.arxiv_2111_02183
