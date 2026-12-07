module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "On the coalition number of trees", arXiv:2111.08945 (v3),
   https://arxiv.org/abs/2111.08945. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08945.Prelims

import Mathlib.Tactic.FinCases

/-!
# Exact Coalition Numbers of Paths and Cycles

Formalizes Theorem 2 of `arXiv:2111.08945v3` under standard Lean axioms,
giving the exact piecewise formulas for the coalition numbers of paths $P_n$ and cycles $C_n$:

1. **Paths (`coalitionNumber_pathGraph`)**: $C(P_n) = n$ for $n \le 4$, $C(P_5) = 4$,
   $C(P_n) = 5$ for $6 \le n \le 9$, and $C(P_n) = 6$ for $n \ge 10$.
2. **Cycles (`coalitionNumber_cycleGraph`)**: $C(C_n) = n$ for $3 \le n \le 6$, $C(C_7) = 5$, and
   $C(C_n) = 6$ for $n \ge 8$.

## Main declarations

- `coalitionNumber_pathGraph`: exact formula for `(pathGraph n).coalitionNumber`.
- `coalitionNumber_cycleGraph`: exact formula for `(cycleGraph n).coalitionNumber` for $n \ge 3$.

## Source correspondence

Corresponds to `coalition-31-October-2022-R2.tex`, Section 1.1:
- `\label{thm:path}` (a): `coalitionNumber_pathGraph`.
- `\label{thm:path}` (b): `coalitionNumber_cycleGraph`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for source discrepancies in
Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2111_08945

open SimpleGraph

/-! ### 1. Coloring Lower Bounds and Cycle / Path End Lemmas -/

section Helpers

private instance instDecidableRelPathGraph (k : ℕ) : DecidableRel (pathGraph k).Adj :=
  fun u v ↦ decidable_of_bool (u.val + 1 == v.val || v.val + 1 == u.val)
    (by simp only [Bool.or_eq_true, beq_iff_eq]; exact pathGraph_adj.symm)

private instance instDecidableRelDoubleStar (r s : ℕ) : DecidableRel (doubleStar r s).Adj :=
  instDecidableRelDoubleStarAdj r s

private lemma pathGraph_le_cycleGraph {n : ℕ} (hn : 3 ≤ n) : pathGraph n ≤ cycleGraph n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro u v hadj
  have hstep : ∀ a b : Fin (m + 3), a.val + 1 = b.val → (cycleGraph (m + 3)).Adj a b :=
    fun a b hab ↦ by
      have hb : b = a + 1 := Fin.ext (by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3),
          Nat.mod_eq_of_lt (by omega : a.val + 1 < m + 3)]; exact hab.symm)
      rw [hb, ← mem_neighborSet, cycleGraph_neighborSet]; exact Set.mem_insert_of_mem _ rfl
  rcases pathGraph_adj.mp hadj with h | h
  · exact hstep u v h
  · exact (hstep v u h).symm

private lemma maxDegree_pathGraph_le_two (n : ℕ) : (pathGraph n).maxDegree ≤ 2 := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hinj : Set.InjOn (fun w : Fin n ↦ decide (v.val < w.val))
      ((pathGraph n).neighborFinset v : Set (Fin n)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, mem_neighborFinset, pathGraph_adj] at hw₁ hw₂
    have hlt : v.val < w₁.val ↔ v.val < w₂.val := decide_eq_decide.mp heq
    ext; omega
  calc ((pathGraph n).neighborFinset v).card
      = (((pathGraph n).neighborFinset v).image (fun w : Fin n ↦ decide (v.val < w.val))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
    _ = 2 := by decide

private lemma maxDegree_cycleGraph_le_two (n : ℕ) : (cycleGraph n).maxDegree ≤ 2 := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
  by_cases hn : n < 3
  · have hlt := (cycleGraph n).degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt; omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact (cycleGraph_degree_three_le (n := m) (v := v)).le

private lemma le_coalitionNumber_of_color {n m : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → Fin m) (hsurj : Function.Surjective f)
    (hnd : ∀ j : Fin m, ¬ G.IsDominatingSet ((Finset.univ.filter fun x ↦ f x = j) : Set (Fin n)))
    (hcoal : ∀ j : Fin m, ∃ j' : Fin m, j' ≠ j ∧
      G.IsDominatingSet ((Finset.univ.filter fun x ↦ f x = j ∨ f x = j') : Set (Fin n))) :
    m ≤ G.coalitionNumber := by
  classical
  let fiber : Fin m → Finset (Fin n) := fun j ↦ Finset.univ.filter fun x ↦ f x = j
  have hne : ∀ j : Fin m, (fiber j).Nonempty := fun j ↦
    let ⟨x, hx⟩ := hsurj j; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hinj : Function.Injective fiber := fun j₁ j₂ h ↦ by
    obtain ⟨x, hx⟩ := hne j₁
    have hx2 : x ∈ fiber j₂ := h ▸ hx
    exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx2).2
  let π : Finpartition (Finset.univ : Finset (Fin n)) :=
    Finpartition.ofExistsUnique (Finset.univ.image fiber) (fun _ _ ↦ Finset.subset_univ _)
      (fun a _ ↦ ⟨fiber (f a), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩,
        fun t ⟨ht, hat⟩ ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; rw [(Finset.mem_filter.mp hat).2]⟩)
      (fun hemp ↦ by obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hemp; exact (hne j).ne_empty hj)
  have hπ : G.IsCoalitionPartition π := by
    refine ⟨fun A hA _ ↦ ?_, fun A hA hdom ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨j', hne', hdom'⟩ := hcoal j
      refine ⟨fiber j', Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.disjoint_coe.mpr (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          hne' ((Finset.mem_filter.mp hx2).2.symm.trans (Finset.mem_filter.mp hx1).2)),
        hnd j, hnd j', ?_⟩
      have hunion : ((fiber j : Set (Fin n)) ∪ (fiber j' : Set (Fin n))) =
          ((Finset.univ.filter fun x ↦ f x = j ∨ f x = j') : Set (Fin n)) := by ext x; simp [fiber]
      rwa [hunion]
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA; exact absurd hdom (hnd j)
  have hcard : π.parts.card = m := by
    change (Finset.univ.image fiber).card = m
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact hcard ▸ card_le_coalitionNumber_of_isCoalitionPartition hπ

private def colorTen (i : ℕ) : Fin 6 :=
  if i = 2 then 2 else if i = 3 then 3 else if i = 6 then 4 else if i = 7 then 5
  else if i = 0 ∨ i = 5 ∨ (8 ≤ i ∧ i % 2 = 0) then 0 else 1

private def partnerTen : Fin 6 → Fin 6
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 1

private lemma colorTen_surj {n : ℕ} (hn : 10 ≤ n) :
    Function.Surjective (fun x : Fin n ↦ colorTen x.val) := fun j ↦ by
  have hk : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 := by omega
  rcases hk with h | h | h | h | h | h
  · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [colorTen, h])⟩
  · exact ⟨⟨1, by omega⟩, Fin.ext (by simp [colorTen, h])⟩
  · exact ⟨⟨2, by omega⟩, Fin.ext (by simp [colorTen, h])⟩
  · exact ⟨⟨3, by omega⟩, Fin.ext (by simp [colorTen, h])⟩
  · exact ⟨⟨6, by omega⟩, Fin.ext (by simp [colorTen, h])⟩
  · exact ⟨⟨7, by omega⟩, Fin.ext (by simp [colorTen, h])⟩

private lemma colorTen_not_dom_cycleGraph {n : ℕ} (hn : 10 ≤ n) (j : Fin 6) :
    ¬ (cycleGraph n).IsDominatingSet
      ((Finset.univ.filter fun x : Fin n ↦ colorTen x.val = j) : Set (Fin n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have hwit : ∀ w : Fin (m + 10), colorTen w.val ≠ j →
      colorTen (w - 1).val ≠ j → colorTen (w + 1).val ≠ j →
      ¬ (cycleGraph (m + 10)).IsDominatingSet
        ((Finset.univ.filter fun x : Fin (m + 10) ↦ colorTen x.val = j) : Set (Fin (m + 10))) := by
    intro w hw hwm hwp hdom
    obtain ⟨z, hz, hadj⟩ := hdom w (by simpa using hw)
    have hz_mem : z ∈ (cycleGraph (m + 10)).neighborSet w := hadj
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hz_mem
    have hzj : colorTen z.val = j := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
    rcases hz_mem with rfl | rfl
    · exact absurd hzj hwm
    · exact absurd hzj hwp
  have hsucc : ∀ (a : ℕ) (ha : a + 1 < m + 10),
      (⟨a, by omega⟩ : Fin (m + 10)) + 1 = ⟨a + 1, ha⟩ := fun a ha ↦ Fin.ext (by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 10), Nat.mod_eq_of_lt ha])
  have h0m_ge : 9 ≤ ((⟨0, by omega⟩ : Fin (m + 10)) - 1).val := by
    have hadd : (((⟨0, by omega⟩ : Fin (m + 10)) - 1) + 1).val = 0 := by rw [sub_add_cancel]
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 10)] at hadd
    by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at hadd; omega
  have hval : colorTen 0 = 0 ∧ colorTen 1 = 1 ∧ colorTen 2 = 2 ∧ colorTen 3 = 3 ∧
      colorTen 6 = 4 ∧ colorTen 7 = 5 ∧ colorTen 8 = 0 := by decide
  have hlast : colorTen ((⟨0, by omega⟩ : Fin (m + 10)) - 1).val = 0 ∨
      colorTen ((⟨0, by omega⟩ : Fin (m + 10)) - 1).val = 1 := by
    dsimp only [colorTen]; split_ifs
    · omega
    · omega
    · omega
    · omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hwit0 : j ≠ 0 → j ≠ 1 → ¬ (cycleGraph (m + 10)).IsDominatingSet
      ((Finset.univ.filter fun x : Fin (m + 10) ↦ colorTen x.val = j) : Set (Fin (m + 10))) :=
    fun hj0 hj1 ↦ hwit ⟨0, by omega⟩ (fun h ↦ hj0 (h.symm.trans hval.1))
      (fun h ↦ by
        rcases hlast with hl | hl
        · exact hj0 (h.symm.trans hl)
        · exact hj1 (h.symm.trans hl))
      (by rw [hsucc 0 (by omega)]; exact fun h ↦ hj1 (h.symm.trans hval.2.1))
  have hk : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 := by omega
  rcases hk with hj | hj | hj | hj | hj | hj
  · have : j = 0 := Fin.ext hj; subst this
    refine hwit ⟨2, by omega⟩ (by simp [hval.2.2.1]) ?_ ?_
    · rw [sub_eq_of_eq_add (hsucc 1 (by omega)).symm]; simp [hval.2.1]
    · rw [hsucc 2 (by omega)]; simp [hval.2.2.2.1]
  · have : j = 1 := Fin.ext hj; subst this
    refine hwit ⟨7, by omega⟩ (by simp [hval.2.2.2.2.2.1]) ?_ ?_
    · rw [sub_eq_of_eq_add (hsucc 6 (by omega)).symm]; simp [hval.2.2.2.2.1]
    · rw [hsucc 7 (by omega)]; simp [hval.2.2.2.2.2.2]
  · exact hwit0 (fun h ↦ by simp [h] at hj) (fun h ↦ by simp [h] at hj)
  · exact hwit0 (fun h ↦ by simp [h] at hj) (fun h ↦ by simp [h] at hj)
  · exact hwit0 (fun h ↦ by simp [h] at hj) (fun h ↦ by simp [h] at hj)
  · exact hwit0 (fun h ↦ by simp [h] at hj) (fun h ↦ by simp [h] at hj)

private lemma colorTen_coal_pathGraph {n : ℕ} (hn : 10 ≤ n) (j : Fin 6) :
    ∃ j' : Fin 6, j' ≠ j ∧ (pathGraph n).IsDominatingSet
      ((Finset.univ.filter fun x : Fin n ↦ colorTen x.val = j ∨ colorTen x.val = j') :
        Set (Fin n)) := by
  have hne : ∀ c : Fin 6, partnerTen c ≠ c := by decide
  have hsmall : ∀ c : Fin 6, ∀ x : Fin 9, ∃ y : Fin 10,
      (colorTen y.val = c ∨ colorTen y.val = partnerTen c) ∧
      (x.val = y.val ∨ x.val + 1 = y.val ∨ y.val + 1 = x.val) := by decide
  have hbit : ∀ c : Fin 6, (c = 0 ∨ partnerTen c = 0) ∨ (c = 1 ∨ partnerTen c = 1) := by decide
  have hpar_val : ∀ v : ℕ, 8 ≤ v → colorTen v = if v % 2 = 0 then 0 else 1 := fun v _ ↦ by
    simp only [colorTen]; split_ifs <;> omega
  refine ⟨partnerTen j, hne j, fun x hx ↦ ?_⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hx
  by_cases hlt : x.val < 9
  · obtain ⟨y, hyc, hyadj⟩ := hsmall j ⟨x.val, hlt⟩
    rcases hyadj with heq | h1 | h2
    · dsimp at heq; rw [← heq] at hyc; exact absurd hyc (not_or.mpr hx)
    · exact ⟨⟨y.val, by omega⟩, by simpa using hyc, pathGraph_adj.mpr (Or.inl h1)⟩
    · exact ⟨⟨y.val, by omega⟩, by simpa using hyc, pathGraph_adj.mpr (Or.inr h2)⟩
  · have hstep : ∀ {c : Fin 6} {b : ℕ}, (b = 0 ∨ b = 1) → (j = c ∨ partnerTen j = c) →
        c.val = b → ∃ y : Fin n, y ∈ ((Finset.univ.filter fun u : Fin n ↦
          colorTen u.val = j ∨ colorTen u.val = partnerTen j) : Set (Fin n)) ∧
          (pathGraph n).Adj x y := fun {c b} hb hj hcb ↦ by
      by_cases hm : x.val % 2 = b
      · have hc : colorTen x.val = c :=
          Fin.ext (by rw [hpar_val x.val (by omega)]; split_ifs <;> omega)
        rcases hj with rfl | rfl
        · exact absurd hc hx.1
        · exact absurd hc hx.2
      · refine ⟨⟨x.val - 1, by omega⟩, ?_, pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hc : colorTen (x.val - 1) = c :=
          Fin.ext (by rw [hpar_val (x.val - 1) (by omega)]; split_ifs <;> omega)
        exact hj.elim (fun h ↦ Or.inl (h ▸ hc)) (fun h ↦ Or.inr (h ▸ hc))
    rcases hbit j with hj0 | hj1
    · exact hstep (Or.inl rfl) hj0 rfl
    · exact hstep (Or.inr rfl) hj1 rfl

private lemma six_le_coalitionNumber_pathGraph_ten_le {n : ℕ} (hn : 10 ≤ n) :
    6 ≤ (pathGraph n).coalitionNumber :=
  le_coalitionNumber_of_color (pathGraph n) (fun x ↦ colorTen x.val) (colorTen_surj hn)
    (fun j hdom ↦ colorTen_not_dom_cycleGraph hn j
      (hdom.of_le (pathGraph_le_cycleGraph (by omega))))
    (colorTen_coal_pathGraph hn)

private lemma six_le_coalitionNumber_cycleGraph_ten_le {n : ℕ} (hn : 10 ≤ n) :
    6 ≤ (cycleGraph n).coalitionNumber :=
  le_coalitionNumber_of_color (cycleGraph n) (fun x ↦ colorTen x.val) (colorTen_surj hn)
    (colorTen_not_dom_cycleGraph hn)
    (fun j ↦ let ⟨j', hne, hdom⟩ := colorTen_coal_pathGraph hn j
      ⟨j', hne, hdom.of_le (pathGraph_le_cycleGraph (by omega))⟩)

private lemma card_part_eq_one_of_erase_all {V : Type*} [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} {U : Finset V} (hU : U ∈ π.parts)
    (hU2 : 2 ≤ U.card) (hcard : π.parts.card + 1 = Fintype.card V)
    {P : Finset V} (hP : P ∈ π.parts.erase U) : P.card = 1 := by
  by_contra hne1
  have hge1 : ∀ Q ∈ π.parts, 1 ≤ Q.card := fun Q hQ ↦
    Finset.card_pos.mpr (π.nonempty_of_mem_parts hQ)
  have hP2 : 2 ≤ P.card := by have := hge1 P (Finset.erase_subset _ _ hP); omega
  have hRsum : ((π.parts.erase U).erase P).card ≤ ∑ Q ∈ (π.parts.erase U).erase P, Q.card :=
    (Finset.card_eq_sum_ones _).symm ▸ Finset.sum_le_sum fun Q hQ ↦
      hge1 Q (Finset.erase_subset _ _ (Finset.erase_subset _ _ hQ))
  have hsum : ∑ Q ∈ π.parts, Q.card = Fintype.card V := by simpa using π.sum_card_parts
  have := Finset.add_sum_erase π.parts (fun Q ↦ Q.card) hU
  have := Finset.add_sum_erase (π.parts.erase U) (fun Q ↦ Q.card) hP
  have := Finset.card_erase_add_one hU; have := Finset.card_erase_add_one hP; omega

end Helpers

/-! ### 2. Exact Coalition Number of Cycle Graphs -/

section CycleCoalitionNumber

private lemma coalitionNumber_cycleGraph_le_five_of_eq_seven :
    (cycleGraph 7).coalitionNumber ≤ 5 := by
  classical
  obtain ⟨π, hπ, hcard⟩ := (cycleGraph 7).exists_isCoalitionPartition_card_eq_coalitionNumber
  rw [← hcard]; by_contra hgt
  have h6 : π.parts.card = 6 := by have := coalitionNumber_le_six_cycleGraph 7; omega
  have hex_ge2 : ∃ U ∈ π.parts, 2 ≤ U.card := by
    by_contra hall; push Not at hall
    have h1 : ∀ P ∈ π.parts, P.card = 1 := fun P hP ↦ by
      have := Finset.card_pos.mpr (π.nonempty_of_mem_parts hP); have := hall P hP; omega
    have hsum : ∑ P ∈ π.parts, P.card = 7 := by simpa using π.sum_card_parts
    rw [Finset.sum_congr rfl h1] at hsum; simp [h6] at hsum
  obtain ⟨U, hU_mem, hU2⟩ := hex_ge2
  have hother1 := fun P hP ↦
    card_part_eq_one_of_erase_all hU_mem hU2 (by simpa using h6) (P := P) hP
  have hnd1 : ∀ x : Fin 7,
      ¬ (cycleGraph 7).IsDominatingSet (({x} : Finset (Fin 7)) : Set (Fin 7)) := by decide
  have hnd2 : ∀ x y : Fin 7,
      ¬ (cycleGraph 7).IsDominatingSet (({x} : Set (Fin 7)) ∪ ({y} : Set (Fin 7))) := fun x y ↦ by
    have h : ¬ (cycleGraph 7).IsDominatingSet (({x, y} : Finset (Fin 7)) : Set (Fin 7)) := by
      fin_cases x <;> fin_cases y <;> decide
    have hcoe : (({x} : Set (Fin 7)) ∪ ({y} : Set (Fin 7))) =
        (({x, y} : Finset (Fin 7)) : Set (Fin 7)) := by ext z; simp [or_comm]
    rwa [hcoe]
  let CG := (cycleGraph 7).coalitionGraph π
  let emb : (π.parts.erase U) ↪ π.parts :=
    ⟨fun P ↦ ⟨P.1, Finset.erase_subset _ _ P.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : π.parts → Finset (Fin 7)) h)⟩
  have hsub : (π.parts.erase U).attach.map emb ⊆ CG.neighborFinset ⟨U, hU_mem⟩ := by
    intro Q hQ; obtain ⟨⟨P, hPer⟩, _, rfl⟩ := Finset.mem_map.mp hQ
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hother1 P hPer)
    obtain ⟨B, hBπ, hcoal⟩ := hπ.1 P (Finset.erase_subset _ _ hPer) (by simpa [hx] using hnd1 x)
    have hBU : B = U := by
      by_contra hneU
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hother1 B (Finset.mem_erase.mpr ⟨hneU, hBπ⟩))
      exact hnd2 x y (by simpa [hx, hy] using hcoal.2.2.2)
    rw [mem_neighborFinset]; exact (hBU ▸ hcoal).symm
  have hle3 : CG.degree ⟨U, hU_mem⟩ ≤ 3 := by
    have h1 : CG.maxDegree ≤ (cycleGraph 7).maxDegree + 1 := maxDegree_coalitionGraph_le _ π hπ
    have := maxDegree_cycleGraph_le_two 7; have := CG.degree_le_maxDegree ⟨U, hU_mem⟩; omega
  have hge5 := (Finset.card_le_card hsub).trans_eq (CG.card_neighborFinset_eq_degree ⟨U, hU_mem⟩)
  rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hU_mem, h6] at hge5; omega

/-- Exact coalition number of the cycle graph $C_n$ ($n \ge 3$): $C(C_n) = n$ for
$3 \le n \le 6$, $C(C_7) = 5$, and $C(C_n) = 6$ for $n \ge 8$. -/
theorem coalitionNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).coalitionNumber = if n ≤ 6 then n else if n = 7 then 5 else 6 := by
  by_cases hn6 : n ≤ 6
  · simp only [hn6, ↓reduceIte]
    refine le_antisymm ((cycleGraph n).coalitionNumber_le_card.trans_eq (by simp)) ?_
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with rfl | rfl | rfl | rfl
    · rw [cycleGraph_three_eq_top, coalitionNumber_top]; simp
    · exact coalitionNumber_cycleGraph_four.ge
    · exact le_coalitionNumber_of_color (cycleGraph 5) id (by decide) (by decide) (by decide)
    · exact le_coalitionNumber_of_color (cycleGraph 6) id (by decide) (by decide) (by decide)
  · simp only [hn6, ↓reduceIte]
    by_cases hn7 : n = 7
    · subst hn7; simp only [↓reduceIte]
      exact le_antisymm coalitionNumber_cycleGraph_le_five_of_eq_seven
        (le_coalitionNumber_of_color (cycleGraph 7)
          (fun i ↦ if i.val = 0 ∨ i.val = 4 then 0 else if i.val = 1 ∨ i.val = 3 then 1
            else if i.val = 2 then 2 else if i.val = 5 then 3 else 4)
          (by decide) (by decide) (by decide))
    · simp only [hn7, ↓reduceIte]
      refine le_antisymm (coalitionNumber_le_six_cycleGraph n) ?_
      by_cases hn8 : n = 8
      · subst hn8; exact le_coalitionNumber_of_color (cycleGraph 8)
          (fun i ↦ if i.val = 0 ∨ i.val = 3 then 0 else if i.val = 4 ∨ i.val = 7 then 1
            else if i.val = 1 then 2 else if i.val = 2 then 3 else if i.val = 5 then 4 else 5)
          (by decide) (by decide) (by decide)
      · by_cases hn9 : n = 9
        · subst hn9; exact le_coalitionNumber_of_color (cycleGraph 9)
            (fun i ↦ if i.val = 0 ∨ i.val = 3 then 0 else if i.val = 1 ∨ i.val = 4 then 1
              else if i.val = 2 ∨ i.val = 8 then 2 else if i.val = 5 then 3
              else if i.val = 6 then 4 else 5)
            (by decide) (by decide) (by decide)
        · exact six_le_coalitionNumber_cycleGraph_ten_le (by omega)

end CycleCoalitionNumber

/-! ### 3. Exact Coalition Number of Path Graphs -/

section PathCoalitionNumber

private noncomputable def closedNeighborParts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) (v : V) :
    Finset π.parts := by
  classical exact Finset.univ.filter fun Q : π.parts ↦ ¬ Disjoint Q.1 (G.closedNeighborFinset v)

private lemma mem_closedNeighborParts_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) (v : V) (Q : π.parts) :
    Q ∈ closedNeighborParts G π v ↔ ¬ Disjoint Q.1 (G.closedNeighborFinset v) := by
  classical simp [closedNeighborParts]

private lemma adj_mem_closedNeighborParts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)} {v : V} {P Q : π.parts}
    (hdisj : Disjoint P.1 (G.closedNeighborFinset v))
    (hadj : (G.coalitionGraph π).Adj P Q) : Q ∈ closedNeighborParts G π v := by
  rw [mem_closedNeighborParts_iff, Finset.not_disjoint_iff]
  by_cases hv : v ∈ (P.1 : Set V) ∪ (Q.1 : Set V)
  · rcases hv with hvP | hvQ
    · exact absurd (G.self_mem_closedNeighborFinset v) (Finset.disjoint_left.mp hdisj hvP)
    · exact ⟨v, hvQ, G.self_mem_closedNeighborFinset v⟩
  · obtain ⟨w, hw, hadjvw⟩ := hadj.2.2.2 v hv
    have hwN := (G.mem_closedNeighborFinset v w).mpr (Or.inr hadjvw)
    rcases hw with hwP | hwQ
    · exact absurd hwN (Finset.disjoint_left.mp hdisj hwP)
    · exact ⟨w, hwQ, hwN⟩

private lemma coalition_mem_closedNeighborParts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) (v : V) {P Q : π.parts}
    (hadj : (G.coalitionGraph π).Adj P Q) :
    P ∈ closedNeighborParts G π v ∨ Q ∈ closedNeighborParts G π v :=
  (em (Disjoint P.1 (G.closedNeighborFinset v))).elim
    (fun h ↦ Or.inr (adj_mem_closedNeighborParts h hadj))
    (fun h ↦ Or.inl ((mem_closedNeighborParts_iff G π v P).mpr h))

private def partOf {V : Type*} [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) (x : V) : π.parts :=
  ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x)⟩

private lemma mem_partOf_self {V : Type*} [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) (x : V) : x ∈ (partOf π x).1 :=
  (π.mem_part_self (a := x)).mpr (Finset.mem_univ x)

private lemma eq_partOf_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} {P : π.parts} {x : V} (hx : x ∈ P.1) :
    P = partOf π x := Subtype.ext (π.part_eq_of_mem P.2 hx).symm

private lemma closedNeighborParts_pathGraph_zero {k : ℕ} (hk : 2 ≤ k)
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    closedNeighborParts (pathGraph k) π ⟨0, by omega⟩ ⊆
      {partOf π ⟨0, by omega⟩, partOf π ⟨1, by omega⟩} := by
  intro P hP; obtain ⟨z, hzP, hzn⟩ := Finset.not_disjoint_iff.mp
    ((mem_closedNeighborParts_iff (pathGraph k) π ⟨0, by omega⟩ P).mp hP)
  rw [(pathGraph k).mem_closedNeighborFinset, pathGraph_adj] at hzn
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hzn with rfl | h1 | h2
  · exact Or.inl (eq_partOf_of_mem hzP)
  · exact Or.inr (eq_partOf_of_mem ((Fin.ext h1.symm : z = ⟨1, by omega⟩) ▸ hzP))
  · dsimp at h2; omega

private lemma closedNeighborParts_pathGraph_last {k : ℕ} (hk : 2 ≤ k)
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    closedNeighborParts (pathGraph k) π ⟨k - 1, by omega⟩ ⊆
      {partOf π ⟨k - 2, by omega⟩, partOf π ⟨k - 1, by omega⟩} := by
  intro P hP; obtain ⟨z, hzP, hzn⟩ := Finset.not_disjoint_iff.mp
    ((mem_closedNeighborParts_iff (pathGraph k) π ⟨k - 1, by omega⟩ P).mp hP)
  rw [(pathGraph k).mem_closedNeighborFinset, pathGraph_adj] at hzn
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hzn with rfl | h1 | h2
  · exact Or.inr (eq_partOf_of_mem hzP)
  · have := z.isLt; dsimp at h1; omega
  · have hzk : z = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp at h2 ⊢; omega)
    exact Or.inl (eq_partOf_of_mem (hzk ▸ hzP))

private lemma coalitionNumber_pathGraph_le_four_of_eq_five :
    (pathGraph 5).coalitionNumber ≤ 4 := by
  classical
  obtain ⟨π, hπ, hcard⟩ := (pathGraph 5).exists_isCoalitionPartition_card_eq_coalitionNumber
  rw [← hcard]; by_contra hgt
  have h5 : π.parts.card = 5 := by
    have hle : π.parts.card ≤ 5 := by
      rw [hcard]; exact (pathGraph 5).coalitionNumber_le_card.trans_eq (by simp)
    omega
  have hsing : ∀ A ∈ π.parts, A.card = 1 := fun A hA ↦ by
    have hsum : ∑ B ∈ π.parts, B.card = 5 := by simpa using π.sum_card_parts
    have hrem : (π.parts.erase A).card ≤ ∑ B ∈ π.parts.erase A, B.card :=
      (Finset.card_eq_sum_ones _).symm ▸ Finset.sum_le_sum fun B hB ↦
        Finset.card_pos.mpr (π.nonempty_of_mem_parts (Finset.erase_subset _ _ hB))
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
    have := Finset.add_sum_erase π.parts (fun B ↦ B.card) hA
    have := Finset.card_erase_add_one hA; omega
  have hpart_eq : ∀ u : Fin 5, (partOf π u).1 = {u} := fun u ↦
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (mem_partOf_self π u))
      (by rw [hsing _ (partOf π u).2]; simp)).symm
  obtain ⟨B, hB, hcoal⟩ := hπ.1 (partOf π 2).1 (partOf π 2).2 (by rw [hpart_eq 2]; decide)
  obtain ⟨v, hv⟩ := π.nonempty_of_mem_parts hB
  have hBeq : B = {v} := by
    simpa [hpart_eq v] using congrArg Subtype.val (eq_partOf_of_mem (P := ⟨B, hB⟩) hv)
  exact (by decide : ∀ y : Fin 5, ¬ (pathGraph 5).IsCoalition
      (({(2 : Fin 5)} : Finset (Fin 5)) : Set (Fin 5)) (({y} : Finset (Fin 5)) : Set (Fin 5)))
    v (by simpa [hpart_eq 2, hBeq] using hcoal)

private lemma doubleStar_two_two_cover (w₀ w₁ : Option (Fin 2) ⊕ Option (Fin 2))
    (hcov : ∀ p q, (doubleStar 2 2).Adj p q → (p = w₀ ∨ p = w₁) ∨ (q = w₀ ∨ q = w₁)) :
    (w₀ = .inl none ∧ w₁ = .inr none) ∨ (w₀ = .inr none ∧ w₁ = .inl none) := by
  have hcover_center : ∀ {c x y z : Option (Fin 2) ⊕ Option (Fin 2)},
      x ≠ y → x ≠ z → y ≠ z →
      (doubleStar 2 2).Adj c x → (doubleStar 2 2).Adj c y → (doubleStar 2 2).Adj c z →
      c = w₀ ∨ c = w₁ := fun {c x y z} hxy hxz hyz hcx hcy hcz ↦ by
    by_contra hc
    have hx := (hcov c x hcx).resolve_left hc
    have hy := (hcov c y hcy).resolve_left hc
    have hz := (hcov c z hcz).resolve_left hc
    rcases hx with rfl | rfl <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
      first | exact hxy hy.symm | exact hxz hz.symm | exact hyz (hy.trans hz.symm)
  have hl : (.inl none : Option (Fin 2) ⊕ Option (Fin 2)) = w₀ ∨ .inl none = w₁ :=
    hcover_center (by decide) (by decide) (by decide)
      (by decide : (doubleStar 2 2).Adj (.inl none) (.inr none))
      (by decide : (doubleStar 2 2).Adj (.inl none) (.inl (some 0)))
      (by decide : (doubleStar 2 2).Adj (.inl none) (.inl (some 1)))
  have hr : (.inr none : Option (Fin 2) ⊕ Option (Fin 2)) = w₀ ∨ .inr none = w₁ :=
    hcover_center (by decide) (by decide) (by decide)
      (by decide : (doubleStar 2 2).Adj (.inr none) (.inl none))
      (by decide : (doubleStar 2 2).Adj (.inr none) (.inr (some 0)))
      (by decide : (doubleStar 2 2).Adj (.inr none) (.inr (some 1)))
  have hne : (.inl none : Option (Fin 2) ⊕ Option (Fin 2)) ≠ .inr none := by decide
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact absurd (hl.trans hr.symm) hne
  · exact Or.inl ⟨hl.symm, hr.symm⟩
  · exact Or.inr ⟨hr.symm, hl.symm⟩
  · exact absurd (hl.trans hr.symm) hne

private def dom3NatBool (k p q x : ℕ) : Bool :=
  (List.range k).all fun v ↦
    v == p || v == q || v == x ||
    v + 1 == p || p + 1 == v || v + 1 == q || q + 1 == v || v + 1 == x || x + 1 == v

private def noPairDom3Bool (k p q : ℕ) : Bool :=
  (List.range k).all fun x₁ ↦ (List.range k).all fun x₂ ↦
    !(x₁ != x₂ && dom3NatBool k p q x₁ && dom3NatBool k p q x₂)

private lemma dom3NatBool_of_isDominatingSet {k : ℕ} {p q x : Fin k}
    (hdom : (pathGraph k).IsDominatingSet (({p, q, x} : Finset (Fin k)) : Set (Fin k))) :
    dom3NatBool k p.val q.val x.val = true := by
  rw [dom3NatBool, List.all_eq_true]; intro v hv
  have hvk : v < k := List.mem_range.mp hv
  simp only [Bool.or_eq_true, beq_iff_eq]
  by_cases hmem : (⟨v, hvk⟩ : Fin k) ∈ (({p, q, x} : Finset (Fin k)) : Set (Fin k))
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    tauto
  · obtain ⟨z, hz, hadj⟩ := hdom ⟨v, hvk⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [pathGraph_adj] at hadj; dsimp at hadj
    rcases hz with rfl | rfl | rfl <;> rcases hadj with h | h <;> tauto

private lemma noPairDom3Bool_spec {k p q : ℕ} (hok : noPairDom3Bool k p q = true)
    {x₁ x₂ : Fin k} (hne : x₁ ≠ x₂)
    (hd₁ : dom3NatBool k p q x₁.val = true) (hd₂ : dom3NatBool k p q x₂.val = true) : False := by
  rw [noPairDom3Bool, List.all_eq_true] at hok
  have h := List.all_eq_true.mp (hok x₁.val (List.mem_range.mpr x₁.isLt))
    x₂.val (List.mem_range.mpr x₂.isLt)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq, hd₁, hd₂] at h
  rcases h with (h | h) | h
  · exact hne (Fin.ext h)
  · exact Bool.false_ne_true h.symm
  · exact Bool.false_ne_true h.symm

private lemma pathGraph_doubleStar_pair_dom {k : ℕ} (hk : 4 ≤ k)
    (π : Finpartition (Finset.univ : Finset (Fin k))) (u L₁ L₂ : π.parts)
    (hL₁₂ : L₁ ≠ L₂) (hadj₁ : ((pathGraph k).coalitionGraph π).Adj u L₁)
    (hadj₂ : ((pathGraph k).coalitionGraph π).Adj u L₂) (hu2 : u.1.card = 2)
    (h1 : L₁.1.card = 1) (h2 : L₂.1.card = 1)
    (hl : ⟨0, by omega⟩ ∈ u.1 ∨ ⟨1, by omega⟩ ∈ u.1)
    (hr : ⟨k - 2, by omega⟩ ∈ u.1 ∨ ⟨k - 1, by omega⟩ ∈ u.1) :
    ∃ p q x₁ x₂ : Fin k, u.1 = {p, q} ∧ (p.val = 0 ∨ p.val = 1) ∧
      (q.val = k - 2 ∨ q.val = k - 1) ∧ x₁ ≠ x₂ ∧
      dom3NatBool k p.val q.val x₁.val = true ∧ dom3NatBool k p.val q.val x₂.val = true := by
  let p : Fin k := if ⟨0, by omega⟩ ∈ u.1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let q : Fin k := if ⟨k - 2, by omega⟩ ∈ u.1 then ⟨k - 2, by omega⟩ else ⟨k - 1, by omega⟩
  have hp : p ∈ u.1 := by
    dsimp only [p]
    split_ifs with h
    · exact h
    · exact hl.resolve_left h
  have hq : q ∈ u.1 := by
    dsimp only [q]
    split_ifs with h
    · exact h
    · exact hr.resolve_left h
  have hpq : p ≠ q := fun h ↦ by
    have hp1 : p.val ≤ 1 := by dsimp only [p]; split_ifs <;> dsimp <;> omega
    have hq2 : k - 2 ≤ q.val := by dsimp only [q]; split_ifs <;> dsimp <;> omega
    have := congrArg Fin.val h; omega
  have hu_eq : u.1 = {p, q} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))
    (by rw [Finset.card_pair hpq, hu2])).symm
  obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp h1; obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp h2
  have hpair_ins : ∀ x : Fin k, (({p, q} : Finset (Fin k)) : Set (Fin k)) ∪ ({x} : Set (Fin k)) =
      (({p, q, x} : Finset (Fin k)) : Set (Fin k)) := fun x ↦ by
    ext z; simp [or_comm, or_left_comm]
  have hd₁ := ((coalitionGraph_adj_iff (pathGraph k) π u L₁).mp hadj₁).2.2.2
  have hd₂ := ((coalitionGraph_adj_iff (pathGraph k) π u L₂).mp hadj₂).2.2.2
  rw [hu_eq, hx₁] at hd₁; rw [Finset.coe_singleton, hpair_ins] at hd₁
  rw [hu_eq, hx₂] at hd₂; rw [Finset.coe_singleton, hpair_ins] at hd₂
  refine ⟨p, q, x₁, x₂, hu_eq, ?_, ?_, ?_,
    dom3NatBool_of_isDominatingSet hd₁, dom3NatBool_of_isDominatingSet hd₂⟩
  · dsimp only [p]; split_ifs <;> simp
  · dsimp only [q]; split_ifs <;> simp
  · exact fun h ↦ Finset.disjoint_left.mp (π.disjoint L₁.2 L₂.2 (Subtype.coe_ne_coe.mpr hL₁₂))
      (hx₁ ▸ Finset.mem_singleton_self x₁) (hx₂ ▸ h ▸ Finset.mem_singleton_self x₁)

private lemma doubleStar_two_two_sum {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k)))
    (e : (pathGraph k).coalitionGraph π ≃g doubleStar 2 2) :
    (e.symm (.inl none)).1.card + (e.symm (.inr none)).1.card +
      (e.symm (.inl (some 0))).1.card + (e.symm (.inl (some 1))).1.card +
      (e.symm (.inr (some 0))).1.card + (e.symm (.inr (some 1))).1.card = k := by
  have h1 : ∑ P ∈ π.parts, P.card = k := by simpa using π.sum_card_parts
  rw [← Finset.sum_coe_sort π.parts (fun P ↦ P.card),
    ← Equiv.sum_comp e.symm.toEquiv (fun P : π.parts ↦ P.1.card), Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_two, Fin.sum_univ_two] at h1
  change (e.symm (.inl none)).1.card +
      ((e.symm (.inl (some 0))).1.card + (e.symm (.inl (some 1))).1.card) +
      ((e.symm (.inr none)).1.card +
        ((e.symm (.inr (some 0))).1.card + (e.symm (.inr (some 1))).1.card)) = k at h1
  omega

private lemma doubleStar_two_two_end_pair {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k)))
    (e : (pathGraph k).coalitionGraph π ≃g doubleStar 2 2) {a b : Fin k}
    (hsub : closedNeighborParts (pathGraph k) π a ⊆ {partOf π a, partOf π b}) :
    (partOf π a = e.symm (.inl none) ∧ partOf π b = e.symm (.inr none)) ∨
    (partOf π a = e.symm (.inr none) ∧ partOf π b = e.symm (.inl none)) := by
  have hcov_ds : ∀ p q, (doubleStar 2 2).Adj p q →
      (p = e (partOf π a) ∨ p = e (partOf π b)) ∨
      (q = e (partOf π a) ∨ q = e (partOf π b)) := fun p q hadj ↦ by
    rcases coalition_mem_closedNeighborParts (pathGraph k) π a
      (e.symm.map_rel_iff.mpr hadj) with hx | hy
    · exact Or.inl ((Finset.mem_insert.mp (hsub hx)).imp
        (fun h ↦ by rw [← h, e.apply_symm_apply])
        (fun h ↦ by rw [← Finset.mem_singleton.mp h, e.apply_symm_apply]))
    · exact Or.inr ((Finset.mem_insert.mp (hsub hy)).imp
        (fun h ↦ by rw [← h, e.apply_symm_apply])
        (fun h ↦ by rw [← Finset.mem_singleton.mp h, e.apply_symm_apply]))
  rcases doubleStar_two_two_cover _ _ hcov_ds with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨(e.symm_apply_eq.mpr h0.symm).symm, (e.symm_apply_eq.mpr h1.symm).symm⟩
  · exact Or.inr ⟨(e.symm_apply_eq.mpr h0.symm).symm, (e.symm_apply_eq.mpr h1.symm).symm⟩

private lemma doubleStar_ends_of_partition {k : ℕ} (hk : 6 ≤ k)
    (π : Finpartition (Finset.univ : Finset (Fin k)))
    (e : (pathGraph k).coalitionGraph π ≃g doubleStar 2 2) :
    (((⟨0, by omega⟩ ∈ (e.symm (.inl none)).1 ∨ ⟨1, by omega⟩ ∈ (e.symm (.inl none)).1) ∧
      (⟨k - 2, by omega⟩ ∈ (e.symm (.inl none)).1 ∨
        ⟨k - 1, by omega⟩ ∈ (e.symm (.inl none)).1)) ∧
     ((⟨0, by omega⟩ ∈ (e.symm (.inr none)).1 ∨ ⟨1, by omega⟩ ∈ (e.symm (.inr none)).1) ∧
      (⟨k - 2, by omega⟩ ∈ (e.symm (.inr none)).1 ∨
        ⟨k - 1, by omega⟩ ∈ (e.symm (.inr none)).1))) ∧
    ((partOf π ⟨0, by omega⟩ = e.symm (.inl none) ∧
        partOf π ⟨1, by omega⟩ = e.symm (.inr none)) ∨
     (partOf π ⟨0, by omega⟩ = e.symm (.inr none) ∧
        partOf π ⟨1, by omega⟩ = e.symm (.inl none))) := by
  have h01 := doubleStar_two_two_end_pair π e (closedNeighborParts_pathGraph_zero (by omega) π)
  have hlast_sub : closedNeighborParts (pathGraph k) π ⟨k - 1, by omega⟩ ⊆
      {partOf π ⟨k - 1, by omega⟩, partOf π ⟨k - 2, by omega⟩} :=
    (closedNeighborParts_pathGraph_last (by omega) π).trans (by rw [Finset.pair_comm])
  have hlast := doubleStar_two_two_end_pair π e hlast_sub
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h01⟩
  · rcases h01 with ⟨h0, _⟩ | ⟨_, h1⟩
    · exact Or.inl (h0 ▸ mem_partOf_self π _)
    · exact Or.inr (h1 ▸ mem_partOf_self π _)
  · rcases hlast with ⟨hk1, _⟩ | ⟨_, hk2⟩
    · exact Or.inr (hk1 ▸ mem_partOf_self π _)
    · exact Or.inl (hk2 ▸ mem_partOf_self π _)
  · rcases h01 with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact Or.inr (h1 ▸ mem_partOf_self π _)
    · exact Or.inl (h0 ▸ mem_partOf_self π _)
  · rcases hlast with ⟨_, hk2⟩ | ⟨hk1, _⟩
    · exact Or.inl (hk2 ▸ mem_partOf_self π _)
    · exact Or.inr (hk1 ▸ mem_partOf_self π _)

private lemma two_le_card_of_both_ends {k : ℕ} (hk : 4 ≤ k)
    (π : Finpartition (Finset.univ : Finset (Fin k))) (u : π.parts)
    (hl : ⟨0, by omega⟩ ∈ u.1 ∨ ⟨1, by omega⟩ ∈ u.1)
    (hr : ⟨k - 2, by omega⟩ ∈ u.1 ∨ ⟨k - 1, by omega⟩ ∈ u.1) : 2 ≤ u.1.card := by
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ u.1, x.val ≤ 1 := by rcases hl with h | h <;> exact ⟨_, h, by simp⟩
  obtain ⟨y, hy, hy2⟩ : ∃ y ∈ u.1, k - 2 ≤ y.val := by
    rcases hr with h | h <;> exact ⟨_, h, by dsimp; omega⟩
  exact Finset.one_lt_card.mpr ⟨x, hx, y, hy, fun h ↦ by have := congrArg Fin.val h; omega⟩

private lemma not_doubleStar_path8 (π : Finpartition (Finset.univ : Finset (Fin 8)))
    (e : (pathGraph 8).coalitionGraph π ≃g doubleStar 2 2) : False := by
  let u₀ := e.symm (.inl none); let u₁ := e.symm (.inr none)
  let a₀ := e.symm (.inl (some 0)); let a₁ := e.symm (.inl (some 1))
  let b₀ := e.symm (.inr (some 0)); let b₁ := e.symm (.inr (some 1))
  have hsum : u₀.1.card + u₁.1.card + a₀.1.card + a₁.1.card + b₀.1.card + b₁.1.card = 8 :=
    doubleStar_two_two_sum π e
  obtain ⟨⟨hu₀_ends, hu₁_ends⟩, h01⟩ := doubleStar_ends_of_partition (by omega) π e
  have hu₀2 : 2 ≤ u₀.1.card := two_le_card_of_both_ends (by omega) π u₀ hu₀_ends.1 hu₀_ends.2
  have hu₁2 : 2 ≤ u₁.1.card := two_le_card_of_both_ends (by omega) π u₁ hu₁_ends.1 hu₁_ends.2
  have hpos : ∀ P : π.parts, 1 ≤ P.1.card := fun P ↦
    Finset.card_pos.mpr (π.nonempty_of_mem_parts P.2)
  have ha₀1 := hpos a₀; have ha₁1 := hpos a₁; have hb₀1 := hpos b₀; have hb₁1 := hpos b₁
  have hno8 : noPairDom3Bool 8 0 6 = true ∧ noPairDom3Bool 8 0 7 = true ∧
      noPairDom3Bool 8 1 7 = true := by decide
  have h8 : ∀ p q x₁ x₂ : Fin 8, (p.val = 0 ∨ p.val = 1) → (q.val = 6 ∨ q.val = 7) → x₁ ≠ x₂ →
      dom3NatBool 8 p.val q.val x₁.val = true → dom3NatBool 8 p.val q.val x₂.val = true →
      p = 1 ∧ q = 6 := fun p q x₁ x₂ hp hq hne hd₁ hd₂ ↦ by
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · rw [hp, hq] at hd₁ hd₂; exact False.elim (noPairDom3Bool_spec hno8.1 hne hd₁ hd₂)
    · rw [hp, hq] at hd₁ hd₂; exact False.elim (noPairDom3Bool_spec hno8.2.1 hne hd₁ hd₂)
    · exact ⟨Fin.ext hp, Fin.ext hq⟩
    · rw [hp, hq] at hd₁ hd₂; exact False.elim (noPairDom3Bool_spec hno8.2.2 hne hd₁ hd₂)
  obtain ⟨p₀, q₀, x₁, x₂, hu₀_eq, hp₀, hq₀, hx₁₂, hd₁, hd₂⟩ := pathGraph_doubleStar_pair_dom
    (by omega) π u₀ a₀ a₁ (fun h ↦ by cases e.symm.injective h)
    (e.symm.map_rel_iff.mpr (by decide : (doubleStar 2 2).Adj _ _))
    (e.symm.map_rel_iff.mpr (by decide : (doubleStar 2 2).Adj _ _))
    (by omega) (by omega) (by omega) hu₀_ends.1 hu₀_ends.2
  obtain ⟨p₁, q₁, y₁, y₂, hu₁_eq, hp₁, hq₁, hy₁₂, he₁, he₂⟩ := pathGraph_doubleStar_pair_dom
    (by omega) π u₁ b₀ b₁ (fun h ↦ by cases e.symm.injective h)
    (e.symm.map_rel_iff.mpr (by decide : (doubleStar 2 2).Adj _ _))
    (e.symm.map_rel_iff.mpr (by decide : (doubleStar 2 2).Adj _ _))
    (by omega) (by omega) (by omega) hu₁_ends.1 hu₁_ends.2
  obtain ⟨rfl, rfl⟩ := h8 p₀ q₀ x₁ x₂ hp₀ hq₀ hx₁₂ hd₁ hd₂
  obtain ⟨rfl, rfl⟩ := h8 p₁ q₁ y₁ y₂ hp₁ hq₁ hy₁₂ he₁ he₂
  rcases h01 with ⟨h0, _⟩ | ⟨h0, _⟩
  · have hm : (0 : Fin 8) ∈ u₀.1 := by
      change (0 : Fin 8) ∈ (e.symm (.inl none)).1
      rw [← h0]; exact mem_partOf_self π 0
    rw [hu₀_eq] at hm; simp at hm
  · have hm : (0 : Fin 8) ∈ u₁.1 := by
      change (0 : Fin 8) ∈ (e.symm (.inr none)).1
      rw [← h0]; exact mem_partOf_self π 0
    rw [hu₁_eq] at hm; simp at hm

private lemma not_doubleStar_path9 (π : Finpartition (Finset.univ : Finset (Fin 9)))
    (e : (pathGraph 9).coalitionGraph π ≃g doubleStar 2 2) : False := by
  let u₀ := e.symm (.inl none); let u₁ := e.symm (.inr none)
  let a₀ := e.symm (.inl (some 0)); let a₁ := e.symm (.inl (some 1))
  let b₀ := e.symm (.inr (some 0)); let b₁ := e.symm (.inr (some 1))
  have hsum : u₀.1.card + u₁.1.card + a₀.1.card + a₁.1.card + b₀.1.card + b₁.1.card = 9 :=
    doubleStar_two_two_sum π e
  obtain ⟨⟨hu₀_ends, hu₁_ends⟩, _⟩ := doubleStar_ends_of_partition (by omega) π e
  have hu₀2 : 2 ≤ u₀.1.card := two_le_card_of_both_ends (by omega) π u₀ hu₀_ends.1 hu₀_ends.2
  have hu₁2 : 2 ≤ u₁.1.card := two_le_card_of_both_ends (by omega) π u₁ hu₁_ends.1 hu₁_ends.2
  have hpos : ∀ P : π.parts, 1 ≤ P.1.card := fun P ↦
    Finset.card_pos.mpr (π.nonempty_of_mem_parts P.2)
  have ha₀1 := hpos a₀; have ha₁1 := hpos a₁; have hb₀1 := hpos b₀; have hb₁1 := hpos b₁
  have hno9 : noPairDom3Bool 9 0 7 = true ∧ noPairDom3Bool 9 0 8 = true ∧
      noPairDom3Bool 9 1 7 = true ∧ noPairDom3Bool 9 1 8 = true := by decide
  have h9 : ∀ p q x₁ x₂ : Fin 9, (p.val = 0 ∨ p.val = 1) → (q.val = 7 ∨ q.val = 8) → x₁ ≠ x₂ →
      dom3NatBool 9 p.val q.val x₁.val = true → dom3NatBool 9 p.val q.val x₂.val = true →
      False := fun p q x₁ x₂ hp hq hne hd₁ hd₂ ↦ by
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · rw [hp, hq] at hd₁ hd₂; exact noPairDom3Bool_spec hno9.1 hne hd₁ hd₂
    · rw [hp, hq] at hd₁ hd₂; exact noPairDom3Bool_spec hno9.2.1 hne hd₁ hd₂
    · rw [hp, hq] at hd₁ hd₂; exact noPairDom3Bool_spec hno9.2.2.1 hne hd₁ hd₂
    · rw [hp, hq] at hd₁ hd₂; exact noPairDom3Bool_spec hno9.2.2.2 hne hd₁ hd₂
  rcases (by omega : (u₀.1.card = 2 ∧ a₀.1.card = 1 ∧ a₁.1.card = 1) ∨
      (u₁.1.card = 2 ∧ b₀.1.card = 1 ∧ b₁.1.card = 1)) with ⟨hu2, ha1, ha2⟩ | ⟨hu2, hb1, hb2⟩
  · obtain ⟨p₀, q₀, x₁, x₂, _, hp₀, hq₀, hx₁₂, hd₁, hd₂⟩ := pathGraph_doubleStar_pair_dom
      (by omega) π u₀ a₀ a₁ (fun h ↦ by cases e.symm.injective h)
      (e.symm.map_rel_iff.mpr (by decide : (doubleStar 2 2).Adj _ _))
      (e.symm.map_rel_iff.mpr (by decide : (doubleStar 2 2).Adj _ _))
      hu2 ha1 ha2 hu₀_ends.1 hu₀_ends.2
    exact h9 p₀ q₀ x₁ x₂ hp₀ hq₀ hx₁₂ hd₁ hd₂
  · obtain ⟨p₁, q₁, y₁, y₂, _, hp₁, hq₁, hy₁₂, he₁, he₂⟩ := pathGraph_doubleStar_pair_dom
      (by omega) π u₁ b₀ b₁ (fun h ↦ by cases e.symm.injective h)
      (e.symm.map_rel_iff.mpr (by decide : (doubleStar 2 2).Adj _ _))
      (e.symm.map_rel_iff.mpr (by decide : (doubleStar 2 2).Adj _ _))
      hu2 hb1 hb2 hu₁_ends.1 hu₁_ends.2
    exact h9 p₁ q₁ y₁ y₂ hp₁ hq₁ hy₁₂ he₁ he₂

private lemma coalitionNumber_pathGraph_le_five_of_le_nine {k : ℕ} (hk : k ≤ 9) :
    (pathGraph k).coalitionNumber ≤ 5 := by
  classical
  obtain ⟨π, hπ, hcard⟩ := (pathGraph k).exists_isCoalitionPartition_card_eq_coalitionNumber
  rw [← hcard]; by_contra hgt
  have h6 : 6 ≤ π.parts.card := by omega
  have hk6 : 6 ≤ k := h6.trans (π.card_parts_le_card.trans_eq (by simp))
  obtain ⟨i, ⟨e⟩⟩ := isCPGraphFamily_coalitionGraph_pathGraph (by omega) π hπ
  have hcard_cp : ∀ j : Fin 18, Fintype.card (cpGraphFamily j).1 =
      (![1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6] : Fin 18 → ℕ) j :=
    fun j ↦ by fin_cases j <;> rfl
  have h17 : ∀ j : Fin 18,
      6 ≤ (![1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6] : Fin 18 → ℕ) j →
      j = ⟨17, by decide⟩ := by decide
  have hi17 : i = ⟨17, by decide⟩ := h17 i (by
    have hci := (Fintype.card_congr e.toEquiv).trans (hcard_cp i)
    rw [Fintype.card_coe] at hci; omega)
  subst hi17
  let e' : (pathGraph k).coalitionGraph π ≃g doubleStar 2 2 := e
  have hk89 : k = 8 ∨ k = 9 := by
    let u₀ := e'.symm (.inl none); let u₁ := e'.symm (.inr none)
    let a₀ := e'.symm (.inl (some 0)); let a₁ := e'.symm (.inl (some 1))
    let b₀ := e'.symm (.inr (some 0)); let b₁ := e'.symm (.inr (some 1))
    have hsum : u₀.1.card + u₁.1.card + a₀.1.card + a₁.1.card + b₀.1.card + b₁.1.card = k :=
      doubleStar_two_two_sum π e'
    obtain ⟨⟨hu₀_ends, hu₁_ends⟩, _⟩ := doubleStar_ends_of_partition (by omega) π e'
    have : 2 ≤ u₀.1.card := two_le_card_of_both_ends (by omega) π u₀ hu₀_ends.1 hu₀_ends.2
    have : 2 ≤ u₁.1.card := two_le_card_of_both_ends (by omega) π u₁ hu₁_ends.1 hu₁_ends.2
    have hpos : ∀ P : π.parts, 1 ≤ P.1.card := fun P ↦
      Finset.card_pos.mpr (π.nonempty_of_mem_parts P.2)
    have := hpos a₀; have := hpos a₁; have := hpos b₀; have := hpos b₁; omega
  rcases hk89 with rfl | rfl
  · exact not_doubleStar_path8 π e'
  · exact not_doubleStar_path9 π e'

private def isColorCoalPathBool (n m : ℕ) (f : Fin n → Fin m) : Bool :=
  (List.finRange m).all fun j ↦
    (List.finRange n).any (fun x ↦ decide (f x = j)) &&
    (!(List.finRange n).all fun v ↦ decide (f v = j) ||
      (List.finRange n).any fun u ↦ decide (f u = j ∧ (v.val + 1 = u.val ∨ u.val + 1 = v.val))) &&
    (List.finRange m).any fun j' ↦ decide (j' ≠ j) &&
      (List.finRange n).all fun v ↦ decide (f v = j ∨ f v = j') ||
        (List.finRange n).any fun u ↦ decide ((f u = j ∨ f u = j') ∧
          (v.val + 1 = u.val ∨ u.val + 1 = v.val))

private lemma le_coalitionNumber_pathGraph_of_color {n m : ℕ} (f : Fin n → Fin m)
    (hok : isColorCoalPathBool n m f = true) : m ≤ (pathGraph n).coalitionNumber := by
  rw [isColorCoalPathBool, List.all_eq_true] at hok
  have hj_ok : ∀ j : Fin m, _ := fun j ↦ hok j (List.mem_finRange j)
  refine le_coalitionNumber_of_color (pathGraph n) f
    (fun j ↦ by
      have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (hj_ok j)).1).1
      obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h1; exact ⟨x, of_decide_eq_true hx⟩)
    (fun j hdom ↦ by
      have h2 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (hj_ok j)).1).2
      rw [Bool.not_eq_true', List.all_eq_false] at h2
      obtain ⟨v, _, hv⟩ := h2
      rw [Bool.not_eq_true] at hv
      obtain ⟨hv1, hv2⟩ := Bool.or_eq_false_iff.mp hv
      have h1 : f v ≠ j := of_decide_eq_false hv1
      have h2' := List.any_eq_false.mp hv2
      obtain ⟨u, hu, hadj⟩ := hdom v (fun h ↦ h1 (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2)
      exact absurd (decide_eq_true ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2,
        pathGraph_adj.mp hadj⟩) (h2' u (List.mem_finRange u)))
    (fun j ↦ by
      obtain ⟨j', _, hj'⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp (hj_ok j)).2
      obtain ⟨hne, hall⟩ := (Bool.and_eq_true _ _).mp hj'
      refine ⟨j', of_decide_eq_true hne, fun v hv ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hdisj := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hall v (List.mem_finRange v))
      rcases hdisj with h1 | h2
      · exact absurd (of_decide_eq_true h1) hv
      · obtain ⟨u, _, hu⟩ := List.any_eq_true.mp h2; obtain ⟨hfu, hadj⟩ := of_decide_eq_true hu
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩),
          pathGraph_adj.mpr hadj⟩)

/-- Exact coalition number of the path graph $P_n$: $C(P_n) = n$ for $n \le 4$,
$C(P_5) = 4$, $C(P_n) = 5$ for $6 \le n \le 9$, and $C(P_n) = 6$ for $n \ge 10$. -/
theorem coalitionNumber_pathGraph (n : ℕ) :
    (pathGraph n).coalitionNumber =
      if n ≤ 4 then n else if n = 5 then 4 else if n ≤ 9 then 5 else 6 := by
  by_cases hn4 : n ≤ 4
  · simp only [hn4, ↓reduceIte]
    refine le_antisymm ((pathGraph n).coalitionNumber_le_card.trans_eq (by simp)) ?_
    have hbot : ∀ (m : ℕ), (∀ x : Fin m,
        (pathGraph m).IsDominatingSet (({x} : Finset (Fin m)) : Set (Fin m)) ∨
        ∃ y : Fin m, (pathGraph m).IsCoalition (({x} : Finset (Fin m)) : Set (Fin m))
          (({y} : Finset (Fin m)) : Set (Fin m))) →
        m ≤ (pathGraph m).coalitionNumber := fun m hm ↦ by
      have hπ :
          (pathGraph m).IsCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset (Fin m))) :=
        ⟨fun A hA hnA ↦ by
          obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
          rcases hm x with hd | ⟨y, hc⟩
          · exact absurd hd hnA
          · exact ⟨{y}, Finpartition.mem_bot_iff.mpr ⟨y, Finset.mem_univ y, rfl⟩, hc⟩,
         fun A hA _ ↦ by obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp⟩
      simpa [Finpartition.card_bot] using card_le_coalitionNumber_of_isCoalitionPartition hπ
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl
    · omega
    · exact hbot 1 (by decide)
    · exact hbot 2 (by decide)
    · exact hbot 3 (by decide)
    · exact hbot 4 (by decide)
  · simp only [hn4, ↓reduceIte]
    by_cases hn5 : n = 5
    · subst hn5; simp only [↓reduceIte]
      exact le_antisymm coalitionNumber_pathGraph_le_four_of_eq_five
        (le_coalitionNumber_pathGraph_of_color (n := 5) (m := 4)
          (fun i ↦ if h : i.val = 4 then 0 else ⟨i.val, by omega⟩) (by decide))
    · simp only [hn5, ↓reduceIte]
      by_cases hn9 : n ≤ 9
      · simp only [hn9, ↓reduceIte]
        refine le_antisymm (coalitionNumber_pathGraph_le_five_of_le_nine hn9) ?_
        rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) with rfl | rfl | rfl | rfl
        · exact le_coalitionNumber_pathGraph_of_color (n := 6) (m := 5)
            (fun i ↦ if h : i.val = 5 then 0 else ⟨i.val, by omega⟩) (by decide)
        · exact le_coalitionNumber_pathGraph_of_color (n := 7) (m := 5)
            (fun i ↦ if h5 : i.val = 5 then 0 else if h6 : i.val = 6 then 1
              else ⟨i.val, by omega⟩) (by decide)
        · exact le_coalitionNumber_pathGraph_of_color (n := 8) (m := 5)
            (fun i ↦ if h57 : i.val = 5 ∨ i.val = 7 then 0 else if h6 : i.val = 6 then 1
              else ⟨i.val, by omega⟩) (by decide)
        · exact le_coalitionNumber_pathGraph_of_color (n := 9) (m := 5)
            (fun i ↦ if h57 : i.val = 5 ∨ i.val = 7 then 0
              else if h68 : i.val = 6 ∨ i.val = 8 then 1 else ⟨i.val, by omega⟩) (by decide)
      · simp only [hn9, ↓reduceIte]
        exact le_antisymm (coalitionNumber_le_six_pathGraph n)
          (six_le_coalitionNumber_pathGraph_ten_le (by omega))

end PathCoalitionNumber

end Papers.arxiv_2111_08945
