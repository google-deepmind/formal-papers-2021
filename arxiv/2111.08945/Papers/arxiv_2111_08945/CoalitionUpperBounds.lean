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

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# General Degree Upper Bounds on the Coalition Number

Formalizes the general upper bounds on the coalition number $C(G)$ of a finite simple graph $G$
in terms of its minimum degree $\delta = \delta(G)$ and maximum degree $\Delta = \Delta(G)$
from `arXiv:2111.08945v3`, Section 1.1 (`\label{thm:bound1}`, citing Haynes, Hedetniemi,
Hedetniemi, McRae, and Mohan `[coal2]`), under standard Lean axioms:

1. **Unconditional quadratic maximum-degree bound**:
   $4 C(G) \le (\Delta(G) + 3)^2$ (`four_mul_coalitionNumber_le_sq_add_three`) and the equivalent
   integer-division form $C(G) \le (\Delta(G) + 3)^2 / 4$
   (`coalitionNumber_le_sq_add_three_div_four`).
2. **Minimum-and-maximum-degree bound**: whenever $2 \delta(G) < \Delta(G)$,
   $C(G) \le (\delta(G) + 1)(\Delta(G) - \delta(G) + 2)$
   (`coalitionNumber_le_of_two_mul_minDegree_lt_maxDegree`).

## Main declarations

- `four_mul_coalitionNumber_le_sq_add_three`: $4 C(G) \le (\Delta(G) + 3)^2$.
- `coalitionNumber_le_sq_add_three_div_four`: $C(G) \le (\Delta(G) + 3)^2 / 4$.
- `coalitionNumber_le_of_two_mul_minDegree_lt_maxDegree`:
  $2 \delta(G) < \Delta(G) \implies C(G) \le (\delta(G) + 1)(\Delta(G) - \delta(G) + 2)$.

## Source correspondence

Corresponds to `coalition-31-October-2022-R2.tex`, Section 1.1:
- `\label{thm:bound1}` (a) (citing Haynes–Hedetniemi–Hedetniemi–McRae–Mohan `[coal2]`):
  `four_mul_coalitionNumber_le_sq_add_three` and `coalitionNumber_le_sq_add_three_div_four`.
- `\label{thm:bound1}` (b) (citing Haynes–Hedetniemi–Hedetniemi–McRae–Mohan `[coal2]`):
  `coalitionNumber_le_of_two_mul_minDegree_lt_maxDegree`.

## Formalization Notes

None in the results formalized in this module; see `README.md#formalization-notes` for
source discrepancies in Section 4.
-/

public section

namespace Papers.arxiv_2111_08945

open SimpleGraph

section CoalitionUpperBounds

private noncomputable def closedNbhdParts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) (v : V) :
    Finset π.parts := by
  classical
  exact Finset.univ.filter fun Q : π.parts ↦ ¬ Disjoint Q.1 (G.closedNeighborFinset v)

private lemma mem_closedNbhdParts_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) (v : V) (Q : π.parts) :
    Q ∈ closedNbhdParts G π v ↔ ¬ Disjoint Q.1 (G.closedNeighborFinset v) := by
  classical simp [closedNbhdParts]

private lemma card_closedNbhdParts_le_degree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V)) (v : V) :
    (closedNbhdParts G π v).card ≤ G.degree v + 1 := by
  classical
  let g : G.closedNeighborFinset v → π.parts :=
    fun x ↦ ⟨π.part x.1, π.part_mem.mpr (Finset.mem_univ x.1)⟩
  have hsub : closedNbhdParts G π v ⊆ (G.closedNeighborFinset v).attach.image g := by
    intro Q hQ
    rw [mem_closedNbhdParts_iff, Finset.not_disjoint_iff] at hQ
    obtain ⟨x, hxQ, hxv⟩ := hQ
    exact Finset.mem_image.mpr ⟨⟨x, hxv⟩, Finset.mem_attach _ _,
      Subtype.ext (π.part_eq_of_mem Q.2 hxQ)⟩
  have h1 : (closedNbhdParts G π v).card ≤ (G.closedNeighborFinset v).card :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_attach)
  have h2 : (G.closedNeighborFinset v).card ≤ G.degree v + 1 := by
    rw [G.closedNeighborFinset_def v]
    exact (Finset.card_insert_le v (G.neighborFinset v)).trans_eq
      (by rw [G.card_neighborFinset_eq_degree])
  exact h1.trans h2

private lemma card_closedNbhdParts_le_maxDegree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V)) (v : V) :
    (closedNbhdParts G π v).card ≤ G.maxDegree + 1 :=
  (card_closedNbhdParts_le_degree_add_one G π v).trans
    (Nat.add_le_add_right (G.degree_le_maxDegree v) 1)

private lemma adj_mem_closedNbhdParts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)} {v : V} {P Q : π.parts}
    (hdisj : Disjoint P.1 (G.closedNeighborFinset v))
    (hadj : (G.coalitionGraph π).Adj P Q) : Q ∈ closedNbhdParts G π v := by
  rw [coalitionGraph_adj_iff, isCoalition_iff] at hadj
  rw [mem_closedNbhdParts_iff, Finset.not_disjoint_iff]
  by_cases hv : v ∈ (P.1 : Set V) ∪ (Q.1 : Set V)
  · rcases hv with hvP | hvQ
    · exact absurd (Finset.disjoint_left.mp hdisj hvP (G.self_mem_closedNeighborFinset v)) id
    · exact ⟨v, hvQ, G.self_mem_closedNeighborFinset v⟩
  · obtain ⟨w, hw, hadjvw⟩ := hadj.2.2.2 v hv
    have hwN : w ∈ G.closedNeighborFinset v :=
      (G.mem_closedNeighborFinset v w).mpr (Or.inr hadjvw)
    rcases hw with hwP | hwQ
    · exact absurd (Finset.disjoint_left.mp hdisj hwP hwN) id
    · exact ⟨w, hwQ, hwN⟩

private lemma exists_disjoint_closedNeighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V} (hD : ¬ G.IsDominatingSet (D : Set V)) :
    ∃ v : V, Disjoint D (G.closedNeighborFinset v) := by
  rw [isDominatingSet_iff] at hD
  push Not at hD
  obtain ⟨v, hvD, hvn⟩ := hD
  refine ⟨v, Finset.disjoint_right.mpr fun w hw hmem ↦ ?_⟩
  rcases (G.mem_closedNeighborFinset v w).mp hw with rfl | hadj
  · exact hvD hmem
  · exact hvn w hmem hadj

private lemma card_parts_le_maxDegree_add_one_of_dom {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π)
    (hdom : ∃ P ∈ π.parts, G.IsDominatingSet (P : Set V)) :
    π.parts.card ≤ G.maxDegree + 1 := by
  obtain ⟨P, hP, hPdom⟩ := hdom
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (hπ.2 P hP hPdom)
  have huniv : Finset.univ = G.closedNeighborFinset u := by
    ext w
    simp only [Finset.mem_univ, G.mem_closedNeighborFinset, true_iff]
    by_cases hwu : w = u
    · exact Or.inl hwu
    · obtain ⟨z, hz, hadj⟩ := hPdom w (by simpa using hwu)
      exact Or.inr ((by simpa using hz : z = u) ▸ hadj.symm)
  have hcardV : Fintype.card V ≤ G.maxDegree + 1 := by
    rw [← Finset.card_univ, huniv, G.closedNeighborFinset_def u]
    exact (Finset.card_insert_le u (G.neighborFinset u)).trans
      (by
        rw [G.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (G.degree_le_maxDegree u) 1)
  exact (π.card_parts_le_card.trans_eq Finset.card_univ).trans hcardV

private lemma sum_fiber_card_eq {α β : Type*} [DecidableEq β]
    (I : Finset α) (f : α → β) :
    ∑ b ∈ I.image f, (I.filter fun a ↦ f a = b).card = I.card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨_, _, haI, _⟩ ↦ haI, fun haI ↦ ⟨f a, ⟨a, haI, rfl⟩, haI, rfl⟩⟩
  · intro b₁ _ b₂ _ hne
    exact Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
      hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)

private lemma exists_rep_finset {α : Type*} [DecidableEq α]
    {S I A : Finset α} {f : α → α} {U : α → Finset α}
    (hIS : Disjoint S I) (hAS : A ⊆ S) (hAeq : A = I.image f)
    (hother_sub : ∀ Q ∈ A, ∀ Q' ∈ A, Q' ∉ U Q → I.filter (fun P ↦ f P = Q') ⊆ U Q)
    {Q : α} (hQ : Q ∈ A) (A' : Finset α) (hA'_sub : A' ⊆ A) :
    ∃ R : Finset α, R.card = A'.card ∧ R ⊆ U Q ∧
      ∀ z ∈ R, z ∈ A' ∨ ∃ X ∈ A', z ∈ I.filter (fun P ↦ f P = X) := by
  let B : α → Finset α := fun X ↦ I.filter fun P ↦ f P = X
  have hB_ne : ∀ X ∈ A, (B X).Nonempty := by
    intro X hX
    rw [hAeq, Finset.mem_image] at hX
    obtain ⟨P, hPI, hPf⟩ := hX
    exact ⟨P, Finset.mem_filter.mpr ⟨hPI, hPf⟩⟩
  have hrep_ex : ∀ X : α, ∃ y : α, X ∈ A' → y ∈ U Q ∧ (y = X ∨ y ∈ B X) := by
    intro X
    by_cases hX : X ∈ A'
    · by_cases hXUQ : X ∈ U Q
      · exact ⟨X, fun _ ↦ ⟨hXUQ, Or.inl rfl⟩⟩
      · have hXA : X ∈ A := hA'_sub hX
        have hch : (hB_ne X hXA).choose ∈ B X := (hB_ne X hXA).choose_spec
        exact ⟨(hB_ne X hXA).choose, fun _ ↦ ⟨hother_sub Q hQ X hXA hXUQ hch, Or.inr hch⟩⟩
    · exact ⟨X, fun h ↦ absurd h hX⟩
  let rep : α → α := fun X ↦ (hrep_ex X).choose
  have hrep_prop : ∀ X ∈ A', rep X ∈ U Q ∧ (rep X = X ∨ rep X ∈ B X) :=
    fun X hX ↦ (hrep_ex X).choose_spec hX
  have hrep_inj : Set.InjOn rep (A' : Set α) := by
    intro X₁ hX₁ X₂ hX₂ heq
    rw [Finset.mem_coe] at hX₁ hX₂
    rcases (hrep_prop X₁ hX₁).2 with h1 | h1 <;>
      rcases (hrep_prop X₂ hX₂).2 with h2 | h2
    · exact h1.symm.trans (heq.trans h2)
    · exact absurd (heq ▸ (Finset.mem_filter.mp h2).1)
        (Finset.disjoint_left.mp hIS (h1.symm ▸ hAS (hA'_sub hX₁)))
    · exact absurd (heq.symm ▸ (Finset.mem_filter.mp h1).1)
        (Finset.disjoint_left.mp hIS (h2.symm ▸ hAS (hA'_sub hX₂)))
    · exact (Finset.mem_filter.mp h1).2.symm.trans
        ((congrArg f heq).trans (Finset.mem_filter.mp h2).2)
  refine ⟨A'.image rep, Finset.card_image_of_injOn hrep_inj, ?_, ?_⟩
  · intro z hz
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hz
    exact (hrep_prop X hX).1
  · intro z hz
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hz
    rcases (hrep_prop X hX).2 with heq | hmem
    · exact Or.inl (heq.symm ▸ hX)
    · exact Or.inr ⟨X, hX, hmem⟩

private lemma fiber_packing_extra {α : Type*} [DecidableEq α]
    {S I A C : Finset α} {f : α → α} {U : α → Finset α} {d : ℕ}
    (hIS : Disjoint S I) (hAS : A ⊆ S) (hAeq : A = I.image f)
    (hCS : C ⊆ S) (hCA : Disjoint C A)
    (hU_card : ∀ Q ∈ A, (U Q).card ≤ d + 1)
    (hB_sub : ∀ Q ∈ A, I.filter (fun P ↦ f P = Q) ⊆ U Q)
    (hother_sub : ∀ Q ∈ A, ∀ Q' ∈ A, Q' ∉ U Q → I.filter (fun P ↦ f P = Q') ⊆ U Q)
    {Q : α} (hQ : Q ∈ A) (A' : Finset α) (hA'_sub : A' ⊆ A.erase Q)
    (E : Finset α) (hE_sub : E ⊆ U Q)
    (hE_disj_B : Disjoint (I.filter fun P ↦ f P = Q) E)
    (hE_disj_C : Disjoint (C ∩ U Q) E)
    (hE_disj_A' : Disjoint A' E)
    (hE_disj_fib : ∀ X ∈ A', Disjoint (I.filter fun P ↦ f P = X) E) :
    (I.filter fun P ↦ f P = Q).card + (C ∩ U Q).card + A'.card + E.card ≤ d + 1 := by
  let B : α → Finset α := fun X ↦ I.filter fun P ↦ f P = X
  have hA'_A : A' ⊆ A := hA'_sub.trans (Finset.erase_subset Q A)
  obtain ⟨R, hR_card, hR_sub, hR_mem⟩ :=
    exists_rep_finset hIS hAS hAeq hother_sub hQ A' hA'_A
  have hd_BC : Disjoint (B Q) (C ∩ U Q) :=
    Finset.disjoint_left.mpr fun z hzB hzCU ↦
      Finset.disjoint_left.mp hIS (hCS (Finset.mem_inter.mp hzCU).1)
        (Finset.mem_filter.mp hzB).1
  have hd_BR : Disjoint (B Q) R := by
    refine Finset.disjoint_left.mpr fun z hzB hzR ↦ ?_
    rcases hR_mem z hzR with hzA' | ⟨X, hX, hzBX⟩
    · exact Finset.disjoint_left.mp hIS (hAS (hA'_A hzA')) (Finset.mem_filter.mp hzB).1
    · exact (Finset.mem_erase.mp (hA'_sub hX)).1
        ((Finset.mem_filter.mp hzBX).2.symm.trans (Finset.mem_filter.mp hzB).2)
  have hd_CR : Disjoint (C ∩ U Q) R := by
    refine Finset.disjoint_left.mpr fun z hzCU hzR ↦ ?_
    have hzC : z ∈ C := (Finset.mem_inter.mp hzCU).1
    rcases hR_mem z hzR with hzA' | ⟨_, _, hzBX⟩
    · exact Finset.disjoint_left.mp hCA hzC (hA'_A hzA')
    · exact Finset.disjoint_left.mp hIS (hCS hzC) (Finset.mem_filter.mp hzBX).1
  have hd_RE : Disjoint R E := by
    refine Finset.disjoint_left.mpr fun z hzR hzE ↦ ?_
    rcases hR_mem z hzR with hzA' | ⟨X, hX, hzBX⟩
    · exact Finset.disjoint_left.mp hE_disj_A' hzA' hzE
    · exact Finset.disjoint_left.mp (hE_disj_fib X hX) hzBX hzE
  have hunion_sub : B Q ∪ (C ∩ U Q) ∪ R ∪ E ⊆ U Q :=
    Finset.union_subset
      (Finset.union_subset (Finset.union_subset (hB_sub Q hQ) Finset.inter_subset_right) hR_sub)
      hE_sub
  have hcard_u :
      (B Q ∪ (C ∩ U Q) ∪ R ∪ E).card =
        (B Q).card + (C ∩ U Q).card + A'.card + E.card := by
    rw [Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hE_disj_B, hE_disj_C⟩, hd_RE⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_BR, hd_CR⟩),
      Finset.card_union_of_disjoint hd_BC, hR_card]
  exact (hcard_u ▸ Finset.card_le_card hunion_sub).trans (hU_card Q hQ)

private lemma fiber_packing_bound {α : Type*} [DecidableEq α]
    {S I A C : Finset α} {f : α → α} {U : α → Finset α} {d : ℕ}
    (hIS : Disjoint S I) (hAS : A ⊆ S) (hAeq : A = I.image f)
    (hCS : C ⊆ S) (hCA : Disjoint C A)
    (hU_card : ∀ Q ∈ A, (U Q).card ≤ d + 1)
    (hB_sub : ∀ Q ∈ A, I.filter (fun P ↦ f P = Q) ⊆ U Q)
    (hother_sub : ∀ Q ∈ A, ∀ Q' ∈ A, Q' ∉ U Q → I.filter (fun P ↦ f P = Q') ⊆ U Q)
    {Q : α} (hQ : Q ∈ A) :
    (I.filter fun P ↦ f P = Q).card + (C ∩ U Q).card ≤ d + 2 - A.card := by
  have hle := fiber_packing_extra hIS hAS hAeq hCS hCA hU_card hB_sub hother_sub hQ
    (A.erase Q) Finset.Subset.rfl ∅ (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (Finset.disjoint_empty_right _) (fun _ _ ↦ Finset.disjoint_empty_right _)
  rw [Finset.card_erase_of_mem hQ, Finset.card_empty, add_zero] at hle
  have hm_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨Q, hQ⟩
  omega

private lemma nat_four_mul_prod_le_sq (m d : ℕ) (hm : m ≤ d + 3) :
    4 * (m * (d + 3 - m)) ≤ (d + 3) ^ 2 := by
  zify [hm]
  nlinarith [sq_nonneg (2 * (m : ℤ) - ((d : ℤ) + 3))]

private lemma nat_four_mul_shifted_le_sq (m d : ℕ) (hm : m ≤ d + 1) :
    4 * ((d + 2) + m * (d + 1 - m)) ≤ (d + 3) ^ 2 := by
  zify [hm]
  nlinarith [sq_nonneg (2 * (m : ℤ) - ((d : ℤ) + 1))]

/-- Shared non-dominating large-complement bound: if no part of `π` dominates `G` and `v` is a
vertex whose closed-neighborhood part set `S` has complement `I` of size `> Δ(G) + 1`, then
both `4 |π| ≤ (Δ(G) + 3)²` and `|π| ≤ |S| + m (Δ(G) + 2 - m)` for some `1 ≤ m ≤ |S|`. -/
private lemma card_parts_bounds_of_large_complement {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π)
    (hdom : ∀ P ∈ π.parts, ¬ G.IsDominatingSet (P : Set V))
    (v : V) (S I : Finset π.parts) (hS : S = closedNbhdParts G π v) (hI : I = Finset.univ \ S)
    (hI_large : G.maxDegree + 1 < I.card) :
    4 * π.parts.card ≤ (G.maxDegree + 3) ^ 2 ∧
      ∃ m : ℕ, m ≤ S.card ∧ π.parts.card ≤ S.card + m * (G.maxDegree + 2 - m) := by
  classical
  let d := G.maxDegree
  have hd_eq : G.maxDegree = d := rfl
  let CG := G.coalitionGraph π
  have hIS : Disjoint S I := hI ▸ disjoint_sdiff_self_right
  have hsplit : π.parts.card = S.card + I.card := by
    rw [← Fintype.card_coe π.parts, ← Finset.card_univ,
      ← Finset.card_union_of_disjoint hIS, hI,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hk_le : S.card ≤ d + 1 := hS ▸ card_closedNbhdParts_le_maxDegree_add_one G π v
  have hI_partner : ∀ P : π.parts, ∃ Q : π.parts, P ∈ I → Q ∈ S ∧ CG.Adj P Q := by
    intro P
    by_cases hP : P ∈ I
    · have hPnotS : P ∉ S := (Finset.mem_sdiff.mp (hI ▸ hP)).2
      rw [hS, mem_closedNbhdParts_iff, not_not] at hPnotS
      obtain ⟨B, hB, hcoal⟩ := hπ.1 P.1 P.2 (hdom P.1 P.2)
      exact ⟨⟨B, hB⟩, fun _ ↦ ⟨hS ▸ adj_mem_closedNbhdParts hPnotS hcoal, hcoal⟩⟩
    · exact ⟨P, fun h ↦ absurd h hP⟩
  let f : π.parts → π.parts := fun P ↦ (hI_partner P).choose
  have hf_mem : ∀ P ∈ I, f P ∈ S := fun P hP ↦ ((hI_partner P).choose_spec hP).1
  have hf_adj : ∀ P ∈ I, CG.Adj P (f P) := fun P hP ↦ ((hI_partner P).choose_spec hP).2
  let A : Finset π.parts := I.image f
  have hAS : A ⊆ S := by
    intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    exact hf_mem P hP
  let m := A.card
  have hm_def : A.card = m := rfl
  have hm_le_k : m ≤ S.card := Finset.card_le_card hAS
  have hm_le_d1 : m ≤ d + 1 := hm_le_k.trans hk_le
  let B : π.parts → Finset π.parts := fun Q ↦ I.filter fun P ↦ f P = Q
  have hI_sum : ∑ Q ∈ A, (B Q).card = I.card := sum_fiber_card_eq I f
  have hw_ex : ∀ Q : π.parts, ∃ w : V, Disjoint Q.1 (G.closedNeighborFinset w) :=
    fun Q ↦ exists_disjoint_closedNeighbor (hdom Q.1 Q.2)
  let w : π.parts → V := fun Q ↦ (hw_ex Q).choose
  have hw_disj : ∀ Q : π.parts, Disjoint Q.1 (G.closedNeighborFinset (w Q)) :=
    fun Q ↦ (hw_ex Q).choose_spec
  let U : π.parts → Finset π.parts := fun Q ↦ closedNbhdParts G π (w Q)
  have hU_card : ∀ Q ∈ A, (U Q).card ≤ d + 1 :=
    fun Q _ ↦ card_closedNbhdParts_le_maxDegree_add_one G π (w Q)
  have hQ_not_UQ : ∀ Q ∈ A, Q ∉ U Q := by
    intro Q _
    rw [mem_closedNbhdParts_iff, not_not]
    exact hw_disj Q
  have hB_sub : ∀ Q ∈ A, B Q ⊆ U Q := by
    intro Q _ P hP
    obtain ⟨hPI, hfP⟩ := Finset.mem_filter.mp hP
    exact adj_mem_closedNbhdParts (hw_disj Q) ((hfP ▸ hf_adj P hPI).symm)
  have hother_sub : ∀ Q ∈ A, ∀ Q' ∈ A, Q' ∉ U Q → B Q' ⊆ U Q := by
    intro Q _ Q' _ hQ'not P hP
    obtain ⟨hPI, hfP⟩ := Finset.mem_filter.mp hP
    rw [mem_closedNbhdParts_iff, not_not] at hQ'not
    exact adj_mem_closedNbhdParts hQ'not ((hfP ▸ hf_adj P hPI).symm)
  let C : Finset π.parts := S \ A
  have hCS : C ⊆ S := Finset.sdiff_subset
  have hCA : Disjoint C A := disjoint_sdiff_self_left
  have hpack : ∀ Q ∈ A, (B Q).card + (C ∩ U Q).card ≤ d + 2 - m := fun Q hQ ↦
    fiber_packing_bound hIS hAS rfl hCS hCA hU_card hB_sub hother_sub hQ
  have hB_le : ∀ Q ∈ A, (B Q).card ≤ d + 2 - m := fun Q hQ ↦ by
    have hp := hpack Q hQ
    omega
  have hI_le_simple : I.card ≤ m * (d + 2 - m) := by
    rw [← hI_sum]
    exact (Finset.sum_le_sum hB_le).trans_eq (by simp [m])
  refine ⟨?_, m, hm_le_k, by rw [hd_eq]; omega⟩
  have hm_ge_two : 2 ≤ m := by
    by_contra hm2
    rcases (by omega : m = 0 ∨ m = 1) with hm0 | hm1
    · have hA_emp : A = ∅ := Finset.card_eq_zero.mp hm0
      have hI_zero : I.card = 0 := by rw [← hI_sum, hA_emp]; simp
      omega
    · obtain ⟨Q₀, hA_eq⟩ := Finset.card_eq_one.mp hm1
      have hQ₀A : Q₀ ∈ A := by simp [hA_eq]
      have hBQ₀ : (B Q₀).card ≤ d + 1 :=
        (Finset.card_le_card (hB_sub Q₀ hQ₀A)).trans (hU_card Q₀ hQ₀A)
      have hI_le : I.card ≤ d + 1 := by
        rw [← hI_sum, hA_eq, Finset.sum_singleton]
        exact hBQ₀
      omega
  have hS_split : S.card = m + C.card := by
    dsimp only [m, C]
    rw [← Finset.card_union_of_disjoint hCA.symm, Finset.union_sdiff_of_subset hAS]
  let C₁ : Finset π.parts := C.filter fun X ↦ ∃ Q ∈ A, X ∈ U Q
  let C₀ : Finset π.parts := C \ C₁
  have hC_split : C.card = C₁.card + C₀.card := by
    dsimp only [C₀]
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hC₁_biUnion : C₁ ⊆ A.biUnion fun Q ↦ C ∩ U Q := by
    intro X hX
    obtain ⟨hXC, Q, hQA, hXUQ⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_biUnion.mpr ⟨Q, hQA, Finset.mem_inter.mpr ⟨hXC, hXUQ⟩⟩
  have hC₁_le_sum : C₁.card ≤ ∑ Q ∈ A, (C ∩ U Q).card :=
    (Finset.card_le_card hC₁_biUnion).trans Finset.card_biUnion_le
  have hsum_pack :
      (∑ Q ∈ A, (B Q).card) + ∑ Q ∈ A, (C ∩ U Q).card ≤ m * (d + 2 - m) := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum hpack).trans_eq (by simp [m])
  by_cases hC₀_emp : C₀ = ∅
  · have hC₀_zero : C₀.card = 0 := by simp [hC₀_emp]
    have htot : π.parts.card ≤ m * (d + 3 - m) := by
      have hmul_id : m * (d + 3 - m) = m + m * (d + 2 - m) := by
        zify [(by omega : m ≤ d + 2), (by omega : m ≤ d + 3)]
        ring
      omega
    exact (Nat.mul_le_mul_left 4 htot).trans (nat_four_mul_prod_le_sq m d (by omega))
  · obtain ⟨X₀, hX₀⟩ := Finset.nonempty_iff_ne_empty.mpr hC₀_emp
    have hC₀_pos : 1 ≤ C₀.card := Finset.card_pos.mpr ⟨X₀, hX₀⟩
    have hX₀C : X₀ ∈ C := (Finset.mem_sdiff.mp hX₀).1
    have hX₀notC₁ : X₀ ∉ C₁ := (Finset.mem_sdiff.mp hX₀).2
    have hX₀_not_U : ∀ Q ∈ A, X₀ ∉ U Q :=
      fun Q hQ hmem ↦ hX₀notC₁ (Finset.mem_filter.mpr ⟨hX₀C, Q, hQ, hmem⟩)
    obtain ⟨Z_set, hZ_mem, hZ_coal⟩ := hπ.1 X₀.1 X₀.2 (hdom X₀.1 X₀.2)
    let Z : π.parts := ⟨Z_set, hZ_mem⟩
    have hXZ_adj : CG.Adj X₀ Z := hZ_coal
    have hZ_in_UQ : ∀ Q ∈ A, Z ∈ U Q := by
      intro Q hQ
      have hdisjX : Disjoint X₀.1 (G.closedNeighborFinset (w Q)) := by
        have hn := hX₀_not_U Q hQ
        rwa [mem_closedNbhdParts_iff, not_not] at hn
      exact adj_mem_closedNbhdParts hdisjX hXZ_adj
    have hZ_not_A : Z ∉ A := fun hZA ↦ hQ_not_UQ Z hZA (hZ_in_UQ Z hZA)
    by_cases hZS : Z ∈ S
    · have hZC : Z ∈ C := Finset.mem_sdiff.mpr ⟨hZS, hZ_not_A⟩
      obtain ⟨Q₀, hQ₀A⟩ := Finset.card_pos.mp (by omega : 0 < m)
      have hZC₁ : Z ∈ C₁ := Finset.mem_filter.mpr ⟨hZC, Q₀, hQ₀A, hZ_in_UQ Q₀ hQ₀A⟩
      have hC₁_erase_sub : C₁.erase Z ⊆ A.biUnion fun Q ↦ (C ∩ U Q).erase Z := by
        intro X hX
        obtain ⟨hXZ, hXC₁⟩ := Finset.mem_erase.mp hX
        obtain ⟨hXC, Q, hQA, hXUQ⟩ := Finset.mem_filter.mp hXC₁
        exact Finset.mem_biUnion.mpr
          ⟨Q, hQA, Finset.mem_erase.mpr ⟨hXZ, Finset.mem_inter.mpr ⟨hXC, hXUQ⟩⟩⟩
      have herase_le : (C₁.erase Z).card ≤ ∑ Q ∈ A, ((C ∩ U Q).erase Z).card :=
        (Finset.card_le_card hC₁_erase_sub).trans Finset.card_biUnion_le
      have hZ_in_CU : ∀ Q ∈ A, Z ∈ C ∩ U Q :=
        fun Q hQ ↦ Finset.mem_inter.mpr ⟨hZC, hZ_in_UQ Q hQ⟩
      have hsum_erase :
          (∑ Q ∈ A, ((C ∩ U Q).erase Z).card) + m = ∑ Q ∈ A, (C ∩ U Q).card := by
        have h1 : ∑ Q ∈ A, (((C ∩ U Q).erase Z).card + 1) = ∑ Q ∈ A, (C ∩ U Q).card :=
          Finset.sum_congr rfl fun Q hQ ↦ Finset.card_erase_add_one (hZ_in_CU Q hQ)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
        exact h1
      have hC₁_improved : C₁.card + (m - 1) ≤ ∑ Q ∈ A, (C ∩ U Q).card := by
        have hc1 := Finset.card_erase_add_one hZC₁
        omega
      have htot : π.parts.card ≤ (d + 2) + m * (d + 1 - m) := by
        have hmul_id : m * (d + 2 - m) = m + m * (d + 1 - m) := by
          zify [hm_le_d1, (by omega : m ≤ d + 2)]
          ring
        omega
      exact (Nat.mul_le_mul_left 4 htot).trans (nat_four_mul_shifted_le_sq m d hm_le_d1)
    · have hZI : Z ∈ I := hI.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ Z, hZS⟩
      let Qstar := f Z
      have hQstarA : Qstar ∈ A := Finset.mem_image_of_mem f hZI
      by_cases hex_non : ∃ Q ∈ A.erase Qstar, Qstar ∉ U Q
      · obtain ⟨Q₀, hQ₀_er, hQstar_not⟩ := hex_non
        have hQ₀A : Q₀ ∈ A := Finset.mem_of_mem_erase hQ₀_er
        have hQ₀_ne : Q₀ ≠ Qstar := (Finset.mem_erase.mp hQ₀_er).1
        let A'' := (A.erase Q₀).erase Qstar
        have hA''_card : A''.card = m - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hQ₀_ne.symm, hQstarA⟩),
            Finset.card_erase_of_mem hQ₀A, hm_def]
          omega
        have hcomb_Q₀ :
            (B Q₀).card + (B Qstar).card + (C ∩ U Q₀).card ≤ d + 3 - m := by
          have hle := fiber_packing_extra hIS hAS rfl hCS hCA hU_card hB_sub hother_sub hQ₀A
            A'' (Finset.erase_subset Qstar _) (B Qstar)
            (hother_sub Q₀ hQ₀A Qstar hQstarA hQstar_not)
            (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ hQ₀_ne
              ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2))
            (Finset.disjoint_left.mpr fun z hzCU hzB ↦
              Finset.disjoint_left.mp hIS (hCS (Finset.mem_inter.mp hzCU).1)
                (Finset.mem_filter.mp hzB).1)
            (Finset.disjoint_left.mpr fun z hzA'' hzB ↦
              Finset.disjoint_left.mp hIS
                (hAS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzA'')))
                (Finset.mem_filter.mp hzB).1)
            (fun X hX ↦ Finset.disjoint_left.mpr fun z hz1 hz2 ↦
              (Finset.mem_erase.mp hX).1
                ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2))
          dsimp only [B] at hle ⊢
          rw [hA''_card] at hle
          omega
        have hC₁_split :
            C₁ ⊆ (C ∩ U Qstar) ∪ ((A.erase Qstar).biUnion fun Q ↦ C ∩ U Q) := by
          intro X hX
          obtain ⟨hXC, Q, hQA, hXUQ⟩ := Finset.mem_filter.mp hX
          by_cases hQQ : Q = Qstar
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hXC, hQQ ▸ hXUQ⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨Q, Finset.mem_erase.mpr ⟨hQQ, hQA⟩, Finset.mem_inter.mpr ⟨hXC, hXUQ⟩⟩)
        have hC₁_le_er :
            C₁.card ≤ (C ∩ U Qstar).card + ∑ Q ∈ A.erase Qstar, (C ∩ U Q).card :=
          (Finset.card_le_card hC₁_split).trans
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left Finset.card_biUnion_le _))
        have hCU_Qs_le_C₁ : (C ∩ U Qstar).card ≤ C₁.card :=
          Finset.card_le_card fun X hX ↦
            Finset.mem_filter.mpr
              ⟨(Finset.mem_inter.mp hX).1, Qstar, hQstarA, (Finset.mem_inter.mp hX).2⟩
        have hA''_sub : A'' ⊆ A :=
          (Finset.erase_subset Qstar _).trans (Finset.erase_subset Q₀ A)
        have hsum_A'' :
            ∑ Q ∈ A'', ((B Q).card + (C ∩ U Q).card) ≤ (m - 2) * (d + 2 - m) :=
          (Finset.sum_le_sum fun Q hQ ↦ hpack Q (hA''_sub hQ)).trans_eq (by simp [hA''_card])
        have hA''_eq : (A.erase Qstar).erase Q₀ = A'' := Finset.erase_right_comm
        have hsum_B_C_er :
            I.card + ∑ Q ∈ A.erase Qstar, (C ∩ U Q).card =
              ((B Q₀).card + (B Qstar).card + (C ∩ U Q₀).card) +
                ∑ Q ∈ A'', ((B Q).card + (C ∩ U Q).card) := by
          rw [← hI_sum, ← Finset.add_sum_erase A _ hQstarA,
            ← Finset.add_sum_erase (A.erase Qstar) _ hQ₀_er,
            ← Finset.add_sum_erase (A.erase Qstar) _ hQ₀_er, hA''_eq, Finset.sum_add_distrib]
          omega
        have htot : π.parts.card ≤ m * (d + 3 - m) := by
          have hid : (d + 1) + ((d + 3 - m) + (m - 2) * (d + 2 - m)) = m * (d + 3 - m) := by
            zify [hm_ge_two, (by omega : m ≤ d + 2), (by omega : m ≤ d + 3)]
            ring
          omega
        exact (Nat.mul_le_mul_left 4 htot).trans (nat_four_mul_prod_le_sq m d (by omega))
      · push Not at hex_non
        have hpack_er : ∀ Q ∈ A.erase Qstar, (B Q).card + (C ∩ U Q).card ≤ d + 1 - m := by
          intro Q hQ_er
          have hQA : Q ∈ A := Finset.mem_of_mem_erase hQ_er
          have hQ_ne : Q ≠ Qstar := (Finset.mem_erase.mp hQ_er).1
          let A'' := (A.erase Q).erase Qstar
          have hA''_card : A''.card = m - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hQ_ne.symm, hQstarA⟩),
              Finset.card_erase_of_mem hQA, hm_def]
            omega
          have hQs_ne_Z : Qstar ≠ Z := fun hEq ↦
            Finset.disjoint_left.mp hIS (hAS hQstarA) (hEq ▸ hZI)
          have hle := fiber_packing_extra hIS hAS rfl hCS hCA hU_card hB_sub hother_sub hQA
            A'' (Finset.erase_subset Qstar _) ({Qstar, Z} : Finset π.parts)
            (fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hxZ
              · exact hex_non Q hQ_er
              · exact (Finset.mem_singleton.mp hxZ) ▸ hZ_in_UQ Q hQA)
            (Finset.disjoint_right.mpr fun x hx hBQ ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hxZ
              · exact Finset.disjoint_left.mp hIS (hAS hQstarA) (Finset.mem_filter.mp hBQ).1
              · rw [Finset.mem_singleton.mp hxZ] at hBQ
                exact hQ_ne (Finset.mem_filter.mp hBQ).2.symm)
            (Finset.disjoint_right.mpr fun x hx hCU ↦ by
              have hxC : x ∈ C := (Finset.mem_inter.mp hCU).1
              rcases Finset.mem_insert.mp hx with rfl | hxZ
              · exact Finset.disjoint_left.mp hCA hxC hQstarA
              · exact Finset.disjoint_left.mp hIS (hCS hxC)
                  ((Finset.mem_singleton.mp hxZ) ▸ hZI))
            (Finset.disjoint_right.mpr fun x hx hA'' ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hxZ
              · exact (Finset.mem_erase.mp hA'').1 rfl
              · exact Finset.disjoint_left.mp hIS
                  (hAS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA'')))
                  ((Finset.mem_singleton.mp hxZ) ▸ hZI))
            (fun X hX ↦ Finset.disjoint_right.mpr fun x hx hBX ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hxZ
              · exact Finset.disjoint_left.mp hIS (hAS hQstarA) (Finset.mem_filter.mp hBX).1
              · rw [Finset.mem_singleton.mp hxZ] at hBX
                exact (Finset.mem_erase.mp hX).1 (Finset.mem_filter.mp hBX).2.symm)
          dsimp only [B] at hle ⊢
          rw [hA''_card, Finset.card_pair hQs_ne_Z] at hle
          omega
        have hsum_er :
            ∑ Q ∈ A.erase Qstar, ((B Q).card + (C ∩ U Q).card) ≤ (m - 1) * (d + 1 - m) := by
          have her_card : (A.erase Qstar).card = m - 1 := Finset.card_erase_of_mem hQstarA
          exact (Finset.sum_le_sum hpack_er).trans_eq (by simp [her_card])
        have hsum_imp :
            (∑ Q ∈ A, (B Q).card) + ∑ Q ∈ A, (C ∩ U Q).card ≤
              (d + 2 - m) + (m - 1) * (d + 1 - m) := by
          rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase A _ hQstarA]
          exact Nat.add_le_add (hpack Qstar hQstarA) hsum_er
        have htot : π.parts.card ≤ (d + 2) + m * (d + 1 - m) := by
          have hid : (d + 2 - m) + (m - 1) * (d + 1 - m) = 1 + m * (d + 1 - m) := by
            zify [(by omega : 1 ≤ m), hm_le_d1, (by omega : m ≤ d + 2)]
            ring
          omega
        exact (Nat.mul_le_mul_left 4 htot).trans (nat_four_mul_shifted_le_sq m d hm_le_d1)

/-- For every finite simple graph $G$, the coalition number satisfies
$4 C(G) \le (\Delta(G) + 3)^2$. -/
theorem four_mul_coalitionNumber_le_sq_add_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * G.coalitionNumber ≤ (G.maxDegree + 3) ^ 2 := by
  classical
  by_cases hV : IsEmpty V
  · have hc0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hle := G.coalitionNumber_le_card
    omega
  have : Nonempty V := not_isEmpty_iff.mp hV
  obtain ⟨π, hπ, hcard⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
  rw [← hcard]
  by_cases hdom : ∃ P ∈ π.parts, G.IsDominatingSet (P : Set V)
  · have hle := card_parts_le_maxDegree_add_one_of_dom hπ hdom
    have h4 : 4 * (G.maxDegree + 1) ≤ (G.maxDegree + 3) ^ 2 := by nlinarith
    exact (Nat.mul_le_mul_left 4 hle).trans h4
  · push Not at hdom
    obtain ⟨v, _⟩ := G.exists_minimal_degree_vertex
    let S : Finset π.parts := closedNbhdParts G π v
    let I : Finset π.parts := Finset.univ \ S
    by_cases hI_small : I.card ≤ G.maxDegree + 1
    · have hsplit : π.parts.card = S.card + I.card := by
        rw [← Fintype.card_coe π.parts, ← Finset.card_univ,
          ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      have hk_le : S.card ≤ G.maxDegree + 1 := card_closedNbhdParts_le_maxDegree_add_one G π v
      have hsum : π.parts.card ≤ (G.maxDegree + 1) + (G.maxDegree + 1) := by omega
      have h4 : 4 * ((G.maxDegree + 1) + (G.maxDegree + 1)) ≤ (G.maxDegree + 3) ^ 2 := by
        zify
        nlinarith [sq_nonneg ((G.maxDegree : ℤ) - 1)]
      exact (Nat.mul_le_mul_left 4 hsum).trans h4
    · exact (card_parts_bounds_of_large_complement hπ hdom v S I rfl rfl (by omega)).1

/-- Integer-division form of the quadratic maximum-degree upper bound on the coalition number:
$C(G) \le (\Delta(G) + 3)^2 / 4$. -/
theorem coalitionNumber_le_sq_add_three_div_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.coalitionNumber ≤ (G.maxDegree + 3) ^ 2 / 4 :=
  (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by linarith [four_mul_coalitionNumber_le_sq_add_three G])

/-- For every finite simple graph $G$ with $2 \delta(G) < \Delta(G)$, the coalition number
satisfies $C(G) \le (\delta(G) + 1)(\Delta(G) - \delta(G) + 2)$. -/
theorem coalitionNumber_le_of_two_mul_minDegree_lt_maxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδΔ : 2 * G.minDegree < G.maxDegree) :
    G.coalitionNumber ≤ (G.minDegree + 1) * (G.maxDegree - G.minDegree + 2) := by
  classical
  by_cases hV : IsEmpty V
  · exfalso
    have : Subsingleton V := inferInstance
    have h1 : G.minDegree = 0 := G.minDegree_of_subsingleton
    have h2 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
    omega
  have : Nonempty V := not_isEmpty_iff.mp hV
  obtain ⟨π, hπ, hcard⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
  rw [← hcard]
  let δ := G.minDegree
  let d := G.maxDegree
  have hd_eq : G.maxDegree = d := rfl
  have hδ_le_d : δ ≤ d := by omega
  by_cases hdom : ∃ P ∈ π.parts, G.IsDominatingSet (P : Set V)
  · have hle := card_parts_le_maxDegree_add_one_of_dom hπ hdom
    have hprod : d + 1 ≤ (δ + 1) * (d - δ + 2) := by
      zify [hδ_le_d]
      have hlt : 2 * (δ : ℤ) < d := by exact_mod_cast hδΔ
      have h0 : (0 : ℤ) ≤ δ := by positivity
      nlinarith
    exact hle.trans hprod
  · push Not at hdom
    obtain ⟨v, hv_min⟩ := G.exists_minimal_degree_vertex
    let S : Finset π.parts := closedNbhdParts G π v
    let I : Finset π.parts := Finset.univ \ S
    have hk_le_δ : S.card ≤ δ + 1 :=
      (card_closedNbhdParts_le_degree_add_one G π v).trans_eq (by rw [hv_min.symm])
    by_cases hI_small : I.card ≤ d + 1
    · have hsplit : π.parts.card = S.card + I.card := by
        rw [← Fintype.card_coe π.parts, ← Finset.card_univ,
          ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      have hsum : π.parts.card ≤ (δ + 1) + (d + 1) := by omega
      have hprod : (δ + 1) + (d + 1) ≤ (δ + 1) * (d - δ + 2) := by
        zify [hδ_le_d]
        have hlt : 2 * (δ : ℤ) < d := by exact_mod_cast hδΔ
        have h0 : (0 : ℤ) ≤ δ := by positivity
        nlinarith
      exact hsum.trans hprod
    · obtain ⟨m, hm_le_k, htot⟩ :=
        (card_parts_bounds_of_large_complement hπ hdom v S I rfl rfl (by rw [hd_eq]; omega)).2
      have hquad : S.card + m * (d + 2 - m) ≤ (δ + 1) * (d - δ + 2) := by
        have hm_le_d2 : m ≤ d + 2 := by omega
        zify [hm_le_d2, hδ_le_d]
        have hm_k : (m : ℤ) ≤ S.card := by exact_mod_cast hm_le_k
        have hk_δ : (S.card : ℤ) ≤ (δ : ℤ) + 1 := by exact_mod_cast hk_le_δ
        have hlt : 2 * (δ : ℤ) < d := by exact_mod_cast hδΔ
        have hm0 : (0 : ℤ) ≤ m := by positivity
        nlinarith
      exact htot.trans hquad

end CoalitionUpperBounds

end Papers.arxiv_2111_08945
