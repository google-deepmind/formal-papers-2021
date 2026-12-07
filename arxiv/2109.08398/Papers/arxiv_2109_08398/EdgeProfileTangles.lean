module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Reinhard Diestel, Christian Elbracht, Joshua Erde, and Maximilian Teegen,
"Duality and tangles of set separations", arXiv:2109.08398 (arXiv:2109.08398v2),
https://arxiv.org/abs/2109.08398. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_08398.EdgeTangles
public import Papers.arxiv_2109_08398.Generalizations

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Edge-to-Vertex and Vertex-to-Edge Regular Profile Transfers (`arXiv:2109.08398v2`, Section 4.3)

Formalizes the regular-profile counterparts of `prop:edges_to_vtx` and `prop:vtx_to_edges` in
Section 4.3 (`sec:generalisations`) of Diestel, Elbracht, Erde, and Teegen (*Duality and tangles
of set separations*, `arXiv:2109.08398v2`) under standard Lean axioms.

## Main declarations

- **Edge-to-vertex profile transfer (`prop:edges_to_vtx_profiles`)**:
  `Papers.arxiv_2109_08398.isRegularProfile_edgeTangleLeft`,
  `Papers.arxiv_2109_08398.isRegularProfile_edgeTangleRight` (with non-isolated
  vertices `∀ x, (leftNeighbors G x).Nonempty` and `∀ y, (rightNeighbors G y).Nonempty`).
- **Vertex-to-edge profile transfer (`prop:vtx_to_edges_profiles`)**:
  `Papers.arxiv_2109_08398.isRegularProfile_leftTangleEdge`,
  `Papers.arxiv_2109_08398.isRegularProfile_rightTangleEdge`,
  `Papers.arxiv_2109_08398.leftTangleEdge_inter_sublevel_three_mul_inter`.
- **Witnesses & sharpness**:
  `Papers.arxiv_2109_08398.isRegularProfile_k44EdgeTangle`,
  `Papers.arxiv_2109_08398.isRegularProfile_k44_edgeToLeft`,
  `Papers.arxiv_2109_08398.sharpness_edges_to_vtx_profiles_isolated_fails`.

## Source correspondence

- `DualityASS.tex` (`arXiv:2109.08398v2`, Section 4.3):
  - ``: `isRegularProfile_edgeTangleLeft`,
    `isRegularProfile_edgeTangleRight`, `sharpness_edges_to_vtx_profiles_isolated_fails`.
  - ``: `isRegularProfile_leftTangleEdge`,
    `isRegularProfile_rightTangleEdge`, `leftTangleEdge_inter_sublevel_three_mul_inter`.
-/

public section

namespace Papers.arxiv_2109_08398

open Combinatorics

/-! ### 1. Bipartite Edge-Order Decomposition and Crossing-Edge Bounds -/

section EdgeOrderDecomposition

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

private theorem sum_left_edgeIncident_inter_ncard [Fintype X] [Finite Y]
    (hG : G ≤ completeBipartiteGraph X Y) (U : Set G.edgeSet) :
    (∑ x : X, (edgeIncident G (.inl x) ∩ U).ncard) = U.ncard := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let S : X → Finset G.edgeSet := fun x ↦
    Finset.univ.filter fun e : G.edgeSet ↦ e ∈ edgeIncident G (.inl x) ∩ U
  have hS_card : ∀ x : X, (edgeIncident G (.inl x) ∩ U).ncard = (S x).card := fun x ↦ by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext e; simp [S]
  have hdisj : (Set.univ : Set X).PairwiseDisjoint S := by
    intro x₁ _ x₂ _ hne
    change Disjoint (S x₁) (S x₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      mem_edgeIncident_iff] at he₁ he₂
    rcases edge_eq_s_inl_inr_of_le G hG e with ⟨x, _, _, heq⟩
    rw [heq, Sym2.mem_iff] at he₁ he₂
    have hx₁ : x₁ = x := by rcases he₁.1 with h | h <;> [exact Sum.inl.inj h; cases h]
    have hx₂ : x₂ = x := by rcases he₂.1 with h | h <;> [exact Sum.inl.inj h; cases h]
    exact hne (hx₁.trans hx₂.symm)
  have hbi : Finset.univ.biUnion S = Finset.univ.filter (fun e : G.edgeSet ↦ e ∈ U) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      S, Set.mem_inter_iff, mem_edgeIncident_iff]
    refine ⟨fun ⟨_, _, hU⟩ ↦ hU, fun hU ↦ ?_⟩
    rcases edge_eq_s_inl_inr_of_le G hG e with ⟨x, _, _, heq⟩
    exact ⟨x, by rw [heq]; exact (Sym2.mem_iff).mpr (Or.inl rfl), hU⟩
  have hU_card : U.ncard = (Finset.univ.filter (fun e : G.edgeSet ↦ e ∈ U)).card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext e; simp
  simp_rw [hS_card]
  rw [← Finset.card_biUnion (fun x _ y _ hxy ↦ hdisj (Set.mem_univ x) (Set.mem_univ y) hxy),
    hbi, hU_card]

private theorem sum_right_edgeIncident_inter_ncard [Finite X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (U : Set G.edgeSet) :
    (∑ y : Y, (edgeIncident G (.inr y) ∩ U).ncard) = U.ncard := by
  classical
  let G' := G.comap (Equiv.sumComm Y X)
  have hG' : G' ≤ completeBipartiteGraph Y X := comap_le_completeBipartite G hG
  let U' : Set G'.edgeSet := edgeSwapEquiv G ⁻¹' U
  have hU' : U'.ncard = U.ncard :=
    Set.ncard_congr (fun e _ ↦ edgeSwapEquiv G e) (fun _ h ↦ h)
      (fun _ _ _ _ h ↦ (edgeSwapEquiv G).injective h)
      (fun e he ↦ ⟨(edgeSwapEquiv G).symm e, by simpa [U'] using he,
        (edgeSwapEquiv G).apply_symm_apply e⟩)
  have hsum := sum_left_edgeIncident_inter_ncard G' hG' U'
  rw [hU'] at hsum
  refine (Eq.trans ?_ hsum)
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  symm
  refine Set.ncard_congr (fun e _ ↦ edgeSwapEquiv G e) ?_ ?_ ?_
  · intro e he
    refine ⟨?_, he.2⟩
    have hmem := (edgeSwapEquiv_mem_iff G e (.inl y)).mpr ((mem_edgeIncident_iff G').mp he.1)
    simpa [mem_edgeIncident_iff] using hmem
  · intro _ _ _ _ h; exact (edgeSwapEquiv G).injective h
  · intro e he
    refine ⟨(edgeSwapEquiv G).symm e, ⟨?_, by simpa [U'] using he.2⟩,
      (edgeSwapEquiv G).apply_symm_apply e⟩
    have hmem := (edgeSwapEquiv_mem_iff G ((edgeSwapEquiv G).symm e) (.inl y)).mp
    rw [mem_edgeIncident_iff]
    exact hmem (by simpa [mem_edgeIncident_iff] using he.1)

private theorem sum_all_edgeIncident_inter_ncard [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (U : Set G.edgeSet) :
    (∑ v : X ⊕ Y, ((edgeIncident G v ∩ U).ncard : ℝ)) = 2 * (U.ncard : ℝ) := by
  rw [Fintype.sum_sum_type]
  have hL : (∑ x : X, ((edgeIncident G (.inl x) ∩ U).ncard : ℝ)) = (U.ncard : ℝ) := by
    calc (∑ x : X, ((edgeIncident G (.inl x) ∩ U).ncard : ℝ))
      _ = ((∑ x : X, (edgeIncident G (.inl x) ∩ U).ncard : ℕ) : ℝ) := by push_cast; rfl
      _ = (U.ncard : ℝ) := congrArg Nat.cast (sum_left_edgeIncident_inter_ncard G hG U)
  have hR : (∑ y : Y, ((edgeIncident G (.inr y) ∩ U).ncard : ℝ)) = (U.ncard : ℝ) := by
    calc (∑ y : Y, ((edgeIncident G (.inr y) ∩ U).ncard : ℝ))
      _ = ((∑ y : Y, (edgeIncident G (.inr y) ∩ U).ncard : ℕ) : ℝ) := by push_cast; rfl
      _ = (U.ncard : ℝ) := congrArg Nat.cast (sum_right_edgeIncident_inter_ncard G hG U)
  linarith

private theorem edgeOrder_univ_fst [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) {t : SetSeparation G.edgeSet} (hfst : t.fst = Set.univ) :
    edgeOrder G t = (t.snd.ncard : ℝ) := by
  have hfib : ∀ v : X ⊕ Y,
      fiberOrder (edgeIncident G v) t = ((edgeIncident G v ∩ t.snd).ncard : ℝ) / 2 := fun v ↦ by
    rw [fiberOrder_def, hfst, Set.inter_univ, min_eq_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)))]
    ring
  rw [edgeOrder_def, incidenceOrder_def]
  simp_rw [hfib, ← Finset.sum_div, sum_all_edgeIncident_inter_ncard G hG t.snd]
  ring

private theorem edgeOrder_eq_ncard_inter_add_sum_min [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation G.edgeSet) :
    edgeOrder G t =
      ((t.fst ∩ t.snd).ncard : ℝ) +
        ∑ v : X ⊕ Y, min ((edgeIncident G v ∩ (t.fst \ t.snd)).ncard : ℝ)
          ((edgeIncident G v ∩ (t.snd \ t.fst)).ncard : ℝ) := by
  have hfib : ∀ v : X ⊕ Y, fiberOrder (edgeIncident G v) t =
      ((edgeIncident G v ∩ (t.fst ∩ t.snd)).ncard : ℝ) / 2 +
        min ((edgeIncident G v ∩ (t.fst \ t.snd)).ncard : ℝ)
          ((edgeIncident G v ∩ (t.snd \ t.fst)).ncard : ℝ) := fun v ↦ by
    have hu1 : (edgeIncident G v ∩ (t.fst \ t.snd)) ∪ (edgeIncident G v ∩ (t.fst ∩ t.snd)) =
        edgeIncident G v ∩ t.fst := by
      ext e; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hd1 : Disjoint (edgeIncident G v ∩ (t.fst \ t.snd))
        (edgeIncident G v ∩ (t.fst ∩ t.snd)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.2
    have hu2 : (edgeIncident G v ∩ (t.snd \ t.fst)) ∪ (edgeIncident G v ∩ (t.fst ∩ t.snd)) =
        edgeIncident G v ∩ t.snd := by
      ext e; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hd2 : Disjoint (edgeIncident G v ∩ (t.snd \ t.fst))
        (edgeIncident G v ∩ (t.fst ∩ t.snd)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.1
    have hc1 := Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _)
    have hc2 := Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)
    rw [hu1] at hc1; rw [hu2] at hc2
    have hc1R : ((edgeIncident G v ∩ t.fst).ncard : ℝ) =
        ((edgeIncident G v ∩ (t.fst \ t.snd)).ncard : ℝ) +
          ((edgeIncident G v ∩ (t.fst ∩ t.snd)).ncard : ℝ) := by exact_mod_cast hc1
    have hc2R : ((edgeIncident G v ∩ t.snd).ncard : ℝ) =
        ((edgeIncident G v ∩ (t.snd \ t.fst)).ncard : ℝ) +
          ((edgeIncident G v ∩ (t.fst ∩ t.snd)).ncard : ℝ) := by exact_mod_cast hc2
    rw [fiberOrder_def, Set.inter_assoc, hc1R, hc2R, min_add_add_right]
    ring
  rw [edgeOrder_def, incidenceOrder_def]
  simp_rw [hfib, Finset.sum_add_distrib, ← Finset.sum_div,
    sum_all_edgeIncident_inter_ncard G hG (t.fst ∩ t.snd)]
  ring

private theorem edgeOrder_sup_setToEdgeSep_le [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) {s : SetSeparation X}
    {t : SetSeparation G.edgeSet} (hle : SeparationOrder.rev s ≤ edgeToLeftSep G t)
    (huniv : (setToEdgeSep G hG s).fst ∪ t.fst = Set.univ) :
    edgeOrder G (setToEdgeSep G hG s ⊔ t) ≤ edgeOrder G t := by
  let t₁ := setToEdgeSep G hG s
  rw [edgeOrder_univ_fst G hG (by simp only [SetSeparation.sup_fst]; exact huniv)]
  have hsub : t₁.snd ∩ t.snd ⊆ (t.fst ∩ t.snd) ∪ (t₁.snd ∩ (t.snd \ t.fst)) := by
    intro e ⟨h1, ht⟩
    by_cases hf : e ∈ t.fst
    · exact Or.inl ⟨hf, ht⟩
    · exact Or.inr ⟨h1, ht, hf⟩
  have hcard1 : ((t₁.snd ∩ t.snd).ncard : ℝ) ≤
      ((t.fst ∩ t.snd).ncard : ℝ) + ((t₁.snd ∩ (t.snd \ t.fst)).ncard : ℝ) := by
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_union_le (t.fst ∩ t.snd) (t₁.snd ∩ (t.snd \ t.fst))
    exact_mod_cast h1.trans h2
  have hlift : t₁.snd ∩ (t.snd \ t.fst) ⊆ setEdgeLift G s.snd ∩ (t.snd \ t.fst) := by
    intro e ⟨h1, h2⟩; exact ⟨by simpa [t₁] using h1, h2⟩
  have hsum_le : ((setEdgeLift G s.snd ∩ (t.snd \ t.fst)).ncard : ℝ) ≤
      ∑ x : X, min ((edgeIncident G (.inl x) ∩ (t.fst \ t.snd)).ncard : ℝ)
        ((edgeIncident G (.inl x) ∩ (t.snd \ t.fst)).ncard : ℝ) := by
    have hsum_eq : ((setEdgeLift G s.snd ∩ (t.snd \ t.fst)).ncard : ℝ) =
        ∑ x : X,
          ((edgeIncident G (.inl x) ∩ (setEdgeLift G s.snd ∩ (t.snd \ t.fst))).ncard : ℝ) := by
      calc ((setEdgeLift G s.snd ∩ (t.snd \ t.fst)).ncard : ℝ)
        _ = ((∑ x : X, (edgeIncident G (.inl x) ∩
              (setEdgeLift G s.snd ∩ (t.snd \ t.fst))).ncard : ℕ) : ℝ) :=
            congrArg Nat.cast (sum_left_edgeIncident_inter_ncard G hG _).symm
        _ = _ := by push_cast; rfl
    rw [hsum_eq]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hxs : x ∈ s.snd
    · have hinc : edgeIncident G (.inl x) ∩ (setEdgeLift G s.snd ∩ (t.snd \ t.fst)) =
          edgeIncident G (.inl x) ∩ (t.snd \ t.fst) := by
        ext e; simp only [Set.mem_inter_iff, mem_edgeIncident_iff, mem_setEdgeLift_iff]
        exact ⟨fun ⟨hi, _, hd⟩ ↦ ⟨hi, hd⟩, fun ⟨hi, hd⟩ ↦ ⟨hi, ⟨x, hxs, hi⟩, hd⟩⟩
      have hx_le : (edgeIncident G (.inl x) ∩ (t.snd \ t.fst)).ncard ≤
          (edgeIncident G (.inl x) ∩ (t.fst \ t.snd)).ncard := by
        have hx_fst : x ∈ (edgeToLeftSep G t).fst := hle.1 hxs
        have hcmp := (mem_edgeToLeftSep_fst G t x).mp hx_fst
        have hu1 : (edgeIncident G (.inl x) ∩ (t.fst \ t.snd)) ∪
            (edgeIncident G (.inl x) ∩ (t.fst ∩ t.snd)) = edgeIncident G (.inl x) ∩ t.fst := by
          ext e; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
        have hd1 : Disjoint (edgeIncident G (.inl x) ∩ (t.fst \ t.snd))
            (edgeIncident G (.inl x) ∩ (t.fst ∩ t.snd)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.2
        have hu2 : (edgeIncident G (.inl x) ∩ (t.snd \ t.fst)) ∪
            (edgeIncident G (.inl x) ∩ (t.fst ∩ t.snd)) = edgeIncident G (.inl x) ∩ t.snd := by
          ext e; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
        have hd2 : Disjoint (edgeIncident G (.inl x) ∩ (t.snd \ t.fst))
            (edgeIncident G (.inl x) ∩ (t.fst ∩ t.snd)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.1
        have hc1 := Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _)
        have hc2 := Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)
        rw [hu1] at hc1; rw [hu2] at hc2
        omega
      rw [hinc, min_eq_right (Nat.cast_le.mpr hx_le)]
    · have hemp : edgeIncident G (.inl x) ∩ (setEdgeLift G s.snd ∩ (t.snd \ t.fst)) = ∅ := by
        have he := edgeIncident_inl_inter_setEdgeLift_of_notMem G hG hxs
        rw [← Set.inter_assoc, he, Set.empty_inter]
      rw [hemp, Set.ncard_empty, Nat.cast_zero]
      exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsum_all : (∑ x : X, min ((edgeIncident G (.inl x) ∩ (t.fst \ t.snd)).ncard : ℝ)
        ((edgeIncident G (.inl x) ∩ (t.snd \ t.fst)).ncard : ℝ)) ≤
      ∑ v : X ⊕ Y, min ((edgeIncident G v ∩ (t.fst \ t.snd)).ncard : ℝ)
        ((edgeIncident G v ∩ (t.snd \ t.fst)).ncard : ℝ) := by
    rw [Fintype.sum_sum_type]
    have hY_nn : 0 ≤ ∑ y : Y, min ((edgeIncident G (.inr y) ∩ (t.fst \ t.snd)).ncard : ℝ)
        ((edgeIncident G (.inr y) ∩ (t.snd \ t.fst)).ncard : ℝ) :=
      Finset.sum_nonneg fun y _ ↦ le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hcard2 : ((t₁.snd ∩ (t.snd \ t.fst)).ncard : ℝ) ≤
      ((setEdgeLift G s.snd ∩ (t.snd \ t.fst)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hlift (Set.toFinite _))
  rw [edgeOrder_eq_ncard_inter_add_sum_min G hG t]
  change (((t₁ ⊔ t).snd).ncard : ℝ) ≤ _
  rw [SetSeparation.sup_snd]
  linarith

private theorem edgeOrder_sup_rev_move_to_middle_le [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation G.edgeSet) {e : G.edgeSet}
    (he_not : e ∉ t.fst) (he_lift : e ∈ setEdgeLift G (edgeToLeftSep G t).fst) :
    let t' : SetSeparation G.edgeSet := ⟨t.fst ∪ {e}, t.snd, move_to_middle_union G t e⟩
    edgeOrder G (t ⊔ SeparationOrder.rev t') ≤ edgeOrder G t := by
  intro t'
  have huniv : (t ⊔ SeparationOrder.rev t').fst = Set.univ := by
    simp only [SetSeparation.sup_fst, SetSeparation.rev_fst]
    exact t.union_eq
  rw [edgeOrder_univ_fst G hG huniv]
  have hsnd_sub : (t ⊔ SeparationOrder.rev t').snd ⊆ (t.fst ∩ t.snd) ∪ {e} := by
    intro e' ⟨hs, hf⟩
    rcases hf with hfst | heq
    · exact Or.inl ⟨hfst, hs⟩
    · exact Or.inr heq
  have hcard : (((t ⊔ SeparationOrder.rev t').snd).ncard : ℝ) ≤
      ((t.fst ∩ t.snd).ncard : ℝ) + 1 := by
    have h1 := Set.ncard_le_ncard hsnd_sub (Set.toFinite _)
    have h2 := Set.ncard_union_le (t.fst ∩ t.snd) {e}
    have h3 : ({e} : Set G.edgeSet).ncard = 1 := Set.ncard_singleton e
    exact_mod_cast h1.trans (h2.trans (by omega))
  rcases (mem_setEdgeLift_iff G).mp he_lift with ⟨x, hxfst, hxmem⟩
  have he_snd : e ∈ t.snd := (t.mem_fst_or_snd e).resolve_left he_not
  have hpos_sd : 1 ≤ (edgeIncident G (.inl x) ∩ (t.snd \ t.fst)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, (mem_edgeIncident_iff G).mpr hxmem, he_snd, he_not⟩
  have hx_le : (edgeIncident G (.inl x) ∩ (t.snd \ t.fst)).ncard ≤
      (edgeIncident G (.inl x) ∩ (t.fst \ t.snd)).ncard := by
    have hcmp := (mem_edgeToLeftSep_fst G t x).mp hxfst
    have hu1 : (edgeIncident G (.inl x) ∩ (t.fst \ t.snd)) ∪
        (edgeIncident G (.inl x) ∩ (t.fst ∩ t.snd)) = edgeIncident G (.inl x) ∩ t.fst := by
      ext e'; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hd1 : Disjoint (edgeIncident G (.inl x) ∩ (t.fst \ t.snd))
        (edgeIncident G (.inl x) ∩ (t.fst ∩ t.snd)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.2
    have hu2 : (edgeIncident G (.inl x) ∩ (t.snd \ t.fst)) ∪
        (edgeIncident G (.inl x) ∩ (t.fst ∩ t.snd)) = edgeIncident G (.inl x) ∩ t.snd := by
      ext e'; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hd2 : Disjoint (edgeIncident G (.inl x) ∩ (t.snd \ t.fst))
        (edgeIncident G (.inl x) ∩ (t.fst ∩ t.snd)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.1
    have hc1 := Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _)
    have hc2 := Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)
    rw [hu1] at hc1; rw [hu2] at hc2
    omega
  have hmin_x : (1 : ℝ) ≤ min ((edgeIncident G (.inl x) ∩ (t.fst \ t.snd)).ncard : ℝ)
      ((edgeIncident G (.inl x) ∩ (t.snd \ t.fst)).ncard : ℝ) := by
    rw [min_eq_right (Nat.cast_le.mpr hx_le)]
    exact_mod_cast hpos_sd
  have hmin_sum : (1 : ℝ) ≤
      ∑ v : X ⊕ Y, min ((edgeIncident G v ∩ (t.fst \ t.snd)).ncard : ℝ)
        ((edgeIncident G v ∩ (t.snd \ t.fst)).ncard : ℝ) :=
    hmin_x.trans (Finset.single_le_sum (f := fun v : X ⊕ Y ↦
      min ((edgeIncident G v ∩ (t.fst \ t.snd)).ncard : ℝ)
        ((edgeIncident G v ∩ (t.snd \ t.fst)).ncard : ℝ))
      (fun v _ ↦ le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ (Sum.inl x)))
  rw [edgeOrder_eq_ncard_inter_add_sum_min G hG t]
  linarith

end EdgeOrderDecomposition

/-! ### 2. `prop:edges_to_vtx_profiles`: Edge-to-Vertex Transfer of Regular Profiles -/

section EdgesToVertexProfiles

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

private theorem not_edgeProfile_pair_of_setToEdgeSep [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) {k : ℝ} {P : Set (SetSeparation G.edgeSet)}
    (hP : IsRegularProfile (sublevel Set.univ (edgeOrder G) (2 * k)) P)
    {s : SetSeparation X} (hs1 : setToEdgeSep G hG s ∈ P)
    {t₀ : SetSeparation G.edgeSet} (ht₀ : t₀ ∈ P)
    (hshift₀ : edgeToLeftSep G t₀ = SeparationOrder.rev s) : False := by
  classical
  let t₁ := setToEdgeSep G hG s
  have hrec : ∀ n : ℕ, ∀ t : SetSeparation G.edgeSet,
      t ∈ P → SeparationOrder.rev s ≤ edgeToLeftSep G t →
      ((t₁.snd ∩ t.snd) \ (t₁.fst ∪ t.fst)).ncard = n → False := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht hle hn
      have hne_univ : t₁.fst ∪ t.fst ≠ Set.univ := by
        intro huniv
        have hord : edgeOrder G (t₁ ⊔ t) < 2 * k :=
          (edgeOrder_sup_setToEdgeSep_le G hG hle huniv).trans_lt (hP.1.1.subset ht).2
        rcases hP.1.1.mem_or_rev_mem ⟨trivial, hord⟩ with hm | hrev
        · exact (isRegular_iff_fst_ne_univ P).mp hP.2 hm (by simpa [SetSeparation.sup_fst])
        · exact hP.1.2.2 hs1 ht hrev
      have hex : ∃ e : G.edgeSet, e ∉ t₁.fst ∪ t.fst := by
        by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_of_forall hall)
      rcases hex with ⟨e, henot⟩
      have he_not1 : e ∉ t₁.fst := fun h ↦ henot (Or.inl h)
      have he_nott : e ∉ t.fst := fun h ↦ henot (Or.inr h)
      have he_snd1 : e ∈ t₁.snd := (t₁.mem_fst_or_snd e).resolve_left he_not1
      have he_sndt : e ∈ t.snd := (t.mem_fst_or_snd e).resolve_left he_nott
      rw [setToEdgeSep_snd, mem_setEdgeLift_iff] at he_snd1
      rcases he_snd1 with ⟨x, hxsnd, hxmem⟩
      have he_lift : e ∈ setEdgeLift G (edgeToLeftSep G t).fst :=
        (mem_setEdgeLift_iff G).mpr ⟨x, hle.1 hxsnd, hxmem⟩
      let t' : SetSeparation G.edgeSet := ⟨t.fst ∪ {e}, t.snd, move_to_middle_union G t e⟩
      obtain ⟨hord', hsh'⟩ := edgeOrder_move_to_middle G t he_lift
      have ht'_sub : t' ∈ sublevel Set.univ (edgeOrder G) (2 * k) :=
        ⟨trivial, lt_of_le_of_lt hord' (hP.1.1.subset ht).2⟩
      have ht'_mem : t' ∈ P := by
        rcases hP.1.1.mem_or_rev_mem ht'_sub with hm | hrev
        · exact hm
        · exfalso
          have hord_sup : edgeOrder G (t ⊔ SeparationOrder.rev t') < 2 * k :=
            (edgeOrder_sup_rev_move_to_middle_le G hG t he_nott he_lift).trans_lt
              (hP.1.1.subset ht).2
          rcases hP.1.1.mem_or_rev_mem ⟨trivial, hord_sup⟩ with hms | hrevs
          · exact (isRegular_iff_fst_ne_univ P).mp hP.2 hms
              (by simpa [SetSeparation.sup_fst, SetSeparation.rev_fst] using t.union_eq)
          · exact hP.1.2.2 ht hrev hrevs
      have he_in : e ∈ (t₁.snd ∩ t.snd) \ (t₁.fst ∪ t.fst) :=
        ⟨⟨(setToEdgeSep_snd G hG s).symm ▸ (mem_setEdgeLift_iff G).mpr ⟨x, hxsnd, hxmem⟩,
          he_sndt⟩, henot⟩
      have hpos : 1 ≤ ((t₁.snd ∩ t.snd) \ (t₁.fst ∪ t.fst)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he_in⟩
      have hdiff : (t₁.snd ∩ t'.snd) \ (t₁.fst ∪ t'.fst) =
          ((t₁.snd ∩ t.snd) \ (t₁.fst ∪ t.fst)) \ {e} := by
        ext e'; simp only [t', Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
          Set.mem_singleton_iff]; tauto
      have hn' : ((t₁.snd ∩ t'.snd) \ (t₁.fst ∪ t'.fst)).ncard = n - 1 := by
        rw [hdiff, Set.ncard_sdiff_singleton_of_mem he_in, hn]
      exact ih (n - 1) (by omega) t' ht'_mem (hle.trans hsh') hn'
  exact hrec _ t₀ ht₀ (hshift₀ ▸ le_rfl) rfl

private theorem isRegularProfile_image_sepSwapEquiv
    {S P : Set (SetSeparation (G.comap (Equiv.sumComm Y X)).edgeSet)}
    (hP : IsRegularProfile S P) :
    IsRegularProfile (sepSwapEquiv G '' S) (sepSwapEquiv G '' P) := by
  refine ⟨⟨⟨Set.image_mono hP.1.1.subset, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases hP.1.1.mem_or_rev_mem ht with h | h
      · exact Or.inl ⟨t, h, rfl⟩
      · exact Or.inr ⟨SeparationOrder.rev t, h, sepSwapEquiv_rev G t⟩
    · rintro ⟨⟨t₁, ht₁, he₁⟩, ⟨t₂, ht₂, he₂⟩⟩
      have ht₁' : t₁ = t := (sepSwapEquiv G).injective he₁
      have ht₂' : t₂ = SeparationOrder.rev t :=
        (sepSwapEquiv G).injective (he₂.trans (sepSwapEquiv_rev G t).symm)
      subst ht₁'; subst ht₂'
      exact hP.1.1.toIsPartialOrientation ht₁ ht₂
  · rintro r s hle hne ⟨t₁, ht₁, he₁⟩ ⟨t₂, ht₂, he₂⟩
    have hrev₁ : sepSwapEquiv G (SeparationOrder.rev t₁) = r := by
      rw [sepSwapEquiv_rev, he₁, SeparationOrder.rev_rev]
    have hle' : SeparationOrder.rev t₁ ≤ t₂ :=
      (sepSwapEquiv_le_iff G).mp (by rwa [hrev₁, he₂])
    have hne' : SeparationOrder.unoriented (SeparationOrder.rev t₁) ≠
        SeparationOrder.unoriented t₂ := by
      intro heq; apply hne
      rw [← hrev₁, ← he₂]
      rw [SeparationOrder.unoriented_eq_iff] at heq ⊢
      rcases heq with h | h
      · exact Or.inl (congrArg (sepSwapEquiv G) h)
      · exact Or.inr (by rw [← sepSwapEquiv_rev, h])
    exact hP.1.2.1 hle' hne' (by rw [SeparationOrder.rev_rev]; exact ht₁) ht₂
  · rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩ ⟨t₃, ht₃, he₃⟩
    rw [← sepSwapEquiv_sup, ← sepSwapEquiv_rev] at he₃
    have ht₃' : t₃ = SeparationOrder.rev (t₁ ⊔ t₂) := (sepSwapEquiv G).injective he₃
    subst ht₃'
    exact hP.1.2.2 ht₁ ht₂ ht₃
  · rw [isRegular_iff_fst_ne_univ]
    rintro _ ⟨t, ht, rfl⟩ hfst
    have htfst : t.fst = Set.univ := by
      ext e
      simp only [Set.mem_univ, iff_true]
      have hm : edgeSwapEquiv G e ∈ (sepSwapEquiv G t).fst := hfst.symm ▸ Set.mem_univ _
      simpa only [sepSwapEquiv_fst, Set.mem_preimage, Equiv.symm_apply_apply] using hm
    exact (isRegular_iff_fst_ne_univ P).mp hP.2 ht htfst

/-- `prop:edges_to_vtx_profiles` (with non-isolated `X`-vertices): if `P` is a regular profile
of `S_{2k}(E)` and every `x ∈ X` has a neighbor in `Y`, then `P_X ∩ S_k(X)` is a regular profile
of `S_k(X)`. -/
theorem isRegularProfile_edgeTangleLeft [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hx : ∀ x : X, (leftNeighbors G x).Nonempty)
    {k : ℝ} {P : Set (SetSeparation G.edgeSet)}
    (hP : IsRegularProfile (sublevel Set.univ (edgeOrder G) (2 * k)) P) :
    IsRegularProfile (sublevel Set.univ (leftOrder G) k)
      (edgeTangleLeft G P ∩ sublevel Set.univ (leftOrder G) k) := by
  have hanti : ∀ s ∈ edgeTangleLeft G P ∩ sublevel Set.univ (leftOrder G) k,
      SeparationOrder.rev s ∉ edgeTangleLeft G P ∩ sublevel Set.univ (leftOrder G) k := by
    intro s hs hrev
    rcases (mem_edgeTangleLeft_iff G).mp hs.1 with ⟨t₁, ht₁, hsh₁⟩
    rcases (mem_edgeTangleLeft_iff G).mp hrev.1 with ⟨t₂, ht₂, hsh₂⟩
    have hlt : edgeOrder G (setToEdgeSep G hG s) < 2 * k := by
      linarith [edgeOrder_setToEdgeSep_le_two_mul_leftOrder G hG s, hs.2.2]
    rcases hP.1.1.mem_or_rev_mem ⟨trivial, hlt⟩ with hm | hmrev
    · exact not_edgeProfile_pair_of_setToEdgeSep G hG hP hm ht₂ hsh₂
    · rw [← setToEdgeSep_rev] at hmrev
      exact not_edgeProfile_pair_of_setToEdgeSep G hG hP hmrev ht₁
        (by rw [SeparationOrder.rev_rev]; exact hsh₁)
  have hmem_lift : ∀ s ∈ edgeTangleLeft G P ∩ sublevel Set.univ (leftOrder G) k,
      setToEdgeSep G hG s ∈ P := by
    intro s hs
    have hlt : edgeOrder G (setToEdgeSep G hG s) < 2 * k := by
      linarith [edgeOrder_setToEdgeSep_le_two_mul_leftOrder G hG s, hs.2.2]
    rcases hP.1.1.mem_or_rev_mem ⟨trivial, hlt⟩ with hm | hmrev
    · exact hm
    · exfalso; rw [← setToEdgeSep_rev] at hmrev
      exact hanti s hs ⟨(mem_edgeTangleLeft_iff G).mpr ⟨setToEdgeSep G hG (SeparationOrder.rev s),
        hmrev, edgeToLeftSep_setToEdgeSep G hG hx (SeparationOrder.rev s)⟩,
        ⟨trivial, by simpa only [leftOrder_rev] using hs.2.2⟩⟩
  refine ⟨⟨⟨Set.inter_subset_right, fun s hs ↦ ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have hlt : edgeOrder G (setToEdgeSep G hG s) < 2 * k := by
      linarith [edgeOrder_setToEdgeSep_le_two_mul_leftOrder G hG s, hs.2]
    rcases hP.1.1.mem_or_rev_mem ⟨trivial, hlt⟩ with hm | hmrev
    · exact ⟨Or.inl ⟨(mem_edgeTangleLeft_iff G).mpr
        ⟨setToEdgeSep G hG s, hm, edgeToLeftSep_setToEdgeSep G hG hx s⟩, hs⟩,
        fun ⟨h1, h2⟩ ↦ hanti s h1 h2⟩
    · rw [← setToEdgeSep_rev] at hmrev
      refine ⟨Or.inr ⟨(mem_edgeTangleLeft_iff G).mpr
        ⟨setToEdgeSep G hG (SeparationOrder.rev s), hmrev,
          edgeToLeftSep_setToEdgeSep G hG hx (SeparationOrder.rev s)⟩,
        ⟨trivial, by simpa only [leftOrder_rev] using hs.2⟩⟩, fun ⟨h1, h2⟩ ↦ hanti s h1 h2⟩
  · intro s₁ s₂ hle _ hrev₁ hs₂
    have hle' : setToEdgeSep G hG s₁ ≤ setToEdgeSep G hG s₂ := setToEdgeSep_mono G hG hle
    have hrev_mem : SeparationOrder.rev (setToEdgeSep G hG s₁) ∈ P := by
      rw [← setToEdgeSep_rev]; exact hmem_lift _ hrev₁
    have hs₂_mem : setToEdgeSep G hG s₂ ∈ P := hmem_lift s₂ hs₂
    by_cases heq : SeparationOrder.unoriented (setToEdgeSep G hG s₁) =
        SeparationOrder.unoriented (setToEdgeSep G hG s₂)
    · rw [SeparationOrder.unoriented_eq_iff] at heq
      rcases heq with heq | heq
      · exact hP.1.1.toIsPartialOrientation (heq ▸ hs₂_mem) hrev_mem
      · have hle_rev : setToEdgeSep G hG s₁ ≤ SeparationOrder.rev (setToEdgeSep G hG s₁) :=
          heq ▸ hle'
        have hf_sub : (setToEdgeSep G hG s₁).fst ⊆ (setToEdgeSep G hG s₁).snd := hle_rev.1
        have hsnd_univ : (setToEdgeSep G hG s₁).snd = Set.univ := by
          ext e; simp only [Set.mem_univ, iff_true]
          rcases (setToEdgeSep G hG s₁).mem_fst_or_snd e with h | h
          · exact hf_sub h
          · exact h
        have hrev2 : SeparationOrder.rev (setToEdgeSep G hG s₁) = setToEdgeSep G hG s₂ :=
          (SeparationOrder.eq_rev_comm.mp heq).symm
        have hfst_univ : (setToEdgeSep G hG s₂).fst = Set.univ := by
          rw [← hrev2, SetSeparation.rev_fst, hsnd_univ]
        exact (isRegular_iff_fst_ne_univ P).mp hP.2 hs₂_mem hfst_univ
    · exact hP.1.2.1 hle' heq hrev_mem hs₂_mem
  · intro s₁ s₂ hs₁ hs₂ hrev₁₂
    have hmem1 := hmem_lift s₁ hs₁
    have hmem2 := hmem_lift s₂ hs₂
    have hmem3 : SeparationOrder.rev (setToEdgeSep G hG s₁ ⊔ setToEdgeSep G hG s₂) ∈ P := by
      rw [← setToEdgeSep_sup, ← setToEdgeSep_rev]; exact hmem_lift _ hrev₁₂
    exact hP.1.2.2 hmem1 hmem2 hmem3
  · rw [isRegular_iff_fst_ne_univ]
    intro s hs hfst
    have hlift_fst : (setToEdgeSep G hG s).fst = Set.univ := by
      rw [setToEdgeSep_fst, hfst]
      ext e; simp only [mem_setEdgeLift_iff, Set.mem_univ, true_and, iff_true]
      rcases edge_eq_s_inl_inr_of_le G hG e with ⟨x, _, _, heq⟩
      exact ⟨x, by rw [heq]; exact (Sym2.mem_iff).mpr (Or.inl rfl)⟩
    exact (isRegular_iff_fst_ne_univ P).mp hP.2 (hmem_lift s hs) hlift_fst

/-- Symmetric `prop:edges_to_vtx_profiles` on `Y`: if `P` is a regular profile of `S_{2k}(E)` and
every `y ∈ Y` has a neighbor in `X`, then `P_Y ∩ S_k(Y)` is a regular profile of `S_k(Y)`. -/
theorem isRegularProfile_edgeTangleRight [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hy : ∀ y : Y, (rightNeighbors G y).Nonempty)
    {k : ℝ} {P : Set (SetSeparation G.edgeSet)}
    (hP : IsRegularProfile (sublevel Set.univ (edgeOrder G) (2 * k)) P) :
    IsRegularProfile (sublevel Set.univ (rightOrder G) k)
      (edgeTangleRight G P ∩ sublevel Set.univ (rightOrder G) k) := by
  let G' := G.comap (Equiv.sumComm Y X)
  have hy' : ∀ y : Y, (leftNeighbors G' y).Nonempty := fun y ↦ by
    change (leftNeighbors (G.comap (Equiv.sumComm Y X)) y).Nonempty
    rw [← rightNeighbors_eq_leftNeighbors_swap G y]
    exact hy y
  let P' : Set (SetSeparation G'.edgeSet) := (sepSwapEquiv G) ⁻¹' P
  have hP'_eq : IsRegularProfile (sublevel Set.univ (edgeOrder G') (2 * k)) P' := by
    refine ⟨⟨⟨fun u hu ↦ ⟨trivial, by rw [edgeOrder_swap G]; exact (hP.1.1.subset hu).2⟩,
      fun u hu ↦ ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · rcases hP.1.1.mem_or_rev_mem ⟨trivial, by rw [← edgeOrder_swap G]; exact hu.2⟩ with
        hm | hmrev
      · refine ⟨Or.inl hm, fun ⟨h1, h2⟩ ↦ ?_⟩
        have h2' : SeparationOrder.rev (sepSwapEquiv G u) ∈ P := by
          change sepSwapEquiv G (SeparationOrder.rev u) ∈ P at h2; rwa [sepSwapEquiv_rev] at h2
        exact hP.1.1.toIsPartialOrientation h1 h2'
      · have hrev' : SeparationOrder.rev u ∈ P' := by
          change sepSwapEquiv G (SeparationOrder.rev u) ∈ P; rwa [sepSwapEquiv_rev]
        exact ⟨Or.inr hrev', fun ⟨h1, _⟩ ↦ hP.1.1.toIsPartialOrientation h1 hmrev⟩
    · intro u₁ u₂ hle hne hu₁ hu₂
      have hle' : sepSwapEquiv G u₁ ≤ sepSwapEquiv G u₂ := (sepSwapEquiv_le_iff G).mpr hle
      have hne' : SeparationOrder.unoriented (sepSwapEquiv G u₁) ≠
          SeparationOrder.unoriented (sepSwapEquiv G u₂) := by
        intro heq; apply hne
        rw [SeparationOrder.unoriented_eq_iff] at heq ⊢
        rcases heq with h | h
        · exact Or.inl ((sepSwapEquiv G).injective h)
        · exact Or.inr ((sepSwapEquiv G).injective (h.trans (sepSwapEquiv_rev G u₂).symm))
      have hu₁' : SeparationOrder.rev (sepSwapEquiv G u₁) ∈ P := by
        change sepSwapEquiv G (SeparationOrder.rev u₁) ∈ P at hu₁; rwa [sepSwapEquiv_rev] at hu₁
      exact hP.1.2.1 hle' hne' hu₁' hu₂
    · intro u₁ u₂ hu₁ hu₂ hrev
      have hrev' : SeparationOrder.rev (sepSwapEquiv G u₁ ⊔ sepSwapEquiv G u₂) ∈ P := by
        rw [← sepSwapEquiv_sup, ← sepSwapEquiv_rev]; exact hrev
      exact hP.1.2.2 hu₁ hu₂ hrev'
    · rw [isRegular_iff_fst_ne_univ]
      intro u hu hfst
      have hfst' : (sepSwapEquiv G u).fst = Set.univ := by
        ext e; simp only [sepSwapEquiv_fst, Set.mem_preimage, hfst, Set.mem_univ]
      exact (isRegular_iff_fst_ne_univ P).mp hP.2 hu hfst'
  have hres := isRegularProfile_edgeTangleLeft G' (comap_le_completeBipartite G hG) hy' hP'_eq
  have heq_sub : sublevel Set.univ (leftOrder G') k = sublevel Set.univ (rightOrder G) k := by
    ext t; simp only [mem_sublevel_iff, Set.mem_univ, true_and]; rw [rightOrder_eq_leftOrder_swap]
  have heq_img : edgeTangleLeft G' P' = edgeTangleRight G P := by
    ext t; simp only [mem_edgeTangleLeft_iff, mem_edgeTangleRight_iff]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ⟨sepSwapEquiv G u, hu, by rw [← edgeToLeftSep_swap G, heq]⟩,
      fun ⟨v, hv, heq⟩ ↦ ⟨(sepSwapEquiv G).symm v, ?_, ?_⟩⟩
    · change sepSwapEquiv G ((sepSwapEquiv G).symm v) ∈ P; rwa [(sepSwapEquiv G).apply_symm_apply]
    · rw [edgeToLeftSep_swap G, (sepSwapEquiv G).apply_symm_apply, heq]
  rwa [heq_sub, heq_img] at hres

end EdgesToVertexProfiles

/-! ### 3. `prop:vtx_to_edges_profiles`: Vertex-to-Edge Transfer of Regular Profiles -/

section VertexToEdgeProfiles

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- Since `k ≤ 3 * k` whenever `sublevel Set.univ (edgeOrder G) k` is nonempty, restricting
`P_E = {(C, D) ∈ S_{3k}(E) | (C, D)^◀ ∈ P}` to `S_k(E)` equals
`leftTangleEdge G P ∩ S_k(E)`. -/
theorem leftTangleEdge_inter_sublevel_three_mul_inter [Fintype X] [Fintype Y]
    {k : ℝ} (P : Set (SetSeparation X)) :
    (leftTangleEdge G P ∩ sublevel Set.univ (edgeOrder G) (3 * k)) ∩
        sublevel Set.univ (edgeOrder G) k =
      leftTangleEdge G P ∩ sublevel Set.univ (edgeOrder G) k := by
  ext t
  simp only [Set.mem_inter_iff, mem_sublevel_iff, Set.mem_univ, true_and]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hp, ht⟩ ↦ ⟨⟨hp, ?_⟩, ht⟩⟩
  have hnn : 0 ≤ edgeOrder G t := edgeOrder_nonneg G t
  linarith

/-- `prop:vtx_to_edges_profiles`: if `P` is a regular profile of `S_{3k}(X)`, then
`P_E ∩ S_k(E)` is a regular profile of `S_k(E)`. -/
theorem isRegularProfile_leftTangleEdge [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) {k : ℝ} {P : Set (SetSeparation X)}
    (hP : IsRegularProfile (sublevel Set.univ (leftOrder G) (3 * k)) P) :
    IsRegularProfile (sublevel Set.univ (edgeOrder G) k)
      (leftTangleEdge G P ∩ sublevel Set.univ (edgeOrder G) k) := by
  classical
  refine ⟨⟨⟨Set.inter_subset_right, fun t ht ↦ ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have hk_pos : 0 < k := lt_of_le_of_lt (edgeOrder_nonneg G t) ht.2
    have hlt : leftOrder G (edgeToLeftSep G t) < 3 * k := by
      linarith [leftOrder_edgeToLeftSep_le G hG t, ht.2]
    rcases hP.1.1.mem_or_rev_mem ⟨trivial, hlt⟩ with hm | hmrev
    · refine ⟨Or.inl ⟨(mem_leftTangleEdge_iff G).mpr hm, ht⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      exact hP.1.1.toIsPartialOrientation ((mem_leftTangleEdge_iff G).mp h1.1)
        (by simpa only [mem_leftTangleEdge_iff, edgeToLeftSep_rev] using h2.1)
    · refine ⟨Or.inr ⟨by simpa only [mem_leftTangleEdge_iff, edgeToLeftSep_rev] using hmrev,
        ⟨trivial, by simpa only [edgeOrder_rev] using ht.2⟩⟩,
        fun ⟨h1, _⟩ ↦ hP.1.1.toIsPartialOrientation ((mem_leftTangleEdge_iff G).mp h1.1) hmrev⟩
  · intro t₁ t₂ hle _ hrev₁ ht₂
    have hle' : edgeToLeftSep G t₁ ≤ edgeToLeftSep G t₂ := edgeToLeftSep_mono G hle
    have hrev_mem : SeparationOrder.rev (edgeToLeftSep G t₁) ∈ P := by
      simpa only [mem_leftTangleEdge_iff, edgeToLeftSep_rev] using hrev₁.1
    have ht₂_mem : edgeToLeftSep G t₂ ∈ P := (mem_leftTangleEdge_iff G).mp ht₂.1
    by_cases heq : SeparationOrder.unoriented (edgeToLeftSep G t₁) =
        SeparationOrder.unoriented (edgeToLeftSep G t₂)
    · rw [SeparationOrder.unoriented_eq_iff] at heq
      rcases heq with heq | heq
      · exact hP.1.1.toIsPartialOrientation (heq ▸ ht₂_mem) hrev_mem
      · have hle_rev : edgeToLeftSep G t₁ ≤ SeparationOrder.rev (edgeToLeftSep G t₁) :=
          heq ▸ hle'
        have hf_sub : (edgeToLeftSep G t₁).fst ⊆ (edgeToLeftSep G t₁).snd := hle_rev.1
        have hsnd_univ : (edgeToLeftSep G t₁).snd = Set.univ := by
          ext x; simp only [Set.mem_univ, iff_true]
          rcases (edgeToLeftSep G t₁).mem_fst_or_snd x with h | h
          · exact hf_sub h
          · exact h
        have hrev2 : SeparationOrder.rev (edgeToLeftSep G t₁) = edgeToLeftSep G t₂ :=
          (SeparationOrder.eq_rev_comm.mp heq).symm
        have hfst_univ : (edgeToLeftSep G t₂).fst = Set.univ := by
          rw [← hrev2, SetSeparation.rev_fst, hsnd_univ]
        exact (isRegular_iff_fst_ne_univ P).mp hP.2 ht₂_mem hfst_univ
    · exact hP.1.2.1 hle' heq hrev_mem ht₂_mem
  · intro t₁ t₂ ht₁ ht₂ hrev₁₂
    let t₃ := SeparationOrder.rev (t₁ ⊔ t₂)
    let s₁ := edgeToLeftSep G t₁
    let s₂ := edgeToLeftSep G t₂
    let s₃ := edgeToLeftSep G t₃
    have hk_pos : 0 < k := lt_of_le_of_lt (edgeOrder_nonneg G t₁) ht₁.2.2
    have hs₁_lt : leftOrder G s₁ < k :=
      (leftOrder_edgeToLeftSep_le G hG t₁).trans_lt ht₁.2.2
    have hs₂_lt : leftOrder G s₂ < k :=
      (leftOrder_edgeToLeftSep_le G hG t₂).trans_lt ht₂.2.2
    have hs₃_lt : leftOrder G s₃ < k :=
      (leftOrder_edgeToLeftSep_le G hG t₃).trans_lt hrev₁₂.2.2
    have h12_lt : leftOrder G (s₁ ⊔ s₂) < 2 * k := by
      have hsub := (leftOrder_isSubmodular G).apply s₁ s₂
      have hinf := leftOrder_nonneg G (s₁ ⊓ s₂)
      linarith
    have h12_mem : s₁ ⊔ s₂ ∈ P := by
      rcases hP.1.1.mem_or_rev_mem ⟨trivial, by linarith⟩ with hm | hr
      · exact hm
      · exact absurd hr (hP.1.2.2 ((mem_leftTangleEdge_iff G).mp ht₁.1)
          ((mem_leftTangleEdge_iff G).mp ht₂.1))
    let w := s₁ ⊔ s₂ ⊔ s₃
    have hw_lt : leftOrder G w < 3 * k := by
      have hsub := (leftOrder_isSubmodular G).apply (s₁ ⊔ s₂) s₃
      have hinf := leftOrder_nonneg G ((s₁ ⊔ s₂) ⊓ s₃)
      linarith
    have hw_mem : w ∈ P := by
      rcases hP.1.1.mem_or_rev_mem ⟨trivial, hw_lt⟩ with hm | hr
      · exact hm
      · exact absurd hr (hP.1.2.2 h12_mem ((mem_leftTangleEdge_iff G).mp hrev₁₂.1))
    have huniv : t₁.fst ∪ t₂.fst ∪ t₃.fst = Set.univ := by
      ext e
      simp only [t₃, SetSeparation.rev_fst, SetSeparation.sup_snd, Set.mem_union,
        Set.mem_inter_iff, Set.mem_univ, iff_true]
      rcases t₁.mem_fst_or_snd e with h1 | h1 <;> rcases t₂.mem_fst_or_snd e with h2 | h2 <;>
        tauto
    have hw_snd : w.snd = s₁.snd ∩ s₂.snd ∩ s₃.snd := rfl
    let s₀ : SetSeparation X := ⟨w.snd, Set.univ, Set.union_univ w.snd⟩
    have hs₀_lt : leftOrder G s₀ < 3 * k := by
      have hle := leftOrder_triple_edge_snd_le G hG huniv hw_snd.subset
      linarith [ht₁.2.2, ht₂.2.2, hrev₁₂.2.2]
    have hs₀_mem : s₀ ∈ P := by
      rcases hP.1.1.mem_or_rev_mem ⟨trivial, hs₀_lt⟩ with hm | hr
      · exact hm
      · exact absurd rfl ((isRegular_iff_fst_ne_univ P).mp hP.2 hr)
    have hsup_eq : w ⊔ s₀ = SeparationOrder.rev s₀ := by
      ext x
      · simp [s₀, w.union_eq]
      · simp [s₀]
    have hrev_sup : SeparationOrder.rev (w ⊔ s₀) ∈ P := by
      simpa only [hsup_eq, SeparationOrder.rev_rev] using hs₀_mem
    exact hP.1.2.2 hw_mem hs₀_mem hrev_sup
  · rw [isRegular_iff_fst_ne_univ]
    intro t ht hfst
    have hsfst : (edgeToLeftSep G t).fst = Set.univ := by
      ext x; simp only [mem_edgeToLeftSep_fst, Set.mem_univ, iff_true]
      have hsub : edgeIncident G (.inl x) ∩ t.snd ⊆ edgeIncident G (.inl x) ∩ t.fst := fun e he ↦
        ⟨he.1, hfst.symm ▸ trivial⟩
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact (isRegular_iff_fst_ne_univ P).mp hP.2 ((mem_leftTangleEdge_iff G).mp ht.1) hsfst

/-- Symmetric `prop:vtx_to_edges_profiles` on `Y`: if `P` is a regular profile of `S_{3k}(Y)`,
then `P_E ∩ S_k(E)` is a regular profile of `S_k(E)`. -/
theorem isRegularProfile_rightTangleEdge [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) {k : ℝ} {P : Set (SetSeparation Y)}
    (hP : IsRegularProfile (sublevel Set.univ (rightOrder G) (3 * k)) P) :
    IsRegularProfile (sublevel Set.univ (edgeOrder G) k)
      (rightTangleEdge G P ∩ sublevel Set.univ (edgeOrder G) k) := by
  let G' := G.comap (Equiv.sumComm Y X)
  have heq_sub : sublevel Set.univ (rightOrder G) (3 * k) =
      sublevel Set.univ (leftOrder G') (3 * k) := by
    ext t; simp only [mem_sublevel_iff, Set.mem_univ, true_and]; rw [rightOrder_eq_leftOrder_swap]
  have hres := isRegularProfile_leftTangleEdge G' (comap_le_completeBipartite G hG) (heq_sub ▸ hP)
  have heq_edge : sepSwapEquiv G ''
      (leftTangleEdge G' P ∩ sublevel Set.univ (edgeOrder G') k) =
      rightTangleEdge G P ∩ sublevel Set.univ (edgeOrder G) k := by
    ext t; simp only [Set.mem_image, Set.mem_inter_iff, mem_leftTangleEdge_iff,
      mem_rightTangleEdge_iff, mem_sublevel_iff, Set.mem_univ, true_and]
    exact ⟨fun ⟨u, ⟨hu1, hu2⟩, heq⟩ ↦ heq ▸ ⟨by rwa [← edgeToLeftSep_swap G],
      by rwa [← edgeOrder_swap G]⟩,
      fun ⟨ht1, ht2⟩ ↦ ⟨(sepSwapEquiv G).symm t,
        ⟨by rwa [edgeToLeftSep_swap G, (sepSwapEquiv G).apply_symm_apply],
         by rwa [edgeOrder_swap G, (sepSwapEquiv G).apply_symm_apply]⟩,
        (sepSwapEquiv G).apply_symm_apply t⟩⟩
  have heq_subE : sepSwapEquiv G '' sublevel Set.univ (edgeOrder G') k =
      sublevel Set.univ (edgeOrder G) k := by
    ext t; simp only [Set.mem_image, mem_sublevel_iff, Set.mem_univ, true_and]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ (edgeOrder_swap G u ▸ hu),
      fun ht ↦ ⟨(sepSwapEquiv G).symm t,
        by rwa [edgeOrder_swap G, (sepSwapEquiv G).apply_symm_apply],
        (sepSwapEquiv G).apply_symm_apply t⟩⟩
  have hres' := isRegularProfile_image_sepSwapEquiv G hres
  rwa [heq_subE, heq_edge] at hres'

end VertexToEdgeProfiles

/-! ### 4. Intended-Domain Witnesses on `K_{4,4}` and Sharpness Witness on `K_{3,3} ⊔ {x₀}` -/

section WitnessesAndSharpness

/-- Regular edge-profile witness on `K_{4,4}` at threshold `1` transferred from
`k44OrderLtThreeTangle` via `prop:vtx_to_edges_profiles`. -/
theorem isRegularProfile_k44EdgeTangle :
    IsRegularProfile (sublevel Set.univ (edgeOrder k44Graph) (1 : ℝ))
      (leftTangleEdge k44Graph k44OrderLtThreeTangle ∩
        sublevel Set.univ (edgeOrder k44Graph) (1 : ℝ)) := by
  have hP : IsRegularProfile (sublevel Set.univ (leftOrder k44Graph) (3 * (1 : ℝ)))
      k44OrderLtThreeTangle := by
    simpa only [mul_one] using isSetTangle_k44OrderLtThreeTangle.toIsRegularProfile
  exact isRegularProfile_leftTangleEdge k44Graph k44_le_completeBipartite hP

/-- Pushing the `K_{4,4}` edge profile at order `1` back to `Fin 4` at threshold `1 / 2` yields a
regular profile via `prop:edges_to_vtx_profiles`. -/
theorem isRegularProfile_k44_edgeToLeft :
    IsRegularProfile (sublevel Set.univ (leftOrder k44Graph) (1 / 2 : ℝ))
      (edgeTangleLeft k44Graph
          (leftTangleEdge k44Graph k44OrderLtThreeTangle ∩
            sublevel Set.univ (edgeOrder k44Graph) (1 : ℝ)) ∩
        sublevel Set.univ (leftOrder k44Graph) (1 / 2 : ℝ)) := by
  have hx : ∀ x : Fin 4, (leftNeighbors k44Graph x).Nonempty := fun _ ↦
    ⟨0, by simp [mem_leftNeighbors_iff]⟩
  have hP : IsRegularProfile (sublevel Set.univ (edgeOrder k44Graph) (2 * (1 / 2 : ℝ)))
      (leftTangleEdge k44Graph k44OrderLtThreeTangle ∩
        sublevel Set.univ (edgeOrder k44Graph) (1 : ℝ)) := by
    simpa only [(by norm_num : (2 * (1 / 2 : ℝ)) = 1)] using isRegularProfile_k44EdgeTangle
  exact isRegularProfile_edgeTangleLeft k44Graph k44_le_completeBipartite hx hP

/-- **Sharpness witness (`prop:edges_to_vtx_profiles`)**: on `K_{3,3} ⊔ {x₀}` (`k33PlusIsolated`),
`k33EdgeZeroTangle` is a regular profile of `S_{2k}(E)` (`k = 1 / 4`), yet `P_X ∩ S_k(X)` fails
to be a regular profile of `S_k(X)` because it does not orient `k33IsolatedSep` of order
`0 < 1 / 4`. -/
theorem sharpness_edges_to_vtx_profiles_isolated_fails :
    IsRegularProfile (sublevel Set.univ (edgeOrder k33PlusIsolated) (2 * (1 / 4 : ℝ)))
        k33EdgeZeroTangle ∧
      ¬ IsRegularProfile (sublevel Set.univ (leftOrder k33PlusIsolated) (1 / 4 : ℝ))
          (edgeTangleLeft k33PlusIsolated k33EdgeZeroTangle ∩
            sublevel Set.univ (leftOrder k33PlusIsolated) (1 / 4 : ℝ)) := by
  have hP : IsRegularProfile (sublevel Set.univ (edgeOrder k33PlusIsolated) (2 * (1 / 4 : ℝ)))
      k33EdgeZeroTangle := by
    simpa only [(by norm_num : (2 * (1 / 4 : ℝ)) = 1 / 2)] using
      isSetTangle_k33EdgeZeroTangle.toIsRegularProfile
  refine ⟨hP, fun hProf ↦ ?_⟩
  have hsub : k33IsolatedSep ∈ sublevel Set.univ (leftOrder k33PlusIsolated) (1 / 4 : ℝ) := by
    rw [mem_sublevel_iff, k33PlusIsolated_leftOrder_isolatedSep]; exact ⟨trivial, by norm_num⟩
  have h3_both : ∀ t : SetSeparation k33PlusIsolated.edgeSet,
      (3 : Fin 4) ∈ (edgeToLeftSep k33PlusIsolated t).fst ∧
        (3 : Fin 4) ∈ (edgeToLeftSep k33PlusIsolated t).snd := fun t ↦ by
    simp [mem_edgeToLeftSep_fst, mem_edgeToLeftSep_snd, k33PlusIsolated_edgeIncident_three]
  rcases hProf.1.1.mem_or_rev_mem hsub with hmem | hrev
  · rcases (mem_edgeTangleLeft_iff k33PlusIsolated).mp hmem.1 with ⟨t, _, heq⟩
    have h3 : (3 : Fin 4) ∈ k33IsolatedSep.snd := heq ▸ (h3_both t).2
    simp at h3
  · rcases (mem_edgeTangleLeft_iff k33PlusIsolated).mp hrev.1 with ⟨t, _, heq⟩
    have h3 : (3 : Fin 4) ∈ (SeparationOrder.rev k33IsolatedSep).fst := heq ▸ (h3_both t).1
    simp at h3

end WitnessesAndSharpness

end Papers.arxiv_2109_08398
