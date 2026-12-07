module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Reinhard Diestel, Christian Elbracht, Joshua Erde, and Maximilian Teegen,
"Duality and tangles of set separations", arXiv:2109.08398 (arXiv:2109.08398v2),
https://arxiv.org/abs/2109.08398. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_08398.EdgeShifts

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order Comparison and Local Moves for Edge Separations (`arXiv:2109.08398v2`, Section 4.2)

Formalizes the monotonicity, order-comparison, and local-edge-movement lemmas in Section 4.2
(`subsec:tangles_edges`) of Diestel, Elbracht, Erde, and Teegen (*Duality and tangles of set
separations*, `arXiv:2109.08398v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_08398.edgeToLeftSep_mono`,
  `Papers.arxiv_2109_08398.edgeToRightSep_mono` (`lem:shift_hom`): monotonicity of `(·)^◀`
  and `(·)^▶`.
- `Papers.arxiv_2109_08398.leftOrder_le_edgeOrder_setToEdgeSep`,
  `Papers.arxiv_2109_08398.edgeOrder_setToEdgeSep_le_two_mul_leftOrder`,
  `Papers.arxiv_2109_08398.rightOrder_le_edgeOrder_rightSetToEdgeSep`,
  `Papers.arxiv_2109_08398.edgeOrder_rightSetToEdgeSep_le_two_mul_rightOrder`
  (`lem:order_shift`): `|A, B|_X ≤ |(A, B)^E|_E ≤ 2 |A, B|_X` and symmetric `Y` bounds.
- `Papers.arxiv_2109_08398.edgeOrder_move_over` (`lem:move_over`): moving an edge incident
  with `C^◀_D \ D^◀_C` from `D` to `C`.
- `Papers.arxiv_2109_08398.exists_minimal_induced_edgeSep` (`lem:minimal_induced`): finding
  an edge separation of minimal order realizing `(C, D)^◀`.
- `Papers.arxiv_2109_08398.leftOrder_edgeToLeftSep_le`,
  `Papers.arxiv_2109_08398.rightOrder_edgeToRightSep_le` (`lem:set_edge_decrease`):
  `|(C, D)^◀|_X ≤ |C, D|_E` and `|(C, D)^▶|_Y ≤ |C, D|_E`.
- `Papers.arxiv_2109_08398.edgeOrder_move_to_middle` (`lem:move_to_middle`): adding an edge
  incident with `C^◀_D` to `C`.
- `Papers.arxiv_2109_08398.leftOrder_triple_edge_snd_le`: shared vertex-side bound for
  covering edge triples.

## Source correspondence

- `DualityASS.tex` (`arXiv:2109.08398v2`, Section 4.2):
  ``, ``, ``,
  ``, ``, ``.

## Formalization Notes

None in the lemmas formalized here (Section 4.2 proof-presentation typos are noted in
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2109_08398

open Combinatorics

section Section42Lemmas

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- `lem:shift_hom`: `edgeToLeftSep G` is monotone with respect to `≤`. -/
theorem edgeToLeftSep_mono [Finite G.edgeSet]
    {t₁ t₂ : SetSeparation G.edgeSet} (hle : t₁ ≤ t₂) :
    edgeToLeftSep G t₁ ≤ edgeToLeftSep G t₂ := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    [rw [mem_edgeToLeftSep_fst] at hx ⊢; rw [mem_edgeToLeftSep_snd] at hx ⊢] <;>
    have hf := Set.ncard_le_ncard (s := edgeIncident G (.inl x) ∩ t₁.fst)
      (t := edgeIncident G (.inl x) ∩ t₂.fst) (fun e he ↦ ⟨he.1, hle.1 he.2⟩) (Set.toFinite _) <;>
    have hs := Set.ncard_le_ncard (s := edgeIncident G (.inl x) ∩ t₂.snd)
      (t := edgeIncident G (.inl x) ∩ t₁.snd) (fun e he ↦ ⟨he.1, hle.2 he.2⟩) (Set.toFinite _) <;>
    omega

/-- Symmetric `lem:shift_hom`: `edgeToRightSep G` is monotone with respect to `≤`. -/
theorem edgeToRightSep_mono [Finite G.edgeSet]
    {t₁ t₂ : SetSeparation G.edgeSet} (hle : t₁ ≤ t₂) :
    edgeToRightSep G t₁ ≤ edgeToRightSep G t₂ := by
  have _ : Finite (G.comap (Equiv.sumComm Y X)).edgeSet :=
    Finite.of_equiv G.edgeSet (edgeSwapEquiv G).symm
  have hswap : (sepSwapEquiv G).symm t₁ ≤ (sepSwapEquiv G).symm t₂ := by
    rw [SetSeparation.le_iff, sepSwapEquiv_symm_fst, sepSwapEquiv_symm_snd,
      sepSwapEquiv_symm_fst, sepSwapEquiv_symm_snd]
    exact ⟨fun _ h ↦ hle.1 h, fun _ h ↦ hle.2 h⟩
  have h1 := edgeToLeftSep_mono (G.comap (Equiv.sumComm Y X)) hswap
  rw [edgeToLeftSep_swap, edgeToLeftSep_swap, (sepSwapEquiv G).apply_symm_apply,
    (sepSwapEquiv G).apply_symm_apply] at h1
  exact h1

private theorem edgeOrder_setToEdgeSep_eq [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (s : SetSeparation X) :
    edgeOrder G (setToEdgeSep G hG s) =
      (bipartiteCutCard G (s.fst ∩ s.snd) Set.univ : ℝ) / 2 + leftOrder G s := by
  rw [edgeOrder_def, incidenceOrder_def, Fintype.sum_sum_type]
  have hy_eq : (∑ y : Y, fiberOrder (edgeIncident G (.inr y)) (setToEdgeSep G hG s)) =
      leftOrder G s := by
    rw [leftOrder_def, incidenceOrder_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h1 := ncard_rightNeighbors_inter_eq G hG y s.fst (setEdgeLift G s.fst)
      (fun _ hx ↦ mem_setEdgeLift_of_inl_inr G hx)
    have h2 := ncard_rightNeighbors_inter_eq G hG y s.snd (setEdgeLift G s.snd)
      (fun _ hx ↦ mem_setEdgeLift_of_inl_inr G hx)
    have h12 : (edgeIncident G (.inr y) ∩ (setToEdgeSep G hG s).fst ∩
        (setToEdgeSep G hG s).snd).ncard = (rightNeighbors G y ∩ s.fst ∩ s.snd).ncard := by
      rw [setToEdgeSep_fst, setToEdgeSep_snd, Set.inter_assoc, ← setEdgeLift_inter G hG,
        Set.inter_assoc]
      exact ncard_rightNeighbors_inter_eq G hG y (s.fst ∩ s.snd) (setEdgeLift G (s.fst ∩ s.snd))
        (fun _ hx ↦ mem_setEdgeLift_of_inl_inr G hx)
    rw [fiberOrder_def, fiberOrder_def, h12, setToEdgeSep_fst, setToEdgeSep_snd, h1, h2]
  have hx_eq : (∑ x : X, fiberOrder (edgeIncident G (.inl x)) (setToEdgeSep G hG s)) =
      (bipartiteCutCard G (s.fst ∩ s.snd) Set.univ : ℝ) / 2 := by
    rw [bipartiteCutCard_sum_split, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [fiberOrder_def, setToEdgeSep_fst, setToEdgeSep_snd, Set.inter_assoc,
      ← setEdgeLift_inter G hG]
    by_cases hx1 : x ∈ s.fst <;> by_cases hx2 : x ∈ s.snd
    · have h12 : x ∈ s.fst ∩ s.snd := ⟨hx1, hx2⟩
      rw [edgeIncident_inl_inter_setEdgeLift_of_mem G hx1,
        edgeIncident_inl_inter_setEdgeLift_of_mem G hx2,
        edgeIncident_inl_inter_setEdgeLift_of_mem G h12, min_self,
        Set.indicator_of_mem h12, Set.inter_univ, edgeIncident_inl_ncard_eq G hG x]
      ring
    · have hnm : x ∉ s.fst ∩ s.snd := fun h ↦ hx2 h.2
      rw [edgeIncident_inl_inter_setEdgeLift_of_mem G hx1,
        edgeIncident_inl_inter_setEdgeLift_of_notMem G hG hx2,
        edgeIncident_inl_inter_setEdgeLift_of_notMem G hG hnm, Set.indicator_of_notMem hnm]
      simp
    · have hnm : x ∉ s.fst ∩ s.snd := fun h ↦ hx1 h.1
      rw [edgeIncident_inl_inter_setEdgeLift_of_notMem G hG hx1,
        edgeIncident_inl_inter_setEdgeLift_of_mem G hx2,
        edgeIncident_inl_inter_setEdgeLift_of_notMem G hG hnm, Set.indicator_of_notMem hnm]
      simp
    · exact absurd (s.mem_fst_or_snd x) (not_or.mpr ⟨hx1, hx2⟩)
  rw [hx_eq, hy_eq]

/-- `lem:order_shift` (lower bound): `|A, B|_X ≤ |(A, B)^E|_E`. -/
theorem leftOrder_le_edgeOrder_setToEdgeSep [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (s : SetSeparation X) :
    leftOrder G s ≤ edgeOrder G (setToEdgeSep G hG s) := by
  rw [edgeOrder_setToEdgeSep_eq G hG s]
  have hnn : (0 : ℝ) ≤ (bipartiteCutCard G (s.fst ∩ s.snd) Set.univ : ℝ) / 2 := by positivity
  linarith

/-- `lem:order_shift` (upper bound): `|(A, B)^E|_E ≤ 2 * |A, B|_X`. -/
theorem edgeOrder_setToEdgeSep_le_two_mul_leftOrder [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (s : SetSeparation X) :
    edgeOrder G (setToEdgeSep G hG s) ≤ 2 * leftOrder G s := by
  rw [edgeOrder_setToEdgeSep_eq G hG s]
  have hcut : (bipartiteCutCard G (s.fst ∩ s.snd) Set.univ : ℝ) / 2 ≤ leftOrder G s := by
    rw [bipartiteCutCard_eq_sum_right]
    push_cast
    rw [leftOrder_def, incidenceOrder_def, Finset.sum_div]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_univ y), fiberOrder_def, ← Set.inter_assoc]
    have h1 : ((rightNeighbors G y ∩ s.fst ∩ s.snd).ncard : ℝ) ≤
        ((rightNeighbors G y ∩ s.fst).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))
    have h2 : ((rightNeighbors G y ∩ s.fst ∩ s.snd).ncard : ℝ) ≤
        ((rightNeighbors G y ∩ s.snd).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ h ↦ ⟨h.1.1, h.2⟩) (Set.toFinite _))
    have hm := le_min h1 h2
    linarith
  linarith

/-- Symmetric `lem:order_shift` (lower bound): `|C, D|_Y ≤ |(C, D)^E|_E`. -/
theorem rightOrder_le_edgeOrder_rightSetToEdgeSep [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation Y) :
    rightOrder G t ≤ edgeOrder G (rightSetToEdgeSep G hG t) := by
  rw [rightOrder_eq_leftOrder_swap G t, ← sepSwapEquiv_setToEdgeSep G hG t, ← edgeOrder_swap G]
  exact leftOrder_le_edgeOrder_setToEdgeSep _ (comap_le_completeBipartite G hG) t

/-- Symmetric `lem:order_shift` (upper bound): `|(C, D)^E|_E ≤ 2 * |C, D|_Y`. -/
theorem edgeOrder_rightSetToEdgeSep_le_two_mul_rightOrder [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation Y) :
    edgeOrder G (rightSetToEdgeSep G hG t) ≤ 2 * rightOrder G t := by
  rw [rightOrder_eq_leftOrder_swap G t, ← sepSwapEquiv_setToEdgeSep G hG t, ← edgeOrder_swap G]
  exact edgeOrder_setToEdgeSep_le_two_mul_leftOrder _ (comap_le_completeBipartite G hG) t

private theorem edgeOrder_le_of_two_vertex_diff [Fintype X] [Fintype Y]
    {v w : X ⊕ Y} (hne : v ≠ w) (t t' : SetSeparation G.edgeSet)
    (hfst_eq : ∀ z : X ⊕ Y, z ≠ v → z ≠ w →
      edgeIncident G z ∩ t'.fst = edgeIncident G z ∩ t.fst)
    (hsnd_eq : ∀ z : X ⊕ Y, z ≠ v → z ≠ w →
      edgeIncident G z ∩ t'.snd = edgeIncident G z ∩ t.snd)
    (habsZ :
      |((edgeIncident G v ∩ t.fst).ncard : ℤ) - (edgeIncident G v ∩ t.snd).ncard| +
        |((edgeIncident G w ∩ t.fst).ncard : ℤ) - (edgeIncident G w ∩ t.snd).ncard| ≤
      |((edgeIncident G v ∩ t'.fst).ncard : ℤ) - (edgeIncident G v ∩ t'.snd).ncard| +
        |((edgeIncident G w ∩ t'.fst).ncard : ℤ) - (edgeIncident G w ∩ t'.snd).ncard|) :
    edgeOrder G t' ≤ edgeOrder G t := by
  classical
  have hsum : ∀ u : SetSeparation G.edgeSet, edgeOrder G u = fiberOrder (edgeIncident G v) u +
      (fiberOrder (edgeIncident G w) u +
        ∑ z ∈ (Finset.univ.erase v).erase w, fiberOrder (edgeIncident G z) u) := fun u ↦ by
    rw [edgeOrder_def, incidenceOrder_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ w⟩)]
  have heq : ∑ z ∈ (Finset.univ.erase v).erase w, fiberOrder (edgeIncident G z) t' =
      ∑ z ∈ (Finset.univ.erase v).erase w, fiberOrder (edgeIncident G z) t := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hz
    have h12 : edgeIncident G z ∩ t'.fst ∩ t'.snd = edgeIncident G z ∩ t.fst ∩ t.snd := by
      rw [hfst_eq z hz.2.1 hz.1, Set.inter_right_comm, hsnd_eq z hz.2.1 hz.1,
        Set.inter_right_comm]
    rw [fiberOrder_def, fiberOrder_def, h12, hfst_eq z hz.2.1 hz.1, hsnd_eq z hz.2.1 hz.1]
  have hv1 := two_mul_fiberOrder_eq (Set.toFinite (edgeIncident G v)) t'
  have hv0 := two_mul_fiberOrder_eq (Set.toFinite (edgeIncident G v)) t
  have hw1 := two_mul_fiberOrder_eq (Set.toFinite (edgeIncident G w)) t'
  have hw0 := two_mul_fiberOrder_eq (Set.toFinite (edgeIncident G w)) t
  have habsR :
      ((|((edgeIncident G v ∩ t.fst).ncard : ℤ) -
          (edgeIncident G v ∩ t.snd).ncard| : ℤ) : ℝ) +
        ((|((edgeIncident G w ∩ t.fst).ncard : ℤ) -
          (edgeIncident G w ∩ t.snd).ncard| : ℤ) : ℝ) ≤
      ((|((edgeIncident G v ∩ t'.fst).ncard : ℤ) -
          (edgeIncident G v ∩ t'.snd).ncard| : ℤ) : ℝ) +
        ((|((edgeIncident G w ∩ t'.fst).ncard : ℤ) -
          (edgeIncident G w ∩ t'.snd).ncard| : ℤ) : ℝ) := by exact_mod_cast habsZ
  rw [hsum t', hsum t, heq]
  linarith

/-- Union invariance for `lem:move_over`. -/
theorem move_over_union (t : SetSeparation G.edgeSet) (e : G.edgeSet) :
    (t.fst ∪ {e}) ∪ (t.snd \ {e}) = Set.univ := by
  ext e'; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_univ, iff_true]
  by_cases h : e' = e
  · exact Or.inl (Or.inr h)
  · rcases t.mem_fst_or_snd e' with hf | hs <;> [exact Or.inl (Or.inl hf); exact Or.inr ⟨hs, h⟩]

private theorem ncard_inter_insert_eq [Finite G.edgeSet]
    {e : G.edgeSet} {v : X ⊕ Y} {S : Set G.edgeSet}
    (hv : e ∈ edgeIncident G v) (heS : e ∉ S) :
    (edgeIncident G v ∩ (S ∪ {e})).ncard = (edgeIncident G v ∩ S).ncard + 1 := by
  have heq : edgeIncident G v ∩ (S ∪ {e}) = insert e (edgeIncident G v ∩ S) := by
    ext e'; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun hs ↦ Or.inr ⟨h1, hs⟩) Or.inl,
      fun h ↦ h.elim (fun heq' ↦ ⟨heq' ▸ hv, Or.inr heq'⟩) (fun ⟨h1, hs⟩ ↦ ⟨h1, Or.inl hs⟩)⟩
  rw [heq]
  exact Set.ncard_insert_of_notMem (s := edgeIncident G v ∩ S) (fun h ↦ heS h.2) (Set.toFinite _)

private theorem ncard_inter_sdiff_eq {e : G.edgeSet} {v : X ⊕ Y} {S : Set G.edgeSet}
    (hv : e ∈ edgeIncident G v) (heS : e ∈ S) :
    (edgeIncident G v ∩ (S \ {e})).ncard = (edgeIncident G v ∩ S).ncard - 1 := by
  have heq : edgeIncident G v ∩ (S \ {e}) = (edgeIncident G v ∩ S) \ {e} := by
    ext e'; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]; tauto
  rw [heq]
  exact Set.ncard_sdiff_singleton_of_mem (⟨hv, heS⟩ : e ∈ edgeIncident G v ∩ S)

private theorem ncard_inter_union_self_eq {e : G.edgeSet} {v : X ⊕ Y} {S : Set G.edgeSet}
    (heS : e ∈ S) :
    (edgeIncident G v ∩ (S ∪ {e})).ncard = (edgeIncident G v ∩ S).ncard := by
  congr 1; ext e'; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.elim id (fun h ↦ h ▸ heS)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩⟩

private theorem abs_sub_move_over_same {a b c d : ℕ} (hlt : b < a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    |(a : ℤ) - b| + |(c : ℤ) - d| ≤
      |(a : ℤ) - ((b - 1 : ℕ) : ℤ)| + |(c : ℤ) - ((d - 1 : ℕ) : ℤ)| := by
  rw [Nat.cast_sub hb, Nat.cast_sub hd, Nat.cast_one]
  rcases abs_cases ((a : ℤ) - b) with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
    rcases abs_cases ((a : ℤ) - ((b : ℤ) - 1)) with ⟨h3, _⟩ | ⟨_, h4⟩ <;>
    rcases abs_cases ((c : ℤ) - d) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases abs_cases ((c : ℤ) - ((d : ℤ) - 1)) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> omega

private theorem abs_sub_move_over_diff {a b c d : ℕ} (hlt : b < a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    |(a : ℤ) - b| + |(c : ℤ) - d| ≤
      |(((a + 1 : ℕ) : ℤ)) - ((b - 1 : ℕ) : ℤ)| + |(((c + 1 : ℕ) : ℤ)) - ((d - 1 : ℕ) : ℤ)| := by
  rw [Nat.cast_sub hb, Nat.cast_sub hd]; push_cast
  rcases abs_cases ((a : ℤ) - b) with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
    rcases abs_cases ((a : ℤ) + 1 - ((b : ℤ) - 1)) with ⟨h3, _⟩ | ⟨_, h4⟩ <;>
    rcases abs_cases ((c : ℤ) - d) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases abs_cases ((c : ℤ) + 1 - ((d : ℤ) - 1)) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> omega

/-- `lem:move_over`: moving an edge `e` incident with `C^◀_D \ D^◀_C` from `D` to `C` neither
increases `|·|_E` nor changes `(·)^◀`. -/
theorem edgeOrder_move_over [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation G.edgeSet)
    {e : G.edgeSet} (he : e ∈ setEdgeLift G ((edgeToLeftSep G t).fst \ (edgeToLeftSep G t).snd)) :
    let t' : SetSeparation G.edgeSet := ⟨t.fst ∪ {e}, t.snd \ {e}, move_over_union G t e⟩
    edgeOrder G t' ≤ edgeOrder G t ∧ edgeToLeftSep G t' = edgeToLeftSep G t := by
  intro t'
  by_cases hesnd : e ∉ t.snd
  · have hefst : e ∈ t.fst := (t.mem_fst_or_snd e).resolve_right hesnd
    have hteq : t' = t := by
      ext e'
      · simp only [t', Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim id (fun h ↦ h ▸ hefst), Or.inl⟩
      · simp only [t', Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨And.left, fun hs ↦ ⟨hs, fun h ↦ hesnd (h ▸ hs)⟩⟩
    rw [hteq]; exact ⟨le_rfl, rfl⟩
  · push Not at hesnd
    rcases (mem_setEdgeLift_iff G).mp he with ⟨x, ⟨hxfst, hxsnd⟩, hxmem⟩
    rcases edge_eq_s_inl_inr_of_le G hG e with ⟨x', y, _, heq⟩
    have hx' : x' = x := by
      rw [heq, Sym2.mem_iff] at hxmem
      rcases hxmem with h | h <;> [exact (Sum.inl.inj h).symm; cases h]
    rw [hx'] at heq
    have hx_inc : e ∈ edgeIncident G (.inl x) := by
      rw [mem_edgeIncident_iff, heq, Sym2.mem_iff]; exact Or.inl rfl
    have hy_inc : e ∈ edgeIncident G (.inr y) := by
      rw [mem_edgeIncident_iff, heq, Sym2.mem_iff]; exact Or.inr rfl
    have hnot : ∀ z : X ⊕ Y, z ≠ .inl x → z ≠ .inr y → e ∉ edgeIncident G z := by
      intro z hzx hzy hz; rw [mem_edgeIncident_iff, heq, Sym2.mem_iff] at hz; exact hz.elim hzx hzy
    have hf_eq : ∀ z, z ≠ .inl x → z ≠ .inr y →
        edgeIncident G z ∩ t'.fst = edgeIncident G z ∩ t.fst := fun z hzx hzy ↦ by
      ext e'; simp only [t', Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨hi, hf⟩ ↦ ⟨hi, hf.resolve_right (fun h ↦ hnot z hzx hzy (h ▸ hi))⟩,
        fun ⟨hi, hf⟩ ↦ ⟨hi, Or.inl hf⟩⟩
    have hs_eq : ∀ z, z ≠ .inl x → z ≠ .inr y →
        edgeIncident G z ∩ t'.snd = edgeIncident G z ∩ t.snd := fun z hzx hzy ↦ by
      ext e'; simp only [t', Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hi, hs, _⟩ ↦ ⟨hi, hs⟩, fun ⟨hi, hs⟩ ↦ ⟨hi, hs, fun h ↦ hnot z hzx hzy (h ▸ hi)⟩⟩
    have hlt : (edgeIncident G (.inl x) ∩ t.snd).ncard <
        (edgeIncident G (.inl x) ∩ t.fst).ncard := by
      have h1 := (mem_edgeToLeftSep_fst G t x).mp hxfst
      have h2 : ¬ (edgeIncident G (.inl x) ∩ t.fst).ncard ≤
          (edgeIncident G (.inl x) ∩ t.snd).ncard := mt (mem_edgeToLeftSep_snd G t x).mpr hxsnd
      omega
    have hxs := ncard_inter_sdiff_eq G hx_inc hesnd
    have hys := ncard_inter_sdiff_eq G hy_inc hesnd
    have hxb : 1 ≤ (edgeIncident G (.inl x) ∩ t.snd).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, hx_inc, hesnd⟩
    have hyb : 1 ≤ (edgeIncident G (.inr y) ∩ t.snd).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, hy_inc, hesnd⟩
    refine ⟨edgeOrder_le_of_two_vertex_diff G (by simp) t t' hf_eq hs_eq ?_, ?_⟩
    · by_cases hefst : e ∈ t.fst
      · rw [ncard_inter_union_self_eq G (v := .inl x) hefst,
          ncard_inter_union_self_eq G (v := .inr y) hefst, hxs, hys]
        exact abs_sub_move_over_same hlt hxb hyb
      · rw [ncard_inter_insert_eq G hx_inc hefst, ncard_inter_insert_eq G hy_inc hefst, hxs, hys]
        exact abs_sub_move_over_diff hlt hxb hyb
    · have hcard_x : (edgeIncident G (.inl x) ∩ t'.snd).ncard <
          (edgeIncident G (.inl x) ∩ t'.fst).ncard := by
        have hxf := Set.ncard_le_ncard (s := edgeIncident G (.inl x) ∩ t.fst)
          (t := edgeIncident G (.inl x) ∩ t'.fst) (fun e' ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩)
          (Set.toFinite _)
        rw [hxs]; omega
      ext x'
      · by_cases hxx' : x' = x
        · subst hxx'; simp only [mem_edgeToLeftSep_fst, hxfst, iff_true]; exact hcard_x.le
        · have h1 : (Sum.inl x' : X ⊕ Y) ≠ .inl x := fun h ↦ hxx' (Sum.inl.inj h)
          simp only [mem_edgeToLeftSep_fst, hf_eq (.inl x') h1 (by simp),
            hs_eq (.inl x') h1 (by simp)]
      · by_cases hxx' : x' = x
        · subst hxx'; simp only [mem_edgeToLeftSep_snd, hxsnd, iff_false]; omega
        · have h1 : (Sum.inl x' : X ⊕ Y) ≠ .inl x := fun h ↦ hxx' (Sum.inl.inj h)
          simp only [mem_edgeToLeftSep_snd, hf_eq (.inl x') h1 (by simp),
            hs_eq (.inl x') h1 (by simp)]

private theorem edgeOrder_move_over_right [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation G.edgeSet)
    {e : G.edgeSet} (he : e ∈ setEdgeLift G ((edgeToLeftSep G t).snd \ (edgeToLeftSep G t).fst)) :
    let t' : SetSeparation G.edgeSet :=
      SeparationOrder.rev ⟨t.snd ∪ {e}, t.fst \ {e}, move_over_union G (SeparationOrder.rev t) e⟩
    edgeOrder G t' ≤ edgeOrder G t ∧ edgeToLeftSep G t' = edgeToLeftSep G t := by
  intro t'
  have h := edgeOrder_move_over G hG (SeparationOrder.rev t)
    (by simpa only [edgeToLeftSep_rev, SetSeparation.rev_fst, SetSeparation.rev_snd] using he)
  have hteq :
      (⟨(SeparationOrder.rev t).fst ∪ {e}, (SeparationOrder.rev t).snd \ {e},
        move_over_union G (SeparationOrder.rev t) e⟩ : SetSeparation G.edgeSet) =
      ⟨t.snd ∪ {e}, t.fst \ {e}, move_over_union G (SeparationOrder.rev t) e⟩ :=
    SetSeparation.ext rfl rfl
  refine ⟨by simpa [t', hteq, edgeOrder_rev] using h.1, ?_⟩
  have h2 := congrArg SeparationOrder.rev h.2
  rw [hteq, edgeToLeftSep_rev, SeparationOrder.rev_rev] at h2
  dsimp only [t']
  rwa [edgeToLeftSep_rev]

/-- `lem:minimal_induced`: for any `t ∈ S(E)`, there exists `t' ∈ S(E)` with `|t'|_E ≤ |t|_E`
and `(t')^◀ = t^◀` placing `E(A \ B)` inside `C' \ D'` and `E(B \ A)` inside `D' \ C'`. -/
theorem exists_minimal_induced_edgeSep [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation G.edgeSet) :
    ∃ t' : SetSeparation G.edgeSet,
      edgeOrder G t' ≤ edgeOrder G t ∧ edgeToLeftSep G t' = edgeToLeftSep G t ∧
      (∀ e ∈ setEdgeLift G ((edgeToLeftSep G t).fst \ (edgeToLeftSep G t).snd),
        e ∈ t'.fst \ t'.snd) ∧
      (∀ e ∈ setEdgeLift G ((edgeToLeftSep G t).snd \ (edgeToLeftSep G t).fst),
        e ∈ t'.snd \ t'.fst) := by
  let A := (edgeToLeftSep G t).fst
  let B := (edgeToLeftSep G t).snd
  have hdisj : ∀ e : G.edgeSet, ¬ (e ∈ setEdgeLift G (A \ B) ∧ e ∈ setEdgeLift G (B \ A)) := by
    intro e ⟨hL₁, hL₂⟩
    rcases (mem_setEdgeLift_iff G).mp hL₁ with ⟨x₁, hx₁, hm₁⟩
    rcases (mem_setEdgeLift_iff G).mp hL₂ with ⟨x₂, hx₂, hm₂⟩
    rcases edge_eq_s_inl_inr_of_le G hG e with ⟨x, _, _, heq⟩
    rw [heq, Sym2.mem_iff] at hm₁ hm₂
    have h1 : x₁ = x := by rcases hm₁ with h | h <;> [exact Sum.inl.inj h; cases h]
    have h2 : x₂ = x := by rcases hm₂ with h | h <;> [exact Sum.inl.inj h; cases h]
    exact hx₂.2 (h2 ▸ h1 ▸ hx₁.1)
  let m : SetSeparation G.edgeSet → ℕ := fun u ↦
    (setEdgeLift G (A \ B) ∩ u.snd).ncard + (setEdgeLift G (B \ A) ∩ u.fst).ncard
  have hrec : ∀ n : ℕ, ∀ u : SetSeparation G.edgeSet,
      edgeOrder G u ≤ edgeOrder G t → edgeToLeftSep G u = edgeToLeftSep G t → m u = n →
      ∃ t' : SetSeparation G.edgeSet,
        edgeOrder G t' ≤ edgeOrder G t ∧ edgeToLeftSep G t' = edgeToLeftSep G t ∧
        (∀ e ∈ setEdgeLift G (A \ B), e ∈ t'.fst \ t'.snd) ∧
        (∀ e ∈ setEdgeLift G (B \ A), e ∈ t'.snd \ t'.fst) := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hord hsh hm
      by_cases h1 : (setEdgeLift G (A \ B) ∩ u.snd).Nonempty
      · rcases h1 with ⟨e, heAB, he_snd⟩
        let u' : SetSeparation G.edgeSet := ⟨u.fst ∪ {e}, u.snd \ {e}, move_over_union G u e⟩
        obtain ⟨hord', hsh'⟩ := edgeOrder_move_over G hG u (by simpa [A, B, hsh] using heAB)
        have hm1 : (setEdgeLift G (A \ B) ∩ u'.snd).ncard =
            (setEdgeLift G (A \ B) ∩ u.snd).ncard - 1 := by
          have heq : setEdgeLift G (A \ B) ∩ u'.snd = (setEdgeLift G (A \ B) ∩ u.snd) \ {e} := by
            ext e'; simp only [u', Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]; tauto
          rw [heq]; exact Set.ncard_sdiff_singleton_of_mem
            (⟨heAB, he_snd⟩ : e ∈ setEdgeLift G (A \ B) ∩ u.snd)
        have hm2 : (setEdgeLift G (B \ A) ∩ u'.fst).ncard =
            (setEdgeLift G (B \ A) ∩ u.fst).ncard := by
          congr 1; ext e'; simp only [u', Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
          exact ⟨fun ⟨hL, h⟩ ↦ ⟨hL, h.resolve_right (fun h' ↦ hdisj e ⟨heAB, h' ▸ hL⟩)⟩,
            fun ⟨hL, h⟩ ↦ ⟨hL, Or.inl h⟩⟩
        have hpos : 1 ≤ (setEdgeLift G (A \ B) ∩ u.snd).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, heAB, he_snd⟩
        exact ih (m u') (by dsimp [m] at hm ⊢; rw [hm1, hm2]; omega)
          u' (hord'.trans hord) (hsh'.trans hsh) rfl
      · by_cases h2 : (setEdgeLift G (B \ A) ∩ u.fst).Nonempty
        · rcases h2 with ⟨e, heBA, he_fst⟩
          let u' : SetSeparation G.edgeSet := SeparationOrder.rev
            ⟨u.snd ∪ {e}, u.fst \ {e}, move_over_union G (SeparationOrder.rev u) e⟩
          obtain ⟨hord', hsh'⟩ := edgeOrder_move_over_right G hG u
            (by simpa [A, B, hsh] using heBA)
          have hm1 : (setEdgeLift G (A \ B) ∩ u'.snd).ncard =
              (setEdgeLift G (A \ B) ∩ u.snd).ncard := by
            congr 1; ext e'
            simp only [u', SetSeparation.rev_snd, Set.mem_inter_iff, Set.mem_union,
              Set.mem_singleton_iff]
            exact ⟨fun ⟨hL, h⟩ ↦ ⟨hL, h.resolve_right (fun h' ↦ hdisj e ⟨h' ▸ hL, heBA⟩)⟩,
              fun ⟨hL, h⟩ ↦ ⟨hL, Or.inl h⟩⟩
          have hm2 : (setEdgeLift G (B \ A) ∩ u'.fst).ncard =
              (setEdgeLift G (B \ A) ∩ u.fst).ncard - 1 := by
            have heq : setEdgeLift G (B \ A) ∩ u'.fst = (setEdgeLift G (B \ A) ∩ u.fst) \ {e} := by
              ext e'; simp only [u', SetSeparation.rev_fst, Set.mem_inter_iff, Set.mem_sdiff,
                Set.mem_singleton_iff]; tauto
            rw [heq]; exact Set.ncard_sdiff_singleton_of_mem
              (⟨heBA, he_fst⟩ : e ∈ setEdgeLift G (B \ A) ∩ u.fst)
          have hpos : 1 ≤ (setEdgeLift G (B \ A) ∩ u.fst).ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, heBA, he_fst⟩
          exact ih (m u') (by dsimp [m] at hm ⊢; rw [hm1, hm2]; omega)
            u' (hord'.trans hord) (hsh'.trans hsh) rfl
        · refine ⟨u, hord, hsh, ?_, ?_⟩
          · intro e he; have hs : e ∉ u.snd := fun h ↦ h1 ⟨e, he, h⟩
            exact ⟨(u.mem_fst_or_snd e).resolve_right hs, hs⟩
          · intro e he; have hf : e ∉ u.fst := fun h ↦ h2 ⟨e, he, h⟩
            exact ⟨(u.mem_fst_or_snd e).resolve_left hf, hf⟩
  exact hrec (m t) t le_rfl rfl rfl

private theorem abs_sub_le_of_inter_bounds {n1 n2 n3 c d a b : ℕ}
    (ha : a = n1 + n3) (hb : b = n2 + n3)
    (hc1 : n1 ≤ c) (hc2 : c ≤ n1 + n3) (hd1 : n2 ≤ d) (hd2 : d ≤ n2 + n3) :
    |(c : ℤ) - d| ≤ |(a : ℤ) - b| + (n3 : ℤ) := by
  subst ha; subst hb; push_cast
  rcases abs_cases ((c : ℤ) - d) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (((n1 : ℤ) + n3) - ((n2 : ℤ) + n3)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private theorem edgeIncident_inr_inter_subset_cover (hG : G ≤ completeBipartiteGraph X Y)
    {A B : Set X} (huniv : A ∪ B = Set.univ) {S₁ S₂ : Set G.edgeSet}
    (hdisj_lift : ∀ e ∈ setEdgeLift G (B \ A), e ∈ S₂ \ S₁) (y : Y) :
    edgeIncident G (.inr y) ∩ S₁ ⊆
      (edgeIncident G (.inr y) ∩ setEdgeLift G (A \ B)) ∪
        (edgeIncident G (.inr y) ∩ setEdgeLift G (A ∩ B)) := by
  intro e ⟨hy_inc, hf⟩
  rcases edge_eq_s_inl_inr_of_le G hG e with ⟨x, y', _, heq⟩
  have hy' : y' = y := by
    rw [mem_edgeIncident_iff, heq, Sym2.mem_iff] at hy_inc
    rcases hy_inc with h | h <;> [cases h; exact (Sum.inr.inj h).symm]
  subst hy'
  by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A
  · exact Or.inr ⟨hy_inc, (mem_setEdgeLift_iff G).mpr
      ⟨x, ⟨hxA, hxB⟩, by rw [heq]; exact (Sym2.mem_iff).mpr (Or.inl rfl)⟩⟩
  · exact absurd hf (hdisj_lift e ((mem_setEdgeLift_iff G).mpr
      ⟨x, ⟨hxB, hxA⟩, by rw [heq]; exact (Sym2.mem_iff).mpr (Or.inl rfl)⟩)).2
  · exact Or.inl ⟨hy_inc, (mem_setEdgeLift_iff G).mpr
      ⟨x, ⟨hxA, hxB⟩, by rw [heq]; exact (Sym2.mem_iff).mpr (Or.inl rfl)⟩⟩
  · exact absurd (huniv.symm ▸ Set.mem_univ x : x ∈ A ∪ B) (not_or.mpr ⟨hxA, hxB⟩)

private theorem rightNeighbors_inter_ncard_split [Finite X] (y : Y) (A B : Set X) :
    (rightNeighbors G y ∩ A).ncard =
      (rightNeighbors G y ∩ (A \ B)).ncard + (rightNeighbors G y ∩ (A ∩ B)).ncard := by
  classical
  have hu : (rightNeighbors G y ∩ (A \ B)) ∪ (rightNeighbors G y ∩ (A ∩ B)) =
      rightNeighbors G y ∩ A := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hdisj : Disjoint (rightNeighbors G y ∩ (A \ B)) (rightNeighbors G y ∩ (A ∩ B)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.2
  rw [← hu, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- `lem:set_edge_decrease`: `|C^◀_D, D^◀_C|_X ≤ |C, D|_E`. -/
theorem leftOrder_edgeToLeftSep_le [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation G.edgeSet) :
    leftOrder G (edgeToLeftSep G t) ≤ edgeOrder G t := by
  classical
  obtain ⟨t', hord', hsh', hAB', hBA'⟩ := exists_minimal_induced_edgeSep G hG t
  rw [← hsh']
  refine le_trans ?_ hord'
  let A := (edgeToLeftSep G t').fst
  let B := (edgeToLeftSep G t').snd
  have hAB : ∀ e ∈ setEdgeLift G (A \ B), e ∈ t'.fst \ t'.snd := by simpa [A, B, hsh'] using hAB'
  have hBA : ∀ e ∈ setEdgeLift G (B \ A), e ∈ t'.snd \ t'.fst := by simpa [A, B, hsh'] using hBA'
  have hx_sum : (∑ x : X, fiberOrder (edgeIncident G (.inl x)) t') =
      (bipartiteCutCard G (A ∩ B) Set.univ : ℝ) / 2 := by
    rw [bipartiteCutCard_sum_split, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx1 : x ∈ A <;> by_cases hx2 : x ∈ B
    · have heq : (edgeIncident G (.inl x) ∩ t'.fst).ncard =
          (edgeIncident G (.inl x) ∩ t'.snd).ncard := by
        have h1 := (mem_edgeToLeftSep_fst G t' x).mp hx1
        have h2 := (mem_edgeToLeftSep_snd G t' x).mp hx2
        omega
      have h2 := two_mul_fiberOrder_eq (Set.toFinite (edgeIncident G (.inl x))) t'
      rw [heq, sub_self, abs_zero] at h2
      rw [Set.indicator_of_mem (⟨hx1, hx2⟩ : x ∈ A ∩ B), Set.inter_univ,
        ← edgeIncident_inl_ncard_eq G hG x]
      push_cast at h2; linarith
    · have hsub : edgeIncident G (.inl x) ⊆ t'.fst \ t'.snd :=
        fun e he ↦ hAB e ((mem_setEdgeLift_iff G).mpr
          ⟨x, ⟨hx1, hx2⟩, (mem_edgeIncident_iff G).mp he⟩)
      have hf : edgeIncident G (.inl x) ∩ t'.fst = edgeIncident G (.inl x) :=
        Set.inter_eq_left.mpr (fun e he ↦ (hsub he).1)
      have hs : edgeIncident G (.inl x) ∩ t'.snd = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he ↦ (hsub he.1).2 he.2
      simp [fiberOrder_def, hf, hs, Set.indicator_of_notMem (fun h : x ∈ A ∩ B ↦ hx2 h.2)]
    · have hsub : edgeIncident G (.inl x) ⊆ t'.snd \ t'.fst :=
        fun e he ↦ hBA e ((mem_setEdgeLift_iff G).mpr
          ⟨x, ⟨hx2, hx1⟩, (mem_edgeIncident_iff G).mp he⟩)
      have hf : edgeIncident G (.inl x) ∩ t'.fst = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he ↦ (hsub he.1).2 he.2
      have hs : edgeIncident G (.inl x) ∩ t'.snd = edgeIncident G (.inl x) :=
        Set.inter_eq_left.mpr (fun e he ↦ (hsub he).1)
      simp [fiberOrder_def, hf, hs, Set.indicator_of_notMem (fun h : x ∈ A ∩ B ↦ hx1 h.1)]
    · exact absurd ((edgeToLeftSep G t').mem_fst_or_snd x) (not_or.mpr ⟨hx1, hx2⟩)
  have hcut : (bipartiteCutCard G (A ∩ B) Set.univ : ℝ) / 2 =
      ∑ y : Y, ((rightNeighbors G y ∩ (A ∩ B)).ncard : ℝ) / 2 := by
    rw [bipartiteCutCard_eq_sum_right]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [Set.indicator_of_mem (Set.mem_univ y)]
  have hy_bound : ∀ y : Y, fiberOrder (rightNeighbors G y) (edgeToLeftSep G t') ≤
      fiberOrder (edgeIncident G (.inr y)) t' +
        ((rightNeighbors G y ∩ (A ∩ B)).ncard : ℝ) / 2 := fun y ↦ by
    have hE1 := ncard_rightNeighbors_inter_eq G hG y (A \ B) (setEdgeLift G (A \ B))
      (fun _ hx ↦ mem_setEdgeLift_of_inl_inr G hx)
    have hE2 := ncard_rightNeighbors_inter_eq G hG y (B \ A) (setEdgeLift G (B \ A))
      (fun _ hx ↦ mem_setEdgeLift_of_inl_inr G hx)
    have hE3 := ncard_rightNeighbors_inter_eq G hG y (A ∩ B) (setEdgeLift G (A ∩ B))
      (fun _ hx ↦ mem_setEdgeLift_of_inl_inr G hx)
    have hn1 : (rightNeighbors G y ∩ (A \ B)).ncard ≤ (edgeIncident G (.inr y) ∩ t'.fst).ncard :=
      hE1 ▸ Set.ncard_le_ncard (fun e ⟨h1, h2⟩ ↦ ⟨h1, (hAB e h2).1⟩) (Set.toFinite _)
    have hn2 : (rightNeighbors G y ∩ (B \ A)).ncard ≤ (edgeIncident G (.inr y) ∩ t'.snd).ncard :=
      hE2 ▸ Set.ncard_le_ncard (fun e ⟨h1, h2⟩ ↦ ⟨h1, (hBA e h2).1⟩) (Set.toFinite _)
    have hcov1 := edgeIncident_inr_inter_subset_cover G hG (edgeToLeftSep G t').union_eq hBA y
    have hcov2 := edgeIncident_inr_inter_subset_cover G hG
      (Set.union_comm _ _ ▸ (edgeToLeftSep G t').union_eq) hAB y
    rw [Set.inter_comm B A] at hcov2
    have hc : (edgeIncident G (.inr y) ∩ t'.fst).ncard ≤
        (rightNeighbors G y ∩ (A \ B)).ncard + (rightNeighbors G y ∩ (A ∩ B)).ncard :=
      hE1 ▸ hE3 ▸ (Set.ncard_le_ncard hcov1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hd : (edgeIncident G (.inr y) ∩ t'.snd).ncard ≤
        (rightNeighbors G y ∩ (B \ A)).ncard + (rightNeighbors G y ∩ (A ∩ B)).ncard :=
      hE2 ▸ hE3 ▸ (Set.ncard_le_ncard hcov2 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hb : (rightNeighbors G y ∩ B).ncard =
        (rightNeighbors G y ∩ (B \ A)).ncard + (rightNeighbors G y ∩ (A ∩ B)).ncard := by
      simpa only [Set.inter_comm A B] using rightNeighbors_inter_ncard_split G y B A
    have habsR : ((|((edgeIncident G (.inr y) ∩ t'.fst).ncard : ℤ) -
          (edgeIncident G (.inr y) ∩ t'.snd).ncard| : ℤ) : ℝ) ≤
        ((|((rightNeighbors G y ∩ A).ncard : ℤ) - (rightNeighbors G y ∩ B).ncard| : ℤ) : ℝ) +
          ((rightNeighbors G y ∩ (A ∩ B)).ncard : ℝ) := by
      exact_mod_cast abs_sub_le_of_inter_bounds
        (rightNeighbors_inter_ncard_split G y A B) hb hn1 hc hn2 hd
    have hX := two_mul_fiberOrder_eq (Set.toFinite (rightNeighbors G y)) (edgeToLeftSep G t')
    have hE := two_mul_fiberOrder_eq (Set.toFinite (edgeIncident G (.inr y))) t'
    have hcard : ((edgeIncident G (.inr y)).ncard : ℝ) = ((rightNeighbors G y).ncard : ℝ) := by
      exact_mod_cast edgeIncident_inr_ncard_eq G hG y
    change 2 * fiberOrder (rightNeighbors G y) (edgeToLeftSep G t') = _ at hX
    linarith
  calc leftOrder G (edgeToLeftSep G t')
      = ∑ y : Y, fiberOrder (rightNeighbors G y) (edgeToLeftSep G t') := by
        rw [leftOrder_def, incidenceOrder_def]
    _ ≤ ∑ y : Y, (fiberOrder (edgeIncident G (.inr y)) t' +
          ((rightNeighbors G y ∩ (A ∩ B)).ncard : ℝ) / 2) := Finset.sum_le_sum fun y _ ↦ hy_bound y
    _ = (∑ y : Y, fiberOrder (edgeIncident G (.inr y)) t') +
          (∑ x : X, fiberOrder (edgeIncident G (.inl x)) t') := by
        rw [Finset.sum_add_distrib, ← hcut, ← hx_sum]
    _ = edgeOrder G t' := by rw [edgeOrder_def, incidenceOrder_def, Fintype.sum_sum_type, add_comm]

/-- Symmetric `lem:set_edge_decrease`: `|C^▶_D, D^▶_C|_Y ≤ |C, D|_E`. -/
theorem rightOrder_edgeToRightSep_le [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation G.edgeSet) :
    rightOrder G (edgeToRightSep G t) ≤ edgeOrder G t := by
  have ht : t = sepSwapEquiv G ((sepSwapEquiv G).symm t) :=
    ((sepSwapEquiv G).apply_symm_apply t).symm
  rw [ht, rightOrder_eq_leftOrder_swap G, ← edgeToLeftSep_swap G, ← edgeOrder_swap G]
  exact leftOrder_edgeToLeftSep_le _ (comap_le_completeBipartite G hG) ((sepSwapEquiv G).symm t)

/-- Union invariance for `lem:move_to_middle`. -/
theorem move_to_middle_union (t : SetSeparation G.edgeSet) (e : G.edgeSet) :
    (t.fst ∪ {e}) ∪ t.snd = Set.univ := by
  ext e'; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases t.mem_fst_or_snd e' with hf | hs <;> [exact Or.inl (Or.inl hf); exact Or.inr hs]

/-- `lem:move_to_middle`: adding an edge `e` incident with `C^◀_D` to `C` neither increases
`|·|_E` nor decreases `(·)^◀`. -/
theorem edgeOrder_move_to_middle [Fintype X] [Fintype Y]
    (t : SetSeparation G.edgeSet) {e : G.edgeSet}
    (he : e ∈ setEdgeLift G (edgeToLeftSep G t).fst) :
    let t' : SetSeparation G.edgeSet := ⟨t.fst ∪ {e}, t.snd, move_to_middle_union G t e⟩
    edgeOrder G t' ≤ edgeOrder G t ∧ edgeToLeftSep G t ≤ edgeToLeftSep G t' := by
  intro t'
  have hle : edgeToLeftSep G t ≤ edgeToLeftSep G t' :=
    edgeToLeftSep_mono G ⟨Set.subset_union_left, Set.Subset.rfl⟩
  by_cases hefst : e ∈ t.fst
  · have hteq : t' = t := by
      ext e'
      · simp only [t', Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim id (fun h ↦ h ▸ hefst), Or.inl⟩
      · rfl
    rw [hteq]; exact ⟨le_rfl, le_rfl⟩
  · rcases (mem_setEdgeLift_iff G).mp he with ⟨x, hxfst, hxmem⟩
    rcases edge_eq_s_of_mem G hxmem with ⟨w, hne, _, heq⟩
    have hw_inc : e ∈ edgeIncident G w := by
      rw [mem_edgeIncident_iff, heq, Sym2.mem_iff]; exact Or.inr rfl
    have hnot : ∀ z : X ⊕ Y, z ≠ .inl x → z ≠ w → e ∉ edgeIncident G z := by
      intro z hzx hzy hz; rw [mem_edgeIncident_iff, heq, Sym2.mem_iff] at hz; exact hz.elim hzx hzy
    have hf_eq : ∀ z, z ≠ .inl x → z ≠ w →
        edgeIncident G z ∩ t'.fst = edgeIncident G z ∩ t.fst := fun z hzx hzy ↦ by
      ext e'; simp only [t', Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨hi, hf⟩ ↦ ⟨hi, hf.resolve_right (fun h ↦ hnot z hzx hzy (h ▸ hi))⟩,
        fun ⟨hi, hf⟩ ↦ ⟨hi, Or.inl hf⟩⟩
    have hba : ((edgeIncident G (.inl x) ∩ t.snd).ncard : ℤ) ≤
        (edgeIncident G (.inl x) ∩ t.fst).ncard :=
      Int.ofNat_le.mpr ((mem_edgeToLeftSep_fst G t x).mp hxfst)
    refine ⟨edgeOrder_le_of_two_vertex_diff G hne t t' hf_eq (fun _ _ _ ↦ rfl) ?_, hle⟩
    change |((edgeIncident G (.inl x) ∩ t.fst).ncard : ℤ) -
        (edgeIncident G (.inl x) ∩ t.snd).ncard| +
      |((edgeIncident G w ∩ t.fst).ncard : ℤ) - (edgeIncident G w ∩ t.snd).ncard| ≤
      |((edgeIncident G (.inl x) ∩ t'.fst).ncard : ℤ) -
        (edgeIncident G (.inl x) ∩ t.snd).ncard| +
      |((edgeIncident G w ∩ t'.fst).ncard : ℤ) - (edgeIncident G w ∩ t.snd).ncard|
    rw [ncard_inter_insert_eq G ((mem_edgeIncident_iff G).mpr hxmem) hefst,
      ncard_inter_insert_eq G hw_inc hefst]
    push_cast
    rcases abs_cases (((edgeIncident G (.inl x) ∩ t.fst).ncard : ℤ) -
        (edgeIncident G (.inl x) ∩ t.snd).ncard) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (((edgeIncident G (.inl x) ∩ t.fst).ncard : ℤ) + 1 -
          (edgeIncident G (.inl x) ∩ t.snd).ncard) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (((edgeIncident G w ∩ t.fst).ncard : ℤ) -
          (edgeIncident G w ∩ t.snd).ncard) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (((edgeIncident G w ∩ t.fst).ncard : ℤ) + 1 -
          (edgeIncident G w ∩ t.snd).ncard) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Shared bound for `prop:vtx_to_edges` and `prop:vtx_to_edges_profiles`: if
`t₁.fst ∪ t₂.fst ∪ t₃.fst = Set.univ` and `Z ⊆ (t₁^◀).snd ∩ (t₂^◀).snd ∩ (t₃^◀).snd`, then
`|(Z, Set.univ)|_X ≤ |t₁|_E + |t₂|_E + |t₃|_E`. -/
theorem leftOrder_triple_edge_snd_le [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) {t₁ t₂ t₃ : SetSeparation G.edgeSet}
    (huniv : t₁.fst ∪ t₂.fst ∪ t₃.fst = Set.univ)
    {Z : Set X}
    (hZ : Z ⊆ (edgeToLeftSep G t₁).snd ∩ (edgeToLeftSep G t₂).snd ∩ (edgeToLeftSep G t₃).snd) :
    leftOrder G ⟨Z, Set.univ, Set.union_univ Z⟩ ≤
      edgeOrder G t₁ + edgeOrder G t₂ + edgeOrder G t₃ := by
  classical
  have hZ_fiber : ∀ z ∈ Z, ((leftNeighbors G z).ncard : ℝ) / 2 ≤
      fiberOrder (edgeIncident G (.inl z)) t₁ +
        fiberOrder (edgeIncident G (.inl z)) t₂ +
        fiberOrder (edgeIncident G (.inl z)) t₃ := fun z hz ↦ by
    have hbound : ∀ t : SetSeparation G.edgeSet, z ∈ (edgeToLeftSep G t).snd →
        ((edgeIncident G (.inl z) ∩ t.fst).ncard : ℝ) / 2 ≤
          fiberOrder (edgeIncident G (.inl z)) t := fun t hzsnd ↦ by
      have hsub : ((edgeIncident G (.inl z) ∩ t.fst ∩ t.snd).ncard : ℝ) ≤
          ((edgeIncident G (.inl z) ∩ t.fst).ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))
      rw [fiberOrder_def, min_eq_left (Nat.cast_le.mpr ((mem_edgeToLeftSep_snd G t z).mp hzsnd))]
      linarith
    have hz123 := hZ hz
    have hb1 := hbound t₁ hz123.1.1
    have hb2 := hbound t₂ hz123.1.2
    have hb3 := hbound t₃ hz123.2
    have hu : edgeIncident G (.inl z) = (edgeIncident G (.inl z) ∩ t₁.fst) ∪
        (edgeIncident G (.inl z) ∩ t₂.fst) ∪ (edgeIncident G (.inl z) ∩ t₃.fst) := by
      ext e; have he : e ∈ t₁.fst ∪ t₂.fst ∪ t₃.fst := huniv.symm ▸ Set.mem_univ e
      simp only [Set.mem_union, Set.mem_inter_iff] at he ⊢; tauto
    have h12 := Set.ncard_union_le (edgeIncident G (.inl z) ∩ t₁.fst)
      (edgeIncident G (.inl z) ∩ t₂.fst)
    have h123 := Set.ncard_union_le
      ((edgeIncident G (.inl z) ∩ t₁.fst) ∪ (edgeIncident G (.inl z) ∩ t₂.fst))
      (edgeIncident G (.inl z) ∩ t₃.fst)
    rw [← hu, edgeIncident_inl_ncard_eq G hG z] at h123
    have hcov : ((leftNeighbors G z).ncard : ℝ) ≤
        ((edgeIncident G (.inl z) ∩ t₁.fst).ncard : ℝ) +
        ((edgeIncident G (.inl z) ∩ t₂.fst).ncard : ℝ) +
        ((edgeIncident G (.inl z) ∩ t₃.fst).ncard : ℝ) := by
      exact_mod_cast (show (leftNeighbors G z).ncard ≤ _ by omega)
    linarith
  rw [leftOrder_univ_right]
  have hsumX : (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ) / 2) x) ≤
      ∑ x : X, (fiberOrder (edgeIncident G (.inl x)) t₁ +
        fiberOrder (edgeIncident G (.inl x)) t₂ +
        fiberOrder (edgeIncident G (.inl x)) t₃) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ Z
    · rw [Set.indicator_of_mem hx]; exact hZ_fiber x hx
    · rw [Set.indicator_of_notMem hx]
      have f1 := fiberOrder_nonneg (Set.toFinite (edgeIncident G (.inl x))) t₁
      have f2 := fiberOrder_nonneg (Set.toFinite (edgeIncident G (.inl x))) t₂
      have f3 := fiberOrder_nonneg (Set.toFinite (edgeIncident G (.inl x))) t₃
      linarith
  have hsumY : (0 : ℝ) ≤ ∑ y : Y, (fiberOrder (edgeIncident G (.inr y)) t₁ +
      fiberOrder (edgeIncident G (.inr y)) t₂ +
      fiberOrder (edgeIncident G (.inr y)) t₃) := Finset.sum_nonneg fun y _ ↦ by
    have f1 := fiberOrder_nonneg (Set.toFinite (edgeIncident G (.inr y))) t₁
    have f2 := fiberOrder_nonneg (Set.toFinite (edgeIncident G (.inr y))) t₂
    have f3 := fiberOrder_nonneg (Set.toFinite (edgeIncident G (.inr y))) t₃
    linarith
  have htot : (∑ x : X, (fiberOrder (edgeIncident G (.inl x)) t₁ +
        fiberOrder (edgeIncident G (.inl x)) t₂ +
        fiberOrder (edgeIncident G (.inl x)) t₃)) +
      (∑ y : Y, (fiberOrder (edgeIncident G (.inr y)) t₁ +
        fiberOrder (edgeIncident G (.inr y)) t₂ +
        fiberOrder (edgeIncident G (.inr y)) t₃)) =
      edgeOrder G t₁ + edgeOrder G t₂ + edgeOrder G t₃ := by
    simp only [Finset.sum_add_distrib, edgeOrder_def, incidenceOrder_def,
      Fintype.sum_sum_type]; ring
  linarith

end Section42Lemmas

end Papers.arxiv_2109_08398
