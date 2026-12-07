module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Reinhard Diestel, Christian Elbracht, Joshua Erde, and Maximilian Teegen,
"Duality and tangles of set separations", arXiv:2109.08398 (arXiv:2109.08398v2),
https://arxiv.org/abs/2109.08398. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_08398.EdgeLocalMoves

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Edge Tangles, Transfer Theorems, and Double-Shift Inclusions (`arXiv:2109.08398v2`, Section 4.2)

Formalizes the main tangle transfer theorems and corollaries of Section 4.2 (`subsec:tangles_edges`)
of Diestel, Elbracht, Erde, and Teegen (*Duality and tangles of set separations*,
`arXiv:2109.08398v2`) under standard Lean axioms, building on `EdgeShifts.lean` and
`EdgeLocalMoves.lean`.

## Main declarations

- **Tangle transfer (`prop:edges_to_vtx`, `prop:vtx_to_edges`)**:
  `Papers.arxiv_2109_08398.isSetTangle_edgeTangleLeft`,
  `Papers.arxiv_2109_08398.isSetTangle_edgeTangleRight`,
  `Papers.arxiv_2109_08398.isSetTangle_leftTangleEdge`,
  `Papers.arxiv_2109_08398.isSetTangle_rightTangleEdge`.
- **Double-shift & weaker vertex transfers (`cor:double_shift`, `thm:shifttangle_weaker`,
  `thm:double_shift_weaker`)**:
  `Papers.arxiv_2109_08398.double_shift_edge_subset`,
  `Papers.arxiv_2109_08398.double_shift_edge_right_subset`,
  `Papers.arxiv_2109_08398.double_shift_vtx_subset`,
  `Papers.arxiv_2109_08398.isSetTangle_pullbackRight_weaker`,
  `Papers.arxiv_2109_08398.isSetTangle_pullbackLeft_weaker`,
  `Papers.arxiv_2109_08398.double_shift_subset_weaker`.
- **Witnesses & sharpness (`prop:edges_to_vtx` on `K_{3,3} ⊔ {x₀}`)**:
  `Papers.arxiv_2109_08398.k44EdgeTangle`,
  `Papers.arxiv_2109_08398.isSetTangle_k44EdgeTangle`,
  `Papers.arxiv_2109_08398.isSetTangle_k44_edgeToLeft`,
  `Papers.arxiv_2109_08398.k33PlusIsolated`,
  `Papers.arxiv_2109_08398.k33IsolatedSep`,
  `Papers.arxiv_2109_08398.k33EdgeZeroTangle`,
  `Papers.arxiv_2109_08398.isSetTangle_k33EdgeZeroTangle`,
  `Papers.arxiv_2109_08398.sharpness_edges_to_vtx_isolated_fails`.

## Source correspondence

- `DualityASS.tex` (`arXiv:2109.08398v2`, Section 4.2):
  ``, ``, ``,
  ``, ``.
-/

public section

namespace Papers.arxiv_2109_08398

open Combinatorics

/-! ### 1. Tangle Transfer and Double-Shift Theorems (Section 4.2) -/

section EdgeTangleTheorems

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

private theorem not_edgeTangle_pair_of_setToEdgeSep [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) {k : ℝ} {τ : Set (SetSeparation G.edgeSet)}
    (hτ : IsSetTangle (sublevel Set.univ (edgeOrder G) (2 * k)) τ)
    {s : SetSeparation X} (hs1 : setToEdgeSep G hG s ∈ τ)
    {t₀ : SetSeparation G.edgeSet} (ht₀ : t₀ ∈ τ)
    (hshift₀ : edgeToLeftSep G t₀ = SeparationOrder.rev s) : False := by
  classical
  let t₁ := setToEdgeSep G hG s
  have hrec : ∀ n : ℕ, ∀ t : SetSeparation G.edgeSet,
      t ∈ τ → SeparationOrder.rev s ≤ edgeToLeftSep G t →
      ((t₁.snd ∩ t.snd) \ (t₁.fst ∪ t.fst)).ncard = n → False := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht hle hn
      have hne_univ : t₁.fst ∪ t.fst ≠ Set.univ := fun huniv ↦
        hτ.2 hs1 hs1 ht (by rwa [Set.union_self])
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
        ⟨trivial, lt_of_le_of_lt hord' (hτ.1.subset ht).2⟩
      have ht'_mem : t' ∈ τ := by
        rcases hτ.1.mem_or_rev_mem ht'_sub with hm | hrev
        · exact hm
        · exfalso
          have hcov : t.fst ∪ t.fst ∪ (SeparationOrder.rev t').fst = Set.univ := by
            rw [Set.union_self]; exact t.union_eq
          exact hτ.2 ht ht hrev hcov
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

/-- `prop:edges_to_vtx` (with non-isolated `X`-vertices): if `τ` is a tangle of `S_{2k}(E)` and
every `x ∈ X` has at least one neighbor in `Y`, then `τ_X ∩ S_k(X)` is a tangle of `S_k(X)`. -/
theorem isSetTangle_edgeTangleLeft [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hx : ∀ x : X, (leftNeighbors G x).Nonempty)
    {k : ℝ} {τ : Set (SetSeparation G.edgeSet)}
    (hτ : IsSetTangle (sublevel Set.univ (edgeOrder G) (2 * k)) τ) :
    IsSetTangle (sublevel Set.univ (leftOrder G) k)
      (edgeTangleLeft G τ ∩ sublevel Set.univ (leftOrder G) k) := by
  have hanti : ∀ s ∈ edgeTangleLeft G τ ∩ sublevel Set.univ (leftOrder G) k,
      SeparationOrder.rev s ∉ edgeTangleLeft G τ ∩ sublevel Set.univ (leftOrder G) k := by
    intro s hs hrev
    rcases (mem_edgeTangleLeft_iff G).mp hs.1 with ⟨t₁, ht₁, hsh₁⟩
    rcases (mem_edgeTangleLeft_iff G).mp hrev.1 with ⟨t₂, ht₂, hsh₂⟩
    have hlt : edgeOrder G (setToEdgeSep G hG s) < 2 * k := by
      linarith [edgeOrder_setToEdgeSep_le_two_mul_leftOrder G hG s, hs.2.2]
    rcases hτ.1.mem_or_rev_mem ⟨trivial, hlt⟩ with hm | hmrev
    · exact not_edgeTangle_pair_of_setToEdgeSep G hG hτ hm ht₂ hsh₂
    · rw [← setToEdgeSep_rev] at hmrev
      exact not_edgeTangle_pair_of_setToEdgeSep G hG hτ hmrev ht₁
        (by rw [SeparationOrder.rev_rev]; exact hsh₁)
  have hmem_lift : ∀ s ∈ edgeTangleLeft G τ ∩ sublevel Set.univ (leftOrder G) k,
      setToEdgeSep G hG s ∈ τ := by
    intro s hs
    have hlt : edgeOrder G (setToEdgeSep G hG s) < 2 * k := by
      linarith [edgeOrder_setToEdgeSep_le_two_mul_leftOrder G hG s, hs.2.2]
    rcases hτ.1.mem_or_rev_mem ⟨trivial, hlt⟩ with hm | hmrev
    · exact hm
    · exfalso; rw [← setToEdgeSep_rev] at hmrev
      exact hanti s hs ⟨(mem_edgeTangleLeft_iff G).mpr ⟨setToEdgeSep G hG (SeparationOrder.rev s),
        hmrev, edgeToLeftSep_setToEdgeSep G hG hx (SeparationOrder.rev s)⟩,
        ⟨trivial, by simpa only [leftOrder_rev] using hs.2.2⟩⟩
  refine ⟨⟨Set.inter_subset_right, fun s hs ↦ ?_⟩, ?_⟩
  · have hlt : edgeOrder G (setToEdgeSep G hG s) < 2 * k := by
      linarith [edgeOrder_setToEdgeSep_le_two_mul_leftOrder G hG s, hs.2]
    rcases hτ.1.mem_or_rev_mem ⟨trivial, hlt⟩ with hm | hmrev
    · exact ⟨Or.inl ⟨(mem_edgeTangleLeft_iff G).mpr
        ⟨setToEdgeSep G hG s, hm, edgeToLeftSep_setToEdgeSep G hG hx s⟩, hs⟩,
        fun ⟨h1, h2⟩ ↦ hanti s h1 h2⟩
    · rw [← setToEdgeSep_rev] at hmrev
      refine ⟨Or.inr ⟨(mem_edgeTangleLeft_iff G).mpr
        ⟨setToEdgeSep G hG (SeparationOrder.rev s), hmrev,
          edgeToLeftSep_setToEdgeSep G hG hx (SeparationOrder.rev s)⟩,
        ⟨trivial, by simpa only [leftOrder_rev] using hs.2⟩⟩, fun ⟨h1, h2⟩ ↦ hanti s h1 h2⟩
  · intro s₁ s₂ s₃ h₁ h₂ h₃ huniv
    have hcov : (setToEdgeSep G hG s₁).fst ∪ (setToEdgeSep G hG s₂).fst ∪
        (setToEdgeSep G hG s₃).fst = Set.univ := by
      simp only [setToEdgeSep_fst, ← setEdgeLift_union, huniv]
      ext e; simp only [mem_setEdgeLift_iff, Set.mem_univ, true_and, iff_true]
      rcases edge_eq_s_inl_inr_of_le G hG e with ⟨x, _, _, heq⟩
      exact ⟨x, by rw [heq]; exact (Sym2.mem_iff).mpr (Or.inl rfl)⟩
    exact hτ.2 (hmem_lift s₁ h₁) (hmem_lift s₂ h₂) (hmem_lift s₃ h₃) hcov

/-- Symmetric `prop:edges_to_vtx` on `Y`: if `τ` is a tangle of `S_{2k}(E)` and every `y ∈ Y`
has at least one neighbor in `X`, then `τ_Y ∩ S_k(Y)` is a tangle of `S_k(Y)`. -/
theorem isSetTangle_edgeTangleRight [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hy : ∀ y : Y, (rightNeighbors G y).Nonempty)
    {k : ℝ} {τ : Set (SetSeparation G.edgeSet)}
    (hτ : IsSetTangle (sublevel Set.univ (edgeOrder G) (2 * k)) τ) :
    IsSetTangle (sublevel Set.univ (rightOrder G) k)
      (edgeTangleRight G τ ∩ sublevel Set.univ (rightOrder G) k) := by
  let G' := G.comap (Equiv.sumComm Y X)
  have hy' : ∀ y : Y, (leftNeighbors G' y).Nonempty := fun y ↦ by
    change (leftNeighbors (G.comap (Equiv.sumComm Y X)) y).Nonempty
    rw [← rightNeighbors_eq_leftNeighbors_swap G y]
    exact hy y
  let τ' : Set (SetSeparation G'.edgeSet) := (sepSwapEquiv G) ⁻¹' τ
  have hτ' : IsSetTangle (sublevel Set.univ (edgeOrder G') (2 * k)) τ' := by
    refine ⟨⟨fun u hu ↦ ⟨trivial, by rw [edgeOrder_swap G]; exact (hτ.1.subset hu).2⟩,
      fun u hu ↦ ?_⟩, fun u₁ u₂ u₃ hu₁ hu₂ hu₃ huniv ↦ ?_⟩
    · rcases hτ.1.mem_or_rev_mem ⟨trivial, by rw [← edgeOrder_swap G]; exact hu.2⟩ with hm | hmrev
      · refine ⟨Or.inl hm, fun ⟨h1, h2⟩ ↦ ?_⟩
        have h2' : SeparationOrder.rev (sepSwapEquiv G u) ∈ τ := by
          change sepSwapEquiv G (SeparationOrder.rev u) ∈ τ at h2; rwa [sepSwapEquiv_rev] at h2
        exact hτ.1.toIsPartialOrientation h1 h2'
      · have hrev' : SeparationOrder.rev u ∈ τ' := by
          change sepSwapEquiv G (SeparationOrder.rev u) ∈ τ; rwa [sepSwapEquiv_rev]
        exact ⟨Or.inr hrev', fun ⟨h1, _⟩ ↦ hτ.1.toIsPartialOrientation h1 hmrev⟩
    · apply hτ.2 hu₁ hu₂ hu₃
      ext e
      have h : (edgeSwapEquiv G).symm e ∈ u₁.fst ∪ u₂.fst ∪ u₃.fst :=
        huniv.symm ▸ Set.mem_univ ((edgeSwapEquiv G).symm e)
      simpa only [Set.mem_union, sepSwapEquiv_fst, Set.mem_preimage, Set.mem_univ, iff_true] using h
  have hres := isSetTangle_edgeTangleLeft G' (comap_le_completeBipartite G hG) hy' hτ'
  have heq_sub : sublevel Set.univ (leftOrder G') k = sublevel Set.univ (rightOrder G) k := by
    ext t; simp only [mem_sublevel_iff, Set.mem_univ, true_and]; rw [rightOrder_eq_leftOrder_swap]
  have heq_img : edgeTangleLeft G' τ' = edgeTangleRight G τ := by
    ext t; simp only [mem_edgeTangleLeft_iff, mem_edgeTangleRight_iff]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ⟨sepSwapEquiv G u, hu, by rw [← edgeToLeftSep_swap G, heq]⟩,
      fun ⟨v, hv, heq⟩ ↦ ⟨(sepSwapEquiv G).symm v, ?_, ?_⟩⟩
    · change sepSwapEquiv G ((sepSwapEquiv G).symm v) ∈ τ; rwa [(sepSwapEquiv G).apply_symm_apply]
    · rw [edgeToLeftSep_swap G, (sepSwapEquiv G).apply_symm_apply, heq]
  rwa [heq_sub, heq_img] at hres

/-- `prop:vtx_to_edges`: if `τ` is a tangle of `S_{4k}(X)`, then `τ_E ∩ S_k(E)` is a tangle
of `S_k(E)`. -/
theorem isSetTangle_leftTangleEdge [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) {k : ℝ} {τ : Set (SetSeparation X)}
    (hτ : IsSetTangle (sublevel Set.univ (leftOrder G) (4 * k)) τ) :
    IsSetTangle (sublevel Set.univ (edgeOrder G) k)
      (leftTangleEdge G τ ∩ sublevel Set.univ (edgeOrder G) k) := by
  classical
  refine ⟨⟨Set.inter_subset_right, fun t ht ↦ ?_⟩, ?_⟩
  · have hk_pos : 0 < k := lt_of_le_of_lt (edgeOrder_nonneg G t) ht.2
    have hlt : leftOrder G (edgeToLeftSep G t) < 4 * k := by
      linarith [leftOrder_edgeToLeftSep_le G hG t, ht.2]
    rcases hτ.1.mem_or_rev_mem ⟨trivial, hlt⟩ with hm | hmrev
    · refine ⟨Or.inl ⟨(mem_leftTangleEdge_iff G).mpr hm, ht⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      exact hτ.1.toIsPartialOrientation ((mem_leftTangleEdge_iff G).mp h1.1)
        (by simpa only [mem_leftTangleEdge_iff, edgeToLeftSep_rev] using h2.1)
    · refine ⟨Or.inr ⟨by simpa only [mem_leftTangleEdge_iff, edgeToLeftSep_rev] using hmrev,
        ⟨trivial, by simpa only [edgeOrder_rev] using ht.2⟩⟩,
        fun ⟨h1, _⟩ ↦ hτ.1.toIsPartialOrientation ((mem_leftTangleEdge_iff G).mp h1.1) hmrev⟩
  · intro t₁ t₂ t₃ h₁ h₂ h₃ huniv
    let s₁ := edgeToLeftSep G t₁
    let s₂ := edgeToLeftSep G t₂
    let s₃ := edgeToLeftSep G t₃
    let Z : Set X := (s₁.fst ∪ s₂.fst ∪ s₃.fst)ᶜ
    let sZ : SetSeparation X := ⟨Z, Set.univ, Set.union_univ Z⟩
    have hk_pos : 0 < k := lt_of_le_of_lt (edgeOrder_nonneg G t₁) h₁.2.2
    have hZ_sub : Z ⊆ s₁.snd ∩ s₂.snd ∩ s₃.snd := fun z hz ↦
      ⟨⟨(s₁.mem_fst_or_snd z).resolve_left fun h ↦ hz (Or.inl (Or.inl h)),
        (s₂.mem_fst_or_snd z).resolve_left fun h ↦ hz (Or.inl (Or.inr h))⟩,
       (s₃.mem_fst_or_snd z).resolve_left fun h ↦ hz (Or.inr h)⟩
    have hZ_le := leftOrder_triple_edge_snd_le G hG huniv hZ_sub
    have hZ_lt : leftOrder G sZ < 3 * k := by linarith [h₁.2.2, h₂.2.2, h₃.2.2]
    have hsZ : sZ ∈ τ := by
      rcases hτ.1.mem_or_rev_mem ⟨trivial, by linarith⟩ with hm | hrev
      · exact hm
      · exfalso; exact hτ.2 hrev hrev hrev (by ext x; simp)
    have hs₃_lt : leftOrder G s₃ < k :=
      lt_of_le_of_lt (leftOrder_edgeToLeftSep_le G hG t₃) h₃.2.2
    have hsup_lt : leftOrder G (s₃ ⊔ sZ) < 4 * k := by
      linarith [(leftOrder_isSubmodular G).apply s₃ sZ, leftOrder_nonneg G (s₃ ⊓ sZ)]
    have hsup_mem : s₃ ⊔ sZ ∈ τ := by
      rcases hτ.1.mem_or_rev_mem ⟨trivial, hsup_lt⟩ with hm | hrev
      · exact hm
      · exfalso
        have hcov : s₃.fst ∪ sZ.fst ∪ (SeparationOrder.rev (s₃ ⊔ sZ)).fst = Set.univ := by
          ext x; simp only [SetSeparation.rev_fst, SetSeparation.sup_snd, Set.mem_union,
            Set.mem_inter_iff, Set.mem_univ, iff_true]
          rcases s₃.mem_fst_or_snd x with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨h, trivial⟩
        exact hτ.2 ((mem_leftTangleEdge_iff G).mp h₃.1) hsZ hrev hcov
    have hcov3 : s₁.fst ∪ s₂.fst ∪ (s₃ ⊔ sZ).fst = Set.univ := by
      ext x; simp only [SetSeparation.sup_fst, Set.mem_union, Set.mem_univ, iff_true]
      by_cases hx : x ∈ s₁.fst ∪ s₂.fst ∪ s₃.fst
      · rcases hx with (h | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr hx)
    exact hτ.2 ((mem_leftTangleEdge_iff G).mp h₁.1)
      ((mem_leftTangleEdge_iff G).mp h₂.1) hsup_mem hcov3

/-- Symmetric `prop:vtx_to_edges` on `Y`: if `τ` is a tangle of `S_{4k}(Y)`, then
`τ_E ∩ S_k(E)` is a tangle of `S_k(E)`. -/
theorem isSetTangle_rightTangleEdge [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) {k : ℝ} {τ : Set (SetSeparation Y)}
    (hτ : IsSetTangle (sublevel Set.univ (rightOrder G) (4 * k)) τ) :
    IsSetTangle (sublevel Set.univ (edgeOrder G) k)
      (rightTangleEdge G τ ∩ sublevel Set.univ (edgeOrder G) k) := by
  let G' := G.comap (Equiv.sumComm Y X)
  have heq_sub : sublevel Set.univ (rightOrder G) (4 * k) =
      sublevel Set.univ (leftOrder G') (4 * k) := by
    ext t; simp only [mem_sublevel_iff, Set.mem_univ, true_and]; rw [rightOrder_eq_leftOrder_swap]
  have hres := isSetTangle_leftTangleEdge G' (comap_le_completeBipartite G hG) (heq_sub ▸ hτ)
  have heq_edge : sepSwapEquiv G ''
      (leftTangleEdge G' τ ∩ sublevel Set.univ (edgeOrder G') k) =
      rightTangleEdge G τ ∩ sublevel Set.univ (edgeOrder G) k := by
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
  have hres' := isSetTangle_image_sepSwapEquiv G hres
  rwa [heq_subE, heq_edge] at hres'

/-- `cor:double_shift` (part 1, left): if `τ` is a tangle of `S_{8k}(E)` and every `x ∈ X` has
a neighbor in `Y`, then `((τ_X ∩ S_{4k}(X))_E ∩ S_k(E)) ⊆ τ`. -/
theorem double_shift_edge_subset [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hx : ∀ x : X, (leftNeighbors G x).Nonempty)
    {k : ℝ} {τ : Set (SetSeparation G.edgeSet)}
    (hτ : IsSetTangle (sublevel Set.univ (edgeOrder G) (8 * k)) τ) :
    leftTangleEdge G (edgeTangleLeft G τ ∩ sublevel Set.univ (leftOrder G) (4 * k)) ∩
      sublevel Set.univ (edgeOrder G) k ⊆ τ := by
  have hτE := isSetTangle_leftTangleEdge G hG (k := k)
    (isSetTangle_edgeTangleLeft G hG hx (k := 4 * k) ((by ring : (8 * k : ℝ) = 2 * (4 * k)) ▸ hτ))
  intro t ht
  have hk_pos : 0 < k := lt_of_le_of_lt (edgeOrder_nonneg G t) ht.2.2
  rcases hτ.1.mem_or_rev_mem ⟨trivial, by linarith [ht.2.2]⟩ with hm | hmrev
  · exact hm
  · exfalso
    have hrev_ord : edgeOrder G (SeparationOrder.rev t) < k := by
      simpa only [edgeOrder_rev] using ht.2.2
    have hrev_in : SeparationOrder.rev t ∈
        leftTangleEdge G (edgeTangleLeft G τ ∩ sublevel Set.univ (leftOrder G) (4 * k)) ∩
          sublevel Set.univ (edgeOrder G) k :=
      ⟨(mem_leftTangleEdge_iff G).mpr ⟨(mem_edgeTangleLeft_iff G).mpr
        ⟨SeparationOrder.rev t, hmrev, rfl⟩,
        ⟨trivial, by linarith [leftOrder_edgeToLeftSep_le G hG (SeparationOrder.rev t)]⟩⟩,
        ⟨trivial, hrev_ord⟩⟩
    exact hτE.1.toIsPartialOrientation ht hrev_in

/-- `cor:double_shift` (part 1, right): if `τ` is a tangle of `S_{8k}(E)` and every `y ∈ Y`
has a neighbor in `X`, then `((τ_Y ∩ S_{4k}(Y))_E ∩ S_k(E)) ⊆ τ`. -/
theorem double_shift_edge_right_subset [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hy : ∀ y : Y, (rightNeighbors G y).Nonempty)
    {k : ℝ} {τ : Set (SetSeparation G.edgeSet)}
    (hτ : IsSetTangle (sublevel Set.univ (edgeOrder G) (8 * k)) τ) :
    rightTangleEdge G (edgeTangleRight G τ ∩ sublevel Set.univ (rightOrder G) (4 * k)) ∩
      sublevel Set.univ (edgeOrder G) k ⊆ τ := by
  have hτE := isSetTangle_rightTangleEdge G hG (k := k)
    (isSetTangle_edgeTangleRight G hG hy (k := 4 * k) ((by ring : (8 * k : ℝ) = 2 * (4 * k)) ▸ hτ))
  intro t ht
  have hk_pos : 0 < k := lt_of_le_of_lt (edgeOrder_nonneg G t) ht.2.2
  rcases hτ.1.mem_or_rev_mem ⟨trivial, by linarith [ht.2.2]⟩ with hm | hmrev
  · exact hm
  · exfalso
    have hrev_ord : edgeOrder G (SeparationOrder.rev t) < k := by
      simpa only [edgeOrder_rev] using ht.2.2
    have hrev_in : SeparationOrder.rev t ∈
        rightTangleEdge G (edgeTangleRight G τ ∩ sublevel Set.univ (rightOrder G) (4 * k)) ∩
          sublevel Set.univ (edgeOrder G) k :=
      ⟨(mem_rightTangleEdge_iff G).mpr ⟨(mem_edgeTangleRight_iff G).mpr
        ⟨SeparationOrder.rev t, hmrev, rfl⟩,
        ⟨trivial, by linarith [rightOrder_edgeToRightSep_le G hG (SeparationOrder.rev t)]⟩⟩,
        ⟨trivial, hrev_ord⟩⟩
    exact hτE.1.toIsPartialOrientation ht hrev_in

/-- `cor:double_shift` (part 2): if `τ'` is a tangle of `S_{8k}(X)` and every `x ∈ X` has a
neighbor in `Y`, then `((τ'_E ∩ S_{2k}(E))_X ∩ S_k(X)) ⊆ τ'`. -/
theorem double_shift_vtx_subset [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hx : ∀ x : X, (leftNeighbors G x).Nonempty)
    {k : ℝ} {τ' : Set (SetSeparation X)}
    (hτ' : IsSetTangle (sublevel Set.univ (leftOrder G) (8 * k)) τ') :
    edgeTangleLeft G (leftTangleEdge G τ' ∩ sublevel Set.univ (edgeOrder G) (2 * k)) ∩
      sublevel Set.univ (leftOrder G) k ⊆ τ' := by
  have hτX := isSetTangle_edgeTangleLeft G hG hx (k := k)
    (isSetTangle_leftTangleEdge G hG (k := 2 * k) ((by ring : (8 * k : ℝ) = 4 * (2 * k)) ▸ hτ'))
  intro s hs
  have hk_pos : 0 < k := lt_of_le_of_lt (leftOrder_nonneg G s) hs.2.2
  rcases hτ'.1.mem_or_rev_mem ⟨trivial, by linarith [hs.2.2]⟩ with hm | hmrev
  · exact hm
  · exfalso
    have hrev_ord : leftOrder G (SeparationOrder.rev s) < k := by
      simpa only [leftOrder_rev] using hs.2.2
    have hrev_in : SeparationOrder.rev s ∈
        edgeTangleLeft G (leftTangleEdge G τ' ∩ sublevel Set.univ (edgeOrder G) (2 * k)) ∩
          sublevel Set.univ (leftOrder G) k :=
      ⟨(mem_edgeTangleLeft_iff G).mpr ⟨setToEdgeSep G hG (SeparationOrder.rev s),
        ⟨by rwa [mem_leftTangleEdge_iff, edgeToLeftSep_setToEdgeSep G hG hx],
          ⟨trivial, by
            linarith [edgeOrder_setToEdgeSep_le_two_mul_leftOrder G hG (SeparationOrder.rev s)]⟩⟩,
        edgeToLeftSep_setToEdgeSep G hG hx (SeparationOrder.rev s)⟩,
        ⟨trivial, hrev_ord⟩⟩
    exact hτX.1.toIsPartialOrientation hs hrev_in

private theorem pullbackRight_inter_eq_double_edge [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hy : ∀ y : Y, (rightNeighbors G y).Nonempty)
    {k : ℝ} {τ : Set (SetSeparation X)}
    (hτ : IsSetTangle (sublevel Set.univ (leftOrder G) (8 * k)) τ) :
    pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) k =
      edgeTangleRight G (leftTangleEdge G τ ∩ sublevel Set.univ (edgeOrder G) (2 * k)) ∩
        sublevel Set.univ (rightOrder G) k := by
  have hτY := isSetTangle_edgeTangleRight G hG hy (k := k)
    (isSetTangle_leftTangleEdge G hG (k := 2 * k) ((by ring : (8 * k : ℝ) = 4 * (2 * k)) ▸ hτ))
  have hsub : pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) k ⊆
      edgeTangleRight G (leftTangleEdge G τ ∩ sublevel Set.univ (edgeOrder G) (2 * k)) ∩
        sublevel Set.univ (rightOrder G) k := fun t ht ↦
    ⟨(mem_edgeTangleRight_iff G).mpr ⟨rightSetToEdgeSep G hG t,
      ⟨by simpa only [mem_leftTangleEdge_iff, edgeToLeftSep_rightSetToEdgeSep G hG t]
            using (mem_pullbackRight_iff G τ t).mp ht.1,
        ⟨trivial, by linarith [edgeOrder_rightSetToEdgeSep_le_two_mul_rightOrder G hG t, ht.2.2]⟩⟩,
      edgeToRightSep_rightSetToEdgeSep G hG hy t⟩, ht.2⟩
  refine Set.Subset.antisymm hsub fun t ht ↦ ?_
  have hk_pos : 0 < k := lt_of_le_of_lt (rightOrder_nonneg G t) ht.2.2
  rcases hτ.1.mem_or_rev_mem ⟨trivial, by linarith [leftOrder_shiftLeft_le G t, ht.2.2]⟩ with
    hm | hmrev
  · exact ⟨hm, ht.2⟩
  · exfalso
    exact hτY.1.toIsPartialOrientation ht (hsub
      ⟨by simpa only [mem_pullbackRight_iff, shiftLeft_rev] using hmrev,
        ⟨trivial, by simpa only [rightOrder_rev] using ht.2.2⟩⟩)

private theorem pullbackLeft_inter_eq_double_edge [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hx : ∀ x : X, (leftNeighbors G x).Nonempty)
    {k : ℝ} {τ : Set (SetSeparation Y)}
    (hτ : IsSetTangle (sublevel Set.univ (rightOrder G) (8 * k)) τ) :
    pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) k =
      edgeTangleLeft G (rightTangleEdge G τ ∩ sublevel Set.univ (edgeOrder G) (2 * k)) ∩
        sublevel Set.univ (leftOrder G) k := by
  have hτX := isSetTangle_edgeTangleLeft G hG hx (k := k)
    (isSetTangle_rightTangleEdge G hG (k := 2 * k) ((by ring : (8 * k : ℝ) = 4 * (2 * k)) ▸ hτ))
  have hsub : pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) k ⊆
      edgeTangleLeft G (rightTangleEdge G τ ∩ sublevel Set.univ (edgeOrder G) (2 * k)) ∩
        sublevel Set.univ (leftOrder G) k := fun s hs ↦
    ⟨(mem_edgeTangleLeft_iff G).mpr ⟨setToEdgeSep G hG s,
      ⟨by simpa only [mem_rightTangleEdge_iff, edgeToRightSep_setToEdgeSep G hG s]
            using (mem_pullbackLeft_iff G τ s).mp hs.1,
        ⟨trivial, by linarith [edgeOrder_setToEdgeSep_le_two_mul_leftOrder G hG s, hs.2.2]⟩⟩,
      edgeToLeftSep_setToEdgeSep G hG hx s⟩, hs.2⟩
  refine Set.Subset.antisymm hsub fun s hs ↦ ?_
  have hk_pos : 0 < k := lt_of_le_of_lt (leftOrder_nonneg G s) hs.2.2
  rcases hτ.1.mem_or_rev_mem ⟨trivial, by linarith [rightOrder_shiftRight_le G s, hs.2.2]⟩ with
    hm | hmrev
  · exact ⟨hm, hs.2⟩
  · exfalso
    exact hτX.1.toIsPartialOrientation hs (hsub
      ⟨by simpa only [mem_pullbackLeft_iff, shiftRight_rev] using hmrev,
        ⟨trivial, by simpa only [leftOrder_rev] using hs.2.2⟩⟩)

/-- `thm:shifttangle_weaker` (rightward `8k` transfer): if `τ` is a tangle of `S_{8k}(X)` and
every `y ∈ Y` has a neighbor in `X`, then `▷τ ∩ S_k(Y)` is a tangle of `S_k(Y)`. -/
theorem isSetTangle_pullbackRight_weaker [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hy : ∀ y : Y, (rightNeighbors G y).Nonempty)
    {k : ℝ} {τ : Set (SetSeparation X)}
    (hτ : IsSetTangle (sublevel Set.univ (leftOrder G) (8 * k)) τ) :
    IsSetTangle (sublevel Set.univ (rightOrder G) k)
      (pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) k) := by
  rw [pullbackRight_inter_eq_double_edge G hG hy hτ]
  exact isSetTangle_edgeTangleRight G hG hy (k := k)
    (isSetTangle_leftTangleEdge G hG (k := 2 * k) ((by ring : (8 * k : ℝ) = 4 * (2 * k)) ▸ hτ))

/-- `thm:shifttangle_weaker` (leftward `8k` transfer): if `τ` is a tangle of `S_{8k}(Y)` and
every `x ∈ X` has a neighbor in `Y`, then `◁τ ∩ S_k(X)` is a tangle of `S_k(X)`. -/
theorem isSetTangle_pullbackLeft_weaker [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y) (hx : ∀ x : X, (leftNeighbors G x).Nonempty)
    {k : ℝ} {τ : Set (SetSeparation Y)}
    (hτ : IsSetTangle (sublevel Set.univ (rightOrder G) (8 * k)) τ) :
    IsSetTangle (sublevel Set.univ (leftOrder G) k)
      (pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) k) := by
  rw [pullbackLeft_inter_eq_double_edge G hG hx hτ]
  exact isSetTangle_edgeTangleLeft G hG hx (k := k)
    (isSetTangle_rightTangleEdge G hG (k := 2 * k) ((by ring : (8 * k : ℝ) = 4 * (2 * k)) ▸ hτ))

/-- `thm:double_shift_weaker` (`64k` double-shift inclusion): if `τ` is a tangle of `S_{64k}(X)`
and neither `X` nor `Y` has isolated vertices, then `◁(▷τ ∩ S_{8k}(Y)) ∩ S_k(X) ⊆ τ`. -/
theorem double_shift_subset_weaker [Fintype X] [Fintype Y]
    (hG : G ≤ completeBipartiteGraph X Y)
    (hx : ∀ x : X, (leftNeighbors G x).Nonempty)
    (hy : ∀ y : Y, (rightNeighbors G y).Nonempty)
    {k : ℝ} {τ : Set (SetSeparation X)}
    (hτ : IsSetTangle (sublevel Set.univ (leftOrder G) (64 * k)) τ) :
    let τ' := pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) (8 * k)
    let τ'' := pullbackLeft G τ' ∩ sublevel Set.univ (leftOrder G) k
    τ'' ⊆ τ := by
  intro τ' τ'' s hs''
  have hk_pos : 0 < k := lt_of_le_of_lt (leftOrder_nonneg G s) hs''.2.2
  have h64_8 : (64 * k : ℝ) = 8 * (8 * k) := by ring
  have hτ'_eq : τ' =
      edgeTangleRight G (leftTangleEdge G τ ∩ sublevel Set.univ (edgeOrder G) (16 * k)) ∩
        sublevel Set.univ (rightOrder G) (8 * k) := by
    have h := pullbackRight_inter_eq_double_edge G hG hy (k := 8 * k) (h64_8 ▸ hτ)
    rwa [(by ring : (2 * (8 * k) : ℝ) = 16 * k)] at h
  have hτ''_eq : τ'' =
      edgeTangleLeft G (rightTangleEdge G τ' ∩ sublevel Set.univ (edgeOrder G) (2 * k)) ∩
        sublevel Set.univ (leftOrder G) k :=
    pullbackLeft_inter_eq_double_edge G hG hx (k := k)
      (isSetTangle_pullbackRight_weaker G hG hy (k := 8 * k) (h64_8 ▸ hτ))
  have hτE := isSetTangle_leftTangleEdge G hG (k := 16 * k)
    ((by ring : (64 * k : ℝ) = 4 * (16 * k)) ▸ hτ)
  have hmid : rightTangleEdge G τ' ∩ sublevel Set.univ (edgeOrder G) (2 * k) ⊆
      leftTangleEdge G τ ∩ sublevel Set.univ (edgeOrder G) (16 * k) := by
    rw [hτ'_eq, (by ring : (16 * k : ℝ) = 8 * (2 * k)), (by ring : (8 * k : ℝ) = 4 * (2 * k))]
    exact double_shift_edge_right_subset G hG hy (k := 2 * k)
      ((by ring : (16 * k : ℝ) = 8 * (2 * k)) ▸ hτE)
  rw [hτ''_eq] at hs''
  rcases (mem_edgeTangleLeft_iff G).mp hs''.1 with ⟨t, ht_in, rfl⟩
  obtain ⟨htτ, _⟩ := hmid ht_in
  have hτ8 : IsSetTangle (sublevel Set.univ (leftOrder G) (8 * k))
      (τ ∩ sublevel Set.univ (leftOrder G) (8 * k)) := by
    refine ⟨⟨Set.inter_subset_right, fun u hu ↦ ?_⟩,
      fun u₁ u₂ u₃ hu₁ hu₂ hu₃ huniv ↦ hτ.2 hu₁.1 hu₂.1 hu₃.1 huniv⟩
    rcases hτ.1.mem_or_rev_mem ⟨trivial, by linarith [hu.2]⟩ with hm | hrev
    · exact ⟨Or.inl ⟨hm, hu⟩, fun ⟨h1, h2⟩ ↦ hτ.1.toIsPartialOrientation h1.1 h2.1⟩
    · exact ⟨Or.inr ⟨hrev, ⟨trivial, by simpa only [leftOrder_rev] using hu.2⟩⟩,
        fun ⟨h1, _⟩ ↦ hτ.1.toIsPartialOrientation h1.1 hrev⟩
  have htsub : setToEdgeSep G hG (edgeToLeftSep G t) ∈
      leftTangleEdge G (τ ∩ sublevel Set.univ (leftOrder G) (8 * k)) ∩
        sublevel Set.univ (edgeOrder G) (2 * k) := by
    rw [Set.mem_inter_iff, mem_sublevel_iff, mem_leftTangleEdge_iff,
      edgeToLeftSep_setToEdgeSep G hG hx]
    exact ⟨⟨(mem_leftTangleEdge_iff G).mp htτ, ⟨trivial, by linarith [hs''.2.2]⟩⟩, trivial,
      by linarith [edgeOrder_setToEdgeSep_le_two_mul_leftOrder G hG (edgeToLeftSep G t), hs''.2.2]⟩
  exact (double_shift_vtx_subset G hG hx (k := k) hτ8
    ⟨(mem_edgeTangleLeft_iff G).mpr ⟨setToEdgeSep G hG (edgeToLeftSep G t), htsub,
      edgeToLeftSep_setToEdgeSep G hG hx (edgeToLeftSep G t)⟩, hs''.2⟩).1

end EdgeTangleTheorems

/-! ### 2. Intended-Domain Witnesses on `K_{4,4}` and Sharpness on `K_{3,3} ⊔ {x₀}` -/

section WitnessesAndSharpness

/-- Edge tangle on `K_{4,4}` at threshold `3 / 4` pulled back from `k44OrderLtThreeTangle` via
`prop:vtx_to_edges`. -/
noncomputable def k44EdgeTangle : Set (SetSeparation k44Graph.edgeSet) :=
  leftTangleEdge k44Graph k44OrderLtThreeTangle ∩
    sublevel Set.univ (edgeOrder k44Graph) (3 / 4 : ℝ)

/-- Definitional expansion of `k44EdgeTangle`. -/
theorem k44EdgeTangle_def :
    k44EdgeTangle = leftTangleEdge k44Graph k44OrderLtThreeTangle ∩
      sublevel Set.univ (edgeOrder k44Graph) (3 / 4 : ℝ) := by
  unfold k44EdgeTangle; rfl

/-- `k44EdgeTangle` is a genuine edge tangle of `sublevel univ (edgeOrder k44Graph) (3 / 4)` by
`prop:vtx_to_edges` (`isSetTangle_leftTangleEdge`). -/
theorem isSetTangle_k44EdgeTangle :
    IsSetTangle (sublevel Set.univ (edgeOrder k44Graph) (3 / 4 : ℝ)) k44EdgeTangle := by
  have hτ : IsSetTangle (sublevel Set.univ (leftOrder k44Graph) (4 * (3 / 4 : ℝ)))
      k44OrderLtThreeTangle := by
    simpa only [(by norm_num : (4 * (3 / 4 : ℝ)) = 3)] using isSetTangle_k44OrderLtThreeTangle
  exact isSetTangle_leftTangleEdge k44Graph k44_le_completeBipartite hτ

/-- Pushing `k44EdgeTangle` back to `Fin 4` at threshold `3 / 8` yields a vertex tangle by
`prop:edges_to_vtx` (`isSetTangle_edgeTangleLeft`). -/
theorem isSetTangle_k44_edgeToLeft :
    IsSetTangle (sublevel Set.univ (leftOrder k44Graph) (3 / 8 : ℝ))
      (edgeTangleLeft k44Graph k44EdgeTangle ∩
        sublevel Set.univ (leftOrder k44Graph) (3 / 8 : ℝ)) := by
  have hx : ∀ x : Fin 4, (leftNeighbors k44Graph x).Nonempty := fun _ ↦
    ⟨0, by simp [mem_leftNeighbors_iff]⟩
  have hτ : IsSetTangle (sublevel Set.univ (edgeOrder k44Graph) (2 * (3 / 8 : ℝ)))
      k44EdgeTangle := by
    simpa only [(by norm_num : (2 * (3 / 8 : ℝ)) = 3 / 4)] using isSetTangle_k44EdgeTangle
  exact isSetTangle_edgeTangleLeft k44Graph k44_le_completeBipartite hx hτ

/-- Bipartite graph `K_{3,3} ⊔ {x₀}` on `Fin 4 ⊕ Fin 3`, where `x₀ = (3 : Fin 4)` is isolated and
`{0, 1, 2} × Fin 3` forms `K_{3,3}`. -/
def k33PlusIsolated : SimpleGraph (Fin 4 ⊕ Fin 3) where
  Adj u v := match u, v with
    | .inl x, .inr _ => x ≠ 3
    | .inr _, .inl x => x ≠ 3
    | _, _ => False
  symm := ⟨fun u v ↦ by rcases u with x | y <;> rcases v with x' | y' <;> simp⟩
  loopless := ⟨fun u ↦ by rcases u with x | y <;> simp⟩

@[simp, grind =]
theorem k33PlusIsolated_adj_inl_inr (x : Fin 4) (y : Fin 3) :
    k33PlusIsolated.Adj (.inl x) (.inr y) ↔ x ≠ 3 := by
  unfold k33PlusIsolated; rfl

@[simp, grind =]
theorem k33PlusIsolated_adj_inr_inl (y : Fin 3) (x : Fin 4) :
    k33PlusIsolated.Adj (.inr y) (.inl x) ↔ x ≠ 3 := by
  unfold k33PlusIsolated; rfl

/-- `k33PlusIsolated` is a bipartite subgraph of `completeBipartiteGraph (Fin 4) (Fin 3)`. -/
theorem k33PlusIsolated_le_completeBipartite :
    k33PlusIsolated ≤ completeBipartiteGraph (Fin 4) (Fin 3) := by
  unfold k33PlusIsolated
  rintro (x | y) (x' | y') h <;> simp at h ⊢

/-- The isolated vertex `3 : Fin 4` in `k33PlusIsolated` has no incident edges. -/
theorem k33PlusIsolated_edgeIncident_three :
    edgeIncident k33PlusIsolated (.inl 3) = ∅ := by
  ext e; simp only [mem_edgeIncident_iff, Set.mem_empty_iff_false, iff_false]
  intro hinc
  rcases edge_eq_s_inl_inr_of_le k33PlusIsolated k33PlusIsolated_le_completeBipartite e with
    ⟨x, y, hadj, heq⟩
  rw [heq, Sym2.mem_iff] at hinc
  rcases hinc with h | h
  · rw [k33PlusIsolated_adj_inl_inr] at hadj
    exact hadj (Sum.inl.inj h).symm
  · cases h

private theorem k33PlusIsolated_edgeIncident_zero_nonempty :
    (edgeIncident k33PlusIsolated (.inl 0)).Nonempty :=
  ⟨⟨s(.inl 0, .inr 0), (SimpleGraph.mem_edgeSet k33PlusIsolated).mpr
      ((k33PlusIsolated_adj_inl_inr 0 0).mpr (by decide))⟩,
    by simp [edgeIncident_def]⟩

/-- Separation `({3}, {0, 1, 2})` isolating `x₀ = 3` in `Fin 4`. -/
def k33IsolatedSep : SetSeparation (Fin 4) where
  fst := {(3 : Fin 4)}
  snd := {(0 : Fin 4), 1, 2}
  union_eq := by ext x; fin_cases x <;> simp

@[simp, grind =]
theorem k33IsolatedSep_fst : k33IsolatedSep.fst = {(3 : Fin 4)} := by
  unfold k33IsolatedSep; rfl

@[simp, grind =]
theorem k33IsolatedSep_snd : k33IsolatedSep.snd = {(0 : Fin 4), 1, 2} := by
  unfold k33IsolatedSep; rfl

/-- In `k33PlusIsolated`, `k33IsolatedSep` has `leftOrder = 0`. -/
theorem k33PlusIsolated_leftOrder_isolatedSep :
    leftOrder k33PlusIsolated k33IsolatedSep = 0 := by
  rw [leftOrder_def, incidenceOrder_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  have h1 : rightNeighbors k33PlusIsolated y ∩ k33IsolatedSep.fst = ∅ := by
    ext x; simp [mem_rightNeighbors_iff]
  rw [fiberOrder_def, h1]
  simp

/-- Edge tangle on `k33PlusIsolated` at threshold `1 / 2`: separations of `edgeOrder < 1 / 2`
(which necessarily have `edgeOrder = 0`) oriented so that all edges incident with `.inl 0` lie on
the second side. -/
noncomputable def k33EdgeZeroTangle : Set (SetSeparation k33PlusIsolated.edgeSet) :=
  {t ∈ sublevel Set.univ (edgeOrder k33PlusIsolated) (1 / 2 : ℝ) |
    edgeIncident k33PlusIsolated (.inl 0) ⊆ t.snd}

private theorem k33EdgeZeroTangle_split
    {t : SetSeparation k33PlusIsolated.edgeSet}
    (ht : t ∈ sublevel Set.univ (edgeOrder k33PlusIsolated) (1 / 2 : ℝ)) :
    (edgeIncident k33PlusIsolated (.inl 0) ⊆ t.snd ∧
      edgeIncident k33PlusIsolated (.inl 0) ∩ t.fst = ∅) ∨
    (edgeIncident k33PlusIsolated (.inl 0) ⊆ t.fst ∧
      edgeIncident k33PlusIsolated (.inl 0) ∩ t.snd = ∅) := by
  have hfib_le : fiberOrder (edgeIncident k33PlusIsolated (.inl 0)) t ≤
      edgeOrder k33PlusIsolated t := by
    rw [edgeOrder_def, incidenceOrder_def]
    exact Finset.single_le_sum
      (fun v _ ↦ fiberOrder_nonneg (Set.toFinite (edgeIncident k33PlusIsolated v)) t)
      (Finset.mem_univ (Sum.inl 0))
  have hfib_nn : 0 ≤ fiberOrder (edgeIncident k33PlusIsolated (.inl 0)) t :=
    fiberOrder_nonneg (Set.toFinite _) t
  let n := (edgeIncident k33PlusIsolated (.inl 0)).ncard
  let a := (edgeIncident k33PlusIsolated (.inl 0) ∩ t.fst).ncard
  let b := (edgeIncident k33PlusIsolated (.inl 0) ∩ t.snd).ncard
  have h2 : 2 * fiberOrder (edgeIncident k33PlusIsolated (.inl 0)) t =
      (n : ℝ) - ((|(a : ℤ) - b| : ℤ) : ℝ) :=
    two_mul_fiberOrder_eq (Set.toFinite (edgeIncident k33PlusIsolated (.inl 0))) t
  have hn_pos : 1 ≤ n :=
    (Set.ncard_pos (Set.toFinite _)).mpr k33PlusIsolated_edgeIncident_zero_nonempty
  have ha_le : a ≤ n := Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  have hb_le : b ≤ n := Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  have habs_eq : |(a : ℤ) - b| = n := by
    have ht2 := ht.2
    have hltR : (n : ℝ) - ((|(a : ℤ) - b| : ℤ) : ℝ) < 1 := by linarith
    have hnnR : (0 : ℝ) ≤ (n : ℝ) - ((|(a : ℤ) - b| : ℤ) : ℝ) := by linarith
    have hltZ : (n : ℤ) - |(a : ℤ) - b| < 1 := by exact_mod_cast hltR
    have hnnZ : (0 : ℤ) ≤ (n : ℤ) - |(a : ℤ) - b| := by exact_mod_cast hnnR
    omega
  have ha_or_hb : a = 0 ∨ b = 0 := by
    rcases abs_cases ((a : ℤ) - b) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rcases ha_or_hb with ha0 | hb0
  · left
    have heq0 : edgeIncident k33PlusIsolated (.inl 0) ∩ t.fst = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp ha0
    exact ⟨fun e he ↦ (t.mem_fst_or_snd e).resolve_left fun hf ↦
      (heq0 ▸ ⟨he, hf⟩ : e ∈ (∅ : Set k33PlusIsolated.edgeSet)), heq0⟩
  · right
    have heq0 : edgeIncident k33PlusIsolated (.inl 0) ∩ t.snd = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp hb0
    exact ⟨fun e he ↦ (t.mem_fst_or_snd e).resolve_right fun hs ↦
      (heq0 ▸ ⟨he, hs⟩ : e ∈ (∅ : Set k33PlusIsolated.edgeSet)), heq0⟩

/-- `k33EdgeZeroTangle` is a genuine edge tangle of
`sublevel univ (edgeOrder k33PlusIsolated) (1 / 2)`. -/
theorem isSetTangle_k33EdgeZeroTangle :
    IsSetTangle (sublevel Set.univ (edgeOrder k33PlusIsolated) (1 / 2 : ℝ))
      k33EdgeZeroTangle := by
  unfold k33EdgeZeroTangle
  rcases k33PlusIsolated_edgeIncident_zero_nonempty with ⟨e₀, he₀⟩
  refine ⟨⟨fun _ ht ↦ ht.1, fun t ht ↦ ?_⟩, ?_⟩
  · rcases k33EdgeZeroTangle_split ht with ⟨hsnd, hfst0⟩ | ⟨hfst, hsnd0⟩
    · exact ⟨Or.inl ⟨ht, hsnd⟩, fun ⟨_, h2⟩ ↦
        (hfst0 ▸ ⟨he₀, h2.2 he₀⟩ : e₀ ∈ (∅ : Set k33PlusIsolated.edgeSet))⟩
    · exact ⟨Or.inr ⟨⟨trivial, by simpa only [edgeOrder_rev] using ht.2⟩, hfst⟩,
        fun ⟨h1, _⟩ ↦ (hsnd0 ▸ ⟨he₀, h1.2 he₀⟩ : e₀ ∈ (∅ : Set k33PlusIsolated.edgeSet))⟩
  · intro t₁ t₂ t₃ h₁ h₂ h₃ huniv
    have hnot : ∀ t ∈ {t ∈ sublevel Set.univ (edgeOrder k33PlusIsolated) (1 / 2 : ℝ) |
        edgeIncident k33PlusIsolated (.inl 0) ⊆ t.snd}, e₀ ∉ t.fst := fun t ht hf ↦ by
      rcases k33EdgeZeroTangle_split ht.1 with ⟨_, hfst0⟩ | ⟨_, hsnd0⟩
      · exact (hfst0 ▸ ⟨he₀, hf⟩ : e₀ ∈ (∅ : Set k33PlusIsolated.edgeSet))
      · exact (hsnd0 ▸ ⟨he₀, ht.2 he₀⟩ : e₀ ∈ (∅ : Set k33PlusIsolated.edgeSet))
    rcases (huniv.symm ▸ Set.mem_univ e₀ : e₀ ∈ t₁.fst ∪ t₂.fst ∪ t₃.fst) with (hf1 | hf2) | hf3
    · exact hnot t₁ h₁ hf1
    · exact hnot t₂ h₂ hf2
    · exact hnot t₃ h₃ hf3

/-- **Sharpness witness (`prop:edges_to_vtx`)**: on `K_{3,3} ⊔ {x₀}` (`k33PlusIsolated`, which has
an isolated vertex `x₀ = 3`), `k33EdgeZeroTangle` is a tangle of `S_{2k}(E)` (`k = 1 / 4`), yet
`τ_X ∩ S_k(X)` is NOT a tangle of `S_k(X)` because it fails to orient `k33IsolatedSep` of order
`0 < 1 / 4`. Thus the non-isolation hypothesis on `X` is necessary. -/
theorem sharpness_edges_to_vtx_isolated_fails :
    ¬ IsSetTangle (sublevel Set.univ (leftOrder k33PlusIsolated) (1 / 4 : ℝ))
        (edgeTangleLeft k33PlusIsolated k33EdgeZeroTangle ∩
          sublevel Set.univ (leftOrder k33PlusIsolated) (1 / 4 : ℝ)) := by
  intro hT
  have hsub : k33IsolatedSep ∈ sublevel Set.univ (leftOrder k33PlusIsolated) (1 / 4 : ℝ) := by
    rw [mem_sublevel_iff, k33PlusIsolated_leftOrder_isolatedSep]; exact ⟨trivial, by norm_num⟩
  have h3_both : ∀ t : SetSeparation k33PlusIsolated.edgeSet,
      (3 : Fin 4) ∈ (edgeToLeftSep k33PlusIsolated t).fst ∧
        (3 : Fin 4) ∈ (edgeToLeftSep k33PlusIsolated t).snd := fun t ↦ by
    simp [mem_edgeToLeftSep_fst, mem_edgeToLeftSep_snd, k33PlusIsolated_edgeIncident_three]
  rcases hT.1.mem_or_rev_mem hsub with hmem | hrev
  · rcases (mem_edgeTangleLeft_iff k33PlusIsolated).mp hmem.1 with ⟨t, _, heq⟩
    have h3 : (3 : Fin 4) ∈ k33IsolatedSep.snd := heq ▸ (h3_both t).2
    simp at h3
  · rcases (mem_edgeTangleLeft_iff k33PlusIsolated).mp hrev.1 with ⟨t, _, heq⟩
    have h3 : (3 : Fin 4) ∈ (SeparationOrder.rev k33IsolatedSep).fst := heq ▸ (h3_both t).1
    simp at h3

end WitnessesAndSharpness

end Papers.arxiv_2109_08398
