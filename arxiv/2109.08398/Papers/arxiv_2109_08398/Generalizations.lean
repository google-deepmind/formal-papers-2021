module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Reinhard Diestel, Christian Elbracht, Joshua Erde, and Maximilian Teegen,
"Duality and tangles of set separations", arXiv:2109.08398 (arXiv:2109.08398v2),
https://arxiv.org/abs/2109.08398. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_08398.SetSeparationTangles

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Profiles, Push-Forwards, and Bipartition Tangles (`arXiv:2109.08398v2`, Section 4.3)

Formalizes Section 4.3 (`sec:generalisations`; for edge-profile propositions see
`EdgeProfileTangles.lean`) of Diestel, Elbracht, Erde, and Teegen (*Duality and tangles
of set separations*, `arXiv:2109.08398v2`) under standard Lean axioms.

## Main declarations

- **Regular profiles (`thm:shiftprofile`, `thm:double_shift_profile`)**:
  `Papers.arxiv_2109_08398.isRegularProfile_pullbackRight`,
  `Papers.arxiv_2109_08398.isRegularProfile_pullbackLeft`,
  `Papers.arxiv_2109_08398.double_shift_subset_profile_three`,
  `Papers.arxiv_2109_08398.double_shift_subset_profile`.
- **Push-forward subsets (Prop., line 801)**: `Papers.arxiv_2109_08398.pushForwardRight`,
  `Papers.arxiv_2109_08398.pushForwardLeft`,
  `Papers.arxiv_2109_08398.pushForwardRight_subset_pullbackRight`,
  `Papers.arxiv_2109_08398.pushForwardLeft_subset_pullbackLeft`.
- **Bipartition tangles (`thm:shift_bipart`, `thm:double_shift_bipart`)**:
  `Papers.arxiv_2109_08398.shiftRightPartition`,
  `Papers.arxiv_2109_08398.shiftLeftPartition`,
  `Papers.arxiv_2109_08398.leftPartitionOrder`,
  `Papers.arxiv_2109_08398.rightPartitionOrder`,
  `Papers.arxiv_2109_08398.IsLeftPartitionTangle`,
  `Papers.arxiv_2109_08398.IsRightPartitionTangle`,
  `Papers.arxiv_2109_08398.isRightPartitionTangle_pullbackRight`,
  `Papers.arxiv_2109_08398.isLeftPartitionTangle_pullbackLeft`,
  `Papers.arxiv_2109_08398.double_shift_subset_bipart`.
- **Witnesses**: `Papers.arxiv_2109_08398.isRegularProfile_k44_shifted`,
  `Papers.arxiv_2109_08398.isLeftPartitionTangle_k44BipartitionTangle`,
  `Papers.arxiv_2109_08398.isRightPartitionTangle_k44_shifted`,
  `Papers.arxiv_2109_08398.not_isOrientation_pullbackRightPartition_k32_fin3Principal`.

## Source correspondence

- `DualityASS.tex` (`arXiv:2109.08398v2`, Section 4.3):
  ``, ``, Proposition (line 801),
  ``, ``.

## Formalization Notes

None in the results formalized here (`prop:edges_to_vtx_profiles` is in
`EdgeProfileTangles.lean`).
-/

public section

namespace Papers.arxiv_2109_08398

open Combinatorics

private theorem rightNeighbors_comap_sumComm_twice {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (y : Y) :
    rightNeighbors ((G.comap (Equiv.sumComm Y X)).comap (Equiv.sumComm X Y)) y =
      rightNeighbors G y := by
  ext x
  change ((G.comap (Equiv.sumComm Y X)).comap (Equiv.sumComm X Y)).Adj (.inl x) (.inr y) ↔
    G.Adj (.inl x) (.inr y)
  rw [SimpleGraph.comap_adj, SimpleGraph.comap_adj]
  simp

/-! ### 1. Regular Profiles (`thm:shiftprofile`, `thm:double_shift_profile`) -/

section RegularProfiles

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

private theorem leftOrder_le_of_shiftLeft_mem [Fintype X] [Fintype Y] {k : ℝ}
    {t : SetSeparation Y} (ht : t ∈ sublevel Set.univ (rightOrder G) k) :
    leftOrder G (shiftLeft G t) < k :=
  (leftOrder_shiftLeft_le G t).trans_lt ht.2

private theorem rightOrder_pos_lt_mul_three [Fintype X] [Finite Y] {k : ℝ}
    {t : SetSeparation Y} (ht : t ∈ sublevel Set.univ (rightOrder G) k) :
    k ≤ 3 * k := by
  have hnonneg : 0 ≤ rightOrder G t := rightOrder_nonneg G t
  linarith [ht.2]

private theorem isConsistentOrientation_pullbackRight [Fintype X] [Fintype Y] {k : ℝ}
    {P : Set (SetSeparation X)}
    (hP : IsRegularProfile (sublevel Set.univ (leftOrder G) (3 * k)) P) :
    IsConsistentOrientation (pullbackRight G P ∩ sublevel Set.univ (rightOrder G) k) := by
  intro t₁ t₂ hle _ hrev₁ ht₂
  have hle' : shiftLeft G t₁ ≤ shiftLeft G t₂ := shiftLeft_mono G hle
  have hrev_mem : SeparationOrder.rev (shiftLeft G t₁) ∈ P := by
    simpa only [mem_pullbackRight_iff, shiftLeft_rev] using hrev₁.1
  have ht₂_mem : shiftLeft G t₂ ∈ P := ht₂.1
  by_cases heq : SeparationOrder.unoriented (shiftLeft G t₁) =
      SeparationOrder.unoriented (shiftLeft G t₂)
  · rw [SeparationOrder.unoriented_eq_iff] at heq
    rcases heq with heq | heq
    · exact hP.1.1.toIsPartialOrientation (heq ▸ ht₂_mem) hrev_mem
    · have hle_rev : shiftLeft G t₁ ≤ SeparationOrder.rev (shiftLeft G t₁) := heq ▸ hle'
      have hf_sub : (shiftLeft G t₁).fst ⊆ (shiftLeft G t₁).snd := hle_rev.1
      have hsnd_univ : (shiftLeft G t₁).snd = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        rcases (shiftLeft G t₁).mem_fst_or_snd x with h | h
        · exact hf_sub h
        · exact h
      have hrev2 : SeparationOrder.rev (shiftLeft G t₁) = shiftLeft G t₂ :=
        (SeparationOrder.eq_rev_comm.mp heq).symm
      have hfst_univ : (shiftLeft G t₂).fst = Set.univ := by
        rw [← hrev2, SetSeparation.rev_fst, hsnd_univ]
      exact (isRegular_iff_fst_ne_univ P).mp hP.2 ht₂_mem hfst_univ
  · exact hP.1.2.1 hle' heq hrev_mem ht₂_mem

/-- `thm:shiftprofile` (rightward pullback): if `P` is a regular profile of `S_{3k}(X)`, then
`▷P ∩ S_k(Y)` is a regular profile of `S_k(Y)`. -/
theorem isRegularProfile_pullbackRight [Fintype X] [Fintype Y] {k : ℝ}
    {P : Set (SetSeparation X)}
    (hP : IsRegularProfile (sublevel Set.univ (leftOrder G) (3 * k)) P) :
    IsRegularProfile (sublevel Set.univ (rightOrder G) k)
      (pullbackRight G P ∩ sublevel Set.univ (rightOrder G) k) := by
  refine ⟨⟨⟨Set.inter_subset_right, fun t ht ↦ ?_⟩,
    ⟨isConsistentOrientation_pullbackRight G hP, ?_⟩⟩, ?_⟩
  · have hlt : leftOrder G (shiftLeft G t) < 3 * k :=
      (leftOrder_le_of_shiftLeft_mem G ht).trans_le (rightOrder_pos_lt_mul_three G ht)
    rcases hP.1.1.mem_or_rev_mem ⟨trivial, hlt⟩ with hm | hr
    · refine ⟨Or.inl ⟨hm, ht⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      have h2' : SeparationOrder.rev (shiftLeft G t) ∈ P := by
        simpa only [mem_pullbackRight_iff, shiftLeft_rev] using h2.1
      exact hP.1.1.toIsPartialOrientation h1.1 h2'
    · have htr : SeparationOrder.rev t ∈ sublevel Set.univ (rightOrder G) k :=
        ⟨trivial, by simpa only [rightOrder_rev] using ht.2⟩
      refine ⟨Or.inr ⟨by simpa only [mem_pullbackRight_iff, shiftLeft_rev] using hr, htr⟩,
        fun ⟨h1, _⟩ ↦ ?_⟩
      exact hP.1.1.toIsPartialOrientation h1.1 hr
  · intro t₁ t₂ ht₁ ht₂ hrev₁₂
    let t₃ := SeparationOrder.rev (t₁ ⊔ t₂)
    let s₁ := shiftLeft G t₁
    let s₂ := shiftLeft G t₂
    let s₃ := shiftLeft G t₃
    have hk_pos : 0 < k := lt_of_le_of_lt (rightOrder_nonneg G t₁) ht₁.2.2
    have hs₁_lt : leftOrder G s₁ < k := leftOrder_le_of_shiftLeft_mem G ht₁.2
    have hs₂_lt : leftOrder G s₂ < k := leftOrder_le_of_shiftLeft_mem G ht₂.2
    have hs₃_lt : leftOrder G s₃ < k := leftOrder_le_of_shiftLeft_mem G hrev₁₂.2
    have h12_lt : leftOrder G (s₁ ⊔ s₂) < 2 * k := by
      have hsub := (leftOrder_isSubmodular G).apply s₁ s₂
      have hinf := leftOrder_nonneg G (s₁ ⊓ s₂)
      linarith
    have h12_mem : s₁ ⊔ s₂ ∈ P := by
      rcases hP.1.1.mem_or_rev_mem ⟨trivial, by linarith⟩ with hm | hr
      · exact hm
      · exact absurd hr (hP.1.2.2 ht₁.1 ht₂.1)
    let w := s₁ ⊔ s₂ ⊔ s₃
    have hw_lt : leftOrder G w < 3 * k := by
      have hsub := (leftOrder_isSubmodular G).apply (s₁ ⊔ s₂) s₃
      have hinf := leftOrder_nonneg G ((s₁ ⊔ s₂) ⊓ s₃)
      linarith
    have hw_mem : w ∈ P := by
      rcases hP.1.1.mem_or_rev_mem ⟨trivial, hw_lt⟩ with hm | hr
      · exact hm
      · exact absurd hr (hP.1.2.2 h12_mem hrev₁₂.1)
    have huniv : t₁.fst ∪ t₂.fst ∪ t₃.fst = Set.univ := by
      ext y
      simp only [t₃, SetSeparation.rev_fst, SetSeparation.sup_snd, Set.mem_union,
        Set.mem_inter_iff, Set.mem_univ, iff_true]
      rcases t₁.mem_fst_or_snd y with h1 | h1 <;> rcases t₂.mem_fst_or_snd y with h2 | h2 <;>
        tauto
    have hsnd_eq : (shiftLeft G t₁).snd ∩ (shiftLeft G t₂).snd ∩ (shiftLeft G t₃).snd = w.snd := by
      rfl
    let s₀ : SetSeparation X := ⟨w.snd, Set.univ, Set.union_univ w.snd⟩
    have hs₀_lt : leftOrder G s₀ < 3 * k := by
      have hle := leftOrder_triple_snd_le G huniv
      rw [hsnd_eq] at hle
      linarith [ht₁.2.2, ht₂.2.2, hrev₁₂.2.2]
    have hs₀_mem : s₀ ∈ P := by
      rcases hP.1.1.mem_or_rev_mem ⟨trivial, hs₀_lt⟩ with hm | hr
      · exact hm
      · exfalso
        exact (isRegular_iff_fst_ne_univ P).mp hP.2 hr rfl
    have hsup_eq : w ⊔ s₀ = SeparationOrder.rev s₀ := by
      ext x
      · simp [s₀, w.union_eq]
      · simp [s₀]
    have hrev_sup : SeparationOrder.rev (w ⊔ s₀) ∈ P := by
      simpa only [hsup_eq, SeparationOrder.rev_rev] using hs₀_mem
    exact hP.1.2.2 hw_mem hs₀_mem hrev_sup
  · rw [isRegular_iff_fst_ne_univ]
    intro t ht hfst
    have hsfst : (shiftLeft G t).fst = Set.univ := by
      ext x
      simp only [mem_shiftLeft_fst, Set.mem_univ, iff_true]
      have hsub : leftNeighbors G x ∩ t.snd ⊆ leftNeighbors G x ∩ t.fst := by
        intro y hy
        exact ⟨hy.1, hfst.symm ▸ trivial⟩
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact (isRegular_iff_fst_ne_univ P).mp hP.2 ht.1 hsfst

/-- `thm:shiftprofile` (symmetry counterpart): if `P` is a regular profile of `S_{3k}(Y)`, then
`◁P ∩ S_k(X)` is a regular profile of `S_k(X)`. -/
theorem isRegularProfile_pullbackLeft [Fintype X] [Fintype Y] {k : ℝ}
    {P : Set (SetSeparation Y)}
    (hP : IsRegularProfile (sublevel Set.univ (rightOrder G) (3 * k)) P) :
    IsRegularProfile (sublevel Set.univ (leftOrder G) k)
      (pullbackLeft G P ∩ sublevel Set.univ (leftOrder G) k) := by
  let G' := G.comap (Equiv.sumComm Y X)
  have heq_sub : sublevel Set.univ (rightOrder G) (3 * k) =
      sublevel Set.univ (leftOrder G') (3 * k) := by
    ext t; simp [rightOrder_eq_leftOrder_swap, G']
  have hP' : IsRegularProfile (sublevel Set.univ (leftOrder G') (3 * k)) P := heq_sub ▸ hP
  have hres := isRegularProfile_pullbackRight G' hP'
  have heq_subL : sublevel Set.univ (rightOrder G') k = sublevel Set.univ (leftOrder G) k := by
    ext s
    have hr : rightOrder G' s = leftOrder G s := by
      rw [rightOrder_eq_leftOrder_swap]
      simp only [leftOrder_def, incidenceOrder_def, G', rightNeighbors_comap_sumComm_twice]
    simp [hr]
  have heq_pb : pullbackRight G' P ∩ sublevel Set.univ (leftOrder G) k =
      pullbackLeft G P ∩ sublevel Set.univ (leftOrder G) k := by
    ext s
    have hsl : shiftLeft G' s = shiftRight G s := by
      rw [shiftLeft_eq_shiftRight_swap]
      ext y <;> simp [G', rightNeighbors_eq_leftNeighbors_swap]
    simp [hsl]
  rw [heq_subL] at hres
  rwa [heq_pb] at hres

/-- Strengthened `3k` variant of `thm:double_shift_profile`: if `P` is a regular profile of
`S_{3k}(X)`, `P' = ▷P ∩ S_k(Y)`, and `P'' = ◁P' ∩ S_k(X)`, then `P'' ⊆ P`. -/
theorem double_shift_subset_profile_three [Fintype X] [Fintype Y] {k : ℝ}
    {P : Set (SetSeparation X)}
    (hP : IsRegularProfile (sublevel Set.univ (leftOrder G) (3 * k)) P) :
    let P' := pullbackRight G P ∩ sublevel Set.univ (rightOrder G) k
    let P'' := pullbackLeft G P' ∩ sublevel Set.univ (leftOrder G) k
    P'' ⊆ P := by
  intro P' P'' s hs''
  have hs_nonneg : 0 ≤ leftOrder G s := leftOrder_nonneg G s
  have hs_lt : leftOrder G s < k := hs''.2.2
  have hs_sub : s ∈ sublevel Set.univ (leftOrder G) (3 * k) := ⟨trivial, by linarith⟩
  by_contra hnot
  have hrev_s : SeparationOrder.rev s ∈ P := (hP.1.1.rev_mem_iff hs_sub).mpr hnot
  let t := shiftRight G s
  let s' := shiftLeft G t
  have hs'_mem : s' ∈ P := hs''.1.1
  have hs'_lt : leftOrder G s' < k := by
    calc leftOrder G s' ≤ rightOrder G t := leftOrder_shiftLeft_le G t
    _ ≤ leftOrder G s := rightOrder_shiftRight_le G s
    _ < k := hs_lt
  let Z : Set X := (s.snd ∪ s'.fst)ᶜ
  let sZ : SetSeparation X := ⟨Z, Set.univ, Set.union_univ Z⟩
  have hsZ_lt : leftOrder G sZ < k := by
    have hgap := leftOrder_doubleShift_gap_le G s
    linarith
  have hsZ_mem : sZ ∈ P := by
    rcases hP.1.1.mem_or_rev_mem ⟨trivial, by linarith⟩ with hm | hr
    · exact hm
    · exact absurd rfl ((isRegular_iff_fst_ne_univ P).mp hP.2 hr)
  let u := SeparationOrder.rev s ⊔ sZ
  have hu_lt : leftOrder G u < 2 * k := by
    have hsub := (leftOrder_isSubmodular G).apply (SeparationOrder.rev s) sZ
    have hinf := leftOrder_nonneg G (SeparationOrder.rev s ⊓ sZ)
    have hrev_lt : leftOrder G (SeparationOrder.rev s) < k := by
      simpa only [leftOrder_rev] using hs_lt
    linarith
  have hu_mem : u ∈ P := by
    rcases hP.1.1.mem_or_rev_mem ⟨trivial, by linarith⟩ with hm | hr
    · exact hm
    · exact absurd hr (hP.1.2.2 hrev_s hsZ_mem)
  have hus'_lt : leftOrder G (u ⊔ s') < 3 * k := by
    have hsub := (leftOrder_isSubmodular G).apply u s'
    have hinf := leftOrder_nonneg G (u ⊓ s')
    linarith
  have hfst_univ : (u ⊔ s').fst = Set.univ := by
    ext x
    simp only [u, SetSeparation.sup_fst, SetSeparation.rev_fst, Set.mem_union, Set.mem_univ,
      iff_true]
    by_cases hx : x ∈ s.snd ∪ s'.fst
    · rcases hx with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inl (Or.inr hx)
  have hrev_us'_lt : leftOrder G (SeparationOrder.rev (u ⊔ s')) < 3 * k := by
    simpa only [leftOrder_rev] using hus'_lt
  have hrev_us'_mem : SeparationOrder.rev (u ⊔ s') ∈ P := by
    rcases hP.1.1.mem_or_rev_mem ⟨trivial, hrev_us'_lt⟩ with hm | hr
    · exact hm
    · exact absurd hfst_univ ((isRegular_iff_fst_ne_univ P).mp hP.2 hr)
  exact hP.1.2.2 hu_mem hs'_mem hrev_us'_mem

/-- `thm:double_shift_profile`: if `P` is a regular profile of `S_{9k}(X)`, `P' = ▷P ∩ S_k(Y)`,
and `P'' = ◁P' ∩ S_k(X)`, then `P'' ⊆ P`. -/
theorem double_shift_subset_profile [Fintype X] [Fintype Y] {k : ℝ}
    {P : Set (SetSeparation X)}
    (hP : IsRegularProfile (sublevel Set.univ (leftOrder G) (9 * k)) P) :
    let P' := pullbackRight G P ∩ sublevel Set.univ (rightOrder G) k
    let P'' := pullbackLeft G P' ∩ sublevel Set.univ (leftOrder G) k
    P'' ⊆ P := by
  intro P' P'' s hs''
  have hk_pos : 0 < k := lt_of_le_of_lt (leftOrder_nonneg G s) hs''.2.2
  have h3_le_9 : 3 * k ≤ 9 * k := by linarith
  let P₃ := P ∩ sublevel Set.univ (leftOrder G) (3 * k)
  have hP₃ : IsRegularProfile (sublevel Set.univ (leftOrder G) (3 * k)) P₃ := by
    refine ⟨⟨hP.1.1.inter_subset ((isRevClosed_univ.sublevel (leftOrder_rev G) (3 * k)))
      (sublevel_mono_right h3_le_9), ⟨?_, ?_⟩⟩, ?_⟩
    · intro r₁ r₂ hle hne hr₁ hr₂
      exact hP.1.2.1 hle hne hr₁.1 hr₂.1
    · intro r₁ r₂ hr₁ hr₂ hrev
      exact hP.1.2.2 hr₁.1 hr₂.1 hrev.1
    · rw [isRegular_iff_fst_ne_univ]
      intro r hr
      exact (isRegular_iff_fst_ne_univ P).mp hP.2 hr.1
  have hs_in_double₃ : s ∈
      pullbackLeft G (pullbackRight G P₃ ∩ sublevel Set.univ (rightOrder G) k) ∩
        sublevel Set.univ (leftOrder G) k := by
    refine ⟨⟨⟨hs''.1.1, ⟨trivial, ?_⟩⟩, hs''.1.2⟩, hs''.2⟩
    have hle : leftOrder G (shiftLeft G (shiftRight G s)) ≤ rightOrder G (shiftRight G s) :=
      leftOrder_shiftLeft_le G (shiftRight G s)
    have hlt : rightOrder G (shiftRight G s) < k := hs''.1.2.2
    linarith
  exact (double_shift_subset_profile_three G hP₃ hs_in_double₃).1

end RegularProfiles

/-! ### 2. Push-Forward Operations (Section 4.3, Proposition Line 801) -/

section PushForward

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- Push-forward `τ^▷ := {(A, B)^▷ | (A, B) ∈ τ}` of a set of separations of `X`. -/
@[expose] noncomputable def pushForwardRight (τ : Set (SetSeparation X)) :
    Set (SetSeparation Y) :=
  shiftRight G '' τ

/-- Definitional expansion of `pushForwardRight`. -/
theorem pushForwardRight_def (τ : Set (SetSeparation X)) :
    pushForwardRight G τ = shiftRight G '' τ := rfl

@[simp, grind =]
theorem mem_pushForwardRight_iff (τ : Set (SetSeparation X)) (t : SetSeparation Y) :
    t ∈ pushForwardRight G τ ↔ ∃ s ∈ τ, shiftRight G s = t := Iff.rfl

/-- Push-forward `τ^◁ := {(C, D)^◁ | (C, D) ∈ τ}` of a set of separations of `Y`. -/
@[expose] noncomputable def pushForwardLeft (τ : Set (SetSeparation Y)) :
    Set (SetSeparation X) :=
  shiftLeft G '' τ

/-- Definitional expansion of `pushForwardLeft`. -/
theorem pushForwardLeft_def (τ : Set (SetSeparation Y)) :
    pushForwardLeft G τ = shiftLeft G '' τ := rfl

@[simp, grind =]
theorem mem_pushForwardLeft_iff (τ : Set (SetSeparation Y)) (s : SetSeparation X) :
    s ∈ pushForwardLeft G τ ↔ ∃ t ∈ τ, shiftLeft G t = s := Iff.rfl

/-- Section 4.3, Proposition (line 801): if `τ` is a tangle of `S_{16k}(X)`, then
`(τ ∩ S_k(X))^▷ ⊆ ▷τ`. -/
theorem pushForwardRight_subset_pullbackRight [Finite X] [Fintype Y] {k : ℝ}
    {τ : Set (SetSeparation X)}
    (hτ : IsSetTangle (sublevel Set.univ (leftOrder G) (16 * k)) τ) :
    pushForwardRight G (τ ∩ sublevel Set.univ (leftOrder G) k) ⊆ pullbackRight G τ := by
  let _ : Fintype X := Fintype.ofFinite X
  rintro t ⟨s, ⟨hsτ, hs_sub⟩, rfl⟩
  have h16 : 4 * (4 * k) = 16 * k := by ring
  have hτ' : IsSetTangle (sublevel Set.univ (rightOrder G) (4 * k))
      (pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) (4 * k)) :=
    isSetTangle_pullbackRight G (h16 ▸ hτ)
  have hτ'' : IsSetTangle (sublevel Set.univ (leftOrder G) k)
      (pullbackLeft G (pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) (4 * k)) ∩
        sublevel Set.univ (leftOrder G) k) :=
    isSetTangle_pullbackLeft G hτ'
  have hsub : pullbackLeft G (pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) (4 * k)) ∩
      sublevel Set.univ (leftOrder G) k ⊆ τ :=
    double_shift_subset_set G hτ
  have hrev_not : SeparationOrder.rev s ∉
      pullbackLeft G (pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) (4 * k)) ∩
        sublevel Set.univ (leftOrder G) k := by
    intro hmem
    exact hτ.1.toIsPartialOrientation hsτ (hsub hmem)
  have hs_in : s ∈
      pullbackLeft G (pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) (4 * k)) ∩
        sublevel Set.univ (leftOrder G) k :=
    (hτ''.1.mem_or_rev_mem hs_sub).resolve_right hrev_not
  exact hs_in.1.1

/-- Symmetric counterpart to the Proposition on line 801: if `τ` is a tangle of `S_{16k}(Y)`, then
`(τ ∩ S_k(Y))^◁ ⊆ ◁τ`. -/
theorem pushForwardLeft_subset_pullbackLeft [Fintype X] [Finite Y] {k : ℝ}
    {τ : Set (SetSeparation Y)}
    (hτ : IsSetTangle (sublevel Set.univ (rightOrder G) (16 * k)) τ) :
    pushForwardLeft G (τ ∩ sublevel Set.univ (rightOrder G) k) ⊆ pullbackLeft G τ := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rintro s ⟨t, ⟨htτ, ht_sub⟩, rfl⟩
  have h16 : 4 * (4 * k) = 16 * k := by ring
  have hτ' : IsSetTangle (sublevel Set.univ (leftOrder G) (4 * k))
      (pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) (4 * k)) :=
    isSetTangle_pullbackLeft G (h16 ▸ hτ)
  have hτ'' : IsSetTangle (sublevel Set.univ (rightOrder G) k)
      (pullbackRight G (pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) (4 * k)) ∩
        sublevel Set.univ (rightOrder G) k) :=
    isSetTangle_pullbackRight G hτ'
  let G' := G.comap (Equiv.sumComm Y X)
  have heq_sub : sublevel Set.univ (rightOrder G) (16 * k) =
      sublevel Set.univ (leftOrder G') (16 * k) := by
    ext u; simp [rightOrder_eq_leftOrder_swap, G']
  have hsub := double_shift_subset_set G' (heq_sub ▸ hτ)
  dsimp only at hsub
  have heq_pbL : pullbackRight G' τ ∩ sublevel Set.univ (leftOrder G) (4 * k) =
      pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) (4 * k) := by
    ext u
    have hsl : shiftLeft G' u = shiftRight G u := by
      rw [shiftLeft_eq_shiftRight_swap]
      ext y <;> simp [G', rightNeighbors_eq_leftNeighbors_swap]
    simp [hsl]
  have heq_subL : sublevel Set.univ (rightOrder G') (4 * k) =
      sublevel Set.univ (leftOrder G) (4 * k) := by
    ext u
    have hr : rightOrder G' u = leftOrder G u := by
      rw [rightOrder_eq_leftOrder_swap]
      simp only [leftOrder_def, incidenceOrder_def, G', rightNeighbors_comap_sumComm_twice]
    simp [hr]
  have heq_pbR : pullbackLeft G' (pullbackRight G' τ ∩ sublevel Set.univ (rightOrder G') (4 * k)) ∩
      sublevel Set.univ (leftOrder G') k =
      pullbackRight G (pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) (4 * k)) ∩
        sublevel Set.univ (rightOrder G) k := by
    ext u
    rw [heq_subL, heq_pbL]
    have hsr : shiftRight G' u = shiftLeft G u := by
      rw [shiftLeft_eq_shiftRight_swap]
    have hord : leftOrder G' u = rightOrder G u := (rightOrder_eq_leftOrder_swap G u).symm
    simp [hsr, hord]
  rw [heq_pbR] at hsub
  have hrev_not : SeparationOrder.rev t ∉
      pullbackRight G (pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) (4 * k)) ∩
        sublevel Set.univ (rightOrder G) k := by
    intro hmem
    exact hτ.1.toIsPartialOrientation htτ (hsub hmem)
  have ht_in : t ∈
      pullbackRight G (pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) (4 * k)) ∩
        sublevel Set.univ (rightOrder G) k :=
    (hτ''.1.mem_or_rev_mem ht_sub).resolve_right hrev_not
  exact ht_in.1.1

end PushForward

/-! ### 3. Oriented Bipartition Shifts, Order Functions, and Tangles
(`thm:shift_bipart`, `thm:double_shift_bipart`) -/

section BipartitionTangles

/-- Oriented bipartition shift `(A, B)^▷ := (C, D) ∈ B(Y)` (Section 4.3, line 818). -/
@[expose] noncomputable def shiftRightPartition {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (p : SetPartition X) : SetPartition Y where
  fst := {y : Y | (rightNeighbors G y ∩ p.snd).ncard ≤ (rightNeighbors G y ∩ p.fst).ncard}
  snd := {y : Y | (rightNeighbors G y ∩ p.fst).ncard < (rightNeighbors G y ∩ p.snd).ncard}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Set.mem_ofPred_eq] at h1 h2; omega
  union_eq := by
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt _ _

/-- Definitional expansion of `shiftRightPartition`. -/
theorem shiftRightPartition_def {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (p : SetPartition X) :
    shiftRightPartition G p =
      ⟨{y : Y | (rightNeighbors G y ∩ p.snd).ncard ≤ (rightNeighbors G y ∩ p.fst).ncard},
        {y : Y | (rightNeighbors G y ∩ p.fst).ncard < (rightNeighbors G y ∩ p.snd).ncard},
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega,
        (by ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact le_or_gt _ _)⟩ := rfl

@[simp, grind =]
theorem mem_shiftRightPartition_fst {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (p : SetPartition X) (y : Y) :
    y ∈ (shiftRightPartition G p).fst ↔
      (rightNeighbors G y ∩ p.snd).ncard ≤ (rightNeighbors G y ∩ p.fst).ncard := Iff.rfl

@[simp, grind =]
theorem mem_shiftRightPartition_snd {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (p : SetPartition X) (y : Y) :
    y ∈ (shiftRightPartition G p).snd ↔
      (rightNeighbors G y ∩ p.fst).ncard < (rightNeighbors G y ∩ p.snd).ncard := Iff.rfl

/-- Oriented bipartition shift `(C, D)^◁ := (A, B) ∈ B(X)` (Section 4.3, line 818). -/
@[expose] noncomputable def shiftLeftPartition {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (q : SetPartition Y) : SetPartition X where
  fst := {x : X | (leftNeighbors G x ∩ q.snd).ncard ≤ (leftNeighbors G x ∩ q.fst).ncard}
  snd := {x : X | (leftNeighbors G x ∩ q.fst).ncard < (leftNeighbors G x ∩ q.snd).ncard}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Set.mem_ofPred_eq] at h1 h2; omega
  union_eq := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt _ _

/-- Definitional expansion of `shiftLeftPartition`. -/
theorem shiftLeftPartition_def {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (q : SetPartition Y) :
    shiftLeftPartition G q =
      ⟨{x : X | (leftNeighbors G x ∩ q.snd).ncard ≤ (leftNeighbors G x ∩ q.fst).ncard},
        {x : X | (leftNeighbors G x ∩ q.fst).ncard < (leftNeighbors G x ∩ q.snd).ncard},
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega,
        (by ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact le_or_gt _ _)⟩ := rfl

@[simp, grind =]
theorem mem_shiftLeftPartition_fst {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (q : SetPartition Y) (x : X) :
    x ∈ (shiftLeftPartition G q).fst ↔
      (leftNeighbors G x ∩ q.snd).ncard ≤ (leftNeighbors G x ∩ q.fst).ncard := Iff.rfl

@[simp, grind =]
theorem mem_shiftLeftPartition_snd {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (q : SetPartition Y) (x : X) :
    x ∈ (shiftLeftPartition G q).snd ↔
      (leftNeighbors G x ∩ q.fst).ncard < (leftNeighbors G x ∩ q.snd).ncard := Iff.rfl

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- Graph symmetry identifies `shiftLeftPartition G` with `shiftRightPartition` on the swapped
graph. -/
theorem shiftLeftPartition_eq_shiftRightPartition_swap (q : SetPartition Y) :
    shiftLeftPartition G q = shiftRightPartition (G.comap (Equiv.sumComm Y X)) q := by
  ext x <;> simp [rightNeighbors_eq_leftNeighbors_swap]

/-- Pullback `◁τ := {p ∈ B(X) | p^▷ ∈ τ}` along `shiftRightPartition`. -/
@[expose] noncomputable def pullbackLeftPartition (τ : Set (SetPartition Y)) :
    Set (SetPartition X) :=
  {p : SetPartition X | shiftRightPartition G p ∈ τ}

/-- Pullback `▷τ := {q ∈ B(Y) | q^◁ ∈ τ}` along `shiftLeftPartition`. -/
@[expose] noncomputable def pullbackRightPartition (τ : Set (SetPartition X)) :
    Set (SetPartition Y) :=
  {q : SetPartition Y | shiftLeftPartition G q ∈ τ}

@[simp, grind =]
theorem mem_pullbackLeftPartition_iff (τ : Set (SetPartition Y)) (p : SetPartition X) :
    p ∈ pullbackLeftPartition G τ ↔ shiftRightPartition G p ∈ τ := Iff.rfl

@[simp, grind =]
theorem mem_pullbackRightPartition_iff (τ : Set (SetPartition X)) (q : SetPartition Y) :
    q ∈ pullbackRightPartition G τ ↔ shiftLeftPartition G q ∈ τ := Iff.rfl

/-- Partition order function `|A, B|_X = ∑ y ∈ Y, min {|N(y) ∩ A|, |N(y) ∩ B|}`
(Section 4.3, line 823). -/
@[expose] noncomputable def leftPartitionOrder [Fintype Y] (p : SetPartition X) : ℝ :=
  partitionIncidenceOrder (rightNeighbors G) p

/-- Definitional expansion of `leftPartitionOrder`. -/
theorem leftPartitionOrder_def [Fintype Y] (p : SetPartition X) :
    leftPartitionOrder G p = partitionIncidenceOrder (rightNeighbors G) p := rfl

/-- Partition order function `|C, D|_Y = ∑ x ∈ X, min {|N(x) ∩ C|, |N(x) ∩ D|}`
(Section 4.3, line 823). -/
@[expose] noncomputable def rightPartitionOrder [Fintype X] (q : SetPartition Y) : ℝ :=
  partitionIncidenceOrder (leftNeighbors G) q

/-- Definitional expansion of `rightPartitionOrder`. -/
theorem rightPartitionOrder_def [Fintype X] (q : SetPartition Y) :
    rightPartitionOrder G q = partitionIncidenceOrder (leftNeighbors G) q := rfl

@[simp, grind =]
theorem leftPartitionOrder_rev [Fintype Y] (p : SetPartition X) :
    leftPartitionOrder G (SeparationOrder.rev p) = leftPartitionOrder G p :=
  partitionIncidenceOrder_rev (rightNeighbors G) p

@[simp, grind =]
theorem rightPartitionOrder_rev [Fintype X] (q : SetPartition Y) :
    rightPartitionOrder G (SeparationOrder.rev q) = rightPartitionOrder G q :=
  partitionIncidenceOrder_rev (leftNeighbors G) q

/-- Graph symmetry identifies `rightPartitionOrder G` with `leftPartitionOrder` on the swapped
graph. -/
theorem rightPartitionOrder_eq_leftPartitionOrder_swap [Fintype X] (q : SetPartition Y) :
    rightPartitionOrder G q = leftPartitionOrder (G.comap (Equiv.sumComm Y X)) q := by
  simp only [rightPartitionOrder_def, leftPartitionOrder_def, partitionIncidenceOrder_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hn : rightNeighbors (G.comap (Equiv.sumComm Y X)) x = leftNeighbors G x := by
    ext y
    change (G.comap (Equiv.sumComm Y X)).Adj (.inl y) (.inr x) ↔ G.Adj (.inl x) (.inr y)
    rw [SimpleGraph.comap_adj]
    exact G.adj_comm _ _
  rw [hn]

/-- `leftPartitionOrder G p` is nonnegative. -/
theorem leftPartitionOrder_nonneg [Fintype Y] (p : SetPartition X) :
    0 ≤ leftPartitionOrder G p :=
  partitionIncidenceOrder_nonneg (rightNeighbors G) p

/-- `rightPartitionOrder G q` is nonnegative. -/
theorem rightPartitionOrder_nonneg [Fintype X] (q : SetPartition Y) :
    0 ≤ rightPartitionOrder G q :=
  partitionIncidenceOrder_nonneg (leftNeighbors G) q

/-- Submodularity of `leftPartitionOrder G` on `SetPartition X` (Section 4.3, line 825). -/
theorem leftPartitionOrder_isSubmodular [Finite X] [Fintype Y] :
    TauCeti.IsSubmodular (leftPartitionOrder G) :=
  isSubmodular_partitionIncidenceOrder (fun _ ↦ Set.toFinite _)

/-- Submodularity of `rightPartitionOrder G` on `SetPartition Y` (Section 4.3, line 825). -/
theorem rightPartitionOrder_isSubmodular [Fintype X] [Finite Y] :
    TauCeti.IsSubmodular (rightPartitionOrder G) :=
  isSubmodular_partitionIncidenceOrder (fun _ ↦ Set.toFinite _)

private theorem bipartiteCutCard_cast_right_part [Fintype X] [Fintype Y]
    (A : Set X) (C : Set Y) :
    (bipartiteCutCard G A C : ℝ) =
      ∑ y : Y, C.indicator (fun y ↦ ((rightNeighbors G y ∩ A).ncard : ℝ)) y := by
  classical
  rw [bipartiteCutCard_eq_sum_right]
  have h : ∀ s : Finset Y,
      ((∑ y ∈ s, C.indicator (fun y ↦ (rightNeighbors G y ∩ A).ncard) y : ℕ) : ℝ) =
        ∑ y ∈ s, C.indicator (fun y ↦ ((rightNeighbors G y ∩ A).ncard : ℝ)) y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, Nat.cast_add, ih]
      by_cases haC : a ∈ C <;> simp [haC]
  exact h Finset.univ

/-- Exact cut-edge identity for bipartitions:
`|A, B|_X = |E(B, (A, B)^▷_1)| + |E(A, (A, B)^▷_2)|`. -/
theorem leftPartitionOrder_eq_cut_sum [Fintype X] [Fintype Y] (p : SetPartition X) :
    leftPartitionOrder G p =
      (bipartiteCutCard G p.snd (shiftRightPartition G p).fst : ℝ) +
      (bipartiteCutCard G p.fst (shiftRightPartition G p).snd : ℝ) := by
  have h1 := bipartiteCutCard_cast_right_part G p.snd (shiftRightPartition G p).fst
  have h2 := bipartiteCutCard_cast_right_part G p.fst (shiftRightPartition G p).snd
  rw [leftPartitionOrder_def, partitionIncidenceOrder_def, h1, h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [partitionFiberOrder_def]
  by_cases hy : y ∈ (shiftRightPartition G p).fst
  · have hy_not : y ∉ (shiftRightPartition G p).snd :=
      Set.disjoint_left.mp (shiftRightPartition G p).disjoint hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hy_not,
      min_eq_right (Nat.cast_le.mpr hy)]
    ring
  · have hy_snd : y ∈ (shiftRightPartition G p).snd :=
      ((shiftRightPartition G p).toSetSeparation.mem_fst_or_snd y).resolve_left hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hy_snd,
      min_eq_left (Nat.cast_le.mpr (le_of_lt hy_snd))]
    ring

/-- Shifting a bipartition `(A, B) ∈ B(X)` to `(A, B)^▷ ∈ B(Y)` never increases its order:
`|(A, B)^▷|_Y ≤ |A, B|_X`. -/
theorem rightPartitionOrder_shiftRightPartition_le [Fintype X] [Fintype Y]
    (p : SetPartition X) :
    rightPartitionOrder G (shiftRightPartition G p) ≤ leftPartitionOrder G p := by
  rw [leftPartitionOrder_eq_cut_sum, rightPartitionOrder_def, partitionIncidenceOrder_def,
    bipartiteCutCard_sum_split, bipartiteCutCard_sum_split, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [partitionFiberOrder_def]
  by_cases hxf : x ∈ p.fst
  · have hx_not : x ∉ p.snd := Set.disjoint_left.mp p.disjoint hxf
    rw [Set.indicator_of_notMem hx_not, Set.indicator_of_mem hxf, zero_add]
    exact min_le_right _ _
  · have hxs : x ∈ p.snd := (p.toSetSeparation.mem_fst_or_snd x).resolve_left hxf
    rw [Set.indicator_of_mem hxs, Set.indicator_of_notMem hxf, add_zero]
    exact min_le_left _ _

/-- Shifting a bipartition `(C, D) ∈ B(Y)` to `(C, D)^◁ ∈ B(X)` never increases its order:
`|(C, D)^◁|_X ≤ |C, D|_Y`. -/
theorem leftPartitionOrder_shiftLeftPartition_le [Fintype X] [Fintype Y]
    (q : SetPartition Y) :
    leftPartitionOrder G (shiftLeftPartition G q) ≤ rightPartitionOrder G q := by
  rw [shiftLeftPartition_eq_shiftRightPartition_swap,
    rightPartitionOrder_eq_leftPartitionOrder_swap]
  have heq : leftPartitionOrder G (shiftRightPartition (G.comap (Equiv.sumComm Y X)) q) =
      rightPartitionOrder (G.comap (Equiv.sumComm Y X))
        (shiftRightPartition (G.comap (Equiv.sumComm Y X)) q) := by
    rw [rightPartitionOrder_eq_leftPartitionOrder_swap]
    simp only [leftPartitionOrder_def, partitionIncidenceOrder_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hn : rightNeighbors ((G.comap (Equiv.sumComm Y X)).comap (Equiv.sumComm X Y)) y =
        rightNeighbors G y := by
      ext x
      change ((G.comap (Equiv.sumComm Y X)).comap (Equiv.sumComm X Y)).Adj (.inl x) (.inr y) ↔
        G.Adj (.inl x) (.inr y)
      rw [SimpleGraph.comap_adj, SimpleGraph.comap_adj]
      simp
    rw [hn]
  rw [heq]
  exact rightPartitionOrder_shiftRightPartition_le (G.comap (Equiv.sumComm Y X)) q

/-- Regular partition tangle on the left vertex class `X` (Section 4.3, line 840): a partition
tangle `τ` of `S ⊆ B(X)` such that every `(A, B) ∈ τ` has `|B| ≥ 2` and `|N(B)| ≥ 2`. -/
@[expose] def IsLeftPartitionTangle (S τ : Set (SetPartition X)) : Prop :=
  IsPartitionTangle S τ ∧
    ∀ ⦃p : SetPartition X⦄, p ∈ τ → 2 ≤ p.snd.ncard ∧ 2 ≤ (⋃ x ∈ p.snd, leftNeighbors G x).ncard

/-- Definitional expansion of `IsLeftPartitionTangle`. -/
theorem isLeftPartitionTangle_def (S τ : Set (SetPartition X)) :
    IsLeftPartitionTangle G S τ ↔
      IsPartitionTangle S τ ∧
        ∀ ⦃p : SetPartition X⦄, p ∈ τ →
          2 ≤ p.snd.ncard ∧ 2 ≤ (⋃ x ∈ p.snd, leftNeighbors G x).ncard := Iff.rfl

/-- Regular partition tangle on the right vertex class `Y` (Section 4.3, line 840): a partition
tangle `τ` of `S ⊆ B(Y)` such that every `(C, D) ∈ τ` has `|D| ≥ 2` and `|N(D)| ≥ 2`. -/
@[expose] def IsRightPartitionTangle (S τ : Set (SetPartition Y)) : Prop :=
  IsPartitionTangle S τ ∧
    ∀ ⦃q : SetPartition Y⦄, q ∈ τ → 2 ≤ q.snd.ncard ∧ 2 ≤ (⋃ y ∈ q.snd, rightNeighbors G y).ncard

/-- Definitional expansion of `IsRightPartitionTangle`. -/
theorem isRightPartitionTangle_def (S τ : Set (SetPartition Y)) :
    IsRightPartitionTangle G S τ ↔
      IsPartitionTangle S τ ∧
        ∀ ⦃q : SetPartition Y⦄, q ∈ τ →
          2 ≤ q.snd.ncard ∧ 2 ≤ (⋃ y ∈ q.snd, rightNeighbors G y).ncard := Iff.rfl

private theorem leftPartitionOrder_ofSubset_le_sum [Fintype X] [Fintype Y] (U : Set X) :
    leftPartitionOrder G (SetPartition.ofSubset U) ≤
      ∑ x : X, U.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x := by
  have hcut : (bipartiteCutCard G U Set.univ : ℝ) =
      ∑ y : Y, ((rightNeighbors G y ∩ U).ncard : ℝ) := by
    rw [bipartiteCutCard_cast_right_part]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_univ y)]
  have hcutL : (bipartiteCutCard G U Set.univ : ℝ) =
      ∑ x : X, U.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x := by
    rw [bipartiteCutCard_sum_split]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  rw [← hcutL, hcut, leftPartitionOrder_def, partitionIncidenceOrder_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [partitionFiberOrder_def, SetPartition.ofSubset_fst, SetPartition.ofSubset_snd]
  exact min_le_left _ _

private theorem leftNeighbors_inter_fst_union_snd {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (q : SetPartition Y) (x : X) :
    (leftNeighbors G x ∩ q.fst) ∪ (leftNeighbors G x ∩ q.snd) = leftNeighbors G x := by
  ext y
  simp only [Set.mem_union, Set.mem_inter_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ ?_⟩
  rcases q.toSetSeparation.mem_fst_or_snd y with hf | hs
  · exact Or.inl ⟨hy, hf⟩
  · exact Or.inr ⟨hy, hs⟩

private theorem leftPartitionOrder_ofSubset_le_of_eq [Fintype X] [Fintype Y]
    {q : SetPartition Y} {U : Set X}
    (hU : ∀ x ∈ U, (leftNeighbors G x ∩ q.fst).ncard = (leftNeighbors G x ∩ q.snd).ncard) :
    leftPartitionOrder G (SetPartition.ofSubset U) ≤ 2 * rightPartitionOrder G q := by
  have hsum_U :
      ∑ x : X, U.indicator (fun x ↦ ((leftNeighbors G x ∩ q.fst).ncard : ℝ)) x ≤
        rightPartitionOrder G q := by
    rw [rightPartitionOrder_def, partitionIncidenceOrder_def]
    have hterm : ∀ x : X,
        U.indicator (fun x ↦ ((leftNeighbors G x ∩ q.fst).ncard : ℝ)) x ≤
          partitionFiberOrder (leftNeighbors G x) q := by
      intro x
      rw [partitionFiberOrder_def]
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, hU x hx, min_self]
      · rw [Set.indicator_of_notMem hx]
        exact partitionFiberOrder_nonneg (leftNeighbors G x) q
    exact Finset.sum_le_sum fun x _ ↦ hterm x
  have h2U :
      ∑ x : X, U.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x =
        2 * ∑ x : X, U.indicator (fun x ↦ ((leftNeighbors G x ∩ q.fst).ncard : ℝ)) x := by
    rw [two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hu := leftNeighbors_inter_fst_union_snd G q x
      have hdisj : Disjoint (leftNeighbors G x ∩ q.fst) (leftNeighbors G x ∩ q.snd) :=
        Set.disjoint_of_subset_left Set.inter_subset_right
          (Set.disjoint_of_subset_right Set.inter_subset_right q.disjoint)
      have hc := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      rw [hu, ← hU x hx] at hc
      have hcR : ((leftNeighbors G x).ncard : ℝ) =
          ((leftNeighbors G x ∩ q.fst).ncard : ℝ) + ((leftNeighbors G x ∩ q.fst).ncard : ℝ) := by
        exact_mod_cast hc
      linarith
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      linarith
  have hle := leftPartitionOrder_ofSubset_le_sum G U
  linarith

private theorem not_both_shiftLeftPartition_mem [Fintype Y] {k : ℝ}
    {τ : Set (SetPartition X)}
    (hτ : IsLeftPartitionTangle G (sublevel Set.univ (leftPartitionOrder G) (4 * k)) τ)
    (q : SetPartition Y) :
    ¬ (shiftLeftPartition G q ∈ τ ∧ shiftLeftPartition G (SeparationOrder.rev q) ∈ τ) := by
  rintro ⟨hp₁, hp₂⟩
  have huniv : (shiftLeftPartition G q).fst ∪ (shiftLeftPartition G (SeparationOrder.rev q)).fst ∪
      (shiftLeftPartition G q).fst = Set.univ := by
    ext x
    simp only [mem_shiftLeftPartition_fst, SetPartition.rev_fst, SetPartition.rev_snd,
      Set.mem_union, Set.mem_univ, iff_true]
    rcases le_total (leftNeighbors G x ∩ q.snd).ncard (leftNeighbors G x ∩ q.fst).ncard with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  exact hτ.1.2 hp₁ hp₂ hp₁ huniv

private theorem shiftLeftPartition_mem_or_rev_mem [Fintype X] [Fintype Y] {k : ℝ}
    {τ : Set (SetPartition X)}
    (hτ : IsLeftPartitionTangle G (sublevel Set.univ (leftPartitionOrder G) (4 * k)) τ)
    {q : SetPartition Y} (hq : q ∈ sublevel Set.univ (rightPartitionOrder G) k) :
    shiftLeftPartition G q ∈ τ ∨ shiftLeftPartition G (SeparationOrder.rev q) ∈ τ := by
  by_contra hneither
  push Not at hneither
  let p₁ := shiftLeftPartition G q
  let p₂ := shiftLeftPartition G (SeparationOrder.rev q)
  have h1_lt : leftPartitionOrder G p₁ < 4 * k := by
    have hle := leftPartitionOrder_shiftLeftPartition_le G q
    have hnonneg := rightPartitionOrder_nonneg G q
    linarith [hq.2]
  have h2_lt : leftPartitionOrder G p₂ < 4 * k := by
    have hle := leftPartitionOrder_shiftLeftPartition_le G (SeparationOrder.rev q)
    have hnonneg := rightPartitionOrder_nonneg G (SeparationOrder.rev q)
    rw [rightPartitionOrder_rev] at hle hnonneg
    linarith [hq.2]
  have hrev1 : SeparationOrder.rev p₁ ∈ τ :=
    (hτ.1.1.rev_mem_iff ⟨trivial, h1_lt⟩).mpr hneither.1
  have hrev2 : SeparationOrder.rev p₂ ∈ τ :=
    (hτ.1.1.rev_mem_iff ⟨trivial, h2_lt⟩).mpr hneither.2
  let T : Set X := p₁.fst ∩ p₂.fst
  have hT_eq : ∀ x ∈ T, (leftNeighbors G x ∩ q.fst).ncard = (leftNeighbors G x ∩ q.snd).ncard := by
    intro x hx
    have h1 : (leftNeighbors G x ∩ q.snd).ncard ≤ (leftNeighbors G x ∩ q.fst).ncard := hx.1
    have h2 : (leftNeighbors G x ∩ q.fst).ncard ≤ (leftNeighbors G x ∩ q.snd).ncard := hx.2
    omega
  have hU_mem : ∀ U : Set X, U ⊆ T → SetPartition.ofSubset U ∈ τ := by
    intro U hUT
    by_contra hnot_U
    let S : Set (Set X) := {M | M ⊆ T ∧ SeparationOrder.rev (SetPartition.ofSubset M) ∈ τ}
    have hU_ord : leftPartitionOrder G (SetPartition.ofSubset U) < 4 * k := by
      have hle := leftPartitionOrder_ofSubset_le_of_eq G (fun x hx ↦ hT_eq x (hUT hx))
      have hnonneg := rightPartitionOrder_nonneg G q
      linarith [hq.2]
    have hU_in_S : U ∈ S :=
      ⟨hUT, (hτ.1.1.rev_mem_iff ⟨trivial, hU_ord⟩).mpr hnot_U⟩
    obtain ⟨M, hMS, hM_min⟩ :=
      Set.Finite.exists_minimalFor Set.ncard S (Set.toFinite S) ⟨U, hU_in_S⟩
    have hM_card : 2 ≤ M.ncard := by
      have hc := (hτ.2 hMS.2).1
      simpa only [SetPartition.rev_snd, SetPartition.ofSubset_fst] using hc
    obtain ⟨a, haM⟩ : M.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    let M₁ : Set X := M \ {a}
    let M₂ : Set X := {a}
    have hM₁_sub : M₁ ⊆ T := Set.sdiff_subset.trans hMS.1
    have hM₂_sub : M₂ ⊆ T := Set.singleton_subset_iff.mpr (hMS.1 haM)
    have hM₁_card : M₁.ncard < M.ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem haM]
      omega
    have hM₂_card : M₂.ncard < M.ncard := by
      rw [Set.ncard_singleton]
      omega
    have hM₁_not_S : M₁ ∉ S := by
      intro h1
      have hle := hM_min h1 (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite M))
      omega
    have hM₂_not_S : M₂ ∉ S := by
      intro h2
      have hle := hM_min h2
        (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr haM) (Set.toFinite M))
      omega
    have hM₁_ord : leftPartitionOrder G (SetPartition.ofSubset M₁) < 4 * k := by
      have hle := leftPartitionOrder_ofSubset_le_of_eq G (fun x hx ↦ hT_eq x (hM₁_sub hx))
      have hnonneg := rightPartitionOrder_nonneg G q
      linarith [hq.2]
    have hM₂_ord : leftPartitionOrder G (SetPartition.ofSubset M₂) < 4 * k := by
      have hle := leftPartitionOrder_ofSubset_le_of_eq G (fun x hx ↦ hT_eq x (hM₂_sub hx))
      have hnonneg := rightPartitionOrder_nonneg G q
      linarith [hq.2]
    have hM₁_mem : SetPartition.ofSubset M₁ ∈ τ := by
      rcases hτ.1.1.mem_or_rev_mem ⟨trivial, hM₁_ord⟩ with hm | hr
      · exact hm
      · exact absurd ⟨hM₁_sub, hr⟩ hM₁_not_S
    have hM₂_mem : SetPartition.ofSubset M₂ ∈ τ := by
      rcases hτ.1.1.mem_or_rev_mem ⟨trivial, hM₂_ord⟩ with hm | hr
      · exact hm
      · exact absurd ⟨hM₂_sub, hr⟩ hM₂_not_S
    have huniv_M : (SetPartition.ofSubset M₁).fst ∪ (SetPartition.ofSubset M₂).fst ∪
        (SeparationOrder.rev (SetPartition.ofSubset M)).fst = Set.univ := by
      ext x
      simp only [SetPartition.ofSubset_fst, SetPartition.rev_fst, SetPartition.ofSubset_snd,
        M₁, M₂, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_univ, iff_true]
      by_cases hxM : x ∈ M
      · by_cases hxa : x = a
        · exact Or.inl (Or.inr hxa)
        · exact Or.inl (Or.inl ⟨hxM, hxa⟩)
      · exact Or.inr hxM
    exact hτ.1.2 hM₁_mem hM₂_mem hMS.2 huniv_M
  have hT_mem : SetPartition.ofSubset T ∈ τ := hU_mem T Set.Subset.rfl
  have huniv_T : (SeparationOrder.rev p₁).fst ∪ (SeparationOrder.rev p₂).fst ∪
      (SetPartition.ofSubset T).fst = Set.univ := by
    ext x
    simp only [SetPartition.rev_fst, SetPartition.ofSubset_fst, T, Set.mem_union,
      Set.mem_inter_iff, Set.mem_univ, iff_true]
    rcases lt_trichotomy (leftNeighbors G x ∩ q.fst).ncard
        (leftNeighbors G x ∩ q.snd).ncard with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr ⟨le_of_eq heq.symm, le_of_eq heq⟩
    · exact Or.inl (Or.inr hgt)
  exact hτ.1.2 hrev1 hrev2 hT_mem huniv_T

private theorem ofSubset_mem_of_sum_lt [Fintype X] [Fintype Y] {B : ℝ}
    {τ : Set (SetPartition X)}
    (hτ : IsLeftPartitionTangle G (sublevel Set.univ (leftPartitionOrder G) B) τ)
    {W : Set X}
    (hW : ∑ x : X, W.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x < B) :
    ∀ U : Set X, U ⊆ W → SetPartition.ofSubset U ∈ τ := by
  have hord : ∀ U : Set X, U ⊆ W → leftPartitionOrder G (SetPartition.ofSubset U) < B := by
    intro U hUW
    have hle1 := leftPartitionOrder_ofSubset_le_sum G U
    have hle2 : ∑ x : X, U.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x ≤
        ∑ x : X, W.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU, Set.indicator_of_mem (hUW hxU)]
      · rw [Set.indicator_of_notMem hxU]
        by_cases hxW : x ∈ W
        · rw [Set.indicator_of_mem hxW]; exact Nat.cast_nonneg _
        · rw [Set.indicator_of_notMem hxW]
    linarith
  intro U hUW
  by_contra hnot_U
  let S : Set (Set X) := {M | M ⊆ W ∧ SeparationOrder.rev (SetPartition.ofSubset M) ∈ τ}
  have hU_in_S : U ∈ S :=
    ⟨hUW, (hτ.1.1.rev_mem_iff ⟨trivial, hord U hUW⟩).mpr hnot_U⟩
  obtain ⟨M, hMS, hM_min⟩ :=
    Set.Finite.exists_minimalFor Set.ncard S (Set.toFinite S) ⟨U, hU_in_S⟩
  have hM_card : 2 ≤ M.ncard := by
    have hc := (hτ.2 hMS.2).1
    simpa only [SetPartition.rev_snd, SetPartition.ofSubset_fst] using hc
  obtain ⟨a, haM⟩ : M.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let M₁ : Set X := M \ {a}
  let M₂ : Set X := {a}
  have hM₁_sub : M₁ ⊆ W := Set.sdiff_subset.trans hMS.1
  have hM₂_sub : M₂ ⊆ W := Set.singleton_subset_iff.mpr (hMS.1 haM)
  have hM₁_card : M₁.ncard < M.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem haM]
    omega
  have hM₂_card : M₂.ncard < M.ncard := by
    rw [Set.ncard_singleton]
    omega
  have hM₁_not_S : M₁ ∉ S := by
    intro h1
    have hle := hM_min h1 (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite M))
    omega
  have hM₂_not_S : M₂ ∉ S := by
    intro h2
    have hle := hM_min h2
      (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr haM) (Set.toFinite M))
    omega
  have hM₁_mem : SetPartition.ofSubset M₁ ∈ τ := by
    rcases hτ.1.1.mem_or_rev_mem ⟨trivial, hord M₁ hM₁_sub⟩ with hm | hr
    · exact hm
    · exact absurd ⟨hM₁_sub, hr⟩ hM₁_not_S
  have hM₂_mem : SetPartition.ofSubset M₂ ∈ τ := by
    rcases hτ.1.1.mem_or_rev_mem ⟨trivial, hord M₂ hM₂_sub⟩ with hm | hr
    · exact hm
    · exact absurd ⟨hM₂_sub, hr⟩ hM₂_not_S
  have huniv_M : (SetPartition.ofSubset M₁).fst ∪ (SetPartition.ofSubset M₂).fst ∪
      (SeparationOrder.rev (SetPartition.ofSubset M)).fst = Set.univ := by
    ext x
    simp only [SetPartition.ofSubset_fst, SetPartition.rev_fst, SetPartition.ofSubset_snd,
      M₁, M₂, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff,
      Set.mem_univ, iff_true]
    by_cases hxM : x ∈ M
    · by_cases hxa : x = a
      · exact Or.inl (Or.inr hxa)
      · exact Or.inl (Or.inl ⟨hxM, hxa⟩)
    · exact Or.inr hxM
  exact hτ.1.2 hM₁_mem hM₂_mem hMS.2 huniv_M

private theorem rightPartitionOrder_triple_snd_sum_le [Fintype X]
    {q₁ q₂ q₃ : SetPartition Y} (huniv : q₁.fst ∪ q₂.fst ∪ q₃.fst = Set.univ) :
    let Z : Set X :=
      (shiftLeftPartition G q₁).snd ∩ (shiftLeftPartition G q₂).snd ∩
        (shiftLeftPartition G q₃).snd
    (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x) ≤
      rightPartitionOrder G q₁ + rightPartitionOrder G q₂ + rightPartitionOrder G q₃ := by
  intro Z
  have hsum_Z : ∀ (qi : SetPartition Y), Z ⊆ (shiftLeftPartition G qi).snd →
      (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x ∩ qi.fst).ncard : ℝ)) x) ≤
        rightPartitionOrder G qi := by
    intro qi hZ_qi
    rw [rightPartitionOrder_def, partitionIncidenceOrder_def]
    have hterm : ∀ x : X,
        Z.indicator (fun x ↦ ((leftNeighbors G x ∩ qi.fst).ncard : ℝ)) x ≤
          partitionFiberOrder (leftNeighbors G x) qi := by
      intro x
      rw [partitionFiberOrder_def]
      by_cases hx : x ∈ Z
      · rw [Set.indicator_of_mem hx]
        have hlt : (leftNeighbors G x ∩ qi.fst).ncard < (leftNeighbors G x ∩ qi.snd).ncard :=
          hZ_qi hx
        exact le_min le_rfl (Nat.cast_le.mpr (le_of_lt hlt))
      · rw [Set.indicator_of_notMem hx]
        exact partitionFiberOrder_nonneg (leftNeighbors G x) qi
    exact Finset.sum_le_sum fun x _ ↦ hterm x
  have h1 := hsum_Z q₁ fun _ hx ↦ hx.1.1
  have h2 := hsum_Z q₂ fun _ hx ↦ hx.1.2
  have h3 := hsum_Z q₃ fun _ hx ↦ hx.2
  have hadd : (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x) ≤
      (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x ∩ q₁.fst).ncard : ℝ)) x) +
      (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x ∩ q₂.fst).ncard : ℝ)) x) +
      (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x ∩ q₃.fst).ncard : ℝ)) x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ Z
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        Set.indicator_of_mem hx]
      have hu : leftNeighbors G x = (leftNeighbors G x ∩ q₁.fst) ∪
          (leftNeighbors G x ∩ q₂.fst) ∪ (leftNeighbors G x ∩ q₃.fst) := by
        ext y
        have hy : y ∈ q₁.fst ∪ q₂.fst ∪ q₃.fst := huniv.symm ▸ Set.mem_univ y
        simp only [Set.mem_union, Set.mem_inter_iff] at hy ⊢
        tauto
      have h12 := Set.ncard_union_le (leftNeighbors G x ∩ q₁.fst) (leftNeighbors G x ∩ q₂.fst)
      have h123 := Set.ncard_union_le
        ((leftNeighbors G x ∩ q₁.fst) ∪ (leftNeighbors G x ∩ q₂.fst))
        (leftNeighbors G x ∩ q₃.fst)
      rw [← hu] at h123
      have hcov : (leftNeighbors G x).ncard ≤ (leftNeighbors G x ∩ q₁.fst).ncard +
          (leftNeighbors G x ∩ q₂.fst).ncard + (leftNeighbors G x ∩ q₃.fst).ncard := by omega
      exact_mod_cast hcov
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
        Set.indicator_of_notMem hx]
      linarith
  linarith

/-- `thm:shift_bipart` (rightward pullback): if `τ` is a regular partition tangle of `B_{4k}(X)`,
then `▷τ ∩ B_k(Y)` is a regular partition tangle of `B_k(Y)`. -/
theorem isRightPartitionTangle_pullbackRight [Fintype X] [Fintype Y] {k : ℝ}
    {τ : Set (SetPartition X)}
    (hτ : IsLeftPartitionTangle G (sublevel Set.univ (leftPartitionOrder G) (4 * k)) τ) :
    IsRightPartitionTangle G (sublevel Set.univ (rightPartitionOrder G) k)
      (pullbackRightPartition G τ ∩ sublevel Set.univ (rightPartitionOrder G) k) := by
  refine ⟨⟨⟨Set.inter_subset_right, fun q hq ↦ ?_⟩, ?_⟩, ?_⟩
  · have hnot := not_both_shiftLeftPartition_mem G hτ q
    rcases shiftLeftPartition_mem_or_rev_mem G hτ hq with hm | hr
    · refine ⟨Or.inl ⟨hm, hq⟩, fun ⟨h1, h2⟩ ↦ hnot ⟨h1.1, h2.1⟩⟩
    · have hqr : SeparationOrder.rev q ∈ sublevel Set.univ (rightPartitionOrder G) k :=
        ⟨trivial, by simpa only [rightPartitionOrder_rev] using hq.2⟩
      refine ⟨Or.inr ⟨hr, hqr⟩, fun ⟨h1, h2⟩ ↦ hnot ⟨h1.1, h2.1⟩⟩
  · intro q₁ q₂ q₃ hq₁ hq₂ hq₃ huniv
    let p₁ := shiftLeftPartition G q₁
    let p₂ := shiftLeftPartition G q₂
    let p₃ := shiftLeftPartition G q₃
    let Z : Set X := p₁.snd ∩ p₂.snd ∩ p₃.snd
    let pZ : SetPartition X := SetPartition.ofSubset Z
    have hZ_sum_lt :
        (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x) < 4 * k := by
      have hle := rightPartitionOrder_triple_snd_sum_le G huniv
      have hnonneg : 0 ≤ rightPartitionOrder G q₁ := rightPartitionOrder_nonneg G q₁
      linarith [hq₁.2.2, hq₂.2.2, hq₃.2.2]
    have hZ_lt : leftPartitionOrder G pZ < 3 * k := by
      have hle1 := leftPartitionOrder_ofSubset_le_sum G Z
      have hle2 := rightPartitionOrder_triple_snd_sum_le G huniv
      linarith [hq₁.2.2, hq₂.2.2, hq₃.2.2]
    have hpZ : pZ ∈ τ := ofSubset_mem_of_sum_lt G hτ hZ_sum_lt Z Set.Subset.rfl
    have hp₃_lt : leftPartitionOrder G p₃ < k :=
      (leftPartitionOrder_shiftLeftPartition_le G q₃).trans_lt hq₃.2.2
    have hsup_lt : leftPartitionOrder G (p₃ ⊔ pZ) < 4 * k := by
      have hsub := (leftPartitionOrder_isSubmodular G).apply p₃ pZ
      have hinf := leftPartitionOrder_nonneg G (p₃ ⊓ pZ)
      linarith
    have hsup_mem : p₃ ⊔ pZ ∈ τ := by
      rcases hτ.1.1.mem_or_rev_mem ⟨trivial, hsup_lt⟩ with hm | hr
      · exact hm
      · exfalso
        have hcov : p₃.fst ∪ pZ.fst ∪ (SeparationOrder.rev (p₃ ⊔ pZ)).fst = Set.univ := by
          ext x
          simp only [SetPartition.rev_fst, SetPartition.sup_snd, SetPartition.ofSubset_fst, pZ,
            Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true]
          rcases p₃.toSetSeparation.mem_fst_or_snd x with h | h
          · exact Or.inl (Or.inl h)
          · by_cases hxZ : x ∈ Z
            · exact Or.inl (Or.inr hxZ)
            · exact Or.inr ⟨h, hxZ⟩
        exact hτ.1.2 hq₃.1 hpZ hr hcov
    have hcov3 : p₁.fst ∪ p₂.fst ∪ (p₃ ⊔ pZ).fst = Set.univ := by
      ext x
      simp only [SetPartition.sup_fst, SetPartition.ofSubset_fst, pZ, Z, Set.mem_union,
        Set.mem_inter_iff, Set.mem_univ, iff_true]
      rcases p₁.toSetSeparation.mem_fst_or_snd x with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases p₂.toSetSeparation.mem_fst_or_snd x with h2 | h2
        · exact Or.inl (Or.inr h2)
        · rcases p₃.toSetSeparation.mem_fst_or_snd x with h3 | h3
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, h3⟩)
    exact hτ.1.2 hq₁.1 hq₂.1 hsup_mem hcov3
  · intro q hq
    have hp : shiftLeftPartition G q ∈ τ := hq.1
    have hp_reg := hτ.2 hp
    have hsub_N : (shiftLeftPartition G q).snd ⊆ ⋃ y ∈ q.snd, rightNeighbors G y := by
      intro x hx
      have hlt : (leftNeighbors G x ∩ q.fst).ncard < (leftNeighbors G x ∩ q.snd).ncard := hx
      obtain ⟨y, hy⟩ : (leftNeighbors G x ∩ q.snd).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      exact Set.mem_biUnion hy.2 hy.1
    have hN_q : 2 ≤ (⋃ y ∈ q.snd, rightNeighbors G y).ncard :=
      hp_reg.1.trans (Set.ncard_le_ncard hsub_N (Set.toFinite _))
    refine ⟨?_, hN_q⟩
    by_contra hle1
    have hsub_q : (⋃ x ∈ (shiftLeftPartition G q).snd, leftNeighbors G x) ⊆ q.snd := by
      intro y hy
      rw [Set.mem_iUnion₂] at hy
      rcases hy with ⟨x, hx, hyx⟩
      have hlt : (leftNeighbors G x ∩ q.fst).ncard < (leftNeighbors G x ∩ q.snd).ncard := hx
      have hcard_snd : (leftNeighbors G x ∩ q.snd).ncard ≤ 1 := by
        calc (leftNeighbors G x ∩ q.snd).ncard ≤ q.snd.ncard :=
              Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
        _ ≤ 1 := by omega
      have hcard_fst : (leftNeighbors G x ∩ q.fst).ncard = 0 := by omega
      have hemp : leftNeighbors G x ∩ q.fst = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp hcard_fst
      rcases q.toSetSeparation.mem_fst_or_snd y with hf | hs
      · exfalso
        have hmem : y ∈ leftNeighbors G x ∩ q.fst := ⟨hyx, hf⟩
        rw [hemp] at hmem
        exact hmem
      · exact hs
    have hle2 : (⋃ x ∈ (shiftLeftPartition G q).snd, leftNeighbors G x).ncard ≤ q.snd.ncard :=
      Set.ncard_le_ncard hsub_q (Set.toFinite _)
    omega

/-- `thm:shift_bipart` (symmetry counterpart): if `τ` is a regular partition tangle of `B_{4k}(Y)`,
then `◁τ ∩ B_k(X)` is a regular partition tangle of `B_k(X)`. -/
theorem isLeftPartitionTangle_pullbackLeft [Fintype X] [Fintype Y] {k : ℝ}
    {τ : Set (SetPartition Y)}
    (hτ : IsRightPartitionTangle G (sublevel Set.univ (rightPartitionOrder G) (4 * k)) τ) :
    IsLeftPartitionTangle G (sublevel Set.univ (leftPartitionOrder G) k)
      (pullbackLeftPartition G τ ∩ sublevel Set.univ (leftPartitionOrder G) k) := by
  let G' := G.comap (Equiv.sumComm Y X)
  have heq_sub : sublevel Set.univ (rightPartitionOrder G) (4 * k) =
      sublevel Set.univ (leftPartitionOrder G') (4 * k) := by
    ext q; simp [rightPartitionOrder_eq_leftPartitionOrder_swap, G']
  have hn_comm : ∀ y : Y, leftNeighbors G' y = rightNeighbors G y := by
    intro y
    ext x
    change (G.comap (Equiv.sumComm Y X)).Adj (.inl y) (.inr x) ↔ G.Adj (.inl x) (.inr y)
    rw [SimpleGraph.comap_adj]
    exact G.adj_comm _ _
  have hτ' : IsLeftPartitionTangle G' (sublevel Set.univ (leftPartitionOrder G') (4 * k)) τ := by
    refine ⟨heq_sub ▸ hτ.1, fun q hq ↦ ?_⟩
    simpa only [hn_comm] using hτ.2 hq
  have hres := isRightPartitionTangle_pullbackRight G' hτ'
  have heq_subL : sublevel Set.univ (rightPartitionOrder G') k =
      sublevel Set.univ (leftPartitionOrder G) k := by
    ext p
    have hr : rightPartitionOrder G' p = leftPartitionOrder G p := by
      rw [rightPartitionOrder_eq_leftPartitionOrder_swap]
      simp only [leftPartitionOrder_def, partitionIncidenceOrder_def, G',
        rightNeighbors_comap_sumComm_twice]
    simp [hr]
  have heq_pb : pullbackRightPartition G' τ ∩ sublevel Set.univ (leftPartitionOrder G) k =
      pullbackLeftPartition G τ ∩ sublevel Set.univ (leftPartitionOrder G) k := by
    ext p
    have hsl : shiftLeftPartition G' p = shiftRightPartition G p := by
      rw [shiftLeftPartition_eq_shiftRightPartition_swap]
      ext y <;> simp [G', rightNeighbors_eq_leftNeighbors_swap]
    simp [hsl]
  have hn_left : ∀ x : X, rightNeighbors G' x = leftNeighbors G x := by
    intro x
    ext y
    change (G.comap (Equiv.sumComm Y X)).Adj (.inl y) (.inr x) ↔ G.Adj (.inl x) (.inr y)
    rw [SimpleGraph.comap_adj]
    exact G.adj_comm _ _
  rw [heq_subL, heq_pb] at hres
  refine ⟨hres.1, fun p hp ↦ ?_⟩
  simpa only [hn_left] using hres.2 hp

/-- Helper for `thm:double_shift_bipart`: for `p = (A, B)` and `p' = (p▷)◁`, the gap
`Z = X \ (B ∪ A')` satisfies `|(Z, Zᶜ)|_X ≤ 2 * |A, B|_X`. -/
theorem leftPartitionOrder_doubleShift_gap_le [Finite X] [Fintype Y] (p : SetPartition X) :
    let q := shiftRightPartition G p
    let p' := shiftLeftPartition G q
    let Z : Set X := (p.snd ∪ p'.fst)ᶜ
    leftPartitionOrder G (SetPartition.ofSubset Z) ≤ 2 * leftPartitionOrder G p := by
  let _ : Fintype X := Fintype.ofFinite X
  intro q p' Z
  have hZ_sub_fst : Z ⊆ p.fst := fun x hx ↦
    p.toSetSeparation.compl_snd_subset_fst fun h ↦ hx (Or.inl h)
  have hcut_le : (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x ∩ q.snd).ncard : ℝ)) x) ≤
      leftPartitionOrder G p := by
    have hZ_sum_eq :
        (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x ∩ q.snd).ncard : ℝ)) x) =
          ∑ y : Y, q.snd.indicator (fun y ↦ ((rightNeighbors G y ∩ Z).ncard : ℝ)) y := by
      rw [← bipartiteCutCard_sum_split G Z q.snd, bipartiteCutCard_cast_right_part]
    rw [hZ_sum_eq, leftPartitionOrder_def, partitionIncidenceOrder_def]
    have hterm : ∀ y : Y,
        q.snd.indicator (fun y ↦ ((rightNeighbors G y ∩ Z).ncard : ℝ)) y ≤
          partitionFiberOrder (rightNeighbors G y) p := by
      intro y
      rw [partitionFiberOrder_def]
      by_cases hy : y ∈ q.snd
      · rw [Set.indicator_of_mem hy]
        have hys : (rightNeighbors G y ∩ p.fst).ncard < (rightNeighbors G y ∩ p.snd).ncard := hy
        rw [min_eq_left (Nat.cast_le.mpr (le_of_lt hys))]
        have hsub : rightNeighbors G y ∩ Z ⊆ rightNeighbors G y ∩ p.fst :=
          fun _ hx ↦ ⟨hx.1, hZ_sub_fst hx.2⟩
        exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
      · rw [Set.indicator_of_notMem hy]
        exact partitionFiberOrder_nonneg (rightNeighbors G y) p
    exact Finset.sum_le_sum fun y _ ↦ hterm y
  have hhalf_le :
      (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x) ≤
        2 * ∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x ∩ q.snd).ncard : ℝ)) x := by
    rw [two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ Z
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hnot : x ∉ p'.fst := fun h ↦ hx (Or.inr h)
      have hsnd : x ∈ p'.snd := (p'.toSetSeparation.mem_fst_or_snd x).resolve_left hnot
      have hlt : (leftNeighbors G x ∩ q.fst).ncard < (leftNeighbors G x ∩ q.snd).ncard :=
        (mem_shiftLeftPartition_snd G q x).mp hsnd
      have hu := leftNeighbors_inter_fst_union_snd G q x
      have hcov := Set.ncard_union_le (leftNeighbors G x ∩ q.fst) (leftNeighbors G x ∩ q.snd)
      rw [hu] at hcov
      have hle2 : (leftNeighbors G x).ncard ≤
          (leftNeighbors G x ∩ q.snd).ncard + (leftNeighbors G x ∩ q.snd).ncard := by omega
      exact_mod_cast hle2
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      linarith
  have hle_sum := leftPartitionOrder_ofSubset_le_sum G Z
  linarith

/-- `thm:double_shift_bipart`: if `τ` is a regular partition tangle of `B_{16k}(X)`,
`τ' = ▷τ ∩ B_{4k}(Y)`, and `τ'' = ◁τ' ∩ B_k(X)`, then `τ'' ⊆ τ`. -/
theorem double_shift_subset_bipart [Fintype X] [Fintype Y] {k : ℝ}
    {τ : Set (SetPartition X)}
    (hτ : IsLeftPartitionTangle G (sublevel Set.univ (leftPartitionOrder G) (16 * k)) τ) :
    let τ' := pullbackRightPartition G τ ∩ sublevel Set.univ (rightPartitionOrder G) (4 * k)
    let τ'' := pullbackLeftPartition G τ' ∩ sublevel Set.univ (leftPartitionOrder G) k
    τ'' ⊆ τ := by
  intro τ' τ''
  have h4 : 4 * (4 * k) = 16 * k := by ring
  have hτ' : IsRightPartitionTangle G (sublevel Set.univ (rightPartitionOrder G) (4 * k)) τ' :=
    isRightPartitionTangle_pullbackRight G (h4 ▸ hτ)
  have hτ'' : IsLeftPartitionTangle G (sublevel Set.univ (leftPartitionOrder G) k) τ'' :=
    isLeftPartitionTangle_pullbackLeft G hτ'
  have hsub : τ ∩ sublevel Set.univ (leftPartitionOrder G) k ⊆ τ'' := by
    intro p hp
    have hp_nonneg : 0 ≤ leftPartitionOrder G p := leftPartitionOrder_nonneg G p
    have hp_lt : leftPartitionOrder G p < k := hp.2.2
    let q := shiftRightPartition G p
    let p' := shiftLeftPartition G q
    have hq_sub : q ∈ sublevel Set.univ (rightPartitionOrder G) (4 * k) := by
      refine ⟨trivial, ?_⟩
      have hq_le := rightPartitionOrder_shiftRightPartition_le G p
      linarith
    have hp'_mem : p' ∈ τ := by
      by_contra hnot'
      have hp'_sub : p' ∈ sublevel Set.univ (leftPartitionOrder G) (16 * k) := by
        refine ⟨trivial, ?_⟩
        have hp'_le := leftPartitionOrder_shiftLeftPartition_le G q
        have hq_le := rightPartitionOrder_shiftRightPartition_le G p
        linarith
      have hrev_p' : SeparationOrder.rev p' ∈ τ := (hτ.1.1.rev_mem_iff hp'_sub).mpr hnot'
      let W : Set X := p.snd ∩ p'.fst
      have hcut_W :
          (∑ x : X, W.indicator (fun x ↦ ((leftNeighbors G x ∩ q.fst).ncard : ℝ)) x) ≤
            leftPartitionOrder G p := by
        have hW_sum_eq :
            (∑ x : X, W.indicator (fun x ↦ ((leftNeighbors G x ∩ q.fst).ncard : ℝ)) x) =
              ∑ y : Y, q.fst.indicator (fun y ↦ ((rightNeighbors G y ∩ W).ncard : ℝ)) y := by
          rw [← bipartiteCutCard_sum_split G W q.fst, bipartiteCutCard_cast_right_part]
        rw [hW_sum_eq, leftPartitionOrder_def, partitionIncidenceOrder_def]
        have hterm : ∀ y : Y,
            q.fst.indicator (fun y ↦ ((rightNeighbors G y ∩ W).ncard : ℝ)) y ≤
              partitionFiberOrder (rightNeighbors G y) p := by
          intro y
          rw [partitionFiberOrder_def]
          by_cases hy : y ∈ q.fst
          · rw [Set.indicator_of_mem hy]
            have hyf :
                (rightNeighbors G y ∩ p.snd).ncard ≤ (rightNeighbors G y ∩ p.fst).ncard := hy
            rw [min_eq_right (Nat.cast_le.mpr hyf)]
            have hsubW : rightNeighbors G y ∩ W ⊆ rightNeighbors G y ∩ p.snd :=
              fun _ hx ↦ ⟨hx.1, hx.2.1⟩
            exact Nat.cast_le.mpr (Set.ncard_le_ncard hsubW (Set.toFinite _))
          · rw [Set.indicator_of_notMem hy]
            exact partitionFiberOrder_nonneg (rightNeighbors G y) p
        exact Finset.sum_le_sum fun y _ ↦ hterm y
      have hhalf_W :
          (∑ x : X, W.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x) ≤
            2 * ∑ x : X, W.indicator (fun x ↦ ((leftNeighbors G x ∩ q.fst).ncard : ℝ)) x := by
        rw [two_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        by_cases hx : x ∈ W
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          have hle_fst :
              (leftNeighbors G x ∩ q.snd).ncard ≤ (leftNeighbors G x ∩ q.fst).ncard := hx.2
          have hu := leftNeighbors_inter_fst_union_snd G q x
          have hcov := Set.ncard_union_le (leftNeighbors G x ∩ q.fst) (leftNeighbors G x ∩ q.snd)
          rw [hu] at hcov
          have hle2 : (leftNeighbors G x).ncard ≤
              (leftNeighbors G x ∩ q.fst).ncard + (leftNeighbors G x ∩ q.fst).ncard := by omega
          exact_mod_cast hle2
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
          linarith
      have hW_lt : ∑ x : X, W.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x < 16 * k := by
        linarith
      have hW_mem : SetPartition.ofSubset W ∈ τ :=
        ofSubset_mem_of_sum_lt G hτ hW_lt W Set.Subset.rfl
      have hcov : p.fst ∪ (SeparationOrder.rev p').fst ∪ (SetPartition.ofSubset W).fst =
          Set.univ := by
        ext x
        simp only [SetPartition.rev_fst, SetPartition.ofSubset_fst, W, Set.mem_union,
          Set.mem_inter_iff, Set.mem_univ, iff_true]
        rcases p.toSetSeparation.mem_fst_or_snd x with hf | hs
        · exact Or.inl (Or.inl hf)
        · rcases p'.toSetSeparation.mem_fst_or_snd x with hf' | hs'
          · exact Or.inr ⟨hs, hf'⟩
          · exact Or.inl (Or.inr hs')
      exact hτ.1.2 hp.1 hrev_p' hW_mem hcov
    exact ⟨⟨hp'_mem, hq_sub⟩, hp.2⟩
  intro p hp''
  by_contra hnot
  have hp_nonneg : 0 ≤ leftPartitionOrder G p := leftPartitionOrder_nonneg G p
  have hp_lt : leftPartitionOrder G p < k := hp''.2.2
  have hp_sub16 : p ∈ sublevel Set.univ (leftPartitionOrder G) (16 * k) := ⟨trivial, by linarith⟩
  have hrev_p : SeparationOrder.rev p ∈ τ := (hτ.1.1.rev_mem_iff hp_sub16).mpr hnot
  have hrev_subk : SeparationOrder.rev p ∈ sublevel Set.univ (leftPartitionOrder G) k :=
    ⟨trivial, by simpa only [leftPartitionOrder_rev] using hp_lt⟩
  have hrev_p'' : SeparationOrder.rev p ∈ τ'' := hsub ⟨hrev_p, hrev_subk⟩
  exact hτ''.1.1.toIsPartialOrientation hp'' hrev_p''

end BipartitionTangles

/-! ### 4. Concrete Witnesses on `K_{4,4}` and `K_{3,2}` -/

section Witnesses

/-- Concrete regular-profile pullback witness on `K_{4,4}` obtained by applying
`thm:shiftprofile` (`isRegularProfile_pullbackRight`) to `k44OrderLtThreeTangle` at `k = 1`. -/
theorem isRegularProfile_k44_shifted :
    Combinatorics.IsRegularProfile (sublevel Set.univ (rightOrder k44Graph) (1 : ℝ))
      (pullbackRight k44Graph k44OrderLtThreeTangle ∩
        sublevel Set.univ (rightOrder k44Graph) (1 : ℝ)) := by
  have h3 : (3 * (1 : ℝ)) = 3 := by norm_num
  have hP : Combinatorics.IsRegularProfile (sublevel Set.univ (leftOrder k44Graph) (3 * (1 : ℝ)))
      k44OrderLtThreeTangle := by
    simpa only [h3] using isSetTangle_k44OrderLtThreeTangle.toIsRegularProfile
  exact isRegularProfile_pullbackRight k44Graph hP

/-- Regular bipartition tangle on the left class `Fin 4` of `K_{4,4}`: all bipartitions `(A, B)`
of `Fin 4` with `|A| ≤ 1` and `|B| ≥ 3`. -/
@[expose] def k44BipartitionTangle : Set (SetPartition (Fin 4)) :=
  {p | p.fst.ncard ≤ 1 ∧ 3 ≤ p.snd.ncard}

private theorem k44_leftPartitionOrder_eq (p : SetPartition (Fin 4)) :
    leftPartitionOrder k44Graph p = 4 * min (p.fst.ncard : ℝ) (p.snd.ncard : ℝ) := by
  have hfiber : ∀ y : Fin 4, rightNeighbors k44Graph y = Set.univ := by
    intro y; ext x; simp [mem_rightNeighbors_iff]
  simp only [leftPartitionOrder_def, partitionIncidenceOrder_def, partitionFiberOrder_def,
    hfiber, Set.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- `k44BipartitionTangle` is a regular left-side partition tangle on `K_{4,4}` at `4k = 5`
(`k = 5 / 4`). -/
theorem isLeftPartitionTangle_k44BipartitionTangle :
    IsLeftPartitionTangle k44Graph
      (sublevel Set.univ (leftPartitionOrder k44Graph) (4 * (5 / 4 : ℝ)))
      k44BipartitionTangle := by
  refine ⟨⟨⟨fun p hp ↦ ⟨trivial, ?_⟩, fun p hp ↦ ?_⟩, ?_⟩, fun p hp ↦ ?_⟩
  · rw [k44_leftPartitionOrder_eq]
    have hm1 : (p.fst.ncard : ℝ) ≤ 1 := by exact_mod_cast hp.1
    linarith [(min_le_left (p.fst.ncard : ℝ) (p.snd.ncard : ℝ)).trans hm1]
  · rw [mem_sublevel_iff, k44_leftPartitionOrder_eq] at hp
    have hu := Set.ncard_union_eq p.disjoint (Set.toFinite _) (Set.toFinite _)
    have hadd : p.fst.ncard + p.snd.ncard = 4 := by
      rw [p.union_eq] at hu; simpa using hu.symm
    have hdisj_not :
        ¬ (p ∈ k44BipartitionTangle ∧ SeparationOrder.rev p ∈ k44BipartitionTangle) := by
      rintro ⟨ha, hb⟩
      have hb1 : p.snd.ncard ≤ 1 := by simpa only [SetPartition.rev_fst] using hb.1
      have ha1 : p.fst.ncard ≤ 1 := ha.1; omega
    rcases le_total p.fst.ncard p.snd.ncard with hle | hge
    · have hmin : min (p.fst.ncard : ℝ) (p.snd.ncard : ℝ) = (p.fst.ncard : ℝ) :=
        min_eq_left (Nat.cast_le.mpr hle)
      have h4N : 4 * p.fst.ncard < 5 := by
        exact_mod_cast (show 4 * (p.fst.ncard : ℝ) < 5 by linarith [hp.2])
      exact ⟨Or.inl ⟨by omega, by omega⟩, hdisj_not⟩
    · have hmin : min (p.fst.ncard : ℝ) (p.snd.ncard : ℝ) = (p.snd.ncard : ℝ) :=
        min_eq_right (Nat.cast_le.mpr hge)
      have h4N : 4 * p.snd.ncard < 5 := by
        exact_mod_cast (show 4 * (p.snd.ncard : ℝ) < 5 by linarith [hp.2])
      have hrev_mem : SeparationOrder.rev p ∈ k44BipartitionTangle := by
        simp only [k44BipartitionTangle, Set.mem_ofPred_eq, SetPartition.rev_fst,
          SetPartition.rev_snd]
        exact ⟨by omega, by omega⟩
      exact ⟨Or.inr hrev_mem, hdisj_not⟩
  · intro p₁ p₂ p₃ h₁ h₂ h₃ huniv
    have h12 := Set.ncard_union_le p₁.fst p₂.fst
    have h123 := Set.ncard_union_le (p₁.fst ∪ p₂.fst) p₃.fst
    rw [huniv] at h123
    have hcard : (Set.univ : Set (Fin 4)).ncard = 4 := by simp
    have hf1 := h₁.1; have hf2 := h₂.1; have hf3 := h₃.1; omega
  · have h3 : 3 ≤ p.snd.ncard := hp.2
    refine ⟨by omega, ?_⟩
    obtain ⟨x₀, hx₀⟩ : p.snd.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have huniv : (⋃ x ∈ p.snd, leftNeighbors k44Graph x) = Set.univ := by
      ext y; simp only [Set.mem_iUnion, mem_leftNeighbors_iff, Set.mem_univ, iff_true]
      exact ⟨x₀, hx₀, by simp⟩
    rw [huniv]; simp

/-- Concrete pullback regular partition tangle on `K_{4,4}` at `k = 5 / 4`. -/
theorem isRightPartitionTangle_k44_shifted :
    IsRightPartitionTangle k44Graph
      (sublevel Set.univ (rightPartitionOrder k44Graph) (5 / 4 : ℝ))
      (pullbackRightPartition k44Graph k44BipartitionTangle ∩
        sublevel Set.univ (rightPartitionOrder k44Graph) (5 / 4 : ℝ)) :=
  isRightPartitionTangle_pullbackRight k44Graph isLeftPartitionTangle_k44BipartitionTangle

/-- The complete bipartite graph `K_{3,2}` on `Fin 3 ⊕ Fin 2`. -/
@[expose] def k32Graph : SimpleGraph (Fin 3 ⊕ Fin 2) := completeBipartiteGraph (Fin 3) (Fin 2)

/-- Without the regularity condition `2 ≤ p.snd.ncard`, `fin3PrincipalPartitionTangle` is a
partition tangle of `B_{16}(Fin 3)` on `K_{3,2}`. -/
theorem isPartitionTangle_k32_fin3Principal :
    Combinatorics.IsPartitionTangle (sublevel Set.univ (leftPartitionOrder k32Graph) 16)
      Combinatorics.fin3PrincipalPartitionTangle := by
  have hsub : sublevel Set.univ (leftPartitionOrder k32Graph) 16 = Set.univ := by
    ext p
    have hfiber : ∀ y : Fin 2, rightNeighbors k32Graph y = Set.univ := by
      intro y; ext x; simp [k32Graph, mem_rightNeighbors_iff]
    simp only [mem_sublevel_iff, Set.mem_univ, true_and, iff_true, leftPartitionOrder_def,
      partitionIncidenceOrder_def, partitionFiberOrder_def, hfiber, Set.univ_inter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hle3 : (p.fst.ncard : ℝ) ≤ 3 := by
      exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
        (by simp : (Set.univ : Set (Fin 3)).ncard = 3)
    linarith [(min_le_left (p.fst.ncard : ℝ) (p.snd.ncard : ℝ)).trans hle3]
  rw [hsub]; exact Combinatorics.isPartitionTangle_fin3Principal

/-- Regularity (`2 ≤ |B|`) cannot be omitted from `thm:shift_bipart`: on `K_{3,2}`, the
non-regular partition tangle `fin3PrincipalPartitionTangle` at `4k = 16` pulls back to a set on
`B_4(Fin 2)` that fails `IsOrientation` on `({0}, {1})`. -/
theorem not_isOrientation_pullbackRightPartition_k32_fin3Principal :
    ¬ Combinatorics.IsOrientation (sublevel Set.univ (rightPartitionOrder k32Graph) 4)
      (pullbackRightPartition k32Graph Combinatorics.fin3PrincipalPartitionTangle ∩
        sublevel Set.univ (rightPartitionOrder k32Graph) 4) := by
  intro hO
  let q : SetPartition (Fin 2) := SetPartition.ofSubset {(0 : Fin 2)}
  have hN : ∀ x : Fin 3, leftNeighbors k32Graph x = Set.univ := by
    intro x; ext y; simp [k32Graph, mem_leftNeighbors_iff]
  have hq_fst : ∀ x : Fin 3, (leftNeighbors k32Graph x ∩ q.fst).ncard = 1 := by
    intro x; simp [hN x, q]
  have hq_snd : ∀ x : Fin 3, (leftNeighbors k32Graph x ∩ q.snd).ncard = 1 := by
    intro x
    have hset : ({(0 : Fin 2)} : Set (Fin 2))ᶜ = {(1 : Fin 2)} := by ext y; fin_cases y <;> simp
    simp [hN x, q, hset]
  have hq_sub : q ∈ sublevel Set.univ (rightPartitionOrder k32Graph) 4 := by
    refine ⟨trivial, ?_⟩
    simp only [rightPartitionOrder_def, partitionIncidenceOrder_def, partitionFiberOrder_def,
      hq_fst, hq_snd, min_self, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  rcases hO.mem_or_rev_mem hq_sub with h1 | h2
  · exact h1.1 (by simp [mem_shiftLeftPartition_fst, hq_fst, hq_snd])
  · exact h2.1 (by simp [mem_shiftLeftPartition_fst, hq_fst, hq_snd])

end Witnesses

end Papers.arxiv_2109_08398
