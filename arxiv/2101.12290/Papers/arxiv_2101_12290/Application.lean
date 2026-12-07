module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamar Chidiac, Winfried Hochstättler,
   "Independent Hyperplanes in Oriented Paving Matroids", arXiv:2101.12290v1,
   https://arxiv.org/abs/2101.12290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12290.Ag32Cube
public import Papers.arxiv_2101_12290.MainTheorem


/-!
# Hyperplane Enumeration and Non-Orientability of `AG(3, 2)'` (`arXiv:2101.12290v1` §2)

This module formalizes Section 2 of Lamar Chidiac and Winfried
Hochstättler's *Independent Hyperplanes in Oriented Paving Matroids* (`arXiv:2101.12290v1`):

1. `ag32CubePrimeMatroid` and canonical `Matroid.ag32PrimeMatroid` are simple paving matroids of
   rank `4` on `8` elements.
2. Complete hyperplane classification of `ag32CubePrimeMatroid`: `ag32CubeMatroid` has no
   independent hyperplanes, whereas `ag32CubePrimeMatroid` has `13` four-point dependent planes
   (`6` cube faces, `6` diagonal planes, and the remaining twisted plane `ag32TwistedPlane`) and
   precisely `4` independent hyperplanes (`{1, 3, 4}`, `{1, 3, 6}`, `{1, 4, 6}`, `{3, 4, 6}`,
   corresponding to `{2, 4, 5}`, `{2, 4, 7}`, `{2, 5, 7}`, `{4, 5, 7}` in 1-indexed Figure 3).
3. Non-orientability of both `ag32CubePrimeMatroid` and canonical `Matroid.ag32PrimeMatroid`
   deduced via `oriented_paving_kelly_moser_nat_bound` (`168 ≤ 84`, contradiction).

## Axioms

All results in this module — including the structural and hyperplane enumeration results as well as
the non-orientability theorems `not_isOrientable_ag32CubePrimeMatroid` and
`not_isOrientable_ag32PrimeMatroid` (proved via `oriented_paving_kelly_moser_nat_bound` from
`MainTheorem.lean`) — are proved purely under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), since both
`PaperLib.LineArrangement.csima_sawyer_crossing_pseudoline_bound` and
`LineArrangement.folkman_lawrence_rank_three_representation` are proved in `PaperLib` under
standard Lean axioms.

## Source correspondence

In `Independent_hyperplanes_in_oriented_paving_matroids.tex`,
Section 2 and Figure 3:

- Paving and simple structure: `ag32CubePrimeMatroid_isPaving`, `ag32CubePrimeMatroid_simple`,
  `ag32PrimeMatroid_isPaving`, `ag32PrimeMatroid_simple`.
- Hyperplane classification and independent hyperplane count (`4`):
  `ag32CubeMatroid_no_indepHyperplane`, `ag32CubePrimeMatroid_isIndepHyperplane_iff`,
  `ag32CubePrimeMatroid_ncard_indepHyperplane`, `ag32CubePrimeMatroid_isHyperplane_iff`,
  `ag32CubePrimeMatroid_ncard_depHyperplane`.
- Non-orientability of $AG(3, 2)'$: `not_isOrientable_ag32CubePrimeMatroid`,
  `not_isOrientable_ag32PrimeMatroid`.
-/

public section

open Set Matroid Submodule

namespace Papers.arxiv_2101_12290

/-! ### Paving Structure, Hyperplane Enumeration, and Non-Orientability of `AG(3, 2)'` -/

section Ag32PrimeStructureAndNonOrientability

/-- `ag32CubePrimeMatroid` is a paving matroid. -/
theorem ag32CubePrimeMatroid_isPaving : ag32CubePrimeMatroid.IsPaving := by
  rw [Matroid.isPaving_iff_forall_indep]
  intro I _ hlt
  rw [← ag32CubePrimeMatroid.cast_rank_eq, ag32CubePrimeMatroid_rank,
    ← (Set.toFinite I).cast_ncard_eq] at hlt
  have hnat : I.ncard < 4 := Nat.cast_lt.mp hlt
  rw [ag32CubePrimeMatroid_def, isCircuitHyperplane_ag32RelaxedPlane.relax_indep_iff]
  exact Or.inl (ag32CubeMatroid_indep_of_ncard_le_three (by omega))

/-- `ag32CubePrimeMatroid` is simple. -/
theorem ag32CubePrimeMatroid_simple : ag32CubePrimeMatroid.Simple :=
  ag32CubePrimeMatroid_isPaving.simple_of_three_le_rank
    (by rw [ag32CubePrimeMatroid_rank]; omega)

/-- The canonical `Matroid.ag32PrimeMatroid` is a paving matroid. -/
theorem ag32PrimeMatroid_isPaving : Matroid.ag32PrimeMatroid.IsPaving :=
  ag32CubePrimeMatroid_isPaving.iso ag32CubePrimeMatroidIsoAg32PrimeMatroid

/-- The canonical `Matroid.ag32PrimeMatroid` is simple. -/
theorem ag32PrimeMatroid_simple : Matroid.ag32PrimeMatroid.Simple :=
  ag32PrimeMatroid_isPaving.simple_of_three_le_rank
    (by rw [Matroid.ag32PrimeMatroid_rank]; omega)

private lemma finset_card_three_eq_app {S : Finset (Fin 8)} (h : S.card = 3) :
    ∃ a b c : Fin 8, a < b ∧ b < c ∧ S = {a, b, c} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
  rcases lt_trichotomy a b with hab' | rfl | hba'
  · rcases lt_trichotomy b c with hbc' | rfl | hcb'
    · exact ⟨a, b, c, hab', hbc', rfl⟩
    · exact absurd rfl hbc
    · rcases lt_trichotomy a c with hac' | rfl | hca'
      · refine ⟨a, c, b, hac', hcb', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact absurd rfl hac
      · refine ⟨c, a, b, hca', hab', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact absurd rfl hab
  · rcases lt_trichotomy a c with hac' | rfl | hca'
    · refine ⟨b, a, c, hba', hac', ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · exact absurd rfl hac
    · rcases lt_trichotomy b c with hbc' | rfl | hcb'
      · refine ⟨b, c, a, hbc', hca', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact absurd rfl hbc
      · refine ⟨c, b, a, hcb', hba', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma isIndepHyperplane_relax_iff_of_isPaving {α : Type*} {M : Matroid α} [M.Finite]
    {J H : Set α} (hP : M.IsPaving) (hr : 3 ≤ M.rank) (hJ : M.IsCircuitHyperplane J) :
    IsIndepHyperplane (M.relax J) H ↔
      IsIndepHyperplane M H ∨ (H ⊆ J ∧ H.ncard = M.rank - 1) := by
  have hrR : (M.relax J).rank = M.rank := hJ.relax_rank
  have hJcard : J.ncard = M.rank := hJ.ncard_eq_rank
  have hJfin : J.Finite := M.set_finite J hJ.subset_ground
  constructor
  · intro hH
    have hcard : H.ncard = M.rank - 1 := by
      rw [(isIndepHyperplane_iff_ncard_eq_rank_sub_one hH.isHyperplane).mp hH, hrR]
    have hHE : H ⊆ M.E := Matroid.relax_ground M J ▸ hH.isHyperplane.subset_ground
    by_cases hsubJ : H ⊆ J
    · exact Or.inr ⟨hsubJ, hcard⟩
    · left
      have hIm : M.Indep H := hP.indep_of_ncard_lt_rank hHE (M.set_finite H hHE) (by omega)
      have hflatM : M.IsFlat H := by
        rw [Matroid.isFlat_iff_closure_eq]
        refine Subset.antisymm (fun x hx ↦ ?_) (M.subset_closure H hHE)
        have hxE : x ∈ M.E := M.closure_subset_ground H hx
        by_contra hxH
        have hnotIm : ¬ M.Indep (insert x H) :=
          fun hi ↦ (hIm.notMem_closure_iff_of_notMem hxH hxE |>.mpr hi) hx
        have hneJ : insert x H ≠ J := fun hEq ↦ hsubJ (hEq ▸ subset_insert x H)
        have hnotIR : ¬ (M.relax J).Indep (insert x H) := by
          rw [hJ.relax_indep_iff]; push Not; exact ⟨hnotIm, hneJ⟩
        have hxclR : x ∈ (M.relax J).closure H := by
          by_contra hxnotR
          exact hnotIR ((hH.indep.notMem_closure_iff_of_notMem hxH
            ((Matroid.relax_ground M J).symm ▸ hxE)).mp hxnotR)
        exact hxH (hH.isHyperplane.isFlat.closure ▸ hxclR)
      have hrkM : M.rk H + 1 = M.rank := by rw [hIm.rk_eq_ncard, hcard]; omega
      exact isIndepHyperplane_iff.mpr
        ⟨Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflatM, hrkM⟩, hIm⟩
  · rintro (hHM | ⟨hHJ, hcard⟩)
    · have hHE : H ⊆ M.E := hHM.isHyperplane.subset_ground
      have hcard : H.ncard = M.rank - 1 :=
        (isIndepHyperplane_iff_ncard_eq_rank_sub_one hHM.isHyperplane).mp hHM
      have hIR : (M.relax J).Indep H := hJ.relax_indep_iff.mpr (Or.inl hHM.indep)
      have hflatR : (M.relax J).IsFlat H := by
        rw [Matroid.isFlat_iff_closure_eq]
        refine Subset.antisymm (fun x hx ↦ ?_)
          ((M.relax J).subset_closure H ((Matroid.relax_ground M J).symm ▸ hHE))
        have hxE : x ∈ M.E := Matroid.relax_ground M J ▸ (M.relax J).closure_subset_ground H hx
        by_contra hxH
        have hnotIR : ¬ (M.relax J).Indep (insert x H) :=
          fun hi ↦ (hIR.notMem_closure_iff_of_notMem hxH
            ((Matroid.relax_ground M J).symm ▸ hxE) |>.mpr hi) hx
        have hnotIm : ¬ M.Indep (insert x H) :=
          fun hi ↦ hnotIR (hJ.relax_indep_iff.mpr (Or.inl hi))
        have hxclM : x ∈ M.closure H := by
          by_contra hxnotM
          exact hnotIm ((hHM.indep.notMem_closure_iff_of_notMem hxH hxE).mp hxnotM)
        exact hxH (hHM.isHyperplane.isFlat.closure ▸ hxclM)
      have hrkR : (M.relax J).rk H + 1 = (M.relax J).rank := by
        rw [hIR.rk_eq_ncard, hcard, hrR]; omega
      exact isIndepHyperplane_iff.mpr
        ⟨Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflatR, hrkR⟩, hIR⟩
    · have hHE : H ⊆ M.E := hHJ.trans hJ.subset_ground
      have hIm : M.Indep H := hP.indep_of_ncard_lt_rank hHE (hJfin.subset hHJ) (by omega)
      have hIR : (M.relax J).Indep H := hJ.relax_indep_iff.mpr (Or.inl hIm)
      have hflatR : (M.relax J).IsFlat H := by
        rw [Matroid.isFlat_iff_closure_eq]
        refine Subset.antisymm (fun x hx ↦ ?_)
          ((M.relax J).subset_closure H ((Matroid.relax_ground M J).symm ▸ hHE))
        have hxE : x ∈ M.E := Matroid.relax_ground M J ▸ (M.relax J).closure_subset_ground H hx
        by_contra hxH
        have hnotIR : ¬ (M.relax J).Indep (insert x H) :=
          fun hi ↦ (hIR.notMem_closure_iff_of_notMem hxH
            ((Matroid.relax_ground M J).symm ▸ hxE) |>.mpr hi) hx
        by_cases hxJ : x ∈ J
        · have hins_eq : insert x H = J := by
            refine eq_of_subset_of_ncard_le (insert_subset hxJ hHJ) ?_ hJfin
            rw [ncard_insert_of_notMem hxH (hJfin.subset hHJ), hcard, hJcard]; omega
          exact hnotIR (hJ.relax_indep_iff.mpr (Or.inr hins_eq))
        · obtain ⟨y, hyJ, hyH⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hHJ fun hEq ↦ by
            have := congrArg Set.ncard hEq; omega)
          have hHsdiff : H = J \ {y} := by
            refine eq_of_subset_of_ncard_le (subset_sdiff_singleton hHJ hyH) ?_ hJfin.sdiff
            have := ncard_sdiff_singleton_add_one hyJ hJfin; omega
          have hBase : M.IsBase (insert x H) := hHsdiff ▸ hJ.isBase_insert_sdiff hyJ ⟨hxE, hxJ⟩
          exact hnotIR (hJ.relax_indep_iff.mpr (Or.inl hBase.indep))
      have hrkR : (M.relax J).rk H + 1 = (M.relax J).rank := by
        rw [hIR.rk_eq_ncard, hcard, hrR]; omega
      exact isIndepHyperplane_iff.mpr
        ⟨Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflatR, hrkR⟩, hIR⟩

/-- `ag32CubeMatroid` has no independent hyperplanes (every `3`-element subset lies in a unique
`4`-point affine plane). -/
theorem ag32CubeMatroid_no_indepHyperplane (H : Set (Fin 8)) :
    ¬ IsIndepHyperplane ag32CubeMatroid H := by
  intro hH
  have hcard : ((Set.toFinite H).toFinset).card = 3 := by
    rw [← ncard_eq_toFinset_card,
      (isIndepHyperplane_iff_ncard_eq_rank_sub_one hH.isHyperplane).mp hH, ag32CubeMatroid_rank]
  obtain ⟨a, b, c, hab, hbc, hSeq⟩ := finset_card_three_eq_app hcard
  have hHeq : H = {a, b, c} := by
    rw [← Set.Finite.coe_toFinset (Set.toFinite H), hSeq]; simp
  let w : Fin 4 → ZMod 2 := ag32CubeVec a + ag32CubeVec b + ag32CubeVec c
  have hw3 : w 3 = 1 := by simp only [w, Pi.add_apply, ag32CubeVec_last]; decide
  let d : Fin 8 := ag32CubeVecInv w
  have hd_vec : ag32CubeVec d = w := ag32CubeVec_ag32CubeVecInv hw3
  have hd_cl : d ∈ ag32CubeMatroid.closure H := by
    rw [ag32CubeMatroid_def, Matroid.mem_vectorMatroid_closure_iff, inter_univ]
    refine ⟨mem_univ d, ?_⟩
    rw [hd_vec]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.subset_span (mem_image_of_mem _ (hHeq ▸ by simp)))
        (Submodule.subset_span (mem_image_of_mem _ (hHeq ▸ by simp))))
      (Submodule.subset_span (mem_image_of_mem _ (hHeq ▸ by simp)))
  have hd_mem : d ∈ ({a, b, c} : Set (Fin 8)) := hHeq ▸ (hH.isHyperplane.isFlat.closure ▸ hd_cl)
  simp only [mem_insert_iff, mem_singleton_iff] at hd_mem
  rcases hd_mem with hda | hdb | hdc
  · refine hbc.ne (ag32CubeVec_injective (funext fun k ↦ ?_))
    have hk : ag32CubeVec a k = w k := hda ▸ congr_fun hd_vec k
    simp only [w, Pi.add_apply] at hk
    exact (by decide : ∀ x y z : ZMod 2, x = x + y + z → y = z) _ _ _ hk
  · refine (hab.trans hbc).ne (ag32CubeVec_injective (funext fun k ↦ ?_))
    have hk : ag32CubeVec b k = w k := hdb ▸ congr_fun hd_vec k
    simp only [w, Pi.add_apply] at hk
    exact (by decide : ∀ x y z : ZMod 2, y = x + y + z → x = z) _ _ _ hk
  · refine hab.ne (ag32CubeVec_injective (funext fun k ↦ ?_))
    have hk : ag32CubeVec c k = w k := hdc ▸ congr_fun hd_vec k
    simp only [w, Pi.add_apply] at hk
    exact (by decide : ∀ x y z : ZMod 2, z = x + y + z → x = y) _ _ _ hk

/-- **Independent Hyperplanes of `AG(3, 2)'` (Section 2, L234)**: the independent hyperplanes of
`ag32CubePrimeMatroid` are precisely the `4` three-element subsets of `ag32RelaxedPlane =
{1, 3, 4, 6}` (`{1, 3, 4}`, `{1, 3, 6}`, `{1, 4, 6}`, `{3, 4, 6}`, i.e. 1-indexed `{2, 4, 5}`,
`{2, 4, 7}`, `{2, 5, 7}`, `{4, 5, 7}`). -/
theorem ag32CubePrimeMatroid_isIndepHyperplane_iff {H : Set (Fin 8)} :
    IsIndepHyperplane ag32CubePrimeMatroid H ↔
      H = {1, 3, 4} ∨ H = {1, 3, 6} ∨ H = {1, 4, 6} ∨ H = {3, 4, 6} := by
  rw [ag32CubePrimeMatroid_def,
    isIndepHyperplane_relax_iff_of_isPaving ag32CubeMatroid_isPaving
      (by rw [ag32CubeMatroid_rank]; omega) isCircuitHyperplane_ag32RelaxedPlane,
    ag32CubeMatroid_rank, or_iff_right (ag32CubeMatroid_no_indepHyperplane H)]
  have hJcard : ag32RelaxedPlane.ncard = 4 := by
    rw [isCircuitHyperplane_ag32RelaxedPlane.ncard_eq_rank, ag32CubeMatroid_rank]
  constructor
  · rintro ⟨hsub, hcard⟩
    obtain ⟨y, hy_eq⟩ := ncard_eq_one.mp (by
      rw [ncard_sdiff hsub (Set.toFinite _), hJcard, hcard] : (ag32RelaxedPlane \ H).ncard = 1)
    have hy_mem : y ∈ ag32RelaxedPlane \ H := hy_eq ▸ mem_singleton y
    have hHeq : H = ag32RelaxedPlane \ {y} := by
      ext x
      refine ⟨fun hx ↦ ⟨hsub hx, fun hxy ↦ hy_mem.2 (hxy ▸ hx)⟩, fun ⟨hxJ, hxy⟩ ↦ ?_⟩
      by_contra hxnot; exact hxy (hy_eq ▸ ⟨hxJ, hxnot⟩)
    rw [ag32RelaxedPlane_def] at hy_mem hHeq
    rcases hy_mem.1 with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by rw [hHeq]; ext x; fin_cases x <;> decide)))
    · exact Or.inr (Or.inr (Or.inl (by rw [hHeq]; ext x; fin_cases x <;> decide)))
    · exact Or.inr (Or.inl (by rw [hHeq]; ext x; fin_cases x <;> decide))
    · exact Or.inl (by rw [hHeq]; ext x; fin_cases x <;> decide)
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine ⟨by rw [ag32RelaxedPlane_def]; rintro x (rfl | rfl | rfl) <;> simp, ?_⟩ <;>
      rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide), ncard_singleton]

/-- `ag32CubePrimeMatroid` has exactly `4` independent hyperplanes. -/
theorem ag32CubePrimeMatroid_ncard_indepHyperplane :
    {H : Set (Fin 8) | IsIndepHyperplane ag32CubePrimeMatroid H}.ncard = 4 := by
  have heq : {H : Set (Fin 8) | IsIndepHyperplane ag32CubePrimeMatroid H} =
      ({({1, 3, 4} : Set (Fin 8)), {1, 3, 6}, {1, 4, 6}, {3, 4, 6}} : Set (Set (Fin 8))) := by
    ext H; exact ag32CubePrimeMatroid_isIndepHyperplane_iff
  have hne : ∀ {A B : Set (Fin 8)} {x : Fin 8}, x ∈ A → x ∉ B → A ≠ B :=
    fun hxA hxB h ↦ hxB (h ▸ hxA)
  rw [heq, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_singleton]
  · simp only [mem_singleton_iff]; exact hne (x := 1) (by decide) (by decide)
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hne (x := 3) (by decide) (by decide), hne (x := 1) (by decide) (by decide)⟩
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hne (x := 4) (by decide) (by decide),
      hne (x := 3) (by decide) (by decide), hne (x := 1) (by decide) (by decide)⟩

/-- Exact characterization of all hyperplanes of `ag32CubePrimeMatroid`: the `13` remaining
`4`-point planes of `ag32CubeMatroid` (`H ≠ ag32RelaxedPlane`) together with the `4` independent
hyperplanes. -/
theorem ag32CubePrimeMatroid_isHyperplane_iff {H : Set (Fin 8)} :
    ag32CubePrimeMatroid.IsHyperplane H ↔
      (ag32CubeMatroid.IsCircuitHyperplane H ∧ H ≠ ag32RelaxedPlane) ∨
        IsIndepHyperplane ag32CubePrimeMatroid H := by
  constructor
  · intro hH
    by_cases hind : ag32CubePrimeMatroid.Indep H
    · exact Or.inr (isIndepHyperplane_iff.mpr ⟨hH, hind⟩)
    · left
      have hdep : ag32CubePrimeMatroid.Dep H := (not_indep_iff hH.subset_ground).mp hind
      obtain ⟨C, hCH, hC⟩ := hdep.exists_isCircuit_subset
      have hCcard_ge : 4 ≤ C.ncard := by
        have h := (Matroid.isPaving_iff_forall_ncard_ge_rank.mp ag32CubePrimeMatroid_isPaving) C hC
        rwa [ag32CubePrimeMatroid_rank] at h
      rw [ag32CubePrimeMatroid_def] at hC
      rcases isCircuitHyperplane_ag32RelaxedPlane.relax_isCircuit_iff.mp hC with
        ⟨hCM, hCne⟩ | ⟨x, hx, rfl⟩
      · have hCcard : C.ncard = 4 := by
          obtain ⟨e, he⟩ := hCM.nonempty
          have hle : (C \ {e}).ncard ≤ 4 := by
            rw [← (hCM.sdiff_singleton_indep he).rk_eq_ncard, ← ag32CubeMatroid_rank]
            exact ag32CubeMatroid.rk_le_rank _
          have h1 := ncard_sdiff_singleton_add_one he (Set.toFinite C)
          have hrkC : ag32CubePrimeMatroid.rk C ≤ 3 := by
            have hrkH : ag32CubePrimeMatroid.rk H + 1 = 4 := by
              rw [← ag32CubePrimeMatroid_rank]
              exact (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
            have := ag32CubePrimeMatroid.rk_mono hCH
            omega
          have hind_sdiff : ag32CubePrimeMatroid.Indep (C \ {e}) := by
            rw [ag32CubePrimeMatroid_def, isCircuitHyperplane_ag32RelaxedPlane.relax_indep_iff]
            exact Or.inl (hCM.sdiff_singleton_indep he)
          have hle3 : (C \ {e}).ncard ≤ 3 := by
            rw [← hind_sdiff.rk_eq_ncard]
            exact (ag32CubePrimeMatroid.rk_mono (sdiff_subset : C \ {e} ⊆ C)).trans hrkC
          omega
        have hsum : ∑ y ∈ (Set.toFinite C).toFinset, ag32CubeVec y = 0 :=
          ag32CubeVec_sum_four_zero_of_dep
            ((ncard_eq_toFinset_card C (Set.toFinite C)).symm.trans hCcard)
            (by rw [Set.Finite.coe_toFinset]; exact hCM.not_indep)
        have hCHM : ag32CubeMatroid.IsCircuitHyperplane C :=
          ag32CubeMatroid_isCircuitHyperplane_iff.mpr ⟨hCcard, hsum⟩
        have hHeqC : H = C := by
          by_contra hneHC
          obtain ⟨z, hzH, hzC⟩ := exists_of_ssubset
            (ssubset_of_subset_of_ne hCH (Ne.symm hneHC))
          have hzM : z ∈ ag32CubeMatroid.E := ag32CubeMatroid_ground.symm ▸ mem_univ z
          have hB : ag32CubeMatroid.IsBase (insert z (C \ {Classical.choose hCM.nonempty})) :=
            hCHM.isBase_insert_sdiff (Classical.choose_spec hCM.nonempty) ⟨hzM, hzC⟩
          have hBR : ag32CubePrimeMatroid.IsBase
              (insert z (C \ {Classical.choose hCM.nonempty})) := by
            rw [ag32CubePrimeMatroid_def]
            exact isCircuitHyperplane_ag32RelaxedPlane.relax_isBase_of_isBase hB
          have hsubB : insert z (C \ {Classical.choose hCM.nonempty}) ⊆ H :=
            insert_subset hzH (sdiff_subset.trans hCH)
          have hrk4 : 4 ≤ ag32CubePrimeMatroid.rk H := by
            rw [← ag32CubePrimeMatroid_rank, ← hBR.ncard_eq_rank, ← hBR.indep.rk_eq_ncard]
            exact ag32CubePrimeMatroid.rk_mono hsubB
          have hrkH := (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
          rw [ag32CubePrimeMatroid_rank] at hrkH
          omega
        exact hHeqC ▸ ⟨hCHM, hCne⟩
      · exfalso
        have hBR : ag32CubePrimeMatroid.IsBase ag32RelaxedPlane := by
          rw [ag32CubePrimeMatroid_def]
          exact isCircuitHyperplane_ag32RelaxedPlane.relax_isBase
        have hrk4 : 4 ≤ ag32CubePrimeMatroid.rk H := by
          rw [← ag32CubePrimeMatroid_rank, ← hBR.ncard_eq_rank, ← hBR.indep.rk_eq_ncard]
          exact ag32CubePrimeMatroid.rk_mono ((subset_insert x ag32RelaxedPlane).trans hCH)
        have hrkH := (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
        rw [ag32CubePrimeMatroid_rank] at hrkH
        omega
  · rintro (⟨hCHM, hne⟩ | hInd)
    · have hCR : ag32CubePrimeMatroid.IsCircuit H := by
        rw [ag32CubePrimeMatroid_def]
        exact isCircuitHyperplane_ag32RelaxedPlane.relax_isCircuit_of_ne hCHM.isCircuit hne
      have hcard : H.ncard = ag32CubePrimeMatroid.rank := by
        rw [hCHM.ncard_eq_rank, ag32CubeMatroid_rank, ag32CubePrimeMatroid_rank]
      obtain ⟨hHyp, _, _⟩ :=
        ag32CubePrimeMatroid_isPaving.isHyperplane_closure_of_dep_finite hCR.dep hcard
      have hHE : H ⊆ ag32CubePrimeMatroid.E := hCR.subset_ground
      have hcl_eq : ag32CubePrimeMatroid.closure H = H := by
        refine Subset.antisymm (fun z hz ↦ ?_) (ag32CubePrimeMatroid.subset_closure H hHE)
        have hzE : z ∈ ag32CubePrimeMatroid.E := ag32CubePrimeMatroid.closure_subset_ground H hz
        by_contra hzH
        obtain ⟨y, hyH⟩ := hCHM.nonempty
        have hindR : ag32CubePrimeMatroid.Indep (H \ {y}) := hCR.sdiff_singleton_indep hyH
        have hcl_sdiff : ag32CubePrimeMatroid.closure (H \ {y}) = ag32CubePrimeMatroid.closure H :=
          (ag32CubePrimeMatroid.mem_closure_sdiff_singleton_iff_closure hyH (hHE hyH)).mp
            (hCR.mem_closure_sdiff_singleton_of_mem hyH)
        have hzM : z ∈ ag32CubeMatroid.E := ag32CubeMatroid_ground.symm ▸ mem_univ z
        have hBM : ag32CubeMatroid.IsBase (insert z (H \ {y})) :=
          hCHM.isBase_insert_sdiff hyH ⟨hzM, hzH⟩
        have hBR : ag32CubePrimeMatroid.Indep (insert z (H \ {y})) := by
          rw [ag32CubePrimeMatroid_def, isCircuitHyperplane_ag32RelaxedPlane.relax_indep_iff]
          exact Or.inl hBM.indep
        exact ((hindR.notMem_closure_iff_of_notMem (fun h ↦ hzH h.1) hzE).mpr hBR)
          (hcl_sdiff.symm ▸ hz)
      exact hcl_eq ▸ hHyp
    · exact hInd.isHyperplane

private def ag32DepPlanes : Finset (Finset (Fin 8)) :=
  { {0, 1, 2, 3}, {4, 5, 6, 7}, {0, 1, 4, 5}, {2, 3, 6, 7}, {0, 3, 4, 7}, {1, 2, 5, 6},
    {0, 1, 6, 7}, {2, 3, 4, 5}, {0, 2, 4, 6}, {1, 3, 5, 7}, {0, 5, 6, 3}, {1, 2, 4, 7},
    {0, 2, 5, 7} }

/-- `ag32CubePrimeMatroid` has `13` four-point dependent hyperplanes (`6` cube faces, `6`
diagonal planes, and the remaining twisted plane `ag32TwistedPlane = {0, 2, 5, 7}`). -/
theorem ag32CubePrimeMatroid_ncard_depHyperplane :
    {H : Set (Fin 8) | ag32CubePrimeMatroid.IsHyperplane H ∧ ag32CubePrimeMatroid.Dep H}.ncard =
      13 := by
  have hall_valid : ∀ S ∈ ag32DepPlanes, S.card = 4 ∧
      (∀ k : Fin 4, ∑ x ∈ S, ag32CubeVec x k = 0) ∧
      S ≠ ({1, 3, 4, 6} : Finset (Fin 8)) := by
    intro S hS
    simp only [ag32DepPlanes, Finset.mem_insert, Finset.mem_singleton] at hS
    simp only [ag32CubeVec_def]
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide
  have hall_cover : ∀ a : Fin 8, ∀ b : Fin 8, ∀ c : Fin 8, a < b → b < c →
      insert (ag32CubeVecInv (ag32CubeVec a + ag32CubeVec b + ag32CubeVec c))
        ({a, b, c} : Finset (Fin 8)) ∈
        insert ({1, 3, 4, 6} : Finset (Fin 8)) ag32DepPlanes := by
    simp only [ag32CubeVec_def, ag32CubeVecInv_def]
    intro a; fin_cases a <;> decide
  have heq : {H : Set (Fin 8) | ag32CubePrimeMatroid.IsHyperplane H ∧
      ag32CubePrimeMatroid.Dep H} = ((fun S : Finset (Fin 8) ↦ (S : Set (Fin 8))) ''
        (ag32DepPlanes : Set (Finset (Fin 8)))) := by
    ext H
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hHyp, hDep⟩
      have hnotInd : ¬ IsIndepHyperplane ag32CubePrimeMatroid H :=
        fun hi ↦ hDep.not_indep hi.indep
      obtain ⟨hCH, hne⟩ := (ag32CubePrimeMatroid_isHyperplane_iff.mp hHyp).resolve_right hnotInd
      obtain ⟨hcard4, hsum⟩ := ag32CubeMatroid_isCircuitHyperplane_iff.mp hCH
      obtain ⟨d, hdH⟩ := hCH.nonempty
      let S : Finset (Fin 8) := (Set.toFinite H).toFinset
      have hdS : d ∈ S := (Set.Finite.mem_toFinset _).mpr hdH
      have hScard3 : (S.erase d).card = 3 := by
        rw [Finset.card_erase_of_mem hdS, ← ncard_eq_toFinset_card H (Set.toFinite H), hcard4]
      obtain ⟨a, b, c, hab, hbc, hSeq⟩ := finset_card_three_eq_app hScard3
      have had : a ≠ d := Finset.ne_of_mem_erase (hSeq ▸ by simp : a ∈ S.erase d)
      have hbd : b ≠ d := Finset.ne_of_mem_erase (hSeq ▸ by simp : b ∈ S.erase d)
      have hcd : c ≠ d := Finset.ne_of_mem_erase (hSeq ▸ by simp : c ∈ S.erase d)
      have hS_ins : S = insert d ({a, b, c} : Finset (Fin 8)) := by
        rw [← Finset.insert_erase hdS, hSeq]
      have hd_eq : d = ag32CubeVecInv (ag32CubeVec a + ag32CubeVec b + ag32CubeVec c) := by
        have hsum' : ∑ x ∈ insert d ({a, b, c} : Finset (Fin 8)), ag32CubeVec x = 0 :=
          hS_ins ▸ hsum
        rw [Finset.sum_insert (by simp [had.symm, hbd.symm, hcd.symm]),
          Finset.sum_insert (by simp [hab.ne, (hab.trans hbc).ne]),
          Finset.sum_insert (by simp [hbc.ne]), Finset.sum_singleton] at hsum'
        have hd_vec : ag32CubeVec d = ag32CubeVec a + ag32CubeVec b + ag32CubeVec c := by
          ext k; have hk := congr_fun hsum' k
          simp only [Pi.add_apply, Pi.zero_apply] at hk
          exact (by decide : ∀ u v w z : ZMod 2, z + (u + (v + w)) = 0 → z = u + v + w)
            _ _ _ _ hk
        rw [← hd_vec, ag32CubeVecInv_ag32CubeVec]
      have hmem := hall_cover a b c hab hbc
      rw [← hd_eq, ← hS_ins, Finset.mem_insert] at hmem
      rcases hmem with hS_rel | hS_dep
      · exfalso; apply hne
        rw [← Set.Finite.coe_toFinset (Set.toFinite H), ag32RelaxedPlane_def]
        change (S : Set (Fin 8)) = _; rw [hS_rel]; ext x; simp
      · exact ⟨S, hS_dep, Set.Finite.coe_toFinset (Set.toFinite H)⟩
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨hcard4, hsum_k, hSne⟩ := hall_valid S hS
      have hfin : (Set.toFinite (S : Set (Fin 8))).toFinset = S := by ext x; simp
      have hCH : ag32CubeMatroid.IsCircuitHyperplane (S : Set (Fin 8)) := by
        rw [ag32CubeMatroid_isCircuitHyperplane_iff, ncard_coe_finset, hfin]
        refine ⟨hcard4, funext fun k ↦ ?_⟩
        simpa [Finset.sum_apply] using hsum_k k
      have hne : (S : Set (Fin 8)) ≠ ag32RelaxedPlane := fun hEq ↦ hSne (by
        ext x; simpa [ag32RelaxedPlane_def] using Set.ext_iff.mp hEq x)
      have hHyp : ag32CubePrimeMatroid.IsHyperplane (S : Set (Fin 8)) :=
        ag32CubePrimeMatroid_isHyperplane_iff.mpr (Or.inl ⟨hCH, hne⟩)
      have hCR : ag32CubePrimeMatroid.IsCircuit (S : Set (Fin 8)) := by
        rw [ag32CubePrimeMatroid_def]
        exact isCircuitHyperplane_ag32RelaxedPlane.relax_isCircuit_of_ne hCH.isCircuit hne
      exact ⟨hHyp, hCR.dep⟩
  rw [heq, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset]
  decide

/-- **Non-Orientability of `AG(3, 2)'` (`ag32CubePrimeMatroid`, Section 2)**:
`ag32CubePrimeMatroid` is not orientable, proved via `oriented_paving_kelly_moser_nat_bound`
(`6 * C(8, 2) = 168 ≤ 7 * 3 * 4 = 84`, contradiction). -/
theorem not_isOrientable_ag32CubePrimeMatroid : ¬ ag32CubePrimeMatroid.IsOrientable := by
  intro hO
  have hbound := oriented_paving_kelly_moser_nat_bound hO ag32CubePrimeMatroid_isPaving
    (by rw [ag32CubePrimeMatroid_rank]; omega)
    (by rw [ag32CubePrimeMatroid_rank, ag32CubePrimeMatroid_ncard_ground])
  rw [ag32CubePrimeMatroid_ncard_ground, ag32CubePrimeMatroid_rank,
    ag32CubePrimeMatroid_ncard_indepHyperplane] at hbound
  exact absurd hbound (by decide)

/-- **Non-Orientability of Canonical `Matroid.ag32PrimeMatroid`**: the canonical obstruction
`Matroid.ag32PrimeMatroid` on `Fin 4 ⊕ Fin 4` is not orientable. -/
theorem not_isOrientable_ag32PrimeMatroid : ¬ Matroid.ag32PrimeMatroid.IsOrientable :=
  fun hO ↦ not_isOrientable_ag32CubePrimeMatroid
    (ag32CubePrimeMatroid_isIso_ag32PrimeMatroid.isOrientable_iff.mpr hO)

end Ag32PrimeStructureAndNonOrientability

end Papers.arxiv_2101_12290
