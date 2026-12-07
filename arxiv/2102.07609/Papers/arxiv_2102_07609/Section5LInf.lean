module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shvartsman, "On the Core of a Low
   Dimensional Set-Valued Mapping", arXiv:2102.07609v2, https://arxiv.org/abs/2102.07609
   (published in Rev. Mat. Iberoam. 2022, https://doi.org/10.4171/rmi/1334). Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07609.Section3TreeOrbit

import Papers.arxiv_2102_07609.Section5RectHull
import PaperLib.Analysis.LipschitzSelection.SegmentSelector

/-!
# Balanced Refinements and Core Theorem in `ℓ_∞^2` (`arXiv:2102.07609v2`, Section 5.3)

Complete formalization (under standard Lean axioms) of Section 5.3 (*Balanced refinements of
set-valued mappings in `ℓ_∞^2`*, `THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`, lines `5295–5795`)
of Pavel Shvartsman, *On the Core of a Low Dimensional Set-Valued Mapping*, `arXiv:2102.07609v2`:
the refined neighborhood representation of `F^[2]` in `ℓ_∞^2` (Lemma 5.7), the sharp
Hausdorff-Lipschitz bound `λ₂ * (3 * λ₂ + λ₁) / (λ₂ - λ₁)` for `1 ≤ λ₁` and `3 * λ₁ ≤ λ₂`, the main
`γ`-core theorem (Theorem 5.5, Claim 5.6), its concrete `(1, 3, 15)` specialization and
`{1, 3, 15}` stabilization property, the standard Lean axioms resolutions of the core and
stabilization conjectures in `ℓ_∞^2`, and the `60`-Lipschitz Finiteness Principle in `ℓ_∞^2`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_07609`:

- **Refined neighborhood representations of `F^[2]` in `ℓ_∞^2`**:
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_closedThickening_eq_iInter_piLp_top`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_add_closedBall_eq_iInter_piLp_top`.
- **Hausdorff-Lipschitz bound and main core theorems in `ℓ_∞^2`**:
  `Papers.arxiv_2102_07609.hausdorffEDist_iteratedBalancedRefinement_pair_le_piLp_top`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_piLp_top`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_piLp_top_one_three_fifteen`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_piLp_top_one_three_fifteen_eq`.
- **Core conjecture, stabilization conjecture, and `60`-Lipschitz Finiteness Principle in `ℓ_∞^2`**:
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_two_piLp_top`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjectureFor_two_piLp_top`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_two_piLp_top`.

## Source correspondence

- Lemma 5.7, Eq. (5.12):
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_closedThickening_eq_iInter_piLp_top`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_add_closedBall_eq_iInter_piLp_top`.
- Eq. (5.10), Theorem 5.5, Claim 5.6, Eq. (5.9), Eq. (1.14):
  `Papers.arxiv_2102_07609.hausdorffEDist_iteratedBalancedRefinement_pair_le_piLp_top`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_piLp_top`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_piLp_top_one_three_fifteen`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_piLp_top_one_three_fifteen_eq`.
- Conjecture 1.8, Conjecture 1.12, Eq. (1.12):
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_two_piLp_top`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjectureFor_two_piLp_top`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_two_piLp_top`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2102_07609

public section

open Metric Set
open scoped ENNReal NNReal Pointwise

/-! ### Balanced refinements and core theorem in `ℓ_∞^2` (Lemma 5.7, Theorem 5.5) -/

section PiLpTopBalancedRefinement

variable {M : Type*} [PseudoEMetricSpace M]

private lemma finrank_piLp_top_fin_two' :
    Module.finrank ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) = 2 := by
  rw [(WithLp.linearEquiv ⊤ ℝ (Fin 2 → ℝ)).finrank_eq, Module.finrank_fin_fun]

private lemma lipschitzExtConst_piLp_top_fin_two_le {lam₁ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) :
    lipschitzExtConst M (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) ≤ (lam₁ : ℝ≥0∞) :=
  (lipschitzExtConst_piLp_top_le_one (Fin 2)).trans (ENNReal.one_le_coe_iff.mpr hlam₁)

private lemma isCompact_closedThickening_piLp_top_of_ne_top
    {A : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))} (hA : IsCompact A) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    IsCompact (closedThickening A r) := by
  lift r to ℝ≥0 using hr; rw [closedThickening_coe]; exact hA.add (isCompact_closedBall 0 (r : ℝ))

private lemma inter_closedThickening_isCompact_or_univ
    {A B : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))} (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hB_ne : B.Nonempty) (hB_comp : IsCompact B) (r₁ r₂ : ℝ≥0∞) :
    IsCompact (closedThickening A r₁ ∩ closedThickening B r₂) ∨
      closedThickening A r₁ ∩ closedThickening B r₂ = Set.univ := by
  by_cases h1 : r₁ = ⊤
  · by_cases h2 : r₂ = ⊤
    · exact Or.inr (by rw [h1, h2, closedThickening_top_of_nonempty hA_ne,
        closedThickening_top_of_nonempty hB_ne, Set.inter_univ])
    · exact Or.inl ((isCompact_closedThickening_piLp_top_of_ne_top hB_comp h2).inter_left
        (hA_comp.isClosed_closedThickening r₁))
  · exact Or.inl ((isCompact_closedThickening_piLp_top_of_ne_top hA_comp h1).inter_right
      (hB_comp.isClosed_closedThickening r₂))

private lemma exists_global_lipschitzWith_three_piLp_top
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))} (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (x₁ x₂ x₃ : M) :
    ∃ g : M → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ), LipschitzWith lam₁ g ∧
      g x₁ ∈ F x₁ ∧ g x₂ ∈ F x₂ ∧ g x₃ ∈ F x₃ := by
  classical
  let S : Finset M := {x₁, x₂, x₃}
  obtain ⟨f, hfF, hflip⟩ := hFS S
    (((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)).trans (by omega))
  obtain ⟨g, hg_ext, hg_lip⟩ := exists_lipschitzWith_extension_piLp_top
    (f := fun u : (S : Set M) ↦ f ⟨u.1, u.2⟩) (fun u v ↦ hflip ⟨u.1, u.2⟩ ⟨v.1, v.2⟩)
  have hmem : ∀ z (hz : z ∈ S), g z ∈ F z := fun z hz ↦ by rw [hg_ext ⟨z, hz⟩]; exact hfF ⟨z, hz⟩
  exact ⟨g, hg_lip.weaken hlam₁, hmem x₁ (by simp [S]), hmem x₂ (by simp [S]),
    hmem x₃ (by simp [S])⟩

private lemma twoDimTreeOrbit_eq_univ_of_edist_eq_top_piLp_top
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))} (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 0 < lam₂) {x u u' u'' : M}
    (htop : edist u x = ⊤) : twoDimTreeOrbit lam₁ lam₂ F x u u' u'' = Set.univ := by
  rw [twoDimTreeOrbit_def, htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hlam₂.ne')]
  obtain ⟨g, hg_lip, hg1, hg2, -⟩ := exists_global_lipschitzWith_three_piLp_top hFS hlam₁ u' u'' u'
  exact closedThickening_top_of_nonempty ⟨g u,
    mem_closedThickening_iff.mpr ⟨g u', hg1, edist_comm u' u ▸ hg_lip u u'⟩,
    mem_closedThickening_iff.mpr ⟨g u'', hg2, edist_comm u'' u ▸ hg_lip u u''⟩⟩

private lemma twoDimTreeOrbit_decomp_piLp_top
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁)
    (hlam₂ : 3 * lam₁ ≤ lam₂) (x u u' u'' : M) :
    twoDimTreeOrbit lam₁ lam₂ F x u u' u'' = Set.univ ∨
      (IsCompact (twoDimTreeOrbit lam₁ lam₂ F x u u' u'') ∧
        (twoDimTreeOrbit lam₁ lam₂ F x u u' u'').Nonempty ∧
        twoDimTreeOrbit lam₁ lam₂ F x u u' u'' =
          closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u + (lam₂ : ℝ≥0∞) * edist u x) ∩
          closedThickening (F u'') ((lam₁ : ℝ≥0∞) * edist u'' u + (lam₂ : ℝ≥0∞) * edist u x) ∩
          rectHull (twoDimTreeOrbit lam₁ lam₂ F x u u' u'')) := by
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  have hlam₂_pos : 0 < lam₂ := (mul_pos (by norm_num) hlam₁_pos).trans_le hlam₂
  have hdim : Module.finrank ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) ≤ 2 := finrank_piLp_top_fin_two'.le
  have hext := lipschitzExtConst_piLp_top_fin_two_le (M := M) hlam₁
  by_cases hux : edist u x = ⊤
  · exact Or.inl (twoDimTreeOrbit_eq_univ_of_edist_eq_top_piLp_top hFS hlam₁ hlam₂_pos hux)
  · let K' := closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u)
    let K'' := closedThickening (F u'') ((lam₁ : ℝ≥0∞) * edist u'' u)
    have hK_ne : (K' ∩ K'').Nonempty := by
      obtain ⟨g, hg, h1, h2, -⟩ := exists_global_lipschitzWith_three_piLp_top hFS hlam₁ u' u'' u'
      exact ⟨g u, mem_closedThickening_iff.mpr ⟨g u', h1, edist_comm u' u ▸ hg u u'⟩,
        mem_closedThickening_iff.mpr ⟨g u'', h2, edist_comm u'' u ▸ hg u u''⟩⟩
    rcases inter_closedThickening_isCompact_or_univ (hF u').1 (hF u').2.1 (hF u'').1 (hF u'').2.1
        ((lam₁ : ℝ≥0∞) * edist u' u) ((lam₁ : ℝ≥0∞) * edist u'' u) with hcomp | huniv
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [twoDimTreeOrbit_def]
        exact isCompact_closedThickening_piLp_top_of_ne_top hcomp
          (ENNReal.mul_ne_top ENNReal.coe_ne_top hux)
      · exact (iteratedBalancedRefinement_pair_nonempty_two
          hdim hF hFS hlam₁_pos hext hlam₂ x).mono <| by
            rw [iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit
              (lam₂ := lam₂) hdim hF hFS hlam₁_pos hext x]
            exact Set.iInter_subset_of_subset u
              (Set.iInter_subset_of_subset u' (Set.iInter_subset _ u''))
      · have hrect := inter_closedThickening_eq_inter_rectHull
          ((hF u').2.2.1.closedThickening _) ((hF u'').2.2.1.closedThickening _)
          hcomp hK_ne ((lam₂ : ℝ≥0∞) * edist u x)
        rw [twoDimTreeOrbit_def]; simpa only [K', K'', closedThickening_add] using hrect
    · left; rw [twoDimTreeOrbit_def, huniv]
      exact Set.eq_univ_of_forall fun v ↦ mem_closedThickening_iff.mpr ⟨v, trivial, by simp⟩

private lemma mem_inter_twoDimTreeOrbit_add_closedBall_piLp_top
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ τ : ℝ≥0} (hlam₁ : 1 ≤ lam₁)
    (hlam₂ : 3 * lam₁ ≤ lam₂) {x : M} {a : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)}
    (ha' : ∀ v u u' u'' : M, a ∈ (twoDimTreeOrbit lam₁ lam₂ F x u u' u'' ∩
      closedThickening (F v) ((lam₁ : ℝ≥0∞) * edist x v)) +
        Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) (τ : ℝ))
    (u₁ u₁' u₁'' u₂ u₂' u₂'' : M) :
    a ∈ (twoDimTreeOrbit lam₁ lam₂ F x u₁ u₁' u₁'' ∩ twoDimTreeOrbit lam₁ lam₂ F x u₂ u₂' u₂'') +
      Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) (τ : ℝ) := by
  have hdim : Module.finrank ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) ≤ 2 := finrank_piLp_top_fin_two'.le
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  have hlam₁_le_lam₂ : lam₁ ≤ lam₂ :=
    (le_mul_of_one_le_left (zero_le (a := lam₁)) (by norm_num : (1 : ℝ≥0) ≤ 3)).trans hlam₂
  have hext := lipschitzExtConst_piLp_top_fin_two_le (M := M) hlam₁
  let Q : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) := Metric.closedBall 0 (τ : ℝ)
  let T₁ := twoDimTreeOrbit lam₁ lam₂ F x u₁ u₁' u₁''
  let T₂ := twoDimTreeOrbit lam₁ lam₂ F x u₂ u₂' u₂''
  have ha_T : ∀ u u' u'', a ∈ twoDimTreeOrbit lam₁ lam₂ F x u u' u'' + Q := fun u u' u'' ↦
    Set.add_subset_add_right Set.inter_subset_left (ha' x u u' u'')
  rcases twoDimTreeOrbit_decomp_piLp_top hF hFS hlam₁ hlam₂ x u₁ u₁' u₁'' with
      hT₁_univ | ⟨hT₁_comp, hT₁_ne, hT₁_eq⟩
  · simpa [T₁, hT₁_univ] using ha_T u₂ u₂' u₂''
  rcases twoDimTreeOrbit_decomp_piLp_top hF hFS hlam₁ hlam₂ x u₂ u₂' u₂'' with
      hT₂_univ | ⟨hT₂_comp, hT₂_ne, hT₂_eq⟩
  · simpa [T₂, hT₂_univ] using ha_T u₁ u₁' u₁''
  let A₁ := closedThickening (F u₁') ((lam₁ : ℝ≥0∞) * edist u₁' u₁ + (lam₂ : ℝ≥0∞) * edist u₁ x)
  let A₂ := closedThickening (F u₁'') ((lam₁ : ℝ≥0∞) * edist u₁'' u₁ + (lam₂ : ℝ≥0∞) * edist u₁ x)
  let A₃ := closedThickening (F u₂') ((lam₁ : ℝ≥0∞) * edist u₂' u₂ + (lam₂ : ℝ≥0∞) * edist u₂ x)
  let A₄ := closedThickening (F u₂'') ((lam₁ : ℝ≥0∞) * edist u₂'' u₂ + (lam₂ : ℝ≥0∞) * edist u₂ x)
  let H₁ := rectHull T₁; let H₂ := rectHull T₂
  let 𝒦 : Set (Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) := {A₁, A₂, A₃, A₄, H₁, H₂}
  have hsInter_eq : ⋂₀ 𝒦 = T₁ ∩ T₂ := by
    ext z
    have h1 : z ∈ T₁ ↔ z ∈ A₁ ∧ z ∈ A₂ ∧ z ∈ H₁ := by
      dsimp only [T₁, A₁, A₂, H₁]; nth_rw 1 [hT₁_eq]; simp only [Set.mem_inter_iff]; tauto
    have h2 : z ∈ T₂ ↔ z ∈ A₃ ∧ z ∈ A₄ ∧ z ∈ H₂ := by
      dsimp only [T₂, A₃, A₄, H₂]; nth_rw 1 [hT₂_eq]; simp only [Set.mem_inter_iff]; tauto
    simp only [𝒦, Set.sInter_insert, Set.sInter_singleton, Set.mem_inter_iff, h1, h2]; tauto
  have hT12_ne : (T₁ ∩ T₂).Nonempty :=
    (iteratedBalancedRefinement_pair_nonempty_two hdim hF hFS hlam₁_pos hext hlam₂ x).mono <| by
      rw [iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit
        (lam₂ := lam₂) hdim hF hFS hlam₁_pos hext x]
      exact Set.subset_inter
        (Set.iInter_subset_of_subset u₁ (Set.iInter_subset_of_subset u₁'
          (Set.iInter_subset _ u₁'')))
        (Set.iInter_subset_of_subset u₂ (Set.iInter_subset_of_subset u₂'
          (Set.iInter_subset _ u₂'')))
  have hH₁_rect := isAxisAlignedRect_rectHull hT₁_ne hT₁_comp.isBounded
  have hH₂_rect := isAxisAlignedRect_rectHull hT₂_ne hT₂_comp.isBounded
  have hcomm := sInter_add_closedBall_eq_iInter_finrank_le_two (𝒦 := 𝒦) hdim
    (by rintro K (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact (hF _).2.1.isClosed_closedThickening _
              | exact hH₁_rect.isClosed | exact hH₂_rect.isClosed)
    (by rintro K (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact (hF _).2.2.1.closedThickening _
              | exact hH₁_rect.convex | exact hH₂_rect.convex)
    (hsInter_eq.symm ▸ hT12_ne) (NNReal.coe_nonneg τ)
  rw [hsInter_eq] at hcomm; change a ∈ (T₁ ∩ T₂) + Q; rw [hcomm]
  have htri_sup : ∀ u w : M, closedThickening (F w) ((lam₁ : ℝ≥0∞) * edist x w) ⊆
      closedThickening (F w) ((lam₁ : ℝ≥0∞) * edist w u + (lam₂ : ℝ≥0∞) * edist u x) :=
    fun u w ↦ closedThickening_mono Subset.rfl <| by
      calc (lam₁ : ℝ≥0∞) * edist x w
          ≤ (lam₁ : ℝ≥0∞) * (edist w u + edist u x) := by
              gcongr; rw [edist_comm x w]; exact edist_triangle w u x
        _ = (lam₁ : ℝ≥0∞) * edist w u + (lam₁ : ℝ≥0∞) * edist u x := mul_add _ _ _
        _ ≤ (lam₁ : ℝ≥0∞) * edist w u + (lam₂ : ℝ≥0∞) * edist u x := by gcongr
  have hK_case : ∀ K ∈ 𝒦,
      (∃ w : M, closedThickening (F w) ((lam₁ : ℝ≥0∞) * edist x w) ⊆ K) ∨ (K = H₁ ∨ K = H₂) := by
    rintro K (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨u₁', htri_sup u₁ u₁'⟩
    · exact Or.inl ⟨u₁'', htri_sup u₁ u₁''⟩
    · exact Or.inl ⟨u₂', htri_sup u₂ u₂'⟩
    · exact Or.inl ⟨u₂'', htri_sup u₂ u₂''⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hH_spec : ∀ {H : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}, (H = H₁ ∨ H = H₂) →
      IsAxisAlignedRect H ∧ ∃ u a' a'' : M, twoDimTreeOrbit lam₁ lam₂ F x u a' a'' ⊆ H := by
    rintro H (rfl | rfl)
    · exact ⟨hH₁_rect, u₁, u₁', u₁'', subset_rectHull T₁⟩
    · exact ⟨hH₂_rect, u₂, u₂', u₂'', subset_rectHull T₂⟩
  refine Set.mem_iInter₂.mpr fun K hK ↦ Set.mem_iInter₂.mpr fun K' hK' ↦ ?_
  rcases hK_case K hK with ⟨v, hKv⟩ | hKH <;> rcases hK_case K' hK' with ⟨w, hK'w⟩ | hK'H
  · have hmem := ha' v x w w
    rw [twoDimTreeOrbit_self_left, edist_comm w x, Set.inter_comm] at hmem
    exact Set.add_subset_add_right (Set.inter_subset_inter hKv hK'w) hmem
  · obtain ⟨-, u, a', a'', hsub⟩ := hH_spec hK'H
    exact Set.add_subset_add_right (Set.inter_subset_inter hKv hsub)
      (Set.inter_comm _ _ ▸ ha' v u a' a'')
  · obtain ⟨-, u, a', a'', hsub⟩ := hH_spec hKH
    exact Set.add_subset_add_right (Set.inter_subset_inter hsub hK'w) (ha' w u a' a'')
  · obtain ⟨hH, u, a', a'', hsub⟩ := hH_spec hKH; obtain ⟨hH', v, b', b'', hsub'⟩ := hH_spec hK'H
    have hHH_ne : (K ∩ K').Nonempty := hT12_ne.mono <| by
      rcases hKH with rfl | rfl <;> rcases hK'H with rfl | rfl
      · exact Set.subset_inter (Set.inter_subset_left.trans (subset_rectHull T₁))
          (Set.inter_subset_left.trans (subset_rectHull T₁))
      · exact Set.inter_subset_inter (subset_rectHull T₁) (subset_rectHull T₂)
      · exact Set.subset_inter (Set.inter_subset_right.trans (subset_rectHull T₂))
          (Set.inter_subset_left.trans (subset_rectHull T₁))
      · exact Set.subset_inter (Set.inter_subset_right.trans (subset_rectHull T₂))
          (Set.inter_subset_right.trans (subset_rectHull T₂))
    rw [inter_isAxisAlignedRect_add_closedBall hH hH' hHH_ne (NNReal.coe_nonneg τ)]
    exact ⟨Set.add_subset_add_right hsub (ha_T u a' a''),
      Set.add_subset_add_right hsub' (ha_T v b' b'')⟩

/-- **Refined neighborhood representation of `F^[2]` in `ℓ_∞^2` (`ℝ≥0∞` form)** (Lemma 5.7,
Eq. (5.12)): for `1 ≤ λ₁`, `3 * λ₁ ≤ λ₂`, `x : M`, and any `τ : ℝ≥0∞`,
`closedThickening (F^[2] x) τ =
  ⋂ v u u' u'', closedThickening (T_x(u, u', u'') ∩ closedThickening (F v) (λ₁ * edist x v)) τ`. -/
theorem iteratedBalancedRefinement_pair_closedThickening_eq_iInter_piLp_top
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁)
    (hlam₂ : 3 * lam₁ ≤ lam₂) (x : M) (τ : ℝ≥0∞) :
    closedThickening (iteratedBalancedRefinement [lam₁, lam₂] F x) τ =
      ⋂ v : M, ⋂ u : M, ⋂ u' : M, ⋂ u'' : M,
        closedThickening
          (twoDimTreeOrbit lam₁ lam₂ F x u u' u'' ∩
            closedThickening (F v) ((lam₁ : ℝ≥0∞) * edist x v)) τ := by
  have hdim : Module.finrank ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) ≤ 2 := finrank_piLp_top_fin_two'.le
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  have hext := lipschitzExtConst_piLp_top_fin_two_le (M := M) hlam₁
  rw [iteratedBalancedRefinement_pair_closedThickening_eq_iInter_two
    hdim hF hFS hlam₁_pos hext hlam₂ x τ]
  refine Subset.antisymm (Set.subset_iInter fun v ↦ Set.subset_iInter fun u ↦
    Set.subset_iInter fun u' ↦ Set.subset_iInter fun u'' ↦
      (Set.iInter_subset_of_subset u (Set.iInter_subset_of_subset u'
        (Set.iInter_subset_of_subset u'' (Set.iInter_subset_of_subset x
          (Set.iInter_subset_of_subset v (Set.iInter_subset _ v)))))).trans_eq
        (by rw [twoDimTreeOrbit_self_left, edist_comm v x])) fun a ha ↦ ?_
  have ha' : ∀ v u u' u'' : M, a ∈ closedThickening (twoDimTreeOrbit lam₁ lam₂ F x u u' u'' ∩
      closedThickening (F v) ((lam₁ : ℝ≥0∞) * edist x v)) τ := fun v u u' u'' ↦
    Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp ha v) u) u') u''
  rcases eq_or_ne τ ⊤ with rfl | hτ_ne
  · refine Set.mem_iInter.mpr fun u₁ ↦ Set.mem_iInter.mpr fun u₁' ↦ Set.mem_iInter.mpr fun u₁'' ↦
      Set.mem_iInter.mpr fun u₂ ↦ Set.mem_iInter.mpr fun u₂' ↦ Set.mem_iInter.mpr fun u₂'' ↦ ?_
    rw [closedThickening_top_of_nonempty
      ((iteratedBalancedRefinement_pair_nonempty_two hdim hF hFS hlam₁_pos hext hlam₂ x).mono <| by
        rw [iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit
          (lam₂ := lam₂) hdim hF hFS hlam₁_pos hext x]
        exact Set.subset_inter
          (Set.iInter_subset_of_subset u₁ (Set.iInter_subset_of_subset u₁'
            (Set.iInter_subset _ u₁'')))
          (Set.iInter_subset_of_subset u₂ (Set.iInter_subset_of_subset u₂'
            (Set.iInter_subset _ u₂''))))]
    trivial
  · lift τ to ℝ≥0 using hτ_ne; simp only [closedThickening_coe] at ha' ⊢
    exact Set.mem_iInter.mpr fun u₁ ↦ Set.mem_iInter.mpr fun u₁' ↦ Set.mem_iInter.mpr fun u₁'' ↦
      Set.mem_iInter.mpr fun u₂ ↦ Set.mem_iInter.mpr fun u₂' ↦ Set.mem_iInter.mpr fun u₂'' ↦
        mem_inter_twoDimTreeOrbit_add_closedBall_piLp_top hF hFS hlam₁ hlam₂ ha'
          u₁ u₁' u₁'' u₂ u₂' u₂''

/-- **Refined neighborhood representation of `F^[2]` in `ℓ_∞^2` (real-ball form)** (Lemma 5.7,
Eq. (5.12)): for `0 ≤ τ`,
`iteratedBalancedRefinement [λ₁, λ₂] F x + B(0, τ) =
  ⋂ v u u' u'', ((T_x(u, u', u'') ∩ closedThickening (F v) (λ₁ * edist x v)) + B(0, τ))`. -/
theorem iteratedBalancedRefinement_pair_add_closedBall_eq_iInter_piLp_top
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁)
    (hlam₂ : 3 * lam₁ ≤ lam₂) (x : M) {τ : ℝ} (hτ : 0 ≤ τ) :
    iteratedBalancedRefinement [lam₁, lam₂] F x +
        Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ =
      ⋂ v : M, ⋂ u : M, ⋂ u' : M, ⋂ u'' : M,
        ((twoDimTreeOrbit lam₁ lam₂ F x u u' u'' ∩
            closedThickening (F v) ((lam₁ : ℝ≥0∞) * edist x v)) +
          Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ) := by
  simpa only [closedThickening_ofReal hτ] using
    iteratedBalancedRefinement_pair_closedThickening_eq_iInter_piLp_top hF hFS hlam₁ hlam₂ x
      (ENNReal.ofReal τ)

private lemma coe_mul_coe_eq_ofReal_piLp (a b : ℝ≥0) :
    (a : ℝ≥0∞) * (b : ℝ≥0∞) = ENNReal.ofReal ((a : ℝ) * (b : ℝ)) := by
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg a), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]

private lemma closedThickening_triangle_subset_piLp
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))} {lam₁ ru : ℝ≥0} {x u z : M}
    (hru : (ru : ℝ≥0∞) = edist u x) :
    closedThickening (F z) ((lam₁ : ℝ≥0∞) * edist z x) ⊆
      closedThickening (F z) ((lam₁ : ℝ≥0∞) * edist z u) +
        Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) ((lam₁ : ℝ) * (ru : ℝ)) := by
  rw [← closedThickening_ofReal (by positivity), closedThickening_add,
    ← coe_mul_coe_eq_ofReal_piLp, hru, ← mul_add]
  exact closedThickening_mono Subset.rfl (by gcongr; exact edist_triangle z u x)

private lemma iteratedBalancedRefinement_pair_subset_closedThickening_piLp_top
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁)
    (hlam₂ : 3 * lam₁ ≤ lam₂) (x y : M) :
    iteratedBalancedRefinement [lam₁, lam₂] F y ⊆
      closedThickening (iteratedBalancedRefinement [lam₁, lam₂] F x)
        (ENNReal.ofReal ((lam₂ : ℝ) * banachBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ))) *
          edist x y) := by
  have hdim : Module.finrank ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) ≤ 2 := finrank_piLp_top_fin_two'.le
  have hlam₁_pos_nn : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast hlam₁_pos_nn
  have hlam₂_ge : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  have hlam₂_pos_nn : 0 < lam₂ := (mul_pos (by norm_num) hlam₁_pos_nn).trans_le hlam₂
  have hlam₂_pos : (0 : ℝ) < lam₂ := by exact_mod_cast hlam₂_pos_nn
  have hL_gt_one : (1 : ℝ) < (lam₂ : ℝ) / (lam₁ : ℝ) := by rw [one_lt_div hlam₁_pos]; linarith
  let θ : ℝ := banachBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ))
  have hθ_ge_one : 1 ≤ θ := by
    dsimp [θ]; rw [banachBallInterFactor_def, one_le_div (by linarith)]; linarith
  have hext := lipschitzExtConst_piLp_top_fin_two_le (M := M) hlam₁
  rcases eq_or_ne (edist x y) ⊤ with hxy_top | hxy_fin
  · rw [hxy_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
      closedThickening_top_of_nonempty
        (iteratedBalancedRefinement_pair_nonempty_two hdim hF hFS hlam₁_pos_nn hext hlam₂ x)]
    exact Set.subset_univ _
  rcases eq_or_ne (edist x y) 0 with hxy_zero | hxy_pos
  · have h_eq : iteratedBalancedRefinement [lam₁, lam₂] F y =
        iteratedBalancedRefinement [lam₁, lam₂] F x := by
      rw [iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit hdim hF hFS hlam₁_pos_nn hext y,
        iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit hdim hF hFS hlam₁_pos_nn hext x]
      refine Set.iInter_congr fun u ↦ Set.iInter_congr fun u' ↦ Set.iInter_congr fun u'' ↦ ?_
      have hux : edist u y = edist u x := le_antisymm
        ((edist_triangle u x y).trans (by rw [hxy_zero, add_zero]))
        ((edist_triangle u y x).trans (by rw [edist_comm y x, hxy_zero, add_zero]))
      rw [twoDimTreeOrbit_def, twoDimTreeOrbit_def, hux]
    rw [hxy_zero, mul_zero, closedThickening_zero, h_eq]
  lift edist x y to ℝ≥0 using hxy_fin with d hd
  have hd_pos : (0 : ℝ) < d := by
    have : (0 : ℝ≥0) < d := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr (hd ▸ hxy_pos))
    exact_mod_cast this
  let ε : ℝ := (lam₂ : ℝ) * (d : ℝ); have hε_pos : 0 < ε := by positivity
  have hcoef : ENNReal.ofReal ((lam₂ : ℝ) * θ) * (d : ℝ≥0∞) = ENNReal.ofReal (θ * ε) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [ε]; ring
  rw [iteratedBalancedRefinement_pair_closedThickening_eq_iInter_piLp_top hF hFS hlam₁ hlam₂ x,
    hcoef]
  refine Set.subset_iInter fun v ↦ Set.subset_iInter fun u ↦ Set.subset_iInter fun u' ↦
    Set.subset_iInter fun u'' ↦ ?_
  by_cases hux : edist u x = ⊤
  · rw [twoDimTreeOrbit_eq_univ_of_edist_eq_top_piLp_top hFS hlam₁ hlam₂_pos_nn hux, Set.univ_inter,
      iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit hdim hF hFS hlam₁_pos_nn hext y]
    refine (Set.iInter_subset_of_subset x
      (Set.iInter_subset_of_subset v (Set.iInter_subset _ v))).trans ?_
    rw [twoDimTreeOrbit_def, Set.inter_self, edist_comm v x, ← hd, coe_mul_coe_eq_ofReal_piLp]
    exact closedThickening_mono Subset.rfl (ENNReal.ofReal_le_ofReal (by dsimp [ε]; nlinarith))
  lift edist u x to ℝ≥0 using hux with ru hru
  let r : ℝ := (lam₁ : ℝ) * (ru : ℝ); have hr_nn : 0 ≤ r := by positivity
  have hLr_enn : (lam₂ : ℝ≥0∞) * (ru : ℝ≥0∞) = ENNReal.ofReal (((lam₂ : ℝ) / (lam₁ : ℝ)) * r) :=
    (show ((lam₂ : ℝ) / (lam₁ : ℝ)) * r = (lam₂ : ℝ) * (ru : ℝ) by
      dsimp [r]; field_simp [hlam₁_pos.ne']).symm ▸ coe_mul_coe_eq_ofReal_piLp lam₂ ru
  let C₁ := closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u)
  let C₂ := closedThickening (F u'') ((lam₁ : ℝ≥0∞) * edist u'' u)
  let C := closedThickening (F v) ((lam₁ : ℝ≥0∞) * edist x v)
  have hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) r)).Nonempty := by
    obtain ⟨g, hg, hu', hu'', hv⟩ := exists_global_lipschitzWith_three_piLp_top hFS hlam₁ u' u'' v
    refine ⟨g u, ⟨mem_closedThickening_iff.mpr ⟨g u', hu', edist_comm u' u ▸ hg u u'⟩,
      mem_closedThickening_iff.mpr ⟨g u'', hu'', edist_comm u'' u ▸ hg u u''⟩⟩, ?_⟩
    rw [← closedThickening_ofReal hr_nn, ← coe_mul_coe_eq_ofReal_piLp lam₁ ru, hru]
    exact mem_closedThickening_iff.mpr ⟨g x, mem_closedThickening_iff.mpr ⟨g v, hv, hg x v⟩, hg u x⟩
  rw [closedThickening_ofReal (by positivity), twoDimTreeOrbit_def, ← hru, hLr_enn,
    closedThickening_ofReal (by positivity)]
  have h3_step :
      ((C₁ ∩ C₂) + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))
          (((lam₂ : ℝ) / (lam₁ : ℝ)) * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) r) ∩ C) +
          Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) ε) ∩
        (((C₂ + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) r) ∩ C) +
          Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))
          (((lam₂ : ℝ) / (lam₁ : ℝ)) * r)) ∩ C) +
        Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) (θ * ε) := by
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · rw [← hr0] at hne ⊢
      simp only [mul_zero, zero_add, Metric.closedBall_zero, Set.add_singleton, add_zero,
        Set.image_id'] at hne ⊢
      exact inter_three_add_closedBall_subset_zero hdim ((hF v).2.2.1.closedThickening _)
        ((hF u').2.2.1.closedThickening _) ((hF u'').2.2.1.closedThickening _) hε_pos.le
        hθ_ge_one hne
    · exact inter_three_add_closedBall_subset_banach hdim ((hF v).2.2.1.closedThickening _)
        ((hF u').2.2.1.closedThickening _) ((hF u'').2.2.1.closedThickening _) hr_pos hne
        hL_gt_one hε_pos
  refine Subset.trans ?_ h3_step
  rw [iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit hdim hF hFS hlam₁_pos_nn hext y]
  refine Set.subset_inter (Set.subset_inter ?_ ?_) ?_
  · refine (Set.iInter_subset_of_subset u
      (Set.iInter_subset_of_subset u' (Set.iInter_subset _ u''))).trans ?_
    rw [twoDimTreeOrbit_def, ← closedThickening_ofReal (by positivity)]
    exact closedThickening_mono Subset.rfl <|
      calc (lam₂ : ℝ≥0∞) * edist u y
          ≤ (lam₂ : ℝ≥0∞) * (edist u x + edist x y) := by gcongr; exact edist_triangle u x y
        _ = ENNReal.ofReal (((lam₂ : ℝ) / (lam₁ : ℝ)) * r + ε) := by
            rw [mul_add, ← hru, ← hd, hLr_enn, coe_mul_coe_eq_ofReal_piLp,
              ENNReal.ofReal_add (by positivity) hε_pos.le]
  · refine (Set.iInter_subset_of_subset x
      (Set.iInter_subset_of_subset u' (Set.iInter_subset _ v))).trans ?_
    rw [twoDimTreeOrbit_def, ← hd, coe_mul_coe_eq_ofReal_piLp, closedThickening_ofReal hε_pos.le,
      edist_comm v x]
    exact Set.add_subset_add_right
      (Set.inter_subset_inter_left C (closedThickening_triangle_subset_piLp hru))
  · refine (Set.iInter_subset_of_subset x
      (Set.iInter_subset_of_subset u'' (Set.iInter_subset _ v))).trans ?_
    rw [twoDimTreeOrbit_def, ← hd, coe_mul_coe_eq_ofReal_piLp, closedThickening_ofReal hε_pos.le,
      edist_comm v x]
    exact Set.add_subset_add_right
      (Set.inter_subset_inter_left C (closedThickening_triangle_subset_piLp hru))

/-- **Hausdorff-Lipschitz bound for `F^[2]` in `ℓ_∞^2`** (Eq. (5.10), Theorem 5.5):
`hausdorffEDist (F^[2] x) (F^[2] y) ≤ ENNReal.ofReal (λ₂ * (3 * λ₂ + λ₁) / (λ₂ - λ₁)) * edist x y`.
-/
theorem hausdorffEDist_iteratedBalancedRefinement_pair_le_piLp_top
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁)
    (hlam₂ : 3 * lam₁ ≤ lam₂) (x y : M) :
    Metric.hausdorffEDist (iteratedBalancedRefinement [lam₁, lam₂] F x)
        (iteratedBalancedRefinement [lam₁, lam₂] F y) ≤
      ENNReal.ofReal ((lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) /
        ((lam₂ : ℝ) - (lam₁ : ℝ))) * edist x y := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast (zero_lt_one.trans_le hlam₁)
  have hlam₂_ge : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  have hconst : (lam₂ : ℝ) * banachBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) =
      (lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) / ((lam₂ : ℝ) - (lam₁ : ℝ)) := by
    rw [banachBallInterFactor_def]
    have hL : (1 : ℝ) < (lam₂ : ℝ) / (lam₁ : ℝ) := by rw [one_lt_div hlam₁_pos]; linarith
    field_simp [hlam₁_pos.ne', (by linarith : (lam₂ : ℝ) - (lam₁ : ℝ) ≠ 0),
      (by linarith : (lam₂ : ℝ) / (lam₁ : ℝ) - 1 ≠ 0)]
  rw [← hconst]
  exact hausdorffEDist_le_of_closedThickening
    (edist_comm y x ▸ iteratedBalancedRefinement_pair_subset_closedThickening_piLp_top
      hF hFS hlam₁ hlam₂ y x)
    (iteratedBalancedRefinement_pair_subset_closedThickening_piLp_top hF hFS hlam₁ hlam₂ x y)

/-- **Main core theorem in `ℓ_∞^2`** (Theorem 5.5, Eq. (5.9), standard Lean axioms): if
`F : M → compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))` satisfies the `(4, 1)`-finite selection
condition (Claim 5.6), `1 ≤ λ₁`, `3 * λ₁ ≤ λ₂`, and `λ₂ * (3 * λ₂ + λ₁) / (λ₂ - λ₁) ≤ γ`,
then `iteratedBalancedRefinement [λ₁, λ₂] F` is a `γ`-core of `F`. -/
theorem isGammaCore_iteratedBalancedRefinement_piLp_top
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ γ : ℝ≥0} (hlam₁ : 1 ≤ lam₁)
    (hlam₂ : 3 * lam₁ ≤ lam₂)
    (hγ : (lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) / ((lam₂ : ℝ) - (lam₁ : ℝ)) ≤ (γ : ℝ)) :
    IsGammaCore 2 γ F (iteratedBalancedRefinement [lam₁, lam₂] F) := by
  have hlam₁_pos_nn : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast hlam₁_pos_nn
  have hlam₂_ge : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  have hγ_pos : (0 : ℝ≥0) < γ := by
    exact_mod_cast (div_pos (mul_pos (by linarith) (by linarith)) (by linarith) :
      (0 : ℝ) < (lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) / ((lam₂ : ℝ) - (lam₁ : ℝ))).trans_le hγ
  refine ⟨hγ_pos, fun x ↦ iteratedBalancedRefinement_mem_compactConvexDimLe [lam₁, lam₂] hF
      (iteratedBalancedRefinement_pair_nonempty_two finrank_piLp_top_fin_two'.le hF hFS
        hlam₁_pos_nn (lipschitzExtConst_piLp_top_fin_two_le hlam₁) hlam₂ x),
    fun x ↦ iteratedBalancedRefinement_subset [lam₁, lam₂] F x, fun x y ↦ ?_⟩
  refine (hausdorffEDist_iteratedBalancedRefinement_pair_le_piLp_top
      hF hFS hlam₁ hlam₂ x y).trans ?_
  gcongr; rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hγ

/-- **Concrete `(1, 3, 15)` core specialization in `ℓ_∞^2`** (Theorem 5.5, standard Lean
axioms): `iteratedBalancedRefinement [1, 3] F` is a `15`-core of `F`. -/
theorem isGammaCore_iteratedBalancedRefinement_piLp_top_one_three_fifteen
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
    (hFS : HasFinsetLipschitzSelection F 4 1) :
    IsGammaCore 2 15 F (iteratedBalancedRefinement [1, 3] F) :=
  isGammaCore_iteratedBalancedRefinement_piLp_top hF hFS le_rfl (by norm_num) (by norm_num)

/-- **Concrete `{1, 3, 15}` stabilization property in `ℓ_∞^2`** (Theorem 5.5, Eq. (1.14),
standard Lean axioms):
`iteratedBalancedRefinement [1, 3, 15] F = iteratedBalancedRefinement [1, 3] F`. -/
theorem iteratedBalancedRefinement_piLp_top_one_three_fifteen_eq
    {F : M → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
    (hFS : HasFinsetLipschitzSelection F 4 1) :
    iteratedBalancedRefinement [1, 3, 15] F = iteratedBalancedRefinement [1, 3] F :=
  funext ((isGammaCore_iteratedBalancedRefinement_iff (by norm_num : (0 : ℝ≥0) < 15) hF).mp
    (isGammaCore_iteratedBalancedRefinement_piLp_top_one_three_fifteen hF hFS)).2

/-- **Standard Lean axioms resolution of
`BalancedRefinementCoreConjectureFor M (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) 2`** (Theorem 5.5,
Conjecture 1.8) with `(1, 3, 15)`. -/
theorem balancedRefinementCoreConjectureFor_two_piLp_top :
    BalancedRefinementCoreConjectureFor M (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) 2 := by
  refine ⟨15, [1, 3], by norm_num,
    by simp [finitenessExponent_two_of_finrank_eq_two finrank_piLp_top_fin_two'],
    by intro μ hμ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
       rcases hμ with rfl | rfl <;> norm_num, fun F hF hFS ↦ ?_⟩
  rw [finitenessNumber_two_of_finrank_eq_two finrank_piLp_top_fin_two'] at hFS
  exact isGammaCore_iteratedBalancedRefinement_piLp_top_one_three_fifteen hF hFS

/-- **Standard Lean axioms resolution of
`BalancedRefinementStabilizationConjectureFor M (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) 2`** (Theorem 5.5,
Conjecture 1.12). -/
theorem balancedRefinementStabilizationConjectureFor_two_piLp_top :
    BalancedRefinementStabilizationConjectureFor M (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) 2 :=
  balancedRefinementCoreConjectureFor_two_piLp_top.stabilization

/-- **`60`-Lipschitz Finiteness Principle in `ℓ_∞^2` (under standard Lean axioms)**
(Theorem 5.5, Eq. (1.12)): combining the standard Lean axioms `(1, 3, 15)` core theorem
with the `4`-Lipschitz two-dimensional Steiner selector
(`exists_lipschitzSelection_of_isGammaCore_finrank_le_two`). -/
theorem hasFinitenessPrinciple_two_piLp_top :
    HasFinitenessPrinciple M (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) 2 60 :=
  ⟨by norm_num, fun _ hF hFS ↦ by
    simpa only [show (4 : ℝ≥0) * 15 = 60 by norm_num] using
      exists_lipschitzSelection_of_isGammaCore_finrank_le_two finrank_piLp_top_fin_two'.le
        (isGammaCore_iteratedBalancedRefinement_piLp_top_one_three_fifteen hF
          (finitenessNumber_two_of_finrank_eq_two finrank_piLp_top_fin_two' ▸ hFS))⟩

end PiLpTopBalancedRefinement

end

end Papers.arxiv_2102_07609
