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

public import Papers.arxiv_2102_07609.Section4Helly

import PaperLib.Analysis.LipschitzSelection.SegmentSelector

/-!
# Second Balanced Refinements and One-Dimensional Core Theorem (`arXiv:2102.07609v2`, Section 4.2)

Formalization (under standard Lean axioms) of the two-step balanced refinement nonemptiness,
Hausdorff-Lipschitz estimates, and the one-dimensional core, stabilization, and Finiteness
Principle theorems (Theorem 1.10, Eq. (1.10), Eq. (1.11)) of Pavel Shvartsman,
*On the Core of a Low Dimensional Set-Valued Mapping*, `arXiv:2102.07609v2`
(`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`, lines `1486–1520`, `1626–1629`, and `4236–4903`). All
results hold in arbitrary (possibly infinite-dimensional) real normed vector spaces `X` and
extended pseudometric spaces `M`, with zero finite-dimensionality or completeness assumptions.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_07609`:

- **Two-step balanced refinement representation, nonemptiness, and Hausdorff Lipschitzness**:
  - `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_eq_iInter_orbit`: two-step orbit
    intersection representation (Lemma 4.6, Eq. (4.13)).
  - `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_nonempty`: pointwise nonemptiness of
    `F^[2]` (Proposition 4.7).
  - Hausdorff-Lipschitz estimates for `F^[2]` (Proposition 4.8):
  `Papers.arxiv_2102_07609.hausdorffEDist_iteratedBalancedRefinement_pair_le_modulusOfSquareness`,
  `Papers.arxiv_2102_07609.hausdorffEDist_iteratedBalancedRefinement_pair_le_banach`,
  `Papers.arxiv_2102_07609.hausdorffEDist_iteratedBalancedRefinement_pair_le_hilbert`.
- **One-dimensional core, stabilization, conjecture resolution, and Finiteness Principle**:
  - `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_one_banach`,
    `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_one_hilbert`: main Banach
    (Eq. (1.10)) and Euclidean/Hilbert (Eq. (1.11)) core theorems (Theorem 1.10).
  - `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_one_three_fifteen`,
    `Papers.arxiv_2102_07609.iteratedBalancedRefinement_one_three_fifteen_eq`,
    `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_one_three_ten`,
    `Papers.arxiv_2102_07609.iteratedBalancedRefinement_one_three_ten_eq`: concrete parameter
    specializations `(1, 3, 15)` (Banach core and stabilization) and `(1, 3, 10)`
    (Euclidean/Hilbert core and stabilization).
  - `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_one_of_one_lt_rank`,
    `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjectureFor_one_of_one_lt_rank`:
    unconditional resolution of `Metric.BalancedRefinementCoreConjectureFor M X 1` and
    `Metric.BalancedRefinementStabilizationConjectureFor M X 1` whenever `1 < Module.rank ℝ X`.
  - `Papers.arxiv_2102_07609.hasFinitenessPrinciple_one_banach_of_one_lt_rank`,
    `Papers.arxiv_2102_07609.hasFinitenessPrinciple_one_hilbert_of_one_lt_rank`: one-dimensional
    Finiteness Principle corollaries (`HasFinitenessPrinciple M X 1 15` in general normed spaces
    and `HasFinitenessPrinciple M X 1 10` in inner product spaces when `1 < Module.rank ℝ X`).

## Source correspondence

- Lemma 4.6, Eq. (4.13):
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_eq_iInter_orbit`.
- Proposition 4.7: `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_nonempty`.
- Proposition 4.8:
  `Papers.arxiv_2102_07609.hausdorffEDist_iteratedBalancedRefinement_pair_le_modulusOfSquareness`,
  `Papers.arxiv_2102_07609.hausdorffEDist_iteratedBalancedRefinement_pair_le_banach`,
  `Papers.arxiv_2102_07609.hausdorffEDist_iteratedBalancedRefinement_pair_le_hilbert`.
- Theorem 1.10, Eq. (1.10), Eq. (1.11), and stabilization `{1, 3, 15}` /
  `{1, 3, 10}`:
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_one_banach`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_one_hilbert`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_one_three_fifteen`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_one_three_fifteen_eq`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_one_three_ten`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_one_three_ten_eq`,
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_one_of_one_lt_rank`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjectureFor_one_of_one_lt_rank`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_one_banach_of_one_lt_rank`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_one_hilbert_of_one_lt_rank`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2102_07609

public section

open Set Convex Metric
open scoped NNReal ENNReal Pointwise

/-! ### 1. Second balanced refinement orbit representation and nonemptiness (Lemma 4.6,
Proposition 4.7) -/

section SecondBalancedRefinementOneDim

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma exists_finset_selection_three {F : M → Set X}
    (hFS : HasFinsetLipschitzSelection F 4 1) (x₁ x₂ x₃ : M) :
    ∃ a₁ a₂ a₃ : X, a₁ ∈ F x₁ ∧ a₂ ∈ F x₂ ∧ a₃ ∈ F x₃ ∧
      edist a₁ a₂ ≤ edist x₁ x₂ ∧ edist a₁ a₃ ≤ edist x₁ x₃ ∧ edist a₂ a₃ ≤ edist x₂ x₃ := by
  classical
  let S : Finset M := {x₁, x₂, x₃}
  have hcard : S.card ≤ 4 :=
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)).trans (by omega)
  obtain ⟨f, hfF, hflip⟩ := hFS S hcard
  let p₁ : S := ⟨x₁, by simp [S]⟩
  let p₂ : S := ⟨x₂, by simp [S]⟩
  let p₃ : S := ⟨x₃, by simp [S]⟩
  refine ⟨f p₁, f p₂, f p₃, hfF p₁, hfF p₂, hfF p₃, ?_, ?_, ?_⟩
  · simpa [p₁, p₂] using hflip p₁ p₂
  · simpa [p₁, p₃] using hflip p₁ p₃
  · simpa [p₂, p₃] using hflip p₂ p₃

omit [NormedSpace ℝ X] in
private lemma exists_finset_selection_four {F : M → Set X}
    (hFS : HasFinsetLipschitzSelection F 4 1) (x₁ x₂ x₃ x₄ : M) :
    ∃ a₁ a₂ a₃ a₄ : X, a₁ ∈ F x₁ ∧ a₂ ∈ F x₂ ∧ a₃ ∈ F x₃ ∧ a₄ ∈ F x₄ ∧
      edist a₁ a₂ ≤ edist x₁ x₂ ∧ edist a₁ a₃ ≤ edist x₁ x₃ ∧ edist a₁ a₄ ≤ edist x₁ x₄ ∧
      edist a₂ a₃ ≤ edist x₂ x₃ ∧ edist a₂ a₄ ≤ edist x₂ x₄ ∧ edist a₃ a₄ ≤ edist x₃ x₄ := by
  classical
  let S : Finset M := {x₁, x₂, x₃, x₄}
  have hcard : S.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ Finset.card_le_two
  obtain ⟨f, hfF, hflip⟩ := hFS S hcard
  let p₁ : S := ⟨x₁, by simp [S]⟩
  let p₂ : S := ⟨x₂, by simp [S]⟩
  let p₃ : S := ⟨x₃, by simp [S]⟩
  let p₄ : S := ⟨x₄, by simp [S]⟩
  refine ⟨f p₁, f p₂, f p₃, f p₄, hfF p₁, hfF p₂, hfF p₃, hfF p₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p₁, p₂] using hflip p₁ p₂
  · simpa [p₁, p₃] using hflip p₁ p₃
  · simpa [p₁, p₄] using hflip p₁ p₄
  · simpa [p₂, p₃] using hflip p₂ p₃
  · simpa [p₂, p₄] using hflip p₂ p₄
  · simpa [p₃, p₄] using hflip p₃ p₄

private lemma edist_le_mul_of_one_le {a b : ℝ≥0∞} {lam : ℝ≥0} (hlam : 1 ≤ lam) (h : a ≤ b) :
    a ≤ (lam : ℝ≥0∞) * b :=
  h.trans (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.mpr hlam))

/-- **Orbit intersection representation of the second balanced refinement** (Lemma 4.6,
Eq. (4.13)): `iteratedBalancedRefinement [λ₁, λ₂] F x = ⋂ u, ⋂ u', T̃_x(u, u')`. -/
theorem iteratedBalancedRefinement_pair_eq_iInter_orbit {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (x : M) :
    iteratedBalancedRefinement [lam₁, lam₂] F x =
      ⋂ u : M, ⋂ u' : M, secondBalancedRefinementOrbit lam₁ lam₂ F x u u' := by
  rw [iteratedBalancedRefinement_pair, balancedRefinement_def]
  refine Set.iInter_congr fun u ↦ ?_
  rw [balancedRefinement_closedThickening_eq_iInter hF hFS hlam₁ u]
  refine Set.iInter_congr fun u' ↦ ?_
  rw [secondBalancedRefinementOrbit_def, edist_comm u' u, edist_comm u x]

private lemma orbit_isClosed_and_convex {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (lam₁ lam₂ : ℝ≥0) (x u u' : M) :
    IsClosed (secondBalancedRefinementOrbit lam₁ lam₂ F x u u') ∧
      Convex ℝ (secondBalancedRefinementOrbit lam₁ lam₂ F x u u') := by
  rw [secondBalancedRefinementOrbit_def]
  have hcomp : IsCompact (closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u) ∩ F u) :=
    (hF u).2.1.inter_left ((hF u').2.1.isClosed_closedThickening _)
  have hconv : Convex ℝ (closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u) ∩ F u) :=
    ((hF u').2.2.1.closedThickening _).inter (hF u).2.2.1
  exact ⟨hcomp.isClosed_closedThickening _, hconv.closedThickening _⟩

omit [NormedSpace ℝ X] in
private lemma orbit_eq_univ_of_edist_eq_top {F : M → Set X}
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁)
    (hlam₂ : 0 < lam₂) {x u u' : M} (htop : edist u x = ⊤) :
    secondBalancedRefinementOrbit lam₁ lam₂ F x u u' = Set.univ := by
  rw [secondBalancedRefinementOrbit_def, htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hlam₂.ne')]
  refine closedThickening_top_of_nonempty ?_
  obtain ⟨a, b, _, ha, hb, _, hab, _, _⟩ := exists_finset_selection_three hFS u u' u
  exact ⟨a, mem_closedThickening_iff.mpr
    ⟨b, hb, edist_le_mul_of_one_le hlam₁ (edist_comm u u' ▸ hab)⟩, ha⟩

private lemma orbit_triple_nonempty_of_le {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 3 * lam₁ ≤ lam₂)
    (x u₁ u₁' u₂ u₂' : M) (hle : edist u₂ x ≤ edist u₁ x) :
    (F x ∩ secondBalancedRefinementOrbit lam₁ lam₂ F x u₁ u₁' ∩
      secondBalancedRefinementOrbit lam₁ lam₂ F x u₂ u₂').Nonempty := by
  have h3_le_lam₂ : (3 : ℝ≥0) ≤ lam₂ := by
    calc (3 : ℝ≥0) = 3 * 1 := (mul_one 3).symm
      _ ≤ 3 * lam₁ := mul_le_mul_of_nonneg_left hlam₁ (by positivity)
      _ ≤ lam₂ := hlam₂
  have h1_le_lam₂ : 1 ≤ lam₂ := (by norm_num : (1 : ℝ≥0) ≤ 3).trans h3_le_lam₂
  by_cases htop : edist u₁ x = ⊤
  · rw [orbit_eq_univ_of_edist_eq_top hFS hlam₁ (zero_lt_one.trans_le h1_le_lam₂) htop,
      Set.inter_univ]
    obtain ⟨ax, au₂, au₂', hax, hau₂, hau₂', hxu₂, _, hu₂u₂'⟩ :=
      exists_finset_selection_three hFS x u₂ u₂'
    refine ⟨ax, hax, mem_closedThickening_iff.mpr ⟨au₂, ⟨?_, hau₂⟩, ?_⟩⟩
    · exact mem_closedThickening_iff.mpr
        ⟨au₂', hau₂', edist_le_mul_of_one_le hlam₁ (edist_comm u₂ u₂' ▸ hu₂u₂')⟩
    · exact edist_le_mul_of_one_le h1_le_lam₂ (edist_comm x u₂ ▸ hxu₂)
  · let G₁ : Set X := F u₂
    let G₂ : Set X := closedThickening (F u₂') (edist u₂ u₂')
    let G₃ : Set X := closedThickening (F x) (edist u₂ x)
    let G₄ : Set X :=
      closedThickening (closedThickening (F u₁') (edist u₁' u₁) ∩ F u₁) (edist u₁ u₂)
    let 𝒦 : Set (Set X) := {G₁, G₂, G₃, G₄}
    have hcl : ∀ K ∈ 𝒦, IsClosed K := by
      rintro K (rfl | rfl | rfl | rfl)
      · exact (hF u₂).2.1.isClosed
      · exact (hF u₂').2.1.isClosed_closedThickening _
      · exact (hF x).2.1.isClosed_closedThickening _
      · exact ((hF u₁).2.1.inter_left
          ((hF u₁').2.1.isClosed_closedThickening _)).isClosed_closedThickening _
    have hconv : ∀ K ∈ 𝒦, Convex ℝ K := by
      rintro K (rfl | rfl | rfl | rfl)
      · exact (hF u₂).2.2.1
      · exact (hF u₂').2.2.1.closedThickening _
      · exact (hF x).2.2.1.closedThickening _
      · exact (((hF u₁').2.2.1.closedThickening _).inter (hF u₁).2.2.1).closedThickening _
    have h123 : (G₁ ∩ G₂ ∩ G₃).Nonempty := by
      obtain ⟨au₂, au₂', ax, hau₂, hau₂', hax, h12, h13, -⟩ :=
        exists_finset_selection_three hFS u₂ u₂' x
      exact ⟨au₂, ⟨hau₂, mem_closedThickening_iff.mpr ⟨au₂', hau₂', h12⟩⟩,
        mem_closedThickening_iff.mpr ⟨ax, hax, h13⟩⟩
    have h124 : (G₁ ∩ G₂ ∩ G₄).Nonempty := by
      obtain ⟨au₁, au₁', au₂, au₂', hau₁, hau₁', hau₂, hau₂', h11', h12, -, -, -, h22'⟩ :=
        exists_finset_selection_four hFS u₁ u₁' u₂ u₂'
      refine ⟨au₂, ⟨hau₂, mem_closedThickening_iff.mpr ⟨au₂', hau₂', h22'⟩⟩,
        mem_closedThickening_iff.mpr ⟨au₁, ⟨mem_closedThickening_iff.mpr
          ⟨au₁', hau₁', edist_comm u₁' u₁ ▸ h11'⟩, hau₁⟩, edist_comm au₁ au₂ ▸ h12⟩⟩
    have h134 : (G₁ ∩ G₃ ∩ G₄).Nonempty := by
      obtain ⟨au₁, au₁', ax, au₂, hau₁, hau₁', hax, hau₂, h11', -, h12, -, -, hx2⟩ :=
        exists_finset_selection_four hFS u₁ u₁' x u₂
      refine ⟨au₂, ⟨hau₂, mem_closedThickening_iff.mpr
        ⟨ax, hax, edist_comm ax au₂ ▸ edist_comm x u₂ ▸ hx2⟩⟩,
        mem_closedThickening_iff.mpr ⟨au₁, ⟨mem_closedThickening_iff.mpr
          ⟨au₁', hau₁', edist_comm u₁' u₁ ▸ h11'⟩, hau₁⟩, edist_comm au₁ au₂ ▸ h12⟩⟩
    have htriple : ∀ K₁ ∈ 𝒦, ∀ K₂ ∈ 𝒦, (G₁ ∩ K₁ ∩ K₂).Nonempty := by
      rintro K₁ (rfl | rfl | rfl | rfl) K₂ (rfl | rfl | rfl | rfl)
      · rcases h123 with ⟨y, ⟨h1, _⟩, _⟩; exact ⟨y, ⟨h1, h1⟩, h1⟩
      · rcases h123 with ⟨y, ⟨h1, h2⟩, _⟩; exact ⟨y, ⟨h1, h1⟩, h2⟩
      · rcases h123 with ⟨y, ⟨h1, _⟩, h3⟩; exact ⟨y, ⟨h1, h1⟩, h3⟩
      · rcases h124 with ⟨y, ⟨h1, _⟩, h4⟩; exact ⟨y, ⟨h1, h1⟩, h4⟩
      · rcases h123 with ⟨y, ⟨h1, h2⟩, _⟩; exact ⟨y, ⟨h1, h2⟩, h1⟩
      · rcases h123 with ⟨y, ⟨h1, h2⟩, _⟩; exact ⟨y, ⟨h1, h2⟩, h2⟩
      · exact h123
      · exact h124
      · rcases h123 with ⟨y, ⟨h1, _⟩, h3⟩; exact ⟨y, ⟨h1, h3⟩, h1⟩
      · rcases h123 with ⟨y, ⟨h1, h2⟩, h3⟩; exact ⟨y, ⟨h1, h3⟩, h2⟩
      · rcases h123 with ⟨y, ⟨h1, _⟩, h3⟩; exact ⟨y, ⟨h1, h3⟩, h3⟩
      · exact h134
      · rcases h124 with ⟨y, ⟨h1, _⟩, h4⟩; exact ⟨y, ⟨h1, h4⟩, h1⟩
      · rcases h124 with ⟨y, ⟨h1, h2⟩, h4⟩; exact ⟨y, ⟨h1, h4⟩, h2⟩
      · rcases h134 with ⟨y, ⟨h1, h3⟩, h4⟩; exact ⟨y, ⟨h1, h4⟩, h3⟩
      · rcases h124 with ⟨y, ⟨h1, _⟩, h4⟩; exact ⟨y, ⟨h1, h4⟩, h4⟩
    obtain ⟨gu₂, hgu₂⟩ := helly_theorem_dimLe_one (hF u₂) hcl hconv htriple
    have hgu₂_1 : gu₂ ∈ G₁ := Set.mem_sInter.mp hgu₂ G₁ (by simp [𝒦])
    have hgu₂_2 : gu₂ ∈ G₂ := Set.mem_sInter.mp hgu₂ G₂ (by simp [𝒦])
    have hgu₂_3 : gu₂ ∈ G₃ := Set.mem_sInter.mp hgu₂ G₃ (by simp [𝒦])
    have hgu₂_4 : gu₂ ∈ G₄ := Set.mem_sInter.mp hgu₂ G₄ (by simp [𝒦])
    obtain ⟨gu₂', hgu₂'_mem, hd_u₂u₂'⟩ := mem_closedThickening_iff.mp hgu₂_2
    obtain ⟨gx, hgx_mem, hd_u₂x⟩ := mem_closedThickening_iff.mp hgu₂_3
    obtain ⟨gu₁, ⟨hgu₁_u₁', hgu₁_mem⟩, hd_u₂u₁⟩ := mem_closedThickening_iff.mp hgu₂_4
    obtain ⟨gu₁', hgu₁'_mem, hd_u₁u₁'⟩ := mem_closedThickening_iff.mp hgu₁_u₁'
    refine ⟨gx, ⟨hgx_mem, ?_⟩, ?_⟩
    · refine mem_closedThickening_iff.mpr ⟨gu₁, ⟨mem_closedThickening_iff.mpr
        ⟨gu₁', hgu₁'_mem, edist_le_mul_of_one_le hlam₁ hd_u₁u₁'⟩, hgu₁_mem⟩, ?_⟩
      calc edist gx gu₁
          ≤ edist gx gu₂ + edist gu₂ gu₁ := edist_triangle gx gu₂ gu₁
        _ ≤ edist u₂ x + edist u₁ u₂ := add_le_add (edist_comm gx gu₂ ▸ hd_u₂x) hd_u₂u₁
        _ ≤ edist u₂ x + (edist u₁ x + edist x u₂) := by gcongr; exact edist_triangle u₁ x u₂
        _ ≤ edist u₁ x + (edist u₁ x + edist u₁ x) := by
            rw [edist_comm x u₂]; exact add_le_add hle (add_le_add le_rfl hle)
        _ = (3 : ℝ≥0∞) * edist u₁ x := by
            rw [show (3 : ℝ≥0∞) = 1 + (1 + 1) by norm_num, add_mul, add_mul, one_mul]
        _ ≤ (lam₂ : ℝ≥0∞) * edist u₁ x := by gcongr; exact_mod_cast h3_le_lam₂
    · refine mem_closedThickening_iff.mpr ⟨gu₂, ⟨mem_closedThickening_iff.mpr
        ⟨gu₂', hgu₂'_mem, edist_le_mul_of_one_le hlam₁ (edist_comm u₂ u₂' ▸ hd_u₂u₂')⟩,
        hgu₂_1⟩, edist_le_mul_of_one_le h1_le_lam₂ (edist_comm gx gu₂ ▸ hd_u₂x)⟩

/-- **Nonemptiness of the second balanced refinement** (Proposition 4.7): if
`F : M → compactConvexDimLe 1 X` admits `1`-Lipschitz selections on all subsets of cardinality at
most `4`, `1 ≤ λ₁`, and `3 * λ₁ ≤ λ₂`, then `iteratedBalancedRefinement [λ₁, λ₂] F x` is nonempty
for every `x : M`. -/
theorem iteratedBalancedRefinement_pair_nonempty {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 3 * lam₁ ≤ lam₂) (x : M) :
    (iteratedBalancedRefinement [lam₁, lam₂] F x).Nonempty := by
  rw [iteratedBalancedRefinement_pair_eq_iInter_orbit hF hFS hlam₁ x]
  let g : M × M → Set X := fun p ↦ secondBalancedRefinementOrbit lam₁ lam₂ F x p.1 p.2
  let 𝒦 : Set (Set X) := Set.range g
  have hcl : ∀ K ∈ 𝒦, IsClosed K := by
    rintro _ ⟨⟨u, u'⟩, rfl⟩
    exact (orbit_isClosed_and_convex hF lam₁ lam₂ x u u').1
  have hconv : ∀ K ∈ 𝒦, Convex ℝ K := by
    rintro _ ⟨⟨u, u'⟩, rfl⟩
    exact (orbit_isClosed_and_convex hF lam₁ lam₂ x u u').2
  have htriple : ∀ K₁ ∈ 𝒦, ∀ K₂ ∈ 𝒦, (F x ∩ K₁ ∩ K₂).Nonempty := by
    rintro _ ⟨⟨u₁, u₁'⟩, rfl⟩ _ ⟨⟨u₂, u₂'⟩, rfl⟩
    rcases le_total (edist u₂ x) (edist u₁ x) with hle | hle
    · exact orbit_triple_nonempty_of_le hF hFS hlam₁ hlam₂ x u₁ u₁' u₂ u₂' hle
    · rcases orbit_triple_nonempty_of_le hF hFS hlam₁ hlam₂ x u₂ u₂' u₁ u₁' hle with
        ⟨v, ⟨hv₀, hv₂⟩, hv₁⟩
      exact ⟨v, ⟨hv₀, hv₁⟩, hv₂⟩
  have hne : (⋂₀ 𝒦).Nonempty :=
    helly_theorem_dimLe_one (hF x) hcl hconv htriple
  have hsInter_eq : ⋂₀ 𝒦 = ⋂ u : M, ⋂ u' : M, secondBalancedRefinementOrbit lam₁ lam₂ F x u u' := by
    ext v; simp [𝒦, g]
  rwa [hsInter_eq] at hne

/-! ### 2. Hausdorff-Lipschitz estimates and one-dimensional core theorem (Proposition 4.8,
Theorem 1.10) -/

private lemma iteratedBalancedRefinement_pair_subset_closedThickening_of_threeSet {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 3 * lam₁ ≤ lam₂)
    {θ : ℝ} (hθ : 1 ≤ θ)
    (h3 : ∀ {C C₁ C₂ : Set X}, Convex ℝ C → C₁ ∈ compactConvexDimLe 1 X → Convex ℝ C₂ →
      ∀ {r ε : ℝ}, 0 ≤ r → (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty → 0 < ε →
        ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (((lam₂ : ℝ) / (lam₁ : ℝ)) * r + ε)) ∩
          (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
        (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (((lam₂ : ℝ) / (lam₁ : ℝ)) * r)) ∩ C) +
          Metric.closedBall (0 : X) (θ * ε))
    (x y : M) :
    iteratedBalancedRefinement [lam₁, lam₂] F y ⊆
      closedThickening (iteratedBalancedRefinement [lam₁, lam₂] F x)
        (ENNReal.ofReal (θ * (lam₂ : ℝ)) * edist x y) := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast (zero_lt_one.trans_le hlam₁)
  have hlam₂_pos : (0 : ℝ) < lam₂ := by
    have : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
    linarith
  have hlam₂_pos_nn : (0 : ℝ≥0) < lam₂ := by exact_mod_cast hlam₂_pos
  rcases eq_or_ne (edist x y) ⊤ with hxy_top | hxy_fin
  · have hcoef_ne : ENNReal.ofReal (θ * (lam₂ : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos (by linarith) hlam₂_pos)).ne'
    rw [hxy_top, ENNReal.mul_top hcoef_ne,
      closedThickening_top_of_nonempty
        (iteratedBalancedRefinement_pair_nonempty hF hFS hlam₁ hlam₂ x)]
    exact Set.subset_univ _
  · rcases eq_or_ne (edist x y) 0 with hxy_zero | hxy_pos
    · have h_eq : iteratedBalancedRefinement [lam₁, lam₂] F y =
          iteratedBalancedRefinement [lam₁, lam₂] F x := by
        rw [iteratedBalancedRefinement_pair_eq_iInter_orbit hF hFS hlam₁ y,
          iteratedBalancedRefinement_pair_eq_iInter_orbit hF hFS hlam₁ x]
        refine Set.iInter_congr fun u ↦ Set.iInter_congr fun u' ↦ ?_
        have hux : edist u y = edist u x := le_antisymm
          ((edist_triangle u x y).trans (by rw [hxy_zero, add_zero]))
          ((edist_triangle u y x).trans (by rw [edist_comm y x, hxy_zero, add_zero]))
        rw [secondBalancedRefinementOrbit_def, secondBalancedRefinementOrbit_def, hux]
      rw [hxy_zero, mul_zero, closedThickening_zero, h_eq]
    · lift edist x y to ℝ≥0 using hxy_fin with d hd
      have hd_pos : (0 : ℝ) < d := by
        have : (0 : ℝ≥0) < d := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr (hd ▸ hxy_pos))
        exact_mod_cast this
      let g : M × M → Set X := fun p ↦ secondBalancedRefinementOrbit lam₁ lam₂ F x p.1 p.2
      let 𝒦 : Set (Set X) := Set.range g
      have hFx_mem : F x ∈ 𝒦 := ⟨(x, x), secondBalancedRefinementOrbit_self lam₁ lam₂ F x⟩
      have hcl : ∀ K ∈ 𝒦, IsClosed K := by
        rintro _ ⟨⟨u, u'⟩, rfl⟩
        exact (orbit_isClosed_and_convex hF lam₁ lam₂ x u u').1
      have hconv : ∀ K ∈ 𝒦, Convex ℝ K := by
        rintro _ ⟨⟨u, u'⟩, rfl⟩
        exact (orbit_isClosed_and_convex hF lam₁ lam₂ x u u').2
      have hsInter_eq : ⋂₀ 𝒦 = iteratedBalancedRefinement [lam₁, lam₂] F x := by
        rw [iteratedBalancedRefinement_pair_eq_iInter_orbit hF hFS hlam₁ x]
        ext v; simp [𝒦, g]
      have hne : (⋂₀ 𝒦).Nonempty :=
        hsInter_eq.symm ▸ iteratedBalancedRefinement_pair_nonempty hF hFS hlam₁ hlam₂ x
      have hcomm := sInter_closedThickening_eq_iInter_dimLe_one hFx_mem (hF x) hcl hconv hne
        (ENNReal.ofReal (θ * (lam₂ : ℝ)) * (d : ℝ≥0∞))
      rw [hsInter_eq] at hcomm
      rw [hcomm]
      refine Set.subset_iInter₂ fun K hK ↦ ?_
      rcases hK with ⟨⟨u, u'⟩, rfl⟩
      dsimp only [g]
      by_cases hux_top : edist u x = ⊤
      · rw [orbit_eq_univ_of_edist_eq_top hFS hlam₁ hlam₂_pos_nn hux_top, Set.univ_inter]
        rw [iteratedBalancedRefinement_pair_eq_iInter_orbit hF hFS hlam₁ y]
        refine Subset.trans (Set.iInter_subset_of_subset x (Set.iInter_subset _ x)) ?_
        rw [secondBalancedRefinementOrbit_def, edist_self, mul_zero, closedThickening_zero,
          Set.inter_self, ← hd]
        refine closedThickening_mono Subset.rfl ?_
        rw [← ENNReal.ofReal_coe_nnreal (p := lam₂)]
        gcongr
        nlinarith
      · lift edist u x to ℝ≥0 using hux_top with r₀ hr₀
        let r : ℝ := (lam₁ : ℝ) * (r₀ : ℝ)
        let ε : ℝ := (lam₂ : ℝ) * (d : ℝ)
        have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
        have hε_pos : 0 < ε := by dsimp [ε]; positivity
        have hLr_eq : ((lam₂ : ℝ) / (lam₁ : ℝ)) * r = (lam₂ : ℝ) * (r₀ : ℝ) := by
          dsimp [r]; field_simp [hlam₁_pos.ne']
        have hcoef_eq :
            ENNReal.ofReal (θ * (lam₂ : ℝ)) * (d : ℝ≥0∞) = ENNReal.ofReal (θ * ε) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [ε]; ring
        have hLr_enn : ((lam₂ : ℝ≥0∞) * (r₀ : ℝ≥0∞)) =
            ENNReal.ofReal (((lam₂ : ℝ) / (lam₁ : ℝ)) * r) := by
          rw [hLr_eq, ENNReal.ofReal_mul hlam₂_pos.le, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_coe_nnreal]
        have hr_enn : ((lam₁ : ℝ≥0∞) * (r₀ : ℝ≥0∞)) = ENNReal.ofReal r := by
          rw [ENNReal.ofReal_mul hlam₁_pos.le, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
        have hε_enn : ((lam₂ : ℝ≥0∞) * (d : ℝ≥0∞)) = ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_mul hlam₂_pos.le, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
        let C₁ : Set X := F u
        let C₂ : Set X := closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u)
        let C : Set X := F x
        have hne_C : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty := by
          obtain ⟨au, au', ax, hau, hau', hax, huu', hux, -⟩ :=
            exists_finset_selection_three hFS u u' x
          refine ⟨au, ⟨hau, mem_closedThickening_iff.mpr
            ⟨au', hau', edist_le_mul_of_one_le hlam₁ (edist_comm u u' ▸ huu')⟩⟩, ?_⟩
          rw [← closedThickening_ofReal hr_nonneg, ← hr_enn, hr₀]
          exact mem_closedThickening_iff.mpr ⟨ax, hax, edist_le_mul_of_one_le hlam₁ hux⟩
        have htarget : closedThickening (secondBalancedRefinementOrbit lam₁ lam₂ F x u u' ∩ F x)
            (ENNReal.ofReal (θ * (lam₂ : ℝ)) * (d : ℝ≥0∞)) =
            (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (((lam₂ : ℝ) / (lam₁ : ℝ)) * r)) ∩ C) +
              Metric.closedBall (0 : X) (θ * ε) := by
          rw [hcoef_eq, closedThickening_ofReal (by positivity), secondBalancedRefinementOrbit_def,
            ← hr₀, hLr_enn, closedThickening_ofReal (by positivity), Set.inter_comm C₁ C₂]
        rw [htarget]
        refine Subset.trans ?_ (h3 (hF x).2.2.1 (hF u) ((hF u').2.2.1.closedThickening _)
          hr_nonneg hne_C hε_pos)
        rw [iteratedBalancedRefinement_pair_eq_iInter_orbit hF hFS hlam₁ y]
        refine Set.subset_inter ?_ ?_
        · refine Subset.trans (Set.iInter_subset_of_subset u (Set.iInter_subset _ u')) ?_
          rw [secondBalancedRefinementOrbit_def, ← closedThickening_ofReal (by positivity),
            Set.inter_comm C₁ C₂]
          refine closedThickening_mono Subset.rfl ?_
          have htri : edist u y ≤ (r₀ : ℝ≥0∞) + (d : ℝ≥0∞) := by
            rw [hr₀, hd]; exact edist_triangle u x y
          calc (lam₂ : ℝ≥0∞) * edist u y
              ≤ (lam₂ : ℝ≥0∞) * ((r₀ : ℝ≥0∞) + (d : ℝ≥0∞)) := by gcongr
            _ = (lam₂ : ℝ≥0∞) * (r₀ : ℝ≥0∞) + (lam₂ : ℝ≥0∞) * (d : ℝ≥0∞) := mul_add _ _ _
            _ = ENNReal.ofReal (((lam₂ : ℝ) / (lam₁ : ℝ)) * r) + ENNReal.ofReal ε := by
                rw [hLr_enn, hε_enn]
            _ = ENNReal.ofReal (((lam₂ : ℝ) / (lam₁ : ℝ)) * r + ε) :=
                (ENNReal.ofReal_add (by positivity) hε_pos.le).symm
        · refine Subset.trans (Set.iInter_subset_of_subset x (Set.iInter_subset _ u)) ?_
          rw [secondBalancedRefinementOrbit_def, ← hr₀, ← hd, hr_enn, hε_enn,
            closedThickening_ofReal hr_nonneg, closedThickening_ofReal hε_pos.le]

/-- Universal modulus-of-squareness Hausdorff-Lipschitz estimate for `F^[2]` (Proposition 4.8) in
an arbitrary real normed vector space `X`. -/
theorem hausdorffEDist_iteratedBalancedRefinement_pair_le_modulusOfSquareness {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 3 * lam₁ ≤ lam₂) (x y : M) :
    Metric.hausdorffEDist (iteratedBalancedRefinement [lam₁, lam₂] F x)
        (iteratedBalancedRefinement [lam₁, lam₂] F y) ≤
      ENNReal.ofReal ((1 + 2 * modulusOfSquareness X
        (1 / ((lam₂ : ℝ) / (lam₁ : ℝ)))) * (lam₂ : ℝ)) * edist x y := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast (zero_lt_one.trans_le hlam₁)
  have hL_gt_one : (1 : ℝ) < (lam₂ : ℝ) / (lam₁ : ℝ) := by
    rw [one_lt_div hlam₁_pos]
    have : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
    linarith
  have hξ_nonneg : 0 ≤ modulusOfSquareness X (1 / ((lam₂ : ℝ) / (lam₁ : ℝ))) :=
    modulusOfSquareness_nonneg X ((div_lt_one (by linarith)).mpr hL_gt_one)
  have hθ_ge_one : 1 ≤ 1 + 2 * modulusOfSquareness X (1 / ((lam₂ : ℝ) / (lam₁ : ℝ))) := by
    linarith
  have hsub : ∀ a b : M, iteratedBalancedRefinement [lam₁, lam₂] F b ⊆
      closedThickening (iteratedBalancedRefinement [lam₁, lam₂] F a)
        (ENNReal.ofReal ((1 + 2 * modulusOfSquareness X
          (1 / ((lam₂ : ℝ) / (lam₁ : ℝ)))) * (lam₂ : ℝ)) * edist a b) := fun a b ↦
    iteratedBalancedRefinement_pair_subset_closedThickening_of_threeSet hF hFS hlam₁ hlam₂
      hθ_ge_one (fun hC hC₁ hC₂ _ _ hr hne hε ↦
        inter_three_add_closedBall_subset_dimLe_one_modulusOfSquareness hC hC₁ hC₂ hr hne
          hL_gt_one hε) a b
  exact hausdorffEDist_le_of_closedThickening (edist_comm y x ▸ hsub y x) (hsub x y)

/-- **Banach-space Hausdorff-Lipschitz estimate for `F^[2]`** (Proposition 4.8, Eq. (1.10)):
in an arbitrary real normed vector space `X`,
`hausdorffEDist (F^[2] x) (F^[2] y) ≤ ENNReal.ofReal (λ₂ * (3 * λ₂ + λ₁) / (λ₂ - λ₁)) * edist x y`.
-/
theorem hausdorffEDist_iteratedBalancedRefinement_pair_le_banach {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 3 * lam₁ ≤ lam₂) (x y : M) :
    Metric.hausdorffEDist (iteratedBalancedRefinement [lam₁, lam₂] F x)
        (iteratedBalancedRefinement [lam₁, lam₂] F y) ≤
      ENNReal.ofReal ((lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) /
        ((lam₂ : ℝ) - (lam₁ : ℝ))) * edist x y := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast (zero_lt_one.trans_le hlam₁)
  have hlam₂_ge : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  have hL_gt_one : (1 : ℝ) < (lam₂ : ℝ) / (lam₁ : ℝ) := by rw [one_lt_div hlam₁_pos]; linarith
  have hθ_ge_one : 1 ≤ banachBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) := by
    rw [banachBallInterFactor_def, one_le_div (by linarith)]
    linarith
  have hsub : ∀ a b : M, iteratedBalancedRefinement [lam₁, lam₂] F b ⊆
      closedThickening (iteratedBalancedRefinement [lam₁, lam₂] F a)
        (ENNReal.ofReal (banachBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) *
          (lam₂ : ℝ)) * edist a b) := fun a b ↦
    iteratedBalancedRefinement_pair_subset_closedThickening_of_threeSet hF hFS hlam₁ hlam₂
      hθ_ge_one (fun hC hC₁ hC₂ _ _ hr hne hε ↦
        inter_three_add_closedBall_subset_dimLe_one_banach hC hC₁ hC₂ hr hne
          hL_gt_one hε) a b
  have hconst : banachBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) * (lam₂ : ℝ) =
      (lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) / ((lam₂ : ℝ) - (lam₁ : ℝ)) := by
    rw [banachBallInterFactor_def]
    have hdiff_ne : (lam₂ : ℝ) - (lam₁ : ℝ) ≠ 0 := by linarith
    have hLsub_ne : (lam₂ : ℝ) / (lam₁ : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hlam₁_pos.ne', hdiff_ne, hLsub_ne]
  rw [← hconst]
  exact hausdorffEDist_le_of_closedThickening (edist_comm y x ▸ hsub y x) (hsub x y)

/-- **Banach-space one-dimensional core theorem** (Theorem 1.10, Eq. (1.10)): in an
arbitrary real normed vector space `X`, if `F : M → compactConvexDimLe 1 X` admits `1`-Lipschitz
selections on all subsets of cardinality at most `4`, `1 ≤ λ₁`, `3 * λ₁ ≤ λ₂`, and
`λ₂ * (3 * λ₂ + λ₁) / (λ₂ - λ₁) ≤ γ`, then `iteratedBalancedRefinement [λ₁, λ₂] F` is a `γ`-core
of `F`. -/
theorem isGammaCore_iteratedBalancedRefinement_one_banach {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ γ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 3 * lam₁ ≤ lam₂)
    (hγ : (lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) / ((lam₂ : ℝ) - (lam₁ : ℝ)) ≤ (γ : ℝ)) :
    IsGammaCore 1 γ F (iteratedBalancedRefinement [lam₁, lam₂] F) := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast (zero_lt_one.trans_le hlam₁)
  have hlam₂_ge : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  have hγ_pos : (0 : ℝ≥0) < γ := by
    have hpos_real : (0 : ℝ) < (lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) /
        ((lam₂ : ℝ) - (lam₁ : ℝ)) := by
      exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    exact_mod_cast hpos_real.trans_le hγ
  refine ⟨hγ_pos,
    fun x ↦ iteratedBalancedRefinement_mem_compactConvexDimLe [lam₁, lam₂] hF
      (iteratedBalancedRefinement_pair_nonempty hF hFS hlam₁ hlam₂ x),
    fun x ↦ iteratedBalancedRefinement_subset [lam₁, lam₂] F x, fun x y ↦ ?_⟩
  refine (hausdorffEDist_iteratedBalancedRefinement_pair_le_banach hF hFS hlam₁ hlam₂ x y).trans ?_
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hγ

/-- Concrete Banach-space `(1, 3, 15)` core specialization (Theorem 1.10): in an arbitrary real
normed vector space `X`, `iteratedBalancedRefinement [1, 3] F` is a `15`-core of `F`. -/
theorem isGammaCore_iteratedBalancedRefinement_one_three_fifteen {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1) :
    IsGammaCore 1 15 F (iteratedBalancedRefinement [1, 3] F) :=
  isGammaCore_iteratedBalancedRefinement_one_banach hF hFS le_rfl (by norm_num) (by norm_num)

/-- Concrete Banach-space stabilization property at `{1, 3, 15}` (Theorem 1.10,
Eq. (1.14)): in an arbitrary real normed vector space `X`,
`iteratedBalancedRefinement [1, 3, 15] F = iteratedBalancedRefinement [1, 3] F`. -/
theorem iteratedBalancedRefinement_one_three_fifteen_eq {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1) :
    iteratedBalancedRefinement [1, 3, 15] F = iteratedBalancedRefinement [1, 3] F := by
  have hcore := isGammaCore_iteratedBalancedRefinement_one_three_fifteen hF hFS
  have hstab := (isGammaCore_iteratedBalancedRefinement_iff (by norm_num : (0 : ℝ≥0) < 15) hF).mp
    hcore
  funext x
  exact hstab.2 x

/-- **Resolution of `BalancedRefinementCoreConjectureFor M X 1`** (Theorem 1.10,
Conjecture 1.8) for every extended pseudometric space `M` and every real normed vector space `X`
with `1 < Module.rank ℝ X` (finite- or infinite-dimensional). -/
theorem balancedRefinementCoreConjectureFor_one_of_one_lt_rank
    (hrank : (1 : Cardinal) < Module.rank ℝ X) :
    BalancedRefinementCoreConjectureFor M X 1 := by
  refine ⟨15, [1, 3], by norm_num, ?_, ?_, fun F hF hFS ↦ ?_⟩
  · simp [finitenessExponent_one_of_one_lt_rank hrank]
  · intro μ hμ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
    rcases hμ with rfl | rfl <;> norm_num
  · rw [finitenessNumber_one_of_one_lt_rank hrank] at hFS
    exact isGammaCore_iteratedBalancedRefinement_one_three_fifteen hF hFS

/-- **Resolution of `BalancedRefinementStabilizationConjectureFor M X 1`** (Theorem 1.10,
Conjecture 1.12) for every extended pseudometric space `M` and every real normed vector space `X`
with `1 < Module.rank ℝ X` (finite- or infinite-dimensional). -/
theorem balancedRefinementStabilizationConjectureFor_one_of_one_lt_rank
    (hrank : (1 : Cardinal) < Module.rank ℝ X) :
    BalancedRefinementStabilizationConjectureFor M X 1 :=
  (balancedRefinementCoreConjectureFor_one_of_one_lt_rank hrank).stabilization

/-- **One-dimensional Banach Finiteness Principle** (Theorem 1.10): for every extended
pseudometric space `M` and every real normed vector space `X` with `1 < Module.rank ℝ X`, every
`F : M → compactConvexDimLe 1 X` admitting `1`-Lipschitz selections on all subsets of cardinality
at most `4` admits a global `15`-Lipschitz selection. -/
theorem hasFinitenessPrinciple_one_banach_of_one_lt_rank
    (hrank : (1 : Cardinal) < Module.rank ℝ X) :
    HasFinitenessPrinciple M X 1 15 := by
  refine ⟨by norm_num, fun F hF hFS ↦ ?_⟩
  rw [finitenessNumber_one_of_one_lt_rank hrank] at hFS
  exact Metric.exists_lipschitzSelection_of_isGammaCore_one
    (isGammaCore_iteratedBalancedRefinement_one_three_fifteen hF hFS)

end SecondBalancedRefinementOneDim

section SecondBalancedRefinementOneDimHilbert

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Euclidean/Hilbert Hausdorff-Lipschitz estimate for `F^[2]`** (Proposition 4.8,
Eq. (1.11)): in an arbitrary real inner product space `X`,
`hausdorffEDist (F^[2] x) (F^[2] y) ≤
  ENNReal.ofReal (λ₂ + 2 * λ₂ ^ 2 / √(λ₂ ^ 2 - λ₁ ^ 2)) * edist x y`. -/
theorem hausdorffEDist_iteratedBalancedRefinement_pair_le_hilbert {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 3 * lam₁ ≤ lam₂) (x y : M) :
    Metric.hausdorffEDist (iteratedBalancedRefinement [lam₁, lam₂] F x)
        (iteratedBalancedRefinement [lam₁, lam₂] F y) ≤
      ENNReal.ofReal ((lam₂ : ℝ) +
        2 * (lam₂ : ℝ) ^ 2 / Real.sqrt ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2)) * edist x y := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast (zero_lt_one.trans_le hlam₁)
  have hlam₂_ge : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  have hL_gt_one : (1 : ℝ) < (lam₂ : ℝ) / (lam₁ : ℝ) := by rw [one_lt_div hlam₁_pos]; linarith
  have hθ_ge_one : 1 ≤ hilbertBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) := by
    rw [hilbertBallInterFactor_def]
    have hpos : 0 < 2 * ((lam₂ : ℝ) / (lam₁ : ℝ)) /
        Real.sqrt (((lam₂ : ℝ) / (lam₁ : ℝ)) ^ 2 - 1) :=
      div_pos (by positivity) (Real.sqrt_pos.mpr (by nlinarith))
    linarith
  have hsub : ∀ a b : M, iteratedBalancedRefinement [lam₁, lam₂] F b ⊆
      closedThickening (iteratedBalancedRefinement [lam₁, lam₂] F a)
        (ENNReal.ofReal (hilbertBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) *
          (lam₂ : ℝ)) * edist a b) := fun a b ↦
    iteratedBalancedRefinement_pair_subset_closedThickening_of_threeSet hF hFS hlam₁ hlam₂
      hθ_ge_one (fun hC hC₁ hC₂ _ _ hr hne hε ↦
        inter_three_add_closedBall_subset_dimLe_one_hilbert hC hC₁ hC₂ hr hne
          hL_gt_one hε) a b
  have hconst : hilbertBallInterFactor ((lam₂ : ℝ) / (lam₁ : ℝ)) * (lam₂ : ℝ) =
      (lam₂ : ℝ) + 2 * (lam₂ : ℝ) ^ 2 / Real.sqrt ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2) := by
    rw [hilbertBallInterFactor_def]
    have hdiff_pos : 0 < (lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2 := by nlinarith
    have hdiv_eq : ((lam₂ : ℝ) / (lam₁ : ℝ)) ^ 2 - 1 =
        ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2) / (lam₁ : ℝ) ^ 2 := by
      field_simp [hlam₁_pos.ne']
    rw [hdiv_eq, Real.sqrt_div hdiff_pos.le, Real.sqrt_sq hlam₁_pos.le]
    have hsqrt_ne : Real.sqrt ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hdiff_pos).ne'
    field_simp [hlam₁_pos.ne', hsqrt_ne]
  rw [← hconst]
  exact hausdorffEDist_le_of_closedThickening (edist_comm y x ▸ hsub y x) (hsub x y)

/-- **Euclidean/Hilbert one-dimensional core theorem** (Theorem 1.10, Eq. (1.11)): in an
arbitrary real inner product space `X`, if `F : M → compactConvexDimLe 1 X` admits `1`-Lipschitz
selections on all subsets of cardinality at most `4`, `1 ≤ λ₁`, `3 * λ₁ ≤ λ₂`, and
`λ₂ + 2 * λ₂ ^ 2 / √(λ₂ ^ 2 - λ₁ ^ 2) ≤ γ`, then `iteratedBalancedRefinement [λ₁, λ₂] F` is a
`γ`-core of `F`. -/
theorem isGammaCore_iteratedBalancedRefinement_one_hilbert {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ γ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 3 * lam₁ ≤ lam₂)
    (hγ : (lam₂ : ℝ) + 2 * (lam₂ : ℝ) ^ 2 / Real.sqrt ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2) ≤
      (γ : ℝ)) :
    IsGammaCore 1 γ F (iteratedBalancedRefinement [lam₁, lam₂] F) := by
  have hlam₁_pos : (0 : ℝ) < lam₁ := by exact_mod_cast (zero_lt_one.trans_le hlam₁)
  have hlam₂_ge : (3 : ℝ) * (lam₁ : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast hlam₂
  have hγ_pos : (0 : ℝ≥0) < γ := by
    have hpos_real : (0 : ℝ) < (lam₂ : ℝ) +
        2 * (lam₂ : ℝ) ^ 2 / Real.sqrt ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2) := by
      have hdiff_pos : 0 < (lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2 := by nlinarith
      have hdiv_pos : 0 < 2 * (lam₂ : ℝ) ^ 2 / Real.sqrt ((lam₂ : ℝ) ^ 2 - (lam₁ : ℝ) ^ 2) :=
        div_pos (by nlinarith) (Real.sqrt_pos.mpr hdiff_pos)
      linarith
    exact_mod_cast hpos_real.trans_le hγ
  refine ⟨hγ_pos,
    fun x ↦ iteratedBalancedRefinement_mem_compactConvexDimLe [lam₁, lam₂] hF
      (iteratedBalancedRefinement_pair_nonempty hF hFS hlam₁ hlam₂ x),
    fun x ↦ iteratedBalancedRefinement_subset [lam₁, lam₂] F x, fun x y ↦ ?_⟩
  refine (hausdorffEDist_iteratedBalancedRefinement_pair_le_hilbert hF hFS hlam₁ hlam₂ x y).trans ?_
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hγ

/-- Concrete Euclidean/Hilbert `(1, 3, 10)` core specialization (Theorem 1.10, Eq. (1.11)):
in an arbitrary real inner product space `X`, `iteratedBalancedRefinement [1, 3] F` is a `10`-core
of `F`. -/
theorem isGammaCore_iteratedBalancedRefinement_one_three_ten {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1) :
    IsGammaCore 1 10 F (iteratedBalancedRefinement [1, 3] F) := by
  refine isGammaCore_iteratedBalancedRefinement_one_hilbert hF hFS le_rfl (by norm_num) ?_
  norm_num
  have hsqrt8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt8_sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hdiv : (18 : ℝ) / Real.sqrt 8 ≤ 7 := by
    rw [div_le_iff₀ hsqrt8_pos]
    nlinarith
  linarith

/-- Concrete Euclidean/Hilbert stabilization property at `{1, 3, 10}` (Theorem 1.10,
Eq. (1.11), Eq. (1.14)): in an arbitrary real inner product space `X`,
`iteratedBalancedRefinement [1, 3, 10] F = iteratedBalancedRefinement [1, 3] F`. -/
theorem iteratedBalancedRefinement_one_three_ten_eq {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1) :
    iteratedBalancedRefinement [1, 3, 10] F = iteratedBalancedRefinement [1, 3] F := by
  have hcore := isGammaCore_iteratedBalancedRefinement_one_three_ten hF hFS
  have hstab := (isGammaCore_iteratedBalancedRefinement_iff (by norm_num : (0 : ℝ≥0) < 10) hF).mp
    hcore
  funext x
  exact hstab.2 x

/-- **One-dimensional Euclidean/Hilbert Finiteness Principle** (Theorem 1.10, Eq. (1.11)):
for every extended pseudometric space `M` and every real inner product space `X` with
`1 < Module.rank ℝ X`, every `F : M → compactConvexDimLe 1 X` admitting `1`-Lipschitz selections
on all subsets of cardinality at most `4` admits a global `10`-Lipschitz selection. -/
theorem hasFinitenessPrinciple_one_hilbert_of_one_lt_rank
    (hrank : (1 : Cardinal) < Module.rank ℝ X) :
    HasFinitenessPrinciple M X 1 10 := by
  refine ⟨by norm_num, fun F hF hFS ↦ ?_⟩
  rw [finitenessNumber_one_of_one_lt_rank hrank] at hFS
  exact Metric.exists_lipschitzSelection_of_isGammaCore_one
    (isGammaCore_iteratedBalancedRefinement_one_three_ten hF hFS)

end SecondBalancedRefinementOneDimHilbert

end

end Papers.arxiv_2102_07609
