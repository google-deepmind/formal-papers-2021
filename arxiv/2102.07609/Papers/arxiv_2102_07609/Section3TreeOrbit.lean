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

public import PaperLib.Analysis.LipschitzSelection.Conjectures
public import PaperLib.Analysis.LipschitzSelection.Extension
public import Papers.arxiv_2102_07609.Section2Helly

/-!
# Two-Dimensional Tree-Orbit Representation and Second Refinement (`arXiv:2102.07609v2`,
  Section 3.1)

Complete formalization (under standard Lean axioms) of Parts 1–2 of Section 3 (*The main theorem
for two dimensional Banach spaces*) of Pavel Shvartsman, *On the Core of a Low Dimensional
Set-Valued Mapping*, `arXiv:2102.07609v2`
(`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`, lines `2539–3415`).

## Main declarations

- **Two-dimensional commutation & zero-radius three-set lemma**:
  `Papers.arxiv_2102_07609.sInter_add_closedBall_eq_iInter_finrank_le_two`,
  `Papers.arxiv_2102_07609.sInter_closedThickening_eq_iInter_finrank_le_two`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_zero`.
- **Extension, first refinement, and tree-orbit representation**:
  `Papers.arxiv_2102_07609.exists_lipschitzWith_extension_of_finset_four`,
  `Papers.arxiv_2102_07609.balancedRefinement_mem_compactConvexDimLe_two`,
  `Papers.arxiv_2102_07609.balancedRefinement_closedThickening_eq_iInter_two`,
  `Papers.arxiv_2102_07609.twoDimTreeOrbit`,
  `Papers.arxiv_2102_07609.twoDimTreeOrbit_def`,
  `Papers.arxiv_2102_07609.twoDimTreeOrbit_self_left`,
  `Papers.arxiv_2102_07609.twoDimTreeOrbit_self`,
  `Papers.arxiv_2102_07609.mem_twoDimTreeOrbit_iff`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit`.
- **Nonemptiness and thickened `F^[2]` intersection representation**:
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_nonempty_two`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_closedThickening_eq_iInter_two`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_add_closedBall_eq_iInter_two`.

## Source correspondence

- Claim 3.3:
  `Papers.arxiv_2102_07609.exists_lipschitzWith_extension_of_finset_four`.
- Lemma 3.4, Eq. (3.5):
  `Papers.arxiv_2102_07609.sInter_add_closedBall_eq_iInter_finrank_le_two`,
  `Papers.arxiv_2102_07609.sInter_closedThickening_eq_iInter_finrank_le_two`.
- Lemma 3.5:
  `Papers.arxiv_2102_07609.balancedRefinement_mem_compactConvexDimLe_two`,
  `Papers.arxiv_2102_07609.balancedRefinement_closedThickening_eq_iInter_two`.
- Lemma 3.6, Eq. (3.8), Eq. (3.9):
  `Papers.arxiv_2102_07609.twoDimTreeOrbit`,
  `Papers.arxiv_2102_07609.mem_twoDimTreeOrbit_iff`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit`.
- Proposition 3.8:
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_nonempty_two`.
- Lemma 3.9, Eq. (3.27):
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_closedThickening_eq_iInter_two`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_pair_add_closedBall_eq_iInter_two`.
-/

namespace Papers.arxiv_2102_07609

public section

open Set Convex Metric
open scoped NNReal ENNReal Pointwise

/-! ### 1. Intersection-ball commutation and zero-radius three-set lemma (Lemma 3.4) -/

section TwoDimCommutation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private lemma exists_pair_of_card_le_two {α : Type*} {S : Set α} {s : Finset α}
    (hsub : (s : Set α) ⊆ S) (hcard : s.card ≤ 2) {a₀ : α} (ha₀ : a₀ ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, ∀ x ∈ s, x = a ∨ x = b := by
  classical
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
  · exact ⟨a₀, ha₀, a₀, ha₀, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · let t : Finset α := s.erase a
    have ht_card : t.card ≤ 1 := by dsimp [t]; rw [Finset.card_erase_of_mem ha]; omega
    rcases Finset.eq_empty_or_nonempty t with hte | ⟨b, hb⟩
    · refine ⟨a, hsub ha, a, hsub ha, fun x hx ↦ Or.inl ?_⟩
      by_contra hxa
      exact absurd (hte ▸ Finset.mem_erase.mpr ⟨hxa, hx⟩) (Finset.notMem_empty x)
    · refine ⟨a, hsub ha, b, hsub (Finset.mem_of_mem_erase hb), fun x hx ↦ ?_⟩
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr (Finset.card_le_one.mp ht_card x (Finset.mem_erase.mpr ⟨hxa, hx⟩) b hb)

private lemma helly_four_of_omit (hdim : Module.finrank ℝ X ≤ 2) {A : Fin 4 → Set X}
    (hconv : ∀ i, Convex ℝ (A i))
    (homit : ∀ k : Fin 4, ∃ y : X, ∀ i : Fin 4, i ≠ k → y ∈ A i) :
    ∃ y : X, y ∈ A 0 ∧ y ∈ A 1 ∧ y ∈ A 2 ∧ y ∈ A 3 := by
  have hne : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), A i).Nonempty := by
    refine helly_theorem_fin_two hdim (fun i _ ↦ hconv i) fun I _ hI_card ↦ ?_
    have hex : ∃ k : Fin 4, k ∉ I := by
      by_contra hall; push Not at hall
      rw [Finset.eq_univ_iff_forall.mpr hall] at hI_card; norm_num at hI_card
    obtain ⟨k, hk⟩ := hex; obtain ⟨y, hy⟩ := homit k
    exact ⟨y, Set.mem_biInter fun i hi ↦ hy i (fun hik ↦ hk (hik ▸ hi))⟩
  obtain ⟨y, hy⟩ := hne
  exact ⟨y, Set.mem_iInter₂.mp hy 0 (Finset.mem_univ _),
    Set.mem_iInter₂.mp hy 1 (Finset.mem_univ _), Set.mem_iInter₂.mp hy 2 (Finset.mem_univ _),
    Set.mem_iInter₂.mp hy 3 (Finset.mem_univ _)⟩

/-- **Two-dimensional intersection-ball commutation** (Lemma 3.4, Eq. (3.5)): in a real
normed vector space `X` of dimension at most `2`, for any family `𝒦` of closed convex subsets with
nonempty intersection and any `0 ≤ τ`,
`(⋂₀ 𝒦) + B(0, τ) = ⋂ K ∈ 𝒦, ⋂ K' ∈ 𝒦, ((K ∩ K') + B(0, τ))`. -/
theorem sInter_add_closedBall_eq_iInter_finrank_le_two (hdim : Module.finrank ℝ X ≤ 2)
    {𝒦 : Set (Set X)} (h_closed : ∀ K ∈ 𝒦, IsClosed K) (h_convex : ∀ K ∈ 𝒦, Convex ℝ K)
    (hne : (⋂₀ 𝒦).Nonempty) {τ : ℝ} (hτ : 0 ≤ τ) :
    (⋂₀ 𝒦) + Metric.closedBall (0 : X) τ =
      ⋂ K ∈ 𝒦, ⋂ K' ∈ 𝒦, ((K ∩ K') + Metric.closedBall (0 : X) τ) := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨y, hy, u, hu, rfl⟩ := Set.mem_add.mp hx
    exact Set.mem_iInter₂.mpr fun K hK ↦ Set.mem_iInter₂.mpr fun K' hK' ↦
      Set.mem_add.mpr
        ⟨y, ⟨Set.mem_sInter.mp hy K hK, Set.mem_sInter.mp hy K' hK'⟩, u, hu, rfl⟩
  · let B : Set X := Metric.closedBall x τ
    let S : Set (Set X) := insert B 𝒦
    have hinter : ∀ G : Finset (Set X), (G : Set (Set X)) ⊆ S → G.card ≤ 3 →
        (⋂₀ (G : Set (Set X))).Nonempty := fun G hG_sub hG_card ↦ by
      by_cases hB : B ∈ G
      · let G' : Finset (Set X) := G.erase B
        have hG'_sub : (G' : Set (Set X)) ⊆ 𝒦 := fun K hK ↦ by
          have hmem : K ∈ G ∧ K ≠ B := by simpa [G'] using hK
          exact (hG_sub hmem.1).resolve_left hmem.2
        have hG'_card : G'.card ≤ 2 := by dsimp [G']; rw [Finset.card_erase_of_mem hB]; omega
        rcases Finset.eq_empty_or_nonempty G' with hG'e | ⟨K₀, hK₀⟩
        · refine ⟨x, Set.mem_sInter.mpr fun K hK ↦ ?_⟩
          by_cases hKB : K = B
          · subst hKB; exact Metric.mem_closedBall_self hτ
          · exact absurd (hG'e ▸ Finset.mem_erase.mpr ⟨hKB, hK⟩) (Finset.notMem_empty K)
        · obtain ⟨K₁, hK₁, K₂, hK₂, hcover⟩ :=
            exists_pair_of_card_le_two hG'_sub hG'_card (hG'_sub hK₀)
          obtain ⟨y, ⟨hy₁, hy₂⟩, u, hu, hxy⟩ :=
            Set.mem_add.mp (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hx K₁ hK₁) K₂ hK₂)
          have hyB : y ∈ B := by
            rw [Metric.mem_closedBall, dist_eq_norm, ← hxy, show y - (y + u) = -u by abel, norm_neg]
            simpa using Metric.mem_closedBall.mp hu
          refine ⟨y, Set.mem_sInter.mpr fun K hK ↦ ?_⟩
          by_cases hKB : K = B
          · subst hKB; exact hyB
          · rcases hcover K (Finset.mem_erase.mpr ⟨hKB, hK⟩) with rfl | rfl <;> assumption
      · obtain ⟨y, hy⟩ := hne
        exact ⟨y, Set.mem_sInter.mpr fun K hK ↦
          Set.mem_sInter.mp hy K ((hG_sub hK).resolve_left fun hKB ↦ hB (hKB ▸ hK))⟩
    obtain ⟨y, hy⟩ := helly_theorem_two (𝒦 := S) hdim
      (by rintro K (rfl | hK) <;> [exact Metric.isClosed_closedBall; exact h_closed K hK])
      (by rintro K (rfl | hK) <;> [exact convex_closedBall x τ; exact h_convex K hK])
      (Or.inr ⟨B, Set.mem_insert B 𝒦, Metric.isBounded_closedBall⟩) hinter
    refine Set.mem_add.mpr ⟨y, Set.mem_sInter.mpr fun K hK ↦
      Set.mem_sInter.mp hy K (Set.mem_insert_of_mem B hK), x - y, ?_, add_sub_cancel y x⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact Metric.mem_closedBall.mp (Set.mem_sInter.mp hy B (Set.mem_insert B 𝒦))

/-- Extended-radius (`r : ℝ≥0∞`) version of `sInter_add_closedBall_eq_iInter_finrank_le_two`
(Lemma 3.4, Eq. (3.5)), covering both finite radii and `r = ⊤`. -/
theorem sInter_closedThickening_eq_iInter_finrank_le_two (hdim : Module.finrank ℝ X ≤ 2)
    {𝒦 : Set (Set X)} (h_closed : ∀ K ∈ 𝒦, IsClosed K) (h_convex : ∀ K ∈ 𝒦, Convex ℝ K)
    (hne : (⋂₀ 𝒦).Nonempty) (r : ℝ≥0∞) :
    Metric.closedThickening (⋂₀ 𝒦) r =
      ⋂ K ∈ 𝒦, ⋂ K' ∈ 𝒦, Metric.closedThickening (K ∩ K') r := by
  rcases eq_or_ne r ⊤ with rfl | hr
  · rw [Metric.closedThickening_top_of_nonempty hne]
    refine (Set.eq_univ_of_forall fun _ ↦
      Set.mem_iInter₂.mpr fun K hK ↦ Set.mem_iInter₂.mpr fun K' hK' ↦ ?_).symm
    obtain ⟨y, hy⟩ := hne
    rw [Metric.closedThickening_top_of_nonempty (A := K ∩ K')
      ⟨y, Set.mem_sInter.mp hy K hK, Set.mem_sInter.mp hy K' hK'⟩]; trivial
  · lift r to ℝ≥0 using hr
    simp only [Metric.closedThickening_coe]
    exact sInter_add_closedBall_eq_iInter_finrank_le_two hdim h_closed h_convex hne
      (NNReal.coe_nonneg r)

/-- Zero-radius (`r = 0`) companion to the two-dimensional three-set neighborhood inclusion
(Proposition 2.6): if `C, C₁, C₂` are convex sets in a real normed space of dimension at most `2`
with `(C₁ ∩ C₂ ∩ C).Nonempty`, `0 ≤ ε`, and `1 ≤ θ`, then
`((C₁ ∩ C₂) + B(0, ε)) ∩ ((C₁ ∩ C) + B(0, ε)) ∩ ((C₂ ∩ C) + B(0, ε)) ⊆
  (C₁ ∩ C₂ ∩ C) + B(0, θ * ε)`. -/
theorem inter_three_add_closedBall_subset_zero (hdim : Module.finrank ℝ X ≤ 2)
    {C C₁ C₂ : Set X} (hC : Convex ℝ C) (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : 1 ≤ θ) (hne : (C₁ ∩ C₂ ∩ C).Nonempty) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) ε) ∩
        ((C₁ ∩ C) + Metric.closedBall (0 : X) ε) ∩
        ((C₂ ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (C₁ ∩ C₂ ∩ C) + Metric.closedBall (0 : X) (θ * ε) := by
  rintro a ⟨⟨ha₁₂, ha₁⟩, ha₂⟩
  have hmem : ∀ {A : Set X}, a ∈ A + Metric.closedBall (0 : X) ε →
      ∃ x ∈ A, x ∈ Metric.closedBall a ε := fun hA ↦ by
    obtain ⟨x, hxA, u, hu, hxu⟩ := Set.mem_add.mp hA
    refine ⟨x, hxA, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← hxu, show x - (x + u) = -u by abel, norm_neg]
    simpa using Metric.mem_closedBall.mp hu
  obtain ⟨x, hx₁, hx₂, hxC, hxB⟩ := helly_four_of_omit hdim
    (A := ![C₁, C₂, C, Metric.closedBall a ε])
    (fun i ↦ by fin_cases i <;> [exact hC₁; exact hC₂; exact hC; exact convex_closedBall a ε])
    fun k ↦ by
      fin_cases k
      · obtain ⟨x₀, ⟨h2, hC'⟩, hB⟩ := hmem ha₂
        exact ⟨x₀, fun i hi ↦ by
          fin_cases i <;> [exact absurd rfl hi; exact h2; exact hC'; exact hB]⟩
      · obtain ⟨x₀, ⟨h1, hC'⟩, hB⟩ := hmem ha₁
        exact ⟨x₀, fun i hi ↦ by
          fin_cases i <;> [exact h1; exact absurd rfl hi; exact hC'; exact hB]⟩
      · obtain ⟨x₀, ⟨h1, h2⟩, hB⟩ := hmem ha₁₂
        exact ⟨x₀, fun i hi ↦ by
          fin_cases i <;> [exact h1; exact h2; exact absurd rfl hi; exact hB]⟩
      · obtain ⟨x₀, ⟨h1, h2⟩, hC'⟩ := hne
        exact ⟨x₀, fun i hi ↦ by
          fin_cases i <;> [exact h1; exact h2; exact hC'; exact absurd rfl hi]⟩
  refine Set.mem_add.mpr ⟨x, ⟨⟨hx₁, hx₂⟩, hxC⟩, a - x, ?_, add_sub_cancel x a⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
  exact (Metric.mem_closedBall.mp hxB).trans (by nlinarith)

end TwoDimCommutation

/-! ### 2. Four-point extension, first refinement, and tree-orbit representation -/

section ExtensionAndFirstRefinement

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

private lemma exists_global_lipschitzWith_of_finset_four {F : M → Set X}
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) {S : Finset M} (hcard : S.card ≤ 4) :
    ∃ g : M → X, LipschitzWith lam₁ g ∧ ∀ x ∈ S, g x ∈ F x := by
  obtain ⟨f, hfF, hflip⟩ := hFS S hcard
  have hflip' : LipschitzWith 1 (fun x : (S : Set M) ↦ f ⟨x.1, x.2⟩) := fun x y ↦
    hflip ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  obtain ⟨g, hg_ext, hg_lip⟩ :=
    exists_lipschitzWith_extension_of_lipschitzExtConst_le hlam₁ hext hflip'
  refine ⟨g, by simpa only [mul_one] using hg_lip, fun x hx ↦ ?_⟩
  have hgx : g x = f ⟨x, hx⟩ := hg_ext ⟨x, hx⟩
  rw [hgx]
  exact hfF ⟨x, hx⟩

private lemma exists_global_lipschitzWith_four {F : M → Set X}
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (x₁ x₂ x₃ x₄ : M) :
    ∃ g : M → X, LipschitzWith lam₁ g ∧
      g x₁ ∈ F x₁ ∧ g x₂ ∈ F x₂ ∧ g x₃ ∈ F x₃ ∧ g x₄ ∈ F x₄ := by
  classical
  let S : Finset M := {x₁, x₂, x₃, x₄}
  have hcard : S.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ Finset.card_le_two
  obtain ⟨g, hg_lip, hgF⟩ := exists_global_lipschitzWith_of_finset_four hFS hlam₁ hext hcard
  exact ⟨g, hg_lip, hgF x₁ (by simp [S]), hgF x₂ (by simp [S]), hgF x₃ (by simp [S]),
    hgF x₄ (by simp [S])⟩

/-- **Finite-subset Lipschitz extension of `4`-point selections** (Claim 3.3): if `X` is
finite-dimensional, `0 < λ₁`, `lipschitzExtConst M X ≤ λ₁`, and `F` admits `1`-Lipschitz
selections on all subsets of cardinality at most `4`, then for any finite `S ⊆ S'` with
`S.card ≤ 4`, there exists a `λ₁`-Lipschitz map `f : S' → X` with `f x ∈ F x` on `S`. -/
theorem exists_lipschitzWith_extension_of_finset_four {F : M → Set X}
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) {S S' : Finset M} (hsub : S ⊆ S')
    (hcard : S.card ≤ 4) :
    ∃ f : S' → X, LipschitzWith lam₁ f ∧ ∀ x : S, f ⟨x.1, hsub x.2⟩ ∈ F x.1 := by
  obtain ⟨g, hg_lip, hgF⟩ := exists_global_lipschitzWith_of_finset_four hFS hlam₁ hext hcard
  exact ⟨fun x ↦ g x.1, fun x y ↦ hg_lip x.1 y.1, fun x ↦ hgF x.1 x.2⟩

/-- **First balanced refinement membership in `compactConvexDimLe 2 X`** (Lemma 3.5, part 1):
in a real normed vector space `X` of dimension at most `2`, if `F : M → compactConvexDimLe 2 X`
satisfies the `(4, 1)`-finite selection condition, `0 < λ₁`, and `lipschitzExtConst M X ≤ λ₁`,
then `balancedRefinement λ₁ F x ∈ compactConvexDimLe 2 X` for every `x : M`. -/
theorem balancedRefinement_mem_compactConvexDimLe_two (hdim : Module.finrank ℝ X ≤ 2)
    {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (x : M) :
    balancedRefinement lam₁ F x ∈ compactConvexDimLe 2 X := by
  refine balancedRefinement_mem_compactConvexDimLe lam₁ hF ?_
  let g : M → Set X := fun z ↦ closedThickening (F z) ((lam₁ : ℝ≥0∞) * edist x z)
  have hne : (⋂₀ Set.range g).Nonempty := helly_theorem_two hdim
    (by rintro _ ⟨z, rfl⟩; exact (hF z).2.1.isClosed_closedThickening _)
    (by rintro _ ⟨z, rfl⟩; exact (hF z).2.2.1.closedThickening _)
    (Or.inr ⟨F x, ⟨x, by simp [g]⟩, (hF x).2.1.isBounded⟩) fun G hG_sub hG_card ↦ by
      classical
      choose idx hidx using fun K : G ↦ hG_sub K.2
      have hS_card : (Finset.univ.image idx).card ≤ 4 :=
        (Finset.card_image_le.trans (by simpa using hG_card)).trans (by omega)
      obtain ⟨φ, hφ_lip, hφF⟩ := exists_global_lipschitzWith_of_finset_four hFS hlam₁ hext hS_card
      refine ⟨φ x, Set.mem_sInter.mpr fun K hK ↦ ?_⟩
      change φ x ∈ (⟨K, hK⟩ : G).1; rw [← hidx ⟨K, hK⟩]
      exact mem_closedThickening_iff.mpr
        ⟨φ (idx ⟨K, hK⟩), hφF _ (Finset.mem_image.mpr ⟨⟨K, hK⟩, Finset.mem_univ _, rfl⟩),
          hφ_lip x (idx ⟨K, hK⟩)⟩
  simpa [balancedRefinement_def, g, Set.sInter_range] using hne

/-- **Intersection representation of thickened first balanced refinements** (Lemma 3.5,
part 2): for any `z : M` and any extended radius `r : ℝ≥0∞` (in particular
`r = (λ₂ : ℝ≥0∞) * edist x z`),
`closedThickening (balancedRefinement λ₁ F z) r =
  ⋂ y' : M, ⋂ y'' : M,
    closedThickening (closedThickening (F y') (λ₁ * edist z y') ∩
      closedThickening (F y'') (λ₁ * edist z y'')) r`. -/
theorem balancedRefinement_closedThickening_eq_iInter_two (hdim : Module.finrank ℝ X ≤ 2)
    {F : M → Set X} (hF : ∀ u, F u ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (z : M) (r : ℝ≥0∞) :
    closedThickening (balancedRefinement lam₁ F z) r =
      ⋂ y' : M, ⋂ y'' : M,
        closedThickening
          (closedThickening (F y') ((lam₁ : ℝ≥0∞) * edist z y') ∩
            closedThickening (F y'') ((lam₁ : ℝ≥0∞) * edist z y'')) r := by
  let g : M → Set X := fun y ↦ closedThickening (F y) ((lam₁ : ℝ≥0∞) * edist z y)
  have hne : (⋂₀ Set.range g).Nonempty := by
    simpa [g, Set.sInter_range, balancedRefinement_def] using
      (balancedRefinement_mem_compactConvexDimLe_two hdim hF hFS hlam₁ hext z).1
  simpa [g, Set.sInter_range, balancedRefinement_def] using
    sInter_closedThickening_eq_iInter_finrank_le_two hdim
      (by rintro _ ⟨y, rfl⟩; exact (hF y).2.1.isClosed_closedThickening _)
      (by rintro _ ⟨y, rfl⟩; exact (hF y).2.2.1.closedThickening _) hne r

end ExtensionAndFirstRefinement

section TreeOrbit

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]

/-- The two-dimensional tree-orbit set
`T_x(u, u', u'') = ((F u' + closedEBall 0 (λ₁ * edist u' u)) ∩
  (F u'' + closedEBall 0 (λ₁ * edist u'' u))) + closedEBall 0 (λ₂ * edist u x)`
appearing in the intersection representation of `F^[2]` (Eq. (3.8), Eq. (3.9)). -/
@[expose] noncomputable def twoDimTreeOrbit (lam₁ lam₂ : ℝ≥0) (F : M → Set X)
    (x u u' u'' : M) : Set X :=
  closedThickening
    (closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u) ∩
      closedThickening (F u'') ((lam₁ : ℝ≥0∞) * edist u'' u))
    ((lam₂ : ℝ≥0∞) * edist u x)

/-- Definitional expansion of `twoDimTreeOrbit`. -/
theorem twoDimTreeOrbit_def (lam₁ lam₂ : ℝ≥0) (F : M → Set X) (x u u' u'' : M) :
    twoDimTreeOrbit lam₁ lam₂ F x u u' u'' =
      closedThickening
        (closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u) ∩
          closedThickening (F u'') ((lam₁ : ℝ≥0∞) * edist u'' u))
        ((lam₂ : ℝ≥0∞) * edist u x) := rfl

@[simp, grind =]
theorem twoDimTreeOrbit_self_left (lam₁ lam₂ : ℝ≥0) (F : M → Set X) (x v : M) :
    twoDimTreeOrbit lam₁ lam₂ F x x v v =
      closedThickening (F v) ((lam₁ : ℝ≥0∞) * edist v x) := by
  simp [twoDimTreeOrbit_def]

/-- Diagonal specialization `T_x(x, x, x) = F x` of `twoDimTreeOrbit`. -/
theorem twoDimTreeOrbit_self (lam₁ lam₂ : ℝ≥0) (F : M → Set X) (x : M) :
    twoDimTreeOrbit lam₁ lam₂ F x x x x = F x := by
  simp

/-- Metric-tree orbit characterization of `twoDimTreeOrbit` (Eq. (3.8)):
`a ∈ T_x(u, u', u'')` holds if and only if there exist `gu, gu', gu'' : X` with `gu' ∈ F u'`,
`gu'' ∈ F u''`, `edist gu' gu ≤ λ₁ * edist u' u`, `edist gu'' gu ≤ λ₁ * edist u'' u`, and
`edist gu a ≤ λ₂ * edist u x`. -/
theorem mem_twoDimTreeOrbit_iff {lam₁ lam₂ : ℝ≥0} {F : M → Set X} {x u u' u'' : M} {a : X} :
    a ∈ twoDimTreeOrbit lam₁ lam₂ F x u u' u'' ↔
      ∃ gu gu' gu'' : X, gu' ∈ F u' ∧ gu'' ∈ F u'' ∧
        edist gu' gu ≤ (lam₁ : ℝ≥0∞) * edist u' u ∧
        edist gu'' gu ≤ (lam₁ : ℝ≥0∞) * edist u'' u ∧
        edist gu a ≤ (lam₂ : ℝ≥0∞) * edist u x := by
  rw [twoDimTreeOrbit_def, mem_closedThickening_iff]
  constructor
  · rintro ⟨gu, ⟨hgu', hgu''⟩, hgua⟩
    obtain ⟨gu', hgu'_mem, hd'⟩ := mem_closedThickening_iff.mp hgu'
    obtain ⟨gu'', hgu''_mem, hd''⟩ := mem_closedThickening_iff.mp hgu''
    exact ⟨gu, gu', gu'', hgu'_mem, hgu''_mem, edist_comm gu gu' ▸ hd',
      edist_comm gu gu'' ▸ hd'', edist_comm a gu ▸ hgua⟩
  · rintro ⟨gu, gu', gu'', hgu'_mem, hgu''_mem, hd', hd'', hgua⟩
    exact ⟨gu, ⟨mem_closedThickening_iff.mpr ⟨gu', hgu'_mem, edist_comm gu' gu ▸ hd'⟩,
      mem_closedThickening_iff.mpr ⟨gu'', hgu''_mem, edist_comm gu'' gu ▸ hd''⟩⟩,
      edist_comm gu a ▸ hgua⟩

end TreeOrbit

section SecondRefinementRepresentationAndNonemptiness

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- **Tree-orbit intersection representation of the second balanced refinement** (Lemma 3.6,
Eq. (3.9)): `iteratedBalancedRefinement [λ₁, λ₂] F x =
  ⋂ u : M, ⋂ u' : M, ⋂ u'' : M, twoDimTreeOrbit λ₁ λ₂ F x u u' u''`. -/
theorem iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (x : M) :
    iteratedBalancedRefinement [lam₁, lam₂] F x =
      ⋂ u : M, ⋂ u' : M, ⋂ u'' : M, twoDimTreeOrbit lam₁ lam₂ F x u u' u'' := by
  rw [iteratedBalancedRefinement_pair, balancedRefinement_def]
  refine Set.iInter_congr fun u ↦ ?_
  rw [balancedRefinement_closedThickening_eq_iInter_two hdim hF hFS hlam₁ hext u]
  refine Set.iInter_congr fun u' ↦ Set.iInter_congr fun u'' ↦ ?_
  rw [twoDimTreeOrbit_def, edist_comm u' u, edist_comm u'' u, edist_comm u x]

private lemma isCompact_closedThickening_of_ne_top {A : Set X} (hA : IsCompact A) {r : ℝ≥0∞}
    (hr : r ≠ ⊤) : IsCompact (closedThickening A r) := by
  lift r to ℝ≥0 using hr
  rw [closedThickening_coe]
  exact hA.add (isCompact_closedBall (0 : X) (r : ℝ))

private lemma twoDimTreeOrbit_isClosed_and_convex {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 X) (lam₁ lam₂ : ℝ≥0) (x u u' u'' : M) :
    IsClosed (twoDimTreeOrbit lam₁ lam₂ F x u u' u'') ∧
      Convex ℝ (twoDimTreeOrbit lam₁ lam₂ F x u u' u'') := by
  rw [twoDimTreeOrbit_def]
  have hconv : Convex ℝ (closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u) ∩
      closedThickening (F u'') ((lam₁ : ℝ≥0∞) * edist u'' u)) :=
    ((hF u').2.2.1.closedThickening _).inter ((hF u'').2.2.1.closedThickening _)
  refine ⟨?_, hconv.closedThickening _⟩
  by_cases h1 : (lam₁ : ℝ≥0∞) * edist u' u = ⊤
  · by_cases h2 : (lam₁ : ℝ≥0∞) * edist u'' u = ⊤
    · rw [h1, h2, closedThickening_top_of_nonempty (hF u').1,
        closedThickening_top_of_nonempty (hF u'').1, Set.inter_univ]
      have huniv : closedThickening (Set.univ : Set X) ((lam₂ : ℝ≥0∞) * edist u x) = Set.univ :=
        Set.eq_univ_of_forall fun v ↦ mem_closedThickening_iff.mpr ⟨v, trivial, by simp⟩
      rw [huniv]
      exact isClosed_univ
    · have hcomp : IsCompact (closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u) ∩
          closedThickening (F u'') ((lam₁ : ℝ≥0∞) * edist u'' u)) :=
        (isCompact_closedThickening_of_ne_top (hF u'').2.1 h2).inter_left
          ((hF u').2.1.isClosed_closedThickening _)
      exact hcomp.isClosed_closedThickening _
  · have hcomp : IsCompact (closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u) ∩
        closedThickening (F u'') ((lam₁ : ℝ≥0∞) * edist u'' u)) :=
      (isCompact_closedThickening_of_ne_top (hF u').2.1 h1).inter_right
        ((hF u'').2.1.isClosed_closedThickening _)
    exact hcomp.isClosed_closedThickening _

private lemma twoDimTreeOrbit_eq_univ_of_edist_eq_top {F : M → Set X}
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 0 < lam₂) {x u u' u'' : M}
    (htop : edist u x = ⊤) : twoDimTreeOrbit lam₁ lam₂ F x u u' u'' = Set.univ := by
  rw [twoDimTreeOrbit_def, htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hlam₂.ne')]
  refine closedThickening_top_of_nonempty ?_
  obtain ⟨g, hg_lip, hg1, hg2, -, -⟩ := exists_global_lipschitzWith_four hFS hlam₁ hext u' u'' u' u'
  exact ⟨g u,
    mem_closedThickening_iff.mpr ⟨g u', hg1, edist_comm u' u ▸ hg_lip u u'⟩,
    mem_closedThickening_iff.mpr ⟨g u'', hg2, edist_comm u'' u ▸ hg_lip u u''⟩⟩

private lemma step2_inter_nonempty (hdim : Module.finrank ℝ X ≤ 2)
    {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞))
    (x u₁ a₁ u₂ u₂' u₂'' u₃ u₃' u₃'' : M) :
    let r₁ : ℝ≥0∞ := (lam₁ : ℝ≥0∞) * edist x u₁
    let r₂ : ℝ≥0∞ := (lam₁ : ℝ≥0∞) * edist x u₂
    let r₃ : ℝ≥0∞ := (lam₁ : ℝ≥0∞) * edist x u₃
    let Ga₁ : Set X := closedThickening (F a₁) ((lam₁ : ℝ≥0∞) * edist a₁ u₁)
    let G₂ : Set X := closedThickening (F u₂') ((lam₁ : ℝ≥0∞) * edist u₂' u₂) ∩
      closedThickening (F u₂'') ((lam₁ : ℝ≥0∞) * edist u₂'' u₂)
    let G₃ : Set X := closedThickening (F u₃') ((lam₁ : ℝ≥0∞) * edist u₃' u₃) ∩
      closedThickening (F u₃'') ((lam₁ : ℝ≥0∞) * edist u₃'' u₃)
    (Ga₁ ∩ closedThickening G₂ (r₁ + r₂) ∩ closedThickening G₃ (r₁ + 2 * r₂ + r₃)).Nonempty := by
  intro r₁ r₂ r₃ Ga₁ G₂ G₃
  let V : Fin 4 → Set X :=
    ![closedThickening Ga₁ (r₁ + r₂),
      closedThickening (F u₂') ((lam₁ : ℝ≥0∞) * edist u₂' u₂),
      closedThickening (F u₂'') ((lam₁ : ℝ≥0∞) * edist u₂'' u₂),
      closedThickening G₃ (r₂ + r₃)]
  have hmemG : ∀ {g : M → X} {u a : M}, LipschitzWith lam₁ g → g a ∈ F a →
      g u ∈ closedThickening (F a) ((lam₁ : ℝ≥0∞) * edist a u) := fun {g u a} hg ha ↦
    mem_closedThickening_iff.mpr ⟨g a, ha, edist_comm a u ▸ hg u a⟩
  have htri : ∀ u v : M, (lam₁ : ℝ≥0∞) * edist u v ≤
      (lam₁ : ℝ≥0∞) * edist x u + (lam₁ : ℝ≥0∞) * edist x v := fun u v ↦ by
    rw [← mul_add, edist_comm x u]; gcongr; exact edist_triangle u x v
  have hV0 : ∀ {g : M → X}, LipschitzWith lam₁ g → g a₁ ∈ F a₁ → g u₂ ∈ V 0 := fun hg ha ↦
    mem_closedThickening_iff.mpr ⟨_, hmemG hg ha, (hg u₂ u₁).trans (add_comm r₂ r₁ ▸ htri u₂ u₁)⟩
  have hV3 : ∀ {g : M → X}, LipschitzWith lam₁ g → g u₃' ∈ F u₃' → g u₃'' ∈ F u₃'' →
      g u₂ ∈ V 3 := fun hg h3' h3'' ↦
    mem_closedThickening_iff.mpr ⟨_, ⟨hmemG hg h3', hmemG hg h3''⟩, (hg u₂ u₃).trans (htri u₂ u₃)⟩
  obtain ⟨z₂, hz₂_0, hz₂_1, hz₂_2, hz₂_3⟩ := helly_four_of_omit hdim (A := V)
    (fun i ↦ by
      fin_cases i
      · exact ((hF a₁).2.2.1.closedThickening _).closedThickening _
      · exact (hF u₂').2.2.1.closedThickening _
      · exact (hF u₂'').2.2.1.closedThickening _
      · exact (((hF u₃').2.2.1.closedThickening _).inter
          ((hF u₃'').2.2.1.closedThickening _)).closedThickening _)
    fun k ↦ by
      fin_cases k
      · obtain ⟨g, hg, h2', h2'', h3', h3''⟩ :=
          exists_global_lipschitzWith_four hFS hlam₁ hext u₂' u₂'' u₃' u₃''
        exact ⟨g u₂, fun i hi ↦ by
          fin_cases i <;> [exact absurd rfl hi; exact hmemG hg h2'; exact hmemG hg h2'';
            exact hV3 hg h3' h3'']⟩
      · obtain ⟨g, hg, ha, h2'', h3', h3''⟩ :=
          exists_global_lipschitzWith_four hFS hlam₁ hext a₁ u₂'' u₃' u₃''
        exact ⟨g u₂, fun i hi ↦ by
          fin_cases i <;> [exact hV0 hg ha; exact absurd rfl hi; exact hmemG hg h2'';
            exact hV3 hg h3' h3'']⟩
      · obtain ⟨g, hg, ha, h2', h3', h3''⟩ :=
          exists_global_lipschitzWith_four hFS hlam₁ hext a₁ u₂' u₃' u₃''
        exact ⟨g u₂, fun i hi ↦ by
          fin_cases i <;> [exact hV0 hg ha; exact hmemG hg h2'; exact absurd rfl hi;
            exact hV3 hg h3' h3'']⟩
      · obtain ⟨g, hg, ha, h2', h2'', -⟩ :=
          exists_global_lipschitzWith_four hFS hlam₁ hext a₁ u₂' u₂'' a₁
        exact ⟨g u₂, fun i hi ↦ by
          fin_cases i <;> [exact hV0 hg ha; exact hmemG hg h2'; exact hmemG hg h2'';
            exact absurd rfl hi]⟩
  obtain ⟨z₁, hz₁, hd12⟩ := mem_closedThickening_iff.mp hz₂_0
  obtain ⟨z₃, hz₃, hd23⟩ := mem_closedThickening_iff.mp hz₂_3
  refine ⟨z₁, ⟨hz₁, mem_closedThickening_iff.mpr ⟨z₂, ⟨hz₂_1, hz₂_2⟩, edist_comm z₂ z₁ ▸ hd12⟩⟩,
    mem_closedThickening_iff.mpr ⟨z₃, hz₃, ?_⟩⟩
  calc edist z₁ z₃ ≤ edist z₁ z₂ + edist z₂ z₃ := edist_triangle z₁ z₂ z₃
    _ ≤ (r₁ + r₂) + (r₂ + r₃) := add_le_add (edist_comm z₂ z₁ ▸ hd12) hd23
    _ = r₁ + 2 * r₂ + r₃ := by rw [two_mul]; ac_rfl

omit [FiniteDimensional ℝ X] in
private lemma exists_segment_center_three {y₁ y₂ y₃ : X} {s₁ s₂ s₃ : ℝ}
    (hs1 : 0 ≤ s₁) (hs12 : s₁ ≤ s₂) (hs23 : s₂ ≤ s₃)
    (h12 : dist y₁ y₂ ≤ s₁ + s₂) (h13 : dist y₁ y₃ ≤ s₁ + 2 * s₂ + s₃) :
    ∃ z : X, dist z y₁ ≤ 3 * s₁ ∧ dist z y₂ ≤ 3 * s₂ ∧ dist z y₃ ≤ 3 * s₃ := by
  rcases eq_or_lt_of_le (by linarith : 0 ≤ s₁ + 2 * s₂ + s₃) with hsum0 | hsum_pos
  · exact ⟨y₁, by simp; linarith, by linarith, by linarith⟩
  · let τ : ℝ := s₁ / (s₁ + 2 * s₂ + s₃)
    have hτ0 : 0 ≤ τ := div_nonneg hs1 hsum_pos.le
    have hτ1 : τ ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
    let z : X := y₁ + τ • (y₃ - y₁)
    have hzy₁ : dist z y₁ ≤ s₁ := by
      rw [dist_eq_norm, show z - y₁ = τ • (y₃ - y₁) by dsimp [z]; abel,
        norm_smul, Real.norm_of_nonneg hτ0, ← dist_eq_norm, dist_comm]
      exact (mul_le_mul_of_nonneg_left h13 hτ0).trans_eq
        (by dsimp [τ]; exact div_mul_cancel₀ s₁ hsum_pos.ne')
    have hzy₃ : dist z y₃ ≤ 2 * s₂ + s₃ := by
      rw [dist_eq_norm, show z - y₃ = (1 - τ) • (y₁ - y₃) by
        dsimp [z]; rw [sub_smul, one_smul, smul_sub, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
      have h1τ : (1 - τ) * (s₁ + 2 * s₂ + s₃) = 2 * s₂ + s₃ := by
        dsimp [τ]; field_simp [hsum_pos.ne']; ring
      exact (mul_le_mul_of_nonneg_left h13 (by linarith)).trans_eq h1τ
    exact ⟨z, by linarith, (dist_triangle z y₁ y₂).trans (by linarith), by linarith⟩

private lemma three_treeOrbits_nonempty_of_le (hdim : Module.finrank ℝ X ≤ 2)
    {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    (x u₁ u₁' u₁'' u₂ u₂' u₂'' u₃ u₃' u₃'' : M)
    (h12 : edist x u₁ ≤ edist x u₂) (h23 : edist x u₂ ≤ edist x u₃) :
    (twoDimTreeOrbit lam₁ lam₂ F x u₁ u₁' u₁'' ∩
      twoDimTreeOrbit lam₁ lam₂ F x u₂ u₂' u₂'' ∩
      twoDimTreeOrbit lam₁ lam₂ F x u₃ u₃' u₃'').Nonempty := by
  have hlam₂_pos : 0 < lam₂ := (mul_pos (by norm_num) hlam₁).trans_le hlam₂
  have hlam₁_le_lam₂ : lam₁ ≤ lam₂ :=
    (le_mul_of_one_le_left (zero_le (a := lam₁)) (by norm_num : (1 : ℝ≥0) ≤ 3)).trans hlam₂
  by_cases htop3 : edist x u₃ = ⊤
  · have huniv3 : twoDimTreeOrbit lam₁ lam₂ F x u₃ u₃' u₃'' = Set.univ :=
      twoDimTreeOrbit_eq_univ_of_edist_eq_top hFS hlam₁ hext hlam₂_pos (edist_comm x u₃ ▸ htop3)
    rw [huniv3, Set.inter_univ]
    obtain ⟨g, hg, h1', h1'', h2', h2''⟩ :=
      exists_global_lipschitzWith_four hFS hlam₁ hext u₁' u₁'' u₂' u₂''
    refine ⟨g x, mem_twoDimTreeOrbit_iff.mpr ⟨g u₁, g u₁', g u₁'', h1', h1'', hg u₁' u₁,
      hg u₁'' u₁, (hg u₁ x).trans (by gcongr)⟩,
      mem_twoDimTreeOrbit_iff.mpr ⟨g u₂, g u₂', g u₂'', h2', h2'', hg u₂' u₂,
        hg u₂'' u₂, (hg u₂ x).trans (by gcongr)⟩⟩
  · have htop2 : edist x u₂ ≠ ⊤ := (h23.trans_lt (lt_top_iff_ne_top.mpr htop3)).ne
    have htop1 : edist x u₁ ≠ ⊤ := (h12.trans_lt (lt_top_iff_ne_top.mpr htop2)).ne
    lift edist x u₁ to ℝ≥0 using htop1 with d₁ hd₁
    lift edist x u₂ to ℝ≥0 using htop2 with d₂ hd₂
    lift edist x u₃ to ℝ≥0 using htop3 with d₃ hd₃
    have hd12 : d₁ ≤ d₂ := by exact_mod_cast h12
    have hd23 : d₂ ≤ d₃ := by exact_mod_cast h23
    let r₁ : ℝ≥0∞ := (lam₁ : ℝ≥0∞) * (d₁ : ℝ≥0∞)
    let r₂ : ℝ≥0∞ := (lam₁ : ℝ≥0∞) * (d₂ : ℝ≥0∞)
    let r₃ : ℝ≥0∞ := (lam₁ : ℝ≥0∞) * (d₃ : ℝ≥0∞)
    let G₁' : Set X := closedThickening (F u₁') ((lam₁ : ℝ≥0∞) * edist u₁' u₁)
    let G₁'' : Set X := closedThickening (F u₁'') ((lam₁ : ℝ≥0∞) * edist u₁'' u₁)
    let G₂ : Set X := closedThickening (F u₂') ((lam₁ : ℝ≥0∞) * edist u₂' u₂) ∩
      closedThickening (F u₂'') ((lam₁ : ℝ≥0∞) * edist u₂'' u₂)
    let G₃ : Set X := closedThickening (F u₃') ((lam₁ : ℝ≥0∞) * edist u₃' u₃) ∩
      closedThickening (F u₃'') ((lam₁ : ℝ≥0∞) * edist u₃'' u₃)
    let W : Fin 4 → Set X :=
      ![G₁', G₁'', closedThickening G₂ (r₁ + r₂), closedThickening G₃ (r₁ + 2 * r₂ + r₃)]
    have hmemG : ∀ {g : M → X} {u a : M}, LipschitzWith lam₁ g → g a ∈ F a →
        g u ∈ closedThickening (F a) ((lam₁ : ℝ≥0∞) * edist a u) := fun {g u a} hg ha ↦
      mem_closedThickening_iff.mpr ⟨g a, ha, edist_comm a u ▸ hg u a⟩
    obtain ⟨y₁, hy₁_1, hy₁_2, hy₁_3, hy₁_4⟩ := helly_four_of_omit hdim (A := W)
      (fun i ↦ by
        fin_cases i
        · exact (hF u₁').2.2.1.closedThickening _
        · exact (hF u₁'').2.2.1.closedThickening _
        · exact (((hF u₂').2.2.1.closedThickening _).inter
            ((hF u₂'').2.2.1.closedThickening _)).closedThickening _
        · exact (((hF u₃').2.2.1.closedThickening _).inter
            ((hF u₃'').2.2.1.closedThickening _)).closedThickening _)
      fun k ↦ by
        fin_cases k
        · obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ :=
            step2_inter_nonempty hdim hF hFS hlam₁ hext x u₁ u₁'' u₂ u₂' u₂'' u₃ u₃' u₃''
          rw [← hd₁, ← hd₂] at hy2; rw [← hd₁, ← hd₂, ← hd₃] at hy3
          exact ⟨y, fun i hi ↦ by
            fin_cases i <;> [exact absurd rfl hi; exact hy1; exact hy2; exact hy3]⟩
        · obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ :=
            step2_inter_nonempty hdim hF hFS hlam₁ hext x u₁ u₁' u₂ u₂' u₂'' u₃ u₃' u₃''
          rw [← hd₁, ← hd₂] at hy2; rw [← hd₁, ← hd₂, ← hd₃] at hy3
          exact ⟨y, fun i hi ↦ by
            fin_cases i <;> [exact hy1; exact absurd rfl hi; exact hy2; exact hy3]⟩
        · obtain ⟨g, hg, h1', h1'', h3', h3''⟩ :=
            exists_global_lipschitzWith_four hFS hlam₁ hext u₁' u₁'' u₃' u₃''
          have h13 : edist (g u₁) (g u₃) ≤ r₁ + 2 * r₂ + r₃ :=
            calc edist (g u₁) (g u₃) ≤ (lam₁ : ℝ≥0∞) * (edist u₁ x + edist x u₃) :=
                  (hg u₁ u₃).trans (by gcongr; exact edist_triangle u₁ x u₃)
              _ = r₁ + r₃ := by rw [mul_add, edist_comm u₁ x, ← hd₁, ← hd₃]
              _ ≤ r₁ + 2 * r₂ + r₃ := by rw [add_assoc]; exact add_le_add_right le_add_self r₁
          exact ⟨g u₁, fun i hi ↦ by
            fin_cases i <;> [exact hmemG hg h1'; exact hmemG hg h1''; exact absurd rfl hi;
              exact mem_closedThickening_iff.mpr ⟨_, ⟨hmemG hg h3', hmemG hg h3''⟩, h13⟩]⟩
        · obtain ⟨g, hg, h1', h1'', h2', h2''⟩ :=
            exists_global_lipschitzWith_four hFS hlam₁ hext u₁' u₁'' u₂' u₂''
          have h12' : edist (g u₁) (g u₂) ≤ r₁ + r₂ :=
            calc edist (g u₁) (g u₂) ≤ (lam₁ : ℝ≥0∞) * (edist u₁ x + edist x u₂) :=
                  (hg u₁ u₂).trans (by gcongr; exact edist_triangle u₁ x u₂)
              _ = r₁ + r₂ := by rw [mul_add, edist_comm u₁ x, ← hd₁, ← hd₂]
          exact ⟨g u₁, fun i hi ↦ by
            fin_cases i <;> [exact hmemG hg h1'; exact hmemG hg h1'';
              exact mem_closedThickening_iff.mpr ⟨_, ⟨hmemG hg h2', hmemG hg h2''⟩, h12'⟩;
              exact absurd rfl hi]⟩
    obtain ⟨y₂, hy₂, h12_ed⟩ := mem_closedThickening_iff.mp hy₁_3
    obtain ⟨y₃, hy₃, h13_ed⟩ := mem_closedThickening_iff.mp hy₁_4
    have hdist_le : ∀ {a b : X} {c : ℝ≥0}, edist a b ≤ (c : ℝ≥0∞) → dist a b ≤ (c : ℝ) := by
      intro a b c h; rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
      exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg c)).mp h
    have h12_dist : dist y₁ y₂ ≤ (lam₁ : ℝ) * (d₁ : ℝ) + (lam₁ : ℝ) * (d₂ : ℝ) := by
      simpa using hdist_le (c := lam₁ * d₁ + lam₁ * d₂) (by simpa [r₁, r₂] using h12_ed)
    have h13_dist : dist y₁ y₃ ≤
        (lam₁ : ℝ) * (d₁ : ℝ) + 2 * ((lam₁ : ℝ) * (d₂ : ℝ)) + (lam₁ : ℝ) * (d₃ : ℝ) := by
      simpa [mul_assoc] using
        hdist_le (c := lam₁ * d₁ + 2 * (lam₁ * d₂) + lam₁ * d₃) (by simpa [r₁, r₂, r₃] using h13_ed)
    obtain ⟨z, hzy₁, hzy₂, hzy₃⟩ := exists_segment_center_three (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd12) (by positivity))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd23) (by positivity)) h12_dist h13_dist
    have hmem_T : ∀ {u u' u'' : M} {d : ℝ≥0} {y : X}, (d : ℝ≥0∞) = edist x u →
        y ∈ closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u) ∩
            closedThickening (F u'') ((lam₁ : ℝ≥0∞) * edist u'' u) →
        dist z y ≤ 3 * ((lam₁ : ℝ) * (d : ℝ)) → z ∈ twoDimTreeOrbit lam₁ lam₂ F x u u' u'' := by
      intro u u' u'' d y hdu hy hzy
      refine mem_closedThickening_iff.mpr ⟨y, hy, ?_⟩
      rw [edist_comm u x, ← hdu, edist_dist]
      calc ENNReal.ofReal (dist z y)
          ≤ ENNReal.ofReal (3 * ((lam₁ : ℝ) * (d : ℝ))) := ENNReal.ofReal_le_ofReal hzy
        _ = ((3 * lam₁ : ℝ≥0) : ℝ≥0∞) * (d : ℝ≥0∞) := by
            rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
            simp
        _ ≤ (lam₂ : ℝ≥0∞) * (d : ℝ≥0∞) := by gcongr
    exact ⟨z, ⟨hmem_T hd₁ ⟨hy₁_1, hy₁_2⟩ hzy₁, hmem_T hd₂ hy₂ hzy₂⟩, hmem_T hd₃ hy₃ hzy₃⟩

private lemma three_treeOrbits_nonempty (hdim : Module.finrank ℝ X ≤ 2)
    {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    (x u₁ u₁' u₁'' u₂ u₂' u₂'' u₃ u₃' u₃'' : M) :
    (twoDimTreeOrbit lam₁ lam₂ F x u₁ u₁' u₁'' ∩
      twoDimTreeOrbit lam₁ lam₂ F x u₂ u₂' u₂'' ∩
      twoDimTreeOrbit lam₁ lam₂ F x u₃ u₃' u₃'').Nonempty := by
  have h := three_treeOrbits_nonempty_of_le hdim hF hFS hlam₁ hext hlam₂ x
  rcases le_total (edist x u₁) (edist x u₂) with h12 | h21
  · rcases le_total (edist x u₂) (edist x u₃) with h23 | h32
    · exact h _ _ _ _ _ _ _ _ _ h12 h23
    · rcases le_total (edist x u₁) (edist x u₃) with h13 | h31
      · obtain ⟨z, ⟨hz1, hz3⟩, hz2⟩ := h _ _ _ _ _ _ _ _ _ h13 h32; exact ⟨z, ⟨hz1, hz2⟩, hz3⟩
      · obtain ⟨z, ⟨hz3, hz1⟩, hz2⟩ := h _ _ _ _ _ _ _ _ _ h31 h12; exact ⟨z, ⟨hz1, hz2⟩, hz3⟩
  · rcases le_total (edist x u₁) (edist x u₃) with h13 | h31
    · obtain ⟨z, ⟨hz2, hz1⟩, hz3⟩ := h _ _ _ _ _ _ _ _ _ h21 h13; exact ⟨z, ⟨hz1, hz2⟩, hz3⟩
    · rcases le_total (edist x u₂) (edist x u₃) with h23 | h32
      · obtain ⟨z, ⟨hz2, hz3⟩, hz1⟩ := h _ _ _ _ _ _ _ _ _ h23 h31; exact ⟨z, ⟨hz1, hz2⟩, hz3⟩
      · obtain ⟨z, ⟨hz3, hz2⟩, hz1⟩ := h _ _ _ _ _ _ _ _ _ h32 h21; exact ⟨z, ⟨hz1, hz2⟩, hz3⟩

/-- **Nonemptiness of the second balanced refinement** (Proposition 3.8): in a real normed vector
space `X` of dimension at most `2`, if `F : M → compactConvexDimLe 2 X` admits `1`-Lipschitz
selections on all subsets of cardinality at most `4`, `0 < λ₁`, `lipschitzExtConst M X ≤ λ₁`, and
`3 * λ₁ ≤ λ₂`, then `iteratedBalancedRefinement [λ₁, λ₂] F x` is nonempty for every `x : M`. -/
theorem iteratedBalancedRefinement_pair_nonempty_two (hdim : Module.finrank ℝ X ≤ 2)
    {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂) (x : M) :
    (iteratedBalancedRefinement [lam₁, lam₂] F x).Nonempty := by
  classical
  rw [iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit hdim hF hFS hlam₁ hext x]
  let g : M × M × M → Set X := fun p ↦ twoDimTreeOrbit lam₁ lam₂ F x p.1 p.2.1 p.2.2
  have hFx : F x ∈ Set.range g := ⟨(x, x, x), twoDimTreeOrbit_self lam₁ lam₂ F x⟩
  have hne : (⋂₀ Set.range g).Nonempty := helly_theorem_two hdim
    (fun _ ⟨p, hp⟩ ↦ hp ▸ (twoDimTreeOrbit_isClosed_and_convex hF lam₁ lam₂ x p.1 p.2.1 p.2.2).1)
    (fun _ ⟨p, hp⟩ ↦ hp ▸ (twoDimTreeOrbit_isClosed_and_convex hF lam₁ lam₂ x p.1 p.2.1 p.2.2).2)
    (Or.inr ⟨F x, hFx, (hF x).2.1.isBounded⟩) fun G hG_sub hG_card ↦ by
      have htri : ∃ K₁ ∈ Set.range g, ∃ K₂ ∈ Set.range g, ∃ K₃ ∈ Set.range g,
          ∀ K ∈ G, K = K₁ ∨ K = K₂ ∨ K = K₃ := by
        rcases Finset.eq_empty_or_nonempty G with rfl | ⟨K₁, hK₁⟩
        · exact ⟨F x, hFx, F x, hFx, F x, hFx, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        · obtain ⟨K₂, hK₂, K₃, hK₃, hcov⟩ := exists_pair_of_card_le_two
            (fun K hK ↦ hG_sub (Finset.mem_of_mem_erase hK))
            (by rw [Finset.card_erase_of_mem hK₁]; omega) hFx
          exact ⟨K₁, hG_sub hK₁, K₂, hK₂, K₃, hK₃, fun K hK ↦ by
            by_cases h1 : K = K₁
            · exact Or.inl h1
            · exact Or.inr (hcov K (Finset.mem_erase.mpr ⟨h1, hK⟩))⟩
      obtain ⟨_, ⟨⟨u₁, u₁', u₁''⟩, rfl⟩, _, ⟨⟨u₂, u₂', u₂''⟩, rfl⟩,
        _, ⟨⟨u₃, u₃', u₃''⟩, rfl⟩, hcov⟩ := htri
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := three_treeOrbits_nonempty hdim hF hFS hlam₁ hext hlam₂ x
        u₁ u₁' u₁'' u₂ u₂' u₂'' u₃ u₃' u₃''
      exact ⟨z, Set.mem_sInter.mpr fun K hK ↦ by
        rcases hcov K hK with rfl | rfl | rfl <;> assumption⟩
  have hsInter_eq : ⋂₀ Set.range g =
      ⋂ u : M, ⋂ u' : M, ⋂ u'' : M, twoDimTreeOrbit lam₁ lam₂ F x u u' u'' := by ext v; simp [g]
  rwa [hsInter_eq] at hne

/-- **Thickened second balanced refinement intersection formula (`ℝ≥0∞` form)** (Lemma 3.9,
Eq. (3.27)): for every `τ : ℝ≥0∞` and `x : M`,
`closedThickening (iteratedBalancedRefinement [λ₁, λ₂] F x) τ =
  ⋂ u u' u'' v v' v'', closedThickening (T_x(u, u', u'') ∩ T_x(v, v', v'')) τ`. -/
theorem iteratedBalancedRefinement_pair_closedThickening_eq_iInter_two
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂) (x : M) (τ : ℝ≥0∞) :
    closedThickening (iteratedBalancedRefinement [lam₁, lam₂] F x) τ =
      ⋂ u : M, ⋂ u' : M, ⋂ u'' : M, ⋂ v : M, ⋂ v' : M, ⋂ v'' : M,
        closedThickening
          (twoDimTreeOrbit lam₁ lam₂ F x u u' u'' ∩ twoDimTreeOrbit lam₁ lam₂ F x v v' v'') τ := by
  let g : M × M × M → Set X := fun p ↦ twoDimTreeOrbit lam₁ lam₂ F x p.1 p.2.1 p.2.2
  have hsInter_eq : ⋂₀ Set.range g = iteratedBalancedRefinement [lam₁, lam₂] F x := by
    rw [iteratedBalancedRefinement_pair_eq_iInter_twoDimTreeOrbit hdim hF hFS hlam₁ hext x]
    ext a; simp [g]
  have hcomm := sInter_closedThickening_eq_iInter_finrank_le_two (𝒦 := Set.range g) hdim
    (fun _ ⟨p, hp⟩ ↦ hp ▸ (twoDimTreeOrbit_isClosed_and_convex hF lam₁ lam₂ x p.1 p.2.1 p.2.2).1)
    (fun _ ⟨p, hp⟩ ↦ hp ▸ (twoDimTreeOrbit_isClosed_and_convex hF lam₁ lam₂ x p.1 p.2.1 p.2.2).2)
    (hsInter_eq.symm ▸
      iteratedBalancedRefinement_pair_nonempty_two hdim hF hFS hlam₁ hext hlam₂ x) τ
  rw [hsInter_eq] at hcomm; rw [hcomm]; ext a; simp only [Set.mem_iInter]
  exact ⟨fun h u u' u'' v v' v'' ↦
      h _ (Set.mem_range_self (u, u', u'')) _ (Set.mem_range_self (v, v', v'')),
    by rintro h _ ⟨⟨u, u', u''⟩, rfl⟩ _ ⟨⟨v, v', v''⟩, rfl⟩; exact h u u' u'' v v' v''⟩

/-- **Thickened second balanced refinement intersection formula (real-ball form)** (Lemma 3.9,
Eq. (3.27)): for every `0 ≤ τ` and `x : M`,
`iteratedBalancedRefinement [λ₁, λ₂] F x + B(0, τ) =
  ⋂ u u' u'' v v' v'', ((T_x(u, u', u'') ∩ T_x(v, v', v'')) + B(0, τ))`. -/
theorem iteratedBalancedRefinement_pair_add_closedBall_eq_iInter_two
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂) (x : M) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    iteratedBalancedRefinement [lam₁, lam₂] F x + Metric.closedBall (0 : X) τ =
      ⋂ u : M, ⋂ u' : M, ⋂ u'' : M, ⋂ v : M, ⋂ v' : M, ⋂ v'' : M,
        ((twoDimTreeOrbit lam₁ lam₂ F x u u' u'' ∩ twoDimTreeOrbit lam₁ lam₂ F x v v' v'') +
          Metric.closedBall (0 : X) τ) := by
  have h := iteratedBalancedRefinement_pair_closedThickening_eq_iInter_two
    hdim hF hFS hlam₁ hext hlam₂ x (ENNReal.ofReal τ)
  simpa only [closedThickening_ofReal hτ] using h

end SecondRefinementRepresentationAndNonemptiness

end

end Papers.arxiv_2102_07609
