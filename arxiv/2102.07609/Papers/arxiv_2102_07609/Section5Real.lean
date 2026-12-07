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
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2102_07609.Section4Main

import PaperLib.Analysis.LipschitzSelection.SegmentSelector
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# One-Dimensional Helly Theorem and Balanced Refinements (`arXiv:2102.07609v2`, Section 5.1)

Formalization (under standard Lean axioms) of Section 5.1 (*The case `X = ℝ`*) and the
one-dimensional remark (`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`, lines `1523–1524` and `4943–5133`)
of Pavel Shvartsman, *On the Core of a Low Dimensional Set-Valued Mapping*, `arXiv:2102.07609v2`,
together with a compiling source-divergence disproof for the unguarded one-dimensional parameter
claim, the transfer to arbitrary one-dimensional real normed spaces `X` (`Module.finrank ℝ X = 1`),
and the global closure of Conjecture 1.8, Conjecture 1.12, and the 1D Finiteness Principle across
all real normed and Banach spaces.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_07609`:

- **One-dimensional Helly and commutation**: `Papers.arxiv_2102_07609.helly_theorem_real`,
  `Papers.arxiv_2102_07609.helly_theorem_real_compact`,
  `Papers.arxiv_2102_07609.sInter_add_closedBall_eq_iInter_real`,
  `Papers.arxiv_2102_07609.sInter_closedThickening_eq_iInter_real`.
- **Balanced refinements in `ℝ` and 1D real normed spaces**:
  `Papers.arxiv_2102_07609.balancedRefinement_mem_compactConvexDimLe_real`,
  `Papers.arxiv_2102_07609.hausdorffEDist_balancedRefinement_le_real`,
  `Papers.arxiv_2102_07609.isGammaCore_balancedRefinement_real`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_real_stabilization`,
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_one_real`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjectureFor_one_real`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_one_real`,
  `Papers.arxiv_2102_07609.isGammaCore_balancedRefinement_of_finrank_eq_one`,
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_one_of_finrank_eq_one`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjectureFor_one_of_finrank_eq_one`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_one_of_finrank_eq_one`.
- **Global closure for `m = 1` (Conjecture 1.8, Conjecture 1.12, 1D Finiteness Principle)**:
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_one_of_subsingleton`,
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjecture_one`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjecture_one`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_one`.
- **Compiling source-divergence disproof**:
  `Papers.arxiv_2102_07609.exists_counterexample_prop_x1dim_gamma_lt_lambda1`,
  `Papers.arxiv_2102_07609.exists_counterexample_prop_x1dim_two_one`,
  `Papers.arxiv_2102_07609.not_forall_prop_x1dim_without_gamma_ge_lambda1`.

## Source correspondence

- Lemma 5.2: `Papers.arxiv_2102_07609.helly_theorem_real`,
  `Papers.arxiv_2102_07609.helly_theorem_real_compact`,
  `Papers.arxiv_2102_07609.sInter_add_closedBall_eq_iInter_real`,
  `Papers.arxiv_2102_07609.sInter_closedThickening_eq_iInter_real`.
- Proposition 5.1, Eq. (5.1):
  `Papers.arxiv_2102_07609.balancedRefinement_mem_compactConvexDimLe_real`,
  `Papers.arxiv_2102_07609.hausdorffEDist_balancedRefinement_le_real`,
  `Papers.arxiv_2102_07609.isGammaCore_balancedRefinement_real`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_real_stabilization`,
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_one_real`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjectureFor_one_real`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_one_real`,
  `Papers.arxiv_2102_07609.isGammaCore_balancedRefinement_of_finrank_eq_one`,
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_one_of_finrank_eq_one`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjectureFor_one_of_finrank_eq_one`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_one_of_finrank_eq_one`,
  `Papers.arxiv_2102_07609.exists_counterexample_prop_x1dim_gamma_lt_lambda1`,
  `Papers.arxiv_2102_07609.exists_counterexample_prop_x1dim_two_one`,
  `Papers.arxiv_2102_07609.not_forall_prop_x1dim_without_gamma_ge_lambda1`.
- Conjecture 1.8, Conjecture 1.12, and global 1D Finiteness Principle:
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_one_of_subsingleton`,
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjecture_one`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjecture_one`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_one`.

## Formalization notes

- Proposition 5.1 (lines `4958–4985`) asserts `d_H(F^[1](x), F^[1](y)) ≤ γ ρ(x, y)` for
  every `λ₁ ≥ 1` and `γ ≥ 1` independently, whereas the proof (lines `5052–5114`) takes `λ₁ = γ`
  and proves `d_H(F^[1](x), F^[1](y)) ≤ λ₁ ρ(x, y)` (source divergence when `γ < λ₁`), which
  holds iff `λ₁ ≤ γ` (`Papers.arxiv_2102_07609.isGammaCore_balancedRefinement_real`). Whenever
  `γ < λ₁` (e.g. `λ₁ = 2, γ = 1`), `F(0) = [0, λ₁]`, `F(1) = {0}` on `{0, 1} ⊆ ℝ` gives
  `d_H(F^[1](0), F^[1](1)) = λ₁ > γ`
  (`Papers.arxiv_2102_07609.exists_counterexample_prop_x1dim_gamma_lt_lambda1`,
  `Papers.arxiv_2102_07609.exists_counterexample_prop_x1dim_two_one`,
  `Papers.arxiv_2102_07609.not_forall_prop_x1dim_without_gamma_ge_lambda1`).
-/

namespace Papers.arxiv_2102_07609

public section

open Set Convex Metric
open scoped NNReal ENNReal Pointwise

/-! ### 1. One-dimensional Helly theorem and intersection-ball commutation (Lemma 5.2) -/

section RealHelly

private lemma median_mem_three_convex_real {A B C : Set ℝ}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C)
    (hAB : (A ∩ B).Nonempty) (hAC : (A ∩ C).Nonempty) (hBC : (B ∩ C).Nonempty) :
    (A ∩ B ∩ C).Nonempty := by
  obtain ⟨x, hxA, hxB⟩ := hAB
  obtain ⟨y, hyA, hyC⟩ := hAC
  obtain ⟨z, hzB, hzC⟩ := hBC
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ⟨y, ⟨hyA, hB.ordConnected.out hxB hzB ⟨hxy, hyz⟩⟩, hyC⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨z, ⟨hA.ordConnected.out hxA hyA ⟨hxz, hzy⟩, hzB⟩, hzC⟩
      · exact ⟨x, ⟨hxA, hxB⟩, hC.ordConnected.out hzC hyC ⟨hzx, hxy⟩⟩
  · rcases le_total x z with hxz | hzx
    · exact ⟨x, ⟨hxA, hxB⟩, hC.ordConnected.out hyC hzC ⟨hyx, hxz⟩⟩
    · rcases le_total y z with hyz | hzy
      · exact ⟨z, ⟨hA.ordConnected.out hyA hxA ⟨hyz, hzx⟩, hzB⟩, hzC⟩
      · exact ⟨y, ⟨hyA, hB.ordConnected.out hzB hxB ⟨hzy, hyx⟩⟩, hyC⟩

private lemma helly_real_compact_indexed {ι : Type*} {I : ι → Set ℝ}
    (hcomp : ∀ i, IsCompact (I i)) (hconv : ∀ i, Convex ℝ (I i))
    (hpair : ∀ i j, (I i ∩ I j).Nonempty) : (⋂ i, I i).Nonempty := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, by simp⟩
  have hne : ∀ i, (I i).Nonempty := fun i ↦ (hpair i i).mono Set.inter_subset_left
  let a : ι → ℝ := fun i ↦ sInf (I i)
  let b : ι → ℝ := fun i ↦ sSup (I i)
  have hab : ∀ i j, a i ≤ b j := fun i j ↦ by
    obtain ⟨t, hti, htj⟩ := hpair i j
    exact (csInf_le (hcomp i).bddBelow hti).trans (le_csSup (hcomp j).bddAbove htj)
  have hbdd_a : BddAbove (Set.range a) := ⟨b i₀, by rintro _ ⟨i, rfl⟩; exact hab i i₀⟩
  refine ⟨sSup (Set.range a), Set.mem_iInter.mpr fun i ↦ ?_⟩
  exact (hconv i).ordConnected.out ((hcomp i).sInf_mem (hne i)) ((hcomp i).sSup_mem (hne i))
    ⟨le_csSup hbdd_a ⟨i, rfl⟩,
      csSup_le ⟨a i₀, ⟨i₀, rfl⟩⟩ (by rintro _ ⟨j, rfl⟩; exact hab j i)⟩

/-- **One-dimensional Helly intersection theorem in `ℝ`** (Lemma 5.2, part (a)): for any
collection `𝒦` of closed convex subsets of `ℝ` that is either finite or contains at least one
bounded member, if every two members of `𝒦` intersect, then `⋂₀ 𝒦` is nonempty. -/
theorem helly_theorem_real {𝒦 : Set (Set ℝ)}
    (h_closed : ∀ K ∈ 𝒦, IsClosed K) (h_convex : ∀ K ∈ 𝒦, Convex ℝ K)
    (h_fin_or_bdd : 𝒦.Finite ∨ ∃ K ∈ 𝒦, Bornology.IsBounded K)
    (h_pair : ∀ K₁ ∈ 𝒦, ∀ K₂ ∈ 𝒦, (K₁ ∩ K₂).Nonempty) : (⋂₀ 𝒦).Nonempty := by
  classical
  rcases h_fin_or_bdd with hfin | ⟨K₀, hK₀_mem, hK₀_bdd⟩
  · rcases 𝒦.eq_empty_or_nonempty with rfl | ⟨K₀, hK₀_mem⟩
    · exact ⟨0, by simp⟩
    let s : Finset (Set ℝ) := hfin.toFinset
    have hs_ne : (s ×ˢ s).Nonempty := ⟨(K₀, K₀), Finset.mem_product.mpr
      ⟨hfin.mem_toFinset.mpr hK₀_mem, hfin.mem_toFinset.mpr hK₀_mem⟩⟩
    choose w hw using fun p : 𝒦 × 𝒦 ↦ h_pair p.1.1 p.1.2 p.2.1 p.2.2
    let f : Set ℝ × Set ℝ → ℝ := fun p ↦
      if hp : p.1 ∈ 𝒦 ∧ p.2 ∈ 𝒦 then |w (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)| else 0
    let M : ℝ := (s ×ˢ s).sup' hs_ne f; let B : Set ℝ := Set.Icc (-M) M
    obtain ⟨t, ht⟩ := helly_real_compact_indexed (I := fun K : 𝒦 ↦ K.1 ∩ B)
      (fun K ↦ isCompact_Icc.inter_left (h_closed K.1 K.2))
      (fun K ↦ (h_convex K.1 K.2).inter (convex_Icc (-M) M)) fun K₁ K₂ ↦ by
        have hmem : (K₁.1, K₂.1) ∈ s ×ˢ s :=
          Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr K₁.2, hfin.mem_toFinset.mpr K₂.2⟩
        have hB : w (K₁, K₂) ∈ B := abs_le.mp <| by
          simpa [f, K₁.2, K₂.2] using Finset.le_sup' f hmem
        exact ⟨w (K₁, K₂), ⟨(hw (K₁, K₂)).1, hB⟩, ⟨(hw (K₁, K₂)).2, hB⟩⟩
    exact ⟨t, Set.mem_sInter.mpr fun K hK ↦ (Set.mem_iInter.mp ht ⟨K, hK⟩).1⟩
  · have hK₀_comp := Metric.isCompact_of_isClosed_isBounded (h_closed K₀ hK₀_mem) hK₀_bdd
    obtain ⟨t, ht⟩ := helly_real_compact_indexed (I := fun K : 𝒦 ↦ K.1 ∩ K₀)
      (fun K ↦ hK₀_comp.inter_left (h_closed K.1 K.2))
      (fun K ↦ (h_convex K.1 K.2).inter (h_convex K₀ hK₀_mem)) fun K₁ K₂ ↦ by
        obtain ⟨t, ⟨ht₀, ht₁⟩, ht₂⟩ := median_mem_three_convex_real (h_convex K₀ hK₀_mem)
          (h_convex K₁.1 K₁.2) (h_convex K₂.1 K₂.2)
          (h_pair K₀ hK₀_mem K₁.1 K₁.2) (h_pair K₀ hK₀_mem K₂.1 K₂.2) (h_pair K₁.1 K₁.2 K₂.1 K₂.2)
        exact ⟨t, ⟨ht₁, ht₀⟩, ⟨ht₂, ht₀⟩⟩
    exact ⟨t, Set.mem_sInter.mpr fun K hK ↦ (Set.mem_iInter.mp ht ⟨K, hK⟩).1⟩

/-- **Compact-interval form of Helly's theorem in `ℝ`** (Lemma 5.2, part (a)): if every two
members of a collection `𝒦` of compact convex subsets of `ℝ` intersect, then `⋂₀ 𝒦` is nonempty. -/
theorem helly_theorem_real_compact {𝒦 : Set (Set ℝ)}
    (h_comp : ∀ K ∈ 𝒦, IsCompact K) (h_convex : ∀ K ∈ 𝒦, Convex ℝ K)
    (h_pair : ∀ K₁ ∈ 𝒦, ∀ K₂ ∈ 𝒦, (K₁ ∩ K₂).Nonempty) : (⋂₀ 𝒦).Nonempty :=
  helly_theorem_real (fun K hK ↦ (h_comp K hK).isClosed) h_convex
    (by rcases 𝒦.eq_empty_or_nonempty with rfl | ⟨K₀, hK₀⟩
        · exact Or.inl Set.finite_empty
        · exact Or.inr ⟨K₀, hK₀, (h_comp K₀ hK₀).isBounded⟩) h_pair

/-- **One-dimensional intersection-ball commutation in `ℝ`** (Lemma 5.2, part (b)): if `𝒦` is
a collection of closed convex subsets of `ℝ` with nonempty intersection and `0 ≤ r`, then
`(⋂₀ 𝒦) + B(0, r) = ⋂ K ∈ 𝒦, (K + B(0, r))`. -/
theorem sInter_add_closedBall_eq_iInter_real {𝒦 : Set (Set ℝ)}
    (h_closed : ∀ K ∈ 𝒦, IsClosed K) (h_convex : ∀ K ∈ 𝒦, Convex ℝ K)
    (hne : (⋂₀ 𝒦).Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    (⋂₀ 𝒦) + Metric.closedBall (0 : ℝ) r = ⋂ K ∈ 𝒦, (K + Metric.closedBall (0 : ℝ) r) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨y, hy, u, hu, rfl⟩ := Set.mem_add.mp hx
    exact Set.mem_iInter₂.mpr fun K hK ↦ Set.mem_add.mpr ⟨y, Set.mem_sInter.mp hy K hK, u, hu, rfl⟩
  · let B : Set ℝ := Metric.closedBall x r
    have hmem_ball : ∀ K ∈ 𝒦, (B ∩ K).Nonempty := fun K hK ↦ by
      obtain ⟨y, hyK, u, hu, hxy⟩ := Set.mem_add.mp (Set.mem_iInter₂.mp hx K hK)
      refine ⟨y, ?_, hyK⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← hxy, show y - (y + u) = -u by abel, norm_neg]
      simpa using Metric.mem_closedBall.mp hu
    obtain ⟨y, hy⟩ := helly_theorem_real (𝒦 := insert B 𝒦)
      (by rintro K (rfl | hK) <;> [exact Metric.isClosed_closedBall; exact h_closed K hK])
      (by rintro K (rfl | hK) <;> [exact convex_closedBall x r; exact h_convex K hK])
      (Or.inr ⟨B, Set.mem_insert B 𝒦, Metric.isBounded_closedBall⟩) <| by
        rintro K₁ (rfl | hK₁) K₂ (rfl | hK₂)
        · exact ⟨x, Metric.mem_closedBall_self hr, Metric.mem_closedBall_self hr⟩
        · exact hmem_ball K₂ hK₂
        · exact (hmem_ball K₁ hK₁).imp fun y hy ↦ ⟨hy.2, hy.1⟩
        · obtain ⟨y, hy⟩ := hne
          exact ⟨y, Set.mem_sInter.mp hy K₁ hK₁, Set.mem_sInter.mp hy K₂ hK₂⟩
    refine Set.mem_add.mpr ⟨y, Set.mem_sInter.mpr fun K hK ↦
      Set.mem_sInter.mp hy K (Set.mem_insert_of_mem B hK), x - y, ?_, add_sub_cancel y x⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact Metric.mem_closedBall.mp (Set.mem_sInter.mp hy B (Set.mem_insert B 𝒦))

/-- Extended-radius (`r : ℝ≥0∞`) form of
`Papers.arxiv_2102_07609.sInter_add_closedBall_eq_iInter_real` (Lemma 5.2, part (b)),
covering both finite radii and `r = ⊤`. -/
theorem sInter_closedThickening_eq_iInter_real {𝒦 : Set (Set ℝ)}
    (h_closed : ∀ K ∈ 𝒦, IsClosed K) (h_convex : ∀ K ∈ 𝒦, Convex ℝ K)
    (hne : (⋂₀ 𝒦).Nonempty) (r : ℝ≥0∞) :
    Metric.closedThickening (⋂₀ 𝒦) r = ⋂ K ∈ 𝒦, Metric.closedThickening K r := by
  rcases eq_or_ne r ⊤ with rfl | hr
  · rw [Metric.closedThickening_top_of_nonempty hne]
    refine (Set.eq_univ_of_forall fun _ ↦ Set.mem_iInter₂.mpr fun K hK ↦ ?_).symm
    obtain ⟨y, hy⟩ := hne
    rw [Metric.closedThickening_top_of_nonempty ⟨y, Set.mem_sInter.mp hy K hK⟩]; trivial
  · lift r to ℝ≥0 using hr; simp only [Metric.closedThickening_coe]
    exact sInter_add_closedBall_eq_iInter_real h_closed h_convex hne (NNReal.coe_nonneg r)

end RealHelly

/-! ### 2. Balanced refinements in `ℝ` and 1D real normed spaces (Proposition 5.1) -/

section RealBalancedRefinement

variable {M : Type*} [PseudoEMetricSpace M]

/-- **First balanced refinement membership in `Metric.compactConvexDimLe 1 ℝ`** (Proposition 5.1):
if `F : M → compactConvexDimLe 1 ℝ` admits `1`-Lipschitz selections on all `2`-point subsets and
`1 ≤ λ₁`, then `balancedRefinement λ₁ F x ∈ compactConvexDimLe 1 ℝ` for every `x : M`. -/
theorem balancedRefinement_mem_compactConvexDimLe_real {F : M → Set ℝ}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 ℝ) (hFS : HasFinsetLipschitzSelection F 2 1)
    {lam₁ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (x : M) :
    balancedRefinement lam₁ F x ∈ compactConvexDimLe 1 ℝ := by
  refine balancedRefinement_mem_compactConvexDimLe lam₁ hF ?_
  let g : M → Set ℝ := fun z ↦ closedThickening (F z) ((lam₁ : ℝ≥0∞) * edist x z)
  have hne : (⋂₀ Set.range g).Nonempty := helly_theorem_real
    (by rintro _ ⟨z, rfl⟩; exact (hF z).2.1.isClosed_closedThickening _)
    (by rintro _ ⟨z, rfl⟩; exact (hF z).2.2.1.closedThickening _)
    (Or.inr ⟨F x, ⟨x, by simp [g]⟩, (hF x).2.1.isBounded⟩) fun _ ⟨z₁, hz₁⟩ _ ⟨z₂, hz₂⟩ ↦ by
      classical
      subst hz₁; subst hz₂; let S : Finset M := {z₁, z₂}
      obtain ⟨f, hfF, hflip⟩ := hFS S Finset.card_le_two
      let u₁ : S := ⟨z₁, by simp [S]⟩
      let u₂ : S := ⟨z₂, by simp [S]⟩
      have hlam₁_ne : (lam₁ : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hlam₁).ne'
      rcases eq_or_ne (edist x z₁) ⊤ with htop₁ | hfin₁
      · refine ⟨f u₂, ?_, subset_closedThickening _ _ (hfF u₂)⟩
        rw [show g z₁ = Set.univ from by
          dsimp only [g]; rw [htop₁, ENNReal.mul_top hlam₁_ne,
            closedThickening_top_of_nonempty (hF z₁).1]]
        trivial
      rcases eq_or_ne (edist x z₂) ⊤ with htop₂ | hfin₂
      · refine ⟨f u₁, subset_closedThickening _ _ (hfF u₁), ?_⟩
        rw [show g z₂ = Set.univ from by
          dsimp only [g]; rw [htop₂, ENNReal.mul_top hlam₁_ne,
            closedThickening_top_of_nonempty (hF z₂).1]]
        trivial
      let r₁ : ℝ := (lam₁ : ℝ) * (edist x z₁).toReal
      let r₂ : ℝ := (lam₁ : ℝ) * (edist x z₂).toReal
      have hr₁ : 0 ≤ r₁ := by positivity
      have hr₂ : 0 ≤ r₂ := by positivity
      have hfin₁₂ : edist z₁ z₂ ≠ ⊤ := ((edist_triangle z₁ x z₂).trans_lt
        (ENNReal.add_lt_top.mpr ⟨(edist_comm z₁ x ▸ hfin₁).lt_top, hfin₂.lt_top⟩)).ne
      have hed₁₂ : edist (f u₁) (f u₂) ≤ (lam₁ : ℝ≥0∞) * edist z₁ z₂ :=
        (hflip u₁ u₂).trans (mul_le_mul_of_nonneg_right (ENNReal.one_le_coe_iff.mpr hlam₁) zero_le)
      have hdist₁₂ : |f u₁ - f u₂| ≤ r₁ + r₂ := by
        have hdist_eq : |f u₁ - f u₂| = (edist (f u₁) (f u₂)).toReal := by
          rw [← Real.dist_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
        rw [hdist_eq]
        refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁₂) hed₁₂).trans ?_
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg lam₁)
        rw [← ENNReal.toReal_add (edist_comm z₁ x ▸ hfin₁) hfin₂]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨edist_comm z₁ x ▸ hfin₁, hfin₂⟩)
          (by simpa [edist_comm z₁ x] using edist_triangle z₁ x z₂)
      let a : ℝ := min (f u₁ + r₁) (f u₂ + r₂)
      have ha₁ : |a - f u₁| ≤ r₁ := by
        rw [abs_le]
        have hle1 : a ≤ f u₁ + r₁ := min_le_left _ _
        have hle2 : f u₁ - r₁ ≤ a := le_min (by linarith) (by linarith [(abs_le.mp hdist₁₂).2])
        exact ⟨by linarith, by linarith⟩
      have ha₂ : |a - f u₂| ≤ r₂ := by
        rw [abs_le]
        have hle1 : a ≤ f u₂ + r₂ := min_le_right _ _
        have hle2 : f u₂ - r₂ ≤ a := le_min (by linarith [(abs_le.mp hdist₁₂).1]) (by linarith)
        exact ⟨by linarith, by linarith⟩
      refine ⟨a, mem_closedThickening_iff.mpr ⟨f u₁, hfF u₁, ?_⟩,
        mem_closedThickening_iff.mpr ⟨f u₂, hfF u₂, ?_⟩⟩
      · rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hfin₁, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg lam₁)]
        exact ENNReal.ofReal_le_ofReal ha₁
      · rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hfin₂, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg lam₁)]
        exact ENNReal.ofReal_le_ofReal ha₂
  simpa [balancedRefinement_def, g, Set.sInter_range] using hne

/-- **Sharp Hausdorff-Lipschitz bound for the first balanced refinement in `ℝ`** (Proposition 5.1):
for `1 ≤ λ₁`, `hausdorffEDist (balancedRefinement λ₁ F x) (balancedRefinement λ₁ F y) ≤
λ₁ * edist x y`. -/
theorem hausdorffEDist_balancedRefinement_le_real {F : M → Set ℝ}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 ℝ) (hFS : HasFinsetLipschitzSelection F 2 1)
    {lam₁ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (x y : M) :
    Metric.hausdorffEDist (balancedRefinement lam₁ F x) (balancedRefinement lam₁ F y) ≤
      (lam₁ : ℝ≥0∞) * edist x y := by
  have hsub : ∀ a b : M, balancedRefinement lam₁ F b ⊆
      closedThickening (balancedRefinement lam₁ F a) ((lam₁ : ℝ≥0∞) * edist a b) := fun a b ↦ by
    let g : M → Set ℝ := fun z ↦ closedThickening (F z) ((lam₁ : ℝ≥0∞) * edist a z)
    have hcomm := sInter_closedThickening_eq_iInter_real (𝒦 := Set.range g)
      (by rintro _ ⟨z, rfl⟩; exact (hF z).2.1.isClosed_closedThickening _)
      (by rintro _ ⟨z, rfl⟩; exact (hF z).2.2.1.closedThickening _)
      (by simpa [g, Set.sInter_range, balancedRefinement_def] using
        (balancedRefinement_mem_compactConvexDimLe_real hF hFS hlam₁ a).1)
      ((lam₁ : ℝ≥0∞) * edist a b)
    rw [Set.sInter_range] at hcomm
    rw [show balancedRefinement lam₁ F a = ⋂ z : M, g z by simp [balancedRefinement_def, g], hcomm]
    refine Set.subset_iInter₂ fun _ ⟨z, hz⟩ ↦ ?_
    subst hz; rw [balancedRefinement_def]; refine (Set.iInter_subset _ z).trans ?_
    dsimp only [g]; rw [closedThickening_add, ← mul_add]
    exact closedThickening_mono Subset.rfl <| by
      gcongr; rw [add_comm, edist_comm a b]; exact edist_triangle b a z
  exact hausdorffEDist_le_of_closedThickening (edist_comm y x ▸ hsub y x) (hsub x y)

/-- **Repaired one-dimensional core theorem in `ℝ`** (Proposition 5.1): if
`F : M → compactConvexDimLe 1 ℝ` admits `1`-Lipschitz selections on all `2`-point subsets,
`1 ≤ λ₁`, and `λ₁ ≤ γ`, then `balancedRefinement λ₁ F` is a `γ`-core of `F`. (See
`Papers.arxiv_2102_07609.exists_counterexample_prop_x1dim_gamma_lt_lambda1` showing the necessity
of `λ₁ ≤ γ`.) -/
theorem isGammaCore_balancedRefinement_real {F : M → Set ℝ}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 ℝ) (hFS : HasFinsetLipschitzSelection F 2 1)
    {lam₁ γ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hγ : lam₁ ≤ γ) :
    IsGammaCore 1 γ F (balancedRefinement lam₁ F) := by
  refine ⟨zero_lt_one.trans_le (hlam₁.trans hγ),
    fun x ↦ balancedRefinement_mem_compactConvexDimLe_real hF hFS hlam₁ x,
    fun x ↦ balancedRefinement_subset lam₁ F x, fun x y ↦ ?_⟩
  exact (hausdorffEDist_balancedRefinement_le_real hF hFS hlam₁ x y).trans (by gcongr)

/-- **Stabilization of the one-dimensional balanced refinement in `ℝ`** (Proposition 5.1,
Eq. (1.14)): whenever `1 ≤ λ₁ ≤ γ`, `iteratedBalancedRefinement [λ₁, γ] F =
balancedRefinement λ₁ F`. -/
theorem iteratedBalancedRefinement_real_stabilization {F : M → Set ℝ}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 ℝ) (hFS : HasFinsetLipschitzSelection F 2 1)
    {lam₁ γ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hγ : lam₁ ≤ γ) :
    iteratedBalancedRefinement [lam₁, γ] F = balancedRefinement lam₁ F := by
  have hstab := (isGammaCore_iteratedBalancedRefinement_iff (zero_lt_one.trans_le (hlam₁.trans hγ))
    hF (lams := [lam₁])).mp (by simpa [iteratedBalancedRefinement_singleton] using
      isGammaCore_balancedRefinement_real hF hFS hlam₁ hγ)
  funext x; simpa [iteratedBalancedRefinement_singleton] using hstab.2 x

/-- **Resolution of `Metric.BalancedRefinementCoreConjectureFor M ℝ 1`** (Proposition 5.1,
Conjecture 1.8) with optimal parameters `γ = 1` and `lams = [1]`. -/
theorem balancedRefinementCoreConjectureFor_one_real :
    BalancedRefinementCoreConjectureFor M ℝ 1 := by
  refine ⟨1, [1], le_rfl, by simp [finitenessExponent_one_real], by simp, fun F hF hFS ↦ ?_⟩
  rw [finitenessNumber_one_real] at hFS
  simpa [iteratedBalancedRefinement_singleton] using
    isGammaCore_balancedRefinement_real hF hFS le_rfl le_rfl

/-- **Resolution of `Metric.BalancedRefinementStabilizationConjectureFor M ℝ 1`** (Proposition 5.1,
Conjecture 1.12). -/
theorem balancedRefinementStabilizationConjectureFor_one_real :
    BalancedRefinementStabilizationConjectureFor M ℝ 1 :=
  balancedRefinementCoreConjectureFor_one_real.stabilization

/-- **Exact `γ = 1` Finiteness Principle in `ℝ`** via
`Papers.arxiv_2102_07609.isGammaCore_balancedRefinement_real` and the `1`-Lipschitz midpoint
selector. -/
theorem hasFinitenessPrinciple_one_real : HasFinitenessPrinciple M ℝ 1 1 :=
  ⟨zero_lt_one, fun _ hF hFS ↦ exists_lipschitzSelection_of_isGammaCore_one
    (isGammaCore_balancedRefinement_real hF (finitenessNumber_one_real ▸ hFS) le_rfl le_rfl)⟩

private lemma nonempty_linearIsometryEquiv_real_of_finrank_eq_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X = 1) : Nonempty (X ≃ₗᵢ[ℝ] ℝ) := by
  have hpos : 0 < Module.finrank ℝ X := by omega
  have : Nontrivial X := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : X)
  let v : X := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hw
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  let S : Submodule ℝ X := Submodule.span ℝ ({v} : Set X)
  have hS_top : S = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv_ne, hdim])
  let φ : X ≃ₗ[ℝ] ℝ :=
    ((LinearEquiv.toSpanNonzeroSingleton ℝ X v hv_ne).trans (LinearEquiv.ofTop S hS_top)).symm
  refine ⟨{ φ with norm_map' := fun x ↦ ?_ }⟩
  have hx : φ.symm (φ x) = x := φ.symm_apply_apply x
  have hsym : ‖φ.symm (φ x)‖ = ‖φ x‖ := by
    change ‖(φ x) • v‖ = ‖φ x‖
    rw [norm_smul, hv_norm, mul_one]
  exact hsym.symm.trans (congrArg norm hx)

private lemma balancedRefinement_image_linearIsometryEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) (lam : ℝ≥0)
    (F : M → Set X) (x : M) :
    balancedRefinement lam (fun z ↦ e '' F z) x = e '' balancedRefinement lam F x := by
  ext y
  simp only [mem_balancedRefinement_iff, Set.mem_image]
  constructor
  · intro hy
    refine ⟨e.symm y, fun z ↦ ?_, e.apply_symm_apply y⟩
    obtain ⟨w, ⟨u, hu, rfl⟩, hwu⟩ := mem_closedThickening_iff.mp (hy z)
    refine mem_closedThickening_iff.mpr ⟨u, hu, ?_⟩
    rw [← e.isometry.edist_eq (e.symm y) u, e.apply_symm_apply y]
    exact hwu
  · rintro ⟨w, hw, rfl⟩ z
    obtain ⟨u, hu, hwu⟩ := mem_closedThickening_iff.mp (hw z)
    refine mem_closedThickening_iff.mpr ⟨e u, ⟨u, hu, rfl⟩, ?_⟩
    simpa [e.isometry.edist_eq] using hwu

/-- **Repaired one-dimensional core theorem in an arbitrary `1`-dimensional real normed space `X`**
(Proposition 5.1, `Module.finrank ℝ X = 1`): transferred via a linear isometry equivalence
`X ≃ₗᵢ[ℝ] ℝ` from `Papers.arxiv_2102_07609.isGammaCore_balancedRefinement_real`. -/
theorem isGammaCore_balancedRefinement_of_finrank_eq_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X = 1) {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 2 1)
    {lam₁ γ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (hγ : lam₁ ≤ γ) :
    IsGammaCore 1 γ F (balancedRefinement lam₁ F) := by
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv_real_of_finrank_eq_one hdim
  let F' : M → Set ℝ := fun z ↦ e '' F z
  have hF' : ∀ z, F' z ∈ compactConvexDimLe 1 ℝ :=
    fun z ↦ image_mem_compactConvexDimLe e.toContinuousLinearEquiv (hF z)
  have hFS' : HasFinsetLipschitzSelection F' 2 1 := fun S hS ↦ by
    obtain ⟨f, hfF, hflip⟩ := hFS S hS
    exact ⟨fun s ↦ e (f s), fun s ↦ ⟨f s, hfF s, rfl⟩,
      fun s t ↦ by simpa [e.isometry.edist_eq] using hflip s t⟩
  have hcore' := isGammaCore_balancedRefinement_real hF' hFS' hlam₁ hγ
  refine ⟨hcore'.1, fun x ↦ ?_, fun x ↦ balancedRefinement_subset lam₁ F x, fun x y ↦ ?_⟩
  · have himg : balancedRefinement lam₁ F x = e.symm '' balancedRefinement lam₁ F' x := by
      rw [balancedRefinement_image_linearIsometryEquiv e]
      ext w
      simp
    exact himg ▸ image_mem_compactConvexDimLe e.symm.toContinuousLinearEquiv (hcore'.2.1 x)
  · rw [← Metric.hausdorffEDist_image e.isometry, ← balancedRefinement_image_linearIsometryEquiv e,
      ← balancedRefinement_image_linearIsometryEquiv e]
    exact hcore'.2.2.2 x y

/-- **Resolution of `Metric.BalancedRefinementCoreConjectureFor M X 1`** (Proposition 5.1,
Conjecture 1.8) for any one-dimensional real normed vector space `X`
(`Module.finrank ℝ X = 1`). -/
theorem balancedRefinementCoreConjectureFor_one_of_finrank_eq_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X = 1) : BalancedRefinementCoreConjectureFor M X 1 := by
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv_real_of_finrank_eq_one hdim
  refine ⟨1, [1], le_rfl, ?_, by simp, fun F hF hFS ↦ ?_⟩
  · rw [finitenessExponent_congr 1 e.toContinuousLinearEquiv, finitenessExponent_one_real,
      List.length_singleton]
  · rw [finitenessNumber_congr 1 e.toContinuousLinearEquiv, finitenessNumber_one_real] at hFS
    simpa [iteratedBalancedRefinement_singleton] using
      isGammaCore_balancedRefinement_of_finrank_eq_one hdim hF hFS le_rfl le_rfl

/-- **Resolution of `Metric.BalancedRefinementStabilizationConjectureFor M X 1`**
(Proposition 5.1, Conjecture 1.12) for any one-dimensional real normed vector space `X`
(`Module.finrank ℝ X = 1`). -/
theorem balancedRefinementStabilizationConjectureFor_one_of_finrank_eq_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X = 1) : BalancedRefinementStabilizationConjectureFor M X 1 :=
  (balancedRefinementCoreConjectureFor_one_of_finrank_eq_one hdim).stabilization

/-- **Exact `γ = 1` Finiteness Principle** in any one-dimensional real normed vector space `X`
(`Module.finrank ℝ X = 1`). -/
theorem hasFinitenessPrinciple_one_of_finrank_eq_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X = 1) : HasFinitenessPrinciple M X 1 1 := by
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv_real_of_finrank_eq_one hdim
  refine ⟨zero_lt_one, fun F hF hFS ↦ ?_⟩
  rw [finitenessNumber_congr 1 e.toContinuousLinearEquiv, finitenessNumber_one_real] at hFS
  exact exists_lipschitzSelection_of_isGammaCore_one
    (isGammaCore_balancedRefinement_of_finrank_eq_one hdim hF hFS le_rfl le_rfl)

end RealBalancedRefinement

/-! ### 3. Source-divergence disproof for unguarded Proposition 5.1 -/

section RealSourceDivergence

/-- **Compiling disproof of the unguarded parameter claim in Proposition 5.1**: for every
`γ < λ₁` (in particular `λ₁ = 2`, `γ = 1` where both `1 ≤ λ₁` and `1 ≤ γ`), on the two-point metric
space `M = {0, 1} ⊆ ℝ` there exists `F : M → Metric.compactConvexDimLe 1 ℝ` satisfying
`Metric.HasFinsetLipschitzSelection F 2 1` whose `λ₁`-balanced refinement satisfies
`hausdorffEDist (F^[1] 0) (F^[1] 1) = λ₁ > γ * edist 0 1`, refuting
`Metric.IsGammaCore 1 γ F (Metric.balancedRefinement λ₁ F)`. -/
theorem exists_counterexample_prop_x1dim_gamma_lt_lambda1 {lam₁ γ : ℝ≥0} (hγ : γ < lam₁) :
    ∃ F : ({0, 1} : Set ℝ) → Set ℝ,
      (∀ x, F x ∈ compactConvexDimLe 1 ℝ) ∧
      HasFinsetLipschitzSelection F 2 1 ∧
      Metric.hausdorffEDist
          (balancedRefinement lam₁ F ⟨0, Or.inl rfl⟩)
          (balancedRefinement lam₁ F ⟨1, Or.inr rfl⟩) = (lam₁ : ℝ≥0∞) ∧
      (γ : ℝ≥0∞) * edist (⟨0, Or.inl rfl⟩ : ({0, 1} : Set ℝ)) ⟨1, Or.inr rfl⟩ <
        Metric.hausdorffEDist
          (balancedRefinement lam₁ F ⟨0, Or.inl rfl⟩)
          (balancedRefinement lam₁ F ⟨1, Or.inr rfl⟩) ∧
      ¬ IsGammaCore 1 γ F (balancedRefinement lam₁ F) := by
  let M : Set ℝ := {0, 1}
  let x₀ : M := ⟨0, Or.inl rfl⟩; let x₁ : M := ⟨1, Or.inr rfl⟩
  let F : M → Set ℝ := fun x ↦ if (x : ℝ) = 0 then Set.Icc (0 : ℝ) (lam₁ : ℝ) else Set.Icc 0 0
  have hed01 : edist x₀ x₁ = 1 := by
    change edist (0 : ℝ) 1 = 1; rw [edist_dist, Real.dist_eq]; norm_num
  have hF : ∀ x : M, F x ∈ compactConvexDimLe 1 ℝ := fun x ↦ by
    dsimp only [F]; split_ifs <;> exact mem_compactConvexDimLe_of_finrank_le (by simp)
      (Set.nonempty_Icc.mpr (by positivity)) isCompact_Icc (convex_Icc _ _)
  have hFS : HasFinsetLipschitzSelection F 2 1 :=
    HasLipschitzSelection.hasFinsetLipschitzSelection
      ⟨fun _ ↦ (0 : ℝ), fun x ↦ by dsimp only [F]; split_ifs <;> simp,
        (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩ 2
  have hbr0 : balancedRefinement lam₁ F x₀ = Set.Icc (0 : ℝ) (lam₁ : ℝ) := by
    refine Subset.antisymm ((balancedRefinement_subset lam₁ F x₀).trans_eq (by simp [F, x₀]))
      fun t ht ↦ mem_balancedRefinement_iff.mpr fun z ↦ ?_
    rcases z.2 with hz | hz
    · obtain rfl : z = x₀ := Subtype.ext hz; simpa [F, x₀] using ht
    · obtain rfl : z = x₁ := Subtype.ext hz
      refine mem_closedThickening_iff.mpr ⟨0, by simp [F, x₁], ?_⟩
      rw [hed01, mul_one, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg ht.1,
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ht.2
  have hbr1 : balancedRefinement lam₁ F x₁ = {0} := by
    refine Subset.antisymm ((balancedRefinement_subset lam₁ F x₁).trans fun t ht ↦ by
      simpa [F, x₁] using ht) fun t ht ↦ ?_
    obtain rfl : t = 0 := Set.mem_singleton_iff.mp ht
    exact mem_balancedRefinement_iff.mpr fun z ↦ mem_closedThickening_iff.mpr
      ⟨0, by dsimp only [F]; split_ifs <;> simp, by simp⟩
  have hhd_eq : Metric.hausdorffEDist (balancedRefinement lam₁ F x₀)
      (balancedRefinement lam₁ F x₁) = (lam₁ : ℝ≥0∞) := by
    rw [hbr0, hbr1]
    refine le_antisymm (hausdorffEDist_le_of_closedThickening
      (fun t ht ↦ mem_closedThickening_iff.mpr ⟨0, Set.mem_singleton 0, by
        rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg ht.1, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal ht.2⟩)
      fun t ht ↦ by
        obtain rfl : t = 0 := Set.mem_singleton_iff.mp ht
        exact subset_closedThickening _ _ ⟨le_rfl, NNReal.coe_nonneg lam₁⟩) ?_
    have hinf : Metric.infEDist (lam₁ : ℝ) ({0} : Set ℝ) ≤
        Metric.hausdorffEDist (Set.Icc (0 : ℝ) (lam₁ : ℝ)) {0} :=
      Metric.infEDist_le_hausdorffEDist_of_mem ⟨NNReal.coe_nonneg lam₁, le_rfl⟩
    have hval : Metric.infEDist (lam₁ : ℝ) ({0} : Set ℝ) = (lam₁ : ℝ≥0∞) := by
      rw [Metric.infEDist_singleton, edist_dist, Real.dist_eq, sub_zero,
        abs_of_nonneg (NNReal.coe_nonneg lam₁), ENNReal.ofReal_coe_nnreal]
    exact hval ▸ hinf
  have hlt : (γ : ℝ≥0∞) * edist x₀ x₁ <
      Metric.hausdorffEDist (balancedRefinement lam₁ F x₀) (balancedRefinement lam₁ F x₁) := by
    rw [hed01, mul_one, hhd_eq]; exact ENNReal.coe_lt_coe.mpr hγ
  exact ⟨F, hF, hFS, hhd_eq, hlt, fun hcore ↦ not_le_of_gt hlt (hcore.2.2.2 x₀ x₁)⟩

/-- Explicit `(λ₁, γ) = (2, 1)` specialization of
`Papers.arxiv_2102_07609.exists_counterexample_prop_x1dim_gamma_lt_lambda1`, where both
`1 ≤ (2 : ℝ≥0)` and `1 ≤ (1 : ℝ≥0)` hold yet `balancedRefinement 2 F` fails to be a `1`-core. -/
theorem exists_counterexample_prop_x1dim_two_one :
    (1 : ℝ≥0) ≤ 2 ∧ (1 : ℝ≥0) ≤ 1 ∧
    ∃ F : ({0, 1} : Set ℝ) → Set ℝ,
      (∀ x, F x ∈ compactConvexDimLe 1 ℝ) ∧
      HasFinsetLipschitzSelection F 2 1 ∧
      Metric.hausdorffEDist
          (balancedRefinement 2 F ⟨0, Or.inl rfl⟩)
          (balancedRefinement 2 F ⟨1, Or.inr rfl⟩) = (2 : ℝ≥0∞) ∧
      (1 : ℝ≥0∞) * edist (⟨0, Or.inl rfl⟩ : ({0, 1} : Set ℝ)) ⟨1, Or.inr rfl⟩ <
        Metric.hausdorffEDist
          (balancedRefinement 2 F ⟨0, Or.inl rfl⟩)
          (balancedRefinement 2 F ⟨1, Or.inr rfl⟩) ∧
      ¬ IsGammaCore 1 1 F (balancedRefinement 2 F) :=
  ⟨by norm_num, le_rfl,
    exists_counterexample_prop_x1dim_gamma_lt_lambda1 (lam₁ := 2) (γ := 1) (by norm_num)⟩

/-- Compiling refutation of the unguarded universal claim in Proposition 5.1 without the condition
`λ₁ ≤ γ`. -/
theorem not_forall_prop_x1dim_without_gamma_ge_lambda1 :
    ¬ ∀ (lam₁ γ : ℝ≥0), 1 ≤ lam₁ → 1 ≤ γ →
      ∀ {M : Type} [PseudoEMetricSpace M] (F : M → Set ℝ),
        (∀ x, F x ∈ compactConvexDimLe 1 ℝ) →
        HasFinsetLipschitzSelection F 2 1 →
        IsGammaCore 1 γ F (balancedRefinement lam₁ F) := by
  intro h
  obtain ⟨h2, h1, F, hF, hFS, -, -, hnot⟩ := exists_counterexample_prop_x1dim_two_one
  exact hnot (h 2 1 h2 h1 F hF hFS)

end RealSourceDivergence

/-! ### 4. Global closure of `m = 1` conjectures and 1D Finiteness Principle -/

section OneDimGlobalClosure

/-- **Resolution of `Metric.BalancedRefinementCoreConjectureFor M X 1`** (Conjecture 1.8) when
`X` is a subsingleton (`Module.rank ℝ X = 0`). -/
theorem balancedRefinementCoreConjectureFor_one_of_subsingleton
    {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Subsingleton X] : BalancedRefinementCoreConjectureFor M X 1 := by
  refine ⟨1, [], le_rfl, ?_, by simp, fun F hF _ ↦ ?_⟩
  · rw [finitenessExponent_def, rank_subsingleton']
    simp
  · refine ⟨zero_lt_one, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
    · simpa [iteratedBalancedRefinement_nil] using hF x
    · simp [iteratedBalancedRefinement_nil]
    · simp only [iteratedBalancedRefinement_nil]
      have hxy : F x = F y := Set.ext fun z ↦ by
        obtain ⟨a, ha⟩ := (hF x).1
        obtain ⟨b, hb⟩ := (hF y).1
        exact ⟨fun _ ↦ Subsingleton.elim b z ▸ hb, fun _ ↦ Subsingleton.elim a z ▸ ha⟩
      rw [hxy, Metric.hausdorffEDist_self]
      exact zero_le

/-- **Global resolution of Shvartsman's balanced-refinement core conjecture at `m = 1`**
(Conjecture 1.8): `Metric.BalancedRefinementCoreConjecture.{u, v} 1` holds unconditionally for all
extended pseudometric spaces `M : Type u` and real Banach spaces `X : Type v` (combining the
`Subsingleton`, `finrank = 1`, and `1 < Module.rank ℝ X` cases). -/
theorem balancedRefinementCoreConjecture_one.{u, v} :
    BalancedRefinementCoreConjecture.{u, v} 1 := by
  intro M _ X _ _ _
  rcases subsingleton_or_nontrivial X with hsub | _
  · exact balancedRefinementCoreConjectureFor_one_of_subsingleton
  · rcases lt_or_ge (1 : Cardinal) (Module.rank ℝ X) with hlt | hle
    · exact balancedRefinementCoreConjectureFor_one_of_one_lt_rank hlt
    · have : FiniteDimensional ℝ X :=
        Module.rank_lt_aleph0_iff.mp (hle.trans_lt Cardinal.one_lt_aleph0)
      have hpos : 0 < Module.finrank ℝ X := Module.finrank_pos
      have hfin_le : Module.finrank ℝ X ≤ 1 := by
        simpa [Module.finrank] using Cardinal.toNat_le_toNat hle Cardinal.one_lt_aleph0
      exact balancedRefinementCoreConjectureFor_one_of_finrank_eq_one (by omega)

/-- **Global resolution of Shvartsman's balanced-refinement stabilization conjecture at `m = 1`**
(Conjecture 1.12): `Metric.BalancedRefinementStabilizationConjecture.{u, v} 1` holds
unconditionally for all extended pseudometric spaces `M : Type u` and real Banach spaces
`X : Type v`. -/
theorem balancedRefinementStabilizationConjecture_one.{u, v} :
    BalancedRefinementStabilizationConjecture.{u, v} 1 :=
  (balancedRefinementCoreConjecture_iff_stabilization.{u, v} 1).mp
    balancedRefinementCoreConjecture_one.{u, v}

/-- **Global one-dimensional Finiteness Principle** (Theorem 1.10, Proposition 5.1): for
every extended pseudometric space `M` and every real normed vector space `X`,
`Metric.HasFinitenessPrinciple M X 1 15` holds unconditionally (combining `Subsingleton` `1 ≤ 15`,
`Module.finrank ℝ X = 1` `1 ≤ 15`, and `1 < Module.rank ℝ X` `15`). -/
theorem hasFinitenessPrinciple_one (M X : Type*) [PseudoEMetricSpace M] [NormedAddCommGroup X]
    [NormedSpace ℝ X] : HasFinitenessPrinciple M X 1 15 := by
  rcases subsingleton_or_nontrivial X with hsub | _
  · refine HasFinitenessPrinciple.mono_const (by norm_num : (1 : ℝ≥0) ≤ 15) ?_
    refine ⟨zero_lt_one, fun F hF _ ↦ ⟨fun _ ↦ (0 : X), fun x ↦ ?_, ?_⟩⟩
    · obtain ⟨w, hw⟩ := (hF x).1
      exact hsub.elim w 0 ▸ hw
    · exact (LipschitzWith.const 0).weaken zero_le_one
  · rcases lt_or_ge (1 : Cardinal) (Module.rank ℝ X) with hlt | hle
    · exact hasFinitenessPrinciple_one_banach_of_one_lt_rank hlt
    · have : FiniteDimensional ℝ X :=
        Module.rank_lt_aleph0_iff.mp (hle.trans_lt Cardinal.one_lt_aleph0)
      have hpos : 0 < Module.finrank ℝ X := Module.finrank_pos
      have hfin_le : Module.finrank ℝ X ≤ 1 := by
        simpa [Module.finrank] using Cardinal.toNat_le_toNat hle Cardinal.one_lt_aleph0
      exact (hasFinitenessPrinciple_one_of_finrank_eq_one (by omega)).mono_const (by norm_num)

end OneDimGlobalClosure

end

end Papers.arxiv_2102_07609
