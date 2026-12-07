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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2102_07609.Section2BallInter

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Two-Dimensional Helly Theorems and Three-Set Inclusions (`arXiv:2102.07609v2`, Section 2.3)

Complete formalization (under standard Lean axioms) of Parts 5–6 of Section 2 (*Neighborhoods of
intersections of convex sets in a Banach space*) of Pavel Shvartsman, *On the Core of a Low
Dimensional Set-Valued Mapping*, `arXiv:2102.07609v2`
(`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`, lines `2382–2521`).

## Main declarations

- **Two-dimensional Helly theorems and three-set neighborhood inclusions**:
  `Papers.arxiv_2102_07609.helly_theorem_fin_two`,
  `Papers.arxiv_2102_07609.helly_theorem_bounded_two`,
  `Papers.arxiv_2102_07609.helly_theorem_two`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_modulusOfSquareness`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_banach`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_banach_of_finrank_eq_two`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_hilbert`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_hilbert_of_finrank_eq_two`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_hilbert_three`.

## Source correspondence

- Theorem 2.5, Proposition 2.6:
  `Papers.arxiv_2102_07609.helly_theorem_fin_two`,
  `Papers.arxiv_2102_07609.helly_theorem_bounded_two`,
  `Papers.arxiv_2102_07609.helly_theorem_two`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_banach`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_hilbert`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_hilbert_three`.
-/

namespace Papers.arxiv_2102_07609

public section

open Convex
open scoped ENNReal Pointwise

/-! ### 5. Two-dimensional Helly intersection theorem (Theorem 2.5) -/

section HellyTwo

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Two-dimensional Helly theorem for finite families** (Theorem 2.5, finite branch): in a
real normed vector space of dimension at most `2`, if every subfamily of at most `3` sets from a
finite family of convex sets has nonempty intersection, then the whole finite family has nonempty
intersection. -/
theorem helly_theorem_fin_two {ι : Type*} {F : ι → Set X} {s : Finset ι}
    (hdim : Module.finrank ℝ X ≤ 2) (h_convex : ∀ i ∈ s, Convex ℝ (F i))
    (h_inter : ∀ I ⊆ s, I.card ≤ 3 → (⋂ i ∈ I, F i).Nonempty) : (⋂ i ∈ s, F i).Nonempty :=
  Convex.helly_theorem' h_convex fun I hI_sub hI_card ↦ h_inter I hI_sub (by omega)

/-- **Two-dimensional Helly theorem with a bounded member** (Theorem 2.5, bounded branch): in a
real normed vector space of dimension at most `2`, if `F` is an indexed family of closed convex
sets at least one of which is bounded, and every finite subfamily of at most `3` indices has
nonempty intersection, then `⋂ i, F i` is nonempty. -/
theorem helly_theorem_bounded_two {ι : Type*} {F : ι → Set X} (hdim : Module.finrank ℝ X ≤ 2)
    (h_closed : ∀ i, IsClosed (F i)) (h_convex : ∀ i, Convex ℝ (F i))
    (h_bounded : ∃ i₀, Bornology.IsBounded (F i₀))
    (h_inter : ∀ I : Finset ι, I.card ≤ 3 → (⋂ i ∈ I, F i).Nonempty) : (⋂ i, F i).Nonempty := by
  classical
  obtain ⟨i₀, hi₀_bdd⟩ := h_bounded
  rw [(Set.inter_eq_right.mpr (Set.iInter_subset F i₀)).symm]
  refine (Metric.isCompact_of_isClosed_isBounded (h_closed i₀) hi₀_bdd).inter_iInter_nonempty
    F h_closed fun I ↦ ?_
  simpa [Finset.set_biInter_insert] using
    (helly_theorem_fin_two (s := insert i₀ I) hdim (fun i _ ↦ h_convex i) fun J _ ↦ h_inter J)

/-- **Unified two-dimensional Helly intersection theorem** (Theorem 2.5): for any collection
`𝒦` of closed convex sets in a real normed vector space of dimension at most `2` such that `𝒦` is
finite or contains at least one bounded member, if every subfamily of at most `3` sets has nonempty
intersection, then `⋂₀ 𝒦` is nonempty. -/
theorem helly_theorem_two {𝒦 : Set (Set X)} (hdim : Module.finrank ℝ X ≤ 2)
    (h_closed : ∀ K ∈ 𝒦, IsClosed K) (h_convex : ∀ K ∈ 𝒦, Convex ℝ K)
    (h_fin_or_bdd : 𝒦.Finite ∨ ∃ K ∈ 𝒦, Bornology.IsBounded K)
    (h_inter : ∀ G : Finset (Set X), (G : Set (Set X)) ⊆ 𝒦 → G.card ≤ 3 →
      (⋂₀ (G : Set (Set X))).Nonempty) : (⋂₀ 𝒦).Nonempty := by
  classical
  rcases h_fin_or_bdd with hfin | ⟨K₀, hK₀_mem, hK₀_bdd⟩
  · let s : Finset (Set X) := hfin.toFinset
    have hs_eq : ⋂₀ 𝒦 = ⋂ K ∈ s, K := by ext x; simp [s]
    rw [hs_eq]
    exact helly_theorem_fin_two hdim (fun K hK ↦ h_convex K (hfin.mem_toFinset.mp hK))
      fun G hG_sub hG_card ↦ by
        simpa [Set.sInter_eq_biInter] using
          h_inter G (fun K hK ↦ hfin.mem_toFinset.mp (hG_sub hK)) hG_card
  · rw [Set.sInter_eq_iInter]
    refine helly_theorem_bounded_two hdim (fun K ↦ h_closed K.1 K.2) (fun K ↦ h_convex K.1 K.2)
      ⟨⟨K₀, hK₀_mem⟩, hK₀_bdd⟩ fun I hI_card ↦ ?_
    let G : Finset (Set X) := I.image Subtype.val
    have hG_sub : (G : Set (Set X)) ⊆ 𝒦 := fun K hK ↦ by
      rcases Finset.mem_image.mp hK with ⟨⟨_, hK'⟩, _, rfl⟩; exact hK'
    simpa [G, Set.sInter_eq_biInter] using h_inter G hG_sub (Finset.card_image_le.trans hI_card)

end HellyTwo

/-! ### 6. Three-set neighborhood inclusions in dimension at most two (Proposition 2.6) -/

private lemma one_add_two_mul_banachSquarenessBound_inv {L : ℝ} (hL : 1 < L) :
    1 + 2 * banachSquarenessBound (1 / L) = banachBallInterFactor L := by
  rw [banachSquarenessBound_def, banachBallInterFactor_def]
  have hL_ne : L ≠ 0 := by linarith
  have hsub_ne : 1 - 1 / L ≠ 0 := fun h ↦ by
    have h1 : 1 / L = 1 := by linarith
    rw [div_eq_one_iff_eq hL_ne] at h1; linarith
  field_simp [hL_ne, (by linarith : L - 1 ≠ 0), hsub_ne]; ring

private lemma one_add_two_mul_hilbertSquarenessBound_inv {L : ℝ} (hL : 1 < L) :
    1 + 2 * hilbertSquarenessBound (1 / L) = hilbertBallInterFactor L := by
  rw [hilbertSquarenessBound_eq_one_div_sqrt (by positivity) ((div_lt_one (by linarith)).mpr hL),
    hilbertBallInterFactor_def]
  have hL_pos : 0 < L := by linarith
  have hL2_pos : 0 < L ^ 2 - 1 := by nlinarith
  rw [show 1 - (1 / L) ^ 2 = (L ^ 2 - 1) / L ^ 2 by field_simp [hL_pos.ne'],
    Real.sqrt_div hL2_pos.le, Real.sqrt_sq hL_pos.le]
  field_simp [hL_pos.ne', (Real.sqrt_pos.mpr hL2_pos).ne']

private lemma nonempty_inter_inflated_closedBall_of_mem {X : Type*} [NormedAddCommGroup X]
    {C C₁ : Set X} {a : X} {r L ε : ℝ} (hr : 0 < r) (hL : 1 < L)
    (ha : a ∈ ((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) :
    (C₁ ∩ (C + Metric.closedBall (0 : X) r) ∩ Metric.closedBall a (L * r + ε)).Nonempty := by
  obtain ⟨b, ⟨hb_C₁r, hb_C⟩, u, hu_ε, rfl⟩ := Set.mem_add.mp ha
  obtain ⟨b₁, hb₁_C₁, v, hv_r, rfl⟩ := Set.mem_add.mp hb_C₁r
  have hu_norm : ‖u‖ ≤ ε := by simpa using Metric.mem_closedBall.mp hu_ε
  have hv_norm : ‖v‖ ≤ r := by simpa using Metric.mem_closedBall.mp hv_r
  refine ⟨b₁, ⟨hb₁_C₁, Set.mem_add.mpr ⟨b₁ + v, hb_C, -v, ?_, by abel⟩⟩, ?_⟩
  · rwa [Metric.mem_closedBall, dist_zero_right, norm_neg]
  · rw [Metric.mem_closedBall, dist_eq_norm, show b₁ - (b₁ + v + u) = -(v + u) by abel, norm_neg]
    exact (norm_add_le v u).trans ((add_le_add hv_norm hu_norm).trans (by nlinarith))

section ThreeSetInclusion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private lemma inter_three_add_closedBall_subset_of_ball_inter
    (hdim : Module.finrank ℝ X ≤ 2) {C C₁ C₂ : Set X}
    (hC : Convex ℝ C) (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    {r L ε θ : ℝ} (hr : 0 < r)
    (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty)
    (hL : 1 < L)
    (hball : ∀ x : X, (C ∩ Metric.closedBall x r).Nonempty →
      (C + Metric.closedBall (0 : X) ε) ∩ Metric.closedBall x (L * r + ε) ⊆
        (C ∩ Metric.closedBall x (L * r)) + Metric.closedBall (0 : X) (θ * ε)) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ∩
        (((C₂ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r)) ∩ C) +
        Metric.closedBall (0 : X) (θ * ε) := by
  rintro a ⟨⟨ha₁₂, ha₁⟩, ha₂⟩
  let F : Fin 4 → Set X :=
    ![C₁, C₂, C + Metric.closedBall (0 : X) r, Metric.closedBall a (L * r + ε)]
  have hF_conv : ∀ i ∈ (Finset.univ : Finset (Fin 4)), Convex ℝ (F i) := fun i _ ↦ by
    fin_cases i <;> [exact hC₁; exact hC₂; exact hC.add (convex_closedBall 0 r);
      exact convex_closedBall a (L * r + ε)]
  have h4_ne : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), F i).Nonempty := by
    refine helly_theorem_fin_two hdim hF_conv fun I _ hI_card ↦ ?_
    have hex_omit : ∃ k : Fin 4, k ∉ I := by
      by_contra hall; push Not at hall
      rw [Finset.eq_univ_iff_forall.mpr hall] at hI_card; norm_num at hI_card
    obtain ⟨k, hk⟩ := hex_omit
    fin_cases k
    · obtain ⟨x₀, hx₀⟩ := nonempty_inter_inflated_closedBall_of_mem hr hL ha₂
      refine ⟨x₀, Set.mem_biInter fun i hi ↦ ?_⟩
      fin_cases i <;> [exact (hk hi).elim; exact hx₀.1.1; exact hx₀.1.2; exact hx₀.2]
    · obtain ⟨x₀, hx₀⟩ := nonempty_inter_inflated_closedBall_of_mem hr hL ha₁
      refine ⟨x₀, Set.mem_biInter fun i hi ↦ ?_⟩
      fin_cases i <;> [exact hx₀.1.1; exact (hk hi).elim; exact hx₀.1.2; exact hx₀.2]
    · obtain ⟨x₀, hx₀_C₁₂, u, hu, rfl⟩ := Set.mem_add.mp ha₁₂
      have hx₀_ball : x₀ ∈ Metric.closedBall (x₀ + u) (L * r + ε) := by
        rw [Metric.mem_closedBall, dist_eq_norm, show x₀ - (x₀ + u) = -u by abel, norm_neg]
        simpa using Metric.mem_closedBall.mp hu
      refine ⟨x₀, Set.mem_biInter fun i hi ↦ ?_⟩
      fin_cases i <;> [exact hx₀_C₁₂.1; exact hx₀_C₁₂.2; exact (hk hi).elim; exact hx₀_ball]
    · obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨x₀, Set.mem_biInter fun i hi ↦ ?_⟩
      fin_cases i <;> [exact hx₀.1.1; exact hx₀.1.2; exact hx₀.2; exact (hk hi).elim]
  obtain ⟨x, hx_all⟩ := h4_ne
  have hx₀ : x ∈ C₁ := by simpa [F] using Set.mem_iInter₂.mp hx_all 0 (Finset.mem_univ 0)
  have hx₁ : x ∈ C₂ := by simpa [F] using Set.mem_iInter₂.mp hx_all 1 (Finset.mem_univ 1)
  have hx₂ : x ∈ C + Metric.closedBall (0 : X) r :=
    by simpa [F] using Set.mem_iInter₂.mp hx_all 2 (Finset.mem_univ 2)
  have hx₃ : x ∈ Metric.closedBall a (L * r + ε) :=
    by simpa [F] using Set.mem_iInter₂.mp hx_all 3 (Finset.mem_univ 3)
  have hCx_ne : (C ∩ Metric.closedBall x r).Nonempty := by
    obtain ⟨c₀, hc₀, v₀, hv₀, rfl⟩ := Set.mem_add.mp hx₂
    refine ⟨c₀, hc₀, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, show c₀ - (c₀ + v₀) = -v₀ by abel, norm_neg]
    simpa using Metric.mem_closedBall.mp hv₀
  have ha_Cε : a ∈ C + Metric.closedBall (0 : X) ε := by
    obtain ⟨b, hb, u, hu, rfl⟩ := Set.mem_add.mp ha₁; exact Set.mem_add.mpr ⟨b, hb.2, u, hu, rfl⟩
  have ha_xball : a ∈ Metric.closedBall x (L * r + ε) :=
    Metric.mem_closedBall.mpr (dist_comm x a ▸ Metric.mem_closedBall.mp hx₃)
  obtain ⟨y, ⟨hyC, hy_ball⟩, w, hw, rfl⟩ := Set.mem_add.mp (hball x hCx_ne ⟨ha_Cε, ha_xball⟩)
  refine Set.mem_add.mpr ⟨y, ⟨Set.mem_add.mpr ⟨x, ⟨hx₀, hx₁⟩, y - x, ?_, by abel⟩, hyC⟩, w, hw, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact Metric.mem_closedBall.mp hy_ball

/-- Modulus-of-squareness master form of the two-dimensional three-set neighborhood inclusion
(Proposition 2.6). -/
theorem inter_three_add_closedBall_subset_modulusOfSquareness (hdim : Module.finrank ℝ X ≤ 2)
    {C C₁ C₂ : Set X} (hC : Convex ℝ C) (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) {r L ε : ℝ}
    (hr : 0 < r) (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty)
    (hL : 1 < L) (hε : 0 < ε) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ∩
        (((C₂ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r)) ∩ C) +
        Metric.closedBall (0 : X) ((1 + 2 * modulusOfSquareness X (1 / L)) * ε) :=
  inter_three_add_closedBall_subset_of_ball_inter hdim hC hC₁ hC₂ hr hne hL
    fun x hCx ↦ inter_add_closedBall_subset_modulusOfSquareness hC x hr.le hCx hε hL

/-- **Two-dimensional Banach three-set neighborhood inclusion** (Proposition 2.6). -/
theorem inter_three_add_closedBall_subset_banach (hdim : Module.finrank ℝ X ≤ 2)
    {C C₁ C₂ : Set X} (hC : Convex ℝ C) (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) {r L ε : ℝ}
    (hr : 0 < r) (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty)
    (hL : 1 < L) (hε : 0 < ε) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ∩
        (((C₂ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r)) ∩ C) +
        Metric.closedBall (0 : X) (banachBallInterFactor L * ε) := by
  refine (inter_three_add_closedBall_subset_modulusOfSquareness hdim hC hC₁ hC₂ hr hne hL hε).trans
    (Set.add_subset_add_left (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right ?_ hε.le)))
  have hξ := modulusOfSquareness_le_banachSquarenessBound X (by positivity)
    ((div_lt_one (by linarith)).mpr hL)
  linarith [one_add_two_mul_banachSquarenessBound_inv hL]

/-- Exact two-dimensional specialization (`Module.finrank ℝ X = 2`) of
`Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_banach` (Proposition 2.6). -/
theorem inter_three_add_closedBall_subset_banach_of_finrank_eq_two (hdim : Module.finrank ℝ X = 2)
    {C C₁ C₂ : Set X} (hC : Convex ℝ C) (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) {r L ε : ℝ}
    (hr : 0 < r) (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty)
    (hL : 1 < L) (hε : 0 < ε) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ∩
        (((C₂ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r)) ∩ C) +
        Metric.closedBall (0 : X) (banachBallInterFactor L * ε) :=
  inter_three_add_closedBall_subset_banach hdim.le hC hC₁ hC₂ hr hne hL hε

end ThreeSetInclusion

section HilbertThreeSetInclusion

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Two-dimensional Euclidean three-set neighborhood inclusion** (Proposition 2.6, Euclidean
case). -/
theorem inter_three_add_closedBall_subset_hilbert (hdim : Module.finrank ℝ X ≤ 2)
    {C C₁ C₂ : Set X} (hC : Convex ℝ C) (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) {r L ε : ℝ}
    (hr : 0 < r) (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty)
    (hL : 1 < L) (hε : 0 < ε) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ∩
        (((C₂ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r)) ∩ C) +
        Metric.closedBall (0 : X) (hilbertBallInterFactor L * ε) := by
  refine (inter_three_add_closedBall_subset_modulusOfSquareness hdim hC hC₁ hC₂ hr hne hL hε).trans
    (Set.add_subset_add_left (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right ?_ hε.le)))
  have hξ := modulusOfSquareness_le_hilbertSquarenessBound X (by positivity)
    ((div_lt_one (by linarith)).mpr hL)
  linarith [one_add_two_mul_hilbertSquarenessBound_inv hL]

/-- Exact two-dimensional specialization (`Module.finrank ℝ X = 2`) of
`Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_hilbert` (Proposition 2.6). -/
theorem inter_three_add_closedBall_subset_hilbert_of_finrank_eq_two (hdim : Module.finrank ℝ X = 2)
    {C C₁ C₂ : Set X} (hC : Convex ℝ C) (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) {r L ε : ℝ}
    (hr : 0 < r) (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty)
    (hL : 1 < L) (hε : 0 < ε) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ∩
        (((C₂ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r)) ∩ C) +
        Metric.closedBall (0 : X) (hilbertBallInterFactor L * ε) :=
  inter_three_add_closedBall_subset_hilbert hdim.le hC hC₁ hC₂ hr hne hL hε

/-- Sharp two-dimensional Euclidean three-set neighborhood inclusion at `L = 3` (Proposition 2.6),
improving the outer Minkowski-ball factor from $\theta(3) = 1 + 3 / \sqrt{2}$ to $5 / 2$ via
`Papers.arxiv_2102_07609.inter_add_closedBall_subset_hilbert_three`. -/
theorem inter_three_add_closedBall_subset_hilbert_three (hdim : Module.finrank ℝ X ≤ 2)
    {C C₁ C₂ : Set X} (hC : Convex ℝ C) (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) {r ε : ℝ}
    (hr : 0 < r) (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty) (hε : 0 < ε) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (3 * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ∩
        (((C₂ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (3 * r)) ∩ C) +
        Metric.closedBall (0 : X) ((5 / 2 : ℝ) * ε) :=
  inter_three_add_closedBall_subset_of_ball_inter hdim hC hC₁ hC₂ hr hne (by norm_num)
    fun x hCx ↦ inter_add_closedBall_subset_hilbert_three hC x hr.le hCx hε

end HilbertThreeSetInclusion

end

end Papers.arxiv_2102_07609
