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
public import Papers.arxiv_2102_07609.Section2BallInter

/-!
# One-Dimensional Helly Theorem and First Balanced Refinements (`arXiv:2102.07609v2`, Section 4.1)

Formalization (under standard Lean axioms) of the one-dimensional Helly intersection theorem, the
one-dimensional three-set neighborhood inclusions, intersection-thickening commutation, and the
one-step balanced refinement properties of Pavel Shvartsman, *On the Core of a Low Dimensional
Set-Valued Mapping*, `arXiv:2102.07609v2` (`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`, lines
`3921–4305`). All results hold in arbitrary (possibly infinite-dimensional) real normed vector
spaces `X` and extended pseudometric spaces `M`, with zero finite-dimensionality or completeness
assumptions.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_07609`:

- **One-dimensional Helly theorem and convex-set intersection neighborhoods**:
  - `Papers.arxiv_2102_07609.helly_theorem_dimLe_one`: one-dimensional Helly intersection theorem
    (Theorem 4.1) for a collection of closed convex sets containing a member
    `K₀ ∈ Metric.compactConvexDimLe 1 X` in an arbitrary real normed space `X`.
  - `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_dimLe_one_modulusOfSquareness`,
    `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_dimLe_one_banach`,
    `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_dimLe_one_hilbert`: one-dimensional
    three-set neighborhood inclusions (Proposition 4.2) in arbitrary real normed and inner product
    spaces.
  - `Papers.arxiv_2102_07609.sInter_add_closedBall_eq_iInter_dimLe_one`,
    `Papers.arxiv_2102_07609.sInter_closedThickening_eq_iInter_dimLe_one`:
    intersection-thickening commutation (Lemma 4.4) for both finite real radii and extended
    radii `r : ℝ≥0∞`.
- **First balanced refinement and two-point orbit**:
  - `Papers.arxiv_2102_07609.balancedRefinement_mem_compactConvexDimLe_one`,
    `Papers.arxiv_2102_07609.balancedRefinement_closedThickening_eq_iInter`: one-step refinement
    membership in `Metric.compactConvexDimLe 1 X` and thickening representation (Lemma 4.5).
  - `Papers.arxiv_2102_07609.secondBalancedRefinementOrbit`,
    `Papers.arxiv_2102_07609.secondBalancedRefinementOrbit_def`,
    `Papers.arxiv_2102_07609.secondBalancedRefinementOrbit_self`: two-point orbit sets
    `\tilde{T}_x(u, u')` (Eq. (4.12)).

## Source correspondence

- Theorem 4.1: `Papers.arxiv_2102_07609.helly_theorem_dimLe_one`.
- Proposition 4.2, Eq. (4.1):
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_dimLe_one_modulusOfSquareness`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_dimLe_one_banach`,
  `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_dimLe_one_hilbert`.
- Lemma 4.4: `Papers.arxiv_2102_07609.sInter_add_closedBall_eq_iInter_dimLe_one`,
  `Papers.arxiv_2102_07609.sInter_closedThickening_eq_iInter_dimLe_one`.
- Claim 4.3, Lemma 4.5, Eq. (4.10):
  `Papers.arxiv_2102_07609.balancedRefinement_mem_compactConvexDimLe_one`,
  `Papers.arxiv_2102_07609.balancedRefinement_closedThickening_eq_iInter`.
- Eq. (4.12): `Papers.arxiv_2102_07609.secondBalancedRefinementOrbit`,
  `Papers.arxiv_2102_07609.secondBalancedRefinementOrbit_def`,
  `Papers.arxiv_2102_07609.secondBalancedRefinementOrbit_self`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2102_07609

public section

open Set Convex Metric
open scoped NNReal ENNReal Pointwise

/-! ### 1. One-dimensional Helly theorem (Theorem 4.1) -/

section HellyOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_line_parametrization_of_mem_compactConvexDimLe_one {K₀ : Set X}
    (hK₀ : K₀ ∈ Metric.compactConvexDimLe 1 X) :
    ∃ (x₀ v : X), ∀ x ∈ K₀, ∃ t : ℝ, x = x₀ + t • v := by
  obtain ⟨x₀, hx₀⟩ := hK₀.1
  have hrank : Module.rank ℝ (vectorSpan ℝ K₀) ≤ 1 := by
    have h := hK₀.2.2.2
    rwa [direction_affineSpan] at h
  rcases subsingleton_or_nontrivial (vectorSpan ℝ K₀) with hsub | ⟨⟨⟨v, hv_mem⟩, ⟨w, hw_mem⟩, hne⟩⟩
  · refine ⟨x₀, 0, fun x hx ↦ ⟨0, ?_⟩⟩
    have hdiff : (⟨x - x₀, by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx hx₀⟩ :
        vectorSpan ℝ K₀) = 0 := Subsingleton.elim _ _
    have hzero : x - x₀ = 0 := congrArg Subtype.val hdiff
    rw [zero_smul, add_zero, eq_of_sub_eq_zero hzero]
  · have hex_nz : ∃ v : vectorSpan ℝ K₀, v ≠ 0 := by
      by_cases hv0 : (⟨v, hv_mem⟩ : vectorSpan ℝ K₀) = 0
      · exact ⟨⟨w, hw_mem⟩, fun hw0 ↦ hne (hv0.trans hw0.symm)⟩
      · exact ⟨⟨v, hv_mem⟩, hv0⟩
    obtain ⟨⟨u, hu_mem⟩, hu_ne⟩ := hex_nz
    have hu_val_ne : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
    refine ⟨x₀, u, fun x hx ↦ ?_⟩
    have hdiff_mem : x - x₀ ∈ vectorSpan ℝ K₀ := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx hx₀
    have hfin : Module.Finite ℝ (vectorSpan ℝ K₀) :=
      Module.finite_of_rank_eq_nat (n := 1) <| le_antisymm hrank <| by
        have hpos : (0 : Cardinal) < Module.rank ℝ (vectorSpan ℝ K₀) :=
          rank_pos_iff_nontrivial.mpr ⟨⟨⟨u, hu_mem⟩, 0, hu_ne⟩⟩
        rcases lt_or_ge (Module.rank ℝ (vectorSpan ℝ K₀)) Cardinal.aleph0 with hlt | hge
        · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
          rw [hn] at hpos ⊢
          exact Nat.cast_le.mpr (by exact_mod_cast hpos : 0 < n)
        · exact Cardinal.natCast_lt_aleph0.le.trans hge
    have hfinrank : Module.finrank ℝ (vectorSpan ℝ K₀) = 1 := by
      have hfr : (Module.finrank ℝ (vectorSpan ℝ K₀) : Cardinal) = 1 := by
        rw [Module.finrank_eq_rank]
        exact le_antisymm hrank (by
          have hpos : (0 : Cardinal) < Module.rank ℝ (vectorSpan ℝ K₀) :=
            rank_pos_iff_nontrivial.mpr ⟨⟨⟨u, hu_mem⟩, 0, hu_ne⟩⟩
          rcases lt_or_ge (Module.rank ℝ (vectorSpan ℝ K₀)) Cardinal.aleph0 with hlt | hge
          · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
            rw [hn] at hpos ⊢
            exact Nat.cast_le.mpr (by exact_mod_cast hpos : 0 < n)
          · exact Cardinal.natCast_lt_aleph0.le.trans hge)
      exact_mod_cast hfr
    have hspan_top : Submodule.span ℝ ({(⟨u, hu_mem⟩ : vectorSpan ℝ K₀)} :
        Set (vectorSpan ℝ K₀)) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton hu_ne, hfinrank]
    have hmem_span : (⟨x - x₀, hdiff_mem⟩ : vectorSpan ℝ K₀) ∈
        Submodule.span ℝ ({(⟨u, hu_mem⟩ : vectorSpan ℝ K₀)} : Set (vectorSpan ℝ K₀)) := by
      rw [hspan_top]; trivial
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem_span
    refine ⟨t, ?_⟩
    have ht_val : t • u = x - x₀ := congrArg Subtype.val ht
    rw [ht_val, add_sub_cancel]

private lemma helly_real_compact_convex {ι : Type*} {I : ι → Set ℝ}
    (hcomp : ∀ i, IsCompact (I i)) (hconv : ∀ i, Convex ℝ (I i))
    (hpair : ∀ i j, (I i ∩ I j).Nonempty) : (⋂ i, I i).Nonempty := by
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · exact ⟨0, by simp⟩
  have hne : ∀ i, (I i).Nonempty := fun i ↦ (hpair i i).mono Set.inter_subset_left
  let a : ι → ℝ := fun i ↦ sInf (I i)
  let b : ι → ℝ := fun i ↦ sSup (I i)
  have ha_mem : ∀ i, a i ∈ I i := fun i ↦ (hcomp i).sInf_mem (hne i)
  have hb_mem : ∀ i, b i ∈ I i := fun i ↦ (hcomp i).sSup_mem (hne i)
  have hab : ∀ i j, a i ≤ b j := fun i j ↦ by
    obtain ⟨t, hti, htj⟩ := hpair i j
    exact (csInf_le (hcomp i).bddBelow hti).trans (le_csSup (hcomp j).bddAbove htj)
  have hbdd_a : BddAbove (Set.range a) := ⟨b i₀, by rintro _ ⟨i, rfl⟩; exact hab i i₀⟩
  let t₀ : ℝ := sSup (Set.range a)
  refine ⟨t₀, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hle_t₀ : a i ≤ t₀ := le_csSup hbdd_a ⟨i, rfl⟩
  have ht₀_le : t₀ ≤ b i :=
    csSup_le ⟨a i₀, ⟨i₀, rfl⟩⟩ (by rintro _ ⟨j, rfl⟩; exact hab j i)
  exact (hconv i).ordConnected.out (ha_mem i) (hb_mem i) ⟨hle_t₀, ht₀_le⟩

/-- **One-dimensional Helly intersection theorem** (Theorem 4.1): in an arbitrary real normed
vector space `X`, let `𝒦` be a collection of closed convex sets and let
`K₀ ∈ Metric.compactConvexDimLe 1 X`. If `K₀` has a common point with any two members of `𝒦`, then
`K₀ ∩ ⋂₀ 𝒦` (and hence `⋂₀ 𝒦`) is nonempty. -/
theorem helly_theorem_dimLe_one {𝒦 : Set (Set X)} {K₀ : Set X}
    (hK₀ : K₀ ∈ Metric.compactConvexDimLe 1 X)
    (h_closed : ∀ K ∈ 𝒦, IsClosed K) (h_convex : ∀ K ∈ 𝒦, Convex ℝ K)
    (h_triple : ∀ K₁ ∈ 𝒦, ∀ K₂ ∈ 𝒦, (K₀ ∩ K₁ ∩ K₂).Nonempty) : (⋂₀ 𝒦).Nonempty := by
  obtain ⟨x₀, v, hparam⟩ := exists_line_parametrization_of_mem_compactConvexDimLe_one hK₀
  by_cases hv : v = 0
  · refine ⟨x₀, Set.mem_sInter.mpr fun K hK ↦ ?_⟩
    obtain ⟨x, ⟨hx₀, hxK⟩, -⟩ := h_triple K hK K hK
    obtain ⟨t, rfl⟩ := hparam x hx₀
    simpa [hv] using hxK
  · let φ : ℝ → X := fun t ↦ x₀ + t • v
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ by
      have hsmul : (t₁ - t₂) • v = 0 := by
        rw [sub_smul]
        have h' : t₁ • v = t₂ • v := add_left_cancel h
        rw [h', sub_self]
      rcases smul_eq_zero.mp hsmul with ht | hv0
      · exact sub_eq_zero.mp ht
      · exact absurd hv0 hv
    have hφ_isClosedMap : Topology.IsClosedEmbedding φ := by
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hφ_cont hφ_inj ?_
      intro s hs
      rw [← isSeqClosed_iff_isClosed]
      intro u y hu hlim
      choose t ht_mem ht_eq using hu
      have ht_cauchy : CauchySeq t := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε * ‖v‖) (mul_pos hε hv_pos)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hdist : dist (u m) (u n) < ε * ‖v‖ := hN m hm n hn
        rw [← ht_eq m, ← ht_eq n] at hdist
        have hdiff : dist (φ (t m)) (φ (t n)) = |t m - t n| * ‖v‖ := by
          dsimp [φ]
          rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
        rw [hdiff] at hdist
        rw [Real.dist_eq]
        exact (mul_lt_mul_iff_left₀ hv_pos).mp hdist
      obtain ⟨t₀, ht₀_lim⟩ := cauchySeq_tendsto_of_complete ht_cauchy
      have ht₀_mem : t₀ ∈ s := hs.mem_of_tendsto ht₀_lim (Filter.Eventually.of_forall ht_mem)
      have hφ_lim : Filter.Tendsto (fun n ↦ φ (t n)) Filter.atTop (nhds (φ t₀)) :=
        (hφ_cont.tendsto t₀).comp ht₀_lim
      have hu_lim : Filter.Tendsto u Filter.atTop (nhds (φ t₀)) := by
        simpa only [ht_eq] using hφ_lim
      exact ⟨t₀, ht₀_mem, tendsto_nhds_unique hu_lim hlim⟩
    let I : 𝒦 → Set ℝ := fun K ↦ φ ⁻¹' (K.1 ∩ K₀)
    have hI_comp : ∀ K : 𝒦, IsCompact (I K) := fun K ↦ by
      have hsub_comp : IsCompact (K.1 ∩ K₀) := hK₀.2.1.inter_left (h_closed K.1 K.2)
      exact hφ_isClosedMap.isCompact_preimage hsub_comp
    have hI_conv : ∀ K : 𝒦, Convex ℝ (I K) := fun K ↦ by
      intro t₁ ht₁ t₂ ht₂ a b ha hb hab
      have hcomb : φ (a * t₁ + b * t₂) = a • φ t₁ + b • φ t₂ := by
        dsimp [φ]
        rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
        nth_rw 1 [show x₀ = a • x₀ + b • x₀ by rw [← add_smul, hab, one_smul]]
        abel
      change φ (a * t₁ + b * t₂) ∈ K.1 ∩ K₀
      rw [hcomb]
      exact ((h_convex K.1 K.2).inter hK₀.2.2.1) ht₁ ht₂ ha hb hab
    have hI_pair : ∀ K₁ K₂ : 𝒦, (I K₁ ∩ I K₂).Nonempty := fun K₁ K₂ ↦ by
      obtain ⟨x, ⟨hx₀, hx₁⟩, hx₂⟩ := h_triple K₁.1 K₁.2 K₂.1 K₂.2
      obtain ⟨t, rfl⟩ := hparam x hx₀
      exact ⟨t, ⟨hx₁, hx₀⟩, ⟨hx₂, hx₀⟩⟩
    obtain ⟨t, ht⟩ := helly_real_compact_convex hI_comp hI_conv hI_pair
    refine ⟨φ t, Set.mem_sInter.mpr fun K hK ↦ ?_⟩
    exact (Set.mem_iInter.mp ht ⟨K, hK⟩).1

end HellyOne

/-! ### 2. One-dimensional three-set neighborhood inclusion (Proposition 4.2) -/

section ThreeSetOneDim

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma nonempty_inter_inflated_closedBall_of_mem_nonneg {C C₁ : Set X} {a : X}
    {r L ε : ℝ} (hr : 0 ≤ r) (hL : 1 < L)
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

private lemma inter_three_add_closedBall_subset_dimLe_one_of_ball_inter
    {C C₁ C₂ : Set X} (hC : Convex ℝ C) (hC₁ : C₁ ∈ Metric.compactConvexDimLe 1 X)
    (hC₂ : Convex ℝ C₂) {r L ε θ : ℝ} (hr : 0 ≤ r)
    (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty)
    (hL : 1 < L)
    (hball : ∀ x : X, (C ∩ Metric.closedBall x r).Nonempty →
      (C + Metric.closedBall (0 : X) ε) ∩ Metric.closedBall x (L * r + ε) ⊆
        (C ∩ Metric.closedBall x (L * r)) + Metric.closedBall (0 : X) (θ * ε)) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r)) ∩ C) +
        Metric.closedBall (0 : X) (θ * ε) := by
  rintro a ⟨ha₁₂, ha₁⟩
  obtain ⟨x₀, v, hparam⟩ := exists_line_parametrization_of_mem_compactConvexDimLe_one hC₁
  have h12_ball : (C₁ ∩ C₂ ∩ Metric.closedBall a (L * r + ε)).Nonempty := by
    obtain ⟨x, hx₁₂, u, hu, rfl⟩ := Set.mem_add.mp ha₁₂
    refine ⟨x, hx₁₂, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, show x - (x + u) = -u by abel, norm_neg]
    simpa using Metric.mem_closedBall.mp hu
  have h1C_ball :
      (C₁ ∩ (C + Metric.closedBall (0 : X) r) ∩ Metric.closedBall a (L * r + ε)).Nonempty :=
    nonempty_inter_inflated_closedBall_of_mem_nonneg hr hL ha₁
  have h4_ne :
      (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r) ∩ Metric.closedBall a (L * r + ε)).Nonempty := by
    obtain ⟨p₁, ⟨hp₁_1, hp₁_2⟩, hp₁_C⟩ := hne
    obtain ⟨p₂, ⟨hp₂_1, hp₂_2⟩, hp₂_B⟩ := h12_ball
    obtain ⟨p₃, ⟨hp₃_1, hp₃_C⟩, hp₃_B⟩ := h1C_ball
    obtain ⟨t₁, rfl⟩ := hparam p₁ hp₁_1
    obtain ⟨t₂, rfl⟩ := hparam p₂ hp₂_1
    obtain ⟨t₃, rfl⟩ := hparam p₃ hp₃_1
    have hmem_seg : ∀ {s₁ s₂ s : ℝ} {S : Set X}, Convex ℝ S →
        x₀ + s₁ • v ∈ S → x₀ + s₂ • v ∈ S → s₁ ≤ s → s ≤ s₂ → x₀ + s • v ∈ S := by
      intro s₁ s₂ s S hS hs₁ hs₂ hle₁ hle₂
      rcases eq_or_lt_of_le (hle₁.trans hle₂) with rfl | hlt
      · have hs : s = s₁ := le_antisymm hle₂ hle₁
        simpa [hs] using hs₁
      · let α : ℝ := (s₂ - s) / (s₂ - s₁)
        let β : ℝ := (s - s₁) / (s₂ - s₁)
        have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
        have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
        have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [(by linarith : s₂ - s₁ ≠ 0)]; ring
        have hcomb : x₀ + s • v = α • (x₀ + s₁ • v) + β • (x₀ + s₂ • v) := by
          rw [smul_add, smul_add, smul_smul, smul_smul]
          have hlin : α * s₁ + β * s₂ = s := by
            dsimp [α, β]; field_simp [(by linarith : s₂ - s₁ ≠ 0)]; ring
          calc x₀ + s • v = (α + β) • x₀ + (α * s₁ + β * s₂) • v := by rw [hαβ, one_smul, hlin]
            _ = α • x₀ + (α * s₁) • v + (β • x₀ + (β * s₂) • v) := by
                rw [add_smul, add_smul]; abel
        rw [hcomb]
        exact hS hs₁ hs₂ hα hβ hαβ
    have hCr_conv : Convex ℝ (C + Metric.closedBall (0 : X) r) := hC.add (convex_closedBall 0 r)
    have hB_conv : Convex ℝ (Metric.closedBall a (L * r + ε)) := convex_closedBall a (L * r + ε)
    rcases le_total t₁ t₂ with h12 | h21
    · rcases le_total t₂ t₃ with h23 | h32
      · exact ⟨x₀ + t₂ • v, ⟨⟨hp₂_1, hp₂_2⟩, hmem_seg hCr_conv hp₁_C hp₃_C h12 h23⟩, hp₂_B⟩
      · rcases le_total t₁ t₃ with h13 | h31
        · exact ⟨x₀ + t₃ • v, ⟨⟨hp₃_1, hmem_seg hC₂ hp₁_2 hp₂_2 h13 h32⟩, hp₃_C⟩, hp₃_B⟩
        · exact ⟨x₀ + t₁ • v, ⟨⟨hp₁_1, hp₁_2⟩, hp₁_C⟩, hmem_seg hB_conv hp₃_B hp₂_B h31 h12⟩
    · rcases le_total t₁ t₃ with h13 | h31
      · exact ⟨x₀ + t₁ • v, ⟨⟨hp₁_1, hp₁_2⟩, hp₁_C⟩, hmem_seg hB_conv hp₂_B hp₃_B h21 h13⟩
      · rcases le_total t₂ t₃ with h23 | h32
        · exact ⟨x₀ + t₃ • v, ⟨⟨hp₃_1, hmem_seg hC₂ hp₂_2 hp₁_2 h23 h31⟩, hp₃_C⟩, hp₃_B⟩
        · exact ⟨x₀ + t₂ • v, ⟨⟨hp₂_1, hp₂_2⟩, hmem_seg hCr_conv hp₃_C hp₁_C h32 h21⟩, hp₂_B⟩
  obtain ⟨x, ⟨⟨hx₁, hx₂⟩, hxC⟩, hxB⟩ := h4_ne
  have hCx_ne : (C ∩ Metric.closedBall x r).Nonempty := by
    obtain ⟨c₀, hc₀, v₀, hv₀, rfl⟩ := Set.mem_add.mp hxC
    refine ⟨c₀, hc₀, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, show c₀ - (c₀ + v₀) = -v₀ by abel, norm_neg]
    simpa using Metric.mem_closedBall.mp hv₀
  have ha_Cε : a ∈ C + Metric.closedBall (0 : X) ε := by
    obtain ⟨b, hb, u, hu, rfl⟩ := Set.mem_add.mp ha₁
    exact Set.mem_add.mpr ⟨b, hb.2, u, hu, rfl⟩
  have ha_xball : a ∈ Metric.closedBall x (L * r + ε) :=
    Metric.mem_closedBall.mpr (dist_comm x a ▸ Metric.mem_closedBall.mp hxB)
  obtain ⟨y, ⟨hyC, hy_ball⟩, w, hw, rfl⟩ := Set.mem_add.mp (hball x hCx_ne ⟨ha_Cε, ha_xball⟩)
  refine Set.mem_add.mpr ⟨y, ⟨Set.mem_add.mpr ⟨x, ⟨hx₁, hx₂⟩, y - x, ?_, by abel⟩, hyC⟩, w, hw, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact Metric.mem_closedBall.mp hy_ball

/-- Universal modulus-of-squareness form of the one-dimensional three-set neighborhood inclusion
(Proposition 4.2) in an arbitrary real normed vector space `X`. -/
theorem inter_three_add_closedBall_subset_dimLe_one_modulusOfSquareness {C C₁ C₂ : Set X}
    (hC : Convex ℝ C) (hC₁ : C₁ ∈ Metric.compactConvexDimLe 1 X) (hC₂ : Convex ℝ C₂)
    {r L ε : ℝ} (hr : 0 ≤ r)
    (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty)
    (hL : 1 < L) (hε : 0 < ε) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r)) ∩ C) +
        Metric.closedBall (0 : X) ((1 + 2 * modulusOfSquareness X (1 / L)) * ε) :=
  inter_three_add_closedBall_subset_dimLe_one_of_ball_inter hC hC₁ hC₂ hr hne hL
    fun x hCx ↦ inter_add_closedBall_subset_modulusOfSquareness hC x hr hCx hε hL

/-- **One-dimensional Banach three-set neighborhood inclusion** (Proposition 4.2) in an arbitrary
real normed vector space `X`. -/
theorem inter_three_add_closedBall_subset_dimLe_one_banach {C C₁ C₂ : Set X}
    (hC : Convex ℝ C) (hC₁ : C₁ ∈ Metric.compactConvexDimLe 1 X) (hC₂ : Convex ℝ C₂)
    {r L ε : ℝ} (hr : 0 ≤ r)
    (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty)
    (hL : 1 < L) (hε : 0 < ε) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r)) ∩ C) +
        Metric.closedBall (0 : X) (banachBallInterFactor L * ε) :=
  inter_three_add_closedBall_subset_dimLe_one_of_ball_inter hC hC₁ hC₂ hr hne hL
    fun x hCx ↦ inter_add_closedBall_subset_banach hC x hr hCx hε hL

end ThreeSetOneDim

section ThreeSetOneDimHilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **One-dimensional Euclidean/Hilbert three-set neighborhood inclusion** (Proposition 4.2,
Euclidean case) in an arbitrary real inner product space `X`. -/
theorem inter_three_add_closedBall_subset_dimLe_one_hilbert {C C₁ C₂ : Set X}
    (hC : Convex ℝ C) (hC₁ : C₁ ∈ Metric.compactConvexDimLe 1 X) (hC₂ : Convex ℝ C₂)
    {r L ε : ℝ} (hr : 0 ≤ r)
    (hne : (C₁ ∩ C₂ ∩ (C + Metric.closedBall (0 : X) r)).Nonempty)
    (hL : 1 < L) (hε : 0 < ε) :
    ((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r + ε)) ∩
        (((C₁ + Metric.closedBall (0 : X) r) ∩ C) + Metric.closedBall (0 : X) ε) ⊆
      (((C₁ ∩ C₂) + Metric.closedBall (0 : X) (L * r)) ∩ C) +
        Metric.closedBall (0 : X) (hilbertBallInterFactor L * ε) :=
  inter_three_add_closedBall_subset_dimLe_one_of_ball_inter hC hC₁ hC₂ hr hne hL
    fun x hCx ↦ inter_add_closedBall_subset_hilbert hC x hr hCx hε hL

end ThreeSetOneDimHilbert

/-! ### 3. Commutation of intersections with closed balls (Lemma 4.4) -/

section InterThickening

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **One-dimensional intersection-ball commutation** (Lemma 4.4): if `𝒦` is a collection of
closed convex subsets of an arbitrary real normed space `X` containing `K₀ ∈ compactConvexDimLe 1 X`
and having nonempty intersection `⋂₀ 𝒦`, then for every `r : ℝ`,
`(⋂₀ 𝒦) + B(0, r) = ⋂ K ∈ 𝒦, ((K ∩ K₀) + B(0, r))`. -/
theorem sInter_add_closedBall_eq_iInter_dimLe_one {𝒦 : Set (Set X)} {K₀ : Set X}
    (hK₀_mem : K₀ ∈ 𝒦) (hK₀ : K₀ ∈ Metric.compactConvexDimLe 1 X)
    (h_closed : ∀ K ∈ 𝒦, IsClosed K) (h_convex : ∀ K ∈ 𝒦, Convex ℝ K)
    (hne : (⋂₀ 𝒦).Nonempty) (r : ℝ) :
    (⋂₀ 𝒦) + Metric.closedBall (0 : X) r =
      ⋂ K ∈ 𝒦, ((K ∩ K₀) + Metric.closedBall (0 : X) r) := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨y, hy, u, hu, rfl⟩ := Set.mem_add.mp hx
    refine Set.mem_iInter₂.mpr fun K hK ↦ Set.mem_add.mpr
      ⟨y, ⟨Set.mem_sInter.mp hy K hK, Set.mem_sInter.mp hy K₀ hK₀_mem⟩, u, hu, rfl⟩
  · intro x hx
    let 𝒦' : Set (Set X) := insert (Metric.closedBall x r) 𝒦
    have hcl' : ∀ K ∈ 𝒦', IsClosed K := by
      rintro K (rfl | hK)
      · exact Metric.isClosed_closedBall
      · exact h_closed K hK
    have hconv' : ∀ K ∈ 𝒦', Convex ℝ K := by
      rintro K (rfl | hK)
      · exact convex_closedBall x r
      · exact h_convex K hK
    have hmem_ball : ∀ K ∈ 𝒦, (K₀ ∩ K ∩ Metric.closedBall x r).Nonempty := fun K hK ↦ by
      obtain ⟨y, ⟨hyK, hy₀⟩, u, hu, hxy⟩ := Set.mem_add.mp (Set.mem_iInter₂.mp hx K hK)
      refine ⟨y, ⟨hy₀, hyK⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← hxy, show y - (y + u) = -u by abel, norm_neg]
      simpa using Metric.mem_closedBall.mp hu
    have htriple : ∀ K₁ ∈ 𝒦', ∀ K₂ ∈ 𝒦', (K₀ ∩ K₁ ∩ K₂).Nonempty := by
      rintro K₁ (rfl | hK₁) K₂ (rfl | hK₂)
      · obtain ⟨y, ⟨hy₀, -⟩, hyB⟩ := hmem_ball K₀ hK₀_mem
        exact ⟨y, ⟨hy₀, hyB⟩, hyB⟩
      · obtain ⟨y, ⟨hy₀, hy₂⟩, hyB⟩ := hmem_ball K₂ hK₂
        exact ⟨y, ⟨hy₀, hyB⟩, hy₂⟩
      · exact hmem_ball K₁ hK₁
      · obtain ⟨y, hy⟩ := hne
        exact ⟨y, ⟨Set.mem_sInter.mp hy K₀ hK₀_mem, Set.mem_sInter.mp hy K₁ hK₁⟩,
          Set.mem_sInter.mp hy K₂ hK₂⟩
    obtain ⟨y, hy⟩ := helly_theorem_dimLe_one hK₀ hcl' hconv' htriple
    have hy_ball : y ∈ Metric.closedBall x r := Set.mem_sInter.mp hy _ (Set.mem_insert _ _)
    have hy_all : y ∈ ⋂₀ 𝒦 := Set.mem_sInter.mpr fun K hK ↦
      Set.mem_sInter.mp hy K (Set.mem_insert_of_mem _ hK)
    refine Set.mem_add.mpr ⟨y, hy_all, x - y, ?_, add_sub_cancel y x⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact Metric.mem_closedBall.mp hy_ball

/-- Extended-radius (`r : ℝ≥0∞`) version of `sInter_add_closedBall_eq_iInter_dimLe_one`
(Lemma 4.4), covering both finite radii and `r = ⊤`. -/
theorem sInter_closedThickening_eq_iInter_dimLe_one {𝒦 : Set (Set X)} {K₀ : Set X}
    (hK₀_mem : K₀ ∈ 𝒦) (hK₀ : K₀ ∈ Metric.compactConvexDimLe 1 X)
    (h_closed : ∀ K ∈ 𝒦, IsClosed K) (h_convex : ∀ K ∈ 𝒦, Convex ℝ K)
    (hne : (⋂₀ 𝒦).Nonempty) (r : ℝ≥0∞) :
    Metric.closedThickening (⋂₀ 𝒦) r =
      ⋂ K ∈ 𝒦, Metric.closedThickening (K ∩ K₀) r := by
  rcases eq_or_ne r ⊤ with rfl | hr
  · rw [Metric.closedThickening_top_of_nonempty hne]
    refine (Set.eq_univ_of_forall fun x ↦ Set.mem_iInter₂.mpr fun K hK ↦ ?_).symm
    obtain ⟨y, hy⟩ := hne
    have hKK₀ : (K ∩ K₀).Nonempty :=
      ⟨y, Set.mem_sInter.mp hy K hK, Set.mem_sInter.mp hy K₀ hK₀_mem⟩
    rw [Metric.closedThickening_top_of_nonempty hKK₀]
    trivial
  · lift r to ℝ≥0 using hr
    simp only [Metric.closedThickening_coe]
    exact sInter_add_closedBall_eq_iInter_dimLe_one hK₀_mem hK₀ h_closed h_convex hne r

end InterThickening

/-! ### 4. First balanced refinement and two-point orbit (Lemma 4.5, Eq. (4.12)) -/

section FirstBalancedRefinementOneDim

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

private lemma edist_le_mul_of_one_le {a b : ℝ≥0∞} {lam : ℝ≥0} (hlam : 1 ≤ lam) (h : a ≤ b) :
    a ≤ (lam : ℝ≥0∞) * b :=
  h.trans (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.mpr hlam))

/-- **First balanced refinement membership in `compactConvexDimLe 1 X`** (Lemma 4.5, part 1):
if `F : M → compactConvexDimLe 1 X` admits `1`-Lipschitz selections on all subsets of cardinality at
most `4` and `1 ≤ λ₁`, then `balancedRefinement λ₁ F x ∈ compactConvexDimLe 1 X` for every `x : M`.
-/
theorem balancedRefinement_mem_compactConvexDimLe_one {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (x : M) :
    balancedRefinement lam₁ F x ∈ compactConvexDimLe 1 X := by
  refine balancedRefinement_mem_compactConvexDimLe lam₁ hF ?_
  let 𝒦 : Set (Set X) := Set.range (fun z : M ↦ closedThickening (F z) ((lam₁ : ℝ≥0∞) * edist x z))
  have hcl : ∀ K ∈ 𝒦, IsClosed K := by
    rintro _ ⟨z, rfl⟩
    exact (hF z).2.1.isClosed_closedThickening _
  have hconv : ∀ K ∈ 𝒦, Convex ℝ K := by
    rintro _ ⟨z, rfl⟩
    exact (hF z).2.2.1.closedThickening _
  have htriple : ∀ K₁ ∈ 𝒦, ∀ K₂ ∈ 𝒦, (F x ∩ K₁ ∩ K₂).Nonempty := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    obtain ⟨a, a₁, a₂, ha, ha₁, ha₂, h1, h2, -⟩ := exists_finset_selection_three hFS x z₁ z₂
    exact ⟨a, ⟨ha, mem_closedThickening_iff.mpr ⟨a₁, ha₁, edist_le_mul_of_one_le hlam₁ h1⟩⟩,
      mem_closedThickening_iff.mpr ⟨a₂, ha₂, edist_le_mul_of_one_le hlam₁ h2⟩⟩
  have hne : (⋂₀ 𝒦).Nonempty :=
    helly_theorem_dimLe_one (hF x) hcl hconv htriple
  simpa [balancedRefinement_def, 𝒦, Set.sInter_range] using hne

/-- **Intersection representation of thickened first balanced refinements** (Lemma 4.5,
Eq. (4.10)): under the hypotheses of `balancedRefinement_mem_compactConvexDimLe_one`, for any
radius `r : ℝ≥0∞` and any `z : M`,
`closedThickening (balancedRefinement λ₁ F z) r =
  ⋂ v : M, closedThickening (closedThickening (F v) (λ₁ * edist z v) ∩ F z) r`. -/
theorem balancedRefinement_closedThickening_eq_iInter {F : M → Set X}
    (hF : ∀ u, F u ∈ compactConvexDimLe 1 X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ : ℝ≥0} (hlam₁ : 1 ≤ lam₁) (z : M) (r : ℝ≥0∞) :
    closedThickening (balancedRefinement lam₁ F z) r =
      ⋂ v : M, closedThickening (closedThickening (F v) ((lam₁ : ℝ≥0∞) * edist z v) ∩ F z) r := by
  let g : M → Set X := fun v ↦ closedThickening (F v) ((lam₁ : ℝ≥0∞) * edist z v)
  let 𝒦 : Set (Set X) := Set.range g
  have hFz_mem : F z ∈ 𝒦 := ⟨z, by simp [g]⟩
  have hcl : ∀ K ∈ 𝒦, IsClosed K := by
    rintro _ ⟨v, rfl⟩
    exact (hF v).2.1.isClosed_closedThickening _
  have hconv : ∀ K ∈ 𝒦, Convex ℝ K := by
    rintro _ ⟨v, rfl⟩
    exact (hF v).2.2.1.closedThickening _
  have hne : (⋂₀ 𝒦).Nonempty := by
    simpa [𝒦, g, Set.sInter_range, balancedRefinement_def] using
      (balancedRefinement_mem_compactConvexDimLe_one hF hFS hlam₁ z).1
  have hcomm := sInter_closedThickening_eq_iInter_dimLe_one hFz_mem (hF z) hcl hconv hne r
  simpa [𝒦, g, Set.sInter_range, balancedRefinement_def] using hcomm

omit [NormedSpace ℝ X] in
/-- The two-point orbit set
`\tilde{T}_x(u, u') = ((F u' + closedEBall 0 (λ₁ * edist u' u)) ∩ F u)`
thickened by `λ₂ * edist u x`, appearing in the intersection representation of `F^[2]`
(Eq. (4.12)). -/
@[expose] noncomputable def secondBalancedRefinementOrbit (lam₁ lam₂ : ℝ≥0) (F : M → Set X)
    (x u u' : M) : Set X :=
  closedThickening (closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u) ∩ F u)
    ((lam₂ : ℝ≥0∞) * edist u x)

omit [NormedSpace ℝ X] in
/-- Definitional expansion of `Papers.arxiv_2102_07609.secondBalancedRefinementOrbit`. -/
theorem secondBalancedRefinementOrbit_def (lam₁ lam₂ : ℝ≥0) (F : M → Set X) (x u u' : M) :
    secondBalancedRefinementOrbit lam₁ lam₂ F x u u' =
      closedThickening (closedThickening (F u') ((lam₁ : ℝ≥0∞) * edist u' u) ∩ F u)
        ((lam₂ : ℝ≥0∞) * edist u x) := rfl

omit [NormedSpace ℝ X] in
@[simp, grind =]
theorem secondBalancedRefinementOrbit_self (lam₁ lam₂ : ℝ≥0) (F : M → Set X) (x : M) :
    secondBalancedRefinementOrbit lam₁ lam₂ F x x x = F x := by
  simp [secondBalancedRefinementOrbit_def]

end FirstBalancedRefinementOneDim

end

end Papers.arxiv_2102_07609
