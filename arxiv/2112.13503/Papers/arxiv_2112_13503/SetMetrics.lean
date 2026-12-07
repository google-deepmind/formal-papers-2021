module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Under-Approximate
   Reachability Analysis for a Class of Linear Systems with Inputs", arXiv:2112.13503 (v5),
   https://arxiv.org/abs/2112.13503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2112_13503.MatrixLowerBounds

import Mathlib.Topology.MetricSpace.Thickening

/-!
# Seminorm-Induced Hausdorff Distances

This module formalizes the Hausdorff distance induced by an arbitrary definite seminorm on
$\mathbb{R}^n$, its closed-ball thickening formula, and Lemma 4 (`lem:HausdorffDistance`) from
Section II of Mohamed Serry and Jun Liu, *"Under-Approximate Reachability Analysis for a Class of
Linear Systems with Inputs"* (`arXiv:2112.13503v5`), under standard Lean axioms.

## Main declarations

- `seminormMetricSpace`: the `MetricSpace (n → ℝ)` structure induced by a definite real seminorm.
- `hausdorffDistWrt`: Hausdorff distance between subsets of $\mathbb{R}^n$ with respect to a
  definite seminorm $\nu$.
- `hausdorffDistWrt_eq_sInf_thickening`: equivalence with the closed-ball thickening infimum
  characterization in Section II of the paper.
- `hausdorffDistWrt_add_le`, `hausdorffDistWrt_image_mulVec_le`,
  `hausdorffDistWrt_image_mulVec_sub_le`, `hausdorffDistWrt_singleton_zero_le`,
  `hausdorffDistWrt_iUnion_le`, `hausdorffDistWrt_iUnion_le_of_forall_le`: Lemma 4
  (`lem:HausdorffDistance`).
-/

public section

namespace Papers.arxiv_2112_13503

open scoped Matrix Pointwise ENNReal NNReal

noncomputable section

/-! ### Seminorm-induced metric space on `n → ℝ` -/

section SeminormMetric

/-- The `MetricSpace (n → ℝ)` structure induced by a definite real seminorm `ν`, compatible with
the product topology on `n → ℝ`. Stored as an ordinary definition (never a global `instance`) to
avoid conflicting with the standard sup-norm metric space on `n → ℝ`. -/
@[instance_reducible]
def seminormMetricSpace {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) : MetricSpace (n → ℝ) :=
  MetricSpace.ofDistTopology
    (fun x y ↦ ν (x - y))
    (fun x ↦ by simp)
    (fun x y ↦ by rw [← neg_sub x y, map_neg_eq_map])
    (fun x y z ↦ by
      calc ν (x - z) = ν ((x - y) + (y - z)) := by rw [sub_add_sub_cancel]
        _ ≤ ν (x - y) + ν (y - z) := map_add_le_add ν _ _)
    (fun s ↦ by
      obtain ⟨_⟩ := nonempty_fintype n
      obtain ⟨c, C, hc, hC, hbd⟩ :=
        Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (n → ℝ)) hν
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        refine ⟨c * ε, mul_pos hc hε, fun y hy ↦ hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub]
        have hc_le : c * ‖x - y‖ ≤ ν (x - y) := by simpa using (hbd (x - y)).1
        exact (mul_lt_mul_iff_right₀ hc).mp (hc_le.trans_lt hy)
      · intro hs x hx
        obtain ⟨ε, hε, hνball⟩ := hs x hx
        refine ⟨ε / C, div_pos hε hC, fun y hy ↦ hνball y ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hy
        have hC_le : ν (x - y) ≤ C * ‖x - y‖ := by simpa using (hbd (x - y)).2
        exact hC_le.trans_lt ((lt_div_iff₀' hC).mp hy))
    (fun x y hxy ↦ sub_eq_zero.mp (hν.eq_zero_iff.mp hxy))

/-- Distance in `seminormMetricSpace ν hν` equals `ν (x - y)`. -/
@[simp]
theorem dist_seminormMetricSpace_eq {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) (x y : n → ℝ) :
    @dist (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace.toDist x y = ν (x - y) := by
  rfl

private lemma isBounded_seminormMetricSpace_of_isBounded {n : Type*} [Finite n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) {M : Set (n → ℝ)}
    (hM : Bornology.IsBounded M) :
    @Bornology.IsBounded (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace.toBornology M := by
  obtain ⟨_⟩ := nonempty_fintype n
  obtain ⟨C, hC, hbd⟩ := seminorm_le_const_mul_norm ν
  obtain ⟨R, hR⟩ := hM.subset_closedBall 0
  rw [@Metric.isBounded_iff_subset_closedBall (n → ℝ) M
    (seminormMetricSpace ν hν).toPseudoMetricSpace 0]
  refine ⟨C * max R 0, fun x hx ↦ ?_⟩
  rw [@Metric.mem_closedBall (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace,
    dist_seminormMetricSpace_eq, sub_zero]
  have hxR : ‖x‖ ≤ max R 0 := by
    have hx' := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    exact hx'.trans (le_max_left R 0)
  exact (hbd x).trans (mul_le_mul_of_nonneg_left hxR hC)

private lemma hausdorffEDist_seminorm_ne_top {n : Type*} [Finite n]
    (ν : Seminorm ℝ (n → ℝ)) (hν : ν.IsDefinite) {Ω Γ : Set (n → ℝ)}
    (hΩ : Ω.Nonempty) (hΓ : Γ.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΓ_bdd : Bornology.IsBounded Γ) :
    @Metric.hausdorffEDist (n → ℝ)
      (seminormMetricSpace ν hν).toPseudoMetricSpace.toPseudoEMetricSpace Ω Γ ≠ ⊤ :=
  @Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (n → ℝ)
    (seminormMetricSpace ν hν).toPseudoMetricSpace Ω Γ hΩ hΓ
    (isBounded_seminormMetricSpace_of_isBounded hν hΩ_bdd)
    (isBounded_seminormMetricSpace_of_isBounded hν hΓ_bdd)

end SeminormMetric

/-! ### Hausdorff distance wrt a definite seminorm -/

section HausdorffDistWrt

/-- The Hausdorff distance $\mathfrak{d}(\Omega, \Gamma)$ between subsets of $\mathbb{R}^n$
with respect to a definite seminorm $\nu$. -/
def hausdorffDistWrt {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ)) (hν : ν.IsDefinite)
    (Ω Γ : Set (n → ℝ)) : ℝ :=
  @Metric.hausdorffDist (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace Ω Γ

/-- Definitional unfolding of `hausdorffDistWrt`. -/
theorem hausdorffDistWrt_def {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) (Ω Γ : Set (n → ℝ)) :
    hausdorffDistWrt ν hν Ω Γ =
      @Metric.hausdorffDist (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace Ω Γ := by
  rfl

/-- `hausdorffDistWrt` is always nonnegative. -/
theorem hausdorffDistWrt_nonneg {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) (Ω Γ : Set (n → ℝ)) : 0 ≤ hausdorffDistWrt ν hν Ω Γ :=
  @Metric.hausdorffDist_nonneg (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace Ω Γ

/-- Symmetry of `hausdorffDistWrt`. -/
theorem hausdorffDistWrt_comm {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) (Ω Γ : Set (n → ℝ)) :
    hausdorffDistWrt ν hν Ω Γ = hausdorffDistWrt ν hν Γ Ω :=
  @Metric.hausdorffDist_comm (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace Ω Γ

/-- The Hausdorff distance from a set to itself is zero. -/
@[simp]
theorem hausdorffDistWrt_self {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) (Ω : Set (n → ℝ)) : hausdorffDistWrt ν hν Ω Ω = 0 :=
  @Metric.hausdorffDist_self_zero (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace Ω

/-- Triangle inequality for `hausdorffDistWrt` on nonempty bounded sets. -/
theorem hausdorffDistWrt_triangle {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) {Ω Λ Γ : Set (n → ℝ)} (hΩ : Ω.Nonempty) (hΛ : Λ.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΛ_bdd : Bornology.IsBounded Λ) :
    hausdorffDistWrt ν hν Ω Γ ≤
      hausdorffDistWrt ν hν Ω Λ + hausdorffDistWrt ν hν Λ Γ :=
  @Metric.hausdorffDist_triangle (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace Ω Λ Γ
    (hausdorffEDist_seminorm_ne_top ν hν hΩ hΛ hΩ_bdd hΛ_bdd)

/-- Pointwise-distance upper bound for `hausdorffDistWrt`. -/
theorem hausdorffDistWrt_le_of_mem_dist {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) {Ω Γ : Set (n → ℝ)} {r : ℝ} (hr : 0 ≤ r)
    (H1 : ∀ x ∈ Ω, ∃ y ∈ Γ, ν (x - y) ≤ r) (H2 : ∀ y ∈ Γ, ∃ x ∈ Ω, ν (y - x) ≤ r) :
    hausdorffDistWrt ν hν Ω Γ ≤ r :=
  @Metric.hausdorffDist_le_of_mem_dist (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace
    Ω Γ r hr H1 H2

/-- Characterization of `hausdorffDistWrt` matching Section II of the paper:
$\mathfrak{d}(\Omega, \Gamma) = \inf \{ \varepsilon > 0 \mid \Omega \subseteq \Gamma +
\varepsilon \mathbf{B}_n,\, \Gamma \subseteq \Omega + \varepsilon \mathbf{B}_n \}$. -/
theorem hausdorffDistWrt_eq_sInf_thickening {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) {Ω Γ : Set (n → ℝ)} (hΩ : Ω.Nonempty) (hΓ : Γ.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΓ_bdd : Bornology.IsBounded Γ) :
    hausdorffDistWrt ν hν Ω Γ =
      sInf {ε : ℝ | 0 < ε ∧ Ω ⊆ Γ + ε • ν.closedBall 0 1 ∧
        Γ ⊆ Ω + ε • ν.closedBall 0 1} := by
  let S : Set ℝ :=
    {ε : ℝ | 0 < ε ∧ Ω ⊆ Γ + ε • ν.closedBall 0 1 ∧ Γ ⊆ Ω + ε • ν.closedBall 0 1}
  have hfin : @Metric.hausdorffEDist (n → ℝ)
      (seminormMetricSpace ν hν).toPseudoMetricSpace.toPseudoEMetricSpace Ω Γ ≠ ⊤ :=
    hausdorffEDist_seminorm_ne_top ν hν hΩ hΓ hΩ_bdd hΓ_bdd
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΩ
    obtain ⟨y₀, hy₀⟩ := hΓ
    have hΩ' := isBounded_seminormMetricSpace_of_isBounded hν hΩ_bdd
    have hΓ' := isBounded_seminormMetricSpace_of_isBounded hν hΓ_bdd
    obtain ⟨R₁, hR₁⟩ := @Bornology.IsBounded.subset_closedBall (n → ℝ) Ω
      (seminormMetricSpace ν hν).toPseudoMetricSpace hΩ' y₀
    obtain ⟨R₂, hR₂⟩ := @Bornology.IsBounded.subset_closedBall (n → ℝ) Γ
      (seminormMetricSpace ν hν).toPseudoMetricSpace hΓ' x₀
    let ε : ℝ := max (max R₁ R₂) 0 + 1
    have hε : 0 < ε := by dsimp [ε]; positivity
    refine ⟨ε, hε, ?_, ?_⟩
    · intro x hx
      have hx_le : ν (x - y₀) ≤ ε := by
        have hx' := hR₁ hx
        rw [@Metric.mem_closedBall (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace,
          dist_seminormMetricSpace_eq] at hx'
        have hle : R₁ ≤ ε := (le_max_left R₁ R₂).trans ((le_max_left _ 0).trans (by linarith))
        exact hx'.trans hle
      refine ⟨y₀, hy₀, x - y₀, ⟨ε⁻¹ • (x - y₀), ?_, ?_⟩, add_sub_cancel y₀ x⟩
      · rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
        exact (inv_mul_le_one₀ hε).mpr hx_le
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    · intro y hy
      have hy_le : ν (y - x₀) ≤ ε := by
        have hy' := hR₂ hy
        rw [@Metric.mem_closedBall (n → ℝ) (seminormMetricSpace ν hν).toPseudoMetricSpace,
          dist_seminormMetricSpace_eq] at hy'
        have hle : R₂ ≤ ε := (le_max_right R₁ R₂).trans ((le_max_left _ 0).trans (by linarith))
        exact hy'.trans hle
      refine ⟨x₀, hx₀, y - x₀, ⟨ε⁻¹ • (y - x₀), ?_, ?_⟩, add_sub_cancel x₀ y⟩
      · rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
        exact (inv_mul_le_one₀ hε).mpr hy_le
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne fun ε ⟨hε, h1, h2⟩ ↦ ?_
    refine hausdorffDistWrt_le_of_mem_dist ν hν hε.le ?_ ?_
    · intro x hx
      obtain ⟨y, hy, z, ⟨b, hb, rfl⟩, hyz⟩ := h1 hx
      refine ⟨y, hy, ?_⟩
      have hxy : x - y = ε • b := (eq_sub_of_add_eq' hyz).symm
      rw [hxy, map_smul_eq_mul, Real.norm_of_nonneg hε.le]
      rw [Seminorm.mem_closedBall_zero] at hb
      exact mul_le_of_le_one_right hε.le hb
    · intro y hy
      obtain ⟨x, hx, z, ⟨b, hb, rfl⟩, hxz⟩ := h2 hy
      refine ⟨x, hx, ?_⟩
      have hyx : y - x = ε • b := (eq_sub_of_add_eq' hxz).symm
      rw [hyx, map_smul_eq_mul, Real.norm_of_nonneg hε.le]
      rw [Seminorm.mem_closedBall_zero] at hb
      exact mul_le_of_le_one_right hε.le hb
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := hausdorffDistWrt ν hν Ω Γ + δ
    have hε_pos : 0 < ε := add_pos_of_nonneg_of_pos (hausdorffDistWrt_nonneg ν hν Ω Γ) hδ
    have hd_lt : hausdorffDistWrt ν hν Ω Γ < ε := lt_add_of_pos_right _ hδ
    have hmem : ε ∈ S := by
      refine ⟨hε_pos, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, hxy⟩ := @Metric.exists_dist_lt_of_hausdorffDist_lt (n → ℝ)
          (seminormMetricSpace ν hν).toPseudoMetricSpace Ω Γ x ε hx hd_lt hfin
        rw [dist_seminormMetricSpace_eq] at hxy
        refine ⟨y, hy, x - y, ⟨ε⁻¹ • (x - y), ?_, ?_⟩, add_sub_cancel y x⟩
        · rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul,
            Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
          exact ((inv_mul_le_iff₀ hε_pos).mpr (by simpa using hxy.le))
        · dsimp only
          rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
      · intro y hy
        obtain ⟨x, hx, hxy⟩ := @Metric.exists_dist_lt_of_hausdorffDist_lt' (n → ℝ)
          (seminormMetricSpace ν hν).toPseudoMetricSpace Ω Γ y ε hy hd_lt hfin
        rw [dist_seminormMetricSpace_eq, ← neg_sub y x, map_neg_eq_map] at hxy
        refine ⟨x, hx, y - x, ⟨ε⁻¹ • (y - x), ?_, ?_⟩, add_sub_cancel x y⟩
        · rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul,
            Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
          exact ((inv_mul_le_iff₀ hε_pos).mpr (by simpa using hxy.le))
        · dsimp only
          rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
    exact csInf_le ⟨0, fun ε hε ↦ hε.1.le⟩ hmem

end HausdorffDistWrt

/-! ### Lemma 4 (`lem:HausdorffDistance`) -/

section LemmaHausdorffDistance

/-- **Lemma 4(a) (`lem:HausdorffDistance:1`)**:
$\mathfrak{d}(\Omega + \Gamma, \Omega' + \Gamma') \le \mathfrak{d}(\Omega, \Omega') +
\mathfrak{d}(\Gamma, \Gamma')$ for nonempty bounded sets $\Omega, \Omega', \Gamma, \Gamma'$. -/
theorem hausdorffDistWrt_add_le {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) {Ω Ω' Γ Γ' : Set (n → ℝ)} (hΩ : Ω.Nonempty) (hΩ' : Ω'.Nonempty)
    (hΓ : Γ.Nonempty) (hΓ' : Γ'.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ'_bdd : Bornology.IsBounded Ω') (hΓ_bdd : Bornology.IsBounded Γ)
    (hΓ'_bdd : Bornology.IsBounded Γ') :
    hausdorffDistWrt ν hν (Ω + Γ) (Ω' + Γ') ≤
      hausdorffDistWrt ν hν Ω Ω' + hausdorffDistWrt ν hν Γ Γ' := by
  have hfinΩ : @Metric.hausdorffEDist (n → ℝ)
      (seminormMetricSpace ν hν).toPseudoMetricSpace.toPseudoEMetricSpace Ω Ω' ≠ ⊤ :=
    hausdorffEDist_seminorm_ne_top ν hν hΩ hΩ' hΩ_bdd hΩ'_bdd
  have hfinΓ : @Metric.hausdorffEDist (n → ℝ)
      (seminormMetricSpace ν hν).toPseudoMetricSpace.toPseudoEMetricSpace Γ Γ' ≠ ⊤ :=
    hausdorffEDist_seminorm_ne_top ν hν hΓ hΓ' hΓ_bdd hΓ'_bdd
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let r₁ : ℝ := hausdorffDistWrt ν hν Ω Ω' + δ / 2
  let r₂ : ℝ := hausdorffDistWrt ν hν Γ Γ' + δ / 2
  have hr₁_lt : hausdorffDistWrt ν hν Ω Ω' < r₁ := lt_add_of_pos_right _ (half_pos hδ)
  have hr₂_lt : hausdorffDistWrt ν hν Γ Γ' < r₂ := lt_add_of_pos_right _ (half_pos hδ)
  have hr_nonneg : 0 ≤ r₁ + r₂ := add_nonneg
    (add_nonneg (hausdorffDistWrt_nonneg ν hν Ω Ω') (half_pos hδ).le)
    (add_nonneg (hausdorffDistWrt_nonneg ν hν Γ Γ') (half_pos hδ).le)
  calc hausdorffDistWrt ν hν (Ω + Γ) (Ω' + Γ') ≤ r₁ + r₂ := by
        refine hausdorffDistWrt_le_of_mem_dist ν hν hr_nonneg ?_ ?_
        · rintro _ ⟨x, hx, y, hy, rfl⟩
          obtain ⟨x', hx', hxx'⟩ := @Metric.exists_dist_lt_of_hausdorffDist_lt (n → ℝ)
            (seminormMetricSpace ν hν).toPseudoMetricSpace Ω Ω' x r₁ hx hr₁_lt hfinΩ
          obtain ⟨y', hy', hyy'⟩ := @Metric.exists_dist_lt_of_hausdorffDist_lt (n → ℝ)
            (seminormMetricSpace ν hν).toPseudoMetricSpace Γ Γ' y r₂ hy hr₂_lt hfinΓ
          refine ⟨x' + y', Set.add_mem_add hx' hy', ?_⟩
          rw [dist_seminormMetricSpace_eq] at hxx' hyy'
          calc ν ((x + y) - (x' + y')) = ν ((x - x') + (y - y')) := by rw [add_sub_add_comm]
            _ ≤ ν (x - x') + ν (y - y') := map_add_le_add ν _ _
            _ ≤ r₁ + r₂ := add_le_add hxx'.le hyy'.le
        · rintro _ ⟨x', hx', y', hy', rfl⟩
          obtain ⟨x, hx, hxx'⟩ := @Metric.exists_dist_lt_of_hausdorffDist_lt' (n → ℝ)
            (seminormMetricSpace ν hν).toPseudoMetricSpace Ω Ω' x' r₁ hx' hr₁_lt hfinΩ
          obtain ⟨y, hy, hyy'⟩ := @Metric.exists_dist_lt_of_hausdorffDist_lt' (n → ℝ)
            (seminormMetricSpace ν hν).toPseudoMetricSpace Γ Γ' y' r₂ hy' hr₂_lt hfinΓ
          rw [dist_seminormMetricSpace_eq, ← neg_sub x' x, map_neg_eq_map] at hxx'
          rw [dist_seminormMetricSpace_eq, ← neg_sub y' y, map_neg_eq_map] at hyy'
          refine ⟨x + y, Set.add_mem_add hx hy, ?_⟩
          calc ν ((x' + y') - (x + y)) = ν ((x' - x) + (y' - y)) := by rw [add_sub_add_comm]
            _ ≤ ν (x' - x) + ν (y' - y) := map_add_le_add ν _ _
            _ ≤ r₁ + r₂ := add_le_add hxx'.le hyy'.le
    _ = hausdorffDistWrt ν hν Ω Ω' + hausdorffDistWrt ν hν Γ Γ' + δ := by
        dsimp [r₁, r₂]; ring

/-- **Lemma 4(b) (`lem:HausdorffDistance:2`)**:
$\mathfrak{d}(A \Omega, A \Gamma) \le \|A\| \mathfrak{d}(\Omega, \Gamma)$ for nonempty bounded
sets $\Omega, \Gamma \subseteq \mathbb{R}^n$ and $A \in \mathbb{R}^{m \times n}$. -/
theorem hausdorffDistWrt_image_mulVec_le {m n : Type*} [Finite m] [Fintype n]
    (νm : Seminorm ℝ (m → ℝ)) (hνm : νm.IsDefinite) (νn : Seminorm ℝ (n → ℝ))
    (hνn : νn.IsDefinite) (A : Matrix m n ℝ) {Ω Γ : Set (n → ℝ)} (hΩ : Ω.Nonempty)
    (hΓ : Γ.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΓ_bdd : Bornology.IsBounded Γ) :
    hausdorffDistWrt νm hνm (A.mulVec '' Ω) (A.mulVec '' Γ) ≤
      inducedMatrixNorm νm νn A * hausdorffDistWrt νn hνn Ω Γ := by
  have hfin : @Metric.hausdorffEDist (n → ℝ)
      (seminormMetricSpace νn hνn).toPseudoMetricSpace.toPseudoEMetricSpace Ω Γ ≠ ⊤ :=
    hausdorffEDist_seminorm_ne_top νn hνn hΩ hΓ hΩ_bdd hΓ_bdd
  have hAnneg : 0 ≤ inducedMatrixNorm νm νn A := inducedMatrixNorm_nonneg νm νn A
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let η : ℝ := δ / (inducedMatrixNorm νm νn A + 1)
  have hη : 0 < η := div_pos hδ (by linarith)
  let r : ℝ := hausdorffDistWrt νn hνn Ω Γ + η
  have hr_lt : hausdorffDistWrt νn hνn Ω Γ < r := lt_add_of_pos_right _ hη
  have hmul_nonneg : 0 ≤ inducedMatrixNorm νm νn A * r :=
    mul_nonneg hAnneg (add_nonneg (hausdorffDistWrt_nonneg νn hνn Ω Γ) hη.le)
  have hle : hausdorffDistWrt νm hνm (A.mulVec '' Ω) (A.mulVec '' Γ) ≤
      inducedMatrixNorm νm νn A * r := by
    refine hausdorffDistWrt_le_of_mem_dist νm hνm hmul_nonneg ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := @Metric.exists_dist_lt_of_hausdorffDist_lt (n → ℝ)
        (seminormMetricSpace νn hνn).toPseudoMetricSpace Ω Γ x r hx hr_lt hfin
      rw [dist_seminormMetricSpace_eq] at hxy
      refine ⟨A *ᵥ y, ⟨y, hy, rfl⟩, ?_⟩
      calc νm (A *ᵥ x - A *ᵥ y) = νm (A *ᵥ (x - y)) := by rw [Matrix.mulVec_sub]
        _ ≤ inducedMatrixNorm νm νn A * νn (x - y) :=
          apply_mulVec_le_inducedMatrixNorm νm hνn A (x - y)
        _ ≤ inducedMatrixNorm νm νn A * r := mul_le_mul_of_nonneg_left hxy.le hAnneg
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := @Metric.exists_dist_lt_of_hausdorffDist_lt' (n → ℝ)
        (seminormMetricSpace νn hνn).toPseudoMetricSpace Ω Γ y r hy hr_lt hfin
      rw [dist_seminormMetricSpace_eq, ← neg_sub y x, map_neg_eq_map] at hxy
      refine ⟨A *ᵥ x, ⟨x, hx, rfl⟩, ?_⟩
      calc νm (A *ᵥ y - A *ᵥ x) = νm (A *ᵥ (y - x)) := by rw [Matrix.mulVec_sub]
        _ ≤ inducedMatrixNorm νm νn A * νn (y - x) :=
          apply_mulVec_le_inducedMatrixNorm νm hνn A (y - x)
        _ ≤ inducedMatrixNorm νm νn A * r := mul_le_mul_of_nonneg_left hxy.le hAnneg
  have hη_le : inducedMatrixNorm νm νn A * η ≤ δ := by
    dsimp [η]
    calc inducedMatrixNorm νm νn A * (δ / (inducedMatrixNorm νm νn A + 1))
        = (inducedMatrixNorm νm νn A / (inducedMatrixNorm νm νn A + 1)) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).mpr (by linarith)) hδ.le
      _ = δ := one_mul δ
  calc hausdorffDistWrt νm hνm (A.mulVec '' Ω) (A.mulVec '' Γ)
      ≤ inducedMatrixNorm νm νn A * (hausdorffDistWrt νn hνn Ω Γ + η) := hle
    _ = inducedMatrixNorm νm νn A * hausdorffDistWrt νn hνn Ω Γ +
          inducedMatrixNorm νm νn A * η := mul_add _ _ _
    _ ≤ inducedMatrixNorm νm νn A * hausdorffDistWrt νn hνn Ω Γ + δ := add_le_add le_rfl hη_le

/-- **Lemma 4(c) (`lem:HausdorffDistance:3`)**:
$\mathfrak{d}(A \Omega, B \Omega) \le \|A - B\| \|\Omega\|$ for a nonempty bounded set
$\Omega \subseteq \mathbb{R}^n$ and $A, B \in \mathbb{R}^{m \times n}$. -/
theorem hausdorffDistWrt_image_mulVec_sub_le {m n : Type*} [Finite m] [Fintype n]
    (νm : Seminorm ℝ (m → ℝ)) (hνm : νm.IsDefinite) (νn : Seminorm ℝ (n → ℝ))
    (hνn : νn.IsDefinite) (A B : Matrix m n ℝ) {Ω : Set (n → ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω) :
    hausdorffDistWrt νm hνm (A.mulVec '' Ω) (B.mulVec '' Ω) ≤
      inducedMatrixNorm νm νn (A - B) * setNorm νn Ω := by
  have hC : 0 ≤ inducedMatrixNorm νm νn (A - B) * setNorm νn Ω :=
    mul_nonneg (inducedMatrixNorm_nonneg νm νn (A - B)) (setNorm_nonneg νn Ω)
  refine hausdorffDistWrt_le_of_mem_dist νm hνm hC ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨B *ᵥ x, ⟨x, hx, rfl⟩, ?_⟩
    calc νm (A *ᵥ x - B *ᵥ x) = νm ((A - B) *ᵥ x) := by rw [Matrix.sub_mulVec]
      _ ≤ inducedMatrixNorm νm νn (A - B) * νn x :=
        apply_mulVec_le_inducedMatrixNorm νm hνn (A - B) x
      _ ≤ inducedMatrixNorm νm νn (A - B) * setNorm νn Ω :=
        mul_le_mul_of_nonneg_left (le_setNorm_of_mem hΩ_bdd hx)
          (inducedMatrixNorm_nonneg νm νn (A - B))
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨A *ᵥ x, ⟨x, hx, rfl⟩, ?_⟩
    calc νm (B *ᵥ x - A *ᵥ x) = νm (-(A *ᵥ x - B *ᵥ x)) := by rw [neg_sub]
      _ = νm ((A - B) *ᵥ x) := by rw [map_neg_eq_map, Matrix.sub_mulVec]
      _ ≤ inducedMatrixNorm νm νn (A - B) * νn x :=
        apply_mulVec_le_inducedMatrixNorm νm hνn (A - B) x
      _ ≤ inducedMatrixNorm νm νn (A - B) * setNorm νn Ω :=
        mul_le_mul_of_nonneg_left (le_setNorm_of_mem hΩ_bdd hx)
          (inducedMatrixNorm_nonneg νm νn (A - B))

/-- Distance from a bounded set to `{0}` is at most its set norm:
$\mathfrak{d}(\Omega, \{0\}) \le \|\Omega\|$. -/
theorem hausdorffDistWrt_singleton_zero_le {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) {Ω : Set (n → ℝ)} (hΩ : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    hausdorffDistWrt ν hν Ω ({0} : Set (n → ℝ)) ≤ setNorm ν Ω := by
  refine hausdorffDistWrt_le_of_mem_dist ν hν (setNorm_nonneg ν Ω) ?_ ?_
  · intro x hx
    exact ⟨0, Set.mem_singleton 0, by simpa using le_setNorm_of_mem hΩ_bdd hx⟩
  · rintro y rfl
    obtain ⟨x, hx⟩ := hΩ
    refine ⟨x, hx, ?_⟩
    simpa [zero_sub, map_neg_eq_map] using le_setNorm_of_mem hΩ_bdd hx

/-- Pointwise-bounded union inequality for `hausdorffDistWrt`: if each pair $(\Omega_i, \Gamma_i)$
has nonempty bounded members with $\mathfrak{d}(\Omega_i, \Gamma_i) \le C$ ($C \ge 0$), then
$\mathfrak{d}(\bigcup_i \Omega_i, \bigcup_i \Gamma_i) \le C$. -/
theorem hausdorffDistWrt_iUnion_le_of_forall_le {n : Type*} {ι : Sort*} [Finite n]
    (ν : Seminorm ℝ (n → ℝ)) (hν : ν.IsDefinite) {Ω Γ : ι → Set (n → ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hΩ : ∀ i, (Ω i).Nonempty) (hΓ : ∀ i, (Γ i).Nonempty)
    (hΩ_bdd : ∀ i, Bornology.IsBounded (Ω i)) (hΓ_bdd : ∀ i, Bornology.IsBounded (Γ i))
    (hle : ∀ i, hausdorffDistWrt ν hν (Ω i) (Γ i) ≤ C) :
    hausdorffDistWrt ν hν (⋃ i, Ω i) (⋃ i, Γ i) ≤ C := by
  have hed : @Metric.hausdorffEDist (n → ℝ)
      (seminormMetricSpace ν hν).toPseudoMetricSpace.toPseudoEMetricSpace
      (⋃ i, Ω i) (⋃ i, Γ i) ≤ ENNReal.ofReal C := by
    calc @Metric.hausdorffEDist (n → ℝ)
          (seminormMetricSpace ν hν).toPseudoMetricSpace.toPseudoEMetricSpace
          (⋃ i, Ω i) (⋃ i, Γ i)
        ≤ ⨆ i, @Metric.hausdorffEDist (n → ℝ)
            (seminormMetricSpace ν hν).toPseudoMetricSpace.toPseudoEMetricSpace (Ω i) (Γ i) :=
          @Metric.hausdorffEDist_iUnion_le (n → ℝ)
            (seminormMetricSpace ν hν).toPseudoMetricSpace.toPseudoEMetricSpace ι Ω Γ
      _ ≤ ENNReal.ofReal C := iSup_le fun i ↦ by
          have hfin_i := hausdorffEDist_seminorm_ne_top ν hν (hΩ i) (hΓ i) (hΩ_bdd i) (hΓ_bdd i)
          exact (ENNReal.le_ofReal_iff_toReal_le hfin_i hC).mpr (hle i)
  exact ENNReal.toReal_le_of_le_ofReal hC hed

/-- **Lemma 4(d) (`lem:HausdorffDistance:4`)**:
$\mathfrak{d}(\bigcup_{i \in I} \Omega_i, \bigcup_{i \in I} \Gamma_i) \le
\sup_{i \in I} \mathfrak{d}(\Omega_i, \Gamma_i)$ for families of nonempty bounded sets. -/
theorem hausdorffDistWrt_iUnion_le {n : Type*} {ι : Sort*} [Finite n] [Nonempty ι]
    (ν : Seminorm ℝ (n → ℝ)) (hν : ν.IsDefinite) {Ω Γ : ι → Set (n → ℝ)}
    (hΩ : ∀ i, (Ω i).Nonempty) (hΓ : ∀ i, (Γ i).Nonempty)
    (hΩ_bdd : ∀ i, Bornology.IsBounded (Ω i)) (hΓ_bdd : ∀ i, Bornology.IsBounded (Γ i))
    (hbdd : BddAbove (Set.range fun i ↦ hausdorffDistWrt ν hν (Ω i) (Γ i))) :
    hausdorffDistWrt ν hν (⋃ i, Ω i) (⋃ i, Γ i) ≤
      ⨆ i, hausdorffDistWrt ν hν (Ω i) (Γ i) := by
  have hi0 : 0 ≤ ⨆ i, hausdorffDistWrt ν hν (Ω i) (Γ i) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hausdorffDistWrt_nonneg ν hν (Ω i₀) (Γ i₀)).trans (le_ciSup hbdd i₀)
  exact hausdorffDistWrt_iUnion_le_of_forall_le ν hν hi0 hΩ hΓ hΩ_bdd hΓ_bdd
    (fun i ↦ le_ciSup hbdd i)

end LemmaHausdorffDistance

end

end Papers.arxiv_2112_13503
