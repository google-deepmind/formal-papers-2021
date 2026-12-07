module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.Cones
public import PaperLib.Optimization.Conic.ProperCone
public import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Polar Cones, Dual Cones, Bipolarity, and Horizon Cones

This module formalizes the polarity, duality, dual cone-ordering characterization, and horizon-cone
preliminaries from Section 2 of `arXiv:2107.00117v1` under standard Lean
axioms:

1. **Polar cone, dual cone, bipolarity, and dual ordering**: `polarCone`, `dualCone`, bridges to
   `ProperCone.innerDual` and `ProperCone.polar`, the bipolar theorem
   $(K^\circ)^\circ = \mathrm{cl}(\mathrm{co}\, K)$ for pre-cones, and the dual characterization of
   `coneLE` for closed convex cones.
2. **Horizon cone**: `horizonCone` via `asymptoticCone`, sequential characterization
   $t_k \downarrow 0$, $t_k x_k \to u$, agreement with `Set.recessionCone` on nonempty closed
   convex sets, closure-translation identities, and $K^\infty = \mathrm{cl}\, K$ for cones.

## Main declarations

- Polarity and duality: `polarCone`, `polarCone_def`, `mem_polarCone_iff`, `dualCone`,
  `dualCone_def`, `mem_dualCone_iff`, `polarCone_anti`, `dualCone_anti`, `isCone_polarCone`,
  `isClosed_polarCone`, `convex_polarCone`, `isCone_dualCone`, `isClosed_dualCone`,
  `convex_dualCone`, `dualCone_eq_coe_innerDual`, `polarCone_eq_coe_polar`,
  `dualCone_dualCone_eq_polarCone_polarCone`, `bipolarCone_eq_closure_convexHull`,
  `bipolarCone_eq_self`, `dualCone_dualCone_eq_self`, `coneLE_iff_forall_dualCone`.
- Horizon cone: `horizonCone`, `horizonCone_def`, `mem_horizonCone_iff_seq`,
  `horizonCone_closure_eq`, `horizonCone_mono`, `isClosed_horizonCone`, `isCone_horizonCone`,
  `convex_horizonCone`, `eq_recessionCone_of_closed_convex`, `add_horizonCone_subset_closure`,
  `closure_add_horizonCone_eq_closure`, `add_horizonCone_eq_self`,
  `horizonCone_eq_closure_of_isCone`, `IsCone.subset_horizonCone_add`.

## Source correspondence

- Section 2 (lines 425–455 of `arXiv:2107.00117v1`):
  - Polar/dual cones and bipolarity (lines 425–426): `polarCone`, `dualCone`,
    `bipolarCone_eq_closure_convexHull`, `bipolarCone_eq_self`, `dualCone_dualCone_eq_self`.
  - Horizon cone (lines 427–432): `horizonCone`, `mem_horizonCone_iff_seq`,
    `horizonCone_closure_eq`, `add_horizonCone_subset_closure`,
    `closure_add_horizonCone_eq_closure`, `add_horizonCone_eq_self`,
    `horizonCone_eq_closure_of_isCone`.
  - Lemma 6 (lines 443–455): `coneLE_iff_forall_dualCone`.

## Formalization Notes

- In `arXiv:2107.00117v1`, Section 2, Lemma 6 (line 447), the displayed
  equivalence writes $y \ge_K x \iff \langle u, x \rangle \ge \langle u, y \rangle$ for all
  $u \in -K^\circ$, reversing the inequality relative to its proof on line 452
  ($x \ge_K y \iff \langle u, x - y \rangle \ge 0$ for all $u \in -K^\circ$). Repaired as
  `coneLE_iff_forall_dualCone`: `coneLE K x y ↔ ∀ u ∈ dualCone K, inner ℝ u x ≤ inner ℝ u y`.
- In `arXiv:2107.00117v1`, Section 2, line 431 writes $C + C^\infty = \mathrm{cl}\, C$ for a
  nonempty convex set $C$; for $C = (0, 1) \subset \mathbb{R}$, $C^\infty = \{0\}$ and
  $C + C^\infty = (0, 1) \subsetneq [0, 1] = \mathrm{cl}\, C$. Repaired as
  `add_horizonCone_subset_closure`, `closure_add_horizonCone_eq_closure`, and
  `add_horizonCone_eq_self`.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Polar cone, dual cone, bipolar theorem, and dual ordering characterization -/

section PolarAndDual
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The *polar cone* `K° = {v | ∀ u ∈ K, inner ℝ u v ≤ 0}` of a subset `K`. -/
def polarCone (K : Set E) : Set E := {v | ∀ u ∈ K, inner ℝ u v ≤ 0}

/-- Definitional equality for `polarCone`. -/
lemma polarCone_def (K : Set E) : polarCone K = {v | ∀ u ∈ K, inner ℝ u v ≤ 0} := by rfl

@[simp, grind =]
lemma mem_polarCone_iff {K : Set E} {v : E} :
    v ∈ polarCone K ↔ ∀ u ∈ K, inner ℝ u v ≤ 0 := by rfl

/-- The *dual cone* `-K°` of a subset `K`. -/
def dualCone (K : Set E) : Set E := -polarCone K

/-- Definitional equality for `dualCone`. -/
lemma dualCone_def (K : Set E) : dualCone K = -polarCone K := by rfl

@[simp, grind =]
lemma mem_dualCone_iff {K : Set E} {v : E} :
    v ∈ dualCone K ↔ ∀ u ∈ K, 0 ≤ inner ℝ u v := by
  rw [dualCone_def, Set.mem_neg, mem_polarCone_iff]
  exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ by rw [inner_neg_right, neg_nonpos]

/-- Polarity reverses inclusions. -/
theorem polarCone_anti {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) : polarCone K₂ ⊆ polarCone K₁ :=
  fun _ hv _ hu ↦ hv _ (h hu)

/-- Dual-cone formation reverses inclusions. -/
theorem dualCone_anti {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) : dualCone K₂ ⊆ dualCone K₁ := by
  intro v hv
  rw [mem_dualCone_iff] at hv ⊢
  exact fun u hu ↦ hv u (h hu)

/-- The polar cone of any set is a cone. -/
theorem isCone_polarCone (K : Set E) : IsCone (polarCone K) :=
  isCone_iff.mpr ⟨⟨0, by simp⟩, fun v hv t ht ↦ by
    rw [mem_polarCone_iff] at hv ⊢
    intro u hu
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hv u hu)⟩

/-- The polar cone of any set is closed. -/
theorem isClosed_polarCone (K : Set E) : IsClosed (polarCone K) := by
  have hEq : polarCone K = ⋂ u ∈ K, {v : E | inner ℝ u v ≤ 0} := by
    ext v; simp
  rw [hEq]
  exact isClosed_biInter fun u _ ↦ isClosed_le (continuous_const.inner continuous_id)
    continuous_const

/-- The polar cone of any set is convex. -/
theorem convex_polarCone (K : Set E) : Convex ℝ (polarCone K) := by
  intro x hx y hy a b ha hb _
  rw [mem_polarCone_iff] at hx hy ⊢
  intro u hu
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx u hu))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy u hu))

/-- The dual cone of any set is a cone. -/
theorem isCone_dualCone (K : Set E) : IsCone (dualCone K) := by
  rw [dualCone_def]
  exact (isCone_polarCone K).neg

/-- The dual cone of any set is closed. -/
theorem isClosed_dualCone (K : Set E) : IsClosed (dualCone K) := by
  rw [dualCone_def]
  exact (isClosed_polarCone K).neg

/-- The dual cone of any set is convex. -/
theorem convex_dualCone (K : Set E) : Convex ℝ (dualCone K) := by
  rw [dualCone_def]
  exact (convex_polarCone K).neg

/-- Double dual cone equals double polar cone for any subset `K`. -/
theorem dualCone_dualCone_eq_polarCone_polarCone (K : Set E) :
    dualCone (dualCone K) = polarCone (polarCone K) := by
  ext v
  simp only [mem_dualCone_iff, mem_polarCone_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have h0 : 0 ≤ inner ℝ (-w) v := h (-w) fun u hu ↦ by
      rw [inner_neg_right, neg_nonneg]
      exact hw u hu
    linarith [inner_neg_left (𝕜 := ℝ) w v]
  · have h0 : inner ℝ (-w) v ≤ 0 := h (-w) fun u hu ↦ by
      rw [inner_neg_right, neg_nonpos]
      exact hw u hu
    linarith [inner_neg_left (𝕜 := ℝ) w v]

end PolarAndDual

section BipolarComplete
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `dualCone K` agrees with the carrier of `ProperCone.innerDual K`. -/
theorem dualCone_eq_coe_innerDual (K : Set E) :
    dualCone K = (ProperCone.innerDual K : Set E) := by
  ext v; simp

/-- For a closed convex cone `K`, `polarCone K` agrees with the carrier of
`(hK.toProperCone hcl hconv).polar`. -/
theorem polarCone_eq_coe_polar {K : Set E} (hK : IsCone K) (hcl : IsClosed K)
    (hconv : Convex ℝ K) :
    polarCone K = ((hK.toProperCone hcl hconv).polar : Set E) := by
  ext v; simp

/-- Bipolar theorem for a pre-cone `K` in a complete real inner product space:
`polarCone (polarCone K) = closure (convexHull ℝ K)`. -/
theorem bipolarCone_eq_closure_convexHull {K : Set E} (hK : IsPreCone K) :
    polarCone (polarCone K) = closure (convexHull ℝ K) := by
  have h0_mem : (0 : E) ∈ closure (convexHull ℝ K) := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty
    have hseq : ∀ k : ℕ, (1 / ((k : ℝ) + 1)) • x₀ ∈ convexHull ℝ K := fun k ↦
      subset_convexHull ℝ K (hK.smul_mem hx₀ (by positivity))
    have ht0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • x₀) atTop (𝓝 0) := by
      simpa using ht0.smul_const x₀
    exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hseq)
  have hcone_clco : IsCone (closure (convexHull ℝ K)) := by
    rw [isCone_iff]
    refine ⟨⟨0, h0_mem⟩, fun x hx t ht ↦ ?_⟩
    rcases ht.eq_or_lt with rfl | ht_pos
    · simpa using h0_mem
    · have hsub : (fun z : E ↦ t • z) '' convexHull ℝ K ⊆ convexHull ℝ K := by
        rw [Set.image_subset_iff]
        exact convexHull_min
          (fun z hz ↦ subset_convexHull ℝ K (hK.smul_mem hz ht_pos))
          ((convex_convexHull ℝ K).linear_preimage (LinearMap.lsmul ℝ E t))
      exact (continuous_const_smul t).closure_preimage_subset (convexHull ℝ K)
        (closure_mono (Set.image_subset_iff.mp hsub) hx)
  let P : ProperCone ℝ E :=
    hcone_clco.toProperCone isClosed_closure (convex_convexHull ℝ K).closure
  have hdual_eq : ProperCone.innerDual (P : Set E) = ProperCone.innerDual K := by
    ext v
    simp only [ProperCone.mem_innerDual, P, IsCone.coe_toProperCone]
    refine ⟨fun h u hu ↦ h (subset_closure (subset_convexHull ℝ K hu)), fun h ↦ ?_⟩
    have hclosed : IsClosed {u : E | 0 ≤ inner ℝ u v} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    have hconv : Convex ℝ {u : E | 0 ≤ inner ℝ u v} := by
      intro x hx y hy a b ha hb _
      change 0 ≤ inner ℝ (a • x + b • y) v
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hsub : K ⊆ {u : E | 0 ≤ inner ℝ u v} := fun u hu ↦ h hu
    exact closure_minimal (convexHull_min hsub hconv) hclosed
  rw [← dualCone_dualCone_eq_polarCone_polarCone, dualCone_eq_coe_innerDual,
    dualCone_eq_coe_innerDual, ← hdual_eq, P.innerDual_innerDual]
  exact IsCone.coe_toProperCone hcone_clco isClosed_closure (convex_convexHull ℝ K).closure

/-- Bipolar theorem for a closed convex cone `K` in a complete real inner product space:
`polarCone (polarCone K) = K`. -/
theorem bipolarCone_eq_self {K : Set E} (hK : IsCone K) (hcl : IsClosed K) (hconv : Convex ℝ K) :
    polarCone (polarCone K) = K := by
  rw [bipolarCone_eq_closure_convexHull hK.isPreCone, hconv.convexHull_eq, hcl.closure_eq]

/-- Double dual cone identity for a closed convex cone `K` in a complete real inner product space:
`dualCone (dualCone K) = K`. -/
theorem dualCone_dualCone_eq_self {K : Set E} (hK : IsCone K) (hcl : IsClosed K)
    (hconv : Convex ℝ K) : dualCone (dualCone K) = K := by
  rw [dualCone_dualCone_eq_polarCone_polarCone, bipolarCone_eq_self hK hcl hconv]

/-- Dual characterization of the cone preorder `coneLE K x y` for a closed convex cone `K` in a
complete real inner product space: `coneLE K x y ↔ ∀ u ∈ dualCone K, inner ℝ u x ≤ inner ℝ u y`. -/
theorem coneLE_iff_forall_dualCone {K : Set E} (hK : IsCone K) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {x y : E} :
    coneLE K x y ↔ ∀ u ∈ dualCone K, inner ℝ u x ≤ inner ℝ u y := by
  conv_lhs => rw [coneLE_iff, ← dualCone_dualCone_eq_self hK hcl hconv, mem_dualCone_iff]
  refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  rw [inner_sub_right, sub_nonneg]

end BipolarComplete

/-! ### Horizon cone -/

section HorizonCone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *horizon cone* $C^\infty$ of a subset $C \subseteq E$, realized as `asymptoticCone ℝ C`. -/
noncomputable def horizonCone (C : Set E) : Set E := asymptoticCone ℝ C

/-- Definitional equality for `horizonCone`. -/
lemma horizonCone_def (C : Set E) : horizonCone C = asymptoticCone ℝ C := by rfl

/-- Sequential characterization of the horizon cone in a real normed space: `u ∈ horizonCone C` iff
there exist sequences `t : ℕ → ℝ` with `0 < t k`, `t k → 0` and `x : ℕ → E` in `C` with
`t k • x k → u`. -/
theorem mem_horizonCone_iff_seq {C : Set E} {u : E} :
    u ∈ horizonCone C ↔
      ∃ (t : ℕ → ℝ) (x : ℕ → E),
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
          (∀ k, x k ∈ C) ∧ Tendsto (fun k ↦ t k • x k) atTop (𝓝 u) := by
  rw [horizonCone_def, mem_asymptoticCone_iff]
  constructor
  · intro hu
    rw [AffineSpace.asymptoticNhds_eq_smul, ← Filter.map₂_smul, ← Filter.map_prod_eq_map₂,
      Filter.frequently_map] at hu
    have hex : ∀ k : ℕ, ∃ q : ℝ × E,
        ((k : ℝ) + 1 < q.1 ∧ dist q.2 u < 1 / ((k : ℝ) + 1)) ∧ q.1 • q.2 ∈ C := fun k ↦ by
      have hmem : Set.Ioi ((k : ℝ) + 1) ×ˢ Metric.ball u (1 / ((k : ℝ) + 1)) ∈
          atTop ×ˢ 𝓝 u :=
        Filter.prod_mem_prod (Filter.Ioi_mem_atTop _) (Metric.ball_mem_nhds u (by positivity))
      obtain ⟨q, hqC, hqU⟩ := (hu.and_eventually hmem).exists
      exact ⟨q, ⟨Set.mem_Ioi.mp hqU.1, Metric.mem_ball.mp hqU.2⟩, hqC⟩
    choose q hq using hex
    let s : ℕ → ℝ := fun k ↦ (q k).1
    let y : ℕ → E := fun k ↦ (q k).2
    have hs_pos : ∀ k, 0 < s k := fun k ↦ by linarith [(hq k).1.1]
    have hs_top : Tendsto s atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hq k).1.1.le)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hy_lim : Tendsto y atTop (𝓝 u) :=
      tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hq k).1.2.le)
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine ⟨fun k ↦ (s k)⁻¹, fun k ↦ s k • y k, fun k ↦ inv_pos.mpr (hs_pos k),
      tendsto_inv_atTop_zero.comp hs_top, fun k ↦ (hq k).2, ?_⟩
    have hsimp : (fun k ↦ (s k)⁻¹ • (s k • y k)) = y :=
      funext fun k ↦ inv_smul_smul₀ (hs_pos k).ne' (y k)
    rwa [hsimp]
  · rintro ⟨t, x, ht_pos, ht0, hxC, htx⟩
    have ht_nhds : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht0, Filter.Eventually.of_forall ht_pos⟩
    have hinv : Tendsto (fun k ↦ (t k)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp ht_nhds
    have hasymp : Tendsto (fun k ↦ (t k)⁻¹ • (t k • x k)) atTop
        (AffineSpace.asymptoticNhds ℝ E u) :=
      hinv.atTop_smul_nhds_tendsto_asymptoticNhds htx
    have hsimp : (fun k ↦ (t k)⁻¹ • (t k • x k)) = x :=
      funext fun k ↦ inv_smul_smul₀ (ht_pos k).ne' (x k)
    rw [hsimp] at hasymp
    exact hasymp.frequently (Filter.Eventually.of_forall hxC).frequently

/-- Taking the closure of a set leaves its horizon cone unchanged. -/
@[simp]
theorem horizonCone_closure_eq (C : Set E) : horizonCone (closure C) = horizonCone C := by
  rw [horizonCone_def, horizonCone_def]
  exact asymptoticCone_closure C

/-- Monotonicity of `horizonCone` under set inclusion. -/
theorem horizonCone_mono {C₁ C₂ : Set E} (h : C₁ ⊆ C₂) : horizonCone C₁ ⊆ horizonCone C₂ := by
  rw [horizonCone_def, horizonCone_def]
  exact asymptoticCone_mono h

/-- The horizon cone of any set is closed. -/
theorem isClosed_horizonCone (C : Set E) : IsClosed (horizonCone C) := by
  rw [horizonCone_def]
  exact isClosed_asymptoticCone

/-- The horizon cone of a nonempty set is a cone. -/
theorem isCone_horizonCone {C : Set E} (hC : C.Nonempty) : IsCone (horizonCone C) := by
  rw [horizonCone_def, isCone_iff]
  exact ⟨asymptoticCone_nonempty.mpr hC, fun _ hv _ ht ↦ smul_mem_asymptoticCone ht hv⟩

/-- The horizon cone of a convex set is convex. -/
theorem convex_horizonCone {C : Set E} (hC : Convex ℝ C) : Convex ℝ (horizonCone C) := by
  rw [horizonCone_def]
  exact hC.asymptoticCone

/-- For a nonempty closed convex set `C`, `horizonCone C` equals
`(Set.recessionCone ℝ C : Set E)`. -/
theorem eq_recessionCone_of_closed_convex {C : Set E} (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) : horizonCone C = (Set.recessionCone ℝ C : Set E) := by
  rw [horizonCone_def]
  exact (hconv.recessionCone_eq_asymptoticCone hcl hne).symm

/-- For any convex set `C`, `C + horizonCone C ⊆ closure C`. -/
theorem add_horizonCone_subset_closure {C : Set E} (hconv : Convex ℝ C) :
    C + horizonCone C ⊆ closure C := by
  rintro _ ⟨x, hx, v, hv, rfl⟩
  rw [horizonCone_def] at hv
  have hv' : v ∈ asymptoticCone ℝ (closure C) := by
    rwa [asymptoticCone_closure]
  simpa [vadd_eq_add, add_comm] using
    hconv.closure.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone isClosed_closure zero_le_one
      hv' (subset_closure hx)

/-- For a nonempty convex set `C`, `closure C + horizonCone C = closure C`. -/
theorem closure_add_horizonCone_eq_closure {C : Set E} (hne : C.Nonempty) (hconv : Convex ℝ C) :
    closure C + horizonCone C = closure C := by
  refine Set.Subset.antisymm ?_
    fun x hx ↦ ⟨x, hx, 0, (isCone_horizonCone hne).zero_mem, add_zero x⟩
  have hsub := add_horizonCone_subset_closure hconv.closure
  rwa [horizonCone_closure_eq, closure_closure] at hsub

/-- For a nonempty closed convex set `C`, `C + horizonCone C = C`. -/
theorem add_horizonCone_eq_self {C : Set E} (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) : C + horizonCone C = C := by
  simpa only [hcl.closure_eq] using closure_add_horizonCone_eq_closure hne hconv

/-- The horizon cone of a cone `K` equals `closure K`. -/
theorem horizonCone_eq_closure_of_isCone {K : Set E} (hK : IsCone K) :
    horizonCone K = closure K := by
  rw [horizonCone_def]
  exact asymptoticCone_eq_closure_of_forall_smul_mem fun _ hc _ hx ↦ hK.smul_mem hx hc.le

/-- Any cone `K` added to a nonempty set `C` is contained in `horizonCone (C + K)`. -/
theorem IsCone.subset_horizonCone_add {C K : Set E} (hC : C.Nonempty) (hK : IsCone K) :
    K ⊆ horizonCone (C + K) := by
  obtain ⟨x₀, hx₀⟩ := hC
  intro v hv
  rw [mem_horizonCone_iff_seq]
  refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun k ↦ x₀ + ((k : ℝ) + 1) • v,
    fun k ↦ by positivity,
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
    fun k ↦ ⟨x₀, hx₀, ((k : ℝ) + 1) • v, hK.smul_mem hv (by positivity), rfl⟩, ?_⟩
  have hsimp : (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • (x₀ + ((k : ℝ) + 1) • v)) =
      fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • x₀ + v := by
    ext k
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [smul_add, smul_smul, one_div_mul_cancel hk_ne, one_smul]
  rw [hsimp]
  have ht0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • x₀) atTop (𝓝 0) := by
    simpa using ht0.smul_const x₀
  simpa using hx0.add (tendsto_const_nhds (x := v))

end HorizonCone

end Papers.arxiv_2107_00117

end
