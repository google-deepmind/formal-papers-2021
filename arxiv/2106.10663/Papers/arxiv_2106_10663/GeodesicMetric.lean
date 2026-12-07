module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Camilli, Adriano Festa, "A system of
   of Hamilton-Jacobi equations characterizing geodesic centroidal tessellations",
   arXiv:2106.10663 (v3), https://arxiv.org/abs/2106.10663. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10663.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Geodesic Control Distance, Support Hamiltonian, and Eikonal Viscosity Solutions

Analytical properties of the control distance $d_C$ and support Hamiltonian
$H(x, p) = \sup_{q \in C(x)} \langle p, q \rangle$ from Section 2 of Camilli–Festa
(`arXiv:2106.10663v3`), including metric/quasi-metric structure, equivalence with the Euclidean
distance, positive homogeneity, convexity, and Hausdorff–Lipschitz continuity of $H$, and
Crandall–Lions viscosity sub- and supersolution verification for $u(x) = -\omega + d_C(y, x)$.

## Main declarations

* `exists_isControlTraj_line`, `geodesicDist_nonneg`, `geodesicDist_self`,
  `geodesicDist_le_inv_mul_dist`, `isControlTraj_concat`, `geodesicDist_triangle`,
  `dist_le_mul_geodesicDist_of_bounded`, `geodesicDist_pos_of_ne`, `geodesicDist_comm`:
  existence of admissible trajectories and quasi-metric / metric bounds for $d_C$.
* `supportHamiltonian_zero`, `supportHamiltonian_nonneg`, `supportHamiltonian_smul_of_nonneg`,
  `supportHamiltonian_add_le`, `convexOn_supportHamiltonian`,
  `abs_supportHamiltonian_sub_le_hausdorff`, `abs_supportHamiltonian_sub_le`,
  `abs_supportHamiltonian_sub_le_one_add`: structural and Lipschitz properties of $H(x, p)$.
* `lipschitzWith_geodesicDist_right`, `isHJViscositySubsolOn_geodesicDist`,
  `isHJViscositySupersolOn_geodesicDist`, `isEikonalValueSol_geodesicDist`: Crandall–Lions
  viscosity verification for $u(x) = -\omega + d_C(y, x)$.

## Source correspondence

Read against `Camilli_Festa_17_5_22.tex` (`arXiv:2106.10663v3`):

* Section 2 (`\label{sec:K_means}`, eq. `\eqref{eq:gendist_dist}`): `exists_isControlTraj_line`,
  `geodesicDist_nonneg`, `geodesicDist_self`, `geodesicDist_triangle`,
  `dist_le_mul_geodesicDist_of_bounded`, `geodesicDist_pos_of_ne`, `geodesicDist_comm`.
* Section 2 (Hamiltonian properties (i)–(iii) and `\eqref{eq:gendist_HJ}`):
  `supportHamiltonian_zero`, `supportHamiltonian_nonneg`, `supportHamiltonian_smul_of_nonneg`,
  `convexOn_supportHamiltonian`, `abs_supportHamiltonian_sub_le`,
  `abs_supportHamiltonian_sub_le_one_add`, `isEikonalValueSol_geodesicDist`.

## Formalization notes

None in the general control-metric and Hamilton–Jacobi results proved in this module.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section PiecewiseMeanValue

/-- Piecewise mean-value inequality on `[a, b]`: if `f : ℝ → E` is continuous on `[a, b]` (`a ≤ b`)
and differentiable with `‖f' t‖ ≤ B` on `(a, b) \ S` for a finite set `S : Finset ℝ`, then
`‖f b - f a‖ ≤ B * (b - a)`. -/
private lemma norm_image_sub_le_of_finset_breaks {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {S : Finset ℝ} {a b B : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt f (f' t) t ∧ ‖f' t‖ ≤ B) :
    ‖f b - f a‖ ≤ B * (b - a) := by
  classical
  have hstrong : ∀ (n : ℕ) (a b : ℝ), a ≤ b →
      (S.filter fun t ↦ t ∈ Set.Ioo a b).card = n →
      ContinuousOn f (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt f (f' t) t ∧ ‖f' t‖ ≤ B) →
      ‖f b - f a‖ ≤ B * (b - a) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hab hcard hcont hderiv
      by_cases hn0 : n = 0
      · subst hn0
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · have hemp : S.filter (fun t ↦ t ∈ Set.Ioo a b) = ∅ := Finset.card_eq_zero.mp hcard
          have hno : ∀ t ∈ Set.Ioo a b, t ∉ (S : Set ℝ) := by
            intro t ht htS
            have : t ∈ S.filter (fun s ↦ s ∈ Set.Ioo a b) := Finset.mem_filter.mpr ⟨htS, ht⟩
            rw [hemp] at this
            exact Finset.notMem_empty t this
          have hstep : ∀ x ∈ Set.Ioo a b, ‖f b - f x‖ ≤ B * (b - x) := by
            intro x hx
            have hx_nhds : Tendsto (fun y ↦ ‖f y - f x‖) (𝓝[<] b) (𝓝 ‖f b - f x‖) := by
              have hc : ContinuousWithinAt (fun y ↦ ‖f y - f x‖) (Set.Icc a b) b :=
                (hcont.sub continuousOn_const).norm b (Set.right_mem_Icc.mpr hab)
              exact hc.mono_left
                ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hlt)).trans
                  (nhdsWithin_mono b Set.Ioo_subset_Icc_self))
            have hrhs : Tendsto (fun y : ℝ ↦ B * (y - x)) (𝓝[<] b) (𝓝 (B * (b - x))) :=
              ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto b).mono_left
                nhdsWithin_le_nhds
            refine le_of_tendsto_of_tendsto hx_nhds hrhs ?_
            filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
            have hy_mem : y ∈ Set.Ioo a b := ⟨hx.1.trans hy.1, hy.2⟩
            have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun t ht ↦ (hderiv t ⟨ht, hno t ht⟩).1.hasDerivWithinAt)
              (fun t ht ↦ (hderiv t ⟨ht, hno t ht⟩).2)
              (convex_Ioo a b) hx hy_mem
            calc ‖f y - f x‖ ≤ B * ‖y - x‖ := hmv
              _ = B * (y - x) := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hy.1)]
          have ha_nhds : Tendsto (fun x ↦ ‖f b - f x‖) (𝓝[>] a) (𝓝 ‖f b - f a‖) := by
            have hc : ContinuousWithinAt (fun x ↦ ‖f b - f x‖) (Set.Icc a b) a :=
              (continuousOn_const.sub hcont).norm a (Set.left_mem_Icc.mpr hab)
            exact hc.mono_left
              ((nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hlt)).trans
                (nhdsWithin_mono a Set.Ioo_subset_Icc_self))
          have hrhs_a : Tendsto (fun x : ℝ ↦ B * (b - x)) (𝓝[>] a) (𝓝 (B * (b - a))) :=
            ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto a).mono_left
              nhdsWithin_le_nhds
          refine le_of_tendsto_of_tendsto ha_nhds hrhs_a ?_
          filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
          exact hstep x hx
      · have hne : (S.filter fun t ↦ t ∈ Set.Ioo a b).Nonempty := by
          rw [← hcard] at hn0
          exact Finset.card_pos.mp (Nat.pos_of_ne_zero hn0)
        obtain ⟨s₀, hs₀⟩ := hne
        rw [Finset.mem_filter] at hs₀
        have hsub₁ : S.filter (fun t ↦ t ∈ Set.Ioo a s₀) ⊂ S.filter (fun t ↦ t ∈ Set.Ioo a b) := by
          refine ⟨fun t ht ↦ ?_, fun hsub ↦ ?_⟩
          · rw [Finset.mem_filter] at ht ⊢
            exact ⟨ht.1, ht.2.1, ht.2.2.trans hs₀.2.2⟩
          · have := hsub (Finset.mem_filter.mpr hs₀)
            rw [Finset.mem_filter] at this
            exact lt_irrefl s₀ this.2.2
        have hsub₂ : S.filter (fun t ↦ t ∈ Set.Ioo s₀ b) ⊂ S.filter (fun t ↦ t ∈ Set.Ioo a b) := by
          refine ⟨fun t ht ↦ ?_, fun hsub ↦ ?_⟩
          · rw [Finset.mem_filter] at ht ⊢
            exact ⟨ht.1, hs₀.2.1.trans ht.2.1, ht.2.2⟩
          · have := hsub (Finset.mem_filter.mpr hs₀)
            rw [Finset.mem_filter] at this
            exact lt_irrefl s₀ this.2.1
        have hc₁ : (S.filter fun t ↦ t ∈ Set.Ioo a s₀).card < n := by
          rw [← hcard]; exact Finset.card_lt_card hsub₁
        have hc₂ : (S.filter fun t ↦ t ∈ Set.Ioo s₀ b).card < n := by
          rw [← hcard]; exact Finset.card_lt_card hsub₂
        have hleft := ih _ hc₁ a s₀ hs₀.2.1.le rfl
          (hcont.mono (Set.Icc_subset_Icc_right hs₀.2.2.le))
          (fun t ht ↦ hderiv t ⟨⟨ht.1.1, ht.1.2.trans hs₀.2.2⟩, ht.2⟩)
        have hright := ih _ hc₂ s₀ b hs₀.2.2.le rfl
          (hcont.mono (Set.Icc_subset_Icc_left hs₀.2.1.le))
          (fun t ht ↦ hderiv t ⟨⟨hs₀.2.1.trans ht.1.1, ht.1.2⟩, ht.2⟩)
        calc ‖f b - f a‖ = ‖(f b - f s₀) + (f s₀ - f a)‖ := by congr 1; abel
          _ ≤ ‖f b - f s₀‖ + ‖f s₀ - f a‖ := norm_add_le _ _
          _ ≤ B * (b - s₀) + B * (s₀ - a) := add_le_add hright hleft
          _ = B * (b - a) := by ring
  exact hstrong _ a b hab rfl hcont hderiv

end PiecewiseMeanValue

section TrajectoryAndDistance

variable {d : ℕ}

/-- Straight-line admissible trajectory joining `x` to `y` in time `T = δ⁻¹ * dist x y` whenever
`Metric.closedBall 0 δ ⊆ C z` for all `z` (`0 < δ`). -/
theorem exists_isControlTraj_line
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ z, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ ⊆ (C z : Set _))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d)),
      T = δ⁻¹ * dist x y ∧ IsControlTraj C x y T X := by
  by_cases hxy : x = y
  · subst hxy
    refine ⟨0, fun _ ↦ x, by simp, le_rfl, rfl, rfl, continuousOn_const, ∅, fun _ ↦ 0, ?_,
      ⟨0, LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ by
        rw [Set.Icc_self] at ht₁ ht₂
        simp [Set.eq_of_mem_singleton ht₁, Set.eq_of_mem_singleton ht₂]⟩⟩
    intro t ht
    have ht0 : t = 0 := by
      simp only [Set.Icc_self, Set.mem_sdiff, Set.mem_singleton_iff, Finset.coe_empty,
        Set.mem_empty_iff_false, not_false_eq_true, and_true] at ht
      exact ht
    subst ht0
    refine ⟨hasDerivAt_const 0 x, hball x ?_⟩
    simp [hδ.le]
  · have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
    let T : ℝ := δ⁻¹ * dist x y
    let v : EuclideanSpace ℝ (Fin d) := (δ / dist x y) • (y - x)
    let X : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • v
    have hT_nonneg : 0 ≤ T := mul_nonneg (inv_nonneg.mpr hδ.le) hdist_pos.le
    have hXT : X T = y := by
      dsimp only [X, T, v]
      rw [smul_smul]
      have hmul : (δ⁻¹ * dist x y) * (δ / dist x y) = 1 := by
        field_simp [hδ.ne', hdist_pos.ne']
      rw [hmul, one_smul, add_sub_cancel]
    have hv_norm : ‖v‖ = δ := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hdist_pos.le), ← dist_eq_norm,
        dist_comm y x, div_mul_cancel₀ _ hdist_pos.ne']
    have hv_mem : ∀ t, v ∈ C (X t) := fun t ↦
      hball (X t) (by simp [Metric.mem_closedBall, hv_norm])
    have hderiv : ∀ t : ℝ, HasDerivAt X v t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
      rw [one_smul] at h1
      simpa only [X] using h1.const_add x
    have hlip : LipschitzWith ⟨δ, hδ.le⟩ X := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
      dsimp only [X]
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv_norm, Real.norm_eq_abs,
        ← Real.dist_eq, mul_comm]
      exact le_rfl
    refine ⟨T, X, rfl, hT_nonneg, by simp [X], hXT, hlip.continuous.continuousOn, ∅, fun _ ↦ v,
      fun t _ ↦ ⟨hderiv t, hv_mem t⟩, ⟨⟨δ, hδ.le⟩, hlip.lipschitzOnWith⟩⟩

/-- The trajectory duration set `{T | ∃ X, IsControlTraj C x y T X}` is bounded below by `0`. -/
lemma bddBelow_controlTraj_time
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    BddBelow {T : ℝ | ∃ X, IsControlTraj C x y T X} :=
  ⟨0, by rintro T ⟨_, hT, _⟩; exact hT⟩

/-- Every admissible trajectory of duration `T` bounds `geodesicDist C x y` from above. -/
theorem geodesicDist_le_of_isControlTraj
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} {T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlTraj C x y T X) :
    geodesicDist C x y ≤ T :=
  csInf_le (bddBelow_controlTraj_time C x y) ⟨X, hX⟩

/-- `geodesicDist C x y` is always nonnegative. -/
theorem geodesicDist_nonneg
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ geodesicDist C x y :=
  Real.sInf_nonneg fun _ ⟨_, hT, _⟩ ↦ hT

/-- `geodesicDist C x x = 0` whenever `0 ∈ C x`. -/
theorem geodesicDist_self
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C x) :
    geodesicDist C x x = 0 := by
  refine le_antisymm ?_ (geodesicDist_nonneg C x x)
  refine geodesicDist_le_of_isControlTraj ⟨le_rfl, rfl, rfl, continuousOn_const, ∅, fun _ ↦ 0, ?_,
    ⟨0, LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [Set.Icc_self] at ht₁ ht₂
      simp [Set.eq_of_mem_singleton ht₁, Set.eq_of_mem_singleton ht₂]⟩⟩
  intro t ht
  have ht0 : t = 0 := by
    simp only [Set.Icc_self, Set.mem_sdiff, Set.mem_singleton_iff, Finset.coe_empty,
      Set.mem_empty_iff_false, not_false_eq_true, and_true] at ht
    exact ht
  subst ht0
  exact ⟨hasDerivAt_const 0 x, h0⟩

/-- Upper Lipschitz bound `d_C(x, y) ≤ δ⁻¹ * dist x y` under `(L, δ)`-admissibility. -/
theorem geodesicDist_le_inv_mul_dist
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    geodesicDist C x y ≤ δ⁻¹ * dist x y := by
  obtain ⟨_, hδ, _, _, hball⟩ := hC
  obtain ⟨T, X, hT, hX⟩ := exists_isControlTraj_line hδ hball x y
  exact hT ▸ geodesicDist_le_of_isControlTraj hX

/-- Concatenation of two admissible trajectories `X₁` on `[0, T₁]` and `X₂` on `[0, T₂]`. -/
theorem isControlTraj_concat
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y z : EuclideanSpace ℝ (Fin d)} {T₁ T₂ : ℝ}
    {X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsControlTraj C x y T₁ X₁) (h₂ : IsControlTraj C y z T₂ X₂) :
    IsControlTraj C x z (T₁ + T₂) (fun t ↦ if t ≤ T₁ then X₁ t else X₂ (t - T₁)) := by
  obtain ⟨hT₁, hX₁0, hX₁T, hcont₁, S₁, v₁, hv₁, M₁, hlip₁⟩ := h₁
  obtain ⟨hT₂, hX₂0, hX₂T, hcont₂, S₂, v₂, hv₂, M₂, hlip₂⟩ := h₂
  let X : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ if t ≤ T₁ then X₁ t else X₂ (t - T₁)
  have hT : 0 ≤ T₁ + T₂ := add_nonneg hT₁ hT₂
  have hX0 : X 0 = x := by simp [X, hT₁, hX₁0]
  have hXT : X (T₁ + T₂) = z := by
    dsimp only [X]
    split_ifs with hle
    · have hT₂0 : T₂ = 0 := by linarith
      subst hT₂0
      simp [hX₁T, ← hX₂0, hX₂T]
    · simp [hX₂T]
  have hcont_right : ContinuousOn (fun t ↦ X₂ (t - T₁)) (Set.Icc T₁ (T₁ + T₂)) :=
    hcont₂.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont_left_ext : ContinuousOn X (Set.Icc 0 T₁) :=
    hcont₁.congr fun t ht ↦ by simp [X, ht.2]
  have hcont_right_ext : ContinuousOn X (Set.Icc T₁ (T₁ + T₂)) := by
    refine hcont_right.congr fun t ht ↦ ?_
    dsimp only [X]
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · simp [hX₁T, hX₂0]
    · simp [not_le.mpr hgt]
  have hUnion : Set.Icc 0 T₁ ∪ Set.Icc T₁ (T₁ + T₂) = Set.Icc 0 (T₁ + T₂) :=
    Set.Icc_union_Icc_eq_Icc hT₁ (by linarith)
  have hcont : ContinuousOn X (Set.Icc 0 (T₁ + T₂)) := by
    rw [← hUnion]
    exact ContinuousOn.union_of_isClosed hcont_left_ext hcont_right_ext isClosed_Icc isClosed_Icc
  classical
  let S : Finset ℝ := insert T₁ (S₁ ∪ S₂.image (fun s ↦ s + T₁))
  let v : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ if t < T₁ then v₁ t else v₂ (t - T₁)
  have hv : ∀ t ∈ Set.Icc 0 (T₁ + T₂) \ (S : Set ℝ), HasDerivAt X (v t) t ∧ v t ∈ C (X t) := by
    intro t ht
    have ht_notS : t ∉ (S : Set ℝ) := ht.2
    have ht_ne : t ≠ T₁ := fun heq ↦ ht_notS (by simp [S, heq])
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have ht1 : t ∈ Set.Icc 0 T₁ \ (S₁ : Set ℝ) :=
        ⟨⟨ht.1.1, hlt.le⟩, fun hmem ↦ ht_notS (by simp [S, hmem])⟩
      obtain ⟨hd₁, hmem₁⟩ := hv₁ t ht1
      have hev : ∀ᶠ s in 𝓝 t, X s = X₁ s := by
        filter_upwards [eventually_lt_nhds hlt] with s hs
        simp [X, hs.le]
      have hd : HasDerivAt X (v₁ t) t := hd₁.congr_of_eventuallyEq hev
      have hXt : X t = X₁ t := by simp [X, hlt.le]
      have hvt : v t = v₁ t := by simp [v, hlt]
      rw [hvt, hXt]
      exact ⟨hd, hmem₁⟩
    · have ht2 : t - T₁ ∈ Set.Icc 0 T₂ \ (S₂ : Set ℝ) := by
        refine ⟨⟨by linarith, by linarith [ht.1.2]⟩, fun hmem ↦ ht_notS ?_⟩
        simp only [S, Finset.coe_insert, Finset.coe_union, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_union, Set.mem_image]
        right; right
        exact ⟨t - T₁, hmem, sub_add_cancel t T₁⟩
      obtain ⟨hd₂, hmem₂⟩ := hv₂ (t - T₁) ht2
      have hev : ∀ᶠ s in 𝓝 t, X s = X₂ (s - T₁) := by
        filter_upwards [eventually_gt_nhds hgt] with s hs
        simp [X, not_le.mpr hs]
      have hd_sub : HasDerivAt (fun s ↦ s - T₁) 1 t := (hasDerivAt_id t).sub_const T₁
      have hd_comp : HasDerivAt (fun s ↦ X₂ (s - T₁)) (v₂ (t - T₁)) t := by
        simpa only [Function.comp_def, one_smul] using hd₂.scomp t hd_sub
      have hd : HasDerivAt X (v₂ (t - T₁)) t := hd_comp.congr_of_eventuallyEq hev
      have hXt : X t = X₂ (t - T₁) := by simp [X, not_le.mpr hgt]
      have hvt : v t = v₂ (t - T₁) := by simp [v, not_lt.mpr hgt.le]
      rw [hvt, hXt]
      exact ⟨hd, hmem₂⟩
  let M : NNReal := max M₁ M₂
  have hlip : LipschitzOnWith M X (Set.Icc 0 (T₁ + T₂)) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    wlog hle12 : t₁ ≤ t₂ generalizing t₁ t₂ ht₁ ht₂
    · rw [dist_comm, dist_comm t₁ t₂]
      exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge hle12)
    by_cases h2 : t₂ ≤ T₁
    · have h1 : t₁ ≤ T₁ := hle12.trans h2
      have hX1 : X t₁ = X₁ t₁ := by simp [X, h1]
      have hX2 : X t₂ = X₁ t₂ := by simp [X, h2]
      rw [hX1, hX2]
      calc dist (X₁ t₁) (X₁ t₂) ≤ M₁ * dist t₁ t₂ :=
            hlip₁.dist_le_mul t₁ ⟨ht₁.1, h1⟩ t₂ ⟨ht₂.1, h2⟩
        _ ≤ M * dist t₁ t₂ :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left M₁ M₂)) dist_nonneg
    · have hgt2 : T₁ < t₂ := lt_of_not_ge h2
      by_cases h1 : t₁ ≤ T₁
      · have hX1 : X t₁ = X₁ t₁ := by simp [X, h1]
        have hX2 : X t₂ = X₂ (t₂ - T₁) := by simp [X, h2]
        rw [hX1, hX2]
        have hmid : X₁ T₁ = X₂ (T₁ - T₁) := by simp [hX₁T, hX₂0]
        calc dist (X₁ t₁) (X₂ (t₂ - T₁))
            ≤ dist (X₁ t₁) (X₁ T₁) + dist (X₂ (T₁ - T₁)) (X₂ (t₂ - T₁)) := by
              rw [hmid]; exact dist_triangle _ _ _
          _ ≤ M₁ * dist t₁ T₁ + M₂ * dist (T₁ - T₁) (t₂ - T₁) :=
              add_le_add (hlip₁.dist_le_mul t₁ ⟨ht₁.1, h1⟩ T₁ ⟨hT₁, le_rfl⟩)
                (hlip₂.dist_le_mul (T₁ - T₁) ⟨by simp, by linarith⟩
                  (t₂ - T₁) ⟨by linarith, by linarith [ht₂.2]⟩)
          _ ≤ M * dist t₁ T₁ + M * dist T₁ t₂ := by
              rw [dist_sub_right]
              exact add_le_add
                (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
                (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)
          _ = M * dist t₁ t₂ := by
              rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
                abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr hgt2.le),
                abs_of_nonpos (sub_nonpos.mpr hle12)]
              ring
      · have hgt1 : T₁ < t₁ := lt_of_not_ge h1
        have hX1 : X t₁ = X₂ (t₁ - T₁) := by simp [X, h1]
        have hX2 : X t₂ = X₂ (t₂ - T₁) := by simp [X, h2]
        rw [hX1, hX2]
        calc dist (X₂ (t₁ - T₁)) (X₂ (t₂ - T₁))
            ≤ M₂ * dist (t₁ - T₁) (t₂ - T₁) :=
              hlip₂.dist_le_mul (t₁ - T₁) ⟨by linarith, by linarith [ht₁.2]⟩
                (t₂ - T₁) ⟨by linarith, by linarith [ht₂.2]⟩
          _ ≤ M * dist t₁ t₂ := by
              rw [dist_sub_right]
              exact mul_le_mul_of_nonneg_right
                (NNReal.coe_le_coe.mpr (le_max_right M₁ M₂)) dist_nonneg
  exact ⟨hT, hX0, hXT, hcont, S, v, hv, M, hlip⟩

/-- Triangle inequality `d_C(x, z) ≤ d_C(x, y) + d_C(y, z)` under `(L, δ)`-admissibility. -/
theorem geodesicDist_triangle
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    geodesicDist C x z ≤ geodesicDist C x y + geodesicDist C y z := by
  obtain ⟨_, hδ, _, _, hball⟩ := hC
  have hne₁ : {T : ℝ | ∃ X, IsControlTraj C x y T X}.Nonempty := by
    obtain ⟨T, X, _, hX⟩ := exists_isControlTraj_line hδ hball x y
    exact ⟨T, X, hX⟩
  have hne₂ : {T : ℝ | ∃ X, IsControlTraj C y z T X}.Nonempty := by
    obtain ⟨T, X, _, hX⟩ := exists_isControlTraj_line hδ hball y z
    exact ⟨T, X, hX⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨T₁, ⟨X₁, hX₁⟩, hT₁⟩ := exists_lt_of_csInf_lt hne₁ (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨T₂, ⟨X₂, hX₂⟩, hT₂⟩ := exists_lt_of_csInf_lt hne₂ (lt_add_of_pos_right _ (half_pos hε))
  have hle : geodesicDist C x z ≤ T₁ + T₂ :=
    geodesicDist_le_of_isControlTraj (isControlTraj_concat hX₁ hX₂)
  simp only [geodesicDist_def] at hle ⊢
  linarith

/-- Under a uniform velocity bound `C z ⊆ Metric.closedBall 0 M`, `dist x y ≤ M * d_C(x, y)`. -/
theorem dist_le_mul_geodesicDist_of_bounded
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ M : ℝ} (hC : IsAdmissibleControlField C L δ) (hM : 0 < M)
    (hbdd : ∀ z, (C z : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist x y ≤ M * geodesicDist C x y := by
  obtain ⟨_, hδ, _, _, hball⟩ := hC
  have hne : {T : ℝ | ∃ X, IsControlTraj C x y T X}.Nonempty := by
    obtain ⟨T, X, _, hX⟩ := exists_isControlTraj_line hδ hball x y
    exact ⟨T, X, hX⟩
  rw [geodesicDist_def, ← div_le_iff₀' hM]
  refine le_csInf hne ?_
  rintro T ⟨X, hT, hX0, hXT, hcont, S, v, hv, _⟩
  rw [div_le_iff₀' hM]
  have hmv := norm_image_sub_le_of_finset_breaks hT hcont fun t ht ↦ by
    obtain ⟨hdt, hvt⟩ := hv t ⟨Set.Ioo_subset_Icc_self ht.1, ht.2⟩
    refine ⟨hdt, ?_⟩
    have := hbdd (X t) hvt
    simpa [Metric.mem_closedBall] using this
  rw [hXT, hX0, ← dist_eq_norm, dist_comm, sub_zero] at hmv
  exact hmv

/-- Strict positivity `0 < d_C(x, y)` for distinct points `x ≠ y` under `(L, δ)`-admissibility. -/
theorem geodesicDist_pos_of_ne
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    0 < geodesicDist C x y := by
  obtain ⟨hL, hδ, _, hLip, hball⟩ := hC
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := (C x).isBounded.exists_pos_norm_le
  let B : ℝ := R₀ + L * ‖x‖ + 1
  have hB_pos : 0 < B := by positivity
  have hvel_bound : ∀ z q, q ∈ C z → ‖q‖ ≤ B + L * ‖z - x‖ := by
    intro z q hq
    have hdist : dist (C z) (C x) ≤ L * dist z x := hLip z x
    have hq_inf : Metric.infDist q (C x : Set _) ≤ dist (C z) (C x) := by
      rw [← ConvexBody.hausdorffDist_coe]
      exact Metric.infDist_le_hausdorffDist_of_mem hq (C z).hausdorffEDist_ne_top
    obtain ⟨w, hw, hw_dist⟩ := (C x).isCompact.exists_infDist_eq_dist (C x).nonempty q
    have hw_norm : ‖w‖ ≤ R₀ := hR₀ w hw
    have hqw : ‖q - w‖ ≤ L * ‖z - x‖ := by
      rw [← dist_eq_norm, ← hw_dist, ← dist_eq_norm]
      exact hq_inf.trans hdist
    calc ‖q‖ ≤ ‖w‖ + ‖q - w‖ := norm_le_insert' q w
      _ ≤ R₀ + L * ‖z - x‖ := add_le_add hw_norm hqw
      _ ≤ B + L * ‖z - x‖ := by dsimp only [B]; linarith [mul_nonneg hL.le (norm_nonneg x)]
  let T₀ : ℝ := min ((2 * L)⁻¹) (dist x y / (4 * B))
  have hT₀_pos : 0 < T₀ :=
    lt_min (inv_pos.mpr (mul_pos two_pos hL))
      (div_pos (dist_pos.mpr hxy) (mul_pos (by norm_num) hB_pos))
  have hne : {T : ℝ | ∃ X, IsControlTraj C x y T X}.Nonempty := by
    obtain ⟨T, X, _, hX⟩ := exists_isControlTraj_line hδ hball x y
    exact ⟨T, X, hX⟩
  rw [geodesicDist_def]
  refine lt_of_lt_of_le hT₀_pos (le_csInf hne ?_)
  rintro T ⟨X, hT, hX0, hXT, hcont, S, v, hv, _⟩
  by_contra hlt
  have hT_lt : T < T₀ := lt_of_not_ge hlt
  have hLT : L * T ≤ 1 / 2 := by
    have h1 : T ≤ (2 * L)⁻¹ := hT_lt.le.trans (min_le_left _ _)
    calc L * T ≤ L * (2 * L)⁻¹ := mul_le_mul_of_nonneg_left h1 hL.le
      _ = 1 / 2 := by field_simp [hL.ne']
  obtain ⟨sStar, hsStar_mem, hsStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) (hcont.sub continuousOn_const).norm
  let R : ℝ := ‖X sStar - x‖
  have hR_bound : ∀ s ∈ Set.Icc 0 T, ‖X s - x‖ ≤ R := fun s hs ↦ hsStar_max hs
  have hmv := norm_image_sub_le_of_finset_breaks hsStar_mem.1
    (hcont.mono (Set.Icc_subset_Icc_right hsStar_mem.2))
    (fun t ht ↦ by
      obtain ⟨hdt, hvt⟩ := hv t ⟨⟨ht.1.1.le, ht.1.2.le.trans hsStar_mem.2⟩, ht.2⟩
      refine ⟨hdt, ?_⟩
      calc ‖v t‖ ≤ B + L * ‖X t - x‖ := hvel_bound (X t) (v t) hvt
        _ ≤ B + L * R :=
            add_le_add_right (mul_le_mul_of_nonneg_left
              (hR_bound t ⟨ht.1.1.le, ht.1.2.le.trans hsStar_mem.2⟩) hL.le) B)
  rw [hX0, sub_zero] at hmv
  have hR_le : R ≤ 2 * B * T := by
    have h1 : R ≤ (B + L * R) * T :=
      hmv.trans (mul_le_mul_of_nonneg_left hsStar_mem.2 (by positivity))
    have h2 : (B + L * R) * T ≤ B * T + (1 / 2) * R := by
      calc (B + L * R) * T = B * T + (L * T) * R := by ring
        _ ≤ B * T + (1 / 2) * R :=
            add_le_add_right (mul_le_mul_of_nonneg_right hLT (norm_nonneg _)) _
    linarith
  have hdist_le : dist x y ≤ 2 * B * T := by
    rw [dist_comm, dist_eq_norm, ← hXT]
    exact (hR_bound T (Set.right_mem_Icc.mpr hT)).trans hR_le
  have hT_le2 : T ≤ dist x y / (4 * B) := hT_lt.le.trans (min_le_right _ _)
  have hcontra : dist x y ≤ dist x y / 2 := by
    calc dist x y ≤ 2 * B * T := hdist_le
      _ ≤ 2 * B * (dist x y / (4 * B)) :=
          mul_le_mul_of_nonneg_left hT_le2 (by positivity)
      _ = dist x y / 2 := by field_simp [hB_pos.ne']; ring
  linarith [dist_pos.mpr hxy]

/-- Symmetry `d_C(x, y) = d_C(y, x)` when the control field `C` is centrally symmetric. -/
theorem geodesicDist_comm
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hsym : IsCentrallySymmetricControl C)
    (x y : EuclideanSpace ℝ (Fin d)) :
    geodesicDist C x y = geodesicDist C y x := by
  have hrev : ∀ a b T (Y : ℝ → EuclideanSpace ℝ (Fin d)),
      IsControlTraj C a b T Y → ∃ Z, IsControlTraj C b a T Z := by
    rintro u w T Y ⟨hT, hY0, hYT, hcont, S, v, hv, M, hlip⟩
    classical
    let Z : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Y (T - t)
    refine ⟨Z, hT, by simp [Z, hYT], by simp [Z, hY0],
      hcont.comp (continuous_const.sub continuous_id).continuousOn (fun t ht ↦
        ⟨by linarith [ht.2], by linarith [ht.1]⟩),
      S.image (fun s ↦ T - s), fun t ↦ -v (T - t), ?_, M, ?_⟩
    · intro t ht
      have ht' : T - t ∈ Set.Icc 0 T \ (S : Set ℝ) := by
        refine ⟨⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩, fun hmem ↦ ht.2 ?_⟩
        simp only [Finset.coe_image, Set.mem_image]
        exact ⟨T - t, hmem, sub_sub_cancel T t⟩
      obtain ⟨hd, hmem⟩ := hv (T - t) ht'
      have hd_sub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
        (hasDerivAt_id t).const_sub T
      have hdZ : HasDerivAt Z (-v (T - t)) t := by
        simpa only [Z, Function.comp_def, neg_one_smul] using hd.scomp t hd_sub
      exact ⟨hdZ, hsym (Y (T - t)) (v (T - t)) hmem⟩
    · refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
      dsimp only [Z]
      calc dist (Y (T - t₁)) (Y (T - t₂))
          ≤ M * dist (T - t₁) (T - t₂) :=
            hlip.dist_le_mul (T - t₁) ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
              (T - t₂) ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
        _ = M * dist t₁ t₂ := by rw [dist_sub_left]
  suffices h : ∀ a b, geodesicDist C b a ≤ geodesicDist C a b from le_antisymm (h y x) (h x y)
  intro a b
  by_cases hne : {T : ℝ | ∃ X, IsControlTraj C a b T X}.Nonempty
  · rw [geodesicDist_def]
    refine le_csInf hne ?_
    rintro T ⟨X, hX⟩
    obtain ⟨Z, hZ⟩ := hrev a b T X hX
    exact geodesicDist_le_of_isControlTraj hZ
  · have hemp : {T : ℝ | ∃ X, IsControlTraj C a b T X} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hemp' : {T : ℝ | ∃ X, IsControlTraj C b a T X} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro T ⟨X, hX⟩
      obtain ⟨Z, hZ⟩ := hrev b a T X hX
      exact hne ⟨T, Z, hZ⟩
    rw [geodesicDist_def, geodesicDist_def, hemp, hemp', Real.sInf_empty]

end TrajectoryAndDistance

section SupportHamiltonianProps

variable {d : ℕ}

lemma bddAbove_inner_convexBody
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun q ↦ ⟪p, q⟫) '' (K : Set (EuclideanSpace ℝ (Fin d)))) :=
  (K.isCompact.image (continuous_const.inner continuous_id)).bddAbove

lemma exists_mem_supportHamiltonian_eq
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x p : EuclideanSpace ℝ (Fin d)) :
    ∃ q ∈ C x, ⟪p, q⟫ = supportHamiltonian C x p := by
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin d) ↦ ⟪p, q⟫) := by fun_prop
  obtain ⟨q, hq, hmax⟩ := (C x).isCompact.exists_isMaxOn (C x).nonempty hcont.continuousOn
  refine ⟨q, hq, le_antisymm (le_csSup (bddAbove_inner_convexBody (C x) p) ⟨q, hq, rfl⟩) ?_⟩
  have hne : (C x : Set (EuclideanSpace ℝ (Fin d))).Nonempty := (C x).nonempty
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hmax hw

/-- `H(x, 0) = 0`. -/
@[simp]
theorem supportHamiltonian_zero
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    supportHamiltonian C x 0 = 0 := by
  obtain ⟨q, _, hq⟩ := exists_mem_supportHamiltonian_eq C x 0
  simpa using hq.symm

/-- Nonnegativity `0 ≤ H(x, p)` whenever `0 ∈ C x`. -/
theorem supportHamiltonian_nonneg
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C x) (p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ supportHamiltonian C x p := by
  calc (0 : ℝ) = inner ℝ p 0 := (inner_zero_right p).symm
    _ ≤ supportHamiltonian C x p :=
      le_csSup (bddAbove_inner_convexBody (C x) p) ⟨0, h0, rfl⟩

/-- Positive homogeneity `H(x, r • p) = r * H(x, p)` for `0 ≤ r`. -/
theorem supportHamiltonian_smul_of_nonneg
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    supportHamiltonian C x (r • p) = r * supportHamiltonian C x p := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · rw [supportHamiltonian_def, supportHamiltonian_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ((C x).nonempty.image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      dsimp only
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_inner_convexBody (C x) p) ⟨q, hq, rfl⟩) hr
    · rw [← le_div_iff₀' hrpos]
      refine csSup_le ((C x).nonempty.image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      dsimp only
      rw [le_div_iff₀' hrpos, ← real_inner_smul_left]
      exact le_csSup (bddAbove_inner_convexBody (C x) (r • p)) ⟨q, hq, rfl⟩

/-- Subadditivity `H(x, p₁ + p₂) ≤ H(x, p₁) + H(x, p₂)`. -/
theorem supportHamiltonian_add_le
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) :
    supportHamiltonian C x (p₁ + p₂) ≤
      supportHamiltonian C x p₁ + supportHamiltonian C x p₂ := by
  rw [supportHamiltonian_def]
  refine csSup_le ((C x).nonempty.image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  dsimp only
  rw [inner_add_left]
  exact add_le_add (le_csSup (bddAbove_inner_convexBody (C x) p₁) ⟨q, hq, rfl⟩)
    (le_csSup (bddAbove_inner_convexBody (C x) p₂) ⟨q, hq, rfl⟩)

/-- Convexity of `p ↦ H(x, p)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_supportHamiltonian
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (supportHamiltonian C x) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb _ ↦ ?_⟩
  calc supportHamiltonian C x (a • p₁ + b • p₂)
      ≤ supportHamiltonian C x (a • p₁) + supportHamiltonian C x (b • p₂) :=
        supportHamiltonian_add_le C x _ _
    _ = a * supportHamiltonian C x p₁ + b * supportHamiltonian C x p₂ := by
        rw [supportHamiltonian_smul_of_nonneg C x p₁ ha,
          supportHamiltonian_smul_of_nonneg C x p₂ hb]

/-- Hausdorff Lipschitz continuity in `x`: `|H(x, p) - H(y, p)| ≤ dist (C x) (C y) * ‖p‖`. -/
theorem abs_supportHamiltonian_sub_le_hausdorff
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y p : EuclideanSpace ℝ (Fin d)) :
    |supportHamiltonian C x p - supportHamiltonian C y p| ≤ dist (C x) (C y) * ‖p‖ := by
  suffices h : ∀ u w, supportHamiltonian C u p - supportHamiltonian C w p ≤
      dist (C u) (C w) * ‖p‖ by
    rw [abs_sub_le_iff]
    exact ⟨h x y, by rw [dist_comm]; exact h y x⟩
  intro u w
  obtain ⟨qu, hqu, hqu_eq⟩ := exists_mem_supportHamiltonian_eq C u p
  obtain ⟨qw, hqw, hqw_dist⟩ := (C w).isCompact.exists_infDist_eq_dist (C w).nonempty qu
  have hqu_inf : dist qu qw ≤ dist (C u) (C w) := by
    rw [← hqw_dist, ← ConvexBody.hausdorffDist_coe]
    exact Metric.infDist_le_hausdorffDist_of_mem hqu (C u).hausdorffEDist_ne_top
  have hqw_le : ⟪p, qw⟫ ≤ supportHamiltonian C w p :=
    le_csSup (bddAbove_inner_convexBody (C w) p) ⟨qw, hqw, rfl⟩
  calc supportHamiltonian C u p - supportHamiltonian C w p
      ≤ ⟪p, qu⟫ - ⟪p, qw⟫ := by rw [← hqu_eq]; linarith
    _ = ⟪p, qu - qw⟫ := (inner_sub_right p qu qw).symm
    _ ≤ ‖p‖ * ‖qu - qw‖ := real_inner_le_norm p (qu - qw)
    _ = dist qu qw * ‖p‖ := by rw [← dist_eq_norm, mul_comm]
    _ ≤ dist (C u) (C w) * ‖p‖ := mul_le_mul_of_nonneg_right hqu_inf (norm_nonneg p)

/-- Sharp Lipschitz continuity `|H(x, p) - H(y, p)| ≤ L * dist x y * ‖p‖`. -/
theorem abs_supportHamiltonian_sub_le
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (x y p : EuclideanSpace ℝ (Fin d)) :
    |supportHamiltonian C x p - supportHamiltonian C y p| ≤ L * dist x y * ‖p‖ :=
  (abs_supportHamiltonian_sub_le_hausdorff C x y p).trans
    (mul_le_mul_of_nonneg_right (hC.2.2.2.1 x y) (norm_nonneg p))

/-- Paper's Lipschitz bound `|H(x, p) - H(y, p)| ≤ L * dist x y * (1 + ‖p‖)` (Section 2, (iii)). -/
theorem abs_supportHamiltonian_sub_le_one_add
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (x y p : EuclideanSpace ℝ (Fin d)) :
    |supportHamiltonian C x p - supportHamiltonian C y p| ≤ L * dist x y * (1 + ‖p‖) :=
  (abs_supportHamiltonian_sub_le hC x y p).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg hC.1.le dist_nonneg))

end SupportHamiltonianProps

section ViscosityVerification

variable {d : ℕ}

/-- Convex shrinkage lemma: if `Metric.closedBall 0 δ ⊆ K` (`0 < δ`), `q ∈ L`, and
`dist K L ≤ r` (`0 ≤ r`), then `(δ / (δ + r)) • q ∈ K`. -/
lemma smul_mem_of_closedBall_subset_of_dist_le
    {K L : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ ⊆ (K : Set _))
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ L) (hdist : dist K L ≤ r) :
    (δ / (δ + r)) • q ∈ K := by
  have hmem_closure : (δ / (δ + r)) • q ∈ closure (K : Set _) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let η : ℝ := min 1 (ε * (δ + r) / (‖q‖ + 1))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (mul_pos hε (by linarith)) (by positivity))
    have hq_inf : Metric.infDist q (K : Set _) ≤ dist K L := by
      rw [← ConvexBody.hausdorffDist_coe, Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hq L.hausdorffEDist_ne_top
    obtain ⟨k, hk, hk_dist⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty q
    have hqk_le : ‖q - k‖ < r + η := by
      rw [← dist_eq_norm, ← hk_dist]
      exact (hq_inf.trans hdist).trans_lt (lt_add_of_pos_right r hη_pos)
    have hrη_pos : 0 < r + η := by linarith
    let z : EuclideanSpace ℝ (Fin d) := (δ / (r + η)) • (q - k)
    have hz_mem : z ∈ K := by
      refine hball ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hδ.le hrη_pos.le)]
      calc (δ / (r + η)) * ‖q - k‖ ≤ (δ / (r + η)) * (r + η) :=
            mul_le_mul_of_nonneg_left hqk_le.le (div_nonneg hδ.le hrη_pos.le)
        _ = δ := div_mul_cancel₀ _ hrη_pos.ne'
    let a : ℝ := δ / (δ + r + η)
    let b : ℝ := (r + η) / (δ + r + η)
    have ha_nonneg : 0 ≤ a := div_nonneg hδ.le (by linarith)
    have hb_nonneg : 0 ≤ b := div_nonneg hrη_pos.le (by linarith)
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [show δ + r + η ≠ 0 by linarith]
      ring
    let y : EuclideanSpace ℝ (Fin d) := a • k + b • z
    have hy_mem : y ∈ K := K.convex hk hz_mem ha_nonneg hb_nonneg hab
    have hy_eq : y = (δ / (δ + r + η)) • q := by
      dsimp only [y, a, b, z]
      rw [smul_smul]
      have hcoeff_prod : (r + η) / (δ + r + η) * (δ / (r + η)) = δ / (δ + r + η) := by
        field_simp [hrη_pos.ne', show δ + r + η ≠ 0 by linarith]
      rw [hcoeff_prod, smul_sub, add_sub_cancel]
    refine ⟨y, hy_mem, ?_⟩
    rw [hy_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hpos1 : 0 < δ + r := by linarith
    have hpos2 : 0 < δ + r + η := by linarith
    have hsub : δ / (δ + r) - δ / (δ + r + η) = δ * η / ((δ + r) * (δ + r + η)) := by
      field_simp [hpos1.ne', hpos2.ne']
      ring
    rw [hsub, abs_of_pos (div_pos (mul_pos hδ hη_pos) (mul_pos hpos1 hpos2))]
    have hη_le : η ≤ ε * (δ + r) / (‖q‖ + 1) := min_le_right _ _
    have hdiv : δ / (δ + r + η) ≤ 1 := (div_le_one hpos2).mpr (by linarith)
    have hprod_le : (δ / (δ + r + η)) * (η / (δ + r)) ≤ η / (δ + r) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiv (div_nonneg hη_pos.le hpos1.le)
    have hfac : δ * η / ((δ + r) * (δ + r + η)) = (δ / (δ + r + η)) * (η / (δ + r)) := by
      field_simp [hpos1.ne', hpos2.ne']
    calc δ * η / ((δ + r) * (δ + r + η)) * ‖q‖
        = ((δ / (δ + r + η)) * (η / (δ + r))) * ‖q‖ := by rw [hfac]
      _ ≤ (η / (δ + r)) * ‖q‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg q)
      _ ≤ (ε * (δ + r) / (‖q‖ + 1)) / (δ + r) * ‖q‖ := by gcongr
      _ = ε * (‖q‖ / (‖q‖ + 1)) := by field_simp [hpos1.ne']
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
      _ = ε := mul_one ε
  rwa [K.isClosed.closure_eq] at hmem_closure

/-- `x ↦ geodesicDist C y x` is `δ⁻¹`-Lipschitz under `(L, δ)`-admissibility. -/
theorem lipschitzWith_geodesicDist_right
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (y : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr (hC.2.1).le⟩ (geodesicDist C y) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  change |geodesicDist C y x₁ - geodesicDist C y x₂| ≤ δ⁻¹ * dist x₁ x₂
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have htri := geodesicDist_triangle hC y x₂ x₁
    have hup := geodesicDist_le_inv_mul_dist hC x₂ x₁
    rw [dist_comm x₂ x₁] at hup
    linarith
  · have htri := geodesicDist_triangle hC y x₁ x₂
    have hup := geodesicDist_le_inv_mul_dist hC x₁ x₂
    linarith

/-- Crandall–Lions viscosity subsolution property of `x ↦ -ω + d_C(y, x)` for `H(x, Du) = 1` on
all of `EuclideanSpace ℝ (Fin d)`. -/
theorem isHJViscositySubsolOn_geodesicDist
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (y : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    IsHJViscositySubsolOn (supportHamiltonian C) Set.univ
      (fun x ↦ -ω + geodesicDist C y x) := by
  rcases hC with ⟨hL, hδ, h0C, hLip, hball⟩
  have hC' : IsAdmissibleControlField C L δ := ⟨hL, hδ, h0C, hLip, hball⟩
  refine ⟨(continuous_const.add
    (lipschitzWith_geodesicDist_right hC' y).continuous).continuousOn, ?_⟩
  intro x₀ _ φ hφ hmax
  rw [supportHamiltonian_def]
  refine csSup_le ((C x₀).nonempty.image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  have hgrad : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x₀)) x₀ :=
    hφ.hasFDerivAt.congr_fderiv (by simp [gradient])
  have hline : HasDerivAt (fun t : ℝ ↦ φ (x₀ - t • q)) (-⟪gradient φ x₀, q⟫) 0 := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ x₀ - t • q) (-q) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_sub x₀
    have hgrad0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x₀))
        (x₀ - (0 : ℝ) • q) := by
      simpa using hgrad
    have hcomp := hgrad0.comp_hasDerivAt (0 : ℝ) hcurve
    rw [Function.comp_def, map_neg, InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ x₀ - φ (x₀ - t • q)))
      (𝓝[>] 0) (𝓝 ⟪gradient φ x₀, q⟫) := by
    have h1 := hline.tendsto_slope_zero_right
    simpa only [neg_neg] using h1.neg.congr fun t ↦ by
      simp only [zero_add, zero_smul, sub_zero, smul_eq_mul]
      ring
  have hbound_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (φ x₀ - φ (x₀ - t • q)) ≤ 1 + (L * ‖q‖ / δ) * t := by
    filter_upwards [eventually_nhdsWithin_of_forall fun _ (ht : 0 < _) ↦ ht,
      (by
        have hcont_curve : Continuous (fun t : ℝ ↦ x₀ - t • q) :=
          continuous_const.sub (continuous_id.smul continuous_const)
        have ht0 : Tendsto (fun t : ℝ ↦ x₀ - t • q) (𝓝[>] 0) (𝓝 x₀) := by
          simpa using (hcont_curve.tendsto 0).mono_left nhdsWithin_le_nhds
        exact ht0.eventually hmax)] with t ht hmax_t
    have hφ_le : φ x₀ - φ (x₀ - t • q) ≤ geodesicDist C y x₀ - geodesicDist C y (x₀ - t • q) := by
      linarith
    let r : ℝ := L * t * ‖q‖
    have hr_nonneg : 0 ≤ r := by positivity
    let c : ℝ := δ / (δ + r)
    have hc_pos : 0 < c := div_pos hδ (by linarith)
    let T : ℝ := t * ((δ + r) / δ)
    have hT_nonneg : 0 ≤ T := mul_nonneg ht.le (div_nonneg (by linarith) hδ.le)
    let X : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (x₀ - t • q) + (s * c) • q
    have hX0 : X 0 = x₀ - t • q := by simp [X]
    have hXT : X T = x₀ := by
      dsimp only [X, T, c]
      have hmul : (t * ((δ + r) / δ)) * (δ / (δ + r)) = t := by
        field_simp [hδ.ne', show δ + r ≠ 0 by linarith]
      rw [hmul, sub_add_cancel]
    have hX_mem : ∀ s ∈ Set.Icc 0 T, c • q ∈ C (X s) := by
      intro s hs
      have hdist_X : dist (X s) x₀ ≤ t * ‖q‖ := by
        rw [dist_eq_norm]
        dsimp only [X]
        have hsc_nonneg : 0 ≤ s * c := mul_nonneg hs.1 hc_pos.le
        have hsc_le : s * c ≤ t := by
          calc s * c ≤ T * c := mul_le_mul_of_nonneg_right hs.2 hc_pos.le
            _ = t := by
                dsimp only [T, c]
                field_simp [hδ.ne', show δ + r ≠ 0 by linarith]
        rw [show (x₀ - t • q) + (s * c) • q - x₀ = (s * c - t) • q by module,
          norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q)
      have hdist_C : dist (C (X s)) (C x₀) ≤ r := by
        calc dist (C (X s)) (C x₀) ≤ L * dist (X s) x₀ := hLip (X s) x₀
          _ ≤ L * (t * ‖q‖) := mul_le_mul_of_nonneg_left hdist_X hL.le
          _ = r := by dsimp only [r]; ring
      exact smul_mem_of_closedBall_subset_of_dist_le hδ hr_nonneg (hball (X s)) hq hdist_C
    have hderiv : ∀ s : ℝ, HasDerivAt X (c • q) s := fun s ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (τ * c) • q) ((1 * c) • q) s :=
        ((hasDerivAt_id s).mul_const c).smul_const q
      rw [one_mul] at h1
      simpa only [X] using h1.const_add (x₀ - t • q)
    have hlip : LipschitzWith ‖c • q‖₊ X := by
      refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
      dsimp only [X]
      rw [dist_add_left, dist_eq_norm, ← sub_smul, ← sub_mul, norm_smul, Real.norm_eq_abs,
        abs_mul, coe_nnNorm, norm_smul, Real.norm_eq_abs, Real.dist_eq]
      ring_nf
      exact le_rfl
    have htraj : IsControlTraj C (x₀ - t • q) x₀ T X :=
      ⟨hT_nonneg, hX0, hXT, hlip.continuous.continuousOn, ∅, fun _ ↦ c • q,
        fun s hs ↦ ⟨hderiv s, hX_mem s hs.1⟩, ⟨‖c • q‖₊, hlip.lipschitzOnWith⟩⟩
    have hstep : geodesicDist C (x₀ - t • q) x₀ ≤ T := geodesicDist_le_of_isControlTraj htraj
    have htri := geodesicDist_triangle hC' y (x₀ - t • q) x₀
    have hdiff_le : geodesicDist C y x₀ - geodesicDist C y (x₀ - t • q) ≤ T := by linarith
    have hT_eq : T = t * (1 + (L * ‖q‖ / δ) * t) := by
      dsimp only [T, r]
      field_simp [hδ.ne']
    calc t⁻¹ * (φ x₀ - φ (x₀ - t • q))
        ≤ t⁻¹ * T := mul_le_mul_of_nonneg_left (hφ_le.trans hdiff_le) (inv_nonneg.mpr ht.le)
      _ = 1 + (L * ‖q‖ / δ) * t := by
          rw [hT_eq]
          field_simp [ht.ne']
  have hlim_rhs : Tendsto (fun t : ℝ ↦ 1 + (L * ‖q‖ / δ) * t) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ 1 + (L * ‖q‖ / δ) * t) := by fun_prop
    have h0 := hc.tendsto 0
    rw [mul_zero, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hslope hlim_rhs hbound_ev

/-- Crandall–Lions viscosity supersolution property of `x ↦ -ω + d_C(y, x)` for `H(x, Du) = 1`
on `{x | x ≠ y}`. -/
theorem isHJViscositySupersolOn_geodesicDist
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (y : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    IsHJViscositySupersolOn (supportHamiltonian C) {x | x ≠ y}
      (fun x ↦ -ω + geodesicDist C y x) := by
  rcases hC with ⟨hL, hδ, h0C, hLip, hball⟩
  have hC' : IsAdmissibleControlField C L δ := ⟨hL, hδ, h0C, hLip, hball⟩
  refine ⟨(continuous_const.add
    (lipschitzWith_geodesicDist_right hC' y).continuous).continuousOn, ?_⟩
  intro x₀ hx₀ φ hφ hmin
  have hd_pos : 0 < geodesicDist C y x₀ := geodesicDist_pos_of_ne hC' (Ne.symm hx₀)
  let p : EuclideanSpace ℝ (Fin d) := gradient φ x₀
  have hgrad : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ p) x₀ :=
    hφ.hasFDerivAt.congr_fderiv (by simp [p, gradient])
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨η, hη_pos, hmin_ball⟩ := hmin
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := (C x₀).isBounded.exists_pos_norm_le
  let B : ℝ := R₀ + L * ‖x₀‖ + 1
  have hB_pos : 0 < B := by positivity
  have hvel_bound : ∀ w q, q ∈ C w → ‖q‖ ≤ B + L * ‖w - x₀‖ := by
    intro w q hq
    have hdist : dist (C w) (C x₀) ≤ L * dist w x₀ := hLip w x₀
    have hq_inf : Metric.infDist q (C x₀ : Set _) ≤ dist (C w) (C x₀) := by
      rw [← ConvexBody.hausdorffDist_coe]
      exact Metric.infDist_le_hausdorffDist_of_mem hq (C w).hausdorffEDist_ne_top
    obtain ⟨u₀, hu₀, hu₀_dist⟩ := (C x₀).isCompact.exists_infDist_eq_dist (C x₀).nonempty q
    have hqu₀ : ‖q - u₀‖ ≤ L * ‖w - x₀‖ := by
      rw [← dist_eq_norm, ← hu₀_dist, ← dist_eq_norm]
      exact hq_inf.trans hdist
    calc ‖q‖ ≤ ‖u₀‖ + ‖q - u₀‖ := norm_le_insert' q u₀
      _ ≤ R₀ + L * ‖w - x₀‖ := add_le_add (hR₀ u₀ hu₀) hqu₀
      _ ≤ B + L * ‖w - x₀‖ := by dsimp only [B]; linarith [mul_nonneg hL.le (norm_nonneg x₀)]
  have hH_nn : 0 ≤ supportHamiltonian C x₀ p := supportHamiltonian_nonneg (h0C x₀) p
  have happrox : ∀ ε > 0, 1 ≤ supportHamiltonian C x₀ p + ε := by
    intro ε hε
    let ε₁ : ℝ := ε / (2 * (2 * B + 1))
    have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
    obtain ⟨θ, hθ_pos, hθ_ball⟩ := Metric.mem_nhds_iff.mp (hgrad.isLittleO.def hε₁_pos)
    let h₁ : ℝ := min (geodesicDist C y x₀ / 2) ((2 * L)⁻¹)
    let h₂ : ℝ := min (η / (4 * B)) (θ / (4 * B))
    let h₃ : ℝ := ε * δ / (4 * (2 * L * B * supportHamiltonian C x₀ p + 1))
    let h : ℝ := min h₁ (min h₂ h₃)
    have hh_pos : 0 < h :=
      lt_min (lt_min (half_pos hd_pos) (inv_pos.mpr (mul_pos two_pos hL)))
        (lt_min (lt_min (div_pos hη_pos (by positivity)) (div_pos hθ_pos (by positivity)))
          (div_pos (mul_pos hε hδ) (by positivity)))
    have hh_lt_d : h < geodesicDist C y x₀ := by
      have : h ≤ geodesicDist C y x₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hLh : 2 * L * h ≤ 1 := by
      have h1 : h ≤ (2 * L)⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
      calc 2 * L * h ≤ 2 * L * (2 * L)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero hL.ne')
    have hne : {T : ℝ | ∃ X, IsControlTraj C y x₀ T X}.Nonempty := by
      obtain ⟨T, X, _, hX⟩ := exists_isControlTraj_line hδ hball y x₀
      exact ⟨T, X, hX⟩
    obtain ⟨T, ⟨X, hT, hX0, hXT, hcont, S, v, hv, M, hlip⟩, hT_opt⟩ :=
      exists_lt_of_csInf_lt hne
        (lt_add_of_pos_right _
          (mul_pos (half_pos (lt_min zero_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 4)))) hh_pos))
    have hT_ge : geodesicDist C y x₀ ≤ T :=
      geodesicDist_le_of_isControlTraj ⟨hT, hX0, hXT, hcont, S, v, hv, M, hlip⟩
    have hh_le_T : h ≤ T := hh_lt_d.le.trans hT_ge
    let z : EuclideanSpace ℝ (Fin d) := X (T - h)
    have htraj_z : IsControlTraj C y z (T - h) X :=
      ⟨by linarith, hX0, rfl, hcont.mono (Set.Icc_subset_Icc_right (by linarith)), S, v,
        fun t ht ↦ hv t ⟨⟨ht.1.1, by linarith [ht.1.2]⟩, ht.2⟩,
        M, hlip.mono (Set.Icc_subset_Icc_right (by linarith))⟩
    have hdz_le : geodesicDist C y z ≤ T - h := geodesicDist_le_of_isControlTraj htraj_z
    have hseg_bound : ∀ s ∈ Set.Icc (T - h) T, dist (X s) x₀ ≤ 2 * B * h := by
      intro s hs
      obtain ⟨sStar, hsStar_mem, hsStar_max⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : T - h ≤ T))
          ((hcont.mono (Set.Icc_subset_Icc_left (by linarith))).sub continuousOn_const).norm
      let R : ℝ := ‖X sStar - x₀‖
      have hR_b : ∀ r ∈ Set.Icc (T - h) T, ‖X r - x₀‖ ≤ R := fun r hr ↦ hsStar_max hr
      have hmv := norm_image_sub_le_of_finset_breaks hsStar_mem.2
        (hcont.mono (Set.Icc_subset_Icc (by linarith [hsStar_mem.1]) le_rfl))
        (fun t ht ↦ by
          obtain ⟨hdt, hvt⟩ := hv t ⟨⟨by linarith [hsStar_mem.1, ht.1.1], ht.1.2.le⟩, ht.2⟩
          refine ⟨hdt, ?_⟩
          calc ‖v t‖ ≤ B + L * ‖X t - x₀‖ := hvel_bound (X t) (v t) hvt
            _ ≤ B + L * R :=
                add_le_add_right (mul_le_mul_of_nonneg_left
                  (hR_b t ⟨by linarith [hsStar_mem.1, ht.1.1], ht.1.2.le⟩) hL.le) B)
      rw [hXT, norm_sub_rev] at hmv
      have hR_le : R ≤ 2 * B * h := by
        have hTs : T - sStar ≤ h := by linarith [hsStar_mem.1]
        have h1 : R ≤ (B + L * R) * h := hmv.trans (mul_le_mul_of_nonneg_left hTs (by positivity))
        have h2 : L * R * h ≤ (1 / 2) * R := by
          calc L * R * h = (2 * L * h) * (R / 2) := by ring
            _ ≤ 1 * (R / 2) := mul_le_mul_of_nonneg_right hLh (by positivity)
            _ = (1 / 2) * R := by ring
        linarith
      rw [dist_eq_norm]
      exact (hR_b s hs).trans hR_le
    have hz_dist : dist z x₀ ≤ 2 * B * h := hseg_bound (T - h) ⟨le_rfl, by linarith⟩
    have hz_eta : dist z x₀ < η := by
      have hh_eta : h ≤ η / (4 * B) :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      calc dist z x₀ ≤ 2 * B * h := hz_dist
        _ ≤ 2 * B * (η / (4 * B)) := mul_le_mul_of_nonneg_left hh_eta (by positivity)
        _ = η / 2 := by field_simp [hB_pos.ne']; norm_num
        _ < η := half_lt_self hη_pos
    have hz_theta : z ∈ Metric.ball x₀ θ := by
      rw [Metric.mem_ball]
      have hh_theta : h ≤ θ / (4 * B) :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      calc dist z x₀ ≤ 2 * B * h := hz_dist
        _ ≤ 2 * B * (θ / (4 * B)) := mul_le_mul_of_nonneg_left hh_theta (by positivity)
        _ = θ / 2 := by field_simp [hB_pos.ne']; norm_num
        _ < θ := half_lt_self hθ_pos
    have hmin_z := hmin_ball hz_eta
    dsimp only at hmin_z
    rw [← geodesicDist_def] at hT_opt
    have hφ_ge : h - (min 1 (ε / 4) / 2) * h ≤ φ x₀ - φ z := by linarith
    have hrem : ‖φ z - φ x₀ - InnerProductSpace.toDual ℝ _ p (z - x₀)‖ ≤ ε₁ * ‖z - x₀‖ :=
      hθ_ball hz_theta
    rw [Real.norm_eq_abs, abs_sub_le_iff] at hrem
    let r_loc : ℝ := 2 * L * B * h
    have hr_loc_nn : 0 ≤ r_loc := by positivity
    let K_vel : ℝ := ((δ + r_loc) / δ) * supportHamiltonian C x₀ p
    let M₀ : ℝ := ‖p‖ * (B + L * (2 * B * h)) + 1
    let g : ℝ → ℝ := fun s ↦ M₀ * s + ⟪p, X s⟫
    have hg_cont : ContinuousOn g (Set.Icc (T - h) T) :=
      (continuous_const.mul continuous_id).continuousOn.add
        (continuousOn_const.inner (hcont.mono (Set.Icc_subset_Icc_left (by linarith))))
    have hmv_g := norm_image_sub_le_of_finset_breaks (f' := fun s ↦ M₀ + ⟪p, v s⟫)
      (B := M₀ + K_vel) (by linarith : T - h ≤ T) hg_cont
      (fun s hs ↦ by
        obtain ⟨hds, hmems⟩ := hv s ⟨⟨by linarith [hs.1.1], hs.1.2.le⟩, hs.2⟩
        have hdg : HasDerivAt g (M₀ + ⟪p, v s⟫) s := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ M₀ * τ) M₀ s := by
            simpa using (hasDerivAt_id s).const_mul M₀
          have h2 : HasDerivAt (fun τ : ℝ ↦ ⟪p, X τ⟫) ⟪p, v s⟫ s := by
            have hd_in := (InnerProductSpace.toDual ℝ _ p).hasFDerivAt.comp_hasDerivAt s hds
            simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hd_in
          exact h1.add h2
        have hv_norm : ‖v s‖ ≤ B + L * (2 * B * h) := by
          have h1 := hvel_bound (X s) (v s) hmems
          have h2 : ‖X s - x₀‖ ≤ 2 * B * h := by
            rw [← dist_eq_norm]
            exact hseg_bound s (Set.Ioo_subset_Icc_self hs.1)
          linarith [mul_le_mul_of_nonneg_left h2 hL.le]
        have hinner_low : 0 ≤ M₀ + ⟪p, v s⟫ := by
          have habs : |⟪p, v s⟫| ≤ ‖p‖ * (B + L * (2 * B * h)) :=
            (abs_real_inner_le_norm p (v s)).trans
              (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg p))
          have hneg := (abs_le.mp habs).1
          dsimp only [M₀]
          linarith
        have hdist_Cs : dist (C x₀) (C (X s)) ≤ r_loc := by
          calc dist (C x₀) (C (X s)) = dist (C (X s)) (C x₀) := dist_comm _ _
            _ ≤ L * dist (X s) x₀ := hLip (X s) x₀
            _ ≤ L * (2 * B * h) :=
                mul_le_mul_of_nonneg_left (hseg_bound s (Set.Ioo_subset_Icc_self hs.1)) hL.le
            _ = r_loc := by dsimp only [r_loc]; ring
        have hshrink : (δ / (δ + r_loc)) • v s ∈ C x₀ :=
          smul_mem_of_closedBall_subset_of_dist_le hδ hr_loc_nn (hball x₀) hmems hdist_Cs
        have hinner_up : ⟪p, v s⟫ ≤ K_vel := by
          have hsup : ⟪p, (δ / (δ + r_loc)) • v s⟫ ≤ supportHamiltonian C x₀ p :=
            le_csSup (bddAbove_inner_convexBody (C x₀) p) ⟨_, hshrink, rfl⟩
          rw [real_inner_smul_right] at hsup
          have hpos_den : 0 < δ + r_loc := by linarith
          calc ⟪p, v s⟫ = ((δ + r_loc) / δ) * ((δ / (δ + r_loc)) * ⟪p, v s⟫) := by
                field_simp [hδ.ne', hpos_den.ne']
            _ ≤ ((δ + r_loc) / δ) * supportHamiltonian C x₀ p :=
                mul_le_mul_of_nonneg_left hsup (by positivity)
        refine ⟨hdg, ?_⟩
        rw [Real.norm_of_nonneg hinner_low]
        linarith)
    have hinner_zx : ⟪p, x₀ - z⟫ ≤ K_vel * h := by
      have h1 : g T - g (T - h) ≤ (M₀ + K_vel) * h := by
        have hnorm := (le_abs_self (g T - g (T - h))).trans hmv_g
        have hsubT : T - (T - h) = h := by ring
        rwa [hsubT] at hnorm
      dsimp only [g] at h1
      rw [hXT] at h1
      rw [inner_sub_right]
      linarith
    have hφ_up : φ x₀ - φ z ≤ K_vel * h + ε₁ * dist z x₀ := by
      have h1 : φ z - φ x₀ - InnerProductSpace.toDual ℝ _ p (z - x₀) ≥ -(ε₁ * ‖z - x₀‖) := by
        linarith [hrem.2]
      rw [InnerProductSpace.toDual_apply_apply, inner_sub_right, ← dist_eq_norm] at h1
      rw [inner_sub_right] at hinner_zx
      linarith
    have hK_corr : (r_loc / δ) * supportHamiltonian C x₀ p ≤ ε / 4 := by
      have hh_e : h ≤ h₃ := (min_le_right _ _).trans (min_le_right _ _)
      have hden_pos : 0 < 2 * L * B * supportHamiltonian C x₀ p + 1 := by positivity
      calc (r_loc / δ) * supportHamiltonian C x₀ p
          = h * ((2 * L * B * supportHamiltonian C x₀ p) / δ) := by dsimp only [r_loc]; ring
        _ ≤ h₃ * ((2 * L * B * supportHamiltonian C x₀ p) / δ) :=
            mul_le_mul_of_nonneg_right hh_e (by positivity)
        _ = (ε / 4) * ((2 * L * B * supportHamiltonian C x₀ p) /
              (2 * L * B * supportHamiltonian C x₀ p + 1)) := by
            dsimp only [h₃]
            field_simp [hδ.ne', hden_pos.ne']
        _ ≤ (ε / 4) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr (by linarith)) (by positivity)
        _ = ε / 4 := mul_one _
    have hK_split :
        K_vel = supportHamiltonian C x₀ p + (r_loc / δ) * supportHamiltonian C x₀ p := by
      dsimp only [K_vel]
      field_simp [hδ.ne']
    have heps_term : ε₁ * dist z x₀ ≤ (ε / 2) * h := by
      have hdiv_le : (2 * B) / (2 * B + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc ε₁ * dist z x₀ ≤ ε₁ * (2 * B * h) := mul_le_mul_of_nonneg_left hz_dist hε₁_pos.le
        _ = (ε / 2) * h * ((2 * B) / (2 * B + 1)) := by
            dsimp only [ε₁]
            field_simp [show (2 : ℝ) * B + 1 ≠ 0 by positivity]
        _ ≤ (ε / 2) * h * 1 := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (ε / 2) * h := mul_one _
    have hmin_le : min 1 (ε / 4) / 2 ≤ ε / 4 := by
      calc min 1 (ε / 4) / 2 ≤ (ε / 4) / 2 :=
            div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
        _ ≤ ε / 4 := by linarith
    have hprod : 1 * h ≤ (supportHamiltonian C x₀ p + ε) * h := by
      have h1 : h - (min 1 (ε / 4) / 2) * h ≤
          (supportHamiltonian C x₀ p + (r_loc / δ) * supportHamiltonian C x₀ p) * h +
            (ε / 2) * h := by
        rw [← hK_split]
        linarith
      nlinarith
    exact le_of_mul_le_mul_right hprod hh_pos
  refine le_of_forall_pos_le_add fun ε hε ↦ happrox ε hε

private lemma nonincreasing_of_finset_breaks {f f' : ℝ → ℝ} {S : Finset ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt f (f' t) t ∧ f' t ≤ 0) :
    f b ≤ f a := by
  classical
  have hstrong : ∀ (n : ℕ) (a b : ℝ), a ≤ b →
      (S.filter fun t ↦ t ∈ Set.Ioo a b).card = n →
      ContinuousOn f (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt f (f' t) t ∧ f' t ≤ 0) →
      f b ≤ f a := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hab hcard hcont hderiv
      by_cases hn0 : n = 0
      · subst hn0
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hemp : S.filter (fun t ↦ t ∈ Set.Ioo a b) = ∅ := Finset.card_eq_zero.mp hcard
          have hno : ∀ t ∈ Set.Ioo a b, t ∉ (S : Set ℝ) := by
            intro t ht htS
            have : t ∈ S.filter (fun s ↦ s ∈ Set.Ioo a b) := Finset.mem_filter.mpr ⟨htS, ht⟩
            rw [hemp] at this
            exact Finset.notMem_empty t this
          have hant : AntitoneOn f (Set.Ioo a b) :=
            antitoneOn_of_deriv_nonpos (convex_Ioo a b) (hcont.mono Set.Ioo_subset_Icc_self)
              (fun t ht ↦
                (hderiv t ⟨interior_subset ht, hno t (interior_subset ht)⟩).1.differentiableAt
                  |>.differentiableWithinAt)
              (fun t ht ↦ by
                rw [(hderiv t ⟨interior_subset ht, hno t (interior_subset ht)⟩).1.deriv]
                exact (hderiv t ⟨interior_subset ht, hno t (interior_subset ht)⟩).2)
          have hstep : ∀ x ∈ Set.Ioo a b, f b ≤ f x := fun x hx ↦ by
            have hb_nhds : Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
              (hcont b (Set.right_mem_Icc.mpr hab)).mono_left
                ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hlt)).trans
                  (nhdsWithin_mono b Set.Ioo_subset_Icc_self))
            refine le_of_tendsto hb_nhds ?_
            filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
            exact hant hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1.le
          have ha_nhds : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
            (hcont a (Set.left_mem_Icc.mpr hab)).mono_left
              ((nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hlt)).trans
                (nhdsWithin_mono a Set.Ioo_subset_Icc_self))
          refine ge_of_tendsto ha_nhds ?_
          filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
          exact hstep x hx
      · have hne : (S.filter fun t ↦ t ∈ Set.Ioo a b).Nonempty := by
          rw [← hcard] at hn0
          exact Finset.card_pos.mp (Nat.pos_of_ne_zero hn0)
        obtain ⟨s₀, hs₀⟩ := hne
        rw [Finset.mem_filter] at hs₀
        have hsub₁ : S.filter (fun t ↦ t ∈ Set.Ioo a s₀) ⊂ S.filter (fun t ↦ t ∈ Set.Ioo a b) := by
          refine ⟨fun t ht ↦ ?_, fun hsub ↦ ?_⟩
          · rw [Finset.mem_filter] at ht ⊢
            exact ⟨ht.1, ht.2.1, ht.2.2.trans hs₀.2.2⟩
          · have := hsub (Finset.mem_filter.mpr hs₀)
            rw [Finset.mem_filter] at this
            exact lt_irrefl s₀ this.2.2
        have hsub₂ : S.filter (fun t ↦ t ∈ Set.Ioo s₀ b) ⊂ S.filter (fun t ↦ t ∈ Set.Ioo a b) := by
          refine ⟨fun t ht ↦ ?_, fun hsub ↦ ?_⟩
          · rw [Finset.mem_filter] at ht ⊢
            exact ⟨ht.1, hs₀.2.1.trans ht.2.1, ht.2.2⟩
          · have := hsub (Finset.mem_filter.mpr hs₀)
            rw [Finset.mem_filter] at this
            exact lt_irrefl s₀ this.2.1
        have h1 := ih _ (by rw [← hcard]; exact Finset.card_lt_card hsub₁)
          a s₀ hs₀.2.1.le rfl (hcont.mono (Set.Icc_subset_Icc_right hs₀.2.2.le))
          fun t ht ↦ hderiv t ⟨⟨ht.1.1, ht.1.2.trans hs₀.2.2⟩, ht.2⟩
        have h2 := ih _ (by rw [← hcard]; exact Finset.card_lt_card hsub₂)
          s₀ b hs₀.2.2.le rfl (hcont.mono (Set.Icc_subset_Icc_left hs₀.2.1.le))
          fun t ht ↦ hderiv t ⟨⟨hs₀.2.1.trans ht.1.1, ht.1.2⟩, ht.2⟩
        exact h2.trans h1
  exact hstrong _ a b hab rfl hcont hderiv

/-- Coercivity (`d_C(y, x) → +∞` as `‖x‖ → ∞`) under `(L, δ)`-admissibility via Gronwall's
exponential bound along admissible trajectories. -/
theorem geodesicDist_tendsto_cocompact_atTop
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x ↦ geodesicDist C y x)
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  obtain ⟨hL, hδ, _, hLip, hball⟩ := hC
  obtain ⟨R₀, hR₀_pos, hCy_bdd⟩ :=
    (C y).isCompact.isBounded.exists_pos_norm_le
  have hgronwall : ∀ x : EuclideanSpace ℝ (Fin d),
      (R₀ / L) ^ 2 + dist x y ^ 2 ≤
        (R₀ / L) ^ 2 * Real.exp (3 * L * geodesicDist C y x) := by
    intro x
    have hne : {T : ℝ | ∃ X, IsControlTraj C y x T X}.Nonempty := by
      obtain ⟨T, X, _, hX⟩ := exists_isControlTraj_line hδ hball y x
      exact ⟨T, X, hX⟩
    have hbd_T : ∀ T ∈ {T : ℝ | ∃ X, IsControlTraj C y x T X},
        (R₀ / L) ^ 2 + dist x y ^ 2 ≤ (R₀ / L) ^ 2 * Real.exp (3 * L * T) := by
      rintro T ⟨X, hT, hX0, hXT, hcont, S, v, hv, _⟩
      let f : ℝ → ℝ := fun t ↦ Real.exp (-3 * L * t) * ((R₀ / L) ^ 2 + ‖X t - y‖ ^ 2)
      let f' : ℝ → ℝ := fun t ↦
        Real.exp (-3 * L * t) *
          (-3 * L * ((R₀ / L) ^ 2 + ‖X t - y‖ ^ 2) + 2 * ⟪X t - y, v t⟫)
      have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (continuousOn_const.add ((hcont.sub continuousOn_const).norm.pow 2))
      have hf_le : f T ≤ f 0 := by
        refine nonincreasing_of_finset_breaks (f' := f') (S := S) hT hf_cont fun t ht ↦ ?_
        obtain ⟨hdt, hvt⟩ := hv t ⟨Set.Ioo_subset_Icc_self ht.1, ht.2⟩
        have hd_sub : HasDerivAt (fun s ↦ X s - y) (v t) t := hdt.sub_const y
        have hd_sq : HasDerivAt (fun s ↦ ‖X s - y‖ ^ 2) (2 * ⟪X t - y, v t⟫) t := by
          have hcomp := (isBoundedBilinearMap_inner (𝕜 := ℝ)
            (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt (X t - y, X t - y) |>.comp t
            (hd_sub.prodMk hd_sub)
          convert hcomp.hasDerivAt using 1
          · ext s
            exact (real_inner_self_eq_norm_sq (X s - y)).symm
          · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.toSpanSingleton_apply,
              one_smul, real_inner_comm (v t) (X t - y)]
            ring
        have hd_exp : HasDerivAt (fun s ↦ Real.exp (-3 * L * s))
            (Real.exp (-3 * L * t) * (-3 * L)) t := by
          simpa using ((hasDerivAt_id t).const_mul (-3 * L)).exp
        have hd_f : HasDerivAt f (f' t) t := by
          convert hd_exp.mul (hd_sq.const_add ((R₀ / L) ^ 2)) using 1
          dsimp only [f']
          ring
        have hv_norm : ‖v t‖ ≤ R₀ + L * ‖X t - y‖ := by
          refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
          have hdist_C : dist (C (X t)) (C y) ≤ L * ‖X t - y‖ := by
            rw [← dist_eq_norm (X t) y]
            exact hLip (X t) y
          have hinf_lt : Metric.infDist (v t) (C y : Set _) < L * ‖X t - y‖ + ε' := by
            have hle_hd : Metric.infDist (v t) (C y : Set _) ≤ dist (C (X t)) (C y) := by
              rw [← ConvexBody.hausdorffDist_coe]
              exact Metric.infDist_le_hausdorffDist_of_mem hvt (C (X t)).hausdorffEDist_ne_top
            exact lt_of_le_of_lt (hle_hd.trans hdist_C) (lt_add_of_pos_right _ hε')
          obtain ⟨q, hq, hqv⟩ := (Metric.infDist_lt_iff (C y).nonempty).mp hinf_lt
          have hq_norm : ‖q‖ ≤ R₀ := hCy_bdd q hq
          calc ‖v t‖ ≤ ‖q‖ + ‖v t - q‖ := norm_le_insert' (v t) q
            _ ≤ R₀ + (L * ‖X t - y‖ + ε') := add_le_add hq_norm hqv.le
            _ = R₀ + L * ‖X t - y‖ + ε' := by ring
        have hinner_bd : 2 * ⟪X t - y, v t⟫ ≤ 3 * L * ((R₀ / L) ^ 2 + ‖X t - y‖ ^ 2) := by
          have hcs : ⟪X t - y, v t⟫ ≤ ‖X t - y‖ * (R₀ + L * ‖X t - y‖) :=
            (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
          have hsq_nn : 0 ≤ (R₀ / L - ‖X t - y‖) ^ 2 := sq_nonneg _
          have hR₀_eq : R₀ = L * (R₀ / L) := (mul_div_cancel₀ R₀ hL.ne').symm
          rw [hR₀_eq] at hcs
          nlinarith
        refine ⟨hd_f, ?_⟩
        dsimp only [f']
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      simp only [f, hXT, hX0, ← dist_eq_norm, dist_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, mul_zero, Real.exp_zero, one_mul] at hf_le
      have hpos_exp : 0 < Real.exp (3 * L * T) := Real.exp_pos _
      calc (R₀ / L) ^ 2 + dist x y ^ 2
          = Real.exp (3 * L * T) * (Real.exp (-3 * L * T) * ((R₀ / L) ^ 2 + dist x y ^ 2)) := by
              rw [← mul_assoc, ← Real.exp_add]
              simp
        _ ≤ Real.exp (3 * L * T) * ((R₀ / L) ^ 2) :=
              mul_le_mul_of_nonneg_left hf_le hpos_exp.le
        _ = (R₀ / L) ^ 2 * Real.exp (3 * L * T) := mul_comm _ _
    have hinf_bd : (R₀ / L) ^ 2 + dist x y ^ 2 ≤
        (R₀ / L) ^ 2 * Real.exp (3 * L * geodesicDist C y x) := by
      rw [geodesicDist_def]
      have hbdd_below : BddBelow {T : ℝ | ∃ X, IsControlTraj C y x T X} :=
        ⟨0, by rintro T ⟨_, hT, _⟩; exact hT⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let step : ℝ := min 1 (ε / ((R₀ / L) ^ 2 * (3 * L) *
        Real.exp (3 * L * (sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} + 1)) + 1))
      have hstep_pos : 0 < step := by
        dsimp only [step]
        positivity
      obtain ⟨T, hT_mem, hT_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hstep_pos)
      have h1 := hbd_T T hT_mem
      have hT_le1 : T ≤ sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} + 1 := by
        have hstep_le1 : step ≤ 1 := min_le_left _ _
        linarith
      have hexp_diff :
          Real.exp (3 * L * T) - Real.exp (3 * L * sInf {T : ℝ | ∃ X, IsControlTraj C y x T X}) ≤
            (3 * L) * Real.exp (3 * L * (sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} + 1)) *
              (T - sInf {T : ℝ | ∃ X, IsControlTraj C y x T X}) := by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s ↦ Real.exp (3 * L * s))
          (f' := fun s ↦ (3 * L) * Real.exp (3 * L * s))
          (s := Set.Icc (sInf {T : ℝ | ∃ X, IsControlTraj C y x T X}) T)
          (fun s _ ↦ by
            simpa [mul_comm] using (((hasDerivAt_id s).const_mul (3 * L)).exp).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hT_le1) (by positivity)))
              (by positivity))
          (convex_Icc _ _)
          (Set.left_mem_Icc.mpr (csInf_le hbdd_below hT_mem))
          (Set.right_mem_Icc.mpr (csInf_le hbdd_below hT_mem))
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (csInf_le hbdd_below hT_mem) (by positivity)))),
            Real.norm_of_nonneg (sub_nonneg.mpr (csInf_le hbdd_below hT_mem))] at hmv
        exact hmv
      have hmul_diff :
          (R₀ / L) ^ 2 * Real.exp (3 * L * T) ≤
            (R₀ / L) ^ 2 * Real.exp (3 * L * sInf {T : ℝ | ∃ X, IsControlTraj C y x T X}) + ε := by
        have hnonneg : 0 ≤ (R₀ / L) ^ 2 := sq_nonneg _
        have hterm : (R₀ / L) ^ 2 * ((3 * L) *
            Real.exp (3 * L * (sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} + 1)) *
            (T - sInf {T : ℝ | ∃ X, IsControlTraj C y x T X})) ≤ ε := by
          have hd_pos : 0 < (R₀ / L) ^ 2 * (3 * L) *
              Real.exp (3 * L * (sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} + 1)) + 1 := by
            positivity
          have hstep_le : step ≤ ε / ((R₀ / L) ^ 2 * (3 * L) *
              Real.exp (3 * L * (sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} + 1)) + 1) :=
            min_le_right _ _
          have hsub_lt : T - sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} <
              ε / ((R₀ / L) ^ 2 * (3 * L) *
                Real.exp (3 * L * (sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} + 1)) + 1) := by
            linarith
          have hprod_lt := mul_lt_mul_of_pos_left hsub_lt hd_pos
          rw [mul_div_cancel₀ _ hd_pos.ne'] at hprod_lt
          have hcoeff_le :
              (R₀ / L) ^ 2 * ((3 * L) *
                Real.exp (3 * L * (sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} + 1))) ≤
              (R₀ / L) ^ 2 * (3 * L) *
                Real.exp (3 * L * (sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} + 1)) + 1 := by
            linarith
          nlinarith [sub_nonneg.mpr (csInf_le hbdd_below hT_mem),
            Real.exp_pos (3 * L * (sInf {T : ℝ | ∃ X, IsControlTraj C y x T X} + 1))]
        have h1' := mul_le_mul_of_nonneg_left hexp_diff hnonneg
        linarith
      exact h1.trans hmul_diff
    exact hinf_bd
  rw [tendsto_atTop]
  intro M
  have hRL_pos : 0 < R₀ / L := div_pos hR₀_pos hL
  let R_bound : ℝ := Real.sqrt ((R₀ / L) ^ 2 * Real.exp (3 * L * max M 0)) + 1
  have hcomp_ball : IsCompact (Metric.closedBall y R_bound) :=
    isCompact_closedBall (x := y) (r := R_bound)
  filter_upwards [Filter.mem_cocompact.mpr
    ⟨Metric.closedBall y R_bound, hcomp_ball, fun _ hx ↦ hx⟩] with x hx
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hx
  have h1 := hgronwall x
  have hgt_exp : (R₀ / L) ^ 2 * Real.exp (3 * L * max M 0) <
      (R₀ / L) ^ 2 * Real.exp (3 * L * geodesicDist C y x) := by
    have hsqrt_le : Real.sqrt ((R₀ / L) ^ 2 * Real.exp (3 * L * max M 0)) < dist x y := by
      dsimp only [R_bound] at hx
      linarith
    have hsq_lt : (R₀ / L) ^ 2 * Real.exp (3 * L * max M 0) < dist x y ^ 2 := by
      have h0 : 0 ≤ (R₀ / L) ^ 2 * Real.exp (3 * L * max M 0) := by positivity
      calc (R₀ / L) ^ 2 * Real.exp (3 * L * max M 0)
          = Real.sqrt ((R₀ / L) ^ 2 * Real.exp (3 * L * max M 0)) ^ 2 :=
              (Real.sq_sqrt h0).symm
        _ < dist x y ^ 2 := pow_lt_pow_left₀ hsqrt_le (Real.sqrt_nonneg _) two_ne_zero
    have hRL_sq_pos : 0 < (R₀ / L) ^ 2 := sq_pos_of_pos hRL_pos
    linarith
  have hexp_lt : Real.exp (3 * L * max M 0) < Real.exp (3 * L * geodesicDist C y x) :=
    lt_of_mul_lt_mul_left hgt_exp (sq_nonneg _)
  have hmul_lt : 3 * L * max M 0 < 3 * L * geodesicDist C y x := Real.exp_lt_exp.mp hexp_lt
  have hd_gt : max M 0 < geodesicDist C y x := lt_of_mul_lt_mul_left hmul_lt (by positivity)
  exact (le_max_left M 0).trans hd_gt.le

/-- Complete eikonal verification (`\eqref{eq:gendist_HJ}`): `u(x) = -ω + d_C(y, x)` satisfies
`IsEikonalValueSol C y ω u` under `(L, δ)`-admissibility. -/
theorem isEikonalValueSol_geodesicDist
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (y : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    IsEikonalValueSol C y ω (fun x ↦ -ω + geodesicDist C y x) := by
  refine ⟨continuous_const.add (lipschitzWith_geodesicDist_right hC y).continuous,
    by simp [geodesicDist_self (hC.2.2.1 y)],
    isHJViscositySubsolOn_geodesicDist hC y ω,
    isHJViscositySupersolOn_geodesicDist hC y ω, ?_⟩
  exact tendsto_atTop_add_const_left (cocompact _) (-ω)
    (geodesicDist_tendsto_cocompact_atTop hC y)

end ViscosityVerification

end Papers.arxiv_2106_10663
