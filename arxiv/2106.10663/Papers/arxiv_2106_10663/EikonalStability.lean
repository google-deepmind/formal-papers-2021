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

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import Papers.arxiv_2106_10663.GeodesicMetric

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Bi-Lipschitz Equivalence, Asymmetry, and Crandall–Lions Stability

Analytical properties of the control distance $d_C$, the support Hamiltonian $H(x, p)$, and
Crandall–Lions viscosity solutions of the eikonal equation $H(x, Du) = 1$ from Section 2 of
Camilli–Festa (`arXiv:2106.10663v3`):

* Equivalence of $d_C(x, y)$ with the infimum over strictly positive trajectory durations $T > 0$
  (`geodesicDist_eq_sInf_pos`), and local bi-Lipschitz equivalence between $d_C$ and the Euclidean
  distance on bounded subsets of $\mathbb{R}^d$ under $(L, \delta)$-admissibility
  (`geodesicDist_bilipschitzOn_bounded`).
* Explicit 1D asymmetric control-field counterexample $C(x) = [-1, 2]$ showing that central
  symmetry of $C$ is necessary for symmetry of $d_C$ (`geodesicDist_asymmetric_counterexample`).
* Joint continuity of the support Hamiltonian $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$
  (`continuous_supportHamiltonian`), Crandall–Lions stability of viscosity sub- and supersolutions
  of $H(x, Du) = 1$ under locally uniform convergence (`hj_viscosity_subsol_stability`,
  `hj_viscosity_supersol_stability`), and uniform stability of eikonal value functions under
  perturbations of the source and offset (`eikonal_viscosity_stability`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2106_10663

section PiecewiseCalculusHelpers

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
          have hno : ∀ t ∈ Set.Ioo a b, t ∉ (S : Set ℝ) := fun t ht htS ↦ by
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
        have hsub₁ : S.filter (fun t ↦ t ∈ Set.Ioo a s₀) ⊂ S.filter (fun t ↦ t ∈ Set.Ioo a b) :=
          ⟨fun t ht ↦ by
            rw [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1, ht.2.2.trans hs₀.2.2⟩,
           fun hsub ↦ by
            have := hsub (Finset.mem_filter.mpr hs₀)
            rw [Finset.mem_filter] at this; exact lt_irrefl s₀ this.2.2⟩
        have hsub₂ : S.filter (fun t ↦ t ∈ Set.Ioo s₀ b) ⊂ S.filter (fun t ↦ t ∈ Set.Ioo a b) :=
          ⟨fun t ht ↦ by
            rw [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, hs₀.2.1.trans ht.2.1, ht.2.2⟩,
           fun hsub ↦ by
            have := hsub (Finset.mem_filter.mpr hs₀)
            rw [Finset.mem_filter] at this; exact lt_irrefl s₀ this.2.1⟩
        exact (ih _ (by rw [← hcard]; exact Finset.card_lt_card hsub₂)
            s₀ b hs₀.2.2.le rfl (hcont.mono (Set.Icc_subset_Icc_left hs₀.2.1.le))
            fun t ht ↦ hderiv t ⟨⟨hs₀.2.1.trans ht.1.1, ht.1.2⟩, ht.2⟩).trans
          (ih _ (by rw [← hcard]; exact Finset.card_lt_card hsub₁)
            a s₀ hs₀.2.1.le rfl (hcont.mono (Set.Icc_subset_Icc_right hs₀.2.2.le))
            fun t ht ↦ hderiv t ⟨⟨ht.1.1, ht.1.2.trans hs₀.2.2⟩, ht.2⟩)
  exact hstrong _ a b hab rfl hcont hderiv

private lemma real_image_sub_le_of_finset_breaks {f f' : ℝ → ℝ} {S : Finset ℝ} {a b B : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt f (f' t) t ∧ f' t ≤ B) :
    f b - f a ≤ B * (b - a) := by
  have hnoninc := nonincreasing_of_finset_breaks (f := fun t ↦ f t - B * t)
    (f' := fun t ↦ f' t - B) (S := S) hab
    (hcont.sub (continuous_const.mul continuous_id).continuousOn) fun t ht ↦ by
      obtain ⟨hd, hle⟩ := hderiv t ht
      exact ⟨hd.sub (by simpa using (hasDerivAt_id t).const_mul B), sub_nonpos.mpr hle⟩
  linarith

end PiecewiseCalculusHelpers

section LocalBiLipschitzAndAsymmetry

variable {d : ℕ}

/-- Local bi-Lipschitz equivalence between `geodesicDist C` and the Euclidean distance on any
bounded subset `Ω` under `(L, δ)`-admissibility (Section 2). -/
theorem geodesicDist_bilipschitzOn_bounded
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω) :
    ∃ M > 0, ∀ x ∈ Ω, ∀ y ∈ Ω,
      M⁻¹ * dist x y ≤ geodesicDist C x y ∧ geodesicDist C x y ≤ δ⁻¹ * dist x y := by
  rcases hC with ⟨hL, hδ, h0C, hLip, hball⟩
  have hC' : IsAdmissibleControlField C L δ := ⟨hL, hδ, h0C, hLip, hball⟩
  obtain ⟨R₀, hR₀_pos, hΩ_ball⟩ := hΩ.subset_closedBall_lt 0 0
  obtain ⟨B₀, hB₀_pos, hC0_bdd⟩ := (C 0).isCompact.isBounded.exists_pos_norm_le
  have hvel_bound : ∀ z q, q ∈ C z → ‖q‖ ≤ B₀ + L * ‖z‖ := by
    intro z q hq
    have hq_inf : Metric.infDist q (C 0 : Set _) ≤ dist (C z) (C 0) := by
      rw [← ConvexBody.hausdorffDist_coe]
      exact Metric.infDist_le_hausdorffDist_of_mem hq (C z).hausdorffEDist_ne_top
    obtain ⟨w, hw, hw_dist⟩ := (C 0).isCompact.exists_infDist_eq_dist (C 0).nonempty q
    have hqw : ‖q - w‖ ≤ L * ‖z‖ := by
      rw [← dist_eq_norm, ← hw_dist]
      exact hq_inf.trans (by simpa [dist_zero_right] using hLip z 0)
    calc ‖q‖ ≤ ‖w‖ + ‖q - w‖ := norm_le_insert' q w
      _ ≤ B₀ + L * ‖z‖ := add_le_add (hC0_bdd w hw) hqw
  let T₀ : ℝ := δ⁻¹ * (2 * R₀) + 1
  have hT₀_ge1 : 1 ≤ T₀ := by
    dsimp only [T₀]
    linarith [mul_nonneg (inv_nonneg.mpr hδ.le) (mul_nonneg two_pos.le hR₀_pos.le)]
  let R₁ : ℝ := Real.sqrt (((B₀ / L) ^ 2 + R₀ ^ 2) * Real.exp (3 * L * T₀)) + 1
  let M : ℝ := B₀ + L * R₁ + 2 * R₀ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun x hx y hy ↦ ⟨?_, geodesicDist_le_inv_mul_dist hC' x y⟩⟩
  by_cases hxy : x = y
  · subst hxy; simp [geodesicDist_nonneg C x x]
  · have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
    have hdist_le_2R₀ : dist x y ≤ 2 * R₀ := by
      rw [dist_eq_norm]
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ R₀ + R₀ := add_le_add
            (by simpa [Metric.mem_closedBall] using hΩ_ball hx)
            (by simpa [Metric.mem_closedBall] using hΩ_ball hy)
        _ = 2 * R₀ := by ring
    let u : EuclideanSpace ℝ (Fin d) := (dist x y)⁻¹ • (y - x)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdist_pos.le), ← dist_eq_norm,
        dist_comm y x, inv_mul_cancel₀ hdist_pos.ne']
    have hu_inner : ⟪u, y - x⟫ = dist x y := by
      dsimp only [u]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm y x]
      field_simp [hdist_pos.ne']
    have hne : {T : ℝ | ∃ X, IsControlTraj C x y T X}.Nonempty := by
      obtain ⟨T, X, _, hX⟩ := exists_isControlTraj_line hδ hball x y; exact ⟨T, X, hX⟩
    rw [geodesicDist_def, inv_mul_eq_div]
    refine le_csInf hne ?_
    rintro T ⟨X, hT, hX0, hXT, hcont, S, v, hv, _⟩
    rw [div_le_iff₀' hM_pos]
    by_cases hT_big : T₀ ≤ T
    · calc dist x y ≤ 2 * R₀ := hdist_le_2R₀
        _ ≤ M * 1 := by dsimp only [M]; linarith [mul_nonneg hL.le (show 0 ≤ R₁ by positivity)]
        _ ≤ M * T₀ := mul_le_mul_of_nonneg_left hT₀_ge1 hM_pos.le
        _ ≤ M * T := mul_le_mul_of_nonneg_left hT_big hM_pos.le
    · have hT_lt : T < T₀ := lt_of_not_ge hT_big
      have hX_bdd : ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ R₁ := by
        intro t ht
        let f : ℝ → ℝ := fun s ↦ Real.exp (-3 * L * s) * ((B₀ / L) ^ 2 + ‖X s‖ ^ 2)
        let f' : ℝ → ℝ := fun s ↦
          Real.exp (-3 * L * s) * (-3 * L * ((B₀ / L) ^ 2 + ‖X s‖ ^ 2) + 2 * ⟪X s, v s⟫)
        have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
            (continuousOn_const.add ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).norm.pow 2))
        have hf_le : f t ≤ f 0 := by
          refine nonincreasing_of_finset_breaks (f' := f') (S := S) ht.1 hf_cont fun s hs ↦ ?_
          obtain ⟨hds, hvs⟩ := hv s ⟨⟨hs.1.1.le, hs.1.2.le.trans ht.2⟩, hs.2⟩
          have hd_sq : HasDerivAt (fun τ ↦ ‖X τ‖ ^ 2) (2 * ⟪X s, v s⟫) s := by
            have hcomp := (isBoundedBilinearMap_inner (𝕜 := ℝ)
              (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt (X s, X s) |>.comp s
              (hds.prodMk hds)
            convert hcomp.hasDerivAt using 1
            · ext τ; exact (real_inner_self_eq_norm_sq (X τ)).symm
            · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
                IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.toSpanSingleton_apply,
                one_smul, real_inner_comm (v s) (X s)]
              ring
          have hd_f : HasDerivAt f (f' s) s := by
            have hd_exp : HasDerivAt (fun τ ↦ Real.exp (-3 * L * τ))
                (Real.exp (-3 * L * s) * (-3 * L)) s := by
              simpa using ((hasDerivAt_id s).const_mul (-3 * L)).exp
            convert hd_exp.mul (hd_sq.const_add ((B₀ / L) ^ 2)) using 1
            dsimp only [f']; ring
          have hinner_bd : 2 * ⟪X s, v s⟫ ≤ 3 * L * ((B₀ / L) ^ 2 + ‖X s‖ ^ 2) := by
            have hcs : ⟪X s, v s⟫ ≤ ‖X s‖ * (B₀ + L * ‖X s‖) :=
              (real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hvel_bound (X s) (v s) hvs) (norm_nonneg _))
            have hsq_nn : 0 ≤ (B₀ / L - ‖X s‖) ^ 2 := sq_nonneg _
            have hB₀_eq : B₀ = L * (B₀ / L) := (mul_div_cancel₀ B₀ hL.ne').symm
            rw [hB₀_eq] at hcs; nlinarith
          refine ⟨hd_f, mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_⟩
          linarith
        simp only [f, hX0, mul_zero, Real.exp_zero, one_mul] at hf_le
        have hx_norm : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall] using hΩ_ball hx
        have hsq_le : ‖X t‖ ^ 2 ≤ ((B₀ / L) ^ 2 + R₀ ^ 2) * Real.exp (3 * L * T₀) := by
          calc ‖X t‖ ^ 2 ≤ (B₀ / L) ^ 2 + ‖X t‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
            _ = Real.exp (3 * L * t) *
                  (Real.exp (-3 * L * t) * ((B₀ / L) ^ 2 + ‖X t‖ ^ 2)) := by
                rw [← mul_assoc, ← Real.exp_add]; simp
            _ ≤ Real.exp (3 * L * t) * ((B₀ / L) ^ 2 + R₀ ^ 2) :=
                mul_le_mul_of_nonneg_left (hf_le.trans (by gcongr)) (Real.exp_pos _).le
            _ ≤ Real.exp (3 * L * T₀) * ((B₀ / L) ^ 2 + R₀ ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hT_lt.le)
                    (by positivity))) (by positivity)
            _ = ((B₀ / L) ^ 2 + R₀ ^ 2) * Real.exp (3 * L * T₀) := mul_comm _ _
        have hsqrt_le := Real.le_sqrt_of_sq_le hsq_le
        dsimp only [R₁]; linarith
      have hmv := real_image_sub_le_of_finset_breaks (f := fun s ↦ ⟪u, X s⟫)
        (f' := fun s ↦ ⟪u, v s⟫) (S := S) hT (continuousOn_const.inner hcont) fun s hs ↦ by
          obtain ⟨hds, hvs⟩ := hv s ⟨Set.Ioo_subset_Icc_self hs.1, hs.2⟩
          have hdg : HasDerivAt (fun τ ↦ ⟪u, X τ⟫) ⟪u, v s⟫ s := by
            have hd_in := (InnerProductSpace.toDual ℝ _ u).hasFDerivAt.comp_hasDerivAt s hds
            simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hd_in
          have hvs_norm : ‖v s‖ ≤ B₀ + L * R₁ :=
            (hvel_bound (X s) (v s) hvs).trans
              (add_le_add_right (mul_le_mul_of_nonneg_left
                (hX_bdd s (Set.Ioo_subset_Icc_self hs.1)) hL.le) B₀)
          have hle_M : ⟪u, v s⟫ ≤ M := by
            calc ⟪u, v s⟫ ≤ ‖u‖ * ‖v s‖ := real_inner_le_norm u (v s)
              _ = ‖v s‖ := by rw [hu_norm, one_mul]
              _ ≤ B₀ + L * R₁ := hvs_norm
              _ ≤ M := by dsimp only [M]; linarith
          exact ⟨hdg, hle_M⟩
      rw [hXT, hX0, ← inner_sub_right, hu_inner, sub_zero] at hmv
      exact hmv

/-- Equivalence between `geodesicDist C x y` and the infimum over strictly positive trajectory
durations `T > 0` whenever `0 ∈ C x`. -/
theorem geodesicDist_eq_sInf_pos
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C x) :
    geodesicDist C x y = sInf {T : ℝ | 0 < T ∧ ∃ X, IsControlTraj C x y T X} := by
  by_cases hxy : x = y
  · subst hxy
    rw [geodesicDist_self h0]
    have hnonneg : 0 ≤ sInf {T : ℝ | 0 < T ∧ ∃ X, IsControlTraj C x x T X} :=
      Real.sInf_nonneg fun _ ⟨hT, _⟩ ↦ hT.le
    have hbdd : BddBelow {T : ℝ | 0 < T ∧ ∃ X, IsControlTraj C x x T X} :=
      ⟨0, fun _ ⟨hT, _⟩ ↦ hT.le⟩
    refine le_antisymm hnonneg ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine csInf_le hbdd ⟨hε, fun _ ↦ x, hε.le, rfl, rfl,
      continuousOn_const, ∅, fun _ ↦ 0, fun t _ ↦ ⟨hasDerivAt_const t x, h0⟩,
      ⟨0, (LipschitzWith.const x).lipschitzOnWith⟩⟩
  · rw [geodesicDist_def]
    congr 1
    ext T
    refine ⟨fun ⟨X, hX⟩ ↦ ⟨lt_of_le_of_ne hX.1 fun hT0 ↦ ?_, X, hX⟩, fun ⟨_, X, hX⟩ ↦ ⟨X, hX⟩⟩
    exact hxy (hX.2.1.symm.trans (hT0 ▸ hX.2.2.1))

/-- Constant asymmetric interval control field `C(x) = [-1, 2]` in `EuclideanSpace ℝ (Fin 1)`. -/
def asymmetricIntervalControlField (_x : EuclideanSpace ℝ (Fin 1)) :
    ConvexBody (EuclideanSpace ℝ (Fin 1)) where
  carrier := {q : EuclideanSpace ℝ (Fin 1) | -1 ≤ q 0 ∧ q 0 ≤ 2}
  isCompact' := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hcoord : Continuous (fun q : EuclideanSpace ℝ (Fin 1) ↦ q 0) :=
        (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))
      exact (isClosed_le continuous_const hcoord).inter (isClosed_le hcoord continuous_const)
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨2, fun q hq ↦ ?_⟩
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _), abs_le]
      exact ⟨by linarith [hq.1], hq.2⟩
  convex' := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb _
    change -1 ≤ (a • q₁ + b • q₂) 0 ∧ (a • q₁ + b • q₂) 0 ≤ 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hq₁.1, hq₂.1], by nlinarith [hq₁.2, hq₂.2]⟩
  nonempty' := ⟨0, by
    change -1 ≤ (0 : EuclideanSpace ℝ (Fin 1)) 0 ∧ (0 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 2
    simp⟩

/-- Asymmetric control-distance counterexample (Section 2): for the `(1, 1)`-admissible constant
control field `C(x) = [-1, 2]` in dimension `d = 1`, `C` fails central symmetry and
`d_C(0, 1) = 1 / 2 ≠ 1 = d_C(1, 0)`. -/
theorem geodesicDist_asymmetric_counterexample :
    IsAdmissibleControlField asymmetricIntervalControlField 1 1 ∧
      ¬IsCentrallySymmetricControl asymmetricIntervalControlField ∧
      geodesicDist asymmetricIntervalControlField 0 (WithLp.toLp 2 ![1]) = 1 / 2 ∧
      geodesicDist asymmetricIntervalControlField (WithLp.toLp 2 ![1]) 0 = 1 := by
  let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hcoord_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 1) ↦ q 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  refine ⟨⟨zero_lt_one, zero_lt_one, fun _ ↦ ?_,
      fun _ _ ↦ by simp [asymmetricIntervalControlField, dist_self], fun _ ↦ ?_⟩,
    ?_, ?_, ?_⟩
  · change -1 ≤ (0 : EuclideanSpace ℝ (Fin 1)) 0 ∧ (0 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 2
    simp
  · intro q hq
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), abs_le] at hq
    change -1 ≤ q 0 ∧ q 0 ≤ 2
    exact ⟨hq.1, by linarith [hq.2]⟩
  · intro hsym
    let v₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
    have hv₂_mem : v₂ ∈ asymmetricIntervalControlField 0 := by
      change -1 ≤ v₂ 0 ∧ v₂ 0 ≤ 2; simp [v₂]; norm_num
    have hneg := hsym 0 v₂ hv₂_mem
    change -1 ≤ (-v₂) 0 ∧ (-v₂) 0 ≤ 2 at hneg
    simp [v₂] at hneg
  · refine le_antisymm ?_ ?_
    · let v₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
      have hlip : LipschitzWith ‖v₂‖₊ (fun t : ℝ ↦ t • v₂) :=
        LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm,
            coe_nnNorm]
      refine geodesicDist_le_of_isControlTraj
        ⟨by norm_num, by simp, ?_, hlip.continuous.continuousOn, ∅, fun _ ↦ v₂,
         fun t _ ↦ ⟨by simpa using (hasDerivAt_id t).smul_const v₂, ?_⟩,
         ⟨‖v₂‖₊, hlip.lipschitzOnWith⟩⟩
      · ext i; fin_cases i; simp [v₂]
      · change -1 ≤ v₂ 0 ∧ v₂ 0 ≤ 2; simp [v₂]; norm_num
    · change 1 / 2 ≤ geodesicDist asymmetricIntervalControlField 0 p₁
      rw [geodesicDist_def]
      refine le_csInf ⟨1, fun t ↦ t • p₁, zero_le_one, by simp, by simp,
        (continuous_id.smul continuous_const).continuousOn, ∅, fun _ ↦ p₁,
        fun t _ ↦ ⟨by simpa using (hasDerivAt_id t).smul_const p₁,
          by change -1 ≤ p₁ 0 ∧ p₁ 0 ≤ 2; simp [p₁]⟩,
        ⟨‖p₁‖₊, (LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm,
            coe_nnNorm]).lipschitzOnWith⟩⟩ ?_
      rintro T ⟨X, hT, hX0, hXT, hcont, S, v, hv, _⟩
      have hmv := real_image_sub_le_of_finset_breaks (f := fun s ↦ (X s) 0)
        (f' := fun s ↦ (v s) 0) (S := S) (B := 2) hT (hcoord_cont.comp_continuousOn hcont)
        fun s hs ↦ by
          obtain ⟨hds, hvs⟩ := hv s ⟨Set.Ioo_subset_Icc_self hs.1, hs.2⟩
          change -1 ≤ (v s) 0 ∧ (v s) 0 ≤ 2 at hvs
          exact ⟨proj.hasFDerivAt.comp_hasDerivAt s hds, hvs.2⟩
      rw [hXT, hX0] at hmv
      have h1 : (p₁ : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
      have h0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      change (p₁ : EuclideanSpace ℝ (Fin 1)) 0 - (0 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 2 * (T - 0)
        at hmv
      linarith
  · refine le_antisymm ?_ ?_
    · let vm : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 : ℝ)]
      have hlip : LipschitzWith ‖vm‖₊ (fun t : ℝ ↦ p₁ + t • vm) :=
        LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
          rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq,
            mul_comm, coe_nnNorm]
      change geodesicDist asymmetricIntervalControlField p₁ 0 ≤ 1
      refine geodesicDist_le_of_isControlTraj
        ⟨zero_le_one, by simp, ?_, hlip.continuous.continuousOn, ∅, fun _ ↦ vm,
         fun t _ ↦ ⟨by simpa using ((hasDerivAt_id t).smul_const vm).const_add p₁, ?_⟩,
         ⟨‖vm‖₊, hlip.lipschitzOnWith⟩⟩
      · ext i; fin_cases i; simp [vm, p₁]
      · change -1 ≤ vm 0 ∧ vm 0 ≤ 2; simp [vm]; norm_num
    · change 1 ≤ geodesicDist asymmetricIntervalControlField p₁ 0
      rw [geodesicDist_def]
      refine le_csInf ⟨1, fun t ↦ p₁ + t • (-p₁), zero_le_one, by simp, by simp,
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn, ∅,
        fun _ ↦ -p₁,
        fun t _ ↦ ⟨by simpa using ((hasDerivAt_id t).smul_const (-p₁)).const_add p₁,
          by change -1 ≤ (-p₁) 0 ∧ (-p₁) 0 ≤ 2; simp [p₁]; norm_num⟩,
        ⟨‖-p₁‖₊, (LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
          rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq,
            mul_comm, coe_nnNorm]).lipschitzOnWith⟩⟩ ?_
      rintro T ⟨X, hT, hX0, hXT, hcont, S, v, hv, _⟩
      have hmv := real_image_sub_le_of_finset_breaks (f := fun s ↦ -(X s) 0)
        (f' := fun s ↦ -(v s) 0) (S := S) (B := 1) hT (hcoord_cont.comp_continuousOn hcont).neg
        fun s hs ↦ by
          obtain ⟨hds, hvs⟩ := hv s ⟨Set.Ioo_subset_Icc_self hs.1, hs.2⟩
          change -1 ≤ (v s) 0 ∧ (v s) 0 ≤ 2 at hvs
          exact ⟨(proj.hasFDerivAt.comp_hasDerivAt s hds).neg, by linarith [hvs.1]⟩
      rw [hXT, hX0] at hmv
      have h1 : (p₁ : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
      have h0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      change -(0 : EuclideanSpace ℝ (Fin 1)) 0 - -(p₁ : EuclideanSpace ℝ (Fin 1)) 0 ≤ 1 * (T - 0)
        at hmv
      linarith

end LocalBiLipschitzAndAsymmetry

section CrandallLionsStability

variable {d : ℕ}

private lemma differentiableAt_and_gradient_sub_le_perturb
    (x₀ p : EuclideanSpace ℝ (Fin d)) {c η : ℝ} (hη : η ≠ 0) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ⟪p, x - x₀⟫ + c * Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2)
    (∀ x, DifferentiableAt ℝ ψ x) ∧ (∀ x, ‖gradient ψ x - p‖ ≤ |c|) := by
  intro ψ
  have hderiv_all : ∀ x,
      HasFDerivAt ψ (InnerProductSpace.toDual ℝ _
        (p + (c / Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2)) • (x - x₀))) x := by
    intro x
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪p, z - x₀⟫)
        (InnerProductSpace.toDual ℝ _ p) x := by
      refine ((InnerProductSpace.toDual ℝ _ p).hasFDerivAt.comp x hsub).congr_fderiv ?_
      ext w; simp [InnerProductSpace.toDual_apply_apply]
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x₀‖ ^ 2)
        (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • (x - x₀))) x := by
      have hcomp := ((isBoundedBilinearMap_inner (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt (x - x₀, x - x₀)).comp x
        (hsub.prodMk hsub)
      have hfun : ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ⟪q.1, q.2⟫) ∘
          fun z : EuclideanSpace ℝ (Fin d) ↦ (z - x₀, z - x₀)) =
          fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x₀‖ ^ 2 := by
        ext z; exact real_inner_self_eq_norm_sq (z - x₀)
      rw [hfun] at hcomp
      refine hcomp.congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply,
        InnerProductSpace.toDual_apply_apply]
      rw [real_inner_smul_left, real_inner_comm w]; ring
    have hg_ne : ‖x - x₀‖ ^ 2 + η ^ 2 ≠ 0 := by positivity
    have hsqrt : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (‖z - x₀‖ ^ 2 + η ^ 2))
        (InnerProductSpace.toDual ℝ _ ((Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2))⁻¹ • (x - x₀))) x := by
      refine ((Real.hasDerivAt_sqrt hg_ne).comp_hasFDerivAt x
        (hsq.add_const (η ^ 2))).congr_fderiv ?_
      ext w
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        smul_eq_mul]
      field_simp [show Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2) ≠ 0 by positivity]
    refine (hlin.add (hsqrt.const_mul c)).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
      real_inner_smul_left, smul_eq_mul, div_eq_mul_inv]
    ring
  refine ⟨fun x ↦ (hderiv_all x).differentiableAt, fun x ↦ ?_⟩
  have hgrad : gradient ψ x = p + (c / Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2)) • (x - x₀) := by
    simp [gradient, (hderiv_all x).fderiv]
  rw [hgrad, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div]
  have hs_pos : 0 < Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2) := by positivity
  rw [abs_of_pos hs_pos]
  have hnorm_le : ‖x - x₀‖ ≤ Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg η))
  calc |c| / Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2) * ‖x - x₀‖
      = |c| * (‖x - x₀‖ / Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2)) := by ring
    _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left ((div_le_one hs_pos).mpr hnorm_le) (abs_nonneg c)
    _ = |c| := mul_one _

private lemma supportHamiltonian_local_norm_bound
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ M_C > 0, ∀ z ∈ Metric.closedBall x₀ 1, ∀ q : EuclideanSpace ℝ (Fin d),
      supportHamiltonian C z q ≤ M_C * ‖q‖ := by
  have hL : 0 < L := hC.1
  obtain ⟨R_C, hRC_pos, hRC⟩ := (C x₀).isCompact.isBounded.exists_pos_norm_le
  let M_C : ℝ := R_C + L + 1
  refine ⟨M_C, by positivity, fun z hz q ↦ ?_⟩
  rw [Metric.mem_closedBall] at hz
  obtain ⟨w, hw, hw_eq⟩ := exists_mem_supportHamiltonian_eq C z q
  obtain ⟨w₀, hw₀, hw₀_dist⟩ := (C x₀).isCompact.exists_infDist_eq_dist (C x₀).nonempty w
  have hw_inf : dist w w₀ ≤ dist (C z) (C x₀) := by
    rw [← hw₀_dist, ← ConvexBody.hausdorffDist_coe]
    exact Metric.infDist_le_hausdorffDist_of_mem hw (C z).hausdorffEDist_ne_top
  have hw_norm : ‖w‖ ≤ M_C := by
    calc ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := norm_le_insert' w w₀
      _ ≤ R_C + dist (C z) (C x₀) := add_le_add (hRC w₀ hw₀) (by rwa [← dist_eq_norm])
      _ ≤ R_C + L * dist z x₀ := add_le_add_right (hC.2.2.2.1 z x₀) R_C
      _ ≤ R_C + L * 1 := add_le_add_right (mul_le_mul_of_nonneg_left hz hL.le) R_C
      _ ≤ M_C := by dsimp only [M_C]; linarith
  calc supportHamiltonian C z q = ⟪q, w⟫ := hw_eq.symm
    _ ≤ ‖q‖ * ‖w‖ := real_inner_le_norm q w
    _ ≤ ‖q‖ * M_C := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg q)
    _ = M_C * ‖q‖ := mul_comm _ _

/-- Joint continuity of the support Hamiltonian `(x, p) ↦ H(x, p)` on `ℝ^d × ℝ^d` under
`(L, δ)`-admissibility. -/
theorem continuous_supportHamiltonian
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      supportHamiltonian C q.1 q.2) := by
  have hL : 0 < L := hC.1
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, p₀⟩
  obtain ⟨M_C, hMC_pos, hMC_bd⟩ := supportHamiltonian_local_norm_bound hC x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let r : ℝ := min 1 (min (ε / (2 * M_C)) (ε / (2 * (L * ‖p₀‖ + 1))))
  have hr_pos : 0 < r := by positivity
  refine ⟨r, hr_pos, fun {q} hq ↦ ?_⟩
  have hz_lt : dist q.1 x₀ < r := (le_max_left _ _).trans_lt hq
  have hp_lt : dist q.2 p₀ < r := (le_max_right _ _).trans_lt hq
  have hz_ball1 : q.1 ∈ Metric.closedBall x₀ 1 :=
    Metric.mem_closedBall.mpr (hz_lt.le.trans (min_le_left _ _))
  have hH_p : |supportHamiltonian C q.1 q.2 - supportHamiltonian C q.1 p₀| ≤
      M_C * dist q.2 p₀ := by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have hadd : supportHamiltonian C q.1 q.2 ≤
          supportHamiltonian C q.1 p₀ + supportHamiltonian C q.1 (q.2 - p₀) := by
        simpa using supportHamiltonian_add_le C q.1 p₀ (q.2 - p₀)
      have hbd : supportHamiltonian C q.1 (q.2 - p₀) ≤ M_C * dist q.2 p₀ := by
        simpa [dist_eq_norm] using hMC_bd q.1 hz_ball1 (q.2 - p₀)
      linarith
    · have hadd : supportHamiltonian C q.1 p₀ ≤
          supportHamiltonian C q.1 q.2 + supportHamiltonian C q.1 (p₀ - q.2) := by
        simpa using supportHamiltonian_add_le C q.1 q.2 (p₀ - q.2)
      have hbd : supportHamiltonian C q.1 (p₀ - q.2) ≤ M_C * dist q.2 p₀ := by
        simpa [dist_comm q.2 p₀, dist_eq_norm] using hMC_bd q.1 hz_ball1 (p₀ - q.2)
      linarith
  have hH_x : |supportHamiltonian C q.1 p₀ - supportHamiltonian C x₀ p₀| ≤
      L * dist q.1 x₀ * ‖p₀‖ :=
    abs_supportHamiltonian_sub_le hC q.1 x₀ p₀
  have hterm1 : M_C * dist q.2 p₀ < ε / 2 := by
    have hp_eps : r ≤ ε / (2 * M_C) := (min_le_right _ _).trans (min_le_left _ _)
    calc M_C * dist q.2 p₀ < M_C * r := mul_lt_mul_of_pos_left hp_lt hMC_pos
      _ ≤ M_C * (ε / (2 * M_C)) := mul_le_mul_of_nonneg_left hp_eps hMC_pos.le
      _ = ε / 2 := by field_simp [hMC_pos.ne']
  have hterm2 : L * dist q.1 x₀ * ‖p₀‖ ≤ ε / 2 := by
    have hz_eps : dist q.1 x₀ ≤ ε / (2 * (L * ‖p₀‖ + 1)) :=
      hz_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hden_pos : 0 < L * ‖p₀‖ + 1 := by positivity
    calc L * dist q.1 x₀ * ‖p₀‖ = dist q.1 x₀ * (L * ‖p₀‖) := by ring
      _ ≤ (ε / (2 * (L * ‖p₀‖ + 1))) * (L * ‖p₀‖) :=
          mul_le_mul_of_nonneg_right hz_eps (by positivity)
      _ = (ε / 2) * ((L * ‖p₀‖) / (L * ‖p₀‖ + 1)) := by field_simp [hden_pos.ne']
      _ ≤ (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr (by linarith)) (by positivity)
      _ = ε / 2 := mul_one _
  rw [Real.dist_eq]
  calc |supportHamiltonian C q.1 q.2 - supportHamiltonian C x₀ p₀|
      = |(supportHamiltonian C q.1 q.2 - supportHamiltonian C q.1 p₀) +
          (supportHamiltonian C q.1 p₀ - supportHamiltonian C x₀ p₀)| := by ring_nf
    _ ≤ |supportHamiltonian C q.1 q.2 - supportHamiltonian C q.1 p₀| +
          |supportHamiltonian C q.1 p₀ - supportHamiltonian C x₀ p₀| := abs_add_le _ _
    _ ≤ M_C * dist q.2 p₀ + L * dist q.1 x₀ * ‖p₀‖ := add_le_add hH_p hH_x
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hterm1 hterm2
    _ = ε := add_halves ε

/-- Crandall–Lions stability of viscosity subsolutions of `H(x, Du) = 1` under locally uniform
convergence on an open set `U` (Section 2). -/
theorem hj_viscosity_subsol_stability
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {u_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsub : ∀ n, IsHJViscositySubsolOn (supportHamiltonian C) U (u_n n))
    (hu_cont : ContinuousOn u U)
    (hconv : TendstoLocallyUniformlyOn u_n u atTop U) :
    IsHJViscositySubsolOn (supportHamiltonian C) U u := by
  have hL : 0 < L := hC.1
  refine ⟨hu_cont, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  let p : EuclideanSpace ℝ (Fin d) := gradient φ x₀
  have hgrad : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ p) x₀ :=
    hφ.hasFDerivAt.congr_fderiv (by simp [p, gradient])
  obtain ⟨M_C, hMC_pos, hMC_bd⟩ := supportHamiltonian_local_norm_bound hC x₀
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε₁ : ℝ := ε / (4 * M_C)
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨r_U, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨r_max, hrmax_pos, hrmax_ball⟩ := hmax
  obtain ⟨r_diff, hrdiff_pos, hrdiff_ball⟩ := Metric.mem_nhds_iff.mp (hgrad.isLittleO.def hε₁_pos)
  let r : ℝ := min 1 (min (ε / (2 * (L * ‖p‖ + 1))) (min (r_U / 2) (min (r_max / 2) (r_diff / 2))))
  have hr_pos : 0 < r :=
    lt_min zero_lt_one (lt_min (by positivity)
      (lt_min (half_pos hrU_pos) (lt_min (half_pos hrmax_pos) (half_pos hrdiff_pos))))
  have hball_U : Metric.closedBall x₀ r ⊆ U := by
    refine Subset.trans (Metric.closedBall_subset_ball ?_) hrU_sub
    have : r ≤ r_U / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hball_max : ∀ x ∈ Metric.closedBall x₀ r, u x - φ x ≤ u x₀ - φ x₀ := fun x hx ↦ by
    refine hrmax_ball ?_
    rw [Metric.mem_closedBall] at hx
    have : r ≤ r_max / 2 :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hball_diff : ∀ x ∈ Metric.closedBall x₀ r,
      |φ x - φ x₀ - ⟪p, x - x₀⟫| ≤ ε₁ * ‖x - x₀‖ := fun x hx ↦ by
    have hx' : x ∈ Metric.ball x₀ r_diff := by
      rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]
      have : r ≤ r_diff / 2 :=
        (min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    simpa [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using hrdiff_ball hx'
  let η : ℝ := r / 4
  have hη_pos : 0 < η := by positivity
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ⟪p, x - x₀⟫ + (2 * ε₁) * Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2)
  obtain ⟨hψ_diff, hψ_grad⟩ :=
    differentiableAt_and_gradient_sub_le_perturb x₀ p (c := 2 * ε₁) hη_pos.ne'
  have hψ_at_x₀ : ψ x₀ = ε₁ * r / 2 := by
    dsimp only [ψ, η]
    simp only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq (by positivity)]; ring
  have hψ_bdry : ∀ x, ‖x - x₀‖ = r → u x - ψ x ≤ u x₀ - ε₁ * r := fun x hx_norm ↦ by
    have hx_mem : x ∈ Metric.closedBall x₀ r := by
      simp [Metric.mem_closedBall, dist_eq_norm, hx_norm]
    have h1 := hball_max x hx_mem
    have h2 := (abs_le.mp (hball_diff x hx_mem)).2
    rw [hx_norm] at h2
    have hsqrt_ge : r ≤ Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2) := by
      rw [hx_norm]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg η))
    have hψ_ge : ⟪p, x - x₀⟫ + 2 * ε₁ * r ≤ ψ x := by dsimp only [ψ]; nlinarith
    linarith
  have hunif : TendstoUniformlyOn u_n u atTop (Metric.closedBall x₀ r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (x := x₀) (r := r))).mp (hconv.mono hball_U)
  obtain ⟨n, hn⟩ :=
    (Metric.tendstoUniformlyOn_iff.mp hunif (ε₁ * r / 4) (by positivity)).exists
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  obtain ⟨x_n, hxn_mem, hxn_max⟩ :=
    (isCompact_closedBall (x := x₀) (r := r)).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr hr_pos.le)
        (((hsub n).1.mono hball_U).sub hψ_cont.continuousOn)
  have hxn_in_ball : x_n ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hxn_mem
    refine lt_of_le_of_ne hxn_mem fun hdist_eq ↦ ?_
    have hbd := hψ_bdry x_n (by rwa [← dist_eq_norm])
    have hun_xn := (abs_lt.mp (by
      simpa [Real.dist_eq] using hn x_n (by simpa [Metric.mem_closedBall] using hxn_mem))).1
    have hun_x0 := (abs_lt.mp (by
      simpa [Real.dist_eq] using hn x₀ (Metric.mem_closedBall_self hr_pos.le))).2
    have hmax_0 : u_n n x₀ - ψ x₀ ≤ u_n n x_n - ψ x_n :=
      hxn_max (Metric.mem_closedBall_self hr_pos.le)
    linarith
  have hloc_max_n : IsLocalMax (fun x ↦ u_n n x - ψ x) x_n := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Metric.isOpen_ball.mem_nhds hxn_in_ball] with x hx
    exact hxn_max (Metric.ball_subset_closedBall hx)
  have hH_n := (hsub n).2 x_n (hball_U (Metric.ball_subset_closedBall hxn_in_ball))
    ψ (hψ_diff x_n) hloc_max_n
  have hxn_ball1 : x_n ∈ Metric.closedBall x₀ 1 :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
      (Metric.ball_subset_closedBall hxn_in_ball)
  have hgrad_diff : ‖p - gradient ψ x_n‖ ≤ 2 * ε₁ := by
    rw [norm_sub_rev]; simpa [abs_of_pos (mul_pos two_pos hε₁_pos)] using hψ_grad x_n
  have hH_xn_p : supportHamiltonian C x_n p ≤ 1 + (2 * ε₁) * M_C := by
    have hsub_add : supportHamiltonian C x_n p ≤
        supportHamiltonian C x_n (gradient ψ x_n) +
          supportHamiltonian C x_n (p - gradient ψ x_n) := by
      simpa using supportHamiltonian_add_le C x_n (gradient ψ x_n) (p - gradient ψ x_n)
    have herr : supportHamiltonian C x_n (p - gradient ψ x_n) ≤ (2 * ε₁) * M_C :=
      (hMC_bd x_n hxn_ball1 (p - gradient ψ x_n)).trans
        ((mul_le_mul_of_nonneg_left hgrad_diff hMC_pos.le).trans (mul_comm _ _).le)
    linarith
  have hH_x0_xn : supportHamiltonian C x₀ p - supportHamiltonian C x_n p ≤ L * r * ‖p‖ :=
    ((abs_le.mp (abs_supportHamiltonian_sub_le hC x₀ x_n p)).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by rw [dist_comm]; exact (Metric.mem_ball.mp hxn_in_ball).le) hL.le) (norm_nonneg p))
  have hterm1 : (2 * ε₁) * M_C = ε / 2 := by dsimp only [ε₁]; field_simp [hMC_pos.ne']; ring
  have hterm2 : L * r * ‖p‖ ≤ ε / 2 := by
    have hr_eps : r ≤ ε / (2 * (L * ‖p‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hden_pos : 0 < L * ‖p‖ + 1 := by positivity
    calc L * r * ‖p‖ = r * (L * ‖p‖) := by ring
      _ ≤ (ε / (2 * (L * ‖p‖ + 1))) * (L * ‖p‖) :=
          mul_le_mul_of_nonneg_right hr_eps (by positivity)
      _ = (ε / 2) * ((L * ‖p‖) / (L * ‖p‖ + 1)) := by
          field_simp [hden_pos.ne']
      _ ≤ (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr (by linarith)) (by positivity)
      _ = ε / 2 := mul_one _
  linarith

/-- Crandall–Lions stability of viscosity supersolutions of `H(x, Du) = 1` under locally uniform
convergence on an open set `U` (Section 2). -/
theorem hj_viscosity_supersol_stability
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {u_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsup : ∀ n, IsHJViscositySupersolOn (supportHamiltonian C) U (u_n n))
    (hu_cont : ContinuousOn u U)
    (hconv : TendstoLocallyUniformlyOn u_n u atTop U) :
    IsHJViscositySupersolOn (supportHamiltonian C) U u := by
  have hL : 0 < L := hC.1
  refine ⟨hu_cont, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
  let p : EuclideanSpace ℝ (Fin d) := gradient φ x₀
  have hgrad : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ p) x₀ :=
    hφ.hasFDerivAt.congr_fderiv (by simp [p, gradient])
  obtain ⟨M_C, hMC_pos, hMC_bd⟩ := supportHamiltonian_local_norm_bound hC x₀
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε₁ : ℝ := ε / (4 * M_C)
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨r_U, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨r_min, hrmin_pos, hrmin_ball⟩ := hmin
  obtain ⟨r_diff, hrdiff_pos, hrdiff_ball⟩ := Metric.mem_nhds_iff.mp (hgrad.isLittleO.def hε₁_pos)
  let r : ℝ := min 1 (min (ε / (2 * (L * ‖p‖ + 1))) (min (r_U / 2) (min (r_min / 2) (r_diff / 2))))
  have hr_pos : 0 < r :=
    lt_min zero_lt_one (lt_min (by positivity)
      (lt_min (half_pos hrU_pos) (lt_min (half_pos hrmin_pos) (half_pos hrdiff_pos))))
  have hball_U : Metric.closedBall x₀ r ⊆ U := by
    refine Subset.trans (Metric.closedBall_subset_ball ?_) hrU_sub
    have : r ≤ r_U / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hball_min : ∀ x ∈ Metric.closedBall x₀ r, u x₀ - φ x₀ ≤ u x - φ x := fun x hx ↦ by
    refine hrmin_ball ?_
    rw [Metric.mem_closedBall] at hx
    have : r ≤ r_min / 2 :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hball_diff : ∀ x ∈ Metric.closedBall x₀ r,
      |φ x - φ x₀ - ⟪p, x - x₀⟫| ≤ ε₁ * ‖x - x₀‖ := fun x hx ↦ by
    have hx' : x ∈ Metric.ball x₀ r_diff := by
      rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]
      have : r ≤ r_diff / 2 :=
        (min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    simpa [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using hrdiff_ball hx'
  let η : ℝ := r / 4
  have hη_pos : 0 < η := by positivity
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ⟪p, x - x₀⟫ + (-(2 * ε₁)) * Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2)
  obtain ⟨hψ_diff, hψ_grad⟩ :=
    differentiableAt_and_gradient_sub_le_perturb x₀ p (c := -(2 * ε₁)) hη_pos.ne'
  have hψ_at_x₀ : ψ x₀ = -(ε₁ * r / 2) := by
    dsimp only [ψ, η]
    simp only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq (by positivity)]; ring
  have hψ_bdry : ∀ x, ‖x - x₀‖ = r → u x₀ + ε₁ * r ≤ u x - ψ x := fun x hx_norm ↦ by
    have hx_mem : x ∈ Metric.closedBall x₀ r := by
      simp [Metric.mem_closedBall, dist_eq_norm, hx_norm]
    have h1 := hball_min x hx_mem
    have h2 := (abs_le.mp (hball_diff x hx_mem)).1
    rw [hx_norm] at h2
    have hsqrt_ge : r ≤ Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2) := by
      rw [hx_norm]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg η))
    have hψ_le : ψ x ≤ ⟪p, x - x₀⟫ - 2 * ε₁ * r := by dsimp only [ψ]; nlinarith
    linarith
  have hunif : TendstoUniformlyOn u_n u atTop (Metric.closedBall x₀ r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (x := x₀) (r := r))).mp (hconv.mono hball_U)
  obtain ⟨n, hn⟩ :=
    (Metric.tendstoUniformlyOn_iff.mp hunif (ε₁ * r / 4) (by positivity)).exists
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  obtain ⟨x_n, hxn_mem, hxn_min⟩ :=
    (isCompact_closedBall (x := x₀) (r := r)).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hr_pos.le)
        (((hsup n).1.mono hball_U).sub hψ_cont.continuousOn)
  have hxn_in_ball : x_n ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hxn_mem
    refine lt_of_le_of_ne hxn_mem fun hdist_eq ↦ ?_
    have hbd := hψ_bdry x_n (by rwa [← dist_eq_norm])
    have hun_xn := (abs_lt.mp (by
      simpa [Real.dist_eq] using hn x_n (by simpa [Metric.mem_closedBall] using hxn_mem))).2
    have hun_x0 := (abs_lt.mp (by
      simpa [Real.dist_eq] using hn x₀ (Metric.mem_closedBall_self hr_pos.le))).1
    have hmin_0 : u_n n x_n - ψ x_n ≤ u_n n x₀ - ψ x₀ :=
      hxn_min (Metric.mem_closedBall_self hr_pos.le)
    linarith
  have hloc_min_n : IsLocalMin (fun x ↦ u_n n x - ψ x) x_n := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [Metric.isOpen_ball.mem_nhds hxn_in_ball] with x hx
    exact hxn_min (Metric.ball_subset_closedBall hx)
  have hH_n := (hsup n).2 x_n (hball_U (Metric.ball_subset_closedBall hxn_in_ball))
    ψ (hψ_diff x_n) hloc_min_n
  have hxn_ball1 : x_n ∈ Metric.closedBall x₀ 1 :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
      (Metric.ball_subset_closedBall hxn_in_ball)
  have hgrad_diff : ‖gradient ψ x_n - p‖ ≤ 2 * ε₁ := by
    have h1 := hψ_grad x_n
    rwa [abs_neg, abs_of_pos (mul_pos two_pos hε₁_pos)] at h1
  have hH_grad_p : supportHamiltonian C x_n (gradient ψ x_n) ≤
      supportHamiltonian C x_n p + (2 * ε₁) * M_C := by
    have hsub_add : supportHamiltonian C x_n (gradient ψ x_n) ≤
        supportHamiltonian C x_n p + supportHamiltonian C x_n (gradient ψ x_n - p) := by
      simpa using supportHamiltonian_add_le C x_n p (gradient ψ x_n - p)
    have herr : supportHamiltonian C x_n (gradient ψ x_n - p) ≤ (2 * ε₁) * M_C :=
      (hMC_bd x_n hxn_ball1 (gradient ψ x_n - p)).trans
        ((mul_le_mul_of_nonneg_left hgrad_diff hMC_pos.le).trans (mul_comm _ _).le)
    linarith
  have hH_xn_x0 : supportHamiltonian C x_n p - supportHamiltonian C x₀ p ≤ L * r * ‖p‖ :=
    ((abs_le.mp (abs_supportHamiltonian_sub_le hC x_n x₀ p)).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Metric.mem_ball.mp hxn_in_ball).le hL.le) (norm_nonneg p))
  have hterm1 : (2 * ε₁) * M_C = ε / 2 := by dsimp only [ε₁]; field_simp [hMC_pos.ne']; ring
  have hterm2 : L * r * ‖p‖ ≤ ε / 2 := by
    have hr_eps : r ≤ ε / (2 * (L * ‖p‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hden_pos : 0 < L * ‖p‖ + 1 := by positivity
    calc L * r * ‖p‖ = r * (L * ‖p‖) := by ring
      _ ≤ (ε / (2 * (L * ‖p‖ + 1))) * (L * ‖p‖) :=
          mul_le_mul_of_nonneg_right hr_eps (by positivity)
      _ = (ε / 2) * ((L * ‖p‖) / (L * ‖p‖ + 1)) := by
          field_simp [hden_pos.ne']
      _ ≤ (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr (by linarith)) (by positivity)
      _ = ε / 2 := mul_one _
  linarith

/-- Uniform and Crandall–Lions stability of eikonal value solutions `u_n(x) = -ω_n + d_C(y_n, x)`
as `(y_n, ω_n) → (y, ω)` under `(L, δ)`-admissibility (Section 2). -/
theorem eikonal_viscosity_stability
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {y_n : ℕ → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin d)}
    (hy : Tendsto y_n atTop (𝓝 y))
    {ω_n : ℕ → ℝ} {ω : ℝ} (hω : Tendsto ω_n atTop (𝓝 ω)) :
    TendstoUniformly (fun n x ↦ -ω_n n + geodesicDist C (y_n n) x)
      (fun x ↦ -ω + geodesicDist C y x) atTop ∧
      IsEikonalValueSol C y ω (fun x ↦ -ω + geodesicDist C y x) := by
  let u_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ -ω_n n + geodesicDist C (y_n n) x
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -ω + geodesicDist C y x
  have hδ_pos : 0 < δ := hC.2.1
  have hunif : TendstoUniformly u_n u atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hy_ev := (Metric.tendsto_nhds.mp hy) (ε * δ / 2) (by positivity)
    have hω_ev := (Metric.tendsto_nhds.mp hω) (ε / 2) (half_pos hε)
    filter_upwards [hy_ev, hω_ev] with n hyn hωn x
    have htri₁ := geodesicDist_triangle hC y (y_n n) x
    have htri₂ := geodesicDist_triangle hC (y_n n) y x
    have hup₁ := geodesicDist_le_inv_mul_dist hC y (y_n n)
    have hup₂ := geodesicDist_le_inv_mul_dist hC (y_n n) y
    rw [dist_comm y (y_n n)] at hup₁
    have hdiff_d : |geodesicDist C y x - geodesicDist C (y_n n) x| ≤ δ⁻¹ * dist (y_n n) y := by
      rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
    have hδ_term : δ⁻¹ * dist (y_n n) y < ε / 2 := by
      calc δ⁻¹ * dist (y_n n) y < δ⁻¹ * (ε * δ / 2) :=
            mul_lt_mul_of_pos_left hyn (inv_pos.mpr hδ_pos)
        _ = ε / 2 := by field_simp [hδ_pos.ne']
    rw [Real.dist_eq]
    have hω_abs : |ω_n n - ω| < ε / 2 := by simpa [Real.dist_eq] using hωn
    have hsplit : u x - u_n n x =
        (ω_n n - ω) + (geodesicDist C y x - geodesicDist C (y_n n) x) := by
      dsimp only [u, u_n]; ring
    calc |u x - u_n n x| ≤ |ω_n n - ω| + |geodesicDist C y x - geodesicDist C (y_n n) x| := by
          rw [hsplit]; exact abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hω_abs (hdiff_d.trans_lt hδ_term)
      _ = ε := add_halves ε
  have hu_cont : Continuous u :=
    continuous_const.add (lipschitzWith_geodesicDist_right hC y).continuous
  have hsub_u : IsHJViscositySubsolOn (supportHamiltonian C) Set.univ u :=
    hj_viscosity_subsol_stability hC isOpen_univ
      (fun n ↦ isHJViscositySubsolOn_geodesicDist hC (y_n n) (ω_n n))
      hu_cont.continuousOn hunif.tendstoLocallyUniformly.tendstoLocallyUniformlyOn
  have hsup_u : IsHJViscositySupersolOn (supportHamiltonian C) {x | x ≠ y} u := by
    refine ⟨hu_cont.continuousOn, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
    let r : ℝ := dist x₀ y / 2
    have hr_pos : 0 < r := half_pos (dist_pos.mpr hx₀)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hy) r hr_pos)
    have hball_sub : ∀ k : ℕ, Metric.ball x₀ r ⊆ {x | x ≠ y_n (N₀ + k)} := by
      intro k x hx heq
      subst heq
      have h1 : dist (y_n (N₀ + k)) x₀ < r := Metric.mem_ball.mp hx
      have h2 : dist (y_n (N₀ + k)) y < r := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
      have htri := dist_triangle x₀ (y_n (N₀ + k)) y
      rw [dist_comm x₀ (y_n (N₀ + k))] at htri
      dsimp only [r] at h1 h2; linarith
    have hsup_shift : ∀ k : ℕ,
        IsHJViscositySupersolOn (supportHamiltonian C) (Metric.ball x₀ r) (u_n (N₀ + k)) := by
      intro k
      have hk := isHJViscositySupersolOn_geodesicDist hC (y_n (N₀ + k)) (ω_n (N₀ + k))
      exact ⟨hk.1.mono (hball_sub k), fun z hz ψ hψ hmin' ↦ hk.2 z (hball_sub k hz) ψ hψ hmin'⟩
    have hunif_shift : TendstoUniformly (fun k ↦ u_n (N₀ + k)) u atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif ε hε)
      exact eventually_atTop.mpr ⟨N, fun k hk x ↦ hN (N₀ + k) (by omega) x⟩
    have hsup_ball := hj_viscosity_supersol_stability hC Metric.isOpen_ball hsup_shift
      hu_cont.continuousOn hunif_shift.tendstoLocallyUniformly.tendstoLocallyUniformlyOn
    exact hsup_ball.2 x₀ (Metric.mem_ball_self hr_pos) φ hφ hmin
  refine ⟨hunif, hu_cont, by simp [geodesicDist_self (hC.2.2.1 y)], hsub_u, hsup_u, ?_⟩
  exact tendsto_atTop_add_const_left (cocompact _) (-ω)
    (geodesicDist_tendsto_cocompact_atTop hC y)

end CrandallLionsStability

section AbsolutelyContinuousEquivalence

variable {d : ℕ}

/-- Nearest-point projection inequality onto a compact convex body in Euclidean space. -/
private lemma convexBody_nearest_inner_le
    (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    {w q₀ q : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ K) (hq₀_dist : dist w q₀ = Metric.infDist w (K : Set _))
    (hq : q ∈ K) :
    ⟪w - q₀, q - q₀⟫ ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  let t : ℝ := min (1 / 2) (⟪w - q₀, q - q₀⟫ / (‖q - q₀‖ ^ 2 + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hpos (by positivity))
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_frac : t ≤ ⟪w - q₀, q - q₀⟫ / (‖q - q₀‖ ^ 2 + 1) := min_le_right _ _
  have hmem : (1 - t) • q₀ + t • q ∈ K :=
    K.convex hq₀ hq (by linarith) ht_pos.le (by ring)
  have hmin : dist w q₀ ≤ dist w ((1 - t) • q₀ + t • q) := by
    rw [hq₀_dist]
    exact Metric.infDist_le_dist_of_mem hmem
  have hsub : w - ((1 - t) • q₀ + t • q) = (w - q₀) - t • (q - q₀) := by module
  have hsq : ‖w - q₀‖ ^ 2 ≤ ‖(w - q₀) - t • (q - q₀)‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, hsub] at hmin
    exact sq_le_sq' (by linarith [norm_nonneg (w - q₀), norm_nonneg ((w - q₀) - t • (q - q₀))]) hmin
  have hexp : ‖(w - q₀) - t • (q - q₀)‖ ^ 2 =
      ‖w - q₀‖ ^ 2 - 2 * t * ⟪w - q₀, q - q₀⟫ + t ^ 2 * ‖q - q₀‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, real_inner_smul_right]
    ring
  rw [hexp] at hsq
  have hquad : 2 * ⟪w - q₀, q - q₀⟫ ≤ t * ‖q - q₀‖ ^ 2 := by nlinarith
  have hden_pos : 0 < ‖q - q₀‖ ^ 2 + 1 := by positivity
  have ht_mul : t * (‖q - q₀‖ ^ 2 + 1) ≤ ⟪w - q₀, q - q₀⟫ :=
    (le_div_iff₀ hden_pos).mp ht_le_frac
  nlinarith

/-- The average velocity `(b - a)⁻¹ • (X b - X a)` of an absolutely continuous solution on `[a, b]`
lies within `L * η` of `C (X a)` whenever `X` stays within distance `η` of `X a`. -/
private lemma dist_average_mem_convexBody_le
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ η : ℝ} (hC : IsAdmissibleControlField C L δ) (hη : 0 ≤ η)
    {a b : ℝ} (hab : a < b) {X v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IntervalIntegrable v volume a b)
    (hrep : X b - X a = ∫ s in a..b, v s)
    (hmem : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), v s ∈ C (X s))
    (hX_near : ∀ s ∈ Set.Icc a b, dist (X s) (X a) ≤ η) :
    ∃ q₀ ∈ C (X a), ‖(b - a)⁻¹ • (X b - X a) - q₀‖ ≤ L * η := by
  have hL : 0 < L := hC.1
  let w : EuclideanSpace ℝ (Fin d) := (b - a)⁻¹ • (X b - X a)
  obtain ⟨q₀, hq₀, hq₀_dist⟩ :=
    (C (X a)).isCompact.exists_infDist_eq_dist (C (X a)).nonempty w
  refine ⟨q₀, hq₀, ?_⟩
  by_cases hwq : w = q₀
  · change ‖w - q₀‖ ≤ L * η
    rw [hwq, sub_self, norm_zero]
    exact mul_nonneg hL.le hη
  · have hnorm_pos : 0 < ‖w - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwq)
    let p : EuclideanSpace ℝ (Fin d) := ‖w - q₀‖⁻¹ • (w - q₀)
    have hp_norm : ‖p‖ = 1 := by
      dsimp only [p]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hp_max : ∀ q ∈ C (X a), ⟪p, q⟫ ≤ ⟪p, q₀⟫ := by
      intro q hq
      have hle : ⟪w - q₀, q - q₀⟫ ≤ 0 :=
        convexBody_nearest_inner_le (C (X a)) hq₀ hq₀_dist.symm hq
      have hsmul : ⟪p, q - q₀⟫ ≤ 0 := by
        dsimp only [p]
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnorm_pos.le) hle
      rw [inner_sub_right] at hsmul
      linarith
    have hmem_Ioc : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)), v s ∈ C (X s) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hmem] with s hs hsIoc
      exact hs (Set.Ioc_subset_Icc_self hsIoc)
    have hae_bd : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)), ⟪p, v s⟫ ≤ ⟪p, q₀⟫ + L * η := by
      filter_upwards [hmem_Ioc, ae_restrict_mem measurableSet_Ioc] with s hvs hsIoc
      obtain ⟨qs, hqs, hqs_dist⟩ :=
        (C (X a)).isCompact.exists_infDist_eq_dist (C (X a)).nonempty (v s)
      have hvs_inf : Metric.infDist (v s) (C (X a) : Set _) ≤ dist (C (X s)) (C (X a)) := by
        rw [← ConvexBody.hausdorffDist_coe]
        exact Metric.infDist_le_hausdorffDist_of_mem hvs (C (X s)).hausdorffEDist_ne_top
      have hdist_vs : ‖v s - qs‖ ≤ L * η := by
        rw [← dist_eq_norm, ← hqs_dist]
        calc Metric.infDist (v s) (C (X a) : Set _)
            ≤ dist (C (X s)) (C (X a)) := hvs_inf
          _ ≤ L * dist (X s) (X a) := hC.2.2.2.1 (X s) (X a)
          _ ≤ L * η := mul_le_mul_of_nonneg_left
              (hX_near s (Set.Ioc_subset_Icc_self hsIoc)) hL.le
      calc ⟪p, v s⟫ = ⟪p, qs⟫ + ⟪p, v s - qs⟫ := by
            rw [← inner_add_right, add_sub_cancel]
        _ ≤ ⟪p, q₀⟫ + ‖p‖ * ‖v s - qs‖ := add_le_add (hp_max qs hqs) (real_inner_le_norm _ _)
        _ ≤ ⟪p, q₀⟫ + 1 * (L * η) := by rw [hp_norm, one_mul, one_mul]; gcongr
        _ = ⟪p, q₀⟫ + L * η := by ring
    let φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ p
    have hφ_int : Integrable (fun s ↦ ⟪p, v s⟫) (volume.restrict (Set.Ioc a b)) := by
      have hv_ioc : Integrable v (volume.restrict (Set.Ioc a b)) := by
        simpa [IntegrableOn, Set.uIoc_of_le hab.le] using hv.1
      simpa [φ, InnerProductSpace.toDual_apply_apply] using φ.integrable_comp hv_ioc
    have hint_le : ∫ s in a..b, ⟪p, v s⟫ ≤ (b - a) * (⟪p, q₀⟫ + L * η) := by
      rw [intervalIntegral.integral_of_le hab.le]
      have hconst_int : Integrable (fun _ : ℝ ↦ ⟪p, q₀⟫ + L * η)
          (volume.restrict (Set.Ioc a b)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hmono := MeasureTheory.integral_mono_ae hφ_int hconst_int hae_bd
      simpa [MeasureTheory.integral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le]
        using hmono
    have hcomm : ⟪p, ∫ s in a..b, v s⟫ = ∫ s in a..b, ⟪p, v s⟫ := by
      simpa [φ, InnerProductSpace.toDual_apply_apply] using (φ.intervalIntegral_comp_comm hv).symm
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hpw_le : ⟪p, w⟫ ≤ ⟪p, q₀⟫ + L * η := by
      dsimp only [w]
      rw [real_inner_smul_right, hrep, hcomm]
      calc (b - a)⁻¹ * ∫ s in a..b, ⟪p, v s⟫
          ≤ (b - a)⁻¹ * ((b - a) * (⟪p, q₀⟫ + L * η)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hba_pos.le)
        _ = ⟪p, q₀⟫ + L * η := by field_simp [hba_pos.ne']
    have hnorm_eq : ‖w - q₀‖ = ⟪p, w - q₀⟫ := by
      dsimp only [p]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hnorm_pos.ne', one_mul]
    rw [hnorm_eq, inner_sub_right]
    linarith

/-- Convex shrinkage along a short step: if `q₀ ∈ C x₀`, `‖w - q₀‖ ≤ L * η`, and `dist z x₀ ≤ η`,
then `(δ / (δ + 2 * L * η)) • w ∈ C z`. -/
private lemma smul_mem_convexBody_of_dist_le
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ η : ℝ} (hC : IsAdmissibleControlField C L δ) (hη : 0 < η)
    {x₀ z w q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ C x₀) (hwq₀ : ‖w - q₀‖ ≤ L * η) (hz : dist z x₀ ≤ η) :
    (δ / (δ + 2 * L * η)) • w ∈ C z := by
  have hL : 0 < L := hC.1
  have hδ : 0 < δ := hC.2.1
  obtain ⟨q', hq', hq'_dist⟩ := (C z).isCompact.exists_infDist_eq_dist (C z).nonempty q₀
  have hq₀_inf : Metric.infDist q₀ (C z : Set _) ≤ dist (C x₀) (C z) := by
    rw [← ConvexBody.hausdorffDist_coe]
    exact Metric.infDist_le_hausdorffDist_of_mem hq₀ (C x₀).hausdorffEDist_ne_top
  have hdist_q₀q' : ‖q₀ - q'‖ ≤ L * η := by
    rw [← dist_eq_norm, ← hq'_dist]
    calc Metric.infDist q₀ (C z : Set _) ≤ dist (C x₀) (C z) := hq₀_inf
      _ ≤ L * dist x₀ z := hC.2.2.2.1 x₀ z
      _ ≤ L * η := mul_le_mul_of_nonneg_left (by rwa [dist_comm]) hL.le
  have hwq' : ‖w - q'‖ ≤ 2 * L * η := by
    calc ‖w - q'‖ = ‖(w - q₀) + (q₀ - q')‖ := by congr 1; abel
      _ ≤ ‖w - q₀‖ + ‖q₀ - q'‖ := norm_add_le _ _
      _ ≤ L * η + L * η := add_le_add hwq₀ hdist_q₀q'
      _ = 2 * L * η := by ring
  let r : ℝ := 2 * L * η
  have hr_pos : 0 < r := by positivity
  let u : EuclideanSpace ℝ (Fin d) := (δ / r) • (w - q')
  have hu_mem : u ∈ C z := by
    refine hC.2.2.2.2 z ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg hδ.le hr_pos.le)]
    calc (δ / r) * ‖w - q'‖ ≤ (δ / r) * r :=
          mul_le_mul_of_nonneg_left hwq' (div_nonneg hδ.le hr_pos.le)
      _ = δ := div_mul_cancel₀ δ hr_pos.ne'
  let a : ℝ := δ / (δ + r)
  let b : ℝ := r / (δ + r)
  have ha_nn : 0 ≤ a := div_nonneg hδ.le (by positivity)
  have hb_nn : 0 ≤ b := div_nonneg hr_pos.le (by positivity)
  have hab : a + b = 1 := by
    dsimp only [a, b]
    field_simp [show δ + r ≠ 0 by positivity]
  have hcomb : a • q' + b • u = (δ / (δ + 2 * L * η)) • w := by
    dsimp only [a, b, u, r]
    rw [smul_smul]
    have hcoeff : 2 * L * η / (δ + 2 * L * η) * (δ / (2 * L * η)) = δ / (δ + 2 * L * η) := by
      field_simp [hr_pos.ne', show δ + 2 * L * η ≠ 0 by positivity]
    rw [hcoeff]
    module
  rw [← hcomb]
  exact (C z).convex hq' hu_mem ha_nn hb_nn hab

/-- Equivalence between `geodesicDist C x y` (infimum over piecewise differentiable Lipschitz
trajectories) and the infimum over absolutely continuous differential-inclusion solutions
`ODE.IsDiffInclusionSolOn (fun z ↦ -(C z : Set _)) T X` with `T > 0`. -/
theorem geodesicDist_eq_sInf_ac
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    geodesicDist C x y = sInf {T : ℝ | 0 < T ∧ ∃ X : ℝ → EuclideanSpace ℝ (Fin d),
      ODE.IsDiffInclusionSolOn (fun z ↦ -(C z : Set (EuclideanSpace ℝ (Fin d)))) T X ∧
        X 0 = x ∧ X T = y} := by
  let S_ac : Set ℝ := {T : ℝ | 0 < T ∧ ∃ X : ℝ → EuclideanSpace ℝ (Fin d),
    ODE.IsDiffInclusionSolOn (fun z ↦ -(C z : Set (EuclideanSpace ℝ (Fin d)))) T X ∧
      X 0 = x ∧ X T = y}
  change geodesicDist C x y = sInf S_ac
  have hbdd_ac : BddBelow S_ac := ⟨0, fun _ ⟨hT, _⟩ ↦ hT.le⟩
  by_cases hxy : x = y
  · subst hxy
    rw [geodesicDist_self (hC.2.2.1 x)]
    have hnonneg : 0 ≤ sInf S_ac := Real.sInf_nonneg fun _ ⟨hT, _⟩ ↦ hT.le
    refine le_antisymm hnonneg (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    refine csInf_le hbdd_ac ⟨hε, fun _ ↦ x, ?_, rfl, rfl⟩
    refine ⟨fun _ ↦ 0, intervalIntegrable_const, fun t _ ↦ by simp, ?_⟩
    exact Filter.Eventually.of_forall fun _ ↦ by simpa using hC.2.2.1 x
  · let S_pos : Set ℝ := {T : ℝ | 0 < T ∧ ∃ X, IsControlTraj C x y T X}
    have hS_pos_ne : S_pos.Nonempty := by
      obtain ⟨T, X, _, hX⟩ := exists_isControlTraj_line hC.2.1 hC.2.2.2.2 x y
      have hT_pos : 0 < T := lt_of_le_of_ne hX.1 fun hT0 ↦ hxy (hX.2.1.symm.trans (hT0 ▸ hX.2.2.1))
      exact ⟨T, hT_pos, X, hX⟩
    have hsub : S_pos ⊆ S_ac := by
      rintro T ⟨hT_pos, X, hT_nn, hX0, hXT, _, S, v, hv, M, hlip⟩
      obtain ⟨v', hv'_int, hrep, hae⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT_nn hlip
      have hS_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ∉ (S : Set ℝ) :=
        ae_restrict_of_ae (by simp [ae_iff, S.finite_toSet.measure_zero])
      refine ⟨hT_pos, X, ⟨v', hv'_int, hrep, ?_⟩, hX0, hXT⟩
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc, hS_ae] with t hdt htIcc htS
      obtain ⟨hdt_v, hv_mem⟩ := hv t ⟨htIcc, htS⟩
      have hveq : v' t = v t := hdt.1.unique hdt_v
      simpa [hveq] using hv_mem
    have hle1 : sInf S_ac ≤ geodesicDist C x y := by
      rw [geodesicDist_eq_sInf_pos (hC.2.2.1 x)]
      exact csInf_le_csInf hbdd_ac hS_pos_ne hsub
    have hS_ac_ne : S_ac.Nonempty := hS_pos_ne.mono hsub
    have hle2 : geodesicDist C x y ≤ sInf S_ac := by
      refine le_csInf hS_ac_ne ?_
      rintro T ⟨hT_pos, X, ⟨v, hv_int, hrep, hmem⟩, hX0, hXT⟩
      have hL : 0 < L := hC.1
      have hδ : 0 < δ := hC.2.1
      have hmem_pos : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t ∈ C (X t) := by
        filter_upwards [hmem] with t ht
        simpa using ht
      have hcont : ContinuousOn X (Set.Icc 0 T) :=
        ODE.IsAbsolutelyContinuousOn.continuousOn hT_pos.le ⟨v, hv_int, hrep⟩
      have hunif : UniformContinuousOn X (Set.Icc 0 T) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hcont
      refine le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_
      let ε : ℝ := ε₀ / T
      have hε : 0 < ε := div_pos hε₀ hT_pos
      let η : ℝ := ε * δ / (2 * L)
      have hη : 0 < η := by positivity
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hunif η hη
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / ρ)
      let N : ℕ := N₀ + 1
      have hN_pos : (0 : ℝ) < N := by positivity
      let h : ℝ := T / N
      have hh_pos : 0 < h := div_pos hT_pos hN_pos
      have hh_lt : h < ρ := by
        dsimp only [h]
        rw [div_lt_iff₀ hN_pos]
        calc T = ρ * (T / ρ) := by field_simp [hρ_pos.ne']
          _ < ρ * N₀ := mul_lt_mul_of_pos_left hN₀ hρ_pos
          _ ≤ ρ * ((N₀ : ℝ) + 1) := by gcongr; linarith
          _ = ρ * (N : ℝ) := by dsimp only [N]; push_cast; rfl
      let c : ℝ := δ / (δ + 2 * L * η)
      have hc_pos : 0 < c := by positivity
      have hhc_eq : h / c = h * (1 + ε) := by
        dsimp only [c, η]
        field_simp [hδ.ne', hL.ne', show δ + 2 * L * (ε * δ / (2 * L)) ≠ 0 by positivity]
      let h' : ℝ := h / c
      have hh'_pos : 0 < h' := div_pos hh_pos hc_pos
      have hind : ∀ k : ℕ, k ≤ N →
          ∃ Z : ℝ → EuclideanSpace ℝ (Fin d),
            IsControlTraj C (X 0) (X ((k : ℝ) * h)) ((k : ℝ) * h') Z := by
        intro k
        induction k with
        | zero =>
          intro _
          simp only [Nat.cast_zero, zero_mul]
          refine ⟨fun _ ↦ X 0, le_rfl, rfl, rfl, continuousOn_const, ∅, fun _ ↦ 0, ?_,
            ⟨0, LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ by
              rw [Set.Icc_self] at ht₁ ht₂
              simp [Set.eq_of_mem_singleton ht₁, Set.eq_of_mem_singleton ht₂]⟩⟩
          intro t ht
          have ht0 : t = 0 := by
            simp only [Set.Icc_self, Set.mem_sdiff, Set.mem_singleton_iff, Finset.coe_empty,
              Set.mem_empty_iff_false, not_false_eq_true, and_true] at ht
            exact ht
          subst ht0
          exact ⟨hasDerivAt_const 0 (X 0), hC.2.2.1 (X 0)⟩
        | succ k ih =>
          intro hk_le
          obtain ⟨Z, hZ⟩ := ih (Nat.le_of_succ_le hk_le)
          let tk : ℝ := (k : ℝ) * h
          let tk1 : ℝ := ((k + 1 : ℕ) : ℝ) * h
          have htk_nn : 0 ≤ tk := by positivity
          have htk1_le : tk1 ≤ T := by
            dsimp only [tk1, h]
            calc ((k + 1 : ℕ) : ℝ) * (T / N) ≤ (N : ℝ) * (T / N) := by gcongr
              _ = T := mul_div_cancel₀ T hN_pos.ne'
          have htk_lt : tk < tk1 := by
            dsimp only [tk, tk1]; push_cast; linarith
          have hsub_Icc : Set.Icc tk tk1 ⊆ Set.Icc 0 T :=
            Set.Icc_subset_Icc htk_nn htk1_le
          have hv_sub : IntervalIntegrable v volume tk tk1 :=
            hv_int.mono_set (by
              rw [Set.uIcc_of_le htk_lt.le, Set.uIcc_of_le hT_pos.le]
              exact hsub_Icc)
          have hrep_sub : X tk1 - X tk = ∫ s in tk..tk1, v s := by
            have h1 := hrep tk1 (hsub_Icc (Set.right_mem_Icc.mpr htk_lt.le))
            have h2 := hrep tk (hsub_Icc (Set.left_mem_Icc.mpr htk_lt.le))
            have hint1 : IntervalIntegrable v volume 0 tk1 :=
              hv_int.mono_set (by
                rw [Set.uIcc_of_le (htk_nn.trans htk_lt.le), Set.uIcc_of_le hT_pos.le]
                exact Set.Icc_subset_Icc_right htk1_le)
            have hint2 : IntervalIntegrable v volume 0 tk :=
              hv_int.mono_set (by
                rw [Set.uIcc_of_le htk_nn, Set.uIcc_of_le hT_pos.le]
                exact Set.Icc_subset_Icc_right (htk_lt.le.trans htk1_le))
            rw [h1, h2]
            have hsub_int := intervalIntegral.integral_interval_sub_left hint1 hint2
            calc (X 0 + ∫ s in (0 : ℝ)..tk1, v s) - (X 0 + ∫ s in (0 : ℝ)..tk, v s)
                = (∫ s in (0 : ℝ)..tk1, v s) - ∫ s in (0 : ℝ)..tk, v s := by abel
              _ = ∫ s in tk..tk1, v s := hsub_int
          have hmem_sub : ∀ᵐ s ∂(volume.restrict (Set.Icc tk tk1)), v s ∈ C (X s) := by
            rw [ae_restrict_iff' measurableSet_Icc]
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hmem_pos] with s hs hsIcc
            exact hs (hsub_Icc hsIcc)
          have hX_near : ∀ s ∈ Set.Icc tk tk1, dist (X s) (X tk) ≤ η := by
            intro s hs
            have hdist_s : dist s tk < ρ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
              calc s - tk ≤ tk1 - tk := sub_le_sub_right hs.2 tk
                _ = h := by dsimp only [tk, tk1]; push_cast; ring
                _ < ρ := hh_lt
            exact (hρ s (hsub_Icc hs) tk (hsub_Icc (Set.left_mem_Icc.mpr htk_lt.le))
              hdist_s).le
          have htk1_tk : tk1 - tk = h := by dsimp only [tk, tk1]; push_cast; ring
          obtain ⟨q₀, hq₀, hwq₀⟩ := dist_average_mem_convexBody_le hC hη.le htk_lt hv_sub
            hrep_sub hmem_sub hX_near
          rw [htk1_tk] at hwq₀
          let w : EuclideanSpace ℝ (Fin d) := h⁻¹ • (X tk1 - X tk)
          let Y : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ X tk + (s * c) • w
          have hY0 : Y 0 = X tk := by simp [Y]
          have hYT : Y h' = X tk1 := by
            dsimp only [Y, h', w]
            rw [div_mul_cancel₀ h hc_pos.ne', smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul,
              add_sub_cancel]
          have hY_mem : ∀ s ∈ Set.Icc 0 h', c • w ∈ C (Y s) := by
            intro s hs
            have hsc_le : s * c ≤ h := by
              calc s * c ≤ h' * c := mul_le_mul_of_nonneg_right hs.2 hc_pos.le
                _ = h := div_mul_cancel₀ h hc_pos.ne'
            have hdist_Y : dist (Y s) (X tk) ≤ η := by
              dsimp only [Y, w]
              have hcoeff_nn : 0 ≤ s * c * h⁻¹ :=
                mul_nonneg (mul_nonneg hs.1 hc_pos.le) (inv_nonneg.mpr hh_pos.le)
              rw [dist_eq_norm, add_sub_cancel_left, smul_smul, norm_smul,
                Real.norm_of_nonneg hcoeff_nn, ← dist_eq_norm]
              have hsc_div_le : s * c * h⁻¹ ≤ 1 := by
                rw [← div_eq_mul_inv]
                exact (div_le_one hh_pos).mpr hsc_le
              have hdist_end : dist (X tk1) (X tk) ≤ η :=
                hX_near tk1 (Set.right_mem_Icc.mpr htk_lt.le)
              calc (s * c * h⁻¹) * dist (X tk1) (X tk) ≤ 1 * η :=
                    mul_le_mul hsc_div_le hdist_end dist_nonneg zero_le_one
                _ = η := one_mul η
            exact smul_mem_convexBody_of_dist_le hC hη hq₀ hwq₀ hdist_Y
          have hY_deriv : ∀ s : ℝ, HasDerivAt Y (c • w) s := fun s ↦ by
            have h1 : HasDerivAt (fun τ : ℝ ↦ (τ * c) • w) ((1 * c) • w) s :=
              ((hasDerivAt_id s).mul_const c).smul_const w
            rw [one_mul] at h1
            simpa only [Y] using h1.const_add (X tk)
          have hY_lip : LipschitzWith ‖c • w‖₊ Y := by
            refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
            have hdist : dist (Y s₁) (Y s₂) = (‖c • w‖₊ : ℝ) * dist s₁ s₂ := by
              dsimp only [Y]
              rw [dist_add_left, dist_eq_norm, ← sub_smul, ← sub_mul, mul_smul, norm_smul,
                Real.norm_eq_abs, coe_nnNorm, Real.dist_eq, mul_comm]
            exact hdist.le
          have hY_traj : IsControlTraj C (X tk) (X tk1) h' Y :=
            ⟨hh'_pos.le, hY0, hYT, hY_lip.continuous.continuousOn, ∅, fun _ ↦ c • w,
              fun s hs ↦ ⟨hY_deriv s, hY_mem s hs.1⟩, ⟨‖c • w‖₊, hY_lip.lipschitzOnWith⟩⟩
          have hcat := isControlTraj_concat hZ hY_traj
          exact ⟨_, by
            rw [show (↑(k + 1) : ℝ) * h' = ↑k * h' + h' by push_cast; ring]
            exact hcat⟩
      obtain ⟨Z, hZ⟩ := hind N le_rfl
      have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hN_pos.ne'
      have hNh' : (N : ℝ) * h' = T + ε₀ := by
        dsimp only [h']
        rw [hhc_eq]
        calc (N : ℝ) * (h * (1 + ε)) = ((N : ℝ) * h) * (1 + ε) := by ring
          _ = T * (1 + ε₀ / T) := by rw [hNh]
          _ = T + ε₀ := by field_simp [hT_pos.ne']
      rw [hX0, hNh, hXT, hNh'] at hZ
      exact geodesicDist_le_of_isControlTraj hZ
    exact le_antisymm hle2 hle1

end AbsolutelyContinuousEquivalence

end Papers.arxiv_2106_10663
