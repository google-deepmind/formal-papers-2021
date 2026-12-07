module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Khuri, Gilbert Weinstein, Sumio
   Yamada, "Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions",
   arXiv:2105.13260 (v2), https://arxiv.org/abs/2105.13260, DOI:
   https://doi.org/10.1103/PhysRevD.104.044063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13260.ConicalPropagation5D

/-!
# Propagation of Conical Singularities Across 5D Spherical and Ring Horizons (Sections 6.2–6.3)

Exact propagation of logarithmic angle defects across a spherical horizon rod (``) and a
ring horizon rod (``) in 5D Weyl–Papapetrou static vacuum spacetimes, plus the swapped
$(0, 1)/(0, 1)$ ring horizon corollary, deriving the pole $\alpha$-expansions and uniform vertical
slice decay directly from `IsWp5VacuumOn` and $C^1$ regularity via `PoleExpansions5D`.

## Main declarations

- **Spherical horizon propagation**: `wp5_defect_diff_across_sphericalHorizon`.
- **Ring horizon propagation**: `wp5_defect_diff_across_ringHorizon_10`,
  `wp5_defect_diff_across_ringHorizon_01`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 6.2 (``), Proposition `` (``):
  `wp5_defect_diff_across_sphericalHorizon`.
- Section 6.3, Proposition `` (``):
  `wp5_defect_diff_across_ringHorizon_10` and `wp5_defect_diff_across_ringHorizon_01`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter MeasureTheory Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Horizon Pole Limit Helpers -/

section HorizonPoleHelpers

private theorem tendsto_horizon_pole_upper {α f g err : ℝ × ℝ → ℝ} {a z c q δ : ℝ}
    (hδ : 0 < δ) (habs : |z - a| = δ) (hq1 : (z - a) / (2 * δ) = q)
    (hq2 : ((z - a) - δ) / (4 * δ) = q / 2 - 1 / 4)
    (hf : ContinuousAt f (0, z)) (hg : ContinuousAt g (0, z)) (herr : ContinuousAt err (0, z))
    (hα : ∀ᶠ p in 𝓝 (0, z), 0 < p.1 →
      α p = -(1 / 2) * Real.log (poleDist a p) +
        ((p.2 - a) / (2 * poleDist a p)) * (f p - f (0, a)) +
        (((p.2 - a) - poleDist a p) / (4 * poleDist a p)) * (g p - g (0, a)) + c + err p) :
    Tendsto (fun ρ ↦ α (ρ, z)) (𝓝[>] 0)
      (𝓝 (-(1 / 2) * Real.log δ + q * (f (0, z) - f (0, a)) +
        (q / 2 - 1 / 4) * (g (0, z) - g (0, a)) + c + err (0, z))) := by
  have hlog := (tendsto_log_poleDist_slice_5d (a := a) hδ habs).const_mul (-(1 / 2 : ℝ))
  have hf1 := tendsto_pole_quot_half_mul_5d (f := f) (a := a) (c := f (0, a)) hδ habs hq1 hf
  have hq2' : (poleDist a (0, z) - (z - a)) / (4 * δ) = -(q / 2 - 1 / 4) := by
    rw [poleDist_zero_fst, habs]
    field_simp [hδ.ne'] at hq2 ⊢
    linarith
  have hf2 := (tendsto_pole_quot_sub_5d (f := g) (a := a) (c := g (0, a)) hδ habs hq2' hg).neg
  have ht := ((((hlog.add hf1).add hf2).add (tendsto_const_nhds (x := c))).add
    (tendsto_slice_at_zero_5d herr))
  have hlim : -(1 / 2) * Real.log δ + q * (f (0, z) - f (0, a)) +
      -(-(q / 2 - 1 / 4) * (g (0, z) - g (0, a))) + c + err (0, z) =
      -(1 / 2) * Real.log δ + q * (f (0, z) - f (0, a)) +
        (q / 2 - 1 / 4) * (g (0, z) - g (0, a)) + c + err (0, z) := by ring
  rw [hlim] at ht
  refine ht.congr' ?_
  have ht_slice : Tendsto (fun ρ : ℝ ↦ (ρ, z)) (𝓝[>] 0) (𝓝 (0, z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.prodMk continuous_const : Continuous fun ρ : ℝ ↦ (ρ, z)).tendsto 0)
  filter_upwards [self_mem_nhdsWithin, ht_slice.eventually hα] with ρ hρ hp
  rw [hp hρ]; ring

private theorem tendsto_horizon_pole_lower {α f g err : ℝ × ℝ → ℝ} {a z c q δ : ℝ}
    (hδ : 0 < δ) (habs : |z - a| = δ) (hq1 : (z - a) / (2 * δ) = q)
    (hq2 : ((z - a) + δ) / (4 * δ) = q / 2 + 1 / 4)
    (hf : ContinuousAt f (0, z)) (hg : ContinuousAt g (0, z)) (herr : ContinuousAt err (0, z))
    (hα : ∀ᶠ p in 𝓝 (0, z), 0 < p.1 →
      α p = -(1 / 2) * Real.log (poleDist a p) -
        ((p.2 - a) / (2 * poleDist a p)) * (f p - f (0, a)) -
        (((p.2 - a) + poleDist a p) / (4 * poleDist a p)) * (g p - g (0, a)) + c + err p) :
    Tendsto (fun ρ ↦ α (ρ, z)) (𝓝[>] 0)
      (𝓝 (-(1 / 2) * Real.log δ - q * (f (0, z) - f (0, a)) -
        (q / 2 + 1 / 4) * (g (0, z) - g (0, a)) + c + err (0, z))) := by
  have hlog := (tendsto_log_poleDist_slice_5d (a := a) hδ habs).const_mul (-(1 / 2 : ℝ))
  have hf1 := tendsto_pole_quot_half_mul_5d (f := f) (a := a) (c := f (0, a)) hδ habs hq1 hf
  have hq2' : (poleDist a (0, z) + (z - a)) / (4 * δ) = q / 2 + 1 / 4 := by
    rw [poleDist_zero_fst, habs]
    field_simp [hδ.ne'] at hq2 ⊢
    linarith
  have hf2 := tendsto_pole_quot_add_5d (f := g) (a := a) (c := g (0, a)) hδ habs hq2' hg
  have ht := ((((hlog.sub hf1).sub hf2).add (tendsto_const_nhds (x := c))).add
    (tendsto_slice_at_zero_5d herr))
  refine ht.congr' ?_
  have ht_slice : Tendsto (fun ρ : ℝ ↦ (ρ, z)) (𝓝[>] 0) (𝓝 (0, z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.prodMk continuous_const : Continuous fun ρ : ℝ ↦ (ρ, z)).tendsto 0)
  filter_upwards [self_mem_nhdsWithin, ht_slice.eventually hα] with ρ hρ hp
  rw [hp hρ]; ring

private theorem tendsto_horizon_axis_ray {w ray f : ℝ × ℝ → ℝ} {z L : ℝ}
    (hray : Tendsto (fun ρ ↦ ray (ρ, z) - 2 * Real.log ρ) (𝓝[>] 0) (𝓝 L))
    (hf : ContinuousAt f (0, z))
    (hw : ∀ᶠ p in 𝓝 (0, z), 0 < p.1 → w p = ray p + f p) :
    Tendsto (fun ρ ↦ w (ρ, z) - 2 * Real.log ρ) (𝓝[>] 0) (𝓝 (L + f (0, z))) := by
  have ht_slice : Tendsto (fun ρ : ℝ ↦ (ρ, z)) (𝓝[>] 0) (𝓝 (0, z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.prodMk continuous_const : Continuous fun ρ : ℝ ↦ (ρ, z)).tendsto 0)
  refine (hray.add (tendsto_slice_at_zero_5d hf)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht_slice.eventually hw] with ρ hρ hp
  rw [hp hρ]; ring

private theorem tendsto_horizon_interior_ray {w ray f : ℝ × ℝ → ℝ} {z L : ℝ}
    (hray : Tendsto (fun ρ ↦ ray (ρ, z)) (𝓝[>] 0) (𝓝 L))
    (hf : ContinuousAt f (0, z))
    (hw : ∀ᶠ p in 𝓝 (0, z), 0 < p.1 → w p = ray p + f p) :
    Tendsto (fun ρ ↦ w (ρ, z)) (𝓝[>] 0) (𝓝 (L + f (0, z))) := by
  have ht_slice : Tendsto (fun ρ : ℝ ↦ (ρ, z)) (𝓝[>] 0) (𝓝 (0, z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.prodMk continuous_const : Continuous fun ρ : ℝ ↦ (ρ, z)).tendsto 0)
  refine (hray.add (tendsto_slice_at_zero_5d hf)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht_slice.eventually hw] with ρ hρ hp
  exact (hp hρ).symm

end HorizonPoleHelpers

/-! ### 2. Propagation Across a Spherical Horizon (Section 6.2) -/

section SphericalHorizonPropagation

private theorem wp5_defect_diff_across_sphericalHorizon_of_exp {u v α uHatN vHatS : ℝ × ℝ → ℝ}
    {z_s z_n z₁ z₂ b₁ b₂ : ℝ} (hz₂ : z₂ < z_s) (hsn : z_s < z_n) (hz₁ : z_n < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hb₁ : ∀ z ∈ Ioo z_n z₁, HasWp5LogAngleDefect10At u α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_s, HasWp5LogAngleDefect01At v α z b₂)
    (huN_cont : ∃ U ∈ 𝓝 (0, z_n), ContinuousOn uHatN U)
    (hvS_cont : ∃ V ∈ 𝓝 (0, z_s), ContinuousOn vHatS V)
    (hvN_cont : ∃ U ∈ 𝓝 (0, z_n), ContinuousOn v U)
    (huS_cont : ∃ V ∈ 𝓝 (0, z_s), ContinuousOn u V)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = upperRayGreen z_n p + uHatN p)
    (hvS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → v p = lowerRayGreen z_s p + vHatS p)
    (hαN_exp : ∃ c_n : ℝ, ∃ errN : ℝ × ℝ → ℝ, (∃ U ∈ 𝓝 (0, z_n), ContinuousOn errN U) ∧
      ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_n p) +
          ((p.2 - z_n) / (2 * poleDist z_n p)) * (uHatN p - uHatN (0, z_n)) +
          (((p.2 - z_n) - poleDist z_n p) / (4 * poleDist z_n p)) * (v p - v (0, z_n)) +
          c_n + errN p)
    (hαS_exp : ∃ c_s : ℝ, ∃ errS : ℝ × ℝ → ℝ, (∃ V ∈ 𝓝 (0, z_s), ContinuousOn errS V) ∧
      ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_s p) -
          ((p.2 - z_s) / (2 * poleDist z_s p)) * (vHatS p - vHatS (0, z_s)) -
          (((p.2 - z_s) + poleDist z_s p) / (4 * poleDist z_s p)) * (u p - u (0, z_s)) +
          c_s + errS p)
    (h_unif : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ρ * (2 * partialRho u (ρ, z) * partialZ u (ρ, z) +
          2 * partialRho v (ρ, z) * partialZ v (ρ, z) +
          partialRho u (ρ, z) * partialZ v (ρ, z) +
          partialZ u (ρ, z) * partialRho v (ρ, z))| ≤ E ρ) :
    b₁ - b₂ = vHatS (0, z_s) - uHatN (0, z_n) + (1 / 2) * (u (0, z_s) - v (0, z_n)) := by
  obtain ⟨U_uN, hU_uN, huN_on⟩ := huN_cont
  obtain ⟨V_vS, hV_vS, hvS_on⟩ := hvS_cont
  obtain ⟨U_vN, hU_vN, hvN_on⟩ := hvN_cont
  obtain ⟨V_uS, hV_uS, huS_on⟩ := huS_cont
  obtain ⟨c_n, errN, ⟨U_eN, hU_eN, heN_on⟩, hαN⟩ := hαN_exp
  obtain ⟨c_s, errS, ⟨V_eS, hV_eS, heS_on⟩, hαS⟩ := hαS_exp
  have htNp := tendsto_zero_add_5d z_n
  have htNm := tendsto_zero_sub_5d z_n
  have htSm := tendsto_zero_sub_5d z_s
  have htSp := tendsto_zero_add_5d z_s
  have hev_ax : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z_n + ε ∈ Ioo z_n z₁ ∧ z_s - ε ∈ Ioo z₂ z_s ∧ z_s + ε < z_n - ε := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (sub_pos.mpr hz₁),
      Ioo_mem_nhdsGT (sub_pos.mpr hz₂), Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hsn))] with
      ε hε h1 h2 h3
    exact ⟨⟨by linarith [hε.out], by linarith [h1.2]⟩,
      ⟨by linarith [h2.2], by linarith [hε.out]⟩, by linarith [h3.2]⟩
  have h_id_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      b₁ - b₂ =
        (1 / 2) * (vHatS (0, z_s - ε) - uHatN (0, z_n + ε)) +
          ((1 / 2) * (uHatN (0, z_n + ε) - uHatN (0, z_n)) +
            (1 / 2) * (uHatN (0, z_n - ε) - uHatN (0, z_n)) +
            (1 / 2) * (v (0, z_n - ε) - v (0, z_n)) +
            (errN (0, z_n + ε) - errN (0, z_n - ε))) +
          (1 / 2) * ((u (0, z_s + ε) + vHatS (0, z_s + ε)) -
            (uHatN (0, z_n - ε) + v (0, z_n - ε))) -
          ((1 / 2) * (vHatS (0, z_s + ε) - vHatS (0, z_s)) +
            (1 / 2) * (vHatS (0, z_s - ε) - vHatS (0, z_s)) +
            (1 / 2) * (u (0, z_s + ε) - u (0, z_s)) +
            (errS (0, z_s - ε) - errS (0, z_s + ε))) := by
    filter_upwards [self_mem_nhdsWithin, hev_ax, h_unif,
      htNp.eventually (continuousAt_slice_of_continuousOn_5d hU_uN huN_on),
      htNm.eventually (continuousAt_slice_of_continuousOn_5d hU_uN huN_on),
      htSm.eventually (continuousAt_slice_of_continuousOn_5d hV_vS hvS_on),
      htSp.eventually (continuousAt_slice_of_continuousOn_5d hV_vS hvS_on),
      htNp.eventually (continuousAt_slice_of_continuousOn_5d hU_vN hvN_on),
      htNm.eventually (continuousAt_slice_of_continuousOn_5d hU_vN hvN_on),
      htSm.eventually (continuousAt_slice_of_continuousOn_5d hV_uS huS_on),
      htSp.eventually (continuousAt_slice_of_continuousOn_5d hV_uS huS_on),
      htNp.eventually (continuousAt_slice_of_continuousOn_5d hU_eN heN_on),
      htNm.eventually (continuousAt_slice_of_continuousOn_5d hU_eN heN_on),
      htSm.eventually (continuousAt_slice_of_continuousOn_5d hV_eS heS_on),
      htSp.eventually (continuousAt_slice_of_continuousOn_5d hV_eS heS_on),
      htNp.eventually (eventually_eventually_nhds.mpr huN_eq),
      htNm.eventually (eventually_eventually_nhds.mpr huN_eq),
      htSm.eventually (eventually_eventually_nhds.mpr hvS_eq),
      htSp.eventually (eventually_eventually_nhds.mpr hvS_eq),
      htNp.eventually (eventually_eventually_nhds.mpr hαN),
      htNm.eventually (eventually_eventually_nhds.mpr hαN),
      htSm.eventually (eventually_eventually_nhds.mpr hαS),
      htSp.eventually (eventually_eventually_nhds.mpr hαS)] with
      ε hε ⟨h1, h2, h3⟩ hE huNc huNc' hvSc hvSc' hvNc hvNc' huSc huSc'
      heNc heNc' heSc heSc' huNp huNm hvSm hvSp hαNp hαNm hαSm hαSp
    have habs_p : ∀ a : ℝ, |(a + ε) - a| = ε := fun a ↦ by
      rw [add_sub_cancel_left, abs_of_pos hε]
    have habs_m : ∀ a : ℝ, |(a - ε) - a| = ε := fun a ↦ by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
    have h_uBarN := tendsto_horizon_axis_ray
      (tendsto_upperRayGreen_sub_two_log_nhdsWithin_zero_5d (z₀ := z_n) hε) huNc huNp
    have h_vBarS := tendsto_horizon_axis_ray
      (tendsto_lowerRayGreen_sub_two_log_nhdsWithin_zero_5d (z₀ := z_s) hε) hvSc hvSm
    have h_uN_m := tendsto_horizon_interior_ray
      (by have h := tendsto_upperRayGreen_nhdsWithin_zero_of_lt (b := z_n) (z := z_n - ε)
            (by linarith [hε.out])
          rwa [show z_n - (z_n - ε) = ε by ring] at h)
      huNc' huNm
    have h_vS_p := tendsto_horizon_interior_ray
      (by have h := tendsto_lowerRayGreen_nhdsWithin_zero_of_gt (a := z_s) (z := z_s + ε)
            (by linarith [hε.out])
          rwa [show (z_s + ε) - z_s = ε by ring] at h)
      hvSc' hvSp
    have h_uvNm := h_uN_m.add (tendsto_slice_at_zero_5d hvNc')
    have h_uvSp := (tendsto_slice_at_zero_5d huSc').add h_vS_p
    have h_αNp := tendsto_horizon_pole_upper (a := z_n) (c := c_n) (q := 1 / 2) hε (habs_p z_n)
      (by field_simp [hε.ne']; ring) (by field_simp [hε.ne']; ring) huNc hvNc heNc hαNp
    have h_αNm := tendsto_horizon_pole_upper (a := z_n) (c := c_n) (q := -(1 / 2)) hε (habs_m z_n)
      (by field_simp [hε.ne']; ring) (by field_simp [hε.ne']; ring) huNc' hvNc' heNc' hαNm
    have h_αSm := tendsto_horizon_pole_lower (a := z_s) (c := c_s) (q := -(1 / 2)) hε (habs_m z_s)
      (by field_simp [hε.ne']; ring) (by field_simp [hε.ne']; ring) hvSc huSc heSc hαSm
    have h_αSp := tendsto_horizon_pole_lower (a := z_s) (c := c_s) (q := 1 / 2) hε (habs_p z_s)
      (by field_simp [hε.ne']; ring) (by field_simp [hε.ne']; ring) hvSc' huSc' heSc' hαSp
    have hb1_eq : b₁ =
        (-(1 / 2) * Real.log ε + (1 / 2) * (uHatN (0, z_n + ε) - uHatN (0, z_n)) +
          (1 / 2 / 2 - 1 / 4) * (v (0, z_n + ε) - v (0, z_n)) + c_n + errN (0, z_n + ε)) -
          (1 / 2) * (-Real.log (2 * ε) + uHatN (0, z_n + ε)) := by
      have hdef := (hasWp5LogAngleDefect10At_iff _ _ _ _).mp (hb₁ (z_n + ε) h1)
      have hdef' : Tendsto (fun ρ ↦ wp5AngleDefectExpr10 u α (ρ, z_n + ε)) (𝓝[>] 0)
          (𝓝 ((-(1 / 2) * Real.log ε + (1 / 2) * (uHatN (0, z_n + ε) - uHatN (0, z_n)) +
            (1 / 2 / 2 - 1 / 4) * (v (0, z_n + ε) - v (0, z_n)) + c_n + errN (0, z_n + ε)) -
            (1 / 2) * (-Real.log (2 * ε) + uHatN (0, z_n + ε)))) := by
        refine (h_αNp.sub (h_uBarN.const_mul (1 / 2 : ℝ))).congr' ?_
        filter_upwards with ρ; rw [wp5AngleDefectExpr10_def]; ring
      exact tendsto_nhds_unique hdef hdef'
    have hb2_eq : b₂ =
        (-(1 / 2) * Real.log ε - -(1 / 2) * (vHatS (0, z_s - ε) - vHatS (0, z_s)) -
          (-(1 / 2) / 2 + 1 / 4) * (u (0, z_s - ε) - u (0, z_s)) + c_s + errS (0, z_s - ε)) -
          (1 / 2) * (-Real.log (2 * ε) + vHatS (0, z_s - ε)) := by
      have hdef := (hasWp5LogAngleDefect01At_iff _ _ _ _).mp (hb₂ (z_s - ε) h2)
      have hdef' : Tendsto (fun ρ ↦ wp5AngleDefectExpr01 v α (ρ, z_s - ε)) (𝓝[>] 0)
          (𝓝 ((-(1 / 2) * Real.log ε - -(1 / 2) * (vHatS (0, z_s - ε) - vHatS (0, z_s)) -
            (-(1 / 2) / 2 + 1 / 4) * (u (0, z_s - ε) - u (0, z_s)) + c_s + errS (0, z_s - ε)) -
            (1 / 2) * (-Real.log (2 * ε) + vHatS (0, z_s - ε)))) := by
        refine (h_αSm.sub (h_vBarS.const_mul (1 / 2 : ℝ))).congr' ?_
        filter_upwards with ρ; rw [wp5AngleDefectExpr01_def]; ring
      exact tendsto_nhds_unique hdef hdef'
    have h_horiz := alpha_sub_horizon_eq_of_wp5Vacuum hvac h3.le h_αNm h_αSp h_uvNm h_uvSp hE
    rw [hb1_eq, hb2_eq]
    have h_sub_alg :
        ((-(1 / 2) * Real.log ε + (1 / 2) * (uHatN (0, z_n + ε) - uHatN (0, z_n)) +
          (1 / 2 / 2 - 1 / 4) * (v (0, z_n + ε) - v (0, z_n)) + c_n + errN (0, z_n + ε)) -
          (1 / 2) * (-Real.log (2 * ε) + uHatN (0, z_n + ε))) -
        ((-(1 / 2) * Real.log ε - -(1 / 2) * (vHatS (0, z_s - ε) - vHatS (0, z_s)) -
          (-(1 / 2) / 2 + 1 / 4) * (u (0, z_s - ε) - u (0, z_s)) + c_s + errS (0, z_s - ε)) -
          (1 / 2) * (-Real.log (2 * ε) + vHatS (0, z_s - ε))) =
        (1 / 2) * (vHatS (0, z_s - ε) - uHatN (0, z_n + ε)) +
          ((-(1 / 2) * Real.log ε + (1 / 2) * (uHatN (0, z_n + ε) - uHatN (0, z_n)) +
              c_n + errN (0, z_n + ε)) -
            (-(1 / 2) * Real.log ε + -(1 / 2) * (uHatN (0, z_n - ε) - uHatN (0, z_n)) +
              (-(1 / 2) / 2 - 1 / 4) * (v (0, z_n - ε) - v (0, z_n)) + c_n + errN (0, z_n - ε))) +
          ((-(1 / 2) * Real.log ε + -(1 / 2) * (uHatN (0, z_n - ε) - uHatN (0, z_n)) +
              (-(1 / 2) / 2 - 1 / 4) * (v (0, z_n - ε) - v (0, z_n)) + c_n + errN (0, z_n - ε)) -
            (-(1 / 2) * Real.log ε - (1 / 2) * (vHatS (0, z_s + ε) - vHatS (0, z_s)) -
              (1 / 2 / 2 + 1 / 4) * (u (0, z_s + ε) - u (0, z_s)) + c_s + errS (0, z_s + ε))) +
          ((-(1 / 2) * Real.log ε - (1 / 2) * (vHatS (0, z_s + ε) - vHatS (0, z_s)) -
              (1 / 2 / 2 + 1 / 4) * (u (0, z_s + ε) - u (0, z_s)) + c_s + errS (0, z_s + ε)) -
            (-(1 / 2) * Real.log ε - -(1 / 2) * (vHatS (0, z_s - ε) - vHatS (0, z_s)) +
              c_s + errS (0, z_s - ε))) := by ring
    rw [h_sub_alg, h_horiz]; ring
  have h_uN0 := (huN_on (0, z_n) (mem_of_mem_nhds hU_uN)).continuousAt hU_uN
  have h_vS0 := (hvS_on (0, z_s) (mem_of_mem_nhds hV_vS)).continuousAt hV_vS
  have h_vN0 := (hvN_on (0, z_n) (mem_of_mem_nhds hU_vN)).continuousAt hU_vN
  have h_uS0 := (huS_on (0, z_s) (mem_of_mem_nhds hV_uS)).continuousAt hV_uS
  have h_eN0 := (heN_on (0, z_n) (mem_of_mem_nhds hU_eN)).continuousAt hU_eN
  have h_eS0 := (heS_on (0, z_s) (mem_of_mem_nhds hV_eS)).continuousAt hV_eS
  have h_p1 := ((h_vS0.tendsto.comp htSm).sub (h_uN0.tendsto.comp htNp)).const_mul (1 / 2 : ℝ)
  have h_p2 :=
    ((((((h_uN0.tendsto.comp htNp).sub (tendsto_const_nhds (x := uHatN (0, z_n)))).const_mul
          (1 / 2 : ℝ)).add
        (((h_uN0.tendsto.comp htNm).sub (tendsto_const_nhds (x := uHatN (0, z_n)))).const_mul
          (1 / 2 : ℝ))).add
      (((h_vN0.tendsto.comp htNm).sub (tendsto_const_nhds (x := v (0, z_n)))).const_mul
        (1 / 2 : ℝ))).add
    ((h_eN0.tendsto.comp htNp).sub (h_eN0.tendsto.comp htNm)))
  have h_p3 := (((h_uS0.tendsto.comp htSp).add (h_vS0.tendsto.comp htSp)).sub
    ((h_uN0.tendsto.comp htNm).add (h_vN0.tendsto.comp htNm))).const_mul (1 / 2 : ℝ)
  have h_p4 :=
    ((((((h_vS0.tendsto.comp htSp).sub (tendsto_const_nhds (x := vHatS (0, z_s)))).const_mul
          (1 / 2 : ℝ)).add
        (((h_vS0.tendsto.comp htSm).sub (tendsto_const_nhds (x := vHatS (0, z_s)))).const_mul
          (1 / 2 : ℝ))).add
      (((h_uS0.tendsto.comp htSp).sub (tendsto_const_nhds (x := u (0, z_s)))).const_mul
        (1 / 2 : ℝ))).add
    ((h_eS0.tendsto.comp htSm).sub (h_eS0.tendsto.comp htSp)))
  have h_tot := ((h_p1.add h_p2).add h_p3).sub h_p4
  dsimp only [Function.comp_def] at h_tot
  rw [show (1 / 2) * (vHatS (0, z_s) - uHatN (0, z_n)) +
      ((1 / 2) * (uHatN (0, z_n) - uHatN (0, z_n)) +
        (1 / 2) * (uHatN (0, z_n) - uHatN (0, z_n)) +
        (1 / 2) * (v (0, z_n) - v (0, z_n)) + (errN (0, z_n) - errN (0, z_n))) +
      (1 / 2) * (u (0, z_s) + vHatS (0, z_s) - (uHatN (0, z_n) + v (0, z_n))) -
      ((1 / 2) * (vHatS (0, z_s) - vHatS (0, z_s)) +
        (1 / 2) * (vHatS (0, z_s) - vHatS (0, z_s)) +
        (1 / 2) * (u (0, z_s) - u (0, z_s)) + (errS (0, z_s) - errS (0, z_s))) =
      vHatS (0, z_s) - uHatN (0, z_n) + (1 / 2) * (u (0, z_s) - v (0, z_n)) by ring] at h_tot
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' h_id_ev) h_tot

/-- Propagation of conical singularities across a 5D spherical horizon rod $(z_s, z_n)$ lying
between a $(1, 0)$ north axis rod $\Gamma_1 = (z_n, z_1)$ (logarithmic angle defect $b_1$) and a
$(0, 1)$ south axis rod $\Gamma_2 = (z_2, z_s)$ (logarithmic angle defect $b_2$):
given a 5D vacuum solution $(u, v, \alpha)$ on `meridionalHalfPlane`, $C^1$ pole expansions
$u = G_{\{z > z_n\}} + \hat{u}_n$ near $N = (0, z_n)$ and $v = G_{\{z < z_s\}} + \hat{v}_s$ near
$S = (0, z_s)$, $C^1$ regularity of $v$ near $N$, $u$ near $S$, and $(u, v)$ on an open
neighborhood of $\{0\} \times (z_s, z_n)$, deriving the pole $\alpha$-expansions and uniform rod
decay via `PoleExpansions5D`, the difference of logarithmic angle defects is
$$b_1 - b_2 = \hat{v}_s(0, z_s) - \hat{u}_n(0, z_n) + \frac{1}{2}(u(0, z_s) - v(0, z_n)).$$ -/
theorem wp5_defect_diff_across_sphericalHorizon {u v α uHatN vHatS : ℝ × ℝ → ℝ}
    {z_s z_n z₁ z₂ b₁ b₂ : ℝ} (hz₂ : z₂ < z_s) (hsn : z_s < z_n) (hz₁ : z_n < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hb₁ : ∀ z ∈ Ioo z_n z₁, HasWp5LogAngleDefect10At u α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_s, HasWp5LogAngleDefect01At v α z b₂)
    (huN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 uHatN U)
    (hvS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 vHatS V)
    (hvN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 v U)
    (huS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 u V)
    (hrod_cd : ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) ∧
      ContDiffOn ℝ 1 u W ∧ ContDiffOn ℝ 1 v W)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = upperRayGreen z_n p + uHatN p)
    (hvS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → v p = lowerRayGreen z_s p + vHatS p) :
    b₁ - b₂ = vHatS (0, z_s) - uHatN (0, z_n) + (1 / 2) * (u (0, z_s) - v (0, z_n)) := by
  obtain ⟨U_uN, hU_uN, huN⟩ := huN_cd
  obtain ⟨V_vS, hV_vS, hvS⟩ := hvS_cd
  obtain ⟨U_vN, hU_vN, hvN⟩ := hvN_cd
  obtain ⟨V_uS, hV_uS, huS⟩ := huS_cd
  obtain ⟨W, hW, hW_sub, hu_W, hv_W⟩ := hrod_cd
  exact wp5_defect_diff_across_sphericalHorizon_of_exp hz₂ hsn hz₁ hvac hb₁ hb₂
    ⟨U_uN, hU_uN, huN.continuousOn⟩ ⟨V_vS, hV_vS, hvS.continuousOn⟩
    ⟨U_vN, hU_vN, hvN.continuousOn⟩ ⟨V_uS, hV_uS, huS.continuousOn⟩ huN_eq hvS_eq
    (wp5_alpha_expansion_horizon_north hvac hU_uN hU_vN huN hvN huN_eq)
    (wp5_alpha_expansion_horizon_south hvac.swap hV_vS hV_uS hvS huS hvS_eq)
    (wp5_unif_rod_decay_of_contDiffOn hW hW_sub hu_W hv_W)

end SphericalHorizonPropagation

/-! ### 3. Propagation Across a Ring Horizon (Section 6.3) -/

section RingHorizonPropagation

private theorem wp5_defect_diff_across_ringHorizon_10_of_exp {u v α uHatN uHatS : ℝ × ℝ → ℝ}
    {z_s z_n z₁ z₂ b₁ b₂ : ℝ} (hz₂ : z₂ < z_s) (hsn : z_s < z_n) (hz₁ : z_n < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hb₁ : ∀ z ∈ Ioo z_n z₁, HasWp5LogAngleDefect10At u α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_s, HasWp5LogAngleDefect10At u α z b₂)
    (huN_cont : ∃ U ∈ 𝓝 (0, z_n), ContinuousOn uHatN U)
    (huS_cont : ∃ V ∈ 𝓝 (0, z_s), ContinuousOn uHatS V)
    (hvN_cont : ∃ U ∈ 𝓝 (0, z_n), ContinuousOn v U)
    (hvS_cont : ∃ V ∈ 𝓝 (0, z_s), ContinuousOn v V)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = upperRayGreen z_n p + uHatN p)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = lowerRayGreen z_s p + uHatS p)
    (hαN_exp : ∃ c_n : ℝ, ∃ errN : ℝ × ℝ → ℝ, (∃ U ∈ 𝓝 (0, z_n), ContinuousOn errN U) ∧
      ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_n p) +
          ((p.2 - z_n) / (2 * poleDist z_n p)) * (uHatN p - uHatN (0, z_n)) +
          (((p.2 - z_n) - poleDist z_n p) / (4 * poleDist z_n p)) * (v p - v (0, z_n)) +
          c_n + errN p)
    (hαS_exp : ∃ c_s : ℝ, ∃ errS : ℝ × ℝ → ℝ, (∃ V ∈ 𝓝 (0, z_s), ContinuousOn errS V) ∧
      ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_s p) -
          ((p.2 - z_s) / (2 * poleDist z_s p)) * (uHatS p - uHatS (0, z_s)) -
          (((p.2 - z_s) + poleDist z_s p) / (4 * poleDist z_s p)) * (v p - v (0, z_s)) +
          c_s + errS p)
    (h_unif : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ρ * (2 * partialRho u (ρ, z) * partialZ u (ρ, z) +
          2 * partialRho v (ρ, z) * partialZ v (ρ, z) +
          partialRho u (ρ, z) * partialZ v (ρ, z) +
          partialZ u (ρ, z) * partialRho v (ρ, z))| ≤ E ρ) :
    b₁ - b₂ = uHatS (0, z_s) - uHatN (0, z_n) + (1 / 2) * (v (0, z_s) - v (0, z_n)) := by
  obtain ⟨U_uN, hU_uN, huN_on⟩ := huN_cont
  obtain ⟨V_uS, hV_uS, huS_on⟩ := huS_cont
  obtain ⟨U_vN, hU_vN, hvN_on⟩ := hvN_cont
  obtain ⟨V_vS, hV_vS, hvS_on⟩ := hvS_cont
  obtain ⟨c_n, errN, ⟨U_eN, hU_eN, heN_on⟩, hαN⟩ := hαN_exp
  obtain ⟨c_s, errS, ⟨V_eS, hV_eS, heS_on⟩, hαS⟩ := hαS_exp
  have htNp := tendsto_zero_add_5d z_n
  have htNm := tendsto_zero_sub_5d z_n
  have htSm := tendsto_zero_sub_5d z_s
  have htSp := tendsto_zero_add_5d z_s
  have hev_ax : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z_n + ε ∈ Ioo z_n z₁ ∧ z_s - ε ∈ Ioo z₂ z_s ∧ z_s + ε < z_n - ε := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (sub_pos.mpr hz₁),
      Ioo_mem_nhdsGT (sub_pos.mpr hz₂), Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hsn))] with
      ε hε h1 h2 h3
    exact ⟨⟨by linarith [hε.out], by linarith [h1.2]⟩,
      ⟨by linarith [h2.2], by linarith [hε.out]⟩, by linarith [h3.2]⟩
  have h_id_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      b₁ - b₂ =
        (1 / 2) * (uHatS (0, z_s - ε) - uHatN (0, z_n + ε)) +
          ((1 / 2) * (uHatN (0, z_n + ε) - uHatN (0, z_n)) +
            (1 / 2) * (uHatN (0, z_n - ε) - uHatN (0, z_n)) +
            (1 / 2) * (v (0, z_n - ε) - v (0, z_n)) +
            (errN (0, z_n + ε) - errN (0, z_n - ε))) +
          (1 / 2) * ((uHatS (0, z_s + ε) + v (0, z_s + ε)) -
            (uHatN (0, z_n - ε) + v (0, z_n - ε))) -
          ((1 / 2) * (uHatS (0, z_s + ε) - uHatS (0, z_s)) +
            (1 / 2) * (uHatS (0, z_s - ε) - uHatS (0, z_s)) +
            (1 / 2) * (v (0, z_s + ε) - v (0, z_s)) +
            (errS (0, z_s - ε) - errS (0, z_s + ε))) := by
    filter_upwards [self_mem_nhdsWithin, hev_ax, h_unif,
      htNp.eventually (continuousAt_slice_of_continuousOn_5d hU_uN huN_on),
      htNm.eventually (continuousAt_slice_of_continuousOn_5d hU_uN huN_on),
      htSm.eventually (continuousAt_slice_of_continuousOn_5d hV_uS huS_on),
      htSp.eventually (continuousAt_slice_of_continuousOn_5d hV_uS huS_on),
      htNp.eventually (continuousAt_slice_of_continuousOn_5d hU_vN hvN_on),
      htNm.eventually (continuousAt_slice_of_continuousOn_5d hU_vN hvN_on),
      htSm.eventually (continuousAt_slice_of_continuousOn_5d hV_vS hvS_on),
      htSp.eventually (continuousAt_slice_of_continuousOn_5d hV_vS hvS_on),
      htNp.eventually (continuousAt_slice_of_continuousOn_5d hU_eN heN_on),
      htNm.eventually (continuousAt_slice_of_continuousOn_5d hU_eN heN_on),
      htSm.eventually (continuousAt_slice_of_continuousOn_5d hV_eS heS_on),
      htSp.eventually (continuousAt_slice_of_continuousOn_5d hV_eS heS_on),
      htNp.eventually (eventually_eventually_nhds.mpr huN_eq),
      htNm.eventually (eventually_eventually_nhds.mpr huN_eq),
      htSm.eventually (eventually_eventually_nhds.mpr huS_eq),
      htSp.eventually (eventually_eventually_nhds.mpr huS_eq),
      htNp.eventually (eventually_eventually_nhds.mpr hαN),
      htNm.eventually (eventually_eventually_nhds.mpr hαN),
      htSm.eventually (eventually_eventually_nhds.mpr hαS),
      htSp.eventually (eventually_eventually_nhds.mpr hαS)] with
      ε hε ⟨h1, h2, h3⟩ hE huNc huNc' huSc huSc' hvNc hvNc' hvSc hvSc'
      heNc heNc' heSc heSc' huNp huNm huSm huSp hαNp hαNm hαSm hαSp
    have habs_p : ∀ a : ℝ, |(a + ε) - a| = ε := fun a ↦ by
      rw [add_sub_cancel_left, abs_of_pos hε]
    have habs_m : ∀ a : ℝ, |(a - ε) - a| = ε := fun a ↦ by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
    have h_uBarN := tendsto_horizon_axis_ray
      (tendsto_upperRayGreen_sub_two_log_nhdsWithin_zero_5d (z₀ := z_n) hε) huNc huNp
    have h_uBarS := tendsto_horizon_axis_ray
      (tendsto_lowerRayGreen_sub_two_log_nhdsWithin_zero_5d (z₀ := z_s) hε) huSc huSm
    have h_uN_m := tendsto_horizon_interior_ray
      (by have h := tendsto_upperRayGreen_nhdsWithin_zero_of_lt (b := z_n) (z := z_n - ε)
            (by linarith [hε.out])
          rwa [show z_n - (z_n - ε) = ε by ring] at h)
      huNc' huNm
    have h_uS_p := tendsto_horizon_interior_ray
      (by have h := tendsto_lowerRayGreen_nhdsWithin_zero_of_gt (a := z_s) (z := z_s + ε)
            (by linarith [hε.out])
          rwa [show (z_s + ε) - z_s = ε by ring] at h)
      huSc' huSp
    have h_uvNm := h_uN_m.add (tendsto_slice_at_zero_5d hvNc')
    have h_uvSp := h_uS_p.add (tendsto_slice_at_zero_5d hvSc')
    have h_αNp := tendsto_horizon_pole_upper (a := z_n) (c := c_n) (q := 1 / 2) hε (habs_p z_n)
      (by field_simp [hε.ne']; ring) (by field_simp [hε.ne']; ring) huNc hvNc heNc hαNp
    have h_αNm := tendsto_horizon_pole_upper (a := z_n) (c := c_n) (q := -(1 / 2)) hε (habs_m z_n)
      (by field_simp [hε.ne']; ring) (by field_simp [hε.ne']; ring) huNc' hvNc' heNc' hαNm
    have h_αSm := tendsto_horizon_pole_lower (a := z_s) (c := c_s) (q := -(1 / 2)) hε (habs_m z_s)
      (by field_simp [hε.ne']; ring) (by field_simp [hε.ne']; ring) huSc hvSc heSc hαSm
    have h_αSp := tendsto_horizon_pole_lower (a := z_s) (c := c_s) (q := 1 / 2) hε (habs_p z_s)
      (by field_simp [hε.ne']; ring) (by field_simp [hε.ne']; ring) huSc' hvSc' heSc' hαSp
    have hb1_eq : b₁ =
        (-(1 / 2) * Real.log ε + (1 / 2) * (uHatN (0, z_n + ε) - uHatN (0, z_n)) +
          (1 / 2 / 2 - 1 / 4) * (v (0, z_n + ε) - v (0, z_n)) + c_n + errN (0, z_n + ε)) -
          (1 / 2) * (-Real.log (2 * ε) + uHatN (0, z_n + ε)) := by
      have hdef := (hasWp5LogAngleDefect10At_iff _ _ _ _).mp (hb₁ (z_n + ε) h1)
      have hdef' : Tendsto (fun ρ ↦ wp5AngleDefectExpr10 u α (ρ, z_n + ε)) (𝓝[>] 0)
          (𝓝 ((-(1 / 2) * Real.log ε + (1 / 2) * (uHatN (0, z_n + ε) - uHatN (0, z_n)) +
            (1 / 2 / 2 - 1 / 4) * (v (0, z_n + ε) - v (0, z_n)) + c_n + errN (0, z_n + ε)) -
            (1 / 2) * (-Real.log (2 * ε) + uHatN (0, z_n + ε)))) := by
        refine (h_αNp.sub (h_uBarN.const_mul (1 / 2 : ℝ))).congr' ?_
        filter_upwards with ρ; rw [wp5AngleDefectExpr10_def]; ring
      exact tendsto_nhds_unique hdef hdef'
    have hb2_eq : b₂ =
        (-(1 / 2) * Real.log ε - -(1 / 2) * (uHatS (0, z_s - ε) - uHatS (0, z_s)) -
          (-(1 / 2) / 2 + 1 / 4) * (v (0, z_s - ε) - v (0, z_s)) + c_s + errS (0, z_s - ε)) -
          (1 / 2) * (-Real.log (2 * ε) + uHatS (0, z_s - ε)) := by
      have hdef := (hasWp5LogAngleDefect10At_iff _ _ _ _).mp (hb₂ (z_s - ε) h2)
      have hdef' : Tendsto (fun ρ ↦ wp5AngleDefectExpr10 u α (ρ, z_s - ε)) (𝓝[>] 0)
          (𝓝 ((-(1 / 2) * Real.log ε - -(1 / 2) * (uHatS (0, z_s - ε) - uHatS (0, z_s)) -
            (-(1 / 2) / 2 + 1 / 4) * (v (0, z_s - ε) - v (0, z_s)) + c_s + errS (0, z_s - ε)) -
            (1 / 2) * (-Real.log (2 * ε) + uHatS (0, z_s - ε)))) := by
        refine (h_αSm.sub (h_uBarS.const_mul (1 / 2 : ℝ))).congr' ?_
        filter_upwards with ρ; rw [wp5AngleDefectExpr10_def]; ring
      exact tendsto_nhds_unique hdef hdef'
    have h_horiz := alpha_sub_horizon_eq_of_wp5Vacuum hvac h3.le h_αNm h_αSp h_uvNm h_uvSp hE
    rw [hb1_eq, hb2_eq]
    have h_sub_alg :
        ((-(1 / 2) * Real.log ε + (1 / 2) * (uHatN (0, z_n + ε) - uHatN (0, z_n)) +
          (1 / 2 / 2 - 1 / 4) * (v (0, z_n + ε) - v (0, z_n)) + c_n + errN (0, z_n + ε)) -
          (1 / 2) * (-Real.log (2 * ε) + uHatN (0, z_n + ε))) -
        ((-(1 / 2) * Real.log ε - -(1 / 2) * (uHatS (0, z_s - ε) - uHatS (0, z_s)) -
          (-(1 / 2) / 2 + 1 / 4) * (v (0, z_s - ε) - v (0, z_s)) + c_s + errS (0, z_s - ε)) -
          (1 / 2) * (-Real.log (2 * ε) + uHatS (0, z_s - ε))) =
        (1 / 2) * (uHatS (0, z_s - ε) - uHatN (0, z_n + ε)) +
          ((-(1 / 2) * Real.log ε + (1 / 2) * (uHatN (0, z_n + ε) - uHatN (0, z_n)) +
              c_n + errN (0, z_n + ε)) -
            (-(1 / 2) * Real.log ε + -(1 / 2) * (uHatN (0, z_n - ε) - uHatN (0, z_n)) +
              (-(1 / 2) / 2 - 1 / 4) * (v (0, z_n - ε) - v (0, z_n)) + c_n + errN (0, z_n - ε))) +
          ((-(1 / 2) * Real.log ε + -(1 / 2) * (uHatN (0, z_n - ε) - uHatN (0, z_n)) +
              (-(1 / 2) / 2 - 1 / 4) * (v (0, z_n - ε) - v (0, z_n)) + c_n + errN (0, z_n - ε)) -
            (-(1 / 2) * Real.log ε - (1 / 2) * (uHatS (0, z_s + ε) - uHatS (0, z_s)) -
              (1 / 2 / 2 + 1 / 4) * (v (0, z_s + ε) - v (0, z_s)) + c_s + errS (0, z_s + ε))) +
          ((-(1 / 2) * Real.log ε - (1 / 2) * (uHatS (0, z_s + ε) - uHatS (0, z_s)) -
              (1 / 2 / 2 + 1 / 4) * (v (0, z_s + ε) - v (0, z_s)) + c_s + errS (0, z_s + ε)) -
            (-(1 / 2) * Real.log ε - -(1 / 2) * (uHatS (0, z_s - ε) - uHatS (0, z_s)) +
              c_s + errS (0, z_s - ε))) := by ring
    rw [h_sub_alg, h_horiz]; ring
  have h_uN0 := (huN_on (0, z_n) (mem_of_mem_nhds hU_uN)).continuousAt hU_uN
  have h_uS0 := (huS_on (0, z_s) (mem_of_mem_nhds hV_uS)).continuousAt hV_uS
  have h_vN0 := (hvN_on (0, z_n) (mem_of_mem_nhds hU_vN)).continuousAt hU_vN
  have h_vS0 := (hvS_on (0, z_s) (mem_of_mem_nhds hV_vS)).continuousAt hV_vS
  have h_eN0 := (heN_on (0, z_n) (mem_of_mem_nhds hU_eN)).continuousAt hU_eN
  have h_eS0 := (heS_on (0, z_s) (mem_of_mem_nhds hV_eS)).continuousAt hV_eS
  have h_p1 := ((h_uS0.tendsto.comp htSm).sub (h_uN0.tendsto.comp htNp)).const_mul (1 / 2 : ℝ)
  have h_p2 :=
    ((((((h_uN0.tendsto.comp htNp).sub (tendsto_const_nhds (x := uHatN (0, z_n)))).const_mul
          (1 / 2 : ℝ)).add
        (((h_uN0.tendsto.comp htNm).sub (tendsto_const_nhds (x := uHatN (0, z_n)))).const_mul
          (1 / 2 : ℝ))).add
      (((h_vN0.tendsto.comp htNm).sub (tendsto_const_nhds (x := v (0, z_n)))).const_mul
        (1 / 2 : ℝ))).add
    ((h_eN0.tendsto.comp htNp).sub (h_eN0.tendsto.comp htNm)))
  have h_p3 := (((h_uS0.tendsto.comp htSp).add (h_vS0.tendsto.comp htSp)).sub
    ((h_uN0.tendsto.comp htNm).add (h_vN0.tendsto.comp htNm))).const_mul (1 / 2 : ℝ)
  have h_p4 :=
    ((((((h_uS0.tendsto.comp htSp).sub (tendsto_const_nhds (x := uHatS (0, z_s)))).const_mul
          (1 / 2 : ℝ)).add
        (((h_uS0.tendsto.comp htSm).sub (tendsto_const_nhds (x := uHatS (0, z_s)))).const_mul
          (1 / 2 : ℝ))).add
      (((h_vS0.tendsto.comp htSp).sub (tendsto_const_nhds (x := v (0, z_s)))).const_mul
        (1 / 2 : ℝ))).add
    ((h_eS0.tendsto.comp htSm).sub (h_eS0.tendsto.comp htSp)))
  have h_tot := ((h_p1.add h_p2).add h_p3).sub h_p4
  dsimp only [Function.comp_def] at h_tot
  rw [show (1 / 2) * (uHatS (0, z_s) - uHatN (0, z_n)) +
      ((1 / 2) * (uHatN (0, z_n) - uHatN (0, z_n)) +
        (1 / 2) * (uHatN (0, z_n) - uHatN (0, z_n)) +
        (1 / 2) * (v (0, z_n) - v (0, z_n)) + (errN (0, z_n) - errN (0, z_n))) +
      (1 / 2) * (uHatS (0, z_s) + v (0, z_s) - (uHatN (0, z_n) + v (0, z_n))) -
      ((1 / 2) * (uHatS (0, z_s) - uHatS (0, z_s)) +
        (1 / 2) * (uHatS (0, z_s) - uHatS (0, z_s)) +
        (1 / 2) * (v (0, z_s) - v (0, z_s)) + (errS (0, z_s) - errS (0, z_s))) =
      uHatS (0, z_s) - uHatN (0, z_n) + (1 / 2) * (v (0, z_s) - v (0, z_n)) by ring] at h_tot
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' h_id_ev) h_tot

/-- Propagation of conical singularities across a 5D ring horizon rod $(z_s, z_n)$ lying between
two $(1, 0)$ axis rods $\Gamma_1 = (z_n, z_1)$ (logarithmic angle defect $b_1$) and
$\Gamma_2 = (z_2, z_s)$ (logarithmic angle defect $b_2$):
given a 5D vacuum solution $(u, v, \alpha)$ on `meridionalHalfPlane`, $C^1$ pole expansions
$u = G_{\{z > z_n\}} + \hat{u}_n$ near $N = (0, z_n)$ and $u = G_{\{z < z_s\}} + \hat{u}_s$ near
$S = (0, z_s)$, and $C^1$ regularity of $v$ near both $N$ and $S$ and $(u, v)$ on an open
neighborhood of $\{0\} \times (z_s, z_n)$, deriving the ring-horizon pole $\alpha$-expansions and
uniform vertical-slice decay via `PoleExpansions5D`, the difference of logarithmic angle defects is
$$b_1 - b_2 = \hat{u}_s(0, z_s) - \hat{u}_n(0, z_n) + \frac{1}{2}(v(0, z_s) - v(0, z_n)).$$ -/
theorem wp5_defect_diff_across_ringHorizon_10 {u v α uHatN uHatS : ℝ × ℝ → ℝ}
    {z_s z_n z₁ z₂ b₁ b₂ : ℝ} (hz₂ : z₂ < z_s) (hsn : z_s < z_n) (hz₁ : z_n < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hb₁ : ∀ z ∈ Ioo z_n z₁, HasWp5LogAngleDefect10At u α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_s, HasWp5LogAngleDefect10At u α z b₂)
    (huN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 uHatN U)
    (huS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 uHatS V)
    (hvN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 v U)
    (hvS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 v V)
    (hrod_cd : ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) ∧
      ContDiffOn ℝ 1 u W ∧ ContDiffOn ℝ 1 v W)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = upperRayGreen z_n p + uHatN p)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = lowerRayGreen z_s p + uHatS p) :
    b₁ - b₂ = uHatS (0, z_s) - uHatN (0, z_n) + (1 / 2) * (v (0, z_s) - v (0, z_n)) := by
  obtain ⟨U_uN, hU_uN, huN⟩ := huN_cd
  obtain ⟨V_uS, hV_uS, huS⟩ := huS_cd
  obtain ⟨U_vN, hU_vN, hvN⟩ := hvN_cd
  obtain ⟨V_vS, hV_vS, hvS⟩ := hvS_cd
  obtain ⟨W, hW, hW_sub, hu_W, hv_W⟩ := hrod_cd
  exact wp5_defect_diff_across_ringHorizon_10_of_exp hz₂ hsn hz₁ hvac hb₁ hb₂
    ⟨U_uN, hU_uN, huN.continuousOn⟩ ⟨V_uS, hV_uS, huS.continuousOn⟩
    ⟨U_vN, hU_vN, hvN.continuousOn⟩ ⟨V_vS, hV_vS, hvS.continuousOn⟩ huN_eq huS_eq
    (wp5_alpha_expansion_horizon_north hvac hU_uN hU_vN huN hvN huN_eq)
    (wp5_alpha_expansion_horizon_south hvac hV_uS hV_vS huS hvS huS_eq)
    (wp5_unif_rod_decay_of_contDiffOn hW hW_sub hu_W hv_W)

/-- Dual $(0, 1)/(0, 1)$ ring horizon propagation formula obtained by exchanging $(u, v)$ in
`wp5_defect_diff_across_ringHorizon_10`:
$$b_1 - b_2 = \hat{v}_s(0, z_s) - \hat{v}_n(0, z_n) + \frac{1}{2}(u(0, z_s) - u(0, z_n)).$$ -/
theorem wp5_defect_diff_across_ringHorizon_01 {u v α vHatN vHatS : ℝ × ℝ → ℝ}
    {z_s z_n z₁ z₂ b₁ b₂ : ℝ} (hz₂ : z₂ < z_s) (hsn : z_s < z_n) (hz₁ : z_n < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hb₁ : ∀ z ∈ Ioo z_n z₁, HasWp5LogAngleDefect01At v α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_s, HasWp5LogAngleDefect01At v α z b₂)
    (hvN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 vHatN U)
    (hvS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 vHatS V)
    (huN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 u U)
    (huS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 u V)
    (hrod_cd : ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) ∧
      ContDiffOn ℝ 1 u W ∧ ContDiffOn ℝ 1 v W)
    (hvN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → v p = upperRayGreen z_n p + vHatN p)
    (hvS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → v p = lowerRayGreen z_s p + vHatS p) :
    b₁ - b₂ = vHatS (0, z_s) - vHatN (0, z_n) + (1 / 2) * (u (0, z_s) - u (0, z_n)) := by
  obtain ⟨W, hW, hW_sub, hu_W, hv_W⟩ := hrod_cd
  exact wp5_defect_diff_across_ringHorizon_10 hz₂ hsn hz₁ hvac.swap
    (fun z hz ↦ (hasWp5LogAngleDefect10At_iff_01At v α z b₁).mpr (hb₁ z hz))
    (fun z hz ↦ (hasWp5LogAngleDefect10At_iff_01At v α z b₂).mpr (hb₂ z hz))
    hvN_cd hvS_cd huN_cd huS_cd ⟨W, hW, hW_sub, hv_W, hu_W⟩ hvN_eq hvS_eq

end RingHorizonPropagation

end Papers.arxiv_2105_13260
