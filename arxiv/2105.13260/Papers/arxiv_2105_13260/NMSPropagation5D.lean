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

public import Papers.arxiv_2105_13260.HorizonPropagation5D

/-!
# Propagation of Conical Singularities Across 5D Negative-Mass Singularities (Sections 6.4–6.5)

Exact propagation of logarithmic angle defects across a spherical negative-mass singularity (NMS)
rod (``) and a ring negative-mass singularity rod (``), together with the
swapped $(0, 1)/(0, 1)$ ring NMS corollary, deriving the NMS pole $\alpha$-expansions and uniform
vertical slice decay directly from `IsWp5VacuumOn` and $C^1$ regularity via `PoleExpansions5D`.

## Main declarations

- **Spherical NMS propagation**: `wp5_defect_diff_across_sphericalNMS`.
- **Ring NMS propagation**: `wp5_defect_diff_across_ringNMS_10`,
  `wp5_defect_diff_across_ringNMS_01`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 6.4, Proposition `` (``): `wp5_defect_diff_across_sphericalNMS`.
- Section 6.5, Proposition `` (``): `wp5_defect_diff_across_ringNMS_10`
  and `wp5_defect_diff_across_ringNMS_01`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter MeasureTheory Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Pole Symmetry and NMS Expansion Helpers -/

section NmsHelpers

private theorem log_upperRay_pole_symm_5d (z_n z_s ε₀ ε : ℝ) :
    Real.log ((poleDist z_n (ε₀, z_n - ε) + ((z_n - ε) - z_n)) /
        poleDist z_n (ε₀, z_n - ε)) =
      Real.log ((poleDist z_s (ε₀, z_s + ε) - ((z_s + ε) - z_s)) /
        poleDist z_s (ε₀, z_s + ε)) := by
  have hp : poleDist z_n (ε₀, z_n - ε) = poleDist z_s (ε₀, z_s + ε) := by
    rw [poleDist_def, poleDist_def, show z_n - ε - z_n = -ε by ring,
      show z_s + ε - z_s = ε by ring]; ring_nf
  rw [hp, show z_n - ε - z_n = -ε by ring, show z_s + ε - z_s = ε by ring]; ring_nf

private theorem lowerRayGreen_pole_symm_5d (z_n z_s ε₀ ε : ℝ) :
    lowerRayGreen z_n (ε₀, z_n - ε) = upperRayGreen z_s (ε₀, z_s + ε) := by
  rw [lowerRayGreen_def, upperRayGreen_def, lowerRayArg_apply, upperRayArg_apply,
    poleDist_def, poleDist_def, show z_n - ε - z_n = -ε by ring,
    show z_s + ε - z_s = ε by ring]; ring_nf

private theorem tendsto_pole_rho_sq_quot_add_5d {f : ℝ × ℝ → ℝ} {a z c δ q : ℝ}
    (hδ : 0 < δ) (habs : |z - a| = δ)
    (hlim : (poleDist a (0, z) - (z - a)) / (2 * poleDist a (0, z)) = q)
    (hf : ContinuousAt f (0, z)) :
    Tendsto (fun ρ ↦ (ρ ^ 2 / (2 * poleDist a (ρ, z) * (poleDist a (ρ, z) + (z - a)))) *
        (f (ρ, z) - c)) (𝓝[>] 0) (𝓝 (q * (f (0, z) - c))) := by
  have hr : Tendsto (fun ρ ↦ poleDist a (ρ, z)) (𝓝[>] 0) (𝓝 δ) := by
    simpa [habs] using tendsto_poleDist_slice_5d a z
  have hqt : Tendsto (fun ρ ↦ ρ ^ 2 / (2 * poleDist a (ρ, z) * (poleDist a (ρ, z) + (z - a))))
      (𝓝[>] 0) (𝓝 q) := by
    have hq' : (δ - (z - a)) / (2 * δ) = q := by
      rw [← habs, ← poleDist_zero_fst a z]; exact hlim
    have ht1 : Tendsto (fun ρ ↦ (poleDist a (ρ, z) - (z - a)) / (2 * poleDist a (ρ, z)))
        (𝓝[>] 0) (𝓝 q) := by
      have hnum : Tendsto (fun ρ ↦ poleDist a (ρ, z) - (z - a)) (𝓝[>] 0)
          (𝓝 (δ - (z - a))) := hr.sub (tendsto_const_nhds (x := z - a))
      have hdiv := hnum.div ((tendsto_const_nhds (x := (2 : ℝ))).mul hr)
        (mul_ne_zero two_ne_zero hδ.ne')
      rw [hq'] at hdiv; exact hdiv
    refine ht1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hrp : 0 < poleDist a (ρ, z) := poleDist_pos_of_fst_pos hρ
    have h_sum_pos : 0 < poleDist a (ρ, z) + (z - a) := by
      rw [← lowerRayArg_def]; exact lowerRayArg_pos_of_fst_pos hρ
    have h_sq : poleDist a (ρ, z) ^ 2 - (z - a) ^ 2 = ρ ^ 2 := by
      rw [poleDist_sq]; ring
    field_simp [hrp.ne', h_sum_pos.ne']
    nlinarith [h_sq]
  exact hqt.mul ((tendsto_slice_at_zero_5d hf).sub tendsto_const_nhds)

private theorem tendsto_pole_rho_sq_quot_sub_5d {f : ℝ × ℝ → ℝ} {a z c δ q : ℝ}
    (hδ : 0 < δ) (habs : |z - a| = δ)
    (hlim : (poleDist a (0, z) + (z - a)) / (2 * poleDist a (0, z)) = q)
    (hf : ContinuousAt f (0, z)) :
    Tendsto (fun ρ ↦ (ρ ^ 2 / (2 * poleDist a (ρ, z) * (poleDist a (ρ, z) - (z - a)))) *
        (f (ρ, z) - c)) (𝓝[>] 0) (𝓝 (q * (f (0, z) - c))) := by
  have hr : Tendsto (fun ρ ↦ poleDist a (ρ, z)) (𝓝[>] 0) (𝓝 δ) := by
    simpa [habs] using tendsto_poleDist_slice_5d a z
  have hqt : Tendsto (fun ρ ↦ ρ ^ 2 / (2 * poleDist a (ρ, z) * (poleDist a (ρ, z) - (z - a))))
      (𝓝[>] 0) (𝓝 q) := by
    have hq' : (δ + (z - a)) / (2 * δ) = q := by
      rw [← habs, ← poleDist_zero_fst a z]; exact hlim
    have ht1 : Tendsto (fun ρ ↦ (poleDist a (ρ, z) + (z - a)) / (2 * poleDist a (ρ, z)))
        (𝓝[>] 0) (𝓝 q) := by
      have hnum : Tendsto (fun ρ ↦ poleDist a (ρ, z) + (z - a)) (𝓝[>] 0)
          (𝓝 (δ + (z - a))) := hr.add (tendsto_const_nhds (x := z - a))
      have hdiv := hnum.div ((tendsto_const_nhds (x := (2 : ℝ))).mul hr)
        (mul_ne_zero two_ne_zero hδ.ne')
      rw [hq'] at hdiv; exact hdiv
    refine ht1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hrp : 0 < poleDist a (ρ, z) := poleDist_pos_of_fst_pos hρ
    have h_sub_pos : 0 < poleDist a (ρ, z) - (z - a) := by
      rw [← upperRayArg_def]; exact upperRayArg_pos_of_fst_pos hρ
    have h_sq : poleDist a (ρ, z) ^ 2 - (z - a) ^ 2 = ρ ^ 2 := by
      rw [poleDist_sq]; ring
    field_simp [hrp.ne', h_sub_pos.ne']
    nlinarith [h_sq]
  exact hqt.mul ((tendsto_slice_at_zero_5d hf).sub tendsto_const_nhds)

private theorem tendsto_pole_log_add_cos_5d {a z δ L : ℝ}
    (hδ : 0 < δ) (habs : |z - a| = δ) (hpos : 0 < poleDist a (0, z) + (z - a))
    (hL : (1 / 2) * Real.log ((poleDist a (0, z) + (z - a)) / δ) = L) :
    Tendsto (fun ρ ↦ (1 / 2) * Real.log ((poleDist a (ρ, z) + (z - a)) / poleDist a (ρ, z)))
      (𝓝[>] 0) (𝓝 L) := by
  have hr : Tendsto (fun ρ ↦ poleDist a (ρ, z)) (𝓝[>] 0) (𝓝 δ) := by
    simpa [habs] using tendsto_poleDist_slice_5d a z
  have hnum : Tendsto (fun ρ ↦ poleDist a (ρ, z) + (z - a)) (𝓝[>] 0)
      (𝓝 (poleDist a (0, z) + (z - a))) := by
    simpa [poleDist_zero_fst, habs] using hr.add (tendsto_const_nhds (x := z - a))
  have hquot : Tendsto (fun ρ ↦ (poleDist a (ρ, z) + (z - a)) / poleDist a (ρ, z))
      (𝓝[>] 0) (𝓝 ((poleDist a (0, z) + (z - a)) / δ)) :=
    hnum.div hr hδ.ne'
  have hlog :=
    ((Real.continuousAt_log (div_pos hpos hδ).ne').tendsto.comp hquot).const_mul (1 / 2 : ℝ)
  rwa [hL] at hlog

private theorem tendsto_pole_log_sub_cos_5d {a z δ L : ℝ}
    (hδ : 0 < δ) (habs : |z - a| = δ) (hpos : 0 < poleDist a (0, z) - (z - a))
    (hL : (1 / 2) * Real.log ((poleDist a (0, z) - (z - a)) / δ) = L) :
    Tendsto (fun ρ ↦ (1 / 2) * Real.log ((poleDist a (ρ, z) - (z - a)) / poleDist a (ρ, z)))
      (𝓝[>] 0) (𝓝 L) := by
  have hr : Tendsto (fun ρ ↦ poleDist a (ρ, z)) (𝓝[>] 0) (𝓝 δ) := by
    simpa [habs] using tendsto_poleDist_slice_5d a z
  have hnum : Tendsto (fun ρ ↦ poleDist a (ρ, z) - (z - a)) (𝓝[>] 0)
      (𝓝 (poleDist a (0, z) - (z - a))) := by
    simpa [poleDist_zero_fst, habs] using hr.sub (tendsto_const_nhds (x := z - a))
  have hquot : Tendsto (fun ρ ↦ (poleDist a (ρ, z) - (z - a)) / poleDist a (ρ, z))
      (𝓝[>] 0) (𝓝 ((poleDist a (0, z) - (z - a)) / δ)) :=
    hnum.div hr hδ.ne'
  have hlog :=
    ((Real.continuousAt_log (div_pos hpos hδ).ne').tendsto.comp hquot).const_mul (1 / 2 : ℝ)
  rwa [hL] at hlog

private theorem tendsto_alpha_nms_north_pole_5d {α fBar gTilde err : ℝ × ℝ → ℝ}
    {a z c δ : ℝ} (hδ : 0 < δ) (hz : a < z) (habs : |z - a| = δ)
    (hf : ContinuousAt fBar (0, z)) (hg : ContinuousAt gTilde (0, z))
    (herr : ContinuousAt err (0, z))
    (hα : ∀ᶠ p in 𝓝 (0, z), 0 < p.1 →
      α p = (1 / 2) * Real.log ((poleDist a p + (p.2 - a)) / poleDist a p) +
        ((1 / 2) + (p.1 ^ 2 / (4 * poleDist a p * (poleDist a p + (p.2 - a))))) *
          (fBar p - fBar (0, a)) +
        (p.1 ^ 2 / (2 * poleDist a p * (poleDist a p + (p.2 - a)))) *
          (gTilde p - gTilde (0, a)) + c + err p) :
    Tendsto (fun ρ ↦ α (ρ, z)) (𝓝[>] 0)
      (𝓝 ((1 / 2) * Real.log 2 + (1 / 2) * (fBar (0, z) - fBar (0, a)) + c + err (0, z))) := by
  have hp0 : poleDist a (0, z) = δ := by rw [poleDist_zero_fst, habs]
  have hza : z - a = δ := by rw [← habs, abs_of_pos (sub_pos.mpr hz)]
  have hlog := tendsto_pole_log_add_cos_5d (a := a) (z := z) (L := (1 / 2) * Real.log 2) hδ habs
    (by rw [hp0, hza]; linarith)
    (by rw [hp0, hza, show (δ + δ) / δ = 2 by field_simp [hδ.ne']; ring])
  have hq0 : (poleDist a (0, z) - (z - a)) / (2 * poleDist a (0, z)) = 0 := by
    rw [hp0, hza, sub_self, zero_div]
  have hf_half := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    ((tendsto_slice_at_zero_5d hf).sub (tendsto_const_nhds (x := fBar (0, a))))
  have hf_sq := (tendsto_pole_rho_sq_quot_add_5d (f := fBar) (a := a) (c := fBar (0, a)) (q := 0)
    hδ habs hq0 hf).const_mul (1 / 2 : ℝ)
  have hg_sq := tendsto_pole_rho_sq_quot_add_5d (f := gTilde) (a := a) (c := gTilde (0, a)) (q := 0)
    hδ habs hq0 hg
  have ht := ((((hlog.add (hf_half.add hf_sq)).add hg_sq).add
    (tendsto_const_nhds (x := c))).add (tendsto_slice_at_zero_5d herr))
  have hlim : (1 / 2) * Real.log 2 + ((1 / 2) * (fBar (0, z) - fBar (0, a)) +
      (1 / 2) * (0 * (fBar (0, z) - fBar (0, a)))) + 0 * (gTilde (0, z) - gTilde (0, a)) +
      c + err (0, z) =
      (1 / 2) * Real.log 2 + (1 / 2) * (fBar (0, z) - fBar (0, a)) + c + err (0, z) := by ring
  rw [hlim] at ht
  refine ht.congr' ?_
  have ht_slice : Tendsto (fun ρ : ℝ ↦ (ρ, z)) (𝓝[>] 0) (𝓝 (0, z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.prodMk continuous_const : Continuous fun ρ : ℝ ↦ (ρ, z)).tendsto 0)
  filter_upwards [self_mem_nhdsWithin, ht_slice.eventually hα] with ρ (hρ : 0 < ρ) hp
  have hp_ne : poleDist a (ρ, z) ≠ 0 := (poleDist_pos_of_fst_pos hρ).ne'
  have hd_ne : poleDist a (ρ, z) + (z - a) ≠ 0 := by
    rw [← lowerRayArg_apply]; exact (lowerRayArg_pos_of_fst_pos hρ).ne'
  rw [hp hρ]; field_simp [hp_ne, hd_ne]; ring

private theorem tendsto_alpha_nms_south_pole_5d {α fBar gTilde err : ℝ × ℝ → ℝ}
    {a z c δ : ℝ} (hδ : 0 < δ) (hz : z < a) (habs : |z - a| = δ)
    (hf : ContinuousAt fBar (0, z)) (hg : ContinuousAt gTilde (0, z))
    (herr : ContinuousAt err (0, z))
    (hα : ∀ᶠ p in 𝓝 (0, z), 0 < p.1 →
      α p = (1 / 2) * Real.log ((poleDist a p - (p.2 - a)) / poleDist a p) +
        ((1 / 2) + (p.1 ^ 2 / (4 * poleDist a p * (poleDist a p - (p.2 - a))))) *
          (fBar p - fBar (0, a)) +
        (p.1 ^ 2 / (2 * poleDist a p * (poleDist a p - (p.2 - a)))) *
          (gTilde p - gTilde (0, a)) + c + err p) :
    Tendsto (fun ρ ↦ α (ρ, z)) (𝓝[>] 0)
      (𝓝 ((1 / 2) * Real.log 2 + (1 / 2) * (fBar (0, z) - fBar (0, a)) + c + err (0, z))) := by
  have hp0 : poleDist a (0, z) = δ := by rw [poleDist_zero_fst, habs]
  have hza : z - a = -δ := by rw [← habs, abs_of_neg (sub_neg.mpr hz)]; ring
  have hlog := tendsto_pole_log_sub_cos_5d (a := a) (z := z) (L := (1 / 2) * Real.log 2) hδ habs
    (by rw [hp0, hza]; linarith)
    (by rw [hp0, hza, show (δ - -δ) / δ = 2 by field_simp [hδ.ne']; ring])
  have hq0 : (poleDist a (0, z) + (z - a)) / (2 * poleDist a (0, z)) = 0 := by
    rw [hp0, hza]; ring
  have hf_half := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    ((tendsto_slice_at_zero_5d hf).sub (tendsto_const_nhds (x := fBar (0, a))))
  have hf_sq := (tendsto_pole_rho_sq_quot_sub_5d (f := fBar) (a := a) (c := fBar (0, a)) (q := 0)
    hδ habs hq0 hf).const_mul (1 / 2 : ℝ)
  have hg_sq := tendsto_pole_rho_sq_quot_sub_5d (f := gTilde) (a := a) (c := gTilde (0, a)) (q := 0)
    hδ habs hq0 hg
  have ht := ((((hlog.add (hf_half.add hf_sq)).add hg_sq).add
    (tendsto_const_nhds (x := c))).add (tendsto_slice_at_zero_5d herr))
  have hlim : (1 / 2) * Real.log 2 + ((1 / 2) * (fBar (0, z) - fBar (0, a)) +
      (1 / 2) * (0 * (fBar (0, z) - fBar (0, a)))) + 0 * (gTilde (0, z) - gTilde (0, a)) +
      c + err (0, z) =
      (1 / 2) * Real.log 2 + (1 / 2) * (fBar (0, z) - fBar (0, a)) + c + err (0, z) := by ring
  rw [hlim] at ht
  refine ht.congr' ?_
  have ht_slice : Tendsto (fun ρ : ℝ ↦ (ρ, z)) (𝓝[>] 0) (𝓝 (0, z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.prodMk continuous_const : Continuous fun ρ : ℝ ↦ (ρ, z)).tendsto 0)
  filter_upwards [self_mem_nhdsWithin, ht_slice.eventually hα] with ρ (hρ : 0 < ρ) hp
  have hp_ne : poleDist a (ρ, z) ≠ 0 := (poleDist_pos_of_fst_pos hρ).ne'
  have hd_ne : poleDist a (ρ, z) - (z - a) ≠ 0 := by
    rw [← upperRayArg_apply]; exact (upperRayArg_pos_of_fst_pos hρ).ne'
  rw [hp hρ]; field_simp [hp_ne, hd_ne]; ring

private theorem nms_eps0_diff_eq
    {u v uBar vBar wSBar vTildeN oTildeS errN errS α : ℝ × ℝ → ℝ}
    {z_s z_n c_n c_s ε : ℝ} (hε : 0 < ε) (h_int : z_s + ε ≤ z_n - ε)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (huBar_cd : ContDiffOn ℝ 1 uBar meridionalHalfPlane)
    (hvBar_cd : ContDiffOn ℝ 1 vBar meridionalHalfPlane)
    (hu_eq : ∀ p ∈ meridionalHalfPlane, u p = 2 * Real.log p.1 + uBar p)
    (hv_eq : ∀ p ∈ meridionalHalfPlane, v p = 2 * Real.log p.1 + vBar p)
    (huBcN : ContinuousAt uBar (0, z_n - ε)) (hwSBcS : ContinuousAt wSBar (0, z_s + ε))
    (hvTNc : ContinuousAt vTildeN (0, z_n - ε)) (hoTSc : ContinuousAt oTildeS (0, z_s + ε))
    (heNc' : ContinuousAt errN (0, z_n - ε)) (heSc' : ContinuousAt errS (0, z_s + ε))
    (hvNm : ∀ᶠ p in 𝓝 (0, z_n - ε), 0 < p.1 → v p = lowerRayGreen z_n p + vTildeN p)
    (hoSp : ∀ᶠ p in 𝓝 (0, z_s + ε), 0 < p.1 →
      uBar p + vBar p = -2 * Real.log p.1 + upperRayGreen z_s p + wSBar p + oTildeS p)
    (hαNm : ∀ᶠ p in 𝓝 (0, z_n - ε), 0 < p.1 →
      α p = (1 / 2) * Real.log ((poleDist z_n p + (p.2 - z_n)) / poleDist z_n p) +
        ((1 / 2) + (p.1 ^ 2 / (4 * poleDist z_n p * (poleDist z_n p + (p.2 - z_n))))) *
          (uBar p - uBar (0, z_n)) +
        (p.1 ^ 2 / (2 * poleDist z_n p * (poleDist z_n p + (p.2 - z_n)))) *
          (vTildeN p - vTildeN (0, z_n)) + c_n + errN p)
    (hαSp : ∀ᶠ p in 𝓝 (0, z_s + ε), 0 < p.1 →
      α p = (1 / 2) * Real.log ((poleDist z_s p - (p.2 - z_s)) / poleDist z_s p) +
        ((1 / 2) + (p.1 ^ 2 / (4 * poleDist z_s p * (poleDist z_s p - (p.2 - z_s))))) *
          (wSBar p - wSBar (0, z_s)) +
        (p.1 ^ 2 / (2 * poleDist z_s p * (poleDist z_s p - (p.2 - z_s)))) *
          (oTildeS p - oTildeS (0, z_s)) + c_s + errS p)
    (hE : ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ε₀ * (2 * partialRho uBar (ε₀, z) * partialZ uBar (ε₀, z) +
          2 * partialRho vBar (ε₀, z) * partialZ vBar (ε₀, z) +
          partialRho uBar (ε₀, z) * partialZ vBar (ε₀, z) +
          partialZ uBar (ε₀, z) * partialRho vBar (ε₀, z))| ≤ E ε₀) :
    c_n - c_s =
      (uBar (0, z_n) + vTildeN (0, z_n)) - (wSBar (0, z_s) + oTildeS (0, z_s)) -
        errN (0, z_n - ε) + errS (0, z_s + ε) := by
  have habs_m : |(z_n - ε) - z_n| = ε := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
  have habs_p : |(z_s + ε) - z_s| = ε := by rw [add_sub_cancel_left, abs_of_pos hε]
  have hp0N : poleDist z_n (0, z_n - ε) = ε := by rw [poleDist_zero_fst, habs_m]
  have hp0S : poleDist z_s (0, z_s + ε) = ε := by rw [poleDist_zero_fst, habs_p]
  have hqN : (poleDist z_n (0, z_n - ε) - ((z_n - ε) - z_n)) /
      (2 * poleDist z_n (0, z_n - ε)) = 1 := by
    rw [hp0N, sub_sub_cancel_left]; field_simp [hε.ne']; ring
  have hqS : (poleDist z_s (0, z_s + ε) + ((z_s + ε) - z_s)) /
      (2 * poleDist z_s (0, z_s + ε)) = 1 := by
    rw [hp0S, add_sub_cancel_left]; field_simp [hε.ne']; ring
  have h_uN := (tendsto_slice_at_zero_5d huBcN).sub (tendsto_const_nhds (x := uBar (0, z_n)))
  have h_uN_sq := tendsto_pole_rho_sq_quot_add_5d (f := uBar) (a := z_n) (c := uBar (0, z_n))
    (q := 1) hε habs_m hqN huBcN
  have h_vN_sq := tendsto_pole_rho_sq_quot_add_5d (f := vTildeN) (a := z_n) (c := vTildeN (0, z_n))
    (q := 1) hε habs_m hqN hvTNc
  have h_vN := (tendsto_slice_at_zero_5d hvTNc).sub (tendsto_const_nhds (x := vTildeN (0, z_n)))
  have h_wS := (tendsto_slice_at_zero_5d hwSBcS).sub (tendsto_const_nhds (x := wSBar (0, z_s)))
  have h_wS_sq := tendsto_pole_rho_sq_quot_sub_5d (f := wSBar) (a := z_s) (c := wSBar (0, z_s))
    (q := 1) hε habs_p hqS hwSBcS
  have h_oS_sq := tendsto_pole_rho_sq_quot_sub_5d (f := oTildeS) (a := z_s) (c := oTildeS (0, z_s))
    (q := 1) hε habs_p hqS hoTSc
  have h_oS := (tendsto_slice_at_zero_5d hoTSc).sub (tendsto_const_nhds (x := oTildeS (0, z_s)))
  have h_eNc := tendsto_slice_at_zero_5d heNc'
  have h_eSc := tendsto_slice_at_zero_5d heSc'
  let LN : ℝ :=
    (c_n + errN (0, z_n - ε) - uBar (0, z_n) - vTildeN (0, z_n)) -
      (c_s + errS (0, z_s + ε) - wSBar (0, z_s) - oTildeS (0, z_s))
  have h_diff :=
    ((((((h_uN.const_mul (-(1 / 2 : ℝ))).add (h_uN_sq.const_mul (1 / 2 : ℝ))).add h_vN_sq).sub
      h_vN).add h_eNc).sub
      (((((h_wS.const_mul (-(1 / 2 : ℝ))).add (h_wS_sq.const_mul (1 / 2 : ℝ))).add h_oS_sq).sub
        h_oS).add h_eSc)).add
    (tendsto_const_nhds (x := (c_n - uBar (0, z_n) - vTildeN (0, z_n)) -
      (c_s - wSBar (0, z_s) - oTildeS (0, z_s))))
  have h_lim_eq :
      (-(1 / 2 : ℝ) * (uBar (0, z_n - ε) - uBar (0, z_n)) +
          1 / 2 * (1 * (uBar (0, z_n - ε) - uBar (0, z_n))) +
          1 * (vTildeN (0, z_n - ε) - vTildeN (0, z_n)) -
          (vTildeN (0, z_n - ε) - vTildeN (0, z_n)) + errN (0, z_n - ε)) -
        (-(1 / 2) * (wSBar (0, z_s + ε) - wSBar (0, z_s)) +
          1 / 2 * (1 * (wSBar (0, z_s + ε) - wSBar (0, z_s))) +
          1 * (oTildeS (0, z_s + ε) - oTildeS (0, z_s)) -
          (oTildeS (0, z_s + ε) - oTildeS (0, z_s)) + errS (0, z_s + ε)) +
        (c_n - uBar (0, z_n) - vTildeN (0, z_n) -
          (c_s - wSBar (0, z_s) - oTildeS (0, z_s))) = LN := by
    dsimp only [LN]; ring
  rw [h_lim_eq] at h_diff
  have ht_slice_m : Tendsto (fun ρ : ℝ ↦ (ρ, z_n - ε)) (𝓝[>] 0) (𝓝 (0, z_n - ε)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.prodMk continuous_const).tendsto 0)
  have ht_slice_p : Tendsto (fun ρ : ℝ ↦ (ρ, z_s + ε)) (𝓝[>] 0) (𝓝 (0, z_s + ε)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.prodMk continuous_const).tendsto 0)
  have h_comb :
      Tendsto (fun ε₀ : ℝ ↦
        (α (ε₀, z_n - ε) - α (ε₀, z_s + ε)) -
          ((uBar (ε₀, z_n - ε) + vBar (ε₀, z_n - ε)) -
            (uBar (ε₀, z_s + ε) + vBar (ε₀, z_s + ε))))
        (𝓝[>] 0) (𝓝 LN) := by
    refine h_diff.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ht_slice_m.eventually hvNm, ht_slice_p.eventually hoSp,
      ht_slice_m.eventually hαNm, ht_slice_p.eventually hαSp] with
      ε₀ (hε₀ : 0 < ε₀) hvn hos han has
    have h_vBar : vBar (ε₀, z_n - ε) = -2 * Real.log ε₀ + lowerRayGreen z_n (ε₀, z_n - ε) +
        vTildeN (ε₀, z_n - ε) := by
      have h1 := hv_eq (ε₀, z_n - ε) hε₀; have h2 := hvn hε₀; linarith
    have hpN : poleDist z_n (ε₀, z_n - ε) ≠ 0 := (poleDist_pos_of_fst_pos hε₀).ne'
    have hpS : poleDist z_s (ε₀, z_s + ε) ≠ 0 := (poleDist_pos_of_fst_pos hε₀).ne'
    have hDN : poleDist z_n (ε₀, z_n - ε) + (z_n - ε - z_n) ≠ 0 := by
      rw [← lowerRayArg_apply]; exact (lowerRayArg_pos_of_fst_pos hε₀).ne'
    have hDS : poleDist z_s (ε₀, z_s + ε) - (z_s + ε - z_s) ≠ 0 := by
      rw [← upperRayArg_apply]; exact (upperRayArg_pos_of_fst_pos hε₀).ne'
    rw [han hε₀, has hε₀, h_vBar, hos hε₀, log_upperRay_pole_symm_5d z_n z_s ε₀ ε,
      lowerRayGreen_pole_symm_5d z_n z_s ε₀ ε]
    field_simp [hpN, hpS, hDN, hDS]; ring
  have h_zero := tendsto_nhds_unique h_comb
    (alpha_sub_nms_limit_of_wp5Vacuum hvac huBar_cd hvBar_cd hu_eq hv_eq h_int hE)
  dsimp only [LN] at h_zero
  linarith

private theorem wp5_defect_diff_across_nms_core
    {u v uBar vBar α wS wSBar vTildeN oTildeS : ℝ × ℝ → ℝ}
    {z_s z_n z₁ z₂ b₁ b₂ : ℝ} (hz₂ : z₂ < z_s) (hsn : z_s < z_n) (hz₁ : z_n < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (huBar_cd : ContDiffOn ℝ 1 uBar meridionalHalfPlane)
    (hvBar_cd : ContDiffOn ℝ 1 vBar meridionalHalfPlane)
    (hu_eq : ∀ p ∈ meridionalHalfPlane, u p = 2 * Real.log p.1 + uBar p)
    (hv_eq : ∀ p ∈ meridionalHalfPlane, v p = 2 * Real.log p.1 + vBar p)
    (hwS_eq : ∀ p ∈ meridionalHalfPlane, wS p = 2 * Real.log p.1 + wSBar p)
    (hb₁ : ∀ z ∈ Ioo z_n z₁, HasWp5LogAngleDefect10At u α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_s, HasWp5LogAngleDefect10At wS α z b₂)
    (huBar_contN : ∃ U ∈ 𝓝 (0, z_n), ContinuousOn uBar U)
    (hwSBar_contS : ∃ V ∈ 𝓝 (0, z_s), ContinuousOn wSBar V)
    (hvN_cont : ∃ U ∈ 𝓝 (0, z_n), ContinuousOn vTildeN U)
    (hoS_cont : ∃ V ∈ 𝓝 (0, z_s), ContinuousOn oTildeS V)
    (hvN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → v p = lowerRayGreen z_n p + vTildeN p)
    (hoS_uv : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
      uBar p + vBar p = -2 * Real.log p.1 + upperRayGreen z_s p + wSBar p + oTildeS p)
    (hαN_exp : ∃ c_n : ℝ, ∃ errN : ℝ × ℝ → ℝ, (∃ U ∈ 𝓝 (0, z_n), ContinuousOn errN U) ∧
      ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 →
        α p = (1 / 2) * Real.log ((poleDist z_n p + (p.2 - z_n)) / poleDist z_n p) +
          ((1 / 2) + (p.1 ^ 2 / (4 * poleDist z_n p * (poleDist z_n p + (p.2 - z_n))))) *
            (uBar p - uBar (0, z_n)) +
          (p.1 ^ 2 / (2 * poleDist z_n p * (poleDist z_n p + (p.2 - z_n)))) *
            (vTildeN p - vTildeN (0, z_n)) + c_n + errN p)
    (hαS_exp : ∃ c_s : ℝ, ∃ errS : ℝ × ℝ → ℝ, (∃ V ∈ 𝓝 (0, z_s), ContinuousOn errS V) ∧
      ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
        α p = (1 / 2) * Real.log ((poleDist z_s p - (p.2 - z_s)) / poleDist z_s p) +
          ((1 / 2) + (p.1 ^ 2 / (4 * poleDist z_s p * (poleDist z_s p - (p.2 - z_s))))) *
            (wSBar p - wSBar (0, z_s)) +
          (p.1 ^ 2 / (2 * poleDist z_s p * (poleDist z_s p - (p.2 - z_s)))) *
            (oTildeS p - oTildeS (0, z_s)) + c_s + errS p)
    (h_unif : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ε₀ * (2 * partialRho uBar (ε₀, z) * partialZ uBar (ε₀, z) +
          2 * partialRho vBar (ε₀, z) * partialZ vBar (ε₀, z) +
          partialRho uBar (ε₀, z) * partialZ vBar (ε₀, z) +
          partialZ uBar (ε₀, z) * partialRho vBar (ε₀, z))| ≤ E ε₀) :
    b₁ - b₂ = (1 / 2) * (uBar (0, z_n) - wSBar (0, z_s)) +
      vTildeN (0, z_n) - oTildeS (0, z_s) := by
  obtain ⟨U_uB, hU_uB, huB_on⟩ := huBar_contN
  obtain ⟨V_wS, hV_wS, hwSB_on⟩ := hwSBar_contS
  obtain ⟨U_vT, hU_vT, hvT_on⟩ := hvN_cont
  obtain ⟨V_oT, hV_oT, hoT_on⟩ := hoS_cont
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
        (1 / 2) * (wSBar (0, z_s - ε) - uBar (0, z_n + ε)) +
          ((1 / 2) * (uBar (0, z_n + ε) - uBar (0, z_n)) -
            (1 / 2) * (wSBar (0, z_s - ε) - wSBar (0, z_s)) +
            ((errN (0, z_n + ε) - errN (0, z_n - ε)) +
              (errS (0, z_s + ε) - errS (0, z_s - ε)))) +
          ((uBar (0, z_n) + vTildeN (0, z_n)) - (wSBar (0, z_s) + oTildeS (0, z_s))) := by
    filter_upwards [self_mem_nhdsWithin, hev_ax, h_unif,
      htNp.eventually (continuousAt_slice_of_continuousOn_5d hU_uB huB_on),
      htNm.eventually (continuousAt_slice_of_continuousOn_5d hU_uB huB_on),
      htSm.eventually (continuousAt_slice_of_continuousOn_5d hV_wS hwSB_on),
      htSp.eventually (continuousAt_slice_of_continuousOn_5d hV_wS hwSB_on),
      htNm.eventually (continuousAt_slice_of_continuousOn_5d hU_vT hvT_on),
      htNp.eventually (continuousAt_slice_of_continuousOn_5d hU_vT hvT_on),
      htSp.eventually (continuousAt_slice_of_continuousOn_5d hV_oT hoT_on),
      htSm.eventually (continuousAt_slice_of_continuousOn_5d hV_oT hoT_on),
      htNp.eventually (continuousAt_slice_of_continuousOn_5d hU_eN heN_on),
      htNm.eventually (continuousAt_slice_of_continuousOn_5d hU_eN heN_on),
      htSm.eventually (continuousAt_slice_of_continuousOn_5d hV_eS heS_on),
      htSp.eventually (continuousAt_slice_of_continuousOn_5d hV_eS heS_on),
      htNm.eventually (eventually_eventually_nhds.mpr hvN_eq),
      htSp.eventually (eventually_eventually_nhds.mpr hoS_uv),
      htNp.eventually (eventually_eventually_nhds.mpr hαN),
      htNm.eventually (eventually_eventually_nhds.mpr hαN),
      htSm.eventually (eventually_eventually_nhds.mpr hαS),
      htSp.eventually (eventually_eventually_nhds.mpr hαS)] with
      ε hε ⟨h1, h2, h3⟩ hE huBc huBc' hwSBc hwSBc' hvTc' hvTc hoTc' hoTc
      heNc heNc' heSc heSc' hvNm hoSp hαNp hαNm hαSm hαSp
    have habs_p : ∀ a : ℝ, |(a + ε) - a| = ε := fun a ↦ by
      rw [add_sub_cancel_left, abs_of_pos hε]
    have habs_m : ∀ a : ℝ, |(a - ε) - a| = ε := fun a ↦ by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
    have h_αNp := tendsto_alpha_nms_north_pole_5d (a := z_n) (c := c_n) hε (by linarith [hε.out])
      (habs_p z_n) huBc hvTc heNc hαNp
    have h_αSm := tendsto_alpha_nms_south_pole_5d (a := z_s) (c := c_s) hε (by linarith [hε.out])
      (habs_m z_s) hwSBc hoTc heSc hαSm
    have hb1_eq : b₁ =
        ((1 / 2) * Real.log 2 + (1 / 2) * (uBar (0, z_n + ε) - uBar (0, z_n)) +
          c_n + errN (0, z_n + ε)) - (1 / 2) * uBar (0, z_n + ε) := by
      have hdef := (hasWp5LogAngleDefect10At_iff _ _ _ _).mp (hb₁ (z_n + ε) h1)
      have h_u := tendsto_slice_at_zero_5d huBc
      have hdef' : Tendsto (fun ρ ↦ wp5AngleDefectExpr10 u α (ρ, z_n + ε)) (𝓝[>] 0)
          (𝓝 (((1 / 2) * Real.log 2 + (1 / 2) * (uBar (0, z_n + ε) - uBar (0, z_n)) +
            c_n + errN (0, z_n + ε)) - (1 / 2) * uBar (0, z_n + ε))) := by
        refine (h_αNp.sub (h_u.const_mul (1 / 2 : ℝ))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        exact (wp5AngleDefectExpr10_eq_of_two_log_add (hu_eq (ρ, z_n + ε) hρ)).symm
      exact tendsto_nhds_unique hdef hdef'
    have hb2_eq : b₂ =
        ((1 / 2) * Real.log 2 + (1 / 2) * (wSBar (0, z_s - ε) - wSBar (0, z_s)) +
          c_s + errS (0, z_s - ε)) - (1 / 2) * wSBar (0, z_s - ε) := by
      have hdef := (hasWp5LogAngleDefect10At_iff _ _ _ _).mp (hb₂ (z_s - ε) h2)
      have h_w := tendsto_slice_at_zero_5d hwSBc
      have hdef' : Tendsto (fun ρ ↦ wp5AngleDefectExpr10 wS α (ρ, z_s - ε)) (𝓝[>] 0)
          (𝓝 (((1 / 2) * Real.log 2 + (1 / 2) * (wSBar (0, z_s - ε) - wSBar (0, z_s)) +
            c_s + errS (0, z_s - ε)) - (1 / 2) * wSBar (0, z_s - ε))) := by
        refine (h_αSm.sub (h_w.const_mul (1 / 2 : ℝ))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        exact (wp5AngleDefectExpr10_eq_of_two_log_add (hwS_eq (ρ, z_s - ε) hρ)).symm
      exact tendsto_nhds_unique hdef hdef'
    have h_cdiff := nms_eps0_diff_eq hε h3.le hvac huBar_cd hvBar_cd hu_eq hv_eq
      huBc' hwSBc' hvTc' hoTc' heNc' heSc' hvNm hoSp hαNm hαSp hE
    rw [hb1_eq, hb2_eq]
    linarith
  have huB0 := (huB_on (0, z_n) (mem_of_mem_nhds hU_uB)).continuousAt hU_uB
  have hwSB0 := (hwSB_on (0, z_s) (mem_of_mem_nhds hV_wS)).continuousAt hV_wS
  have heN0 := (heN_on (0, z_n) (mem_of_mem_nhds hU_eN)).continuousAt hU_eN
  have heS0 := (heS_on (0, z_s) (mem_of_mem_nhds hV_eS)).continuousAt hV_eS
  have hp1 := ((hwSB0.tendsto.comp htSm).sub (huB0.tendsto.comp htNp)).const_mul (1 / 2 : ℝ)
  have hp2 :=
    ((((huB0.tendsto.comp htNp).sub (tendsto_const_nhds (x := uBar (0, z_n)))).const_mul
        (1 / 2 : ℝ)).sub
      (((hwSB0.tendsto.comp htSm).sub (tendsto_const_nhds (x := wSBar (0, z_s)))).const_mul
        (1 / 2 : ℝ))).add
      (((heN0.tendsto.comp htNp).sub (heN0.tendsto.comp htNm)).add
        ((heS0.tendsto.comp htSp).sub (heS0.tendsto.comp htSm)))
  have hp3 : Tendsto (fun _ : ℝ ↦ (uBar (0, z_n) + vTildeN (0, z_n)) -
      (wSBar (0, z_s) + oTildeS (0, z_s))) (𝓝[>] 0) (𝓝 _) := tendsto_const_nhds
  have h_tot := (hp1.add hp2).add hp3
  dsimp only [Function.comp_def] at h_tot
  rw [show (1 / 2) * (wSBar (0, z_s) - uBar (0, z_n)) +
      ((1 / 2) * (uBar (0, z_n) - uBar (0, z_n)) - (1 / 2) * (wSBar (0, z_s) - wSBar (0, z_s)) +
        ((errN (0, z_n) - errN (0, z_n)) + (errS (0, z_s) - errS (0, z_s)))) +
      ((uBar (0, z_n) + vTildeN (0, z_n)) - (wSBar (0, z_s) + oTildeS (0, z_s))) =
      (1 / 2) * (uBar (0, z_n) - wSBar (0, z_s)) + vTildeN (0, z_n) - oTildeS (0, z_s) by ring]
    at h_tot
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' h_id_ev) h_tot

end NmsHelpers

/-! ### 2. Propagation Across a Spherical NMS (Section 6.4) -/

section SphericalNMSPropagation

/-- Propagation of conical singularities across a 5D spherical negative-mass singularity (NMS)
rod $(z_s, z_n)$ lying between a $(1, 0)$ north axis rod $\Gamma_1 = (z_n, z_1)$ (logarithmic
angle defect $b_1$) and a $(0, 1)$ south axis rod $\Gamma_2 = (z_2, z_s)$ (logarithmic angle
defect $b_2$):
given a 5D vacuum solution $(u, v, \alpha)$ with global NMS blow-up $u = 2\log\rho + \bar{u}$ and
$v = 2\log\rho + \bar{v}$, $C^1$ regularity of $\bar{u}$ near $N$, $\bar{v}$ near $S$, and
$(\bar{u}, \bar{v})$ on an open neighborhood of $\{0\} \times (z_s, z_n)$, and $C^1$ pole
expansions $v = G_{\{z < z_n\}} + \tilde{v}_n$ near $N = (0, z_n)$ and
$u = G_{\{z > z_s\}} + \tilde{u}_s$ near $S = (0, z_s)$, deriving the NMS pole $\alpha$-expansions
and uniform vertical-slice decay via `PoleExpansions5D`, the difference of logarithmic angle defects
is
$$b_1 - b_2 = \frac{1}{2}(\bar{u}(0, z_n) - \bar{v}(0, z_s)) +
\tilde{v}_n(0, z_n) - \tilde{u}_s(0, z_s).$$ -/
theorem wp5_defect_diff_across_sphericalNMS
    {u v uBar vBar α uTildeS vTildeN : ℝ × ℝ → ℝ}
    {z_s z_n z₁ z₂ b₁ b₂ : ℝ} (hz₂ : z₂ < z_s) (hsn : z_s < z_n) (hz₁ : z_n < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (huBar_cd : ContDiffOn ℝ 1 uBar meridionalHalfPlane)
    (hvBar_cd : ContDiffOn ℝ 1 vBar meridionalHalfPlane)
    (hu_eq : ∀ p ∈ meridionalHalfPlane, u p = 2 * Real.log p.1 + uBar p)
    (hv_eq : ∀ p ∈ meridionalHalfPlane, v p = 2 * Real.log p.1 + vBar p)
    (hb₁ : ∀ z ∈ Ioo z_n z₁, HasWp5LogAngleDefect10At u α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_s, HasWp5LogAngleDefect01At v α z b₂)
    (huBar_cdN : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 uBar U)
    (hvBar_cdS : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 vBar V)
    (hvN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 vTildeN U)
    (huS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 uTildeS V)
    (hrod_cd : ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) ∧
      ContDiffOn ℝ 1 uBar W ∧ ContDiffOn ℝ 1 vBar W)
    (hvN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → v p = lowerRayGreen z_n p + vTildeN p)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = upperRayGreen z_s p + uTildeS p) :
    b₁ - b₂ = (1 / 2) * (uBar (0, z_n) - vBar (0, z_s)) +
      vTildeN (0, z_n) - uTildeS (0, z_s) := by
  obtain ⟨U_uB, hU_uB, huB_N⟩ := huBar_cdN
  obtain ⟨V_vB, hV_vB, hvB_S⟩ := hvBar_cdS
  obtain ⟨U_vT, hU_vT, hvN⟩ := hvN_cd
  obtain ⟨V_uT, hV_uT, huS⟩ := huS_cd
  obtain ⟨W, hW, hW_sub, huB_W, hvB_W⟩ := hrod_cd
  have hu_z_N : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = zAxisGreen p + uBar p :=
    Filter.Eventually.of_forall fun p hp ↦ by rw [zAxisGreen_def]; exact hu_eq p hp
  have hv_z_S : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → v p = zAxisGreen p + vBar p :=
    Filter.Eventually.of_forall fun p hp ↦ by rw [zAxisGreen_def]; exact hv_eq p hp
  refine wp5_defect_diff_across_nms_core hz₂ hsn hz₁ hvac huBar_cd hvBar_cd hu_eq hv_eq hv_eq
    hb₁ (fun z hz ↦ (hasWp5LogAngleDefect10At_iff_01At v α z b₂).mpr (hb₂ z hz))
    ⟨U_uB, hU_uB, huB_N.continuousOn⟩ ⟨V_vB, hV_vB, hvB_S.continuousOn⟩
    ⟨U_vT, hU_vT, hvN.continuousOn⟩ ⟨V_uT, hV_uT, huS.continuousOn⟩ hvN_eq ?_
    (wp5_alpha_expansion_nms_north hvac hU_uB hU_vT huB_N hvN hu_z_N hvN_eq)
    (wp5_alpha_expansion_nms_south hvac.swap hV_vB hV_uT hvB_S huS hv_z_S huS_eq)
    (wp5_unif_rod_decay_of_contDiffOn hW hW_sub huB_W hvB_W)
  filter_upwards [huS_eq] with p hp hρ
  have h1 := hu_eq p hρ; have h2 := hp hρ; linarith

end SphericalNMSPropagation

/-! ### 3. Propagation Across a Ring NMS (Section 6.5) -/

section RingNMSPropagation

/-- Propagation of conical singularities across a 5D ring negative-mass singularity (NMS) rod
$(z_s, z_n)$ lying between two $(1, 0)$ axis rods $\Gamma_1 = (z_n, z_1)$ (defect $b_1$) and
$\Gamma_2 = (z_2, z_s)$ (defect $b_2$):
given a 5D vacuum solution $(u, v, \alpha)$ with global NMS blow-up $u = 2\log\rho + \bar{u}$ and
$v = 2\log\rho + \bar{v}$, $C^1$ regularity of $\bar{u}$ near $N$ and $S$ and $(\bar{u}, \bar{v})$
on an open neighborhood of $\{0\} \times (z_s, z_n)$, and $C^1$ pole expansions
$v = G_{\{z < z_n\}} + \tilde{v}_n$ near $N = (0, z_n)$ and
$v = G_{\{z > z_s\}} + \tilde{v}_s$ near $S = (0, z_s)$, deriving the ring-NMS pole
$\alpha$-expansions and uniform vertical-slice decay via `PoleExpansions5D`, the difference of
logarithmic angle defects is
$$b_1 - b_2 = \frac{1}{2}(\bar{u}(0, z_n) - \bar{u}(0, z_s)) +
\tilde{v}_n(0, z_n) - \tilde{v}_s(0, z_s).$$ -/
theorem wp5_defect_diff_across_ringNMS_10
    {u v uBar vBar α vTildeN vTildeS : ℝ × ℝ → ℝ}
    {z_s z_n z₁ z₂ b₁ b₂ : ℝ} (hz₂ : z₂ < z_s) (hsn : z_s < z_n) (hz₁ : z_n < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (huBar_cd : ContDiffOn ℝ 1 uBar meridionalHalfPlane)
    (hvBar_cd : ContDiffOn ℝ 1 vBar meridionalHalfPlane)
    (hu_eq : ∀ p ∈ meridionalHalfPlane, u p = 2 * Real.log p.1 + uBar p)
    (hv_eq : ∀ p ∈ meridionalHalfPlane, v p = 2 * Real.log p.1 + vBar p)
    (hb₁ : ∀ z ∈ Ioo z_n z₁, HasWp5LogAngleDefect10At u α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_s, HasWp5LogAngleDefect10At u α z b₂)
    (huBar_cdN : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 uBar U)
    (huBar_cdS : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 uBar V)
    (hvN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 vTildeN U)
    (hvS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 vTildeS V)
    (hrod_cd : ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) ∧
      ContDiffOn ℝ 1 uBar W ∧ ContDiffOn ℝ 1 vBar W)
    (hvN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → v p = lowerRayGreen z_n p + vTildeN p)
    (hvS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → v p = upperRayGreen z_s p + vTildeS p) :
    b₁ - b₂ = (1 / 2) * (uBar (0, z_n) - uBar (0, z_s)) +
      vTildeN (0, z_n) - vTildeS (0, z_s) := by
  obtain ⟨U_uB, hU_uB, huB_N⟩ := huBar_cdN
  obtain ⟨V_uB, hV_uB, huB_S⟩ := huBar_cdS
  obtain ⟨U_vT, hU_vT, hvN⟩ := hvN_cd
  obtain ⟨V_vT, hV_vT, hvS⟩ := hvS_cd
  obtain ⟨W, hW, hW_sub, huB_W, hvB_W⟩ := hrod_cd
  have hu_z_N : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = zAxisGreen p + uBar p :=
    Filter.Eventually.of_forall fun p hp ↦ by rw [zAxisGreen_def]; exact hu_eq p hp
  have hu_z_S : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = zAxisGreen p + uBar p :=
    Filter.Eventually.of_forall fun p hp ↦ by rw [zAxisGreen_def]; exact hu_eq p hp
  refine wp5_defect_diff_across_nms_core hz₂ hsn hz₁ hvac huBar_cd hvBar_cd hu_eq hv_eq hu_eq
    hb₁ hb₂ ⟨U_uB, hU_uB, huB_N.continuousOn⟩ ⟨V_uB, hV_uB, huB_S.continuousOn⟩
    ⟨U_vT, hU_vT, hvN.continuousOn⟩ ⟨V_vT, hV_vT, hvS.continuousOn⟩ hvN_eq ?_
    (wp5_alpha_expansion_nms_north hvac hU_uB hU_vT huB_N hvN hu_z_N hvN_eq)
    (wp5_alpha_expansion_nms_south hvac hV_uB hV_vT huB_S hvS hu_z_S hvS_eq)
    (wp5_unif_rod_decay_of_contDiffOn hW hW_sub huB_W hvB_W)
  filter_upwards [hvS_eq] with p hp hρ
  have h1 := hv_eq p hρ; have h2 := hp hρ; linarith

/-- Dual $(0, 1)/(0, 1)$ ring NMS propagation formula obtained by exchanging $(u, v)$ in
`wp5_defect_diff_across_ringNMS_10`:
$$b_1 - b_2 = \frac{1}{2}(\bar{v}(0, z_n) - \bar{v}(0, z_s)) +
\tilde{u}_n(0, z_n) - \tilde{u}_s(0, z_s).$$ -/
theorem wp5_defect_diff_across_ringNMS_01
    {u v uBar vBar α uTildeN uTildeS : ℝ × ℝ → ℝ}
    {z_s z_n z₁ z₂ b₁ b₂ : ℝ} (hz₂ : z₂ < z_s) (hsn : z_s < z_n) (hz₁ : z_n < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (huBar_cd : ContDiffOn ℝ 1 uBar meridionalHalfPlane)
    (hvBar_cd : ContDiffOn ℝ 1 vBar meridionalHalfPlane)
    (hu_eq : ∀ p ∈ meridionalHalfPlane, u p = 2 * Real.log p.1 + uBar p)
    (hv_eq : ∀ p ∈ meridionalHalfPlane, v p = 2 * Real.log p.1 + vBar p)
    (hb₁ : ∀ z ∈ Ioo z_n z₁, HasWp5LogAngleDefect01At v α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_s, HasWp5LogAngleDefect01At v α z b₂)
    (hvBar_cdN : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 vBar U)
    (hvBar_cdS : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 vBar V)
    (huN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 uTildeN U)
    (huS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 uTildeS V)
    (hrod_cd : ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) ∧
      ContDiffOn ℝ 1 uBar W ∧ ContDiffOn ℝ 1 vBar W)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = lowerRayGreen z_n p + uTildeN p)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = upperRayGreen z_s p + uTildeS p) :
    b₁ - b₂ = (1 / 2) * (vBar (0, z_n) - vBar (0, z_s)) +
      uTildeN (0, z_n) - uTildeS (0, z_s) := by
  obtain ⟨W, hW, hW_sub, huB_W, hvB_W⟩ := hrod_cd
  exact wp5_defect_diff_across_ringNMS_10 hz₂ hsn hz₁ hvac.swap hvBar_cd huBar_cd hv_eq hu_eq
    (fun z hz ↦ (hasWp5LogAngleDefect10At_iff_01At v α z b₁).mpr (hb₁ z hz))
    (fun z hz ↦ (hasWp5LogAngleDefect10At_iff_01At v α z b₂).mpr (hb₂ z hz))
    hvBar_cdN hvBar_cdS huN_cd huS_cd ⟨W, hW, hW_sub, hvB_W, huB_W⟩ huN_eq huS_eq

end RingNMSPropagation

end Papers.arxiv_2105_13260
