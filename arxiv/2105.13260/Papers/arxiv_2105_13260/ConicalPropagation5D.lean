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

public import Papers.arxiv_2105_13260.BlackRings5D
public import Papers.arxiv_2105_13260.PoleExpansions5D

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Propagation of Conical Singularities Across 5D Corners (Section 6.1)

Shared vacuum vertical-segment quadrature lemmas for 5D horizons and negative-mass singularities,
plus exact propagation of logarithmic angle defects across a 5D corner (``), deriving
the corner pole $\alpha$-expansion directly from `IsWp5VacuumOn` and $C^1$ regularity via
`PoleExpansions5D`.

## Main declarations

- **Axis & quadrature helpers**: `tendsto_upperRayGreen_sub_two_log_nhdsWithin_zero_5d`,
  `tendsto_lowerRayGreen_sub_two_log_nhdsWithin_zero_5d`, `tendsto_poleDist_slice_5d`,
  `continuousAt_slice_of_continuousOn_5d`, `tendsto_slice_at_zero_5d`, `tendsto_zero_add_5d`,
  `tendsto_zero_sub_5d`, `tendsto_log_poleDist_slice_5d`, `tendsto_pole_quot_half_mul_5d`,
  `tendsto_pole_quot_add_5d`, `tendsto_pole_quot_sub_5d`, `tendsto_scaled_integral_zero_5d`,
  `alpha_sub_eq_of_wp5VacuumOn`, `alpha_sub_horizon_eq_of_wp5Vacuum`,
  `alpha_sub_nms_of_wp5Vacuum`, `alpha_sub_nms_limit_of_wp5Vacuum`.
- **Corner propagation**: `wp5_defect_diff_across_corner`, `wp5_defect_diff_across_corner_swap`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 6 (``), ``, ``, ``.
- Section 6.1, Proposition `` (``): `wp5_defect_diff_across_corner`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter MeasureTheory Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Shared Local Analysis and Vacuum Quadrature Helpers -/

section PropagationHelpers

theorem tendsto_upperRayGreen_sub_two_log_nhdsWithin_zero_5d {z₀ ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ρ ↦ upperRayGreen z₀ (ρ, z₀ + ε) - 2 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (-Real.log (2 * ε))) := by
  have h1 := tendsto_lowerRayGreen_nhdsWithin_zero_of_gt (a := z₀) (z := z₀ + ε) (by linarith)
  rw [show z₀ + ε - z₀ = ε by ring] at h1
  refine h1.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hp := lowerRayGreen_add_upperRayGreen (a := z₀) (p := (ρ, z₀ + ε)) hρ
  rw [zAxisGreen_apply] at hp; linarith

theorem tendsto_lowerRayGreen_sub_two_log_nhdsWithin_zero_5d {z₀ ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ρ ↦ lowerRayGreen z₀ (ρ, z₀ - ε) - 2 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (-Real.log (2 * ε))) := by
  have h1 := tendsto_upperRayGreen_nhdsWithin_zero_of_lt (b := z₀) (z := z₀ - ε) (by linarith)
  rw [show z₀ - (z₀ - ε) = ε by ring] at h1
  refine h1.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hp := lowerRayGreen_add_upperRayGreen (a := z₀) (p := (ρ, z₀ - ε)) hρ
  rw [zAxisGreen_apply] at hp; linarith

theorem tendsto_poleDist_slice_5d (a z : ℝ) :
    Tendsto (fun ρ ↦ poleDist a (ρ, z)) (𝓝[>] 0) (𝓝 |z - a|) := by
  have hc : Continuous (fun ρ : ℝ ↦ poleDist a (ρ, z)) :=
    (continuous_poleDist a).comp (continuous_id.prodMk continuous_const)
  simpa [poleDist_zero_fst] using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)

theorem continuousAt_slice_of_continuousOn_5d {f : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hU : U ∈ 𝓝 p₀) (hf : ContinuousOn f U) : ∀ᶠ p in 𝓝 p₀, ContinuousAt f p := by
  filter_upwards [interior_mem_nhds.mpr hU] with p hp
  exact hf.continuousAt (mem_nhds_iff.mpr ⟨interior U, interior_subset, isOpen_interior, hp⟩)

theorem tendsto_slice_at_zero_5d {f : ℝ × ℝ → ℝ} {z : ℝ} (hc : ContinuousAt f (0, z)) :
    Tendsto (fun ρ ↦ f (ρ, z)) (𝓝[>] 0) (𝓝 (f (0, z))) :=
  tendsto_nhdsWithin_of_tendsto_nhds
    (hc.tendsto.comp
      ((continuous_id.prodMk continuous_const : Continuous fun ρ : ℝ ↦ (ρ, z)).tendsto 0))

theorem tendsto_zero_add_5d (z : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((0 : ℝ), z + ε)) (𝓝[>] 0) (𝓝 ((0 : ℝ), z)) := by
  have hc : Continuous fun ε : ℝ ↦ ((0 : ℝ), z + ε) :=
    continuous_const.prodMk (continuous_const.add (continuous_id : Continuous fun ε : ℝ ↦ ε))
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)

theorem tendsto_zero_sub_5d (z : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((0 : ℝ), z - ε)) (𝓝[>] 0) (𝓝 ((0 : ℝ), z)) := by
  have hc : Continuous fun ε : ℝ ↦ ((0 : ℝ), z - ε) :=
    continuous_const.prodMk (continuous_const.sub (continuous_id : Continuous fun ε : ℝ ↦ ε))
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)

theorem tendsto_log_poleDist_slice_5d {a z δ : ℝ} (hδ : 0 < δ) (habs : |z - a| = δ) :
    Tendsto (fun ρ ↦ Real.log (poleDist a (ρ, z))) (𝓝[>] 0) (𝓝 (Real.log δ)) := by
  have hr : Tendsto (fun ρ ↦ poleDist a (ρ, z)) (𝓝[>] 0) (𝓝 δ) := by
    simpa [habs] using tendsto_poleDist_slice_5d a z
  exact (Real.continuousAt_log hδ.ne').tendsto.comp hr

theorem tendsto_pole_quot_half_mul_5d {f : ℝ × ℝ → ℝ} {a z c δ q : ℝ} (hδ : 0 < δ)
    (habs : |z - a| = δ) (hq : (z - a) / (2 * δ) = q) (hf : ContinuousAt f (0, z)) :
    Tendsto (fun ρ ↦ ((z - a) / (2 * poleDist a (ρ, z))) * (f (ρ, z) - c))
      (𝓝[>] 0) (𝓝 (q * (f (0, z) - c))) := by
  have hr : Tendsto (fun ρ ↦ poleDist a (ρ, z)) (𝓝[>] 0) (𝓝 δ) := by
    simpa [habs] using tendsto_poleDist_slice_5d a z
  have hqt : Tendsto (fun ρ ↦ (z - a) / (2 * poleDist a (ρ, z))) (𝓝[>] 0) (𝓝 q) := by
    have h := (tendsto_const_nhds (x := z - a)).div (tendsto_const_nhds.mul hr)
      (mul_ne_zero two_ne_zero hδ.ne')
    rwa [hq] at h
  exact hqt.mul ((tendsto_slice_at_zero_5d hf).sub tendsto_const_nhds)

theorem tendsto_pole_quot_add_5d {f : ℝ × ℝ → ℝ} {a z c δ q : ℝ} (hδ : 0 < δ)
    (habs : |z - a| = δ) (hq : (poleDist a (0, z) + (z - a)) / (4 * δ) = q)
    (hf : ContinuousAt f (0, z)) :
    Tendsto (fun ρ ↦ ((poleDist a (ρ, z) + (z - a)) / (4 * poleDist a (ρ, z))) * (f (ρ, z) - c))
      (𝓝[>] 0) (𝓝 (q * (f (0, z) - c))) := by
  have hr : Tendsto (fun ρ ↦ poleDist a (ρ, z)) (𝓝[>] 0) (𝓝 δ) := by
    simpa [habs] using tendsto_poleDist_slice_5d a z
  have hqt : Tendsto (fun ρ ↦ (poleDist a (ρ, z) + (z - a)) / (4 * poleDist a (ρ, z)))
      (𝓝[>] 0) (𝓝 q) := by
    have hnum : Tendsto (fun ρ ↦ poleDist a (ρ, z) + (z - a)) (𝓝[>] 0)
        (𝓝 (poleDist a (0, z) + (z - a))) := by
      simpa [poleDist_zero_fst, habs] using hr.add (tendsto_const_nhds (x := z - a))
    have h := hnum.div ((tendsto_const_nhds (x := (4 : ℝ))).mul hr)
      (mul_ne_zero (by norm_num) hδ.ne')
    rwa [hq] at h
  exact hqt.mul ((tendsto_slice_at_zero_5d hf).sub tendsto_const_nhds)

theorem tendsto_pole_quot_sub_5d {f : ℝ × ℝ → ℝ} {a z c δ q : ℝ} (hδ : 0 < δ)
    (habs : |z - a| = δ) (hq : (poleDist a (0, z) - (z - a)) / (4 * δ) = q)
    (hf : ContinuousAt f (0, z)) :
    Tendsto (fun ρ ↦ ((poleDist a (ρ, z) - (z - a)) / (4 * poleDist a (ρ, z))) * (f (ρ, z) - c))
      (𝓝[>] 0) (𝓝 (q * (f (0, z) - c))) := by
  have hr : Tendsto (fun ρ ↦ poleDist a (ρ, z)) (𝓝[>] 0) (𝓝 δ) := by
    simpa [habs] using tendsto_poleDist_slice_5d a z
  have hqt : Tendsto (fun ρ ↦ (poleDist a (ρ, z) - (z - a)) / (4 * poleDist a (ρ, z)))
      (𝓝[>] 0) (𝓝 q) := by
    have hnum : Tendsto (fun ρ ↦ poleDist a (ρ, z) - (z - a)) (𝓝[>] 0)
        (𝓝 (poleDist a (0, z) - (z - a))) := by
      simpa [poleDist_zero_fst, habs] using hr.sub (tendsto_const_nhds (x := z - a))
    have h := hnum.div ((tendsto_const_nhds (x := (4 : ℝ))).mul hr)
      (mul_ne_zero (by norm_num) hδ.ne')
    rwa [hq] at h
  exact hqt.mul ((tendsto_slice_at_zero_5d hf).sub tendsto_const_nhds)

/-- Integrated $\alpha_z$-quadrature identity along a vertical line $\rho = \rho_0 > 0$ for any 5D
Weyl–Papapetrou vacuum triple `(u, v, α)` satisfying `IsWp5VacuumOn meridionalHalfPlane u v α`. -/
theorem alpha_sub_eq_of_wp5VacuumOn {u v α : ℝ × ℝ → ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α) {ρ₀ z_a z_b : ℝ} (hρ₀ : 0 < ρ₀) :
    α (ρ₀, z_b) - α (ρ₀, z_a) =
      -(1 / 2) * ((u (ρ₀, z_b) + v (ρ₀, z_b)) - (u (ρ₀, z_a) + v (ρ₀, z_a))) +
        (ρ₀ / 4) * ∫ z in z_a..z_b,
          (2 * partialRho u (ρ₀, z) * partialZ u (ρ₀, z) +
            2 * partialRho v (ρ₀, z) * partialZ v (ρ₀, z) +
            partialRho u (ρ₀, z) * partialZ v (ρ₀, z) +
            partialZ u (ρ₀, z) * partialRho v (ρ₀, z)) := by
  rw [isWp5VacuumOn_def] at hvac
  rcases hvac with ⟨hu_cd, hv_cd, hα_cd, _, _, hquad⟩
  have hρ₀_mem : ∀ z : ℝ, (ρ₀, z) ∈ meridionalHalfPlane := fun _ ↦ hρ₀
  have h_deriv : ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f meridionalHalfPlane →
      ∀ z ∈ uIcc z_a z_b, HasDerivAt (fun w ↦ f (ρ₀, w)) (partialZ f (ρ₀, z)) z := fun f hf z _ ↦
    hasDerivAt_partialZ_slice
      ((hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds (hρ₀_mem z))).differentiableAt
        (by norm_num))
  have h_cont_z : ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f meridionalHalfPlane →
      Continuous (fun z ↦ partialZ f (ρ₀, z)) := fun f hf ↦ by
    rw [continuous_iff_continuousAt]; intro z
    exact (contDiffAt_partialZ (m := 0)
      (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds (hρ₀_mem z)))
      (by norm_num)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have h_cont_r : ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f meridionalHalfPlane →
      Continuous (fun z ↦ partialRho f (ρ₀, z)) := fun f hf ↦ by
    rw [continuous_iff_continuousAt]; intro z
    exact (contDiffAt_partialRho (m := 0)
      (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds (hρ₀_mem z)))
      (by norm_num)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hαz_cont := h_cont_z α hα_cd
  have huz_cont := h_cont_z u hu_cd
  have hvz_cont := h_cont_z v hv_cd
  have hur_cont := h_cont_r u hu_cd
  have hvr_cont := h_cont_r v hv_cd
  have hint_α : IntervalIntegrable (fun z ↦ partialZ α (ρ₀, z)) volume z_a z_b :=
    hαz_cont.intervalIntegrable z_a z_b
  have hint_uv : IntervalIntegrable (fun z ↦ partialZ u (ρ₀, z) + partialZ v (ρ₀, z))
      volume z_a z_b :=
    (huz_cont.add hvz_cont).intervalIntegrable z_a z_b
  have hint_quad : IntervalIntegrable (fun z ↦
      2 * partialRho u (ρ₀, z) * partialZ u (ρ₀, z) +
        2 * partialRho v (ρ₀, z) * partialZ v (ρ₀, z) +
        partialRho u (ρ₀, z) * partialZ v (ρ₀, z) +
        partialZ u (ρ₀, z) * partialRho v (ρ₀, z)) volume z_a z_b :=
    (((((continuous_const.mul hur_cont).mul huz_cont).add
      ((continuous_const.mul hvr_cont).mul hvz_cont)).add (hur_cont.mul hvz_cont)).add
      (huz_cont.mul hvr_cont)).intervalIntegrable z_a z_b
  have hftc_α := intervalIntegral.integral_eq_sub_of_hasDerivAt (h_deriv α hα_cd) hint_α
  have hftc_uv := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz ↦ (h_deriv u hu_cd z hz).fun_add (h_deriv v hv_cd z hz)) hint_uv
  have heq : (fun z ↦ partialZ α (ρ₀, z)) =
      fun z ↦ -(1 / 2) * (partialZ u (ρ₀, z) + partialZ v (ρ₀, z)) +
        (ρ₀ / 4) * (2 * partialRho u (ρ₀, z) * partialZ u (ρ₀, z) +
          2 * partialRho v (ρ₀, z) * partialZ v (ρ₀, z) +
          partialRho u (ρ₀, z) * partialZ v (ρ₀, z) +
          partialZ u (ρ₀, z) * partialRho v (ρ₀, z)) := by
    ext z
    have hq := (hquad (ρ₀, z) (hρ₀_mem z)).2
    rw [hq, wp5AlphaZRhs_def]; dsimp only; field_simp [hρ₀.ne']; ring
  rw [← hftc_α, heq, intervalIntegral.integral_add (hint_uv.const_mul (-(1 / 2)))
    (hint_quad.const_mul (ρ₀ / 4)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hftc_uv]

theorem tendsto_scaled_integral_zero_5d {f : ℝ → ℝ → ℝ} {E : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : c ≠ 0) (hE_lim : Tendsto E (𝓝[>] 0) (𝓝 0))
    (hE_bd : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc a b, |ρ * f ρ z| ≤ E ρ) :
    Tendsto (fun ρ ↦ (ρ / c) * ∫ z in a..b, f ρ z) (𝓝[>] 0) (𝓝 0) := by
  have h_abs_bd : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      |(ρ / c) * ∫ z in a..b, f ρ z| ≤ (b - a) / |c| * E ρ := by
    filter_upwards [self_mem_nhdsWithin, hE_bd] with ρ (hρ : 0 < ρ) hρ_bd
    have h_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := E ρ / ρ) (f := f ρ) fun z hz ↦ by
        rw [uIoc_of_le hab] at hz
        have hb := hρ_bd z ⟨hz.1.le, hz.2⟩
        rw [Real.norm_eq_abs, le_div_iff₀ hρ, mul_comm |f ρ z| ρ, ← abs_of_pos hρ, ← abs_mul,
          abs_of_pos hρ]
        exact hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h_norm
    rw [abs_mul, abs_div, abs_of_pos hρ]
    have h_mul := mul_le_mul_of_nonneg_left h_norm (div_pos hρ (abs_pos.mpr hc)).le
    exact h_mul.trans_eq (by field_simp [hρ.ne', (abs_pos.mpr hc).ne'])
  have h_scale : Tendsto (fun ρ ↦ (b - a) / |c| * E ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hE_lim)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h_scale.neg) h_scale
    (h_abs_bd.mono fun _ h ↦ (abs_le.mp h).1) (h_abs_bd.mono fun _ h ↦ (abs_le.mp h).2)

/-- Limiting vacuum quadrature identity along an interior horizon subinterval
$[z_s + \varepsilon, z_n - \varepsilon]$: under uniform decay of $\rho Q_5(u, v)$,
$\alpha(0, z_n - \varepsilon) - \alpha(0, z_s + \varepsilon) =
\frac{1}{2}((u + v)(0, z_s + \varepsilon) - (u + v)(0, z_n - \varepsilon))$. -/
theorem alpha_sub_horizon_eq_of_wp5Vacuum {u v α : ℝ × ℝ → ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α) {z_s z_n ε aN aS uvN uvS : ℝ}
    (h_int : z_s + ε ≤ z_n - ε)
    (hαN : Tendsto (fun ρ ↦ α (ρ, z_n - ε)) (𝓝[>] 0) (𝓝 aN))
    (hαS : Tendsto (fun ρ ↦ α (ρ, z_s + ε)) (𝓝[>] 0) (𝓝 aS))
    (huvN : Tendsto (fun ρ ↦ u (ρ, z_n - ε) + v (ρ, z_n - ε)) (𝓝[>] 0) (𝓝 uvN))
    (huvS : Tendsto (fun ρ ↦ u (ρ, z_s + ε) + v (ρ, z_s + ε)) (𝓝[>] 0) (𝓝 uvS))
    (h_unif : ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ρ * (2 * partialRho u (ρ, z) * partialZ u (ρ, z) +
          2 * partialRho v (ρ, z) * partialZ v (ρ, z) +
          partialRho u (ρ, z) * partialZ v (ρ, z) +
          partialZ u (ρ, z) * partialRho v (ρ, z))| ≤ E ρ) :
    aN - aS = (1 / 2) * (uvS - uvN) := by
  obtain ⟨E, hE_lim, hE_bd⟩ := h_unif
  let Q : ℝ → ℝ → ℝ := fun ρ z ↦
    2 * partialRho u (ρ, z) * partialZ u (ρ, z) +
      2 * partialRho v (ρ, z) * partialZ v (ρ, z) +
      partialRho u (ρ, z) * partialZ v (ρ, z) +
      partialZ u (ρ, z) * partialRho v (ρ, z)
  have h_uv_term : Tendsto (fun ρ ↦
      -(1 / 2) * ((u (ρ, z_n - ε) + v (ρ, z_n - ε)) - (u (ρ, z_s + ε) + v (ρ, z_s + ε))))
      (𝓝[>] 0) (𝓝 ((1 / 2) * (uvS - uvN))) := by
    have ht := (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul (huvN.sub huvS)
    rwa [show -(1 / 2 : ℝ) * (uvN - uvS) = (1 / 2) * (uvS - uvN) by ring] at ht
  have h_int_zero :=
    tendsto_scaled_integral_zero_5d (c := 4) h_int (by norm_num) hE_lim hE_bd
  have h_diff_rhs : Tendsto (fun ρ ↦
      -(1 / 2) * ((u (ρ, z_n - ε) + v (ρ, z_n - ε)) - (u (ρ, z_s + ε) + v (ρ, z_s + ε))) +
        (ρ / 4) * ∫ z in (z_s + ε)..(z_n - ε), Q ρ z)
      (𝓝[>] 0) (𝓝 ((1 / 2) * (uvS - uvN))) := by
    simpa using h_uv_term.add h_int_zero
  have h_eq_ev : (fun ρ ↦ α (ρ, z_n - ε) - α (ρ, z_s + ε)) =ᶠ[𝓝[>] 0]
      (fun ρ ↦ -(1 / 2) * ((u (ρ, z_n - ε) + v (ρ, z_n - ε)) -
        (u (ρ, z_s + ε) + v (ρ, z_s + ε))) + (ρ / 4) * ∫ z in (z_s + ε)..(z_n - ε), Q ρ z) := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    exact alpha_sub_eq_of_wp5VacuumOn hvac hρ
  exact tendsto_nhds_unique (hαN.sub hαS) (h_diff_rhs.congr' h_eq_ev.symm)

/-- Integrated $\alpha_z$-quadrature identity along a vertical line $\rho = \varepsilon_0 > 0$
opposite a 5D NMS rod where $u = 2\log\rho + \bar{u}$ and $v = 2\log\rho + \bar{v}$. -/
theorem alpha_sub_nms_of_wp5Vacuum {u v uBar vBar α : ℝ × ℝ → ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (huBar_cd : ContDiffOn ℝ 1 uBar meridionalHalfPlane)
    (hvBar_cd : ContDiffOn ℝ 1 vBar meridionalHalfPlane)
    (hu_eq : ∀ p ∈ meridionalHalfPlane, u p = 2 * Real.log p.1 + uBar p)
    (hv_eq : ∀ p ∈ meridionalHalfPlane, v p = 2 * Real.log p.1 + vBar p)
    {ε₀ z_a z_b : ℝ} (hε₀ : 0 < ε₀) :
    α (ε₀, z_b) - α (ε₀, z_a) =
      (uBar (ε₀, z_b) + vBar (ε₀, z_b)) - (uBar (ε₀, z_a) + vBar (ε₀, z_a)) +
        (ε₀ / 4) * ∫ z in z_a..z_b,
          (2 * partialRho uBar (ε₀, z) * partialZ uBar (ε₀, z) +
            2 * partialRho vBar (ε₀, z) * partialZ vBar (ε₀, z) +
            partialRho uBar (ε₀, z) * partialZ vBar (ε₀, z) +
            partialZ uBar (ε₀, z) * partialRho vBar (ε₀, z)) := by
  have hε₀_mem : ∀ z : ℝ, (ε₀, z) ∈ meridionalHalfPlane := fun _ ↦ hε₀
  have h_r : ∀ (f fBar : ℝ × ℝ → ℝ), ContDiffOn ℝ 1 fBar meridionalHalfPlane →
      (∀ p ∈ meridionalHalfPlane, f p = 2 * Real.log p.1 + fBar p) →
      ∀ z : ℝ, partialRho f (ε₀, z) = 2 / ε₀ + partialRho fBar (ε₀, z) := by
    intro f fBar hfBar hf_eq z
    have hfd :=
      (hfBar.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds (hε₀_mem z))).differentiableAt
        one_ne_zero
    have hev : (fun r ↦ f (r, z)) =ᶠ[𝓝 ε₀] fun r ↦ 2 * Real.log r + fBar (r, z) := by
      filter_upwards [isOpen_Ioi.mem_nhds hε₀] with r hr; exact hf_eq (r, z) hr
    have hd : HasDerivAt (fun r ↦ 2 * Real.log r + fBar (r, z))
        (2 / ε₀ + partialRho fBar (ε₀, z)) ε₀ := by
      simpa [div_eq_mul_inv] using ((Real.hasDerivAt_log hε₀.ne').const_mul 2).fun_add
        (hasDerivAt_partialRho_slice hfd)
    rw [partialRho_def, hev.deriv_eq, hd.deriv]
  have h_z : ∀ (f fBar : ℝ × ℝ → ℝ), ContDiffOn ℝ 1 fBar meridionalHalfPlane →
      (∀ p ∈ meridionalHalfPlane, f p = 2 * Real.log p.1 + fBar p) →
      ∀ z : ℝ, partialZ f (ε₀, z) = partialZ fBar (ε₀, z) := by
    intro f fBar hfBar hf_eq z
    have hfd :=
      (hfBar.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds (hε₀_mem z))).differentiableAt
        one_ne_zero
    have hev : (fun y ↦ f (ε₀, y)) =ᶠ[𝓝 z] fun y ↦ 2 * Real.log ε₀ + fBar (ε₀, y) :=
      Filter.Eventually.of_forall fun y ↦ hf_eq (ε₀, y) hε₀
    rw [partialZ_def, hev.deriv_eq]
    simpa using ((hasDerivAt_const z (2 * Real.log ε₀)).fun_add
      (hasDerivAt_partialZ_slice hfd)).deriv
  have hur := h_r u uBar huBar_cd hu_eq
  have hvr := h_r v vBar hvBar_cd hv_eq
  have huz := h_z u uBar huBar_cd hu_eq
  have hvz := h_z v vBar hvBar_cd hv_eq
  have h_cont_z : ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 f meridionalHalfPlane →
      Continuous (fun z ↦ partialZ f (ε₀, z)) := fun f hf ↦ by
    rw [continuous_iff_continuousAt]; intro z
    exact (contDiffAt_partialZ (m := 0)
      (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds (hε₀_mem z)))
      (by norm_num)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have h_cont_r : ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 f meridionalHalfPlane →
      Continuous (fun z ↦ partialRho f (ε₀, z)) := fun f hf ↦ by
    rw [continuous_iff_continuousAt]; intro z
    exact (contDiffAt_partialRho (m := 0)
      (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds (hε₀_mem z)))
      (by norm_num)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have huBz := h_cont_z uBar huBar_cd
  have hvBz := h_cont_z vBar hvBar_cd
  have huBr := h_cont_r uBar huBar_cd
  have hvBr := h_cont_r vBar hvBar_cd
  have huB_deriv : ∀ z ∈ uIcc z_a z_b,
      HasDerivAt (fun y ↦ uBar (ε₀, y)) (partialZ uBar (ε₀, z)) z := fun z _ ↦
    hasDerivAt_partialZ_slice
      ((huBar_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds (hε₀_mem z))).differentiableAt
        one_ne_zero)
  have hvB_deriv : ∀ z ∈ uIcc z_a z_b,
      HasDerivAt (fun y ↦ vBar (ε₀, y)) (partialZ vBar (ε₀, z)) z := fun z _ ↦
    hasDerivAt_partialZ_slice
      ((hvBar_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds (hε₀_mem z))).differentiableAt
        one_ne_zero)
  have hint_sum : IntervalIntegrable (fun z ↦ partialZ uBar (ε₀, z) + partialZ vBar (ε₀, z))
      volume z_a z_b :=
    (huBz.add hvBz).intervalIntegrable z_a z_b
  have hftc_sum := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz ↦ (huB_deriv z hz).fun_add (hvB_deriv z hz)) hint_sum
  have hint_Q : IntervalIntegrable (fun z ↦
      2 * partialRho uBar (ε₀, z) * partialZ uBar (ε₀, z) +
        2 * partialRho vBar (ε₀, z) * partialZ vBar (ε₀, z) +
        partialRho uBar (ε₀, z) * partialZ vBar (ε₀, z) +
        partialZ uBar (ε₀, z) * partialRho vBar (ε₀, z)) volume z_a z_b :=
    (((((continuous_const.mul huBr).mul huBz).add
      ((continuous_const.mul hvBr).mul hvBz)).add (huBr.mul hvBz)).add
      (huBz.mul hvBr)).intervalIntegrable z_a z_b
  have h_base := alpha_sub_eq_of_wp5VacuumOn hvac hε₀ (z_a := z_a) (z_b := z_b)
  have heq_int : (fun z ↦
      2 * partialRho u (ε₀, z) * partialZ u (ε₀, z) +
        2 * partialRho v (ε₀, z) * partialZ v (ε₀, z) +
        partialRho u (ε₀, z) * partialZ v (ε₀, z) +
        partialZ u (ε₀, z) * partialRho v (ε₀, z)) =
      fun z ↦ (6 / ε₀) * (partialZ uBar (ε₀, z) + partialZ vBar (ε₀, z)) +
        (2 * partialRho uBar (ε₀, z) * partialZ uBar (ε₀, z) +
          2 * partialRho vBar (ε₀, z) * partialZ vBar (ε₀, z) +
          partialRho uBar (ε₀, z) * partialZ vBar (ε₀, z) +
          partialZ uBar (ε₀, z) * partialRho vBar (ε₀, z)) := by
    ext z; rw [hur z, hvr z, huz z, hvz z]; ring
  rw [h_base, heq_int, intervalIntegral.integral_add (hint_sum.const_mul (6 / ε₀)) hint_Q,
    intervalIntegral.integral_const_mul, hftc_sum, hu_eq (ε₀, z_b) hε₀, hu_eq (ε₀, z_a) hε₀,
    hv_eq (ε₀, z_b) hε₀, hv_eq (ε₀, z_a) hε₀]
  field_simp [hε₀.ne']; ring

/-- Limiting vertical-offset quadrature identity along a 5D NMS interior subinterval
$[z_s + \varepsilon, z_n - \varepsilon]$ as $\varepsilon_0 \to 0^+$. -/
theorem alpha_sub_nms_limit_of_wp5Vacuum {u v uBar vBar α : ℝ × ℝ → ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (huBar_cd : ContDiffOn ℝ 1 uBar meridionalHalfPlane)
    (hvBar_cd : ContDiffOn ℝ 1 vBar meridionalHalfPlane)
    (hu_eq : ∀ p ∈ meridionalHalfPlane, u p = 2 * Real.log p.1 + uBar p)
    (hv_eq : ∀ p ∈ meridionalHalfPlane, v p = 2 * Real.log p.1 + vBar p)
    {z_s z_n ε : ℝ} (h_int : z_s + ε ≤ z_n - ε)
    (h_unif : ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ε₀ * (2 * partialRho uBar (ε₀, z) * partialZ uBar (ε₀, z) +
          2 * partialRho vBar (ε₀, z) * partialZ vBar (ε₀, z) +
          partialRho uBar (ε₀, z) * partialZ vBar (ε₀, z) +
          partialZ uBar (ε₀, z) * partialRho vBar (ε₀, z))| ≤ E ε₀) :
    Tendsto (fun ε₀ ↦ (α (ε₀, z_n - ε) - α (ε₀, z_s + ε)) -
      ((uBar (ε₀, z_n - ε) + vBar (ε₀, z_n - ε)) -
        (uBar (ε₀, z_s + ε) + vBar (ε₀, z_s + ε)))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨E, hE_lim, hE_bd⟩ := h_unif
  let Qbar : ℝ → ℝ → ℝ := fun ε₀ z ↦
    2 * partialRho uBar (ε₀, z) * partialZ uBar (ε₀, z) +
      2 * partialRho vBar (ε₀, z) * partialZ vBar (ε₀, z) +
      partialRho uBar (ε₀, z) * partialZ vBar (ε₀, z) +
      partialZ uBar (ε₀, z) * partialRho vBar (ε₀, z)
  have h_eq_ev : (fun ε₀ ↦ (α (ε₀, z_n - ε) - α (ε₀, z_s + ε)) -
      ((uBar (ε₀, z_n - ε) + vBar (ε₀, z_n - ε)) -
        (uBar (ε₀, z_s + ε) + vBar (ε₀, z_s + ε)))) =ᶠ[𝓝[>] 0]
      (fun ε₀ ↦ (ε₀ / 4) * ∫ z in (z_s + ε)..(z_n - ε), Qbar ε₀ z) := by
    filter_upwards [self_mem_nhdsWithin] with ε₀ (hε₀ : 0 < ε₀)
    linarith [alpha_sub_nms_of_wp5Vacuum hvac huBar_cd hvBar_cd hu_eq hv_eq hε₀
      (z_a := z_s + ε) (z_b := z_n - ε)]
  have h_lim := tendsto_scaled_integral_zero_5d (c := 4) h_int (by norm_num) hE_lim hE_bd
  exact h_lim.congr' h_eq_ev.symm

end PropagationHelpers

/-! ### 2. Propagation Across a Corner (Section 6.1) -/

section CornerPropagation

private theorem wp5_defect_diff_across_corner_of_exp {u v α uHat vHat : ℝ × ℝ → ℝ}
    {z_c z₁ z₂ b₁ b₂ : ℝ}
    (hz₂ : z₂ < z_c) (hz₁ : z_c < z₁)
    (hb₁ : ∀ z ∈ Ioo z_c z₁, HasWp5LogAngleDefect10At u α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_c, HasWp5LogAngleDefect01At v α z b₂)
    (huHat_cont : ∃ U ∈ 𝓝 (0, z_c), ContinuousOn uHat U)
    (hvHat_cont : ∃ V ∈ 𝓝 (0, z_c), ContinuousOn vHat V)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z_c), 0 < p.1 → u p = upperRayGreen z_c p + uHat p)
    (hv_eq : ∀ᶠ p in 𝓝 (0, z_c), 0 < p.1 → v p = lowerRayGreen z_c p + vHat p)
    (hα_exp : ∃ cHat : ℝ, ∃ err : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z_c), ContinuousOn err W) ∧
      ∀ᶠ p in 𝓝 (0, z_c), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_c p) +
          ((poleDist z_c p + (p.2 - z_c)) / (4 * poleDist z_c p)) * (uHat p - uHat (0, z_c)) +
          ((poleDist z_c p - (p.2 - z_c)) / (4 * poleDist z_c p)) * (vHat p - vHat (0, z_c)) +
          cHat + err p) :
    b₁ - b₂ = (1 / 2) * (vHat (0, z_c) - uHat (0, z_c)) := by
  obtain ⟨U_u, hU_u, hu_on⟩ := huHat_cont
  obtain ⟨V_v, hV_v, hv_on⟩ := hvHat_cont
  obtain ⟨cHat, err, ⟨W_e, hW_e, he_on⟩, hα⟩ := hα_exp
  have ht_p := tendsto_zero_add_5d z_c
  have ht_m := tendsto_zero_sub_5d z_c
  have hev_u_p := ht_p.eventually (continuousAt_slice_of_continuousOn_5d hU_u hu_on)
  have hev_u_m := ht_m.eventually (continuousAt_slice_of_continuousOn_5d hU_u hu_on)
  have hev_v_p := ht_p.eventually (continuousAt_slice_of_continuousOn_5d hV_v hv_on)
  have hev_v_m := ht_m.eventually (continuousAt_slice_of_continuousOn_5d hV_v hv_on)
  have hev_e_p := ht_p.eventually (continuousAt_slice_of_continuousOn_5d hW_e he_on)
  have hev_e_m := ht_m.eventually (continuousAt_slice_of_continuousOn_5d hW_e he_on)
  have hev_up := ht_p.eventually (eventually_eventually_nhds.mpr hu_eq)
  have hev_vm := ht_m.eventually (eventually_eventually_nhds.mpr hv_eq)
  have hev_αp := ht_p.eventually (eventually_eventually_nhds.mpr hα)
  have hev_αm := ht_m.eventually (eventually_eventually_nhds.mpr hα)
  have hev_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z_c + ε ∈ Ioo z_c z₁ ∧ z_c - ε ∈ Ioo z₂ z_c := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (sub_pos.mpr hz₁),
      Ioo_mem_nhdsGT (sub_pos.mpr hz₂)] with ε hε h1 h2
    exact ⟨⟨by linarith [hε.out], by linarith [h1.2]⟩, ⟨by linarith [h2.2], by linarith [hε.out]⟩⟩
  have h_id_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      b₁ - b₂ =
        (1 / 2) * (vHat (0, z_c - ε) - uHat (0, z_c + ε)) +
          ((1 / 2) * (uHat (0, z_c + ε) - uHat (0, z_c)) -
            (1 / 2) * (vHat (0, z_c - ε) - vHat (0, z_c)) +
            (err (0, z_c + ε) - err (0, z_c - ε))) := by
    filter_upwards [self_mem_nhdsWithin, hev_int, hev_u_p, hev_u_m, hev_v_p, hev_v_m,
      hev_e_p, hev_e_m, hev_up, hev_vm, hev_αp, hev_αm] with
      ε (hε : 0 < ε) ⟨h1, h2⟩ huCp huCm hvCp hvCm heCp heCm hup hvm hαp hαm
    have ht_slice : ∀ z : ℝ, Tendsto (fun ρ : ℝ ↦ (ρ, z)) (𝓝[>] 0) (𝓝 (0, z)) := fun z ↦
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id.prodMk continuous_const : Continuous fun ρ : ℝ ↦ (ρ, z)).tendsto 0)
    have h_uBar : Tendsto (fun ρ ↦ u (ρ, z_c + ε) - 2 * Real.log ρ) (𝓝[>] 0)
        (𝓝 (uHat (0, z_c + ε) - Real.log (2 * ε))) := by
      have ht := (tendsto_upperRayGreen_sub_two_log_nhdsWithin_zero_5d (z₀ := z_c) hε).add
        (tendsto_slice_at_zero_5d huCp)
      rw [show -Real.log (2 * ε) + uHat (0, z_c + ε) = uHat (0, z_c + ε) - Real.log (2 * ε) by
        ring] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin, (ht_slice (z_c + ε)).eventually hup] with ρ hρ hp
      rw [hp hρ]; ring
    have h_vBar : Tendsto (fun ρ ↦ v (ρ, z_c - ε) - 2 * Real.log ρ) (𝓝[>] 0)
        (𝓝 (vHat (0, z_c - ε) - Real.log (2 * ε))) := by
      have ht := (tendsto_lowerRayGreen_sub_two_log_nhdsWithin_zero_5d (z₀ := z_c) hε).add
        (tendsto_slice_at_zero_5d hvCm)
      rw [show -Real.log (2 * ε) + vHat (0, z_c - ε) = vHat (0, z_c - ε) - Real.log (2 * ε) by
        ring] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin, (ht_slice (z_c - ε)).eventually hvm] with ρ hρ hp
      rw [hp hρ]; ring
    have habs_p : |(z_c + ε) - z_c| = ε := by rw [add_sub_cancel_left, abs_of_pos hε]
    have habs_m : |(z_c - ε) - z_c| = ε := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
    have hp_0 : poleDist z_c (0, z_c + ε) = ε := by rw [poleDist_zero_fst, habs_p]
    have hm_0 : poleDist z_c (0, z_c - ε) = ε := by rw [poleDist_zero_fst, habs_m]
    set aN := -(1 / 2) * Real.log ε + (1 / 2) * (uHat (0, z_c + ε) - uHat (0, z_c)) +
      0 * (vHat (0, z_c + ε) - vHat (0, z_c)) + cHat + err (0, z_c + ε)
    set aS := -(1 / 2) * Real.log ε + 0 * (uHat (0, z_c - ε) - uHat (0, z_c)) +
      (1 / 2) * (vHat (0, z_c - ε) - vHat (0, z_c)) + cHat + err (0, z_c - ε)
    have h_α_p : Tendsto (fun ρ ↦ α (ρ, z_c + ε)) (𝓝[>] 0) (𝓝 aN) := by
      have hlog := (tendsto_log_poleDist_slice_5d (a := z_c) hε habs_p).const_mul (-(1 / 2 : ℝ))
      have hf1 := tendsto_pole_quot_add_5d (a := z_c) (c := uHat (0, z_c)) (q := 1 / 2) hε habs_p
        (by rw [hp_0]; field_simp [hε.ne']; ring) huCp
      have hf2 := tendsto_pole_quot_sub_5d (a := z_c) (c := vHat (0, z_c)) (q := 0) hε habs_p
        (by rw [hp_0]; field_simp [hε.ne']; ring) hvCp
      refine (((((hlog.add hf1).add hf2).add (tendsto_const_nhds (x := cHat))).add
        (tendsto_slice_at_zero_5d heCp))).congr' ?_
      filter_upwards [self_mem_nhdsWithin, (ht_slice (z_c + ε)).eventually hαp] with ρ hρ hp
      exact (hp hρ).symm
    have h_α_m : Tendsto (fun ρ ↦ α (ρ, z_c - ε)) (𝓝[>] 0) (𝓝 aS) := by
      have hlog := (tendsto_log_poleDist_slice_5d (a := z_c) hε habs_m).const_mul (-(1 / 2 : ℝ))
      have hf1 := tendsto_pole_quot_add_5d (a := z_c) (c := uHat (0, z_c)) (q := 0) hε habs_m
        (by rw [hm_0]; field_simp [hε.ne']; ring) huCm
      have hf2 := tendsto_pole_quot_sub_5d (a := z_c) (c := vHat (0, z_c)) (q := 1 / 2) hε habs_m
        (by rw [hm_0]; field_simp [hε.ne']; ring) hvCm
      refine (((((hlog.add hf1).add hf2).add (tendsto_const_nhds (x := cHat))).add
        (tendsto_slice_at_zero_5d heCm))).congr' ?_
      filter_upwards [self_mem_nhdsWithin, (ht_slice (z_c - ε)).eventually hαm] with ρ hρ hp
      exact (hp hρ).symm
    have hb1_eq : b₁ = aN - (1 / 2) * (uHat (0, z_c + ε) - Real.log (2 * ε)) := by
      have hdef := (hasWp5LogAngleDefect10At_iff _ _ _ _).mp (hb₁ (z_c + ε) h1)
      have hdef' : Tendsto (fun ρ ↦ wp5AngleDefectExpr10 u α (ρ, z_c + ε)) (𝓝[>] 0)
          (𝓝 (aN - (1 / 2) * (uHat (0, z_c + ε) - Real.log (2 * ε)))) := by
        refine (h_α_p.sub (h_uBar.const_mul (1 / 2 : ℝ))).congr' ?_
        filter_upwards with ρ; rw [wp5AngleDefectExpr10_def]; ring
      exact tendsto_nhds_unique hdef hdef'
    have hb2_eq : b₂ = aS - (1 / 2) * (vHat (0, z_c - ε) - Real.log (2 * ε)) := by
      have hdef := (hasWp5LogAngleDefect01At_iff _ _ _ _).mp (hb₂ (z_c - ε) h2)
      have hdef' : Tendsto (fun ρ ↦ wp5AngleDefectExpr01 v α (ρ, z_c - ε)) (𝓝[>] 0)
          (𝓝 (aS - (1 / 2) * (vHat (0, z_c - ε) - Real.log (2 * ε)))) := by
        refine (h_α_m.sub (h_vBar.const_mul (1 / 2 : ℝ))).congr' ?_
        filter_upwards with ρ; rw [wp5AngleDefectExpr01_def]; ring
      exact tendsto_nhds_unique hdef hdef'
    rw [hb1_eq, hb2_eq]; dsimp only [aN, aS]; ring
  have h_u0 := (hu_on (0, z_c) (mem_of_mem_nhds hU_u)).continuousAt hU_u
  have h_v0 := (hv_on (0, z_c) (mem_of_mem_nhds hV_v)).continuousAt hV_v
  have h_e0 := (he_on (0, z_c) (mem_of_mem_nhds hW_e)).continuousAt hW_e
  have h_t1 := ((h_v0.tendsto.comp ht_m).sub (h_u0.tendsto.comp ht_p)).const_mul (1 / 2 : ℝ)
  have h_t2 := ((((h_u0.tendsto.comp ht_p).sub (tendsto_const_nhds (x := uHat (0, z_c)))).const_mul
      (1 / 2 : ℝ)).sub
    (((h_v0.tendsto.comp ht_m).sub (tendsto_const_nhds (x := vHat (0, z_c)))).const_mul
      (1 / 2 : ℝ))).add
    ((h_e0.tendsto.comp ht_p).sub (h_e0.tendsto.comp ht_m))
  have h_tot := h_t1.add h_t2
  dsimp only [Function.comp_def] at h_tot
  rw [show (1 / 2) * (vHat (0, z_c) - uHat (0, z_c)) +
      ((1 / 2) * (uHat (0, z_c) - uHat (0, z_c)) -
        (1 / 2) * (vHat (0, z_c) - vHat (0, z_c)) + (err (0, z_c) - err (0, z_c))) =
      (1 / 2) * (vHat (0, z_c) - uHat (0, z_c)) by ring] at h_tot
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' h_id_ev) h_tot

/-- Formal equivalence between `(1, 0)` and `(0, 1)` logarithmic angle defect predicates when
exchanging the metric potential argument $u \leftrightarrow v$. -/
theorem hasWp5LogAngleDefect10At_iff_01At (f α : ℝ × ℝ → ℝ) (z₀ b : ℝ) :
    HasWp5LogAngleDefect10At f α z₀ b ↔ HasWp5LogAngleDefect01At f α z₀ b := by
  rw [hasWp5LogAngleDefect10At_iff, hasWp5LogAngleDefect01At_iff]
  simp only [wp5AngleDefectExpr10_def, wp5AngleDefectExpr01_def]

/-- Propagation of conical singularities across a corner $C = (0, z_c)$ where a $(1, 0)$ north axis
rod $\Gamma_1 = (z_c, z_1)$ (logarithmic angle defect $b_1$) meets a $(0, 1)$ south axis rod
$\Gamma_2 = (z_2, z_c)$ (logarithmic angle defect $b_2$):
given a 5D Weyl–Papapetrou vacuum solution $(u, v, \alpha)$ on `meridionalHalfPlane` and $C^1$
corner expansions $u = G_{\{z > z_c\}} + \hat{u}$, $v = G_{\{z < z_c\}} + \hat{v}$ near $C$,
deriving the corner $\alpha$-expansion via `wp5_alpha_expansion_corner`, the difference of
logarithmic angle defects is
$$b_1 - b_2 = \frac{1}{2}(\hat{v}(0, z_c) - \hat{u}(0, z_c)).$$ -/
theorem wp5_defect_diff_across_corner {u v α uHat vHat : ℝ × ℝ → ℝ} {z_c z₁ z₂ b₁ b₂ : ℝ}
    (hz₂ : z₂ < z_c) (hz₁ : z_c < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hb₁ : ∀ z ∈ Ioo z_c z₁, HasWp5LogAngleDefect10At u α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_c, HasWp5LogAngleDefect01At v α z b₂)
    (huHat_cd : ∃ U ∈ 𝓝 (0, z_c), ContDiffOn ℝ 1 uHat U)
    (hvHat_cd : ∃ V ∈ 𝓝 (0, z_c), ContDiffOn ℝ 1 vHat V)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z_c), 0 < p.1 → u p = upperRayGreen z_c p + uHat p)
    (hv_eq : ∀ᶠ p in 𝓝 (0, z_c), 0 < p.1 → v p = lowerRayGreen z_c p + vHat p) :
    b₁ - b₂ = (1 / 2) * (vHat (0, z_c) - uHat (0, z_c)) := by
  obtain ⟨U, hU, huHat⟩ := huHat_cd
  obtain ⟨V, hV, hvHat⟩ := hvHat_cd
  exact wp5_defect_diff_across_corner_of_exp hz₂ hz₁ hb₁ hb₂
    ⟨U, hU, huHat.continuousOn⟩ ⟨V, hV, hvHat.continuousOn⟩ hu_eq hv_eq
    (wp5_alpha_expansion_corner hvac hU hV huHat hvHat hu_eq hv_eq)

/-- Swapped $(0, 1)$-north / $(1, 0)$-south corner propagation formula obtained by exchanging
$(u, v)$ in `wp5_defect_diff_across_corner`:
$$b_1 - b_2 = \frac{1}{2}(\hat{u}(0, z_c) - \hat{v}(0, z_c)).$$ -/
theorem wp5_defect_diff_across_corner_swap {u v α uHat vHat : ℝ × ℝ → ℝ} {z_c z₁ z₂ b₁ b₂ : ℝ}
    (hz₂ : z₂ < z_c) (hz₁ : z_c < z₁)
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hb₁ : ∀ z ∈ Ioo z_c z₁, HasWp5LogAngleDefect01At v α z b₁)
    (hb₂ : ∀ z ∈ Ioo z₂ z_c, HasWp5LogAngleDefect10At u α z b₂)
    (huHat_cd : ∃ U ∈ 𝓝 (0, z_c), ContDiffOn ℝ 1 uHat U)
    (hvHat_cd : ∃ V ∈ 𝓝 (0, z_c), ContDiffOn ℝ 1 vHat V)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z_c), 0 < p.1 → u p = lowerRayGreen z_c p + uHat p)
    (hv_eq : ∀ᶠ p in 𝓝 (0, z_c), 0 < p.1 → v p = upperRayGreen z_c p + vHat p) :
    b₁ - b₂ = (1 / 2) * (uHat (0, z_c) - vHat (0, z_c)) :=
  wp5_defect_diff_across_corner hz₂ hz₁ hvac.swap
    (fun z hz ↦ (hasWp5LogAngleDefect10At_iff_01At v α z b₁).mpr (hb₁ z hz))
    (fun z hz ↦ (hasWp5LogAngleDefect10At_iff_01At u α z b₂).mp (hb₂ z hz))
    hvHat_cd huHat_cd hv_eq hu_eq

end CornerPropagation

end Papers.arxiv_2105_13260
