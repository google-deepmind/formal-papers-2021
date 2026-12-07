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

public import Papers.arxiv_2105_13260.PoleExpansions4D
public import Papers.arxiv_2105_13260.SchwarzschildAndDefect4D

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Propagation of Conical Singularities Across 4D Horizon and NMS Rods

Exact propagation formulas for the difference $b_1 - b_2$ of logarithmic angle defects across
horizon rods and negative-mass singularity (NMS) rods in 4D Weyl–Papapetrou static vacuum
spacetimes, deriving the pole $\alpha$-expansions and uniform vertical-offset decay directly
from $C^1$ regularity of the renormalized potentials via `PoleExpansions4D`.

## Main declarations

- **Axis-renormalization limits**: `tendsto_upperRayGreen_sub_two_log_nhdsWithin_zero`,
  `tendsto_lowerRayGreen_sub_two_log_nhdsWithin_zero`, `tendsto_pole_rays_on_horizon`.
- **Vacuum quadrature lemmas**: `alpha_sub_eq_of_wp4VacuumOn`,
  `alpha_sub_horizon_eq_of_vacuum`, `alpha_sub_nms_of_vacuum`, `alpha_sub_nms_limit_of_vacuum`.
- **Propagation across horizon and NMS rods**: `conical_propagation_horizon_4D`,
  `conical_propagation_nms_4D`, `conical_propagation_4D`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 3 (``), ``–``:
  `conical_propagation_horizon_4D`.
- Section 3, ``–``:
  `conical_propagation_nms_4D`.
- Proposition `` (``): `conical_propagation_4D`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Topology
open Filter MeasureTheory Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Axis Limits of Ray Renormalizations -/

section RayAxisLimits

/-- Axis limit $\lim_{\rho \to 0^+} (G_{\{z > z_n\}}(\rho, z_n + \varepsilon) - 2 \log \rho) =
-\log(2 \varepsilon)$ for $\varepsilon > 0$. -/
theorem tendsto_upperRayGreen_sub_two_log_nhdsWithin_zero {z_n ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ρ ↦ upperRayGreen z_n (ρ, z_n + ε) - 2 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (-Real.log (2 * ε))) := by
  have h1 : Tendsto (fun ρ ↦ lowerRayGreen z_n (ρ, z_n + ε)) (𝓝[>] 0)
      (𝓝 (Real.log (2 * ((z_n + ε) - z_n)))) :=
    tendsto_lowerRayGreen_nhdsWithin_zero_of_gt (by linarith)
  rw [show (z_n + ε) - z_n = ε by ring] at h1
  refine h1.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hpart := lowerRayGreen_add_upperRayGreen (a := z_n) (p := (ρ, z_n + ε)) hρ
  rw [zAxisGreen_apply] at hpart; linarith

/-- Axis limit $\lim_{\rho \to 0^+} (G_{\{z < z_s\}}(\rho, z_s - \varepsilon) - 2 \log \rho) =
-\log(2 \varepsilon)$ for $\varepsilon > 0$. -/
theorem tendsto_lowerRayGreen_sub_two_log_nhdsWithin_zero {z_s ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ρ ↦ lowerRayGreen z_s (ρ, z_s - ε) - 2 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (-Real.log (2 * ε))) := by
  have h1 : Tendsto (fun ρ ↦ upperRayGreen z_s (ρ, z_s - ε)) (𝓝[>] 0)
      (𝓝 (Real.log (2 * (z_s - (z_s - ε))))) :=
    tendsto_upperRayGreen_nhdsWithin_zero_of_lt (by linarith)
  rw [show z_s - (z_s - ε) = ε by ring] at h1
  refine h1.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hpart := lowerRayGreen_add_upperRayGreen (a := z_s) (p := (ρ, z_s - ε)) hρ
  rw [zAxisGreen_apply] at hpart; linarith

/-- On the horizon interior ($z_s < z < z_n$), the upper-ray pole expansion at $N = (0, z_n)$ gives
$\lim_{\rho \to 0^+} G_{\{z > z_n\}}(\rho, z) = \log(2(z_n - z))$, while at $S = (0, z_s)$ it
gives $\lim_{\rho \to 0^+} G_{\{z < z_s\}}(\rho, z) = \log(2(z - z_s))$. -/
theorem tendsto_pole_rays_on_horizon {z_s z_n z : ℝ} (hzs : z_s < z) (hzn : z < z_n) :
    Tendsto (fun ρ ↦ upperRayGreen z_n (ρ, z)) (𝓝[>] 0) (𝓝 (Real.log (2 * (z_n - z)))) ∧
      Tendsto (fun ρ ↦ lowerRayGreen z_s (ρ, z)) (𝓝[>] 0) (𝓝 (Real.log (2 * (z - z_s)))) :=
  ⟨tendsto_upperRayGreen_nhdsWithin_zero_of_lt hzn, tendsto_lowerRayGreen_nhdsWithin_zero_of_gt hzs⟩

private theorem lowerRayGreen_pole_symm (z_n z_s ε₀ ε : ℝ) :
    lowerRayGreen z_n (ε₀, z_n - ε) = upperRayGreen z_s (ε₀, z_s + ε) := by
  rw [lowerRayGreen_def, upperRayGreen_def, lowerRayArg_apply, upperRayArg_apply, poleDist_def,
    poleDist_def, show z_n - ε - z_n = -ε by ring, show z_s + ε - z_s = ε by ring]; ring_nf

private theorem zAxisGreen_pole_symm (z_n z_s ε₀ ε : ℝ) :
    zAxisGreen (ε₀, z_n - ε) = zAxisGreen (ε₀, z_s + ε) := by simp [zAxisGreen_apply]

private theorem tendsto_slice_nhdsWithin (z : ℝ) :
    Tendsto (fun ρ : ℝ ↦ (ρ, z)) (𝓝[>] 0) (𝓝 (0, z)) :=
  tendsto_nhdsWithin_of_tendsto_nhds
    ((continuous_id.prodMk continuous_const : Continuous fun ρ : ℝ ↦ (ρ, z)).tendsto 0)

private theorem tendsto_poleDist_slice (a z : ℝ) :
    Tendsto (fun ρ ↦ poleDist a (ρ, z)) (𝓝[>] 0) (𝓝 |z - a|) := by
  simpa [poleDist_zero_fst, Function.comp_def] using
    (continuous_poleDist a).continuousAt.tendsto.comp (tendsto_slice_nhdsWithin z)

private theorem continuousAt_slice_of_continuousOn {f : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hU : U ∈ 𝓝 p₀) (hf : ContinuousOn f U) : ∀ᶠ p in 𝓝 p₀, ContinuousAt f p :=
  Filter.eventually_of_mem (interior_mem_nhds.mpr hU) fun _ hp ↦
    hf.continuousAt (mem_nhds_iff.mpr ⟨interior U, interior_subset, isOpen_interior, hp⟩)

private theorem tendsto_slice_at_zero {f : ℝ × ℝ → ℝ} {z : ℝ} (hc : ContinuousAt f (0, z)) :
    Tendsto (fun ρ ↦ f (ρ, z)) (𝓝[>] 0) (𝓝 (f (0, z))) :=
  hc.tendsto.comp (tendsto_slice_nhdsWithin z)

private theorem tendsto_zero_shift (z s : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((0 : ℝ), z + s * ε)) (𝓝[>] 0) (𝓝 ((0 : ℝ), z)) := by
  simpa using tendsto_nhdsWithin_of_tendsto_nhds
    ((continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)) :
      Continuous fun ε : ℝ ↦ ((0 : ℝ), z + s * ε)).tendsto 0)

private theorem tendsto_log_poleDist_slice {a z δ : ℝ} (hδ : 0 < δ) (habs : |z - a| = δ) :
    Tendsto (fun ρ ↦ Real.log (poleDist a (ρ, z))) (𝓝[>] 0) (𝓝 (Real.log δ)) :=
  (Real.continuousAt_log hδ.ne').tendsto.comp (by simpa [habs] using tendsto_poleDist_slice a z)

private theorem tendsto_pole_quot_mul {f : ℝ × ℝ → ℝ} {a d ε c : ℝ}
    (hε : 0 < ε) (hd : d = 1 ∨ d = -1) (hf : ContinuousAt f (0, a + d * ε)) :
    Tendsto (fun ρ ↦ (((a + d * ε) - a) / (2 * poleDist a (ρ, a + d * ε))) * (f (ρ, a + d * ε) - c))
      (𝓝[>] 0) (𝓝 ((d / 2) * (f (0, a + d * ε) - c))) := by
  have habs : |(a + d * ε) - a| = ε := by rcases hd with rfl | rfl <;> simp [abs_of_pos hε]
  have hr : Tendsto (fun ρ ↦ poleDist a (ρ, a + d * ε)) (𝓝[>] 0) (𝓝 ε) := by
    have h0 := tendsto_poleDist_slice a (a + d * ε); rwa [habs] at h0
  have hqt : Tendsto (fun ρ ↦ ((a + d * ε) - a) / (2 * poleDist a (ρ, a + d * ε)))
      (𝓝[>] 0) (𝓝 (d / 2)) := by
    have h := (tendsto_const_nhds (x := (a + d * ε) - a)).div (tendsto_const_nhds.mul hr)
      (mul_ne_zero two_ne_zero hε.ne')
    rwa [show ((a + d * ε) - a) / (2 * ε) = d / 2 by rw [add_sub_cancel_left]; field_simp [hε.ne']]
      at h
  exact hqt.mul ((tendsto_slice_at_zero hf).sub tendsto_const_nhds)

end RayAxisLimits

/-! ### 2. Vacuum Quadrature Integration on Horizon and NMS Intervals -/

section VacuumRodIntegrals

private theorem continuous_partialRho_slice {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    Continuous (fun z ↦ partialRho f (ρ₀, z)) :=
  continuous_iff_continuousAt.mpr fun _ ↦ (contDiffAt_partialRho (m := 0)
    (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hρ₀)) (by norm_num)).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

private theorem continuous_partialZ_slice {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f meridionalHalfPlane) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    Continuous (fun z ↦ partialZ f (ρ₀, z)) :=
  continuous_iff_continuousAt.mpr fun _ ↦ (contDiffAt_partialZ (m := 0)
    (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hρ₀)) (by norm_num)).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

private theorem intervalIntegral_partialZ_eq {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f meridionalHalfPlane) {ρ₀ z_a z_b : ℝ} (hρ₀ : 0 < ρ₀) :
    ∫ z in z_a..z_b, partialZ f (ρ₀, z) = f (ρ₀, z_b) - f (ρ₀, z_a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ f (ρ₀, z))
    (fun z _ ↦ hasDerivAt_partialZ_slice (p := (ρ₀, z))
      ((hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hρ₀)).differentiableAt one_ne_zero))
    ((continuous_partialZ_slice hf hρ₀).intervalIntegrable z_a z_b)

/-- Along a vertical line $\rho = \rho_0 > 0$ inside `meridionalHalfPlane`, a 4D vacuum pair
$(u, \alpha)$ satisfying `IsWp4VacuumOn meridionalHalfPlane u α` satisfies the exact integrated
$\alpha_z$-quadrature identity
$\alpha(\rho_0, z_b) - \alpha(\rho_0, z_a) = -\frac{1}{2}(u(\rho_0, z_b) - u(\rho_0, z_a)) +
\frac{\rho_0}{2} \int_{z_a}^{z_b} u_\rho(\rho_0, z) u_z(\rho_0, z)\,dz$. -/
theorem alpha_sub_eq_of_wp4VacuumOn {u α : ℝ × ℝ → ℝ}
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α) {ρ₀ z_a z_b : ℝ} (hρ₀ : 0 < ρ₀) :
    α (ρ₀, z_b) - α (ρ₀, z_a) = -(1 / 2) * (u (ρ₀, z_b) - u (ρ₀, z_a)) +
      (ρ₀ / 2) * ∫ z in z_a..z_b, partialRho u (ρ₀, z) * partialZ u (ρ₀, z) := by
  rw [isWp4VacuumOn_def] at hvac; rcases hvac with ⟨hu_cd, hα_cd, _, hquad⟩
  have hu1 := hu_cd.of_le one_le_two
  have hint_u : IntervalIntegrable (fun z ↦ partialZ u (ρ₀, z)) volume z_a z_b :=
    (continuous_partialZ_slice hu1 hρ₀).intervalIntegrable z_a z_b
  have hint_prod : IntervalIntegrable (fun z ↦ partialRho u (ρ₀, z) * partialZ u (ρ₀, z))
      volume z_a z_b := ((continuous_partialRho_slice hu_cd hρ₀).mul
        (continuous_partialZ_slice hu1 hρ₀)).intervalIntegrable z_a z_b
  have heq : (fun z ↦ partialZ α (ρ₀, z)) = fun z ↦ -(1 / 2) * partialZ u (ρ₀, z) +
      (ρ₀ / 2) * (partialRho u (ρ₀, z) * partialZ u (ρ₀, z)) := by
    ext z; rw [(hquad (ρ₀, z) hρ₀).2, wp4AlphaZRhs_def]; dsimp only
    field_simp [hρ₀.ne']; ring
  rw [← intervalIntegral_partialZ_eq (hα_cd.of_le one_le_two) hρ₀, heq,
    intervalIntegral.integral_add (hint_u.const_mul (-(1 / 2))) (hint_prod.const_mul (ρ₀ / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_partialZ_eq hu1 hρ₀]

private theorem tendsto_scaled_integral_zero {f : ℝ → ℝ → ℝ} {E : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hE_lim : Tendsto E (𝓝[>] 0) (𝓝 0))
    (hE_bd : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc a b, |ρ * f ρ z| ≤ E ρ) :
    Tendsto (fun ρ ↦ (ρ / 2) * ∫ z in a..b, f ρ z) (𝓝[>] 0) (𝓝 0) := by
  have h_abs_bd : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), |(ρ / 2) * ∫ z in a..b, f ρ z| ≤ (b - a) / 2 * E ρ := by
    filter_upwards [self_mem_nhdsWithin, hE_bd] with ρ (hρ : 0 < ρ) hρ_bd
    have h_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := E ρ / ρ) (f := f ρ) fun z hz ↦ by
        rw [uIoc_of_le hab] at hz
        rw [Real.norm_eq_abs, le_div_iff₀ hρ, mul_comm |f ρ z| ρ, ← abs_of_pos hρ, ← abs_mul,
          abs_of_pos hρ]
        exact hρ_bd z ⟨hz.1.le, hz.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h_norm
    rw [abs_mul, abs_of_pos (div_pos hρ two_pos)]
    exact (mul_le_mul_of_nonneg_left h_norm (div_pos hρ two_pos).le).trans_eq
      (by field_simp [hρ.ne'])
  have h_scale : Tendsto (fun ρ ↦ (b - a) / 2 * E ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hE_lim)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h_scale.neg) h_scale
    (h_abs_bd.mono fun _ h ↦ (abs_le.mp h).1) (h_abs_bd.mono fun _ h ↦ (abs_le.mp h).2)

/-- Along a horizon rod $(z_s, z_n)$ where $\rho u_\rho(\rho, z) u_z(\rho, z) \to 0$ uniformly
on $[z_s + \varepsilon, z_n - \varepsilon]$ as $\rho \to 0^+$, the vacuum quadrature equation
`IsWp4VacuumOn meridionalHalfPlane u α` directly implies
$\alpha(N_{-\varepsilon}) - \alpha(S_{\varepsilon}) = \frac{1}{2}(u(S_{\varepsilon}) -
u(N_{-\varepsilon}))$. -/
theorem alpha_sub_horizon_eq_of_vacuum {u α : ℝ × ℝ → ℝ}
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α) {z_s z_n ε aN aS uN uS : ℝ}
    (h_int : z_s + ε ≤ z_n - ε)
    (hαN : Tendsto (fun ρ ↦ α (ρ, z_n - ε)) (𝓝[>] 0) (𝓝 aN))
    (hαS : Tendsto (fun ρ ↦ α (ρ, z_s + ε)) (𝓝[>] 0) (𝓝 aS))
    (huN : Tendsto (fun ρ ↦ u (ρ, z_n - ε)) (𝓝[>] 0) (𝓝 uN))
    (huS : Tendsto (fun ρ ↦ u (ρ, z_s + ε)) (𝓝[>] 0) (𝓝 uS))
    (h_unif : ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ρ * partialRho u (ρ, z) * partialZ u (ρ, z)| ≤ E ρ) :
    aN - aS = (1 / 2) * (uS - uN) := by
  obtain ⟨E, hE_lim, hE_bd⟩ := h_unif
  have h_u_term : Tendsto (fun ρ ↦ -(1 / 2) * (u (ρ, z_n - ε) - u (ρ, z_s + ε)))
      (𝓝[>] 0) (𝓝 ((1 / 2) * (uS - uN))) := by
    have ht := (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul (huN.sub huS)
    rwa [show -(1 / 2 : ℝ) * (uN - uS) = (1 / 2) * (uS - uN) by ring] at ht
  have h_diff_rhs := h_u_term.add (tendsto_scaled_integral_zero
    (f := fun ρ z ↦ partialRho u (ρ, z) * partialZ u (ρ, z)) h_int hE_lim
    (hE_bd.mono fun ρ h z hz ↦ by simpa [mul_assoc] using h z hz))
  rw [add_zero] at h_diff_rhs
  have h_eq_ev : (fun ρ ↦ α (ρ, z_n - ε) - α (ρ, z_s + ε)) =ᶠ[𝓝[>] 0]
      fun ρ ↦ -(1 / 2) * (u (ρ, z_n - ε) - u (ρ, z_s + ε)) +
        (ρ / 2) * ∫ z in (z_s + ε)..(z_n - ε), partialRho u (ρ, z) * partialZ u (ρ, z) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ hρ ↦ alpha_sub_eq_of_wp4VacuumOn hvac hρ
  exact tendsto_nhds_unique (hαN.sub hαS) (h_diff_rhs.congr' h_eq_ev.symm)

/-- Along an NMS rod $(z_s, z_n)$ where $u(\rho, z) = 4 \log \rho + w(\rho, z)$, the vacuum
quadrature equation `IsWp4VacuumOn meridionalHalfPlane u α` yields
$\alpha(\varepsilon_0, z_b) - \alpha(\varepsilon_0, z_a) =
\frac{3}{2}(u(\varepsilon_0, z_b) - u(\varepsilon_0, z_a)) +
\frac{\varepsilon_0}{2} \int_{z_a}^{z_b} w_\rho(\varepsilon_0, z) w_z(\varepsilon_0, z)\,dz$. -/
theorem alpha_sub_nms_of_vacuum {u w α : ℝ × ℝ → ℝ}
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α)
    (hw_cd : ContDiffOn ℝ 1 w meridionalHalfPlane)
    (hu_eq : ∀ p ∈ meridionalHalfPlane, u p = 4 * Real.log p.1 + w p)
    {ε₀ z_a z_b : ℝ} (hε₀ : 0 < ε₀) :
    α (ε₀, z_b) - α (ε₀, z_a) =
      (3 / 2) * (u (ε₀, z_b) - u (ε₀, z_a)) +
        (ε₀ / 2) * ∫ z in z_a..z_b, partialRho w (ε₀, z) * partialZ w (ε₀, z) := by
  have hu_cd := ((isWp4VacuumOn_def _ _ _).mp hvac).1
  have hw_d : ∀ z : ℝ, DifferentiableAt ℝ w (ε₀, z) := fun z ↦
    (hw_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hε₀)).differentiableAt one_ne_zero
  have hur : ∀ z : ℝ, partialRho u (ε₀, z) = 4 / ε₀ + partialRho w (ε₀, z) := fun z ↦ by
    have hev : (fun r ↦ u (r, z)) =ᶠ[𝓝 ε₀] fun r ↦ 4 * Real.log r + w (r, z) :=
      Filter.Eventually.mono (IsOpen.mem_nhds isOpen_Ioi hε₀) fun r hr ↦ hu_eq (r, z) hr
    have hd : HasDerivAt (fun r ↦ 4 * Real.log r + w (r, z))
        (4 / ε₀ + partialRho w (ε₀, z)) ε₀ := by
      simpa [div_eq_mul_inv] using
        ((Real.hasDerivAt_log hε₀.ne').const_mul 4).fun_add (hasDerivAt_partialRho_slice (hw_d z))
    rw [partialRho_def, hev.deriv_eq, hd.deriv]
  have huz : ∀ z : ℝ, partialZ u (ε₀, z) = partialZ w (ε₀, z) := fun z ↦ by
    have hev : (fun y ↦ u (ε₀, y)) =ᶠ[𝓝 z] fun y ↦ 4 * Real.log ε₀ + w (ε₀, y) :=
      Filter.Eventually.of_forall fun y ↦ hu_eq (ε₀, y) hε₀
    rw [partialZ_def, hev.deriv_eq]
    simpa using ((hasDerivAt_const z (4 * Real.log ε₀)).fun_add
      (hasDerivAt_partialZ_slice (hw_d z))).deriv
  have hwz_cont := continuous_partialZ_slice hw_cd hε₀
  have hwr_cont : Continuous (fun z ↦ partialRho w (ε₀, z)) := by
    have hsub : (fun z ↦ partialRho w (ε₀, z)) = fun z ↦ partialRho u (ε₀, z) - 4 / ε₀ := by
      ext z; linarith [hur z]
    exact hsub ▸ (continuous_partialRho_slice hu_cd hε₀).sub continuous_const
  have hint1 : IntervalIntegrable (fun z ↦ partialZ w (ε₀, z)) volume z_a z_b :=
    hwz_cont.intervalIntegrable z_a z_b
  have hint2 : IntervalIntegrable (fun z ↦ partialRho w (ε₀, z) * partialZ w (ε₀, z))
      volume z_a z_b := (hwr_cont.mul hwz_cont).intervalIntegrable z_a z_b
  have heq_int : (fun z ↦ partialRho u (ε₀, z) * partialZ u (ε₀, z)) =
      fun z ↦ (4 / ε₀) * partialZ w (ε₀, z) + partialRho w (ε₀, z) * partialZ w (ε₀, z) := by
    ext z; rw [hur z, huz z]; ring
  have h_w_sub : (∫ z in z_a..z_b, partialZ w (ε₀, z)) = u (ε₀, z_b) - u (ε₀, z_a) := by
    simpa [funext huz] using
      intervalIntegral_partialZ_eq (hu_cd.of_le one_le_two) hε₀ (z_a := z_a) (z_b := z_b)
  rw [alpha_sub_eq_of_wp4VacuumOn hvac hε₀, heq_int,
    intervalIntegral.integral_add (hint1.const_mul (4 / ε₀)) hint2,
    intervalIntegral.integral_const_mul, h_w_sub]
  field_simp [hε₀.ne']; ring

/-- Limiting vacuum quadrature along an NMS interior interval $[z_s + \varepsilon,
z_n - \varepsilon]$ as the vertical offset $\varepsilon_0 \to 0^+$:
$(\alpha(\varepsilon_0, z_n - \varepsilon) - \alpha(\varepsilon_0, z_s + \varepsilon)) -
\frac{3}{2}(u(\varepsilon_0, z_n - \varepsilon) - u(\varepsilon_0, z_s + \varepsilon)) \to 0$. -/
theorem alpha_sub_nms_limit_of_vacuum {u w α : ℝ × ℝ → ℝ}
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α)
    (hw_cd : ContDiffOn ℝ 1 w meridionalHalfPlane)
    (hu_eq : ∀ p ∈ meridionalHalfPlane, u p = 4 * Real.log p.1 + w p)
    {z_s z_n ε : ℝ} (h_int : z_s + ε ≤ z_n - ε)
    (h_unif : ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ε₀ * partialRho w (ε₀, z) * partialZ w (ε₀, z)| ≤ E ε₀) :
    Tendsto (fun ε₀ ↦ (α (ε₀, z_n - ε) - α (ε₀, z_s + ε)) -
      (3 / 2) * (u (ε₀, z_n - ε) - u (ε₀, z_s + ε))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨E, hE_lim, hE_bd⟩ := h_unif
  have h_eq_ev : (fun ε₀ ↦ (α (ε₀, z_n - ε) - α (ε₀, z_s + ε)) -
      (3 / 2) * (u (ε₀, z_n - ε) - u (ε₀, z_s + ε))) =ᶠ[𝓝[>] 0]
      (fun ε₀ ↦ (ε₀ / 2) * ∫ z in (z_s + ε)..(z_n - ε),
        partialRho w (ε₀, z) * partialZ w (ε₀, z)) := by
    filter_upwards [self_mem_nhdsWithin] with ε₀ (hε₀ : 0 < ε₀)
    linarith [alpha_sub_nms_of_vacuum hvac hw_cd hu_eq hε₀ (z_a := z_s + ε) (z_b := z_n - ε)]
  exact (tendsto_scaled_integral_zero (f := fun ε₀ z ↦ partialRho w (ε₀, z) * partialZ w (ε₀, z))
    h_int hE_lim (hE_bd.mono fun ε₀ h z hz ↦ by simpa [mul_assoc] using h z hz)).congr'
    h_eq_ev.symm

end VacuumRodIntegrals

/-! ### 3. Conical Singularity Propagation Across Horizon and NMS Rods -/

section ConicalPropagation

private theorem defect_eq_of_limits {u α : ℝ × ℝ → ℝ} {z b a uBar : ℝ}
    (hb : HasWp4LogAngleDefectAt u α z b)
    (hα : Tendsto (fun ρ : ℝ ↦ α (ρ, z)) (𝓝[>] 0) (𝓝 a))
    (hu : Tendsto (fun ρ : ℝ ↦ u (ρ, z) - 2 * Real.log ρ) (𝓝[>] 0) (𝓝 uBar)) :
    b = a - (1 / 2) * uBar := by
  have heq : (fun ρ : ℝ ↦ α (ρ, z) - (1 / 2) * (u (ρ, z) - 2 * Real.log ρ)) =
      fun ρ ↦ wp4AngleDefectExpr u α (ρ, z) := by ext ρ; rw [wp4AngleDefectExpr_apply]; ring
  have hlim := hα.sub (hu.const_mul (1 / 2 : ℝ)); rw [heq] at hlim
  exact tendsto_nhds_unique ((hasWp4LogAngleDefectAt_iff _ _ _ _).mp hb) hlim

private theorem tendsto_u_add {u g f : ℝ × ℝ → ℝ} {z k c : ℝ}
    (hg : Tendsto (fun ρ : ℝ ↦ g (ρ, z) - k * Real.log ρ) (𝓝[>] 0) (𝓝 c))
    (hf : ContinuousAt f (0, z))
    (hu : ∀ᶠ p in 𝓝 (0, z), 0 < p.1 → u p = g p + f p) :
    Tendsto (fun ρ : ℝ ↦ u (ρ, z) - k * Real.log ρ) (𝓝[>] 0) (𝓝 (c + f (0, z))) := by
  have hev : (fun ρ : ℝ ↦ g (ρ, z) - k * Real.log ρ + f (ρ, z)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ρ : ℝ ↦ u (ρ, z) - k * Real.log ρ := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_slice_nhdsWithin z).eventually hu] with ρ hρ hp
    rw [hp hρ]; ring
  exact (hg.add (tendsto_slice_at_zero hf)).congr' hev

private theorem tendsto_alpha_pole {α g f err : ℝ × ℝ → ℝ} {a d ε cg c sgn : ℝ}
    (hε : 0 < ε) (hd : d = 1 ∨ d = -1)
    (hg : Tendsto (fun ρ ↦ g (ρ, a + d * ε)) (𝓝[>] 0) (𝓝 cg))
    (hf : ContinuousAt f (0, a + d * ε)) (herr : ContinuousAt err (0, a + d * ε))
    (hα : ∀ᶠ p in 𝓝 (0, a + d * ε), 0 < p.1 →
      α p = g p - (1 / 2) * Real.log (poleDist a p) +
        sgn * ((p.2 - a) / (2 * poleDist a p)) * (f p - f (0, a)) + c + err p) :
    Tendsto (fun ρ ↦ α (ρ, a + d * ε)) (𝓝[>] 0)
      (𝓝 (cg - (1 / 2) * Real.log ε +
        sgn * (d / 2) * (f (0, a + d * ε) - f (0, a)) + c + err (0, a + d * ε))) := by
  have habs : |(a + d * ε) - a| = ε := by rcases hd with rfl | rfl <;> simp [abs_of_pos hε]
  have ht := (((hg.sub ((tendsto_log_poleDist_slice hε habs).const_mul (1 / 2 : ℝ))).add
    ((tendsto_pole_quot_mul (c := f (0, a)) hε hd hf).const_mul sgn)).add
    ((tendsto_const_nhds (x := c)).add (tendsto_slice_at_zero herr)))
  rw [show cg - (1 / 2) * Real.log ε + sgn * ((d / 2) * (f (0, a + d * ε) - f (0, a))) +
      (c + err (0, a + d * ε)) = cg - (1 / 2) * Real.log ε +
      sgn * (d / 2) * (f (0, a + d * ε) - f (0, a)) + c + err (0, a + d * ε) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_slice_nhdsWithin (a + d * ε)).eventually hα] with ρ hρ hp
  rw [hp hρ]; ring

private theorem tendsto_ray_at_shifted_pole {a ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ρ : ℝ ↦ upperRayGreen a (ρ, a - ε)) (𝓝[>] 0) (𝓝 (Real.log (2 * ε))) ∧
    Tendsto (fun ρ : ℝ ↦ lowerRayGreen a (ρ, a + ε)) (𝓝[>] 0) (𝓝 (Real.log (2 * ε))) :=
  ⟨by simpa [sub_sub_cancel] using
      tendsto_upperRayGreen_nhdsWithin_zero_of_lt (b := a) (z := a - ε) (by linarith),
   by simpa [add_sub_cancel_left] using
      tendsto_lowerRayGreen_nhdsWithin_zero_of_gt (a := a) (z := a + ε) (by linarith)⟩

private theorem tendsto_shifted_pole_rhs {fN fS eN eS : ℝ × ℝ → ℝ} {z_n z_s : ℝ}
    (hfN : ContinuousAt fN (0, z_n)) (hfS : ContinuousAt fS (0, z_s))
    (heN : ContinuousAt eN (0, z_n)) (heS : ContinuousAt eS (0, z_s))
    (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    Tendsto (fun ε : ℝ ↦
      a₁ * (fS (0, z_s - ε) - fN (0, z_n + ε)) +
        (a₂ * (fN (0, z_n + ε) - fN (0, z_n - ε)) + b₁ * (fN (0, z_n + ε) - fN (0, z_n)) +
          b₂ * (fN (0, z_n - ε) - fN (0, z_n)) + (eN (0, z_n + ε) - eN (0, z_n - ε))) +
        c₁ * (fN (0, z_n - ε) - fS (0, z_s + ε)) +
        (c₂ * (fS (0, z_s + ε) - fS (0, z_s - ε)) + d₁ * (fS (0, z_s + ε) - fS (0, z_s)) +
          d₂ * (fS (0, z_s - ε) - fS (0, z_s)) + (eS (0, z_s + ε) - eS (0, z_s - ε))))
      (𝓝[>] 0) (𝓝 (a₁ * (fS (0, z_s) - fN (0, z_n)) + c₁ * (fN (0, z_n) - fS (0, z_s)))) := by
  have hp : ∀ {f : ℝ × ℝ → ℝ} {z : ℝ}, ContinuousAt f (0, z) →
      Tendsto (fun ε ↦ f (0, z + ε)) (𝓝[>] 0) (𝓝 (f (0, z))) := fun h ↦ by
    simpa [Function.comp_def, one_mul] using h.tendsto.comp (tendsto_zero_shift _ 1)
  have hm : ∀ {f : ℝ × ℝ → ℝ} {z : ℝ}, ContinuousAt f (0, z) →
      Tendsto (fun ε ↦ f (0, z - ε)) (𝓝[>] 0) (𝓝 (f (0, z))) := fun h ↦ by
    simpa [Function.comp_def, neg_one_mul, ← sub_eq_add_neg] using
      h.tendsto.comp (tendsto_zero_shift _ (-1))
  have hN0 : Tendsto (fun _ : ℝ ↦ fN (0, z_n)) (𝓝[>] 0) (𝓝 (fN (0, z_n))) := tendsto_const_nhds
  have hS0 : Tendsto (fun _ : ℝ ↦ fS (0, z_s)) (𝓝[>] 0) (𝓝 (fS (0, z_s))) := tendsto_const_nhds
  have htot := (((((hm hfS).sub (hp hfN)).const_mul a₁).add
    ((((((hp hfN).sub (hm hfN)).const_mul a₂).add (((hp hfN).sub hN0).const_mul b₁)).add
      (((hm hfN).sub hN0).const_mul b₂)).add ((hp heN).sub (hm heN)))).add
    (((hm hfN).sub (hp hfS)).const_mul c₁)).add
    ((((((hp hfS).sub (hm hfS)).const_mul c₂).add (((hp hfS).sub hS0).const_mul d₁)).add
      (((hm hfS).sub hS0).const_mul d₂)).add ((hp heS).sub (hm heS)))
  simp only [sub_self, mul_zero, add_zero] at htot; exact htot

private theorem nms_epsilon0_diff_eq {u w α uTildeN uTildeS errN errS : ℝ × ℝ → ℝ}
    {z_n z_s c_n c_s ε : ℝ} (hε : 0 < ε) (h_int : z_s + ε ≤ z_n - ε)
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α) (hw_cd : ContDiffOn ℝ 1 w meridionalHalfPlane)
    (hu_nms : ∀ p ∈ meridionalHalfPlane, u p = 4 * Real.log p.1 + w p)
    (huNc' : ContinuousAt uTildeN (0, z_n - ε)) (huSc' : ContinuousAt uTildeS (0, z_s + ε))
    (heNc' : ContinuousAt errN (0, z_n - ε)) (heSc : ContinuousAt errS (0, z_s - ε))
    (heSc' : ContinuousAt errS (0, z_s + ε))
    (huNm : ∀ᶠ p in 𝓝 (0, z_n - ε), 0 < p.1 → u p = zAxisGreen p + lowerRayGreen z_n p + uTildeN p)
    (huSp : ∀ᶠ p in 𝓝 (0, z_s + ε), 0 < p.1 → u p = zAxisGreen p + upperRayGreen z_s p + uTildeS p)
    (hαNm : ∀ᶠ p in 𝓝 (0, z_n - ε), 0 < p.1 →
      α p = lowerRayGreen z_n p + uTildeN p - (1 / 2) * Real.log (poleDist z_n p) -
        ((p.2 - z_n) / (2 * poleDist z_n p)) * (uTildeN p - uTildeN (0, z_n)) + c_n + errN p)
    (hαSp : ∀ᶠ p in 𝓝 (0, z_s + ε), 0 < p.1 →
      α p = upperRayGreen z_s p + uTildeS p - (1 / 2) * Real.log (poleDist z_s p) +
        ((p.2 - z_s) / (2 * poleDist z_s p)) * (uTildeS p - uTildeS (0, z_s)) + c_s + errS p)
    (hE : ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ε₀ * partialRho w (ε₀, z) * partialZ w (ε₀, z)| ≤ E ε₀) :
    (Real.log (2 * ε) + uTildeN (0, z_n + ε) - (1 / 2) * Real.log ε -
        (1 / 2) * (uTildeN (0, z_n + ε) - uTildeN (0, z_n)) + c_n + errN (0, z_n + ε)) -
      (Real.log (2 * ε) + uTildeS (0, z_s - ε) - (1 / 2) * Real.log ε -
        (1 / 2) * (uTildeS (0, z_s - ε) - uTildeS (0, z_s)) + c_s + errS (0, z_s - ε)) =
      (1 * (uTildeN (0, z_n + ε) - uTildeN (0, z_n - ε)) +
        -(1 / 2) * (uTildeN (0, z_n + ε) - uTildeN (0, z_n)) +
        -(1 / 2) * (uTildeN (0, z_n - ε) - uTildeN (0, z_n)) +
        (errN (0, z_n + ε) - errN (0, z_n - ε))) +
      (3 / 2) * (uTildeN (0, z_n - ε) - uTildeS (0, z_s + ε)) +
      (1 * (uTildeS (0, z_s + ε) - uTildeS (0, z_s - ε)) +
        (1 / 2) * (uTildeS (0, z_s + ε) - uTildeS (0, z_s)) +
        (1 / 2) * (uTildeS (0, z_s - ε) - uTildeS (0, z_s)) +
        (errS (0, z_s + ε) - errS (0, z_s - ε))) := by
  set aN := Real.log (2 * ε) + uTildeN (0, z_n + ε) - (1 / 2) * Real.log ε -
    (1 / 2) * (uTildeN (0, z_n + ε) - uTildeN (0, z_n)) + c_n + errN (0, z_n + ε)
  set aS := Real.log (2 * ε) + uTildeS (0, z_s - ε) - (1 / 2) * Real.log ε -
    (1 / 2) * (uTildeS (0, z_s - ε) - uTildeS (0, z_s)) + c_s + errS (0, z_s - ε)
  have habs_m : |(z_n - ε) - z_n| = ε := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
  have habs_p : |(z_s + ε) - z_s| = ε := by rw [add_sub_cancel_left, abs_of_pos hε]
  have hqN : Tendsto (fun ε₀ ↦ ((z_n - ε - z_n) / (2 * poleDist z_n (ε₀, z_n - ε))) *
      (uTildeN (ε₀, z_n - ε) - uTildeN (0, z_n))) (𝓝[>] 0)
      (𝓝 ((-1 / 2 : ℝ) * (uTildeN (0, z_n - ε) - uTildeN (0, z_n)))) := by
    simpa [neg_one_mul, ← sub_eq_add_neg] using tendsto_pole_quot_mul (a := z_n) (d := -1)
      (c := uTildeN (0, z_n)) hε (Or.inr rfl)
      (by simpa [neg_one_mul, ← sub_eq_add_neg] using huNc')
  have hqS : Tendsto (fun ε₀ ↦ ((z_s + ε - z_s) / (2 * poleDist z_s (ε₀, z_s + ε))) *
      (uTildeS (ε₀, z_s + ε) - uTildeS (0, z_s))) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * (uTildeS (0, z_s + ε) - uTildeS (0, z_s)))) := by
    simpa [one_mul] using tendsto_pole_quot_mul (a := z_s) (d := 1) (c := uTildeS (0, z_s)) hε
      (Or.inl rfl) (by simpa [one_mul] using huSc')
  have h_tN := ((((tendsto_const_nhds (x := uTildeN (0, z_n + ε))).sub
    (tendsto_slice_at_zero huNc')).sub
    (tendsto_const_nhds (x := (1 / 2) * (uTildeN (0, z_n + ε) - uTildeN (0, z_n))))).add hqN).add
    ((tendsto_const_nhds (x := errN (0, z_n + ε))).sub (tendsto_slice_at_zero heNc'))
  have h_tS := ((((tendsto_slice_at_zero huSc').sub
    (tendsto_const_nhds (x := uTildeS (0, z_s - ε)))).add hqS).add
    (tendsto_const_nhds (x := (1 / 2) * (uTildeS (0, z_s - ε) - uTildeS (0, z_s))))).add
    ((tendsto_slice_at_zero heSc').sub (tendsto_slice_at_zero heSc))
  have h_tu := (tendsto_const_nhds (x := (3 / 2 : ℝ))).mul
    ((tendsto_slice_at_zero huNc').sub (tendsto_slice_at_zero huSc'))
  have h_errS0 : Tendsto (fun ε₀ ↦ errS (ε₀, z_s - ε) - errS (0, z_s - ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_slice_at_zero heSc).sub (tendsto_const_nhds (x := errS (0, z_s - ε)))
  have h_log0 : Tendsto (fun ε₀ ↦ -(-(1 / 2) * Real.log (poleDist z_n (ε₀, z_n - ε)) +
      (1 / 2) * Real.log (poleDist z_s (ε₀, z_s + ε)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_log_poleDist_slice hε habs_m).const_mul (-(1 / 2 : ℝ))).add
      ((tendsto_log_poleDist_slice hε habs_p).const_mul (1 / 2 : ℝ))).neg
  let lhs : ℝ → ℝ := fun ε₀ ↦ (aN - aS) - (α (ε₀, z_n - ε) - α (ε₀, z_s + ε)) +
    (3 / 2) * (u (ε₀, z_n - ε) - u (ε₀, z_s + ε))
  have hev_fn : (fun ε₀ ↦
      (uTildeN (0, z_n + ε) - uTildeN (ε₀, z_n - ε) -
          (1 / 2) * (uTildeN (0, z_n + ε) - uTildeN (0, z_n)) +
          ((z_n - ε - z_n) / (2 * poleDist z_n (ε₀, z_n - ε))) *
            (uTildeN (ε₀, z_n - ε) - uTildeN (0, z_n)) + (errN (0, z_n + ε) - errN (ε₀, z_n - ε))) +
        (3 / 2) * (uTildeN (ε₀, z_n - ε) - uTildeS (ε₀, z_s + ε)) +
        (uTildeS (ε₀, z_s + ε) - uTildeS (0, z_s - ε) +
          ((z_s + ε - z_s) / (2 * poleDist z_s (ε₀, z_s + ε))) *
            (uTildeS (ε₀, z_s + ε) - uTildeS (0, z_s)) +
          (1 / 2) * (uTildeS (0, z_s - ε) - uTildeS (0, z_s)) +
          (errS (ε₀, z_s + ε) - errS (ε₀, z_s - ε))) + (errS (ε₀, z_s - ε) - errS (0, z_s - ε)) +
        -(-(1 / 2) * Real.log (poleDist z_n (ε₀, z_n - ε)) +
          (1 / 2) * Real.log (poleDist z_s (ε₀, z_s + ε)))) =ᶠ[𝓝[>] (0 : ℝ)] lhs := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_slice_nhdsWithin (z_n - ε)).eventually huNm,
      (tendsto_slice_nhdsWithin (z_s + ε)).eventually huSp,
      (tendsto_slice_nhdsWithin (z_n - ε)).eventually hαNm,
      (tendsto_slice_nhdsWithin (z_s + ε)).eventually hαSp] with ε₀ hε₀ h_un h_us h_an h_as
    dsimp only [lhs, aN, aS]
    rw [h_un hε₀, h_us hε₀, h_an hε₀, h_as hε₀,
      zAxisGreen_pole_symm z_n z_s ε₀ ε, lowerRayGreen_pole_symm z_n z_s ε₀ ε]; ring
  have h_diff := (((((h_tN.add h_tu).add h_tS).add h_errS0).add h_log0).congr' hev_fn).add
    (alpha_sub_nms_limit_of_vacuum hvac hw_cd hu_nms h_int hE)
  have h_const : (fun ε₀ : ℝ ↦ lhs ε₀ + ((α (ε₀, z_n - ε) - α (ε₀, z_s + ε)) -
      (3 / 2) * (u (ε₀, z_n - ε) - u (ε₀, z_s + ε)))) = fun _ ↦ aN - aS := by
    ext; dsimp only [lhs]; ring
  rw [h_const, add_zero] at h_diff
  linarith [tendsto_nhds_unique (tendsto_const_nhds (x := aN - aS)) h_diff]

private theorem tendsto_uBar_zAxis_add {u g f : ℝ × ℝ → ℝ} {z ε : ℝ}
    (hg : Tendsto (fun ρ ↦ g (ρ, z)) (𝓝[>] 0) (𝓝 (Real.log (2 * ε))))
    (hf : ContinuousAt f (0, z))
    (hu : ∀ᶠ p in 𝓝 (0, z), 0 < p.1 → u p = zAxisGreen p + g p + f p) :
    Tendsto (fun ρ : ℝ ↦ u (ρ, z) - 2 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (Real.log (2 * ε) + f (0, z))) := by
  have hev : (fun ρ : ℝ ↦ g (ρ, z) + f (ρ, z)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ρ : ℝ ↦ u (ρ, z) - 2 * Real.log ρ := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_slice_nhdsWithin z).eventually hu] with ρ hρ hp
    rw [hp hρ, zAxisGreen_apply]; ring
  exact (hg.add (tendsto_slice_at_zero hf)).congr' hev

private theorem eventually_symm_pole {f e : ℝ × ℝ → ℝ} {P_u P_a : ℝ × ℝ → Prop} {z : ℝ}
    {U_u U_e : Set (ℝ × ℝ)} (hU_u : U_u ∈ 𝓝 (0, z)) (hU_e : U_e ∈ 𝓝 (0, z))
    (hf : ContinuousOn f U_u) (he : ContinuousOn e U_e)
    (hu : ∀ᶠ p in 𝓝 (0, z), P_u p) (ha : ∀ᶠ p in 𝓝 (0, z), P_a p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousAt f (0, z + ε) ∧ ContinuousAt f (0, z - ε) ∧
      ContinuousAt e (0, z + ε) ∧ ContinuousAt e (0, z - ε) ∧
      (∀ᶠ p in 𝓝 (0, z + ε), P_u p) ∧ (∀ᶠ p in 𝓝 (0, z - ε), P_u p) ∧
      (∀ᶠ p in 𝓝 (0, z + ε), P_a p) ∧ (∀ᶠ p in 𝓝 (0, z - ε), P_a p) := by
  have htp : Tendsto (fun ε : ℝ ↦ ((0 : ℝ), z + ε)) (𝓝[>] 0) (𝓝 ((0 : ℝ), z)) := by
    simpa [one_mul] using tendsto_zero_shift z 1
  have htm : Tendsto (fun ε : ℝ ↦ ((0 : ℝ), z - ε)) (𝓝[>] 0) (𝓝 ((0 : ℝ), z)) := by
    simpa [neg_one_mul, ← sub_eq_add_neg] using tendsto_zero_shift z (-1)
  filter_upwards [htp.eventually (continuousAt_slice_of_continuousOn hU_u hf),
    htm.eventually (continuousAt_slice_of_continuousOn hU_u hf),
    htp.eventually (continuousAt_slice_of_continuousOn hU_e he),
    htm.eventually (continuousAt_slice_of_continuousOn hU_e he),
    htp.eventually (eventually_eventually_nhds.mpr hu),
    htm.eventually (eventually_eventually_nhds.mpr hu),
    htp.eventually (eventually_eventually_nhds.mpr ha),
    htm.eventually (eventually_eventually_nhds.mpr ha)] with ε c1 c2 e1 e2 u1 u2 a1 a2
  exact ⟨c1, c2, e1, e2, u1, u2, a1, a2⟩

private theorem eventually_conical_window {uHatN uHatS errN errS : ℝ × ℝ → ℝ}
    {P_uN P_aN P_uS P_aS : ℝ × ℝ → Prop} {z_n z_s z_1 z_2 : ℝ}
    (hz2s : z_2 < z_s) (hsn : z_s < z_n) (hnz1 : z_n < z_1)
    {U_uN U_eN V_uS V_eS : Set (ℝ × ℝ)}
    (hU_uN : U_uN ∈ 𝓝 (0, z_n)) (hU_eN : U_eN ∈ 𝓝 (0, z_n))
    (hV_uS : V_uS ∈ 𝓝 (0, z_s)) (hV_eS : V_eS ∈ 𝓝 (0, z_s))
    (huN_on : ContinuousOn uHatN U_uN) (heN_on : ContinuousOn errN U_eN)
    (huS_on : ContinuousOn uHatS V_uS) (heS_on : ContinuousOn errS V_eS)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), P_uN p) (hαN : ∀ᶠ p in 𝓝 (0, z_n), P_aN p)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), P_uS p) (hαS : ∀ᶠ p in 𝓝 (0, z_s), P_aS p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧
      (z_n + ε ∈ Ioo z_n z_1 ∧ z_s - ε ∈ Ioo z_2 z_s ∧ z_s + ε < z_n - ε) ∧
      (ContinuousAt uHatN (0, z_n + ε) ∧ ContinuousAt uHatN (0, z_n - ε) ∧
        ContinuousAt errN (0, z_n + ε) ∧ ContinuousAt errN (0, z_n - ε) ∧
        (∀ᶠ p in 𝓝 (0, z_n + ε), P_uN p) ∧ (∀ᶠ p in 𝓝 (0, z_n - ε), P_uN p) ∧
        (∀ᶠ p in 𝓝 (0, z_n + ε), P_aN p) ∧ (∀ᶠ p in 𝓝 (0, z_n - ε), P_aN p)) ∧
      (ContinuousAt uHatS (0, z_s + ε) ∧ ContinuousAt uHatS (0, z_s - ε) ∧
        ContinuousAt errS (0, z_s + ε) ∧ ContinuousAt errS (0, z_s - ε) ∧
        (∀ᶠ p in 𝓝 (0, z_s + ε), P_uS p) ∧ (∀ᶠ p in 𝓝 (0, z_s - ε), P_uS p) ∧
        (∀ᶠ p in 𝓝 (0, z_s + ε), P_aS p) ∧ (∀ᶠ p in 𝓝 (0, z_s - ε), P_aS p)) := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (sub_pos.mpr hnz1),
    Ioo_mem_nhdsGT (sub_pos.mpr hz2s), Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hsn)),
    eventually_symm_pole hU_uN hU_eN huN_on heN_on huN_eq hαN,
    eventually_symm_pole hV_uS hV_eS huS_on heS_on huS_eq hαS] with
    ε (hε : 0 < ε) h1 h2 h3 hN hS
  exact ⟨hε, ⟨⟨by linarith, by linarith [h1.2]⟩, ⟨by linarith [h2.2], by linarith⟩,
    by linarith [h3.2]⟩, hN, hS⟩

private theorem finish_conical_limit {fN fS eN eS : ℝ × ℝ → ℝ} {z_n z_s rhs : ℝ}
    {U_uN U_eN V_uS V_eS : Set (ℝ × ℝ)}
    (hU_uN : U_uN ∈ 𝓝 (0, z_n)) (hV_uS : V_uS ∈ 𝓝 (0, z_s))
    (hU_eN : U_eN ∈ 𝓝 (0, z_n)) (hV_eS : V_eS ∈ 𝓝 (0, z_s))
    (hfN : ContinuousOn fN U_uN) (hfS : ContinuousOn fS V_uS)
    (heN : ContinuousOn eN U_eN) (heS : ContinuousOn eS V_eS)
    (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ b_1 b_2 : ℝ)
    (h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b_1 - b_2 =
      a₁ * (fS (0, z_s - ε) - fN (0, z_n + ε)) +
        (a₂ * (fN (0, z_n + ε) - fN (0, z_n - ε)) + b₁ * (fN (0, z_n + ε) - fN (0, z_n)) +
          b₂ * (fN (0, z_n - ε) - fN (0, z_n)) + (eN (0, z_n + ε) - eN (0, z_n - ε))) +
        c₁ * (fN (0, z_n - ε) - fS (0, z_s + ε)) +
        (c₂ * (fS (0, z_s + ε) - fS (0, z_s - ε)) + d₁ * (fS (0, z_s + ε) - fS (0, z_s)) +
          d₂ * (fS (0, z_s - ε) - fS (0, z_s)) + (eS (0, z_s + ε) - eS (0, z_s - ε))))
    (hrhs : a₁ * (fS (0, z_s) - fN (0, z_n)) + c₁ * (fN (0, z_n) - fS (0, z_s)) = rhs) :
    b_1 - b_2 = rhs := by
  have ht := tendsto_shifted_pole_rhs
    ((hfN (0, z_n) (mem_of_mem_nhds hU_uN)).continuousAt hU_uN)
    ((hfS (0, z_s) (mem_of_mem_nhds hV_uS)).continuousAt hV_uS)
    ((heN (0, z_n) (mem_of_mem_nhds hU_eN)).continuousAt hU_eN)
    ((heS (0, z_s) (mem_of_mem_nhds hV_eS)).continuousAt hV_eS) a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
  rw [hrhs] at ht; exact tendsto_nhds_unique (tendsto_const_nhds.congr' h_ev) ht

private theorem conical_propagation_horizon_4D_of_exp {u α uHatN uHatS : ℝ × ℝ → ℝ}
    {z_n z_s z_1 z_2 b_1 b_2 : ℝ}
    (hz2s : z_2 < z_s) (hsn : z_s < z_n) (hnz1 : z_n < z_1)
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α)
    (hb1 : ∀ z ∈ Ioo z_n z_1, HasWp4LogAngleDefectAt u α z b_1)
    (hb2 : ∀ z ∈ Ioo z_2 z_s, HasWp4LogAngleDefectAt u α z b_2)
    (huN_cont : ∃ U ∈ 𝓝 (0, z_n), ContinuousOn uHatN U)
    (huS_cont : ∃ V ∈ 𝓝 (0, z_s), ContinuousOn uHatS V)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = upperRayGreen z_n p + uHatN p)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = lowerRayGreen z_s p + uHatS p)
    (hαN_exp : ∃ c_n : ℝ, ∃ errN : ℝ × ℝ → ℝ, (∃ U ∈ 𝓝 (0, z_n), ContinuousOn errN U) ∧
      ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_n p) +
          ((p.2 - z_n) / (2 * poleDist z_n p)) * (uHatN p - uHatN (0, z_n)) + c_n + errN p)
    (hαS_exp : ∃ c_s : ℝ, ∃ errS : ℝ × ℝ → ℝ, (∃ V ∈ 𝓝 (0, z_s), ContinuousOn errS V) ∧
      ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_s p) -
          ((p.2 - z_s) / (2 * poleDist z_s p)) * (uHatS p - uHatS (0, z_s)) + c_s + errS p)
    (h_unif : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ρ * partialRho u (ρ, z) * partialZ u (ρ, z)| ≤ E ρ) :
    b_1 - b_2 = uHatS (0, z_s) - uHatN (0, z_n) := by
  obtain ⟨U_uN, hU_uN, huN_on⟩ := huN_cont; obtain ⟨V_uS, hV_uS, huS_on⟩ := huS_cont
  obtain ⟨c_n, errN, ⟨U_eN, hU_eN, heN_on⟩, hαN⟩ := hαN_exp
  obtain ⟨c_s, errS, ⟨V_eS, hV_eS, heS_on⟩, hαS⟩ := hαS_exp
  refine finish_conical_limit hU_uN hV_uS hU_eN hV_eS huN_on huS_on heN_on heS_on
    (1 / 2) 0 (1 / 2) (1 / 2) (-(1 / 2)) 0 (-(1 / 2)) (-(1 / 2)) b_1 b_2 ?_ (by ring)
  filter_upwards [eventually_conical_window hz2s hsn hnz1 hU_uN hU_eN hV_uS hV_eS
    huN_on heN_on huS_on heS_on huN_eq hαN huS_eq hαS, h_unif] with
    ε ⟨hε, ⟨h1, h2, h3⟩, ⟨huNc, huNc', heNc, heNc', huNp, huNm, hαNp, hαNm⟩,
      ⟨huSc', huSc, heSc', heSc, huSp, huSm, hαSp, hαSm⟩⟩ hE
  have hz : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  have h_αN_p := tendsto_alpha_pole (α := α) (g := fun _ ↦ (0 : ℝ)) (f := uHatN) (err := errN)
    (a := z_n) (d := 1) (cg := 0) (c := c_n) (sgn := 1) hε (Or.inl rfl) hz (by simpa using huNc)
    (by simpa using heNc) (by simpa using hαNp.mono fun p hp hρ ↦ by rw [hp hρ]; ring)
  have h_αN_m := tendsto_alpha_pole (α := α) (g := fun _ ↦ (0 : ℝ)) (f := uHatN) (err := errN)
    (a := z_n) (d := -1) (cg := 0) (c := c_n) (sgn := 1) hε (Or.inr rfl) hz
    (by simpa [sub_eq_add_neg] using huNc') (by simpa [sub_eq_add_neg] using heNc')
    (by simpa [sub_eq_add_neg] using hαNm.mono fun p hp hρ ↦ by rw [hp hρ]; ring)
  have h_αS_m := tendsto_alpha_pole (α := α) (g := fun _ ↦ (0 : ℝ)) (f := uHatS) (err := errS)
    (a := z_s) (d := -1) (cg := 0) (c := c_s) (sgn := -1) hε (Or.inr rfl) hz
    (by simpa [sub_eq_add_neg] using huSc) (by simpa [sub_eq_add_neg] using heSc)
    (by simpa [sub_eq_add_neg] using hαSm.mono fun p hp hρ ↦ by rw [hp hρ]; ring)
  have h_αS_p := tendsto_alpha_pole (α := α) (g := fun _ ↦ (0 : ℝ)) (f := uHatS) (err := errS)
    (a := z_s) (d := 1) (cg := 0) (c := c_s) (sgn := -1) hε (Or.inl rfl) hz
    (by simpa using huSc') (by simpa using heSc')
    (by simpa using hαSp.mono fun p hp hρ ↦ by rw [hp hρ]; ring)
  simp only [zero_sub, one_mul, neg_one_mul, ← sub_eq_add_neg] at h_αN_p h_αN_m h_αS_m h_αS_p
  have hu_m := tendsto_u_add (u := u) (g := upperRayGreen z_n) (f := uHatN) (k := 0)
    (by simpa using (tendsto_ray_at_shifted_pole (a := z_n) hε).1) huNc' huNm
  have hu_p := tendsto_u_add (u := u) (g := lowerRayGreen z_s) (f := uHatS) (k := 0)
    (by simpa using (tendsto_ray_at_shifted_pole (a := z_s) hε).2) huSc' huSp
  simp only [zero_mul, sub_zero] at hu_m hu_p
  have h_horiz := alpha_sub_horizon_eq_of_vacuum hvac h3.le h_αN_m h_αS_p hu_m hu_p hE
  rw [defect_eq_of_limits (hb1 (z_n + ε) h1) h_αN_p (tendsto_u_add (u := u) (g := upperRayGreen z_n)
      (f := uHatN) (k := 2) (tendsto_upperRayGreen_sub_two_log_nhdsWithin_zero (z_n := z_n) hε)
      huNc huNp),
    defect_eq_of_limits (hb2 (z_s - ε) h2) h_αS_m (tendsto_u_add (u := u) (g := lowerRayGreen z_s)
      (f := uHatS) (k := 2) (tendsto_lowerRayGreen_sub_two_log_nhdsWithin_zero (z_s := z_s) hε)
      huSc huSm)]
  linarith

private theorem conical_propagation_nms_4D_of_exp {u w α uTildeN uTildeS : ℝ × ℝ → ℝ}
    {z_n z_s z_1 z_2 b_1 b_2 : ℝ}
    (hz2s : z_2 < z_s) (hsn : z_s < z_n) (hnz1 : z_n < z_1)
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α) (hw_cd : ContDiffOn ℝ 1 w meridionalHalfPlane)
    (hu_nms : ∀ p ∈ meridionalHalfPlane, u p = 4 * Real.log p.1 + w p)
    (hb1 : ∀ z ∈ Ioo z_n z_1, HasWp4LogAngleDefectAt u α z b_1)
    (hb2 : ∀ z ∈ Ioo z_2 z_s, HasWp4LogAngleDefectAt u α z b_2)
    (huN_cont : ∃ U ∈ 𝓝 (0, z_n), ContinuousOn uTildeN U)
    (huS_cont : ∃ V ∈ 𝓝 (0, z_s), ContinuousOn uTildeS V)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = zAxisGreen p + lowerRayGreen z_n p + uTildeN p)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = zAxisGreen p + upperRayGreen z_s p + uTildeS p)
    (hαN_exp : ∃ c_n : ℝ, ∃ errN : ℝ × ℝ → ℝ, (∃ U ∈ 𝓝 (0, z_n), ContinuousOn errN U) ∧
      ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 →
        α p = lowerRayGreen z_n p + uTildeN p - (1 / 2) * Real.log (poleDist z_n p) -
          ((p.2 - z_n) / (2 * poleDist z_n p)) * (uTildeN p - uTildeN (0, z_n)) + c_n + errN p)
    (hαS_exp : ∃ c_s : ℝ, ∃ errS : ℝ × ℝ → ℝ, (∃ V ∈ 𝓝 (0, z_s), ContinuousOn errS V) ∧
      ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
        α p = upperRayGreen z_s p + uTildeS p - (1 / 2) * Real.log (poleDist z_s p) +
          ((p.2 - z_s) / (2 * poleDist z_s p)) * (uTildeS p - uTildeS (0, z_s)) + c_s + errS p)
    (h_unif : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ε₀ * partialRho w (ε₀, z) * partialZ w (ε₀, z)| ≤ E ε₀) :
    b_1 - b_2 = uTildeN (0, z_n) - uTildeS (0, z_s) := by
  obtain ⟨U_uN, hU_uN, huN_on⟩ := huN_cont; obtain ⟨V_uS, hV_uS, huS_on⟩ := huS_cont
  obtain ⟨c_n, errN, ⟨U_eN, hU_eN, heN_on⟩, hαN⟩ := hαN_exp
  obtain ⟨c_s, errS, ⟨V_eS, hV_eS, heS_on⟩, hαS⟩ := hαS_exp
  refine finish_conical_limit hU_uN hV_uS hU_eN hV_eS huN_on huS_on heN_on heS_on
    (1 / 2) 1 (-(1 / 2)) (-(1 / 2)) (3 / 2) 1 (1 / 2) (1 / 2) b_1 b_2 ?_ (by ring)
  filter_upwards [eventually_conical_window hz2s hsn hnz1 hU_uN hU_eN hV_uS hV_eS
    huN_on heN_on huS_on heS_on huN_eq hαN huS_eq hαS, h_unif] with
    ε ⟨hε, ⟨h1, h2, h3⟩, ⟨huNc, huNc', heNc, heNc', huNp, huNm, hαNp, hαNm⟩,
      ⟨huSc', huSc, heSc', heSc, huSp, huSm, hαSp, hαSm⟩⟩ hE
  have hlNp := (tendsto_ray_at_shifted_pole (a := z_n) hε).2
  have huSm' := (tendsto_ray_at_shifted_pole (a := z_s) hε).1
  have h_αN_p := tendsto_alpha_pole (α := α) (g := fun p ↦ lowerRayGreen z_n p + uTildeN p)
    (f := uTildeN) (err := errN) (a := z_n) (d := 1) (c := c_n) (sgn := -1) hε (Or.inl rfl)
    (by simpa using hlNp.add (tendsto_slice_at_zero huNc)) (by simpa using huNc)
    (by simpa using heNc) (by simpa using hαNp.mono fun p hp hρ ↦ by rw [hp hρ]; ring)
  have h_αS_m := tendsto_alpha_pole (α := α) (g := fun p ↦ upperRayGreen z_s p + uTildeS p)
    (f := uTildeS) (err := errS) (a := z_s) (d := -1) (c := c_s) (sgn := 1) hε (Or.inr rfl)
    (by simpa [sub_eq_add_neg] using huSm'.add (tendsto_slice_at_zero huSc))
    (by simpa [sub_eq_add_neg] using huSc) (by simpa [sub_eq_add_neg] using heSc)
    (by simpa [sub_eq_add_neg] using hαSm.mono fun p hp hρ ↦ by rw [hp hρ]; ring)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h_αN_p h_αS_m
  have h_diff := nms_epsilon0_diff_eq hε h3.le hvac hw_cd hu_nms huNc' huSc'
    heNc' heSc heSc' huNm huSp hαNm hαSp hE
  rw [defect_eq_of_limits (hb1 (z_n + ε) h1) h_αN_p (tendsto_uBar_zAxis_add hlNp huNc huNp),
    defect_eq_of_limits (hb2 (z_s - ε) h2) h_αS_m (tendsto_uBar_zAxis_add huSm' huSc huSm)]
  linarith

/-- Propagation of logarithmic angle defects across a 4D horizon rod $(z_s, z_n)$:
given a 4D Weyl–Papapetrou vacuum solution $(u, \alpha)$ on `meridionalHalfPlane`, axis rods
$\Gamma_1 = (z_n, z_1)$ and $\Gamma_2 = (z_2, z_s)$ with logarithmic angle defects $b_1$ and
$b_2$, $C^1$ pole renormalizations $u = G_{\{z > z_n\}} + \hat{u}_n$ near $N = (0, z_n)$ and
$u = G_{\{z < z_s\}} + \hat{u}_s$ near $S = (0, z_s)$, and $C^1$ regularity of $u$ on an open
neighborhood of the horizon rod $\{0\} \times (z_s, z_n)$, the defect difference satisfies
$$b_1 - b_2 = \hat{u}_s(0, z_s) - \hat{u}_n(0, z_n).$$ -/
theorem conical_propagation_horizon_4D {u α uHatN uHatS : ℝ × ℝ → ℝ}
    {z_n z_s z_1 z_2 b_1 b_2 : ℝ}
    (hz2s : z_2 < z_s) (hsn : z_s < z_n) (hnz1 : z_n < z_1)
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α)
    (hb1 : ∀ z ∈ Ioo z_n z_1, HasWp4LogAngleDefectAt u α z b_1)
    (hb2 : ∀ z ∈ Ioo z_2 z_s, HasWp4LogAngleDefectAt u α z b_2)
    (huN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 uHatN U)
    (huS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 uHatS V)
    (hu_hor : ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) ∧
      ContDiffOn ℝ 1 u W)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = upperRayGreen z_n p + uHatN p)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = lowerRayGreen z_s p + uHatS p) :
    b_1 - b_2 = uHatS (0, z_s) - uHatN (0, z_n) := by
  obtain ⟨U, hU, huN⟩ := huN_cd
  obtain ⟨V, hV, huS⟩ := huS_cd
  obtain ⟨W, hW, hW_sub, hu_W⟩ := hu_hor
  exact conical_propagation_horizon_4D_of_exp hz2s hsn hnz1 hvac hb1 hb2
    ⟨U, hU, huN.continuousOn⟩ ⟨V, hV, huS.continuousOn⟩ huN_eq huS_eq
    (wp4_alpha_expansion_horizon_north hvac hU huN huN_eq)
    (wp4_alpha_expansion_horizon_south hvac hV huS huS_eq)
    (wp4_unif_rod_decay_of_contDiffOn hW hW_sub hu_W)

/-- Propagation of logarithmic angle defects across a 4D negative-mass singularity (NMS) rod
$(z_s, z_n)$: given a 4D Weyl–Papapetrou vacuum solution $(u, \alpha)$ on `meridionalHalfPlane`
with axis rods $\Gamma_1 = (z_n, z_1)$ and $\Gamma_2 = (z_2, z_s)$ having logarithmic angle
defects $b_1$ and $b_2$, NMS blow-up $u = 4 \log \rho + w$ with $w$ of class $C^1$ on
`meridionalHalfPlane` and on an open neighborhood of $\{0\} \times (z_s, z_n)$, and $C^1$ pole
renormalizations $u = 2 \log \rho + G_{\{z < z_n\}} + \tilde{u}_n$ near $N = (0, z_n)$ and
$u = 2 \log \rho + G_{\{z > z_s\}} + \tilde{u}_s$ near $S = (0, z_s)$, the defect jump satisfies
$$b_1 - b_2 = \tilde{u}_n(0, z_n) - \tilde{u}_s(0, z_s).$$ -/
theorem conical_propagation_nms_4D {u w α uTildeN uTildeS : ℝ × ℝ → ℝ}
    {z_n z_s z_1 z_2 b_1 b_2 : ℝ}
    (hz2s : z_2 < z_s) (hsn : z_s < z_n) (hnz1 : z_n < z_1)
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α) (hw_cd : ContDiffOn ℝ 1 w meridionalHalfPlane)
    (hu_nms : ∀ p ∈ meridionalHalfPlane, u p = 4 * Real.log p.1 + w p)
    (hb1 : ∀ z ∈ Ioo z_n z_1, HasWp4LogAngleDefectAt u α z b_1)
    (hb2 : ∀ z ∈ Ioo z_2 z_s, HasWp4LogAngleDefectAt u α z b_2)
    (huN_cd : ∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 uTildeN U)
    (huS_cd : ∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 uTildeS V)
    (hw_rod : ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) ∧
      ContDiffOn ℝ 1 w W)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = zAxisGreen p + lowerRayGreen z_n p + uTildeN p)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = zAxisGreen p + upperRayGreen z_s p + uTildeS p) :
    b_1 - b_2 = uTildeN (0, z_n) - uTildeS (0, z_s) := by
  obtain ⟨U, hU, huN⟩ := huN_cd
  obtain ⟨V, hV, huS⟩ := huS_cd
  obtain ⟨W, hW, hW_sub, hw_W⟩ := hw_rod
  exact conical_propagation_nms_4D_of_exp hz2s hsn hnz1 hvac hw_cd hu_nms hb1 hb2
    ⟨U, hU, huN.continuousOn⟩ ⟨V, hV, huS.continuousOn⟩ huN_eq huS_eq
    (wp4_alpha_expansion_nms_north hvac hU huN huN_eq)
    (wp4_alpha_expansion_nms_south hvac hV huS huS_eq)
    (wp4_unif_rod_decay_of_contDiffOn hW hW_sub hw_W)

/-- Combined 4D conical singularity propagation formula across both horizon and negative-mass
singularity rods: if $(z_s, z_n)$ separates axis rods $\Gamma_1 = (z_n, z_1)$ (defect $b_1$) and
$\Gamma_2 = (z_2, z_s)$ (defect $b_2$) in a 4D Weyl–Papapetrou vacuum spacetime $(u, \alpha)$,
then $b_1 - b_2 = \hat{u}_s(0, z_s) - \hat{u}_n(0, z_n)$ under the horizon-rod hypotheses and
$b_1 - b_2 = \tilde{u}_n(0, z_n) - \tilde{u}_s(0, z_s)$ under the NMS-rod hypotheses. -/
theorem conical_propagation_4D {u w α uHatN uHatS uTildeN uTildeS : ℝ × ℝ → ℝ}
    {z_n z_s z_1 z_2 b_1 b_2 : ℝ}
    (hz2s : z_2 < z_s) (hsn : z_s < z_n) (hnz1 : z_n < z_1)
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α)
    (hb1 : ∀ z ∈ Ioo z_n z_1, HasWp4LogAngleDefectAt u α z b_1)
    (hb2 : ∀ z ∈ Ioo z_2 z_s, HasWp4LogAngleDefectAt u α z b_2) :
    (((∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 uHatN U) ∧
      (∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 uHatS V) ∧
      (∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) ∧
        ContDiffOn ℝ 1 u W) ∧
      (∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = upperRayGreen z_n p + uHatN p) ∧
      (∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = lowerRayGreen z_s p + uHatS p)) →
      b_1 - b_2 = uHatS (0, z_s) - uHatN (0, z_n)) ∧
    ((ContDiffOn ℝ 1 w meridionalHalfPlane ∧
      (∀ p ∈ meridionalHalfPlane, u p = 4 * Real.log p.1 + w p) ∧
      (∃ U ∈ 𝓝 (0, z_n), ContDiffOn ℝ 1 uTildeN U) ∧
      (∃ V ∈ 𝓝 (0, z_s), ContDiffOn ℝ 1 uTildeS V) ∧
      (∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) ∧
        ContDiffOn ℝ 1 w W) ∧
      (∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = zAxisGreen p + lowerRayGreen z_n p + uTildeN p) ∧
      (∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = zAxisGreen p + upperRayGreen z_s p + uTildeS p)) →
      b_1 - b_2 = uTildeN (0, z_n) - uTildeS (0, z_s)) :=
  ⟨fun h ↦ conical_propagation_horizon_4D hz2s hsn hnz1 hvac hb1 hb2 h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2,
    fun h ↦ conical_propagation_nms_4D hz2s hsn hnz1 hvac h.1 h.2.1 hb1 hb2 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩

end ConicalPropagation

end Papers.arxiv_2105_13260
