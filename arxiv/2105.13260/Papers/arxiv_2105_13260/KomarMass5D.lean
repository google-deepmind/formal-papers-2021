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

public import Papers.arxiv_2105_13260.BlackHolesAndForce5D

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 5D Hopf Komar Mass Integral

Genuine 3-sphere Hopf Komar mass integral with Hodge-star erratum analysis and asymptotic limit for
arbitrary finite rod superpositions (``).

## Main declarations

- **5D Hopf polar map & Minkowski Hodge-star counterexample**: `wp5HopfPolar`,
  `wp5HopfPolar_def`, `wp5HopfPolar_fst`, `wp5HopfPolar_snd`, `poleDist_zero_wp5HopfPolar`,
  `integral_sin_two_mul_Icc_half_pi`, `hopfSphereAngularVolume`, `wp5MinkowskiU`,
  `wp5MinkowskiV`, `wp5MinkowskiAlpha`, `wp5MinkowskiLapsePot`, `isWp5VacuumOn_minkowski5D`,
  `exp_two_alpha_sub_U_minkowski5D_eq`, `tendsto_exp_two_alpha_sub_U_minkowski5D_zero`.
- **5D Hopf Komar sphere integral & superposition ADM mass**: `wp5KomarSphereIntegral`,
  `wp5KomarSphereIntegral_def`, `wp5KomarSphereIntegral_eq_theta_integral`,
  `tendsto_wp5KomarSphereIntegral_intervalGreen`, `wp5SuperpositionLapsePot`,
  `wp5SuperpositionLapsePot_def`, `tendsto_wp5KomarSphereIntegral_superposition`,
  `wp5SuperpositionMassFormula`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- ``, ``, ``, ``,
  ``, ``: 5D Hopf Komar mass integral and superposition ADM mass.

## Formalization Notes

- In `` (line 1698), the printed formula
  $\star d\xi = \rho e^{2\alpha - U}(-U_\rho\,dz\wedge d\phi\wedge d\psi +
  U_z\,d\rho\wedge d\phi\wedge d\psi) = U_r e^{2\alpha - U} r^3 \sin(2\theta)\,d\theta\wedge
  d\phi\wedge d\psi$ omits the inverse-metric factors $(-g^{00}) g^{\rho\rho} = e^{U - 2\alpha}$
  when raising indices on $dt\wedge d\rho$ and $dt\wedge dz$ (and line 1700 treats $e^{2\alpha - U}$
  as $1 + O(r^{-1})$, whereas under $\rho = r^2\sin(2\theta)$, $z = r^2\cos(2\theta)$ on flat 5D
  Minkowski spacetime `exp_two_alpha_sub_U_minkowski5D_eq` shows $e^{2\alpha - U} = 1 / r^2 \to 0$).
  By `sqrt_abs_det_wp5Metric_mul_inv_mul_exp_neg_U`, the true Hodge star cancels $e^{2\alpha - U}$
  identically, yielding $\star d\xi|_{S^3_r} = U_r r^3 \sin(2\theta)\,d\theta\wedge d\phi\wedge
  d\psi$, which `wp5KomarSphereIntegral` integrates to recover `` and
  `` unconditionally.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. 5D Hopf Polar Map and Flat Minkowski Hodge-Star Counterexample -/

section MinkowskiHodgeStar5D

/-- 5D Hopf polar coordinate map $(r, \theta) \mapsto (\rho, z) = (r^2 \sin(2\theta),
r^2 \cos(2\theta))$ for $\theta \in [0, \pi / 2]$. -/
noncomputable def wp5HopfPolar (r θ : ℝ) : ℝ × ℝ :=
  (r ^ 2 * Real.sin (2 * θ), r ^ 2 * Real.cos (2 * θ))

theorem wp5HopfPolar_def (r θ : ℝ) :
    wp5HopfPolar r θ = (r ^ 2 * Real.sin (2 * θ), r ^ 2 * Real.cos (2 * θ)) := by rfl

@[simp, grind =] theorem wp5HopfPolar_fst (r θ : ℝ) :
    (wp5HopfPolar r θ).1 = r ^ 2 * Real.sin (2 * θ) := by rfl

@[simp, grind =] theorem wp5HopfPolar_snd (r θ : ℝ) :
    (wp5HopfPolar r θ).2 = r ^ 2 * Real.cos (2 * θ) := by rfl

/-- Origin pole distance $r_0(\mathrm{wp5HopfPolar}\; r\; \theta) = r^2$. -/
@[simp, grind =] theorem poleDist_zero_wp5HopfPolar (r θ : ℝ) :
    poleDist 0 (wp5HopfPolar r θ) = r ^ 2 := by
  rw [wp5HopfPolar_def]; exact poleDist_zero_polar5D r θ

/-- Angular Hopf integral $\int_0^{\pi / 2} \sin(2\theta)\,d\theta = 1$. -/
theorem integral_sin_two_mul_Icc_half_pi :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * θ)) = 1 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x ↦ -(1 / 2) * Real.cos (2 * x)) (Real.sin (2 * θ)) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    convert (h1.cos).const_mul (-(1 / 2 : ℝ)) using 1; ring
  have hint : IntervalIntegrable (fun θ ↦ Real.sin (2 * θ)) MeasureTheory.volume
      0 (Real.pi / 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
    show 2 * (Real.pi / 2) = Real.pi by ring, mul_zero, Real.cos_pi, Real.cos_zero]; ring

/-- Hopf angular volume integral $\int_0^{2\pi} \int_0^{2\pi} \int_0^{\pi / 2} \sin(2\theta)\,
d\theta\,d\phi\,d\psi = 4\pi^2$ over $S^3$. -/
theorem hopfSphereAngularVolume :
    (∫ _ψ in (0 : ℝ)..(2 * Real.pi), ∫ _φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * θ)) = 4 * Real.pi ^ 2 := by
  rw [integral_sin_two_mul_Icc_half_pi]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-- Flat 5D Minkowski potential $u(\rho, z) = G_{\{z > 0\}}(\rho, z) - \log 2$ in Hopf-normalized
Weyl–Papapetrou coordinates $(\rho, z) = (r^2 \sin 2\theta, r^2 \cos 2\theta)$. -/
noncomputable def wp5MinkowskiU (p : ℝ × ℝ) : ℝ := upperRayGreen 0 p - Real.log 2

theorem wp5MinkowskiU_def (p : ℝ × ℝ) : wp5MinkowskiU p = upperRayGreen 0 p - Real.log 2 := by
  rfl

/-- Flat 5D Minkowski potential $v(\rho, z) = G_{\{z < 0\}}(\rho, z) - \log 2$ in Hopf-normalized
Weyl–Papapetrou coordinates. -/
noncomputable def wp5MinkowskiV (p : ℝ × ℝ) : ℝ := lowerRayGreen 0 p - Real.log 2

theorem wp5MinkowskiV_def (p : ℝ × ℝ) : wp5MinkowskiV p = lowerRayGreen 0 p - Real.log 2 := by
  rfl

/-- Flat 5D Minkowski conformal factor $\alpha(\rho, z) = -\frac{1}{2} \log r_0(\rho, z) - \log 2$
under which $e^{2\alpha}(d\rho^2 + dz^2) = dr^2 + r^2\,d\theta^2$ for
$(\rho, z) = (r^2 \sin 2\theta, r^2 \cos 2\theta)$. -/
noncomputable def wp5MinkowskiAlpha (p : ℝ × ℝ) : ℝ :=
  -(1 / 2) * Real.log (poleDist 0 p) - Real.log 2

theorem wp5MinkowskiAlpha_def (p : ℝ × ℝ) :
    wp5MinkowskiAlpha p = -(1 / 2) * Real.log (poleDist 0 p) - Real.log 2 := by rfl

/-- Lapse potential $U(\rho, z) = u(\rho, z) + v(\rho, z) - 2 \log \rho$ of the Hopf-normalized
flat 5D Minkowski Weyl–Papapetrou metric. -/
noncomputable def wp5MinkowskiLapsePot (p : ℝ × ℝ) : ℝ :=
  wp5MinkowskiU p + wp5MinkowskiV p - 2 * Real.log p.1

/-- The Hopf-normalized flat 5D Minkowski triple `(wp5MinkowskiU, wp5MinkowskiV, wp5MinkowskiAlpha)`
satisfies the 5D Weyl–Papapetrou vacuum system on `meridionalHalfPlane`. -/
theorem isWp5VacuumOn_minkowski5D :
    IsWp5VacuumOn meridionalHalfPlane wp5MinkowskiU wp5MinkowskiV wp5MinkowskiAlpha := by
  rw [isWp5VacuumOn_def]
  have hα_cd : ContDiffOn ℝ 2 wp5MinkowskiAlpha meridionalHalfPlane := fun p hp ↦
    ((contDiffAt_const.mul ((contDiffAt_poleDist (Or.inl (ne_of_gt hp))).log
      (poleDist_pos_of_fst_pos hp).ne')).sub contDiffAt_const).contDiffWithinAt
  have hu_harm : IsAxisymmetricHarmonicOn wp5MinkowskiU meridionalHalfPlane :=
    isAxisymmetricHarmonicOn_upperRayGreen 0 |>.sub
      (fun _ hp ↦ (contDiffOn_upperRayGreen 0).contDiffAt
        (isOpen_meridionalHalfPlane.mem_nhds hp))
      (fun _ _ ↦ contDiffAt_const) (IsAxisymmetricHarmonicOn.const _ _)
  have hv_harm : IsAxisymmetricHarmonicOn wp5MinkowskiV meridionalHalfPlane :=
    isAxisymmetricHarmonicOn_lowerRayGreen 0 |>.sub
      (fun _ hp ↦ (contDiffOn_lowerRayGreen 0).contDiffAt
        (isOpen_meridionalHalfPlane.mem_nhds hp))
      (fun _ _ ↦ contDiffAt_const) (IsAxisymmetricHarmonicOn.const _ _)
  refine ⟨(contDiffOn_upperRayGreen 0).sub contDiffOn_const,
    (contDiffOn_lowerRayGreen 0).sub contDiffOn_const, hα_cd, hu_harm, hv_harm, fun p hp ↦ ?_⟩
  rcases p with ⟨ρ, z⟩
  have hρ : 0 < ρ := hp
  have hr0_pos : 0 < poleDist 0 (ρ, z) := poleDist_pos_of_fst_pos hρ
  have hur : partialRho wp5MinkowskiU (ρ, z) = partialRho (upperRayGreen 0) (ρ, z) := by
    have h1 := ((hasDerivAt_upperRayGreen_fst (b := 0) (z := z) hρ).sub_const
      (Real.log 2)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ wp5MinkowskiU_def (r, z))
    rw [partialRho_def, partialRho_def]; dsimp only
    rw [h1.deriv, (hasDerivAt_upperRayGreen_fst hρ).deriv]
  have huz : partialZ wp5MinkowskiU (ρ, z) = partialZ (upperRayGreen 0) (ρ, z) := by
    have h1 := ((hasDerivAt_upperRayGreen_snd (b := 0) (z := z) hρ).sub_const
      (Real.log 2)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ wp5MinkowskiU_def (ρ, w))
    rw [partialZ_def, partialZ_def]; dsimp only
    rw [h1.deriv, (hasDerivAt_upperRayGreen_snd hρ).deriv]
  have hvr : partialRho wp5MinkowskiV (ρ, z) = partialRho (lowerRayGreen 0) (ρ, z) := by
    have h1 := ((hasDerivAt_lowerRayGreen_fst (a := 0) (z := z) hρ).sub_const
      (Real.log 2)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ wp5MinkowskiV_def (r, z))
    rw [partialRho_def, partialRho_def]; dsimp only
    rw [h1.deriv, (hasDerivAt_lowerRayGreen_fst hρ).deriv]
  have hvz : partialZ wp5MinkowskiV (ρ, z) = partialZ (lowerRayGreen 0) (ρ, z) := by
    have h1 := ((hasDerivAt_lowerRayGreen_snd (a := 0) (z := z) hρ).sub_const
      (Real.log 2)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ wp5MinkowskiV_def (ρ, w))
    rw [partialZ_def, partialZ_def]; dsimp only
    rw [h1.deriv, (hasDerivAt_lowerRayGreen_snd hρ).deriv]
  have hαr : partialRho wp5MinkowskiAlpha (ρ, z) = -ρ / (2 * poleDist 0 (ρ, z) ^ 2) := by
    have hd := ((((hasDerivAt_poleDist_fst (a := 0) (z := z) (Or.inl hρ.ne')).log
      hr0_pos.ne').const_mul (-(1 / 2 : ℝ))).sub_const (Real.log 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ wp5MinkowskiAlpha_def (r, z))
    rw [partialRho_def]; dsimp only; rw [hd.deriv]; field_simp [hr0_pos.ne']
  have hαz : partialZ wp5MinkowskiAlpha (ρ, z) = -z / (2 * poleDist 0 (ρ, z) ^ 2) := by
    have hd := ((((hasDerivAt_poleDist_snd (a := 0) (z := z) (Or.inl hρ.ne')).log
      hr0_pos.ne').const_mul (-(1 / 2 : ℝ))).sub_const (Real.log 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ wp5MinkowskiAlpha_def (ρ, w))
    rw [partialZ_def]; dsimp only; rw [hd.deriv]; field_simp [hr0_pos.ne']; ring
  have hsq : poleDist 0 (ρ, z) ^ 2 = ρ ^ 2 + z ^ 2 := by
    have := poleDist_sq 0 (ρ, z); simp only [sub_zero] at this; exact this
  refine ⟨?_, ?_⟩
  · rw [hαr, wp5AlphaRhoRhs_def, hur, huz, hvr, hvz, partialRho_upperRayGreen hρ,
      partialZ_upperRayGreen hρ, partialRho_lowerRayGreen hρ, partialZ_lowerRayGreen hρ]
    dsimp only; field_simp [hρ.ne', hr0_pos.ne']; linear_combination 2 * hsq
  · rw [hαz, wp5AlphaZRhs_def, hur, huz, hvr, hvz, partialRho_upperRayGreen hρ,
      partialZ_upperRayGreen hρ, partialRho_lowerRayGreen hρ, partialZ_lowerRayGreen hρ]
    dsimp only; field_simp [hρ.ne', hr0_pos.ne']; ring

/-- Counterexample to the extraneous $e^{2\alpha - U}$ Hodge-star factor: on flat 5D Minkowski
spacetime in Hopf polar coordinates $(\rho, z) = (r^2 \sin 2\theta, r^2 \cos 2\theta)$ with $r > 0$
and $\theta \in (0, \pi / 2)$, $e^{2\alpha - U}$ equals $1 / r^2$ (rather than $1 + O(r^{-1})$). -/
theorem exp_two_alpha_sub_U_minkowski5D_eq {r θ : ℝ} (hr : 0 < r) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    Real.exp (2 * wp5MinkowskiAlpha (wp5HopfPolar r θ) -
      wp5MinkowskiLapsePot (wp5HopfPolar r θ)) = 1 / r ^ 2 := by
  have hsin : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hρ : 0 < (wp5HopfPolar r θ).1 := mul_pos (sq_pos_of_pos hr) hsin
  have hU : wp5MinkowskiLapsePot (wp5HopfPolar r θ) = -2 * Real.log 2 := by
    rw [wp5MinkowskiLapsePot, wp5MinkowskiU, wp5MinkowskiV]
    have hpart := lowerRayGreen_add_upperRayGreen (a := 0) hρ
    rw [zAxisGreen_def] at hpart; linarith
  have hα : 2 * wp5MinkowskiAlpha (wp5HopfPolar r θ) = -Real.log (r ^ 2) - 2 * Real.log 2 := by
    rw [wp5MinkowskiAlpha, poleDist_zero_wp5HopfPolar]; ring
  rw [hα, hU, show -Real.log (r ^ 2) - 2 * Real.log 2 - -2 * Real.log 2 = -Real.log (r ^ 2) by ring,
    Real.exp_neg, Real.exp_log (sq_pos_of_pos hr), one_div]

/-- Along any interior Hopf angle $\theta \in (0, \pi / 2)$ on flat 5D Minkowski spacetime,
$e^{2\alpha - U}(\mathrm{wp5HopfPolar}\; r\; \theta) \to 0 \neq 1$ as $r \to \infty$. -/
theorem tendsto_exp_two_alpha_sub_U_minkowski5D_zero {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    Tendsto (fun r ↦ Real.exp (2 * wp5MinkowskiAlpha (wp5HopfPolar r θ) -
      wp5MinkowskiLapsePot (wp5HopfPolar r θ))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ ↦ 1 / r ^ 2) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0))
    simpa [Function.comp_def, one_div] using h
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (exp_two_alpha_sub_U_minkowski5D_eq hr hθ₀ hθ₁).symm

end MinkowskiHodgeStar5D

/-! ### 2. 5D Hopf Komar Sphere Integral and Superposition ADM Mass -/

section KomarSphereIntegral5D

/-- Genuine 5D Hopf Komar sphere integral
$-\frac{3}{32\pi} \int_0^{2\pi} \int_0^{2\pi} \int_0^{\pi / 2} \partial_r(U(r^2 \sin 2\theta,
r^2 \cos 2\theta))\,r^3 \sin(2\theta)\,d\theta\,d\phi\,d\psi$ over the coordinate 3-sphere $S^3_r$
obtained after the exact Hodge-star metric cancellation
`sqrt_abs_det_wp5Metric_mul_inv_mul_exp_neg_U`. -/
noncomputable def wp5KomarSphereIntegral (U : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  -(3 / (32 * Real.pi)) * ∫ _ψ in (0 : ℝ)..(2 * Real.pi),
    ∫ _φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        deriv (fun s ↦ U (wp5HopfPolar s θ)) r * r ^ 3 * Real.sin (2 * θ)

theorem wp5KomarSphereIntegral_def (U : ℝ × ℝ → ℝ) (r : ℝ) :
    wp5KomarSphereIntegral U r =
      -(3 / (32 * Real.pi)) * ∫ _ψ in (0 : ℝ)..(2 * Real.pi),
        ∫ _φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            deriv (fun s ↦ U (wp5HopfPolar s θ)) r * r ^ 3 * Real.sin (2 * θ) := by rfl

/-- Reduction of `wp5KomarSphereIntegral` over the $(\phi, \psi) \in [0, 2\pi)^2$ toroidal fibers to
a 1D integral over $\theta \in [0, \pi / 2]$. -/
theorem wp5KomarSphereIntegral_eq_theta_integral (U : ℝ × ℝ → ℝ) (r : ℝ) :
    wp5KomarSphereIntegral U r =
      -(3 * Real.pi / 8) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        deriv (fun s ↦ U (wp5HopfPolar s θ)) r * r ^ 3 * Real.sin (2 * θ) := by
  rw [wp5KomarSphereIntegral_def]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  generalize (∫ θ in (0 : ℝ)..(Real.pi / 2),
    deriv (fun s ↦ U (wp5HopfPolar s θ)) r * r ^ 3 * Real.sin (2 * θ)) = I
  field_simp [Real.pi_ne_zero]; ring

private theorem hasDerivAt_wp5HopfPolar_comp {U : ℝ × ℝ → ℝ} {r θ : ℝ}
    (hU : DifferentiableAt ℝ U (wp5HopfPolar r θ)) :
    HasDerivAt (fun s ↦ U (wp5HopfPolar s θ))
      (2 * r * Real.sin (2 * θ) * partialRho U (wp5HopfPolar r θ) +
        2 * r * Real.cos (2 * θ) * partialZ U (wp5HopfPolar r θ)) r := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.sin (2 * θ)) (2 * r * Real.sin (2 * θ)) r := by
    simpa [pow_one] using ((hasDerivAt_id r).pow 2).mul_const (Real.sin (2 * θ))
  have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.cos (2 * θ)) (2 * r * Real.cos (2 * θ)) r := by
    simpa [pow_one] using ((hasDerivAt_id r).pow 2).mul_const (Real.cos (2 * θ))
  have hd_pair : HasDerivAt (fun s : ℝ ↦ wp5HopfPolar s θ)
      (2 * r * Real.sin (2 * θ), 2 * r * Real.cos (2 * θ)) r := hd1.prodMk hd2
  have hcomp := hU.hasFDerivAt.comp_hasDerivAt r hd_pair
  have hlin : fderiv ℝ U (wp5HopfPolar r θ) (2 * r * Real.sin (2 * θ), 2 * r * Real.cos (2 * θ)) =
      2 * r * Real.sin (2 * θ) * partialRho U (wp5HopfPolar r θ) +
        2 * r * Real.cos (2 * θ) * partialZ U (wp5HopfPolar r θ) := by
    have hvec : (2 * r * Real.sin (2 * θ), 2 * r * Real.cos (2 * θ)) =
        (2 * r * Real.sin (2 * θ)) • ((1 : ℝ), (0 : ℝ)) +
          (2 * r * Real.cos (2 * θ)) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      partialRho_eq_fderiv hU, partialZ_eq_fderiv hU]
  rwa [hlin] at hcomp

private theorem komar_integrand_intervalGreen_eq {a b r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2)) :
    deriv (fun s ↦ intervalGreen a b (wp5HopfPolar s θ)) r * r ^ 3 * Real.sin (2 * θ) =
      2 * r ^ 2 * Real.sin (2 * θ) *
        (b / poleDist b (wp5HopfPolar r θ) - a / poleDist a (wp5HopfPolar r θ)) := by
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ₀
  · simp
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ₁
    · simp [show 2 * (Real.pi / 2) = Real.pi by ring]
    · have hsin : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hp : 0 < (wp5HopfPolar r θ).1 := mul_pos (sq_pos_of_pos hr) hsin
      have hdiff : DifferentiableAt ℝ (intervalGreen a b) (wp5HopfPolar r θ) :=
        ((contDiffOn_intervalGreen a b (n := 2)).contDiffAt
          (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt (by norm_num)
      rw [(hasDerivAt_wp5HopfPolar_comp hdiff).deriv, ← euler_intervalGreen hp]
      simp only [wp5HopfPolar_fst, wp5HopfPolar_snd]; ring

/-- For any rod endpoints $a, b \in \mathbb{R}$, the genuine 5D Hopf Komar sphere integral of
`intervalGreen a b` over $S^3_r$ converges to $\frac{3\pi}{4}(a - b)$ as $r \to \infty$. -/
theorem tendsto_wp5KomarSphereIntegral_intervalGreen (a b : ℝ) :
    Tendsto (wp5KomarSphereIntegral (intervalGreen a b)) atTop
      (𝓝 ((3 * Real.pi / 4) * (a - b))) := by
  set M := |a| + |b|
  let g : ℝ → ℝ → ℝ := fun r θ ↦
    2 * r ^ 2 * Real.sin (2 * θ) *
      (b / poleDist b (wp5HopfPolar r θ) - a / poleDist a (wp5HopfPolar r θ))
  have hg_cont : ∀ r : ℝ, M < r ^ 2 → Continuous (g r) := by
    intro r hrM
    have hpos : ∀ c : ℝ, |c| ≤ M → ∀ θ : ℝ, poleDist c (wp5HopfPolar r θ) ≠ 0 := by
      intro c hc θ
      have h := (abs_le.mp (abs_poleDist_sub_poleDist_zero_le c (wp5HopfPolar r θ))).1
      rw [poleDist_zero_wp5HopfPolar] at h
      exact (by linarith : 0 < poleDist c (wp5HopfPolar r θ)).ne'
    have hwp : Continuous (wp5HopfPolar r) :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).prodMk
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    exact (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).mul
      ((continuous_const.div ((continuous_poleDist b).comp hwp)
        (hpos b (le_add_of_nonneg_left (abs_nonneg a)))).sub
        (continuous_const.div ((continuous_poleDist a).comp hwp)
          (hpos a (le_add_of_nonneg_right (abs_nonneg b)))))
  have h_theta_lim : Tendsto
      (fun r ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
        deriv (fun s ↦ intervalGreen a b (wp5HopfPolar s θ)) r * r ^ 3 * Real.sin (2 * θ))
      atTop (𝓝 (2 * (b - a))) := by
    have h_err_zero : Tendsto (fun r : ℝ ↦
        (2 * M ^ 2 / (r ^ 2 - M)) * (Real.pi / 2)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun r : ℝ ↦ r ^ 2 - M) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-M) (tendsto_pow_atTop (by decide : 2 ≠ 0))
      simpa [div_eq_mul_inv] using
        (((tendsto_const_nhds (x := 2 * M ^ 2)).mul (tendsto_inv_atTop_zero.comp hsub)).mul
          tendsto_const_nhds)
    have h_ev : ∀ᶠ r in atTop,
        |(∫ θ in (0 : ℝ)..(Real.pi / 2),
            deriv (fun s ↦ intervalGreen a b (wp5HopfPolar s θ)) r * r ^ 3 * Real.sin (2 * θ)) -
          2 * (b - a)| ≤ (2 * M ^ 2 / (r ^ 2 - M)) * (Real.pi / 2) := by
      filter_upwards [eventually_gt_atTop (M + 1)] with r hr
      have hM_nonneg : 0 ≤ M := add_nonneg (abs_nonneg a) (abs_nonneg b)
      have hr_pos : 0 < r := by linarith
      have hr_sq : M < r ^ 2 := by nlinarith
      have h_int_eq : (∫ θ in (0 : ℝ)..(Real.pi / 2),
          deriv (fun s ↦ intervalGreen a b (wp5HopfPolar s θ)) r * r ^ 3 * Real.sin (2 * θ)) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), g r θ :=
        intervalIntegral.integral_congr fun θ hθ ↦ komar_integrand_intervalGreen_eq hr_pos hθ
      have h_const_int : 2 * (b - a) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (b - a) * Real.sin (2 * θ) := by
        rw [intervalIntegral.integral_const_mul, integral_sin_two_mul_Icc_half_pi, mul_one]
      have h_sub_int : (∫ θ in (0 : ℝ)..(Real.pi / 2), g r θ) -
            ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (b - a) * Real.sin (2 * θ) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), (g r θ - 2 * (b - a) * Real.sin (2 * θ)) :=
        (intervalIntegral.integral_sub ((hg_cont r hr_sq).intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _)).symm
      rw [h_int_eq, h_const_int, h_sub_int, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ)
        (a := 0) (b := Real.pi / 2) (C := 2 * M ^ 2 / (r ^ 2 - M))
        fun θ hθ ↦ ?_).trans_eq (by rw [sub_zero, abs_of_pos (half_pos Real.pi_pos)])
      have hθ_cc : θ ∈ Icc (0 : ℝ) (Real.pi / 2) := by
        have := uIoc_subset_uIcc hθ; rwa [uIcc_of_le (half_pos Real.pi_pos).le] at this
      rw [Real.norm_eq_abs]
      rcases eq_or_lt_of_le hθ_cc.1 with rfl | hθ₀
      · dsimp [g]; simp only [mul_zero, Real.sin_zero, zero_mul, sub_self, abs_zero]
        positivity
      · rcases eq_or_lt_of_le hθ_cc.2 with rfl | hθ₁
        · dsimp [g]
          rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
          simp only [mul_zero, zero_mul, sub_self, abs_zero]
          positivity
        · have hsin_pos : 0 < Real.sin (2 * θ) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hp : 0 < (wp5HopfPolar r θ).1 := mul_pos (sq_pos_of_pos hr_pos) hsin_pos
          have heul := abs_euler_intervalGreen_sub_le (a := a) (b := b) hp
            (by rwa [poleDist_zero_wp5HopfPolar])
          rw [euler_intervalGreen hp, poleDist_zero_wp5HopfPolar] at heul
          have hdiff_eq : g r θ - 2 * (b - a) * Real.sin (2 * θ) =
              2 * r ^ 2 * Real.sin (2 * θ) *
                (b / poleDist b (wp5HopfPolar r θ) - a / poleDist a (wp5HopfPolar r θ) -
                  (b - a) / r ^ 2) := by dsimp [g]; field_simp [hr_pos.ne']
          rw [hdiff_eq, abs_mul, abs_of_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hr_pos))
            hsin_pos)]
          calc 2 * r ^ 2 * Real.sin (2 * θ) *
                |b / poleDist b (wp5HopfPolar r θ) - a / poleDist a (wp5HopfPolar r θ) -
                  (b - a) / r ^ 2|
              ≤ 2 * r ^ 2 * 1 * (M ^ 2 / (r ^ 2 * (r ^ 2 - M))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (Real.sin_le_one _) (by positivity))
                  heul (abs_nonneg _) (by positivity)
            _ = 2 * M ^ 2 / (r ^ 2 - M) := by field_simp [hr_pos.ne', (sub_pos.mpr hr_sq).ne']
    have h_low := (tendsto_const_nhds (x := 2 * (b - a))).sub h_err_zero
    have h_high := (tendsto_const_nhds (x := 2 * (b - a))).add h_err_zero
    rw [sub_zero] at h_low; rw [add_zero] at h_high
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high
      (h_ev.mono fun r hr ↦ by linarith [(abs_sub_le_iff.mp hr).2])
      (h_ev.mono fun r hr ↦ by linarith [(abs_sub_le_iff.mp hr).1])
  have h_tot := h_theta_lim.const_mul (-(3 * Real.pi / 8))
  rw [show -(3 * Real.pi / 8) * (2 * (b - a)) = (3 * Real.pi / 4) * (a - b) by ring] at h_tot
  exact h_tot.congr' (Eventually.of_forall fun r ↦
    (wp5KomarSphereIntegral_eq_theta_integral (intervalGreen a b) r).symm)

/-- Asymptotically flat 5D multi-rod lapse potential
$U(\rho, z) = -\sum_{i \in I_h} G_{\{s_i < z < n_i\}}(\rho, z) +
\sum_{j \in I_s} G_{\{s'_j < z < n'_j\}}(\rho, z)$ of a superposition of horizon rods $I_h$ and
negative mass singularity rods $I_s$. -/
noncomputable def wp5SuperpositionLapsePot {ι₁ ι₂ : Type*} (I_h : Finset ι₁) (I_s : Finset ι₂)
    (s_h n_h : ι₁ → ℝ) (s_s n_s : ι₂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(∑ i ∈ I_h, intervalGreen (s_h i) (n_h i) p) +
    ∑ j ∈ I_s, intervalGreen (s_s j) (n_s j) p

theorem wp5SuperpositionLapsePot_def {ι₁ ι₂ : Type*} (I_h : Finset ι₁) (I_s : Finset ι₂)
    (s_h n_h : ι₁ → ℝ) (s_s n_s : ι₂ → ℝ) (p : ℝ × ℝ) :
    wp5SuperpositionLapsePot I_h I_s s_h n_h s_s n_s p =
      -(∑ i ∈ I_h, intervalGreen (s_h i) (n_h i) p) +
        ∑ j ∈ I_s, intervalGreen (s_s j) (n_s j) p := by rfl

private theorem tendsto_finset_sum_atTop {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ I, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun r ↦ ∑ i ∈ I, f i r) atTop (𝓝 (∑ i ∈ I, L i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i I)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem hasDerivAt_finset_sum_real {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {x : ℝ} (hf : ∀ i ∈ I, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun s ↦ ∑ i ∈ I, f i s) (∑ i ∈ I, f' i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert i I hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i I)).fun_add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Asymptotic evaluation of the genuine 5D Hopf Komar sphere integral for any finite superposition
of horizon rods $I_h$ and negative mass singularity rods $I_s$: as $r \to \infty$,
`wp5KomarSphereIntegral (wp5SuperpositionLapsePot I_h I_s s_h n_h s_s n_s) r` converges to
$\frac{3\pi}{4}\left(\sum_{i \in I_h} (n_i - s_i) - \sum_{j \in I_s} (n'_j - s'_j)\right)$. -/
theorem tendsto_wp5KomarSphereIntegral_superposition {ι₁ ι₂ : Type*}
    (I_h : Finset ι₁) (I_s : Finset ι₂) (s_h n_h : ι₁ → ℝ) (s_s n_s : ι₂ → ℝ) :
    Tendsto (wp5KomarSphereIntegral (wp5SuperpositionLapsePot I_h I_s s_h n_h s_s n_s)) atTop
      (𝓝 ((3 * Real.pi / 4) *
        ((∑ i ∈ I_h, (n_h i - s_h i)) - (∑ j ∈ I_s, (n_s j - s_s j))))) := by
  set B := (∑ i ∈ I_h, (|s_h i| + |n_h i|)) + (∑ j ∈ I_s, (|s_s j| + |n_s j|))
  have hB_nonneg : 0 ≤ B := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hint_single : ∀ a b r : ℝ, 0 < r → |a| + |b| < r ^ 2 →
      IntervalIntegrable
        (fun θ ↦ deriv (fun s ↦ intervalGreen a b (wp5HopfPolar s θ)) r * r ^ 3 * Real.sin (2 * θ))
        MeasureTheory.volume 0 (Real.pi / 2) := by
    intro a b r hr_pos hr_ab
    have hg_cont : Continuous (fun θ : ℝ ↦ 2 * r ^ 2 * Real.sin (2 * θ) *
        (b / poleDist b (wp5HopfPolar r θ) - a / poleDist a (wp5HopfPolar r θ))) := by
      have hwp : Continuous (wp5HopfPolar r) :=
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).prodMk
          (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      have hne : ∀ c : ℝ, |c| ≤ |a| + |b| → ∀ θ : ℝ, poleDist c (wp5HopfPolar r θ) ≠ 0 := by
        intro c hc θ
        have h := (abs_le.mp (abs_poleDist_sub_poleDist_zero_le c (wp5HopfPolar r θ))).1
        rw [poleDist_zero_wp5HopfPolar] at h
        exact (by linarith : 0 < poleDist c (wp5HopfPolar r θ)).ne'
      exact (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).mul
        ((continuous_const.div ((continuous_poleDist b).comp hwp)
          (hne b (le_add_of_nonneg_left (abs_nonneg a)))).sub
          (continuous_const.div ((continuous_poleDist a).comp hwp)
            (hne a (le_add_of_nonneg_right (abs_nonneg b)))))
    exact (hg_cont.intervalIntegrable 0 (Real.pi / 2)).congr fun θ hθ ↦ by
      exact (komar_integrand_intervalGreen_eq hr_pos (uIoc_subset_uIcc hθ)).symm
  have h_sum_lim : Tendsto
      (fun r ↦ -(∑ i ∈ I_h, wp5KomarSphereIntegral (intervalGreen (s_h i) (n_h i)) r) +
        ∑ j ∈ I_s, wp5KomarSphereIntegral (intervalGreen (s_s j) (n_s j)) r)
      atTop
      (𝓝 (-(∑ i ∈ I_h, (3 * Real.pi / 4) * (s_h i - n_h i)) +
        ∑ j ∈ I_s, (3 * Real.pi / 4) * (s_s j - n_s j))) :=
    (tendsto_finset_sum_atTop I_h fun i _ ↦
      tendsto_wp5KomarSphereIntegral_intervalGreen (s_h i) (n_h i)).neg.add
      (tendsto_finset_sum_atTop I_s fun j _ ↦
        tendsto_wp5KomarSphereIntegral_intervalGreen (s_s j) (n_s j))
  have h_alg : -(∑ i ∈ I_h, (3 * Real.pi / 4) * (s_h i - n_h i)) +
      ∑ j ∈ I_s, (3 * Real.pi / 4) * (s_s j - n_s j) =
      (3 * Real.pi / 4) *
        ((∑ i ∈ I_h, (n_h i - s_h i)) - (∑ j ∈ I_s, (n_s j - s_s j))) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ i ∈ I_h, (s_h i - n_h i) = -∑ i ∈ I_h, (n_h i - s_h i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ j ∈ I_s, (s_s j - n_s j) = -∑ j ∈ I_s, (n_s j - s_s j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]; ring
  rw [h_alg] at h_sum_lim
  refine h_sum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (B + 1)] with r hr
  have hr_pos : 0 < r := by linarith
  have hr_sq : B < r ^ 2 := by nlinarith
  have hh_bound : ∀ i ∈ I_h, |s_h i| + |n_h i| < r ^ 2 := fun i hi ↦
    lt_of_le_of_lt (le_trans (Finset.single_le_sum (f := fun k ↦ |s_h k| + |n_h k|)
        (fun k _ ↦ add_nonneg (abs_nonneg (s_h k)) (abs_nonneg (n_h k))) hi)
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
        add_nonneg (abs_nonneg (s_s k)) (abs_nonneg (n_s k))))) hr_sq
  have hs_bound : ∀ j ∈ I_s, |s_s j| + |n_s j| < r ^ 2 := fun j hj ↦
    lt_of_le_of_lt (le_trans (Finset.single_le_sum (f := fun k ↦ |s_s k| + |n_s k|)
        (fun k _ ↦ add_nonneg (abs_nonneg (s_s k)) (abs_nonneg (n_s k))) hj)
      (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦
        add_nonneg (abs_nonneg (s_h k)) (abs_nonneg (n_h k))))) hr_sq
  have h_ptwise : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      deriv (fun s ↦ wp5SuperpositionLapsePot I_h I_s s_h n_h s_s n_s (wp5HopfPolar s θ)) r *
          r ^ 3 * Real.sin (2 * θ) =
        -(∑ i ∈ I_h, deriv (fun s ↦ intervalGreen (s_h i) (n_h i) (wp5HopfPolar s θ)) r *
            r ^ 3 * Real.sin (2 * θ)) +
          ∑ j ∈ I_s, deriv (fun s ↦ intervalGreen (s_s j) (n_s j) (wp5HopfPolar s θ)) r *
            r ^ 3 * Real.sin (2 * θ) := by
    intro θ hθ
    rw [uIcc_of_le (half_pos Real.pi_pos).le] at hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ₀
    · simp
    · rcases eq_or_lt_of_le hθ.2 with rfl | hθ₁
      · simp [show 2 * (Real.pi / 2) = Real.pi by ring]
      · have hsin : 0 < Real.sin (2 * θ) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hp : 0 < (wp5HopfPolar r θ).1 := mul_pos (sq_pos_of_pos hr_pos) hsin
        have hd_h := hasDerivAt_finset_sum_real I_h (x := r) fun i _ ↦ by
          have hdf : DifferentiableAt ℝ (intervalGreen (s_h i) (n_h i)) (wp5HopfPolar r θ) :=
            ((contDiffOn_intervalGreen (s_h i) (n_h i) (n := 2)).contDiffAt
              (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt (by norm_num)
          exact (hasDerivAt_wp5HopfPolar_comp hdf).deriv ▸ hasDerivAt_wp5HopfPolar_comp hdf
        have hd_s := hasDerivAt_finset_sum_real I_s (x := r) fun j _ ↦ by
          have hdf : DifferentiableAt ℝ (intervalGreen (s_s j) (n_s j)) (wp5HopfPolar r θ) :=
            ((contDiffOn_intervalGreen (s_s j) (n_s j) (n := 2)).contDiffAt
              (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt (by norm_num)
          exact (hasDerivAt_wp5HopfPolar_comp hdf).deriv ▸ hasDerivAt_wp5HopfPolar_comp hdf
        have hd_tot := (hd_h.neg.fun_add hd_s).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦
            (wp5SuperpositionLapsePot_def I_h I_s s_h n_h s_s n_s (wp5HopfPolar s θ)))
        rw [hd_tot.deriv, add_mul, add_mul, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul,
          Finset.sum_mul, Finset.sum_mul]
  have h_int_h := IntervalIntegrable.sum I_h fun i hi ↦ hint_single _ _ r hr_pos (hh_bound i hi)
  have h_int_s := IntervalIntegrable.sum I_s fun j hj ↦ hint_single _ _ r hr_pos (hs_bound j hj)
  have h_int_h_fn : IntervalIntegrable
      (fun θ ↦ -∑ i ∈ I_h, deriv (fun s ↦ intervalGreen (s_h i) (n_h i) (wp5HopfPolar s θ)) r *
        r ^ 3 * Real.sin (2 * θ)) MeasureTheory.volume 0 (Real.pi / 2) := by
    convert h_int_h.neg using 1
    ext θ; simp [Finset.sum_apply]
  have h_int_s_fn : IntervalIntegrable
      (fun θ ↦ ∑ j ∈ I_s, deriv (fun s ↦ intervalGreen (s_s j) (n_s j) (wp5HopfPolar s θ)) r *
        r ^ 3 * Real.sin (2 * θ)) MeasureTheory.volume 0 (Real.pi / 2) := by
    convert h_int_s using 1
    ext θ; simp [Finset.sum_apply]
  have h_int_eq1 : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      deriv (fun s ↦ wp5SuperpositionLapsePot I_h I_s s_h n_h s_s n_s (wp5HopfPolar s θ)) r *
        r ^ 3 * Real.sin (2 * θ)) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        -(∑ i ∈ I_h, deriv (fun s ↦ intervalGreen (s_h i) (n_h i) (wp5HopfPolar s θ)) r *
          r ^ 3 * Real.sin (2 * θ))) +
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ j ∈ I_s, deriv (fun s ↦ intervalGreen (s_s j) (n_s j) (wp5HopfPolar s θ)) r *
          r ^ 3 * Real.sin (2 * θ) :=
    (intervalIntegral.integral_congr h_ptwise).trans
      (intervalIntegral.integral_add h_int_h_fn h_int_s_fn)
  rw [wp5KomarSphereIntegral_eq_theta_integral, h_int_eq1, intervalIntegral.integral_neg,
    intervalIntegral.integral_finsetSum fun i hi ↦ hint_single _ _ r hr_pos (hh_bound i hi),
    intervalIntegral.integral_finsetSum fun j hj ↦ hint_single _ _ r hr_pos (hs_bound j hj)]
  simp only [wp5KomarSphereIntegral_eq_theta_integral, ← Finset.mul_sum]; ring

/-- Algebraic equivalence between the rod-length ADM mass formula and the signed sum of constituent
masses $\frac{3\pi}{2}\left(\sum_{i \in I_h} m_i + \sum_{j \in I_s} m'_j\right)$ when
$n_i - s_i = 2 m_i$ and $n'_j - s'_j = -2 m'_j$. -/
theorem wp5SuperpositionMassFormula {ι₁ ι₂ : Type*} (I_h : Finset ι₁) (I_s : Finset ι₂)
    (n_h s_h m_h : ι₁ → ℝ) (n_s s_s m_s : ι₂ → ℝ)
    (hh : ∀ i ∈ I_h, n_h i - s_h i = 2 * m_h i)
    (hs : ∀ j ∈ I_s, n_s j - s_s j = -2 * m_s j) :
    (3 * Real.pi / 4) *
        ((∑ i ∈ I_h, (n_h i - s_h i)) - (∑ j ∈ I_s, (n_s j - s_s j))) =
      (3 * Real.pi / 2) * ((∑ i ∈ I_h, m_h i) + (∑ j ∈ I_s, m_s j)) := by
  rw [Finset.sum_congr rfl hh, Finset.sum_congr rfl hs, ← Finset.mul_sum, ← Finset.mul_sum]; ring

end KomarSphereIntegral5D

end Papers.arxiv_2105_13260
