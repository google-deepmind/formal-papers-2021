module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Ghosh, Barbara Niethammer, Juan J.
   L. Velazquez, "Revisiting Shikhmurzaev's approach to the contact line problem",
   arXiv:2112.12406 (v4), https://arxiv.org/abs/2112.12406. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2112_12406.ThinFilmScaling

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rescaled Thin-Film Boundary/Contact-Line Residuals and $\varepsilon \to 0^+$ Limits

This module continues `Papers.arxiv_2112_12406.ThinFilmScaling` under standard Lean axioms by
formalizing the fourth-order cosine Taylor estimate for small contact angles, the rescaled
free-surface, solid-substrate, and triple-junction residuals from Section 3.1.1 (`Revision_new.tex`,
lines 1168--1235) of Ghosh, Niethammer, and Velázquez (`arXiv:2112.12406v4`), their exact
$\varepsilon \to 0^+$ asymptotic equivalence with `IsReducedLubricationFlow` (equations
`(3.1)`--`(3.4)`), the end-to-end derivation into `IsSmallSlipThinFilmPDE` and
`IsSmallSlipContactBC`, and a non-vacuous curved parabolic droplet witness.

## Main declarations

* `Papers.arxiv_2112_12406.cos_sub_one_sub_sq_div_two_bounds`,
  `Papers.arxiv_2112_12406.abs_cos_sub_one_sub_sq_div_two_le`,
  `Papers.arxiv_2112_12406.tendsto_cos_mul_sub_one_div_sq`: fourth-order Taylor remainder
  bounds $0 \le \cos \theta - (1 - \theta^2 / 2) \le \theta^4 / 24$ and the small-angle Young-law
  limit $(\cos(\varepsilon s) - 1) / \varepsilon^2 \to -s^2 / 2$.
* `Papers.arxiv_2112_12406.rescaledFreeSurfaceMassResidual`,
  `Papers.arxiv_2112_12406.source_freeSurfaceMass_eq_rescaled`,
  `Papers.arxiv_2112_12406.rescaledNormalMassTransferResidual`,
  `Papers.arxiv_2112_12406.rescaledNormalStressResidual`,
  `Papers.arxiv_2112_12406.source_normalStress_eq_rescaled`,
  `Papers.arxiv_2112_12406.rescaledFreeMarangoniResidual`,
  `Papers.arxiv_2112_12406.rescaledFreeSlipVelResidual`,
  `Papers.arxiv_2112_12406.rescaledSolidShearResidual`,
  `Papers.arxiv_2112_12406.rescaledSolidTangentialVelResidual`,
  `Papers.arxiv_2112_12406.rescaledTripleJunctionMassResidual`,
  `Papers.arxiv_2112_12406.rescaledYoungResidual`,
  `Papers.arxiv_2112_12406.rescaledYoungResidual_eq`,
  `Papers.arxiv_2112_12406.rescaled_missing_condition_eq`: exact rescaled interfacial and
  contact-line residuals and algebraic equivalences with the unscaled expressions.
* `Papers.arxiv_2112_12406.IsRescaledBulkAsymptoticZero`,
  `Papers.arxiv_2112_12406.IsRescaledFreeSurfaceAsymptoticZero`,
  `Papers.arxiv_2112_12406.IsRescaledSolidSurfaceAsymptoticZero`,
  `Papers.arxiv_2112_12406.IsRescaledTripleJunctionAsymptoticZero`,
  `Papers.arxiv_2112_12406.IsRescaledLubricationAsymptoticZero`,
  `Papers.arxiv_2112_12406.isRescaledLubricationAsymptoticZero_iff_isReducedLubricationFlow`,
  `Papers.arxiv_2112_12406.rescaledLubrication_to_smallSlipThinFilm`: $\varepsilon \to 0^+$
  derivation and uniqueness of `(3.1)`--`(3.4)` chaining into
  `reducedLubrication_to_smallSlipThinFilm`.
* `Papers.arxiv_2112_12406.exists_consistent_thinFilm_parameter_family`,
  `Papers.arxiv_2112_12406.exists_nonvacuous_parabolic_droplet_asymptotic`: non-vacuous
  parameter scaling family and parabolic droplet witness.

## Source correspondence

* Section 3.1.1 (`Revision_new.tex`), lines 1168--1235, equations `(3.12)` and `(3.1)`--`(3.4)`:
  `cos_sub_one_sub_sq_div_two_bounds`,
  `rescaledFreeSurfaceMassResidual`, `rescaledNormalStressResidual`, `rescaledYoungResidual`,
  `rescaled_missing_condition_eq`,
  `isRescaledLubricationAsymptoticZero_iff_isReducedLubricationFlow`,
  `rescaledLubrication_to_smallSlipThinFilm`, `exists_nonvacuous_parabolic_droplet_asymptotic`.

## Formalization Notes

None in this module (see `Papers.arxiv_2112_12406.ThinFilmScaling` for the Section 3.1.1
Reynolds-number discrepancy).
-/

public section

namespace Papers.arxiv_2112_12406

open Filter

/-! ### 1. Rescaled Boundary & Contact-Line Residuals and Small-Angle Cosine Estimate -/

/-- Exact fourth-order Taylor remainder bounds:
$0 \le \cos \theta - (1 - \theta^2 / 2) \le \theta^4 / 24$ for all $\theta \in \mathbb{R}$. -/
theorem cos_sub_one_sub_sq_div_two_bounds (θ : ℝ) :
    0 ≤ Real.cos θ - (1 - θ ^ 2 / 2) ∧ Real.cos θ - (1 - θ ^ 2 / 2) ≤ θ ^ 4 / 24 := by
  refine ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)], ?_⟩
  suffices hnn : ∀ t : ℝ, 0 ≤ t → Real.cos t - (1 - t ^ 2 / 2) ≤ t ^ 4 / 24 by
    have habs := hnn |θ| (abs_nonneg θ)
    have h4 : |θ| ^ 4 = θ ^ 4 := by
      calc |θ| ^ 4 = (|θ| ^ 2) ^ 2 := by ring
        _ = (θ ^ 2) ^ 2 := by rw [sq_abs]
        _ = θ ^ 4 := by ring
    rwa [Real.cos_abs, sq_abs, h4] at habs
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · norm_num
  · let g : ℝ → ℝ := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s
    have hgd : ∀ s : ℝ, HasDerivAt g (Real.sin s - (s - s ^ 3 / 6)) s := by
      intro s
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2 / 2) (-s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2) using 1
        ring
      have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 4 / 24) (s ^ 3 / 6) s := by
        convert (hasDerivAt_pow 4 s).div_const 24 using 1; ring
      exact ((h1.add h2).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · dsimp only [g]; fun_prop
      · exact fun s _ ↦ (hgd s).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Ici] at hs; rw [(hgd s).deriv]
        linarith [Real.sin_ge_sub_cube hs.le]
    have hg0 : g 0 = 0 := by simp [g]
    have hgt : g 0 ≤ g t := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hpos.le hpos.le
    dsimp only [g] at hg0 hgt; linarith

/-- Symmetric absolute error bound $|\cos \theta - (1 - \theta^2 / 2)| \le \theta^4 / 24$. -/
theorem abs_cos_sub_one_sub_sq_div_two_le (θ : ℝ) :
    |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ θ ^ 4 / 24 := by
  have hb := cos_sub_one_sub_sq_div_two_bounds θ
  rw [abs_of_nonneg hb.1]; exact hb.2

/-- Limit $(\cos(\varepsilon s) - 1) / \varepsilon^2 \to -s^2 / 2$ as $\varepsilon \to 0^+$. -/
theorem tendsto_cos_mul_sub_one_div_sq (s : ℝ) :
    Tendsto (fun ε : ℝ ↦ (Real.cos (ε * s) - 1) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(s ^ 2 / 2))) := by
  have ht0 : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuousWithinAt_id.tendsto
  have hlo : Tendsto (fun _ : ℝ ↦ -(s ^ 2 / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(s ^ 2 / 2))) :=
    tendsto_const_nhds
  have hhi : Tendsto (fun ε : ℝ ↦ -(s ^ 2 / 2) + ε ^ 2 * (s ^ 4 / 24))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(s ^ 2 / 2))) := by
    simpa using hlo.add ((ht0.pow 2).mul tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    nlinarith [(cos_sub_one_sub_sq_div_two_bounds (ε * s)).1]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [div_le_iff₀ (sq_pos_of_pos hε)]
    nlinarith [(cos_sub_one_sub_sq_div_two_bounds (ε * s)).2]

/-- Rescaled interfacial mass conservation residual. -/
noncomputable def rescaledFreeSurfaceMassResidual (usBar ζBar : ℝ → ℝ → ℝ)
    (lam rhoScale : ℝ → ℝ) (ε xBar tBar : ℝ) : ℝ :=
  (lam ε * rhoScale ε) * dt1 ζBar xBar tBar +
    lam ε * deriv (fun x' ↦ usBar x' tBar * (1 + rhoScale ε * ζBar x' tBar)) xBar +
    ζBar xBar tBar
theorem rescaledFreeSurfaceMassResidual_def (usBar ζBar : ℝ → ℝ → ℝ) (lam rhoScale : ℝ → ℝ)
    (ε xBar tBar : ℝ) : rescaledFreeSurfaceMassResidual usBar ζBar lam rhoScale ε xBar tBar =
      (lam ε * rhoScale ε) * dt1 ζBar xBar tBar +
        lam ε * deriv (fun x' ↦ usBar x' tBar * (1 + rhoScale ε * ζBar x' tBar)) xBar +
        ζBar xBar tBar := by rfl
@[simp, grind =] theorem rescaledFreeSurfaceMassResidual_apply (usBar ζBar : ℝ → ℝ → ℝ)
    (lam rhoScale : ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledFreeSurfaceMassResidual usBar ζBar lam rhoScale ε xBar tBar =
      (lam ε * rhoScale ε) * dt1 ζBar xBar tBar +
        lam ε * deriv (fun x' ↦ usBar x' tBar * (1 + rhoScale ε * ζBar x' tBar)) xBar +
        ζBar xBar tBar := by rfl

/-- Exact algebraic equivalence between the unscaled surface density relaxation PDE (line 1172 of
`Revision_new.tex`) and `rescaledFreeSurfaceMassResidual`. -/
theorem source_freeSurfaceMass_eq_rescaled {ε σ1e L μ γ1 ρ1e τ1 lam1 : ℝ}
    (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0) (hγ1 : γ1 ≠ 0)
    (hρ1e : ρ1e ≠ 0) (hτ1 : τ1 ≠ 0) (hlam1 : thinFilmInvLam μ L ε ρ1e γ1 τ1 = 1 / lam1)
    (usBar ζBar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    let rhoScale1 := ε ^ 2 * σ1e / γ1
    ((ε ^ 3 * σ1e / (L * μ)) * rhoScale1 * dt1 ζBar xBar tBar +
      (1 / L) * (ε ^ 3 * σ1e / μ) *
        deriv (fun x' ↦ usBar x' tBar * (ρ1e + rhoScale1 * ζBar x' tBar)) xBar) -
      (-(1 / τ1) * rhoScale1 * ζBar xBar tBar) =
      (ε ^ 3 * σ1e / (L * μ)) * (ρ1e / lam1) *
        rescaledFreeSurfaceMassResidual usBar ζBar (fun _ ↦ lam1) (fun _ ↦ rhoScale1 / ρ1e)
          ε xBar tBar := by
  intro rhoScale1
  have hlam_ne : lam1 ≠ 0 := by
    intro h0; rw [h0, div_zero, thinFilmInvLam_def] at hlam1
    exact div_ne_zero (mul_ne_zero hL hμ)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hε hρ1e) hγ1) hτ1) hlam1
  rw [thinFilmInvLam_def] at hlam1
  have htau : τ1 = L * μ * lam1 / (ε * ρ1e * γ1) := by
    field_simp [hε, hρ1e, hγ1, hτ1, hlam_ne] at hlam1 ⊢; linarith
  have hfac : (fun x' ↦ usBar x' tBar * (ρ1e + rhoScale1 * ζBar x' tBar)) =
      fun x' ↦ ρ1e * (usBar x' tBar * (1 + (rhoScale1 / ρ1e) * ζBar x' tBar)) := by
    ext x'; field_simp [hρ1e]
  rw [hfac, deriv_const_mul_field, rescaledFreeSurfaceMassResidual_def, htau]
  dsimp only [rhoScale1]; field_simp [hε, hσ1e, hL, hμ, hγ1, hρ1e, hlam_ne]; ring

/-- Rescaled free-surface normal mass-transfer residual (equation `(3.12)`). -/
noncomputable def rescaledNormalMassTransferResidual (hBar : ℝ → ℝ → ℝ)
    (uBar vBar : ℝ → ℝ → ℝ → ℝ) (us1Bar vs1Bar ζ1Bar : ℝ → ℝ → ℝ)
    (bulkRatio : ℝ → ℝ) (ε xBar tBar : ℝ) : ℝ :=
  (uBar xBar (hBar xBar tBar) tBar - us1Bar xBar tBar) * dx1 hBar xBar tBar -
    (vBar xBar (hBar xBar tBar) tBar - vs1Bar xBar tBar) - bulkRatio ε * ζ1Bar xBar tBar
theorem rescaledNormalMassTransferResidual_def (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (us1Bar vs1Bar ζ1Bar : ℝ → ℝ → ℝ) (bulkRatio : ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledNormalMassTransferResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar bulkRatio ε xBar tBar =
      (uBar xBar (hBar xBar tBar) tBar - us1Bar xBar tBar) * dx1 hBar xBar tBar -
        (vBar xBar (hBar xBar tBar) tBar - vs1Bar xBar tBar) -
        bulkRatio ε * ζ1Bar xBar tBar := by rfl
@[simp, grind =] theorem rescaledNormalMassTransferResidual_apply (hBar : ℝ → ℝ → ℝ)
    (uBar vBar : ℝ → ℝ → ℝ → ℝ) (us1Bar vs1Bar ζ1Bar : ℝ → ℝ → ℝ)
    (bulkRatio : ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledNormalMassTransferResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar bulkRatio ε xBar tBar =
      (uBar xBar (hBar xBar tBar) tBar - us1Bar xBar tBar) * dx1 hBar xBar tBar -
        (vBar xBar (hBar xBar tBar) tBar - vs1Bar xBar tBar) -
        bulkRatio ε * ζ1Bar xBar tBar := by rfl

/-- Rescaled free-surface normal stress residual (Laplace capillary balance divided by
$\varepsilon \sigma_{1e} / L$, giving `(L / (ε * σ1e ε)) * pG ε`). -/
noncomputable def rescaledNormalStressResidual (hBar : ℝ → ℝ → ℝ)
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (ζ1Bar : ℝ → ℝ → ℝ)
    (pG σ1e : ℝ → ℝ) (L ε xBar tBar : ℝ) : ℝ :=
  (L / (ε * σ1e ε)) * pG ε - pBar xBar (hBar xBar tBar) tBar +
    (2 * ε ^ 2 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
      (-by1 uBar xBar (hBar xBar tBar) tBar * dx1 hBar xBar tBar +
        by1 vBar xBar (hBar xBar tBar) tBar +
        normalStrainRemainder hBar uBar vBar ε xBar (hBar xBar tBar) tBar) +
    (ε ^ 2 * ζ1Bar xBar tBar - 1) *
      (dx2 hBar xBar tBar / (Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) ^ 3)
theorem rescaledNormalStressResidual_def (hBar : ℝ → ℝ → ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
    (ζ1Bar : ℝ → ℝ → ℝ) (pG σ1e : ℝ → ℝ) (L ε xBar tBar : ℝ) :
    rescaledNormalStressResidual hBar uBar vBar pBar ζ1Bar pG σ1e L ε xBar tBar =
      (L / (ε * σ1e ε)) * pG ε - pBar xBar (hBar xBar tBar) tBar +
        (2 * ε ^ 2 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
          (-by1 uBar xBar (hBar xBar tBar) tBar * dx1 hBar xBar tBar +
            by1 vBar xBar (hBar xBar tBar) tBar +
            normalStrainRemainder hBar uBar vBar ε xBar (hBar xBar tBar) tBar) +
        (ε ^ 2 * ζ1Bar xBar tBar - 1) *
          (dx2 hBar xBar tBar / (Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) ^ 3) := by rfl
@[simp, grind =] theorem rescaledNormalStressResidual_apply (hBar : ℝ → ℝ → ℝ)
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (ζ1Bar : ℝ → ℝ → ℝ)
    (pG σ1e : ℝ → ℝ) (L ε xBar tBar : ℝ) :
    rescaledNormalStressResidual hBar uBar vBar pBar ζ1Bar pG σ1e L ε xBar tBar =
      (L / (ε * σ1e ε)) * pG ε - pBar xBar (hBar xBar tBar) tBar +
        (2 * ε ^ 2 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
          (-by1 uBar xBar (hBar xBar tBar) tBar * dx1 hBar xBar tBar +
            by1 vBar xBar (hBar xBar tBar) tBar +
            normalStrainRemainder hBar uBar vBar ε xBar (hBar xBar tBar) tBar) +
        (ε ^ 2 * ζ1Bar xBar tBar - 1) *
          (dx2 hBar xBar tBar / (Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) ^ 3) := by rfl

/-- Exact equivalence between the unscaled normal stress balance (line 1191 of `Revision_new.tex`)
and `rescaledNormalStressResidual`. -/
theorem source_normalStress_eq_rescaled {ε L : ℝ} (hε : ε ≠ 0) (hL : L ≠ 0)
    (pG σ1e : ℝ → ℝ) (hσ1e : σ1e ε ≠ 0) (hBar : ℝ → ℝ → ℝ)
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (ζ1Bar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    (L / (ε * σ1e ε)) *
      (pG ε - (ε * σ1e ε / L) * pBar xBar (hBar xBar tBar) tBar +
        2 * (ε ^ 3 * σ1e ε / L) * (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
          (-by1 uBar xBar (hBar xBar tBar) tBar * dx1 hBar xBar tBar +
            by1 vBar xBar (hBar xBar tBar) tBar +
            normalStrainRemainder hBar uBar vBar ε xBar (hBar xBar tBar) tBar) +
        rescaledSurfacePressure1 (σ1e ε) ε (ζ1Bar xBar tBar) *
          (ε * dx2 hBar xBar tBar /
            (L * (Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) ^ 3))) =
      rescaledNormalStressResidual hBar uBar vBar pBar ζ1Bar pG σ1e L ε xBar tBar := by
  rw [rescaledNormalStressResidual_def, rescaledSurfacePressure1_def]
  field_simp [hε, hL, hσ1e]

/-- Rescaled free-surface Marangoni tangential stress residual. -/
noncomputable def rescaledFreeMarangoniResidual (hBar : ℝ → ℝ → ℝ)
    (uBar vBar : ℝ → ℝ → ℝ → ℝ) (ζ1Bar : ℝ → ℝ → ℝ) (ε xBar tBar : ℝ) : ℝ :=
  (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
    (-by1 uBar xBar (hBar xBar tBar) tBar +
      ε * tangentialStrainRemainder hBar uBar vBar ε xBar (hBar xBar tBar) tBar) -
    (1 / Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) * dx1 ζ1Bar xBar tBar
theorem rescaledFreeMarangoniResidual_def (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (ζ1Bar : ℝ → ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledFreeMarangoniResidual hBar uBar vBar ζ1Bar ε xBar tBar =
      (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
        (-by1 uBar xBar (hBar xBar tBar) tBar +
          ε * tangentialStrainRemainder hBar uBar vBar ε xBar (hBar xBar tBar) tBar) -
        (1 / Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) * dx1 ζ1Bar xBar tBar := by rfl
@[simp, grind =] theorem rescaledFreeMarangoniResidual_apply (hBar : ℝ → ℝ → ℝ)
    (uBar vBar : ℝ → ℝ → ℝ → ℝ) (ζ1Bar : ℝ → ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledFreeMarangoniResidual hBar uBar vBar ζ1Bar ε xBar tBar =
      (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
        (-by1 uBar xBar (hBar xBar tBar) tBar +
          ε * tangentialStrainRemainder hBar uBar vBar ε xBar (hBar xBar tBar) tBar) -
        (1 / Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) * dx1 ζ1Bar xBar tBar := by rfl

/-- Rescaled free-surface tangential velocity slip residual. -/
noncomputable def rescaledFreeSlipVelResidual (hBar : ℝ → ℝ → ℝ)
    (uBar vBar : ℝ → ℝ → ℝ → ℝ) (us1Bar vs1Bar ζ1Bar : ℝ → ℝ → ℝ)
    (d1 : ℝ → ℝ) (ε xBar tBar : ℝ) : ℝ :=
  (us1Bar xBar tBar - uBar xBar (hBar xBar tBar) tBar) +
    ε ^ 2 * dx1 hBar xBar tBar * (vs1Bar xBar tBar - vBar xBar (hBar xBar tBar) tBar) +
    d1 ε * dx1 ζ1Bar xBar tBar
theorem rescaledFreeSlipVelResidual_def (hBar : ℝ → ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (us1Bar vs1Bar ζ1Bar : ℝ → ℝ → ℝ) (d1 : ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledFreeSlipVelResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar d1 ε xBar tBar =
      (us1Bar xBar tBar - uBar xBar (hBar xBar tBar) tBar) +
        ε ^ 2 * dx1 hBar xBar tBar * (vs1Bar xBar tBar - vBar xBar (hBar xBar tBar) tBar) +
        d1 ε * dx1 ζ1Bar xBar tBar := by rfl
@[simp, grind =] theorem rescaledFreeSlipVelResidual_apply (hBar : ℝ → ℝ → ℝ)
    (uBar vBar : ℝ → ℝ → ℝ → ℝ) (us1Bar vs1Bar ζ1Bar : ℝ → ℝ → ℝ)
    (d1 : ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledFreeSlipVelResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar d1 ε xBar tBar =
      (us1Bar xBar tBar - uBar xBar (hBar xBar tBar) tBar) +
        ε ^ 2 * dx1 hBar xBar tBar * (vs1Bar xBar tBar - vBar xBar (hBar xBar tBar) tBar) +
        d1 ε * dx1 ζ1Bar xBar tBar := by rfl

/-- Rescaled solid-surface generalized Navier--Marangoni shear residual on $\bar y = 0$. -/
noncomputable def rescaledSolidShearResidual (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (ζ2Bar : ℝ → ℝ → ℝ) (a β : ℝ → ℝ) (ε xBar tBar : ℝ) : ℝ :=
  by1 uBar xBar 0 tBar + ε ^ 2 * bx1 vBar xBar 0 tBar -
    (1 / 2) * a ε * dx1 ζ2Bar xBar tBar - β ε * uBar xBar 0 tBar
theorem rescaledSolidShearResidual_def (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (ζ2Bar : ℝ → ℝ → ℝ) (a β : ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledSolidShearResidual uBar vBar ζ2Bar a β ε xBar tBar =
      by1 uBar xBar 0 tBar + ε ^ 2 * bx1 vBar xBar 0 tBar -
        (1 / 2) * a ε * dx1 ζ2Bar xBar tBar - β ε * uBar xBar 0 tBar := by rfl
@[simp, grind =] theorem rescaledSolidShearResidual_apply (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (ζ2Bar : ℝ → ℝ → ℝ) (a β : ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledSolidShearResidual uBar vBar ζ2Bar a β ε xBar tBar =
      by1 uBar xBar 0 tBar + ε ^ 2 * bx1 vBar xBar 0 tBar -
        (1 / 2) * a ε * dx1 ζ2Bar xBar tBar - β ε * uBar xBar 0 tBar := by rfl

/-- Rescaled solid-surface tangential velocity residual on $\bar y = 0$. -/
noncomputable def rescaledSolidTangentialVelResidual (uBar : ℝ → ℝ → ℝ → ℝ)
    (us2Bar ζ2Bar : ℝ → ℝ → ℝ) (d2 : ℝ → ℝ) (ε xBar tBar : ℝ) : ℝ :=
  us2Bar xBar tBar - ((1 / 2) * uBar xBar 0 tBar - d2 ε * dx1 ζ2Bar xBar tBar)
theorem rescaledSolidTangentialVelResidual_def (uBar : ℝ → ℝ → ℝ → ℝ)
    (us2Bar ζ2Bar : ℝ → ℝ → ℝ) (d2 : ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledSolidTangentialVelResidual uBar us2Bar ζ2Bar d2 ε xBar tBar =
      us2Bar xBar tBar - ((1 / 2) * uBar xBar 0 tBar - d2 ε * dx1 ζ2Bar xBar tBar) := by rfl
@[simp, grind =] theorem rescaledSolidTangentialVelResidual_apply (uBar : ℝ → ℝ → ℝ → ℝ)
    (us2Bar ζ2Bar : ℝ → ℝ → ℝ) (d2 : ℝ → ℝ) (ε xBar tBar : ℝ) :
    rescaledSolidTangentialVelResidual uBar us2Bar ζ2Bar d2 ε xBar tBar =
      us2Bar xBar tBar - ((1 / 2) * uBar xBar 0 tBar - d2 ε * dx1 ζ2Bar xBar tBar) := by rfl

/-- Rescaled triple-junction interfacial mass-conservation residual. -/
noncomputable def rescaledTripleJunctionMassResidual (us1Bar us2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ)
    (ΛBar : ℝ → ℝ) (ρ1e ρ2e rhoScale : ℝ → ℝ) (ε tBar : ℝ) : ℝ :=
  (ρ1e ε + rhoScale ε * ζ1Bar (ΛBar tBar) tBar) * (us1Bar (ΛBar tBar) tBar - deriv ΛBar tBar) +
    (ρ2e ε + rhoScale ε * ζ2Bar (ΛBar tBar) tBar) * (us2Bar (ΛBar tBar) tBar - deriv ΛBar tBar)
theorem rescaledTripleJunctionMassResidual_def (us1Bar us2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ)
    (ΛBar : ℝ → ℝ) (ρ1e ρ2e rhoScale : ℝ → ℝ) (ε tBar : ℝ) :
    rescaledTripleJunctionMassResidual us1Bar us2Bar ζ1Bar ζ2Bar ΛBar ρ1e ρ2e rhoScale ε tBar =
      (ρ1e ε + rhoScale ε * ζ1Bar (ΛBar tBar) tBar) *
          (us1Bar (ΛBar tBar) tBar - deriv ΛBar tBar) +
        (ρ2e ε + rhoScale ε * ζ2Bar (ΛBar tBar) tBar) *
          (us2Bar (ΛBar tBar) tBar - deriv ΛBar tBar) := by rfl
@[simp, grind =] theorem rescaledTripleJunctionMassResidual_apply
    (us1Bar us2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ) (ΛBar : ℝ → ℝ) (ρ1e ρ2e rhoScale : ℝ → ℝ)
    (ε tBar : ℝ) :
    rescaledTripleJunctionMassResidual us1Bar us2Bar ζ1Bar ζ2Bar ΛBar ρ1e ρ2e rhoScale ε tBar =
      (ρ1e ε + rhoScale ε * ζ1Bar (ΛBar tBar) tBar) *
          (us1Bar (ΛBar tBar) tBar - deriv ΛBar tBar) +
        (ρ2e ε + rhoScale ε * ζ2Bar (ΛBar tBar) tBar) *
          (us2Bar (ΛBar tBar) tBar - deriv ΛBar tBar) := by rfl

/-- Rescaled exact dynamic Young equation residual using `Real.cos (ε * ∂_x h)` divided by
$\varepsilon^2 \sigma_{1e}$. -/
noncomputable def rescaledYoungResidual (hBar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ) (ΛBar : ℝ → ℝ)
    (σ1e σ2e σ3e a σ3bar : ℝ → ℝ) (ε tBar : ℝ) : ℝ :=
  (rescaledSurfacePressure1 (σ1e ε) ε (ζ1Bar (ΛBar tBar) tBar) *
      Real.cos (ε * dx1 hBar (ΛBar tBar) tBar) -
    (rescaledGasSolidPressure (σ3e ε) ε (σ3bar ε) -
      (ε ^ 2 * σ1e ε * a ε * ζ2Bar (ΛBar tBar) tBar - σ2e ε))) / (ε ^ 2 * σ1e ε)
theorem rescaledYoungResidual_def (hBar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ) (ΛBar : ℝ → ℝ)
    (σ1e σ2e σ3e a σ3bar : ℝ → ℝ) (ε tBar : ℝ) :
    rescaledYoungResidual hBar ζ1Bar ζ2Bar ΛBar σ1e σ2e σ3e a σ3bar ε tBar =
      (rescaledSurfacePressure1 (σ1e ε) ε (ζ1Bar (ΛBar tBar) tBar) *
          Real.cos (ε * dx1 hBar (ΛBar tBar) tBar) -
        (rescaledGasSolidPressure (σ3e ε) ε (σ3bar ε) -
          (ε ^ 2 * σ1e ε * a ε * ζ2Bar (ΛBar tBar) tBar - σ2e ε))) / (ε ^ 2 * σ1e ε) := by rfl
@[simp, grind =] theorem rescaledYoungResidual_apply (hBar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ)
    (ΛBar : ℝ → ℝ) (σ1e σ2e σ3e a σ3bar : ℝ → ℝ) (ε tBar : ℝ) :
    rescaledYoungResidual hBar ζ1Bar ζ2Bar ΛBar σ1e σ2e σ3e a σ3bar ε tBar =
      (rescaledSurfacePressure1 (σ1e ε) ε (ζ1Bar (ΛBar tBar) tBar) *
          Real.cos (ε * dx1 hBar (ΛBar tBar) tBar) -
        (rescaledGasSolidPressure (σ3e ε) ε (σ3bar ε) -
          (ε ^ 2 * σ1e ε * a ε * ζ2Bar (ΛBar tBar) tBar - σ2e ε))) / (ε ^ 2 * σ1e ε) := by rfl

/-- Exact algebraic decomposition of `rescaledYoungResidual` using equilibrium surface-tension
balance $\sigma_{1e} + \sigma_{2e} + \sigma_{3e} = 0$ and `thinFilmB`. -/
theorem rescaledYoungResidual_eq {hBar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ} {ΛBar : ℝ → ℝ}
    {σ1e σ2e σ3e a σ3bar : ℝ → ℝ} {ε tBar : ℝ} (hε : ε ≠ 0) (hσ1e : σ1e ε ≠ 0)
    (hbal : IsEquilibriumSurfaceTensionBalance (σ1e ε) (σ2e ε) (σ3e ε)) :
    rescaledYoungResidual hBar ζ1Bar ζ2Bar ΛBar σ1e σ2e σ3e a σ3bar ε tBar =
      ζ1Bar (ΛBar tBar) tBar * Real.cos (ε * dx1 hBar (ΛBar tBar) tBar) +
        a ε * ζ2Bar (ΛBar tBar) tBar -
        ((Real.cos (ε * dx1 hBar (ΛBar tBar) tBar) - 1) / ε ^ 2) -
        thinFilmB (σ1e ε) (σ3e ε) (σ3bar ε) := by
  rw [IsEquilibriumSurfaceTensionBalance_def] at hbal
  rw [rescaledYoungResidual_def, rescaledSurfacePressure1_def, rescaledGasSolidPressure_def,
    thinFilmB_def]
  have hnum : σ1e ε * (ε ^ 2 * ζ1Bar (ΛBar tBar) tBar - 1) *
        Real.cos (ε * dx1 hBar (ΛBar tBar) tBar) -
      (σ3e ε * (1 - ε ^ 2 * σ3bar ε) -
        (ε ^ 2 * σ1e ε * a ε * ζ2Bar (ΛBar tBar) tBar - σ2e ε)) =
      (ε ^ 2 * σ1e ε) * (ζ1Bar (ΛBar tBar) tBar * Real.cos (ε * dx1 hBar (ΛBar tBar) tBar) +
        a ε * ζ2Bar (ΛBar tBar) tBar - (-(σ3e ε / σ1e ε) * σ3bar ε)) -
      σ1e ε * (Real.cos (ε * dx1 hBar (ΛBar tBar) tBar) - 1) - (σ1e ε + σ2e ε + σ3e ε) := by
    field_simp [hσ1e]; ring
  rw [hnum, hbal, sub_zero]; field_simp [hε, hσ1e]; ring

/-- Scaled missing condition residual:
$(\gamma_1 / (\varepsilon^2 \sigma_{1e})) (m (\varrho^s_1 - \varrho^s_{1e}) -
(\varrho^s_2 - \varrho^s_{2e})) = m \zeta_1 - \zeta_2$. -/
theorem rescaled_missing_condition_eq {γ1 σ1e ε m ρ1e ρ2e ρ1 ρ2 ζ1 ζ2 : ℝ}
    (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0) (hγ1 : γ1 ≠ 0)
    (hρ1 : ρ1 - ρ1e = (ε ^ 2 * σ1e / γ1) * ζ1) (hρ2 : ρ2 - ρ2e = (ε ^ 2 * σ1e / γ1) * ζ2) :
    (γ1 / (ε ^ 2 * σ1e)) * (m * (ρ1 - ρ1e) - (ρ2 - ρ2e)) = m * ζ1 - ζ2 := by
  rw [hρ1, hρ2]; field_simp [hε, hσ1e, hγ1]

/-! ### 2. Asymptotic $\varepsilon \to 0^+$ Characterization of `(3.1)`--`(3.4)` -/

/-- Rescaled bulk equations converging to $0$ as $\varepsilon \to 0^+$. -/
def IsRescaledBulkAsymptoticZero (ρL σ1e : ℝ → ℝ) (L μ : ℝ)
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) : Prop :=
  (bx1 uBar xBar yBar tBar + by1 vBar xBar yBar tBar = 0) ∧
    Tendsto (fun ε ↦ rescaledNavierStokesXResidual
      (thinFilmReynoldsDerived (ρL ε) ε (σ1e ε) L μ) ε uBar vBar pBar xBar yBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ rescaledNavierStokesYResidual
      (thinFilmReynoldsDerived (ρL ε) ε (σ1e ε) L μ) ε uBar vBar pBar xBar yBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
theorem IsRescaledBulkAsymptoticZero_def (ρL σ1e : ℝ → ℝ) (L μ : ℝ)
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    IsRescaledBulkAsymptoticZero ρL σ1e L μ uBar vBar pBar xBar yBar tBar =
      ((bx1 uBar xBar yBar tBar + by1 vBar xBar yBar tBar = 0) ∧
        Tendsto (fun ε ↦ rescaledNavierStokesXResidual
          (thinFilmReynoldsDerived (ρL ε) ε (σ1e ε) L μ) ε uBar vBar pBar xBar yBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledNavierStokesYResidual
          (thinFilmReynoldsDerived (ρL ε) ε (σ1e ε) L μ) ε uBar vBar pBar xBar yBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by rfl
@[simp, grind =] theorem IsRescaledBulkAsymptoticZero_iff (ρL σ1e : ℝ → ℝ) (L μ : ℝ)
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    IsRescaledBulkAsymptoticZero ρL σ1e L μ uBar vBar pBar xBar yBar tBar ↔
      (bx1 uBar xBar yBar tBar + by1 vBar xBar yBar tBar = 0) ∧
        Tendsto (fun ε ↦ rescaledNavierStokesXResidual
          (thinFilmReynoldsDerived (ρL ε) ε (σ1e ε) L μ) ε uBar vBar pBar xBar yBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledNavierStokesYResidual
          (thinFilmReynoldsDerived (ρL ε) ε (σ1e ε) L μ) ε uBar vBar pBar xBar yBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

/-- Exact $\varepsilon \to 0^+$ characterization of `IsReducedBulkLubrication`. -/
theorem isRescaledBulkAsymptoticZero_iff {ρL σ1e : ℝ → ℝ} {L μ : ℝ}
    (hRe : Tendsto (fun ε ↦ ε ^ 2 * thinFilmReynoldsDerived (ρL ε) ε (σ1e ε) L μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (xBar yBar tBar : ℝ) :
    IsRescaledBulkAsymptoticZero ρL σ1e L μ uBar vBar pBar xBar yBar tBar ↔
      IsReducedBulkLubrication uBar vBar pBar xBar yBar tBar := by
  have hlim := tendsto_rescaledNavierStokes_bulk hRe uBar vBar pBar xBar yBar tBar
  rw [IsRescaledBulkAsymptoticZero_def, IsReducedBulkLubrication_def]
  constructor
  · rintro ⟨hdiv, hx, hy⟩
    exact ⟨hdiv, sub_eq_zero.mp (tendsto_nhds_unique hlim.1 hx), tendsto_nhds_unique hlim.2 hy⟩
  · rintro ⟨hdiv, hxy, hp⟩
    refine ⟨hdiv, ?_, ?_⟩
    · have hx0 : by2 uBar xBar yBar tBar - bx1 pBar xBar yBar tBar = 0 := sub_eq_zero.mpr hxy
      rw [hx0] at hlim; exact hlim.1
    · rw [hp] at hlim; exact hlim.2

/-- Rescaled free-surface equations converging to $0$ as $\varepsilon \to 0^+$. -/
def IsRescaledFreeSurfaceAsymptoticZero (lam1 rhoScale1 bulkRatio1 pG σ1e d1 : ℝ → ℝ) (L : ℝ)
    (hBar : ℝ → ℝ → ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
    (us1Bar vs1Bar ζ1Bar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) : Prop :=
  (dt1 hBar xBar tBar + us1Bar xBar tBar * dx1 hBar xBar tBar = vs1Bar xBar tBar) ∧
    Tendsto (fun ε ↦ rescaledFreeSurfaceMassResidual us1Bar ζ1Bar lam1 rhoScale1 ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ rescaledNormalMassTransferResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar
      bulkRatio1 ε xBar tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ rescaledNormalStressResidual hBar uBar vBar pBar ζ1Bar pG σ1e L ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ rescaledFreeMarangoniResidual hBar uBar vBar ζ1Bar ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ rescaledFreeSlipVelResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar d1 ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
theorem IsRescaledFreeSurfaceAsymptoticZero_def (lam1 rhoScale1 bulkRatio1 pG σ1e d1 : ℝ → ℝ)
    (L : ℝ) (hBar : ℝ → ℝ → ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
    (us1Bar vs1Bar ζ1Bar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    IsRescaledFreeSurfaceAsymptoticZero lam1 rhoScale1 bulkRatio1 pG σ1e d1 L
        hBar uBar vBar pBar us1Bar vs1Bar ζ1Bar xBar tBar =
      ((dt1 hBar xBar tBar + us1Bar xBar tBar * dx1 hBar xBar tBar = vs1Bar xBar tBar) ∧
        Tendsto (fun ε ↦ rescaledFreeSurfaceMassResidual us1Bar ζ1Bar lam1 rhoScale1 ε xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledNormalMassTransferResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar
          bulkRatio1 ε xBar tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledNormalStressResidual hBar uBar vBar pBar ζ1Bar pG σ1e L
          ε xBar tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledFreeMarangoniResidual hBar uBar vBar ζ1Bar ε xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledFreeSlipVelResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar d1
          ε xBar tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by rfl
@[simp, grind =] theorem IsRescaledFreeSurfaceAsymptoticZero_iff
    (lam1 rhoScale1 bulkRatio1 pG σ1e d1 : ℝ → ℝ) (L : ℝ) (hBar : ℝ → ℝ → ℝ)
    (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ) (us1Bar vs1Bar ζ1Bar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    IsRescaledFreeSurfaceAsymptoticZero lam1 rhoScale1 bulkRatio1 pG σ1e d1 L
        hBar uBar vBar pBar us1Bar vs1Bar ζ1Bar xBar tBar ↔
      (dt1 hBar xBar tBar + us1Bar xBar tBar * dx1 hBar xBar tBar = vs1Bar xBar tBar) ∧
        Tendsto (fun ε ↦ rescaledFreeSurfaceMassResidual us1Bar ζ1Bar lam1 rhoScale1 ε xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledNormalMassTransferResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar
          bulkRatio1 ε xBar tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledNormalStressResidual hBar uBar vBar pBar ζ1Bar pG σ1e L
          ε xBar tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledFreeMarangoniResidual hBar uBar vBar ζ1Bar ε xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledFreeSlipVelResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar d1
          ε xBar tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

private lemma tendsto_surfaceMassResidual {lam rhoScale : ℝ → ℝ} {lam₀ : ℝ}
    {usBar ζBar : ℝ → ℝ → ℝ} {xBar tBar : ℝ}
    (hlam : Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds lam₀))
    (hrho : Tendsto rhoScale (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hus_diff : DifferentiableAt ℝ (fun x' ↦ usBar x' tBar) xBar)
    (hζ_diff : DifferentiableAt ℝ (fun x' ↦ ζBar x' tBar) xBar) :
    Tendsto (fun ε ↦ rescaledFreeSurfaceMassResidual usBar ζBar lam rhoScale ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam₀ * dx1 usBar xBar tBar + ζBar xBar tBar)) := by
  have heq : (fun ε ↦ rescaledFreeSurfaceMassResidual usBar ζBar lam rhoScale ε xBar tBar) =
      fun ε ↦ (lam ε * rhoScale ε) * dt1 ζBar xBar tBar +
        lam ε * (dx1 usBar xBar tBar + rhoScale ε *
          deriv (fun x' ↦ usBar x' tBar * ζBar x' tBar) xBar) + ζBar xBar tBar := by
    ext ε; rw [rescaledFreeSurfaceMassResidual_def]
    have hfun : (fun x' ↦ usBar x' tBar * (1 + rhoScale ε * ζBar x' tBar)) =
        (fun x' ↦ usBar x' tBar) + fun x' ↦ rhoScale ε * (usBar x' tBar * ζBar x' tBar) := by
      ext x'; simp only [Pi.add_apply]; ring
    have hp : DifferentiableAt ℝ (fun x' ↦ usBar x' tBar * ζBar x' tBar) xBar :=
      hus_diff.mul hζ_diff
    rw [hfun]
    erw [deriv_add hus_diff (hp.const_mul (rhoScale ε)), deriv_const_mul _ hp, dx1_def]
  rw [heq]
  have h1 : Tendsto (fun ε ↦ (lam ε * rhoScale ε) * dt1 ζBar xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa using (hlam.mul hrho).mul tendsto_const_nhds
  have h2 : Tendsto (fun ε ↦ lam ε * (dx1 usBar xBar tBar + rhoScale ε *
      deriv (fun x' ↦ usBar x' tBar * ζBar x' tBar) xBar))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam₀ * dx1 usBar xBar tBar)) := by
    simpa using hlam.mul (tendsto_const_nhds.add (hrho.mul tendsto_const_nhds))
  simpa using (h1.add h2).add tendsto_const_nhds

/-- Exact $\varepsilon \to 0^+$ characterization of `IsReducedFreeSurfaceBC`. -/
theorem isRescaledFreeSurfaceAsymptoticZero_iff
    {lam1 rhoScale1 bulkRatio1 pG σ1e d1 : ℝ → ℝ} {L lam1₀ d1₀ : ℝ}
    {hBar : ℝ → ℝ → ℝ} {uBar vBar pBar : ℝ → ℝ → ℝ → ℝ}
    {us1Bar vs1Bar ζ1Bar : ℝ → ℝ → ℝ} {xBar tBar : ℝ} (hlam1_ne : lam1₀ ≠ 0)
    (hlam1 : Tendsto lam1 (nhdsWithin 0 (Set.Ioi 0)) (nhds lam1₀))
    (hrho1 : Tendsto rhoScale1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hbulk1 : Tendsto bulkRatio1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hpG : Tendsto (fun ε ↦ (L / (ε * σ1e ε)) * pG ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hd1 : Tendsto d1 (nhdsWithin 0 (Set.Ioi 0)) (nhds d1₀))
    (hus1_diff : DifferentiableAt ℝ (fun x' ↦ us1Bar x' tBar) xBar)
    (hζ1_diff : DifferentiableAt ℝ (fun x' ↦ ζ1Bar x' tBar) xBar) :
    IsRescaledFreeSurfaceAsymptoticZero lam1 rhoScale1 bulkRatio1 pG σ1e d1 L
        hBar uBar vBar pBar us1Bar vs1Bar ζ1Bar xBar tBar ↔
      IsReducedFreeSurfaceBC hBar uBar vBar pBar us1Bar vs1Bar ζ1Bar lam1₀ d1₀ xBar tBar := by
  have ht0 : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuousWithinAt_id.tendsto
  have hmass := tendsto_surfaceMassResidual hlam1 hrho1 hus1_diff hζ1_diff
  have htrans : Tendsto (fun ε ↦ rescaledNormalMassTransferResidual hBar uBar vBar us1Bar vs1Bar
      ζ1Bar bulkRatio1 ε xBar tBar) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((uBar xBar (hBar xBar tBar) tBar - us1Bar xBar tBar) * dx1 hBar xBar tBar -
        (vBar xBar (hBar xBar tBar) tBar - vs1Bar xBar tBar))) := by
    simp only [rescaledNormalMassTransferResidual_def]
    simpa using tendsto_const_nhds.sub (hbulk1.mul tendsto_const_nhds)
  have hstress : Tendsto (fun ε ↦ rescaledNormalStressResidual hBar uBar vBar pBar ζ1Bar pG σ1e L
      ε xBar tBar) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-pBar xBar (hBar xBar tBar) tBar - dx2 hBar xBar tBar)) := by
    simp only [rescaledNormalStressResidual_def]
    have hvisc : ContinuousAt (fun ε : ℝ ↦ (2 * ε ^ 2 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
        (-by1 uBar xBar (hBar xBar tBar) tBar * dx1 hBar xBar tBar +
          by1 vBar xBar (hBar xBar tBar) tBar +
          normalStrainRemainder hBar uBar vBar ε xBar (hBar xBar tBar) tBar)) 0 := by
      simp only [normalStrainRemainder_def]; fun_prop (disch := positivity)
    have hcap : ContinuousAt (fun ε : ℝ ↦ (ε ^ 2 * ζ1Bar xBar tBar - 1) *
        (dx2 hBar xBar tBar / (Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) ^ 3)) 0 := by
      fun_prop (disch := positivity)
    have hv' := hvisc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hc' := hcap.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [normalStrainRemainder_def, sub_eq_add_neg] using
      ((hpG.sub tendsto_const_nhds).add hv').add hc'
  have hmar : Tendsto (fun ε ↦ rescaledFreeMarangoniResidual hBar uBar vBar ζ1Bar ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-by1 uBar xBar (hBar xBar tBar) tBar - dx1 ζ1Bar xBar tBar)) := by
    simp only [rescaledFreeMarangoniResidual_def]
    have hc : ContinuousAt (fun ε : ℝ ↦ (1 / (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) *
        (-by1 uBar xBar (hBar xBar tBar) tBar +
          ε * tangentialStrainRemainder hBar uBar vBar ε xBar (hBar xBar tBar) tBar) -
        (1 / Real.sqrt (1 + ε ^ 2 * (dx1 hBar xBar tBar) ^ 2)) * dx1 ζ1Bar xBar tBar) 0 := by
      simp only [tangentialStrainRemainder_def]; fun_prop (disch := positivity)
    simpa [tangentialStrainRemainder_def] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hvel : Tendsto (fun ε ↦ rescaledFreeSlipVelResidual hBar uBar vBar us1Bar vs1Bar ζ1Bar d1
      ε xBar tBar) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((us1Bar xBar tBar - uBar xBar (hBar xBar tBar) tBar) +
        d1₀ * dx1 ζ1Bar xBar tBar)) := by
    simp only [rescaledFreeSlipVelResidual_def]
    have hlim := ((tendsto_const_nhds (x := us1Bar xBar tBar - uBar xBar (hBar xBar tBar) tBar)).add
      ((ht0.pow 2).mul (tendsto_const_nhds (x := dx1 hBar xBar tBar *
        (vs1Bar xBar tBar - vBar xBar (hBar xBar tBar) tBar))))).add
      (hd1.mul (tendsto_const_nhds (x := dx1 ζ1Bar xBar tBar)))
    simpa [mul_assoc] using hlim
  rw [IsRescaledFreeSurfaceAsymptoticZero_def, IsReducedFreeSurfaceBC_def]
  constructor
  · rintro ⟨hkin, hm, htr, hst, hma, hve⟩
    have hm0 := tendsto_nhds_unique hmass hm
    have htr0 := tendsto_nhds_unique htrans htr
    have hst0 := tendsto_nhds_unique hstress hst
    have hma0 := tendsto_nhds_unique hmar hma
    have hve0 := tendsto_nhds_unique hvel hve
    refine ⟨hkin, ?_, by linarith, by linarith, by linarith, by linarith⟩
    field_simp [hlam1_ne]; linarith
  · rintro ⟨hkin, hus1, htr, hp, hby1, hslip⟩
    refine ⟨hkin, ?_, ?_, ?_, ?_, ?_⟩
    · have hm0 : lam1₀ * dx1 us1Bar xBar tBar + ζ1Bar xBar tBar = 0 := by
        rw [hus1]; field_simp [hlam1_ne]; ring
      rw [hm0] at hmass; exact hmass
    · have htr0 : (uBar xBar (hBar xBar tBar) tBar - us1Bar xBar tBar) * dx1 hBar xBar tBar -
          (vBar xBar (hBar xBar tBar) tBar - vs1Bar xBar tBar) = 0 := by linarith
      rw [htr0] at htrans; exact htrans
    · have hst0 : -pBar xBar (hBar xBar tBar) tBar - dx2 hBar xBar tBar = 0 := by linarith
      rw [hst0] at hstress; exact hstress
    · have hma0 : -by1 uBar xBar (hBar xBar tBar) tBar - dx1 ζ1Bar xBar tBar = 0 := by linarith
      rw [hma0] at hmar; exact hmar
    · have hve0 : (us1Bar xBar tBar - uBar xBar (hBar xBar tBar) tBar) +
          d1₀ * dx1 ζ1Bar xBar tBar = 0 := by linarith
      rw [hve0] at hvel; exact hvel

/-- Rescaled solid-substrate equations converging to $0$ as $\varepsilon \to 0^+$. -/
def IsRescaledSolidSurfaceAsymptoticZero (lam2 rhoScale2 bulkRatio2 a β d2 : ℝ → ℝ)
    (uBar vBar : ℝ → ℝ → ℝ → ℝ) (us2Bar vs2Bar ζ2Bar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) : Prop :=
  Tendsto (fun ε ↦ rescaledFreeSurfaceMassResidual us2Bar ζ2Bar lam2 rhoScale2 ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ vBar xBar 0 tBar - vs2Bar xBar tBar - bulkRatio2 ε * ζ2Bar xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ rescaledSolidShearResidual uBar vBar ζ2Bar a β ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    vs2Bar xBar tBar = 0 ∧
    Tendsto (fun ε ↦ rescaledSolidTangentialVelResidual uBar us2Bar ζ2Bar d2 ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
theorem IsRescaledSolidSurfaceAsymptoticZero_def (lam2 rhoScale2 bulkRatio2 a β d2 : ℝ → ℝ)
    (uBar vBar : ℝ → ℝ → ℝ → ℝ) (us2Bar vs2Bar ζ2Bar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    IsRescaledSolidSurfaceAsymptoticZero lam2 rhoScale2 bulkRatio2 a β d2
        uBar vBar us2Bar vs2Bar ζ2Bar xBar tBar =
      (Tendsto (fun ε ↦ rescaledFreeSurfaceMassResidual us2Bar ζ2Bar lam2 rhoScale2 ε xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ vBar xBar 0 tBar - vs2Bar xBar tBar - bulkRatio2 ε * ζ2Bar xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledSolidShearResidual uBar vBar ζ2Bar a β ε xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        vs2Bar xBar tBar = 0 ∧
        Tendsto (fun ε ↦ rescaledSolidTangentialVelResidual uBar us2Bar ζ2Bar d2 ε xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by rfl
@[simp, grind =] theorem IsRescaledSolidSurfaceAsymptoticZero_iff
    (lam2 rhoScale2 bulkRatio2 a β d2 : ℝ → ℝ) (uBar vBar : ℝ → ℝ → ℝ → ℝ)
    (us2Bar vs2Bar ζ2Bar : ℝ → ℝ → ℝ) (xBar tBar : ℝ) :
    IsRescaledSolidSurfaceAsymptoticZero lam2 rhoScale2 bulkRatio2 a β d2
        uBar vBar us2Bar vs2Bar ζ2Bar xBar tBar ↔
      Tendsto (fun ε ↦ rescaledFreeSurfaceMassResidual us2Bar ζ2Bar lam2 rhoScale2 ε xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ vBar xBar 0 tBar - vs2Bar xBar tBar - bulkRatio2 ε * ζ2Bar xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledSolidShearResidual uBar vBar ζ2Bar a β ε xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        vs2Bar xBar tBar = 0 ∧
        Tendsto (fun ε ↦ rescaledSolidTangentialVelResidual uBar us2Bar ζ2Bar d2 ε xBar tBar)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

/-- Exact $\varepsilon \to 0^+$ characterization of `IsReducedSolidSurfaceBC` on $\bar y = 0$. -/
theorem isRescaledSolidSurfaceAsymptoticZero_iff
    {lam2 rhoScale2 bulkRatio2 a β d2 : ℝ → ℝ} {lam2₀ a₀ β₀ d2₀ : ℝ}
    {uBar vBar : ℝ → ℝ → ℝ → ℝ} {us2Bar vs2Bar ζ2Bar : ℝ → ℝ → ℝ} {xBar tBar : ℝ}
    (hlam2_ne : lam2₀ ≠ 0)
    (hlam2 : Tendsto lam2 (nhdsWithin 0 (Set.Ioi 0)) (nhds lam2₀))
    (hrho2 : Tendsto rhoScale2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hbulk2 : Tendsto bulkRatio2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ha : Tendsto a (nhdsWithin 0 (Set.Ioi 0)) (nhds a₀))
    (hβ : Tendsto β (nhdsWithin 0 (Set.Ioi 0)) (nhds β₀))
    (hd2 : Tendsto d2 (nhdsWithin 0 (Set.Ioi 0)) (nhds d2₀))
    (hus2_diff : DifferentiableAt ℝ (fun x' ↦ us2Bar x' tBar) xBar)
    (hζ2_diff : DifferentiableAt ℝ (fun x' ↦ ζ2Bar x' tBar) xBar) :
    IsRescaledSolidSurfaceAsymptoticZero lam2 rhoScale2 bulkRatio2 a β d2
        uBar vBar us2Bar vs2Bar ζ2Bar xBar tBar ↔
      IsReducedSolidSurfaceBC uBar vBar us2Bar vs2Bar ζ2Bar lam2₀ a₀ β₀ d2₀ xBar tBar := by
  have ht0 : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuousWithinAt_id.tendsto
  have hmass := tendsto_surfaceMassResidual hlam2 hrho2 hus2_diff hζ2_diff
  have himp : Tendsto (fun ε ↦ vBar xBar 0 tBar - vs2Bar xBar tBar - bulkRatio2 ε * ζ2Bar xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (vBar xBar 0 tBar - vs2Bar xBar tBar)) := by
    simpa using tendsto_const_nhds.sub (hbulk2.mul tendsto_const_nhds)
  have hshear : Tendsto (fun ε ↦ rescaledSolidShearResidual uBar vBar ζ2Bar a β ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (by1 uBar xBar 0 tBar - (1 / 2) * a₀ * dx1 ζ2Bar xBar tBar - β₀ * uBar xBar 0 tBar)) :=
    by simp only [rescaledSolidShearResidual_def]
       simpa using ((tendsto_const_nhds.add ((ht0.pow 2).mul tendsto_const_nhds)).sub
         ((tendsto_const_nhds.mul ha).mul tendsto_const_nhds)).sub (hβ.mul tendsto_const_nhds)
  have hvel : Tendsto (fun ε ↦ rescaledSolidTangentialVelResidual uBar us2Bar ζ2Bar d2 ε xBar tBar)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (us2Bar xBar tBar - ((1 / 2) * uBar xBar 0 tBar - d2₀ * dx1 ζ2Bar xBar tBar))) := by
    simp only [rescaledSolidTangentialVelResidual_def]
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.sub (hd2.mul tendsto_const_nhds))
  rw [IsRescaledSolidSurfaceAsymptoticZero_def, IsReducedSolidSurfaceBC_def]
  constructor
  · rintro ⟨hm, hi, hs, hvs, hv⟩
    have hm0 := tendsto_nhds_unique hmass hm
    have hi0 := tendsto_nhds_unique himp hi
    have hs0 := tendsto_nhds_unique hshear hs
    have hv0 := tendsto_nhds_unique hvel hv
    refine ⟨?_, by linarith, by linarith, hvs, by linarith⟩
    field_simp [hlam2_ne]; linarith
  · rintro ⟨hm, hi, hs, hvs, hv⟩
    refine ⟨?_, ?_, ?_, hvs, ?_⟩
    · have hm0 : lam2₀ * dx1 us2Bar xBar tBar + ζ2Bar xBar tBar = 0 := by
        rw [hm]; field_simp [hlam2_ne]; ring
      rw [hm0] at hmass; exact hmass
    · convert himp using 1; rw [hi, sub_self]
    · have hs0 : by1 uBar xBar 0 tBar - (1 / 2) * a₀ * dx1 ζ2Bar xBar tBar -
          β₀ * uBar xBar 0 tBar = 0 := by linarith
      rw [hs0] at hshear; exact hshear
    · have hv0 : us2Bar xBar tBar - ((1 / 2) * uBar xBar 0 tBar - d2₀ * dx1 ζ2Bar xBar tBar) =
          0 := by linarith
      rw [hv0] at hvel; exact hvel

/-- Rescaled triple-junction equations converging to $0$ as $\varepsilon \to 0^+$. -/
def IsRescaledTripleJunctionAsymptoticZero (ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar : ℝ → ℝ)
    (m : ℝ) (hBar us1Bar us2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ) (ΛBar : ℝ → ℝ) (tBar : ℝ) : Prop :=
  Tendsto (fun ε ↦ rescaledTripleJunctionMassResidual us1Bar us2Bar ζ1Bar ζ2Bar
      ΛBar ρ1e ρ2e rhoScaleTJ ε tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ rescaledYoungResidual hBar ζ1Bar ζ2Bar ΛBar
      σ1e σ2e σ3e a σ3bar ε tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    m * ζ1Bar (ΛBar tBar) tBar = ζ2Bar (ΛBar tBar) tBar
theorem IsRescaledTripleJunctionAsymptoticZero_def
    (ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar : ℝ → ℝ) (m : ℝ)
    (hBar us1Bar us2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ) (ΛBar : ℝ → ℝ) (tBar : ℝ) :
    IsRescaledTripleJunctionAsymptoticZero ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar m
        hBar us1Bar us2Bar ζ1Bar ζ2Bar ΛBar tBar =
      (Tendsto (fun ε ↦ rescaledTripleJunctionMassResidual us1Bar us2Bar ζ1Bar ζ2Bar
          ΛBar ρ1e ρ2e rhoScaleTJ ε tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledYoungResidual hBar ζ1Bar ζ2Bar ΛBar
          σ1e σ2e σ3e a σ3bar ε tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        m * ζ1Bar (ΛBar tBar) tBar = ζ2Bar (ΛBar tBar) tBar) := by rfl
@[simp, grind =] theorem IsRescaledTripleJunctionAsymptoticZero_iff
    (ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar : ℝ → ℝ) (m : ℝ)
    (hBar us1Bar us2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ) (ΛBar : ℝ → ℝ) (tBar : ℝ) :
    IsRescaledTripleJunctionAsymptoticZero ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar m
        hBar us1Bar us2Bar ζ1Bar ζ2Bar ΛBar tBar ↔
      Tendsto (fun ε ↦ rescaledTripleJunctionMassResidual us1Bar us2Bar ζ1Bar ζ2Bar
          ΛBar ρ1e ρ2e rhoScaleTJ ε tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (fun ε ↦ rescaledYoungResidual hBar ζ1Bar ζ2Bar ΛBar
          σ1e σ2e σ3e a σ3bar ε tBar) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        m * ζ1Bar (ΛBar tBar) tBar = ζ2Bar (ΛBar tBar) tBar := by rfl

/-- Exact $\varepsilon \to 0^+$ characterization of `IsReducedTripleJunctionBC` using exact
`Real.cos (ε * ∂_x h)` Young balance. -/
theorem isRescaledTripleJunctionAsymptoticZero_iff
    {ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar : ℝ → ℝ} {ρ1e₀ ρ2e₀ a₀ b₀ m : ℝ}
    (hσ1e : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), σ1e ε ≠ 0)
    (hbal : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      IsEquilibriumSurfaceTensionBalance (σ1e ε) (σ2e ε) (σ3e ε))
    (hρ1e : Tendsto ρ1e (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ1e₀))
    (hρ2e : Tendsto ρ2e (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ2e₀))
    (hrho : Tendsto rhoScaleTJ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ha : Tendsto a (nhdsWithin 0 (Set.Ioi 0)) (nhds a₀))
    (hb : Tendsto (fun ε ↦ thinFilmB (σ1e ε) (σ3e ε) (σ3bar ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds b₀))
    (hBar us1Bar us2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ) (ΛBar : ℝ → ℝ) (tBar : ℝ) :
    IsRescaledTripleJunctionAsymptoticZero ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar m
        hBar us1Bar us2Bar ζ1Bar ζ2Bar ΛBar tBar ↔
      IsReducedTripleJunctionBC hBar us1Bar us2Bar ζ1Bar ζ2Bar ρ1e₀ ρ2e₀ a₀ b₀ m ΛBar tBar := by
  have hmass : Tendsto (fun ε ↦ rescaledTripleJunctionMassResidual us1Bar us2Bar ζ1Bar ζ2Bar
        ΛBar ρ1e ρ2e rhoScaleTJ ε tBar) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ρ1e₀ * (us1Bar (ΛBar tBar) tBar - deriv ΛBar tBar) +
        ρ2e₀ * (us2Bar (ΛBar tBar) tBar - deriv ΛBar tBar))) := by
    simp only [rescaledTripleJunctionMassResidual_def]
    simpa using ((hρ1e.add (hrho.mul tendsto_const_nhds)).mul tendsto_const_nhds).add
      ((hρ2e.add (hrho.mul tendsto_const_nhds)).mul tendsto_const_nhds)
  have hyoung : Tendsto (fun ε ↦ rescaledYoungResidual hBar ζ1Bar ζ2Bar ΛBar
        σ1e σ2e σ3e a σ3bar ε tBar) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ζ1Bar (ΛBar tBar) tBar + a₀ * ζ2Bar (ΛBar tBar) tBar +
        (1 / 2) * (dx1 hBar (ΛBar tBar) tBar) ^ 2 - b₀)) := by
    have hev : (fun ε ↦ rescaledYoungResidual hBar ζ1Bar ζ2Bar ΛBar
          σ1e σ2e σ3e a σ3bar ε tBar) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun ε ↦ ζ1Bar (ΛBar tBar) tBar * Real.cos (ε * dx1 hBar (ΛBar tBar) tBar) +
          a ε * ζ2Bar (ΛBar tBar) tBar -
          ((Real.cos (ε * dx1 hBar (ΛBar tBar) tBar) - 1) / ε ^ 2) -
          thinFilmB (σ1e ε) (σ3e ε) (σ3bar ε) := by
      filter_upwards [self_mem_nhdsWithin, hσ1e, hbal] with ε hε hσ hba
      exact rescaledYoungResidual_eq (ne_of_gt hε) hσ hba
    rw [tendsto_congr' hev]
    have hcos : Tendsto (fun ε : ℝ ↦ Real.cos (ε * dx1 hBar (ΛBar tBar) tBar))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ Real.cos (ε * dx1 hBar (ΛBar tBar) tBar)) 0 := by
        fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := ((((tendsto_const_nhds (x := ζ1Bar (ΛBar tBar) tBar)).mul hcos).add
        (ha.mul (tendsto_const_nhds (x := ζ2Bar (ΛBar tBar) tBar)))).sub
      (tendsto_cos_mul_sub_one_div_sq (dx1 hBar (ΛBar tBar) tBar))).sub hb
    rwa [show ζ1Bar (ΛBar tBar) tBar * 1 + a₀ * ζ2Bar (ΛBar tBar) tBar -
        (-(dx1 hBar (ΛBar tBar) tBar ^ 2 / 2)) - b₀ =
        ζ1Bar (ΛBar tBar) tBar + a₀ * ζ2Bar (ΛBar tBar) tBar +
          (1 / 2) * (dx1 hBar (ΛBar tBar) tBar) ^ 2 - b₀ by ring] at hlim
  rw [IsRescaledTripleJunctionAsymptoticZero_def, IsReducedTripleJunctionBC_def]
  constructor
  · rintro ⟨hm, hy, hmiss⟩
    exact ⟨tendsto_nhds_unique hmass hm, by linarith [tendsto_nhds_unique hyoung hy], hmiss⟩
  · rintro ⟨hm, hy, hmiss⟩
    refine ⟨?_, ?_, hmiss⟩
    · rw [hm] at hmass; exact hmass
    · have hy0 : ζ1Bar (ΛBar tBar) tBar + a₀ * ζ2Bar (ΛBar tBar) tBar +
          (1 / 2) * (dx1 hBar (ΛBar tBar) tBar) ^ 2 - b₀ = 0 := by linarith
      rw [hy0] at hyoung; exact hyoung

/-- Full rescaled $\varepsilon \to 0^+$ asymptotic system on the droplet $(\bar \Lambda_1(\bar t),
\bar \Lambda_2(\bar t))$. -/
def IsRescaledLubricationAsymptoticZero
    (ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β ρ1e ρ2e
      rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 : ℝ → ℝ)
    (L μ m : ℝ) (hBar : ℝ → ℝ → ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
    (us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ)
    (Λ1Bar Λ2Bar : ℝ → ℝ) (tBar : ℝ) : Prop :=
  (∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ yBar ∈ Set.Ioo 0 (hBar xBar tBar),
      IsRescaledBulkAsymptoticZero ρL σ1e L μ uBar vBar pBar xBar yBar tBar) ∧
    (∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      IsRescaledFreeSurfaceAsymptoticZero lam1 rhoScale1 bulkRatio1 pG σ1e d1 L
        hBar uBar vBar pBar us1Bar vs1Bar ζ1Bar xBar tBar) ∧
    (∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      IsRescaledSolidSurfaceAsymptoticZero lam2 rhoScale2 bulkRatio2 a β d2
        uBar vBar us2Bar vs2Bar ζ2Bar xBar tBar) ∧
    IsRescaledTripleJunctionAsymptoticZero ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar m
      hBar us1Bar us2Bar ζ1Bar ζ2Bar Λ1Bar tBar ∧
    IsRescaledTripleJunctionAsymptoticZero ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar m
      hBar us1Bar us2Bar ζ1Bar ζ2Bar Λ2Bar tBar ∧
    hBar (Λ1Bar tBar) tBar = 0 ∧ hBar (Λ2Bar tBar) tBar = 0
theorem IsRescaledLubricationAsymptoticZero_def
    (ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β ρ1e ρ2e
      rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 : ℝ → ℝ)
    (L μ m : ℝ) (hBar : ℝ → ℝ → ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
    (us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ)
    (Λ1Bar Λ2Bar : ℝ → ℝ) (tBar : ℝ) :
    IsRescaledLubricationAsymptoticZero ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β ρ1e ρ2e
        rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 L μ m hBar uBar vBar pBar
        us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar Λ1Bar Λ2Bar tBar =
      ((∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ yBar ∈ Set.Ioo 0 (hBar xBar tBar),
          IsRescaledBulkAsymptoticZero ρL σ1e L μ uBar vBar pBar xBar yBar tBar) ∧
        (∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
          IsRescaledFreeSurfaceAsymptoticZero lam1 rhoScale1 bulkRatio1 pG σ1e d1 L
            hBar uBar vBar pBar us1Bar vs1Bar ζ1Bar xBar tBar) ∧
        (∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
          IsRescaledSolidSurfaceAsymptoticZero lam2 rhoScale2 bulkRatio2 a β d2
            uBar vBar us2Bar vs2Bar ζ2Bar xBar tBar) ∧
        IsRescaledTripleJunctionAsymptoticZero ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar m
          hBar us1Bar us2Bar ζ1Bar ζ2Bar Λ1Bar tBar ∧
        IsRescaledTripleJunctionAsymptoticZero ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar m
          hBar us1Bar us2Bar ζ1Bar ζ2Bar Λ2Bar tBar ∧
        hBar (Λ1Bar tBar) tBar = 0 ∧ hBar (Λ2Bar tBar) tBar = 0) := by rfl
@[simp, grind =] theorem IsRescaledLubricationAsymptoticZero_iff
    (ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β ρ1e ρ2e
      rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 : ℝ → ℝ)
    (L μ m : ℝ) (hBar : ℝ → ℝ → ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
    (us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ)
    (Λ1Bar Λ2Bar : ℝ → ℝ) (tBar : ℝ) :
    IsRescaledLubricationAsymptoticZero ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β ρ1e ρ2e
        rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 L μ m hBar uBar vBar pBar
        us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar Λ1Bar Λ2Bar tBar ↔
      (∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ yBar ∈ Set.Ioo 0 (hBar xBar tBar),
          IsRescaledBulkAsymptoticZero ρL σ1e L μ uBar vBar pBar xBar yBar tBar) ∧
        (∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
          IsRescaledFreeSurfaceAsymptoticZero lam1 rhoScale1 bulkRatio1 pG σ1e d1 L
            hBar uBar vBar pBar us1Bar vs1Bar ζ1Bar xBar tBar) ∧
        (∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
          IsRescaledSolidSurfaceAsymptoticZero lam2 rhoScale2 bulkRatio2 a β d2
            uBar vBar us2Bar vs2Bar ζ2Bar xBar tBar) ∧
        IsRescaledTripleJunctionAsymptoticZero ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar m
          hBar us1Bar us2Bar ζ1Bar ζ2Bar Λ1Bar tBar ∧
        IsRescaledTripleJunctionAsymptoticZero ρ1e ρ2e rhoScaleTJ σ1e σ2e σ3e a σ3bar m
          hBar us1Bar us2Bar ζ1Bar ζ2Bar Λ2Bar tBar ∧
        hBar (Λ1Bar tBar) tBar = 0 ∧ hBar (Λ2Bar tBar) tBar = 0 := by rfl

/-- Full asymptotic equivalence between `IsRescaledLubricationAsymptoticZero` and
`IsReducedLubricationFlow` (derivation of `(3.1)`--`(3.4)` and uniqueness of the
$\varepsilon \to 0^+$ limit). -/
theorem isRescaledLubricationAsymptoticZero_iff_isReducedLubricationFlow
    {ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β ρ1e ρ2e
      rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 : ℝ → ℝ}
    {L μ m lam1₀ lam2₀ d1₀ d2₀ a₀ b₀ β₀ ρ1e₀ ρ2e₀ : ℝ}
    {hBar : ℝ → ℝ → ℝ} {uBar vBar pBar : ℝ → ℝ → ℝ → ℝ}
    {us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ}
    {Λ1Bar Λ2Bar : ℝ → ℝ} {tBar : ℝ}
    (hlam1_ne : lam1₀ ≠ 0) (hlam2_ne : lam2₀ ≠ 0)
    (hσ1e : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), σ1e ε ≠ 0)
    (hbal : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      IsEquilibriumSurfaceTensionBalance (σ1e ε) (σ2e ε) (σ3e ε))
    (hRe : Tendsto (fun ε ↦ ε ^ 2 * thinFilmReynoldsDerived (ρL ε) ε (σ1e ε) L μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hpG : Tendsto (fun ε ↦ (L / (ε * σ1e ε)) * pG ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hlam1 : Tendsto lam1 (nhdsWithin 0 (Set.Ioi 0)) (nhds lam1₀))
    (hlam2 : Tendsto lam2 (nhdsWithin 0 (Set.Ioi 0)) (nhds lam2₀))
    (hd1 : Tendsto d1 (nhdsWithin 0 (Set.Ioi 0)) (nhds d1₀))
    (hd2 : Tendsto d2 (nhdsWithin 0 (Set.Ioi 0)) (nhds d2₀))
    (ha : Tendsto a (nhdsWithin 0 (Set.Ioi 0)) (nhds a₀))
    (hb : Tendsto (fun ε ↦ thinFilmB (σ1e ε) (σ3e ε) (σ3bar ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds b₀))
    (hβ : Tendsto β (nhdsWithin 0 (Set.Ioi 0)) (nhds β₀))
    (hρ1e : Tendsto ρ1e (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ1e₀))
    (hρ2e : Tendsto ρ2e (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ2e₀))
    (hrho1 : Tendsto rhoScale1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hrho2 : Tendsto rhoScale2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hrhoTJ : Tendsto rhoScaleTJ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hbulk1 : Tendsto bulkRatio1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hbulk2 : Tendsto bulkRatio2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hus1_diff : ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      DifferentiableAt ℝ (fun x' ↦ us1Bar x' tBar) xBar)
    (hζ1_diff : ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      DifferentiableAt ℝ (fun x' ↦ ζ1Bar x' tBar) xBar)
    (hus2_diff : ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      DifferentiableAt ℝ (fun x' ↦ us2Bar x' tBar) xBar)
    (hζ2_diff : ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      DifferentiableAt ℝ (fun x' ↦ ζ2Bar x' tBar) xBar) :
    IsRescaledLubricationAsymptoticZero ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β ρ1e ρ2e
        rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 L μ m
        hBar uBar vBar pBar us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar Λ1Bar Λ2Bar tBar ↔
      IsReducedLubricationFlow hBar uBar vBar pBar us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar
        Λ1Bar Λ2Bar lam1₀ lam2₀ d1₀ d2₀ a₀ b₀ m β₀ ρ1e₀ ρ2e₀ tBar := by
  rw [IsRescaledLubricationAsymptoticZero_def, IsReducedLubricationFlow_def]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))))
  · exact forall₂_congr fun xBar _ ↦ forall₂_congr fun yBar _ ↦
      isRescaledBulkAsymptoticZero_iff hRe uBar vBar pBar xBar yBar tBar
  · exact forall₂_congr fun xBar hxBar ↦ isRescaledFreeSurfaceAsymptoticZero_iff hlam1_ne
      hlam1 hrho1 hbulk1 hpG hd1 (hus1_diff xBar hxBar) (hζ1_diff xBar hxBar)
  · exact forall₂_congr fun xBar hxBar ↦ isRescaledSolidSurfaceAsymptoticZero_iff hlam2_ne
      hlam2 hrho2 hbulk2 ha hβ hd2 (hus2_diff xBar hxBar) (hζ2_diff xBar hxBar)
  · exact isRescaledTripleJunctionAsymptoticZero_iff hσ1e hbal hρ1e hρ2e hrhoTJ ha hb
      hBar us1Bar us2Bar ζ1Bar ζ2Bar Λ1Bar tBar
  · exact isRescaledTripleJunctionAsymptoticZero_iff hσ1e hbal hρ1e hρ2e hrhoTJ ha hb
      hBar us1Bar us2Bar ζ1Bar ζ2Bar Λ2Bar tBar

/-- End-to-end $\varepsilon \to 0^+$ derivation chain from `IsRescaledLubricationAsymptoticZero`
through `IsReducedLubricationFlow` directly into `IsSmallSlipThinFilmPDE` and
`IsSmallSlipContactBC`. -/
theorem rescaledLubrication_to_smallSlipThinFilm
    {ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β ρ1e ρ2e
      rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 : ℝ → ℝ}
    {L μ m lam1₀ lam2₀ d1₀ d2₀ a₀ b₀ β₀ ρ1e₀ ρ2e₀ g q tBar : ℝ}
    {hBar : ℝ → ℝ → ℝ} {uBar vBar pBar : ℝ → ℝ → ℝ → ℝ}
    {us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ}
    {Λ1Bar Λ2Bar : ℝ → ℝ}
    (hβ_ne : β₀ ≠ 0) (hlam1_ne : lam1₀ ≠ 0) (hg : g ≠ 0) (hρ2e_ne : ρ2e₀ ≠ 0)
    (hlam2_eq : lam2₀ = g * lam1₀) (hq : q = ρ1e₀ / ρ2e₀)
    (hσ1e : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), σ1e ε ≠ 0)
    (hbal : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      IsEquilibriumSurfaceTensionBalance (σ1e ε) (σ2e ε) (σ3e ε))
    (hRe : Tendsto (fun ε ↦ ε ^ 2 * thinFilmReynoldsDerived (ρL ε) ε (σ1e ε) L μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hpG : Tendsto (fun ε ↦ (L / (ε * σ1e ε)) * pG ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hlam1 : Tendsto lam1 (nhdsWithin 0 (Set.Ioi 0)) (nhds lam1₀))
    (hlam2 : Tendsto lam2 (nhdsWithin 0 (Set.Ioi 0)) (nhds lam2₀))
    (hd1 : Tendsto d1 (nhdsWithin 0 (Set.Ioi 0)) (nhds d1₀))
    (hd2 : Tendsto d2 (nhdsWithin 0 (Set.Ioi 0)) (nhds d2₀))
    (ha : Tendsto a (nhdsWithin 0 (Set.Ioi 0)) (nhds a₀))
    (hb : Tendsto (fun ε ↦ thinFilmB (σ1e ε) (σ3e ε) (σ3bar ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds b₀))
    (hβ : Tendsto β (nhdsWithin 0 (Set.Ioi 0)) (nhds β₀))
    (hρ1e : Tendsto ρ1e (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ1e₀))
    (hρ2e : Tendsto ρ2e (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ2e₀))
    (hrho1 : Tendsto rhoScale1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hrho2 : Tendsto rhoScale2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hrhoTJ : Tendsto rhoScaleTJ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hbulk1 : Tendsto bulkRatio1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hbulk2 : Tendsto bulkRatio2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hasymp : IsRescaledLubricationAsymptoticZero ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β
      ρ1e ρ2e rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 L μ m
      hBar uBar vBar pBar us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar Λ1Bar Λ2Bar tBar)
    (hus1_diff : ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      DifferentiableAt ℝ (fun x' ↦ us1Bar x' tBar) xBar)
    (hus2_diff : ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      DifferentiableAt ℝ (fun x' ↦ us2Bar x' tBar) xBar)
    (hΛ_lt : Λ1Bar tBar < Λ2Bar tBar)
    (hh_pos : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), 0 < hBar x tBar)
    (hh_c4 : ∀ x ∈ Set.Icc (Λ1Bar tBar) (Λ2Bar tBar), ContDiffAt ℝ 4 (fun x' ↦ hBar x' tBar) x)
    (hζ1_c2 : ∀ x ∈ Set.Icc (Λ1Bar tBar) (Λ2Bar tBar), ContDiffAt ℝ 2 (fun x' ↦ ζ1Bar x' tBar) x)
    (hζ2_c2 : ∀ x ∈ Set.Icc (Λ1Bar tBar) (Λ2Bar tBar), ContDiffAt ℝ 2 (fun x' ↦ ζ2Bar x' tBar) x)
    (hus1_cont : ContinuousOn (fun x' ↦ us1Bar x' tBar) (Set.Icc (Λ1Bar tBar) (Λ2Bar tBar)))
    (hus2_cont : ContinuousOn (fun x' ↦ us2Bar x' tBar) (Set.Icc (Λ1Bar tBar) (Λ2Bar tBar)))
    (hdt_cont : ContinuousOn (fun x' ↦ dt1 hBar x' tBar) (Set.Icc (Λ1Bar tBar) (Λ2Bar tBar)))
    (hp_diff : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ y ∈ Set.Icc 0 (hBar x tBar),
      DifferentiableAt ℝ (fun y' ↦ pBar x y' tBar) y)
    (hu_c1 : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ y ∈ Set.Icc 0 (hBar x tBar),
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ uBar q.1 q.2 tBar) (x, y))
    (hu_y2 : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ y ∈ Set.Icc 0 (hBar x tBar),
      HasDerivAt (fun y' ↦ by1 uBar x y' tBar) (by2 uBar x y tBar) y)
    (hv_cont : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      ContinuousOn (fun y ↦ vBar x y tBar) (Set.Icc 0 (hBar x tBar)))
    (hv_diff : ∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ y ∈ Set.Ioo 0 (hBar x tBar),
      DifferentiableAt ℝ (fun y' ↦ vBar x y' tBar) y)
    (hhΛ1_zero : ∀ᶠ t' in nhds tBar, hBar (Λ1Bar t') t' = 0)
    (hhΛ2_zero : ∀ᶠ t' in nhds tBar, hBar (Λ2Bar t') t' = 0)
    (hh_st1 : DifferentiableAt ℝ (Function.uncurry hBar) (Λ1Bar tBar, tBar))
    (hh_st2 : DifferentiableAt ℝ (Function.uncurry hBar) (Λ2Bar tBar, tBar))
    (hΛ1_diff : DifferentiableAt ℝ Λ1Bar tBar) (hΛ2_diff : DifferentiableAt ℝ Λ2Bar tBar)
    (hslope1 : dx1 hBar (Λ1Bar tBar) tBar ≠ 0) (hslope2 : dx1 hBar (Λ2Bar tBar) tBar ≠ 0) :
    (∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), ∀ y ∈ Set.Icc 0 (hBar x tBar),
      pBar x y tBar = -dx2 hBar x tBar ∧
      uBar x y tBar = poiseuilleMarangoniVel (hBar x tBar) (dx3 hBar x tBar)
        (dx1 ζ1Bar x tBar) (dx1 ζ2Bar x tBar) a₀ β₀ y) ∧
    (∀ x ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      IsSmallSlipThinFilmPDE hBar ζ1Bar ζ2Bar lam1₀ g a₀ β₀ d1₀ (thinFilmB1 a₀ β₀ d2₀) x tBar) ∧
    IsSmallSlipContactBC hBar ζ1Bar ζ2Bar a₀ b₀ m (thinFilmC1 β₀ d1₀ q)
      (thinFilmC2 a₀ β₀ d2₀) (Λ1Bar tBar) tBar ∧
    IsSmallSlipContactBC hBar ζ1Bar ζ2Bar a₀ b₀ m (thinFilmC1 β₀ d1₀ q)
      (thinFilmC2 a₀ β₀ d2₀) (Λ2Bar tBar) tBar := by
  have hlam2_ne : lam2₀ ≠ 0 := by rw [hlam2_eq]; exact mul_ne_zero hg hlam1_ne
  have hζ1_diff : ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      DifferentiableAt ℝ (fun x' ↦ ζ1Bar x' tBar) xBar := fun xBar hxBar ↦
    (hζ1_c2 xBar (Set.Ioo_subset_Icc_self hxBar)).differentiableAt (by norm_num)
  have hζ2_diff : ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
      DifferentiableAt ℝ (fun x' ↦ ζ2Bar x' tBar) xBar := fun xBar hxBar ↦
    (hζ2_c2 xBar (Set.Ioo_subset_Icc_self hxBar)).differentiableAt (by norm_num)
  have hflow := (isRescaledLubricationAsymptoticZero_iff_isReducedLubricationFlow hlam1_ne hlam2_ne
    hσ1e hbal hRe hpG hlam1 hlam2 hd1 hd2 ha hb hβ hρ1e hρ2e hrho1 hrho2 hrhoTJ hbulk1 hbulk2
    hus1_diff hζ1_diff hus2_diff hζ2_diff).mp hasymp
  exact reducedLubrication_to_smallSlipThinFilm hβ_ne hlam1_ne hg hρ2e_ne hlam2_eq hq hflow
    hΛ_lt hh_pos hh_c4 hζ1_c2 hζ2_c2 hus1_cont hus2_cont hdt_cont hp_diff hu_c1 hu_y2
    hv_cont hv_diff hhΛ1_zero hhΛ2_zero hh_st1 hh_st2 hΛ1_diff hΛ2_diff hslope1 hslope2

/-! ### 3. Non-Vacuity: Consistent Parameter Scaling Family and Curved Parabolic Droplet -/

/-- Explicit physical parameter consistency witness verifying that `thinFilmA`, `thinFilmBeta`,
`thinFilmD2`, and `thinFilmB` simultaneously assume nontrivial positive values for every
$\varepsilon > 0$. -/
theorem exists_consistent_thinFilm_parameter_family :
    ∀ ε : ℝ, 0 < ε →
      ∃ L μ γ1 γ2 α1 β1 β2 α2 ρ1e ρ2e τ1 τ2 σ1e σ2e σ3e σ3bar : ℝ,
        0 < L ∧ 0 < μ ∧ 0 < γ1 ∧ 0 < γ2 ∧ 0 < α1 ∧ 0 < β1 ∧ 0 < β2 ∧ 0 < α2 ∧
        0 < ρ1e ∧ 0 < ρ2e ∧ 0 < τ1 ∧ 0 < τ2 ∧ 0 < σ1e ∧
        IsEquilibriumSurfaceTensionBalance σ1e σ2e σ3e ∧
        thinFilmA γ1 γ2 = 1 ∧ thinFilmBeta ε β2 L μ = 1 ∧
        thinFilmD2 α2 γ1 γ2 ε μ L = 1 ∧ thinFilmB σ1e σ3e σ3bar = 2 := by
  intro ε hε
  refine ⟨1, 1, 1, 1, 1, 1, 1 / ε, ε, 1, 2, 1 / ε, 1 / (2 * ε), 1, 1, -2, 1, ?_⟩
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    one_div_pos.mpr hε, hε, zero_lt_one, two_pos, one_div_pos.mpr hε,
    one_div_pos.mpr (by positivity), zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsEquilibriumSurfaceTensionBalance_def]; norm_num
  · rw [thinFilmA_def]; norm_num
  · rw [thinFilmBeta_def]; field_simp [hε.ne']
  · rw [thinFilmD2_def]; field_simp [hε.ne']
  · rw [thinFilmB_def]; norm_num

/-- Non-vacuous smooth curved parabolic droplet witness $\bar h(\bar x, \bar t) = 1 - \bar x^2$ on
$[-1, 1]$ jointly satisfying `IsRescaledLubricationAsymptoticZero` (with $\sigma_{1e} =
\varepsilon^{-3}$ and nonzero gas pressure $p^G = 1$), `IsReducedLubricationFlow`,
`IsSmallSlipThinFilmPDE`, and `IsSmallSlipContactBC` at $\bar \Lambda_1 = -1, \bar \Lambda_2 = 1$.
-/
theorem exists_nonvacuous_parabolic_droplet_asymptotic :
    ∃ (ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β ρ1e ρ2e
        rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 : ℝ → ℝ)
      (L μ m lam1₀ lam2₀ d1₀ d2₀ a₀ b₀ β₀ ρ1e₀ ρ2e₀ : ℝ)
      (hBar : ℝ → ℝ → ℝ) (uBar vBar pBar : ℝ → ℝ → ℝ → ℝ)
      (us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar : ℝ → ℝ → ℝ) (Λ1Bar Λ2Bar : ℝ → ℝ),
      0 < L ∧ 0 < μ ∧ 0 < lam1₀ ∧ 0 < lam2₀ ∧ 0 < β₀ ∧ 0 < ρ1e₀ ∧ 0 < ρ2e₀ ∧
      (∀ tBar : ℝ, Λ1Bar tBar < Λ2Bar tBar) ∧
      (∀ tBar : ℝ, ∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar), 0 < hBar xBar tBar) ∧
      (∀ tBar : ℝ, dx1 hBar (Λ1Bar tBar) tBar ≠ 0 ∧ dx1 hBar (Λ2Bar tBar) tBar ≠ 0) ∧
      (∀ tBar : ℝ,
        IsRescaledLubricationAsymptoticZero ρL σ1e σ2e σ3e pG lam1 lam2 d1 d2 a σ3bar β
          ρ1e ρ2e rhoScale1 rhoScale2 rhoScaleTJ bulkRatio1 bulkRatio2 L μ m
          hBar uBar vBar pBar us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar Λ1Bar Λ2Bar tBar ∧
        IsReducedLubricationFlow hBar uBar vBar pBar
          us1Bar vs1Bar us2Bar vs2Bar ζ1Bar ζ2Bar Λ1Bar Λ2Bar
          lam1₀ lam2₀ d1₀ d2₀ a₀ b₀ m β₀ ρ1e₀ ρ2e₀ tBar ∧
        (∀ xBar ∈ Set.Ioo (Λ1Bar tBar) (Λ2Bar tBar),
          IsSmallSlipThinFilmPDE hBar ζ1Bar ζ2Bar lam1₀ 1 a₀ β₀ d1₀
            (thinFilmB1 a₀ β₀ d2₀) xBar tBar) ∧
        IsSmallSlipContactBC hBar ζ1Bar ζ2Bar a₀ b₀ m
          (thinFilmC1 β₀ d1₀ (1 / 2)) (thinFilmC2 a₀ β₀ d2₀) (Λ1Bar tBar) tBar ∧
        IsSmallSlipContactBC hBar ζ1Bar ζ2Bar a₀ b₀ m
          (thinFilmC1 β₀ d1₀ (1 / 2)) (thinFilmC2 a₀ β₀ d2₀) (Λ2Bar tBar) tBar) := by
  let hBar : ℝ → ℝ → ℝ := fun x _ ↦ 1 - x ^ 2
  let uBar : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let vBar : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let pBar : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 2
  let zBar : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let Λ1Bar : ℝ → ℝ := fun _ ↦ -1
  let Λ2Bar : ℝ → ℝ := fun _ ↦ 1
  have hdx1 : ∀ x t : ℝ, dx1 hBar x t = -2 * x := by
    intro x t; rw [dx1_def]
    exact (by convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring :
      HasDerivAt (fun x' : ℝ ↦ 1 - x' ^ 2) (-2 * x) x).deriv
  have hdx2 : ∀ x t : ℝ, dx2 hBar x t = -2 := by
    intro x t; rw [dx2_def]
    have hd1 : (deriv fun x' : ℝ ↦ 1 - x' ^ 2) = fun x' ↦ -2 * x' := funext fun x' ↦ by
      have h := hdx1 x' t; rwa [dx1_def] at h
    rw [hd1]
    exact (by simpa using (hasDerivAt_id x).const_mul (-2) :
      HasDerivAt (fun x' : ℝ ↦ -2 * x') (-2) x).deriv
  have hdx3 : ∀ x t : ℝ, dx3 hBar x t = 0 := by
    intro x t; rw [dx3_def]
    have hd2 : deriv (deriv fun x' : ℝ ↦ 1 - x' ^ 2) = fun _ ↦ (-2 : ℝ) := funext fun x' ↦ by
      have h := hdx2 x' t; rwa [dx2_def] at h
    rw [hd2, deriv_const]
  have ht0 : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuousWithinAt_id.tendsto
  have ht2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ht0.pow 2
  have hσ1e : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (ε ^ (-3 : ℤ) : ℝ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε; exact zpow_ne_zero (-3) (ne_of_gt hε)
  have hbal : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsEquilibriumSurfaceTensionBalance (ε ^ (-3 : ℤ)) (ε ^ (-3 : ℤ)) (-2 * ε ^ (-3 : ℤ)) := by
    filter_upwards with ε; rw [IsEquilibriumSurfaceTensionBalance_def]; ring
  have hRe : Tendsto (fun ε : ℝ ↦ ε ^ 2 * thinFilmReynoldsDerived 1 ε (ε ^ (-3 : ℤ)) 1 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hev : (fun ε : ℝ ↦ ε ^ 2 * thinFilmReynoldsDerived 1 ε (ε ^ (-3 : ℤ)) 1 1) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ ↦ ε ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [thinFilmReynoldsDerived_def]
      have hz : ε ^ (3 : ℕ) * ε ^ (-3 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hε)]; norm_num
      calc ε ^ 2 * (1 * ε ^ 3 * ε ^ (-3 : ℤ) * 1 / 1 ^ 2)
          = ε ^ 2 * (ε ^ (3 : ℕ) * ε ^ (-3 : ℤ)) := by ring
        _ = ε ^ 2 := by rw [hz, mul_one]
    rwa [tendsto_congr' hev]
  have hpG : Tendsto (fun ε : ℝ ↦ (1 / (ε * ε ^ (-3 : ℤ))) * 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hev : (fun ε : ℝ ↦ (1 / (ε * ε ^ (-3 : ℤ))) * 1) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun ε : ℝ ↦ ε ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ε ≠ 0 := ne_of_gt hε
      have hz : ε * ε ^ (-3 : ℤ) = ε ^ (-2 : ℤ) := by
        calc ε * ε ^ (-3 : ℤ) = ε ^ (1 : ℤ) * ε ^ (-3 : ℤ) := by rw [zpow_one]
          _ = ε ^ (1 + (-3 : ℤ)) := (zpow_add₀ hne _ _).symm
          _ = ε ^ (-2 : ℤ) := by norm_num
      rw [hz, mul_one, one_div, ← zpow_neg]; norm_num
    rwa [tendsto_congr' hev]
  have hb : Tendsto (fun ε : ℝ ↦ thinFilmB (ε ^ (-3 : ℤ)) (-2 * ε ^ (-3 : ℤ)) 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have hev : (fun ε : ℝ ↦ thinFilmB (ε ^ (-3 : ℤ)) (-2 * ε ^ (-3 : ℤ)) 1) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (2 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : (ε ^ (-3 : ℤ) : ℝ) ≠ 0 := zpow_ne_zero (-3) (ne_of_gt hε)
      rw [thinFilmB_def]; field_simp [hne, ne_of_gt hε]
    rw [tendsto_congr' hev]; exact tendsto_const_nhds
  refine ⟨fun _ ↦ 1, fun ε ↦ ε ^ (-3 : ℤ), fun ε ↦ ε ^ (-3 : ℤ), fun ε ↦ -2 * ε ^ (-3 : ℤ),
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 2, fun ε ↦ ε ^ 2, fun ε ↦ ε ^ 2, fun ε ↦ ε ^ 2, fun ε ↦ ε, fun ε ↦ ε,
    1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2,
    hBar, uBar, vBar, pBar, zBar, zBar, zBar, zBar, zBar, zBar, Λ1Bar, Λ2Bar,
    one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, two_pos, fun _ ↦ by norm_num,
    ?_, ?_, ?_⟩
  · intro tBar xBar ⟨hgt, hlt⟩; dsimp only [hBar, Λ1Bar, Λ2Bar] at hgt hlt ⊢; nlinarith
  · intro tBar; dsimp only [Λ1Bar, Λ2Bar]; rw [hdx1, hdx1]; constructor <;> norm_num
  · intro tBar
    have hflow : IsReducedLubricationFlow hBar uBar vBar pBar zBar zBar zBar zBar zBar zBar
        Λ1Bar Λ2Bar 1 1 1 1 1 2 1 1 1 2 tBar := by
      rw [IsReducedLubricationFlow_def]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x _ y _; simp [uBar, vBar, pBar]
      · intro x _; simp [hBar, uBar, vBar, pBar, zBar]
      · intro x _; simp [uBar, vBar, zBar]
      · rw [IsReducedTripleJunctionBC_def]; simp only [zBar, Λ1Bar, hdx1]; norm_num
      · rw [IsReducedTripleJunctionBC_def]; simp only [zBar, Λ2Bar, hdx1]; norm_num
      · dsimp only [hBar, Λ1Bar]; norm_num
      · dsimp only [hBar, Λ2Bar]; norm_num
    have hasymp := (isRescaledLubricationAsymptoticZero_iff_isReducedLubricationFlow one_ne_zero
      one_ne_zero hσ1e hbal hRe hpG tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds tendsto_const_nhds hb tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds ht2 ht2 ht2 ht0 ht0
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)).mpr hflow
    have hdt_eq : (fun x' ↦ dt1 hBar x' tBar) = fun _ ↦ 0 := by
      ext x'; simp [hBar]
    have hred := rescaledLubrication_to_smallSlipThinFilm (g := 1) (q := 1 / 2) one_ne_zero
      one_ne_zero one_ne_zero two_ne_zero (by norm_num) (by norm_num) hσ1e hbal hRe hpG
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds hb tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      ht2 ht2 ht2 ht0 ht0 hasymp
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
      (by dsimp only [Λ1Bar, Λ2Bar]; norm_num)
      (fun x ⟨hgt, hlt⟩ ↦ by dsimp only [hBar, Λ1Bar, Λ2Bar] at hgt hlt ⊢; nlinarith)
      (fun x _ ↦ by dsimp only [hBar]; fun_prop)
      (fun _ _ ↦ by dsimp only [zBar]; fun_prop)
      (fun _ _ ↦ by dsimp only [zBar]; fun_prop)
      (by dsimp only [zBar]; exact continuousOn_const)
      (by dsimp only [zBar]; exact continuousOn_const)
      (by rw [hdt_eq]; exact continuousOn_const)
      (fun _ _ _ _ ↦ differentiableAt_const _) (fun _ _ _ _ ↦ by dsimp only [uBar]; fun_prop)
      (fun _ _ _ _ ↦ by simpa [by1_def, by2_def, uBar] using hasDerivAt_const _ (0 : ℝ))
      (fun _ _ ↦ continuousOn_const) (fun _ _ _ _ ↦ differentiableAt_const _)
      (Eventually.of_forall fun _ ↦ by dsimp only [hBar, Λ1Bar]; norm_num)
      (Eventually.of_forall fun _ ↦ by dsimp only [hBar, Λ2Bar]; norm_num)
      (by dsimp only [hBar, Function.uncurry]; fun_prop)
      (by dsimp only [hBar, Function.uncurry]; fun_prop)
      (differentiableAt_const _) (differentiableAt_const _)
      (by dsimp only [Λ1Bar]; rw [hdx1]; norm_num)
      (by dsimp only [Λ2Bar]; rw [hdx1]; norm_num)
    exact ⟨hasymp, hflow, hred.2.1, hred.2.2.1, hred.2.2.2⟩

end Papers.arxiv_2112_12406

end
