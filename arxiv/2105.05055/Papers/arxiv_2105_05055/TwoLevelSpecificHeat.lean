module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05055.TwoLevelSusceptibility

import PaperLib.Analysis.Calculus.TaylorJet.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Commuting Thermal Fidelity Susceptibility and Two-Level Approximation Specific Heat

This module formalizes Section 5.2 (``, lines 644–677) of Białończyk,
Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains
at Finite Temperature: Exact Results*, New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`),
covering the commuting thermal fidelity $F(\beta_1 \mid \beta_2)$, the symmetric logarithmic
limit $-2 \lim_{\delta \to 0} \ln F(\beta - \delta/2 \mid \beta + \delta/2) / \delta^2 =
C_v(\beta) / (4\beta^2)$, the proportionality $C_v(\beta) = 4\beta^2 \xi(\beta)$, the operator
Uhlmann fidelity of `isingTLAGibbsDensity` at equal fields, the repaired gap-ratio thermal fidelity
formula alongside a counterexample to the literal exponent signs in line 664, and the TLA specific
heat $C_v(\beta, \Delta) = \frac{\beta^2 \Delta^2}{4}\mathrm{sech}^2(\beta\Delta/2)$ together with
its critical system-size-independent scaling form $x(\beta)^2 \mathrm{sech}^2(x(\beta))$.

## Main declarations

* `Papers.arxiv_2105_05055.partitionThermalFidelity`,
  `Papers.arxiv_2105_05055.partitionSpecificHeat`,
  `Papers.arxiv_2105_05055.partitionThermalFidelity_secondDeriv`,
  `Papers.arxiv_2105_05055.tendsto_neg_two_mul_log_partitionThermalFidelity_div_sq`,
  `Papers.arxiv_2105_05055.partitionSpecificHeat_eq_four_mul_sq_thermalSusceptibility`:
  commuting partition thermal fidelity, canonical specific heat $C_v(\beta) = \beta^2 (\ln Z)''$,
  symmetric logarithmic expansion, and the identity $C_v(\beta) = 4\beta^2 \xi(\beta)$.
* `Papers.arxiv_2105_05055.uhlmannFidelity_isingTLAGibbsDensity_same_field`,
  `Papers.arxiv_2105_05055.tlaThermalFidelity_eq_repaired`,
  `Papers.arxiv_2105_05055.tlaThermalFidelityLiteral`,
  `Papers.arxiv_2105_05055.tlaThermalFidelityLiteral_ne_partitionThermalFidelity`,
  `Papers.arxiv_2105_05055.tlaThermalFidelityLiteral_ne_uhlmannFidelity_isingTLAGibbsDensity`:
  equal-field Uhlmann fidelity of `isingTLAGibbsDensity`, repaired gap-ratio formula, and
  counterexamples to the literal exponent signs in line 664.
* `Papers.arxiv_2105_05055.tlaSpecificHeat`,
  `Papers.arxiv_2105_05055.partitionSpecificHeat_tlaPartitionFunction_eq`,
  `Papers.arxiv_2105_05055.tlaCriticalSpecificHeat`,
  `Papers.arxiv_2105_05055.tlaSpecificHeat_critical`,
  `Papers.arxiv_2105_05055.isingTLASpecificHeat_eq`,
  `Papers.arxiv_2105_05055.tlaCriticalSpecificHeat_scale_inv`: TLA specific heat, critical
  specific heat (``), callback-free evaluation for
  `isingTLAGibbsDensity`, and system-size independence along fixed $x(\beta)$.

## Source correspondence

* Section 5.2 (lines 645–650, 668): `partitionThermalFidelity`, `partitionSpecificHeat`,
  `partitionThermalFidelity_secondDeriv`, `log_partitionThermalFidelity_symm_secondDeriv`,
  `tendsto_neg_two_mul_log_partitionThermalFidelity_div_sq`,
  `tendsto_neg_two_mul_log_partitionThermalFidelity_div_sq_eq_specificHeat`,
  `partitionSpecificHeat_eq_four_mul_sq_thermalSusceptibility`.
* Section 5.2 (lines 658–665): `uhlmannFidelity_isingTLAGibbsDensity_same_field`,
  `tlaThermalFidelity_eq_repaired`, `uhlmannFidelity_isingTLAGibbsDensity_same_field_repaired`,
  `tlaThermalFidelityLiteral`, `tlaThermalFidelityLiteral_zero`,
  `tlaThermalFidelityLiteral_ne_one`, `tlaThermalFidelityLiteral_ne_partitionThermalFidelity`,
  `tlaThermalFidelityLiteral_ne_uhlmannFidelity_isingTLAGibbsDensity`.
* Section 5.2 (``, lines 668–675): `tlaSpecificHeat`,
  `partitionSpecificHeat_tlaPartitionFunction_eq`, `tlaCriticalSpecificHeat`,
  `tlaSpecificHeat_critical`, `isingTLASpecificHeat_eq`, `isingTLASpecificHeat_one`,
  `tlaCriticalSpecificHeat_scale_inv`.

## Formalization Notes

* In Section 5.2 (line 664), the gap-ratio expansion of
  $F_{\mathrm{TLA}}(\beta, g \mid \beta + \delta, g) =
  Z_{\mathrm{TLA}}(\beta + \delta/2, g) /
  \sqrt{Z_{\mathrm{TLA}}(\beta, g)\, Z_{\mathrm{TLA}}(\beta + \delta, g)}$ is printed as
  $\frac{1 + e^{(-\beta + \delta/2)\Delta(g)}}{\sqrt{1 + e^{-\beta\Delta(g)}}
  \sqrt{1 + e^{(\beta + \delta)\Delta(g)}}}$ (`tlaThermalFidelityLiteral`). At $\delta = 0$, this
  expression evaluates to $e^{-\beta\Delta(g)/2}$ (`tlaThermalFidelityLiteral_zero`), which differs
  from $1$ whenever $\beta\Delta(g) \ne 0$ (`tlaThermalFidelityLiteral_ne_one`,
  `tlaThermalFidelityLiteral_ne_partitionThermalFidelity`) and in particular fails to equal
  `uhlmannFidelity (isingTLAGibbsDensity 1 1 1) (isingTLAGibbsDensity 1 1 1)` on the two-spin
  critical Ising chain (`tlaThermalFidelityLiteral_ne_uhlmannFidelity_isingTLAGibbsDensity`).
  Factoring $e^{-(\beta + \delta/2)E_0^+(g)}$ from numerator and denominator yields the repaired
  exponents $-(\beta + \delta/2)\Delta(g)$ and $-(\beta + \delta)\Delta(g)$
  (`tlaThermalFidelity_eq_repaired`, `uhlmannFidelity_isingTLAGibbsDensity_same_field_repaired`),
  which also produces the printed specific heat formula in line 669 (`isingTLASpecificHeat_eq`).
-/

public section
noncomputable section

open Asymptotics Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2105_05055

/-! ### 1. Commuting Thermal Fidelity, Symmetric Log Limit, and Specific Heat Proportionality -/

section CommutingThermalFidelity

/-- Commuting Gibbs Uhlmann fidelity in terms of a partition function $Z(\beta)$:
$F(\beta_1 \mid \beta_2) =
Z\!\left(\frac{\beta_1 + \beta_2}{2}\right) / \sqrt{Z(\beta_1) Z(\beta_2)}$. -/
def partitionThermalFidelity (Z : ℝ → ℝ) (β₁ β₂ : ℝ) : ℝ :=
  Z ((β₁ + β₂) / 2) / Real.sqrt (Z β₁ * Z β₂)

/-- Definitional expansion of `partitionThermalFidelity`. -/
theorem partitionThermalFidelity_def (Z : ℝ → ℝ) (β₁ β₂ : ℝ) :
    partitionThermalFidelity Z β₁ β₂ = Z ((β₁ + β₂) / 2) / Real.sqrt (Z β₁ * Z β₂) := by rfl

/-- At equal inverse temperatures $\beta_1 = \beta_2 = \beta$ with $Z(\beta) > 0$,
`partitionThermalFidelity Z β β = 1`. -/
@[simp]
theorem partitionThermalFidelity_self {Z : ℝ → ℝ} {β : ℝ} (hZ : 0 < Z β) :
    partitionThermalFidelity Z β β = 1 := by
  rw [partitionThermalFidelity_def]
  have havg : (β + β) / 2 = β := by ring
  rw [havg, Real.sqrt_mul_self hZ.le, div_self hZ.ne']

/-- Exchange symmetry of `partitionThermalFidelity`. -/
theorem partitionThermalFidelity_symm (Z : ℝ → ℝ) (β₁ β₂ : ℝ) :
    partitionThermalFidelity Z β₁ β₂ = partitionThermalFidelity Z β₂ β₁ := by
  rw [partitionThermalFidelity_def, partitionThermalFidelity_def, add_comm β₁ β₂,
    mul_comm (Z β₁) (Z β₂)]

/-- Canonical specific heat $C_v(\beta) = \beta^2 \frac{d^2}{d\beta^2} \ln Z(\beta)$ associated
with a partition function $Z : \mathbb{R} \to \mathbb{R}$. -/
def partitionSpecificHeat (Z : ℝ → ℝ) (β : ℝ) : ℝ :=
  β ^ 2 * deriv (deriv (fun b ↦ Real.log (Z b))) β

/-- Definitional expansion of `partitionSpecificHeat`. -/
theorem partitionSpecificHeat_def (Z : ℝ → ℝ) (β : ℝ) :
    partitionSpecificHeat Z β = β ^ 2 * deriv (deriv (fun b ↦ Real.log (Z b))) β := by rfl

/-- Exact relation between the commuting thermal fidelity susceptibility and the curvature of
$\ln Z(\beta)$: for any strictly positive partition function `Z : ℝ → ℝ` that is $C^2$ at `β`,
$-\left.\frac{d^2}{d\delta^2} F(\beta \mid \beta + \delta)\right|_{\delta = 0} =
\frac{1}{4}\frac{d^2}{d\beta^2} \ln Z(\beta)$. -/
theorem partitionThermalFidelity_secondDeriv {Z : ℝ → ℝ} {β : ℝ}
    (hZ_pos : ∀ b, 0 < Z b) (hZ_diff : ContDiffAt ℝ 2 Z β) :
    -deriv (deriv (fun δ ↦ partitionThermalFidelity Z β (β + δ))) 0 =
      (1 / 4 : ℝ) * deriv (deriv (fun b ↦ Real.log (Z b))) β := by
  let L : ℝ → ℝ := fun b ↦ Real.log (Z b)
  let φ : ℝ → ℝ := fun δ ↦ L (β + δ / 2) - (L β + L (β + δ)) / 2
  have hfun : (fun δ ↦ partitionThermalFidelity Z β (β + δ)) = fun δ ↦ Real.exp (φ δ) := by
    ext δ
    rw [partitionThermalFidelity_def]
    have h1 : Z ((β + (β + δ)) / 2) = Real.exp (L (β + δ / 2)) := by
      rw [Real.exp_log (hZ_pos _)]; congr 1; ring
    have h2 : Z β * Z (β + δ) = Real.exp ((L β + L (β + δ)) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have harg : (2 : ℕ) * ((L β + L (β + δ)) / 2) = L β + L (β + δ) := by ring
      rw [harg, Real.exp_add, Real.exp_log (hZ_pos _), Real.exp_log (hZ_pos _)]
    rw [h1, h2, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_sub]
  rw [hfun]
  have hL_cd : ContDiffAt ℝ 2 L β := hZ_diff.log (hZ_pos β).ne'
  have hL_ev : ∀ᶠ b in 𝓝 β, DifferentiableAt ℝ L b :=
    (hL_cd.eventually (by simp)).mono fun b hb ↦ hb.differentiableAt (by norm_num)
  have ht1 : Filter.Tendsto (fun δ : ℝ ↦ β + δ / 2) (𝓝 0) (𝓝 β) := by
    simpa using (show Continuous fun δ : ℝ ↦ β + δ / 2 by fun_prop).tendsto 0
  have ht2 : Filter.Tendsto (fun δ : ℝ ↦ β + δ) (𝓝 0) (𝓝 β) := by
    simpa using (show Continuous fun δ : ℝ ↦ β + δ by fun_prop).tendsto 0
  have hdev1 : ∀ᶠ δ in 𝓝 (0 : ℝ), DifferentiableAt ℝ L (β + δ / 2) := ht1.eventually hL_ev
  have hdev2 : ∀ᶠ δ in 𝓝 (0 : ℝ), DifferentiableAt ℝ L (β + δ) := ht2.eventually hL_ev
  have hshift_half (δ : ℝ) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (β + δ / 2)) :
      HasDerivAt (fun t ↦ f (β + t / 2)) ((1 / 2 : ℝ) * f') δ := by
    have ha : HasDerivAt (fun t : ℝ ↦ β + t / 2) (1 / 2 : ℝ) δ :=
      ((hasDerivAt_id' δ).div_const 2).const_add β
    simpa [Function.comp_def, mul_comm] using hf.scomp δ ha
  have hshift_one (δ : ℝ) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (β + δ)) :
      HasDerivAt (fun t ↦ f (β + t)) f' δ := by
    have ha : HasDerivAt (fun t : ℝ ↦ β + t) 1 δ := (hasDerivAt_id' δ).const_add β
    simpa [Function.comp_def] using hf.scomp δ ha
  let g : ℝ → ℝ := fun δ ↦
    ((1 / 2 : ℝ) * deriv L (β + δ / 2) - (1 / 2 : ℝ) * deriv L (β + δ)) * Real.exp (φ δ)
  have hderiv_ev : ∀ᶠ δ in 𝓝 (0 : ℝ), HasDerivAt (fun t ↦ Real.exp (φ t)) (g δ) δ := by
    filter_upwards [hdev1, hdev2] with δ h1 h2
    have hd1 : HasDerivAt (fun t ↦ L (β + t / 2)) ((1 / 2 : ℝ) * deriv L (β + δ / 2)) δ :=
      hshift_half δ h1.hasDerivAt
    have hd2 : HasDerivAt (fun t ↦ (L β + L (β + t)) / 2)
        ((1 / 2 : ℝ) * deriv L (β + δ)) δ := by
      convert ((hshift_one δ h2.hasDerivAt).const_add (L β)).div_const 2 using 1
      ring
    exact (hd1.fun_sub hd2).exp.congr_deriv (by dsimp only [g, φ]; ring)
  have hd_eq : deriv (fun δ ↦ Real.exp (φ δ)) =ᶠ[𝓝 0] g := hderiv_ev.mono fun _ hδ ↦ hδ.deriv
  rw [hd_eq.deriv_eq]
  have hL1 : DifferentiableAt ℝ L β := hL_cd.differentiableAt (by norm_num)
  have hL2 : DifferentiableAt ℝ (deriv L) β :=
    (hL_cd.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hd_g1 : HasDerivAt (fun δ ↦ deriv L (β + δ / 2)) ((1 / 2 : ℝ) * deriv (deriv L) β) 0 :=
    hshift_half 0 (f := deriv L) (by simpa only [zero_div, add_zero] using hL2.hasDerivAt)
  have hd_g2 : HasDerivAt (fun δ ↦ deriv L (β + δ)) (deriv (deriv L) β) 0 :=
    hshift_one 0 (f := deriv L) (by simpa only [add_zero] using hL2.hasDerivAt)
  have hd_factor : HasDerivAt
      (fun δ ↦ (1 / 2 : ℝ) * deriv L (β + δ / 2) - (1 / 2 : ℝ) * deriv L (β + δ))
      ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * deriv (deriv L) β) - (1 / 2 : ℝ) * deriv (deriv L) β) 0 :=
    (hd_g1.const_mul (1 / 2 : ℝ)).fun_sub (hd_g2.const_mul (1 / 2 : ℝ))
  have hd_exp0 : HasDerivAt (fun δ ↦ Real.exp (φ δ)) (g 0) 0 := by
    have h1 : HasDerivAt (fun t ↦ L (β + t / 2)) ((1 / 2 : ℝ) * deriv L β) 0 :=
      hshift_half 0 (f := L) (by simpa only [zero_div, add_zero] using hL1.hasDerivAt)
    have h2 : HasDerivAt (fun t ↦ (L β + L (β + t)) / 2) ((1 / 2 : ℝ) * deriv L β) 0 := by
      convert ((hshift_one 0 (f := L) (by simpa only [add_zero] using hL1.hasDerivAt)).const_add
        (L β)).div_const 2 using 1
      ring
    exact (h1.fun_sub h2).exp.congr_deriv (by dsimp only [g, φ]; ring)
  have hmul_d := hd_factor.fun_mul hd_exp0
  change HasDerivAt g _ 0 at hmul_d
  rw [hmul_d.deriv]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hf0 : (1 / 2 : ℝ) * deriv L (β + 0 / 2) - (1 / 2 : ℝ) * deriv L (β + 0) = 0 := by simp
  rw [hf0, hφ0, Real.exp_zero]
  ring

private lemma log_partitionThermalFidelity_symm_eq {Z : ℝ → ℝ} (hZ_pos : ∀ b, 0 < Z b)
    (β δ : ℝ) :
    Real.log (partitionThermalFidelity Z (β - δ / 2) (β + δ / 2)) =
      Real.log (Z β) - (Real.log (Z (β - δ / 2)) + Real.log (Z (β + δ / 2))) / 2 := by
  rw [partitionThermalFidelity_def]
  have havg : ((β - δ / 2) + (β + δ / 2)) / 2 = β := by ring
  rw [havg, Real.log_div (hZ_pos _).ne' (Real.sqrt_ne_zero'.mpr (mul_pos (hZ_pos _) (hZ_pos _))),
    Real.log_sqrt (mul_pos (hZ_pos _) (hZ_pos _)).le, Real.log_mul (hZ_pos _).ne' (hZ_pos _).ne']

/-- Symmetric log-fidelity second derivative:
$-\left.\frac{d^2}{d\delta^2} \ln F(\beta - \delta/2 \mid \beta + \delta/2)\right|_{\delta = 0}
= \frac{1}{4}\frac{d^2}{d\beta^2} \ln Z(\beta)$. -/
theorem log_partitionThermalFidelity_symm_secondDeriv {Z : ℝ → ℝ} {β : ℝ}
    (hZ_pos : ∀ b, 0 < Z b) (hZ_diff : ContDiffAt ℝ 2 Z β) :
    -deriv (deriv (fun δ ↦
        Real.log (partitionThermalFidelity Z (β - δ / 2) (β + δ / 2)))) 0 =
      (1 / 4 : ℝ) * deriv (deriv (fun b ↦ Real.log (Z b))) β := by
  let L : ℝ → ℝ := fun b ↦ Real.log (Z b)
  simp_rw [log_partitionThermalFidelity_symm_eq hZ_pos]
  change -deriv (deriv (fun δ ↦ L β - (L (β - δ / 2) + L (β + δ / 2)) / 2)) 0 =
    (1 / 4 : ℝ) * deriv (deriv L) β
  have hL_cd : ContDiffAt ℝ 2 L β := hZ_diff.log (hZ_pos β).ne'
  have hL_ev : ∀ᶠ b in 𝓝 β, DifferentiableAt ℝ L b :=
    (hL_cd.eventually (by simp)).mono fun b hb ↦ hb.differentiableAt (by norm_num)
  have htm : Filter.Tendsto (fun δ : ℝ ↦ β - δ / 2) (𝓝 0) (𝓝 β) := by
    simpa using (show Continuous fun δ : ℝ ↦ β - δ / 2 by fun_prop).tendsto 0
  have htp : Filter.Tendsto (fun δ : ℝ ↦ β + δ / 2) (𝓝 0) (𝓝 β) := by
    simpa using (show Continuous fun δ : ℝ ↦ β + δ / 2 by fun_prop).tendsto 0
  have hdevm : ∀ᶠ δ in 𝓝 (0 : ℝ), DifferentiableAt ℝ L (β - δ / 2) := htm.eventually hL_ev
  have hdevp : ∀ᶠ δ in 𝓝 (0 : ℝ), DifferentiableAt ℝ L (β + δ / 2) := htp.eventually hL_ev
  have hshift_m (δ : ℝ) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (β - δ / 2)) :
      HasDerivAt (fun t ↦ f (β - t / 2)) (-(1 / 2 : ℝ) * f') δ := by
    have ha : HasDerivAt (fun t : ℝ ↦ β - t / 2) (-(1 / 2 : ℝ)) δ := by
      simpa [zero_sub] using ((hasDerivAt_id' δ).div_const 2).const_sub β
    simpa [Function.comp_def, mul_comm] using hf.scomp δ ha
  have hshift_p (δ : ℝ) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (β + δ / 2)) :
      HasDerivAt (fun t ↦ f (β + t / 2)) ((1 / 2 : ℝ) * f') δ := by
    have ha : HasDerivAt (fun t : ℝ ↦ β + t / 2) (1 / 2 : ℝ) δ :=
      ((hasDerivAt_id' δ).div_const 2).const_add β
    simpa [Function.comp_def, mul_comm] using hf.scomp δ ha
  let g : ℝ → ℝ := fun δ ↦ (1 / 4 : ℝ) * deriv L (β - δ / 2) - (1 / 4 : ℝ) * deriv L (β + δ / 2)
  have hderiv_ev : ∀ᶠ δ in 𝓝 (0 : ℝ),
      HasDerivAt (fun t ↦ L β - (L (β - t / 2) + L (β + t / 2)) / 2) (g δ) δ := by
    filter_upwards [hdevm, hdevp] with δ hm hp
    convert ((hshift_m δ hm.hasDerivAt).fun_add (hshift_p δ hp.hasDerivAt)).div_const 2
      |>.const_sub (L β) using 1
    dsimp only [g]
    ring
  have hd_eq : deriv (fun δ ↦ L β - (L (β - δ / 2) + L (β + δ / 2)) / 2) =ᶠ[𝓝 0] g :=
    hderiv_ev.mono fun _ hδ ↦ hδ.deriv
  rw [hd_eq.deriv_eq]
  have hL2 : DifferentiableAt ℝ (deriv L) β :=
    (hL_cd.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hm0 := (hshift_m 0 (f := deriv L)
    (by simpa only [zero_div, sub_zero] using hL2.hasDerivAt)).const_mul (1 / 4 : ℝ)
  have hp0 := (hshift_p 0 (f := deriv L)
    (by simpa only [zero_div, add_zero] using hL2.hasDerivAt)).const_mul (1 / 4 : ℝ)
  rw [(hm0.fun_sub hp0).deriv]
  ring

/-- Symmetric logarithmic expansion of the commuting thermal fidelity (Section 5.2, line 648):
$-2 \lim_{\delta \to 0} \frac{\ln F(\beta - \delta/2 \mid \beta + \delta/2)}{\delta^2} =
\frac{1}{4}\frac{d^2}{d\beta^2}\ln Z(\beta)$. -/
theorem tendsto_neg_two_mul_log_partitionThermalFidelity_div_sq
    {Z : ℝ → ℝ} {β : ℝ} (hZ_pos : ∀ b, 0 < Z b) (hZ_diff : ContDiffAt ℝ 2 Z β) :
    Filter.Tendsto
      (fun δ : ℝ ↦ -2 * Real.log (partitionThermalFidelity Z (β - δ / 2) (β + δ / 2)) / δ ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((1 / 4 : ℝ) * deriv (deriv (fun b ↦ Real.log (Z b))) β)) := by
  let L : ℝ → ℝ := fun b ↦ Real.log (Z b)
  let c : ℝ := (1 / 4 : ℝ) * deriv (deriv L) β
  have hL_cd : ContDiffAt ℝ 2 L β := hZ_diff.log (hZ_pos β).ne'
  have ho := TaylorJet.contDiffAt_taylor_isLittleO_univ (n := 2) hL_cd
  have htm : Filter.Tendsto (fun δ : ℝ ↦ β - δ / 2) (𝓝 0) (𝓝 β) := by
    simpa using (show Continuous fun δ : ℝ ↦ β - δ / 2 by fun_prop).tendsto 0
  have htp : Filter.Tendsto (fun δ : ℝ ↦ β + δ / 2) (𝓝 0) (𝓝 β) := by
    simpa using (show Continuous fun δ : ℝ ↦ β + δ / 2 by fun_prop).tendsto 0
  have hbig_m : (fun δ : ℝ ↦ ((β - δ / 2) - β) ^ 2) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) :=
    (Asymptotics.isBigO_const_mul_self (1 / 4 : ℝ) (fun δ : ℝ ↦ δ ^ 2) (𝓝 0)).congr_left
      fun δ ↦ by ring
  have hbig_p : (fun δ : ℝ ↦ ((β + δ / 2) - β) ^ 2) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) :=
    (Asymptotics.isBigO_const_mul_self (1 / 4 : ℝ) (fun δ : ℝ ↦ δ ^ 2) (𝓝 0)).congr_left
      fun δ ↦ by ring
  have hom := (ho.comp_tendsto htm).trans_isBigO hbig_m
  have hop := (ho.comp_tendsto htp).trans_isBigO hbig_p
  have hsum : (fun δ : ℝ ↦
      -2 * Real.log (partitionThermalFidelity Z (β - δ / 2) (β + δ / 2)) - c * δ ^ 2) =o[𝓝 0]
      (fun δ : ℝ ↦ δ ^ 2) := by
    refine (hom.add hop).congr' (Filter.Eventually.of_forall fun δ ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only [Function.comp_def]
    rw [TauCeti.taylorWithinEval_univ_two, TauCeti.taylorWithinEval_univ_two,
      log_partitionThermalFidelity_symm_eq hZ_pos]
    dsimp only [L, c]
    ring
  have hdiv : Filter.Tendsto
      (fun δ : ℝ ↦
        (-2 * Real.log (partitionThermalFidelity Z (β - δ / 2) (β + δ / 2)) - c * δ ^ 2) /
          δ ^ 2 + c)
      (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
    simpa [zero_add] using
      ((hsum.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero).add (tendsto_const_nhds (x := c))
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hsq : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  rw [sub_div, mul_div_cancel_right₀ c hsq, sub_add_cancel]

/-- Specific-heat / thermal-fidelity-susceptibility proportionality identity
$C_v(\beta) = 4 \beta^2 \xi(\beta)$. -/
theorem partitionSpecificHeat_eq_four_mul_sq_thermalSusceptibility
    {Z : ℝ → ℝ} {β : ℝ} (g : ℝ) (hZ_pos : ∀ b, 0 < Z b) (hZ_diff : ContDiffAt ℝ 2 Z β) :
    partitionSpecificHeat Z β =
      4 * β ^ 2 * thermalFidelitySusceptibility
        (fun β₁ _ β₂ _ ↦ partitionThermalFidelity Z β₁ β₂) β g := by
  rw [thermalFidelitySusceptibility_def, partitionThermalFidelity_secondDeriv hZ_pos hZ_diff,
    partitionSpecificHeat_def]
  ring

/-- Symmetric logarithmic limit expressed in terms of `partitionSpecificHeat` for $\beta \ne 0$:
$-2 \lim_{\delta \to 0} \frac{\ln F(\beta - \delta/2 \mid \beta + \delta/2)}{\delta^2} =
\frac{C_v(\beta)}{4\beta^2}$. -/
theorem tendsto_neg_two_mul_log_partitionThermalFidelity_div_sq_eq_specificHeat
    {Z : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0) (hZ_pos : ∀ b, 0 < Z b) (hZ_diff : ContDiffAt ℝ 2 Z β) :
    Filter.Tendsto
      (fun δ : ℝ ↦ -2 * Real.log (partitionThermalFidelity Z (β - δ / 2) (β + δ / 2)) / δ ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (partitionSpecificHeat Z β / (4 * β ^ 2))) := by
  have hlim := tendsto_neg_two_mul_log_partitionThermalFidelity_div_sq hZ_pos hZ_diff
  have hrhs : (1 / 4 : ℝ) * deriv (deriv (fun b ↦ Real.log (Z b))) β =
      partitionSpecificHeat Z β / (4 * β ^ 2) := by
    rw [partitionSpecificHeat_def]
    have hsq : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
    field_simp [hsq]
  rwa [hrhs] at hlim

end CommutingThermalFidelity

/-! ### 2. Equal-Field Uhlmann Fidelity of `isingTLAGibbsDensity` and Line 664 Erratum -/

section IsingTLAThermalFidelity

/-- Operator-theoretic Uhlmann fidelity between two Ising TLA Gibbs density matrices at the same
transverse field $g$ and inverse temperatures $\beta_1, \beta_2$ equals `partitionThermalFidelity`
of `isingTLAPartitionFunction` (Section 5.2, line 659). -/
theorem uhlmannFidelity_isingTLAGibbsDensity_same_field (m : ℕ) (β₁ β₂ g : ℝ) :
    uhlmannFidelity (isingTLAGibbsDensity m β₁ g) (isingTLAGibbsDensity m β₂ g) =
      partitionThermalFidelity (fun b ↦ isingTLAPartitionFunction m b g) β₁ β₂ := by
  rw [uhlmannFidelity_isingTLAGibbsDensity, isingPosGroundOverlap_self, isingNegGroundOverlap_self,
    mul_one, mul_one, partitionThermalFidelity_def]
  set Z₁ := isingTLAPartitionFunction m β₁ g
  set Z₂ := isingTLAPartitionFunction m β₂ g
  have hZ12_nonneg : 0 ≤ Z₁ * Z₂ :=
    mul_nonneg (isingTLAPartitionFunction_pos m β₁ g).le (isingTLAPartitionFunction_pos m β₂ g).le
  have hbranch (E : ℝ) :
      Real.sqrt ((Real.exp (-β₁ * E) / Z₁) * (Real.exp (-β₂ * E) / Z₂)) =
        Real.exp (-((β₁ + β₂) / 2) * E) / Real.sqrt (Z₁ * Z₂) := by
    have hsq : Real.exp (-((β₁ + β₂) / 2) * E) ^ 2 =
        Real.exp (-β₁ * E) * Real.exp (-β₂ * E) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [div_mul_div_comm, ← hsq, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (Real.exp_pos _).le]
  rw [hbranch (posGroundEnergy m 1 g), hbranch (negGroundEnergy m 1 g), ← add_div,
    ← tlaPartitionFunction_def, ← isingTLAPartitionFunction_def]

/-- Repaired gap-ratio formula for the TLA commuting thermal fidelity:
$F_{\mathrm{TLA}}(\beta \mid \beta + \delta) = \frac{1 + e^{-(\beta + \delta/2)\Delta}}
{\sqrt{1 + e^{-\beta\Delta}}\sqrt{1 + e^{-(\beta + \delta)\Delta}}}$ for
$\Delta = E_{\mathrm{neg}} - E_{\mathrm{pos}}$. -/
theorem tlaThermalFidelity_eq_repaired (β δ Epos Eneg : ℝ) :
    partitionThermalFidelity (fun b ↦ tlaPartitionFunction b Epos Eneg) β (β + δ) =
      (1 + Real.exp (-(β + δ / 2) * (Eneg - Epos))) /
        (Real.sqrt (1 + Real.exp (-β * (Eneg - Epos))) *
          Real.sqrt (1 + Real.exp (-(β + δ) * (Eneg - Epos)))) := by
  rw [partitionThermalFidelity_def, tlaPartitionFunction_def, tlaPartitionFunction_def,
    tlaPartitionFunction_def]
  have havg : (β + (β + δ)) / 2 = β + δ / 2 := by ring
  rw [havg]
  have hfac (b : ℝ) : Real.exp (-b * Epos) + Real.exp (-b * Eneg) =
      Real.exp (-b * Epos) * (1 + Real.exp (-b * (Eneg - Epos))) := by
    rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
  rw [hfac (β + δ / 2), hfac β, hfac (β + δ),
    Real.sqrt_mul (mul_nonneg (Real.exp_pos _).le (by positivity)),
    Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul (Real.exp_pos _).le]
  have hsqrt_prod :
      Real.sqrt (Real.exp (-β * Epos)) * Real.sqrt (Real.exp (-(β + δ) * Epos)) =
        Real.exp (-(β + δ / 2) * Epos) := by
    have hsq : Real.exp (-(β + δ / 2) * Epos) ^ 2 =
        Real.exp (-β * Epos) * Real.exp (-(β + δ) * Epos) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [← Real.sqrt_mul (Real.exp_pos _).le, ← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hexp_ne : Real.exp (-(β + δ / 2) * Epos) ≠ 0 := (Real.exp_pos _).ne'
  calc
    (Real.exp (-(β + δ / 2) * Epos) * (1 + Real.exp (-(β + δ / 2) * (Eneg - Epos)))) /
        (Real.sqrt (Real.exp (-β * Epos)) * Real.sqrt (1 + Real.exp (-β * (Eneg - Epos))) *
          (Real.sqrt (Real.exp (-(β + δ) * Epos)) *
            Real.sqrt (1 + Real.exp (-(β + δ) * (Eneg - Epos)))))
      = (Real.exp (-(β + δ / 2) * Epos) * (1 + Real.exp (-(β + δ / 2) * (Eneg - Epos)))) /
          (Real.exp (-(β + δ / 2) * Epos) *
            (Real.sqrt (1 + Real.exp (-β * (Eneg - Epos))) *
              Real.sqrt (1 + Real.exp (-(β + δ) * (Eneg - Epos))))) := by
        congr 1; rw [← hsqrt_prod]; ring
    _ = (1 + Real.exp (-(β + δ / 2) * (Eneg - Epos))) /
          (Real.sqrt (1 + Real.exp (-β * (Eneg - Epos))) *
            Real.sqrt (1 + Real.exp (-(β + δ) * (Eneg - Epos)))) := by
        rw [mul_div_mul_left _ _ hexp_ne]

/-- Repaired gap-ratio formula for the equal-field operator Uhlmann fidelity of
`isingTLAGibbsDensity`. -/
theorem uhlmannFidelity_isingTLAGibbsDensity_same_field_repaired (m : ℕ) (β δ g : ℝ) :
    uhlmannFidelity (isingTLAGibbsDensity m β g) (isingTLAGibbsDensity m (β + δ) g) =
      (1 + Real.exp (-(β + δ / 2) * isingSymmetryGap m g)) /
        (Real.sqrt (1 + Real.exp (-β * isingSymmetryGap m g)) *
          Real.sqrt (1 + Real.exp (-(β + δ) * isingSymmetryGap m g))) := by
  rw [uhlmannFidelity_isingTLAGibbsDensity_same_field,
    show (fun b ↦ isingTLAPartitionFunction m b g) =
      fun b ↦ tlaPartitionFunction b (posGroundEnergy m 1 g) (negGroundEnergy m 1 g) from
      funext fun b ↦ isingTLAPartitionFunction_def m b g,
    tlaThermalFidelity_eq_repaired, ← isingSymmetryGap_def]

/-- Literal expression printed for $F_{\mathrm{TLA}}(\beta, g \mid \beta + \delta, g)$ in
Section 5.2 (line 664), carrying the sign typos $(-\beta + \delta / 2)\Delta$ and
$+(\beta + \delta)\Delta$. -/
def tlaThermalFidelityLiteral (β δ Δ : ℝ) : ℝ :=
  (1 + Real.exp ((-β + δ / 2) * Δ)) /
    (Real.sqrt (1 + Real.exp (-β * Δ)) * Real.sqrt (1 + Real.exp ((β + δ) * Δ)))

/-- Definitional expansion of `tlaThermalFidelityLiteral`. -/
theorem tlaThermalFidelityLiteral_def (β δ Δ : ℝ) :
    tlaThermalFidelityLiteral β δ Δ =
      (1 + Real.exp ((-β + δ / 2) * Δ)) /
        (Real.sqrt (1 + Real.exp (-β * Δ)) * Real.sqrt (1 + Real.exp ((β + δ) * Δ))) := by rfl

/-- At `δ = 0`, `tlaThermalFidelityLiteral β 0 Δ` evaluates to $\exp(-\beta\Delta / 2)$. -/
theorem tlaThermalFidelityLiteral_zero (β Δ : ℝ) :
    tlaThermalFidelityLiteral β 0 Δ = Real.exp (-β * Δ / 2) := by
  rw [tlaThermalFidelityLiteral_def]
  have h1 : (-β + 0 / 2) * Δ = -β * Δ := by ring
  have h2 : (β + 0) * Δ = β * Δ := by ring
  rw [h1, h2]
  have hp : 0 < 1 + Real.exp (-β * Δ) := by positivity
  have hfactor : 1 + Real.exp (β * Δ) = Real.exp (β * Δ) * (1 + Real.exp (-β * Δ)) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    have hzero : β * Δ + -β * Δ = 0 := by ring
    rw [hzero, Real.exp_zero, add_comm]
  rw [hfactor, Real.sqrt_mul (Real.exp_pos _).le]
  have hsq : Real.sqrt (1 + Real.exp (-β * Δ)) ^ 2 = 1 + Real.exp (-β * Δ) := Real.sq_sqrt hp.le
  have hsqrt_exp : Real.sqrt (Real.exp (β * Δ)) = Real.exp (β * Δ / 2) := by
    have hs : Real.exp (β * Δ / 2) ^ 2 = Real.exp (β * Δ) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hs, Real.sqrt_sq (Real.exp_pos _).le]
  have hsq_pos : Real.sqrt (1 + Real.exp (-β * Δ)) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hexp_pos : Real.exp (β * Δ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_neg : Real.exp (-β * Δ / 2) = (Real.exp (β * Δ / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hsqrt_exp, hexp_neg]
  simp only [neg_mul] at hsq ⊢
  rw [show Real.sqrt (1 + Real.exp (-(β * Δ))) *
      (Real.exp (β * Δ / 2) * Real.sqrt (1 + Real.exp (-(β * Δ)))) =
      Real.exp (β * Δ / 2) * Real.sqrt (1 + Real.exp (-(β * Δ))) ^ 2 by ring, hsq]
  field_simp

/-- Whenever $\beta\Delta \ne 0$, the literal expression from line 664 at $\delta = 0$ does not
equal `1`. -/
theorem tlaThermalFidelityLiteral_ne_one {β Δ : ℝ} (hβΔ : β * Δ ≠ 0) :
    tlaThermalFidelityLiteral β 0 Δ ≠ 1 := by
  rw [tlaThermalFidelityLiteral_zero, ne_eq, Real.exp_eq_one_iff]
  intro h
  exact hβΔ (by linarith)

/-- Counterexample showing that `tlaThermalFidelityLiteral` disagrees with
`partitionThermalFidelity (fun b ↦ tlaPartitionFunction b Epos Eneg) β (β + 0)` whenever
$\beta (E_{\mathrm{neg}} - E_{\mathrm{pos}}) \ne 0$. -/
theorem tlaThermalFidelityLiteral_ne_partitionThermalFidelity {β Epos Eneg : ℝ}
    (hβΔ : β * (Eneg - Epos) ≠ 0) :
    tlaThermalFidelityLiteral β 0 (Eneg - Epos) ≠
      partitionThermalFidelity (fun b ↦ tlaPartitionFunction b Epos Eneg) β (β + 0) := by
  rw [add_zero, partitionThermalFidelity_self (Z := fun b ↦ tlaPartitionFunction b Epos Eneg)
    (tlaPartitionFunction_pos β Epos Eneg)]
  exact tlaThermalFidelityLiteral_ne_one hβΔ

/-- Concrete counterexample on the genuine rank-2 Ising TLA Gibbs density matrix ($m = 1$, $N = 2$
spins, $\beta = 1$, $g = 1$, $\delta = 0$): the literal expression of line 664 disagrees with
`uhlmannFidelity (isingTLAGibbsDensity 1 1 1) (isingTLAGibbsDensity 1 1 1)`. -/
theorem tlaThermalFidelityLiteral_ne_uhlmannFidelity_isingTLAGibbsDensity :
    tlaThermalFidelityLiteral 1 0 (isingSymmetryGap 1 1) ≠
      uhlmannFidelity (isingTLAGibbsDensity 1 1 1) (isingTLAGibbsDensity 1 1 1) := by
  rw [uhlmannFidelity_self_of_isDensityMatrix (isDensityMatrix_isingTLAGibbsDensity 1 1 1)]
  have hpos : 0 < isingSymmetryGap 1 1 := isingSymmetryGap_one_pos 1 (by norm_num)
  exact tlaThermalFidelityLiteral_ne_one (by linarith)

end IsingTLAThermalFidelity

/-! ### 3. TLA Specific Heat, Critical Formula, and System-Size Independence -/

section TLASpecificHeat

/-- Two-Level Approximation specific heat
$C_v(\beta, \Delta) = \frac{\beta^2 \Delta^2}{4}\mathrm{sech}^2\!\left(\frac{\beta\Delta}{2}\right)$
(Section 5.2, line 669). -/
def tlaSpecificHeat (β Δ : ℝ) : ℝ :=
  (β ^ 2 * Δ ^ 2 / 4) / Real.cosh (β * Δ / 2) ^ 2

/-- Definitional expansion of `tlaSpecificHeat`. -/
theorem tlaSpecificHeat_def (β Δ : ℝ) :
    tlaSpecificHeat β Δ = (β ^ 2 * Δ ^ 2 / 4) / Real.cosh (β * Δ / 2) ^ 2 := by rfl

/-- Exact evaluation of `partitionSpecificHeat` for `tlaPartitionFunction b Epos Eneg`:
$C_v(\beta) = \frac{\beta^2 \Delta^2}{4}\mathrm{sech}^2\!\left(\frac{\beta\Delta}{2}\right)$ for
$\Delta = E_{\mathrm{neg}} - E_{\mathrm{pos}}$. -/
theorem partitionSpecificHeat_tlaPartitionFunction_eq (β Epos Eneg : ℝ) :
    partitionSpecificHeat (fun b ↦ tlaPartitionFunction b Epos Eneg) β =
      tlaSpecificHeat β (Eneg - Epos) := by
  let Z : ℝ → ℝ := fun b ↦ tlaPartitionFunction b Epos Eneg
  let Δ : ℝ := Eneg - Epos
  have hZ_pos : ∀ b, 0 < Z b := fun b ↦ tlaPartitionFunction_pos b Epos Eneg
  rw [partitionSpecificHeat_def, tlaSpecificHeat_def]
  change β ^ 2 * deriv (deriv (fun b ↦ Real.log (Z b))) β =
    (β ^ 2 * Δ ^ 2 / 4) / Real.cosh (β * Δ / 2) ^ 2
  have hL1 : ∀ b, HasDerivAt (fun t ↦ Real.log (Z t)) (-Epos - Δ / (1 + Real.exp (b * Δ))) b := by
    intro b
    have hZb : HasDerivAt Z (-Epos * Real.exp (-b * Epos) - Eneg * Real.exp (-b * Eneg)) b := by
      have h1 : HasDerivAt (fun t ↦ Real.exp (-t * Epos)) (-Epos * Real.exp (-b * Epos)) b := by
        have ha : HasDerivAt (fun t : ℝ ↦ -t * Epos) (-Epos) b := by
          simpa using (hasDerivAt_id' b).neg.mul_const Epos
        simpa [mul_comm] using ha.exp
      have h2 : HasDerivAt (fun t ↦ Real.exp (-t * Eneg)) (-Eneg * Real.exp (-b * Eneg)) b := by
        have ha : HasDerivAt (fun t : ℝ ↦ -t * Eneg) (-Eneg) b := by
          simpa using (hasDerivAt_id' b).neg.mul_const Eneg
        simpa [mul_comm] using ha.exp
      have hZ_fun : Z = fun t ↦ Real.exp (-t * Epos) + Real.exp (-t * Eneg) :=
        funext fun t ↦ tlaPartitionFunction_def t Epos Eneg
      rw [hZ_fun, sub_eq_add_neg]
      convert h1.fun_add h2 using 1
      ring
    convert hZb.log (hZ_pos b).ne' using 1
    have hZ_eq : Z b = Real.exp (-b * Eneg) * (1 + Real.exp (b * Δ)) := by
      dsimp only [Z]
      rw [tlaPartitionFunction_def, mul_add, mul_one, ← Real.exp_add, add_comm]
      congr 2; ring
    have hexp_shift : Real.exp (-b * Eneg) * Real.exp (b * Δ) = Real.exp (-b * Epos) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Δ]; ring
    have hZ_num : -Epos * Real.exp (-b * Epos) - Eneg * Real.exp (-b * Eneg) =
        Real.exp (-b * Eneg) * (-Epos * Real.exp (b * Δ) - Eneg) := by
      rw [mul_sub, mul_left_comm _ (-Epos), hexp_shift]; ring
    rw [hZ_eq, hZ_num]
    have hexp_ne : Real.exp (-b * Eneg) ≠ 0 := (Real.exp_pos _).ne'
    have hden : 1 + Real.exp (b * Δ) ≠ 0 := by positivity
    field_simp
    dsimp only [Δ]; ring
  have hd_eq : deriv (fun b ↦ Real.log (Z b)) = fun b ↦ -Epos - Δ / (1 + Real.exp (b * Δ)) :=
    funext fun b ↦ (hL1 b).deriv
  rw [hd_eq]
  have hL2 : HasDerivAt (fun b ↦ -Epos - Δ / (1 + Real.exp (b * Δ)))
      (Δ ^ 2 * Real.exp (β * Δ) / (1 + Real.exp (β * Δ)) ^ 2) β := by
    have hexp : HasDerivAt (fun b ↦ 1 + Real.exp (b * Δ)) (Δ * Real.exp (β * Δ)) β := by
      have ha : HasDerivAt (fun b : ℝ ↦ b * Δ) Δ β := by
        simpa using (hasDerivAt_id β).mul_const Δ
      simpa [mul_comm] using ha.exp.const_add (1 : ℝ)
    have hden : 1 + Real.exp (β * Δ) ≠ 0 := by positivity
    have hquo := (hasDerivAt_const β Δ).div hexp hden
    convert (hasDerivAt_const β (-Epos)).sub hquo using 1
    ring
  rw [hL2.deriv, Real.cosh_eq]
  have h1 : Real.exp (β * Δ / 2) ^ 2 = Real.exp (β * Δ) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-(β * Δ / 2)) = (Real.exp (β * Δ / 2))⁻¹ := Real.exp_neg _
  have hhalf : Real.exp (β * Δ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hden : 1 + Real.exp (β * Δ) ≠ 0 := by positivity
  rw [h2]
  have hcosh : ((Real.exp (β * Δ / 2) + (Real.exp (β * Δ / 2))⁻¹) / 2) ^ 2 =
      (1 + Real.exp (β * Δ)) ^ 2 / (4 * Real.exp (β * Δ)) := by
    rw [← h1]; field_simp; ring
  rw [hcosh]
  field_simp

/-- Critical TLA specific heat $C_v(\beta) = x(\beta)^2 \mathrm{sech}^2(x(\beta))$ for system size
`N`, where $x(\beta) = \frac{\pi}{4N}\beta$ (``, line 673). -/
def tlaCriticalSpecificHeat (N : ℕ) (β : ℝ) : ℝ :=
  tlaScaledBeta N β ^ 2 / Real.cosh (tlaScaledBeta N β) ^ 2

/-- Definitional expansion of `tlaCriticalSpecificHeat`. -/
theorem tlaCriticalSpecificHeat_def (N : ℕ) (β : ℝ) :
    tlaCriticalSpecificHeat N β = tlaScaledBeta N β ^ 2 / Real.cosh (tlaScaledBeta N β) ^ 2 := by
  rfl

/-- At the asymptotic critical gap $\Delta_0 = \frac{\pi}{2N}$ ($N \ne 0$), `tlaSpecificHeat`
reduces to `tlaCriticalSpecificHeat N β` (``, line 673). -/
theorem tlaSpecificHeat_critical {N : ℕ} (hN : N ≠ 0) (β : ℝ) :
    tlaSpecificHeat β (Real.pi / (2 * (N : ℝ))) = tlaCriticalSpecificHeat N β := by
  rw [tlaSpecificHeat_def, tlaCriticalSpecificHeat_def, tlaScaledBeta_def]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have harg : β * (Real.pi / (2 * (N : ℝ))) / 2 = Real.pi / (4 * (N : ℝ)) * β := by ring
  rw [harg]
  have hcosh : Real.cosh (Real.pi / (4 * (N : ℝ)) * β) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp
  ring

/-- Callback-free TLA specific heat formula for the rank-2 Ising TLA Gibbs density matrix
`isingTLAGibbsDensity m β g` (Section 5.2, lines 668–669):
$4\beta^2 \xi_{\mathrm{TLA}}(\beta, g) =
\frac{\beta^2 \Delta(g)^2}{4}\mathrm{sech}^2\!\left(\frac{\beta\Delta(g)}{2}\right)$. -/
theorem isingTLASpecificHeat_eq (m : ℕ) (β g : ℝ) :
    4 * β ^ 2 * thermalFidelitySusceptibility
        (fun β₁ g₁ β₂ g₂ ↦
          uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
        β g =
      tlaSpecificHeat β (isingSymmetryGap m g) := by
  have hsame :
      thermalFidelitySusceptibility
          (fun β₁ g₁ β₂ g₂ ↦
            uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
          β g =
        thermalFidelitySusceptibility
          (fun β₁ _ β₂ _ ↦ partitionThermalFidelity (fun b ↦ isingTLAPartitionFunction m b g) β₁ β₂)
          β g := by
    simp only [thermalFidelitySusceptibility_def, uhlmannFidelity_isingTLAGibbsDensity_same_field]
  have hZ_cd : ContDiffAt ℝ 2 (fun b ↦ isingTLAPartitionFunction m b g) β := by
    have hZ' : (fun b ↦ isingTLAPartitionFunction m b g) = fun b ↦
        Real.exp (-b * posGroundEnergy m 1 g) + Real.exp (-b * negGroundEnergy m 1 g) := by
      ext b; rw [isingTLAPartitionFunction_def, tlaPartitionFunction_def]
    rw [hZ']
    exact (((contDiffAt_id.neg).mul contDiffAt_const).exp).add
      (((contDiffAt_id.neg).mul contDiffAt_const).exp)
  rw [hsame, ← partitionSpecificHeat_eq_four_mul_sq_thermalSusceptibility g
    (fun b ↦ isingTLAPartitionFunction_pos m b g) hZ_cd,
    show (fun b ↦ isingTLAPartitionFunction m b g) =
      fun b ↦ tlaPartitionFunction b (posGroundEnergy m 1 g) (negGroundEnergy m 1 g) from
      funext fun b ↦ isingTLAPartitionFunction_def m b g,
    partitionSpecificHeat_tlaPartitionFunction_eq, ← isingSymmetryGap_def]

/-- Critical-point specialization of `isingTLASpecificHeat_eq` at $g = 1$ ($m \ge 1$, chain length
$N = 2m$). -/
theorem isingTLASpecificHeat_one (m : ℕ) (hm : 0 < m) (β : ℝ) :
    4 * β ^ 2 * thermalFidelitySusceptibility
        (fun β₁ g₁ β₂ g₂ ↦
          uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
        β 1 =
      tlaSpecificHeat β (2 * Real.tan (Real.pi / (4 * (2 * (m : ℝ))))) := by
  rw [isingTLASpecificHeat_eq, isingSymmetryGap_one m hm]

/-- System-size independence of the critical low-temperature TLA specific-heat profile along fixed
rescaled inverse temperature $x = x(\beta)$ ($N \ne 0$, Section 5.2, line 675):
$C_v(4Nx / \pi) = x^2 (\cosh x)^{-2}$. -/
theorem tlaCriticalSpecificHeat_scale_inv {N : ℕ} (hN : N ≠ 0) (x : ℝ) :
    tlaCriticalSpecificHeat N (4 * (N : ℝ) / Real.pi * x) = x ^ 2 * (Real.cosh x)⁻¹ ^ 2 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hx : tlaScaledBeta N (4 * (N : ℝ) / Real.pi * x) = x := by
    rw [tlaScaledBeta_def]
    field_simp
  rw [tlaCriticalSpecificHeat_def, hx, inv_pow, div_eq_mul_inv]

end TLASpecificHeat

end Papers.arxiv_2105_05055
