module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Integrable time-dependent central potentials", arXiv:2111.08624 (v2),
   https://arxiv.org/abs/2111.08624, DOI: https://doi.org/10.1016/j.physleta.2021.127825.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08624.ClassificationBridges
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Time-Dependent Oscillator, Case a Integration, and Yukawa / Interatomic Potentials

Formalization of Subsections 3.1 (`sec.app1`, `osc.1`–`osc.5`), 3.3 (`sec.app4`, `eq.cl3`–`eq.cl4`),
and 3.6 (`sec.app6`, `eq.Y1`, `eq.A1`, `eq.R1`–`eq.R6`) of `arXiv:2111.08624v2`:

1. **Time-dependent oscillator (`sec.app1`, `osc.1`–`osc.5`)**:
   - Case a specialization ($g = 0$, $L_3 = 0$, implying constant angle $\theta$ along connected
     trajectories): `oscillatorLfiPotential`, `oscillatorLfi`, exact identification with
     `lfiCentralPotential`/`lfiFirstIntegral`, and conservation along `IsPolarCentralSol`.
   - Case b specialization ($g_2 = 0$, $h = 0$, $F(u) = \frac{c_0}{2} u^2 + \frac{L_3^2}{u^2}$):
     `oscillatorQfiPotential`, `oscillatorQfi`, polar Jauch–Hill–Fradkin trace `oscillatorQfiPolar`,
     and Leach 1985 Case I specialization `oscillatorLeachCaseIQfi` (`oscillatorQfi_leachCaseI_eq`).
2. **Integrating the Case a equations of motion (`sec.app4`, `eq.cl3`–`eq.cl4`)**:
   - Inverse-radius ratio $R = g_2 / r$ (`lfiInvRatio`, `hasDerivAt_invRatio_lfi`), quadrature
     formulas `lfiIntegratedRadius` (with the outer $g_2(t)$ factor multiplying $+ c$) and
     `lfiIntegratedAngle`, both directions of equivalence with `IsPolarCentralSol`, and the
     counterexample `eq_cl3_literal_not_solution` to the unparenthesized printed `eq.cl3`.
3. **Time-dependent Yukawa and interatomic pair potentials (`sec.app6`, `eq.Y1`, `eq.A1`,
   `eq.R1`–`eq.R6`)**:
   - `yukawaPotential`, `interatomicPotential`, `lennardJonesPotential`, reduced QFI family
     `reducedQfiCentralPotential` / `reducedQfi`, exact characterization
     `quadratic_g1_iff_harmonicTerm_zero` (`eq.R3` $\leftrightarrow$ `eq.R4`), integrable Yukawa
     and interatomic/Lennard-Jones specializations, and non-autonomous 2D orbit witnesses.

## Main declarations

* Oscillator (`osc.1`–`osc.5`): `polarCentralSol_theta_const_of_angMom_zero`,
  `oscillatorLfiPotential`, `oscillatorLfi`, `oscillatorLfiPotential_eq_lfiCentralPotential`,
  `oscillatorLfi_eq_lfiFirstIntegral`, `oscillatorLfi_const_along_polarCentralSol`,
  `oscillatorQfiPotential`, `oscillatorQfi`, `oscillatorQfiPolar`, `oscillatorLeachCaseIQfi`,
  `oscillatorQfi_eq_qfiCentralPotential`, `oscillatorQfi_const_along_polarCentralSol`,
  `oscillatorQfi_eq_polar`, `oscillatorQfi_leachCaseI_eq`.
* Case a quadrature (`eq.cl3`–`eq.cl4`): `lfiInvRatio`, `hasDerivAt_invRatio_lfi`,
  `lfiIntegratedRadius`, `lfiIntegratedAngle`, `polarCentralSol_eq_lfiIntegrated`,
  `isPolarCentralSol_lfiIntegrated`, `eq_cl3_literal_not_solution`.
* Yukawa & interatomic (`eq.Y1`, `eq.A1`, `eq.R1`–`eq.R6`): `yukawaPotential`,
  `interatomicPotential`, `lennardJonesPotential`, `reducedQfiCentralPotential`, `reducedQfi`,
  `reducedQfiCentralPotential_eq_qfiCentralPotential`, `reducedQfi_eq_qfiFirstIntegral`,
  `reducedQfi_const_along_polarCentralSol`, `quadratic_g1_iff_harmonicTerm_zero`,
  `yukawa_integrable_potential_eq`, `yukawa_qfi_const_along_polarCentralSol`,
  `interatomic_integrable_potential_eq`, `interatomic_qfi_const_along_polarCentralSol`,
  `lennardJones_integrable_corollary`.
* Witnesses: `oscillator_witness`, `yukawa_integrable_witness`, `lennardJones_integrable_witness`.

## Source correspondence

* `osc.1`–`osc.5`: `oscillatorLfiPotential`, `oscillatorLfi`, `oscillatorQfiPotential`,
  `oscillatorQfi`, `oscillatorQfiPolar`, `oscillatorLeachCaseIQfi`, `oscillatorQfi_leachCaseI_eq`.
* `eq.cl3`–`eq.cl4`: `lfiInvRatio`, `hasDerivAt_invRatio_lfi`, `lfiIntegratedRadius`,
  `lfiIntegratedAngle`, `polarCentralSol_eq_lfiIntegrated`, `isPolarCentralSol_lfiIntegrated`.
* `eq.Y1`, `eq.A1`, `eq.R1`–`eq.R6`: `yukawaPotential`, `interatomicPotential`,
  `lennardJonesPotential`, `reducedQfiCentralPotential`, `reducedQfi`,
  `quadratic_g1_iff_harmonicTerm_zero`, `yukawa_integrable_potential_eq`,
  `interatomic_integrable_potential_eq`, `lennardJones_integrable_corollary`.

## Formalization Notes

* **Missing parentheses in `eq.cl3` (`arXiv:2111.08624v2`)**: `eq.cl3` is printed as
  $r(t) = g_2 \int \frac{I - g}{g_2^2}\,dt + c$ instead of
  $r(t) = g_2 \left(\int \frac{I - g}{g_2^2}\,dt + c\right)$. Since integrating
  $\frac{d}{dt}(r / g_2) = (I - g) / g_2^2$ yields $r / g_2 = \int (I - g)/g_2^2\,dt + c$,
  multiplying by $g_2(t)$ multiplies the integration constant $c$ as well. For $g_2(t) = e^t$,
  $g = 0$, $I = 0$, $c = 1$, $L_3 = 0$, the literal formula gives $r_{\mathrm{lit}}(t) = 1$, which
  fails both the LFI identity and the radial Euler–Lagrange equation, whereas `lfiIntegratedRadius`
  gives the genuine solution $r(t) = e^t$ (`eq_cl3_literal_not_solution`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2111_08624

private lemma isPolarCentralSol_congr_pos {V₁ V₂ : ℝ → ℝ → ℝ} {L3 : ℝ} {r θ : ℝ → ℝ}
    {s : Set ℝ} (hsol : IsPolarCentralSol V₁ L3 r θ s)
    (heq : ∀ t ∈ s, ∀ ρ : ℝ, 0 < ρ → V₁ t ρ = V₂ t ρ) :
    IsPolarCentralSol V₂ L3 r θ s := by
  rw [isPolarCentralSol_iff] at hsol ⊢
  intro t ht
  obtain ⟨hr, h1, h2, h3, h4⟩ := hsol t ht
  have hev : V₁ t =ᶠ[𝓝 (r t)] V₂ t :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) (heq t ht)
  refine ⟨hr, h1, h2, ?_, h4⟩
  rwa [radialDeriv_def, ← hev.deriv_eq, ← radialDeriv_def]

private lemma uIcc_subset_of_isPreconnected {s : Set ℝ} (hs_conn : IsPreconnected s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) : Set.uIcc t₀ t ⊆ s := by
  rcases le_total t₀ t with hle | hle
  · rw [Set.uIcc_of_le hle]; exact hs_conn.Icc_subset ht₀ ht
  · rw [Set.uIcc_of_ge hle]; exact hs_conn.Icc_subset ht ht₀

/-! ### 1. Time-Dependent Oscillator (`sec.app1`, `osc.1`–`osc.5`) -/

section Oscillator

/-- Along any polar central-force trajectory with vanishing angular momentum `L3 = 0` on an open
preconnected set `s`, the polar angle `θ` is constant. -/
theorem polarCentralSol_theta_const_of_angMom_zero {V : ℝ → ℝ → ℝ} {r θ : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) (hsol : IsPolarCentralSol V 0 r θ s)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    θ t₀ = θ t₁ := by
  have hdθ : ∀ t ∈ s, deriv θ t = 0 := fun t ht ↦ by
    obtain ⟨hr, _, _, _, hL⟩ := (isPolarCentralSol_iff.mp hsol) t ht
    exact (mul_eq_zero.mp hL).resolve_left (pow_ne_zero 2 hr.ne')
  exact hs_open.is_const_of_deriv_eq_zero hs_conn
    (fun t ht ↦
      ((isPolarCentralSol_iff.mp hsol) t ht).2.2.1.differentiableAt.differentiableWithinAt)
    hdθ ht₀ ht₁

/-- Time-dependent oscillator potential admitting an LFI:
$V(t, r) = -\frac{\ddot{g}_2(t)}{2 g_2(t)} r^2$. -/
def oscillatorLfiPotential (g2 : ℝ → ℝ) (t r : ℝ) : ℝ :=
  -(deriv^[2] g2 t / (2 * g2 t)) * r ^ 2
theorem oscillatorLfiPotential_def (g2 : ℝ → ℝ) (t r : ℝ) :
    oscillatorLfiPotential g2 t r = -(deriv^[2] g2 t / (2 * g2 t)) * r ^ 2 := rfl

/-- Linear first integral for the time-dependent oscillator:
$I(t, r, v) = g_2(t) v - \dot{g}_2(t) r$. -/
def oscillatorLfi (g2 : ℝ → ℝ) (t r v : ℝ) : ℝ := g2 t * v - deriv g2 t * r
theorem oscillatorLfi_def (g2 : ℝ → ℝ) (t r v : ℝ) :
    oscillatorLfi g2 t r v = g2 t * v - deriv g2 t * r := rfl

/-- Exact identification of `oscillatorLfiPotential` with `lfiCentralPotential g2 0 0`. -/
theorem oscillatorLfiPotential_eq_lfiCentralPotential (g2 : ℝ → ℝ) (t r : ℝ) :
    oscillatorLfiPotential g2 t r = lfiCentralPotential g2 0 0 t r := by
  rw [oscillatorLfiPotential_def, lfiCentralPotential_def,
    show (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl, deriv_const]
  ring

/-- Exact identification of `oscillatorLfi` with `lfiFirstIntegral g2 0`. -/
theorem oscillatorLfi_eq_lfiFirstIntegral (g2 : ℝ → ℝ) (t r v : ℝ) :
    oscillatorLfi g2 t r v = lfiFirstIntegral g2 0 t r v := by
  rw [oscillatorLfi_def, lfiFirstIntegral_def, Pi.zero_apply, add_zero]

/-- Conservation of `oscillatorLfi` and constancy of `θ` along any polar solution of
`oscillatorLfiPotential g2` with `L3 = 0` on an open preconnected set `s`. -/
theorem oscillatorLfi_const_along_polarCentralSol {g2 r θ : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsPolarCentralSol (oscillatorLfiPotential g2) 0 r θ s)
    (hg2_ne : ∀ t ∈ s, g2 t ≠ 0) (hg2 : ∀ t ∈ s, DifferentiableAt ℝ g2 t)
    (hg2' : ∀ t ∈ s, DifferentiableAt ℝ (deriv g2) t)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    oscillatorLfi g2 t₀ (r t₀) (deriv r t₀) = oscillatorLfi g2 t₁ (r t₁) (deriv r t₁) ∧
      θ t₀ = θ t₁ := by
  refine ⟨?_, polarCentralSol_theta_const_of_angMom_zero hs_open hs_conn hsol ht₀ ht₁⟩
  have hsol' : IsPolarCentralSol (lfiCentralPotential g2 0 0) 0 r θ s :=
    isPolarCentralSol_congr_pos hsol fun t _ ρ _ ↦
      oscillatorLfiPotential_eq_lfiCentralPotential g2 t ρ
  rw [oscillatorLfi_eq_lfiFirstIntegral, oscillatorLfi_eq_lfiFirstIntegral]
  exact lfiFirstIntegral_const_along_polarCentralSol hs_open hs_conn hsol' hg2_ne hg2 hg2'
    (fun _ _ ↦ differentiableAt_const (0 : ℝ)) ht₀ ht₁

/-- Time-dependent oscillator potential admitting a QFI:
$V(t, r) = -\left[\frac{\ddot{g}_1}{4 g_1} - \frac{1}{8}\left(\frac{\dot{g}_1}{g_1}\right)^2
  - \frac{c_0}{4 g_1^2}\right] r^2$. -/
def oscillatorQfiPotential (g1 : ℝ → ℝ) (c0 t r : ℝ) : ℝ :=
  -(deriv^[2] g1 t / (4 * g1 t) - (1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 -
    c0 / (4 * g1 t ^ 2)) * r ^ 2
theorem oscillatorQfiPotential_def (g1 : ℝ → ℝ) (c0 t r : ℝ) :
    oscillatorQfiPotential g1 c0 t r =
      -(deriv^[2] g1 t / (4 * g1 t) - (1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 -
        c0 / (4 * g1 t ^ 2)) * r ^ 2 := rfl

/-- Quadratic first integral for the time-dependent oscillator. -/
def oscillatorQfi (g1 : ℝ → ℝ) (c0 L3 t r v : ℝ) : ℝ :=
  g1 t * (v ^ 2 + L3 ^ 2 / r ^ 2) - deriv g1 t * r * v +
    (deriv g1 t ^ 2 / (4 * g1 t)) * r ^ 2 + (c0 / (2 * g1 t)) * r ^ 2
theorem oscillatorQfi_def (g1 : ℝ → ℝ) (c0 L3 t r v : ℝ) :
    oscillatorQfi g1 c0 L3 t r v =
      g1 t * (v ^ 2 + L3 ^ 2 / r ^ 2) - deriv g1 t * r * v +
        (deriv g1 t ^ 2 / (4 * g1 t)) * r ^ 2 + (c0 / (2 * g1 t)) * r ^ 2 := rfl

/-- Polar velocity form of `oscillatorQfi` (with $L_3 = r^2 \dot{\theta}$), equal to the
trace of the diagonal Jauch–Hill–Fradkin tensor. -/
def oscillatorQfiPolar (g1 : ℝ → ℝ) (c0 t r v dθ : ℝ) : ℝ :=
  g1 t * (v ^ 2 + r ^ 2 * dθ ^ 2) - deriv g1 t * r * v +
    (deriv g1 t ^ 2 / (4 * g1 t)) * r ^ 2 + (c0 / (2 * g1 t)) * r ^ 2
theorem oscillatorQfiPolar_def (g1 : ℝ → ℝ) (c0 t r v dθ : ℝ) :
    oscillatorQfiPolar g1 c0 t r v dθ =
      g1 t * (v ^ 2 + r ^ 2 * dθ ^ 2) - deriv g1 t * r * v +
        (deriv g1 t ^ 2 / (4 * g1 t)) * r ^ 2 + (c0 / (2 * g1 t)) * r ^ 2 := rfl

/-- Leach 1985 Case I QFI for the time-dependent oscillator. -/
def oscillatorLeachCaseIQfi (phi : ℝ → ℝ) (K t r v dθ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (phi t * v - deriv phi t * r) ^ 2 +
    (1 / 2 : ℝ) * r ^ 2 * phi t ^ 2 * dθ ^ 2 + (K / (2 * phi t ^ 2)) * r ^ 2
theorem oscillatorLeachCaseIQfi_def (phi : ℝ → ℝ) (K t r v dθ : ℝ) :
    oscillatorLeachCaseIQfi phi K t r v dθ =
      (1 / 2 : ℝ) * (phi t * v - deriv phi t * r) ^ 2 +
        (1 / 2 : ℝ) * r ^ 2 * phi t ^ 2 * dθ ^ 2 + (K / (2 * phi t ^ 2)) * r ^ 2 := rfl

/-- Exact identification of `oscillatorQfiPotential` and `oscillatorQfi` with
`qfiCentralPotential` and `qfiFirstIntegral` for $g_2 = 0$, $h = 0$, and
$F(u) = \frac{c_0}{2} u^2 + \frac{L_3^2}{u^2}$. -/
theorem oscillatorQfi_eq_qfiCentralPotential {g1 : ℝ → ℝ} {c0 L3 t r v : ℝ}
    (hg1_pos : 0 < g1 t) (hr : r ≠ 0) :
    let F : ℝ → ℝ := fun u ↦ (c0 / 2) * u ^ 2 + L3 ^ 2 / u ^ 2
    oscillatorQfiPotential g1 c0 t r = qfiCentralPotential g1 0 0 F L3 t r ∧
      oscillatorQfi g1 c0 L3 t r v = qfiFirstIntegral g1 0 0 F t r v := by
  intro F
  have hsq : Real.sqrt (g1 t) ^ 2 = g1 t := Real.sq_sqrt hg1_pos.le
  have hu2 : qfiSimilarityVar g1 0 t r ^ 2 = r ^ 2 / g1 t := by
    rw [qfiSimilarityVar_def, Pi.zero_apply, add_zero, inv_mul_eq_div, div_pow, hsq]
  have hFu : F (qfiSimilarityVar g1 0 t r) =
      (c0 / (2 * g1 t)) * r ^ 2 + L3 ^ 2 * g1 t / r ^ 2 := by
    dsimp only [F]; rw [hu2]; field_simp [hg1_pos.ne', hr]
  refine ⟨?_, ?_⟩
  · rw [oscillatorQfiPotential_def, qfiCentralPotential_def, qfiEffectivePotential_def, hFu,
      show (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl, deriv_const]
    field_simp [hg1_pos.ne', hr]; ring
  · rw [oscillatorQfi_def, qfiFirstIntegral_def, hFu, Pi.zero_apply]
    field_simp [hg1_pos.ne', hr]; ring

/-- Substitution $L_3 = r^2 \dot{\theta}$ identifies `oscillatorQfi` with the polar
Jauch–Hill–Fradkin trace `oscillatorQfiPolar`. -/
theorem oscillatorQfi_eq_polar (g1 : ℝ → ℝ) (c0 t r v dθ : ℝ) :
    oscillatorQfi g1 c0 (r ^ 2 * dθ) t r v = oscillatorQfiPolar g1 c0 t r v dθ := by
  rw [oscillatorQfi_def, oscillatorQfiPolar_def]
  by_cases hr : r = 0
  · subst hr; simp
  · field_simp [hr]

/-- Conservation of `oscillatorQfi` and `oscillatorQfiPolar` along any polar solution of
`oscillatorQfiPotential g1 c0` on an open preconnected set `s` where `0 < g1`. -/
theorem oscillatorQfi_const_along_polarCentralSol {g1 r θ : ℝ → ℝ} {c0 L3 : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsPolarCentralSol (oscillatorQfiPotential g1 c0) L3 r θ s)
    (hg1_pos : ∀ t ∈ s, 0 < g1 t) (hg1 : ∀ t ∈ s, DifferentiableAt ℝ g1 t)
    (hg1' : ∀ t ∈ s, DifferentiableAt ℝ (deriv g1) t)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    oscillatorQfi g1 c0 L3 t₀ (r t₀) (deriv r t₀) =
        oscillatorQfi g1 c0 L3 t₁ (r t₁) (deriv r t₁) ∧
      oscillatorQfiPolar g1 c0 t₀ (r t₀) (deriv r t₀) (deriv θ t₀) =
        oscillatorQfiPolar g1 c0 t₁ (r t₁) (deriv r t₁) (deriv θ t₁) := by
  let F : ℝ → ℝ := fun u ↦ (c0 / 2) * u ^ 2 + L3 ^ 2 / u ^ 2
  have hsol' : IsPolarCentralSol (qfiCentralPotential g1 0 0 F L3) L3 r θ s :=
    isPolarCentralSol_congr_pos hsol fun t ht ρ hρ ↦
      (oscillatorQfi_eq_qfiCentralPotential (v := 0) (hg1_pos t ht) hρ.ne').1
  have hF_diff : ∀ t ∈ s, DifferentiableAt ℝ F (qfiSimilarityVar g1 0 t (r t)) := fun t ht ↦ by
    let u0 := qfiSimilarityVar g1 0 t (r t)
    have hr_pos := ((isPolarCentralSol_iff.mp hsol) t ht).1
    have hu_pos : 0 < u0 := by
      dsimp only [u0]; rw [qfiSimilarityVar_def, Pi.zero_apply, add_zero]
      exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hg1_pos t ht))) hr_pos
    exact (((differentiableAt_id (𝕜 := ℝ) (x := u0)).fun_pow 2).const_mul (c0 / 2)).fun_add
      ((differentiableAt_const (L3 ^ 2)).fun_div
        ((differentiableAt_id (𝕜 := ℝ) (x := u0)).fun_pow 2) (pow_ne_zero 2 hu_pos.ne'))
  have hh0 : ∀ t ∈ s, HasDerivAt (0 : ℝ → ℝ)
      ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * (0 : ℝ → ℝ) t) t := fun t _ ↦ by
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * 0) t
    simpa only [mul_zero] using hasDerivAt_const t (0 : ℝ)
  have hqfi : oscillatorQfi g1 c0 L3 t₀ (r t₀) (deriv r t₀) =
      oscillatorQfi g1 c0 L3 t₁ (r t₁) (deriv r t₁) := by
    rw [(oscillatorQfi_eq_qfiCentralPotential (hg1_pos t₀ ht₀)
        ((isPolarCentralSol_iff.mp hsol) t₀ ht₀).1.ne').2,
      (oscillatorQfi_eq_qfiCentralPotential (hg1_pos t₁ ht₁)
        ((isPolarCentralSol_iff.mp hsol) t₁ ht₁).1.ne').2]
    exact qfiFirstIntegral_const_along_polarCentralSol hs_open hs_conn hsol' hg1_pos hg1 hg1'
      (fun _ _ ↦ differentiableAt_const (0 : ℝ)) hh0 hF_diff ht₀ ht₁
  refine ⟨hqfi, ?_⟩
  have hL0 := ((isPolarCentralSol_iff.mp hsol) t₀ ht₀).2.2.2.2
  have hL1 := ((isPolarCentralSol_iff.mp hsol) t₁ ht₁).2.2.2.2
  rw [← oscillatorQfi_eq_polar, ← oscillatorQfi_eq_polar, hL0, hL1, hqfi]

/-- Leach 1985 Case I specialization: setting $g_1 = \phi^2 / 2$ and $c_0 = K / 2$
($\phi(t) \neq 0$) identifies `oscillatorQfiPotential` with `leachCaseIPotential` for
$\lambda(t) = K / \phi(t)^4 - \ddot{\phi}(t) / \phi(t)$ and `oscillatorQfiPolar` with
`oscillatorLeachCaseIQfi`. -/
theorem oscillatorQfi_leachCaseI_eq {phi : ℝ → ℝ} {K t r v dθ : ℝ}
    (hphi_ne : phi t ≠ 0) (hphi1 : DifferentiableAt ℝ phi t)
    (hphi2 : DifferentiableAt ℝ (deriv phi) t)
    (hphi_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ phi τ) :
    let g1 : ℝ → ℝ := fun τ ↦ phi τ ^ 2 / 2
    oscillatorQfiPotential g1 (K / 2) t r =
        leachCaseIPotential (fun τ ↦ K / (phi τ) ^ 4 - deriv^[2] phi τ / phi τ) t r ∧
      oscillatorQfiPolar g1 (K / 2) t r v dθ = oscillatorLeachCaseIQfi phi K t r v dθ := by
  intro g1
  have hdg1 : deriv g1 =ᶠ[𝓝 t] fun τ ↦ phi τ * deriv phi τ :=
    hphi_ev.mono fun τ hτ ↦
      (((hτ.hasDerivAt.fun_pow 2).div_const 2).congr_deriv (by ring)).deriv
  have hdg1_t : deriv g1 t = phi t * deriv phi t := hdg1.self_of_nhds
  have hddg1_t : deriv^[2] g1 t = deriv phi t ^ 2 + phi t * deriv^[2] phi t := by
    change deriv (deriv g1) t = _
    rw [hdg1.deriv_eq]
    exact ((hphi1.hasDerivAt.fun_mul hphi2.hasDerivAt).congr_deriv (by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      ring)).deriv
  refine ⟨?_, ?_⟩
  · rw [oscillatorQfiPotential_def, leachCaseIPotential_def, hdg1_t, hddg1_t]
    dsimp only [g1]; field_simp [hphi_ne]; ring
  · rw [oscillatorQfiPolar_def, oscillatorLeachCaseIQfi_def, hdg1_t]
    dsimp only [g1]; field_simp [hphi_ne]; ring

end Oscillator

/-! ### 2. Integrating Case a Equations of Motion (`sec.app4`, `eq.cl3`–`eq.cl4`) -/

section CaseAIntegration

/-- Inverse-radius transformation $R(t) = g_2(t) / r(t)$ used to integrate the Case a equations of
motion. -/
def lfiInvRatio (g2 r : ℝ → ℝ) (t : ℝ) : ℝ := g2 t / r t
theorem lfiInvRatio_def (g2 r : ℝ → ℝ) (t : ℝ) : lfiInvRatio g2 r t = g2 t / r t := rfl

/-- Derivative identity $\dot{R} = (\dot{g}_2 r - g_2 \dot{r}) / r^2$ for $R = g_2 / r$ and the
resulting reduction $I = g(t) - r(t)^2 \dot{R}(t)$ of `lfiFirstIntegral`. -/
theorem hasDerivAt_invRatio_lfi {g2 g r : ℝ → ℝ} {t : ℝ}
    (hg2 : DifferentiableAt ℝ g2 t) (hr : DifferentiableAt ℝ r t) (hr_ne : r t ≠ 0) :
    HasDerivAt (lfiInvRatio g2 r) ((deriv g2 t * r t - g2 t * deriv r t) / r t ^ 2) t ∧
      deriv (fun τ ↦ g2 τ / r τ) t = (deriv g2 t * r t - g2 t * deriv r t) / r t ^ 2 ∧
      lfiFirstIntegral g2 g t (r t) (deriv r t) = g t - r t ^ 2 * deriv (lfiInvRatio g2 r) t := by
  have hd : HasDerivAt (lfiInvRatio g2 r)
      ((deriv g2 t * r t - g2 t * deriv r t) / r t ^ 2) t :=
    hg2.hasDerivAt.fun_div hr.hasDerivAt hr_ne
  refine ⟨hd, hd.deriv, ?_⟩
  rw [lfiFirstIntegral_def, hd.deriv]; field_simp [hr_ne]; ring

/-- Repaired quadrature solution for the radial coordinate (with the outer $g_2(t)$
factor multiplying $+ c$):
$r(t) = g_2(t) \left(\int_{t_0}^{t} \frac{I - g(\tau)}{g_2(\tau)^2}\,d\tau + c\right)$. -/
def lfiIntegratedRadius (g2 g : ℝ → ℝ) (I c t₀ t : ℝ) : ℝ :=
  g2 t * ((∫ τ in t₀..t, (I - g τ) / (g2 τ) ^ 2) + c)
theorem lfiIntegratedRadius_def (g2 g : ℝ → ℝ) (I c t₀ t : ℝ) :
    lfiIntegratedRadius g2 g I c t₀ t =
      g2 t * ((∫ τ in t₀..t, (I - g τ) / (g2 τ) ^ 2) + c) := rfl

/-- Quadrature solution for the angular coordinate:
$\theta(t) = \int_{t_0}^{t} \frac{L_3}{r(\tau)^2}\,d\tau + \theta_0$. -/
def lfiIntegratedAngle (r : ℝ → ℝ) (L3 θ₀ t₀ t : ℝ) : ℝ :=
  (∫ τ in t₀..t, L3 / (r τ) ^ 2) + θ₀
theorem lfiIntegratedAngle_def (r : ℝ → ℝ) (L3 θ₀ t₀ t : ℝ) :
    lfiIntegratedAngle r L3 θ₀ t₀ t = (∫ τ in t₀..t, L3 / (r τ) ^ 2) + θ₀ := rfl

/-- **Forward Case a quadrature**: every polar central solution `(r, θ)` of
`lfiCentralPotential g2 g L3` on an open preconnected interval `s` with initial LFI value `I` at
`t₀ ∈ s` satisfies `r t = lfiIntegratedRadius g2 g I (r t₀ / g2 t₀) t₀ t` and
`θ t = lfiIntegratedAngle r L3 (θ t₀) t₀ t` for all `t ∈ s`. -/
theorem polarCentralSol_eq_lfiIntegrated {g2 g r θ : ℝ → ℝ} {L3 I t₀ : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsPolarCentralSol (lfiCentralPotential g2 g L3) L3 r θ s)
    (hg2_ne : ∀ t ∈ s, g2 t ≠ 0) (hg2 : ∀ t ∈ s, DifferentiableAt ℝ g2 t)
    (hg2' : ∀ t ∈ s, DifferentiableAt ℝ (deriv g2) t) (hg : ∀ t ∈ s, DifferentiableAt ℝ g t)
    (ht₀ : t₀ ∈ s) (hI : lfiFirstIntegral g2 g t₀ (r t₀) (deriv r t₀) = I) :
    ∀ t ∈ s, lfiFirstIntegral g2 g t (r t) (deriv r t) = I ∧
      r t = lfiIntegratedRadius g2 g I (r t₀ / g2 t₀) t₀ t ∧
      θ t = lfiIntegratedAngle r L3 (θ t₀) t₀ t := by
  intro t ht
  have hI_all : ∀ τ ∈ s, lfiFirstIntegral g2 g τ (r τ) (deriv r τ) = I := fun τ hτ ↦ by
    rw [← hI]
    exact lfiFirstIntegral_const_along_polarCentralSol hs_open hs_conn hsol hg2_ne hg2 hg2' hg
      hτ ht₀
  have huIcc : Set.uIcc t₀ t ⊆ s := uIcc_subset_of_isPreconnected hs_conn ht₀ ht
  have hratio_deriv : ∀ τ ∈ s,
      HasDerivAt (fun σ ↦ r σ / g2 σ) ((I - g τ) / (g2 τ) ^ 2) τ := fun τ hτ ↦ by
    have hr1 := ((isPolarCentralSol_iff.mp hsol) τ hτ).2.1
    have hLFI := hI_all τ hτ
    rw [lfiFirstIntegral_def] at hLFI
    refine (hr1.fun_div (hg2 τ hτ).hasDerivAt (hg2_ne τ hτ)).congr_deriv ?_
    congr 1; linarith
  have hg2_cont : ContinuousOn g2 s := fun τ hτ ↦ (hg2 τ hτ).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn (fun τ ↦ (I - g τ) / (g2 τ) ^ 2) s :=
    (continuousOn_const.sub fun τ hτ ↦ (hg τ hτ).continuousAt.continuousWithinAt).div
      (hg2_cont.pow 2) fun τ hτ ↦ pow_ne_zero 2 (hg2_ne τ hτ)
  have hint_r := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hratio_deriv τ (huIcc hτ)) (hf_cont.mono huIcc).intervalIntegrable
  have hθ_deriv : ∀ τ ∈ s, HasDerivAt θ (L3 / (r τ) ^ 2) τ := fun τ hτ ↦ by
    obtain ⟨hr_pos, _, hθ1, _, hL⟩ := (isPolarCentralSol_iff.mp hsol) τ hτ
    refine hθ1.congr_deriv ?_; rw [← hL]; field_simp [hr_pos.ne']
  have hr_cont : ContinuousOn r s := fun τ hτ ↦
    ((isPolarCentralSol_iff.mp hsol) τ hτ).2.1.continuousAt.continuousWithinAt
  have hθ_cont : ContinuousOn (fun τ ↦ L3 / (r τ) ^ 2) s :=
    continuousOn_const.div (hr_cont.pow 2)
      fun τ hτ ↦ pow_ne_zero 2 ((isPolarCentralSol_iff.mp hsol) τ hτ).1.ne'
  have hint_θ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hθ_deriv τ (huIcc hτ)) (hθ_cont.mono huIcc).intervalIntegrable
  refine ⟨hI_all t ht, ?_, ?_⟩
  · rw [lfiIntegratedRadius_def, hint_r, sub_add_cancel, mul_div_cancel₀ _ (hg2_ne t ht)]
  · rw [lfiIntegratedAngle_def, hint_θ, sub_add_cancel]

/-- **Converse Case a quadrature**: if `r = lfiIntegratedRadius g2 g I c t₀`
is positive on an open preconnected interval `s` (`t₀ ∈ s`, `g2 ≠ 0`) and
`θ = lfiIntegratedAngle r L3 θ₀ t₀`, the pair `(r, θ)` solves `IsPolarCentralSol` for
`lfiCentralPotential g2 g L3` and has constant `lfiFirstIntegral` equal to `I` on `s`. -/
theorem isPolarCentralSol_lfiIntegrated {g2 g : ℝ → ℝ} {I c L3 θ₀ t₀ : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hg2_ne : ∀ t ∈ s, g2 t ≠ 0) (hg2 : ∀ t ∈ s, DifferentiableAt ℝ g2 t)
    (hg2' : ∀ t ∈ s, DifferentiableAt ℝ (deriv g2) t) (hg : ∀ t ∈ s, DifferentiableAt ℝ g t)
    (hr_pos : ∀ t ∈ s, 0 < lfiIntegratedRadius g2 g I c t₀ t) :
    let r := lfiIntegratedRadius g2 g I c t₀
    let θ := lfiIntegratedAngle r L3 θ₀ t₀
    IsPolarCentralSol (lfiCentralPotential g2 g L3) L3 r θ s ∧
      ∀ t ∈ s, lfiFirstIntegral g2 g t (r t) (deriv r t) = I := by
  intro r θ
  let f : ℝ → ℝ := fun τ ↦ (I - g τ) / (g2 τ) ^ 2
  let J : ℝ → ℝ := fun t ↦ (∫ τ in t₀..t, f τ) + c
  have hg2_cont : ContinuousOn g2 s := fun τ hτ ↦ (hg2 τ hτ).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f s :=
    (continuousOn_const.sub fun τ hτ ↦ (hg τ hτ).continuousAt.continuousWithinAt).div
      (hg2_cont.pow 2) fun τ hτ ↦ pow_ne_zero 2 (hg2_ne τ hτ)
  have hJ_deriv : ∀ t ∈ s, HasDerivAt J (f t) t := fun t ht ↦ by
    have huIcc := uIcc_subset_of_isPreconnected hs_conn ht₀ ht
    have hd := intervalIntegral.integral_hasDerivAt_right (hf_cont.mono huIcc).intervalIntegrable
      (hf_cont.stronglyMeasurableAtFilter hs_open t ht) (hf_cont.continuousAt (hs_open.mem_nhds ht))
    exact hd.add_const c
  have hr_deriv : ∀ t ∈ s,
      HasDerivAt r (deriv g2 t * J t + (I - g t) / g2 t) t := fun t ht ↦ by
    have hne := hg2_ne t ht
    refine ((hg2 t ht).hasDerivAt.fun_mul (hJ_deriv t ht)).congr_deriv ?_
    dsimp only [f]; field_simp [hne]
  have hr_cont : ContinuousOn r s := fun τ hτ ↦ (hr_deriv τ hτ).continuousAt.continuousWithinAt
  have hθ_integrand_cont : ContinuousOn (fun τ ↦ L3 / (r τ) ^ 2) s :=
    continuousOn_const.div (hr_cont.pow 2)
      fun τ hτ ↦ pow_ne_zero 2 (hr_pos τ hτ).ne'
  have hθ_deriv : ∀ t ∈ s, HasDerivAt θ (L3 / (r t) ^ 2) t := fun t ht ↦ by
    have huIcc := uIcc_subset_of_isPreconnected hs_conn ht₀ ht
    exact (intervalIntegral.integral_hasDerivAt_right
      (hθ_integrand_cont.mono huIcc).intervalIntegrable
      (hθ_integrand_cont.stronglyMeasurableAtFilter hs_open t ht)
      (hθ_integrand_cont.continuousAt (hs_open.mem_nhds ht))).add_const θ₀
  have hr2_deriv : ∀ t ∈ s,
      HasDerivAt (deriv r) ((deriv^[2] g2 t / g2 t) * r t - deriv g t / g2 t) t := fun t ht ↦ by
    have hne := hg2_ne t ht
    have hev : deriv r =ᶠ[𝓝 t] fun τ ↦ deriv g2 τ * J τ + (I - g τ) / g2 τ :=
      Filter.eventually_of_mem (hs_open.mem_nhds ht) fun τ hτ ↦ (hr_deriv τ hτ).deriv
    have hd1 := (hg2' t ht).hasDerivAt.fun_mul (hJ_deriv t ht)
    have hd2 := (((hg t ht).hasDerivAt.const_sub I).fun_div (hg2 t ht).hasDerivAt hne)
    refine ((hd1.fun_add hd2).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have hrJ : r t = g2 t * J t := rfl
    rw [hrJ]; dsimp only [f]; field_simp [hne]; ring
  refine ⟨isPolarCentralSol_iff.mpr fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hrp : 0 < r t := hr_pos t ht
    have hne := hg2_ne t ht
    have hd1 := hr_deriv t ht
    have hdθ := hθ_deriv t ht
    refine ⟨hrp, hd1.deriv ▸ hd1, hdθ.deriv ▸ hdθ, ?_, ?_⟩
    · refine (hr2_deriv t ht).congr_deriv ?_
      have hU_diff : DifferentiableAt ℝ (lfiEffectivePotential g2 g t) (r t) :=
        (((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul _).fun_add
          ((differentiableAt_id (𝕜 := ℝ)).const_mul _)
      have hce : lfiCentralPotential g2 g L3 =
          centralPotentialOfEffective (lfiEffectivePotential g2 g) L3 :=
        funext fun τ ↦ funext fun ρ ↦
          lfiCentralPotential_eq_centralPotentialOfEffective g2 g L3 τ ρ
      rw [hdθ.deriv, hce, deriv_centralPotentialOfEffective hrp.ne' hU_diff, radialDeriv_def,
        deriv_lfiEffectivePotential hne]
      field_simp [hrp.ne', hne]; ring
    · rw [hdθ.deriv]; field_simp [hrp.ne']
  · rw [lfiFirstIntegral_def, (hr_deriv t ht).deriv]
    have hrJ : r t = g2 t * J t := rfl
    have hne := hg2_ne t ht
    rw [hrJ]; field_simp [hne]; ring

/-- **Counterexample to the unparenthesized Case a radial quadrature**: for
$g_2(t) = e^t$, $g = 0$, $I = 0$, $c = 1$, $L_3 = 0$, the literal printed formula
$r_{\mathrm{lit}}(t) = g_2(t) \int_0^t \frac{I - g}{g_2^2}\,d\tau + c$ evaluates to $1$, yielding
`lfiFirstIntegral = -e^t ≠ 0`, `deriv^[2] r_lit t = 0 ≠ 1 = -radialDeriv V t (r_lit t)`, and
failing `IsPolarCentralSol` for every `θ`; whereas the repaired `lfiIntegratedRadius` equals
$e^t$ and satisfies both `IsPolarCentralSol` and `lfiFirstIntegral = 0`. -/
theorem eq_cl3_literal_not_solution :
    let g2 : ℝ → ℝ := Real.exp
    let g : ℝ → ℝ := 0
    let V : ℝ → ℝ → ℝ := lfiCentralPotential g2 g 0
    let r_lit : ℝ → ℝ := fun t ↦ g2 t * (∫ τ in (0 : ℝ)..t, (0 - g τ) / (g2 τ) ^ 2) + 1
    let r_rep : ℝ → ℝ := lfiIntegratedRadius g2 g 0 1 0
    (∀ t, r_lit t = 1) ∧
      (∀ t, lfiFirstIntegral g2 g t (r_lit t) (deriv r_lit t) = -Real.exp t ∧
        lfiFirstIntegral g2 g t (r_lit t) (deriv r_lit t) ≠ 0) ∧
      (∀ t, deriv^[2] r_lit t = 0 ∧ -radialDeriv V t (r_lit t) = 1) ∧
      (∀ θ, ¬ IsPolarCentralSol V 0 r_lit θ Set.univ) ∧
      (∀ t, r_rep t = Real.exp t) ∧
      IsPolarCentralSol V 0 r_rep (lfiIntegratedAngle r_rep 0 0 0) Set.univ ∧
      (∀ t, lfiFirstIntegral g2 g t (r_rep t) (deriv r_rep t) = 0) := by
  intro g2 g V r_lit r_rep
  have hint0 : ∀ t : ℝ, (∫ τ in (0 : ℝ)..t, (0 - g τ) / (g2 τ) ^ 2) = 0 := fun t ↦ by
    simp [g]
  have hrlit : r_lit = fun _ ↦ (1 : ℝ) := funext fun t ↦ by
    dsimp only [r_lit]; rw [hint0 t, mul_zero, zero_add]
  have hrlit_d : deriv r_lit = fun _ ↦ (0 : ℝ) := by
    rw [hrlit]; exact funext fun _ ↦ deriv_const _ _
  have hg2_d : deriv g2 = Real.exp := funext fun τ ↦ (Real.hasDerivAt_exp τ).deriv
  have hV_rad : ∀ t, radialDeriv V t 1 = -1 := fun t ↦ by
    have hV_eq : V t = fun ρ ↦ -(1 / 2 : ℝ) * ρ ^ 2 := funext fun ρ ↦ by
      dsimp only [V]; rw [lfiCentralPotential_def, show g = fun _ ↦ (0 : ℝ) from rfl, deriv_const]
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hg2_d,
        g2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
      field_simp [Real.exp_ne_zero t]; ring
    have hd : HasDerivAt (fun ρ : ℝ ↦ -(1 / 2 : ℝ) * ρ ^ 2) (-1) 1 :=
      (((hasDerivAt_id' (1 : ℝ)).fun_pow 2).const_mul (-(1 / 2 : ℝ))).congr_deriv (by norm_num)
    rw [radialDeriv_def, hV_eq, hd.deriv]
  have hrrep : ∀ t, r_rep t = Real.exp t := fun t ↦ by
    dsimp only [r_rep]; rw [lfiIntegratedRadius_def, hint0 t, zero_add, mul_one]
  have hrep_sol := isPolarCentralSol_lfiIntegrated (g2 := g2) (g := g) (I := 0) (c := 1)
    (L3 := 0) (θ₀ := 0) (t₀ := 0) isOpen_univ isPreconnected_univ (Set.mem_univ 0)
    (fun t _ ↦ Real.exp_ne_zero t) (fun t _ ↦ (Real.hasDerivAt_exp t).differentiableAt)
    (fun t _ ↦ by rw [hg2_d]; exact (Real.hasDerivAt_exp t).differentiableAt)
    (fun _ _ ↦ differentiableAt_const (0 : ℝ))
    (fun t _ ↦ by change 0 < r_rep t; rw [hrrep t]; exact Real.exp_pos t)
  refine ⟨fun t ↦ congr_fun hrlit t, fun t ↦ ?_, fun t ↦ ?_, fun θ hsol ↦ ?_,
    hrrep, hrep_sol.1, fun t ↦ hrep_sol.2 t (Set.mem_univ t)⟩
  · have hlfi : lfiFirstIntegral g2 g t (r_lit t) (deriv r_lit t) = -Real.exp t := by
      rw [lfiFirstIntegral_def, congr_fun hrlit t, congr_fun hrlit_d t, hg2_d]
      simp [g2, g]
    exact ⟨hlfi, hlfi ▸ neg_ne_zero.mpr (Real.exp_ne_zero t)⟩
  · refine ⟨?_, ?_⟩
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hrlit_d,
        deriv_const']
    · rw [congr_fun hrlit t, hV_rad t]; norm_num
  · obtain ⟨_, _, _, hrr, hL⟩ := (isPolarCentralSol_iff.mp hsol) 0 (Set.mem_univ 0)
    rw [congr_fun hrlit 0] at hrr hL
    have hdθ0 : deriv θ 0 = 0 := by linarith
    have h0 : HasDerivAt (deriv r_lit) 0 0 := by
      rw [hrlit_d]; exact hasDerivAt_const 0 (0 : ℝ)
    have h1 := h0.unique hrr
    rw [hdθ0, hV_rad 0] at h1
    norm_num at h1

end CaseAIntegration

/-! ### 3. Time-Dependent Yukawa & Interatomic Potentials (`sec.app6`, `eq.Y1`–`eq.R6`) -/

section YukawaAndInteratomic

/-- Time-dependent Yukawa central potential: $V(t, r) = A(t) \frac{e^{-B(t) r}}{r}$. -/
def yukawaPotential (A B : ℝ → ℝ) (t r : ℝ) : ℝ := A t * Real.exp (-B t * r) / r
theorem yukawaPotential_def (A B : ℝ → ℝ) (t r : ℝ) :
    yukawaPotential A B t r = A t * Real.exp (-B t * r) / r := rfl

/-- Time-dependent interatomic pair potential:
$V(t, r) = \frac{A(t)}{r^m} - \frac{B(t)}{r^n}$. -/
def interatomicPotential (A B : ℝ → ℝ) (m n t r : ℝ) : ℝ := A t / r ^ m - B t / r ^ n
theorem interatomicPotential_def (A B : ℝ → ℝ) (m n t r : ℝ) :
    interatomicPotential A B m n t r = A t / r ^ m - B t / r ^ n := rfl

/-- Time-dependent Lennard-Jones 12-6 pair potential ($m = 12$, $n = 6$). -/
def lennardJonesPotential (A B : ℝ → ℝ) (t r : ℝ) : ℝ := interatomicPotential A B 12 6 t r
theorem lennardJonesPotential_def (A B : ℝ → ℝ) (t r : ℝ) :
    lennardJonesPotential A B t r = interatomicPotential A B 12 6 t r := rfl

/-- Reduced QFI central potential:
$V(t, r) = -\left[\frac{\ddot{g}_1}{4 g_1} - \frac{1}{8}\left(\frac{\dot{g}_1}{g_1}\right)^2
  + \frac{c_1}{8 g_1^2}\right] r^2 + \frac{1}{2 g_1} \bar{F}\left(\frac{r}{\sqrt{g_1}}\right)$. -/
def reducedQfiCentralPotential (g1 : ℝ → ℝ) (c1 : ℝ) (Fbar : ℝ → ℝ) (t r : ℝ) : ℝ :=
  -(deriv^[2] g1 t / (4 * g1 t) - (1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 +
    c1 / (8 * g1 t ^ 2)) * r ^ 2 + (1 / (2 * g1 t)) * Fbar (r / Real.sqrt (g1 t))
theorem reducedQfiCentralPotential_def (g1 : ℝ → ℝ) (c1 : ℝ) (Fbar : ℝ → ℝ) (t r : ℝ) :
    reducedQfiCentralPotential g1 c1 Fbar t r =
      -(deriv^[2] g1 t / (4 * g1 t) - (1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 +
        c1 / (8 * g1 t ^ 2)) * r ^ 2 + (1 / (2 * g1 t)) * Fbar (r / Real.sqrt (g1 t)) := rfl

/-- Associated reduced QFI. -/
def reducedQfi (g1 : ℝ → ℝ) (c1 : ℝ) (Fbar : ℝ → ℝ) (L3 t r v : ℝ) : ℝ :=
  (v ^ 2 + L3 ^ 2 / r ^ 2) * g1 t - deriv g1 t * r * v - (c1 / (4 * g1 t)) * r ^ 2 +
    (deriv g1 t ^ 2 / (4 * g1 t)) * r ^ 2 + Fbar (r / Real.sqrt (g1 t))
theorem reducedQfi_def (g1 : ℝ → ℝ) (c1 : ℝ) (Fbar : ℝ → ℝ) (L3 t r v : ℝ) :
    reducedQfi g1 c1 Fbar L3 t r v =
      (v ^ 2 + L3 ^ 2 / r ^ 2) * g1 t - deriv g1 t * r * v - (c1 / (4 * g1 t)) * r ^ 2 +
        (deriv g1 t ^ 2 / (4 * g1 t)) * r ^ 2 + Fbar (r / Real.sqrt (g1 t)) := rfl

/-- Identification of `reducedQfiCentralPotential` with `qfiCentralPotential` for
$g_2 = 0$, $h = 0$, and $F(u) = -\frac{c_1}{4} u^2 + \frac{L_3^2}{u^2} + \bar{F}(u)$. -/
theorem reducedQfiCentralPotential_eq_qfiCentralPotential {g1 Fbar : ℝ → ℝ} {c1 L3 t r : ℝ}
    (hg1_pos : 0 < g1 t) (hr : r ≠ 0) :
    reducedQfiCentralPotential g1 c1 Fbar t r =
      qfiCentralPotential g1 0 0 (fun u ↦ -(c1 / 4) * u ^ 2 + L3 ^ 2 / u ^ 2 + Fbar u) L3 t r := by
  have hdiv_sq : (r / Real.sqrt (g1 t)) ^ 2 = r ^ 2 / g1 t := by
    rw [div_pow, Real.sq_sqrt hg1_pos.le]
  have hu : qfiSimilarityVar g1 0 t r = r / Real.sqrt (g1 t) := by
    rw [qfiSimilarityVar_def, Pi.zero_apply, add_zero, inv_mul_eq_div]
  rw [reducedQfiCentralPotential_def, qfiCentralPotential_def, qfiEffectivePotential_def, hu,
    show (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl, deriv_const]
  dsimp only
  rw [hdiv_sq]; field_simp [hg1_pos.ne', hr]; ring

/-- Identification of `reducedQfi` with `qfiFirstIntegral` for $g_2 = 0$, $h = 0$, and
$F(u) = -\frac{c_1}{4} u^2 + \frac{L_3^2}{u^2} + \bar{F}(u)$. -/
theorem reducedQfi_eq_qfiFirstIntegral {g1 Fbar : ℝ → ℝ} {c1 L3 t r v : ℝ}
    (hg1_pos : 0 < g1 t) (hr : r ≠ 0) :
    reducedQfi g1 c1 Fbar L3 t r v =
      qfiFirstIntegral g1 0 0 (fun u ↦ -(c1 / 4) * u ^ 2 + L3 ^ 2 / u ^ 2 + Fbar u) t r v := by
  have hdiv_sq : (r / Real.sqrt (g1 t)) ^ 2 = r ^ 2 / g1 t := by
    rw [div_pow, Real.sq_sqrt hg1_pos.le]
  have hu : qfiSimilarityVar g1 0 t r = r / Real.sqrt (g1 t) := by
    rw [qfiSimilarityVar_def, Pi.zero_apply, add_zero, inv_mul_eq_div]
  rw [reducedQfi_def, qfiFirstIntegral_def, hu, Pi.zero_apply, hdiv_sq]
  field_simp [hg1_pos.ne', hr]; ring

/-- Conservation of `reducedQfi` along any polar solution of `reducedQfiCentralPotential` on an
open preconnected set `s` where `0 < g1`. -/
theorem reducedQfi_const_along_polarCentralSol {g1 Fbar r θ : ℝ → ℝ} {c1 L3 : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsPolarCentralSol (reducedQfiCentralPotential g1 c1 Fbar) L3 r θ s)
    (hg1_pos : ∀ t ∈ s, 0 < g1 t) (hg1 : ∀ t ∈ s, DifferentiableAt ℝ g1 t)
    (hg1' : ∀ t ∈ s, DifferentiableAt ℝ (deriv g1) t)
    (hFbar : ∀ t ∈ s, DifferentiableAt ℝ Fbar (r t / Real.sqrt (g1 t)))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    reducedQfi g1 c1 Fbar L3 t₀ (r t₀) (deriv r t₀) =
      reducedQfi g1 c1 Fbar L3 t₁ (r t₁) (deriv r t₁) := by
  let F : ℝ → ℝ := fun u ↦ -(c1 / 4) * u ^ 2 + L3 ^ 2 / u ^ 2 + Fbar u
  have hsol' : IsPolarCentralSol (qfiCentralPotential g1 0 0 F L3) L3 r θ s :=
    isPolarCentralSol_congr_pos hsol fun t ht ρ hρ ↦
      reducedQfiCentralPotential_eq_qfiCentralPotential (hg1_pos t ht) hρ.ne'
  have hF_diff : ∀ t ∈ s, DifferentiableAt ℝ F (qfiSimilarityVar g1 0 t (r t)) := fun t ht ↦ by
    let u0 := r t / Real.sqrt (g1 t)
    have hr_pos := ((isPolarCentralSol_iff.mp hsol) t ht).1
    have hu_eq : qfiSimilarityVar g1 0 t (r t) = u0 := by
      dsimp only [u0]; rw [qfiSimilarityVar_def, Pi.zero_apply, add_zero, inv_mul_eq_div]
    rw [hu_eq]
    have hu_pos : 0 < u0 := div_pos hr_pos (Real.sqrt_pos.mpr (hg1_pos t ht))
    exact ((((differentiableAt_id (𝕜 := ℝ) (x := u0)).fun_pow 2).const_mul (-(c1 / 4))).fun_add
      ((differentiableAt_const (L3 ^ 2)).fun_div
        ((differentiableAt_id (𝕜 := ℝ) (x := u0)).fun_pow 2)
        (pow_ne_zero 2 hu_pos.ne'))).fun_add (hFbar t ht)
  have hh0 : ∀ t ∈ s, HasDerivAt (0 : ℝ → ℝ)
      ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * (0 : ℝ → ℝ) t) t := fun t _ ↦ by
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * 0) t
    simpa only [mul_zero] using hasDerivAt_const t (0 : ℝ)
  have hr0_ne := ((isPolarCentralSol_iff.mp hsol) t₀ ht₀).1.ne'
  have hr1_ne := ((isPolarCentralSol_iff.mp hsol) t₁ ht₁).1.ne'
  rw [reducedQfi_eq_qfiFirstIntegral (hg1_pos t₀ ht₀) hr0_ne,
    reducedQfi_eq_qfiFirstIntegral (hg1_pos t₁ ht₁) hr1_ne]
  exact qfiFirstIntegral_const_along_polarCentralSol hs_open hs_conn hsol' hg1_pos hg1 hg1'
    (fun _ _ ↦ differentiableAt_const (0 : ℝ)) hh0 hF_diff ht₀ ht₁

/-- **Characterization of vanishing harmonic term**: on an open
preconnected set `s` where `g1 > 0` is three times differentiable, the $r^2$ coefficient in
`reducedQfiCentralPotential` vanishes on `s` if and only if $g_1(t) = b_0 + b_1 t + b_2 t^2$ on `s`
with $c_1 = b_1^2 - 4 b_2 b_0$. -/
theorem quadratic_g1_iff_harmonicTerm_zero {g1 : ℝ → ℝ} {c1 : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hg1_pos : ∀ t ∈ s, 0 < g1 t)
    (hg1 : ∀ t ∈ s, DifferentiableAt ℝ g1 t)
    (hg1' : ∀ t ∈ s, DifferentiableAt ℝ (deriv g1) t)
    (hg1'' : ∀ t ∈ s, DifferentiableAt ℝ (deriv^[2] g1) t) :
    (∀ t ∈ s, deriv^[2] g1 t / (4 * g1 t) - (1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 +
        c1 / (8 * g1 t ^ 2) = 0) ↔
      ∃ b0 b1 b2 : ℝ, (∀ t ∈ s, g1 t = b0 + b1 * t + b2 * t ^ 2) ∧ c1 = b1 ^ 2 - 4 * b2 * b0 := by
  constructor
  · intro hzero
    rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨-c1 / 4, 0, 1, fun _ h ↦ False.elim h, by ring⟩
    have hpoly_eq : ∀ t ∈ s, 2 * g1 t * deriv^[2] g1 t - (deriv g1 t) ^ 2 + c1 = 0 := fun t ht ↦ by
      have hz := hzero t ht
      have hne : g1 t ≠ 0 := (hg1_pos t ht).ne'
      field_simp [hne] at hz
      linarith
    have hd3 : ∀ t ∈ s, deriv (deriv^[2] g1) t = 0 := fun t ht ↦ by
      have hev : (fun τ ↦ 2 * g1 τ * deriv^[2] g1 τ - (deriv g1 τ) ^ 2 + c1) =ᶠ[𝓝 t]
          fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hs_open.mem_nhds ht) hpoly_eq
      have hd_lhs : HasDerivAt (fun τ ↦ 2 * g1 τ * deriv^[2] g1 τ - (deriv g1 τ) ^ 2 + c1)
          (2 * g1 t * deriv (deriv^[2] g1) t) t := by
        have h1 := ((hg1 t ht).hasDerivAt.const_mul 2).fun_mul (hg1'' t ht).hasDerivAt
        have h2 := ((hg1' t ht).hasDerivAt.fun_pow 2)
        refine ((h1.fun_sub h2).add_const c1).congr_deriv ?_
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        ring
      have hprod : 2 * g1 t * deriv (deriv^[2] g1) t = 0 :=
        hd_lhs.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero two_ne_zero (hg1_pos t ht).ne')
    let b2 : ℝ := deriv^[2] g1 t₀ / 2
    have hdd_eq : ∀ t ∈ s, deriv^[2] g1 t = 2 * b2 := fun t ht ↦ by
      have hc := hs_open.is_const_of_deriv_eq_zero hs_conn
        (fun τ hτ ↦ (hg1'' τ hτ).differentiableWithinAt) hd3 ht ht₀
      dsimp only [b2]; linarith
    let b1 : ℝ := deriv g1 t₀ - 2 * b2 * t₀
    have hd1_zero : ∀ t ∈ s, HasDerivAt (fun τ ↦ deriv g1 τ - 2 * b2 * τ) 0 t := fun t ht ↦ by
      refine ((hg1' t ht).hasDerivAt.fun_sub ((hasDerivAt_id' t).const_mul (2 * b2))).congr_deriv ?_
      change deriv^[2] g1 t - 2 * b2 * 1 = 0
      rw [hdd_eq t ht]; ring
    have hd_eq : ∀ t ∈ s, deriv g1 t = b1 + 2 * b2 * t := fun t ht ↦ by
      have hc := hs_open.is_const_of_deriv_eq_zero hs_conn
        (fun τ hτ ↦ (hd1_zero τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ (hd1_zero τ hτ).deriv) ht ht₀
      dsimp only [b1] at hc ⊢; linarith
    let b0 : ℝ := g1 t₀ - b1 * t₀ - b2 * t₀ ^ 2
    have hd0_zero : ∀ t ∈ s, HasDerivAt (fun τ ↦ g1 τ - b1 * τ - b2 * τ ^ 2) 0 t := fun t ht ↦ by
      refine (((hg1 t ht).hasDerivAt.fun_sub ((hasDerivAt_id' t).const_mul b1)).fun_sub
        (((hasDerivAt_id' t).fun_pow 2).const_mul b2)).congr_deriv ?_
      rw [hd_eq t ht]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring
    have hg1_eq : ∀ t ∈ s, g1 t = b0 + b1 * t + b2 * t ^ 2 := fun t ht ↦ by
      have hc := hs_open.is_const_of_deriv_eq_zero hs_conn
        (fun τ hτ ↦ (hd0_zero τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ (hd0_zero τ hτ).deriv) ht ht₀
      dsimp only [b0] at hc ⊢; linarith
    refine ⟨b0, b1, b2, hg1_eq, ?_⟩
    have hp0 := hpoly_eq t₀ ht₀
    rw [hg1_eq t₀ ht₀, hd_eq t₀ ht₀, hdd_eq t₀ ht₀] at hp0
    linarith
  · rintro ⟨b0, b1, b2, hg1_eq, hc1⟩ t ht
    have hqd : ∀ τ, HasDerivAt (fun σ ↦ b0 + b1 * σ + b2 * σ ^ 2) (b1 + 2 * b2 * τ) τ := fun τ ↦
      ((((hasDerivAt_id' τ).const_mul b1).const_add b0).fun_add
        (((hasDerivAt_id' τ).fun_pow 2).const_mul b2)).congr_deriv (by ring)
    have hdg1_ev : deriv g1 =ᶠ[𝓝 t] fun τ ↦ b1 + 2 * b2 * τ :=
      Filter.eventually_of_mem (hs_open.mem_nhds ht) fun τ hτ ↦ by
        have hev : g1 =ᶠ[𝓝 τ] fun σ ↦ b0 + b1 * σ + b2 * σ ^ 2 :=
          Filter.eventually_of_mem (hs_open.mem_nhds hτ) hg1_eq
        rw [hev.deriv_eq, (hqd τ).deriv]
    have hdg1_t : deriv g1 t = b1 + 2 * b2 * t := hdg1_ev.self_of_nhds
    have hddg1_t : deriv^[2] g1 t = 2 * b2 := by
      change deriv (deriv g1) t = _
      rw [hdg1_ev.deriv_eq]
      exact ((((hasDerivAt_id' t).const_mul (2 * b2)).const_add b1).congr_deriv (by ring)).deriv
    have hne : g1 t ≠ 0 := (hg1_pos t ht).ne'
    rw [hddg1_t, hdg1_t, hc1]; have hgt := hg1_eq t ht
    field_simp [hne]; rw [hgt]; ring

private lemma quadratic_deriv_and_harmonic (b0 b1 b2 t : ℝ) :
    let g1 : ℝ → ℝ := fun τ ↦ b0 + b1 * τ + b2 * τ ^ 2
    deriv g1 t = b1 + 2 * b2 * t ∧ deriv^[2] g1 t = 2 * b2 ∧
      (0 < g1 t → deriv^[2] g1 t / (4 * g1 t) - (1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 +
        (b1 ^ 2 - 4 * b2 * b0) / (8 * g1 t ^ 2) = 0) := by
  intro g1
  have hd1 : ∀ τ, HasDerivAt g1 (b1 + 2 * b2 * τ) τ := fun τ ↦
    ((((hasDerivAt_id' τ).const_mul b1).const_add b0).fun_add
      (((hasDerivAt_id' τ).fun_pow 2).const_mul b2)).congr_deriv (by ring)
  have hdg1 : deriv g1 = fun τ ↦ b1 + 2 * b2 * τ := funext fun τ ↦ (hd1 τ).deriv
  have hddg1 : deriv^[2] g1 t = 2 * b2 := by
    change deriv (deriv g1) t = _; rw [hdg1]
    exact ((((hasDerivAt_id' t).const_mul (2 * b2)).const_add b1).congr_deriv (by ring)).deriv
  refine ⟨congr_fun hdg1 t, hddg1, fun hpos ↦ ?_⟩
  have hne : g1 t ≠ 0 := hpos.ne'
  rw [congr_fun hdg1 t, hddg1]; dsimp only [g1] at hne ⊢; field_simp [hne]; ring

/-- **Integrable time-dependent Yukawa potential**: for
$g_1(t) = b_0 + b_1 t + b_2 t^2 > 0$, $c_1 = b_1^2 - 4 b_2 b_0$, and $\bar{F}(u) = 2 k e^{-u} / u$,
`reducedQfiCentralPotential` coincides with `yukawaPotential` for $A(t) = k / \sqrt{g_1(t)}$ and
$B(t) = 1 / \sqrt{g_1(t)}$. -/
theorem yukawa_integrable_potential_eq {b0 b1 b2 k t r : ℝ}
    (hg1_pos : 0 < b0 + b1 * t + b2 * t ^ 2) (hr : r ≠ 0) :
    let g1 : ℝ → ℝ := fun τ ↦ b0 + b1 * τ + b2 * τ ^ 2
    let A : ℝ → ℝ := fun τ ↦ k / Real.sqrt (g1 τ)
    let B : ℝ → ℝ := fun τ ↦ 1 / Real.sqrt (g1 τ)
    reducedQfiCentralPotential g1 (b1 ^ 2 - 4 * b2 * b0) (fun u ↦ 2 * k * Real.exp (-u) / u) t r =
      yukawaPotential A B t r := by
  intro g1 A B
  have hharm := (quadratic_deriv_and_harmonic b0 b1 b2 t).2.2 hg1_pos
  have hg1_p : 0 < g1 t := hg1_pos
  have hsg : Real.sqrt (g1 t) ≠ 0 := (Real.sqrt_pos.mpr hg1_p).ne'
  have hsq : Real.sqrt (g1 t) ^ 2 = g1 t := Real.sq_sqrt hg1_p.le
  rw [reducedQfiCentralPotential_def, hharm, neg_zero, zero_mul, zero_add, yukawaPotential_def]
  dsimp only [A, B]
  have hexp : -(r / Real.sqrt (g1 t)) = -(1 / Real.sqrt (g1 t)) * r := by ring
  rw [hexp]; field_simp [hg1_p.ne', hsg, hr]; rw [hsq]; ring

/-- Conservation of the associated QFI along any polar solution of the integrable
time-dependent Yukawa potential on an open preconnected set `s` where
$b_0 + b_1 t + b_2 t^2 > 0$. -/
theorem yukawa_qfi_const_along_polarCentralSol {b0 b1 b2 k L3 : ℝ} {r θ : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hg1_pos : ∀ t ∈ s, 0 < b0 + b1 * t + b2 * t ^ 2)
    (hsol : IsPolarCentralSol
      (yukawaPotential (fun τ ↦ k / Real.sqrt (b0 + b1 * τ + b2 * τ ^ 2))
        (fun τ ↦ 1 / Real.sqrt (b0 + b1 * τ + b2 * τ ^ 2))) L3 r θ s)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    let g1 : ℝ → ℝ := fun τ ↦ b0 + b1 * τ + b2 * τ ^ 2
    let Fbar : ℝ → ℝ := fun u ↦ 2 * k * Real.exp (-u) / u
    reducedQfi g1 (b1 ^ 2 - 4 * b2 * b0) Fbar L3 t₀ (r t₀) (deriv r t₀) =
      reducedQfi g1 (b1 ^ 2 - 4 * b2 * b0) Fbar L3 t₁ (r t₁) (deriv r t₁) := by
  intro g1 Fbar
  have hsol' : IsPolarCentralSol (reducedQfiCentralPotential g1 (b1 ^ 2 - 4 * b2 * b0) Fbar)
      L3 r θ s :=
    isPolarCentralSol_congr_pos hsol fun t ht ρ hρ ↦
      (yukawa_integrable_potential_eq (hg1_pos t ht) hρ.ne').symm
  have hg1_d : ∀ t, DifferentiableAt ℝ g1 t := fun t ↦
    (((differentiableAt_id (𝕜 := ℝ)).const_mul b1).const_add b0).fun_add
      (((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul b2)
  have hg1_d' : ∀ t, DifferentiableAt ℝ (deriv g1) t := fun t ↦ by
    have hd : deriv g1 = fun τ ↦ b1 + 2 * b2 * τ :=
      funext fun τ ↦ (quadratic_deriv_and_harmonic b0 b1 b2 τ).1
    rw [hd]; exact ((differentiableAt_id (𝕜 := ℝ)).const_mul (2 * b2)).const_add b1
  have hFbar_d : ∀ t ∈ s, DifferentiableAt ℝ Fbar (r t / Real.sqrt (g1 t)) := fun t ht ↦ by
    have hu_pos : 0 < r t / Real.sqrt (g1 t) :=
      div_pos ((isPolarCentralSol_iff.mp hsol) t ht).1 (Real.sqrt_pos.mpr (hg1_pos t ht))
    exact (((Real.differentiable_exp.differentiableAt.comp _
      (differentiableAt_id (𝕜 := ℝ)).fun_neg).const_mul (2 * k)).fun_div
      (differentiableAt_id (𝕜 := ℝ)) hu_pos.ne')
  exact reducedQfi_const_along_polarCentralSol hs_open hs_conn hsol' hg1_pos
    (fun t _ ↦ hg1_d t) (fun t _ ↦ hg1_d' t) hFbar_d ht₀ ht₁

private lemma inv_two_mul_div_rpow_sqrt {x r k p : ℝ} (hx : 0 < x) (hr : 0 < r) :
    (1 / (2 * x)) * (2 * k / (r / Real.sqrt x) ^ p) = k * x ^ ((p - 2) / 2) / r ^ p := by
  rw [Real.div_rpow hr.le (Real.sqrt_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  have hsplit : (1 / 2 : ℝ) * p = (p - 2) / 2 + 1 := by ring
  rw [hsplit, Real.rpow_add hx, Real.rpow_one]
  have hxp : x ^ ((p - 2) / 2) * x ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos hx _).ne' hx.ne'
  have hrp : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr p).ne'
  field_simp [hx.ne', hrp, hxp]

/-- **Integrable time-dependent interatomic pair potential**: for
$g_1(t) = b_0 + b_1 t + b_2 t^2 > 0$, $c_1 = b_1^2 - 4 b_2 b_0$, and
$\bar{F}(u) = 2 k_1 / u^m - 2 k_2 / u^n$ ($r > 0$), `reducedQfiCentralPotential` coincides with
`interatomicPotential A B m n` where $A(t) = k_1 g_1(t)^{(m-2)/2}$ and
$B(t) = k_2 g_1(t)^{(n-2)/2}$. -/
theorem interatomic_integrable_potential_eq {b0 b1 b2 k1 k2 m n t r : ℝ}
    (hg1_pos : 0 < b0 + b1 * t + b2 * t ^ 2) (hr : 0 < r) :
    let g1 : ℝ → ℝ := fun τ ↦ b0 + b1 * τ + b2 * τ ^ 2
    let A : ℝ → ℝ := fun τ ↦ k1 * (g1 τ) ^ ((m - 2) / 2)
    let B : ℝ → ℝ := fun τ ↦ k2 * (g1 τ) ^ ((n - 2) / 2)
    reducedQfiCentralPotential g1 (b1 ^ 2 - 4 * b2 * b0)
        (fun u ↦ 2 * k1 / u ^ m - 2 * k2 / u ^ n) t r =
      interatomicPotential A B m n t r := by
  intro g1 A B
  have hharm := (quadratic_deriv_and_harmonic b0 b1 b2 t).2.2 hg1_pos
  rw [reducedQfiCentralPotential_def, hharm, neg_zero, zero_mul, zero_add, interatomicPotential_def,
    mul_sub, inv_two_mul_div_rpow_sqrt hg1_pos hr, inv_two_mul_div_rpow_sqrt hg1_pos hr]

/-- Conservation of the associated QFI along any polar solution of the integrable
time-dependent interatomic potential on an open preconnected set `s` where
$b_0 + b_1 t + b_2 t^2 > 0$. -/
theorem interatomic_qfi_const_along_polarCentralSol {b0 b1 b2 k1 k2 m n L3 : ℝ} {r θ : ℝ → ℝ}
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hg1_pos : ∀ t ∈ s, 0 < b0 + b1 * t + b2 * t ^ 2)
    (hsol : IsPolarCentralSol
      (interatomicPotential (fun τ ↦ k1 * (b0 + b1 * τ + b2 * τ ^ 2) ^ ((m - 2) / 2))
        (fun τ ↦ k2 * (b0 + b1 * τ + b2 * τ ^ 2) ^ ((n - 2) / 2)) m n) L3 r θ s)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    let g1 : ℝ → ℝ := fun τ ↦ b0 + b1 * τ + b2 * τ ^ 2
    let Fbar : ℝ → ℝ := fun u ↦ 2 * k1 / u ^ m - 2 * k2 / u ^ n
    reducedQfi g1 (b1 ^ 2 - 4 * b2 * b0) Fbar L3 t₀ (r t₀) (deriv r t₀) =
      reducedQfi g1 (b1 ^ 2 - 4 * b2 * b0) Fbar L3 t₁ (r t₁) (deriv r t₁) := by
  intro g1 Fbar
  have hsol' : IsPolarCentralSol (reducedQfiCentralPotential g1 (b1 ^ 2 - 4 * b2 * b0) Fbar)
      L3 r θ s :=
    isPolarCentralSol_congr_pos hsol fun t ht ρ hρ ↦
      (interatomic_integrable_potential_eq (hg1_pos t ht) hρ).symm
  have hg1_d : ∀ t, DifferentiableAt ℝ g1 t := fun t ↦
    (((differentiableAt_id (𝕜 := ℝ)).const_mul b1).const_add b0).fun_add
      (((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul b2)
  have hg1_d' : ∀ t, DifferentiableAt ℝ (deriv g1) t := fun t ↦ by
    have hd : deriv g1 = fun τ ↦ b1 + 2 * b2 * τ :=
      funext fun τ ↦ (quadratic_deriv_and_harmonic b0 b1 b2 τ).1
    rw [hd]; exact ((differentiableAt_id (𝕜 := ℝ)).const_mul (2 * b2)).const_add b1
  have hFbar_d : ∀ t ∈ s, DifferentiableAt ℝ Fbar (r t / Real.sqrt (g1 t)) := fun t ht ↦ by
    have hu_pos : 0 < r t / Real.sqrt (g1 t) :=
      div_pos ((isPolarCentralSol_iff.mp hsol) t ht).1 (Real.sqrt_pos.mpr (hg1_pos t ht))
    have hd_pow : ∀ p : ℝ, DifferentiableAt ℝ (fun u : ℝ ↦ u ^ p) (r t / Real.sqrt (g1 t)) :=
      fun p ↦ (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).differentiableAt
    exact ((differentiableAt_const (2 * k1)).fun_div (hd_pow m)
      (Real.rpow_pos_of_pos hu_pos m).ne').fun_sub
      ((differentiableAt_const (2 * k2)).fun_div (hd_pow n) (Real.rpow_pos_of_pos hu_pos n).ne')
  exact reducedQfi_const_along_polarCentralSol hs_open hs_conn hsol' hg1_pos
    (fun t _ ↦ hg1_d t) (fun t _ ↦ hg1_d' t) hFbar_d ht₀ ht₁

/-- **Integrable time-dependent Lennard-Jones 12-6 potential**: setting $m = 12$
and $n = 6$ yields $A(t) = k_1 (b_0 + b_1 t + b_2 t^2)^5$ and $B(t) = k_2 (b_0 + b_1 t + b_2 t^2)^2$
with exact QFI conservation along `IsPolarCentralSol`. -/
theorem lennardJones_integrable_corollary {b0 b1 b2 k1 k2 L3 : ℝ} {r θ : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hg1_pos : ∀ t ∈ s, 0 < b0 + b1 * t + b2 * t ^ 2) :
    let g1 : ℝ → ℝ := fun τ ↦ b0 + b1 * τ + b2 * τ ^ 2
    let A : ℝ → ℝ := fun τ ↦ k1 * (g1 τ) ^ 5
    let B : ℝ → ℝ := fun τ ↦ k2 * (g1 τ) ^ 2
    let Fbar : ℝ → ℝ := fun u ↦ 2 * k1 / u ^ (12 : ℝ) - 2 * k2 / u ^ (6 : ℝ)
    (∀ t ∈ s, ∀ ρ : ℝ, 0 < ρ →
      reducedQfiCentralPotential g1 (b1 ^ 2 - 4 * b2 * b0) Fbar t ρ =
        lennardJonesPotential A B t ρ) ∧
      (IsPolarCentralSol (lennardJonesPotential A B) L3 r θ s →
        ∀ t₀ ∈ s, ∀ t₁ ∈ s,
          reducedQfi g1 (b1 ^ 2 - 4 * b2 * b0) Fbar L3 t₀ (r t₀) (deriv r t₀) =
            reducedQfi g1 (b1 ^ 2 - 4 * b2 * b0) Fbar L3 t₁ (r t₁) (deriv r t₁)) := by
  intro g1 A B Fbar
  have hAB : ∀ τ ρ : ℝ,
      interatomicPotential (fun σ ↦ k1 * (g1 σ) ^ (((12 : ℝ) - 2) / 2))
        (fun σ ↦ k2 * (g1 σ) ^ (((6 : ℝ) - 2) / 2)) 12 6 τ ρ =
        lennardJonesPotential A B τ ρ := fun τ ρ ↦ by
    rw [lennardJonesPotential_def, interatomicPotential_def, interatomicPotential_def]
    have h5 : ((12 : ℝ) - 2) / 2 = ((5 : ℕ) : ℝ) := by norm_num
    have h2 : ((6 : ℝ) - 2) / 2 = ((2 : ℕ) : ℝ) := by norm_num
    rw [h5, h2, Real.rpow_natCast, Real.rpow_natCast]
  refine ⟨fun t ht ρ hρ ↦ ?_, fun hsol t₀ ht₀ t₁ ht₁ ↦ ?_⟩
  · rw [interatomic_integrable_potential_eq (hg1_pos t ht) hρ, hAB]
  · have hsol_ia : IsPolarCentralSol
        (interatomicPotential (fun σ ↦ k1 * (g1 σ) ^ (((12 : ℝ) - 2) / 2))
          (fun σ ↦ k2 * (g1 σ) ^ (((6 : ℝ) - 2) / 2)) 12 6) L3 r θ s :=
      isPolarCentralSol_congr_pos hsol fun t _ ρ _ ↦ (hAB t ρ).symm
    exact interatomic_qfi_const_along_polarCentralSol hs_open hs_conn hg1_pos hsol_ia ht₀ ht₁

end YukawaAndInteratomic

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma hasDerivAt_scale_sqrt_one_add_sq (u0 t : ℝ) :
    HasDerivAt (fun τ ↦ u0 * Real.sqrt (1 + τ ^ 2)) (u0 * t / Real.sqrt (1 + t ^ 2)) t ∧
      HasDerivAt (fun τ ↦ u0 * τ / Real.sqrt (1 + τ ^ 2))
        (u0 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) t := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hsg : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hp.le
  have hs : HasDerivAt (fun τ ↦ Real.sqrt (1 + τ ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := by
    refine ((((hasDerivAt_id' t).fun_pow 2).const_add 1).sqrt hp.ne').congr_deriv ?_; ring
  refine ⟨(hs.const_mul u0).congr_deriv (by ring), ?_⟩
  refine (((hasDerivAt_id' t).const_mul u0).fun_div hs hsg).congr_deriv ?_
  field_simp [hp.ne', hsg]; rw [hsq]; ring

private lemma isPolarCentralSol_scale_sqrt_one_add_sq {V : ℝ → ℝ → ℝ} {u0 L3 : ℝ} (hu0 : 0 < u0)
    (hVr : ∀ t, radialDeriv V t (u0 * Real.sqrt (1 + t ^ 2)) =
      (L3 ^ 2 / u0 ^ 3 - u0) / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) :
    IsPolarCentralSol V L3 (fun t ↦ u0 * Real.sqrt (1 + t ^ 2))
      (fun t ↦ (L3 / u0 ^ 2) * Real.arctan t) Set.univ := by
  let r : ℝ → ℝ := fun t ↦ u0 * Real.sqrt (1 + t ^ 2)
  let θ : ℝ → ℝ := fun t ↦ (L3 / u0 ^ 2) * Real.arctan t
  have hrd : deriv r = fun τ ↦ u0 * τ / Real.sqrt (1 + τ ^ 2) :=
    funext fun τ ↦ (hasDerivAt_scale_sqrt_one_add_sq u0 τ).1.deriv
  have hθ1 : ∀ t, HasDerivAt θ ((L3 / u0 ^ 2) / (1 + t ^ 2)) t := fun t ↦
    ((Real.hasDerivAt_arctan t).const_mul (L3 / u0 ^ 2)).congr_deriv (by ring)
  have hθd : deriv θ = fun τ ↦ (L3 / u0 ^ 2) / (1 + τ ^ 2) := funext fun τ ↦ (hθ1 τ).deriv
  refine isPolarCentralSol_iff.mpr fun t _ ↦ ?_
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hsg_pos := Real.sqrt_pos.mpr hp
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hp.le
  have hr1 := (hasDerivAt_scale_sqrt_one_add_sq u0 t).1
  have hr2 : HasDerivAt (deriv r) (u0 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) t := by
    rw [hrd]; exact (hasDerivAt_scale_sqrt_one_add_sq u0 t).2
  refine ⟨mul_pos hu0 hsg_pos, hr1.deriv ▸ hr1, (hθ1 t).deriv ▸ hθ1 t, ?_, ?_⟩
  · refine hr2.congr_deriv ?_
    rw [hθd, hVr t]; dsimp only [r]
    field_simp [hp.ne', hsg_pos.ne', hu0.ne']; rw [hsq]; ring
  · rw [hθd]; dsimp only [r]; rw [mul_pow, hsq]; field_simp [hp.ne', hu0.ne']

/-- Concrete non-autonomous 2D oscillator witness: for $g_1(t) = 1 + t^2 > 0$,
$c_0 = 8$, $L_3 = 2$, the potential $V(t, r) = \frac{3 r^2}{2 (1 + t^2)^2}$ is strictly
time-dependent and admits the global polar orbit $r(t) = \sqrt{1 + t^2}$, $\theta(t) = 2 \arctan t$
on `Set.univ` with conserved `oscillatorQfi = 8`. -/
theorem oscillator_witness :
    let g1 : ℝ → ℝ := fun t ↦ 1 + t ^ 2
    let V : ℝ → ℝ → ℝ := oscillatorQfiPotential g1 8
    let r : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
    let θ : ℝ → ℝ := fun t ↦ 2 * Real.arctan t
    (∀ t, 0 < g1 t) ∧ V 0 1 ≠ V 1 1 ∧
      IsPolarCentralSol V 2 r θ Set.univ ∧
      (∀ t, oscillatorQfi g1 8 2 t (r t) (deriv r t) = 8) := by
  intro g1 V r θ
  have hg1_pos : ∀ t, 0 < g1 t := fun t ↦ by dsimp only [g1]; positivity
  have hg1_d : deriv g1 = fun t ↦ 2 * t := funext fun t ↦
    ((((hasDerivAt_id' t).fun_pow 2).const_add 1).congr_deriv (by ring)).deriv
  have hg1_dd : ∀ t, deriv^[2] g1 t = 2 := fun t ↦ by
    change deriv (deriv g1) t = 2; rw [hg1_d]
    exact (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)).deriv
  have hV_simp : ∀ t ρ, V t ρ = (3 / 2 : ℝ) / (1 + t ^ 2) ^ 2 * ρ ^ 2 := fun t ρ ↦ by
    dsimp only [V]; rw [oscillatorQfiPotential_def, hg1_d, hg1_dd t]
    have hp : 1 + t ^ 2 ≠ 0 := (hg1_pos t).ne'
    dsimp only [g1]; field_simp [hp]; ring
  have hrd : deriv r = fun τ ↦ τ / Real.sqrt (1 + τ ^ 2) := funext fun τ ↦ by
    simpa only [r, one_mul] using (hasDerivAt_scale_sqrt_one_add_sq 1 τ).1.deriv
  have hsol : IsPolarCentralSol V 2 r θ Set.univ := by
    have hs := isPolarCentralSol_scale_sqrt_one_add_sq (V := V) (u0 := 1) (L3 := 2) zero_lt_one
      fun t ↦ by
        have hd := (((hasDerivAt_id' (1 * Real.sqrt (1 + t ^ 2))).fun_pow 2).const_mul
          ((3 / 2 : ℝ) / (1 + t ^ 2) ^ 2))
        rw [radialDeriv_def, show V t = fun ρ ↦ (3 / 2 : ℝ) / (1 + t ^ 2) ^ 2 * ρ ^ 2 from
          funext (hV_simp t), hd.deriv]
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
        have hp : 0 < 1 + t ^ 2 := hg1_pos t
        field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne']; rw [Real.sq_sqrt hp.le]; ring
    have hr_eq : (fun t ↦ 1 * Real.sqrt (1 + t ^ 2)) = r := funext fun t ↦ one_mul _
    have hθ_eq : (fun t ↦ (2 / 1 ^ 2 : ℝ) * Real.arctan t) = θ :=
      funext fun t ↦ by dsimp only [θ]; ring
    rwa [hr_eq, hθ_eq] at hs
  refine ⟨hg1_pos, ?_, hsol, fun t ↦ ?_⟩
  · rw [hV_simp 0 1, hV_simp 1 1]; norm_num
  · have hconst := (oscillatorQfi_const_along_polarCentralSol isOpen_univ isPreconnected_univ
      hsol (fun τ _ ↦ hg1_pos τ)
      (fun τ _ ↦ (((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_add 1))
      (fun τ _ ↦ by rw [hg1_d]; exact (differentiableAt_id (𝕜 := ℝ)).const_mul 2)
      (Set.mem_univ t) (Set.mem_univ 0)).1
    rw [hconst, oscillatorQfi_def, hrd, hg1_d]
    dsimp only [r, g1]; norm_num

/-- Concrete non-autonomous integrable Yukawa witness: with $b_0 = 1$, $b_1 = 0$,
$b_2 = 1$ ($g_1(t) = 1 + t^2 > 0$), $k = 2 e^2 > 0$, $L_3 = 2$, the time-dependent Yukawa potential
admits the global polar orbit $r(t) = 2 \sqrt{1 + t^2}$, $\theta(t) = \frac{1}{2} \arctan t$ on
`Set.univ` with constant `reducedQfi = 7`. -/
theorem yukawa_integrable_witness :
    let g1 : ℝ → ℝ := fun t ↦ 1 + 0 * t + 1 * t ^ 2
    let k : ℝ := 2 * Real.exp 2
    let A : ℝ → ℝ := fun t ↦ k / Real.sqrt (g1 t)
    let B : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (g1 t)
    let r : ℝ → ℝ := fun t ↦ 2 * Real.sqrt (1 + t ^ 2)
    let θ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.arctan t
    let Fbar : ℝ → ℝ := fun u ↦ 2 * k * Real.exp (-u) / u
    (∀ t, 0 < g1 t) ∧ A 0 ≠ A 1 ∧ B 0 ≠ B 1 ∧
      IsPolarCentralSol (yukawaPotential A B) 2 r θ Set.univ ∧
      (∀ t, reducedQfi g1 (0 ^ 2 - 4 * 1 * 1) Fbar 2 t (r t) (deriv r t) = 7) := by
  intro g1 k A B r θ Fbar
  have hg1_eq : ∀ t, g1 t = 1 + t ^ 2 := fun t ↦ by dsimp only [g1]; ring
  have hg1_pos : ∀ t, 0 < g1 t := fun t ↦ by rw [hg1_eq t]; positivity
  have hrd : deriv r = fun τ ↦ 2 * τ / Real.sqrt (1 + τ ^ 2) :=
    funext fun τ ↦ (hasDerivAt_scale_sqrt_one_add_sq 2 τ).1.deriv
  have hsol : IsPolarCentralSol (yukawaPotential A B) 2 r θ Set.univ := by
    have hs := isPolarCentralSol_scale_sqrt_one_add_sq (V := yukawaPotential A B) (u0 := 2)
      (L3 := 2) two_pos fun t ↦ by
        have hp : 0 < 1 + t ^ 2 := by positivity
        have hsg_pos := Real.sqrt_pos.mpr hp
        have hr_pos : 0 < 2 * Real.sqrt (1 + t ^ 2) := mul_pos two_pos hsg_pos
        rw [radialDeriv_def, show yukawaPotential A B t =
          fun ρ ↦ A t * Real.exp (-B t * ρ) / ρ from funext (yukawaPotential_def A B t)]
        have hd_num : HasDerivAt (fun ρ ↦ A t * Real.exp (-B t * ρ))
            (A t * (Real.exp (-B t * r t) * (-B t))) (r t) :=
          (((hasDerivAt_id' (r t)).const_mul (-B t)).congr_deriv (by ring)).exp.const_mul (A t)
        change deriv _ (r t) = _
        rw [(hd_num.fun_div (hasDerivAt_id' (r t)) hr_pos.ne').deriv]
        dsimp only [A, B, r, k]; rw [hg1_eq t]
        have harg : -(1 / Real.sqrt (1 + t ^ 2)) * (2 * Real.sqrt (1 + t ^ 2)) = -2 := by
          field_simp [hsg_pos.ne']
        rw [harg, Real.exp_neg]
        field_simp [hp.ne', hsg_pos.ne', Real.exp_ne_zero 2]
        ring_nf; rw [Real.sq_sqrt hp.le]; ring
    have hθ_eq : (fun t ↦ (2 / 2 ^ 2 : ℝ) * Real.arctan t) = θ :=
      funext fun t ↦ by dsimp only [θ]; ring
    rwa [hθ_eq] at hs
  have hs2_ne : Real.sqrt 2 ≠ 1 := by
    intro h; have h2 : Real.sqrt 2 ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt two_pos.le] at h2; norm_num at h2
  refine ⟨hg1_pos, ?_, ?_, hsol, fun t ↦ ?_⟩
  · dsimp only [A, k]; rw [hg1_eq 0, hg1_eq 1]; norm_num
    intro h; have he : Real.exp 2 ≠ 0 := Real.exp_ne_zero 2
    apply hs2_ne; field_simp [he, (Real.sqrt_pos.mpr two_pos).ne'] at h; linarith
  · dsimp only [B]; rw [hg1_eq 0, hg1_eq 1]; norm_num
  · have hconst := yukawa_qfi_const_along_polarCentralSol isOpen_univ isPreconnected_univ
      (fun τ _ ↦ hg1_pos τ) hsol (Set.mem_univ t) (Set.mem_univ 0)
    rw [hconst, reducedQfi_def, (quadratic_deriv_and_harmonic 1 0 1 0).1, hrd]
    dsimp only [Fbar, r, k]; norm_num
    rw [Real.exp_neg]; field_simp [Real.exp_ne_zero 2]; ring

/-- Concrete non-autonomous integrable Lennard-Jones 12-6 witness: with
$b_0 = 1$, $b_1 = 0$, $b_2 = 1$ ($g_1(t) = 1 + t^2 > 0$), $k_1 = 2 > 0$, $k_2 = 4 > 0$, $L_3 = 1$,
the potential $V(t, r) = 2 (1 + t^2)^5 / r^{12} - 4 (1 + t^2)^2 / r^6$ admits the global polar
orbit $r(t) = \sqrt{1 + t^2}$, $\theta(t) = \arctan t$ on `Set.univ` with constant
`reducedQfi = -2`. -/
theorem lennardJones_integrable_witness :
    let g1 : ℝ → ℝ := fun t ↦ 1 + 0 * t + 1 * t ^ 2
    let A : ℝ → ℝ := fun t ↦ 2 * (g1 t) ^ 5
    let B : ℝ → ℝ := fun t ↦ 4 * (g1 t) ^ 2
    let r : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
    let θ : ℝ → ℝ := Real.arctan
    let Fbar : ℝ → ℝ := fun u ↦ 2 * 2 / u ^ (12 : ℝ) - 2 * 4 / u ^ (6 : ℝ)
    (∀ t, 0 < g1 t) ∧ A 0 ≠ A 1 ∧ B 0 ≠ B 1 ∧
      IsPolarCentralSol (lennardJonesPotential A B) 1 r θ Set.univ ∧
      (∀ t, reducedQfi g1 (0 ^ 2 - 4 * 1 * 1) Fbar 1 t (r t) (deriv r t) = -2) := by
  intro g1 A B r θ Fbar
  have hg1_eq : ∀ t, g1 t = 1 + t ^ 2 := fun t ↦ by dsimp only [g1]; ring
  have hg1_pos : ∀ t, 0 < g1 t := fun t ↦ by rw [hg1_eq t]; positivity
  have hrd : deriv r = fun τ ↦ τ / Real.sqrt (1 + τ ^ 2) := funext fun τ ↦ by
    simpa only [r, one_mul] using (hasDerivAt_scale_sqrt_one_add_sq 1 τ).1.deriv
  have hsol : IsPolarCentralSol (lennardJonesPotential A B) 1 r θ Set.univ := by
    have hs := isPolarCentralSol_scale_sqrt_one_add_sq (V := lennardJonesPotential A B)
      (u0 := 1) (L3 := 1) zero_lt_one fun t ↦ by
        have hp : 0 < 1 + t ^ 2 := by positivity
        have hsg_pos := Real.sqrt_pos.mpr hp
        have hr_ne : r t ≠ 0 := hsg_pos.ne'
        have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hp.le
        rw [one_mul, radialDeriv_def]
        have hev : lennardJonesPotential A B t =ᶠ[𝓝 (r t)]
            fun ρ ↦ A t / ρ ^ 12 - B t / ρ ^ 6 :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hsg_pos) fun ρ _ ↦ by
            dsimp only; rw [lennardJonesPotential_def, interatomicPotential_def]; norm_cast
        change deriv (lennardJonesPotential A B t) (r t) = _
        rw [hev.deriv_eq]
        have hd12 : HasDerivAt (fun ρ : ℝ ↦ A t / ρ ^ 12) (-12 * A t / (r t) ^ 13) (r t) := by
          refine ((hasDerivAt_const (r t) (A t)).fun_div ((hasDerivAt_id' (r t)).fun_pow 12)
            (pow_ne_zero 12 hr_ne)).congr_deriv ?_
          field_simp [hr_ne]; ring
        have hd6 : HasDerivAt (fun ρ : ℝ ↦ B t / ρ ^ 6) (-6 * B t / (r t) ^ 7) (r t) := by
          refine ((hasDerivAt_const (r t) (B t)).fun_div ((hasDerivAt_id' (r t)).fun_pow 6)
            (pow_ne_zero 6 hr_ne)).congr_deriv ?_
          field_simp [hr_ne]; ring
        rw [(hd12.fun_sub hd6).deriv]; dsimp only [A, B, r]; rw [hg1_eq t]
        have hp13 : Real.sqrt (1 + t ^ 2) ^ 13 = (1 + t ^ 2) ^ 6 * Real.sqrt (1 + t ^ 2) := by
          calc Real.sqrt (1 + t ^ 2) ^ 13 =
                (Real.sqrt (1 + t ^ 2) ^ 2) ^ 6 * Real.sqrt (1 + t ^ 2) := by ring
            _ = (1 + t ^ 2) ^ 6 * Real.sqrt (1 + t ^ 2) := by rw [hsq]
        have hp7 : Real.sqrt (1 + t ^ 2) ^ 7 = (1 + t ^ 2) ^ 3 * Real.sqrt (1 + t ^ 2) := by
          calc Real.sqrt (1 + t ^ 2) ^ 7 =
                (Real.sqrt (1 + t ^ 2) ^ 2) ^ 3 * Real.sqrt (1 + t ^ 2) := by ring
            _ = (1 + t ^ 2) ^ 3 * Real.sqrt (1 + t ^ 2) := by rw [hsq]
        rw [hp13, hp7]; field_simp [hp.ne', hsg_pos.ne']; ring
    have hr_eq : (fun t ↦ 1 * Real.sqrt (1 + t ^ 2)) = r := funext fun t ↦ one_mul _
    have hθ_eq : (fun t ↦ (1 / 1 ^ 2 : ℝ) * Real.arctan t) = θ :=
      funext fun t ↦ by dsimp only [θ]; ring
    rwa [hr_eq, hθ_eq] at hs
  refine ⟨hg1_pos, ?_, ?_, hsol, fun t ↦ ?_⟩
  · dsimp only [A]; rw [hg1_eq 0, hg1_eq 1]; norm_num
  · dsimp only [B]; rw [hg1_eq 0, hg1_eq 1]; norm_num
  · have hconst := (lennardJones_integrable_corollary (k1 := 2) (k2 := 4) (L3 := 1) (r := r)
      (θ := θ) isOpen_univ isPreconnected_univ (fun τ _ ↦ hg1_pos τ)).2 hsol t (Set.mem_univ t)
      0 (Set.mem_univ 0)
    rw [hconst, reducedQfi_def, (quadratic_deriv_and_harmonic 1 0 1 0).1, hrd]
    dsimp only [Fbar, r]; norm_num

end Witnesses

end Papers.arxiv_2111_08624
