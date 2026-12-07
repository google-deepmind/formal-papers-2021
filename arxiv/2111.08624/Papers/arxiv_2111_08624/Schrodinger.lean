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
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Classical Orbit and 2D Polar Time-Dependent Schrödinger Equation

Formalization of Subsection 3.4 (`sec.app3`, `eq.e1`–`eq.e4`, `eq.schr10`–`eq.schr16`, L416–485)
of `arXiv:2111.08624v2` under standard Lean axioms:

1. **Classical central-force subsystem and orbit (`eq.e1`–`eq.e4`)**: specialization of Case b of
   the classification (`g1 = \phi^2 / 2`, `g2 = 0`, `F(u) = -\sqrt{2}\, k / u`) to
   `specialCentralPotential` and `specialCentralQfi`, bridge to `leachCaseIIIPotential`,
   conservation along polar trajectories (`specialCentralQfi_const_along_polarCentralSol`), the
   reciprocal-radius transformation $R = \phi / r$ (`specialCentral_hasDerivAt_R`,
   `specialCentral_eq_e3`), and integration of the planar polar orbit
   (`specialCentral_orbit_eq_e4`, `exists_specialCentral_orbit_eq_e4`).
2. **2D polar time-dependent Schrödinger equation (`eq.schr10`–`eq.schr16`)**: genuine complex
   partial-derivative operator `polarTdseResidual` and solution predicate `SatisfiesPolarTDSE`;
   exact residual covariance and solution transfer under the 2D polar scaling transformation with
   normalization prefactor $|\phi(t)|^{-1}$ (`tdseScaledWavefunction`, `polarTdseResidual_scaled`,
   `satisfiesPolarTDSE_scaled`); polar separation of variables (`separatedWavefunction`,
   `radialOdeResidual`, `satisfiesPolarTDSE_separated_iff`); closed-form radial eigenfunctions via
   canonical `Polynomial.genLaguerre` (`laguerreRadialFun`, `laguerreRadialFun_solves_schr13`);
   and the full time-dependent wavefunction (`specialCentralWavefunction`,
   `specialCentralWavefunction_satisfiesPolarTDSE`).
3. **2D polar normalization prefactor note (`tdseLiteralWavefunction`,
   `schr12_schr16_literal_fails_tdse`)**: proof that the printed 1D-style prefactor
   $|\phi(t)|^{-1/2}$ in `eq.schr12` and `eq.schr16` leaves a nonzero residual
   $\frac{i \hbar \dot{\phi}}{2 \phi} \psi_{\mathrm{lit}}$ under the 2D polar Laplacian
   $\partial_r^2 + \frac{1}{r}\partial_r + \frac{1}{r^2}\partial_\theta^2$, together with a
   concrete counterexample at $\phi(t) = e^t$.

## Main declarations

* Classical subsystem & orbit: `specialCentralPotential`, `specialCentralQfi`,
  `specialCentralPotential_eq_qfiCentralPotential`, `specialCentralQfi_eq_qfiFirstIntegral`,
  `specialCentralPotential_eq_leachCaseIII`, `specialCentralQfi_const_along_polarCentralSol`,
  `specialCentral_hasDerivAt_R`, `specialCentral_eq_e3`, `specialCentral_orbit_eq_e4`,
  `exists_specialCentral_orbit_eq_e4`.
* Quantum 2D polar TDSE: `polarTdseResidual`, `SatisfiesPolarTDSE`, `tdseScaledWavefunction`,
  `polarTdseResidual_scaled`, `satisfiesPolarTDSE_scaled`, `separatedWavefunction`,
  `radialOdeResidual`, `satisfiesPolarTDSE_separated_iff`, `laguerreRadialFun`,
  `laguerreRadialFun_solves_schr13`, `specialCentralWavefunction`,
  `specialCentralWavefunction_eq_scaled`, `specialCentralWavefunction_satisfiesPolarTDSE`.
* Prefactor discrepancy & counterexample: `tdseLiteralWavefunction`,
  `specialCentralLiteralWavefunction`, `polarTdseResidual_literal`,
  `schr12_schr16_literal_fails_tdse`.

## Source correspondence

* `eq.e1`, `eq.e2`: `specialCentralPotential`, `specialCentralQfi`,
  `specialCentralPotential_eq_qfiCentralPotential`, `specialCentralQfi_eq_qfiFirstIntegral`,
  `specialCentralPotential_eq_leachCaseIII`, `specialCentralQfi_const_along_polarCentralSol`.
* `eq.e3`, `eq.e4`: `specialCentral_hasDerivAt_R`, `specialCentral_eq_e3`,
  `specialCentral_orbit_eq_e4`, `exists_specialCentral_orbit_eq_e4`.
* `eq.schr12`: `tdseScaledWavefunction`, `polarTdseResidual_scaled`, `satisfiesPolarTDSE_scaled`.
* `eq.schr10`, `eq.schr11`: `separatedWavefunction`, `radialOdeResidual`,
  `satisfiesPolarTDSE_separated_iff`.
* `eq.schr13`–`eq.schr15`: `radialOdeResidual_coulombCentrifugal`, `laguerreRadialFun`,
  `laguerreRadialFun_solves_schr13`.
* `eq.schr16`: `specialCentralWavefunction`, `specialCentralWavefunction_eq_scaled`,
  `specialCentralWavefunction_satisfiesPolarTDSE`.

## Formalization Notes

* **2D polar scaling prefactor (`eq.schr12`, `eq.schr16`, `arXiv:2111.08624v2` L452, L482)**:
  formulas `eq.schr12` and `eq.schr16` carry the 1D prefactor $|\phi(t)|^{-1/2}$ rather than the
  2D polar prefactor $|\phi(t)|^{-1}$ required by the polar Jacobian $r\,dr\,d\theta$ and the
  $\frac{1}{r}\partial_r$ term in the 2D Laplacian. With $|\phi|^{-1/2}$, the TDSE residual equals
  $\frac{i \hbar \dot{\phi}}{2 \phi} \psi_{\mathrm{lit}}$ (`polarTdseResidual_literal`), which is
  nonzero for time-dependent $\phi$ (`schr12_schr16_literal_fails_tdse`). Replacing
  $|\phi|^{-1/2}$ by $|\phi|^{-1}$ yields an exact solution (`satisfiesPolarTDSE_scaled`,
  `specialCentralWavefunction_satisfiesPolarTDSE`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2111_08624

/-! ### 1. Classical Special Central Potential, QFI, and Orbit -/

section ClassicalOrbit

/-- Time-dependent oscillator-plus-Kepler-plus-centrifugal central potential
$V(t, r) = -\frac{\ddot{\phi}(t)}{2 \phi(t)} r^2 - \frac{k}{\phi(t)} r^{-1}
  - \frac{L_3^2}{2 r^2}$. -/
def specialCentralPotential (phi : ℝ → ℝ) (k L3 t r : ℝ) : ℝ :=
  -(deriv^[2] phi t / (2 * phi t)) * r ^ 2 - (k / phi t) * r⁻¹ - L3 ^ 2 / (2 * r ^ 2)

theorem specialCentralPotential_def (phi : ℝ → ℝ) (k L3 t r : ℝ) :
    specialCentralPotential phi k L3 t r =
      -(deriv^[2] phi t / (2 * phi t)) * r ^ 2 - (k / phi t) * r⁻¹ - L3 ^ 2 / (2 * r ^ 2) := rfl

/-- Quadratic first integral
$I(t, r, v) = \frac{1}{2}(\phi(t) v - \dot{\phi}(t) r)^2 - k \frac{\phi(t)}{r}$
associated with `specialCentralPotential`. -/
def specialCentralQfi (phi : ℝ → ℝ) (k t r v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (phi t * v - deriv phi t * r) ^ 2 - k * phi t / r

theorem specialCentralQfi_def (phi : ℝ → ℝ) (k t r v : ℝ) :
    specialCentralQfi phi k t r v =
      (1 / 2 : ℝ) * (phi t * v - deriv phi t * r) ^ 2 - k * phi t / r := rfl

/-- Identification of `specialCentralPotential` with `leachCaseIIIPotential` for
$F(R) = -k / R - L_3^2 / (2 R^2)$ whenever $\phi(t) \neq 0$ and $r \neq 0$. -/
theorem specialCentralPotential_eq_leachCaseIII {phi : ℝ → ℝ} {k L3 t r : ℝ}
    (hphi : phi t ≠ 0) (hr : r ≠ 0) :
    specialCentralPotential phi k L3 t r =
      leachCaseIIIPotential phi (fun R ↦ -k / R - L3 ^ 2 / (2 * R ^ 2)) t r := by
  rw [specialCentralPotential_def, leachCaseIIIPotential_def, zpow_neg, zpow_two]
  field_simp [hphi, hr]
  ring

/-- Generation of `specialCentralPotential` from `qfiCentralPotential` via $g_1 = \phi^2 / 2$,
$g_2 = 0$, $h = 0$, and $F(u) = -\sqrt{2}\, k / u$ for $0 < \phi(t)$ and $r \neq 0$. -/
theorem specialCentralPotential_eq_qfiCentralPotential {phi : ℝ → ℝ} {k L3 t r : ℝ}
    (hphi_pos : 0 < phi t) (hphi1 : DifferentiableAt ℝ phi t)
    (hphi2 : DifferentiableAt ℝ (deriv phi) t)
    (hphi_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ phi τ) (hr : r ≠ 0) :
    specialCentralPotential phi k L3 t r =
      qfiCentralPotential (fun τ ↦ phi τ ^ 2 / 2) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun u ↦ -Real.sqrt 2 * k / u) L3 t r := by
  have hbridge := (qfiCentralPotential_eq_leachCaseIII
    (Fbar := fun R ↦ -k / R - L3 ^ 2 / (2 * R ^ 2))
    (L3 := L3) (v := 0) hphi_pos hphi1 hphi2 hphi_ev hr).1
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hF : (fun u ↦ (-k / (u / Real.sqrt 2) - L3 ^ 2 / (2 * (u / Real.sqrt 2) ^ 2)) +
      L3 ^ 2 / u ^ 2) = fun u ↦ -Real.sqrt 2 * k / u := by
    ext u
    by_cases hu : u = 0
    · subst hu; simp
    · have hsq : (u / Real.sqrt 2) ^ 2 = u ^ 2 / 2 := by rw [div_pow, hs2_sq]
      rw [hsq]; field_simp [hu, hs2]; ring
  rw [specialCentralPotential_eq_leachCaseIII hphi_pos.ne' hr, ← hbridge, hF]

/-- Generation of `specialCentralQfi` from `qfiFirstIntegral` via $g_1 = \phi^2 / 2$,
$g_2 = 0$, $h = 0$, and $F(u) = -\sqrt{2}\, k / u$ for $0 < \phi(t)$ and $r \neq 0$. -/
theorem specialCentralQfi_eq_qfiFirstIntegral {phi : ℝ → ℝ} {k t r v : ℝ}
    (hphi_pos : 0 < phi t) (hphi1 : DifferentiableAt ℝ phi t) (hr : r ≠ 0) :
    specialCentralQfi phi k t r v =
      qfiFirstIntegral (fun τ ↦ phi τ ^ 2 / 2) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun u ↦ -Real.sqrt 2 * k / u) t r v := by
  have hdg1 : deriv (fun τ ↦ phi τ ^ 2 / 2) t = phi t * deriv phi t :=
    ((((hphi1.hasDerivAt.fun_pow 2).div_const 2).congr_deriv (by ring)).deriv)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqrt : Real.sqrt (phi t ^ 2 / 2) = phi t / Real.sqrt 2 := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hphi_pos.le]
  rw [specialCentralQfi_def, qfiFirstIntegral_def, qfiSimilarityVar_def, hdg1, hsqrt]
  field_simp [hphi_pos.ne', hr, hs2]
  ring

private lemma hasDerivAt_specialCentralPotential_radial {phi : ℝ → ℝ} {k L3 t r : ℝ}
    (hr : r ≠ 0) :
    HasDerivAt (specialCentralPotential phi k L3 t)
      (-(deriv^[2] phi t / phi t) * r + k / (phi t * r ^ 2) + L3 ^ 2 / r ^ 3) r := by
  have h1 : HasDerivAt (fun ρ : ℝ ↦ -(deriv^[2] phi t / (2 * phi t)) * ρ ^ 2)
      (-(deriv^[2] phi t / phi t) * r) r := by
    refine (((hasDerivAt_id' r).fun_pow 2).const_mul _).congr_deriv ?_; ring
  have h2 : HasDerivAt (fun ρ : ℝ ↦ (k / phi t) * ρ⁻¹) (-(k / (phi t * r ^ 2))) r := by
    refine (((hasDerivAt_inv hr).const_mul (k / phi t)).congr_deriv ?_); ring
  have h3 : HasDerivAt (fun ρ : ℝ ↦ L3 ^ 2 / (2 * ρ ^ 2)) (-L3 ^ 2 / r ^ 3) r := by
    have hden : (2 * r ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hr)
    refine ((hasDerivAt_const r (L3 ^ 2)).fun_div
      (((hasDerivAt_id' r).fun_pow 2).const_mul 2) hden).congr_deriv ?_
    field_simp [hr]; ring
  exact ((h1.fun_sub h2).fun_sub h3).congr_deriv (by ring)

/-- Conservation of `specialCentralQfi` along any polar central trajectory of
`specialCentralPotential` on an open preconnected interval where $\phi$ is nonvanishing and
twice differentiable. -/
theorem specialCentralQfi_const_along_polarCentralSol {phi r θ : ℝ → ℝ} {k L3 : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsPolarCentralSol (specialCentralPotential phi k L3) L3 r θ s)
    (hphi_ne : ∀ t ∈ s, phi t ≠ 0) (hphi1 : ∀ t ∈ s, DifferentiableAt ℝ phi t)
    (hphi2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv phi) t)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    specialCentralQfi phi k t₀ (r t₀) (deriv r t₀) =
      specialCentralQfi phi k t₁ (r t₁) (deriv r t₁) := by
  have hd : ∀ t ∈ s, HasDerivAt (fun τ ↦ specialCentralQfi phi k τ (r τ) (deriv r τ)) 0 t := by
    intro t ht
    obtain ⟨hr_pos, hr1, _, _, _⟩ := (isPolarCentralSol_iff.mp hsol) t ht
    have hr_ne : r t ≠ 0 := hr_pos.ne'
    have hp_ne : phi t ≠ 0 := hphi_ne t ht
    have hV_r : radialDeriv (specialCentralPotential phi k L3) t (r t) =
        -(deriv^[2] phi t / phi t) * r t + k / (phi t * r t ^ 2) + L3 ^ 2 / r t ^ 3 := by
      rw [radialDeriv_def]; exact (hasDerivAt_specialCentralPotential_radial hr_ne).deriv
    have hrr : HasDerivAt (deriv r)
        (deriv^[2] phi t / phi t * r t - k / (phi t * r t ^ 2)) t := by
      refine (polarCentralSol_hasDerivAt_radial hsol t ht).congr_deriv ?_
      rw [hV_r]; ring
    have hA : HasDerivAt (fun τ ↦ phi τ * deriv r τ - deriv phi τ * r τ)
        (-k / r t ^ 2) t := by
      refine (((hphi1 t ht).hasDerivAt.fun_mul hrr).fun_sub
        ((hphi2 t ht).hasDerivAt.fun_mul hr1)).congr_deriv ?_
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      field_simp [hp_ne, hr_ne]; ring
    have hR : HasDerivAt (fun τ ↦ k * phi τ / r τ)
        (k * (deriv phi t * r t - phi t * deriv r t) / r t ^ 2) t := by
      refine (((hphi1 t ht).hasDerivAt.const_mul k).fun_div hr1 hr_ne).congr_deriv ?_
      field_simp [hr_ne]
    refine (((hA.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_sub hR).congr_deriv ?_
    field_simp [hr_ne]; ring
  exact hs_open.is_const_of_deriv_eq_zero hs_conn
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₀ ht₁

/-- Time derivative of $R(t) = \phi(t) / r(t)$ and reformulation of `specialCentralQfi` in terms
of $\dot{R}(t)$ along a polar trajectory. -/
theorem specialCentral_hasDerivAt_R {V : ℝ → ℝ → ℝ} {phi r θ : ℝ → ℝ} {k L3 : ℝ} {s : Set ℝ}
    (hsol : IsPolarCentralSol V L3 r θ s) {t : ℝ} (ht : t ∈ s)
    (hphi : DifferentiableAt ℝ phi t) :
    HasDerivAt (fun τ ↦ phi τ / r τ) ((deriv phi t * r t - phi t * deriv r t) / r t ^ 2) t ∧
      deriv (fun τ ↦ phi τ / r τ) t = (deriv phi t * r t - phi t * deriv r t) / r t ^ 2 ∧
      specialCentralQfi phi k t (r t) (deriv r t) =
        (1 / 2 : ℝ) * r t ^ 4 * (deriv (fun τ ↦ phi τ / r τ) t) ^ 2 - k * (phi t / r t) := by
  obtain ⟨hr_pos, hr1, _, _, _⟩ := (isPolarCentralSol_iff.mp hsol) t ht
  have hr_ne : r t ≠ 0 := hr_pos.ne'
  have hdR : HasDerivAt (fun τ ↦ phi τ / r τ)
      ((deriv phi t * r t - phi t * deriv r t) / r t ^ 2) t :=
    hphi.hasDerivAt.fun_div hr1 hr_ne
  refine ⟨hdR, hdR.deriv, ?_⟩
  rw [hdR.deriv, specialCentralQfi_def]
  field_simp [hr_ne]; ring

/-- First-order ODE for $R(t) = \phi(t) / r(t)$ induced by `specialCentralQfi`:
$(\dot{R} / R^2)^2 = 2 (I + k R) / \phi^4$, with signed square-root form
$\dot{R} / (R^2 \sqrt{2(I + k R)}) = \varepsilon / \phi^2$ for $\varepsilon \in \{-1, 1\}$. -/
theorem specialCentral_eq_e3 {phi r : ℝ → ℝ} {k I t : ℝ}
    (hphi_ne : phi t ≠ 0) (hr_ne : r t ≠ 0)
    (hphi : DifferentiableAt ℝ phi t) (hr : DifferentiableAt ℝ r t)
    (hI : I = specialCentralQfi phi k t (r t) (deriv r t)) :
    let R : ℝ → ℝ := fun τ ↦ phi τ / r τ
    (deriv R t / R t ^ 2) ^ 2 = 2 * (I + k * R t) / phi t ^ 4 ∧
      ∃ ε ∈ ({-1, 1} : Set ℝ),
        deriv R t = ε * R t ^ 2 * Real.sqrt (2 * (I + k * R t)) / phi t ^ 2 ∧
        (0 < I + k * R t →
          deriv R t / (R t ^ 2 * Real.sqrt (2 * (I + k * R t))) = ε / phi t ^ 2) := by
  intro R
  have hdR : deriv R t = (deriv phi t * r t - phi t * deriv r t) / r t ^ 2 :=
    (hphi.hasDerivAt.fun_div hr.hasDerivAt hr_ne).deriv
  have hR_ne : R t ≠ 0 := div_ne_zero hphi_ne hr_ne
  have h2I : 2 * (I + k * R t) = (deriv phi t * r t - phi t * deriv r t) ^ 2 := by
    rw [hI, specialCentralQfi_def]; dsimp only [R]; field_simp [hr_ne]; ring
  have hsq : (deriv R t / R t ^ 2) ^ 2 = 2 * (I + k * R t) / phi t ^ 4 := by
    rw [hdR, h2I]; dsimp only [R]; field_simp [hphi_ne, hr_ne]
  refine ⟨hsq, ?_⟩
  have hnonneg : 0 ≤ 2 * (I + k * R t) := by rw [h2I]; exact sq_nonneg _
  have hsq' : (deriv R t / R t ^ 2) ^ 2 = (Real.sqrt (2 * (I + k * R t)) / phi t ^ 2) ^ 2 := by
    rw [hsq, div_pow, Real.sq_sqrt hnonneg]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
  · refine ⟨1, by simp, ?_, fun hgt ↦ ?_⟩
    · calc deriv R t = (deriv R t / R t ^ 2) * R t ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hR_ne)).symm
        _ = (Real.sqrt (2 * (I + k * R t)) / phi t ^ 2) * R t ^ 2 := by rw [hpos]
        _ = 1 * R t ^ 2 * Real.sqrt (2 * (I + k * R t)) / phi t ^ 2 := by ring
    · have hs_ne : Real.sqrt (2 * (I + k * R t)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      rw [← div_div, hpos]; field_simp [hphi_ne, hs_ne]
  · refine ⟨-1, by simp, ?_, fun hgt ↦ ?_⟩
    · calc deriv R t = (deriv R t / R t ^ 2) * R t ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hR_ne)).symm
        _ = -(Real.sqrt (2 * (I + k * R t)) / phi t ^ 2) * R t ^ 2 := by rw [hneg]
        _ = (-1) * R t ^ 2 * Real.sqrt (2 * (I + k * R t)) / phi t ^ 2 := by ring
    · have hs_ne : Real.sqrt (2 * (I + k * R t)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      rw [← div_div, hneg]; field_simp [hphi_ne, hs_ne]

/-- Planar polar orbit equation $\theta(t) = \varepsilon \frac{L_3}{k}
\sqrt{2(I + k \phi(t) / r(t))} + \theta_0$ on an open preconnected interval where $k \neq 0$,
$I + k \phi / r > 0$, and $R = \phi / r$ follows a branch $\varepsilon \in \{-1, 1\}$. -/
theorem specialCentral_orbit_eq_e4 {V : ℝ → ℝ → ℝ} {phi r θ : ℝ → ℝ} {k L3 I ε : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) (hk : k ≠ 0)
    (hε : ε ∈ ({-1, 1} : Set ℝ)) (hsol : IsPolarCentralSol V L3 r θ s)
    (hphi_ne : ∀ t ∈ s, phi t ≠ 0) (hphi : ∀ t ∈ s, DifferentiableAt ℝ phi t)
    (hpos : ∀ t ∈ s, 0 < I + k * phi t / r t)
    (he3 : ∀ t ∈ s, deriv (fun τ ↦ phi τ / r τ) t =
      ε * (phi t / r t) ^ 2 * Real.sqrt (2 * (I + k * phi t / r t)) / phi t ^ 2) :
    ∃ θ₀ : ℝ, ∀ t ∈ s, θ t = ε * (L3 / k) * Real.sqrt (2 * (I + k * phi t / r t)) + θ₀ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun _ h ↦ False.elim h⟩
  have hε_sq : ε ^ 2 = 1 := by
    rcases Set.mem_insert_iff.mp hε with rfl | h1
    · norm_num
    · rw [Set.mem_singleton_iff.mp h1]; norm_num
  let g : ℝ → ℝ := fun τ ↦ θ τ - ε * (L3 / k) * Real.sqrt (2 * (I + k * phi τ / r τ))
  have hdg : ∀ t ∈ s, HasDerivAt g 0 t := fun t ht ↦ by
    obtain ⟨hr_pos, hr1, hθ1, _, hL⟩ := (isPolarCentralSol_iff.mp hsol) t ht
    have hr_ne : r t ≠ 0 := hr_pos.ne'
    have hp_ne : phi t ≠ 0 := hphi_ne t ht
    have hdR : HasDerivAt (fun τ ↦ phi τ / r τ) (deriv (fun τ ↦ phi τ / r τ) t) t :=
      ((hphi t ht).hasDerivAt.fun_div hr1 hr_ne).differentiableAt.hasDerivAt
    have harg : HasDerivAt (fun τ ↦ 2 * (I + k * phi τ / r τ))
        (2 * k * deriv (fun τ ↦ phi τ / r τ) t) t := by
      have heq : (fun τ ↦ 2 * (I + k * phi τ / r τ)) =
          fun τ ↦ 2 * (I + k * (phi τ / r τ)) := by ext τ; ring
      rw [heq]
      exact (((hdR.const_mul k).const_add I).const_mul 2).congr_deriv (by ring)
    have h2pos : 0 < 2 * (I + k * phi t / r t) := by linarith [hpos t ht]
    have hs_ne : Real.sqrt (2 * (I + k * phi t / r t)) ≠ 0 := (Real.sqrt_pos.mpr h2pos).ne'
    have hsqrt : HasDerivAt (fun τ ↦ Real.sqrt (2 * (I + k * phi τ / r τ)))
        (k * ε / r t ^ 2) t := by
      refine (harg.sqrt h2pos.ne').congr_deriv ?_
      rw [he3 t ht]
      generalize hs_eq : Real.sqrt (2 * (I + k * phi t / r t)) = S
      rw [hs_eq] at hs_ne
      field_simp [hp_ne, hr_ne, hs_ne]
    have hθ' : deriv θ t = L3 / r t ^ 2 := by field_simp [hr_ne]; linarith
    refine (hθ1.fun_sub (hsqrt.const_mul (ε * (L3 / k)))).congr_deriv ?_
    rw [hθ']; field_simp [hk, hr_ne]; rw [hε_sq]; ring
  refine ⟨g t₀, fun t ht ↦ ?_⟩
  have hc := hs_open.is_const_of_deriv_eq_zero hs_conn
    (fun τ hτ ↦ (hdg τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hdg τ hτ).deriv) ht ht₀
  dsimp only [g] at hc; linarith

/-- Complete classical orbit theorem for `specialCentralPotential`: on any open preconnected
interval where $k \neq 0$, $\phi$ is nonvanishing and $C^2$, and $\dot{R}(t) \neq 0$, the QFI is
constant ($I$) and there exist $\varepsilon \in \{-1, 1\}$ and $\theta_0$ giving the polar orbit.
-/
theorem exists_specialCentral_orbit_eq_e4 {phi r θ : ℝ → ℝ} {k L3 : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) (hk : k ≠ 0)
    (hsol : IsPolarCentralSol (specialCentralPotential phi k L3) L3 r θ s)
    (hphi_ne : ∀ t ∈ s, phi t ≠ 0) (hphi1 : ∀ t ∈ s, DifferentiableAt ℝ phi t)
    (hphi2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv phi) t)
    (hdR_ne : ∀ t ∈ s, deriv (fun τ ↦ phi τ / r τ) t ≠ 0) :
    ∃ I : ℝ, ∃ ε ∈ ({-1, 1} : Set ℝ), ∃ θ₀ : ℝ, ∀ t ∈ s,
      specialCentralQfi phi k t (r t) (deriv r t) = I ∧
      0 < I + k * phi t / r t ∧
      θ t = ε * (L3 / k) * Real.sqrt (2 * (I + k * phi t / r t)) + θ₀ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, 1, by simp, 0, fun _ h ↦ False.elim h⟩
  let I : ℝ := specialCentralQfi phi k t₀ (r t₀) (deriv r t₀)
  have hI_eq : ∀ t ∈ s, specialCentralQfi phi k t (r t) (deriv r t) = I := fun t ht ↦
    specialCentralQfi_const_along_polarCentralSol hs_open hs_conn hsol hphi_ne hphi1 hphi2 ht ht₀
  let A : ℝ → ℝ := fun τ ↦ deriv phi τ * r τ - phi τ * deriv r τ
  have hA_ne : ∀ t ∈ s, A t ≠ 0 := fun t ht h0 ↦ by
    have hdR := (specialCentral_hasDerivAt_R (k := k) hsol ht (hphi1 t ht)).2.1
    dsimp only [A] at h0; rw [h0, zero_div] at hdR; exact hdR_ne t ht hdR
  have hA_cont : ContinuousOn A s := fun t ht ↦ by
    obtain ⟨_, hr1, _, hrr, _⟩ := (isPolarCentralSol_iff.mp hsol) t ht
    exact (((hphi2 t ht).continuousAt.mul hr1.continuousAt).sub
      ((hphi1 t ht).continuousAt.mul hrr.continuousAt)).continuousWithinAt
  have hA_sq : ∀ t ∈ s, 2 * (I + k * phi t / r t) = A t ^ 2 := fun t ht ↦ by
    have hr_ne : r t ≠ 0 := ((isPolarCentralSol_iff.mp hsol) t ht).1.ne'
    rw [← hI_eq t ht, specialCentralQfi_def]; dsimp only [A]; field_simp [hr_ne]; ring
  have hpos : ∀ t ∈ s, 0 < I + k * phi t / r t := fun t ht ↦ by
    have h2 : 0 < 2 * (I + k * phi t / r t) := by
      rw [hA_sq t ht]; exact sq_pos_of_ne_zero (hA_ne t ht)
    linarith
  have hsign : (∀ t ∈ s, 0 < A t) ∨ (∀ t ∈ s, A t < 0) := by
    by_contra hboth; push Not at hboth
    obtain ⟨⟨t1, ht1, hle1⟩, ⟨t2, ht2, hge2⟩⟩ := hboth
    have hlt1 : A t1 < 0 := lt_of_le_of_ne hle1 (hA_ne t1 ht1)
    have hgt2 : 0 < A t2 := lt_of_le_of_ne hge2 (hA_ne t2 ht2).symm
    obtain ⟨tc, htc, h0⟩ := (hs_conn.image A hA_cont).Icc_subset
      ⟨t1, ht1, rfl⟩ ⟨t2, ht2, rfl⟩ ⟨hlt1.le, hgt2.le⟩
    exact hA_ne tc htc h0
  rcases hsign with hposA | hnegA
  · have he3 : ∀ t ∈ s, deriv (fun τ ↦ phi τ / r τ) t =
        1 * (phi t / r t) ^ 2 * Real.sqrt (2 * (I + k * phi t / r t)) / phi t ^ 2 := fun t ht ↦ by
      have hr_ne : r t ≠ 0 := ((isPolarCentralSol_iff.mp hsol) t ht).1.ne'
      have hp_ne : phi t ≠ 0 := hphi_ne t ht
      rw [(specialCentral_hasDerivAt_R (k := k) hsol ht (hphi1 t ht)).2.1, hA_sq t ht,
        Real.sqrt_sq (hposA t ht).le]
      dsimp only [A]; field_simp [hp_ne, hr_ne]
    obtain ⟨θ₀, hθ₀⟩ := specialCentral_orbit_eq_e4 hs_open hs_conn hk (by simp) hsol
      hphi_ne hphi1 hpos he3
    exact ⟨I, 1, by simp, θ₀, fun t ht ↦ ⟨hI_eq t ht, hpos t ht, hθ₀ t ht⟩⟩
  · have he3 : ∀ t ∈ s, deriv (fun τ ↦ phi τ / r τ) t =
        (-1) * (phi t / r t) ^ 2 * Real.sqrt (2 * (I + k * phi t / r t)) / phi t ^ 2 :=
      fun t ht ↦ by
        have hr_ne : r t ≠ 0 := ((isPolarCentralSol_iff.mp hsol) t ht).1.ne'
        have hp_ne : phi t ≠ 0 := hphi_ne t ht
        rw [(specialCentral_hasDerivAt_R (k := k) hsol ht (hphi1 t ht)).2.1, hA_sq t ht,
          Real.sqrt_sq_eq_abs, abs_of_neg (hnegA t ht)]
        dsimp only [A]; field_simp [hp_ne, hr_ne]
    obtain ⟨θ₀, hθ₀⟩ := specialCentral_orbit_eq_e4 hs_open hs_conn hk (by simp) hsol
      hphi_ne hphi1 hpos he3
    exact ⟨I, -1, by simp, θ₀, fun t ht ↦ ⟨hI_eq t ht, hpos t ht, hθ₀ t ht⟩⟩

end ClassicalOrbit

/-! ### 2. 2D Polar TDSE, Scaling Covariance, and Separation of Variables -/

section PolarTDSE

/-- Residual of the 2D planar polar time-dependent Schrödinger equation
$i \hbar \partial_t \psi + \frac{\hbar^2}{2}\left(\partial_r^2 \psi + \frac{1}{r}\partial_r \psi
  + \frac{1}{r^2}\partial_\theta^2 \psi\right) - V(t, r) \psi$. -/
def polarTdseResidual (ħ : ℝ) (V : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (r θ t : ℝ) : ℂ :=
  Complex.I * (ħ : ℂ) * deriv (fun τ ↦ ψ r θ τ) t +
    ((ħ : ℂ) ^ 2 / 2) *
      (deriv (fun ρ ↦ deriv (fun ρ' ↦ ψ ρ' θ t) ρ) r +
        (1 / (r : ℂ)) * deriv (fun ρ ↦ ψ ρ θ t) r +
        (1 / (r : ℂ) ^ 2) * deriv (fun φ ↦ deriv (fun φ' ↦ ψ r φ' t) φ) θ) -
    (V t r : ℂ) * ψ r θ t

theorem polarTdseResidual_def (ħ : ℝ) (V : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (r θ t : ℝ) :
    polarTdseResidual ħ V ψ r θ t =
      Complex.I * (ħ : ℂ) * deriv (fun τ ↦ ψ r θ τ) t +
        ((ħ : ℂ) ^ 2 / 2) *
          (deriv (fun ρ ↦ deriv (fun ρ' ↦ ψ ρ' θ t) ρ) r +
            (1 / (r : ℂ)) * deriv (fun ρ ↦ ψ ρ θ t) r +
            (1 / (r : ℂ) ^ 2) * deriv (fun φ ↦ deriv (fun φ' ↦ ψ r φ' t) φ) θ) -
        (V t r : ℂ) * ψ r θ t := rfl

/-- Pointwise satisfaction of the 2D polar time-dependent Schrödinger equation at `(r, θ, t)`. -/
def SatisfiesPolarTDSE (ħ : ℝ) (V : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (r θ t : ℝ) : Prop :=
  polarTdseResidual ħ V ψ r θ t = 0

@[simp, grind =] theorem satisfiesPolarTDSE_iff
    {ħ : ℝ} {V : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ → ℂ} {r θ t : ℝ} :
    SatisfiesPolarTDSE ħ V ψ r θ t ↔ polarTdseResidual ħ V ψ r θ t = 0 := Iff.rfl

/-- Repaired 2D polar scaling transformation with unitary 2D Jacobian prefactor $|\phi(t)|^{-1}$:
$\psi(r, \theta, t) = |\phi(t)|^{-1}
  \exp\!\left(\frac{i \dot{\phi}(t)}{2 \hbar \phi(t)} r^2\right)
  \bar{\psi}(\phi(t)^{-1} r, \theta, T(t))$. -/
def tdseScaledWavefunction (ħ : ℝ) (phi T : ℝ → ℝ) (ψbar : ℝ → ℝ → ℝ → ℂ) (r θ t : ℝ) : ℂ :=
  ((|phi t|⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((deriv phi t / (2 * ħ * phi t) * r ^ 2 : ℝ) : ℂ)) *
    ψbar ((phi t)⁻¹ * r) θ (T t)

theorem tdseScaledWavefunction_def (ħ : ℝ) (phi T : ℝ → ℝ) (ψbar : ℝ → ℝ → ℝ → ℂ)
    (r θ t : ℝ) :
    tdseScaledWavefunction ħ phi T ψbar r θ t =
      ((|phi t|⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((deriv phi t / (2 * ħ * phi t) * r ^ 2 : ℝ) : ℂ)) *
        ψbar ((phi t)⁻¹ * r) θ (T t) := rfl

private lemma deriv_const_mul_complex (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun y ↦ c * f y) x = c * deriv f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact (hf.hasDerivAt.const_mul c).deriv
    · have hnf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun hd ↦ hf <| by
        have h := hd.const_mul c⁻¹
        simpa [inv_mul_cancel_left₀ hc] using h
      rw [deriv_zero_of_not_differentiableAt hnf, deriv_zero_of_not_differentiableAt hf, mul_zero]

private lemma hasDerivAt_two_var_complex {Ψ : ℝ → ℝ → ℂ} {γ₁ γ₂ : ℝ → ℝ} {t d₁ d₂ : ℝ}
    (hΨ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (γ₁ t, γ₂ t))
    (h₁ : HasDerivAt γ₁ d₁ t) (h₂ : HasDerivAt γ₂ d₂ t) :
    HasDerivAt (fun τ ↦ Ψ (γ₁ τ) (γ₂ τ))
      ((d₁ : ℂ) * deriv (fun R ↦ Ψ R (γ₂ t)) (γ₁ t) +
        (d₂ : ℂ) * deriv (fun T ↦ Ψ (γ₁ t) T) (γ₂ t)) t := by
  have hcomp := hΨ.hasFDerivAt.comp_hasDerivAt t (h₁.prodMk h₂)
  have hp1 : deriv (fun R ↦ Ψ R (γ₂ t)) (γ₁ t) =
      fderiv ℝ (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (γ₁ t, γ₂ t) (1, 0) := by
    simpa only [Function.comp_def, id_eq] using
      (hΨ.hasFDerivAt.comp_hasDerivAt (γ₁ t)
        ((hasDerivAt_id (γ₁ t)).prodMk (hasDerivAt_const (γ₁ t) (γ₂ t)))).deriv
  have hp2 : deriv (fun T ↦ Ψ (γ₁ t) T) (γ₂ t) =
      fderiv ℝ (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (γ₁ t, γ₂ t) (0, 1) := by
    simpa only [Function.comp_def, id_eq] using
      (hΨ.hasFDerivAt.comp_hasDerivAt (γ₂ t)
        ((hasDerivAt_const (γ₂ t) (γ₁ t)).prodMk (hasDerivAt_id (γ₂ t)))).deriv
  refine hcomp.congr_deriv ?_
  have hdec : (d₁, d₂) = d₁ • ((1 : ℝ), (0 : ℝ)) + d₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdec, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, ← hp1, ← hp2]

/-- Exact covariance of `polarTdseResidual` under `tdseScaledWavefunction` for any Case III
potential `leachCaseIIIPotential phi F` when $0 < \phi(t)$, $r \neq 0$, and $\dot{T} = \phi^{-2}$.
-/
theorem polarTdseResidual_scaled {ħ : ℝ} {phi T F : ℝ → ℝ} {ψbar : ℝ → ℝ → ℝ → ℂ}
    {r θ t : ℝ} (hħ : ħ ≠ 0) (hphi_pos : 0 < phi t) (hr : r ≠ 0)
    (hphi1 : DifferentiableAt ℝ phi t) (hphi2 : DifferentiableAt ℝ (deriv phi) t)
    (hT : HasDerivAt T ((phi t) ^ (-2 : ℤ)) t)
    (hψ_RT : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ψbar p.1 θ p.2) ((phi t)⁻¹ * r, T t))
    (hψ_R1 : ∀ᶠ R in 𝓝 ((phi t)⁻¹ * r), DifferentiableAt ℝ (fun R' ↦ ψbar R' θ (T t)) R)
    (hψ_R2 : DifferentiableAt ℝ (deriv (fun R' ↦ ψbar R' θ (T t))) ((phi t)⁻¹ * r)) :
    polarTdseResidual ħ (leachCaseIIIPotential phi F)
        (tdseScaledWavefunction ħ phi T ψbar) r θ t =
      ((phi t) ^ (-3 : ℤ) : ℂ) *
        Complex.exp (Complex.I * ((deriv phi t / (2 * ħ * phi t) * r ^ 2 : ℝ) : ℂ)) *
        polarTdseResidual ħ (fun _ ρ ↦ F ρ) ψbar ((phi t)⁻¹ * r) θ (T t) := by
  let p : ℝ := phi t
  let dp : ℝ := deriv phi t
  let ddp : ℝ := deriv^[2] phi t
  let R₀ : ℝ := p⁻¹ * r
  let T₀ : ℝ := T t
  let E : ℝ → ℝ → ℂ := fun ρ τ ↦
    Complex.exp (Complex.I * ((deriv phi τ / (2 * ħ * phi τ) * ρ ^ 2 : ℝ) : ℂ))
  have hp_ne : p ≠ 0 := hphi_pos.ne'
  have hp_c : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_ne
  have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hR_c : (R₀ : ℂ) ≠ 0 := by
    dsimp only [R₀]; push_cast; exact mul_ne_zero (inv_ne_zero hp_c) hr_c
  -- 1. Time derivative at t
  have hphi_ev_pos : ∀ᶠ τ in 𝓝 t, 0 < phi τ :=
    hphi1.continuousAt.eventually
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hphi_pos))
        fun _ h ↦ Set.mem_Ioi.mp h)
  have hev_t : (fun τ ↦ tdseScaledWavefunction ħ phi T ψbar r θ τ) =ᶠ[𝓝 t]
      fun τ ↦ (((phi τ)⁻¹ : ℝ) : ℂ) * E r τ * ψbar ((phi τ)⁻¹ * r) θ (T τ) :=
    hphi_ev_pos.mono fun τ hτ ↦ by
      dsimp only
      rw [tdseScaledWavefunction_def, abs_of_pos hτ]
  have hd_pinv : HasDerivAt (fun τ ↦ (phi τ)⁻¹) (-dp / p ^ 2) t := hphi1.hasDerivAt.inv hp_ne
  have hd_phase_t : HasDerivAt (fun τ ↦ deriv phi τ / (2 * ħ * phi τ) * r ^ 2)
      ((ddp * p - dp ^ 2) / (2 * ħ * p ^ 2) * r ^ 2) t := by
    have hden : 2 * ħ * phi t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hħ) hp_ne
    refine (((hphi2.hasDerivAt.fun_div (hphi1.hasDerivAt.const_mul (2 * ħ)) hden).mul_const
      (r ^ 2)).congr_deriv ?_)
    dsimp only [p, dp, ddp]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    field_simp [hħ, hp_ne]
  have hd_E_t : HasDerivAt (fun τ ↦ E r τ)
      (E r t * (Complex.I * (((ddp * p - dp ^ 2) / (2 * ħ * p ^ 2) * r ^ 2 : ℝ) : ℂ))) t :=
    ((hd_phase_t.ofReal_comp.const_mul Complex.I).cexp)
  have hd_ψ_t : HasDerivAt (fun τ ↦ ψbar ((phi τ)⁻¹ * r) θ (T τ))
      (((-dp / p ^ 2 * r : ℝ) : ℂ) * deriv (fun R ↦ ψbar R θ T₀) R₀ +
        (((p ^ (-2 : ℤ) : ℝ)) : ℂ) * deriv (fun τ ↦ ψbar R₀ θ τ) T₀) t :=
    hasDerivAt_two_var_complex (Ψ := fun R τ ↦ ψbar R θ τ) hψ_RT (hd_pinv.mul_const r) hT
  have hdt : deriv (fun τ ↦ tdseScaledWavefunction ħ phi T ψbar r θ τ) t =
      ((-dp / p ^ 2 : ℝ) : ℂ) * E r t * ψbar R₀ θ T₀ +
        (p⁻¹ : ℂ) * (E r t * (Complex.I *
          (((ddp * p - dp ^ 2) / (2 * ħ * p ^ 2) * r ^ 2 : ℝ) : ℂ))) * ψbar R₀ θ T₀ +
        (p⁻¹ : ℂ) * E r t * (((-dp / p ^ 2 * r : ℝ) : ℂ) * deriv (fun R ↦ ψbar R θ T₀) R₀ +
          (((p ^ (-2 : ℤ) : ℝ)) : ℂ) * deriv (fun τ ↦ ψbar R₀ θ τ) T₀) := by
    rw [hev_t.deriv_eq]
    refine (((hd_pinv.ofReal_comp.fun_mul hd_E_t).fun_mul hd_ψ_t).congr_deriv ?_).deriv
    dsimp only [p, dp, ddp, R₀, T₀]; push_cast; ring
  -- 2. First and second radial derivatives at r
  let g : ℝ → ℂ := fun R ↦ ψbar R θ T₀
  have hscale_cont : ContinuousAt (fun ρ : ℝ ↦ p⁻¹ * ρ) r :=
    (continuous_const.mul continuous_id).continuousAt
  have hdr_ev : ∀ᶠ ρ in 𝓝 r, HasDerivAt (fun ρ' ↦ tdseScaledWavefunction ħ phi T ψbar ρ' θ t)
      ((p⁻¹ : ℂ) * E ρ t *
        (Complex.I * ((dp / (ħ * p) * ρ : ℝ) : ℂ) * g (p⁻¹ * ρ) +
          (p⁻¹ : ℂ) * deriv g (p⁻¹ * ρ))) ρ := by
    refine (hscale_cont.eventually hψ_R1).mono fun ρ hρ ↦ ?_
    have hd_ph : HasDerivAt (fun ρ' : ℝ ↦ dp / (2 * ħ * p) * ρ' ^ 2)
        (dp / (ħ * p) * ρ) ρ := by
      refine (((hasDerivAt_id' ρ).fun_pow 2).const_mul (dp / (2 * ħ * p))).congr_deriv ?_
      field_simp [hħ, hp_ne]; ring
    have hd_Er : HasDerivAt (fun ρ' ↦ E ρ' t)
        (E ρ t * (Complex.I * ((dp / (ħ * p) * ρ : ℝ) : ℂ))) ρ :=
      ((hd_ph.ofReal_comp.const_mul Complex.I).cexp)
    have hd_gr : HasDerivAt (fun ρ' ↦ g (p⁻¹ * ρ')) ((p⁻¹ : ℂ) * deriv g (p⁻¹ * ρ)) ρ := by
      have hc := hρ.hasDerivAt.scomp ρ
        (((hasDerivAt_id' ρ).const_mul p⁻¹).congr_deriv (mul_one p⁻¹))
      simpa only [Function.comp_def, Complex.real_smul, Complex.ofReal_inv] using hc
    have hfun : (fun ρ' ↦ tdseScaledWavefunction ħ phi T ψbar ρ' θ t) =
        fun ρ' ↦ (p⁻¹ : ℂ) * (E ρ' t * g (p⁻¹ * ρ')) := by
      ext ρ'; rw [tdseScaledWavefunction_def, abs_of_pos hphi_pos, Complex.ofReal_inv]; ring
    rw [hfun]
    exact ((hd_Er.fun_mul hd_gr).const_mul (p⁻¹ : ℂ)).congr_deriv (by ring)
  have hdr : deriv (fun ρ ↦ tdseScaledWavefunction ħ phi T ψbar ρ θ t) r =
      (p⁻¹ : ℂ) * E r t *
        (Complex.I * ((dp / (ħ * p) * r : ℝ) : ℂ) * g R₀ + (p⁻¹ : ℂ) * deriv g R₀) :=
    hdr_ev.self_of_nhds.deriv
  have hdrr : deriv (fun ρ ↦ deriv (fun ρ' ↦ tdseScaledWavefunction ħ phi T ψbar ρ' θ t) ρ) r =
      (p⁻¹ : ℂ) * E r t *
        ((Complex.I * ((dp / (ħ * p) : ℝ) : ℂ) - ((dp ^ 2 * r ^ 2 / (ħ ^ 2 * p ^ 2) : ℝ) : ℂ)) *
            g R₀ +
          2 * Complex.I * ((dp * r / (ħ * p ^ 2) : ℝ) : ℂ) * deriv g R₀ +
          ((p ^ 2)⁻¹ : ℂ) * deriv (deriv g) R₀) := by
    have hev_dr : (fun ρ ↦ deriv (fun ρ' ↦ tdseScaledWavefunction ħ phi T ψbar ρ' θ t) ρ) =ᶠ[𝓝 r]
        fun ρ ↦ (p⁻¹ : ℂ) * (E ρ t *
          (Complex.I * ((dp / (ħ * p) * ρ : ℝ) : ℂ) * g (p⁻¹ * ρ) +
            (p⁻¹ : ℂ) * deriv g (p⁻¹ * ρ))) :=
      hdr_ev.mono fun ρ hρ ↦ by dsimp only; rw [hρ.deriv]; ring
    rw [hev_dr.deriv_eq]
    have hd_ph : HasDerivAt (fun ρ' : ℝ ↦ dp / (2 * ħ * p) * ρ' ^ 2) (dp / (ħ * p) * r) r := by
      refine (((hasDerivAt_id' r).fun_pow 2).const_mul (dp / (2 * ħ * p))).congr_deriv ?_
      field_simp [hħ, hp_ne]; ring
    have hd_Er : HasDerivAt (fun ρ' ↦ E ρ' t)
        (E r t * (Complex.I * ((dp / (ħ * p) * r : ℝ) : ℂ))) r :=
      ((hd_ph.ofReal_comp.const_mul Complex.I).cexp)
    have hd_lin : HasDerivAt (fun ρ' : ℝ ↦ Complex.I * ((dp / (ħ * p) * ρ' : ℝ) : ℂ))
        (Complex.I * ((dp / (ħ * p) : ℝ) : ℂ)) r := by
      refine ((((hasDerivAt_id' r).const_mul (dp / (ħ * p))).congr_deriv
        (by ring)).ofReal_comp.const_mul Complex.I)
    have hd_g1 : HasDerivAt (fun ρ' ↦ g (p⁻¹ * ρ')) ((p⁻¹ : ℂ) * deriv g R₀) r := by
      have hc := hψ_R1.self_of_nhds.hasDerivAt.scomp r
        (((hasDerivAt_id' r).const_mul p⁻¹).congr_deriv (mul_one p⁻¹))
      simpa only [Function.comp_def, Complex.real_smul, Complex.ofReal_inv] using hc
    have hd_g2 : HasDerivAt (fun ρ' ↦ deriv g (p⁻¹ * ρ')) ((p⁻¹ : ℂ) * deriv (deriv g) R₀) r := by
      have hc := hψ_R2.hasDerivAt.scomp r
        (((hasDerivAt_id' r).const_mul p⁻¹).congr_deriv (mul_one p⁻¹))
      simpa only [Function.comp_def, Complex.real_smul, Complex.ofReal_inv] using hc
    have hd_inner := (hd_lin.fun_mul hd_g1).fun_add (hd_g2.const_mul (p⁻¹ : ℂ))
    refine (((hd_Er.fun_mul hd_inner).const_mul (p⁻¹ : ℂ)).congr_deriv ?_).deriv
    dsimp only [R₀]
    push_cast
    field_simp [hħ_c, hp_c]
    ring_nf; repeat rw [Complex.I_sq]
    ring
  -- 3. Angular second derivative at θ
  have hdθθ : deriv (fun φ ↦ deriv (fun φ' ↦ tdseScaledWavefunction ħ phi T ψbar r φ' t) φ) θ =
      (p⁻¹ : ℂ) * E r t * deriv (fun φ ↦ deriv (fun φ' ↦ ψbar R₀ φ' T₀) φ) θ := by
    have hfun : ∀ φ', tdseScaledWavefunction ħ phi T ψbar r φ' t =
        ((p⁻¹ : ℂ) * E r t) * ψbar R₀ φ' T₀ := fun φ' ↦ by
      rw [tdseScaledWavefunction_def, abs_of_pos hphi_pos, Complex.ofReal_inv]
    simp_rw [hfun, deriv_const_mul_complex]
  -- 4. Combine all terms in polarTdseResidual
  rw [polarTdseResidual_def, polarTdseResidual_def, hdt, hdr, hdrr, hdθθ,
    leachCaseIIIPotential_def, tdseScaledWavefunction_def, abs_of_pos hphi_pos,
    show r / phi t = (phi t)⁻¹ * r from (inv_mul_eq_div (phi t) r).symm]
  dsimp only [p, dp, ddp, R₀, T₀, E, g]
  generalize Complex.exp (Complex.I * ((deriv phi t / (2 * ħ * phi t) * r ^ 2 : ℝ) : ℂ)) = ex
  simp only [zpow_neg, zpow_two, show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_natCast]
  push_cast
  field_simp [hp_c, hħ_c, hr_c]
  ring_nf; repeat rw [Complex.I_sq]
  ring

/-- Solution transfer under `tdseScaledWavefunction`: if $\bar{\psi}$ satisfies the
time-independent polar TDSE for potential $F(R)$ at $(\phi(t)^{-1} r, \theta, T(t))$, then
`tdseScaledWavefunction ħ phi T ψbar` satisfies the polar TDSE for `leachCaseIIIPotential phi F`
at $(r, \theta, t)$. -/
theorem satisfiesPolarTDSE_scaled {ħ : ℝ} {phi T F : ℝ → ℝ} {ψbar : ℝ → ℝ → ℝ → ℂ}
    {r θ t : ℝ} (hħ : ħ ≠ 0) (hphi_pos : 0 < phi t) (hr : 0 < r)
    (hphi1 : DifferentiableAt ℝ phi t) (hphi2 : DifferentiableAt ℝ (deriv phi) t)
    (hT : HasDerivAt T ((phi t) ^ (-2 : ℤ)) t)
    (hψ_RT : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ψbar p.1 θ p.2) ((phi t)⁻¹ * r, T t))
    (hψ_R1 : ∀ᶠ R in 𝓝 ((phi t)⁻¹ * r), DifferentiableAt ℝ (fun R' ↦ ψbar R' θ (T t)) R)
    (hψ_R2 : DifferentiableAt ℝ (deriv (fun R' ↦ ψbar R' θ (T t))) ((phi t)⁻¹ * r))
    (hsol : SatisfiesPolarTDSE ħ (fun _ ρ ↦ F ρ) ψbar ((phi t)⁻¹ * r) θ (T t)) :
    SatisfiesPolarTDSE ħ (leachCaseIIIPotential phi F)
      (tdseScaledWavefunction ħ phi T ψbar) r θ t := by
  rw [satisfiesPolarTDSE_iff] at hsol ⊢
  rw [polarTdseResidual_scaled hħ hphi_pos hr.ne' hphi1 hphi2 hT hψ_RT hψ_R1 hψ_R2,
    hsol, mul_zero]

/-- Polar separated wavefunction
$\bar{\psi}(R, \Theta, T) = e^{-i \lambda T / \hbar} e^{i m \Theta} R^{-1/2} A(R)$. -/
def separatedWavefunction (ħ lam m : ℝ) (A : ℝ → ℝ) (R Θ T : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((lam * T / ħ : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((m * Θ : ℝ) : ℂ)) *
    ((R ^ (-(1 / 2 : ℝ)) * A R : ℝ) : ℂ)

theorem separatedWavefunction_def (ħ lam m : ℝ) (A : ℝ → ℝ) (R Θ T : ℝ) :
    separatedWavefunction ħ lam m A R Θ T =
      Complex.exp (-Complex.I * ((lam * T / ħ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((m * Θ : ℝ) : ℂ)) *
        ((R ^ (-(1 / 2 : ℝ)) * A R : ℝ) : ℂ) := rfl

/-- Residual of the reduced radial second-order ODE
$A''(R) + \left(\frac{2\lambda}{\hbar^2} - \frac{2}{\hbar^2} F(R)
  - \frac{m^2 - 1/4}{R^2}\right) A(R) = 0$. -/
def radialOdeResidual (ħ lam m : ℝ) (F A : ℝ → ℝ) (R : ℝ) : ℝ :=
  deriv^[2] A R + (2 * lam / ħ ^ 2 - 2 / ħ ^ 2 * F R - (m ^ 2 - 1 / 4) / R ^ 2) * A R

theorem radialOdeResidual_def (ħ lam m : ℝ) (F A : ℝ → ℝ) (R : ℝ) :
    radialOdeResidual ħ lam m F A R =
      deriv^[2] A R + (2 * lam / ħ ^ 2 - 2 / ħ ^ 2 * F R - (m ^ 2 - 1 / 4) / R ^ 2) * A R := rfl

/-- Exact factorization of `polarTdseResidual` on `separatedWavefunction` into `radialOdeResidual`
for $\hbar \neq 0$ and $0 < R$. -/
theorem polarTdseResidual_separated {ħ lam m : ℝ} {F A : ℝ → ℝ} {R Θ T : ℝ}
    (hħ : ħ ≠ 0) (hR : 0 < R)
    (hA1 : ∀ᶠ ρ in 𝓝 R, DifferentiableAt ℝ A ρ)
    (hA2 : DifferentiableAt ℝ (deriv A) R) :
    polarTdseResidual ħ (fun _ ρ ↦ F ρ) (separatedWavefunction ħ lam m A) R Θ T =
      Complex.exp (-Complex.I * ((lam * T / ħ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((m * Θ : ℝ) : ℂ)) *
        (((ħ ^ 2 / 2) * R ^ (-(1 / 2 : ℝ)) * radialOdeResidual ħ lam m F A R : ℝ) : ℂ) := by
  let ET : ℂ := Complex.exp (-Complex.I * ((lam * T / ħ : ℝ) : ℂ))
  let EΘ : ℂ := Complex.exp (Complex.I * ((m * Θ : ℝ) : ℂ))
  let s : ℝ → ℝ := fun ρ ↦ ρ ^ (-(1 / 2 : ℝ))
  let g : ℝ → ℝ := fun ρ ↦ s ρ * A ρ
  have hR_ne : R ≠ 0 := hR.ne'
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_ne
  have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  -- 1. T-derivative
  have hdT : deriv (fun τ ↦ separatedWavefunction ħ lam m A R Θ τ) T =
      ET * EΘ * (-Complex.I * ((lam / ħ : ℝ) : ℂ)) * (g R : ℂ) := by
    have hph : HasDerivAt (fun τ : ℝ ↦ lam * τ / ħ) (lam / ħ) T :=
      (((hasDerivAt_id' T).const_mul lam).div_const ħ).congr_deriv (by ring)
    have hd_ET : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-Complex.I * ((lam * τ / ħ : ℝ) : ℂ)))
        (ET * (-Complex.I * ((lam / ħ : ℝ) : ℂ))) T :=
      (hph.ofReal_comp.const_mul (-Complex.I)).cexp
    have hfun : (fun τ ↦ separatedWavefunction ħ lam m A R Θ τ) =
        fun τ ↦ Complex.exp (-Complex.I * ((lam * τ / ħ : ℝ) : ℂ)) * (EΘ * (g R : ℂ)) := by
      ext τ; rw [separatedWavefunction_def]; ring
    rw [hfun]
    exact ((hd_ET.mul_const (EΘ * (g R : ℂ))).congr_deriv (by ring)).deriv
  -- 2. Θ-second derivative
  have hdΘΘ : deriv (fun φ ↦ deriv (fun φ' ↦ separatedWavefunction ħ lam m A R φ' T) φ) Θ =
      ET * EΘ * (-(m ^ 2 : ℝ) : ℂ) * (g R : ℂ) := by
    have hd1 : ∀ φ : ℝ, deriv (fun φ' ↦ separatedWavefunction ħ lam m A R φ' T) φ =
        ET * Complex.exp (Complex.I * ((m * φ : ℝ) : ℂ)) *
          (Complex.I * (m : ℂ)) * (g R : ℂ) := fun φ ↦ by
      have hph : HasDerivAt (fun φ' : ℝ ↦ m * φ') m φ :=
        ((hasDerivAt_id' φ).const_mul m).congr_deriv (by ring)
      have hd_e : HasDerivAt (fun φ' : ℝ ↦ Complex.exp (Complex.I * ((m * φ' : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((m * φ : ℝ) : ℂ)) * (Complex.I * (m : ℂ))) φ :=
        (hph.ofReal_comp.const_mul Complex.I).cexp
      have hfun : (fun φ' ↦ separatedWavefunction ħ lam m A R φ' T) =
          fun φ' ↦ ET * (Complex.exp (Complex.I * ((m * φ' : ℝ) : ℂ)) * (g R : ℂ)) := by
        ext φ'; rw [separatedWavefunction_def]; ring
      rw [hfun]
      exact (((hd_e.mul_const (g R : ℂ)).const_mul ET).congr_deriv (by ring)).deriv
    simp_rw [hd1]
    have hph : HasDerivAt (fun φ' : ℝ ↦ m * φ') m Θ :=
      ((hasDerivAt_id' Θ).const_mul m).congr_deriv (by ring)
    have hd_e : HasDerivAt (fun φ' : ℝ ↦ Complex.exp (Complex.I * ((m * φ' : ℝ) : ℂ)))
        (EΘ * (Complex.I * (m : ℂ))) Θ :=
      (hph.ofReal_comp.const_mul Complex.I).cexp
    have hfun : (fun φ ↦ ET * Complex.exp (Complex.I * ((m * φ : ℝ) : ℂ)) *
          (Complex.I * (m : ℂ)) * (g R : ℂ)) =
        fun φ ↦ ET * (Complex.exp (Complex.I * ((m * φ : ℝ) : ℂ)) *
          ((Complex.I * (m : ℂ)) * (g R : ℂ))) := by ext φ; ring
    rw [hfun]
    refine (((hd_e.mul_const ((Complex.I * (m : ℂ)) * (g R : ℂ))).const_mul ET).congr_deriv
      ?_).deriv
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; linear_combination ET * EΘ * (m : ℂ) ^ 2 * (g R : ℂ) * hI2
  -- 3. First and second radial derivatives in ℝ
  have hds : ∀ {ρ : ℝ}, 0 < ρ → HasDerivAt s (s ρ * (-1 / (2 * ρ))) ρ := fun {ρ} hρ ↦ by
    refine (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hρ.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hρ.ne']; dsimp only [s]; field_simp [hρ.ne']
  have hpos_ev : ∀ᶠ ρ in 𝓝 R, 0 < ρ :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hR)) fun _ h ↦ Set.mem_Ioi.mp h
  have hdg_ev : ∀ᶠ ρ in 𝓝 R, HasDerivAt g (s ρ * (-A ρ / (2 * ρ) + deriv A ρ)) ρ := by
    refine (hpos_ev.and hA1).mono fun ρ ⟨hρ, hAρ⟩ ↦ ?_
    refine ((hds hρ).fun_mul hAρ.hasDerivAt).congr_deriv ?_
    field_simp [hρ.ne']
  have hdg : deriv g R = s R * (-A R / (2 * R) + deriv A R) := hdg_ev.self_of_nhds.deriv
  have hddg : deriv (deriv g) R =
      s R * (deriv^[2] A R - deriv A R / R + 3 * A R / (4 * R ^ 2)) := by
    have hev : deriv g =ᶠ[𝓝 R] fun ρ ↦ s ρ * (-A ρ / (2 * ρ) + deriv A ρ) :=
      hdg_ev.mono fun ρ hρ ↦ hρ.deriv
    rw [hev.deriv_eq]
    have hd_quot : HasDerivAt (fun ρ ↦ -A ρ / (2 * ρ))
        (-deriv A R / (2 * R) + A R / (2 * R ^ 2)) R := by
      refine (((hA1.self_of_nhds.hasDerivAt.fun_neg).fun_div
        ((hasDerivAt_id' R).const_mul 2) (mul_ne_zero two_ne_zero hR_ne)).congr_deriv ?_)
      field_simp [hR_ne]; ring
    refine (((hds hR).fun_mul (hd_quot.fun_add hA2.hasDerivAt)).congr_deriv ?_).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    field_simp [hR_ne]; ring
  have hdR1 : deriv (fun ρ ↦ separatedWavefunction ħ lam m A ρ Θ T) R =
      ET * EΘ * ((deriv g R : ℝ) : ℂ) := by
    have hfun : (fun ρ ↦ separatedWavefunction ħ lam m A ρ Θ T) =
        fun ρ ↦ (ET * EΘ) * (g ρ : ℂ) := by ext ρ; rw [separatedWavefunction_def]
    rw [hfun, deriv_const_mul_complex,
      (hdg_ev.self_of_nhds.differentiableAt.hasDerivAt.ofReal_comp).deriv]
  have hdR2 : deriv (fun ρ ↦ deriv (fun ρ' ↦ separatedWavefunction ħ lam m A ρ' Θ T) ρ) R =
      ET * EΘ * ((deriv (deriv g) R : ℝ) : ℂ) := by
    have hev : (fun ρ ↦ deriv (fun ρ' ↦ separatedWavefunction ħ lam m A ρ' Θ T) ρ) =ᶠ[𝓝 R]
        fun ρ ↦ (ET * EΘ) * ((deriv g ρ : ℝ) : ℂ) :=
      hdg_ev.mono fun ρ hρ ↦ by
        dsimp only
        have hfun : (fun ρ' ↦ separatedWavefunction ħ lam m A ρ' Θ T) =
            fun ρ' ↦ (ET * EΘ) * (g ρ' : ℂ) := by ext ρ'; rw [separatedWavefunction_def]
        rw [hfun, deriv_const_mul_complex, (hρ.differentiableAt.hasDerivAt.ofReal_comp).deriv]
    have hddg_at : DifferentiableAt ℝ (deriv g) R := by
      have hev' : deriv g =ᶠ[𝓝 R] fun ρ ↦ s ρ * (-A ρ / (2 * ρ) + deriv A ρ) :=
        hdg_ev.mono fun ρ hρ ↦ hρ.deriv
      exact ((hds hR).differentiableAt.fun_mul
        (((hA1.self_of_nhds.fun_neg).fun_div ((differentiableAt_id (𝕜 := ℝ)).const_mul 2)
          (mul_ne_zero two_ne_zero hR_ne)).fun_add hA2)).congr_of_eventuallyEq hev'
    rw [hev.deriv_eq, deriv_const_mul_complex, (hddg_at.hasDerivAt.ofReal_comp).deriv]
  -- 4. Assemble and simplify
  rw [polarTdseResidual_def, hdT, hdΘΘ, hdR1, hdR2, hdg, hddg, separatedWavefunction_def,
    radialOdeResidual_def]
  dsimp only [ET, EΘ, s, g]
  generalize Complex.exp (-Complex.I * ((lam * T / ħ : ℝ) : ℂ)) = e1,
    Complex.exp (Complex.I * ((m * Θ : ℝ) : ℂ)) = e2, R ^ (-(1 / 2 : ℝ)) = sr
  push_cast
  field_simp [hR_c, hħ_c]
  ring_nf; repeat rw [Complex.I_sq]
  ring

/-- Separation-of-variables equivalence: `separatedWavefunction ħ lam m A` satisfies the 2D polar
TDSE for time-independent potential $F(R)$ at $(R, \Theta, T)$ ($0 < R$, $\hbar \neq 0$) if and
only if $A$ satisfies the radial ODE `radialOdeResidual ħ lam m F A R = 0`. -/
theorem satisfiesPolarTDSE_separated_iff {ħ lam m : ℝ} {F A : ℝ → ℝ} {R Θ T : ℝ}
    (hħ : ħ ≠ 0) (hR : 0 < R)
    (hA1 : ∀ᶠ ρ in 𝓝 R, DifferentiableAt ℝ A ρ)
    (hA2 : DifferentiableAt ℝ (deriv A) R) :
    SatisfiesPolarTDSE ħ (fun _ ρ ↦ F ρ) (separatedWavefunction ħ lam m A) R Θ T ↔
      radialOdeResidual ħ lam m F A R = 0 := by
  rw [satisfiesPolarTDSE_iff, polarTdseResidual_separated hħ hR hA1 hA2]
  have h1 : Complex.exp (-Complex.I * ((lam * T / ħ : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have h2 : Complex.exp (Complex.I * ((m * Θ : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have h3 : (ħ ^ 2 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (pow_ne_zero 2 hħ) two_ne_zero) (Real.rpow_pos_of_pos hR _).ne'
  rw [mul_eq_zero, mul_eq_zero, or_iff_right h1, or_iff_right h2, ← Complex.ofReal_zero,
    Complex.ofReal_inj, mul_eq_zero, or_iff_right h3]

end PolarTDSE

private lemma eventually_pos_nhds {x : ℝ} (hx : 0 < x) : ∀ᶠ y in 𝓝 x, 0 < y :=
  Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)) fun _ h ↦ Set.mem_Ioi.mp h

/-! ### 3. Generalized Laguerre Radial Eigenfunctions and Full Exact Wavefunction -/

section LaguerreWavefunction

/-- Reduction of `radialOdeResidual` for the Coulomb-plus-centrifugal reduced potential
$F(R) = -k / R - L_3^2 / (2 R^2)$. -/
theorem radialOdeResidual_coulombCentrifugal {ħ lam m k L3 : ℝ} {A : ℝ → ℝ} {R : ℝ}
    (hħ : ħ ≠ 0) (hR : R ≠ 0) :
    radialOdeResidual ħ lam m (fun ρ ↦ -k / ρ - L3 ^ 2 / (2 * ρ ^ 2)) A R =
      deriv^[2] A R +
        (2 * lam / ħ ^ 2 + 2 * k / (ħ ^ 2 * R) - (m ^ 2 - 1 / 4 - L3 ^ 2 / ħ ^ 2) / R ^ 2) *
          A R := by
  rw [radialOdeResidual_def]; field_simp [hħ, hR]; ring

/-- Closed-form radial solution $A(R) = e^{-R/2} R^{(a + 1)/2} L_b^{(a)}(R)$ built from the
canonical generalized Laguerre polynomial `Polynomial.genLaguerre ℝ a b`. -/
def laguerreRadialFun (a : ℝ) (b : ℕ) (R : ℝ) : ℝ :=
  Real.exp (-R / 2) * R ^ ((a + 1) / 2) * (Polynomial.genLaguerre ℝ a b).eval R

theorem laguerreRadialFun_def (a : ℝ) (b : ℕ) (R : ℝ) :
    laguerreRadialFun a b R =
      Real.exp (-R / 2) * R ^ ((a + 1) / 2) * (Polynomial.genLaguerre ℝ a b).eval R := rfl

private lemma hasDerivAt_laguerreWeight (a : ℝ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun ρ ↦ Real.exp (-ρ / 2) * ρ ^ ((a + 1) / 2))
      (Real.exp (-R / 2) * R ^ ((a + 1) / 2) * (-1 / 2 + (a + 1) / (2 * R))) R := by
  have he : HasDerivAt (fun ρ : ℝ ↦ Real.exp (-ρ / 2)) (Real.exp (-R / 2) * (-1 / 2)) R :=
    ((((hasDerivAt_id' R).fun_neg).div_const 2).congr_deriv (by ring)).exp
  have hp : HasDerivAt (fun ρ : ℝ ↦ ρ ^ ((a + 1) / 2))
      (R ^ ((a + 1) / 2) * ((a + 1) / (2 * R))) R := by
    refine (Real.hasDerivAt_rpow_const (p := (a + 1) / 2) (Or.inl hR.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hR.ne']; field_simp [hR.ne']
  exact (he.fun_mul hp).congr_deriv (by ring)

private lemma hasDerivAt_laguerreRadialFun (a : ℝ) (b : ℕ) {R : ℝ} (hR : 0 < R) :
    let L := Polynomial.genLaguerre ℝ a b
    HasDerivAt (laguerreRadialFun a b)
      (Real.exp (-R / 2) * R ^ ((a + 1) / 2) *
        ((-1 / 2 + (a + 1) / (2 * R)) * L.eval R + L.derivative.eval R)) R := by
  intro L
  exact (((hasDerivAt_laguerreWeight a hR).fun_mul (L.hasDerivAt R)).congr_deriv (by ring))

/-- Differentiability of `laguerreRadialFun a b` on `(0, ∞)`. -/
theorem differentiableAt_laguerreRadialFun (a : ℝ) (b : ℕ) {R : ℝ} (hR : 0 < R) :
    DifferentiableAt ℝ (laguerreRadialFun a b) R :=
  (hasDerivAt_laguerreRadialFun a b hR).differentiableAt

private lemma hasDerivAt_deriv_laguerreRadialFun (a : ℝ) (b : ℕ) {R : ℝ} (hR : 0 < R) :
    let L := Polynomial.genLaguerre ℝ a b
    HasDerivAt (deriv (laguerreRadialFun a b))
      (Real.exp (-R / 2) * R ^ ((a + 1) / 2) *
        ((1 / 4 - (a + 1) / (2 * R) + (a ^ 2 - 1) / (4 * R ^ 2)) * L.eval R +
          ((a + 1 - R) / R) * L.derivative.eval R +
          L.derivative.derivative.eval R)) R := by
  intro L
  have hev : deriv (laguerreRadialFun a b) =ᶠ[𝓝 R] fun ρ ↦
      (Real.exp (-ρ / 2) * ρ ^ ((a + 1) / 2)) *
        ((-1 / 2 + (a + 1) / (2 * ρ)) * L.eval ρ + L.derivative.eval ρ) :=
    (eventually_pos_nhds hR).mono fun ρ hρ ↦ (hasDerivAt_laguerreRadialFun a b hρ).deriv
  have hd_rat : HasDerivAt (fun ρ : ℝ ↦ -1 / 2 + (a + 1) / (2 * ρ))
      (-(a + 1) / (2 * R ^ 2)) R := by
    have hd : HasDerivAt (fun ρ : ℝ ↦ (a + 1) / (2 * ρ)) (-(a + 1) / (2 * R ^ 2)) R := by
      refine ((hasDerivAt_const R (a + 1)).fun_div ((hasDerivAt_id' R).const_mul 2)
        (mul_ne_zero two_ne_zero hR.ne')).congr_deriv ?_
      field_simp [hR.ne']; ring
    exact (hd.const_add (-1 / 2 : ℝ)).congr_deriv (by ring)
  have hd_inner := (hd_rat.fun_mul (L.hasDerivAt R)).fun_add (L.derivative.hasDerivAt R)
  refine (((hasDerivAt_laguerreWeight a hR).fun_mul hd_inner).congr_deriv
    ?_).congr_of_eventuallyEq hev
  generalize Real.exp (-R / 2) * R ^ ((a + 1) / 2) = w
  field_simp [hR.ne']; ring

/-- Differentiability of `deriv (laguerreRadialFun a b)` on `(0, ∞)`. -/
theorem differentiableAt_deriv_laguerreRadialFun (a : ℝ) (b : ℕ) {R : ℝ} (hR : 0 < R) :
    DifferentiableAt ℝ (deriv (laguerreRadialFun a b)) R :=
  (hasDerivAt_deriv_laguerreRadialFun a b hR).differentiableAt

/-- Exact solution of the reduced radial ODE by `laguerreRadialFun a b` when
$\lambda = -\hbar^2 / 8$, $k = \frac{\hbar^2}{4}(2 b + a + 1)$, and
$m^2 = a^2 / 4 + L_3^2 / \hbar^2$. -/
theorem laguerreRadialFun_solves_schr13 {ħ lam m k L3 a : ℝ} {b : ℕ} {R : ℝ}
    (hħ : ħ ≠ 0) (hR : 0 < R)
    (hlam : lam = -ħ ^ 2 / 8)
    (hk : k = ħ ^ 2 / 4 * (2 * (b : ℝ) + a + 1))
    (hm : m ^ 2 = a ^ 2 / 4 + L3 ^ 2 / ħ ^ 2) :
    radialOdeResidual ħ lam m (fun ρ ↦ -k / ρ - L3 ^ 2 / (2 * ρ ^ 2))
      (laguerreRadialFun a b) R = 0 := by
  let L := Polynomial.genLaguerre ℝ a b
  have hR_ne : R ≠ 0 := hR.ne'
  have hode_poly := congr_arg (Polynomial.eval R) (Polynomial.genLaguerre_ode ℝ a b)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero] at hode_poly
  have hL2 : L.derivative.derivative.eval R =
      -(((a + 1 - R) * L.derivative.eval R + (b : ℝ) * L.eval R) / R) := by
    dsimp only [L]; field_simp [hR_ne]; linarith
  have hddA : deriv^[2] (laguerreRadialFun a b) R =
      Real.exp (-R / 2) * R ^ ((a + 1) / 2) *
        ((1 / 4 - (a + 1) / (2 * R) + (a ^ 2 - 1) / (4 * R ^ 2)) * L.eval R +
          ((a + 1 - R) / R) * L.derivative.eval R +
          L.derivative.derivative.eval R) :=
    (hasDerivAt_deriv_laguerreRadialFun a b hR).deriv
  rw [radialOdeResidual_coulombCentrifugal hħ hR_ne, hddA, laguerreRadialFun_def, hL2,
    hlam, hk, hm]
  change _ + _ * (Real.exp (-R / 2) * R ^ ((a + 1) / 2) * L.eval R) = 0
  generalize Real.exp (-R / 2) * R ^ ((a + 1) / 2) = w
  field_simp [hħ, hR_ne]; ring

/-- Full closed-form wavefunction for `specialCentralPotential` with repaired 2D polar prefactor
$|\phi(t)|^{-1}$:
$\psi(r, \theta, t) = |\phi|^{-1} e^{\frac{i \dot{\phi}}{2\hbar \phi} r^2}
  e^{i \hbar T(t) / 8} e^{i \sqrt{a^2 / 4 + L_3^2 / \hbar^2}\, \theta}
  \phi^{1/2} r^{-1/2} e^{-r / (2\phi)} (r / \phi)^{(a+1)/2} L_b^{(a)}(\phi^{-1} r)$. -/
def specialCentralWavefunction (ħ a L3 : ℝ) (b : ℕ) (phi T : ℝ → ℝ) (r θ t : ℝ) : ℂ :=
  ((|phi t|⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((deriv phi t / (2 * ħ * phi t) * r ^ 2 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((ħ * T t / 8 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((Real.sqrt (a ^ 2 / 4 + L3 ^ 2 / ħ ^ 2) * θ : ℝ) : ℂ)) *
    (((phi t) ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) * Real.exp (-r / (2 * phi t)) *
      (r / phi t) ^ ((a + 1) / 2) *
      (Polynomial.genLaguerre ℝ a b).eval ((phi t)⁻¹ * r) : ℝ) : ℂ)

theorem specialCentralWavefunction_def (ħ a L3 : ℝ) (b : ℕ) (phi T : ℝ → ℝ) (r θ t : ℝ) :
    specialCentralWavefunction ħ a L3 b phi T r θ t =
      ((|phi t|⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((deriv phi t / (2 * ħ * phi t) * r ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ħ * T t / 8 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.sqrt (a ^ 2 / 4 + L3 ^ 2 / ħ ^ 2) * θ : ℝ) : ℂ)) *
        (((phi t) ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) * Real.exp (-r / (2 * phi t)) *
          (r / phi t) ^ ((a + 1) / 2) *
          (Polynomial.genLaguerre ℝ a b).eval ((phi t)⁻¹ * r) : ℝ) : ℂ) := rfl

/-- Pointwise agreement of `specialCentralWavefunction` with the composite scaled separated
Laguerre wavefunction for $\hbar \neq 0$, $0 < \phi(t)$, and $0 < r$. -/
theorem specialCentralWavefunction_eq_scaled {ħ a L3 : ℝ} {b : ℕ} {phi T : ℝ → ℝ}
    {r θ t : ℝ} (hħ : ħ ≠ 0) (hphi_pos : 0 < phi t) (hr_pos : 0 < r) :
    specialCentralWavefunction ħ a L3 b phi T r θ t =
      tdseScaledWavefunction ħ phi T
        (separatedWavefunction ħ (-ħ ^ 2 / 8) (Real.sqrt (a ^ 2 / 4 + L3 ^ 2 / ħ ^ 2))
          (laguerreRadialFun a b)) r θ t := by
  rw [specialCentralWavefunction_def, tdseScaledWavefunction_def, separatedWavefunction_def,
    laguerreRadialFun_def]
  have hT_exp : -Complex.I * (((-ħ ^ 2 / 8) * T t / ħ : ℝ) : ℂ) =
      Complex.I * ((ħ * T t / 8 : ℝ) : ℂ) := by
    have h : -((-ħ ^ 2 / 8) * T t / ħ) = ħ * T t / 8 := by field_simp [hħ]
    rw [← h]; push_cast; ring
  have hrpow : ((phi t)⁻¹ * r) ^ (-(1 / 2 : ℝ)) = (phi t) ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hphi_pos.le) hr_pos.le, Real.inv_rpow hphi_pos.le,
      ← Real.rpow_neg hphi_pos.le, neg_neg]
  have hexp_r : -((phi t)⁻¹ * r) / 2 = -r / (2 * phi t) := by
    field_simp [hphi_pos.ne']
  have hdiv : (phi t)⁻¹ * r = r / phi t := inv_mul_eq_div (phi t) r
  rw [hT_exp, hrpow, hexp_r]; simp only [hdiv]; push_cast; ring

private lemma differentiableAt_separated_RT (ħ lam m : ℝ) {A : ℝ → ℝ} {R₀ θ T₀ : ℝ}
    (hR₀ : 0 < R₀) (hA : DifferentiableAt ℝ A R₀) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ separatedWavefunction ħ lam m A p.1 θ p.2) (R₀, T₀) := by
  have hd_T : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * ((lam * p.2 / ħ : ℝ) : ℂ))) (R₀, T₀) := by
    have h1 : DifferentiableAt ℝ (fun τ : ℝ ↦ Complex.exp (-Complex.I * ((lam * τ / ħ : ℝ) : ℂ)))
        T₀ :=
      ((((hasDerivAt_id' T₀).const_mul lam).div_const ħ).ofReal_comp.const_mul
        (-Complex.I)).cexp.differentiableAt
    simpa only [Function.comp_def] using h1.comp (R₀, T₀) (differentiableAt_snd (𝕜 := ℝ))
  have hd_R : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ ((p.1 ^ (-(1 / 2 : ℝ)) * A p.1 : ℝ) : ℂ)) (R₀, T₀) := by
    have h1 : DifferentiableAt ℝ (fun R : ℝ ↦ ((R ^ (-(1 / 2 : ℝ)) * A R : ℝ) : ℂ)) R₀ :=
      (((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hR₀.ne')).fun_mul
        hA.hasDerivAt).ofReal_comp).differentiableAt
    simpa only [Function.comp_def] using h1.comp (R₀, T₀) (differentiableAt_fst (𝕜 := ℝ))
  exact (hd_T.mul_const _).fun_mul hd_R

private lemma differentiableAt_separated_R (ħ lam m : ℝ) {A : ℝ → ℝ} {R θ T₀ : ℝ}
    (hR : 0 < R) (hA : DifferentiableAt ℝ A R) :
    DifferentiableAt ℝ (fun R' ↦ separatedWavefunction ħ lam m A R' θ T₀) R := by
  have h1 := ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hR.ne')).fun_mul
    hA.hasDerivAt).ofReal_comp.differentiableAt
  exact h1.const_mul _

private lemma differentiableAt_deriv_separated_R (ħ lam m : ℝ) {A : ℝ → ℝ} {R₀ θ T₀ : ℝ}
    (hR₀ : 0 < R₀) (hA1 : ∀ᶠ R in 𝓝 R₀, DifferentiableAt ℝ A R)
    (hA2 : DifferentiableAt ℝ (deriv A) R₀) :
    DifferentiableAt ℝ (deriv (fun R' ↦ separatedWavefunction ħ lam m A R' θ T₀)) R₀ := by
  let c : ℂ := Complex.exp (-Complex.I * ((lam * T₀ / ħ : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((m * θ : ℝ) : ℂ))
  have hev : deriv (fun R' ↦ separatedWavefunction ħ lam m A R' θ T₀) =ᶠ[𝓝 R₀]
      fun R ↦ c * ((R ^ (-(1 / 2 : ℝ)) * (-A R / (2 * R) + deriv A R) : ℝ) : ℂ) := by
    refine ((eventually_pos_nhds hR₀).and hA1).mono fun R ⟨hR, hAR⟩ ↦ ?_
    dsimp only
    have hs : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))
        (R ^ (-(1 / 2 : ℝ)) * (-1 / (2 * R))) R := by
      refine (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hR.ne')).congr_deriv ?_
      rw [Real.rpow_sub_one hR.ne']; field_simp [hR.ne']
    have hg_r : HasDerivAt (fun R' : ℝ ↦ R' ^ (-(1 / 2 : ℝ)) * A R')
        (R ^ (-(1 / 2 : ℝ)) * (-A R / (2 * R) + deriv A R)) R := by
      refine (hs.fun_mul hAR.hasDerivAt).congr_deriv ?_
      generalize R ^ (-(1 / 2 : ℝ)) = sr
      field_simp [hR.ne']
    have hfun : (fun R' ↦ separatedWavefunction ħ lam m A R' θ T₀) =
        fun R' ↦ c * ((R' ^ (-(1 / 2 : ℝ)) * A R' : ℝ) : ℂ) := by
      ext R'; rw [separatedWavefunction_def]
    rw [hfun, deriv_const_mul_complex, hg_r.ofReal_comp.deriv]
  have hd_real : DifferentiableAt ℝ
      (fun R : ℝ ↦ R ^ (-(1 / 2 : ℝ)) * (-A R / (2 * R) + deriv A R)) R₀ :=
    (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hR₀.ne')).differentiableAt.fun_mul
      (((hA1.self_of_nhds.fun_neg).fun_div ((differentiableAt_id (𝕜 := ℝ)).const_mul 2)
        (mul_ne_zero two_ne_zero hR₀.ne')).fun_add hA2)
  exact (hd_real.hasDerivAt.ofReal_comp.const_mul c).differentiableAt.congr_of_eventuallyEq hev

/-- Exact satisfaction of the 2D polar TDSE by `specialCentralWavefunction` for
`specialCentralPotential phi k L3` with $k = \frac{\hbar^2}{4}(2 b + a + 1)$, $0 < \phi(t)$,
$0 < r$, and $\dot{T}(t) = \phi(t)^{-2}$. -/
theorem specialCentralWavefunction_satisfiesPolarTDSE {ħ a L3 k : ℝ} {b : ℕ}
    {phi T : ℝ → ℝ} {r θ t : ℝ}
    (hħ : ħ ≠ 0) (hphi_pos : 0 < phi t) (hr_pos : 0 < r)
    (hk : k = ħ ^ 2 / 4 * (2 * (b : ℝ) + a + 1))
    (hphi1 : DifferentiableAt ℝ phi t) (hphi2 : DifferentiableAt ℝ (deriv phi) t)
    (hT : HasDerivAt T ((phi t) ^ (-2 : ℤ)) t) :
    SatisfiesPolarTDSE ħ (specialCentralPotential phi k L3)
      (specialCentralWavefunction ħ a L3 b phi T) r θ t := by
  let m : ℝ := Real.sqrt (a ^ 2 / 4 + L3 ^ 2 / ħ ^ 2)
  let ψbar := separatedWavefunction ħ (-ħ ^ 2 / 8) m (laguerreRadialFun a b)
  let F : ℝ → ℝ := fun R ↦ -k / R - L3 ^ 2 / (2 * R ^ 2)
  have hR₀ : 0 < (phi t)⁻¹ * r := mul_pos (inv_pos.mpr hphi_pos) hr_pos
  have hm_sq : m ^ 2 = a ^ 2 / 4 + L3 ^ 2 / ħ ^ 2 := Real.sq_sqrt (by positivity)
  have hA_ev : ∀ᶠ R in 𝓝 ((phi t)⁻¹ * r), DifferentiableAt ℝ (laguerreRadialFun a b) R :=
    (eventually_pos_nhds hR₀).mono fun R hR ↦ differentiableAt_laguerreRadialFun a b hR
  have hA2 : DifferentiableAt ℝ (deriv (laguerreRadialFun a b)) ((phi t)⁻¹ * r) :=
    differentiableAt_deriv_laguerreRadialFun a b hR₀
  have hbar_sol : SatisfiesPolarTDSE ħ (fun _ ρ ↦ F ρ) ψbar ((phi t)⁻¹ * r) θ (T t) :=
    (satisfiesPolarTDSE_separated_iff hħ hR₀ hA_ev hA2).mpr
      (laguerreRadialFun_solves_schr13 hħ hR₀ rfl hk hm_sq)
  have hscaled_sol : SatisfiesPolarTDSE ħ (leachCaseIIIPotential phi F)
      (tdseScaledWavefunction ħ phi T ψbar) r θ t :=
    satisfiesPolarTDSE_scaled hħ hphi_pos hr_pos hphi1 hphi2 hT
      (differentiableAt_separated_RT _ _ _ hR₀ hA_ev.self_of_nhds)
      ((eventually_pos_nhds hR₀).mono fun R hR ↦
        differentiableAt_separated_R _ _ _ hR (differentiableAt_laguerreRadialFun a b hR))
      (differentiableAt_deriv_separated_R _ _ _ hR₀ hA_ev hA2)
      hbar_sol
  -- Transfer derivatives from tdseScaledWavefunction to specialCentralWavefunction near (r, θ, t)
  rw [satisfiesPolarTDSE_iff] at hscaled_sol ⊢
  rw [← hscaled_sol, polarTdseResidual_def, polarTdseResidual_def]
  have hphi_ev : ∀ᶠ τ in 𝓝 t, 0 < phi τ :=
    hphi1.continuousAt.eventually (eventually_pos_nhds hphi_pos)
  have heq_t : (fun τ ↦ specialCentralWavefunction ħ a L3 b phi T r θ τ) =ᶠ[𝓝 t]
      fun τ ↦ tdseScaledWavefunction ħ phi T ψbar r θ τ :=
    hphi_ev.mono fun τ hτ ↦ specialCentralWavefunction_eq_scaled hħ hτ hr_pos
  have heq_r1 : ∀ ρ > 0,
      specialCentralWavefunction ħ a L3 b phi T ρ θ t =
        tdseScaledWavefunction ħ phi T ψbar ρ θ t := fun ρ hρ ↦
    specialCentralWavefunction_eq_scaled hħ hphi_pos hρ
  have hdr_eq : deriv (fun ρ ↦ specialCentralWavefunction ħ a L3 b phi T ρ θ t) r =
      deriv (fun ρ ↦ tdseScaledWavefunction ħ phi T ψbar ρ θ t) r :=
    Filter.EventuallyEq.deriv_eq ((eventually_pos_nhds hr_pos).mono heq_r1)
  have hdrr_eq : deriv (fun ρ ↦ deriv (fun ρ' ↦
        specialCentralWavefunction ħ a L3 b phi T ρ' θ t) ρ) r =
      deriv (fun ρ ↦ deriv (fun ρ' ↦ tdseScaledWavefunction ħ phi T ψbar ρ' θ t) ρ) r := by
    refine Filter.EventuallyEq.deriv_eq ((eventually_pos_nhds hr_pos).mono fun ρ hρ ↦ ?_)
    exact Filter.EventuallyEq.deriv_eq ((eventually_pos_nhds hρ).mono heq_r1)
  have heq_θ : (fun φ ↦ specialCentralWavefunction ħ a L3 b phi T r φ t) =
      fun φ ↦ tdseScaledWavefunction ħ phi T ψbar r φ t :=
    funext fun _ ↦ specialCentralWavefunction_eq_scaled hħ hphi_pos hr_pos
  rw [heq_t.deriv_eq, hdr_eq, hdrr_eq, heq_θ,
    specialCentralWavefunction_eq_scaled hħ hphi_pos hr_pos,
    specialCentralPotential_eq_leachCaseIII hphi_pos.ne' hr_pos.ne']

end LaguerreWavefunction

/-! ### 4. Prefactor Discrepancy in Literal 1D-Style Formulas -/

section PrefactorErratum

/-- Literal scaling formula carrying the 1D prefactor $|\phi(t)|^{-1/2}$ in place of
$|\phi(t)|^{-1}$. -/
def tdseLiteralWavefunction (ħ : ℝ) (phi T : ℝ → ℝ) (ψbar : ℝ → ℝ → ℝ → ℂ) (r θ t : ℝ) : ℂ :=
  ((|phi t| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((deriv phi t / (2 * ħ * phi t) * r ^ 2 : ℝ) : ℂ)) *
    ψbar ((phi t)⁻¹ * r) θ (T t)

theorem tdseLiteralWavefunction_def (ħ : ℝ) (phi T : ℝ → ℝ) (ψbar : ℝ → ℝ → ℝ → ℂ)
    (r θ t : ℝ) :
    tdseLiteralWavefunction ħ phi T ψbar r θ t =
      ((|phi t| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((deriv phi t / (2 * ħ * phi t) * r ^ 2 : ℝ) : ℂ)) *
        ψbar ((phi t)⁻¹ * r) θ (T t) := rfl

/-- Literal full wavefunction carrying the 1D prefactor $|\phi(t)|^{-1/2}$. -/
def specialCentralLiteralWavefunction (ħ a L3 : ℝ) (b : ℕ) (phi T : ℝ → ℝ) (r θ t : ℝ) : ℂ :=
  ((|phi t| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((deriv phi t / (2 * ħ * phi t) * r ^ 2 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((ħ * T t / 8 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((Real.sqrt (a ^ 2 / 4 + L3 ^ 2 / ħ ^ 2) * θ : ℝ) : ℂ)) *
    (((phi t) ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) * Real.exp (-r / (2 * phi t)) *
      (r / phi t) ^ ((a + 1) / 2) *
      (Polynomial.genLaguerre ℝ a b).eval ((phi t)⁻¹ * r) : ℝ) : ℂ)

theorem specialCentralLiteralWavefunction_def (ħ a L3 : ℝ) (b : ℕ) (phi T : ℝ → ℝ)
    (r θ t : ℝ) :
    specialCentralLiteralWavefunction ħ a L3 b phi T r θ t =
      ((|phi t| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((deriv phi t / (2 * ħ * phi t) * r ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ħ * T t / 8 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.sqrt (a ^ 2 / 4 + L3 ^ 2 / ħ ^ 2) * θ : ℝ) : ℂ)) *
        (((phi t) ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) * Real.exp (-r / (2 * phi t)) *
          (r / phi t) ^ ((a + 1) / 2) *
          (Polynomial.genLaguerre ℝ a b).eval ((phi t)⁻¹ * r) : ℝ) : ℂ) := rfl

private lemma tdseLiteral_eq_sqrt_mul_scaled {ħ : ℝ} {phi T : ℝ → ℝ} {ψbar : ℝ → ℝ → ℝ → ℂ}
    {r θ t : ℝ} (hphi_pos : 0 < phi t) :
    tdseLiteralWavefunction ħ phi T ψbar r θ t =
      (Real.sqrt (phi t) : ℂ) * tdseScaledWavefunction ħ phi T ψbar r θ t := by
  have hpref_r : |phi t| ^ (-(1 / 2 : ℝ)) = Real.sqrt (phi t) * |phi t|⁻¹ := by
    rw [abs_of_pos hphi_pos, Real.rpow_neg hphi_pos.le, ← Real.sqrt_eq_rpow]
    have hs_ne : Real.sqrt (phi t) ≠ 0 := (Real.sqrt_pos.mpr hphi_pos).ne'
    have h2 : Real.sqrt (phi t) ^ 2 = phi t := Real.sq_sqrt hphi_pos.le
    field_simp [hphi_pos.ne', hs_ne]
    exact h2.symm
  have hpref : ((|phi t| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (Real.sqrt (phi t) : ℂ) * ((|phi t|⁻¹ : ℝ) : ℂ) := by exact_mod_cast hpref_r
  rw [tdseLiteralWavefunction_def, tdseScaledWavefunction_def, hpref]; ring

/-- Exact residual of `tdseLiteralWavefunction`: when $\bar{\psi}$ solves the reduced polar TDSE,
the literal $|\phi|^{-1/2}$ formula leaves the nonzero residual
$\frac{i \hbar \dot{\phi}(t)}{2 \phi(t)} \psi_{\mathrm{lit}}(r, \theta, t)$. -/
theorem polarTdseResidual_literal {ħ : ℝ} {phi T F : ℝ → ℝ} {ψbar : ℝ → ℝ → ℝ → ℂ}
    {r θ t : ℝ} (hħ : ħ ≠ 0) (hphi_pos : 0 < phi t) (hr : 0 < r)
    (hphi1 : DifferentiableAt ℝ phi t) (hphi2 : DifferentiableAt ℝ (deriv phi) t)
    (hT : HasDerivAt T ((phi t) ^ (-2 : ℤ)) t)
    (hψ_RT : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ψbar p.1 θ p.2) ((phi t)⁻¹ * r, T t))
    (hψ_R1 : ∀ᶠ R in 𝓝 ((phi t)⁻¹ * r), DifferentiableAt ℝ (fun R' ↦ ψbar R' θ (T t)) R)
    (hψ_R2 : DifferentiableAt ℝ (deriv (fun R' ↦ ψbar R' θ (T t))) ((phi t)⁻¹ * r))
    (hsol : SatisfiesPolarTDSE ħ (fun _ ρ ↦ F ρ) ψbar ((phi t)⁻¹ * r) θ (T t)) :
    polarTdseResidual ħ (leachCaseIIIPotential phi F)
        (tdseLiteralWavefunction ħ phi T ψbar) r θ t =
      (Complex.I * (ħ : ℂ) * ((deriv phi t : ℝ) : ℂ) / (2 * (phi t : ℂ))) *
        tdseLiteralWavefunction ħ phi T ψbar r θ t := by
  let ψs := tdseScaledWavefunction ħ phi T ψbar
  have hscaled_zero : polarTdseResidual ħ (leachCaseIIIPotential phi F) ψs r θ t = 0 :=
    satisfiesPolarTDSE_iff.mp
      (satisfiesPolarTDSE_scaled hħ hphi_pos hr hphi1 hphi2 hT hψ_RT hψ_R1 hψ_R2 hsol)
  -- ψs is differentiable in t at t
  have hψs_diff_t : DifferentiableAt ℝ (fun τ ↦ ψs r θ τ) t := by
    have hphi_ev : ∀ᶠ τ in 𝓝 t, 0 < phi τ :=
      hphi1.continuousAt.eventually (eventually_pos_nhds hphi_pos)
    have hev : (fun τ ↦ ψs r θ τ) =ᶠ[𝓝 t] fun τ ↦
        (((phi τ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((deriv phi τ / (2 * ħ * phi τ) * r ^ 2 : ℝ) : ℂ)) *
          ψbar ((phi τ)⁻¹ * r) θ (T τ) :=
      hphi_ev.mono fun τ hτ ↦ by
        dsimp only [ψs]; rw [tdseScaledWavefunction_def, abs_of_pos hτ]
    have hd1 : DifferentiableAt ℝ (fun τ ↦ (((phi τ)⁻¹ : ℝ) : ℂ)) t :=
      ((hphi1.hasDerivAt.inv hphi_pos.ne').ofReal_comp).differentiableAt
    have hden : 2 * ħ * phi t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hħ) hphi_pos.ne'
    have hd2 : DifferentiableAt ℝ (fun τ ↦
        Complex.exp (Complex.I * ((deriv phi τ / (2 * ħ * phi τ) * r ^ 2 : ℝ) : ℂ))) t :=
      ((((hphi2.hasDerivAt.fun_div (hphi1.hasDerivAt.const_mul (2 * ħ)) hden).mul_const
        (r ^ 2)).ofReal_comp.const_mul Complex.I).cexp).differentiableAt
    have hd3 : DifferentiableAt ℝ (fun τ ↦ ψbar ((phi τ)⁻¹ * r) θ (T τ)) t :=
      (hasDerivAt_two_var_complex (Ψ := fun R τ ↦ ψbar R θ τ) hψ_RT
        ((hphi1.hasDerivAt.inv hphi_pos.ne').mul_const r) hT).differentiableAt
    exact ((hd1.fun_mul hd2).fun_mul hd3).congr_of_eventuallyEq hev
  -- Relate all derivatives of ψ_lit = √phi * ψs to ψs
  have hdt : deriv (fun τ ↦ tdseLiteralWavefunction ħ phi T ψbar r θ τ) t =
      ((deriv phi t / (2 * Real.sqrt (phi t)) : ℝ) : ℂ) * ψs r θ t +
        (Real.sqrt (phi t) : ℂ) * deriv (fun τ ↦ ψs r θ τ) t := by
    have hphi_ev : ∀ᶠ τ in 𝓝 t, 0 < phi τ :=
      hphi1.continuousAt.eventually (eventually_pos_nhds hphi_pos)
    have hev : (fun τ ↦ tdseLiteralWavefunction ħ phi T ψbar r θ τ) =ᶠ[𝓝 t]
        fun τ ↦ (Real.sqrt (phi τ) : ℂ) * ψs r θ τ :=
      hphi_ev.mono fun τ hτ ↦ tdseLiteral_eq_sqrt_mul_scaled hτ
    rw [hev.deriv_eq]
    have hds : HasDerivAt (fun τ ↦ (Real.sqrt (phi τ) : ℂ))
        ((deriv phi t / (2 * Real.sqrt (phi t)) : ℝ) : ℂ) t :=
      (((hphi1.hasDerivAt.sqrt hphi_pos.ne').congr_deriv (by ring)).ofReal_comp)
    exact (hds.fun_mul hψs_diff_t.hasDerivAt).deriv
  have hdr1 : ∀ ρ, tdseLiteralWavefunction ħ phi T ψbar ρ θ t =
      (Real.sqrt (phi t) : ℂ) * ψs ρ θ t := fun _ ↦ tdseLiteral_eq_sqrt_mul_scaled hphi_pos
  have hdθ1 : ∀ φ, tdseLiteralWavefunction ħ phi T ψbar r φ t =
      (Real.sqrt (phi t) : ℂ) * ψs r φ t := fun _ ↦ tdseLiteral_eq_sqrt_mul_scaled hphi_pos
  rw [polarTdseResidual_def, hdt]
  simp_rw [hdr1, hdθ1, deriv_const_mul_complex]
  have hlin : Complex.I * (ħ : ℂ) *
        (((deriv phi t / (2 * Real.sqrt (phi t)) : ℝ) : ℂ) * ψs r θ t +
          (Real.sqrt (phi t) : ℂ) * deriv (fun τ ↦ ψs r θ τ) t) +
      (ħ : ℂ) ^ 2 / 2 *
        ((Real.sqrt (phi t) : ℂ) * deriv (fun ρ ↦ deriv (fun ρ' ↦ ψs ρ' θ t) ρ) r +
          1 / (r : ℂ) * ((Real.sqrt (phi t) : ℂ) * deriv (fun ρ ↦ ψs ρ θ t) r) +
          1 / (r : ℂ) ^ 2 *
            ((Real.sqrt (phi t) : ℂ) * deriv (fun φ ↦ deriv (fun φ' ↦ ψs r φ' t) φ) θ)) -
      (leachCaseIIIPotential phi F t r : ℂ) * ((Real.sqrt (phi t) : ℂ) * ψs r θ t) =
      (Real.sqrt (phi t) : ℂ) * polarTdseResidual ħ (leachCaseIIIPotential phi F) ψs r θ t +
        Complex.I * (ħ : ℂ) * ((deriv phi t / (2 * Real.sqrt (phi t)) : ℝ) : ℂ) * ψs r θ t := by
    rw [polarTdseResidual_def]; ring
  rw [hlin, hscaled_zero, mul_zero, zero_add]
  have hs_ne : (Real.sqrt (phi t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hphi_pos).ne'
  have hp_c : (phi t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hphi_pos.ne'
  have hsq_c : (Real.sqrt (phi t) : ℂ) ^ 2 = (phi t : ℂ) := by
    exact_mod_cast Real.sq_sqrt hphi_pos.le
  push_cast
  field_simp [hs_ne, hp_c]
  ring_nf; rw [hsq_c]

/-- Concrete counterexample on genuine carriers ($\hbar = 1$, $a = 0$, $b = 0$, $L_3 = 0$,
$k = 1/4$, $\phi(t) = e^t$, $T(t) = -e^{-2t} / 2$): both literal $|\phi|^{-1/2}$ wavefunctions
(`tdseLiteralWavefunction` and `specialCentralLiteralWavefunction`) fail `SatisfiesPolarTDSE` at
$(r, \theta, t) = (1, 0, 0)$, whereas the repaired $|\phi|^{-1}$ `specialCentralWavefunction`
is nonvanishing and satisfies `SatisfiesPolarTDSE` for all $r > 0$, $\theta$, $t$. -/
theorem schr12_schr16_literal_fails_tdse :
    let T : ℝ → ℝ := fun τ ↦ -Real.exp (-2 * τ) / 2
    let ψbar := separatedWavefunction 1 (-1 / 8) 0 (laguerreRadialFun 0 0)
    ¬ SatisfiesPolarTDSE 1 (specialCentralPotential Real.exp (1 / 4) 0)
        (tdseLiteralWavefunction 1 Real.exp T ψbar) 1 0 0 ∧
      ¬ SatisfiesPolarTDSE 1 (specialCentralPotential Real.exp (1 / 4) 0)
        (specialCentralLiteralWavefunction 1 0 0 0 Real.exp T) 1 0 0 ∧
      specialCentralWavefunction 1 0 0 0 Real.exp T 1 0 0 ≠ 0 ∧
      ∀ r > 0, ∀ θ t : ℝ,
        SatisfiesPolarTDSE 1 (specialCentralPotential Real.exp (1 / 4) 0)
          (specialCentralWavefunction 1 0 0 0 Real.exp T) r θ t := by
  intro T ψbar
  have hT : ∀ t : ℝ, HasDerivAt T ((Real.exp t) ^ (-2 : ℤ)) t := fun t ↦ by
    have hd : HasDerivAt T (Real.exp (-2 * t)) t :=
      (((((hasDerivAt_id' t).const_mul (-2)).exp).fun_neg).div_const 2).congr_deriv (by ring)
    refine hd.congr_deriv ?_
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← Real.exp_nat_mul,
      ← Real.exp_neg]
    congr 1; push_cast; ring
  have hk : (1 / 4 : ℝ) = 1 ^ 2 / 4 * (2 * ((0 : ℕ) : ℝ) + 0 + 1) := by norm_num
  have hsol_all : ∀ r > 0, ∀ θ t : ℝ,
      SatisfiesPolarTDSE 1 (specialCentralPotential Real.exp (1 / 4) 0)
        (specialCentralWavefunction 1 0 0 0 Real.exp T) r θ t := fun r hr θ t ↦
    specialCentralWavefunction_satisfiesPolarTDSE one_ne_zero (Real.exp_pos t) hr hk
      Real.differentiable_exp.differentiableAt
      (by rw [Real.deriv_exp]; exact Real.differentiable_exp.differentiableAt) (hT t)
  -- Evaluate residual of tdseLiteralWavefunction at (1, 0, 0)
  let F : ℝ → ℝ := fun R ↦ -(1 / 4 : ℝ) / R - 0 ^ 2 / (2 * R ^ 2)
  have hR₀ : (0 : ℝ) < (Real.exp 0)⁻¹ * 1 := by simp
  have hA_ev : ∀ᶠ R in 𝓝 ((Real.exp 0)⁻¹ * 1), DifferentiableAt ℝ (laguerreRadialFun 0 0) R :=
    (eventually_pos_nhds hR₀).mono fun R hR ↦ differentiableAt_laguerreRadialFun 0 0 hR
  have hA2 : DifferentiableAt ℝ (deriv (laguerreRadialFun 0 0)) ((Real.exp 0)⁻¹ * 1) :=
    differentiableAt_deriv_laguerreRadialFun 0 0 hR₀
  have hbar_sol : SatisfiesPolarTDSE 1 (fun _ ρ ↦ F ρ) ψbar ((Real.exp 0)⁻¹ * 1) 0 (T 0) :=
    (satisfiesPolarTDSE_separated_iff one_ne_zero hR₀ hA_ev hA2).mpr
      (laguerreRadialFun_solves_schr13 one_ne_zero hR₀ (by norm_num) hk (by norm_num))
  have hres_lit := polarTdseResidual_literal (F := F) one_ne_zero (Real.exp_pos 0) zero_lt_one
    Real.differentiable_exp.differentiableAt
    (by rw [Real.deriv_exp]; exact Real.differentiable_exp.differentiableAt) (hT 0)
    (differentiableAt_separated_RT _ _ _ hR₀ hA_ev.self_of_nhds)
    ((eventually_pos_nhds hR₀).mono fun R hR ↦
      differentiableAt_separated_R _ _ _ hR (differentiableAt_laguerreRadialFun 0 0 hR))
    (differentiableAt_deriv_separated_R _ _ _ hR₀ hA_ev hA2) hbar_sol
  have hpot_eq :
      specialCentralPotential Real.exp (1 / 4) 0 = leachCaseIIIPotential Real.exp F := by
    ext t r
    by_cases hr : r = 0
    · subst hr
      rw [specialCentralPotential_def, leachCaseIIIPotential_def]; dsimp only [F]; simp
    · exact specialCentralPotential_eq_leachCaseIII (Real.exp_ne_zero t) hr
  have hlit_ne : tdseLiteralWavefunction 1 Real.exp T ψbar 1 0 0 ≠ 0 := by
    dsimp only [ψbar]
    rw [tdseLiteralWavefunction_def, separatedWavefunction_def, laguerreRadialFun_def]
    simp only [Real.exp_zero, abs_one, Real.one_rpow, Complex.ofReal_one, one_mul, inv_one,
      Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]
    refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _)) ?_)
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hfail1 : ¬ SatisfiesPolarTDSE 1 (specialCentralPotential Real.exp (1 / 4) 0)
      (tdseLiteralWavefunction 1 Real.exp T ψbar) 1 0 0 := by
    rw [satisfiesPolarTDSE_iff, hpot_eq, hres_lit, Real.deriv_exp, Real.exp_zero,
      Complex.ofReal_one]
    refine mul_ne_zero ?_ hlit_ne
    rw [mul_one, mul_one, mul_one]; exact div_ne_zero Complex.I_ne_zero two_ne_zero
  -- specialCentralLiteralWavefunction agrees with tdseLiteralWavefunction on r > 0
  have heq_lit : ∀ r > 0, ∀ θ t : ℝ,
      specialCentralLiteralWavefunction 1 0 0 0 Real.exp T r θ t =
        tdseLiteralWavefunction 1 Real.exp T ψbar r θ t := fun r hr θ t ↦ by
    have hm0 : Real.sqrt ((0 : ℝ) ^ 2 / 4 + 0 ^ 2 / 1 ^ 2) = 0 := by norm_num
    have h1 := specialCentralWavefunction_eq_scaled (ħ := 1) (a := 0) (L3 := 0) (b := 0)
      (phi := Real.exp) (T := T) (r := r) (θ := θ) (t := t) one_ne_zero (Real.exp_pos t) hr
    rw [hm0, show -(1 : ℝ) ^ 2 / 8 = -1 / 8 by norm_num] at h1
    rw [specialCentralLiteralWavefunction_def, tdseLiteralWavefunction_def,
      abs_of_pos (Real.exp_pos t)]
    rw [specialCentralWavefunction_def, tdseScaledWavefunction_def,
      abs_of_pos (Real.exp_pos t)] at h1
    have hp_c : (((Real.exp t)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.exp_ne_zero t))
    have hcore :
        Complex.exp (Complex.I * ((deriv Real.exp t / (2 * 1 * Real.exp t) * r ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((1 * T t / 8 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.sqrt (0 ^ 2 / 4 + 0 ^ 2 / 1 ^ 2) * θ : ℝ) : ℂ)) *
          (((Real.exp t) ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) * Real.exp (-r / (2 * Real.exp t)) *
            (r / Real.exp t) ^ (((0 : ℝ) + 1) / 2) *
            (Polynomial.genLaguerre ℝ 0 0).eval ((Real.exp t)⁻¹ * r) : ℝ) : ℂ) =
        Complex.exp (Complex.I * ((deriv Real.exp t / (2 * 1 * Real.exp t) * r ^ 2 : ℝ) : ℂ)) *
          ψbar ((Real.exp t)⁻¹ * r) θ (T t) := by
      apply mul_left_cancel₀ hp_c
      linear_combination h1
    linear_combination (((Real.exp t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * hcore
  have hfail2 : ¬ SatisfiesPolarTDSE 1 (specialCentralPotential Real.exp (1 / 4) 0)
      (specialCentralLiteralWavefunction 1 0 0 0 Real.exp T) 1 0 0 := by
    rw [satisfiesPolarTDSE_iff] at hfail1 ⊢
    intro h0; apply hfail1
    rw [← h0, polarTdseResidual_def, polarTdseResidual_def]
    have ht_eq : (fun τ ↦ specialCentralLiteralWavefunction 1 0 0 0 Real.exp T 1 0 τ) =
        fun τ ↦ tdseLiteralWavefunction 1 Real.exp T ψbar 1 0 τ :=
      funext fun τ ↦ heq_lit 1 zero_lt_one 0 τ
    have hθ_eq : (fun φ ↦ specialCentralLiteralWavefunction 1 0 0 0 Real.exp T 1 φ 0) =
        fun φ ↦ tdseLiteralWavefunction 1 Real.exp T ψbar 1 φ 0 :=
      funext fun φ ↦ heq_lit 1 zero_lt_one φ 0
    have hr1_eq : deriv (fun ρ ↦ specialCentralLiteralWavefunction 1 0 0 0 Real.exp T ρ 0 0) 1 =
        deriv (fun ρ ↦ tdseLiteralWavefunction 1 Real.exp T ψbar ρ 0 0) 1 :=
      Filter.EventuallyEq.deriv_eq ((eventually_pos_nhds zero_lt_one).mono fun ρ hρ ↦
        heq_lit ρ hρ 0 0)
    have hr2_eq : deriv (fun ρ ↦ deriv (fun ρ' ↦
          specialCentralLiteralWavefunction 1 0 0 0 Real.exp T ρ' 0 0) ρ) 1 =
        deriv (fun ρ ↦ deriv (fun ρ' ↦ tdseLiteralWavefunction 1 Real.exp T ψbar ρ' 0 0) ρ) 1 :=
      Filter.EventuallyEq.deriv_eq ((eventually_pos_nhds zero_lt_one).mono fun ρ hρ ↦
        Filter.EventuallyEq.deriv_eq ((eventually_pos_nhds hρ).mono fun ρ' hρ' ↦
          heq_lit ρ' hρ' 0 0))
    rw [ht_eq, hθ_eq, hr1_eq, hr2_eq, heq_lit 1 zero_lt_one 0 0]
  have hrep_ne : specialCentralWavefunction 1 0 0 0 Real.exp T 1 0 0 ≠ 0 := by
    have hm0 : Real.sqrt ((0 : ℝ) ^ 2 / 4 + 0 ^ 2 / 1 ^ 2) = 0 := by norm_num
    have h1 := specialCentralWavefunction_eq_scaled (ħ := 1) (a := 0) (L3 := 0) (b := 0)
      (phi := Real.exp) (T := T) (r := 1) (θ := 0) (t := 0)
      one_ne_zero (Real.exp_pos 0) zero_lt_one
    rw [hm0, show -(1 : ℝ) ^ 2 / 8 = -1 / 8 by norm_num] at h1
    rw [h1]
    have hrel := tdseLiteral_eq_sqrt_mul_scaled (ħ := 1) (phi := Real.exp) (T := T)
      (ψbar := ψbar) (r := 1) (θ := 0) (t := 0) (Real.exp_pos 0)
    rw [Real.exp_zero, Real.sqrt_one, Complex.ofReal_one, one_mul] at hrel
    rw [← hrel]; exact hlit_ne
  exact ⟨hfail1, hfail2, hrep_ne, hsol_all⟩

end PrefactorErratum

end Papers.arxiv_2111_08624
