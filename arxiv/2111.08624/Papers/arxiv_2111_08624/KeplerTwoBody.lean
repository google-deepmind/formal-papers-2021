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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Time-Dependent Generalized Kepler Potential and Variable-Mass Two-Body Problem

Formalization of Subsections 3.2 (`sec.app2`, `gen.1`–`gen.4`, L354–391) and 3.5 (`sec.app5`,
`eq.bin1`–`eq.bin4`, L487–521) of `arXiv:2111.08624v2`:

1. **Generalized Kepler potential (`sec.app2`)**: `genKeplerPotential`, Case a non-existence for
   $\omega(t) \neq 0$, $\nu \notin \{-2, -1, 2\}$ (`genKepler_not_lfiCentralPotential`), Leach
   Case III form (`genKeplerCaseIIIPotential`, `genKeplerCaseIIIQfi`, `genKeplerCaseIII_eq_qfi`,
   `genKeplerCaseIIIQfi_const_along_polarCentralSol`), integrable frequency $\omega_\nu$ and QFI
   $J_\nu$ (`quadPoly`, `genKeplerFreq`, `genKeplerQfi`, `genKepler_eq_leachCaseIII`,
   `genKeplerQfi_const_along_polarCentralSol`), and standard Kepler ($\nu = 1$, $k_1 = 0$) linear
   degeneration (`genKepler_standard_degeneration`,
   `genKepler_standard_degeneration_of_discriminant_zero`).
2. **Variable-mass two-body problem (`sec.app5`)**: variable-mass point dynamics in $\mathbb{R}^3$
   (`Vec3`, `IsIsotropicMassLoss`, `IsVariableMassSol`, `variableMassSol_isotropic_iff`), binary
   equations and planar polar reduction (`IsBinaryVariableMassSol`, `binary_force_unitVec_eq`,
   `binary_relative_eom`, `IsPlanarBinaryPolar`, `binary_planar_to_polarCentralSol`), and
   Mestschersky mass laws $m_I, m_{II}, m_{III}$ (`mestscherskyMassI`, `mestscherskyMassII`,
   `mestscherskyMassIII`, `mestscherskyMassIII_eq_genKepler`, `mestscherskyMassII_eq_massIII`,
   `mestscherskyMassI_eq_massIII`, `mestscherskyMassIII_eq_massI_of_discriminant_zero`,
   `mestschersky_qfi_const_along_binary`).
3. **Non-autonomous witnesses**: exact expanding-spiral orbits (`genKepler_witness`,
   `binary_mestschersky_witness`).

## Main declarations

* Generalized Kepler: `isPolarCentralSol_congr`, `genKeplerPotential`,
  `genKepler_not_lfiCentralPotential`, `genKeplerCaseIIIPotential`, `genKeplerCaseIIIQfi`,
  `genKeplerCaseIII_eq_qfi`, `genKeplerCaseIIIQfi_const_along_polarCentralSol`, `quadPoly`,
  `genKeplerFreq`, `genKeplerQfi`, `genKepler_eq_leachCaseIII`,
  `genKeplerQfi_const_along_polarCentralSol`, `genKepler_standard_degeneration`,
  `genKepler_standard_degeneration_of_discriminant_zero`.
* Variable-mass binary: `Vec3`, `IsIsotropicMassLoss`, `IsVariableMassSol`,
  `variableMassSol_isotropic_iff`, `IsBinaryVariableMassSol`, `binary_force_unitVec_eq`,
  `binary_relative_eom`, `IsPlanarBinaryPolar`, `binary_planar_to_polarCentralSol`,
  `mestscherskyMassIII`, `mestscherskyMassII`, `mestscherskyMassI`,
  `mestscherskyMassIII_eq_genKepler`, `mestscherskyMassII_eq_massIII`,
  `mestscherskyMassI_eq_massIII`, `mestscherskyMassIII_eq_massI_of_discriminant_zero`,
  `mestschersky_qfi_const_along_binary`.
* Witnesses: `genKepler_witness`, `binary_mestschersky_witness`.

## Source correspondence

* `sec.app2`, `gen.1`–`gen.4`: `genKeplerPotential` through
  `genKepler_standard_degeneration_of_discriminant_zero`.
* `sec.app5`, `eq.bin1`–`eq.bin4`: `IsIsotropicMassLoss` through
  `mestschersky_qfi_const_along_binary`.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology

namespace Papers.arxiv_2111_08624

/-! ### 1. Time-Dependent Generalized Kepler Potential (`sec.app2`, `gen.1`–`gen.4`) -/

section GeneralizedKepler

/-- Congruence of `IsPolarCentralSol` for central potentials agreeing on `(0, ∞)` at each
`t ∈ s`. -/
theorem isPolarCentralSol_congr {V₁ V₂ : ℝ → ℝ → ℝ} {L3 : ℝ} {r θ : ℝ → ℝ} {s : Set ℝ}
    (hV : ∀ t ∈ s, ∀ ρ > 0, V₁ t ρ = V₂ t ρ) (hsol : IsPolarCentralSol V₁ L3 r θ s) :
    IsPolarCentralSol V₂ L3 r θ s := by
  rw [isPolarCentralSol_iff] at hsol ⊢
  intro t ht
  obtain ⟨hr_pos, hr1, hθ1, hrr, hL⟩ := hsol t ht
  have hev : V₁ t =ᶠ[𝓝 (r t)] V₂ t :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr_pos) fun ρ hρ ↦ hV t ht ρ hρ
  have hrad : radialDeriv V₁ t (r t) = radialDeriv V₂ t (r t) := by
    rw [radialDeriv_def, radialDeriv_def, hev.deriv_eq]
  exact ⟨hr_pos, hr1, hθ1, hrad ▸ hrr, hL⟩

/-- Time-dependent generalized Kepler potential: $V(t, r) = -\omega(t) / r^\nu$. -/
def genKeplerPotential (ω : ℝ → ℝ) (ν t r : ℝ) : ℝ := -(ω t) / r ^ ν
theorem genKeplerPotential_def (ω : ℝ → ℝ) (ν t r : ℝ) :
    genKeplerPotential ω ν t r = -(ω t) / r ^ ν := rfl

/-- Case a non-existence: when $\omega(t) \neq 0$ and
$\nu \notin \{-2, -1, 2\}$, `genKeplerPotential ω ν t` cannot equal `lfiCentralPotential g2 g L3 t`
for all $r > 0$. -/
theorem genKepler_not_lfiCentralPotential {ω : ℝ → ℝ} {ν t : ℝ}
    (hω : ω t ≠ 0) (hν : ν ∉ ({-2, -1, 2} : Set ℝ)) :
    ¬ ∃ (g2 g : ℝ → ℝ) (L3 : ℝ), ∀ r > 0,
      genKeplerPotential ω ν t r = lfiCentralPotential g2 g L3 t r := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hν
  obtain ⟨hν1, hν2, hν3⟩ := hν
  rintro ⟨g2, g, L3, heq⟩
  let a : ℝ := -(deriv^[2] g2 t / (2 * g2 t))
  let b : ℝ := deriv g t / g2 t
  let c : ℝ := L3 ^ 2 / 2
  have hstep1 : ∀ r ∈ Set.Ioi (0 : ℝ), a * r ^ 4 + b * r ^ 3 - c = -(ω t) * r ^ (2 - ν) :=
    fun r hr ↦ by
      have h := heq r hr
      rw [genKeplerPotential_def, lfiCentralPotential_def] at h
      have hrp : r ^ (2 - ν) = r ^ 2 / r ^ ν := by rw [Real.rpow_sub hr, Real.rpow_two]
      rw [hrp]; dsimp only [a, b, c]
      have hmul : r ^ 2 * (-(deriv^[2] g2 t / (2 * g2 t)) * r ^ 2 + deriv g t / g2 t * r -
          L3 ^ 2 / (2 * r ^ 2)) = r ^ 2 * (-ω t / r ^ ν) := by rw [h]
      field_simp [hr.ne'] at hmul ⊢; linarith
  have hstep2 : ∀ r ∈ Set.Ioi (0 : ℝ),
      4 * a * r ^ 3 + 3 * b * r ^ 2 = -(ω t) * (2 - ν) * r ^ (1 - ν) := fun r hr ↦ by
    have hdL : HasDerivAt (fun ρ : ℝ ↦ a * ρ ^ 4 + b * ρ ^ 3 - c)
        (4 * a * r ^ 3 + 3 * b * r ^ 2) r := by
      refine ((((hasDerivAt_id' r).fun_pow 4).const_mul a).fun_add
        (((hasDerivAt_id' r).fun_pow 3).const_mul b) |>.sub_const c).congr_deriv (by ring)
    have hdR : HasDerivAt (fun ρ : ℝ ↦ -(ω t) * ρ ^ (2 - ν))
        (-(ω t) * (2 - ν) * r ^ (1 - ν)) r := by
      refine ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul (-(ω t))).congr_deriv ?_
      rw [show 2 - ν - 1 = 1 - ν by ring]; ring
    exact hdL.unique (hdR.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) hstep1))
  have hstep3 : ∀ r ∈ Set.Ioi (0 : ℝ),
      4 * a * r + 3 * b = -(ω t) * (2 - ν) * r ^ (-1 - ν) := fun r hr ↦ by
    have h := hstep2 r hr
    have hrp : r ^ (-1 - ν) = r ^ (1 - ν) / r ^ 2 := by
      rw [show -1 - ν = 1 - ν - 2 by ring, Real.rpow_sub hr, Real.rpow_two]
    rw [hrp]; field_simp [hr.ne']; linarith
  have hstep4 : ∀ r ∈ Set.Ioi (0 : ℝ),
      4 * a = -(ω t) * (2 - ν) * (-1 - ν) * r ^ (-2 - ν) := fun r hr ↦ by
    have hdL : HasDerivAt (fun ρ : ℝ ↦ 4 * a * ρ + 3 * b) (4 * a) r :=
      (((hasDerivAt_id' r).const_mul (4 * a)).add_const (3 * b)).congr_deriv (by ring)
    have hdR : HasDerivAt (fun ρ : ℝ ↦ -(ω t) * (2 - ν) * ρ ^ (-1 - ν))
        (-(ω t) * (2 - ν) * (-1 - ν) * r ^ (-2 - ν)) r := by
      refine ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul
        (-(ω t) * (2 - ν))).congr_deriv ?_
      rw [show -1 - ν - 1 = -2 - ν by ring]; ring
    exact hdL.unique (hdR.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) hstep3))
  have hdL : HasDerivAt (fun _ : ℝ ↦ 4 * a) 0 1 := hasDerivAt_const 1 (4 * a)
  have hdR : HasDerivAt (fun ρ : ℝ ↦ -(ω t) * (2 - ν) * (-1 - ν) * ρ ^ (-2 - ν))
      (-(ω t) * (2 - ν) * (-1 - ν) * (-2 - ν)) 1 := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).const_mul
      (-(ω t) * (2 - ν) * (-1 - ν))).congr_deriv ?_
    rw [Real.one_rpow]; ring
  have hzero := hdL.unique (hdR.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds zero_lt_one) hstep4))
  have hne : -(ω t) * (2 - ν) * (-1 - ν) * (-2 - ν) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hω) (by intro h; apply hν3; linarith))
      (by intro h; apply hν2; linarith)) (by intro h; apply hν1; linarith)
  exact hne hzero.symm

/-- Case b Leach Case III potential:
$V(t, r) = -\frac{\ddot{\phi}(t)}{2\phi(t)} r^2 + \phi(t)^{-2} \bar{F}(r / \phi(t))$. -/
def genKeplerCaseIIIPotential (phi Fbar : ℝ → ℝ) (t r : ℝ) : ℝ := leachCaseIIIPotential phi Fbar t r
theorem genKeplerCaseIIIPotential_def (phi Fbar : ℝ → ℝ) (t r : ℝ) :
    genKeplerCaseIIIPotential phi Fbar t r = leachCaseIIIPotential phi Fbar t r := rfl

/-- Leach Case III QFI in polar coordinates. -/
def genKeplerCaseIIIQfi (phi Fbar : ℝ → ℝ) (t r v dθ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (phi t * v - r * deriv phi t) ^ 2 +
    (1 / 2 : ℝ) * phi t ^ 2 * r ^ 2 * dθ ^ 2 + Fbar (r / phi t)
theorem genKeplerCaseIIIQfi_def (phi Fbar : ℝ → ℝ) (t r v dθ : ℝ) :
    genKeplerCaseIIIQfi phi Fbar t r v dθ = (1 / 2 : ℝ) * (phi t * v - r * deriv phi t) ^ 2 +
      (1 / 2 : ℝ) * phi t ^ 2 * r ^ 2 * dθ ^ 2 + Fbar (r / phi t) := rfl

/-- Identification of `genKeplerCaseIIIPotential` and `genKeplerCaseIIIQfi`
with `qfiCentralPotential` and `qfiFirstIntegral` under $L_3 = r^2 \dot{\theta}$. -/
theorem genKeplerCaseIII_eq_qfi {phi Fbar : ℝ → ℝ} {L3 t r v dθ : ℝ}
    (hphi_pos : 0 < phi t) (hphi1 : DifferentiableAt ℝ phi t)
    (hphi2 : DifferentiableAt ℝ (deriv phi) t)
    (hphi_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ phi τ) (hr : r ≠ 0) (hL3 : r ^ 2 * dθ = L3) :
    let g1 : ℝ → ℝ := fun τ ↦ phi τ ^ 2 / 2
    let F : ℝ → ℝ := fun u ↦ Fbar (u / Real.sqrt 2) + L3 ^ 2 / u ^ 2
    qfiCentralPotential g1 (fun _ ↦ 0) (fun _ ↦ 0) F L3 t r =
        genKeplerCaseIIIPotential phi Fbar t r ∧
      qfiFirstIntegral g1 (fun _ ↦ 0) (fun _ ↦ 0) F t r v =
        genKeplerCaseIIIQfi phi Fbar t r v dθ := by
  intro g1 F
  obtain ⟨hpot, hqfi⟩ := qfiCentralPotential_eq_leachCaseIII (Fbar := Fbar) (L3 := L3) (v := v)
    hphi_pos hphi1 hphi2 hphi_ev hr
  exact ⟨by rw [genKeplerCaseIIIPotential_def]; exact hpot,
    by rw [hqfi, genKeplerCaseIIIQfi_def, ← hL3]; field_simp [hr]⟩

/-- Conservation of `genKeplerCaseIIIQfi` along any `IsPolarCentralSol` of
`genKeplerCaseIIIPotential phi Fbar` on an open preconnected set `s`. -/
theorem genKeplerCaseIIIQfi_const_along_polarCentralSol {phi Fbar r θ : ℝ → ℝ} {L3 : ℝ}
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsPolarCentralSol (genKeplerCaseIIIPotential phi Fbar) L3 r θ s)
    (hphi_pos : ∀ t ∈ s, 0 < phi t) (hphi1 : ∀ t ∈ s, DifferentiableAt ℝ phi t)
    (hphi2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv phi) t)
    (hFbar : ∀ t ∈ s, DifferentiableAt ℝ Fbar (r t / phi t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    genKeplerCaseIIIQfi phi Fbar t₀ (r t₀) (deriv r t₀) (deriv θ t₀) =
      genKeplerCaseIIIQfi phi Fbar t₁ (r t₁) (deriv r t₁) (deriv θ t₁) := by
  let g1 : ℝ → ℝ := fun τ ↦ phi τ ^ 2 / 2
  let F : ℝ → ℝ := fun u ↦ Fbar (u / Real.sqrt 2) + L3 ^ 2 / u ^ 2
  have hphi_ev : ∀ t ∈ s, ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ phi τ :=
    fun t ht ↦ Filter.eventually_of_mem (hs_open.mem_nhds ht) hphi1
  have hsol_qfi : IsPolarCentralSol (qfiCentralPotential g1 (fun _ ↦ 0) (fun _ ↦ 0) F L3)
      L3 r θ s :=
    isPolarCentralSol_congr (fun t ht ρ hρ ↦ ((genKeplerCaseIII_eq_qfi (Fbar := Fbar) (L3 := L3)
      (v := 0) (dθ := L3 / ρ ^ 2) (hphi_pos t ht) (hphi1 t ht) (hphi2 t ht) (hphi_ev t ht) hρ.ne'
      (mul_div_cancel₀ L3 (pow_ne_zero 2 hρ.ne'))).1).symm) hsol
  have hg1_pos : ∀ t ∈ s, 0 < g1 t := fun t ht ↦ div_pos (pow_pos (hphi_pos t ht) 2) two_pos
  have hg1_d : ∀ t ∈ s, DifferentiableAt ℝ g1 t :=
    fun t ht ↦ ((hphi1 t ht).fun_pow 2).div_const 2
  have hg1'_d : ∀ t ∈ s, DifferentiableAt ℝ (deriv g1) t := fun t ht ↦ by
    have hev : deriv g1 =ᶠ[𝓝 t] fun τ ↦ phi τ * deriv phi τ :=
      (hphi_ev t ht).mono fun τ hτ ↦
        ((((hτ.hasDerivAt.fun_pow 2).div_const 2).congr_deriv (by ring)).deriv)
    exact ((hphi1 t ht).fun_mul (hphi2 t ht)).congr_of_eventuallyEq hev
  have hF_d : ∀ t ∈ s, DifferentiableAt ℝ F (qfiSimilarityVar g1 (fun _ ↦ 0) t (r t)) :=
    fun t ht ↦ by
      have hr_pos := ((isPolarCentralSol_iff.mp hsol) t ht).1
      have hp := hphi_pos t ht
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsqrt : Real.sqrt (g1 t) = phi t / Real.sqrt 2 := by
        dsimp only [g1]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.le]
      have hu : qfiSimilarityVar g1 (fun _ ↦ 0) t (r t) = Real.sqrt 2 * r t / phi t := by
        rw [qfiSimilarityVar_def, hsqrt]; field_simp [hp.ne', hs2]; ring
      have hu_div : qfiSimilarityVar g1 (fun _ ↦ 0) t (r t) / Real.sqrt 2 = r t / phi t := by
        rw [hu]; field_simp [hp.ne', hs2]
      have hu_ne : qfiSimilarityVar g1 (fun _ ↦ 0) t (r t) ≠ 0 := by
        rw [hu]; exact div_ne_zero (mul_ne_zero hs2 hr_pos.ne') hp.ne'
      let u := qfiSimilarityVar g1 (fun _ ↦ 0) t (r t)
      have hd_Fbar : DifferentiableAt ℝ Fbar (u / Real.sqrt 2) := by rw [hu_div]; exact hFbar t ht
      have hd1 : DifferentiableAt ℝ (fun w ↦ Fbar (w / Real.sqrt 2)) u :=
        (hd_Fbar.hasDerivAt.comp u ((hasDerivAt_id' u).div_const (Real.sqrt 2))).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun w ↦ L3 ^ 2 / w ^ 2) u :=
        (differentiableAt_const _).fun_div ((differentiableAt_id (𝕜 := ℝ)).fun_pow 2)
          (pow_ne_zero 2 hu_ne)
      exact hd1.fun_add hd2
  have hconst := qfiFirstIntegral_const_along_polarCentralSol hs_open hs_conn hsol_qfi hg1_pos
    hg1_d hg1'_d (fun _ _ ↦ differentiableAt_const _)
    (fun t _ ↦ by simpa using hasDerivAt_const t (0 : ℝ)) hF_d ht₀ ht₁
  have h0 := ((genKeplerCaseIII_eq_qfi (Fbar := Fbar) (v := deriv r t₀)
    (hphi_pos t₀ ht₀) (hphi1 t₀ ht₀) (hphi2 t₀ ht₀) (hphi_ev t₀ ht₀)
    ((isPolarCentralSol_iff.mp hsol) t₀ ht₀).1.ne'
    ((isPolarCentralSol_iff.mp hsol) t₀ ht₀).2.2.2.2).2)
  have h1 := ((genKeplerCaseIII_eq_qfi (Fbar := Fbar) (v := deriv r t₁)
    (hphi_pos t₁ ht₁) (hphi1 t₁ ht₁) (hphi2 t₁ ht₁) (hphi_ev t₁ ht₁)
    ((isPolarCentralSol_iff.mp hsol) t₁ ht₁).1.ne'
    ((isPolarCentralSol_iff.mp hsol) t₁ ht₁).2.2.2.2).2)
  exact h0.symm.trans (hconst.trans h1)

/-- Quadratic time polynomial $b_0 + b_1 t + b_2 t^2$ for the generalized Kepler and
Mestschersky families. -/
def quadPoly (b0 b1 b2 t : ℝ) : ℝ := b0 + b1 * t + b2 * t ^ 2
theorem quadPoly_def (b0 b1 b2 t : ℝ) : quadPoly b0 b1 b2 t = b0 + b1 * t + b2 * t ^ 2 := rfl

private lemma hasDerivAt_quadPoly (b0 b1 b2 t : ℝ) :
    HasDerivAt (quadPoly b0 b1 b2) (b1 + 2 * b2 * t) t := by
  refine (((hasDerivAt_id' t).const_mul b1).const_add b0 |>.fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul b2)).congr_deriv (by ring)

private lemma eventually_quadPoly_pos {b0 b1 b2 t : ℝ} (hQ : 0 < quadPoly b0 b1 b2 t) :
    ∀ᶠ τ in 𝓝 t, 0 < quadPoly b0 b1 b2 τ :=
  (isOpen_Ioi.preimage (continuous_iff_continuousAt.mpr
    fun τ ↦ (hasDerivAt_quadPoly b0 b1 b2 τ).continuousAt)).mem_nhds hQ

private lemma hasDerivAt_sqrt_quadPoly {b0 b1 b2 t : ℝ} (hQ : 0 < quadPoly b0 b1 b2 t) :
    HasDerivAt (fun τ ↦ Real.sqrt (quadPoly b0 b1 b2 τ))
      ((b1 + 2 * b2 * t) / (2 * Real.sqrt (quadPoly b0 b1 b2 t))) t :=
  ((hasDerivAt_quadPoly b0 b1 b2 t).sqrt hQ.ne').congr_deriv (by ring)

private lemma deriv2_sqrt_quadPoly {b0 b1 b2 t : ℝ} (hQ : 0 < quadPoly b0 b1 b2 t) :
    deriv^[2] (fun τ ↦ Real.sqrt (quadPoly b0 b1 b2 τ)) t =
      (b0 * b2 - b1 ^ 2 / 4) / (Real.sqrt (quadPoly b0 b1 b2 t)) ^ 3 := by
  have hne : Real.sqrt (quadPoly b0 b1 b2 t) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hsq : Real.sqrt (quadPoly b0 b1 b2 t) ^ 2 = quadPoly b0 b1 b2 t := Real.sq_sqrt hQ.le
  have hev : deriv (fun τ ↦ Real.sqrt (quadPoly b0 b1 b2 τ)) =ᶠ[𝓝 t]
      fun τ ↦ (b1 + 2 * b2 * τ) / (2 * Real.sqrt (quadPoly b0 b1 b2 τ)) :=
    (eventually_quadPoly_pos hQ).mono fun τ hτ ↦ (hasDerivAt_sqrt_quadPoly hτ).deriv
  change deriv (deriv (fun τ ↦ Real.sqrt (quadPoly b0 b1 b2 τ))) t = _
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun τ : ℝ ↦ b1 + 2 * b2 * τ) (2 * b2) t :=
    (((hasDerivAt_id' t).const_mul (2 * b2)).const_add b1).congr_deriv (by ring)
  have hden := (hasDerivAt_sqrt_quadPoly hQ).const_mul 2
  refine ((hnum.fun_div hden (mul_ne_zero two_ne_zero hne)).congr_deriv ?_).deriv
  field_simp [hne]; rw [hsq, quadPoly_def]; ring

/-- Time-dependent generalized Kepler coupling:
$\omega_\nu(t) = k (b_0 + b_1 t + b_2 t^2)^{(\nu - 2) / 2}$. -/
def genKeplerFreq (k ν b0 b1 b2 t : ℝ) : ℝ := k * (quadPoly b0 b1 b2 t) ^ ((ν - 2) / 2)
theorem genKeplerFreq_def (k ν b0 b1 b2 t : ℝ) :
    genKeplerFreq k ν b0 b1 b2 t = k * (quadPoly b0 b1 b2 t) ^ ((ν - 2) / 2) := rfl

/-- Quadratic first integral $J_\nu$ of the integrable generalized Kepler potential. -/
def genKeplerQfi (k ν b0 b1 b2 t r v dθ : ℝ) : ℝ :=
  quadPoly b0 b1 b2 t *
      ((1 / 2 : ℝ) * (v ^ 2 + r ^ 2 * dθ ^ 2) - genKeplerFreq k ν b0 b1 b2 t / r ^ ν) -
    ((b1 + 2 * b2 * t) / 2) * r * v + b2 * r ^ 2 / 2
theorem genKeplerQfi_def (k ν b0 b1 b2 t r v dθ : ℝ) :
    genKeplerQfi k ν b0 b1 b2 t r v dθ =
      quadPoly b0 b1 b2 t *
          ((1 / 2 : ℝ) * (v ^ 2 + r ^ 2 * dθ ^ 2) - genKeplerFreq k ν b0 b1 b2 t / r ^ ν) -
        ((b1 + 2 * b2 * t) / 2) * r * v + b2 * r ^ 2 / 2 := rfl

/-- Reduction of Leach Case III to the integrable generalized Kepler potential and QFI: for
$\phi(t) = \sqrt{b_0 + b_1 t + b_2 t^2}$,
$k_1 = \frac{1}{2} b_0 b_2 - \frac{1}{8} b_1^2$, and $\bar{F}(u) = k_1 u^2 - k u^{-\nu}$,
`leachCaseIIIPotential` equals `genKeplerPotential` and `genKeplerCaseIIIQfi` equals
`genKeplerQfi`. -/
theorem genKepler_eq_leachCaseIII {k ν b0 b1 b2 t r : ℝ} (v dθ : ℝ)
    (hQ : 0 < quadPoly b0 b1 b2 t) (hr : 0 < r) :
    let phi : ℝ → ℝ := fun τ ↦ Real.sqrt (quadPoly b0 b1 b2 τ)
    let k1 : ℝ := b0 * b2 / 2 - b1 ^ 2 / 8
    let Fbar : ℝ → ℝ := fun u ↦ k1 * u ^ 2 - k / u ^ ν
    leachCaseIIIPotential phi Fbar t r =
        genKeplerPotential (genKeplerFreq k ν b0 b1 b2) ν t r ∧
      genKeplerCaseIIIQfi phi Fbar t r v dθ = genKeplerQfi k ν b0 b1 b2 t r v dθ := by
  intro phi k1 Fbar
  have hphi_pos : 0 < phi t := Real.sqrt_pos.mpr hQ
  have hphi_sq : phi t ^ 2 = quadPoly b0 b1 b2 t := Real.sq_sqrt hQ.le
  have hrν_ne : r ^ ν ≠ 0 := (Real.rpow_pos_of_pos hr ν).ne'
  have hphi_ν : phi t ^ ν = (quadPoly b0 b1 b2 t) ^ (ν / 2) := by
    dsimp only [phi]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ.le, show (1 / 2 : ℝ) * ν = ν / 2 by ring]
  have hdiv_ν : (r / phi t) ^ ν = r ^ ν / phi t ^ ν := Real.div_rpow hr.le hphi_pos.le ν
  have hQ_pow : (quadPoly b0 b1 b2 t) ^ (ν / 2) =
      quadPoly b0 b1 b2 t * (quadPoly b0 b1 b2 t) ^ ((ν - 2) / 2) := by
    calc (quadPoly b0 b1 b2 t) ^ (ν / 2)
        = (quadPoly b0 b1 b2 t) ^ (1 + (ν - 2) / 2) := by rw [show ν / 2 = 1 + (ν - 2) / 2 by ring]
      _ = quadPoly b0 b1 b2 t * (quadPoly b0 b1 b2 t) ^ ((ν - 2) / 2) := by
          rw [Real.rpow_add hQ, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [leachCaseIIIPotential_def, genKeplerPotential_def, genKeplerFreq_def, zpow_neg, zpow_two]
    have hd2 : deriv^[2] phi t = 2 * k1 / phi t ^ 3 := by
      dsimp only [phi, k1]; rw [deriv2_sqrt_quadPoly hQ]; ring
    dsimp only [Fbar]; rw [hd2, hdiv_ν, hphi_ν, hQ_pow]
    field_simp [hphi_pos.ne', hrν_ne]
    rw [show phi t ^ 4 = (phi t ^ 2) ^ 2 by ring, hphi_sq]; ring
  · rw [genKeplerCaseIIIQfi_def, genKeplerQfi_def, genKeplerFreq_def,
      (hasDerivAt_sqrt_quadPoly hQ).deriv]
    dsimp only [Fbar]; rw [hdiv_ν, hphi_ν, hQ_pow]
    change (1 / 2 : ℝ) * (phi t * v - r * ((b1 + 2 * b2 * t) / (2 * phi t))) ^ 2 +
        (1 / 2 : ℝ) * phi t ^ 2 * r ^ 2 * dθ ^ 2 +
        (k1 * (r / phi t) ^ 2 -
          k / (r ^ ν / (quadPoly b0 b1 b2 t * (quadPoly b0 b1 b2 t) ^ ((ν - 2) / 2)))) = _
    dsimp only [k1]; field_simp [hphi_pos.ne', hrν_ne]
    rw [show phi t ^ 4 = (phi t ^ 2) ^ 2 by ring, hphi_sq, quadPoly_def]; ring

/-- Conservation of `genKeplerQfi` along any polar central solution of the integrable
generalized Kepler potential on an open preconnected set `s` where
$b_0 + b_1 t + b_2 t^2 > 0$. -/
theorem genKeplerQfi_const_along_polarCentralSol {k ν b0 b1 b2 L3 : ℝ} {r θ : ℝ → ℝ}
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hQ : ∀ t ∈ s, 0 < quadPoly b0 b1 b2 t)
    (hsol : IsPolarCentralSol (genKeplerPotential (genKeplerFreq k ν b0 b1 b2) ν) L3 r θ s)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    genKeplerQfi k ν b0 b1 b2 t₀ (r t₀) (deriv r t₀) (deriv θ t₀) =
      genKeplerQfi k ν b0 b1 b2 t₁ (r t₁) (deriv r t₁) (deriv θ t₁) := by
  let phi : ℝ → ℝ := fun τ ↦ Real.sqrt (quadPoly b0 b1 b2 τ)
  let k1 : ℝ := b0 * b2 / 2 - b1 ^ 2 / 8
  let Fbar : ℝ → ℝ := fun u ↦ k1 * u ^ 2 - k / u ^ ν
  have hsol_III : IsPolarCentralSol (genKeplerCaseIIIPotential phi Fbar) L3 r θ s :=
    isPolarCentralSol_congr (fun t ht ρ hρ ↦ by
      rw [genKeplerCaseIIIPotential_def]
      exact ((genKepler_eq_leachCaseIII (k := k) (ν := ν) 0 0 (hQ t ht) hρ).1).symm) hsol
  have hphi_pos : ∀ t ∈ s, 0 < phi t := fun t ht ↦ Real.sqrt_pos.mpr (hQ t ht)
  have hphi1 : ∀ t ∈ s, DifferentiableAt ℝ phi t :=
    fun t ht ↦ (hasDerivAt_sqrt_quadPoly (hQ t ht)).differentiableAt
  have hphi2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv phi) t := fun t ht ↦ by
    have hev : deriv phi =ᶠ[𝓝 t] fun τ ↦ (b1 + 2 * b2 * τ) / (2 * phi τ) :=
      (eventually_quadPoly_pos (hQ t ht)).mono fun τ hτ ↦ (hasDerivAt_sqrt_quadPoly hτ).deriv
    have hden_ne : 2 * phi t ≠ 0 := mul_ne_zero two_ne_zero (hphi_pos t ht).ne'
    exact ((((differentiableAt_id (𝕜 := ℝ)).const_mul (2 * b2)).const_add b1).fun_div
      ((hphi1 t ht).const_mul 2) hden_ne).congr_of_eventuallyEq hev
  have hFbar : ∀ t ∈ s, DifferentiableAt ℝ Fbar (r t / phi t) := fun t ht ↦ by
    have hu_pos : 0 < r t / phi t :=
      div_pos ((isPolarCentralSol_iff.mp hsol) t ht).1 (hphi_pos t ht)
    exact (((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul k1).fun_sub
      ((differentiableAt_const k).fun_div
        ((Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).differentiableAt)
        (Real.rpow_pos_of_pos hu_pos ν).ne')
  have hconst := genKeplerCaseIIIQfi_const_along_polarCentralSol hs_open hs_conn hsol_III
    hphi_pos hphi1 hphi2 hFbar ht₀ ht₁
  have h0 := (genKepler_eq_leachCaseIII (k := k) (ν := ν) (deriv r t₀) (deriv θ t₀) (hQ t₀ ht₀)
    ((isPolarCentralSol_iff.mp hsol) t₀ ht₀).1).2
  have h1 := (genKepler_eq_leachCaseIII (k := k) (ν := ν) (deriv r t₁) (deriv θ t₁) (hQ t₁ ht₁)
    ((isPolarCentralSol_iff.mp hsol) t₁ ht₁).1).2
  exact h0.symm.trans (hconst.trans h1)

/-- Standard Kepler degeneration: for $\nu = 1$, $b_0 = a_0^2$,
$b_1 = 2 a_0 a_1$, $b_2 = a_1^2$, and $a_0 + a_1 t > 0$, we have $b_1^2 - 4 b_0 b_2 = 0$,
$k_1 = 0$, and $\omega_1(t) = k / (a_0 + a_1 t)$. -/
theorem genKepler_standard_degeneration (k : ℝ) {a0 a1 t : ℝ} (ha : 0 < a0 + a1 * t) :
    (2 * a0 * a1) ^ 2 - 4 * a0 ^ 2 * a1 ^ 2 = 0 ∧
      a0 ^ 2 * a1 ^ 2 / 2 - (2 * a0 * a1) ^ 2 / 8 = 0 ∧
      quadPoly (a0 ^ 2) (2 * a0 * a1) (a1 ^ 2) t = (a0 + a1 * t) ^ 2 ∧
      genKeplerFreq k 1 (a0 ^ 2) (2 * a0 * a1) (a1 ^ 2) t = k / (a0 + a1 * t) := by
  have hqp : quadPoly (a0 ^ 2) (2 * a0 * a1) (a1 ^ 2) t = (a0 + a1 * t) ^ 2 := by
    rw [quadPoly_def]; ring
  refine ⟨by ring, by ring, hqp, ?_⟩
  rw [genKeplerFreq_def, hqp, ← Real.rpow_two (a0 + a1 * t), ← Real.rpow_mul ha.le,
    show (2 : ℝ) * ((1 - 2) / 2) = -1 by ring, Real.rpow_neg_one, div_eq_mul_inv]

/-- Converse discriminant factorization: if $b_1^2 - 4 b_0 b_2 = 0$ and
$b_0 + b_1 \tau + b_2 \tau^2 > 0$ on a preconnected set `s`, then `quadPoly b0 b1 b2` factors as a
positive linear square $(a_0 + a_1 \tau)^2$ on `s` and $\omega_1(\tau) = k / (a_0 + a_1 \tau)$. -/
theorem genKepler_standard_degeneration_of_discriminant_zero (k : ℝ) {b0 b1 b2 : ℝ} {s : Set ℝ}
    (hs_conn : IsPreconnected s) (hdisc : b1 ^ 2 - 4 * b0 * b2 = 0)
    (hQ : ∀ τ ∈ s, 0 < quadPoly b0 b1 b2 τ) :
    ∃ a0 a1 : ℝ, ∀ τ ∈ s, 0 < a0 + a1 * τ ∧
      quadPoly b0 b1 b2 τ = (a0 + a1 * τ) ^ 2 ∧
      genKeplerFreq k 1 b0 b1 b2 τ = k / (a0 + a1 * τ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨1, 0, fun _ h ↦ False.elim h⟩
  have hex : ∃ c0 c1 : ℝ, b0 = c0 ^ 2 ∧ b1 = 2 * c0 * c1 ∧ b2 = c1 ^ 2 := by
    by_cases hb2 : b2 = 0
    · have hb1 : b1 = 0 := sq_eq_zero_iff.mp (by linarith [mul_zero (4 * b0), hb2 ▸ hdisc])
      have hb0 : 0 < b0 := by simpa [quadPoly_def, hb1, hb2] using hQ t₀ ht₀
      exact ⟨Real.sqrt b0, 0, (Real.sq_sqrt hb0.le).symm, by simp [hb1], by simp [hb2]⟩
    · have hb2_pos : 0 < b2 := by
        have h4 : 4 * b2 * quadPoly b0 b1 b2 t₀ = (b1 + 2 * b2 * t₀) ^ 2 := by
          rw [quadPoly_def]; linear_combination -hdisc
        have hnn : 0 ≤ 4 * b2 * quadPoly b0 b1 b2 t₀ := by rw [h4]; exact sq_nonneg _
        rcases lt_or_gt_of_ne hb2 with hneg | hpos
        · exfalso; linarith [mul_neg_of_neg_of_pos (by linarith : 4 * b2 < 0) (hQ t₀ ht₀)]
        · exact hpos
      let c1 := Real.sqrt b2
      have hc1_ne : c1 ≠ 0 := (Real.sqrt_pos.mpr hb2_pos).ne'
      have hc1_sq : c1 ^ 2 = b2 := Real.sq_sqrt hb2_pos.le
      refine ⟨b1 / (2 * c1), c1, ?_, by field_simp [hc1_ne], hc1_sq.symm⟩
      field_simp [hc1_ne]; rw [hc1_sq]; linear_combination -hdisc
  obtain ⟨c0, c1, rfl, rfl, rfl⟩ := hex
  have hsq : ∀ τ : ℝ, quadPoly (c0 ^ 2) (2 * c0 * c1) (c1 ^ 2) τ = (c0 + c1 * τ) ^ 2 :=
    fun τ ↦ by rw [quadPoly_def]; ring
  have hne : ∀ τ ∈ s, c0 + c1 * τ ≠ 0 := fun τ hτ h0 ↦ by
    have hpos := hQ τ hτ; rw [hsq τ, h0, zero_pow two_ne_zero] at hpos; exact lt_irrefl 0 hpos
  have hcont : ContinuousOn (fun τ : ℝ ↦ c0 + c1 * τ) s :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hsame : ∀ τ ∈ s, (0 < c0 + c1 * t₀ → 0 < c0 + c1 * τ) ∧
      (c0 + c1 * t₀ < 0 → c0 + c1 * τ < 0) := fun τ hτ ↦ by
    refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
    · by_contra hle; push Not at hle
      have hlt : c0 + c1 * τ < 0 := lt_of_le_of_ne hle (hne τ hτ)
      obtain ⟨σ, hσ, h0⟩ := (hs_conn.image _ hcont).Icc_subset ⟨τ, hτ, rfl⟩ ⟨t₀, ht₀, rfl⟩
        ⟨hlt.le, hp.le⟩
      exact hne σ hσ h0
    · by_contra hge; push Not at hge
      have hgt : 0 < c0 + c1 * τ := lt_of_le_of_ne hge (hne τ hτ).symm
      obtain ⟨σ, hσ, h0⟩ := (hs_conn.image _ hcont).Icc_subset ⟨t₀, ht₀, rfl⟩ ⟨τ, hτ, rfl⟩
        ⟨hn.le, hgt.le⟩
      exact hne σ hσ h0
  rcases lt_or_gt_of_ne (hne t₀ ht₀) with hn | hp
  · refine ⟨-c0, -c1, fun τ hτ ↦ ?_⟩
    have hpos : 0 < -c0 + -c1 * τ := by linarith [(hsame τ hτ).2 hn]
    have hd := genKepler_standard_degeneration k hpos
    have heq_coeff : (-c0) ^ 2 = c0 ^ 2 ∧ 2 * (-c0) * (-c1) = 2 * c0 * c1 ∧
        (-c1) ^ 2 = c1 ^ 2 := ⟨by ring, by ring, by ring⟩
    rw [heq_coeff.1, heq_coeff.2.1, heq_coeff.2.2] at hd
    exact ⟨hpos, hd.2.2.1, hd.2.2.2⟩
  · refine ⟨c0, c1, fun τ hτ ↦ ?_⟩
    have hpos : 0 < c0 + c1 * τ := (hsame τ hτ).1 hp
    have hd := genKepler_standard_degeneration k hpos
    exact ⟨hpos, hd.2.2.1, hd.2.2.2⟩

end GeneralizedKepler

/-! ### 2. Integrable Variable-Mass Two-Body Problem (`sec.app5`, `eq.bin1`–`eq.bin4`) -/

section VariableMassTwoBody

/-- Canonical three-dimensional real Euclidean vector space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private lemma hasDerivAt_vec3_iff {f : ℝ → Vec3} {v : Vec3} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i : Fin 3, HasDerivAt (fun τ ↦ f τ i) (v i) t := by
  constructor
  · intro hd i
    exact (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
  · intro hi
    have hpi : HasDerivAt (fun τ i ↦ f τ i) (fun i ↦ v i) t := by rw [hasDerivAt_pi]; exact hi
    have hcomp := ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] Vec3).hasFDerivAt
      |>.comp_hasDerivAt t hpi
    exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl

private lemma hasDerivAt_planar_vec3 {r θ : ℝ → ℝ} {t vr vθ : ℝ}
    (hr : HasDerivAt r vr t) (hθ : HasDerivAt θ vθ t) :
    HasDerivAt (fun τ ↦ !₂[r τ * Real.cos (θ τ), r τ * Real.sin (θ τ), (0 : ℝ)])
      !₂[vr * Real.cos (θ t) - r t * Real.sin (θ t) * vθ,
        vr * Real.sin (θ t) + r t * Real.cos (θ t) * vθ, 0] t := by
  have hpi := hasDerivAt_polarToCartesian hr hθ
  rw [hasDerivAt_pi] at hpi
  rw [hasDerivAt_vec3_iff]
  intro i; fin_cases i
  · exact hpi 0
  · exact hpi 1
  · exact hasDerivAt_const t 0

private lemma hasDerivAt2_planar_vec3 {r θ : ℝ → ℝ} {t ar aθ : ℝ}
    (hr1 : HasDerivAt r (deriv r t) t) (hr2 : HasDerivAt (deriv r) ar t)
    (hθ1 : HasDerivAt θ (deriv θ t) t) (hθ2 : HasDerivAt (deriv θ) aθ t) :
    HasDerivAt
      (fun τ ↦ !₂[deriv r τ * Real.cos (θ τ) - r τ * Real.sin (θ τ) * deriv θ τ,
        deriv r τ * Real.sin (θ τ) + r τ * Real.cos (θ τ) * deriv θ τ, (0 : ℝ)])
      !₂[(ar - r t * deriv θ t ^ 2) * Real.cos (θ t) -
          (r t * aθ + 2 * deriv r t * deriv θ t) * Real.sin (θ t),
        (ar - r t * deriv θ t ^ 2) * Real.sin (θ t) +
          (r t * aθ + 2 * deriv r t * deriv θ t) * Real.cos (θ t), 0] t := by
  have hcos := (Real.hasDerivAt_cos (θ t)).comp t hθ1
  have hsin := (Real.hasDerivAt_sin (θ t)).comp t hθ1
  rw [hasDerivAt_vec3_iff]
  intro i; fin_cases i
  · refine ((hr2.fun_mul hcos).fun_sub ((hr1.fun_mul hsin).fun_mul hθ2)).congr_deriv ?_
    simp only [Function.comp_apply]
    change _ = (ar - r t * deriv θ t ^ 2) * Real.cos (θ t) -
      (r t * aθ + 2 * deriv r t * deriv θ t) * Real.sin (θ t)
    ring
  · refine ((hr2.fun_mul hsin).fun_add ((hr1.fun_mul hcos).fun_mul hθ2)).congr_deriv ?_
    simp only [Function.comp_apply]
    change _ = (ar - r t * deriv θ t ^ 2) * Real.sin (θ t) +
      (r t * aθ + 2 * deriv r t * deriv θ t) * Real.cos (θ t)
    ring
  · exact hasDerivAt_const t 0

/-- Isotropic mass-loss condition $\sum_{i \in S} \dot{m}_i(t) \mathbf{u}_i(t) = 0$. -/
def IsIsotropicMassLoss {ι : Type*} (S : Finset ι) (mdot : ι → ℝ → ℝ) (u : ι → ℝ → Vec3)
    (t : ℝ) : Prop := ∑ i ∈ S, mdot i t • u i t = 0

@[simp, grind =] theorem isIsotropicMassLoss_iff {ι : Type*} {S : Finset ι}
    {mdot : ι → ℝ → ℝ} {u : ι → ℝ → Vec3} {t : ℝ} :
    IsIsotropicMassLoss S mdot u t ↔ ∑ i ∈ S, mdot i t • u i t = 0 := Iff.rfl

/-- Variable-mass point-particle equation of motion $m(t) \ddot{\mathbf{R}} = \mathbf{F}
+ \sum_{i \in S} \dot{m}_i \mathbf{u}_i$. -/
def IsVariableMassSol {ι : Type*} (S : Finset ι) (m : ℝ → ℝ) (R F : ℝ → Vec3)
    (mdot : ι → ℝ → ℝ) (u : ι → ℝ → Vec3) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ R t ∧ DifferentiableAt ℝ (deriv R) t ∧
    m t • deriv^[2] R t = F t + ∑ i ∈ S, mdot i t • u i t

@[simp, grind =] theorem isVariableMassSol_iff {ι : Type*} {S : Finset ι} {m : ℝ → ℝ}
    {R F : ℝ → Vec3} {mdot : ι → ℝ → ℝ} {u : ι → ℝ → Vec3} {s : Set ℝ} :
    IsVariableMassSol S m R F mdot u s ↔ ∀ t ∈ s, DifferentiableAt ℝ R t ∧
      DifferentiableAt ℝ (deriv R) t ∧ m t • deriv^[2] R t = F t + ∑ i ∈ S, mdot i t • u i t :=
  Iff.rfl

/-- Under isotropic mass loss (`IsIsotropicMassLoss`), the variable-mass equation of motion
reduces to $m(t) \ddot{\mathbf{R}} = \mathbf{F}(t)$. -/
theorem variableMassSol_isotropic_iff {ι : Type*} {S : Finset ι} {m : ℝ → ℝ}
    {R F : ℝ → Vec3} {mdot : ι → ℝ → ℝ} {u : ι → ℝ → Vec3} {s : Set ℝ}
    (hiso : ∀ t ∈ s, IsIsotropicMassLoss S mdot u t) :
    IsVariableMassSol S m R F mdot u s ↔ ∀ t ∈ s, DifferentiableAt ℝ R t ∧
      DifferentiableAt ℝ (deriv R) t ∧ m t • deriv^[2] R t = F t := by
  rw [isVariableMassSol_iff]
  exact forall₂_congr fun t ht ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    rw [isIsotropicMassLoss_iff.mp (hiso t ht), add_zero]

/-- Equivalence of the unit-vector form $\frac{c}{\|\mathbf{r}\|^2} \hat{\mathbf{r}}$ and the
inverse-cube form $\frac{c}{\|\mathbf{r}\|^3} \mathbf{r}$ for central inverse-square forces. -/
theorem binary_force_unitVec_eq (c : ℝ) (rvec : Vec3) :
    (c / ‖rvec‖ ^ 2) • (‖rvec‖⁻¹ • rvec) = (c / ‖rvec‖ ^ 3) • rvec := by
  rw [smul_smul]; congr 1; ring

/-- Gravitational variable-mass binary equations of motion under isotropic mass loss. -/
def IsBinaryVariableMassSol (G : ℝ) (m1 m2 : ℝ → ℝ) (r1 r2 : ℝ → Vec3) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < m1 t ∧ 0 < m2 t ∧ r2 t - r1 t ≠ 0 ∧
    DifferentiableAt ℝ r1 t ∧ DifferentiableAt ℝ r2 t ∧
    DifferentiableAt ℝ (deriv r1) t ∧ DifferentiableAt ℝ (deriv r2) t ∧
    m1 t • deriv^[2] r1 t = (G * m1 t * m2 t / ‖r2 t - r1 t‖ ^ 3) • (r2 t - r1 t) ∧
    m2 t • deriv^[2] r2 t = -(G * m1 t * m2 t / ‖r2 t - r1 t‖ ^ 3) • (r2 t - r1 t)

@[simp, grind =] theorem isBinaryVariableMassSol_iff {G : ℝ} {m1 m2 : ℝ → ℝ}
    {r1 r2 : ℝ → Vec3} {s : Set ℝ} :
    IsBinaryVariableMassSol G m1 m2 r1 r2 s ↔ ∀ t ∈ s, 0 < m1 t ∧ 0 < m2 t ∧ r2 t - r1 t ≠ 0 ∧
      DifferentiableAt ℝ r1 t ∧ DifferentiableAt ℝ r2 t ∧
      DifferentiableAt ℝ (deriv r1) t ∧ DifferentiableAt ℝ (deriv r2) t ∧
      m1 t • deriv^[2] r1 t = (G * m1 t * m2 t / ‖r2 t - r1 t‖ ^ 3) • (r2 t - r1 t) ∧
      m2 t • deriv^[2] r2 t = -(G * m1 t * m2 t / ‖r2 t - r1 t‖ ^ 3) • (r2 t - r1 t) := Iff.rfl

/-- Relative equation of motion for the variable-mass binary: for
$\mathbf{r} = \mathbf{r}_2 - \mathbf{r}_1$ and total mass $m = m_1 + m_2$,
$\ddot{\mathbf{r}} = -\frac{G m(t)}{\|\mathbf{r}\|^2} \hat{\mathbf{r}}$. -/
theorem binary_relative_eom {G : ℝ} {m1 m2 : ℝ → ℝ} {r1 r2 : ℝ → Vec3} {s : Set ℝ}
    (hs_open : IsOpen s) (hbin : IsBinaryVariableMassSol G m1 m2 r1 r2 s) :
    ∀ t ∈ s, deriv^[2] (fun τ ↦ r2 τ - r1 τ) t =
      -(G * (m1 t + m2 t) / ‖r2 t - r1 t‖ ^ 2) • (‖r2 t - r1 t‖⁻¹ • (r2 t - r1 t)) := by
  rw [isBinaryVariableMassSol_iff] at hbin; intro t ht
  obtain ⟨hm1, hm2, _, _, _, hdr1, hdr2, heq1, heq2⟩ := hbin t ht
  have hd1_ev : deriv (fun τ ↦ r2 τ - r1 τ) =ᶠ[𝓝 t] fun τ ↦ deriv r2 τ - deriv r1 τ :=
    Filter.eventually_of_mem (hs_open.mem_nhds ht) fun τ hτ ↦
      ((hbin τ hτ).2.2.2.2.1.hasDerivAt.sub (hbin τ hτ).2.2.2.1.hasDerivAt).deriv
  have hd2_eq : deriv^[2] (fun τ ↦ r2 τ - r1 τ) t = deriv^[2] r2 t - deriv^[2] r1 t := by
    change deriv (deriv (fun τ ↦ r2 τ - r1 τ)) t = _
    rw [hd1_ev.deriv_eq]; exact (hdr2.hasDerivAt.sub hdr1.hasDerivAt).deriv
  have ha1 : deriv^[2] r1 t = (G * m2 t / ‖r2 t - r1 t‖ ^ 3) • (r2 t - r1 t) := by
    have h := congr_arg ((m1 t)⁻¹ • ·) heq1
    rw [inv_smul_smul₀ hm1.ne', smul_smul] at h; rw [h]; congr 1; field_simp [hm1.ne']
  have ha2 : deriv^[2] r2 t = (-(G * m1 t / ‖r2 t - r1 t‖ ^ 3)) • (r2 t - r1 t) := by
    have h := congr_arg ((m2 t)⁻¹ • ·) heq2
    rw [inv_smul_smul₀ hm2.ne', smul_smul] at h; rw [h]; congr 1; field_simp [hm2.ne']
  rw [hd2_eq, ha2, ha1, ← sub_smul, smul_smul]; congr 1; ring

/-- Planar polar coordinate parametrization of the relative vector $\mathbf{r}_2 - \mathbf{r}_1$
in the $xy$-plane on `s`. -/
def IsPlanarBinaryPolar (r1 r2 : ℝ → Vec3) (r θ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < r t ∧ DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (deriv r) t ∧
    DifferentiableAt ℝ θ t ∧ DifferentiableAt ℝ (deriv θ) t ∧
    (r2 t - r1 t) 0 = r t * Real.cos (θ t) ∧ (r2 t - r1 t) 1 = r t * Real.sin (θ t) ∧
    (r2 t - r1 t) 2 = 0

@[simp, grind =] theorem isPlanarBinaryPolar_iff {r1 r2 : ℝ → Vec3} {r θ : ℝ → ℝ} {s : Set ℝ} :
    IsPlanarBinaryPolar r1 r2 r θ s ↔ ∀ t ∈ s, 0 < r t ∧ DifferentiableAt ℝ r t ∧
      DifferentiableAt ℝ (deriv r) t ∧ DifferentiableAt ℝ θ t ∧ DifferentiableAt ℝ (deriv θ) t ∧
      (r2 t - r1 t) 0 = r t * Real.cos (θ t) ∧ (r2 t - r1 t) 1 = r t * Real.sin (θ t) ∧
      (r2 t - r1 t) 2 = 0 := Iff.rfl

private lemma norm_planar_vec3 {v : Vec3} {r θ : ℝ} (hr : 0 ≤ r)
    (h0 : v 0 = r * Real.cos θ) (h1 : v 1 = r * Real.sin θ) (h2 : v 2 = 0) :
    ‖v‖ = r := by
  have hsq : ‖v‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h0, h1, h2]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg v]

/-- Planar polar reduction of the relative equation of motion:
any planar relative trajectory $\mathbf{r}(t) = (r \cos \theta, r \sin \theta, 0)$ solving
$\ddot{\mathbf{r}} = -(G m(t) / \|\mathbf{r}\|^2) \hat{\mathbf{r}}$ on an open preconnected set `s`
is a polar central solution of $V(t, \rho) = -G m(t) / \rho$ for some angular momentum $L_3$. -/
theorem binary_planar_to_polarCentralSol {G : ℝ} {m : ℝ → ℝ} {rvec : ℝ → Vec3} {r θ : ℝ → ℝ}
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hr_pos : ∀ t ∈ s, 0 < r t)
    (hr1 : ∀ t ∈ s, DifferentiableAt ℝ r t) (hr2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv r) t)
    (hθ1 : ∀ t ∈ s, DifferentiableAt ℝ θ t) (hθ2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv θ) t)
    (hcoord : ∀ t ∈ s, rvec t 0 = r t * Real.cos (θ t) ∧
      rvec t 1 = r t * Real.sin (θ t) ∧ rvec t 2 = 0)
    (heom : ∀ t ∈ s, deriv^[2] rvec t =
      -(G * m t / ‖rvec t‖ ^ 2) • (‖rvec t‖⁻¹ • rvec t)) :
    ∃ L3 : ℝ, IsPolarCentralSol (fun τ ρ ↦ -(G * m τ) / ρ) L3 r θ s := by
  have hrvec_ev : ∀ t ∈ s, rvec =ᶠ[𝓝 t]
      fun τ ↦ !₂[r τ * Real.cos (θ τ), r τ * Real.sin (θ τ), 0] :=
    fun t ht ↦ Filter.eventually_of_mem (hs_open.mem_nhds ht) fun τ hτ ↦ by
      ext i; fin_cases i
      · exact (hcoord τ hτ).1
      · exact (hcoord τ hτ).2.1
      · exact (hcoord τ hτ).2.2
  have hrvec_d1 : ∀ τ ∈ s, HasDerivAt rvec
      !₂[deriv r τ * Real.cos (θ τ) - r τ * Real.sin (θ τ) * deriv θ τ,
        deriv r τ * Real.sin (θ τ) + r τ * Real.cos (θ τ) * deriv θ τ, 0] τ :=
    fun τ hτ ↦ (hasDerivAt_planar_vec3 (hr1 τ hτ).hasDerivAt
      (hθ1 τ hτ).hasDerivAt).congr_of_eventuallyEq (hrvec_ev τ hτ)
  have hacc : ∀ t ∈ s,
      deriv^[2] rvec t 0 = (deriv^[2] r t - r t * deriv θ t ^ 2) * Real.cos (θ t) -
          (r t * deriv^[2] θ t + 2 * deriv r t * deriv θ t) * Real.sin (θ t) ∧
        deriv^[2] rvec t 1 = (deriv^[2] r t - r t * deriv θ t ^ 2) * Real.sin (θ t) +
          (r t * deriv^[2] θ t + 2 * deriv r t * deriv θ t) * Real.cos (θ t) := fun t ht ↦ by
    have hev : deriv rvec =ᶠ[𝓝 t] fun τ ↦
        !₂[deriv r τ * Real.cos (θ τ) - r τ * Real.sin (θ τ) * deriv θ τ,
          deriv r τ * Real.sin (θ τ) + r τ * Real.cos (θ τ) * deriv θ τ, 0] :=
      Filter.eventually_of_mem (hs_open.mem_nhds ht) fun τ hτ ↦ (hrvec_d1 τ hτ).deriv
    have hd2 := (hasDerivAt2_planar_vec3 (hr1 t ht).hasDerivAt (hr2 t ht).hasDerivAt
      (hθ1 t ht).hasDerivAt (hθ2 t ht).hasDerivAt).congr_of_eventuallyEq hev
    change deriv (deriv rvec) t 0 = _ ∧ deriv (deriv rvec) t 1 = _
    rw [hd2.deriv]; exact ⟨rfl, rfl⟩
  have hrot : ∀ t ∈ s, deriv^[2] r t - r t * deriv θ t ^ 2 = -(G * m t / (r t) ^ 2) ∧
      r t * deriv^[2] θ t + 2 * deriv r t * deriv θ t = 0 := fun t ht ↦ by
    have hnorm : ‖rvec t‖ = r t := norm_planar_vec3 (hr_pos t ht).le
      (hcoord t ht).1 (hcoord t ht).2.1 (hcoord t ht).2.2
    have hr_ne : r t ≠ 0 := (hr_pos t ht).ne'
    have he0 := congr_arg (· 0) (heom t ht)
    have he1 := congr_arg (· 1) (heom t ht)
    simp only [PiLp.smul_apply, smul_eq_mul, hnorm, (hcoord t ht).1,
      (hcoord t ht).2.1, (hacc t ht).1, (hacc t ht).2] at he0 he1
    have he0' : (deriv^[2] r t - r t * deriv θ t ^ 2) * Real.cos (θ t) -
        (r t * deriv^[2] θ t + 2 * deriv r t * deriv θ t) * Real.sin (θ t) =
        -(G * m t / (r t) ^ 2) * Real.cos (θ t) := by
      rw [he0]; field_simp [hr_ne]
    have he1' : (deriv^[2] r t - r t * deriv θ t ^ 2) * Real.sin (θ t) +
        (r t * deriv^[2] θ t + 2 * deriv r t * deriv θ t) * Real.cos (θ t) =
        -(G * m t / (r t) ^ 2) * Real.sin (θ t) := by
      rw [he1]; field_simp [hr_ne]
    have hcs := Real.cos_sq_add_sin_sq (θ t)
    exact ⟨by linear_combination Real.cos (θ t) * he0' + Real.sin (θ t) * he1' -
        (deriv^[2] r t - r t * deriv θ t ^ 2 + G * m t / (r t) ^ 2) * hcs,
      by linear_combination -Real.sin (θ t) * he0' + Real.cos (θ t) * he1' -
        (r t * deriv^[2] θ t + 2 * deriv r t * deriv θ t) * hcs⟩
  obtain ⟨L3, hL3⟩ := exists_angMom_const hs_open hs_conn fun t ht ↦ by
    refine (((hr1 t ht).hasDerivAt.fun_pow 2).fun_mul (hθ2 t ht).hasDerivAt).congr_deriv ?_
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hrot
    linear_combination r t * (hrot t ht).2
  refine ⟨L3, isPolarCentralSol_iff.mpr fun t ht ↦ ⟨hr_pos t ht, (hr1 t ht).hasDerivAt,
    (hθ1 t ht).hasDerivAt, ?_, hL3 t ht⟩⟩
  have hrad : radialDeriv (fun τ ρ ↦ -(G * m τ) / ρ) t (r t) = G * m t / (r t) ^ 2 := by
    rw [radialDeriv_def]
    refine (((hasDerivAt_const (r t) (-(G * m t))).fun_div (hasDerivAt_id' (r t))
      (hr_pos t ht).ne').congr_deriv ?_).deriv
    ring
  refine (hr2 t ht).hasDerivAt.congr_deriv ?_
  have hr1_eq := (hrot t ht).1
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hr1_eq
  rw [hrad]; linarith

/-- Mestschersky third mass law $m_{III}(t) = (b_0 + b_1 t + b_2 t^2)^{-1/2}$. -/
def mestscherskyMassIII (b0 b1 b2 t : ℝ) : ℝ := (Real.sqrt (quadPoly b0 b1 b2 t))⁻¹
theorem mestscherskyMassIII_def (b0 b1 b2 t : ℝ) :
    mestscherskyMassIII b0 b1 b2 t = (Real.sqrt (quadPoly b0 b1 b2 t))⁻¹ := rfl

/-- Mestschersky second mass law $m_{II}(t) = (b_0 + b_1 t)^{-1/2}$. -/
def mestscherskyMassII (b0 b1 t : ℝ) : ℝ := (Real.sqrt (b0 + b1 * t))⁻¹
theorem mestscherskyMassII_def (b0 b1 t : ℝ) :
    mestscherskyMassII b0 b1 t = (Real.sqrt (b0 + b1 * t))⁻¹ := rfl

/-- Mestschersky first mass law $m_I(t) = (a_0 + a_1 t)^{-1}$. -/
def mestscherskyMassI (a0 a1 t : ℝ) : ℝ := (a0 + a1 * t)⁻¹
theorem mestscherskyMassI_def (a0 a1 t : ℝ) : mestscherskyMassI a0 a1 t = (a0 + a1 * t)⁻¹ := rfl

/-- Identification of $G m_{III}(t)$ with the $\nu = 1$ generalized Kepler frequency
$\omega_1(t)$. -/
theorem mestscherskyMassIII_eq_genKepler (G : ℝ) {b0 b1 b2 t : ℝ} (hQ : 0 < quadPoly b0 b1 b2 t) :
    G * mestscherskyMassIII b0 b1 b2 t = genKeplerFreq G 1 b0 b1 b2 t := by
  rw [mestscherskyMassIII_def, genKeplerFreq_def, show (1 - 2) / (2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg hQ.le, Real.sqrt_eq_rpow]

/-- Specialization $b_2 = 0$ yields $m_{II}(t) = m_{III}(b_0, b_1, 0, t)$. -/
theorem mestscherskyMassII_eq_massIII (b0 b1 t : ℝ) :
    mestscherskyMassII b0 b1 t = mestscherskyMassIII b0 b1 0 t := by
  rw [mestscherskyMassII_def, mestscherskyMassIII_def, quadPoly_def, zero_mul, add_zero]

/-- Vanishing discriminant $b_1^2 - 4 b_0 b_2 = 0$ ($b_0 = a_0^2$, $b_1 = 2 a_0 a_1$,
$b_2 = a_1^2$, $a_0 + a_1 t > 0$) yields $m_I(t) = m_{III}(t)$. -/
theorem mestscherskyMassI_eq_massIII {a0 a1 t : ℝ} (ha : 0 < a0 + a1 * t) :
    (2 * a0 * a1) ^ 2 - 4 * a0 ^ 2 * a1 ^ 2 = 0 ∧
      mestscherskyMassI a0 a1 t = mestscherskyMassIII (a0 ^ 2) (2 * a0 * a1) (a1 ^ 2) t := by
  refine ⟨by ring, ?_⟩
  rw [mestscherskyMassI_def, mestscherskyMassIII_def,
    (genKepler_standard_degeneration 1 ha).2.2.1, Real.sqrt_sq ha.le]

/-- Converse discriminant characterization for $m_{III} \to m_I$: if
$b_1^2 - 4 b_0 b_2 = 0$ and $b_0 + b_1 t + b_2 t^2 > 0$ on preconnected `s`, then $m_{III}$ reduces
to $m_I$ on `s`. -/
theorem mestscherskyMassIII_eq_massI_of_discriminant_zero {b0 b1 b2 : ℝ} {s : Set ℝ}
    (hs_conn : IsPreconnected s) (hdisc : b1 ^ 2 - 4 * b0 * b2 = 0)
    (hQ : ∀ t ∈ s, 0 < quadPoly b0 b1 b2 t) :
    ∃ a0 a1 : ℝ, ∀ t ∈ s, 0 < a0 + a1 * t ∧
      mestscherskyMassIII b0 b1 b2 t = mestscherskyMassI a0 a1 t := by
  obtain ⟨a0, a1, h⟩ := genKepler_standard_degeneration_of_discriminant_zero 1 hs_conn hdisc hQ
  refine ⟨a0, a1, fun t ht ↦ ⟨(h t ht).1, ?_⟩⟩
  rw [mestscherskyMassIII_def, mestscherskyMassI_def, (h t ht).2.1, Real.sqrt_sq (h t ht).1.le]

/-- Conservation of QFIs along planar variable-mass binary orbits for all three Mestschersky mass
laws $m_{III}$, $m_{II}$, and $m_I$. -/
theorem mestschersky_qfi_const_along_binary {G : ℝ} {m1 m2 : ℝ → ℝ} {r1 r2 : ℝ → Vec3}
    {r θ : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hbin : IsBinaryVariableMassSol G m1 m2 r1 r2 s)
    (hplan : IsPlanarBinaryPolar r1 r2 r θ s)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    (∀ b0 b1 b2 : ℝ, (∀ t ∈ s, 0 < quadPoly b0 b1 b2 t) →
      (∀ t ∈ s, m1 t + m2 t = mestscherskyMassIII b0 b1 b2 t) →
      genKeplerQfi G 1 b0 b1 b2 t₀ (r t₀) (deriv r t₀) (deriv θ t₀) =
        genKeplerQfi G 1 b0 b1 b2 t₁ (r t₁) (deriv r t₁) (deriv θ t₁)) ∧
    (∀ b0 b1 : ℝ, (∀ t ∈ s, 0 < b0 + b1 * t) →
      (∀ t ∈ s, m1 t + m2 t = mestscherskyMassII b0 b1 t) →
      genKeplerQfi G 1 b0 b1 0 t₀ (r t₀) (deriv r t₀) (deriv θ t₀) =
        genKeplerQfi G 1 b0 b1 0 t₁ (r t₁) (deriv r t₁) (deriv θ t₁)) ∧
    (∀ a0 a1 : ℝ, (∀ t ∈ s, 0 < a0 + a1 * t) →
      (∀ t ∈ s, m1 t + m2 t = mestscherskyMassI a0 a1 t) →
      genKeplerQfi G 1 (a0 ^ 2) (2 * a0 * a1) (a1 ^ 2) t₀ (r t₀) (deriv r t₀) (deriv θ t₀) =
        genKeplerQfi G 1 (a0 ^ 2) (2 * a0 * a1) (a1 ^ 2) t₁ (r t₁) (deriv r t₁) (deriv θ t₁)) := by
  have hp := isPlanarBinaryPolar_iff.mp hplan
  obtain ⟨L3, hpol⟩ := binary_planar_to_polarCentralSol hs_open hs_conn
    (fun t ht ↦ (hp t ht).1) (fun t ht ↦ (hp t ht).2.1) (fun t ht ↦ (hp t ht).2.2.1)
    (fun t ht ↦ (hp t ht).2.2.2.1) (fun t ht ↦ (hp t ht).2.2.2.2.1)
    (fun t ht ↦ (hp t ht).2.2.2.2.2) (binary_relative_eom hs_open hbin)
  have hIII : ∀ b0 b1 b2 : ℝ, (∀ t ∈ s, 0 < quadPoly b0 b1 b2 t) →
      (∀ t ∈ s, m1 t + m2 t = mestscherskyMassIII b0 b1 b2 t) →
      genKeplerQfi G 1 b0 b1 b2 t₀ (r t₀) (deriv r t₀) (deriv θ t₀) =
        genKeplerQfi G 1 b0 b1 b2 t₁ (r t₁) (deriv r t₁) (deriv θ t₁) := by
    intro b0 b1 b2 hQ hm
    have hsol_gk : IsPolarCentralSol (genKeplerPotential (genKeplerFreq G 1 b0 b1 b2) 1)
        L3 r θ s := isPolarCentralSol_congr (fun t ht ρ _ ↦ by
      rw [genKeplerPotential_def, Real.rpow_one, hm t ht,
        mestscherskyMassIII_eq_genKepler G (hQ t ht)]) hpol
    exact genKeplerQfi_const_along_polarCentralSol hs_open hs_conn hQ hsol_gk ht₀ ht₁
  refine ⟨hIII, fun b0 b1 hb hm ↦ hIII b0 b1 0 (fun t ht ↦ ?_) (fun t ht ↦ ?_),
    fun a0 a1 ha hm ↦ hIII (a0 ^ 2) (2 * a0 * a1) (a1 ^ 2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)⟩
  · rw [quadPoly_def, zero_mul, add_zero]; exact hb t ht
  · rw [hm t ht, mestscherskyMassII_eq_massIII]
  · rw [(genKepler_standard_degeneration 1 (ha t ht)).2.2.1]; exact pow_pos (ha t ht) 2
  · rw [hm t ht, (mestscherskyMassI_eq_massIII (ha t ht)).2]

end VariableMassTwoBody

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private lemma hasDerivAt_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.sqrt (1 + τ ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := by
  have hQ : 0 < quadPoly 1 0 1 t := by rw [quadPoly_def]; linarith [sq_nonneg t]
  have heq : (fun τ : ℝ ↦ Real.sqrt (1 + τ ^ 2)) = fun τ ↦ Real.sqrt (quadPoly 1 0 1 τ) := by
    ext τ; rw [quadPoly_def]; ring_nf
  rw [heq]; refine (hasDerivAt_sqrt_quadPoly hQ).congr_deriv ?_
  rw [quadPoly_def]; ring_nf

private lemma hasDerivAt_deriv_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (deriv (fun τ : ℝ ↦ Real.sqrt (1 + τ ^ 2)))
      (1 / (Real.sqrt (1 + t ^ 2)) ^ 3) t := by
  let r : ℝ → ℝ := fun τ ↦ Real.sqrt (1 + τ ^ 2)
  have hr_ne : r t ≠ 0 := (Real.sqrt_pos.mpr (one_add_sq_pos t)).ne'
  have hr_sq : r t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (one_add_sq_pos t).le
  have hev : deriv r = fun τ ↦ τ / r τ := funext fun τ ↦ (hasDerivAt_sqrt_one_add_sq τ).deriv
  rw [hev]
  refine (((hasDerivAt_id' t).fun_div (hasDerivAt_sqrt_one_add_sq t) hr_ne).congr_deriv ?_)
  dsimp only [r] at hr_ne hr_sq ⊢
  field_simp [hr_ne]; linear_combination hr_sq

/-- Non-autonomous generalized Kepler witness: for $\nu = 3 \notin \{-2, -1, 2\}$,
$k = 1$, $b_0 = 1$, $b_1 = 0$, $b_2 = 1$, and $L_3 = 2$, the expanding spiral
$r(t) = \sqrt{1 + t^2}$, $\theta(t) = 2 \arctan t$ solves `IsPolarCentralSol` on `ℝ`, satisfies
`genKeplerQfi = 3 / 2`, and admits no Case a LFI representation. -/
theorem genKepler_witness :
    let r : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
    let θ : ℝ → ℝ := fun t ↦ 2 * Real.arctan t
    let ω : ℝ → ℝ := genKeplerFreq 1 3 1 0 1
    IsPolarCentralSol (genKeplerPotential ω 3) 2 r θ Set.univ ∧
      (∀ t, genKeplerQfi 1 3 1 0 1 t (r t) (deriv r t) (deriv θ t) = 3 / 2) ∧
      (∀ t, ¬ ∃ (g2 g : ℝ → ℝ) (L3 : ℝ), ∀ ρ > 0,
        genKeplerPotential ω 3 t ρ = lfiCentralPotential g2 g L3 t ρ) := by
  intro r θ ω
  have hQ : ∀ t, quadPoly 1 0 1 t = 1 + t ^ 2 := fun t ↦ by rw [quadPoly_def]; ring
  have hω_val : ∀ t, ω t = r t := fun t ↦ by
    dsimp only [ω, r]; rw [genKeplerFreq_def, hQ t, one_mul, show (3 - 2) / (2 : ℝ) = 1 / 2 by ring,
      Real.sqrt_eq_rpow]
  have hθ_d : ∀ t, HasDerivAt θ (2 / (1 + t ^ 2)) t := fun t ↦
    ((Real.hasDerivAt_arctan t).const_mul 2).congr_deriv (by ring)
  have hrad : ∀ t, radialDeriv (genKeplerPotential ω 3) t (r t) = 3 / (r t) ^ 3 := fun t ↦ by
    have hr_pos : 0 < r t := Real.sqrt_pos.mpr (one_add_sq_pos t)
    have hev : genKeplerPotential ω 3 t =ᶠ[𝓝 (r t)] fun ρ ↦ -(r t) * ρ ^ (-3 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr_pos) fun ρ (hρ : 0 < ρ) ↦ by
        dsimp only; rw [genKeplerPotential_def, hω_val t, Real.rpow_neg hρ.le]; ring
    rw [radialDeriv_def, hev.deriv_eq]
    have hd := ((Real.hasDerivAt_rpow_const (p := -3) (Or.inl hr_pos.ne')).const_mul
      (-(r t))).deriv
    rw [hd, show (-3 : ℝ) - 1 = -4 by ring, Real.rpow_neg hr_pos.le,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hr_pos.ne']
  have hpol : IsPolarCentralSol (genKeplerPotential ω 3) 2 r θ Set.univ := by
    rw [isPolarCentralSol_iff]; intro t _
    have hr_pos : 0 < r t := Real.sqrt_pos.mpr (one_add_sq_pos t)
    have hr_sq : r t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (one_add_sq_pos t).le
    have hr2 : HasDerivAt (deriv r) (1 / (r t) ^ 3) t := hasDerivAt_deriv_sqrt_one_add_sq t
    refine ⟨hr_pos, (hasDerivAt_sqrt_one_add_sq t).deriv ▸ hasDerivAt_sqrt_one_add_sq t,
      (hθ_d t).deriv ▸ hθ_d t, ?_, ?_⟩
    · refine hr2.congr_deriv ?_
      rw [(hθ_d t).deriv, hrad t, ← hr_sq]; field_simp [hr_pos.ne']; ring
    · rw [(hθ_d t).deriv, hr_sq]; field_simp [(one_add_sq_pos t).ne']
  refine ⟨hpol, fun t ↦ ?_, fun t ↦ genKepler_not_lfiCentralPotential (by
    rw [hω_val t]; exact (Real.sqrt_pos.mpr (one_add_sq_pos t)).ne') (by norm_num)⟩
  have hconst := genKeplerQfi_const_along_polarCentralSol isOpen_univ isPreconnected_univ
    (fun τ _ ↦ by rw [hQ τ]; exact one_add_sq_pos τ) hpol (Set.mem_univ t) (Set.mem_univ 0)
  rw [hconst, genKeplerQfi_def, (hasDerivAt_sqrt_one_add_sq 0).deriv, (hθ_d 0).deriv, hQ 0]
  have hr0 : r 0 = 1 := by dsimp only [r]; norm_num
  have hω0 : genKeplerFreq 1 3 1 0 1 0 = 1 := by rw [genKeplerFreq_def, hQ 0]; norm_num
  rw [hr0, hω0]; norm_num

/-- Non-autonomous 3D Mestschersky variable-mass binary witness: equal time-varying
masses $m_1(t) = m_2(t) = \frac{1}{2}(1 + t^2)^{-1/2}$ ($m = m_{III}(1, 0, 1)$, $G = 1$,
$L_3 = \sqrt{2}$) on symmetric 3D expanding-spiral trajectories $\mathbf{r}_1 = -\frac{1}{2}
\mathbf{r}$, $\mathbf{r}_2 = \frac{1}{2} \mathbf{r}$ satisfy `IsBinaryVariableMassSol`,
`IsPlanarBinaryPolar`, and preserve `genKeplerQfi = 1 / 2` on `ℝ`, with $m(0) \neq m(1)$. -/
theorem binary_mestschersky_witness :
    let m1 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * mestscherskyMassIII 1 0 1 t
    let r : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
    let θ : ℝ → ℝ := fun t ↦ Real.sqrt 2 * Real.arctan t
    let rvec : ℝ → Vec3 := fun t ↦ !₂[r t * Real.cos (θ t), r t * Real.sin (θ t), 0]
    let r1 : ℝ → Vec3 := fun t ↦ (-(1 / 2 : ℝ)) • rvec t
    let r2 : ℝ → Vec3 := fun t ↦ (1 / 2 : ℝ) • rvec t
    IsBinaryVariableMassSol 1 m1 m1 r1 r2 Set.univ ∧
      IsPlanarBinaryPolar r1 r2 r θ Set.univ ∧
      m1 0 + m1 0 ≠ m1 1 + m1 1 ∧
      (∀ t, genKeplerQfi 1 1 1 0 1 t (r t) (deriv r t) (deriv θ t) = 1 / 2) ∧
      (∀ t > 0, 0 < mestscherskyMassI 1 1 t ∧
        mestscherskyMassI 1 1 t = mestscherskyMassIII 1 2 1 t) := by
  intro m1 r θ rvec r1 r2
  have hQ : ∀ t, quadPoly 1 0 1 t = 1 + t ^ 2 := fun t ↦ by rw [quadPoly_def]; ring
  have hm_eq : ∀ t, m1 t = (2 * r t)⁻¹ := fun t ↦ by
    dsimp only [m1, r]; rw [mestscherskyMassIII_def, hQ t]; ring
  have hθ_d : ∀ t, HasDerivAt θ (Real.sqrt 2 / (1 + t ^ 2)) t := fun t ↦
    ((Real.hasDerivAt_arctan t).const_mul (Real.sqrt 2)).congr_deriv (by ring)
  have hdθ2 : ∀ t, HasDerivAt (deriv θ) (-2 * Real.sqrt 2 * t / (1 + t ^ 2) ^ 2) t := fun t ↦ by
    have hev : deriv θ = fun τ ↦ Real.sqrt 2 / (1 + τ ^ 2) := funext fun τ ↦ (hθ_d τ).deriv
    rw [hev]
    refine ((hasDerivAt_const t (Real.sqrt 2)).fun_div
      (((hasDerivAt_id' t).fun_pow 2).const_add 1) (one_add_sq_pos t).ne').congr_deriv ?_
    field_simp [(one_add_sq_pos t).ne']; ring
  have hrvec_d1 : ∀ t, HasDerivAt rvec
      !₂[deriv r t * Real.cos (θ t) - r t * Real.sin (θ t) * deriv θ t,
        deriv r t * Real.sin (θ t) + r t * Real.cos (θ t) * deriv θ t, 0] t := fun t ↦
    hasDerivAt_planar_vec3 ((hasDerivAt_sqrt_one_add_sq t).deriv ▸ hasDerivAt_sqrt_one_add_sq t)
      ((hθ_d t).deriv ▸ hθ_d t)
  have hrvec_acc : ∀ t, HasDerivAt (deriv rvec) ((-(r t ^ 4)⁻¹) • rvec t) t := fun t ↦ by
    have hr_pos : 0 < r t := Real.sqrt_pos.mpr (one_add_sq_pos t)
    have hr_sq : r t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (one_add_sq_pos t).le
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hr1_t : HasDerivAt r (deriv r t) t :=
      (hasDerivAt_sqrt_one_add_sq t).deriv ▸ hasDerivAt_sqrt_one_add_sq t
    have hr2_t : HasDerivAt (deriv r) (1 / (r t) ^ 3) t := hasDerivAt_deriv_sqrt_one_add_sq t
    have hrad_id : 1 / (r t) ^ 3 - r t * (deriv θ t) ^ 2 = -(r t ^ 3)⁻¹ := by
      rw [(hθ_d t).deriv, ← hr_sq]; field_simp [hr_pos.ne']; rw [hs2_sq]; ring
    have hang_id : r t * (-2 * Real.sqrt 2 * t / (1 + t ^ 2) ^ 2) +
        2 * deriv r t * deriv θ t = 0 := by
      have hdr_val : deriv r t = t / r t := (hasDerivAt_sqrt_one_add_sq t).deriv
      rw [hdr_val, (hθ_d t).deriv, ← hr_sq]; field_simp [hr_pos.ne']; ring
    have hev : deriv rvec = fun τ ↦
        !₂[deriv r τ * Real.cos (θ τ) - r τ * Real.sin (θ τ) * deriv θ τ,
          deriv r τ * Real.sin (θ τ) + r τ * Real.cos (θ τ) * deriv θ τ, 0] :=
      funext fun τ ↦ (hrvec_d1 τ).deriv
    rw [hev]
    refine (hasDerivAt2_planar_vec3 hr1_t hr2_t ((hθ_d t).deriv ▸ hθ_d t)
      (hdθ2 t)).congr_deriv ?_
    ext i; fin_cases i
    · change (1 / r t ^ 3 - r t * deriv θ t ^ 2) * Real.cos (θ t) -
        (r t * (-2 * Real.sqrt 2 * t / (1 + t ^ 2) ^ 2) + 2 * deriv r t * deriv θ t) *
          Real.sin (θ t) = -(r t ^ 4)⁻¹ * (r t * Real.cos (θ t))
      rw [hrad_id, hang_id]; field_simp [hr_pos.ne']; ring
    · change (1 / r t ^ 3 - r t * deriv θ t ^ 2) * Real.sin (θ t) +
        (r t * (-2 * Real.sqrt 2 * t / (1 + t ^ 2) ^ 2) + 2 * deriv r t * deriv θ t) *
          Real.cos (θ t) = -(r t ^ 4)⁻¹ * (r t * Real.sin (θ t))
      rw [hrad_id, hang_id]; field_simp [hr_pos.ne']; ring
    · simp [rvec]
  have hdiff_sub : ∀ t, r2 t - r1 t = rvec t := fun t ↦ by
    dsimp only [r1, r2]; rw [← sub_smul]; norm_num
  have hplan : IsPlanarBinaryPolar r1 r2 r θ Set.univ := isPlanarBinaryPolar_iff.mpr fun t _ ↦
    ⟨Real.sqrt_pos.mpr (one_add_sq_pos t), (hasDerivAt_sqrt_one_add_sq t).differentiableAt,
      (hasDerivAt_deriv_sqrt_one_add_sq t).differentiableAt, (hθ_d t).differentiableAt,
      (hdθ2 t).differentiableAt,
      by rw [hdiff_sub]; rfl, by rw [hdiff_sub]; rfl, by rw [hdiff_sub]; rfl⟩
  have hbin : IsBinaryVariableMassSol 1 m1 m1 r1 r2 Set.univ := by
    have hsmul_d2 : ∀ (c : ℝ) (t : ℝ), DifferentiableAt ℝ (fun τ ↦ c • rvec τ) t ∧
        DifferentiableAt ℝ (deriv fun τ ↦ c • rvec τ) t ∧
        deriv^[2] (fun τ ↦ c • rvec τ) t = (-(c * (r t ^ 4)⁻¹)) • rvec t := fun c t ↦ by
      have hd1 : ∀ τ, HasDerivAt (fun σ ↦ c • rvec σ) (c • deriv rvec τ) τ :=
        fun τ ↦ ((hrvec_d1 τ).deriv ▸ hrvec_d1 τ).const_smul c
      have hd1_eq : (deriv fun σ ↦ c • rvec σ) = fun τ ↦ c • deriv rvec τ :=
        funext fun τ ↦ (hd1 τ).deriv
      have hd2 : HasDerivAt (deriv fun σ ↦ c • rvec σ) ((-(c * (r t ^ 4)⁻¹)) • rvec t) t := by
        rw [hd1_eq]
        refine ((hrvec_acc t).const_smul c).congr_deriv ?_
        rw [smul_smul]; congr 1; ring
      exact ⟨(hd1 t).differentiableAt, hd2.differentiableAt, hd2.deriv⟩
    rw [isBinaryVariableMassSol_iff]; intro t _
    have hr_pos : 0 < r t := Real.sqrt_pos.mpr (one_add_sq_pos t)
    have hm_pos : 0 < m1 t := by rw [hm_eq t]; positivity
    have hnorm : ‖rvec t‖ = r t := norm_planar_vec3 hr_pos.le rfl rfl rfl
    obtain ⟨hd1_1, hd2_1, heq_1⟩ := hsmul_d2 (-(1 / 2 : ℝ)) t
    obtain ⟨hd1_2, hd2_2, heq_2⟩ := hsmul_d2 (1 / 2 : ℝ) t
    refine ⟨hm_pos, hm_pos, ?_, hd1_1, hd1_2, hd2_1, hd2_2, ?_, ?_⟩
    · rw [hdiff_sub]; intro h0; rw [h0, norm_zero] at hnorm; linarith
    · rw [heq_1, hdiff_sub, hnorm, hm_eq t, smul_smul]; congr 1; field_simp [hr_pos.ne']
    · rw [heq_2, hdiff_sub, hnorm, hm_eq t, smul_smul]; congr 1; field_simp [hr_pos.ne']
  have hne_m : m1 0 + m1 0 ≠ m1 1 + m1 1 := by
    rw [hm_eq 0, hm_eq 1]; dsimp only [r]; intro heq
    have hsq : ((2 * Real.sqrt (1 + 1 ^ 2))⁻¹ + (2 * Real.sqrt (1 + 1 ^ 2))⁻¹) ^ 2 = 1 / 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      norm_num; field_simp; rw [hs2]; ring
    rw [← heq] at hsq; norm_num at hsq
  refine ⟨hbin, hplan, hne_m, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hconst := (mestschersky_qfi_const_along_binary isOpen_univ isPreconnected_univ hbin hplan
      (Set.mem_univ t) (Set.mem_univ 0)).1 1 0 1 (fun τ _ ↦ by rw [hQ τ]; exact one_add_sq_pos τ)
      (fun τ _ ↦ by dsimp only [m1]; ring)
    rw [hconst, genKeplerQfi_def, (hasDerivAt_sqrt_one_add_sq 0).deriv, (hθ_d 0).deriv, hQ 0]
    have hr0 : r 0 = 1 := by dsimp only [r]; norm_num
    have hω0 : genKeplerFreq 1 1 1 0 1 0 = 1 := by rw [genKeplerFreq_def, hQ 0]; norm_num
    rw [hr0, hω0]; norm_num
  · have hpos : 0 < 1 + 1 * t := by linarith
    have hmI := (mestscherskyMassI_eq_massIII hpos).2; norm_num at hmI
    exact ⟨by rw [mestscherskyMassI_def]; positivity, hmI⟩

end Witnesses

end Papers.arxiv_2111_08624
