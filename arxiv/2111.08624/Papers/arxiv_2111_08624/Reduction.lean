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

public import Papers.arxiv_2111_08624.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar Reduction and One-Dimensional Direct Method

Formalization of Section 2 (`sec.cenpot`, `eq.cp3`–`eq.cp6`, `eq.fx2`–`eq.fx4`,
`eq.cp9.0`–`eq.cp9.5`) of `arXiv:2111.08624v2`:

1. Planar polar coordinates, angular-momentum conservation (`exists_angMom_const`), reduction of
   the 2D central-force problem to the 1D radial Newtonian ODE for the effective potential
   $U(t, r) = L_3^2 / (2r^2) + V(t, r)$ (`polarCentralSol_isNewtonianSol_effective`), and exact
   equivalence with 2D Cartesian central-force dynamics
   (`isNewtonianSol_cartesian_iff_exists_isPolarCentralSol`).
2. Specialization of the direct-method PDEs to 1D: necessity of the geometric Killing equations
   $K_{11} = g_1(t)$ and $K_1 = -\dot{g}_1(t) r + g_2(t)$ (`exists_oneDK2_oneDK1_of_isQfiPdeSol`),
   exact equivalence with `IsOneDQfiPdeSol` (`isQfiPdeSol_oneD_iff`), conservation along 1D and
   polar trajectories (`oneDQfi_const_along_solution`, `oneDQfi_const_along_polarCentralSol`), and
   vanishing of the 1D integrability residual (`oneDIntegrabilityResidual_eq_zero`).
3. Concrete 2D Kepler circular-orbit witness (`kepler2D_circle_witness`).

## Main declarations

* Polar reduction: `polarToCartesian`, `polarVelocity`, `polarLagrangian`,
  `polarLagrangian_eq_newtonianLagrangian`, `effectiveCentralPotential`,
  `centralPotentialOfEffective`, `radialDeriv`, `coordDeriv_fin1_eq_radialDeriv`,
  `IsPolarCentralSol`, `exists_angMom_const`, `polarCentralSol_hasDerivAt_radial`,
  `polarCentralSol_isNewtonianSol_effective`,
  `isNewtonianSol_cartesian_iff_exists_isPolarCentralSol`.
* 1D direct method: `oneDK2`, `oneDK1`, `oneDQfi`, `oneDQfi_eq_qfiValue`, `IsOneDQfiPdeSol`,
  `exists_oneDK2_oneDK1_of_isQfiPdeSol`, `isQfiPdeSol_oneD_iff`, `oneDQfi_const_along_solution`,
  `oneDQfi_const_along_polarCentralSol`, `oneDIntegrabilityResidual`,
  `oneDIntegrabilityResidual_eq_zero`.
* Witness: `kepler2D_circle_witness`.

## Source correspondence

* `eq.cp3`–`eq.cp6`, `eq.fx2`–`eq.fx4`: `polarLagrangian`, `IsPolarCentralSol`,
  `exists_angMom_const`, `polarCentralSol_hasDerivAt_radial`, `effectiveCentralPotential`,
  `centralPotentialOfEffective`, `polarCentralSol_isNewtonianSol_effective`,
  `isNewtonianSol_cartesian_iff_exists_isPolarCentralSol`.
* `eq.cp9.0`–`eq.cp9.5`: `oneDK2`, `oneDK1`, `IsOneDQfiPdeSol`, `oneDIntegrabilityResidual`,
  `oneDQfi`, `exists_oneDK2_oneDK1_of_isQfiPdeSol`, `isQfiPdeSol_oneD_iff`,
  `oneDQfi_const_along_solution`, `oneDIntegrabilityResidual_eq_zero`.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology
open scoped ContDiff

namespace Papers.arxiv_2111_08624

/-! ### 1. Polar-Coordinate and Angular-Momentum Reduction (`eq.cp3`–`eq.cp6`, `eq.fx2`–`eq.fx4`) -/

section PolarReduction

/-- Planar polar-to-Cartesian map $(r, \theta) \mapsto (r \cos \theta, r \sin \theta)$. -/
def polarToCartesian (r θ : ℝ) : Fin 2 → ℝ := ![r * Real.cos θ, r * Real.sin θ]
theorem polarToCartesian_def (r θ : ℝ) :
    polarToCartesian r θ = ![r * Real.cos θ, r * Real.sin θ] := rfl
@[simp, grind =] theorem polarToCartesian_zero (r θ : ℝ) :
    polarToCartesian r θ 0 = r * Real.cos θ := rfl
@[simp, grind =] theorem polarToCartesian_one (r θ : ℝ) :
    polarToCartesian r θ 1 = r * Real.sin θ := rfl

/-- Euclidean norm-squared identity `x₀² + x₁² = r²` in polar coordinates. -/
theorem polarToCartesian_normSq (r θ : ℝ) :
    polarToCartesian r θ 0 ^ 2 + polarToCartesian r θ 1 ^ 2 = r ^ 2 := by
  rw [polarToCartesian_zero, polarToCartesian_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Sum-of-squares identity `∑ i, (polarToCartesian r θ i)² = r²`. -/
theorem sum_sq_polarToCartesian (r θ : ℝ) :
    ∑ i : Fin 2, polarToCartesian r θ i ^ 2 = r ^ 2 := by
  rw [Fin.sum_univ_two]; exact polarToCartesian_normSq r θ

/-- Radial norm recovery `√(x₀² + x₁²) = r` for `0 ≤ r`. -/
theorem sqrt_polarToCartesian_normSq {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    √(polarToCartesian r θ 0 ^ 2 + polarToCartesian r θ 1 ^ 2) = r := by
  rw [polarToCartesian_normSq, Real.sqrt_sq hr]

/-- Cartesian velocity for polar position `(r, θ)` and polar velocity `(vr, vθ)`. -/
def polarVelocity (r θ vr vθ : ℝ) : Fin 2 → ℝ :=
  ![vr * Real.cos θ - r * Real.sin θ * vθ, vr * Real.sin θ + r * Real.cos θ * vθ]
theorem polarVelocity_def (r θ vr vθ : ℝ) :
    polarVelocity r θ vr vθ =
      ![vr * Real.cos θ - r * Real.sin θ * vθ, vr * Real.sin θ + r * Real.cos θ * vθ] := rfl
@[simp, grind =] theorem polarVelocity_zero (r θ vr vθ : ℝ) :
    polarVelocity r θ vr vθ 0 = vr * Real.cos θ - r * Real.sin θ * vθ := rfl
@[simp, grind =] theorem polarVelocity_one (r θ vr vθ : ℝ) :
    polarVelocity r θ vr vθ 1 = vr * Real.sin θ + r * Real.cos θ * vθ := rfl

/-- Euclidean norm-squared of `polarVelocity`: `v₀² + v₁² = vr² + r² vθ²`. -/
theorem polarVelocity_normSq (r θ vr vθ : ℝ) :
    polarVelocity r θ vr vθ 0 ^ 2 + polarVelocity r θ vr vθ 1 ^ 2 = vr ^ 2 + r ^ 2 * vθ ^ 2 := by
  rw [polarVelocity_zero, polarVelocity_one]
  linear_combination (vr ^ 2 + r ^ 2 * vθ ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Derivative of a planar trajectory `τ ↦ polarToCartesian (r τ) (θ τ)`. -/
theorem hasDerivAt_polarToCartesian {r θ : ℝ → ℝ} {t vr vθ : ℝ}
    (hr : HasDerivAt r vr t) (hθ : HasDerivAt θ vθ t) :
    HasDerivAt (fun τ ↦ polarToCartesian (r τ) (θ τ)) (polarVelocity (r t) (θ t) vr vθ) t := by
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  exact ⟨(hr.fun_mul ((Real.hasDerivAt_cos (θ t)).comp t hθ)).congr_deriv
      (by simp only [polarVelocity_zero, Function.comp_apply]; ring),
    (hr.fun_mul ((Real.hasDerivAt_sin (θ t)).comp t hθ)).congr_deriv
      (by simp only [polarVelocity_one, Function.comp_apply]; ring)⟩

private lemma hasDerivAt_polarVelocity {r θ vr vθ : ℝ → ℝ} {t dr dθ dvr dvθ : ℝ}
    (hr : HasDerivAt r dr t) (hθ : HasDerivAt θ dθ t)
    (hvr : HasDerivAt vr dvr t) (hvθ : HasDerivAt vθ dvθ t) :
    HasDerivAt (fun τ ↦ polarVelocity (r τ) (θ τ) (vr τ) (vθ τ))
      ![(dvr - r t * vθ t * dθ) * Real.cos (θ t) -
          (r t * dvθ + dr * vθ t + vr t * dθ) * Real.sin (θ t),
        (dvr - r t * vθ t * dθ) * Real.sin (θ t) +
          (r t * dvθ + dr * vθ t + vr t * dθ) * Real.cos (θ t)] t := by
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  have hcos : HasDerivAt (fun τ ↦ Real.cos (θ τ)) (-Real.sin (θ t) * dθ) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hsin : HasDerivAt (fun τ ↦ Real.sin (θ τ)) (Real.cos (θ t) * dθ) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  exact ⟨((hvr.fun_mul hcos).fun_sub ((hr.fun_mul hsin).fun_mul hvθ)).congr_deriv
      (by simp only [Matrix.cons_val_zero]; ring),
    ((hvr.fun_mul hsin).fun_add ((hr.fun_mul hcos).fun_mul hvθ)).congr_deriv
      (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring)⟩

/-- Central-force Lagrangian in polar coordinates. -/
def polarLagrangian (V : ℝ → ℝ → ℝ) (t r _θ vr vθ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (vr ^ 2 + r ^ 2 * vθ ^ 2) - V t r
theorem polarLagrangian_def (V : ℝ → ℝ → ℝ) (t r θ vr vθ : ℝ) :
    polarLagrangian V t r θ vr vθ = (1 / 2 : ℝ) * (vr ^ 2 + r ^ 2 * vθ ^ 2) - V t r := rfl

/-- Exact equality between `polarLagrangian` and 2D `newtonianLagrangian` for `0 ≤ r`. -/
theorem polarLagrangian_eq_newtonianLagrangian (V : ℝ → ℝ → ℝ) (t : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (θ vr vθ : ℝ) :
    polarLagrangian V t r θ vr vθ = newtonianLagrangian (fun τ x ↦ V τ √(x 0 ^ 2 + x 1 ^ 2)) t
      (polarToCartesian r θ) (polarVelocity r θ vr vθ) := by
  rw [polarLagrangian_def, newtonianLagrangian_def, Fin.sum_univ_two, polarVelocity_normSq,
    sqrt_polarToCartesian_normSq hr θ]

/-- Effective 1D radial potential: $U(t, r) = \frac{L_3^2}{2r^2} + V(t, r)$. -/
def effectiveCentralPotential (V : ℝ → ℝ → ℝ) (L3 t r : ℝ) : ℝ := L3 ^ 2 / (2 * r ^ 2) + V t r
theorem effectiveCentralPotential_def (V : ℝ → ℝ → ℝ) (L3 t r : ℝ) :
    effectiveCentralPotential V L3 t r = L3 ^ 2 / (2 * r ^ 2) + V t r := rfl

/-- Inverse recovery of central potential: $V(t, r) = U(t, r) - \frac{L_3^2}{2r^2}$. -/
def centralPotentialOfEffective (U : ℝ → ℝ → ℝ) (L3 t r : ℝ) : ℝ := U t r - L3 ^ 2 / (2 * r ^ 2)
theorem centralPotentialOfEffective_def (U : ℝ → ℝ → ℝ) (L3 t r : ℝ) :
    centralPotentialOfEffective U L3 t r = U t r - L3 ^ 2 / (2 * r ^ 2) := rfl

@[simp, grind =] theorem centralPotentialOfEffective_effectiveCentralPotential
    (V : ℝ → ℝ → ℝ) (L3 t r : ℝ) :
    centralPotentialOfEffective (effectiveCentralPotential V L3) L3 t r = V t r := by
  rw [centralPotentialOfEffective_def, effectiveCentralPotential_def]; ring

@[simp, grind =] theorem effectiveCentralPotential_centralPotentialOfEffective
    (U : ℝ → ℝ → ℝ) (L3 t r : ℝ) :
    effectiveCentralPotential (centralPotentialOfEffective U L3) L3 t r = U t r := by
  rw [effectiveCentralPotential_def, centralPotentialOfEffective_def]; ring

/-- Radial partial derivative $\partial_r U(t, r)$. -/
def radialDeriv (U : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := deriv (U t) r
theorem radialDeriv_def (U : ℝ → ℝ → ℝ) (t r : ℝ) : radialDeriv U t r = deriv (U t) r := rfl

/-- Bridge from 1D `coordDeriv 0` at `x : Fin 1 → ℝ` to `radialDeriv`. -/
theorem coordDeriv_fin1_apply (U : ℝ → ℝ → ℝ) (t : ℝ) (x : Fin 1 → ℝ) :
    coordDeriv 0 (fun τ (y : Fin 1 → ℝ) ↦ U τ (y 0)) t x = radialDeriv U t (x 0) := by
  rw [coordDeriv_def, radialDeriv_def]
  have hfun : (fun τ : ℝ ↦ U t ((x + τ • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) 0)) =
      fun τ : ℝ ↦ U t (x 0 + τ) := by ext τ; simp
  rw [hfun, deriv_comp_const_add (U t) (x 0) 0, add_zero]

/-- Bridge from 1D `coordDeriv 0` at `![r]` to `radialDeriv`. -/
theorem coordDeriv_fin1_eq_radialDeriv (U : ℝ → ℝ → ℝ) (t r : ℝ) :
    coordDeriv 0 (fun τ (x : Fin 1 → ℝ) ↦ U τ (x 0)) t ![r] = radialDeriv U t r :=
  coordDeriv_fin1_apply U t ![r]

private lemma hasDerivAt_centrifugal {L3 r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ : ℝ ↦ L3 ^ 2 / (2 * ρ ^ 2)) (-L3 ^ 2 / r ^ 3) r := by
  have hden : (2 * r ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hr)
  refine ((hasDerivAt_const r (L3 ^ 2)).fun_div
    (((hasDerivAt_id' r).fun_pow 2).const_mul 2) hden).congr_deriv ?_
  field_simp [hr]; ring

/-- Radial derivative of `effectiveCentralPotential` (`r ≠ 0`). -/
theorem deriv_effectiveCentralPotential {V : ℝ → ℝ → ℝ} {L3 t r : ℝ}
    (hr : r ≠ 0) (hV : DifferentiableAt ℝ (V t) r) :
    radialDeriv (effectiveCentralPotential V L3) t r = radialDeriv V t r - L3 ^ 2 / r ^ 3 := by
  rw [radialDeriv_def, radialDeriv_def]
  exact (((hasDerivAt_centrifugal hr).fun_add hV.hasDerivAt).congr_deriv (by ring)).deriv

/-- Radial derivative of `centralPotentialOfEffective` (`r ≠ 0`). -/
theorem deriv_centralPotentialOfEffective {U : ℝ → ℝ → ℝ} {L3 t r : ℝ}
    (hr : r ≠ 0) (hU : DifferentiableAt ℝ (U t) r) :
    radialDeriv (centralPotentialOfEffective U L3) t r = radialDeriv U t r + L3 ^ 2 / r ^ 3 := by
  rw [radialDeriv_def, radialDeriv_def]
  exact ((hU.hasDerivAt.fun_sub (hasDerivAt_centrifugal hr)).congr_deriv (by ring)).deriv

private lemma coordDeriv_central_polarToCartesian {V : ℝ → ℝ → ℝ} {t r : ℝ} (θ : ℝ)
    (hr : 0 < r) (hV : DifferentiableAt ℝ (V t) r) (a : Fin 2) :
    coordDeriv a (fun τ (x : Fin 2 → ℝ) ↦ V τ √(x 0 ^ 2 + x 1 ^ 2)) t (polarToCartesian r θ) =
      radialDeriv V t r * (if a = 0 then Real.cos θ else Real.sin θ) := by
  rw [coordDeriv_def, radialDeriv_def]
  let c : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]
  let g : ℝ → ℝ := fun τ ↦ (r * Real.cos θ + τ * (if a = 0 then 1 else 0)) ^ 2 +
    (r * Real.sin θ + τ * (if a = 1 then 1 else 0)) ^ 2
  have hsq : HasDerivAt g (2 * r * c a) 0 := by
    have h0 := (((hasDerivAt_id' (0 : ℝ)).mul_const (if a = 0 then (1 : ℝ) else 0)).const_add
      (r * Real.cos θ)).fun_pow 2
    have h1 := (((hasDerivAt_id' (0 : ℝ)).mul_const (if a = 1 then (1 : ℝ) else 0)).const_add
      (r * Real.sin θ)).fun_pow 2
    refine (h0.fun_add h1).congr_deriv ?_; fin_cases a <;> simp [c] <;> ring
  have hr0 : √(g 0) = r := by
    simp only [g, zero_mul, add_zero]; simpa using sqrt_polarToCartesian_normSq hr.le θ
  have hne : g 0 ≠ 0 := by
    simp only [g, zero_mul, add_zero]
    rw [← polarToCartesian_zero r θ, ← polarToCartesian_one r θ, polarToCartesian_normSq]
    exact pow_ne_zero 2 hr.ne'
  have hsqrt : HasDerivAt (fun τ ↦ √(g τ)) (c a) 0 := by
    refine (hsq.sqrt hne).congr_deriv ?_; rw [hr0]; field_simp [hr.ne']
  have hV' : HasDerivAt (V t) (deriv (V t) r) √(g 0) := by rw [hr0]; exact hV.hasDerivAt
  have hfun : (fun τ : ℝ ↦
        V t √((polarToCartesian r θ + τ • (Pi.single a (1 : ℝ) : Fin 2 → ℝ)) 0 ^ 2 +
          (polarToCartesian r θ + τ • (Pi.single a (1 : ℝ) : Fin 2 → ℝ)) 1 ^ 2)) =
      fun τ ↦ V t √(g τ) := by ext τ; fin_cases a <;> simp [g]
  rw [hfun, show (fun τ ↦ V t √(g τ)) = V t ∘ fun τ ↦ √(g τ) from rfl, (hV'.comp 0 hsqrt).deriv]
  fin_cases a <;> simp [c]

/-- Polar central-force Euler–Lagrange system with angular momentum `L3`
on `s`. -/
def IsPolarCentralSol (V : ℝ → ℝ → ℝ) (L3 : ℝ) (r θ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < r t ∧ HasDerivAt r (deriv r t) t ∧ HasDerivAt θ (deriv θ t) t ∧
    HasDerivAt (deriv r) (r t * (deriv θ t) ^ 2 - radialDeriv V t (r t)) t ∧
    r t ^ 2 * deriv θ t = L3

@[simp, grind =] theorem isPolarCentralSol_iff
    {V : ℝ → ℝ → ℝ} {L3 : ℝ} {r θ : ℝ → ℝ} {s : Set ℝ} :
    IsPolarCentralSol V L3 r θ s ↔
      ∀ t ∈ s, 0 < r t ∧ HasDerivAt r (deriv r t) t ∧ HasDerivAt θ (deriv θ t) t ∧
        HasDerivAt (deriv r) (r t * (deriv θ t) ^ 2 - radialDeriv V t (r t)) t ∧
        r t ^ 2 * deriv θ t = L3 := Iff.rfl

/-- Conservation of angular momentum on an open connected set `s`. -/
theorem exists_angMom_const {r θ : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hcons : ∀ t ∈ s, HasDerivAt (fun τ ↦ r τ ^ 2 * deriv θ τ) 0 t) :
    ∃ L3 : ℝ, ∀ t ∈ s, r t ^ 2 * deriv θ t = L3 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun _ h ↦ False.elim h⟩
  · exact ⟨r t₀ ^ 2 * deriv θ t₀, fun t ht ↦ hs_open.is_const_of_deriv_eq_zero hs_conn
      (fun τ hτ ↦ (hcons τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hcons τ hτ).deriv) ht ht₀⟩

/-- Reduction of the radial Euler–Lagrange equation:
$\ddot{r} = \frac{L_3^2}{r^3} - \partial_r V(t, r)$. -/
theorem polarCentralSol_hasDerivAt_radial {V : ℝ → ℝ → ℝ} {L3 : ℝ} {r θ : ℝ → ℝ} {s : Set ℝ}
    (hsol : IsPolarCentralSol V L3 r θ s) :
    ∀ t ∈ s, HasDerivAt (deriv r) (L3 ^ 2 / (r t) ^ 3 - radialDeriv V t (r t)) t := fun t ht ↦ by
  obtain ⟨hr_pos, _, _, hrr, hL⟩ := (isPolarCentralSol_iff.mp hsol) t ht
  refine hrr.congr_deriv ?_; have hr_ne : r t ≠ 0 := hr_pos.ne'; rw [← hL]; field_simp [hr_ne]

/-- Derivative of a `Fin 1 → ℝ` trajectory `τ ↦ ![r τ]` equals `τ ↦ ![deriv r τ]`. -/
theorem deriv_fin1_vec (r : ℝ → ℝ) :
    deriv (fun τ : ℝ ↦ ![r τ]) = fun τ : ℝ ↦ ![deriv r τ] := by
  ext τ i; obtain rfl := Fin.eq_zero i
  by_cases h : DifferentiableAt ℝ r τ
  · have hpi : HasDerivAt (fun σ : ℝ ↦ ![r σ]) ![deriv r τ] τ := by
      rw [hasDerivAt_pi, Fin.forall_fin_one]; exact h.hasDerivAt
    rw [hpi.deriv]
  · have hnot : ¬ DifferentiableAt ℝ (fun σ : ℝ ↦ ![r σ]) τ := fun hd ↦ h
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
        τ hd.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt h]; rfl

/-- Reduction from `IsPolarCentralSol` to the 1D Newtonian ODE for
`effectiveCentralPotential V L3`. -/
theorem polarCentralSol_isNewtonianSol_effective {V : ℝ → ℝ → ℝ} {L3 : ℝ}
    {r θ : ℝ → ℝ} {s : Set ℝ} (hsol : IsPolarCentralSol V L3 r θ s)
    (hV : ∀ t ∈ s, DifferentiableAt ℝ (V t) (r t)) :
    IsNewtonianSol (fun τ (x : Fin 1 → ℝ) ↦ effectiveCentralPotential V L3 τ (x 0))
      (fun τ ↦ ![r τ]) s := by
  rw [isNewtonianSol_iff]; intro t ht
  obtain ⟨hr_pos, hr1, _, _, _⟩ := (isPolarCentralSol_iff.mp hsol) t ht
  have hr1_vec : HasDerivAt (fun τ : ℝ ↦ ![r τ]) ![deriv r t] t := by
    rw [hasDerivAt_pi, Fin.forall_fin_one]; exact hr1
  refine ⟨hr1_vec.deriv ▸ hr1_vec, ?_⟩
  rw [deriv_fin1_vec, hasDerivAt_pi, Fin.forall_fin_one]
  refine (polarCentralSol_hasDerivAt_radial hsol t ht).congr_deriv ?_
  rw [coordDeriv_fin1_eq_radialDeriv, deriv_effectiveCentralPotential hr_pos.ne' (hV t ht)]; ring

/-- Exact equivalence between 2D Cartesian central-force Newtonian solutions and polar
central-force solutions on an open connected interval `s`. -/
theorem isNewtonianSol_cartesian_iff_exists_isPolarCentralSol
    {V : ℝ → ℝ → ℝ} {r θ : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) (hr_pos : ∀ t ∈ s, 0 < r t)
    (hr1 : ∀ t ∈ s, HasDerivAt r (deriv r t) t)
    (hr2 : ∀ t ∈ s, HasDerivAt (deriv r) (deriv (deriv r) t) t)
    (hθ1 : ∀ t ∈ s, HasDerivAt θ (deriv θ t) t)
    (hθ2 : ∀ t ∈ s, HasDerivAt (deriv θ) (deriv (deriv θ) t) t)
    (hV : ∀ t ∈ s, DifferentiableAt ℝ (V t) (r t)) :
    IsNewtonianSol (fun τ (x : Fin 2 → ℝ) ↦ V τ √(x 0 ^ 2 + x 1 ^ 2))
        (fun t ↦ polarToCartesian (r t) (θ t)) s ↔ ∃ L3 : ℝ, IsPolarCentralSol V L3 r θ s := by
  let q : ℝ → Fin 2 → ℝ := fun t ↦ polarToCartesian (r t) (θ t)
  have hvel_eq : ∀ t ∈ s, deriv q t = polarVelocity (r t) (θ t) (deriv r t) (deriv θ t) :=
    fun t ht ↦ (hasDerivAt_polarToCartesian (hr1 t ht) (hθ1 t ht)).deriv
  have hacc : ∀ t ∈ s, HasDerivAt (deriv q)
      ![(deriv (deriv r) t - r t * deriv θ t ^ 2) * Real.cos (θ t) -
          (r t * deriv (deriv θ) t + 2 * deriv r t * deriv θ t) * Real.sin (θ t),
        (deriv (deriv r) t - r t * deriv θ t ^ 2) * Real.sin (θ t) +
          (r t * deriv (deriv θ) t + 2 * deriv r t * deriv θ t) * Real.cos (θ t)] t :=
    fun t ht ↦ by
      refine ((hasDerivAt_polarVelocity (hr1 t ht) (hθ1 t ht) (hr2 t ht)
        (hθ2 t ht)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hs_open.mem_nhds ht) hvel_eq)).congr_deriv ?_
      ext i; fin_cases i <;> simp <;> ring
  constructor
  · intro hnewt; rw [isNewtonianSol_iff] at hnewt
    have hrot : ∀ t ∈ s, deriv (deriv r) t - r t * deriv θ t ^ 2 = -radialDeriv V t (r t) ∧
        r t * deriv (deriv θ) t + 2 * deriv r t * deriv θ t = 0 := fun t ht ↦ by
      have ha_eq := (hacc t ht).unique (hnewt t ht).2
      have h0 := congr_fun ha_eq 0
      have h1 := congr_fun ha_eq 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        coordDeriv_central_polarToCartesian (θ t) (hr_pos t ht) (hV t ht) 0,
        coordDeriv_central_polarToCartesian (θ t) (hr_pos t ht) (hV t ht) 1,
        ↓reduceIte, Fin.reduceEq] at h0 h1
      have hcs := Real.cos_sq_add_sin_sq (θ t)
      exact ⟨by linear_combination Real.cos (θ t) * h0 + Real.sin (θ t) * h1 -
          (deriv (deriv r) t - r t * deriv θ t ^ 2 + radialDeriv V t (r t)) * hcs,
        by linear_combination -Real.sin (θ t) * h0 + Real.cos (θ t) * h1 -
          (r t * deriv (deriv θ) t + 2 * deriv r t * deriv θ t) * hcs⟩
    obtain ⟨L3, hL3⟩ := exists_angMom_const hs_open hs_conn fun t ht ↦ by
      refine (((hr1 t ht).fun_pow 2).fun_mul (hθ2 t ht)).congr_deriv ?_
      have h2 := (hrot t ht).2; linear_combination r t * h2
    exact ⟨L3, isPolarCentralSol_iff.mpr fun t ht ↦ ⟨hr_pos t ht, hr1 t ht, hθ1 t ht,
      (hr2 t ht).congr_deriv (by linarith [(hrot t ht).1]), hL3 t ht⟩⟩
  · rintro ⟨L3, hpol⟩; rw [isPolarCentralSol_iff] at hpol; rw [isNewtonianSol_iff]; intro t ht
    refine ⟨(hvel_eq t ht).symm ▸ hasDerivAt_polarToCartesian (hr1 t ht) (hθ1 t ht), ?_⟩
    have hL_ev : (fun τ ↦ r τ ^ 2 * deriv θ τ) =ᶠ[𝓝 t] fun _ ↦ L3 :=
      Filter.eventually_of_mem (hs_open.mem_nhds ht) fun τ hτ ↦ (hpol τ hτ).2.2.2.2
    have hL_eq : 2 * r t * deriv r t * deriv θ t + r t ^ 2 * deriv (deriv θ) t = 0 := by
      have hd := (((hr1 t ht).fun_pow 2).fun_mul (hθ2 t ht)).unique
        ((hasDerivAt_const t L3).congr_of_eventuallyEq hL_ev)
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hd
    have hang : r t * deriv (deriv θ) t + 2 * deriv r t * deriv θ t = 0 :=
      mul_left_cancel₀ (hr_pos t ht).ne' (by linear_combination hL_eq)
    have hrad : deriv (deriv r) t - r t * deriv θ t ^ 2 = -radialDeriv V t (r t) := by
      linarith [(hr2 t ht).unique (hpol t ht).2.2.2.1]
    refine (hacc t ht).congr_deriv ?_; rw [funext_iff, Fin.forall_fin_two]
    exact ⟨by simp only [Matrix.cons_val_zero, coordDeriv_central_polarToCartesian (θ t)
        (hr_pos t ht) (hV t ht) 0, ↓reduceIte]; rw [hrad, hang]; ring,
      by simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
        coordDeriv_central_polarToCartesian (θ t) (hr_pos t ht) (hV t ht) 1,
        Fin.reduceEq, ↓reduceIte]; rw [hrad, hang]; ring⟩

end PolarReduction

/-! ### 2. One-Dimensional Direct-Method Specialization (`eq.cp9.0`–`eq.cp9.5`) -/

section OneDDirectMethod

/-- 1D Killing tensor: $K_{11}(t, r) = g_1(t)$. -/
def oneDK2 (g1 : ℝ → ℝ) : ℝ → (Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ := fun t _ _ _ ↦ g1 t
theorem oneDK2_def (g1 : ℝ → ℝ) : oneDK2 g1 = fun t _ _ _ ↦ g1 t := rfl
@[simp, grind =] theorem oneDK2_apply (g1 : ℝ → ℝ) (t : ℝ) (x : Fin 1 → ℝ) (a b : Fin 1) :
    oneDK2 g1 t x a b = g1 t := rfl

/-- 1D linear-term coefficient: $K_1(t, r) = -\dot{g}_1(t) r + g_2(t)$. -/
def oneDK1 (g1 g2 : ℝ → ℝ) : ℝ → (Fin 1 → ℝ) → Fin 1 → ℝ :=
  fun t x _ ↦ -deriv g1 t * x 0 + g2 t
theorem oneDK1_def (g1 g2 : ℝ → ℝ) :
    oneDK1 g1 g2 = fun t x _ ↦ -deriv g1 t * x 0 + g2 t := rfl
@[simp, grind =] theorem oneDK1_apply (g1 g2 : ℝ → ℝ) (t : ℝ) (x : Fin 1 → ℝ) (a : Fin 1) :
    oneDK1 g1 g2 t x a = -deriv g1 t * x 0 + g2 t := rfl

/-- 1D quadratic first integral:
$I(t, r, v) = g_1(t) v^2 + (g_2(t) - \dot{g}_1(t) r) v + K(t, r)$. -/
def oneDQfi (g1 g2 : ℝ → ℝ) (K0 : ℝ → ℝ → ℝ) (t r v : ℝ) : ℝ :=
  g1 t * v ^ 2 + (g2 t - deriv g1 t * r) * v + K0 t r
theorem oneDQfi_def (g1 g2 : ℝ → ℝ) (K0 : ℝ → ℝ → ℝ) (t r v : ℝ) :
    oneDQfi g1 g2 K0 t r v = g1 t * v ^ 2 + (g2 t - deriv g1 t * r) * v + K0 t r := rfl

/-- Exact equality between `oneDQfi` and `qfiValue` in 1D. -/
theorem oneDQfi_eq_qfiValue (g1 g2 : ℝ → ℝ) (K0 : ℝ → ℝ → ℝ) (t r v : ℝ) :
    oneDQfi g1 g2 K0 t r v =
      qfiValue (oneDK2 g1) (oneDK1 g1 g2) (fun τ x ↦ K0 τ (x 0)) t ![r] ![v] := by
  rw [oneDQfi_def, qfiValue_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, oneDK2_apply,
    oneDK1_apply, Matrix.cons_val_zero]; ring

/-- Reduced 1D direct-method PDEs. -/
def IsOneDQfiPdeSol (g1 g2 : ℝ → ℝ) (K0 U : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  deriv (K0 t) r = 2 * g1 t * deriv (U t) r + deriv^[2] g1 t * r - deriv g2 t ∧
    deriv (fun τ ↦ K0 τ r) t = (g2 t - deriv g1 t * r) * deriv (U t) r

@[simp, grind =] theorem isOneDQfiPdeSol_iff {g1 g2 : ℝ → ℝ} {K0 U : ℝ → ℝ → ℝ} {t r : ℝ} :
    IsOneDQfiPdeSol g1 g2 K0 U t r ↔
      deriv (K0 t) r = 2 * g1 t * deriv (U t) r + deriv^[2] g1 t * r - deriv g2 t ∧
        deriv (fun τ ↦ K0 τ r) t = (g2 t - deriv g1 t * r) * deriv (U t) r := Iff.rfl

/-- Necessity of the 1D Killing equations: if the purely geometric
direct-method PDEs `qfiSymmetrizedCurlEq` and `qfiTimeMixedEq` hold on an open rectangle
`st × sr` with `sr`
preconnected and nonempty, then $K_{11}(t, r) = g_1(t)$ and $K_1(t, r) = -\dot{g}_1(t) r + g_2(t)$
on `st × sr`. -/
theorem exists_oneDK2_oneDK1_of_isQfiPdeSol
    {K2 : ℝ → (Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ}
    {K1 : ℝ → (Fin 1 → ℝ) → Fin 1 → ℝ}
    {st sr : Set ℝ} (hst : IsOpen st) (hsr_open : IsOpen sr) (hsr_conn : IsPreconnected sr)
    (hsr_ne : sr.Nonempty)
    (hK2_diff : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun ρ ↦ K2 t ![ρ] 0 0) r)
    (hK1_diff : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun ρ ↦ K1 t ![ρ] 0) r)
    (h8a : ∀ t ∈ st, ∀ r ∈ sr, qfiSymmetrizedCurlEq K2 t ![r])
    (h8b : ∀ t ∈ st, ∀ r ∈ sr, qfiTimeMixedEq K2 K1 t ![r]) :
    ∃ g1 g2 : ℝ → ℝ, ∀ t ∈ st, ∀ r ∈ sr,
      (∀ a b : Fin 1, K2 t ![r] a b = oneDK2 g1 t ![r] a b) ∧
      (∀ a : Fin 1, K1 t ![r] a = oneDK1 g1 g2 t ![r] a) := by
  obtain ⟨r₀, hr₀⟩ := hsr_ne
  let g1 : ℝ → ℝ := fun t ↦ K2 t ![r₀] 0 0
  let g2 : ℝ → ℝ := fun t ↦ K1 t ![r₀] 0 + deriv g1 t * r₀
  have hK2_eq : ∀ t ∈ st, ∀ r ∈ sr, K2 t ![r] 0 0 = g1 t := fun t ht r hr ↦ by
    have hdz : ∀ ρ ∈ sr, deriv (fun x ↦ K2 t ![x] 0 0) ρ = 0 := fun ρ hρ ↦ by
      have h := (qfiSymmetrizedCurlEq_iff.mp (h8a t ht ρ hρ)) 0 0 0
      have hcd : coordDeriv 0 (fun τ x ↦ K2 τ x 0 0) t ![ρ] =
          deriv (fun x ↦ K2 t ![x] 0 0) ρ := by
        rw [coordDeriv_def]
        have hfun : (fun τ : ℝ ↦ K2 t (![ρ] + τ • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) 0 0) =
            fun τ ↦ K2 t ![ρ + τ] 0 0 := by
          ext τ; congr 1; ext i; obtain rfl := Fin.eq_zero i; simp
        rw [hfun, deriv_comp_const_add (fun x ↦ K2 t ![x] 0 0) ρ 0, add_zero]
      linarith
    exact hsr_open.is_const_of_deriv_eq_zero hsr_conn
      (fun ρ hρ ↦ (hK2_diff t ht ρ hρ).differentiableWithinAt) hdz hr hr₀
  refine ⟨g1, g2, fun t ht r hr ↦ ⟨fun a b ↦ ?_, fun a ↦ ?_⟩⟩
  · obtain rfl := Fin.eq_zero a; obtain rfl := Fin.eq_zero b
    exact hK2_eq t ht r hr
  · obtain rfl := Fin.eq_zero a
    have hdz1 : ∀ ρ ∈ sr, deriv (fun x ↦ K1 t ![x] 0 + deriv g1 t * x) ρ = 0 := fun ρ hρ ↦ by
      have h := (qfiTimeMixedEq_iff.mp (h8b t ht ρ hρ)) 0 0
      have ht_eq : timeDeriv (fun τ x ↦ K2 τ x 0 0) t ![ρ] = deriv g1 t := by
        rw [timeDeriv_def]
        have hev : (fun τ ↦ K2 τ ![ρ] 0 0) =ᶠ[𝓝 t] g1 :=
          Filter.eventually_of_mem (hst.mem_nhds ht) fun τ hτ ↦ hK2_eq τ hτ ρ hρ
        exact hev.deriv_eq
      have hx_eq : coordDeriv 0 (fun τ x ↦ K1 τ x 0) t ![ρ] =
          deriv (fun x ↦ K1 t ![x] 0) ρ := by
        rw [coordDeriv_def]
        have hfun : (fun τ : ℝ ↦ K1 t (![ρ] + τ • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) 0) =
            fun τ ↦ K1 t ![ρ + τ] 0 := by
          ext τ; congr 1; ext i; obtain rfl := Fin.eq_zero i; simp
        rw [hfun, deriv_comp_const_add (fun x ↦ K1 t ![x] 0) ρ 0, add_zero]
      have hd : HasDerivAt (fun x ↦ K1 t ![x] 0 + deriv g1 t * x)
          (deriv (fun x ↦ K1 t ![x] 0) ρ + deriv g1 t) ρ :=
        ((hK1_diff t ht ρ hρ).hasDerivAt.fun_add
          ((hasDerivAt_id' ρ).const_mul (deriv g1 t))).congr_deriv (by ring)
      rw [hd.deriv]; linarith
    have hconst := hsr_open.is_const_of_deriv_eq_zero hsr_conn
      (fun ρ hρ ↦ ((hK1_diff t ht ρ hρ).fun_add
        ((differentiableAt_id (𝕜 := ℝ)).const_mul (deriv g1 t))).differentiableWithinAt)
      hdz1 hr hr₀
    rw [oneDK1_apply]; simp only [Matrix.cons_val_zero]; dsimp only [g2]; linarith

/-- Equivalence between general 1D `IsQfiPdeSol` and `IsOneDQfiPdeSol`. -/
theorem isQfiPdeSol_oneD_iff {g1 g2 : ℝ → ℝ} {K0 U : ℝ → ℝ → ℝ} {t r : ℝ}
    (hg1' : DifferentiableAt ℝ (deriv g1) t) (hg2 : DifferentiableAt ℝ g2 t) :
    IsQfiPdeSol (oneDK2 g1) (oneDK1 g1 g2) (fun τ x ↦ K0 τ (x 0)) (fun τ x ↦ U τ (x 0))
        t ![r] ↔ IsOneDQfiPdeSol g1 g2 K0 U t r := by
  rw [isQfiPdeSol_iff, isOneDQfiPdeSol_iff]
  have hmix : qfiTimeMixedEq (oneDK2 g1) (oneDK1 g1 g2) t ![r] := by
    rw [qfiTimeMixedEq_iff]; intro a b
    have ht : timeDeriv (fun τ x ↦ oneDK2 g1 τ x a b) t ![r] = deriv g1 t := by
      rw [timeDeriv_def]; simp [oneDK2_apply]
    have hx : ∀ p q : Fin 1,
        coordDeriv q (fun τ x ↦ oneDK1 g1 g2 τ x p) t ![r] = -deriv g1 t := fun p q ↦ by
      rw [coordDeriv_def]; obtain rfl := Fin.eq_zero q
      have hfun : (fun τ : ℝ ↦ oneDK1 g1 g2 t (![r] + τ • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) p) =
          fun τ : ℝ ↦ -deriv g1 t * r + g2 t + (-deriv g1 t) * τ := by
        ext τ; simp only [oneDK1_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Pi.single_eq_same, mul_one]; ring
      rw [hfun]; exact (((hasDerivAt_id' (0 : ℝ)).const_mul (-deriv g1 t)).const_add
        (-deriv g1 t * r + g2 t)).congr_deriv (by ring) |>.deriv
    rw [ht, hx, hx]; ring
  have hk1t : timeDeriv (fun τ x ↦ oneDK1 g1 g2 τ x 0) t ![r] =
      -deriv^[2] g1 t * r + deriv g2 t := by
    rw [timeDeriv_def, show (fun τ : ℝ ↦ oneDK1 g1 g2 τ ![r] 0) =
      fun τ : ℝ ↦ -deriv g1 τ * r + g2 τ from funext fun τ ↦ by simp [oneDK1_apply]]
    exact (((hg1'.hasDerivAt.fun_neg).mul_const r).fun_add hg2.hasDerivAt).deriv
  have hlin : qfiLinearEq (oneDK2 g1) (oneDK1 g1 g2)
      (fun τ x ↦ K0 τ (x 0)) (fun τ x ↦ U τ (x 0)) t ![r] ↔
      deriv (K0 t) r = 2 * g1 t * deriv (U t) r + deriv^[2] g1 t * r - deriv g2 t := by
    rw [qfiLinearEq_iff, Fin.forall_fin_one, hk1t, coordDeriv_fin1_eq_radialDeriv, radialDeriv_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, oneDK2_apply,
      coordDeriv_fin1_eq_radialDeriv, radialDeriv_def]
    constructor <;> intro h <;> linarith
  have hsc : qfiScalarEq (oneDK1 g1 g2) (fun τ x ↦ K0 τ (x 0)) (fun τ x ↦ U τ (x 0)) t ![r] ↔
      deriv (fun τ ↦ K0 τ r) t = (g2 t - deriv g1 t * r) * deriv (U t) r := by
    rw [qfiScalarEq_iff, timeDeriv_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, oneDK1_apply, coordDeriv_fin1_eq_radialDeriv, radialDeriv_def]
    simp only [Matrix.cons_val_zero]; constructor <;> intro h <;> linarith
  exact ⟨fun ⟨_, _, hl, hs⟩ ↦ ⟨hlin.mp hl, hsc.mp hs⟩, fun ⟨hl, hs⟩ ↦
    ⟨qfiSymmetrizedCurlEq_iff.mpr fun _ _ _ ↦ by simp [coordDeriv_def, oneDK2_apply],
      hmix, hlin.mpr hl, hsc.mpr hs⟩⟩

private lemma diffAt_fst_comp {f : ℝ → ℝ} {t : ℝ} {x : Fin 1 → ℝ}
    (hf : DifferentiableAt ℝ f t) :
    DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ f p.1) (t, x) := by
  simpa only [Function.comp_def] using hf.comp (t, x) (differentiableAt_fst (𝕜 := ℝ))

/-- Conservation of `oneDQfi` along any 1D Newtonian solution when `IsOneDQfiPdeSol`
holds on open connected `s`. -/
theorem oneDQfi_const_along_solution {g1 g2 : ℝ → ℝ} {K0 U : ℝ → ℝ → ℝ}
    {r : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsNewtonianSol (fun τ (x : Fin 1 → ℝ) ↦ U τ (x 0)) (fun τ ↦ ![r τ]) s)
    (hg1 : ∀ t ∈ s, DifferentiableAt ℝ g1 t) (hg1' : ∀ t ∈ s, DifferentiableAt ℝ (deriv g1) t)
    (hg2 : ∀ t ∈ s, DifferentiableAt ℝ g2 t)
    (hK0 : ∀ t ∈ s, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ K0 p.1 p.2) (t, r t))
    (hpde : ∀ t ∈ s, IsOneDQfiPdeSol g1 g2 K0 U t (r t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    oneDQfi g1 g2 K0 t₀ (r t₀) (deriv r t₀) = oneDQfi g1 g2 K0 t₁ (r t₁) (deriv r t₁) := by
  have hcoord : ∀ t : ℝ, DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0) (t, ![r t]) :=
    fun t ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))).differentiableAt
  have hK1d : ∀ t ∈ s, ∀ a : Fin 1,
      DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ oneDK1 g1 g2 p.1 p.2 a) (t, ![r t]) :=
    fun t ht _ ↦ by simpa only [oneDK1_apply] using (((diffAt_fst_comp (hg1' t ht)).fun_neg).fun_mul
      (hcoord t)).fun_add (diffAt_fst_comp (hg2 t ht))
  have hK0d : ∀ t ∈ s,
      DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ K0 p.1 (p.2 0)) (t, ![r t]) := fun t ht ↦ by
    simpa only [Function.comp_def] using (hK0 t ht).comp (t, ![r t])
      ((differentiableAt_fst (𝕜 := ℝ)).prodMk (hcoord t))
  have hconst := qfiValue_const_along_solution_of_pdes hs_open hs_conn hsol
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun t ht _ _ ↦ diffAt_fst_comp (hg1 t ht)) hK1d hK0d
    (fun t ht ↦ (isQfiPdeSol_oneD_iff (hg1' t ht) (hg2 t ht)).mpr (hpde t ht)) ht₀ ht₁
  simpa only [oneDQfi_eq_qfiValue, deriv_fin1_vec] using hconst

/-- Conservation of `oneDQfi` along any `IsPolarCentralSol` with respect to
`effectiveCentralPotential V L3`. -/
theorem oneDQfi_const_along_polarCentralSol {V : ℝ → ℝ → ℝ} {L3 : ℝ} {g1 g2 : ℝ → ℝ}
    {K0 : ℝ → ℝ → ℝ} {r θ : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) (hsol : IsPolarCentralSol V L3 r θ s)
    (hV : ∀ t ∈ s, DifferentiableAt ℝ (V t) (r t))
    (hg1 : ∀ t ∈ s, DifferentiableAt ℝ g1 t) (hg1' : ∀ t ∈ s, DifferentiableAt ℝ (deriv g1) t)
    (hg2 : ∀ t ∈ s, DifferentiableAt ℝ g2 t)
    (hK0 : ∀ t ∈ s, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ K0 p.1 p.2) (t, r t))
    (hpde : ∀ t ∈ s, IsOneDQfiPdeSol g1 g2 K0 (effectiveCentralPotential V L3) t (r t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    oneDQfi g1 g2 K0 t₀ (r t₀) (deriv r t₀) = oneDQfi g1 g2 K0 t₁ (r t₁) (deriv r t₁) :=
  oneDQfi_const_along_solution hs_open hs_conn
    (polarCentralSol_isNewtonianSol_effective hsol hV) hg1 hg1' hg2 hK0 hpde ht₀ ht₁

/-- Integrability residual of the 1D direct-method PDEs. -/
def oneDIntegrabilityResidual (g1 g2 : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  (deriv g1 t * r - g2 t) * deriv^[2] (U t) r +
    2 * g1 t * deriv (fun τ ↦ deriv (U τ) r) t +
    3 * deriv g1 t * deriv (U t) r + deriv^[3] g1 t * r - deriv^[2] g2 t

theorem oneDIntegrabilityResidual_def (g1 g2 : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (t r : ℝ) :
    oneDIntegrabilityResidual g1 g2 U t r =
      (deriv g1 t * r - g2 t) * deriv^[2] (U t) r +
        2 * g1 t * deriv (fun τ ↦ deriv (U τ) r) t +
        3 * deriv g1 t * deriv (U t) r + deriv^[3] g1 t * r - deriv^[2] g2 t := rfl

private lemma differentiableAt_spatialDeriv_pair {F : ℝ → ℝ → ℝ} {t r : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (t, r)) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) (t, r) := by
  have hev : (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) =ᶠ[𝓝 (t, r)]
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ F q.1 q.2) p (0, 1) :=
    (hF.eventually (by norm_num)).mono fun p hp ↦ by
      have hline : HasDerivAt (fun ρ : ℝ ↦ (p.1, p.2 + ρ)) ((0 : ℝ), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) p.1).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).const_add p.2)
      have hcomp := ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hline (by simp)).deriv
      change deriv (fun ρ : ℝ ↦ F p.1 (p.2 + ρ)) 0 = _ at hcomp
      rw [deriv_comp_const_add (F p.1) p.2 0, add_zero] at hcomp; exact hcomp
  exact (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)).congr_of_eventuallyEq hev

private lemma deriv_time_diffAt {F : ℝ → ℝ → ℝ} {t r : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (t, r)) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ deriv (F τ) r) t := by
  simpa only [Function.comp_def] using (differentiableAt_spatialDeriv_pair hF).comp t
    ((hasDerivAt_id' t).differentiableAt.prodMk (differentiableAt_const r))

private lemma deriv_time_space_comm {F : ℝ → ℝ → ℝ} {t r : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (t, r)) :
    deriv (fun ρ ↦ deriv (fun τ ↦ F τ ρ) t) r = deriv (fun τ ↦ deriv (F τ) r) t := by
  let F1 : ℝ → (Fin 1 → ℝ) → ℝ := fun τ x ↦ F τ (x 0)
  have hlin : ContDiff ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ (p.1, p.2 0)) :=
    (ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)).contDiff
  have hF1 : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ F1 p.1 p.2) (t, ![r]) := by
    simpa only [Function.comp_def, F1] using hF.comp (t, ![r]) hlin.contDiffAt
  have hL : coordDeriv 0 (timeDeriv F1) t ![r] = deriv (fun ρ ↦ deriv (fun τ ↦ F τ ρ) t) r := by
    rw [coordDeriv_def]
    have hfun : (fun δ : ℝ ↦ timeDeriv F1 t (![r] + δ • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ))) =
        fun δ : ℝ ↦ deriv (fun τ ↦ F τ (r + δ)) t := by
      ext δ; rw [timeDeriv_def]; simp only [F1, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Pi.single_eq_same, mul_one]
    rw [hfun, deriv_comp_const_add (fun ρ ↦ deriv (fun τ ↦ F τ ρ) t) r 0, add_zero]
  have hR : timeDeriv (coordDeriv 0 F1) t ![r] = deriv (fun τ ↦ deriv (F τ) r) t := by
    rw [timeDeriv_def]; exact congrArg (deriv · t)
      (funext fun τ ↦ by simp only [F1, coordDeriv_fin1_eq_radialDeriv, radialDeriv_def])
  rw [← hL, ← hR, coordDeriv_timeDeriv_comm (F := F1) (0 : Fin 1) hF1]

/-- Vanishing of the 1D integrability residual whenever `IsOneDQfiPdeSol` holds on a
neighborhood of `(t, r)`, `K0` and `U` are `C²` at `(t, r)`, and `g1` is differentiable at `t`. -/
theorem oneDIntegrabilityResidual_eq_zero {g1 g2 : ℝ → ℝ} {K0 U : ℝ → ℝ → ℝ} {t r : ℝ}
    (hK0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ K0 p.1 p.2) (t, r))
    (hU : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2) (t, r)) (hg1 : DifferentiableAt ℝ g1 t)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, r), IsOneDQfiPdeSol g1 g2 K0 U p.1 p.2) :
    oneDIntegrabilityResidual g1 g2 U t r = 0 := by
  have hall := hpde.and ((hK0.eventually (by norm_num)).and (hU.eventually (by norm_num)))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hall
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hall
  obtain ⟨ε, hε, hballQ⟩ := Metric.eventually_nhds_iff.mp hQ
  have hrQ : Q r := hQ.self_of_nhds
  have hrdQ : Q (r + ε / 2) := hballQ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
  have hK0t1 := deriv_time_diffAt hK0; have hUt1 := deriv_time_diffAt hU
  have hUr : DifferentiableAt ℝ (deriv (U t)) r := by
    simpa only [Function.comp_def] using (differentiableAt_spatialDeriv_pair hU).comp r
      ((differentiableAt_const t).prodMk (hasDerivAt_id' r).differentiableAt)
  have hg1_2 : DifferentiableAt ℝ (deriv^[2] g1) t :=
    ((((deriv_time_diffAt (hPQ hP.self_of_nhds hrdQ).2.1).fun_sub hK0t1).fun_sub
      ((hg1.const_mul 2).fun_mul
        ((deriv_time_diffAt (hPQ hP.self_of_nhds hrdQ).2.2).fun_sub hUt1))).div_const
      (ε / 2)).congr_of_eventuallyEq (hP.mono fun τ hτ ↦ (eq_div_iff (half_pos hε).ne').mpr (by
        have h1 := (isOneDQfiPdeSol_iff.mp (hPQ hτ hrQ).1).1
        have h2 := (isOneDQfiPdeSol_iff.mp (hPQ hτ hrdQ).1).1; linarith))
  have hg2_1 : DifferentiableAt ℝ (deriv g2) t :=
    ((((hg1.const_mul 2).fun_mul hUt1).fun_add (hg1_2.mul_const r)).fun_sub
      hK0t1).congr_of_eventuallyEq (hP.mono fun τ hτ ↦ by
        linarith [(isOneDQfiPdeSol_iff.mp (hPQ hτ hrQ).1).1])
  have ht_eq : deriv (fun τ ↦ deriv (K0 τ) r) t =
      2 * deriv g1 t * deriv (U t) r + 2 * g1 t * deriv (fun τ ↦ deriv (U τ) r) t +
        deriv^[3] g1 t * r - deriv^[2] g2 t :=
    ((((hg1.hasDerivAt.const_mul 2).fun_mul hUt1.hasDerivAt).fun_add
      (hg1_2.hasDerivAt.mul_const r)).fun_sub hg2_1.hasDerivAt).congr_of_eventuallyEq
      (hP.mono fun τ hτ ↦ (isOneDQfiPdeSol_iff.mp (hPQ hτ hrQ).1).1) |>.deriv
  have hr_eq : deriv (fun ρ ↦ deriv (fun τ ↦ K0 τ ρ) t) r =
      -deriv g1 t * deriv (U t) r + (g2 t - deriv g1 t * r) * deriv^[2] (U t) r :=
    ((((hasDerivAt_id' r).const_mul (deriv g1 t)).const_sub (g2 t) |>.congr_deriv
      (by simp)).fun_mul hUr.hasDerivAt |>.congr_of_eventuallyEq
      (hQ.mono fun ρ hρ ↦ (isOneDQfiPdeSol_iff.mp (hPQ hP.self_of_nhds hρ).1).2)).deriv
  have hcomm := deriv_time_space_comm hK0; rw [oneDIntegrabilityResidual_def]; linarith

end OneDDirectMethod

/-! ### 3. Concrete 2D Kepler Circular-Orbit Witness -/

section Witness

/-- Concrete 2D central-orbit witness: the unit circle `(cos t, sin t)` (`r = 1`, `θ = id`,
`L₃ = 1`) in the Kepler potential `V(t, r) = -r⁻¹` satisfies `IsPolarCentralSol`,
`IsNewtonianSol` in 2D Cartesian and reduced 1D coordinates, and `oneDQfi` (`-1`). -/
theorem kepler2D_circle_witness :
    let V : ℝ → ℝ → ℝ := fun _ r ↦ -r⁻¹
    let r : ℝ → ℝ := fun _ ↦ 1
    let θ : ℝ → ℝ := id
    let g1 : ℝ → ℝ := fun _ ↦ 1
    let g2 : ℝ → ℝ := fun _ ↦ 0
    let K0 : ℝ → ℝ → ℝ := fun _ ρ ↦ 2 * effectiveCentralPotential V 1 0 ρ
    IsPolarCentralSol V 1 r θ Set.univ ∧
      IsNewtonianSol (fun τ (x : Fin 2 → ℝ) ↦ V τ √(x 0 ^ 2 + x 1 ^ 2))
        (fun t ↦ polarToCartesian (r t) (θ t)) Set.univ ∧
      IsNewtonianSol (fun τ (x : Fin 1 → ℝ) ↦ effectiveCentralPotential V 1 τ (x 0))
        (fun t ↦ ![r t]) Set.univ ∧
      (∀ t, IsOneDQfiPdeSol g1 g2 K0 (effectiveCentralPotential V 1) t (r t)) ∧
      (∀ t, oneDQfi g1 g2 K0 t (r t) (deriv r t) = -1) := by
  intro V r θ g1 g2 K0
  have hVr : ∀ t, DifferentiableAt ℝ (V t) 1 := fun _ ↦
    ((hasDerivAt_id' (1 : ℝ)).differentiableAt.fun_inv one_ne_zero).fun_neg
  have hVr_val : ∀ t, radialDeriv V t 1 = 1 := fun t ↦ by
    rw [radialDeriv_def, (((hasDerivAt_id' (1 : ℝ)).fun_inv one_ne_zero).fun_neg).deriv]; norm_num
  have hr_d : deriv r = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  have hθ_d : deriv θ = fun _ ↦ (1 : ℝ) := funext fun τ ↦ (hasDerivAt_id τ).deriv
  have hr2 : ∀ t, HasDerivAt (deriv r) (deriv (deriv r) t) t := fun t ↦ by
    rw [hr_d]; exact (differentiableAt_const (0 : ℝ)).hasDerivAt
  have hθ2 : ∀ t, HasDerivAt (deriv θ) (deriv (deriv θ) t) t := fun t ↦ by
    rw [hθ_d]; exact (differentiableAt_const (1 : ℝ)).hasDerivAt
  have hpol : IsPolarCentralSol V 1 r θ Set.univ := isPolarCentralSol_iff.mpr fun t _ ↦
    ⟨zero_lt_one, (differentiableAt_const (1 : ℝ)).hasDerivAt,
      (hasDerivAt_id' t).differentiableAt.hasDerivAt,
      (hr2 t).congr_deriv (by rw [hr_d, hθ_d, deriv_const, hVr_val t]; norm_num [r]),
      by rw [hθ_d]; norm_num [r]⟩
  have h2d := (isNewtonianSol_cartesian_iff_exists_isPolarCentralSol isOpen_univ
    isPreconnected_univ (fun _ _ ↦ zero_lt_one)
    (fun t _ ↦ (differentiableAt_const (1 : ℝ)).hasDerivAt) (fun t _ ↦ hr2 t)
    (fun t _ ↦ (hasDerivAt_id' t).differentiableAt.hasDerivAt) (fun t _ ↦ hθ2 t)
    (fun t _ ↦ hVr t)).mpr ⟨1, hpol⟩
  have hpde : ∀ t, IsOneDQfiPdeSol g1 g2 K0 (effectiveCentralPotential V 1) t (r t) := fun t ↦ by
    have hg1_d : deriv g1 = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
    have hg2_d : deriv g2 = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
    rw [isOneDQfiPdeSol_iff, show deriv (K0 t) (r t) =
      2 * deriv (effectiveCentralPotential V 1 t) (r t) from deriv_const_mul_field (2 : ℝ)]
    exact ⟨by simp [g1, g2, Function.iterate_succ, hg1_d, hg2_d],
      by rw [deriv_const]; simp [g1, g2, hg1_d]⟩
  refine ⟨hpol, h2d, polarCentralSol_isNewtonianSol_effective hpol (fun t _ ↦ hVr t), hpde,
    fun t ↦ ?_⟩
  rw [oneDQfi_def, deriv_const]; simp [g1, g2, K0, r, effectiveCentralPotential_def, V]; norm_num

end Witness

end Papers.arxiv_2111_08624
