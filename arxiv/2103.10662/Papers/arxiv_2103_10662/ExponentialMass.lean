module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Achal Vinod, "Ermakov-Pinney
   equation for time-varying mass systems", arXiv:2103.10662 (v3),
   https://arxiv.org/abs/2103.10662. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_10662.Basic
public import Papers.arxiv_2103_10662.Constraints
public import Papers.arxiv_2103_10662.ModifiedEP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 4: Quartic Ansatz, Exponential Mass Solution, and Figure 1

Formalization of Sections 4–5 and Figure 1 (Eqs. `(4.1)`–`(4.7)`, Errata 2 and 3, full joint
non-vacuity across Sections 2–4, and the Figure 1 exponential-mass parameter family) of
Bijan Bagchi and Achal Vinod, *Ermakov-Pinney equation for time-varying mass systems*,
`arXiv:2103.10662v3`, proved under standard Lean axioms.

## Main declarations

* `IsComplexDampedOscSol`, `quarticTau_ode_iff_at`, `isModifiedErmakovSol_quartic_iff`,
  `complex_quarticTau_ode_iff_at`, `polar_damped_ode_at_iff`,
  `isComplexDampedOscSol_polar_iff`: reduction of `(3.5)` under the quartic ansatz `(4.1)`
  (`τ = τ₀ σ^4`), polar form `(4.2)`, and equivalence with repaired `(4.3)`–`(4.4)`.
* `hasDerivAt_madelungAngularMomentum`, `deriv_madelungAngularMomentum_eq_zero`,
  `madelungAngularMomentum_const`: conservation of `m ξ^2 η'` from `(4.4)`.
* `polarRealPart_literal_counterexample`: global positive witness refuting literal `(4.3)`
  (`main.tex:234`) while satisfying `(4.1)`, `(4.2)`, `(4.4)`, repaired `(4.3)`, `(3.5)`,
  and `(3.10)`.
* `isModifiedErmakovSol_expMass_iff`, `tau0_sign_invariant`, `tau_sigma_sign_sensitive`,
  `tau_sigma_sign_sensitive_witness`: exponential-mass solution `(4.5)`–`(4.7)` and Erratum 3.
* `expMass`, `expSigma`, `expTau0`, `expTau`, `expAlpha`, `expDelta`, `expField`, `expGamma`,
  `expEpsilon`, `expMass_joint_system`, `expMass_concrete_nonvacuity`: full joint solution
  across `(2.4)`, `(2.8)`–`(2.13)`, `(3.1)`–`(3.3)`, `(3.5)`, `(3.6)`, `(3.10)`,
  and `(4.5)`–`(4.7)`.
* `fig1MassParam`, `fig1_boundary_one_tenth`, `fig1_decay_branch`, `fig1_curve_ordering`:
  verification of the Figure 1 (`images/massfunction1.jpg`) parameter family.

## Source correspondence

- `main.tex:224-237` (Eqs. `(4.1)`–`(4.4)`): quartic coupling ansatz and polar representation.
- `main.tex:239-251` (Eqs. `(4.5)`–`(4.7)`): exponential mass profile and coefficient behaviors.
- `main.tex:254-266` and `images/massfunction1.jpg` (Figure 1, Section 5): parameter sweep at
  `τ₀ = 0.01` for `ω ∈ {0.1, 0.3, 0.5, 0.7, 0.9}` and summary.

## Formalization Notes

- `main.tex:234` (Eq. `(4.3)`): omits the factor `ξ` multiplying `(Ω² - η'^2)`; formalized in
  `polarRealPart_literal_counterexample` and repaired in `polar_damped_ode_at_iff`.
- `main.tex:251`: states that `τ` is insensitive to the sign of `q`; while `τ₀(-q) = τ₀(q)`
  (`tau0_sign_invariant`), `τ(σ_q(t)) = (ω^2 - q^2 / 4) e^{2 q t}` depends on the sign of `q`
  (`tau_sigma_sign_sensitive`).
-/

public section

namespace Papers.arxiv_2103_10662

open MeasureTheory Complex Filter
open scoped SchwartzMap Topology

/-! ### 1. Quartic Ansatz `(4.1)` and Complex Polar Representation `(4.2)`–`(4.4)` -/

/-- Complex linear damped oscillator ODE `(4.1)`–`(4.2)` with effective squared frequency `Ω2`:
`σ'' + (m' / m) σ' + Ω2 σ = 0`. -/
@[expose] def IsComplexDampedOscSol (Ω2 : ℝ) (m : ℝ → ℝ) (σ : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, m t ≠ 0 ∧ DifferentiableAt ℝ m t ∧
    DifferentiableAt ℝ σ t ∧ DifferentiableAt ℝ (deriv σ) t ∧
    deriv (deriv σ) t + ((deriv m t / m t : ℝ) : ℂ) * deriv σ t + (Ω2 : ℂ) * σ t = 0

/-- Definitional unfolding of `IsComplexDampedOscSol`. -/
theorem isComplexDampedOscSol_def (Ω2 : ℝ) (m : ℝ → ℝ) (σ : ℝ → ℂ) :
    IsComplexDampedOscSol Ω2 m σ = (∀ t : ℝ, m t ≠ 0 ∧ DifferentiableAt ℝ m t ∧
      DifferentiableAt ℝ σ t ∧ DifferentiableAt ℝ (deriv σ) t ∧
      deriv (deriv σ) t + ((deriv m t / m t : ℝ) : ℂ) * deriv σ t + (Ω2 : ℂ) * σ t = 0) :=
  rfl

/-- Pointwise characterization of `IsComplexDampedOscSol`. -/
@[simp, grind =]
theorem isComplexDampedOscSol_iff {Ω2 : ℝ} {m : ℝ → ℝ} {σ : ℝ → ℂ} :
    IsComplexDampedOscSol Ω2 m σ ↔ ∀ t : ℝ, m t ≠ 0 ∧ DifferentiableAt ℝ m t ∧
      DifferentiableAt ℝ σ t ∧ DifferentiableAt ℝ (deriv σ) t ∧
      deriv (deriv σ) t + ((deriv m t / m t : ℝ) : ℂ) * deriv σ t + (Ω2 : ℂ) * σ t = 0 :=
  Iff.rfl

/-- Pointwise reduction of `(3.5)` under the quartic ansatz `τ(u) = τ₀ u^4` (`(4.1)`):
for `σ(t) ≠ 0`, `(3.5)` is equivalent to `σ'' + (m' / m) σ' + (ω^2 - τ₀) σ = 0`. -/
theorem quarticTau_ode_iff_at {ω τ₀ : ℝ} {m σ : ℝ → ℝ} {t : ℝ} (hσ : σ t ≠ 0) :
    deriv (deriv σ) t + ω ^ 2 * σ t + (deriv m t / m t) * deriv σ t = (τ₀ * σ t ^ 4) / σ t ^ 3 ↔
      deriv (deriv σ) t + (deriv m t / m t) * deriv σ t + (ω ^ 2 - τ₀) * σ t = 0 := by
  have hdiv : τ₀ * σ t ^ 4 / σ t ^ 3 = τ₀ * σ t := by field_simp [hσ]
  rw [hdiv]
  constructor <;> intro h <;> linarith

/-- Global equivalence between `IsModifiedErmakovSol ω m (fun t ↦ τ₀ * σ t ^ 4) σ` and the
linear damped oscillator `σ'' + (m' / m) σ' + (ω^2 - τ₀) σ = 0`. -/
theorem isModifiedErmakovSol_quartic_iff (ω τ₀ : ℝ) (m σ : ℝ → ℝ) :
    IsModifiedErmakovSol ω m (fun t ↦ τ₀ * σ t ^ 4) σ ↔
      ∀ t : ℝ, m t ≠ 0 ∧ σ t ≠ 0 ∧
        DifferentiableAt ℝ m t ∧ DifferentiableAt ℝ σ t ∧ DifferentiableAt ℝ (deriv σ) t ∧
        deriv (deriv σ) t + (deriv m t / m t) * deriv σ t + (ω ^ 2 - τ₀) * σ t = 0 := by
  rw [isModifiedErmakovSol_iff]
  refine forall_congr' fun t ↦ ?_
  constructor
  · rintro ⟨hm, hσ, hmd, hσd, hσ'd, hode⟩
    exact ⟨hm, hσ, hmd, hσd, hσ'd, (quarticTau_ode_iff_at hσ).mp hode⟩
  · rintro ⟨hm, hσ, hmd, hσd, hσ'd, hode⟩
    exact ⟨hm, hσ, hmd, hσd, hσ'd, (quarticTau_ode_iff_at hσ).mpr hode⟩

/-- Complex pointwise reduction of `(3.5)` under `τ(u) = τ₀ u^4` when `σ(t) ≠ 0`. -/
theorem complex_quarticTau_ode_iff_at {ω τ₀ : ℝ} {m : ℝ → ℝ} {σ : ℝ → ℂ} {t : ℝ}
    (hσ : σ t ≠ 0) :
    deriv (deriv σ) t + (ω ^ 2 : ℂ) * σ t + ((deriv m t / m t : ℝ) : ℂ) * deriv σ t =
        ((τ₀ : ℂ) * σ t ^ 4) / σ t ^ 3 ↔
      deriv (deriv σ) t + ((deriv m t / m t : ℝ) : ℂ) * deriv σ t +
        ((ω ^ 2 - τ₀ : ℝ) : ℂ) * σ t = 0 := by
  have hdiv : ((τ₀ : ℂ) * σ t ^ 4) / σ t ^ 3 = (τ₀ : ℂ) * σ t := by field_simp [hσ]
  rw [hdiv]
  push_cast
  constructor <;> intro h <;> linear_combination h

private theorem hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_polar {ξ η : ℝ → ℝ} {t : ℝ}
    (hξ : DifferentiableAt ℝ ξ t) (hη : DifferentiableAt ℝ η t) :
    HasDerivAt (fun s : ℝ ↦ (ξ s : ℂ) * Complex.exp (I * (η s : ℂ)))
      ((((deriv ξ t : ℝ) : ℂ) + I * (ξ t : ℂ) * ((deriv η t : ℝ) : ℂ)) *
        Complex.exp (I * (η t : ℂ))) t := by
  have hξc := hasDerivAt_ofReal_comp hξ.hasDerivAt
  have hηc := hasDerivAt_ofReal_comp hη.hasDerivAt
  refine (hξc.mul (hηc.const_mul I).cexp).congr_deriv ?_
  ring

private theorem hasDerivAt_deriv_polar {ξ η : ℝ → ℝ} {t : ℝ}
    (hξ : Differentiable ℝ ξ) (hξ' : DifferentiableAt ℝ (deriv ξ) t)
    (hη : Differentiable ℝ η) (hη' : DifferentiableAt ℝ (deriv η) t) :
    HasDerivAt (deriv (fun s : ℝ ↦ (ξ s : ℂ) * Complex.exp (I * (η s : ℂ))))
      ((((deriv (deriv ξ) t - deriv η t ^ 2 * ξ t : ℝ) : ℂ) +
          I * ((2 * deriv ξ t * deriv η t + ξ t * deriv (deriv η) t : ℝ) : ℂ)) *
        Complex.exp (I * (η t : ℂ))) t := by
  have hderiv_eq : deriv (fun s : ℝ ↦ (ξ s : ℂ) * Complex.exp (I * (η s : ℂ))) =
      fun s : ℝ ↦ (((deriv ξ s : ℝ) : ℂ) + I * (ξ s : ℂ) * ((deriv η s : ℝ) : ℂ)) *
        Complex.exp (I * (η s : ℂ)) :=
    funext fun s ↦ (hasDerivAt_polar (hξ s) (hη s)).deriv
  rw [hderiv_eq]
  have hξc := hasDerivAt_ofReal_comp (hξ t).hasDerivAt
  have hξ'c := hasDerivAt_ofReal_comp hξ'.hasDerivAt
  have hηc := hasDerivAt_ofReal_comp (hη t).hasDerivAt
  have hη'c := hasDerivAt_ofReal_comp hη'.hasDerivAt
  have hp : HasDerivAt (fun s : ℝ ↦ I * (ξ s : ℂ) * ((deriv η s : ℝ) : ℂ))
      (I * (((deriv ξ t : ℝ) : ℂ) * ((deriv η t : ℝ) : ℂ) +
        (ξ t : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ))) t := by
    refine ((hξc.mul hη'c).const_mul I).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [mul_assoc])
  have hpre : HasDerivAt
      (fun s : ℝ ↦ ((deriv ξ s : ℝ) : ℂ) + I * (ξ s : ℂ) * ((deriv η s : ℝ) : ℂ))
      (((deriv (deriv ξ) t : ℝ) : ℂ) +
        I * (((deriv ξ t : ℝ) : ℂ) * ((deriv η t : ℝ) : ℂ) +
          (ξ t : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ))) t :=
    hξ'c.add hp
  refine (hpre.mul (hηc.const_mul I).cexp).congr_deriv ?_
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Pointwise polar equivalence for `(4.2)`–`(4.4)`: for twice-differentiable `ξ, η : ℝ → ℝ`,
`σ(t) = ξ(t) e^{i η(t)}` satisfies `σ'' + (m' / m) σ' + Ω2 σ = 0` at `t` iff the **repaired**
real equation `(4.3)` (`ξ'' + (m' / m) ξ' + (Ω2 - (η')^2) ξ = 0`) and imaginary equation
`(4.4)` (`2 ξ' η' + ξ (η'' + (m' / m) η') = 0`) hold at `t`. -/
theorem polar_damped_ode_at_iff {Ω2 : ℝ} {m ξ η : ℝ → ℝ} {t : ℝ}
    (hξ : Differentiable ℝ ξ) (hξ' : DifferentiableAt ℝ (deriv ξ) t)
    (hη : Differentiable ℝ η) (hη' : DifferentiableAt ℝ (deriv η) t) :
    let σ : ℝ → ℂ := fun s ↦ (ξ s : ℂ) * Complex.exp (I * (η s : ℂ))
    deriv (deriv σ) t + ((deriv m t / m t : ℝ) : ℂ) * deriv σ t + (Ω2 : ℂ) * σ t = 0 ↔
      (deriv (deriv ξ) t + (deriv m t / m t) * deriv ξ t +
          (Ω2 - deriv η t ^ 2) * ξ t = 0) ∧
        (2 * deriv ξ t * deriv η t +
          ξ t * (deriv (deriv η) t + (deriv m t / m t) * deriv η t) = 0) := by
  intro σ
  have hd1 := (hasDerivAt_polar (hξ t) (hη t)).deriv
  have hd2 := (hasDerivAt_deriv_polar hξ hξ' hη hη').deriv
  let R : ℝ := deriv (deriv ξ) t + (deriv m t / m t) * deriv ξ t + (Ω2 - deriv η t ^ 2) * ξ t
  let J : ℝ :=
    2 * deriv ξ t * deriv η t + ξ t * (deriv (deriv η) t + (deriv m t / m t) * deriv η t)
  have hcomb :
      deriv (deriv σ) t + ((deriv m t / m t : ℝ) : ℂ) * deriv σ t + (Ω2 : ℂ) * σ t =
        ((R : ℂ) + I * (J : ℂ)) * Complex.exp (I * (η t : ℂ)) := by
    dsimp only [σ, R, J]
    rw [hd2, hd1]
    push_cast
    ring
  rw [hcomb, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      one_mul, Complex.ofReal_re, zero_mul, zero_add, Complex.zero_im] at him
    exact ⟨by simpa [R] using hre, by simpa [J] using him⟩
  · rintro ⟨hR, hJ⟩; dsimp only [R, J]; rw [hR, hJ]; simp

/-- Global polar equivalence for `IsComplexDampedOscSol (ω ^ 2 - τ₀) m σ` (`(4.1)`–`(4.4)`). -/
theorem isComplexDampedOscSol_polar_iff {ω τ₀ : ℝ} {m ξ η : ℝ → ℝ}
    (hm_ne : ∀ t : ℝ, m t ≠ 0) (hm_diff : Differentiable ℝ m)
    (hξ : Differentiable ℝ ξ) (hξ' : Differentiable ℝ (deriv ξ))
    (hη : Differentiable ℝ η) (hη' : Differentiable ℝ (deriv η)) :
    IsComplexDampedOscSol (ω ^ 2 - τ₀) m
        (fun t ↦ (ξ t : ℂ) * Complex.exp (I * (η t : ℂ))) ↔
      (∀ t : ℝ, deriv (deriv ξ) t + (deriv m t / m t) * deriv ξ t +
          ((ω ^ 2 - τ₀) - deriv η t ^ 2) * ξ t = 0) ∧
        (∀ t : ℝ, 2 * deriv ξ t * deriv η t +
          ξ t * (deriv (deriv η) t + (deriv m t / m t) * deriv η t) = 0) := by
  rw [isComplexDampedOscSol_iff]
  constructor
  · intro h
    exact ⟨fun t ↦ ((polar_damped_ode_at_iff hξ (hξ' t) hη (hη' t)).mp (h t).2.2.2.2).1,
      fun t ↦ ((polar_damped_ode_at_iff hξ (hξ' t) hη (hη' t)).mp (h t).2.2.2.2).2⟩
  · rintro ⟨h43, h44⟩ t
    exact ⟨hm_ne t, hm_diff t, (hasDerivAt_polar (hξ t) (hη t)).differentiableAt,
      (hasDerivAt_deriv_polar hξ (hξ' t) hη (hη' t)).differentiableAt,
      (polar_damped_ode_at_iff hξ (hξ' t) hη (hη' t)).mpr ⟨h43 t, h44 t⟩⟩

/-- Madelung angular-momentum conservation from `(4.4)`: if `m`, `ξ`, and `η'` are
differentiable at `t` with `m(t) ≠ 0` and `(4.4)` holds at `t`, then
`HasDerivAt (fun s ↦ m s * ξ s ^ 2 * deriv η s) 0 t`. -/
theorem hasDerivAt_madelungAngularMomentum {m ξ η : ℝ → ℝ} {t : ℝ}
    (hm : DifferentiableAt ℝ m t) (hξ : DifferentiableAt ℝ ξ t)
    (hη' : DifferentiableAt ℝ (deriv η) t) (hm_ne : m t ≠ 0)
    (h44 : 2 * deriv ξ t * deriv η t +
      ξ t * (deriv (deriv η) t + (deriv m t / m t) * deriv η t) = 0) :
    HasDerivAt (fun s ↦ m s * ξ s ^ 2 * deriv η s) 0 t := by
  have hξ2 : HasDerivAt (fun s ↦ ξ s ^ 2) (2 * ξ t * deriv ξ t) t := by
    simpa [pow_one, mul_assoc] using hξ.hasDerivAt.fun_pow 2
  refine ((hm.hasDerivAt.mul hξ2).mul hη'.hasDerivAt).congr_deriv ?_
  simp only [Pi.mul_apply]
  have hid :
      (deriv m t * ξ t ^ 2 + m t * (2 * ξ t * deriv ξ t)) * deriv η t +
          (m t * ξ t ^ 2) * deriv (deriv η) t =
        m t * ξ t *
          (2 * deriv ξ t * deriv η t +
            ξ t * (deriv (deriv η) t + (deriv m t / m t) * deriv η t)) := by
    field_simp [hm_ne]
    ring
  rw [hid, h44, mul_zero]

/-- Derivative form of Madelung angular-momentum conservation from `(4.4)`. -/
theorem deriv_madelungAngularMomentum_eq_zero {m ξ η : ℝ → ℝ} {t : ℝ}
    (hm : DifferentiableAt ℝ m t) (hξ : DifferentiableAt ℝ ξ t)
    (hη' : DifferentiableAt ℝ (deriv η) t) (hm_ne : m t ≠ 0)
    (h44 : 2 * deriv ξ t * deriv η t +
      ξ t * (deriv (deriv η) t + (deriv m t / m t) * deriv η t) = 0) :
    deriv (fun s ↦ m s * ξ s ^ 2 * deriv η s) t = 0 :=
  (hasDerivAt_madelungAngularMomentum hm hξ hη' hm_ne h44).deriv

/-- Global conservation of Madelung angular momentum `m(t) ξ(t)^2 η'(t)` under `(4.4)`. -/
theorem madelungAngularMomentum_const {m ξ η : ℝ → ℝ}
    (hm : Differentiable ℝ m) (hξ : Differentiable ℝ ξ)
    (hη' : Differentiable ℝ (deriv η)) (hm_ne : ∀ t : ℝ, m t ≠ 0)
    (h44 : ∀ t : ℝ, 2 * deriv ξ t * deriv η t +
      ξ t * (deriv (deriv η) t + (deriv m t / m t) * deriv η t) = 0)
    (t t₀ : ℝ) :
    m t * ξ t ^ 2 * deriv η t = m t₀ * ξ t₀ ^ 2 * deriv η t₀ :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_madelungAngularMomentum (hm s) (hξ s) (hη' s) (hm_ne s)
      (h44 s)).differentiableAt)
    (fun s ↦ deriv_madelungAngularMomentum_eq_zero (hm s) (hξ s) (hη' s) (hm_ne s) (h44 s))
    t t₀

private theorem hasDerivAt_exp_linear (c a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.exp (a * s)) (c * a * Real.exp (a * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  exact ((hlin.exp).const_mul c).congr_deriv (by ring)

/-- **Erratum 2 (`main.tex:234`, Eq. `(4.3)`)**: the literal equation `(4.3)` omits the factor
`ξ` multiplying `(Ω² - η'^2)`. For `m(t) = e^{-2t}`, `ξ(t) = 2 e^t > 0`, `η(t) = 0`, `ω = 2`,
and `τ₀ = 3 > 0` (`Ω² = ω^2 - τ₀ = 1`), all of `(4.1)`, `(4.2)`, `(4.4)`, repaired `(4.3)`,
`IsModifiedErmakovSol`, and compatibility `(3.10)` hold globally, whereas the literal `(4.3)`
LHS evaluates to `-1 ≠ 0` at `t = 0`. -/
theorem polarRealPart_literal_counterexample :
    let m : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
    let ξ : ℝ → ℝ := fun t ↦ 2 * Real.exp t
    let η : ℝ → ℝ := fun _ ↦ 0
    let ω : ℝ := 2
    let τ₀ : ℝ := 3
    let Ω2 : ℝ := ω ^ 2 - τ₀
    let σℂ : ℝ → ℂ := fun t ↦ (ξ t : ℂ) * Complex.exp (I * (η t : ℂ))
    0 < τ₀ ∧
      (∀ t : ℝ, 0 < ξ t) ∧
      (∀ t : ℝ, deriv (deriv ξ) t + (deriv m t / m t) * deriv ξ t +
        (Ω2 - deriv η t ^ 2) * ξ t = 0) ∧
      (∀ t : ℝ, 2 * deriv ξ t * deriv η t +
        ξ t * (deriv (deriv η) t + (deriv m t / m t) * deriv η t) = 0) ∧
      IsComplexDampedOscSol Ω2 m σℂ ∧
      (∀ t : ℝ, σℂ t ≠ 0 ∧
        deriv (deriv σℂ) t + (ω ^ 2 : ℂ) * σℂ t +
          ((deriv m t / m t : ℝ) : ℂ) * deriv σℂ t = ((τ₀ : ℂ) * σℂ t ^ 4) / σℂ t ^ 3) ∧
      IsModifiedErmakovSol ω m (fun t ↦ τ₀ * ξ t ^ 4) ξ ∧
      (∀ t : ℝ, deriv (fun u ↦ τ₀ * u ^ 4) (ξ t) +
        2 * (deriv m t / (m t * deriv ξ t)) * (τ₀ * ξ t ^ 4) = 0) ∧
      (∀ t : ℝ, m t ^ 2 * (τ₀ * ξ t ^ 4) = m 0 ^ 2 * (τ₀ * ξ 0 ^ 4)) ∧
      deriv (deriv ξ) 0 + (deriv m 0 / m 0) * deriv ξ 0 + (Ω2 - deriv η 0 ^ 2) = -1 ∧
      deriv (deriv ξ) 0 + (deriv m 0 / m 0) * deriv ξ 0 + (Ω2 - deriv η 0 ^ 2) ≠ 0 := by
  intro m ξ η ω τ₀ Ω2 σℂ
  have hm_d : ∀ t : ℝ, HasDerivAt m (-2 * Real.exp (-2 * t)) t := fun t ↦ by
    simpa [m, mul_assoc] using hasDerivAt_exp_linear 1 (-2) t
  have hm_deriv : deriv m = fun t ↦ -2 * Real.exp (-2 * t) := funext fun t ↦ (hm_d t).deriv
  have hξ_d : ∀ t : ℝ, HasDerivAt ξ (2 * Real.exp t) t := fun t ↦
    (Real.hasDerivAt_exp t).const_mul 2
  have hξ_deriv : deriv ξ = ξ := funext fun t ↦ (hξ_d t).deriv
  have hξ_d2 : ∀ t : ℝ, HasDerivAt (deriv ξ) (2 * Real.exp t) t := fun t ↦ by
    rw [hξ_deriv]; exact hξ_d t
  have hη_deriv : deriv η = fun _ ↦ 0 := funext fun t ↦ deriv_const t 0
  have hm_ne : ∀ t : ℝ, m t ≠ 0 := fun t ↦ Real.exp_ne_zero _
  have hm_diff : Differentiable ℝ m := fun t ↦ (hm_d t).differentiableAt
  have hξ_diff : Differentiable ℝ ξ := fun t ↦ (hξ_d t).differentiableAt
  have hξ'_diff : Differentiable ℝ (deriv ξ) := fun t ↦ (hξ_d2 t).differentiableAt
  have h43 : ∀ t : ℝ, deriv (deriv ξ) t + (deriv m t / m t) * deriv ξ t +
      (Ω2 - deriv η t ^ 2) * ξ t = 0 := fun t ↦ by
    rw [(hξ_d2 t).deriv, hm_deriv, hξ_deriv, hη_deriv]
    dsimp only [m, ξ, Ω2, ω, τ₀]; field_simp [Real.exp_ne_zero (-2 * t)]; ring
  have h44 : ∀ t : ℝ, 2 * deriv ξ t * deriv η t +
      ξ t * (deriv (deriv η) t + (deriv m t / m t) * deriv η t) = 0 := fun t ↦ by
    rw [hη_deriv, deriv_const]; ring
  have hcomplex_osc : IsComplexDampedOscSol Ω2 m σℂ :=
    (isComplexDampedOscSol_polar_iff hm_ne hm_diff hξ_diff hξ'_diff (differentiable_const 0)
      (by rw [hη_deriv]; exact differentiable_const 0)).mpr ⟨h43, h44⟩
  have hcomplex_ep : ∀ t : ℝ, σℂ t ≠ 0 ∧
      deriv (deriv σℂ) t + (ω ^ 2 : ℂ) * σℂ t +
        ((deriv m t / m t : ℝ) : ℂ) * deriv σℂ t = ((τ₀ : ℂ) * σℂ t ^ 4) / σℂ t ^ 3 := fun t ↦
    have hσ_ne : σℂ t ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (Real.exp_ne_zero t)))
      (Complex.exp_ne_zero _)
    ⟨hσ_ne, (complex_quarticTau_ode_iff_at hσ_ne).mpr
      ((isComplexDampedOscSol_iff.mp hcomplex_osc) t).2.2.2.2⟩
  have hreal_ep : IsModifiedErmakovSol ω m (fun t ↦ τ₀ * ξ t ^ 4) ξ :=
    (isModifiedErmakovSol_quartic_iff _ _ _ _).mpr fun t ↦
      ⟨hm_ne t, (mul_pos two_pos (Real.exp_pos t)).ne', hm_diff t, hξ_diff t, hξ'_diff t,
        by simpa [hη_deriv, Ω2] using h43 t⟩
  have h310 : ∀ t : ℝ, deriv (fun u ↦ τ₀ * u ^ 4) (ξ t) +
      2 * (deriv m t / (m t * deriv ξ t)) * (τ₀ * ξ t ^ 4) = 0 := fun t ↦ by
    have hτd : HasDerivAt (fun u : ℝ ↦ τ₀ * u ^ 4) (τ₀ * (4 * ξ t ^ 3)) (ξ t) :=
      ((hasDerivAt_pow 4 (ξ t)).const_mul τ₀).congr_deriv (by ring)
    rw [hτd.deriv, hm_deriv, hξ_deriv]
    dsimp only [m, ξ]; field_simp [Real.exp_ne_zero (-2 * t), Real.exp_ne_zero t]; ring
  have hcons : ∀ t : ℝ, m t ^ 2 * (τ₀ * ξ t ^ 4) = m 0 ^ 2 * (τ₀ * ξ 0 ^ 4) := fun t ↦ by
    dsimp only [m, ξ]
    have h12 : Real.exp (-2 * t) ^ 2 * Real.exp t ^ 4 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        show (2 : ℕ) * (-2 * t) + (4 : ℕ) * t = 0 by norm_num; ring, Real.exp_zero]
    rw [show Real.exp (-2 * t) ^ 2 * (τ₀ * (2 * Real.exp t) ^ 4) =
      16 * τ₀ * (Real.exp (-2 * t) ^ 2 * Real.exp t ^ 4) by ring, h12]; norm_num
  have hfail :
      deriv (deriv ξ) 0 + (deriv m 0 / m 0) * deriv ξ 0 + (Ω2 - deriv η 0 ^ 2) = -1 := by
    rw [(hξ_d2 0).deriv, hm_deriv, hξ_deriv, hη_deriv]
    dsimp only [m, ξ, Ω2, ω, τ₀]; norm_num
  exact ⟨by norm_num, fun t ↦ mul_pos two_pos (Real.exp_pos t), h43, h44, hcomplex_osc,
    hcomplex_ep, hreal_ep, h310, hcons, hfail, by rw [hfail]; norm_num⟩

/-! ### 2. Exponential Mass Solution `(4.5)`–`(4.7)`, Erratum 3, and Full Joint System -/

/-- Exponential mass profile `(4.5)`: `m(t) = m₀ e^{-q t}`. -/
@[expose] noncomputable def expMass (m₀ q t : ℝ) : ℝ := m₀ * Real.exp (-q * t)

/-- Definitional unfolding of `expMass`. -/
theorem expMass_def (m₀ q : ℝ) : expMass m₀ q = fun t ↦ m₀ * Real.exp (-q * t) := rfl

/-- Pointwise evaluation of `expMass`. -/
@[simp, grind =]
theorem expMass_apply (m₀ q t : ℝ) : expMass m₀ q t = m₀ * Real.exp (-q * t) := rfl

/-- Exponential auxiliary solution `(4.6)`: `σ(t) = e^{q t / 2}`. -/
@[expose] noncomputable def expSigma (q t : ℝ) : ℝ := Real.exp (q * t / 2)

/-- Definitional unfolding of `expSigma`. -/
theorem expSigma_def (q : ℝ) : expSigma q = fun t ↦ Real.exp (q * t / 2) := rfl

/-- Pointwise evaluation of `expSigma`. -/
@[simp, grind =]
theorem expSigma_apply (q t : ℝ) : expSigma q t = Real.exp (q * t / 2) := rfl

/-- Quartic coupling constant `(4.7)`: `τ₀ = ω^2 - q^2 / 4`. -/
@[expose] noncomputable def expTau0 (ω q : ℝ) : ℝ := ω ^ 2 - q ^ 2 / 4

/-- Definitional unfolding of `expTau0`. -/
theorem expTau0_def (ω q : ℝ) : expTau0 ω q = ω ^ 2 - q ^ 2 / 4 := rfl

/-- Quartic coupling function `(4.1)` for the exponential-mass family:
`τ(u) = (ω^2 - q^2 / 4) u^4`. -/
@[expose] noncomputable def expTau (ω q u : ℝ) : ℝ := (ω ^ 2 - q ^ 2 / 4) * u ^ 4

/-- Definitional unfolding of `expTau`. -/
theorem expTau_def (ω q : ℝ) : expTau ω q = fun u ↦ (ω ^ 2 - q ^ 2 / 4) * u ^ 4 := rfl

/-- Pointwise evaluation of `expTau`. -/
@[simp, grind =]
theorem expTau_apply (ω q u : ℝ) : expTau ω q u = (ω ^ 2 - q ^ 2 / 4) * u ^ 4 := rfl

/-- Invariant coefficient `α(t) = σ(t)^2 = e^{q t}`. -/
@[expose] noncomputable def expAlpha (q t : ℝ) : ℝ := Real.exp (q * t)

/-- Definitional unfolding of `expAlpha`. -/
theorem expAlpha_def (q : ℝ) : expAlpha q = fun t ↦ Real.exp (q * t) := rfl

/-- Pointwise evaluation of `expAlpha`. -/
@[simp, grind =]
theorem expAlpha_apply (q t : ℝ) : expAlpha q t = Real.exp (q * t) := rfl

/-- Constant invariant coefficient `δ(t) = -(m₀ q / 2)` (`main.tex:251`). -/
@[expose] noncomputable def expDelta (m₀ q _t : ℝ) : ℝ := -(m₀ * q / 2)

/-- Definitional unfolding of `expDelta`. -/
theorem expDelta_def (m₀ q : ℝ) : expDelta m₀ q = fun _ ↦ -(m₀ * q / 2) := rfl

/-- Pointwise evaluation of `expDelta`. -/
@[simp, grind =]
theorem expDelta_apply (m₀ q t : ℝ) : expDelta m₀ q t = -(m₀ * q / 2) := rfl

/-- Decaying electric field `E(t) = E₀ e^{-q t / 2}` (`main.tex:251`). -/
@[expose] noncomputable def expField (E₀ q t : ℝ) : ℝ := E₀ * Real.exp (-q * t / 2)

/-- Definitional unfolding of `expField`. -/
theorem expField_def (E₀ q : ℝ) : expField E₀ q = fun t ↦ E₀ * Real.exp (-q * t / 2) := rfl

/-- Pointwise evaluation of `expField`. -/
@[simp, grind =]
theorem expField_apply (E₀ q t : ℝ) : expField E₀ q t = E₀ * Real.exp (-q * t / 2) := rfl

/-- Decaying invariant coefficient `γ(t) = 2 m₀ E₀ e^{-q t / 2}` (`main.tex:251`). -/
@[expose] noncomputable def expGamma (m₀ E₀ q t : ℝ) : ℝ := 2 * m₀ * E₀ * Real.exp (-q * t / 2)

/-- Definitional unfolding of `expGamma`. -/
theorem expGamma_def (m₀ E₀ q : ℝ) :
    expGamma m₀ E₀ q = fun t ↦ 2 * m₀ * E₀ * Real.exp (-q * t / 2) := rfl

/-- Pointwise evaluation of `expGamma`. -/
@[simp, grind =]
theorem expGamma_apply (m₀ E₀ q t : ℝ) :
    expGamma m₀ E₀ q t = 2 * m₀ * E₀ * Real.exp (-q * t / 2) := rfl

/-- Invariant coefficient `ε(t) = m₀^2 ω^2 e^{-q t}`. -/
@[expose] noncomputable def expEpsilon (m₀ ω q t : ℝ) : ℝ := m₀ ^ 2 * ω ^ 2 * Real.exp (-q * t)

/-- Definitional unfolding of `expEpsilon`. -/
theorem expEpsilon_def (m₀ ω q : ℝ) :
    expEpsilon m₀ ω q = fun t ↦ m₀ ^ 2 * ω ^ 2 * Real.exp (-q * t) := rfl

/-- Pointwise evaluation of `expEpsilon`. -/
@[simp, grind =]
theorem expEpsilon_apply (m₀ ω q t : ℝ) :
    expEpsilon m₀ ω q t = m₀ ^ 2 * ω ^ 2 * Real.exp (-q * t) := rfl

private theorem hasDerivAt_expSigma (q t : ℝ) :
    HasDerivAt (expSigma q) ((q / 2) * expSigma q t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ q * s / 2) (q / 2) t := by
    simpa [mul_div_assoc] using ((hasDerivAt_id' t).const_mul q).div_const 2
  exact hlin.exp.congr_deriv (by rw [expSigma_apply]; ring)

/-- Characterization `(4.7)`: for `m(t) = m₀ e^{-q t}` (`m₀ ≠ 0`) and `σ(t) = e^{q t / 2}`,
`σ` solves `(3.5)` with `τ(u) = τ₀ u^4` iff `τ₀ = ω^2 - q^2 / 4`. -/
theorem isModifiedErmakovSol_expMass_iff {ω τ₀ m₀ q : ℝ} (hm₀ : m₀ ≠ 0) :
    IsModifiedErmakovSol ω (fun t ↦ m₀ * Real.exp (-q * t))
        (fun t ↦ τ₀ * Real.exp (q * t / 2) ^ 4) (fun t ↦ Real.exp (q * t / 2)) ↔
      τ₀ = ω ^ 2 - q ^ 2 / 4 := by
  let m : ℝ → ℝ := fun t ↦ m₀ * Real.exp (-q * t)
  have hm_d : ∀ t : ℝ, HasDerivAt m (-q * m t) t := fun t ↦ by
    simpa [m, mul_assoc, mul_comm, mul_left_comm] using hasDerivAt_exp_linear m₀ (-q) t
  have hσ_d := hasDerivAt_expSigma q
  have hσ_deriv : deriv (expSigma q) = fun t ↦ (q / 2) * expSigma q t :=
    funext fun t ↦ (hσ_d t).deriv
  have hσ_d2 : ∀ t : ℝ, HasDerivAt (deriv (expSigma q)) ((q / 2) ^ 2 * expSigma q t) t :=
    fun t ↦ by rw [hσ_deriv]; exact ((hσ_d t).const_mul (q / 2)).congr_deriv (by ring)
  change IsModifiedErmakovSol ω m (fun t ↦ τ₀ * expSigma q t ^ 4) (expSigma q) ↔ _
  rw [isModifiedErmakovSol_quartic_iff]
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, hode⟩ := h 0
    rw [(hσ_d2 0).deriv, (hm_d 0).deriv, (hσ_d 0).deriv] at hode
    have hm0 : m 0 ≠ 0 := mul_ne_zero hm₀ (Real.exp_ne_zero _)
    have h1 : -q * m 0 / m 0 = -q := by field_simp [hm0]
    rw [h1] at hode
    have hfac : (ω ^ 2 - q ^ 2 / 4 - τ₀) * expSigma q 0 = 0 := by linear_combination hode
    linarith [(mul_eq_zero.mp hfac).resolve_right (Real.exp_ne_zero _)]
  · intro hτ₀ t
    refine ⟨mul_ne_zero hm₀ (Real.exp_ne_zero _), Real.exp_ne_zero _, (hm_d t).differentiableAt,
      (hσ_d t).differentiableAt, (hσ_d2 t).differentiableAt, ?_⟩
    rw [(hσ_d2 t).deriv, (hm_d t).deriv, (hσ_d t).deriv, hτ₀]
    dsimp only [m]; field_simp [hm₀, Real.exp_ne_zero (-q * t)]; ring

/-- **Erratum 3 (true half, `main.tex:251`)**: `τ₀(q) = ω^2 - q^2 / 4` is invariant under
`q ↦ -q`. -/
theorem tau0_sign_invariant (ω q : ℝ) : ω ^ 2 - (-q) ^ 2 / 4 = ω ^ 2 - q ^ 2 / 4 := by ring

/-- General sign-sensitivity of `τ(σ_q(t)) = τ₀ * (e^{q t / 2})^4` under `q ↦ -q`. -/
theorem tau_sigma_mul_sign_sensitive {τ₀ q t : ℝ} (hτ₀ : τ₀ ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    τ₀ * Real.exp (q * t / 2) ^ 4 ≠ τ₀ * Real.exp ((-q) * t / 2) ^ 4 := by
  intro h
  have hexp := mul_left_cancel₀ hτ₀ h
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul] at hexp
  have hqt : q * t = 0 := by linarith [Real.exp_injective hexp]
  rcases mul_eq_zero.mp hqt with rfl | rfl <;> contradiction

/-- **Erratum 3 (refutation, `main.tex:251`)**: although `τ₀(-q) = τ₀(q)`,
`τ(σ_q(t)) = (ω^2 - q^2 / 4) (e^{q t / 2})^4` depends on the sign of `q` whenever `τ₀ ≠ 0`,
`q ≠ 0`, and `t ≠ 0`. -/
theorem tau_sigma_sign_sensitive {ω q t : ℝ}
    (hτ₀ : ω ^ 2 - q ^ 2 / 4 ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    (ω ^ 2 - q ^ 2 / 4) * Real.exp (q * t / 2) ^ 4 ≠
      (ω ^ 2 - (-q) ^ 2 / 4) * Real.exp ((-q) * t / 2) ^ 4 := by
  rw [tau0_sign_invariant]
  exact tau_sigma_mul_sign_sensitive hτ₀ hq ht

/-- Concrete witness of Erratum 3 at `ω = 1, q = 1, t = 1`. -/
theorem tau_sigma_sign_sensitive_witness :
    ((1 : ℝ) ^ 2 - (-1 : ℝ) ^ 2 / 4 = (1 : ℝ) ^ 2 - (1 : ℝ) ^ 2 / 4) ∧
      ((1 : ℝ) ^ 2 - (1 : ℝ) ^ 2 / 4) * Real.exp ((1 : ℝ) * 1 / 2) ^ 4 ≠
        ((1 : ℝ) ^ 2 - (-1 : ℝ) ^ 2 / 4) * Real.exp ((-1 : ℝ) * 1 / 2) ^ 4 :=
  ⟨tau0_sign_invariant 1 1,
    tau_sigma_sign_sensitive (by norm_num) one_ne_zero one_ne_zero⟩

/-- Nonvanishing of `expMass`. -/
theorem expMass_ne_zero {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (q t : ℝ) : expMass m₀ q t ≠ 0 :=
  mul_ne_zero hm₀ (Real.exp_ne_zero _)

/-- Positivity of `expSigma`. -/
theorem expSigma_pos (q t : ℝ) : 0 < expSigma q t := Real.exp_pos _

/-- Nonvanishing of `expAlpha`. -/
theorem expAlpha_ne_zero (q t : ℝ) : expAlpha q t ≠ 0 := Real.exp_ne_zero _

/-- Identity `α(t) = σ(t)^2` for the exponential-mass family. -/
theorem expAlpha_eq_expSigma_sq (q t : ℝ) : expAlpha q t = expSigma q t ^ 2 := by
  rw [expAlpha_apply, expSigma_apply, ← Real.exp_nat_mul]; congr 1; ring

/-- The exponential-mass coefficient family satisfies `IsInvariantCoeffs` (`(2.8)`–`(2.12)`). -/
theorem isInvariantCoeffs_expMass {ω m₀ E₀ q : ℝ} (hm₀ : m₀ ≠ 0) :
    IsInvariantCoeffs ω (expMass m₀ q) (expField E₀ q)
      (expAlpha q) (expGamma m₀ E₀ q) (expDelta m₀ q) (expEpsilon m₀ ω q) := by
  rw [isInvariantCoeffs_iff]
  intro t
  have hα_d : HasDerivAt (expAlpha q) (q * Real.exp (q * t)) t := by
    simpa [expAlpha_def] using hasDerivAt_exp_linear 1 q t
  have hδ_d : HasDerivAt (expDelta m₀ q) 0 t := by
    rw [expDelta_def]; exact hasDerivAt_const t (-(m₀ * q / 2))
  have hε_d : HasDerivAt (expEpsilon m₀ ω q)
      (m₀ ^ 2 * ω ^ 2 * (-q) * Real.exp (-q * t)) t := by
    simpa [expEpsilon_def] using hasDerivAt_exp_linear (m₀ ^ 2 * ω ^ 2) (-q) t
  have hγ_d : HasDerivAt (expGamma m₀ E₀ q)
      (2 * m₀ * E₀ * (-q / 2) * Real.exp (-q * t / 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -q * s / 2) (-q / 2) t := by
      simpa [mul_div_assoc] using ((hasDerivAt_id' t).const_mul (-q)).div_const 2
    exact (hlin.exp.const_mul (2 * m₀ * E₀)).congr_deriv (by ring)
  have hqt : Real.exp (q * t) * Real.exp (-q * t) = 1 := by
    rw [← Real.exp_add, show q * t + -q * t = 0 by ring, Real.exp_zero]
  refine ⟨expMass_ne_zero hm₀ q t, hα_d.differentiableAt, hδ_d.differentiableAt,
    hε_d.differentiableAt, hγ_d.differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hα_d.deriv, expDelta_apply, expMass_apply,
      show -2 * -(m₀ * q / 2) / (m₀ * Real.exp (-q * t)) = q / Real.exp (-q * t) by
        field_simp [hm₀],
      eq_div_iff (Real.exp_ne_zero _), mul_assoc, hqt, mul_one]
  · rw [hδ_d.deriv, expAlpha_apply, expMass_apply, expEpsilon_apply,
      show Real.exp (q * t) * (m₀ * Real.exp (-q * t)) * ω ^ 2 =
        m₀ * ω ^ 2 * (Real.exp (q * t) * Real.exp (-q * t)) by ring, hqt, mul_one,
      show m₀ ^ 2 * ω ^ 2 * Real.exp (-q * t) / (m₀ * Real.exp (-q * t)) = m₀ * ω ^ 2 by
        field_simp [hm₀, Real.exp_ne_zero (-q * t)], sub_self]
  · rw [hε_d.deriv, expDelta_apply, expMass_apply]; ring
  · rw [hγ_d.deriv, expDelta_apply, expField_apply]; ring
  · rw [expGamma_apply, expMass_apply, expAlpha_apply, expField_apply,
      show 2 * (m₀ * Real.exp (-q * t)) * Real.exp (q * t) * (E₀ * Real.exp (-q * t / 2)) =
        2 * m₀ * E₀ * (Real.exp (q * t) * Real.exp (-q * t)) * Real.exp (-q * t / 2) by ring,
      hqt, mul_one]

/-- Closed-form electric field `(2.13)` at `t₀ = 0` for the exponential-mass family, together
with `∫ s in 0..t, 3 δ(s) / (α(s) m(s)) = -(3 q / 2) t`. -/
theorem expField_eq_closed_form {m₀ E₀ q : ℝ} (hm₀ : m₀ ≠ 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, 3 * expDelta m₀ q s / (expAlpha q s * expMass m₀ q s)) =
        -(3 * q / 2) * t ∧
      expField E₀ q t =
        (expMass m₀ q 0 * expField E₀ q 0 / expMass m₀ q t) *
          Real.exp (∫ s in (0 : ℝ)..t,
            3 * expDelta m₀ q s / (expAlpha q s * expMass m₀ q s)) := by
  have hint_eq : (fun s : ℝ ↦ 3 * expDelta m₀ q s / (expAlpha q s * expMass m₀ q s)) =
      fun _ ↦ -(3 * q / 2) := by
    ext s
    rw [expDelta_apply, expAlpha_apply, expMass_apply]
    have hqt : Real.exp (q * s) * Real.exp (-q * s) = 1 := by
      rw [← Real.exp_add, show q * s + -q * s = 0 by ring, Real.exp_zero]
    rw [show 3 * -(m₀ * q / 2) / (Real.exp (q * s) * (m₀ * Real.exp (-q * s))) =
      -(3 * q / 2) / (Real.exp (q * s) * Real.exp (-q * s)) by field_simp [hm₀], hqt, div_one]
  have hint :
      (∫ s in (0 : ℝ)..t, 3 * expDelta m₀ q s / (expAlpha q s * expMass m₀ q s)) =
        -(3 * q / 2) * t := by
    rw [hint_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hm_diff : Differentiable ℝ (expMass m₀ q) := fun s ↦ by
    rw [expMass_def]; exact (hasDerivAt_exp_linear m₀ (-q) s).differentiableAt
  exact ⟨hint, electricField_eq_closed_form (isInvariantCoeffs_expMass (ω := 0) (q := q) hm₀)
    hm_diff (expAlpha_ne_zero q) t 0⟩

/-- Lewis–Riesenfeld invariance `(2.4)` on `𝓢(ℝ, ℂ)` for the exponential-mass family. -/
theorem lewisRiesenfeld_expMass {ω m₀ E₀ q : ℝ} (hm₀ : m₀ ≠ 0) :
    IsLewisRiesenfeldInvariant
      (quadInvariantOp 1 (expAlpha q) (expGamma m₀ E₀ q) (expDelta m₀ q) (expEpsilon m₀ ω q))
      (quadInvariantOp 1 (deriv (expAlpha q)) (deriv (expGamma m₀ E₀ q))
        (deriv (expDelta m₀ q)) (deriv (expEpsilon m₀ ω q)))
      (starkHarmonicHamiltonian 1 ω (expMass m₀ q) (expField E₀ q)) := by
  have hinv := isInvariantCoeffs_expMass (ω := ω) (E₀ := E₀) (q := q) hm₀
  exact (lewisRiesenfeld_quadInvariant_iff_constraints (expMass_ne_zero hm₀ q)
    (fun t ↦ (hinv t).2.1) (fun t ↦ (hinv t).2.2.2.2.1)
    (fun t ↦ (hinv t).2.2.1) (fun t ↦ (hinv t).2.2.2.1)).mpr hinv

/-- Full joint exponential-mass theorem across Sections 2–4: satisfies `(2.8)`–`(2.12)`,
closed-form `(2.13)`, Lewis–Riesenfeld invariance `(2.4)`, modified EP `(3.5)` / `(4.5)`–`(4.7)`,
`(3.1)`–`(3.3)`, `(3.6)`, `m^2 τ = m₀^2 τ₀`, and `(3.10)` (for `q ≠ 0`). -/
theorem expMass_joint_system {ω m₀ E₀ q : ℝ} (hm₀ : m₀ ≠ 0) :
    IsInvariantCoeffs ω (expMass m₀ q) (expField E₀ q)
        (expAlpha q) (expGamma m₀ E₀ q) (expDelta m₀ q) (expEpsilon m₀ ω q) ∧
      (∀ t : ℝ, expField E₀ q t =
        (expMass m₀ q 0 * expField E₀ q 0 / expMass m₀ q t) *
          Real.exp (∫ s in (0 : ℝ)..t,
            3 * expDelta m₀ q s / (expAlpha q s * expMass m₀ q s))) ∧
      IsLewisRiesenfeldInvariant
        (quadInvariantOp 1 (expAlpha q) (expGamma m₀ E₀ q) (expDelta m₀ q) (expEpsilon m₀ ω q))
        (quadInvariantOp 1 (deriv (expAlpha q)) (deriv (expGamma m₀ E₀ q))
          (deriv (expDelta m₀ q)) (deriv (expEpsilon m₀ ω q)))
        (starkHarmonicHamiltonian 1 ω (expMass m₀ q) (expField E₀ q)) ∧
      IsModifiedErmakovSol ω (expMass m₀ q) (expTau ω q ∘ expSigma q) (expSigma q) ∧
      (∀ t : ℝ, expDelta m₀ q t = -expMass m₀ q t * deriv (expSigma q) t * expSigma q t) ∧
      (∀ t : ℝ, expGamma m₀ E₀ q t =
        2 * expSigma q t ^ 2 * expMass m₀ q t * expField E₀ q t) ∧
      (∀ t : ℝ, expEpsilon m₀ ω q t =
        expMass m₀ q t ^ 2 * deriv (expSigma q) t ^ 2 +
          expMass m₀ q t ^ 2 * expSigma q t * deriv (deriv (expSigma q)) t +
          expMass m₀ q t * deriv (expMass m₀ q) t * deriv (expSigma q) t * expSigma q t +
          expMass m₀ q t ^ 2 * expSigma q t ^ 2 * ω ^ 2) ∧
      (∀ t : ℝ, expEpsilon m₀ ω q t =
        expMass m₀ q t ^ 2 * deriv (expSigma q) t ^ 2 +
          expTau ω q (expSigma q t) * expMass m₀ q t ^ 2 / expSigma q t ^ 2) ∧
      (∀ t : ℝ, expMass m₀ q t ^ 2 * expTau ω q (expSigma q t) =
        m₀ ^ 2 * expTau0 ω q) ∧
      (q ≠ 0 → ∀ t : ℝ, deriv (expTau ω q) (expSigma q t) +
        2 * (deriv (expMass m₀ q) t / (expMass m₀ q t * deriv (expSigma q) t)) *
          expTau ω q (expSigma q t) = 0) := by
  have hinv := isInvariantCoeffs_expMass (ω := ω) (E₀ := E₀) (q := q) hm₀
  have hLR := lewisRiesenfeld_expMass (ω := ω) (m₀ := m₀) (E₀ := E₀) (q := q) hm₀
  have hm_diff : Differentiable ℝ (expMass m₀ q) := fun s ↦ by
    rw [expMass_def]; exact (hasDerivAt_exp_linear m₀ (-q) s).differentiableAt
  have hσ_d := hasDerivAt_expSigma q
  have hσ_deriv : deriv (expSigma q) = fun t ↦ (q / 2) * expSigma q t :=
    funext fun t ↦ (hσ_d t).deriv
  have hσ'_diff : Differentiable ℝ (deriv (expSigma q)) := fun t ↦ by
    rw [hσ_deriv]; exact ((hσ_d t).const_mul (q / 2)).differentiableAt
  have hep : IsModifiedErmakovSol ω (expMass m₀ q) (expTau ω q ∘ expSigma q) (expSigma q) :=
    (isModifiedErmakovSol_expMass_iff hm₀).mpr rfl
  obtain ⟨h31, h32, h33⟩ := eq3_1_2_3_of_isInvariantCoeffs hinv
    (funext (expAlpha_eq_expSigma_sq q)) hm_diff (fun t ↦ (hσ_d t).differentiableAt) hσ'_diff
  have h36 : ∀ t : ℝ, expEpsilon m₀ ω q t =
      expMass m₀ q t ^ 2 * deriv (expSigma q) t ^ 2 +
        expTau ω q (expSigma q t) * expMass m₀ q t ^ 2 / expSigma q t ^ 2 :=
    fun t ↦ eq3_6_of_eq3_3_isModifiedErmakovSol hep (h33 t)
  have hcons : ∀ t : ℝ, expMass m₀ q t ^ 2 * expTau ω q (expSigma q t) =
      m₀ ^ 2 * expTau0 ω q := fun t ↦ by
    rw [expMass_apply, expTau_apply, expSigma_apply, expTau0_def, mul_pow,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h12 : Real.exp ((2 : ℕ) * (-q * t)) * Real.exp ((4 : ℕ) * (q * t / 2)) = 1 := by
      rw [← Real.exp_add, show (2 : ℕ) * (-q * t) + (4 : ℕ) * (q * t / 2) = 0 by norm_num; ring,
        Real.exp_zero]
    rw [show m₀ ^ 2 * Real.exp ((2 : ℕ) * (-q * t)) *
          ((ω ^ 2 - q ^ 2 / 4) * Real.exp ((4 : ℕ) * (q * t / 2))) =
        m₀ ^ 2 * (ω ^ 2 - q ^ 2 / 4) *
          (Real.exp ((2 : ℕ) * (-q * t)) * Real.exp ((4 : ℕ) * (q * t / 2))) by ring,
      h12, mul_one]
  refine ⟨hinv, fun t ↦ (expField_eq_closed_form hm₀ t).2, hLR, hep, h31, h32, h33, h36, hcons,
    fun hq t ↦ ?_⟩
  have hτ_diff : DifferentiableAt ℝ (expTau ω q) (expSigma q t) :=
    (differentiableAt_id.pow 4).const_mul (ω ^ 2 - q ^ 2 / 4)
  have hσ'_ne : deriv (expSigma q) t ≠ 0 := by
    rw [hσ_deriv]; exact mul_ne_zero (div_ne_zero hq two_ne_zero) (Real.exp_ne_zero _)
  exact (eq2_10_iff_eq3_10 hep (h31 t) (funext h36) hτ_diff hσ'_ne).mp
    ((hinv t).2.2.2.2.2.2.2.1)

/-- Decay monotonicity for `q > 0`: `δ` is constant while `m`, `E`, and `γ` are strictly
decreasing on `ℝ` (`main.tex:251`). -/
theorem expMass_decay_behaviors {m₀ E₀ q : ℝ} (hm₀ : 0 < m₀) (hE₀ : 0 < E₀) (hq : 0 < q) :
    (∀ t : ℝ, expDelta m₀ q t = -(m₀ * q / 2)) ∧
      StrictAnti (expMass m₀ q) ∧
      StrictAnti (expField E₀ q) ∧
      StrictAnti (expGamma m₀ E₀ q) := by
  refine ⟨fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro t₁ t₂ h12; rw [expMass_apply, expMass_apply]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hm₀
  · intro t₁ t₂ h12; rw [expField_apply, expField_apply]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hE₀
  · intro t₁ t₂ h12; rw [expGamma_apply, expGamma_apply]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith))
      (mul_pos (mul_pos two_pos hm₀) hE₀)

/-- Concrete non-vacuity witness across Sections 2–4: `m₀ = 1`, `E₀ = 1`, `ω = 2`, `q = 2`
gives `q > 0`, `τ₀ = 3 > 0`, all joint equations `(2.4)`, `(2.8)`–`(2.13)`, `(3.1)`–`(3.3)`,
`(3.5)`, `(3.6)`, `(3.10)`, `(4.5)`–`(4.7)`, strictly decaying `m`, `E`, `γ`, constant `δ = -1`,
and a nontrivial invariant operator `Î(t) ≠ 0` on `𝓢(ℝ, ℂ)`. -/
theorem expMass_concrete_nonvacuity :
    let m := expMass 1 2
    let E := expField 1 2
    let α := expAlpha 2
    let γ := expGamma 1 1 2
    let δ := expDelta 1 2
    let ε := expEpsilon 1 2 2
    let σ := expSigma 2
    let τ := expTau 2 2
    (0 : ℝ) < 2 ∧
      expTau0 2 2 = 3 ∧
      0 < expTau0 2 2 ∧
      IsInvariantCoeffs 2 m E α γ δ ε ∧
      (∀ t : ℝ, E t = (m 0 * E 0 / m t) *
        Real.exp (∫ s in (0 : ℝ)..t, 3 * δ s / (α s * m s))) ∧
      IsLewisRiesenfeldInvariant
        (quadInvariantOp 1 α γ δ ε)
        (quadInvariantOp 1 (deriv α) (deriv γ) (deriv δ) (deriv ε))
        (starkHarmonicHamiltonian 1 2 m E) ∧
      (∀ t : ℝ, quadInvariantOp 1 α γ δ ε t ≠ 0) ∧
      IsModifiedErmakovSol 2 m (τ ∘ σ) σ ∧
      (∀ t : ℝ, δ t = -1) ∧
      (∀ t : ℝ, m t ^ 2 * τ (σ t) = 3) ∧
      (∀ t : ℝ, deriv τ (σ t) + 2 * (deriv m t / (m t * deriv σ t)) * τ (σ t) = 0) ∧
      StrictAnti m ∧ StrictAnti E ∧ StrictAnti γ := by
  intro m E α γ δ ε σ τ
  obtain ⟨hinv, h213, hLR, hep, _, _, _, _, hcons, h310⟩ :=
    expMass_joint_system (ω := 2) (m₀ := 1) (E₀ := 1) (q := 2) one_ne_zero
  obtain ⟨hδ, hm_anti, hE_anti, hγ_anti⟩ :=
    expMass_decay_behaviors (m₀ := 1) (E₀ := 1) (q := 2) one_pos one_pos two_pos
  have hop_ne : ∀ t : ℝ, quadInvariantOp 1 α γ δ ε t ≠ 0 := fun t h0 ↦ by
    have hcoeff_eq :
        quadInvariantOp 1 α γ δ ε t =
          ∑ i : Fin 6,
            ![(0 : ℂ), ((2⁻¹ * γ t : ℝ) : ℂ), 0, ((2⁻¹ * ε t : ℝ) : ℂ),
              ((2⁻¹ * δ t : ℝ) : ℂ), ((2⁻¹ * α t : ℝ) : ℂ)] i •
            ![ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ), posOp, momOp 1, posOp.comp posOp,
              anticommOp posOp (momOp 1), (momOp 1).comp (momOp 1)] i := by
      rw [quadInvariantOp_def]
      simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_smul, zero_add]
      ext ψ x
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, zero_apply, smul_eq_mul]
      push_cast
      ring
    have hc := (Fintype.linearIndependent_iff.mp (linearIndependent_quadBasisOps one_ne_zero)) _
      (hcoeff_eq.symm.trans h0) 5
    simp only [Fin.isValue, Matrix.cons_val, Complex.ofReal_eq_zero, mul_eq_zero, inv_eq_zero,
      OfNat.ofNat_ne_zero, false_or] at hc
    exact expAlpha_ne_zero 2 t hc
  refine ⟨two_pos, by norm_num [expTau0_def], by norm_num [expTau0_def], hinv, h213, hLR,
    hop_ne, hep, fun t ↦ by dsimp only [δ]; rw [hδ t]; norm_num,
    fun t ↦ by dsimp only [m, τ, σ]; rw [hcons t]; norm_num [expTau0_def],
    h310 two_ne_zero, hm_anti, hE_anti, hγ_anti⟩

/-! ### 3. Figure 1 Exponential-Mass Family (`images/massfunction1.jpg`, `main.tex:254-260`) -/

/-- Figure 1 parameter family (`main.tex:254-260`, `images/massfunction1.jpg`):
`m(t) = exp (-2 sqrt (ω^2 - τ₀) t)`. -/
@[expose] noncomputable def fig1MassParam (τ₀ ω t : ℝ) : ℝ :=
  Real.exp (-2 * Real.sqrt (ω ^ 2 - τ₀) * t)

/-- Definitional unfolding of `fig1MassParam`. -/
theorem fig1MassParam_def (τ₀ ω : ℝ) :
    fig1MassParam τ₀ ω = fun t ↦ Real.exp (-2 * Real.sqrt (ω ^ 2 - τ₀) * t) := rfl

/-- Pointwise evaluation of `fig1MassParam`. -/
@[simp, grind =]
theorem fig1MassParam_apply (τ₀ ω t : ℝ) :
    fig1MassParam τ₀ ω t = Real.exp (-2 * Real.sqrt (ω ^ 2 - τ₀) * t) := rfl

/-- Initial normalization `m(0) = 1` for the Figure 1 parameter family. -/
theorem fig1MassParam_zero (τ₀ ω : ℝ) : fig1MassParam τ₀ ω 0 = 1 := by simp

/-- Positivity of `fig1MassParam`. -/
theorem fig1MassParam_pos (τ₀ ω t : ℝ) : 0 < fig1MassParam τ₀ ω t := Real.exp_pos _

/-- Reduction of `fig1MassParam` to `expMass` with `m₀ = 1` and `q = 2 sqrt (ω^2 - τ₀)`. -/
theorem fig1MassParam_eq_expMass (τ₀ ω t : ℝ) :
    fig1MassParam τ₀ ω t = expMass 1 (2 * Real.sqrt (ω ^ 2 - τ₀)) t := by
  rw [fig1MassParam_apply, expMass_apply, one_mul]; congr 1; ring

/-- Boundary value `ω^2 = τ₀` gives constant mass `m(t) = 1`. -/
theorem fig1MassParam_boundary {τ₀ ω : ℝ} (h : ω ^ 2 = τ₀) (t : ℝ) :
    fig1MassParam τ₀ ω t = 1 := by
  simp [fig1MassParam_apply, h]

/-- For `τ₀ < ω^2`, `fig1MassParam τ₀ ω` is strictly decreasing on `ℝ`. -/
theorem fig1MassParam_strictAnti {τ₀ ω : ℝ} (h : τ₀ < ω ^ 2) :
    StrictAnti (fig1MassParam τ₀ ω) := by
  have hsq : 0 < 2 * Real.sqrt (ω ^ 2 - τ₀) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr h))
  intro t₁ t₂ h12
  rw [fig1MassParam_apply, fig1MassParam_apply]
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- Whenever `τ₀ ≤ ω^2`, `fig1MassParam τ₀ ω` and `σ(t) = e^{q t / 2}` (`q = 2 sqrt (ω^2 - τ₀)`)
solve the modified Ermakov–Pinney equation `(3.5)` with `τ(u) = τ₀ u^4`. -/
theorem fig1MassParam_isModifiedErmakovSol {τ₀ ω : ℝ} (h : τ₀ ≤ ω ^ 2) :
    let q : ℝ := 2 * Real.sqrt (ω ^ 2 - τ₀)
    τ₀ = ω ^ 2 - q ^ 2 / 4 ∧
      IsModifiedErmakovSol ω (fig1MassParam τ₀ ω)
        (fun t ↦ τ₀ * Real.exp (q * t / 2) ^ 4) (fun t ↦ Real.exp (q * t / 2)) := by
  intro q
  have hτ₀ : τ₀ = ω ^ 2 - q ^ 2 / 4 := by
    dsimp only [q]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr h)]; ring
  refine ⟨hτ₀, ?_⟩
  have hm_eq : fig1MassParam τ₀ ω = fun t ↦ 1 * Real.exp (-q * t) := by
    ext t; rw [fig1MassParam_apply, one_mul]; congr 1; dsimp only [q]; ring
  rw [hm_eq]
  exact (isModifiedErmakovSol_expMass_iff (ω := ω) (τ₀ := τ₀) (m₀ := 1) (q := q)
    one_ne_zero).mpr hτ₀

/-- Strict downward ordering of `fig1MassParam` in `ω` for all `t > 0` when `0 ≤ ω₁ < ω₂` and
`τ₀ ≤ ω₁^2`. -/
theorem fig1MassParam_strictAnti_in_freq {τ₀ ω₁ ω₂ t : ℝ}
    (h1 : τ₀ ≤ ω₁ ^ 2) (hω1 : 0 ≤ ω₁) (h12 : ω₁ < ω₂) (ht : 0 < t) :
    fig1MassParam τ₀ ω₂ t < fig1MassParam τ₀ ω₁ t := by
  have hsq : ω₁ ^ 2 < ω₂ ^ 2 := by nlinarith
  have hs : Real.sqrt (ω₁ ^ 2 - τ₀) < Real.sqrt (ω₂ ^ 2 - τ₀) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr h1) (by linarith)
  rw [fig1MassParam_apply, fig1MassParam_apply]
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- Figure 1 boundary case `τ₀ = 1/100`, `ω = 1/10`: `q = 0`, constant `m(t) = 1`, and
`IsModifiedErmakovSol` with `σ ≡ 1`. -/
theorem fig1_boundary_one_tenth :
    2 * Real.sqrt ((1 / 10 : ℝ) ^ 2 - 1 / 100) = 0 ∧
      (∀ t : ℝ, fig1MassParam (1 / 100) (1 / 10) t = 1) ∧
      IsModifiedErmakovSol (1 / 10) (fig1MassParam (1 / 100) (1 / 10))
        (fun _ ↦ 1 / 100) (fun _ ↦ 1) := by
  have hq : 2 * Real.sqrt ((1 / 10 : ℝ) ^ 2 - 1 / 100) = 0 := by norm_num
  obtain ⟨_, hsol⟩ :=
    fig1MassParam_isModifiedErmakovSol (τ₀ := 1 / 100) (ω := 1 / 10) (by norm_num)
  have hσ_eq : (fun t : ℝ ↦ Real.exp (2 * Real.sqrt ((1 / 10 : ℝ) ^ 2 - 1 / 100) * t / 2)) =
      fun _ ↦ 1 := by ext t; rw [hq]; simp
  have hτ_eq : (fun t : ℝ ↦ (1 / 100 : ℝ) *
      Real.exp (2 * Real.sqrt ((1 / 10 : ℝ) ^ 2 - 1 / 100) * t / 2) ^ 4) = fun _ ↦ 1 / 100 := by
    ext t; rw [hq]; simp
  rw [hσ_eq, hτ_eq] at hsol
  exact ⟨hq, fig1MassParam_boundary (by norm_num), hsol⟩

/-- Figure 1 decaying branches `ω ∈ {3/10, 5/10, 7/10, 9/10}` at `τ₀ = 1/100`: each gives
`q > 0`, `m(0) = 1`, `IsModifiedErmakovSol`, and `StrictAnti (fig1MassParam (1/100) ω)`. -/
theorem fig1_decay_branch {ω : ℝ}
    (hω : ω = 3 / 10 ∨ ω = 5 / 10 ∨ ω = 7 / 10 ∨ ω = 9 / 10) :
    let q : ℝ := 2 * Real.sqrt (ω ^ 2 - 1 / 100)
    0 < q ∧
      fig1MassParam (1 / 100) ω 0 = 1 ∧
      IsModifiedErmakovSol ω (fig1MassParam (1 / 100) ω)
        (fun t ↦ (1 / 100) * Real.exp (q * t / 2) ^ 4) (fun t ↦ Real.exp (q * t / 2)) ∧
      StrictAnti (fig1MassParam (1 / 100) ω) := by
  intro q
  have hlt : (1 / 100 : ℝ) < ω ^ 2 := by
    rcases hω with rfl | rfl | rfl | rfl <;> norm_num
  have hq : 0 < q := mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hlt))
  exact ⟨hq, fig1MassParam_zero (1 / 100) ω,
    (fig1MassParam_isModifiedErmakovSol hlt.le).2, fig1MassParam_strictAnti hlt⟩

/-- Figure 1 (`images/massfunction1.jpg`) strict downward ordering for all `t > 0`:
`m(t; 9/10) < m(t; 7/10) < m(t; 5/10) < m(t; 3/10) < m(t; 1/10) = 1`. -/
theorem fig1_curve_ordering {t : ℝ} (ht : 0 < t) :
    fig1MassParam (1 / 100) (9 / 10) t < fig1MassParam (1 / 100) (7 / 10) t ∧
      fig1MassParam (1 / 100) (7 / 10) t < fig1MassParam (1 / 100) (5 / 10) t ∧
      fig1MassParam (1 / 100) (5 / 10) t < fig1MassParam (1 / 100) (3 / 10) t ∧
      fig1MassParam (1 / 100) (3 / 10) t < fig1MassParam (1 / 100) (1 / 10) t ∧
      fig1MassParam (1 / 100) (1 / 10) t = 1 :=
  ⟨fig1MassParam_strictAnti_in_freq (by norm_num) (by norm_num) (by norm_num) ht,
    fig1MassParam_strictAnti_in_freq (by norm_num) (by norm_num) (by norm_num) ht,
    fig1MassParam_strictAnti_in_freq (by norm_num) (by norm_num) (by norm_num) ht,
    fig1MassParam_strictAnti_in_freq (by norm_num) (by norm_num) (by norm_num) ht,
    fig1_boundary_one_tenth.2.1 t⟩

end Papers.arxiv_2103_10662
