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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Modified Ermakov–Pinney Equation and Compatibility Conditions

Formalization of Section 3 (Eqs. `(3.1)`–`(3.10)`) of Bijan Bagchi and Achal Vinod,
*Ermakov-Pinney equation for time-varying mass systems*, `arXiv:2103.10662v3`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_10662.eq2_8_iff_eq3_1`, `Papers.arxiv_2103_10662.eq2_12_iff_eq3_2`,
  `Papers.arxiv_2103_10662.eq2_9_iff_eq3_3`,
  `Papers.arxiv_2103_10662.eq3_1_2_3_of_isInvariantCoeffs`: reparametrization `α = σ^2`
  yielding Eqs. `(3.1)`–`(3.3)` and their equivalence with `(2.8)`, `(2.12)`, and `(2.9)`.
* `Papers.arxiv_2103_10662.eq3_4_iff_eq3_5_at`,
  `Papers.arxiv_2103_10662.isModifiedErmakovSol_iff_eq3_4`,
  `Papers.arxiv_2103_10662.eq3_6_of_eq3_3_eq3_4`,
  `Papers.arxiv_2103_10662.eq2_8_and_eq2_9_of_isModifiedErmakovSol`,
  `Papers.arxiv_2103_10662.isModifiedErmakovSol_const_mass_iff`: equivalence `(3.4) ↔ (3.5)`,
  deduction of `(3.6)`, reverse coefficient construction, and stationary-mass reduction to
  `ODE.IsErmakovSol`.
* `Papers.arxiv_2103_10662.isInvariantCoeffs_scale`,
  `Papers.arxiv_2103_10662.isModifiedErmakovSol_scale`,
  `Papers.arxiv_2103_10662.sigma_system_scale`,
  `Papers.arxiv_2103_10662.nonunique_sigma_system_of_invariant`,
  `Papers.arxiv_2103_10662.nonunique_sigma_system_const_mass_witness`: scaling symmetries,
  non-uniqueness for fixed `(m, E)`, and an explicit harmonic-oscillator witness.
* `Papers.arxiv_2103_10662.isFringTenneySol_comp_iff`,
  `Papers.arxiv_2103_10662.fringTenney_of_comp_ermakov`,
  `Papers.arxiv_2103_10662.modifiedErmakov_eq_fringTenney_at_iff`,
  `Papers.arxiv_2103_10662.modifiedErmakov_eq_fringTenney_global`: time-reparametrization
  reduction of the Fring–Tenney equation `(3.7)` to the classical EP equation and structural
  comparison with `(3.5)`.
* `Papers.arxiv_2103_10662.hasDerivAt_eps_eq3_8`, `Papers.arxiv_2103_10662.deriv_eps_eq3_8`,
  `Papers.arxiv_2103_10662.eq2_10_iff_eq3_9`,
  `Papers.arxiv_2103_10662.deriv_mass_sq_mul_tau_eq_zero_iff_eq3_10`,
  `Papers.arxiv_2103_10662.eq2_10_iff_eq3_10`,
  `Papers.arxiv_2103_10662.const_mass_sq_mul_tau_of_eq3_10`: differentiation `(3.8)`–`(3.9)`,
  compatibility ODE `(3.10)`, and the conservation law `d/dt (m(t)^2 τ(σ(t))) = 0`.

## Source correspondence

- `main.tex:176-182` (Eqs. `(3.1)`–`(3.3)`): reparametrization `α = σ^2`.
- `main.tex:183-196` (Eqs. `(3.4)`–`(3.6)`): modified EP equation, `(3.6)`, stationary-mass limit.
- `main.tex:197`: non-uniqueness of `(σ, α, γ, δ, ε)` for fixed `(m, E)`.
- `main.tex:199-205` (Eq. `(3.7)`): Fring–Tenney equation and comparison with `(3.5)`.
- `main.tex:206-217` (Eqs. `(3.8)`–`(3.10)`): time derivative of `ε` and compatibility ODE for `τ`.
-/

public section

namespace Papers.arxiv_2103_10662

open PaperLib

/-! ### 1. Reparametrization `α = σ^2` (Eqs. `(3.1)`–`(3.3)`) -/

/-- Under `α = σ^2`, Eq. `(2.8)` (`α' = -2 δ / m`) is equivalent to Eq. `(3.1)`
(`δ = -m σ' σ`) whenever `σ` is differentiable at `t` and `m t ≠ 0`. -/
theorem eq2_8_iff_eq3_1 {m α σ δ : ℝ → ℝ} {t : ℝ}
    (hα : α = fun u ↦ σ u ^ 2) (hσ : DifferentiableAt ℝ σ t) (hm : m t ≠ 0) :
    deriv α t = -2 * δ t / m t ↔ δ t = -m t * deriv σ t * σ t := by
  have hd : HasDerivAt α (2 * σ t * deriv σ t) t := by
    rw [hα]
    have h := hσ.hasDerivAt.fun_pow 2
    simpa [pow_one, mul_assoc] using h
  rw [hd.deriv]
  constructor
  · intro h
    have hmul : 2 * σ t * deriv σ t * m t = -2 * δ t := by
      rw [h]
      field_simp [hm]
    linarith
  · intro h
    rw [h]
    field_simp [hm]

/-- Under `α t = σ t ^ 2`, Eq. `(2.12)` (`γ = 2 m α E`) is equivalent to Eq. `(3.2)`
(`γ = 2 σ^2 m E`). -/
theorem eq2_12_iff_eq3_2 {m E α γ σ : ℝ → ℝ} {t : ℝ} (hα : α t = σ t ^ 2) :
    γ t = 2 * m t * α t * E t ↔ γ t = 2 * σ t ^ 2 * m t * E t := by
  rw [hα]
  constructor <;> intro h <;> linarith

/-- Explicit derivative of `δ = -m σ' σ` from Eq. `(3.1)`. -/
theorem hasDerivAt_delta_of_eq3_1 {m σ δ : ℝ → ℝ} {t : ℝ}
    (hδ : δ = fun u ↦ -m u * deriv σ u * σ u)
    (hm : DifferentiableAt ℝ m t) (hσ : DifferentiableAt ℝ σ t)
    (hσ' : DifferentiableAt ℝ (deriv σ) t) :
    HasDerivAt δ
      (-deriv m t * deriv σ t * σ t - m t * deriv (deriv σ) t * σ t -
        m t * deriv σ t ^ 2) t := by
  rw [hδ]
  have h1 : HasDerivAt (fun u ↦ -m u) (-deriv m t) t := hm.hasDerivAt.neg
  have h2 : HasDerivAt (fun u ↦ -m u * deriv σ u)
      (-deriv m t * deriv σ t + -m t * deriv (deriv σ) t) t :=
    h1.mul hσ'.hasDerivAt
  have h3 : HasDerivAt (fun u ↦ -m u * deriv σ u * σ u)
      ((-deriv m t * deriv σ t + -m t * deriv (deriv σ) t) * σ t +
        (-m t * deriv σ t) * deriv σ t) t :=
    h2.mul hσ.hasDerivAt
  refine h3.congr_deriv ?_
  ring

/-- Under `α t = σ t ^ 2` and Eq. `(3.1)` (`δ = -m σ' σ`), Eq. `(2.9)` (`δ' = α m ω^2 - ε / m`)
is equivalent to Eq. `(3.3)`. -/
theorem eq2_9_iff_eq3_3 {ω : ℝ} {m α σ δ ε : ℝ → ℝ} {t : ℝ}
    (hα : α t = σ t ^ 2) (hδ : δ = fun u ↦ -m u * deriv σ u * σ u)
    (hm_ne : m t ≠ 0) (hm : DifferentiableAt ℝ m t)
    (hσ : DifferentiableAt ℝ σ t) (hσ' : DifferentiableAt ℝ (deriv σ) t) :
    deriv δ t = α t * m t * ω ^ 2 - ε t / m t ↔
      ε t = m t ^ 2 * deriv σ t ^ 2 + m t ^ 2 * σ t * deriv (deriv σ) t +
        m t * deriv m t * deriv σ t * σ t + m t ^ 2 * σ t ^ 2 * ω ^ 2 := by
  have hd := (hasDerivAt_delta_of_eq3_1 hδ hm hσ hσ').deriv
  rw [hd, hα]
  constructor
  · intro h
    have hmul :
        m t * (-deriv m t * deriv σ t * σ t - m t * deriv (deriv σ) t * σ t -
          m t * deriv σ t ^ 2) =
        m t * (σ t ^ 2 * m t * ω ^ 2 - ε t / m t) := congrArg (m t * ·) h
    have hdiv : m t * (ε t / m t) = ε t := mul_div_cancel₀ _ hm_ne
    have hmul' :
        m t * (-deriv m t * deriv σ t * σ t - m t * deriv (deriv σ) t * σ t -
          m t * deriv σ t ^ 2) =
        m t * (σ t ^ 2 * m t * ω ^ 2) - ε t := by
      calc m t * (-deriv m t * deriv σ t * σ t - m t * deriv (deriv σ) t * σ t -
              m t * deriv σ t ^ 2)
          = m t * (σ t ^ 2 * m t * ω ^ 2 - ε t / m t) := hmul
        _ = m t * (σ t ^ 2 * m t * ω ^ 2) - m t * (ε t / m t) := mul_sub _ _ _
        _ = m t * (σ t ^ 2 * m t * ω ^ 2) - ε t := by rw [hdiv]
    linarith
  · intro h
    rw [h]
    field_simp [hm_ne]
    ring

/-- If `(α, γ, δ, ε)` satisfy the invariant constraint system `(2.8)`–`(2.12)` and `α = σ^2` with
`m`, `σ`, and `σ'` differentiable, then Eqs. `(3.1)`–`(3.3)` hold at every `t : ℝ`. -/
theorem eq3_1_2_3_of_isInvariantCoeffs {ω : ℝ} {m E α γ δ ε σ : ℝ → ℝ}
    (hinv : IsInvariantCoeffs ω m E α γ δ ε) (hα : α = fun u ↦ σ u ^ 2)
    (hm : Differentiable ℝ m) (hσ : Differentiable ℝ σ)
    (hσ' : Differentiable ℝ (deriv σ)) :
    (∀ t : ℝ, δ t = -m t * deriv σ t * σ t) ∧
      (∀ t : ℝ, γ t = 2 * σ t ^ 2 * m t * E t) ∧
      (∀ t : ℝ, ε t = m t ^ 2 * deriv σ t ^ 2 + m t ^ 2 * σ t * deriv (deriv σ) t +
        m t * deriv m t * deriv σ t * σ t + m t ^ 2 * σ t ^ 2 * ω ^ 2) := by
  have h31 : ∀ t : ℝ, δ t = -m t * deriv σ t * σ t := fun t ↦ by
    obtain ⟨hm_ne, _, _, _, _, h28, _, _, _, _⟩ := hinv t
    exact (eq2_8_iff_eq3_1 hα (hσ t) hm_ne).mp h28
  have h32 : ∀ t : ℝ, γ t = 2 * σ t ^ 2 * m t * E t := fun t ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, h212⟩ := hinv t
    exact (eq2_12_iff_eq3_2 (by rw [hα])).mp h212
  have hδ : δ = fun u ↦ -m u * deriv σ u * σ u := funext h31
  refine ⟨h31, h32, fun t ↦ ?_⟩
  obtain ⟨hm_ne, _, _, _, _, _, h29, _, _, _⟩ := hinv t
  exact (eq2_9_iff_eq3_3 (by rw [hα]) hδ hm_ne (hm t) (hσ t) (hσ' t)).mp h29

/-! ### 2. Modified Ermakov–Pinney Equation `(3.4)`–`(3.6)` and Stationary-Mass Limit -/

/-- Pointwise equivalence between Eq. `(3.4)` and the modified Ermakov–Pinney equation `(3.5)`
when `m t ≠ 0` and `σ t ≠ 0`. -/
theorem eq3_4_iff_eq3_5_at {ω : ℝ} {m τ σ : ℝ → ℝ} {t : ℝ}
    (hm : m t ≠ 0) (hσ : σ t ≠ 0) :
    m t ^ 2 * σ t * deriv (deriv σ) t + m t * deriv m t * deriv σ t * σ t +
        m t ^ 2 * σ t ^ 2 * ω ^ 2 = τ (σ t) * m t ^ 2 / σ t ^ 2 ↔
      deriv (deriv σ) t + ω ^ 2 * σ t + (deriv m t / m t) * deriv σ t =
        τ (σ t) / σ t ^ 3 := by
  constructor
  · intro h
    field_simp [hm, hσ] at h ⊢
    linear_combination h
  · intro h
    field_simp [hm, hσ] at h ⊢
    linear_combination h

/-- Global equivalence between `IsModifiedErmakovSol ω m (τ ∘ σ) σ` (`(3.5)`) and Eq. `(3.4)`
together with nonvanishing and regularity of `m` and `σ`. -/
theorem isModifiedErmakovSol_iff_eq3_4 {ω : ℝ} {m τ σ : ℝ → ℝ} :
    IsModifiedErmakovSol ω m (τ ∘ σ) σ ↔
      ∀ t : ℝ, m t ≠ 0 ∧ σ t ≠ 0 ∧
        DifferentiableAt ℝ m t ∧ DifferentiableAt ℝ σ t ∧
        DifferentiableAt ℝ (deriv σ) t ∧
        m t ^ 2 * σ t * deriv (deriv σ) t + m t * deriv m t * deriv σ t * σ t +
          m t ^ 2 * σ t ^ 2 * ω ^ 2 = τ (σ t) * m t ^ 2 / σ t ^ 2 := by
  rw [isModifiedErmakovSol_iff]
  constructor
  · intro h t
    obtain ⟨hm, hσ, hmd, hσd, hσ'd, hode⟩ := h t
    exact ⟨hm, hσ, hmd, hσd, hσ'd, (eq3_4_iff_eq3_5_at hm hσ).mpr hode⟩
  · intro h t
    obtain ⟨hm, hσ, hmd, hσd, hσ'd, h34⟩ := h t
    exact ⟨hm, hσ, hmd, hσd, hσ'd, (eq3_4_iff_eq3_5_at hm hσ).mp h34⟩

/-- Deduction of Eq. `(3.6)` from Eqs. `(3.3)` and `(3.4)`. -/
theorem eq3_6_of_eq3_3_eq3_4 {ω : ℝ} {m τ σ ε : ℝ → ℝ} {t : ℝ}
    (h33 : ε t = m t ^ 2 * deriv σ t ^ 2 + m t ^ 2 * σ t * deriv (deriv σ) t +
      m t * deriv m t * deriv σ t * σ t + m t ^ 2 * σ t ^ 2 * ω ^ 2)
    (h34 : m t ^ 2 * σ t * deriv (deriv σ) t + m t * deriv m t * deriv σ t * σ t +
      m t ^ 2 * σ t ^ 2 * ω ^ 2 = τ (σ t) * m t ^ 2 / σ t ^ 2) :
    ε t = m t ^ 2 * deriv σ t ^ 2 + τ (σ t) * m t ^ 2 / σ t ^ 2 := by
  linarith

/-- Deduction of Eq. `(3.6)` from Eq. `(3.3)` and `IsModifiedErmakovSol ω m (τ ∘ σ) σ`. -/
theorem eq3_6_of_eq3_3_isModifiedErmakovSol {ω : ℝ} {m τ σ ε : ℝ → ℝ} {t : ℝ}
    (hsol : IsModifiedErmakovSol ω m (τ ∘ σ) σ)
    (h33 : ε t = m t ^ 2 * deriv σ t ^ 2 + m t ^ 2 * σ t * deriv (deriv σ) t +
      m t * deriv m t * deriv σ t * σ t + m t ^ 2 * σ t ^ 2 * ω ^ 2) :
    ε t = m t ^ 2 * deriv σ t ^ 2 + τ (σ t) * m t ^ 2 / σ t ^ 2 := by
  obtain ⟨_, _, _, _, _, h34⟩ := (isModifiedErmakovSol_iff_eq3_4.mp hsol) t
  exact eq3_6_of_eq3_3_eq3_4 h33 h34

/-- Reverse coefficient construction: if `σ` solves the modified Ermakov–Pinney equation `(3.5)`
with coupling `τ ∘ σ`, then defining `α = σ^2`, `δ = -m σ' σ` (`(3.1)`), and
`ε = m^2 (σ')^2 + τ(σ) m^2 / σ^2` (`(3.6)`) automatically satisfies Eqs. `(2.8)` and `(2.9)`
and renders `α` and `δ` differentiable everywhere. -/
theorem eq2_8_and_eq2_9_of_isModifiedErmakovSol {ω : ℝ} {m τ σ α δ ε : ℝ → ℝ}
    (hsol : IsModifiedErmakovSol ω m (τ ∘ σ) σ)
    (hα : α = fun t ↦ σ t ^ 2)
    (hδ : δ = fun t ↦ -m t * deriv σ t * σ t)
    (hε : ε = fun t ↦ m t ^ 2 * deriv σ t ^ 2 + τ (σ t) * m t ^ 2 / σ t ^ 2) :
    ∀ t : ℝ, DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ δ t ∧
      deriv α t = -2 * δ t / m t ∧
      deriv δ t = α t * m t * ω ^ 2 - ε t / m t := by
  intro t
  obtain ⟨hm_ne, hσ_ne, hmd, hσd, hσ'd, h34⟩ := (isModifiedErmakovSol_iff_eq3_4.mp hsol) t
  have hαd : DifferentiableAt ℝ α t := by
    rw [hα]
    exact hσd.pow 2
  have hδd : DifferentiableAt ℝ δ t := (hasDerivAt_delta_of_eq3_1 hδ hmd hσd hσ'd).differentiableAt
  have h28 : deriv α t = -2 * δ t / m t :=
    (eq2_8_iff_eq3_1 hα hσd hm_ne).mpr (by rw [hδ])
  have h33 : ε t = m t ^ 2 * deriv σ t ^ 2 + m t ^ 2 * σ t * deriv (deriv σ) t +
      m t * deriv m t * deriv σ t * σ t + m t ^ 2 * σ t ^ 2 * ω ^ 2 := by
    rw [hε]
    linarith
  have h29 : deriv δ t = α t * m t * ω ^ 2 - ε t / m t :=
    (eq2_9_iff_eq3_3 (by rw [hα]) hδ hm_ne hmd hσd hσ'd).mpr h33
  exact ⟨hαd, hδd, h28, h29⟩

/-- Stationary-mass limit: when `m ≡ m₀ ≠ 0` is constant and `τ ≡ λ^2` is constant, the modified
Ermakov–Pinney equation `(3.5)` reduces identically to the classical Ermakov–Pinney equation
`(1.1)` (`ODE.IsErmakovSol (fun _ ↦ ω ^ 2) (λ ^ 2) σ`). -/
theorem isModifiedErmakovSol_const_mass_iff {ω m₀ lam : ℝ} (hm₀ : m₀ ≠ 0) (σ : ℝ → ℝ) :
    IsModifiedErmakovSol ω (fun _ ↦ m₀) ((fun _ ↦ lam ^ 2) ∘ σ) σ ↔
      ODE.IsErmakovSol (fun _ ↦ ω ^ 2) (lam ^ 2) σ := by
  rw [isModifiedErmakovSol_iff, classicalErmakov_iff]
  constructor
  · intro h t
    obtain ⟨_, hσ_ne, _, hσd, hσ'd, hode⟩ := h t
    simp only [deriv_const, zero_div, zero_mul, add_zero, Function.comp_apply] at hode
    exact ⟨hσ_ne, hσd, hσ'd, hode⟩
  · intro h t
    obtain ⟨hσ_ne, hσd, hσ'd, hode⟩ := h t
    refine ⟨hm₀, hσ_ne, differentiableAt_const m₀, hσd, hσ'd, ?_⟩
    simpa [deriv_const, Function.comp_apply] using hode

/-! ### 3. Scaling Symmetries and Non-Uniqueness for Fixed `(m, E)` -/

/-- Linearity / scaling invariance of the invariant coefficient system `(2.8)`–`(2.12)`:
scaling `(α, γ, δ, ε)` by any constant `c : ℝ` preserves `IsInvariantCoeffs ω m E`. -/
theorem isInvariantCoeffs_scale {ω c : ℝ} {m E α γ δ ε : ℝ → ℝ}
    (h : IsInvariantCoeffs ω m E α γ δ ε) :
    IsInvariantCoeffs ω m E
      (fun t ↦ c * α t) (fun t ↦ c * γ t) (fun t ↦ c * δ t) (fun t ↦ c * ε t) := by
  intro t
  obtain ⟨hm, hαd, hδd, hεd, hγd, h28, h29, h210, h211, h212⟩ := h t
  refine ⟨hm, hαd.const_mul c, hδd.const_mul c, hεd.const_mul c, hγd.const_mul c,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hαd.hasDerivAt.const_mul c).deriv, h28]
    ring
  · rw [(hδd.hasDerivAt.const_mul c).deriv, h29]
    ring
  · rw [(hεd.hasDerivAt.const_mul c).deriv, h210]
    ring
  · rw [(hγd.hasDerivAt.const_mul c).deriv, h211]
    ring
  · dsimp only
    rw [h212]
    ring

/-- Scaling invariance of the modified Ermakov–Pinney equation `(3.5)`: for any `c ≠ 0`,
rescaling `σ ↦ c σ` and `τ ↦ (u ↦ c^4 τ(u / c))` maps solutions to solutions. -/
theorem isModifiedErmakovSol_scale {ω c : ℝ} (hc : c ≠ 0) {m τ σ : ℝ → ℝ}
    (h : IsModifiedErmakovSol ω m (τ ∘ σ) σ) :
    IsModifiedErmakovSol ω m ((fun u ↦ c ^ 4 * τ (u / c)) ∘ (fun t ↦ c * σ t))
      (fun t ↦ c * σ t) := by
  have hderiv : deriv (fun t ↦ c * σ t) = fun t ↦ c * deriv σ t := by
    ext t
    exact ((h t).2.2.2.1.hasDerivAt.const_mul c).deriv
  intro t
  obtain ⟨hm, hσ_ne, hmd, hσd, hσ'd, hode⟩ := h t
  refine ⟨hm, mul_ne_zero hc hσ_ne, hmd, hσd.const_mul c, ?_, ?_⟩
  · rw [hderiv]
    exact hσ'd.const_mul c
  · rw [hderiv]
    have hd2 : deriv (fun u ↦ c * deriv σ u) t = c * deriv (deriv σ) t :=
      (hσ'd.hasDerivAt.const_mul c).deriv
    simp only [Function.comp_apply] at hode ⊢
    rw [hd2, mul_div_cancel_left₀ (σ t) hc]
    have hmul :
        c * deriv (deriv σ) t + ω ^ 2 * (c * σ t) + (deriv m t / m t) * (c * deriv σ t) =
          c * (deriv (deriv σ) t + ω ^ 2 * σ t + (deriv m t / m t) * deriv σ t) := by ring
    rw [hmul, hode]
    field_simp [hc, hσ_ne]

/-- Scaling invariance of the `σ`-reparametrized equations `(3.1)`, `(3.2)`, and `(3.6)`:
under `(σ, τ) ↦ (c σ, u ↦ c^4 τ(u / c))` and `(α, γ, δ, ε) ↦ c^2 (α, γ, δ, ε)` (`c ≠ 0`),
all relations `α = σ^2`, `(3.1)`, `(3.2)`, and `(3.6)` are preserved. -/
theorem sigma_system_scale {c : ℝ} (hc : c ≠ 0) {m E σ τ α γ δ ε : ℝ → ℝ}
    (hσ : Differentiable ℝ σ)
    (hα : α = fun t ↦ σ t ^ 2)
    (h31 : ∀ t : ℝ, δ t = -m t * deriv σ t * σ t)
    (h32 : ∀ t : ℝ, γ t = 2 * σ t ^ 2 * m t * E t)
    (h36 : ∀ t : ℝ, ε t = m t ^ 2 * deriv σ t ^ 2 + τ (σ t) * m t ^ 2 / σ t ^ 2) :
    let σ' : ℝ → ℝ := fun t ↦ c * σ t
    let τ' : ℝ → ℝ := fun u ↦ c ^ 4 * τ (u / c)
    (fun t ↦ c ^ 2 * α t) = (fun t ↦ σ' t ^ 2) ∧
      (∀ t : ℝ, c ^ 2 * δ t = -m t * deriv σ' t * σ' t) ∧
      (∀ t : ℝ, c ^ 2 * γ t = 2 * σ' t ^ 2 * m t * E t) ∧
      (∀ t : ℝ, c ^ 2 * ε t = m t ^ 2 * deriv σ' t ^ 2 + τ' (σ' t) * m t ^ 2 / σ' t ^ 2) := by
  intro σ' τ'
  have hderiv : ∀ t : ℝ, deriv σ' t = c * deriv σ t := fun t ↦
    ((hσ t).hasDerivAt.const_mul c).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext t
    rw [hα]
    dsimp only [σ']
    ring
  · intro t
    rw [h31 t, hderiv t]
    dsimp only [σ']
    ring
  · intro t
    rw [h32 t]
    dsimp only [σ']
    ring
  · intro t
    rw [h36 t, hderiv t]
    dsimp only [σ', τ']
    rw [mul_div_cancel_left₀ (σ t) hc]
    by_cases hσ0 : σ t = 0
    · simp only [hσ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
        add_zero, mul_zero]
      ring
    · field_simp [hc, hσ0]

/-- Non-uniqueness for fixed `(m, E)` (`main.tex:197`): any solution `(σ, τ, α, γ, δ, ε)` of
`IsModifiedErmakovSol`, `IsInvariantCoeffs`, `α = σ^2`, `(3.1)`, `(3.2)`, and `(3.6)` admits a
distinct solution `(σ̃, τ̃, α̃, γ̃, δ̃, ε̃)` for the same `(m, E)` with `σ̃ ≠ σ` and
`(α̃, γ̃, δ̃, ε̃) ≠ (α, γ, δ, ε)`. -/
theorem nonunique_sigma_system_of_invariant {ω : ℝ} {m E σ τ α γ δ ε : ℝ → ℝ}
    (hsol : IsModifiedErmakovSol ω m (τ ∘ σ) σ)
    (hinv : IsInvariantCoeffs ω m E α γ δ ε)
    (hα : α = fun t ↦ σ t ^ 2)
    (h31 : ∀ t : ℝ, δ t = -m t * deriv σ t * σ t)
    (h32 : ∀ t : ℝ, γ t = 2 * σ t ^ 2 * m t * E t)
    (h36 : ∀ t : ℝ, ε t = m t ^ 2 * deriv σ t ^ 2 + τ (σ t) * m t ^ 2 / σ t ^ 2) :
    ∃ (σ' τ' α' γ' δ' ε' : ℝ → ℝ),
      IsModifiedErmakovSol ω m (τ' ∘ σ') σ' ∧
      IsInvariantCoeffs ω m E α' γ' δ' ε' ∧
      α' = (fun t ↦ σ' t ^ 2) ∧
      (∀ t : ℝ, δ' t = -m t * deriv σ' t * σ' t) ∧
      (∀ t : ℝ, γ' t = 2 * σ' t ^ 2 * m t * E t) ∧
      (∀ t : ℝ, ε' t = m t ^ 2 * deriv σ' t ^ 2 + τ' (σ' t) * m t ^ 2 / σ' t ^ 2) ∧
      σ' ≠ σ ∧ (α', γ', δ', ε') ≠ (α, γ, δ, ε) := by
  have hc : (2 : ℝ) ≠ 0 := by norm_num
  have hσ_diff : Differentiable ℝ σ := fun t ↦ (hsol t).2.2.2.1
  obtain ⟨hα', h31', h32', h36'⟩ := sigma_system_scale hc hσ_diff hα h31 h32 h36
  refine ⟨fun t ↦ 2 * σ t, fun u ↦ (2 : ℝ) ^ 4 * τ (u / 2),
    fun t ↦ (2 : ℝ) ^ 2 * α t, fun t ↦ (2 : ℝ) ^ 2 * γ t,
    fun t ↦ (2 : ℝ) ^ 2 * δ t, fun t ↦ (2 : ℝ) ^ 2 * ε t,
    isModifiedErmakovSol_scale hc hsol, isInvariantCoeffs_scale hinv,
    hα', h31', h32', h36', ?_, ?_⟩
  · intro heq
    have h0 : 2 * σ 0 = σ 0 := congrFun heq 0
    exact (hsol 0).2.1 (by linarith)
  · intro heq
    have hα_eq : (fun t ↦ (2 : ℝ) ^ 2 * α t) = α := by
      simpa using congrArg Prod.fst heq
    have h0 : (2 : ℝ) ^ 2 * σ 0 ^ 2 = σ 0 ^ 2 := by
      have h0' := congrFun hα_eq 0
      rw [hα] at h0'
      exact h0'
    have hsq : σ 0 ^ 2 = 0 := by linarith
    exact (hsol 0).2.1 (sq_eq_zero_iff.mp hsq)

/-- Concrete non-vacuous witness of non-uniqueness for constant nonzero mass `m₀` and zero
electric field `E ≡ 0`: for any `ω > 0` and `λ > 0`, the harmonic-oscillator Pinney solution
induces two distinct full solutions of `IsModifiedErmakovSol`, `IsInvariantCoeffs`, `α = σ^2`,
`(3.1)`, `(3.2)`, and `(3.6)` for the same `(m, E)`. -/
theorem nonunique_sigma_system_const_mass_witness {ω m₀ lam : ℝ}
    (hω : 0 < ω) (hm₀ : m₀ ≠ 0) (hlam : 0 < lam) :
    let m : ℝ → ℝ := fun _ ↦ m₀
    let E : ℝ → ℝ := fun _ ↦ 0
    ∃ (σ₁ τ₁ α₁ γ₁ δ₁ ε₁ σ₂ τ₂ α₂ γ₂ δ₂ ε₂ : ℝ → ℝ),
      IsModifiedErmakovSol ω m (τ₁ ∘ σ₁) σ₁ ∧
      IsInvariantCoeffs ω m E α₁ γ₁ δ₁ ε₁ ∧
      α₁ = (fun t ↦ σ₁ t ^ 2) ∧
      (∀ t : ℝ, δ₁ t = -m t * deriv σ₁ t * σ₁ t) ∧
      (∀ t : ℝ, γ₁ t = 2 * σ₁ t ^ 2 * m t * E t) ∧
      (∀ t : ℝ, ε₁ t = m t ^ 2 * deriv σ₁ t ^ 2 + τ₁ (σ₁ t) * m t ^ 2 / σ₁ t ^ 2) ∧
      IsModifiedErmakovSol ω m (τ₂ ∘ σ₂) σ₂ ∧
      IsInvariantCoeffs ω m E α₂ γ₂ δ₂ ε₂ ∧
      α₂ = (fun t ↦ σ₂ t ^ 2) ∧
      (∀ t : ℝ, δ₂ t = -m t * deriv σ₂ t * σ₂ t) ∧
      (∀ t : ℝ, γ₂ t = 2 * σ₂ t ^ 2 * m t * E t) ∧
      (∀ t : ℝ, ε₂ t = m t ^ 2 * deriv σ₂ t ^ 2 + τ₂ (σ₂ t) * m t ^ 2 / σ₂ t ^ 2) ∧
      σ₂ ≠ σ₁ ∧ (α₂, γ₂, δ₂, ε₂) ≠ (α₁, γ₁, δ₁, ε₁) := by
  intro m E
  let σ₁ : ℝ → ℝ := ODE.ermakovSuperposition 1 0 (lam ^ 2 / ω ^ 2)
    (fun t ↦ Real.cos (ω * t)) (fun t ↦ Real.sin (ω * t))
  let τ₁ : ℝ → ℝ := fun _ ↦ lam ^ 2
  let α₁ : ℝ → ℝ := fun t ↦ σ₁ t ^ 2
  let γ₁ : ℝ → ℝ := fun _ ↦ 0
  let δ₁ : ℝ → ℝ := fun t ↦ -m t * deriv σ₁ t * σ₁ t
  let ε₁ : ℝ → ℝ := fun t ↦ m t ^ 2 * deriv σ₁ t ^ 2 + τ₁ (σ₁ t) * m t ^ 2 / σ₁ t ^ 2
  have hcl : ODE.IsErmakovSol (fun _ ↦ ω ^ 2) (lam ^ 2) σ₁ :=
    (pinney_harmonic_witness hω hlam).2
  have hsol₁ : IsModifiedErmakovSol ω m (τ₁ ∘ σ₁) σ₁ :=
    (isModifiedErmakovSol_const_mass_iff hm₀ σ₁).mpr hcl
  have h28_29 := eq2_8_and_eq2_9_of_isModifiedErmakovSol hsol₁ rfl rfl rfl
  have hinv₁ : IsInvariantCoeffs ω m E α₁ γ₁ δ₁ ε₁ := by
    intro t
    obtain ⟨hαd, hδd, h28, h29⟩ := h28_29 t
    obtain ⟨_, hσ_ne, _, hσd, hσ'd, hode⟩ := hsol₁ t
    simp only [m, τ₁, Function.comp_apply, deriv_const, zero_div, zero_mul, add_zero] at hode
    have hε_deriv : HasDerivAt ε₁ (2 * δ₁ t * m t * ω ^ 2) t := by
      have h1 : HasDerivAt (fun u ↦ m₀ ^ 2 * deriv σ₁ u ^ 2)
          (m₀ ^ 2 * (2 * deriv σ₁ t * deriv (deriv σ₁) t)) t := by
        have hp := hσ'd.hasDerivAt.fun_pow 2
        simpa [pow_one, mul_assoc] using hp.const_mul (m₀ ^ 2)
      have hsq : HasDerivAt (fun u ↦ σ₁ u ^ 2) (2 * σ₁ t * deriv σ₁ t) t := by
        simpa [pow_one, mul_assoc] using hσd.hasDerivAt.fun_pow 2
      have h2 : HasDerivAt (fun u ↦ lam ^ 2 * m₀ ^ 2 / σ₁ u ^ 2)
          ((0 * σ₁ t ^ 2 - (lam ^ 2 * m₀ ^ 2) * (2 * σ₁ t * deriv σ₁ t)) / (σ₁ t ^ 2) ^ 2) t :=
        (hasDerivAt_const t (lam ^ 2 * m₀ ^ 2)).div hsq (pow_ne_zero 2 hσ_ne)
      refine (h1.add h2).congr_deriv ?_
      dsimp only [δ₁, m]
      have hd2 : deriv (deriv σ₁) t = lam ^ 2 / σ₁ t ^ 3 - ω ^ 2 * σ₁ t := by linarith
      rw [hd2]
      field_simp [hσ_ne]
      ring
    refine ⟨hm₀, hαd, hδd, hε_deriv.differentiableAt, differentiableAt_const 0,
      h28, h29, hε_deriv.deriv, ?_, ?_⟩
    · simp [γ₁, E]
    · simp [γ₁, E]
  have h31₁ : ∀ t : ℝ, δ₁ t = -m t * deriv σ₁ t * σ₁ t := fun _ ↦ rfl
  have h32₁ : ∀ t : ℝ, γ₁ t = 2 * σ₁ t ^ 2 * m t * E t := fun t ↦ by simp [γ₁, E]
  have h36₁ : ∀ t : ℝ, ε₁ t = m t ^ 2 * deriv σ₁ t ^ 2 + τ₁ (σ₁ t) * m t ^ 2 / σ₁ t ^ 2 :=
    fun _ ↦ rfl
  obtain ⟨σ₂, τ₂, α₂, γ₂, δ₂, ε₂, hsol₂, hinv₂, hα₂, h31₂, h32₂, h36₂, hneσ, hneT⟩ :=
    nonunique_sigma_system_of_invariant hsol₁ hinv₁ rfl h31₁ h32₁ h36₁
  exact ⟨σ₁, τ₁, α₁, γ₁, δ₁, ε₁, σ₂, τ₂, α₂, γ₂, δ₂, ε₂,
    hsol₁, hinv₁, rfl, h31₁, h32₁, h36₁,
    hsol₂, hinv₂, hα₂, h31₂, h32₂, h36₂, hneσ, hneT⟩

/-! ### 4. Fring–Tenney Equation `(3.7)` and Structural Comparison with `(3.5)` -/

/-- Time-reparametrization equivalence for the Fring–Tenney equation `(3.7)`:
if `s' = f` with `f` differentiable and nowhere vanishing, and `u` is twice differentiable along
`s`, then `χ = u ∘ s` solves `(3.7)` iff `u''(s t) + u(s t) = 1 / u(s t)^3` and `u(s t) ≠ 0`
for all `t : ℝ`. -/
theorem isFringTenneySol_comp_iff {f s u : ℝ → ℝ}
    (hs : ∀ t : ℝ, HasDerivAt s (f t) t)
    (hf_ne : ∀ t : ℝ, f t ≠ 0) (hf_diff : Differentiable ℝ f)
    (hu : ∀ t : ℝ, DifferentiableAt ℝ u (s t))
    (hu' : ∀ t : ℝ, DifferentiableAt ℝ (deriv u) (s t)) :
    IsFringTenneySol f (u ∘ s) ↔
      ∀ t : ℝ, u (s t) ≠ 0 ∧ deriv (deriv u) (s t) + u (s t) = 1 / u (s t) ^ 3 := by
  have hcomp_d : ∀ t : ℝ, HasDerivAt (u ∘ s) (deriv u (s t) * f t) t :=
    fun t ↦ (hu t).hasDerivAt.comp t (hs t)
  have hderiv : deriv (u ∘ s) = fun t ↦ deriv u (s t) * f t :=
    funext fun t ↦ (hcomp_d t).deriv
  have hcomp_d2 : ∀ t : ℝ, HasDerivAt (deriv (u ∘ s))
      (f t ^ 2 * deriv (deriv u) (s t) + deriv f t * deriv u (s t)) t := fun t ↦ by
    rw [hderiv]
    have hdu : HasDerivAt (fun r ↦ deriv u (s r)) (deriv (deriv u) (s t) * f t) t :=
      (hu' t).hasDerivAt.comp t (hs t)
    refine (hdu.mul (hf_diff t).hasDerivAt).congr_deriv ?_
    ring
  rw [isFringTenneySol_iff]
  constructor
  · intro h t
    obtain ⟨_, hne, _, _, _, hode⟩ := h t
    rw [(hcomp_d2 t).deriv, (hcomp_d t).deriv, Function.comp_apply] at hode
    have hft : f t ≠ 0 := hf_ne t
    have hcancel : (deriv f t / f t) * (deriv u (s t) * f t) = deriv f t * deriv u (s t) := by
      field_simp [hft]
    rw [hcancel] at hode
    have hfact : f t ^ 2 * (deriv (deriv u) (s t) + u (s t)) = f t ^ 2 * (1 / u (s t) ^ 3) := by
      calc f t ^ 2 * (deriv (deriv u) (s t) + u (s t))
          = f t ^ 2 * deriv (deriv u) (s t) + deriv f t * deriv u (s t) +
              f t ^ 2 * u (s t) - deriv f t * deriv u (s t) := by ring
        _ = f t ^ 2 / u (s t) ^ 3 := hode
        _ = f t ^ 2 * (1 / u (s t) ^ 3) := by ring
    exact ⟨hne, mul_left_cancel₀ (pow_ne_zero 2 hft) hfact⟩
  · intro h t
    obtain ⟨hne, huode⟩ := h t
    refine ⟨hf_ne t, hne, hf_diff t, (hcomp_d t).differentiableAt,
      (hcomp_d2 t).differentiableAt, ?_⟩
    rw [(hcomp_d2 t).deriv, (hcomp_d t).deriv, Function.comp_apply]
    have hft : f t ≠ 0 := hf_ne t
    have hcancel : (deriv f t / f t) * (deriv u (s t) * f t) = deriv f t * deriv u (s t) := by
      field_simp [hft]
    rw [hcancel]
    calc f t ^ 2 * deriv (deriv u) (s t) + deriv f t * deriv u (s t) +
            f t ^ 2 * u (s t) - deriv f t * deriv u (s t)
        = f t ^ 2 * (deriv (deriv u) (s t) + u (s t)) := by ring
      _ = f t ^ 2 * (1 / u (s t) ^ 3) := by rw [huode]
      _ = f t ^ 2 / u (s t) ^ 3 := by ring

/-- Time-reparametrization reduction of the Fring–Tenney equation `(3.7)`: if `u` solves the
unit-frequency classical Ermakov–Pinney equation `u'' + u = 1 / u^3` and `s' = f` with `f`
differentiable and nowhere vanishing, then `u ∘ s` solves `(3.7)`. -/
theorem fringTenney_of_comp_ermakov {f s u : ℝ → ℝ}
    (hs : ∀ t : ℝ, HasDerivAt s (f t) t)
    (hf_ne : ∀ t : ℝ, f t ≠ 0) (hf_diff : Differentiable ℝ f)
    (hu : ODE.IsErmakovSol (fun _ ↦ 1) 1 u) :
    IsFringTenneySol f (u ∘ s) := by
  have hu_iff := ODE.isErmakovSol_iff_div_pow_three.mp hu
  refine (isFringTenneySol_comp_iff hs hf_ne hf_diff
    (fun t ↦ (hu_iff (s t)).2.1) (fun t ↦ (hu_iff (s t)).2.2.1)).mpr fun t ↦ ?_
  obtain ⟨hne, _, _, hode⟩ := hu_iff (s t)
  rw [one_mul] at hode
  exact ⟨hne, hode⟩

/-- Pointwise structural comparison between the modified EP operator `(3.5)` and the Fring–Tenney
operator `(3.7)` (`main.tex:204-205`): the two differential operators agree at `t` on all smooth
positive test functions `σ` iff `f t ^ 2 = ω ^ 2`, `m' t / m t = -(f' t / f t)`, and
`τt t = ω ^ 2`. -/
theorem modifiedErmakov_eq_fringTenney_at_iff {ω : ℝ} {m τt f : ℝ → ℝ} {t : ℝ} :
    (∀ σ : ℝ → ℝ, (∀ r : ℝ, 0 < σ r) → ContDiff ℝ (⊤ : ℕ∞) σ →
      deriv (deriv σ) t + ω ^ 2 * σ t + (deriv m t / m t) * deriv σ t - τt t / σ t ^ 3 =
        deriv (deriv σ) t + f t ^ 2 * σ t - (deriv f t / f t) * deriv σ t - f t ^ 2 / σ t ^ 3) ↔
      f t ^ 2 = ω ^ 2 ∧ deriv m t / m t = -(deriv f t / f t) ∧ τt t = ω ^ 2 := by
  constructor
  · intro h
    have h1 := h (fun _ ↦ 1) (fun _ ↦ by norm_num) contDiff_const
    have h2 := h (fun _ ↦ 2) (fun _ ↦ by norm_num) contDiff_const
    simp only [deriv_const, mul_zero, add_zero, sub_zero, one_pow, div_one, mul_one] at h1 h2
    have hτ_eq : τt t = ω ^ 2 := by linarith
    have hf2_eq : f t ^ 2 = ω ^ 2 := by
      rw [hτ_eq] at h2
      linarith
    have hexp_pos : ∀ r : ℝ, 0 < Real.exp (r - t) := fun r ↦ Real.exp_pos (r - t)
    have hexp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ Real.exp (r - t)) :=
      Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)
    have h3 := h (fun r ↦ Real.exp (r - t)) hexp_pos hexp_cd
    have hd_exp : deriv (fun r : ℝ ↦ Real.exp (r - t)) t = 1 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ r - t) 1 t := (hasDerivAt_id' t).sub_const t
      have hc := hlin.exp
      simp [hc.deriv]
    rw [hd_exp, sub_self, Real.exp_zero, hτ_eq, hf2_eq] at h3
    have hdamp : deriv m t / m t = -(deriv f t / f t) := by linarith
    exact ⟨hf2_eq, hdamp, hτ_eq⟩
  · rintro ⟨hf2, hdamp, hτ⟩ σ _ _
    rw [hf2, hdamp, hτ]
    ring

/-- Global structural comparison between `(3.5)` and `(3.7)` (`main.tex:204-205`):
for differentiable nowhere-vanishing `f` and `m`, the two differential operators coincide at every
`t : ℝ` on all smooth positive functions only in the stationary constant-mass, constant-`f`
regime (`f ≡ f 0` with `f 0 ^ 2 = ω ^ 2`, `m ≡ m 0`, and `τt ≡ ω ^ 2`), in which case the
solution predicates are identical. -/
theorem modifiedErmakov_eq_fringTenney_global {ω : ℝ} {m τt f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hm_diff : Differentiable ℝ m)
    (hf_ne : ∀ t : ℝ, f t ≠ 0) (hm_ne : ∀ t : ℝ, m t ≠ 0)
    (h : ∀ t : ℝ, ∀ σ : ℝ → ℝ, (∀ r : ℝ, 0 < σ r) → ContDiff ℝ (⊤ : ℕ∞) σ →
      deriv (deriv σ) t + ω ^ 2 * σ t + (deriv m t / m t) * deriv σ t - τt t / σ t ^ 3 =
        deriv (deriv σ) t + f t ^ 2 * σ t - (deriv f t / f t) * deriv σ t - f t ^ 2 / σ t ^ 3) :
    (∀ t : ℝ, f t = f 0) ∧ f 0 ^ 2 = ω ^ 2 ∧ (∀ t : ℝ, m t = m 0) ∧
      (∀ t : ℝ, τt t = ω ^ 2) ∧
      (∀ σ : ℝ → ℝ, IsModifiedErmakovSol ω m τt σ ↔ IsFringTenneySol f σ) := by
  have hpt : ∀ t : ℝ, f t ^ 2 = ω ^ 2 ∧ deriv m t / m t = -(deriv f t / f t) ∧ τt t = ω ^ 2 :=
    fun t ↦ modifiedErmakov_eq_fringTenney_at_iff.mp (h t)
  have hdf_zero : ∀ t : ℝ, deriv f t = 0 := fun t ↦ by
    have hsq_const : (fun r : ℝ ↦ f r ^ 2) = fun _ ↦ ω ^ 2 := funext fun r ↦ (hpt r).1
    have hd1 : HasDerivAt (fun r : ℝ ↦ f r ^ 2) (2 * f t * deriv f t) t := by
      simpa [pow_one, mul_assoc] using (hf_diff t).hasDerivAt.fun_pow 2
    have hd2 : HasDerivAt (fun r : ℝ ↦ f r ^ 2) 0 t := by
      rw [hsq_const]
      exact hasDerivAt_const t (ω ^ 2)
    have heq : 2 * f t * deriv f t = 0 := hd1.unique hd2
    have h2f : 2 * f t ≠ 0 := mul_ne_zero (by norm_num) (hf_ne t)
    exact (mul_eq_zero.mp heq).resolve_left h2f
  have hf_const : ∀ t : ℝ, f t = f 0 :=
    fun t ↦ is_const_of_deriv_eq_zero hf_diff hdf_zero t 0
  have hdm_zero : ∀ t : ℝ, deriv m t = 0 := fun t ↦ by
    have hdamp := (hpt t).2.1
    rw [hdf_zero t, zero_div, neg_zero] at hdamp
    exact (div_eq_zero_iff.mp hdamp).resolve_right (hm_ne t)
  have hm_const : ∀ t : ℝ, m t = m 0 :=
    fun t ↦ is_const_of_deriv_eq_zero hm_diff hdm_zero t 0
  refine ⟨hf_const, (hpt 0).1, hm_const, fun t ↦ (hpt t).2.2, fun σ ↦ ?_⟩
  rw [isModifiedErmakovSol_iff, isFringTenneySol_iff]
  constructor
  · intro hσ t
    obtain ⟨_, hσ_ne, _, hσd, hσ'd, hode⟩ := hσ t
    refine ⟨hf_ne t, hσ_ne, hf_diff t, hσd, hσ'd, ?_⟩
    rw [hdf_zero t, zero_div, zero_mul, sub_zero, (hpt t).1]
    rw [hdm_zero t, zero_div, zero_mul, add_zero, (hpt t).2.2] at hode
    exact hode
  · intro hσ t
    obtain ⟨_, hσ_ne, _, hσd, hσ'd, hode⟩ := hσ t
    refine ⟨hm_ne t, hσ_ne, hm_diff t, hσd, hσ'd, ?_⟩
    rw [hdm_zero t, zero_div, zero_mul, add_zero, (hpt t).2.2]
    rw [hdf_zero t, zero_div, zero_mul, sub_zero, (hpt t).1] at hode
    exact hode

/-- Converse structural coincidence: for constant nonzero `f ≡ f₀` (`f₀^2 = ω^2`), constant
nonzero `m ≡ m₀`, and `τt ≡ ω^2`, Eqs. `(3.5)` and `(3.7)` have the exact same solutions. -/
theorem isModifiedErmakovSol_iff_isFringTenneySol_const {ω m₀ f₀ : ℝ}
    (hm₀ : m₀ ≠ 0) (hf₀ : f₀ ≠ 0) (hsq : f₀ ^ 2 = ω ^ 2) (σ : ℝ → ℝ) :
    IsModifiedErmakovSol ω (fun _ ↦ m₀) (fun _ ↦ ω ^ 2) σ ↔
      IsFringTenneySol (fun _ ↦ f₀) σ := by
  rw [isModifiedErmakovSol_iff, isFringTenneySol_iff]
  constructor
  · intro h t
    obtain ⟨_, hσ_ne, _, hσd, hσ'd, hode⟩ := h t
    refine ⟨hf₀, hσ_ne, differentiableAt_const f₀, hσd, hσ'd, ?_⟩
    simp only [deriv_const, zero_div, zero_mul, sub_zero, add_zero] at hode ⊢
    rw [hsq]
    exact hode
  · intro h t
    obtain ⟨_, hσ_ne, _, hσd, hσ'd, hode⟩ := h t
    refine ⟨hm₀, hσ_ne, differentiableAt_const m₀, hσd, hσ'd, ?_⟩
    simp only [deriv_const, zero_div, zero_mul, sub_zero, add_zero] at hode ⊢
    rw [hsq] at hode
    exact hode

/-! ### 5. Differentiation `(3.8)`–`(3.9)` and Compatibility ODE `(3.10)` -/

/-- Explicit derivative of `ε` from Eq. `(3.6)` giving Eq. `(3.8)` (`main.tex:209`). -/
theorem hasDerivAt_eps_eq3_8 {m τ σ ε : ℝ → ℝ} {t : ℝ}
    (hε : ε = fun u ↦ m u ^ 2 * deriv σ u ^ 2 + τ (σ u) * m u ^ 2 / σ u ^ 2)
    (hm : DifferentiableAt ℝ m t) (hσ : DifferentiableAt ℝ σ t)
    (hσ' : DifferentiableAt ℝ (deriv σ) t) (hτ : DifferentiableAt ℝ τ (σ t))
    (hσ_ne : σ t ≠ 0) :
    HasDerivAt ε
      (2 * m t * deriv m t * deriv σ t ^ 2 + 2 * deriv σ t * deriv (deriv σ) t * m t ^ 2 +
        (1 / σ t ^ 2) * (2 * m t * deriv m t * τ (σ t) + m t ^ 2 * deriv τ (σ t) * deriv σ t) -
        2 * m t ^ 2 * τ (σ t) * deriv σ t / σ t ^ 3) t := by
  rw [hε]
  have hm2 : HasDerivAt (fun u ↦ m u ^ 2) (2 * m t * deriv m t) t := by
    simpa [pow_one, mul_assoc] using hm.hasDerivAt.fun_pow 2
  have hσ'2 : HasDerivAt (fun u ↦ deriv σ u ^ 2) (2 * deriv σ t * deriv (deriv σ) t) t := by
    simpa [pow_one, mul_assoc] using hσ'.hasDerivAt.fun_pow 2
  have hσ2 : HasDerivAt (fun u ↦ σ u ^ 2) (2 * σ t * deriv σ t) t := by
    simpa [pow_one, mul_assoc] using hσ.hasDerivAt.fun_pow 2
  have hτcomp : HasDerivAt (fun u ↦ τ (σ u)) (deriv τ (σ t) * deriv σ t) t :=
    hτ.hasDerivAt.comp t hσ.hasDerivAt
  have hterm1 : HasDerivAt (fun u ↦ m u ^ 2 * deriv σ u ^ 2)
      ((2 * m t * deriv m t) * deriv σ t ^ 2 + m t ^ 2 * (2 * deriv σ t * deriv (deriv σ) t)) t :=
    hm2.mul hσ'2
  have hnum : HasDerivAt (fun u ↦ τ (σ u) * m u ^ 2)
      ((deriv τ (σ t) * deriv σ t) * m t ^ 2 + τ (σ t) * (2 * m t * deriv m t)) t :=
    hτcomp.mul hm2
  have hterm2 : HasDerivAt (fun u ↦ τ (σ u) * m u ^ 2 / σ u ^ 2)
      ((((deriv τ (σ t) * deriv σ t) * m t ^ 2 + τ (σ t) * (2 * m t * deriv m t)) * σ t ^ 2 -
          (τ (σ t) * m t ^ 2) * (2 * σ t * deriv σ t)) / (σ t ^ 2) ^ 2) t :=
    hnum.div hσ2 (pow_ne_zero 2 hσ_ne)
  refine (hterm1.add hterm2).congr_deriv ?_
  field_simp [hσ_ne]
  ring

/-- Formula `(3.8)` for `deriv ε t`. -/
theorem deriv_eps_eq3_8 {m τ σ ε : ℝ → ℝ} {t : ℝ}
    (hε : ε = fun u ↦ m u ^ 2 * deriv σ u ^ 2 + τ (σ u) * m u ^ 2 / σ u ^ 2)
    (hm : DifferentiableAt ℝ m t) (hσ : DifferentiableAt ℝ σ t)
    (hσ' : DifferentiableAt ℝ (deriv σ) t) (hτ : DifferentiableAt ℝ τ (σ t))
    (hσ_ne : σ t ≠ 0) :
    deriv ε t =
      2 * m t * deriv m t * deriv σ t ^ 2 + 2 * deriv σ t * deriv (deriv σ) t * m t ^ 2 +
        (1 / σ t ^ 2) * (2 * m t * deriv m t * τ (σ t) + m t ^ 2 * deriv τ (σ t) * deriv σ t) -
        2 * m t ^ 2 * τ (σ t) * deriv σ t / σ t ^ 3 :=
  (hasDerivAt_eps_eq3_8 hε hm hσ hσ' hτ hσ_ne).deriv

/-- Under Eq. `(3.1)` (`δ = -m σ' σ`), Eq. `(2.10)` (`ε' = 2 δ m ω^2`) is equivalent to Eq. `(3.9)`
(`ε' = -2 m^2 ω^2 σ σ'`). -/
theorem eq2_10_iff_eq3_9 {ω : ℝ} {m σ δ ε : ℝ → ℝ} {t : ℝ}
    (h31 : δ t = -m t * deriv σ t * σ t) :
    deriv ε t = 2 * δ t * m t * ω ^ 2 ↔
      deriv ε t = -2 * m t ^ 2 * ω ^ 2 * σ t * deriv σ t := by
  rw [h31]
  constructor <;> intro h <;> linarith

/-- Explicit derivative of the conserved quantity `m(t)^2 τ(σ(t))`. -/
theorem hasDerivAt_mass_sq_mul_tau {m τ σ : ℝ → ℝ} {t : ℝ}
    (hm : DifferentiableAt ℝ m t) (hσ : DifferentiableAt ℝ σ t)
    (hτ : DifferentiableAt ℝ τ (σ t)) :
    HasDerivAt (fun u ↦ m u ^ 2 * τ (σ u))
      (2 * m t * deriv m t * τ (σ t) + m t ^ 2 * deriv τ (σ t) * deriv σ t) t := by
  have hm2 : HasDerivAt (fun u ↦ m u ^ 2) (2 * m t * deriv m t) t := by
    simpa [pow_one, mul_assoc] using hm.hasDerivAt.fun_pow 2
  have hτcomp : HasDerivAt (fun u ↦ τ (σ u)) (deriv τ (σ t) * deriv σ t) t :=
    hτ.hasDerivAt.comp t hσ.hasDerivAt
  refine (hm2.mul hτcomp).congr_deriv ?_
  ring

/-- Along a solution of `(3.5)` with `ε` given by `(3.6)`, the discrepancy between `(3.8)` and
`(3.9)` is exactly `(d/dt (m(t)^2 τ(σ(t)))) / σ(t)^2`. -/
theorem deriv_eps_add_eq_deriv_mass_sq_mul_tau_div {ω : ℝ} {m τ σ ε : ℝ → ℝ} {t : ℝ}
    (hsol : IsModifiedErmakovSol ω m (τ ∘ σ) σ)
    (hε : ε = fun u ↦ m u ^ 2 * deriv σ u ^ 2 + τ (σ u) * m u ^ 2 / σ u ^ 2)
    (hτ : DifferentiableAt ℝ τ (σ t)) :
    deriv ε t + 2 * m t ^ 2 * ω ^ 2 * σ t * deriv σ t =
      deriv (fun u ↦ m u ^ 2 * τ (σ u)) t / σ t ^ 2 := by
  obtain ⟨hm_ne, hσ_ne, hmd, hσd, hσ'd, hode⟩ := hsol t
  rw [deriv_eps_eq3_8 hε hmd hσd hσ'd hτ hσ_ne,
    (hasDerivAt_mass_sq_mul_tau hmd hσd hτ).deriv]
  simp only [Function.comp_apply] at hode
  have hd2 : deriv (deriv σ) t =
      τ (σ t) / σ t ^ 3 - ω ^ 2 * σ t - (deriv m t / m t) * deriv σ t := by
    linarith
  rw [hd2]
  field_simp [hm_ne, hσ_ne]
  ring

/-- Conservation law underlying Eq. `(3.10)`: when `m t ≠ 0` and `deriv σ t ≠ 0`,
`d/dt (m(t)^2 τ(σ(t))) = 0` is equivalent to `τ'(σ(t)) + 2 (m'(t) / (m(t) σ'(t))) τ(σ(t)) = 0`. -/
theorem deriv_mass_sq_mul_tau_eq_zero_iff_eq3_10 {m τ σ : ℝ → ℝ} {t : ℝ}
    (hm : DifferentiableAt ℝ m t) (hσ : DifferentiableAt ℝ σ t)
    (hτ : DifferentiableAt ℝ τ (σ t)) (hm_ne : m t ≠ 0) (hσ'_ne : deriv σ t ≠ 0) :
    deriv (fun u ↦ m u ^ 2 * τ (σ u)) t = 0 ↔
      deriv τ (σ t) + 2 * (deriv m t / (m t * deriv σ t)) * τ (σ t) = 0 := by
  rw [(hasDerivAt_mass_sq_mul_tau hm hσ hτ).deriv]
  have hfac : m t ^ 2 * deriv σ t ≠ 0 := mul_ne_zero (pow_ne_zero 2 hm_ne) hσ'_ne
  have hid :
      2 * m t * deriv m t * τ (σ t) + m t ^ 2 * deriv τ (σ t) * deriv σ t =
        (m t ^ 2 * deriv σ t) *
          (deriv τ (σ t) + 2 * (deriv m t / (m t * deriv σ t)) * τ (σ t)) := by
    field_simp [hm_ne, hσ'_ne]
    ring
  rw [hid, mul_eq_zero]
  exact or_iff_right hfac

/-- Equivalence between Eq. `(2.10)` and the compatibility ODE `(3.10)` (`main.tex:214-216`):
under the modified Ermakov–Pinney equation `(3.5)`, Eq. `(3.1)`, Eq. `(3.6)`, `deriv σ t ≠ 0`,
and differentiability of `τ` at `σ t`, Eq. `(2.10)` holds at `t` iff `(3.10)` holds at `t`. -/
theorem eq2_10_iff_eq3_10 {ω : ℝ} {m τ σ δ ε : ℝ → ℝ} {t : ℝ}
    (hsol : IsModifiedErmakovSol ω m (τ ∘ σ) σ)
    (h31 : δ t = -m t * deriv σ t * σ t)
    (hε : ε = fun u ↦ m u ^ 2 * deriv σ u ^ 2 + τ (σ u) * m u ^ 2 / σ u ^ 2)
    (hτ : DifferentiableAt ℝ τ (σ t)) (hσ'_ne : deriv σ t ≠ 0) :
    deriv ε t = 2 * δ t * m t * ω ^ 2 ↔
      deriv τ (σ t) + 2 * (deriv m t / (m t * deriv σ t)) * τ (σ t) = 0 := by
  obtain ⟨hm_ne, hσ_ne, hmd, hσd, _, _⟩ := hsol t
  rw [eq2_10_iff_eq3_9 h31]
  have hstep :
      deriv ε t = -2 * m t ^ 2 * ω ^ 2 * σ t * deriv σ t ↔
        deriv ε t + 2 * m t ^ 2 * ω ^ 2 * σ t * deriv σ t = 0 := by
    constructor <;> intro h <;> linarith
  rw [hstep, deriv_eps_add_eq_deriv_mass_sq_mul_tau_div hsol hε hτ, div_eq_zero_iff]
  rw [or_iff_left (pow_ne_zero 2 hσ_ne)]
  exact deriv_mass_sq_mul_tau_eq_zero_iff_eq3_10 hmd hσd hτ hm_ne hσ'_ne

/-- Global conservation law from Eq. `(3.10)`: if `m`, `σ` are differentiable, `τ` is
differentiable along `σ`, `m` and `σ'` never vanish, and `(3.10)` holds for all `t : ℝ`, then
`m(t)^2 τ(σ(t))` is constant in `t`. -/
theorem const_mass_sq_mul_tau_of_eq3_10 {m τ σ : ℝ → ℝ}
    (hm : Differentiable ℝ m) (hσ : Differentiable ℝ σ)
    (hτ : ∀ t : ℝ, DifferentiableAt ℝ τ (σ t))
    (hm_ne : ∀ t : ℝ, m t ≠ 0) (hσ'_ne : ∀ t : ℝ, deriv σ t ≠ 0)
    (h310 : ∀ t : ℝ, deriv τ (σ t) + 2 * (deriv m t / (m t * deriv σ t)) * τ (σ t) = 0) :
    ∀ t : ℝ, m t ^ 2 * τ (σ t) = m 0 ^ 2 * τ (σ 0) := by
  have hdiff : Differentiable ℝ (fun u ↦ m u ^ 2 * τ (σ u)) :=
    fun t ↦ (hasDerivAt_mass_sq_mul_tau (hm t) (hσ t) (hτ t)).differentiableAt
  have hzero : ∀ t : ℝ, deriv (fun u ↦ m u ^ 2 * τ (σ u)) t = 0 := fun t ↦
    (deriv_mass_sq_mul_tau_eq_zero_iff_eq3_10 (hm t) (hσ t) (hτ t) (hm_ne t) (hσ'_ne t)).mpr
      (h310 t)
  exact fun t ↦ is_const_of_deriv_eq_zero hdiff hzero t 0

end Papers.arxiv_2103_10662
