module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Fliess, Cédric Join, Alberto
   d'Onofrio, "Feedback control of social distancing for COVID-19 via elementary formulae",
   arXiv:2110.01712 (v2), https://arxiv.org/abs/2110.01712, DOI:
   https://doi.org/10.1016/j.ifacol.2022.09.134. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SIR and SEIR Epidemic Models, Differential Flatness, and Identifiability

This module formalizes Section 2 (``) of Fliess, Join, and d'Onofrio
(`arXiv:2110.01712v2`):

1. **Classical SIR and SEIR ODE systems and population conservation**:
   - `IsSIRSolution` and `IsTimeVaryingSIRSolution` (`\eqref{SIR}`, `\eqref{1}`), and
     population conservation `sir_sum_const` (`S + I + R = 1`).
   - `IsSEIRSolution` (`\eqref{SEIR}`, `\eqref{inv}`), and population conservation
     `seir_sum_const` (`S + E + I + R = 1`).
2. **Differential flatness with flat output `R`**:
   - Recovery maps `sirFlatI`, `sirFlatS`, `sirFlatBeta`, and `sirFlatBetaAlt` (`\eqref{a}`,
     `\eqref{b}`, `\eqref{c}`), forward flatness `sir_flatness_complete`, converse trajectory
     generation `isSIRSolution_of_flatOutput`, and time-varying recovery rate flatness
     `sir_timeVarying_flatness` (Remark 1).
   - Recovery maps `seirFlatI`, `seirFlatE`, `seirFlatS`, and `seirFlatBeta`, forward flatness
     `seir_flatness_complete`, and converse trajectory generation `isSEIRSolution_of_flatOutput`.
3. **Rational identifiability of the recovery rate `γ`**:
   - Algebraic relation `sir_gamma_rational_relation` from `\eqref{c}`, exact recovery
     `sir_timeVarying_gamma_identifiable` for time-varying `γ`, and explicit counterexample
     `erratum_bb_counterexample` to the sign-flipped formula `\eqref{bb}`.

## Main declarations

* `IsSIRSolution`, `IsTimeVaryingSIRSolution`, `sir_sum_const`.
* `sirFlatI`, `sirFlatS`, `sirFlatBeta`, `sirFlatBetaAlt`, `sir_flatness_complete`,
  `isSIRSolution_of_flatOutput`, `sir_timeVarying_flatness`.
* `IsSEIRSolution`, `seir_sum_const`, `seirFlatI`, `seirFlatE`, `seirFlatS`, `seirFlatBeta`,
  `seir_flatness_complete`, `isSEIRSolution_of_flatOutput`.
* `sir_gamma_rational_relation`, `sir_timeVarying_gamma_identifiable`, `erratum_bb_counterexample`.

## Source correspondence

- `CovidMATHMOD22_arXiv.tex` (`arXiv:2110.01712v2`,
  Section ``):
  - `\eqref{SIR}`, `\eqref{1}`: `IsSIRSolution`, `sir_sum_const`.
  - `\eqref{a}`, `\eqref{b}`, `\eqref{c}`: `sirFlatI`, `sirFlatS`, `sirFlatBeta`,
    `sirFlatBetaAlt`, `sir_flatness_complete`, `isSIRSolution_of_flatOutput`.
  - Remark 1 (`CovidMATHMOD22_arXiv.tex:156-159`): `IsTimeVaryingSIRSolution`,
    `sir_timeVarying_flatness`.
  - `\eqref{SEIR}`, `\eqref{inv}`: `IsSEIRSolution`, `seir_sum_const`, `seirFlatI`, `seirFlatE`,
    `seirFlatS`, `seirFlatBeta`, `seir_flatness_complete`, `isSEIRSolution_of_flatOutput`.
  - Section 2.4 & Remark 2 (``): `sir_gamma_rational_relation`,
    `sir_timeVarying_gamma_identifiable`, `erratum_bb_counterexample`.

## Formalization Notes

- In Remark 2 (``, `CovidMATHMOD22_arXiv.tex:199`), the compiled text prints
  `γ = (deriv I - β * I * S) / I`, which reverses the sign of `γ` relative to `\eqref{SIR}`
  (`deriv I = β * I * S - γ * I`). Formalized as `erratum_bb_counterexample` and repaired in
  `sir_timeVarying_gamma_identifiable`.
-/

public section

namespace Papers.arxiv_2110_01712

/-! ### 1. The SIR Model and Differential Flatness -/

section SIRModel

/-- Classical global solution `(S, I, R)` of the controlled SIR ODE system with constant recovery
rate `γ` and time-varying infection rate `β`:
`S' = -β * I * S`, `I' = β * I * S - γ * I`, `R' = γ * I`. -/
def IsSIRSolution (γ : ℝ) (β S I R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt S (-β t * I t * S t) t ∧
    HasDerivAt I (β t * I t * S t - γ * I t) t ∧
    HasDerivAt R (γ * I t) t

/-- Definitional unfolding of `IsSIRSolution`. -/
theorem isSIRSolution_def (γ : ℝ) (β S I R : ℝ → ℝ) :
    IsSIRSolution γ β S I R =
      (∀ t : ℝ,
        HasDerivAt S (-β t * I t * S t) t ∧
        HasDerivAt I (β t * I t * S t - γ * I t) t ∧
        HasDerivAt R (γ * I t) t) := by rfl

/-- Equational characterization of `IsSIRSolution`. -/
@[simp, grind =]
theorem isSIRSolution_iff {γ : ℝ} {β S I R : ℝ → ℝ} :
    IsSIRSolution γ β S I R ↔
      ∀ t : ℝ,
        HasDerivAt S (-β t * I t * S t) t ∧
        HasDerivAt I (β t * I t * S t - γ * I t) t ∧
        HasDerivAt R (γ * I t) t := by rfl

/-- Classical global solution `(S, I, R)` of the controlled SIR ODE system with time-varying
recovery rate `γ : ℝ → ℝ` and infection rate `β : ℝ → ℝ`. -/
def IsTimeVaryingSIRSolution (γ β S I R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt S (-β t * I t * S t) t ∧
    HasDerivAt I (β t * I t * S t - γ t * I t) t ∧
    HasDerivAt R (γ t * I t) t

/-- Definitional unfolding of `IsTimeVaryingSIRSolution`. -/
theorem isTimeVaryingSIRSolution_def (γ β S I R : ℝ → ℝ) :
    IsTimeVaryingSIRSolution γ β S I R =
      (∀ t : ℝ,
        HasDerivAt S (-β t * I t * S t) t ∧
        HasDerivAt I (β t * I t * S t - γ t * I t) t ∧
        HasDerivAt R (γ t * I t) t) := by rfl

/-- Equational characterization of `IsTimeVaryingSIRSolution`. -/
@[simp, grind =]
theorem isTimeVaryingSIRSolution_iff {γ β S I R : ℝ → ℝ} :
    IsTimeVaryingSIRSolution γ β S I R ↔
      ∀ t : ℝ,
        HasDerivAt S (-β t * I t * S t) t ∧
        HasDerivAt I (β t * I t * S t - γ t * I t) t ∧
        HasDerivAt R (γ t * I t) t := by rfl

/-- Total population `S + I + R` is invariant along any SIR trajectory. -/
theorem sir_sum_const {γ : ℝ → ℝ} {β S I R : ℝ → ℝ}
    (hsol : IsTimeVaryingSIRSolution γ β S I R) (t t₀ : ℝ) :
    S t + I t + R t = S t₀ + I t₀ + R t₀ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ S r + I r + R r) 0 s := fun s ↦ by
    obtain ⟨hS, hI, hR⟩ := hsol s
    refine ((hS.add hI).add hR).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t t₀

/-- Flatness recovery formula for the infectious fraction `I(t) = deriv R t / γ`. -/
noncomputable def sirFlatI (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv R t / γ

/-- Definitional expression for `sirFlatI`. -/
theorem sirFlatI_def (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    sirFlatI γ R t = deriv R t / γ := by rfl

/-- Pointwise evaluation of `sirFlatI`. -/
@[simp, grind =]
lemma sirFlatI_apply (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    sirFlatI γ R t = deriv R t / γ := by rfl

/-- Flatness recovery formula for the susceptible fraction `S(t) = 1 - R(t) - deriv R t / γ`
under the normalization `S + I + R = 1`. -/
noncomputable def sirFlatS (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - R t - deriv R t / γ

/-- Definitional expression for `sirFlatS`. -/
theorem sirFlatS_def (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    sirFlatS γ R t = 1 - R t - deriv R t / γ := by rfl

/-- Pointwise evaluation of `sirFlatS`. -/
@[simp, grind =]
lemma sirFlatS_apply (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    sirFlatS γ R t = 1 - R t - deriv R t / γ := by rfl

/-- Flatness recovery formula for the infection rate `β(t) = -deriv S t / (I t * S t)`
expressed purely in terms of the flat output `R`. -/
noncomputable def sirFlatBeta (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (sirFlatS γ R) t / (sirFlatI γ R t * sirFlatS γ R t)

/-- Definitional expression for `sirFlatBeta`. -/
theorem sirFlatBeta_def (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    sirFlatBeta γ R t = -deriv (sirFlatS γ R) t / (sirFlatI γ R t * sirFlatS γ R t) := by rfl

/-- Pointwise evaluation of `sirFlatBeta`. -/
@[simp, grind =]
lemma sirFlatBeta_apply (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    sirFlatBeta γ R t = -deriv (sirFlatS γ R) t / (sirFlatI γ R t * sirFlatS γ R t) := by rfl

/-- Equivalent flatness formula for `β(t)` in terms of `I` and `S`: `(deriv I t / I t + γ) / S t`.
-/
noncomputable def sirFlatBetaAlt (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv (sirFlatI γ R) t / sirFlatI γ R t + γ) / sirFlatS γ R t

/-- Definitional expression for `sirFlatBetaAlt`. -/
theorem sirFlatBetaAlt_def (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    sirFlatBetaAlt γ R t = (deriv (sirFlatI γ R) t / sirFlatI γ R t + γ) / sirFlatS γ R t := by
  rfl

/-- Pointwise evaluation of `sirFlatBetaAlt`. -/
@[simp, grind =]
lemma sirFlatBetaAlt_apply (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    sirFlatBetaAlt γ R t = (deriv (sirFlatI γ R) t / sirFlatI γ R t + γ) / sirFlatS γ R t := by
  rfl

/-- **Forward differential flatness of the SIR model**: along any normalized (`S + I + R = 1`)
solution of `\eqref{SIR}` with `γ ≠ 0`, `I t ≠ 0`, and `S t ≠ 0`, the variables `I`, `S`, and `β`
are recovered from `R` by `sirFlatI`, `sirFlatS`, `sirFlatBeta`, and `sirFlatBetaAlt`. -/
theorem sir_flatness_complete {γ : ℝ} {β S I R : ℝ → ℝ} (hγ : γ ≠ 0)
    (hsol : IsSIRSolution γ β S I R) (hnorm : ∀ s : ℝ, S s + I s + R s = 1)
    {t : ℝ} (hIt : I t ≠ 0) (hSt : S t ≠ 0) :
    I t = sirFlatI γ R t ∧
    S t = sirFlatS γ R t ∧
    β t = sirFlatBeta γ R t ∧
    β t = sirFlatBetaAlt γ R t := by
  have hI_eq : I = sirFlatI γ R := funext fun s ↦ by
    obtain ⟨_, _, hR⟩ := hsol s
    rw [sirFlatI_apply, hR.deriv, mul_div_cancel_left₀ _ hγ]
  have hS_eq : S = sirFlatS γ R := funext fun s ↦ by
    have hIs := congrFun hI_eq s
    rw [sirFlatS_apply, ← sirFlatI_apply, ← hIs]
    linarith [hnorm s]
  obtain ⟨hS, hI, _⟩ := hsol t
  have hbeta1 : β t = sirFlatBeta γ R t := by
    rw [sirFlatBeta_apply, ← hS_eq, ← hI_eq, hS.deriv]
    field_simp [hIt, hSt]
  have hbeta2 : β t = sirFlatBetaAlt γ R t := by
    rw [sirFlatBetaAlt_apply, ← hS_eq, ← hI_eq, hI.deriv]
    field_simp [hIt, hSt]
    ring
  exact ⟨congrFun hI_eq t, congrFun hS_eq t, hbeta1, hbeta2⟩

/-- **Converse flatness / open-loop trajectory synthesis for SIR**: any globally twice
differentiable output trajectory `R` satisfying `γ ≠ 0`, `sirFlatI γ R t ≠ 0`, and
`sirFlatS γ R t ≠ 0` generates a global classical SIR solution `(sirFlatS γ R, sirFlatI γ R, R)`
with open-loop control `sirFlatBeta γ R` and conserved total population `1`. -/
theorem isSIRSolution_of_flatOutput {γ : ℝ} {R : ℝ → ℝ} (hγ : γ ≠ 0)
    (hR1 : Differentiable ℝ R) (hR2 : Differentiable ℝ (deriv R))
    (hI_ne : ∀ t : ℝ, sirFlatI γ R t ≠ 0) (hS_ne : ∀ t : ℝ, sirFlatS γ R t ≠ 0) :
    IsSIRSolution γ (sirFlatBeta γ R) (sirFlatS γ R) (sirFlatI γ R) R ∧
      ∀ t : ℝ, sirFlatS γ R t + sirFlatI γ R t + R t = 1 := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hS_diff : DifferentiableAt ℝ (sirFlatS γ R) t := by
      have hfun : sirFlatS γ R = fun s ↦ 1 - R s - deriv R s / γ := rfl
      rw [hfun]
      exact ((differentiableAt_const (1 : ℝ)).sub (hR1 t)).sub ((hR2 t).div_const γ)
    have hI_deriv : HasDerivAt (sirFlatI γ R) (deriv (deriv R) t / γ) t := by
      have hfun : sirFlatI γ R = fun s ↦ deriv R s / γ := rfl
      rw [hfun]
      exact (hR2 t).hasDerivAt.div_const γ
    have hS_deriv : HasDerivAt (sirFlatS γ R) (-deriv R t - deriv (deriv R) t / γ) t := by
      have hfun : sirFlatS γ R = fun s ↦ 1 - R s - deriv R s / γ := rfl
      rw [hfun]
      refine (((hasDerivAt_const t (1 : ℝ)).sub (hR1 t).hasDerivAt).sub
        ((hR2 t).hasDerivAt.div_const γ)).congr_deriv ?_
      ring
    have hR_deriv : HasDerivAt R (γ * sirFlatI γ R t) t := by
      refine (hR1 t).hasDerivAt.congr_deriv ?_
      rw [sirFlatI_apply, mul_div_cancel₀ _ hγ]
    have hIt := hI_ne t
    have hSt := hS_ne t
    have hdRt : deriv R t ≠ 0 := by
      intro h0
      apply hIt
      simp [sirFlatI_apply, h0]
    refine ⟨?_, ?_, hR_deriv⟩
    · refine hS_diff.hasDerivAt.congr_deriv ?_
      rw [sirFlatBeta_apply]
      field_simp [hIt, hSt]
    · refine hI_deriv.congr_deriv ?_
      rw [sirFlatBeta_apply, hS_deriv.deriv, sirFlatI_apply]
      field_simp [hγ, hSt, hdRt]
      ring
  · rw [sirFlatS_apply, sirFlatI_apply]
    ring

/-- **Time-varying recovery rate flatness**: when `γ : ℝ → ℝ` is differentiable and
nonvanishing along a normalized SIR trajectory (`S + I + R = 1`), `I = deriv R / γ` and
`S = 1 - R - deriv R / γ` still hold, while `deriv S` and `β = -deriv S / (I * S)` depend
explicitly on `deriv γ`. -/
theorem sir_timeVarying_flatness {γ β S I R : ℝ → ℝ}
    (hγ_diff : Differentiable ℝ γ) (hγ_ne : ∀ s : ℝ, γ s ≠ 0)
    (hsol : IsTimeVaryingSIRSolution γ β S I R) (hnorm : ∀ s : ℝ, S s + I s + R s = 1)
    (hdR : Differentiable ℝ (deriv R)) {t : ℝ} (hIt : I t ≠ 0) (hSt : S t ≠ 0) :
    I t = deriv R t / γ t ∧
    S t = 1 - R t - deriv R t / γ t ∧
    HasDerivAt S
      (-deriv R t - (deriv (deriv R) t * γ t - deriv R t * deriv γ t) / (γ t) ^ 2) t ∧
    β t =
      (deriv R t + (deriv (deriv R) t * γ t - deriv R t * deriv γ t) / (γ t) ^ 2) /
        ((deriv R t / γ t) * (1 - R t - deriv R t / γ t)) := by
  have hI_eq : I = fun s ↦ deriv R s / γ s := funext fun s ↦ by
    obtain ⟨_, _, hR⟩ := hsol s
    rw [hR.deriv, mul_div_cancel_left₀ _ (hγ_ne s)]
  have hS_eq : S = fun s ↦ 1 - R s - deriv R s / γ s := funext fun s ↦ by
    have hIs := congrFun hI_eq s
    linarith [hnorm s]
  obtain ⟨hS, _, hR⟩ := hsol t
  have hS_deriv : HasDerivAt S
      (-deriv R t - (deriv (deriv R) t * γ t - deriv R t * deriv γ t) / (γ t) ^ 2) t := by
    rw [hS_eq]
    refine (((hasDerivAt_const t (1 : ℝ)).sub hR).sub
      ((hdR t).hasDerivAt.div (hγ_diff t).hasDerivAt (hγ_ne t))).congr_deriv ?_
    rw [hR.deriv]
    field_simp [hγ_ne t]
    ring
  have hIt' : deriv R t / γ t ≠ 0 := by rw [← congrFun hI_eq t]; exact hIt
  have hSt' : 1 - R t - deriv R t / γ t ≠ 0 := by rw [← congrFun hS_eq t]; exact hSt
  have hbeta : β t =
      (deriv R t + (deriv (deriv R) t * γ t - deriv R t * deriv γ t) / (γ t) ^ 2) /
        ((deriv R t / γ t) * (1 - R t - deriv R t / γ t)) := by
    have h1 := hS.unique hS_deriv
    rw [congrFun hI_eq t, congrFun hS_eq t] at h1
    have hmul : -β t * ((deriv R t / γ t) * (1 - R t - deriv R t / γ t)) =
        -(deriv R t + (deriv (deriv R) t * γ t - deriv R t * deriv γ t) / (γ t) ^ 2) := by
      rw [← mul_assoc, h1]
      ring
    have hprod_ne : (deriv R t / γ t) * (1 - R t - deriv R t / γ t) ≠ 0 := mul_ne_zero hIt' hSt'
    exact eq_div_of_mul_eq hprod_ne (by linear_combination -hmul)
  exact ⟨congrFun hI_eq t, congrFun hS_eq t, hS_deriv, hbeta⟩

end SIRModel

/-! ### 2. Addendum on the SEIR Model and Differential Flatness -/

section SEIRModel

/-- Classical global solution `(S, E, I, R)` of the controlled SEIR ODE system `\eqref{SEIR}`:
`S' = -β * I * S`, `E' = β * I * S - α * E`, `I' = α * E - γ * I`, `R' = γ * I`. -/
def IsSEIRSolution (α γ : ℝ) (β S E I R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt S (-β t * I t * S t) t ∧
    HasDerivAt E (β t * I t * S t - α * E t) t ∧
    HasDerivAt I (α * E t - γ * I t) t ∧
    HasDerivAt R (γ * I t) t

/-- Definitional unfolding of `IsSEIRSolution`. -/
theorem isSEIRSolution_def (α γ : ℝ) (β S E I R : ℝ → ℝ) :
    IsSEIRSolution α γ β S E I R =
      (∀ t : ℝ,
        HasDerivAt S (-β t * I t * S t) t ∧
        HasDerivAt E (β t * I t * S t - α * E t) t ∧
        HasDerivAt I (α * E t - γ * I t) t ∧
        HasDerivAt R (γ * I t) t) := by rfl

/-- Equational characterization of `IsSEIRSolution`. -/
@[simp, grind =]
theorem isSEIRSolution_iff {α γ : ℝ} {β S E I R : ℝ → ℝ} :
    IsSEIRSolution α γ β S E I R ↔
      ∀ t : ℝ,
        HasDerivAt S (-β t * I t * S t) t ∧
        HasDerivAt E (β t * I t * S t - α * E t) t ∧
        HasDerivAt I (α * E t - γ * I t) t ∧
        HasDerivAt R (γ * I t) t := by rfl

/-- Total population `S + E + I + R` is invariant along any SEIR trajectory. -/
theorem seir_sum_const {α γ : ℝ} {β S E I R : ℝ → ℝ}
    (hsol : IsSEIRSolution α γ β S E I R) (t t₀ : ℝ) :
    S t + E t + I t + R t = S t₀ + E t₀ + I t₀ + R t₀ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ S r + E r + I r + R r) 0 s := fun s ↦ by
    obtain ⟨hS, hE, hI, hR⟩ := hsol s
    refine (((hS.add hE).add hI).add hR).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t t₀

/-- Flatness recovery formula for `I(t) = deriv R t / γ` in the SEIR model. -/
noncomputable def seirFlatI (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv R t / γ

/-- Definitional expression for `seirFlatI`. -/
theorem seirFlatI_def (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    seirFlatI γ R t = deriv R t / γ := by rfl

/-- Pointwise evaluation of `seirFlatI`. -/
@[simp, grind =]
lemma seirFlatI_apply (γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    seirFlatI γ R t = deriv R t / γ := by rfl

/-- Flatness recovery formula for the exposed fraction
`E(t) = (deriv (deriv R) t + γ * deriv R t) / (γ * α)` in the SEIR model. -/
noncomputable def seirFlatE (α γ : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv (deriv R) t + γ * deriv R t) / (γ * α)

/-- Definitional expression for `seirFlatE`. -/
theorem seirFlatE_def (α γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    seirFlatE α γ R t = (deriv (deriv R) t + γ * deriv R t) / (γ * α) := by rfl

/-- Pointwise evaluation of `seirFlatE`. -/
@[simp, grind =]
lemma seirFlatE_apply (α γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    seirFlatE α γ R t = (deriv (deriv R) t + γ * deriv R t) / (γ * α) := by rfl

/-- Flatness recovery formula for the susceptible fraction
`S(t) = 1 - R(t) - seirFlatI γ R t - seirFlatE α γ R t` in the SEIR model. -/
noncomputable def seirFlatS (α γ : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - R t - seirFlatI γ R t - seirFlatE α γ R t

/-- Definitional expression for `seirFlatS`. -/
theorem seirFlatS_def (α γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    seirFlatS α γ R t = 1 - R t - seirFlatI γ R t - seirFlatE α γ R t := by rfl

/-- Pointwise evaluation of `seirFlatS`. -/
@[simp, grind =]
lemma seirFlatS_apply (α γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    seirFlatS α γ R t = 1 - R t - seirFlatI γ R t - seirFlatE α γ R t := by rfl

/-- Flatness recovery formula for the infection rate `β(t) = -deriv S t / (I t * S t)`
in the SEIR model. -/
noncomputable def seirFlatBeta (α γ : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (seirFlatS α γ R) t / (seirFlatI γ R t * seirFlatS α γ R t)

/-- Definitional expression for `seirFlatBeta`. -/
theorem seirFlatBeta_def (α γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    seirFlatBeta α γ R t = -deriv (seirFlatS α γ R) t / (seirFlatI γ R t * seirFlatS α γ R t) := by
  rfl

/-- Pointwise evaluation of `seirFlatBeta`. -/
@[simp, grind =]
lemma seirFlatBeta_apply (α γ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    seirFlatBeta α γ R t = -deriv (seirFlatS α γ R) t / (seirFlatI γ R t * seirFlatS α γ R t) := by
  rfl

/-- **Forward differential flatness of the SEIR model**: along any normalized (`S + E + I + R = 1`)
solution of `\eqref{SEIR}` with `α ≠ 0`, `γ ≠ 0`, `I t ≠ 0`, `S t ≠ 0`, and twice differentiable
`R`, the variables `I`, `E`, `S`, and `β` are recovered from `R` by `seirFlatI`, `seirFlatE`,
`seirFlatS`, and `seirFlatBeta`. -/
theorem seir_flatness_complete {α γ : ℝ} {β S E I R : ℝ → ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hsol : IsSEIRSolution α γ β S E I R) (hnorm : ∀ s : ℝ, S s + E s + I s + R s = 1)
    (hdR : Differentiable ℝ (deriv R)) {t : ℝ} (hIt : I t ≠ 0) (hSt : S t ≠ 0) :
    I t = seirFlatI γ R t ∧
    E t = seirFlatE α γ R t ∧
    S t = seirFlatS α γ R t ∧
    β t = seirFlatBeta α γ R t := by
  have hI_eq : I = seirFlatI γ R := funext fun s ↦ by
    obtain ⟨_, _, _, hR⟩ := hsol s
    rw [seirFlatI_apply, hR.deriv, mul_div_cancel_left₀ _ hγ]
  have hE_eq : E = seirFlatE α γ R := funext fun s ↦ by
    obtain ⟨_, _, hI, _⟩ := hsol s
    have hIs := congrFun hI_eq s
    have hdI : deriv I s = deriv (deriv R) s / γ := by
      rw [hI_eq]
      exact ((hdR s).hasDerivAt.div_const γ).deriv
    have hEq : α * E s - γ * I s = deriv I s := hI.deriv.symm
    rw [seirFlatE_apply]
    have hEs : E s = (deriv I s + γ * I s) / α := by
      field_simp [hα]
      linarith
    rw [hEs, hdI, hIs, seirFlatI_apply]
    field_simp [hα, hγ]
  have hS_eq : S = seirFlatS α γ R := funext fun s ↦ by
    have hIs := congrFun hI_eq s
    have hEs := congrFun hE_eq s
    rw [seirFlatS_apply, ← hIs, ← hEs]
    linarith [hnorm s]
  obtain ⟨hS, _, _, _⟩ := hsol t
  have hbeta : β t = seirFlatBeta α γ R t := by
    rw [seirFlatBeta_apply, ← hS_eq, ← hI_eq, hS.deriv]
    field_simp [hIt, hSt]
  exact ⟨congrFun hI_eq t, congrFun hE_eq t, congrFun hS_eq t, hbeta⟩

/-- **Converse flatness / trajectory synthesis for SEIR**: any globally thrice differentiable
output trajectory `R` satisfying `α ≠ 0`, `γ ≠ 0`, `seirFlatI γ R t ≠ 0`, and
`seirFlatS α γ R t ≠ 0` generates a global classical SEIR solution with open-loop control
`seirFlatBeta α γ R` and conserved total population `1`. -/
theorem isSEIRSolution_of_flatOutput {α γ : ℝ} {R : ℝ → ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hR1 : Differentiable ℝ R) (hR2 : Differentiable ℝ (deriv R))
    (hR3 : Differentiable ℝ (deriv (deriv R)))
    (hI_ne : ∀ t : ℝ, seirFlatI γ R t ≠ 0) (hS_ne : ∀ t : ℝ, seirFlatS α γ R t ≠ 0) :
    IsSEIRSolution α γ (seirFlatBeta α γ R)
      (seirFlatS α γ R) (seirFlatE α γ R) (seirFlatI γ R) R ∧
      ∀ t : ℝ, seirFlatS α γ R t + seirFlatE α γ R t + seirFlatI γ R t + R t = 1 := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hI_deriv : HasDerivAt (seirFlatI γ R) (deriv (deriv R) t / γ) t := by
      have hfun : seirFlatI γ R = fun s ↦ deriv R s / γ := rfl
      rw [hfun]
      exact (hR2 t).hasDerivAt.div_const γ
    have hE_deriv : HasDerivAt (seirFlatE α γ R)
        ((deriv (deriv (deriv R)) t + γ * deriv (deriv R) t) / (γ * α)) t := by
      have hfun : seirFlatE α γ R = fun s ↦ (deriv (deriv R) s + γ * deriv R s) / (γ * α) := rfl
      rw [hfun]
      exact ((hR3 t).hasDerivAt.add ((hR2 t).hasDerivAt.const_mul γ)).div_const (γ * α)
    have hS_deriv : HasDerivAt (seirFlatS α γ R)
        (-deriv R t - deriv (deriv R) t / γ -
          (deriv (deriv (deriv R)) t + γ * deriv (deriv R) t) / (γ * α)) t := by
      have hfun : seirFlatS α γ R = fun s ↦ 1 - R s - seirFlatI γ R s - seirFlatE α γ R s := rfl
      rw [hfun]
      refine ((((hasDerivAt_const t (1 : ℝ)).sub (hR1 t).hasDerivAt).sub hI_deriv).sub
        hE_deriv).congr_deriv ?_
      ring
    have hR_deriv : HasDerivAt R (γ * seirFlatI γ R t) t := by
      refine (hR1 t).hasDerivAt.congr_deriv ?_
      rw [seirFlatI_apply, mul_div_cancel₀ _ hγ]
    have hIt := hI_ne t
    have hSt := hS_ne t
    have hdRt : deriv R t ≠ 0 := by
      intro h0
      apply hIt
      simp [seirFlatI_apply, h0]
    refine ⟨?_, ?_, ?_, hR_deriv⟩
    · refine hS_deriv.congr_deriv ?_
      rw [seirFlatBeta_apply, hS_deriv.deriv]
      field_simp [hIt, hSt]
    · refine hE_deriv.congr_deriv ?_
      rw [seirFlatBeta_apply, hS_deriv.deriv, seirFlatE_apply]
      field_simp [hα, hγ, hSt, hdRt]
      ring
    · refine hI_deriv.congr_deriv ?_
      rw [seirFlatE_apply, seirFlatI_apply]
      field_simp [hα, hγ]
      ring
  · rw [seirFlatS_apply]
    ring

end SEIRModel

/-! ### 3. Identifiability of the Recovery Rate `γ` and Erratum Verification -/

section Identifiability

/-- **Rational identifiability of constant `γ` from `R` and `β`**: along any
normalized SIR solution with `γ ≠ 0`, `I t ≠ 0`, `S t ≠ 0`, `γ` satisfies
`γ = β t * S t - deriv I t / I t = β t * (1 - R t - deriv R t / γ) - deriv (deriv R) t / deriv R t`
and the quadratic polynomial identity
`γ ^ 2 * deriv R t - (β t * (1 - R t) * deriv R t - deriv (deriv R) t) * γ +`
`β t * (deriv R t) ^ 2 = 0`. -/
theorem sir_gamma_rational_relation {γ : ℝ} {β S I R : ℝ → ℝ} (hγ : γ ≠ 0)
    (hsol : IsSIRSolution γ β S I R) (hnorm : ∀ s : ℝ, S s + I s + R s = 1)
    (hdR : Differentiable ℝ (deriv R)) {t : ℝ} (hIt : I t ≠ 0) (hSt : S t ≠ 0) :
    γ = β t * S t - deriv I t / I t ∧
    γ = β t * (1 - R t - deriv R t / γ) - deriv (deriv R) t / deriv R t ∧
    γ ^ 2 * deriv R t -
      (β t * (1 - R t) * deriv R t - deriv (deriv R) t) * γ +
      β t * (deriv R t) ^ 2 = 0 := by
  obtain ⟨_, hS_eq, _, _⟩ := sir_flatness_complete hγ hsol hnorm hIt hSt
  obtain ⟨_, hI, hR⟩ := hsol t
  have h1 : γ = β t * S t - deriv I t / I t := by
    rw [hI.deriv]
    field_simp [hIt]
    ring
  have hdRt : deriv R t ≠ 0 := by
    rw [hR.deriv]
    exact mul_ne_zero hγ hIt
  have h2 : γ = β t * (1 - R t - deriv R t / γ) - deriv (deriv R) t / deriv R t := by
    have hI_eq : I = fun s ↦ deriv R s / γ := funext fun s ↦ by
      obtain ⟨_, _, hRs⟩ := hsol s
      rw [hRs.deriv, mul_div_cancel_left₀ _ hγ]
    have hdI : deriv I t = deriv (deriv R) t / γ := by
      rw [hI_eq]
      exact ((hdR t).hasDerivAt.div_const γ).deriv
    calc γ = β t * S t - deriv I t / I t := h1
      _ = β t * (1 - R t - deriv R t / γ) - deriv (deriv R) t / deriv R t := by
        rw [hS_eq, sirFlatS_apply, hdI, hR.deriv]
        field_simp [hγ, hIt]
  have h3 : γ ^ 2 * deriv R t -
      (β t * (1 - R t) * deriv R t - deriv (deriv R) t) * γ +
      β t * (deriv R t) ^ 2 = 0 := by
    have hmul := congrArg (fun x ↦ x * (γ * deriv R t)) h2
    field_simp [hγ, hdRt] at hmul
    linarith
  exact ⟨h1, h2, h3⟩

/-- **Exact identifiability of time-varying `γ(t)` from `I`, `S`, and `β` (repaired form)**:
along any time-varying SIR trajectory with `I t ≠ 0`,
`γ t = (β t * I t * S t - deriv I t) / I t`. -/
theorem sir_timeVarying_gamma_identifiable {γ β S I R : ℝ → ℝ}
    (hsol : IsTimeVaryingSIRSolution γ β S I R) {t : ℝ} (hIt : I t ≠ 0) :
    γ t = (β t * I t * S t - deriv I t) / I t := by
  obtain ⟨_, hI, _⟩ := hsol t
  rw [hI.deriv]
  field_simp [hIt]
  ring

/-- **Counterexample to the sign-reversed recovery rate formula**: for the interior normalized
SIR solution `γ ≡ 1`, `I(t) = (1/4) exp(-t/2)`, `R(t) = (1/2)(1 - exp(-t/2))`,
`S(t) = 1/2 + (1/4) exp(-t/2)`, and `β(t) = (1/2) / S(t)` (satisfying `S + I + R = 1`, `S > 0`,
`I > 0`, `R ≥ 0`, `β > 0`, `γ > 0` for all `t ≥ 0`), the formula
`(deriv I 0 - β 0 * I 0 * S 0) / I 0` evaluates to `-1 ≠ 1 = γ 0`. -/
theorem erratum_bb_counterexample :
    ∃ (γ β S I R : ℝ → ℝ),
      IsTimeVaryingSIRSolution γ β S I R ∧
      (∀ t : ℝ, S t + I t + R t = 1) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < S t ∧ 0 < I t ∧ 0 ≤ R t ∧ 0 < β t ∧ 0 < γ t) ∧
      (deriv I 0 - β 0 * I 0 * S 0) / I 0 ≠ γ 0 := by
  let S : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) + (1 / 4 : ℝ) * Real.exp (-t / 2)
  let I : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * Real.exp (-t / 2)
  let R : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (1 - Real.exp (-t / 2))
  let β : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) / S t
  have hS_pos : ∀ t : ℝ, 0 < S t := fun t ↦ by
    have hexp : 0 < Real.exp (-t / 2) := Real.exp_pos _
    dsimp only [S]
    linarith
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2))
      (-(1 / 2 : ℝ) * Real.exp (-t / 2)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (-(1 / 2 : ℝ))
    simpa [mul_comm] using hlin.exp
  refine ⟨fun _ ↦ 1, β, S, I, R, fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have hSt : S t ≠ 0 := (hS_pos t).ne'
    refine ⟨?_, ?_, ?_⟩
    · refine ((hasDerivAt_const t (1 / 2 : ℝ)).add
        ((hexp_deriv t).const_mul (1 / 4 : ℝ))).congr_deriv ?_
      dsimp only [β, S, I]
      field_simp [hSt]
      ring
    · refine ((hexp_deriv t).const_mul (1 / 4 : ℝ)).congr_deriv ?_
      dsimp only [β, S, I]
      field_simp [hSt]
      ring
    · refine (((hasDerivAt_const t (1 : ℝ)).sub (hexp_deriv t)).const_mul
        (1 / 2 : ℝ)).congr_deriv ?_
      dsimp only [I]
      ring
  · dsimp only [S, I, R]
    ring
  · refine ⟨hS_pos t, ?_, ?_, ?_, zero_lt_one⟩
    · dsimp only [I]
      positivity
    · dsimp only [R]
      have hexp_le : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · dsimp only [β]
      exact div_pos (by norm_num) (hS_pos t)
  · have hdI0 : HasDerivAt I (-(1 / 8 : ℝ)) 0 := by
      refine ((hexp_deriv 0).const_mul (1 / 4 : ℝ)).congr_deriv ?_
      norm_num
    rw [hdI0.deriv]
    dsimp only [β, S, I]
    norm_num

end Identifiability

end Papers.arxiv_2110_01712
