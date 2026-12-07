module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria I. Delova, Olga S. Rozanova,
   "The Interplay of Regularizing Factors in the Model of Upper Hybrid Oscillations of Cold
   Plasma", arXiv:2111.07826 (v3), https://arxiv.org/abs/2111.07826, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RadonRiccati
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Upper Hybrid Plasma Oscillations: PDE, Characteristics, Energy, and Radon Lemma

This module formalizes the Cauchy problem, characteristic equations `\eqref{charV}`, characteristic
energy identity, spatial-derivative Riccati equation `\eqref{ch}`–`\eqref{M}`, and Radon lemma
(``) for the one-dimensional upper hybrid oscillation model of a cold collisional
magnetoactive plasma (`arXiv:2111.07826v3`, `Hybrid2.tex`).

## Main declarations

* `uhPeriod`, `electronDensity`, `IsUpperHybridSolOn`, `IsUpperHybridSol`,
  `IsPeriodicUpperHybridSol`: oscillation period `2π / √(1 + B₀²)`, electron density
  `N = 1 - ∂_ρ E` (`\eqref{3gl4den}`), and `C¹`-smooth Cauchy solution predicates for
  `\eqref{3gl5non}`, `\eqref{cd2}`.
* `IsUpperHybridSolOn.mono`, `IsUpperHybridSolOn.contDiff_init`,
  `IsUpperHybridSolOn.hasDerivAt_space`, `IsUpperHybridSolOn.hasDerivWithinAt_along_char`:
  regularity and characteristic chain-rule extraction along differentiable curves
  `γ'(s) = V₁ s (γ s)`.
* `uhM₁₁`, `uhM₁₂`, `uhM₂₁`, `uhM₂₂`, `uhM`, `uhRiccatiVec`: block matrices of `\eqref{M}`.
* `uhCharState`, `uhCharMap`, `uhEnergy`: linear characteristic flow `\eqref{charV}`, Lagrangian
  spatial map `ρL(θ, ρ₀)`, energy identity `(d/dθ)(V₁² + V₂² + E²) = -2ν(V₁² + V₂²)`, monotone
  energy decay (`ν ≥ 0`), energy conservation (`ν = 0`), and Grönwall energy bound (all `ν : ℝ`).
* `uhY`, `uhQ`, `uhP₁`, `uhP₂`, `uhP₃`: Radon linear system `\eqref{Lin}`–`\eqref{LinID}`,
  linearity and smoothness of `uhCharState`, nonvanishing of `uhY`, and the fundamental identity
  `uhQ = 1 + uhP₃ - s₀`.
* `IsUpperHybridRiccatiSolOn`, `radonLemma`, `upperHybrid_radon_forward`,
  `upperHybrid_radon_converse`: Theorem 2 (``) and forward/converse Radon equivalence
  for `\eqref{ch}`.

## Source correspondence

* `Hybrid2.tex` (`arXiv:2111.07826v3`):
  * PDE `\eqref{3gl5non}` and initial data `\eqref{cd2}`: `IsUpperHybridSolOn`, `IsUpperHybridSol`,
    `IsPeriodicUpperHybridSol`.
  * Density `\eqref{3gl4den}`: `electronDensity`.
  * Characteristic ODEs `\eqref{charV}` & energy estimate: `uhCharState`, `uhCharMap`, `uhEnergy`,
    `hasDerivWithinAt_uhEnergy`, `uhEnergy_le_of_nu_nonneg`, `uhEnergy_le_exp`.
  * Riccati system `\eqref{ch}`–`\eqref{cd222}`, Theorem 2 (``), and Radon blocks
    `\eqref{M}`: `IsUpperHybridRiccatiSolOn`, `uhM₁₁`, `uhM₁₂`, `uhM₂₁`, `uhM₂₂`, `uhM`,
    `radonLemma`.

## Formalization Notes

In `\eqref{M}` (`Hybrid2.tex`, line 313), `M_{21} = (1, 0, 0)` is a misprint for
`M_{12} = (1, 0, 0)` (corrected in `uhM₁₂`). In Theorem 2 (``, lines 270 and 278), the
matrix dimension labels `n` and `m` are swapped (`W` has size `m × n` and `Y` has size `(n + m) × n`
matching `M = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`; formalized accurately in `radonLemma`).
-/

public section

namespace Papers.arxiv_2111_07826

open Filter Function Matrix ODE Real Set Topology
open scoped ContDiff Matrix.Norms.Operator

/-! ### 1. PDE Predicates, Electron Density, and Derivative Extraction -/

section PdePredicates

/-- Natural oscillation period `2π / √(1 + B₀²)` of upper hybrid waves at zero damping. -/
noncomputable def uhPeriod (B₀ : ℝ) : ℝ :=
  2 * Real.pi / Real.sqrt (1 + B₀ ^ 2)

/-- Definitional expansion of `uhPeriod`. -/
theorem uhPeriod_def (B₀ : ℝ) : uhPeriod B₀ = 2 * Real.pi / Real.sqrt (1 + B₀ ^ 2) := by rfl

/-- `uhPeriod` is strictly positive for all `B₀ : ℝ`. -/
theorem uhPeriod_pos (B₀ : ℝ) : 0 < uhPeriod B₀ := by
  rw [uhPeriod_def]
  have hden : 0 < Real.sqrt (1 + B₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (by positivity) hden

/-- At `B₀ = 0`, the oscillation period equals `2π`. -/
@[simp, grind =]
theorem uhPeriod_zero : uhPeriod 0 = 2 * Real.pi := by
  simp [uhPeriod_def]

/-- Electron density `N(θ, ρ) = 1 - ∂_ρ E(θ, ρ)` determined by Gauss's law `\eqref{3gl4den}`. -/
noncomputable def electronDensity (E : ℝ → ℝ → ℝ) (θ ρ : ℝ) : ℝ :=
  1 - deriv (E θ) ρ

/-- Definitional expansion of `electronDensity`. -/
theorem electronDensity_def (E : ℝ → ℝ → ℝ) :
    electronDensity E = fun θ ρ ↦ 1 - deriv (E θ) ρ := by rfl

/-- Pointwise evaluation of `electronDensity`. -/
@[simp, grind =]
theorem electronDensity_apply (E : ℝ → ℝ → ℝ) (θ ρ : ℝ) :
    electronDensity E θ ρ = 1 - deriv (E θ) ρ := by rfl

/-- A triple `(V₁, V₂, E)` is a `C¹` solution of the upper hybrid Cauchy problem `\eqref{3gl5non}`,
`\eqref{cd2}` on `J ×ˢ univ` if all three components are jointly `C¹` on `J ×ˢ univ`, satisfy the
PDE system on `J ×ˢ univ`, and agree with `(V₁₀, V₂₀, E₀)` at `θ = 0`. -/
def IsUpperHybridSolOn (B₀ ν : ℝ) (J : Set ℝ)
    (V₁₀ V₂₀ E₀ : ℝ → ℝ) (V₁ V₂ E : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (uncurry V₁) (J ×ˢ univ) ∧
  ContDiffOn ℝ 1 (uncurry V₂) (J ×ˢ univ) ∧
  ContDiffOn ℝ 1 (uncurry E) (J ×ˢ univ) ∧
  (∀ θ ∈ J, ∀ ρ,
    derivWithin (fun τ ↦ V₁ τ ρ) J θ + V₁ θ ρ * deriv (V₁ θ) ρ =
      -E θ ρ - B₀ * V₂ θ ρ - ν * V₁ θ ρ) ∧
  (∀ θ ∈ J, ∀ ρ,
    derivWithin (fun τ ↦ V₂ τ ρ) J θ + V₁ θ ρ * deriv (V₂ θ) ρ =
      B₀ * V₁ θ ρ - ν * V₂ θ ρ) ∧
  (∀ θ ∈ J, ∀ ρ,
    derivWithin (fun τ ↦ E τ ρ) J θ + V₁ θ ρ * deriv (E θ) ρ = V₁ θ ρ) ∧
  (∀ ρ, V₁ 0 ρ = V₁₀ ρ ∧ V₂ 0 ρ = V₂₀ ρ ∧ E 0 ρ = E₀ ρ)

/-- Definitional expansion of `IsUpperHybridSolOn`. -/
theorem isUpperHybridSolOn_def (B₀ ν : ℝ) (J : Set ℝ)
    (V₁₀ V₂₀ E₀ : ℝ → ℝ) (V₁ V₂ E : ℝ → ℝ → ℝ) :
    IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E =
      (ContDiffOn ℝ 1 (uncurry V₁) (J ×ˢ univ) ∧
      ContDiffOn ℝ 1 (uncurry V₂) (J ×ˢ univ) ∧
      ContDiffOn ℝ 1 (uncurry E) (J ×ˢ univ) ∧
      (∀ θ ∈ J, ∀ ρ,
        derivWithin (fun τ ↦ V₁ τ ρ) J θ + V₁ θ ρ * deriv (V₁ θ) ρ =
          -E θ ρ - B₀ * V₂ θ ρ - ν * V₁ θ ρ) ∧
      (∀ θ ∈ J, ∀ ρ,
        derivWithin (fun τ ↦ V₂ τ ρ) J θ + V₁ θ ρ * deriv (V₂ θ) ρ =
          B₀ * V₁ θ ρ - ν * V₂ θ ρ) ∧
      (∀ θ ∈ J, ∀ ρ,
        derivWithin (fun τ ↦ E τ ρ) J θ + V₁ θ ρ * deriv (E θ) ρ = V₁ θ ρ) ∧
      (∀ ρ, V₁ 0 ρ = V₁₀ ρ ∧ V₂ 0 ρ = V₂₀ ρ ∧ E 0 ρ = E₀ ρ)) := by rfl

/-- Characterization of `IsUpperHybridSolOn`. -/
@[simp, grind =]
theorem isUpperHybridSolOn_iff (B₀ ν : ℝ) (J : Set ℝ)
    (V₁₀ V₂₀ E₀ : ℝ → ℝ) (V₁ V₂ E : ℝ → ℝ → ℝ) :
    IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E ↔
      ContDiffOn ℝ 1 (uncurry V₁) (J ×ˢ univ) ∧
      ContDiffOn ℝ 1 (uncurry V₂) (J ×ˢ univ) ∧
      ContDiffOn ℝ 1 (uncurry E) (J ×ˢ univ) ∧
      (∀ θ ∈ J, ∀ ρ,
        derivWithin (fun τ ↦ V₁ τ ρ) J θ + V₁ θ ρ * deriv (V₁ θ) ρ =
          -E θ ρ - B₀ * V₂ θ ρ - ν * V₁ θ ρ) ∧
      (∀ θ ∈ J, ∀ ρ,
        derivWithin (fun τ ↦ V₂ τ ρ) J θ + V₁ θ ρ * deriv (V₂ θ) ρ =
          B₀ * V₁ θ ρ - ν * V₂ θ ρ) ∧
      (∀ θ ∈ J, ∀ ρ,
        derivWithin (fun τ ↦ E τ ρ) J θ + V₁ θ ρ * deriv (E θ) ρ = V₁ θ ρ) ∧
      (∀ ρ, V₁ 0 ρ = V₁₀ ρ ∧ V₂ 0 ρ = V₂₀ ρ ∧ E 0 ρ = E₀ ρ) := Iff.rfl

/-- Global forward-in-time `C¹` solution to `\eqref{3gl5non}`, `\eqref{cd2}` on `[0, ∞) × ℝ`. -/
def IsUpperHybridSol (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (V₁ V₂ E : ℝ → ℝ → ℝ) : Prop :=
  IsUpperHybridSolOn B₀ ν (Ici 0) V₁₀ V₂₀ E₀ V₁ V₂ E

/-- Definitional expansion of `IsUpperHybridSol`. -/
theorem isUpperHybridSol_def (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (V₁ V₂ E : ℝ → ℝ → ℝ) :
    IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E =
      IsUpperHybridSolOn B₀ ν (Ici 0) V₁₀ V₂₀ E₀ V₁ V₂ E := by rfl

/-- Characterization of `IsUpperHybridSol`. -/
@[simp, grind =]
theorem isUpperHybridSol_iff (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (V₁ V₂ E : ℝ → ℝ → ℝ) :
    IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E ↔
      IsUpperHybridSolOn B₀ ν (Ici 0) V₁₀ V₂₀ E₀ V₁ V₂ E := Iff.rfl

/-- Global `C¹` `2π / √(1 + B₀²)`-periodic solution to the undamped (`ν = 0`) upper hybrid
Cauchy problem on `ℝ × ℝ`. -/
def IsPeriodicUpperHybridSol (B₀ : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (V₁ V₂ E : ℝ → ℝ → ℝ) : Prop :=
  IsUpperHybridSolOn B₀ 0 univ V₁₀ V₂₀ E₀ V₁ V₂ E ∧
    ∀ θ ρ, V₁ (θ + uhPeriod B₀) ρ = V₁ θ ρ ∧
      V₂ (θ + uhPeriod B₀) ρ = V₂ θ ρ ∧ E (θ + uhPeriod B₀) ρ = E θ ρ

/-- Definitional expansion of `IsPeriodicUpperHybridSol`. -/
theorem isPeriodicUpperHybridSol_def (B₀ : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ)
    (V₁ V₂ E : ℝ → ℝ → ℝ) :
    IsPeriodicUpperHybridSol B₀ V₁₀ V₂₀ E₀ V₁ V₂ E =
      (IsUpperHybridSolOn B₀ 0 univ V₁₀ V₂₀ E₀ V₁ V₂ E ∧
        ∀ θ ρ, V₁ (θ + uhPeriod B₀) ρ = V₁ θ ρ ∧
          V₂ (θ + uhPeriod B₀) ρ = V₂ θ ρ ∧ E (θ + uhPeriod B₀) ρ = E θ ρ) := by rfl

/-- Characterization of `IsPeriodicUpperHybridSol`. -/
@[simp, grind =]
theorem isPeriodicUpperHybridSol_iff (B₀ : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ)
    (V₁ V₂ E : ℝ → ℝ → ℝ) :
    IsPeriodicUpperHybridSol B₀ V₁₀ V₂₀ E₀ V₁ V₂ E ↔
      IsUpperHybridSolOn B₀ 0 univ V₁₀ V₂₀ E₀ V₁ V₂ E ∧
        ∀ θ ρ, V₁ (θ + uhPeriod B₀) ρ = V₁ θ ρ ∧
          V₂ (θ + uhPeriod B₀) ρ = V₂ θ ρ ∧ E (θ + uhPeriod B₀) ρ = E θ ρ := Iff.rfl

private lemma hasFDerivWithinAt_of_contDiffOn {f : ℝ × ℝ → ℝ} {J : Set ℝ}
    (hf : ContDiffOn ℝ 1 f (J ×ˢ univ)) {θ : ℝ} (hθ : θ ∈ J) (ρ : ℝ) :
    HasFDerivWithinAt f (fderivWithin ℝ f (J ×ˢ univ) (θ, ρ)) (J ×ˢ univ) (θ, ρ) :=
  ((hf.differentiableOn (by simp)) (θ, ρ) ⟨hθ, mem_univ ρ⟩).hasFDerivWithinAt

private lemma hasDerivWithinAt_slice_time_eq {F : ℝ → ℝ → ℝ} {J : Set ℝ}
    (hF : ContDiffOn ℝ 1 (uncurry F) (J ×ˢ univ)) (hJ : UniqueDiffOn ℝ J)
    {θ : ℝ} (hθ : θ ∈ J) (ρ : ℝ) :
    HasDerivWithinAt (fun τ ↦ F τ ρ)
      ((fderivWithin ℝ (uncurry F) (J ×ˢ univ) (θ, ρ)) (1, 0)) J θ ∧
      (fderivWithin ℝ (uncurry F) (J ×ˢ univ) (θ, ρ)) (1, 0) =
        derivWithin (fun τ ↦ F τ ρ) J θ := by
  have h1 : HasDerivWithinAt (fun τ : ℝ ↦ (τ, ρ)) (1, 0) J θ :=
    (hasDerivWithinAt_id θ J).prodMk (hasDerivWithinAt_const θ J ρ)
  have hcomp : HasDerivWithinAt (fun τ ↦ F τ ρ)
      ((fderivWithin ℝ (uncurry F) (J ×ˢ univ) (θ, ρ)) (1, 0)) J θ :=
    (hasFDerivWithinAt_of_contDiffOn hF hθ ρ).comp_hasDerivWithinAt (f := fun τ : ℝ ↦ (τ, ρ)) θ
      h1 (fun τ hτ ↦ ⟨hτ, mem_univ ρ⟩)
  exact ⟨hcomp, (hcomp.derivWithin (hJ θ hθ)).symm⟩

private lemma hasDerivAt_slice_space_eq {F : ℝ → ℝ → ℝ} {J : Set ℝ}
    (hF : ContDiffOn ℝ 1 (uncurry F) (J ×ˢ univ)) {θ : ℝ} (hθ : θ ∈ J) (ρ : ℝ) :
    HasDerivAt (F θ) ((fderivWithin ℝ (uncurry F) (J ×ˢ univ) (θ, ρ)) (0, 1)) ρ ∧
      (fderivWithin ℝ (uncurry F) (J ×ˢ univ) (θ, ρ)) (0, 1) = deriv (F θ) ρ := by
  have h1 : HasDerivWithinAt (fun x : ℝ ↦ (θ, x)) (0, 1) univ ρ :=
    (hasDerivWithinAt_const ρ univ θ).prodMk (hasDerivWithinAt_id ρ univ)
  have hcomp : HasDerivAt (F θ) ((fderivWithin ℝ (uncurry F) (J ×ˢ univ) (θ, ρ)) (0, 1)) ρ :=
    hasDerivWithinAt_univ.1 <|
      (hasFDerivWithinAt_of_contDiffOn hF hθ ρ).comp_hasDerivWithinAt (f := fun x : ℝ ↦ (θ, x)) ρ
        h1 (fun x _ ↦ ⟨hθ, mem_univ x⟩)
  exact ⟨hcomp, hcomp.deriv.symm⟩

/-- Restricting an upper hybrid solution to a subset `J₁ ⊆ J₂` with `UniqueDiffOn ℝ J₁` preserves
`IsUpperHybridSolOn`. -/
theorem IsUpperHybridSolOn.mono {B₀ ν : ℝ} {J₁ J₂ : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J₂ V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ₁ : UniqueDiffOn ℝ J₁) (hsub : J₁ ⊆ J₂) :
    IsUpperHybridSolOn B₀ ν J₁ V₁₀ V₂₀ E₀ V₁ V₂ E := by
  rcases hsol with ⟨hC1, hC2, hC3, heq1, heq2, heq3, hic⟩
  have hprod : J₁ ×ˢ (univ : Set ℝ) ⊆ J₂ ×ˢ (univ : Set ℝ) := prod_mono_left hsub
  have hd_eq : ∀ {F : ℝ → ℝ → ℝ}, ContDiffOn ℝ 1 (uncurry F) (J₂ ×ˢ univ) →
      ∀ θ ∈ J₁, ∀ ρ, derivWithin (fun τ ↦ F τ ρ) J₁ θ = derivWithin (fun τ ↦ F τ ρ) J₂ θ := by
    intro F hF θ hθ ρ
    have hθ₂ : θ ∈ J₂ := hsub hθ
    have h1 : HasDerivWithinAt (fun τ : ℝ ↦ (τ, ρ)) (1, 0) J₂ θ :=
      (hasDerivWithinAt_id θ J₂).prodMk (hasDerivWithinAt_const θ J₂ ρ)
    have hcomp₂ : HasDerivWithinAt (fun τ ↦ F τ ρ)
        ((fderivWithin ℝ (uncurry F) (J₂ ×ˢ univ) (θ, ρ)) (1, 0)) J₂ θ :=
      (hasFDerivWithinAt_of_contDiffOn hF hθ₂ ρ).comp_hasDerivWithinAt (f := fun τ : ℝ ↦ (τ, ρ)) θ
        h1 (fun τ hτ ↦ ⟨hτ, mem_univ ρ⟩)
    have hcomp₁ : HasDerivWithinAt (fun τ ↦ F τ ρ)
        ((fderivWithin ℝ (uncurry F) (J₂ ×ˢ univ) (θ, ρ)) (1, 0)) J₁ θ :=
      hcomp₂.mono hsub
    rw [hcomp₁.derivWithin (hJ₁ θ hθ), hcomp₂.derivWithin ((hJ₁ θ hθ).mono hsub)]
  refine ⟨hC1.mono hprod, hC2.mono hprod, hC3.mono hprod,
    fun θ hθ ρ ↦ ?_, fun θ hθ ρ ↦ ?_, fun θ hθ ρ ↦ ?_, hic⟩
  · rw [hd_eq hC1 θ hθ ρ]; exact heq1 θ (hsub hθ) ρ
  · rw [hd_eq hC2 θ hθ ρ]; exact heq2 θ (hsub hθ) ρ
  · rw [hd_eq hC3 θ hθ ρ]; exact heq3 θ (hsub hθ) ρ

/-- Any periodic upper hybrid solution restricts to a global forward-in-time solution on `[0, ∞)`.
-/
theorem IsPeriodicUpperHybridSol.isUpperHybridSol {B₀ : ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicUpperHybridSol B₀ V₁₀ V₂₀ E₀ V₁ V₂ E) :
    IsUpperHybridSol B₀ 0 V₁₀ V₂₀ E₀ V₁ V₂ E :=
  hsol.1.mono (uniqueDiffOn_Ici 0) (subset_univ _)

/-- Initial data of any `C¹` upper hybrid solution on `J` (`0 ∈ J`) are `C¹` on `ℝ`. -/
theorem IsUpperHybridSolOn.contDiff_init {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E) (h0 : 0 ∈ J) :
    ContDiff ℝ 1 V₁₀ ∧ ContDiff ℝ 1 V₂₀ ∧ ContDiff ℝ 1 E₀ := by
  rcases hsol with ⟨hC1, hC2, hC3, _, _, _, hic⟩
  have hV₁ : V₁₀ = (uncurry V₁) ∘ fun ρ : ℝ ↦ (0, ρ) := funext fun ρ ↦ (hic ρ).1.symm
  have hV₂ : V₂₀ = (uncurry V₂) ∘ fun ρ : ℝ ↦ (0, ρ) := funext fun ρ ↦ (hic ρ).2.1.symm
  have hE : E₀ = (uncurry E) ∘ fun ρ : ℝ ↦ (0, ρ) := funext fun ρ ↦ (hic ρ).2.2.symm
  have hline : ContDiff ℝ 1 (fun ρ : ℝ ↦ ((0 : ℝ), ρ)) := contDiff_const.prodMk contDiff_id
  refine ⟨?_, ?_, ?_⟩
  · rw [hV₁, ← contDiffOn_univ]
    exact hC1.comp hline.contDiffOn fun ρ _ ↦ ⟨h0, mem_univ ρ⟩
  · rw [hV₂, ← contDiffOn_univ]
    exact hC2.comp hline.contDiffOn fun ρ _ ↦ ⟨h0, mem_univ ρ⟩
  · rw [hE, ← contDiffOn_univ]
    exact hC3.comp hline.contDiffOn fun ρ _ ↦ ⟨h0, mem_univ ρ⟩

/-- Spatial slice differentiability of `(V₁ θ, V₂ θ, E θ)` for an upper hybrid solution at `θ ∈ J`.
-/
theorem IsUpperHybridSolOn.hasDerivAt_space {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E) {θ : ℝ} (hθ : θ ∈ J) (ρ : ℝ) :
    HasDerivAt (V₁ θ) (deriv (V₁ θ) ρ) ρ ∧
      HasDerivAt (V₂ θ) (deriv (V₂ θ) ρ) ρ ∧
      HasDerivAt (E θ) (deriv (E θ) ρ) ρ := by
  rcases hsol with ⟨hC1, hC2, hC3, _⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h, heq⟩ := hasDerivAt_slice_space_eq hC1 hθ ρ
    rwa [heq] at h
  · obtain ⟨h, heq⟩ := hasDerivAt_slice_space_eq hC2 hθ ρ
    rwa [heq] at h
  · obtain ⟨h, heq⟩ := hasDerivAt_slice_space_eq hC3 hθ ρ
    rwa [heq] at h

/-- **Characteristic chain rule**: along any differentiable curve `γ` on `J`
(`UniqueDiffOn ℝ J`) satisfying `γ'(s) = V₁ s (γ s)` at `s ∈ J`, the composition
`τ ↦ (V₁ τ (γ τ), V₂ τ (γ τ), E τ (γ τ))` has within-`J` derivative solving the linear
characteristic ODE `\eqref{charV}`. -/
theorem IsUpperHybridSolOn.hasDerivWithinAt_along_char {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : UniqueDiffOn ℝ J) {γ : ℝ → ℝ} {s : ℝ} (hs : s ∈ J)
    (hγ : HasDerivWithinAt γ (V₁ s (γ s)) J s) :
    HasDerivWithinAt (fun τ ↦ V₁ τ (γ τ))
        (-E s (γ s) - B₀ * V₂ s (γ s) - ν * V₁ s (γ s)) J s ∧
      HasDerivWithinAt (fun τ ↦ V₂ τ (γ τ))
        (B₀ * V₁ s (γ s) - ν * V₂ s (γ s)) J s ∧
      HasDerivWithinAt (fun τ ↦ E τ (γ τ)) (V₁ s (γ s)) J s := by
  rcases hsol with ⟨hC1, hC2, hC3, heq1, heq2, heq3, _⟩
  have hpair : HasDerivWithinAt (fun τ ↦ (τ, γ τ)) (1, V₁ s (γ s)) J s :=
    (hasDerivWithinAt_id s J).prodMk hγ
  have comp_eq : ∀ {F : ℝ → ℝ → ℝ} (hF : ContDiffOn ℝ 1 (uncurry F) (J ×ˢ univ)),
      HasDerivWithinAt (fun τ ↦ F τ (γ τ))
        (derivWithin (fun τ ↦ F τ (γ s)) J s + V₁ s (γ s) * deriv (F s) (γ s)) J s := by
    intro F hF
    have hcomp := (hasFDerivWithinAt_of_contDiffOn hF hs (γ s)).comp_hasDerivWithinAt
      (f := fun τ ↦ (τ, γ τ)) s hpair (fun τ hτ ↦ ⟨hτ, mem_univ (γ τ)⟩)
    obtain ⟨_, ht⟩ := hasDerivWithinAt_slice_time_eq hF hJ hs (γ s)
    obtain ⟨_, hx⟩ := hasDerivAt_slice_space_eq hF hs (γ s)
    refine hcomp.congr_deriv ?_
    have hv : ((1 : ℝ), V₁ s (γ s)) = (1, 0) + V₁ s (γ s) • ((0 : ℝ), 1) := by ext <;> simp
    rw [hv, map_add, map_smul, smul_eq_mul, ht, hx]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [heq1 s hs (γ s)] using comp_eq hC1
  · simpa only [heq2 s hs (γ s)] using comp_eq hC2
  · simpa only [heq3 s hs (γ s)] using comp_eq hC3

end PdePredicates

/-! ### 2. Matrix Blocks of the Spatial-Derivative Riccati System `\eqref{M}` -/

section RadonBlocks

/-- Upper-left `1 × 1` block `M₁₁ = 0` of `\eqref{M}`. -/
def uhM₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Upper-right `1 × 3` block `M₁₂ = [1  0  0]` of `\eqref{M}`. -/
def uhM₁₂ : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ if j = 0 then 1 else 0

/-- Lower-left `3 × 1` block `M₂₁ = 0` of `\eqref{M}`. -/
def uhM₂₁ : Matrix (Fin 3) (Fin 1) ℝ := 0

/-- Lower-right `3 × 3` coefficient matrix `M₂₂(B₀, ν)` of the linear characteristic ODE
`\eqref{charV}` and `\eqref{M}`: rows `[-ν, -B₀, -1]`, `[B₀, -ν, 0]`, `[1, 0, 0]`. -/
def uhM₂₂ (B₀ ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun (i j : Fin 3) ↦
    match i, j with
    | 0, 0 => -ν | 0, 1 => -B₀ | 0, 2 => -1
    | 1, 0 => B₀ | 1, 1 => -ν
    | 2, 0 => 1
    | _, _ => 0

/-- Full `4 × 4` block matrix `M(B₀, ν)` (`(Fin 1 ⊕ Fin 3) × (Fin 1 ⊕ Fin 3)`) of the Radon
linearization `\eqref{M}`. -/
def uhM (B₀ ν : ℝ) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks uhM₁₁ uhM₁₂ uhM₂₁ (uhM₂₂ B₀ ν)

/-- Definitional expansion of `uhM₁₁`. -/
theorem uhM₁₁_def : uhM₁₁ = 0 := by rfl

/-- Entrywise evaluation of `uhM₁₁`. -/
@[simp, grind =]
theorem uhM₁₁_apply (i j : Fin 1) : uhM₁₁ i j = 0 := by rfl

/-- Definitional expansion of `uhM₁₂`. -/
theorem uhM₁₂_def :
    uhM₁₂ = Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ if j = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `uhM₁₂`. -/
@[simp, grind =]
theorem uhM₁₂_apply (i : Fin 1) (j : Fin 3) : uhM₁₂ i j = if j = 0 then 1 else 0 := by rfl

/-- Definitional expansion of `uhM₂₁`. -/
theorem uhM₂₁_def : uhM₂₁ = 0 := by rfl

/-- Entrywise evaluation of `uhM₂₁`. -/
@[simp, grind =]
theorem uhM₂₁_apply (i : Fin 3) (j : Fin 1) : uhM₂₁ i j = 0 := by rfl

/-- Definitional expansion of `uhM₂₂`. -/
theorem uhM₂₂_def (B₀ ν : ℝ) :
    uhM₂₂ B₀ ν = Matrix.of fun (i j : Fin 3) ↦
      match i, j with
      | 0, 0 => -ν | 0, 1 => -B₀ | 0, 2 => -1
      | 1, 0 => B₀ | 1, 1 => -ν
      | 2, 0 => 1
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `uhM₂₂`. -/
@[simp, grind =]
theorem uhM₂₂_apply (B₀ ν : ℝ) (i j : Fin 3) :
    uhM₂₂ B₀ ν i j =
      match i, j with
      | 0, 0 => -ν | 0, 1 => -B₀ | 0, 2 => -1
      | 1, 0 => B₀ | 1, 1 => -ν
      | 2, 0 => 1
      | _, _ => 0 := by rfl

/-- Definitional expansion of `uhM`. -/
theorem uhM_def (B₀ ν : ℝ) : uhM B₀ ν = Matrix.fromBlocks uhM₁₁ uhM₁₂ uhM₂₁ (uhM₂₂ B₀ ν) := by rfl

/-- Block-entrywise evaluation of `uhM`. -/
@[simp, grind =]
theorem uhM_apply (B₀ ν : ℝ) (i j : Fin 1 ⊕ Fin 3) :
    uhM B₀ ν i j = Matrix.fromBlocks uhM₁₁ uhM₁₂ uhM₂₁ (uhM₂₂ B₀ ν) i j := by rfl

/-- Column vector `W = [q₁; q₂; s] : Matrix (Fin 3) (Fin 1) ℝ` used in the matrix Riccati form of
`\eqref{ch}`. -/
def uhRiccatiVec (q₁ q₂ s : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦
    match i with
    | 0 => q₁
    | 1 => q₂
    | 2 => s

/-- Definitional expansion of `uhRiccatiVec`. -/
theorem uhRiccatiVec_def (q₁ q₂ s : ℝ) :
    uhRiccatiVec q₁ q₂ s = Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦
      match i with
      | 0 => q₁
      | 1 => q₂
      | 2 => s := by rfl

/-- Entrywise evaluation of `uhRiccatiVec`. -/
@[simp, grind =]
theorem uhRiccatiVec_apply (q₁ q₂ s : ℝ) (i : Fin 3) (j : Fin 1) :
    uhRiccatiVec q₁ q₂ s i j =
      match i with
      | 0 => q₁
      | 1 => q₂
      | 2 => s := by rfl

end RadonBlocks

/-! ### 3. Linear Characteristic Flow `\eqref{charV}`, Lagrangian Map, and Energy Identity -/

section CharacteristicFlow

/-- Exact solution `(V₁(θ), V₂(θ), E(θ))` of the characteristic linear system `\eqref{charV}` with
initial state `(v₁₀, v₂₀, e₀)` at `θ = 0`. -/
noncomputable def uhCharState (B₀ ν v₁₀ v₂₀ e₀ θ : ℝ) : ℝ × ℝ × ℝ :=
  let v := NormedSpace.exp (θ • uhM₂₂ B₀ ν) * uhRiccatiVec v₁₀ v₂₀ e₀
  (v 0 0, v 1 0, v 2 0)

/-- Definitional expansion of `uhCharState`. -/
theorem uhCharState_def (B₀ ν v₁₀ v₂₀ e₀ θ : ℝ) :
    uhCharState B₀ ν v₁₀ v₂₀ e₀ θ =
      let v := NormedSpace.exp (θ • uhM₂₂ B₀ ν) * uhRiccatiVec v₁₀ v₂₀ e₀
      (v 0 0, v 1 0, v 2 0) := by rfl

/-- Initial value of `uhCharState` at `θ = 0`. -/
@[simp, grind =]
theorem uhCharState_zero (B₀ ν v₁₀ v₂₀ e₀ : ℝ) :
    uhCharState B₀ ν v₁₀ v₂₀ e₀ 0 = (v₁₀, v₂₀, e₀) := by
  simp [uhCharState_def, NormedSpace.exp_zero]

section ExpDerivHelper

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private noncomputable def evalMatrixCLM {p q : Type*} (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma hasDerivAt_exp_smul_entry {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℝ) (i j : p) (θ : ℝ) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (τ • M) i j) ((M * NormedSpace.exp (θ • M)) i j) θ := by
  have hprop := TauCeti.hasDerivAt_linearPropagator_left (p := fun _ : ℝ ↦ M)
    continuous_const θ 0
  simp only [TauCeti.linearPropagator_const, sub_zero] at hprop
  exact (evalMatrixCLM i j).hasFDerivAt.comp_hasDerivAt θ hprop

private lemma contDiff_exp_smul_entry {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℝ) (i j : p) :
    ContDiff ℝ ⊤ (fun θ : ℝ ↦ NormedSpace.exp (θ • M) i j) := by
  have hana : AnalyticOnNhd ℝ (NormedSpace.exp : Matrix p p ℝ → Matrix p p ℝ) univ :=
    fun x _ ↦ NormedSpace.exp_analytic x
  have hsmooth : ContDiff ℝ ⊤ (fun θ : ℝ ↦ NormedSpace.exp (θ • M)) :=
    (contDiffOn_univ.1 (hana.contDiffOn uniqueDiffOn_univ)).comp
      ((contDiff_id (E := ℝ)).smul contDiff_const)
  exact (evalMatrixCLM i j).contDiff.comp hsmooth

private lemma isUnit_exp_smul {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℝ) (θ : ℝ) : IsUnit (NormedSpace.exp (θ • M)) :=
  NormedSpace.isUnit_exp (θ • M)

end ExpDerivHelper

/-- Exact ODE derivatives of the three components of `uhCharState`:
`v₁' = -e - B₀ v₂ - ν v₁`, `v₂' = B₀ v₁ - ν v₂`, `e' = v₁`. -/
theorem hasDerivAt_uhCharState (B₀ ν v₁₀ v₂₀ e₀ θ : ℝ) :
    let s := uhCharState B₀ ν v₁₀ v₂₀ e₀ θ
    HasDerivAt (fun τ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).1) (-s.2.2 - B₀ * s.2.1 - ν * s.1) θ ∧
      HasDerivAt (fun τ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.1) (B₀ * s.1 - ν * s.2.1) θ ∧
      HasDerivAt (fun τ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.2) s.1 θ := by
  dsimp only
  have hcomp : ∀ i : Fin 3, HasDerivAt
      (fun τ ↦ (NormedSpace.exp (τ • uhM₂₂ B₀ ν) * uhRiccatiVec v₁₀ v₂₀ e₀) i 0)
      ((uhM₂₂ B₀ ν * (NormedSpace.exp (θ • uhM₂₂ B₀ ν) * uhRiccatiVec v₁₀ v₂₀ e₀)) i 0) θ := by
    intro i
    simp only [Matrix.mul_apply]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (hasDerivAt_exp_smul_entry (uhM₂₂ B₀ ν) i k θ).mul_const
        (uhRiccatiVec v₁₀ v₂₀ e₀ k 0)
    refine hsum.congr_deriv ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  refine ⟨?_, ?_, ?_⟩
  · refine (hcomp 0).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three, uhM₂₂_apply, uhCharState_def]
    ring
  · refine (hcomp 1).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three, uhM₂₂_apply, uhCharState_def]
    ring
  · refine (hcomp 2).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three, uhM₂₂_apply, uhCharState_def]
    ring

/-- **Linearity (scaling)** of `uhCharState` in its initial data `(v₁₀, v₂₀, e₀)`. -/
theorem uhCharState_smul (B₀ ν c v₁₀ v₂₀ e₀ θ : ℝ) :
    uhCharState B₀ ν (c * v₁₀) (c * v₂₀) (c * e₀) θ =
      let s := uhCharState B₀ ν v₁₀ v₂₀ e₀ θ
      (c * s.1, c * s.2.1, c * s.2.2) := by
  simp only [uhCharState_def]
  have hvec : uhRiccatiVec (c * v₁₀) (c * v₂₀) (c * e₀) = c • uhRiccatiVec v₁₀ v₂₀ e₀ := by
    ext i j; fin_cases i <;> simp [Matrix.smul_apply, smul_eq_mul]
  rw [hvec, Matrix.mul_smul]
  simp only [Matrix.smul_apply, smul_eq_mul]

/-- **Linearity (additivity)** of `uhCharState` in its initial data. -/
theorem uhCharState_add_init (B₀ ν v₁₀ v₂₀ e₀ u₁₀ u₂₀ f₀ θ : ℝ) :
    uhCharState B₀ ν (v₁₀ + u₁₀) (v₂₀ + u₂₀) (e₀ + f₀) θ =
      let sv := uhCharState B₀ ν v₁₀ v₂₀ e₀ θ
      let su := uhCharState B₀ ν u₁₀ u₂₀ f₀ θ
      (sv.1 + su.1, sv.2.1 + su.2.1, sv.2.2 + su.2.2) := by
  simp only [uhCharState_def]
  have hvec : uhRiccatiVec (v₁₀ + u₁₀) (v₂₀ + u₂₀) (e₀ + f₀) =
      uhRiccatiVec v₁₀ v₂₀ e₀ + uhRiccatiVec u₁₀ u₂₀ f₀ := by
    ext i j; fin_cases i <;> simp
  rw [hvec, Matrix.mul_add]
  simp only [Matrix.add_apply]

/-- Joint `C^∞` smoothness of `uhCharState` in `(v₁₀, v₂₀, e₀, θ)`. -/
theorem contDiff_uhCharState (B₀ ν : ℝ) :
    ContDiff ℝ ⊤ (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      uhCharState B₀ ν p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hent : ∀ i j : Fin 3, ContDiff ℝ ⊤ (fun θ : ℝ ↦ NormedSpace.exp (θ • uhM₂₂ B₀ ν) i j) :=
    fun i j ↦ contDiff_exp_smul_entry (uhM₂₂ B₀ ν) i j
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      (NormedSpace.exp (p.2 • uhM₂₂ B₀ ν) *
        uhRiccatiVec p.1.1 p.1.2.1 p.1.2.2) i 0) := by
    intro i
    have heq : (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        (NormedSpace.exp (p.2 • uhM₂₂ B₀ ν) * uhRiccatiVec p.1.1 p.1.2.1 p.1.2.2) i 0) =
        fun p ↦ NormedSpace.exp (p.2 • uhM₂₂ B₀ ν) i 0 * p.1.1 +
          NormedSpace.exp (p.2 • uhM₂₂ B₀ ν) i 1 * p.1.2.1 +
          NormedSpace.exp (p.2 • uhM₂₂ B₀ ν) i 2 * p.1.2.2 := by
      ext p
      simp only [Matrix.mul_apply, Fin.sum_univ_three, uhRiccatiVec_apply]
    rw [heq]
    have hp1 : ContDiff ℝ ⊤ (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1) := contDiff_fst
    have hp2 : ContDiff ℝ ⊤ (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.2) := contDiff_snd
    have h0 := ((hent i 0).comp hp2).mul hp1.fst
    have h1 := ((hent i 1).comp hp2).mul hp1.snd.fst
    have h2 := ((hent i 2).comp hp2).mul hp1.snd.snd
    exact (h0.add h1).add h2
  exact (hcomp 0).prodMk ((hcomp 1).prodMk (hcomp 2))

/-- **Uniqueness for the characteristic linear ODE** `\eqref{charV}` on any order-connected interval
`J` containing `0`. -/
theorem eq_uhCharState_of_hasDerivWithinAt {B₀ ν v₁₀ v₂₀ e₀ : ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {v₁ v₂ e : ℝ → ℝ}
    (hv₁₀ : v₁ 0 = v₁₀) (hv₂₀ : v₂ 0 = v₂₀) (he₀ : e 0 = e₀)
    (hd₁ : ∀ θ ∈ J, HasDerivWithinAt v₁ (-e θ - B₀ * v₂ θ - ν * v₁ θ) J θ)
    (hd₂ : ∀ θ ∈ J, HasDerivWithinAt v₂ (B₀ * v₁ θ - ν * v₂ θ) J θ)
    (hd₃ : ∀ θ ∈ J, HasDerivWithinAt e (v₁ θ) J θ) {θ : ℝ} (hθ : θ ∈ J) :
    (v₁ θ, v₂ θ, e θ) = uhCharState B₀ ν v₁₀ v₂₀ e₀ θ := by
  let Q₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let P₁ : ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun s ↦ uhRiccatiVec (v₁ s) (v₂ s) (e s)
  let P₂ : ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun s ↦
    let st := uhCharState B₀ ν v₁₀ v₂₀ e₀ s
    uhRiccatiVec st.1 st.2.1 st.2.2
  have hS₁ : IsRadonLinearSolOn (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ uhM₂₂ B₀ ν) Q₁ P₁ J := by
    rw [isRadonLinearSolOn_iff_entries]
    refine ⟨fun s _ i j ↦ ?_, fun s hs i j ↦ ?_⟩
    · fin_cases i; fin_cases j
      simpa [Q₁] using hasDerivWithinAt_const s J (0 : ℝ)
    · fin_cases i <;> fin_cases j
      · refine (hd₁ s hs).congr_deriv ?_
        simp [P₁, Matrix.mul_apply, Fin.sum_univ_three]; ring
      · refine (hd₂ s hs).congr_deriv ?_
        simp [P₁, Matrix.mul_apply, Fin.sum_univ_three]; ring
      · refine (hd₃ s hs).congr_deriv ?_
        simp [P₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hS₂ : IsRadonLinearSolOn (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ uhM₂₂ B₀ ν) Q₁ P₂ J := by
    rw [isRadonLinearSolOn_iff_entries]
    refine ⟨fun s _ i j ↦ ?_, fun s _ i j ↦ ?_⟩
    · fin_cases i; fin_cases j
      simpa [Q₁] using hasDerivWithinAt_const s J (0 : ℝ)
    · obtain ⟨ha, hb, hc⟩ := hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ s
      fin_cases i <;> fin_cases j
      · refine ha.hasDerivWithinAt.congr_deriv ?_
        simp [P₂, Matrix.mul_apply, Fin.sum_univ_three]; ring
      · refine hb.hasDerivWithinAt.congr_deriv ?_
        simp [P₂, Matrix.mul_apply, Fin.sum_univ_three]; ring
      · refine hc.hasDerivWithinAt.congr_deriv ?_
        simp [P₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hP0 : P₁ 0 = P₂ 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, P₂, hv₁₀, hv₂₀, he₀]
  obtain ⟨_, hPeq⟩ := ODE.eqOn_of_isRadonLinearSolOn hJ continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const hS₁ hS₂ h0 rfl hP0
  have hP := hPeq hθ
  have hi := fun i : Fin 3 ↦ congrFun (congrFun hP i) 0
  have h0' := hi 0; have h1' := hi 1; have h2' := hi 2
  simp only [P₁, P₂, uhRiccatiVec_apply] at h0' h1' h2'
  exact Prod.ext h0' (Prod.ext h1' h2')

/-- Cocycle (semigroup) composition law for `uhCharState`:
`uhCharState ... (θ₁ + θ₂)` equals flowing from `uhCharState ... θ₁` for time `θ₂`. -/
theorem uhCharState_add (B₀ ν v₁₀ v₂₀ e₀ θ₁ θ₂ : ℝ) :
    uhCharState B₀ ν v₁₀ v₂₀ e₀ (θ₁ + θ₂) =
      let s := uhCharState B₀ ν v₁₀ v₂₀ e₀ θ₁
      uhCharState B₀ ν s.1 s.2.1 s.2.2 θ₂ := by
  dsimp only
  let s := uhCharState B₀ ν v₁₀ v₂₀ e₀ θ₁
  refine eq_uhCharState_of_hasDerivWithinAt (B₀ := B₀) (ν := ν)
    (v₁₀ := s.1) (v₂₀ := s.2.1) (e₀ := s.2.2) (J := univ)
    (v₁ := fun τ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ (θ₁ + τ)).1)
    (v₂ := fun τ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ (θ₁ + τ)).2.1)
    (e := fun τ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ (θ₁ + τ)).2.2)
    ordConnected_univ (mem_univ 0)
    (by rw [add_zero]) (by rw [add_zero]) (by rw [add_zero])
    (fun τ _ ↦ (((hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ (θ₁ + τ)).1.comp τ
      ((hasDerivAt_const τ θ₁).fun_add (hasDerivAt_id τ))).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun τ _ ↦ (((hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ (θ₁ + τ)).2.1.comp τ
      ((hasDerivAt_const τ θ₁).fun_add (hasDerivAt_id τ))).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun τ _ ↦ (((hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ (θ₁ + τ)).2.2.comp τ
      ((hasDerivAt_const τ θ₁).fun_add (hasDerivAt_id τ))).congr_deriv
      (by ring)).hasDerivWithinAt)
    (mem_univ θ₂)

/-- Lagrangian spatial characteristic map `ρL(θ, ρ₀) := ρ₀ + eL(θ, ρ₀) - E₀(ρ₀)` solving
`dρL / dθ = v₁L` with `ρL(0, ρ₀) = ρ₀`. -/
noncomputable def uhCharMap (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) : ℝ :=
  ρ₀ + (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.2 - E₀ ρ₀

/-- Definitional expansion of `uhCharMap`. -/
theorem uhCharMap_def (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀ =
      ρ₀ + (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.2 - E₀ ρ₀ := by rfl

/-- Initial value of the Lagrangian map `uhCharMap` at `θ = 0`. -/
@[simp, grind =]
theorem uhCharMap_zero (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    uhCharMap B₀ ν V₁₀ V₂₀ E₀ 0 ρ₀ = ρ₀ := by
  simp [uhCharMap_def]

/-- Time derivative of `uhCharMap` along a fixed characteristic:
`d/dθ ρL(θ, ρ₀) = v₁L(θ, ρ₀)`. -/
theorem hasDerivAt_uhCharMap_time (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    HasDerivAt (fun τ ↦ uhCharMap B₀ ν V₁₀ V₂₀ E₀ τ ρ₀)
      (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).1 θ := by
  have h3 := (hasDerivAt_uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.2
  have h := ((hasDerivAt_const θ ρ₀).fun_add h3).fun_sub (hasDerivAt_const θ (E₀ ρ₀))
  simpa only [uhCharMap_def, zero_add, sub_zero] using h

/-- Characteristic energy `V₁² + V₂² + E²` of the upper hybrid system. -/
def uhEnergy (v₁ v₂ e : ℝ) : ℝ :=
  v₁ ^ 2 + v₂ ^ 2 + e ^ 2

/-- Definitional expansion of `uhEnergy`. -/
theorem uhEnergy_def (v₁ v₂ e : ℝ) : uhEnergy v₁ v₂ e = v₁ ^ 2 + v₂ ^ 2 + e ^ 2 := by rfl

/-- Pointwise evaluation of `uhEnergy`. -/
@[simp, grind =]
theorem uhEnergy_apply (v₁ v₂ e : ℝ) : uhEnergy v₁ v₂ e = v₁ ^ 2 + v₂ ^ 2 + e ^ 2 := by rfl

/-- Nonnegativity of `uhEnergy`. -/
theorem uhEnergy_nonneg (v₁ v₂ e : ℝ) : 0 ≤ uhEnergy v₁ v₂ e := by
  rw [uhEnergy_def]; positivity

/-- Characteristic energy dissipation identity along any differentiable solution of
`\eqref{charV}` on `J`: `(d/dθ)(V₁² + V₂² + E²) = -2ν(V₁² + V₂²)`. -/
theorem hasDerivWithinAt_uhEnergy {B₀ ν : ℝ} {J : Set ℝ} {v₁ v₂ e : ℝ → ℝ} {θ : ℝ}
    (h1 : HasDerivWithinAt v₁ (-e θ - B₀ * v₂ θ - ν * v₁ θ) J θ)
    (h2 : HasDerivWithinAt v₂ (B₀ * v₁ θ - ν * v₂ θ) J θ)
    (h3 : HasDerivWithinAt e (v₁ θ) J θ) :
    HasDerivWithinAt (fun τ ↦ uhEnergy (v₁ τ) (v₂ τ) (e τ))
      (-2 * ν * (v₁ θ ^ 2 + v₂ θ ^ 2)) J θ := by
  have hd := (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2))
  refine hd.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- Time derivative of `uhEnergy` along `uhCharState`. -/
theorem hasDerivAt_uhEnergy_charState (B₀ ν v₁₀ v₂₀ e₀ θ : ℝ) :
    let s := uhCharState B₀ ν v₁₀ v₂₀ e₀ θ
    HasDerivAt (fun τ ↦
      let st := uhCharState B₀ ν v₁₀ v₂₀ e₀ τ
      uhEnergy st.1 st.2.1 st.2.2) (-2 * ν * (s.1 ^ 2 + s.2.1 ^ 2)) θ := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ θ
  exact (hasDerivWithinAt_uhEnergy h1.hasDerivWithinAt h2.hasDerivWithinAt
    h3.hasDerivWithinAt).hasDerivAt univ_mem

/-- General exponential Grönwall bound on `uhEnergy` in both time directions along any
solution of `\eqref{charV}` on an order-connected interval `J`:
`uhEnergy(θ) ≤ uhEnergy(t₀) * exp (2 * |ν| * |θ - t₀|)`. -/
theorem uhEnergy_le_exp {B₀ ν : ℝ} {J : Set ℝ} (hJ : J.OrdConnected) {t₀ θ : ℝ}
    (ht₀ : t₀ ∈ J) (hθ : θ ∈ J) {v₁ v₂ e : ℝ → ℝ}
    (hd₁ : ∀ s ∈ J, HasDerivWithinAt v₁ (-e s - B₀ * v₂ s - ν * v₁ s) J s)
    (hd₂ : ∀ s ∈ J, HasDerivWithinAt v₂ (B₀ * v₁ s - ν * v₂ s) J s)
    (hd₃ : ∀ s ∈ J, HasDerivWithinAt e (v₁ s) J s) :
    uhEnergy (v₁ θ) (v₂ θ) (e θ) ≤
      uhEnergy (v₁ t₀) (v₂ t₀) (e t₀) * Real.exp (2 * |ν| * |θ - t₀|) := by
  let a := min t₀ θ
  let b := max t₀ θ
  have hsub : Icc a b ⊆ J :=
    hJ.out (min_rec (fun _ ↦ ht₀) (fun _ ↦ hθ)) (max_rec (fun _ ↦ ht₀) (fun _ ↦ hθ))
  let Φ : ℝ → ℝ := fun τ ↦ uhEnergy (v₁ τ) (v₂ τ) (e τ)
  let Φ' : ℝ → ℝ := fun τ ↦ -2 * ν * (v₁ τ ^ 2 + v₂ τ ^ 2)
  have hΦ_cont : ContinuousOn Φ (Icc a b) := fun s hs ↦
    ((hasDerivWithinAt_uhEnergy (hd₁ s (hsub hs)) (hd₂ s (hsub hs))
      (hd₃ s (hsub hs))).mono hsub).continuousWithinAt
  have hΦ_deriv : ∀ s ∈ Ioo a b, HasDerivAt Φ (Φ' s) s := fun s hs ↦
    ((hasDerivWithinAt_uhEnergy (hd₁ s (hsub (Ioo_subset_Icc_self hs)))
      (hd₂ s (hsub (Ioo_subset_Icc_self hs)))
      (hd₃ s (hsub (Ioo_subset_Icc_self hs)))).mono hsub).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hbound : ∀ s ∈ Ioo a b, ‖Φ' s‖ ≤ (2 * |ν|) * ‖Φ s‖ + 0 := fun s _ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero, abs_of_nonneg (uhEnergy_nonneg _ _ _)]
    have habs : |-2 * ν * (v₁ s ^ 2 + v₂ s ^ 2)| = 2 * |ν| * (v₁ s ^ 2 + v₂ s ^ 2) := by
      have hsq : 0 ≤ v₁ s ^ 2 + v₂ s ^ 2 := by positivity
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg hsq]
    rw [habs, uhEnergy_def]
    have he2 : 0 ≤ e s ^ 2 := sq_nonneg _
    nlinarith [abs_nonneg ν]
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := Φ) (f' := Φ') ⟨min_le_left _ _, le_max_left _ _⟩ hΦ_cont hΦ_deriv
    (by rw [Real.norm_eq_abs, abs_of_nonneg (uhEnergy_nonneg _ _ _)])
    hbound θ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [gronwallBound_ε0, Real.norm_eq_abs, abs_of_nonneg (uhEnergy_nonneg _ _ _)] at hgr
  exact hgr

/-- For nonnegative damping `ν ≥ 0`, `uhEnergy` is nonincreasing in forward time
(`t₀ ≤ θ`) on any order-connected interval `J`. -/
theorem uhEnergy_le_of_nu_nonneg {B₀ ν : ℝ} (hν : 0 ≤ ν) {J : Set ℝ} (hJ : J.OrdConnected)
    {t₀ θ : ℝ} (ht₀ : t₀ ∈ J) (hθ : θ ∈ J) (htle : t₀ ≤ θ) {v₁ v₂ e : ℝ → ℝ}
    (hd₁ : ∀ s ∈ J, HasDerivWithinAt v₁ (-e s - B₀ * v₂ s - ν * v₁ s) J s)
    (hd₂ : ∀ s ∈ J, HasDerivWithinAt v₂ (B₀ * v₁ s - ν * v₂ s) J s)
    (hd₃ : ∀ s ∈ J, HasDerivWithinAt e (v₁ s) J s) :
    uhEnergy (v₁ θ) (v₂ θ) (e θ) ≤ uhEnergy (v₁ t₀) (v₂ t₀) (e t₀) := by
  have hsub : Icc t₀ θ ⊆ J := hJ.out ht₀ hθ
  let Φ : ℝ → ℝ := fun τ ↦ uhEnergy (v₁ τ) (v₂ τ) (e τ)
  have hΦ_cont : ContinuousOn Φ (Icc t₀ θ) := fun s hs ↦
    ((hasDerivWithinAt_uhEnergy (hd₁ s (hsub hs)) (hd₂ s (hsub hs))
      (hd₃ s (hsub hs))).mono hsub).continuousWithinAt
  have hΦ_diff : DifferentiableOn ℝ Φ (interior (Icc t₀ θ)) := fun s hs ↦ by
    rw [interior_Icc] at hs
    exact (((hasDerivWithinAt_uhEnergy (hd₁ s (hsub (Ioo_subset_Icc_self hs)))
      (hd₂ s (hsub (Ioo_subset_Icc_self hs)))
      (hd₃ s (hsub (Ioo_subset_Icc_self hs)))).mono hsub).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn Φ (Icc t₀ θ) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ θ) hΦ_cont hΦ_diff fun s hs ↦ by
      rw [interior_Icc] at hs
      have hd := ((hasDerivWithinAt_uhEnergy (hd₁ s (hsub (Ioo_subset_Icc_self hs)))
        (hd₂ s (hsub (Ioo_subset_Icc_self hs)))
        (hd₃ s (hsub (Ioo_subset_Icc_self hs)))).mono hsub).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
      rw [hd.deriv]
      have hsum : 0 ≤ v₁ s ^ 2 + v₂ s ^ 2 := by positivity
      nlinarith
  exact hanti ⟨le_rfl, htle⟩ ⟨htle, le_rfl⟩ htle

/-- At zero damping (`ν = 0`), `uhEnergy` is conserved along any characteristic curve
on an order-connected interval `J`. -/
theorem uhEnergy_const_of_nu_zero {B₀ : ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    {t₀ θ : ℝ} (ht₀ : t₀ ∈ J) (hθ : θ ∈ J) {v₁ v₂ e : ℝ → ℝ}
    (hd₁ : ∀ s ∈ J, HasDerivWithinAt v₁ (-e s - B₀ * v₂ s - 0 * v₁ s) J s)
    (hd₂ : ∀ s ∈ J, HasDerivWithinAt v₂ (B₀ * v₁ s - 0 * v₂ s) J s)
    (hd₃ : ∀ s ∈ J, HasDerivWithinAt e (v₁ s) J s) :
    uhEnergy (v₁ θ) (v₂ θ) (e θ) = uhEnergy (v₁ t₀) (v₂ t₀) (e t₀) := by
  have h1 := uhEnergy_le_exp hJ ht₀ hθ hd₁ hd₂ hd₃
  have h2 := uhEnergy_le_exp hJ hθ ht₀ hd₁ hd₂ hd₃
  simp only [abs_zero, mul_zero, zero_mul, Real.exp_zero, mul_one] at h1 h2
  linarith

end CharacteristicFlow

/-! ### 4. Radon Linear Solution `\eqref{Lin}`–`\eqref{LinID}` and `uhQ = 1 + uhP₃ - s₀` -/

section RadonLinearSystem

/-- Full solution column vector `Y(θ) = [Q(θ); P₁(θ); P₂(θ); P₃(θ)]` of the homogeneous Radon
linear system `\eqref{Lin}` with initial data `Y(0) = [1; q₁₀; q₂₀; s₀]`. -/
noncomputable def uhY (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1) ℝ :=
  NormedSpace.exp (θ • uhM B₀ ν) *
    Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (uhRiccatiVec q₁₀ q₂₀ s₀)

/-- Definitional expansion of `uhY`. -/
theorem uhY_def (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) :
    uhY B₀ ν q₁₀ q₂₀ s₀ θ =
      NormedSpace.exp (θ • uhM B₀ ν) *
        Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (uhRiccatiVec q₁₀ q₂₀ s₀) := by rfl

/-- Upper scalar component `Q(θ)` of `uhY` (`\eqref{Q}`). -/
noncomputable def uhQ (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) : ℝ :=
  (uhY B₀ ν q₁₀ q₂₀ s₀ θ) (Sum.inl 0) 0

/-- First lower component `P₁(θ)` of `uhY`. -/
noncomputable def uhP₁ (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) : ℝ :=
  (uhY B₀ ν q₁₀ q₂₀ s₀ θ) (Sum.inr 0) 0

/-- Second lower component `P₂(θ)` of `uhY`. -/
noncomputable def uhP₂ (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) : ℝ :=
  (uhY B₀ ν q₁₀ q₂₀ s₀ θ) (Sum.inr 1) 0

/-- Third lower component `P₃(θ)` of `uhY`. -/
noncomputable def uhP₃ (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) : ℝ :=
  (uhY B₀ ν q₁₀ q₂₀ s₀ θ) (Sum.inr 2) 0

/-- Definitional expansion of `uhQ`. -/
theorem uhQ_def (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) :
    uhQ B₀ ν q₁₀ q₂₀ s₀ θ = (uhY B₀ ν q₁₀ q₂₀ s₀ θ) (Sum.inl 0) 0 := by rfl

/-- Definitional expansion of `uhP₁`. -/
theorem uhP₁_def (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) :
    uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ = (uhY B₀ ν q₁₀ q₂₀ s₀ θ) (Sum.inr 0) 0 := by rfl

/-- Definitional expansion of `uhP₂`. -/
theorem uhP₂_def (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) :
    uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ = (uhY B₀ ν q₁₀ q₂₀ s₀ θ) (Sum.inr 1) 0 := by rfl

/-- Definitional expansion of `uhP₃`. -/
theorem uhP₃_def (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) :
    uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ = (uhY B₀ ν q₁₀ q₂₀ s₀ θ) (Sum.inr 2) 0 := by rfl

/-- Initial value of `uhY` at `θ = 0`. -/
@[simp, grind =]
theorem uhY_zero (B₀ ν q₁₀ q₂₀ s₀ : ℝ) :
    uhY B₀ ν q₁₀ q₂₀ s₀ 0 =
      Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (uhRiccatiVec q₁₀ q₂₀ s₀) := by
  simp [uhY_def, NormedSpace.exp_zero]

/-- Initial value `Q(0) = 1`. -/
@[simp, grind =]
theorem uhQ_zero (B₀ ν q₁₀ q₂₀ s₀ : ℝ) : uhQ B₀ ν q₁₀ q₂₀ s₀ 0 = 1 := by
  simp [uhQ_def]

/-- Initial value `P₁(0) = q₁₀`. -/
@[simp, grind =]
theorem uhP₁_zero (B₀ ν q₁₀ q₂₀ s₀ : ℝ) : uhP₁ B₀ ν q₁₀ q₂₀ s₀ 0 = q₁₀ := by
  simp [uhP₁_def]

/-- Initial value `P₂(0) = q₂₀`. -/
@[simp, grind =]
theorem uhP₂_zero (B₀ ν q₁₀ q₂₀ s₀ : ℝ) : uhP₂ B₀ ν q₁₀ q₂₀ s₀ 0 = q₂₀ := by
  simp [uhP₂_def]

/-- Initial value `P₃(0) = s₀`. -/
@[simp, grind =]
theorem uhP₃_zero (B₀ ν q₁₀ q₂₀ s₀ : ℝ) : uhP₃ B₀ ν q₁₀ q₂₀ s₀ 0 = s₀ := by
  simp [uhP₃_def]

/-- `uhY` solves the Radon linear block system `IsRadonLinearSolOn` on every `J`. -/
theorem isRadonLinearSolOn_uhY (B₀ ν q₁₀ q₂₀ s₀ : ℝ) (J : Set ℝ) :
    IsRadonLinearSolOn (fun _ ↦ uhM₁₁) (fun _ ↦ uhM₁₂) (fun _ ↦ uhM₂₁) (fun _ ↦ uhM₂₂ B₀ ν)
      (fun θ ↦ (uhY B₀ ν q₁₀ q₂₀ s₀ θ).toRows₁)
      (fun θ ↦ (uhY B₀ ν q₁₀ q₂₀ s₀ θ).toRows₂) J := by
  simpa only [uhY_def, sub_zero, ← uhM_def] using
    (ODE.isRadonLinearSolOn_exp_smul uhM₁₁ uhM₁₂ uhM₂₁ (uhM₂₂ B₀ ν) 1
      (uhRiccatiVec q₁₀ q₂₀ s₀) 0 J).1

/-- Entrywise ODE derivatives of `(uhQ, uhP₁, uhP₂, uhP₃)`:
`Q' = P₁`, `P₁' = -P₃ - B₀ P₂ - ν P₁`, `P₂' = B₀ P₁ - ν P₂`, `P₃' = P₁`. -/
theorem hasDerivAt_uhY_components (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) :
    HasDerivAt (uhQ B₀ ν q₁₀ q₂₀ s₀) (uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ) θ ∧
      HasDerivAt (uhP₁ B₀ ν q₁₀ q₂₀ s₀)
        (-uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ - B₀ * uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ -
          ν * uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ) θ ∧
      HasDerivAt (uhP₂ B₀ ν q₁₀ q₂₀ s₀)
        (B₀ * uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ - ν * uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ) θ ∧
      HasDerivAt (uhP₃ B₀ ν q₁₀ q₂₀ s₀) (uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ) θ := by
  have hsol := (isRadonLinearSolOn_iff_entries _ _ _ _ _ _ univ).1
    (isRadonLinearSolOn_uhY B₀ ν q₁₀ q₂₀ s₀ univ)
  have hQ : HasDerivAt (uhQ B₀ ν q₁₀ q₂₀ s₀) (uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ) θ := by
    have hd := hasDerivWithinAt_univ.1 (hsol.1 θ (mem_univ θ) 0 0)
    refine hd.congr_deriv ?_
    simp [uhM₁₁_apply, uhM₁₂_apply, Matrix.mul_apply, uhP₁_def]
  have hP : ∀ i : Fin 3, HasDerivAt
      (fun τ ↦ (uhY B₀ ν q₁₀ q₂₀ s₀ τ) (Sum.inr i) 0)
      ((uhM₂₂ B₀ ν * (uhY B₀ ν q₁₀ q₂₀ s₀ θ).toRows₂) i 0) θ := fun i ↦ by
    have hd := hasDerivWithinAt_univ.1 (hsol.2 θ (mem_univ θ) i 0)
    refine hd.congr_deriv ?_
    simp [uhM₂₁_apply, Matrix.mul_apply]
  refine ⟨hQ, ?_, ?_, ?_⟩
  · refine (hP 0).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, uhM₂₂_apply, uhP₁_def, uhP₂_def, uhP₃_def]
    ring
  · refine (hP 1).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, uhM₂₂_apply, uhP₁_def, uhP₂_def]
    ring
  · refine (hP 2).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, uhM₂₂_apply, uhP₁_def]

/-- Because `uhM₂₁ = 0`, the lower block `(uhP₁, uhP₂, uhP₃)` of `uhY` decouples
completely and coincides identically with `uhCharState B₀ ν q₁₀ q₂₀ s₀ θ`. -/
theorem uhP_eq_uhCharState (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) :
    (uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ, uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ, uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ) =
      uhCharState B₀ ν q₁₀ q₂₀ s₀ θ := by
  have hall := fun τ ↦ hasDerivAt_uhY_components B₀ ν q₁₀ q₂₀ s₀ τ
  exact eq_uhCharState_of_hasDerivWithinAt ordConnected_univ (mem_univ 0)
    (uhP₁_zero B₀ ν q₁₀ q₂₀ s₀) (uhP₂_zero B₀ ν q₁₀ q₂₀ s₀) (uhP₃_zero B₀ ν q₁₀ q₂₀ s₀)
    (fun τ _ ↦ (hall τ).2.1.hasDerivWithinAt)
    (fun τ _ ↦ (hall τ).2.2.1.hasDerivWithinAt)
    (fun τ _ ↦ (hall τ).2.2.2.hasDerivWithinAt) (mem_univ θ)

/-- **Fundamental algebraic link** between the Radon determinant factor `uhQ` and the characteristic
state: `uhQ B₀ ν q₁₀ q₂₀ s₀ θ = 1 + uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ - s₀`. -/
theorem uhQ_eq_one_add_uhP₃_sub (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) :
    uhQ B₀ ν q₁₀ q₂₀ s₀ θ = 1 + uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ - s₀ := by
  have hd : ∀ τ : ℝ, HasDerivAt
      (fun s ↦ uhQ B₀ ν q₁₀ q₂₀ s₀ s - uhP₃ B₀ ν q₁₀ q₂₀ s₀ s) 0 τ := fun τ ↦ by
    obtain ⟨hq, _, _, hp3⟩ := hasDerivAt_uhY_components B₀ ν q₁₀ q₂₀ s₀ τ
    simpa only [sub_self] using hq.fun_sub hp3
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt)
    (fun τ ↦ (hd τ).deriv) θ 0
  simp only [uhQ_zero, uhP₃_zero] at hconst
  linarith

/-- Expresses `uhQ` directly in terms of the third component of
`uhCharState`. -/
theorem uhQ_eq_one_add_charState_sub (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) :
    uhQ B₀ ν q₁₀ q₂₀ s₀ θ =
      1 + (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.2 - s₀ := by
  rw [uhQ_eq_one_add_uhP₃_sub, ← (uhP_eq_uhCharState B₀ ν q₁₀ q₂₀ s₀ θ)]

/-- The full `4 × 1` vector `uhY B₀ ν q₁₀ q₂₀ s₀ θ` is never zero, because `exp (θ • uhM)` is
invertible and `uhY(0)` has first coordinate `1 ≠ 0`. -/
theorem uhY_ne_zero (B₀ ν q₁₀ q₂₀ s₀ θ : ℝ) :
    uhY B₀ ν q₁₀ q₂₀ s₀ θ ≠ 0 := by
  intro h0
  let E : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ := NormedSpace.exp (θ • uhM B₀ ν)
  have hinv : IsUnit E := isUnit_exp_smul (uhM B₀ ν) θ
  have hinit : Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (uhRiccatiVec q₁₀ q₂₀ s₀) = 0 := by
    obtain ⟨u, hu⟩ := hinv
    have hmul :
        (u⁻¹).val * (E * Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (uhRiccatiVec q₁₀ q₂₀ s₀)) = 0 := by
      rw [← uhY_def, h0, Matrix.mul_zero]
    rw [← Matrix.mul_assoc, ← hu] at hmul
    simpa only [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] using hmul
  have h1 := congrFun (congrFun hinit (Sum.inl 0)) 0
  simp at h1

/-- Joint `C^∞` smoothness of `uhQ` in `(q₁₀, q₂₀, s₀, θ)`. -/
theorem contDiff_uhQ (B₀ ν : ℝ) :
    ContDiff ℝ ⊤ (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      uhQ B₀ ν p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have heq : (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ uhQ B₀ ν p.1.1 p.1.2.1 p.1.2.2 p.2) =
      fun p ↦ 1 + (uhCharState B₀ ν p.1.1 p.1.2.1 p.1.2.2 p.2).2.2 - p.1.2.2 := by
    ext p; exact uhQ_eq_one_add_charState_sub B₀ ν p.1.1 p.1.2.1 p.1.2.2 p.2
  rw [heq]
  exact ((contDiff_const.add (contDiff_uhCharState B₀ ν).snd.snd).sub contDiff_fst.snd.snd)

end RadonLinearSystem

/-! ### 5. Spatial-Derivative Riccati System `\eqref{ch}` and Radon Lemma (``) -/

section RadonLemma

/-- A triple `(q₁, q₂, s)` satisfies the spatial-derivative Riccati system `\eqref{ch}` on `J`:
`q₁' = -q₁² - s - B₀ q₂ - ν q₁`, `q₂' = -q₁ q₂ + B₀ q₁ - ν q₂`, `s' = q₁ (1 - s)`. -/
def IsUpperHybridRiccatiSolOn (B₀ ν : ℝ) (q₁ q₂ s : ℝ → ℝ) (J : Set ℝ) : Prop :=
  (∀ θ ∈ J, HasDerivWithinAt q₁ (-q₁ θ ^ 2 - s θ - B₀ * q₂ θ - ν * q₁ θ) J θ) ∧
  (∀ θ ∈ J, HasDerivWithinAt q₂ (-q₁ θ * q₂ θ + B₀ * q₁ θ - ν * q₂ θ) J θ) ∧
  (∀ θ ∈ J, HasDerivWithinAt s (q₁ θ * (1 - s θ)) J θ)

/-- Definitional expansion of `IsUpperHybridRiccatiSolOn`. -/
theorem isUpperHybridRiccatiSolOn_def (B₀ ν : ℝ) (q₁ q₂ s : ℝ → ℝ) (J : Set ℝ) :
    IsUpperHybridRiccatiSolOn B₀ ν q₁ q₂ s J =
      ((∀ θ ∈ J, HasDerivWithinAt q₁ (-q₁ θ ^ 2 - s θ - B₀ * q₂ θ - ν * q₁ θ) J θ) ∧
      (∀ θ ∈ J, HasDerivWithinAt q₂ (-q₁ θ * q₂ θ + B₀ * q₁ θ - ν * q₂ θ) J θ) ∧
      (∀ θ ∈ J, HasDerivWithinAt s (q₁ θ * (1 - s θ)) J θ)) := by rfl

/-- Characterization of `IsUpperHybridRiccatiSolOn`. -/
@[simp, grind =]
theorem isUpperHybridRiccatiSolOn_iff (B₀ ν : ℝ) (q₁ q₂ s : ℝ → ℝ) (J : Set ℝ) :
    IsUpperHybridRiccatiSolOn B₀ ν q₁ q₂ s J ↔
      (∀ θ ∈ J, HasDerivWithinAt q₁ (-q₁ θ ^ 2 - s θ - B₀ * q₂ θ - ν * q₁ θ) J θ) ∧
      (∀ θ ∈ J, HasDerivWithinAt q₂ (-q₁ θ * q₂ θ + B₀ * q₁ θ - ν * q₂ θ) J θ) ∧
      (∀ θ ∈ J, HasDerivWithinAt s (q₁ θ * (1 - s θ)) J θ) := Iff.rfl

/-- Equivalence between `IsUpperHybridRiccatiSolOn` and the rectangular matrix
Riccati ODE `ODE.IsMatrixRiccatiSolOn` for blocks `\eqref{M}`. -/
theorem isUpperHybridRiccatiSolOn_iff_matrixRiccatiSolOn (B₀ ν : ℝ)
    (q₁ q₂ s : ℝ → ℝ) (J : Set ℝ) :
    IsUpperHybridRiccatiSolOn B₀ ν q₁ q₂ s J ↔
      IsMatrixRiccatiSolOn (fun _ ↦ uhM₁₁) (fun _ ↦ uhM₁₂) (fun _ ↦ uhM₂₁)
        (fun _ ↦ uhM₂₂ B₀ ν) (fun θ ↦ uhRiccatiVec (q₁ θ) (q₂ θ) (s θ)) J := by
  rw [isUpperHybridRiccatiSolOn_iff, isMatrixRiccatiSolOn_iff_entries]
  constructor
  · rintro ⟨h1, h2, h3⟩ θ hθ i j
    fin_cases i <;> fin_cases j
    · refine (h1 θ hθ).congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_three, uhM₁₁_apply, uhM₁₂_apply, uhM₂₁_apply,
        uhM₂₂_apply, uhRiccatiVec_apply]; ring
    · refine (h2 θ hθ).congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_three, uhM₁₁_apply, uhM₁₂_apply, uhM₂₁_apply,
        uhM₂₂_apply, uhRiccatiVec_apply]; ring
    · refine (h3 θ hθ).congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_three, uhM₁₁_apply, uhM₁₂_apply, uhM₂₁_apply,
        uhM₂₂_apply, uhRiccatiVec_apply]; ring
  · intro h
    refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
    · refine (h θ hθ 0 0).congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_three, uhM₁₁_apply, uhM₁₂_apply, uhM₂₁_apply,
        uhM₂₂_apply, uhRiccatiVec_apply]; ring
    · refine (h θ hθ 1 0).congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_three, uhM₁₁_apply, uhM₁₂_apply, uhM₂₁_apply,
        uhM₂₂_apply, uhRiccatiVec_apply]; ring
    · refine (h θ hθ 2 0).congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_three, uhM₁₁_apply, uhM₁₂_apply, uhM₂₁_apply,
        uhM₂₂_apply, uhRiccatiVec_apply]; ring

/-- **Theorem 2 (``, the Radon lemma)**: general rectangular correspondence between the
matrix Riccati equation `\eqref{Ric}` and the homogeneous linear block equation
`\eqref{Lin}`–`\eqref{LinID}`, specialized from `PaperLib.Analysis.ODE.MatrixRiccati`. -/
theorem radonLemma {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ} {t₀ : ℝ}
    {W₀ : Matrix m n ℝ} (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J)
    (hQ₀ : Q t₀ = 1) (hP₀ : P t₀ = W₀) (hdet : ∀ t ∈ J, (Q t).det ≠ 0) :
    IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) J ∧
      P t₀ * (Q t₀)⁻¹ = W₀ :=
  isMatrixRiccatiSolOn_mul_inv_and_eq_of_isRadonLinearSolOn hQP hdet hQ₀ hP₀

/-- Forward Radon solution for `\eqref{ch}`: whenever `uhQ ≠ 0` on `J`, the quotients
`P₁ / Q`, `P₂ / Q`, `P₃ / Q` satisfy the spatial-derivative Riccati system `\eqref{ch}` on `J`
with initial values `(q₁₀, q₂₀, s₀)` at `θ = 0`. -/
theorem upperHybrid_radon_forward (B₀ ν q₁₀ q₂₀ s₀ : ℝ) {J : Set ℝ}
    (hQ : ∀ θ ∈ J, uhQ B₀ ν q₁₀ q₂₀ s₀ θ ≠ 0) :
    let Q := uhQ B₀ ν q₁₀ q₂₀ s₀
    IsUpperHybridRiccatiSolOn B₀ ν
      (fun θ ↦ uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ / Q θ)
      (fun θ ↦ uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ / Q θ)
      (fun θ ↦ uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ / Q θ) J := by
  intro Q
  rw [isUpperHybridRiccatiSolOn_iff_matrixRiccatiSolOn]
  have hQunit : ∀ θ ∈ J, IsUnit ((uhY B₀ ν q₁₀ q₂₀ s₀ θ).toRows₁) := by
    intro θ hθ
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
    exact hQ θ hθ
  have hric := (isRadonLinearSolOn_uhY B₀ ν q₁₀ q₂₀ s₀ J).isMatrixRiccatiSolOn_mul_inv hQunit
  have heq : (fun θ ↦ (uhY B₀ ν q₁₀ q₂₀ s₀ θ).toRows₂ * ((uhY B₀ ν q₁₀ q₂₀ s₀ θ).toRows₁)⁻¹) =
      (fun θ ↦ uhRiccatiVec (uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ / Q θ)
        (uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ / Q θ) (uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ / Q θ)) := by
    ext θ i j
    fin_cases j
    have hinv : ∀ a b : Fin 1, ((uhY B₀ ν q₁₀ q₂₀ s₀ θ).toRows₁)⁻¹ a b = (Q θ)⁻¹ := by
      intro a b; fin_cases a; fin_cases b
      have h1 : (uhY B₀ ν q₁₀ q₂₀ s₀ θ).toRows₁ = Matrix.of (fun _ _ : Fin 1 ↦ Q θ) := by
        ext x y; fin_cases x; fin_cases y; rfl
      rw [h1]
      simp
    fin_cases i <;>
      · simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Matrix.toRows₂_apply, uhRiccatiVec_apply]
        rw [hinv]
        simp [div_eq_mul_inv, uhP₁_def, uhP₂_def, uhP₃_def, Q]
  rwa [← heq]

/-- Converse Radon theorem for `\eqref{ch}`: any solution `(q₁, q₂, s)` of `\eqref{ch}` on an
order-connected interval `J` (`0 ∈ J`) forces `uhQ ≠ 0` on `J` and equals `(uhP₁ / uhQ, uhP₂ / uhQ,
uhP₃ / uhQ)`. -/
theorem upperHybrid_radon_converse {B₀ ν q₁₀ q₂₀ s₀ : ℝ} {q₁ q₂ s : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hsol : IsUpperHybridRiccatiSolOn B₀ ν q₁ q₂ s J)
    (hq₁₀ : q₁ 0 = q₁₀) (hq₂₀ : q₂ 0 = q₂₀) (hs₀ : s 0 = s₀) {θ : ℝ} (hθ : θ ∈ J) :
    uhQ B₀ ν q₁₀ q₂₀ s₀ θ ≠ 0 ∧
      q₁ θ = uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ / uhQ B₀ ν q₁₀ q₂₀ s₀ θ ∧
      q₂ θ = uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ / uhQ B₀ ν q₁₀ q₂₀ s₀ θ ∧
      s θ = uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ / uhQ B₀ ν q₁₀ q₂₀ s₀ θ := by
  have hric := (isUpperHybridRiccatiSolOn_iff_matrixRiccatiSolOn B₀ ν q₁ q₂ s J).1 hsol
  have hQ0 : (uhY B₀ ν q₁₀ q₂₀ s₀ 0).toRows₁ = 1 := by simp [Matrix.toRows₁_fromRows]
  have hP0 : (uhY B₀ ν q₁₀ q₂₀ s₀ 0).toRows₂ = uhRiccatiVec (q₁ 0) (q₂ 0) (s 0) := by
    simp [Matrix.toRows₂_fromRows, hq₁₀, hq₂₀, hs₀]
  have hdet := ODE.det_ne_zero_of_exists_isMatrixRiccatiSolOn hJ h0
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const hric
    (isRadonLinearSolOn_uhY B₀ ν q₁₀ q₂₀ s₀ J) hQ0 hP0 hθ
  have hunit := ODE.isUnit_fst_of_exists_isMatrixRiccatiSolOn hJ h0
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const hric
    (isRadonLinearSolOn_uhY B₀ ν q₁₀ q₂₀ s₀ J) hQ0 hP0 hθ
  have hQne : uhQ B₀ ν q₁₀ q₂₀ s₀ θ ≠ 0 := by
    simpa [Matrix.det_fin_one, uhQ_def] using hdet
  have hW := hunit.2
  have hinv : ((uhY B₀ ν q₁₀ q₂₀ s₀ θ).toRows₁)⁻¹ 0 0 = (uhQ B₀ ν q₁₀ q₂₀ s₀ θ)⁻¹ := by
    have h1 : (uhY B₀ ν q₁₀ q₂₀ s₀ θ).toRows₁ =
        Matrix.of (fun _ _ : Fin 1 ↦ uhQ B₀ ν q₁₀ q₂₀ s₀ θ) := by
      ext a b; fin_cases a; fin_cases b; rfl
    rw [h1]
    simp
  have hi := fun i : Fin 3 ↦ congrFun (congrFun hW i) 0
  refine ⟨hQne, ?_, ?_, ?_⟩
  · simpa [Matrix.mul_apply, hinv, div_eq_mul_inv, uhP₁_def, uhQ_def] using hi 0
  · simpa [Matrix.mul_apply, hinv, div_eq_mul_inv, uhP₂_def, uhQ_def] using hi 1
  · simpa [Matrix.mul_apply, hinv, div_eq_mul_inv, uhP₃_def, uhQ_def] using hi 2

end RadonLemma

end Papers.arxiv_2111_07826
