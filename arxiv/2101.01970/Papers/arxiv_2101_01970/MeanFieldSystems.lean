module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Michael Herty, Dante Kalise,
   Chiara Segala, "Moment-Driven Predictive Control of Mean-Field Collective Dynamics",
   arXiv:2101.01970, https://arxiv.org/abs/2101.01970, DOI: https://doi.org/10.1137/21m1391559.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01970.ContinuityMoments
public import Papers.arxiv_2101_01970.MicroscopicControl

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.TestFunction

/-!
# Mean-Field Controlled Continuity Equations and Empirical Solutions

Formalizes the mean-field continuity PDEs, marginal reductions, and empirical particle realizations
from Section 3 and Section 5.2 of Giacomo Albi, Michael Herty, Dante Kalise, and Chiara Segala,
*Moment-Driven Predictive Control of Mean-Field Collective Dynamics* (`arXiv:2101.01970v2`), under
standard Lean axioms:

1. **Mean-field vector fields**: `meanFieldCtrlTerm`, `meanFieldOpenLoopJointVF`,
   `meanFieldOpenLoopNonlinearVF`, `meanFieldLinearVF`, `meanFieldInexactJointVF`,
   `meanFieldInexactNonlinearVF`, `meanFieldClosedLoopVF`, and `kineticMeanFieldVF`.
2. **Solution predicates and marginal reductions**: `IsMeanFieldOpenLoopSol`,
   `IsMeanFieldInexactSol`, `IsMeanFieldClosedLoopSol`, `IsKineticMeanFieldSol`, the conditional
   marginal identity `IsMeanFieldOpenLoopSol.fst_weak_eq`, the linear marginal continuity equation
   `IsMeanFieldOpenLoopSol.snd_isContinuityEquation`, and the inexact second-marginal invariance
   `IsMeanFieldInexactSol.snd_eq`.
3. **Joint non-vacuity and empirical realizations**: `exists_isMeanFieldOpenLoopSol_empirical`,
   `exists_isMeanFieldInexactSol_empirical`, `exists_isMeanFieldClosedLoopSol_empirical`, and
   `exists_isKineticMeanFieldSol_empirical_constKernel`.

## Source correspondence
* `arXiv:2101.01970v2` (`AHKS21.tex`):
  * Section 3.1 (`\eqref{eq:jointmean-field}`, `\eqref{eq:mean-field_nonlinear}`,
    `\eqref{eq:mean-field_Linear}`, lines 309–327): `meanFieldOpenLoopJointVF`,
    `IsMeanFieldOpenLoopSol`, `IsMeanFieldOpenLoopSol.fst_weak_eq`,
    `IsMeanFieldOpenLoopSol.snd_isContinuityEquation`.
  * Unnumbered Remark (`\eqref{eq:jointmean-field_0}`, `\eqref{eq:mean-field_nonlinear_0}`,
    lines 329–341): `IsMeanFieldInexactSol`, `IsMeanFieldInexactSol.fst_weak_eq`,
    `IsMeanFieldInexactSol.snd_eq`.
  * Section 3.2 (`\eqref{eq:MF_FBA}`, lines 533–538): `meanFieldClosedLoopVF`,
    `IsMeanFieldClosedLoopSol`.
  * Section 5.2 (`\eqref{eq:MF_CS}`, lines 810–815): `kineticMeanFieldVF`,
    `IsKineticMeanFieldSol`.

## Formalization notes
None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2101_01970

section MeanFieldVectorFields

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Mean-field feedback control `-((kd / ν) • w + (ko / ν) • m₁[f])`. -/
noncomputable def meanFieldCtrlTerm {d : ℕ} (ν kd ko : ℝ) (f : Measure (Euc(d)))
    (w : Euc(d)) : Euc(d) :=
  -((kd / ν) • w + (ko / ν) • firstMoment f)

/-- Defining equality for `meanFieldCtrlTerm`. -/
theorem meanFieldCtrlTerm_def {d : ℕ} (ν kd ko : ℝ) (f : Measure (Euc(d))) :
    meanFieldCtrlTerm ν kd ko f = fun w ↦ -((kd / ν) • w + (ko / ν) • firstMoment f) := by rfl

/-- Evaluation of `meanFieldCtrlTerm`. -/
@[simp, grind =]
theorem meanFieldCtrlTerm_apply {d : ℕ} (ν kd ko : ℝ) (f : Measure (Euc(d))) (w : Euc(d)) :
    meanFieldCtrlTerm ν kd ko f w = -((kd / ν) • w + (ko / ν) • firstMoment f) := by rfl

/-- Exact discrepancy between microscopic `microRiccatiCtrl` and mean-field `meanFieldCtrlTerm` on
an empirical measure: `O(1 / N)` diagonal correction `(ko / (N * ν)) • w i`. -/
theorem microRiccatiCtrl_sub_meanFieldCtrlTerm_empirical {d N : ℕ} [NeZero N] (ν kd ko : ℝ)
    (w : Fin N → Euc(d)) (i : Fin N) :
    microRiccatiCtrl ν kd ko w i -
        meanFieldCtrlTerm ν kd ko (empiricalMeasure w : Measure (Euc(d))) (w i) =
      (ko / ((N : ℝ) * ν)) • w i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [microRiccatiCtrl_apply, meanFieldCtrlTerm_apply, firstMoment_empiricalMeasure]
  ext k
  simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hN]; ring

/-- Adjusted microscopic Riccati control with `kd + ko / N` matches `meanFieldCtrlTerm` on
`empiricalMeasure w`. -/
theorem microRiccatiCtrl_adjusted_eq_meanFieldCtrlTerm {d N : ℕ} [NeZero N] (ν kd ko : ℝ)
    (w : Fin N → Euc(d)) (i : Fin N) :
    microRiccatiCtrl ν (kd + ko / (N : ℝ)) ko w i =
      meanFieldCtrlTerm ν kd ko (empiricalMeasure w : Measure (Euc(d))) (w i) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [microRiccatiCtrl_apply, meanFieldCtrlTerm_apply, firstMoment_empiricalMeasure]
  ext k
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hN]; ring

/-- Joint phase-space velocity field for open-loop mean-field Riccati control
`\eqref{eq:jointmean-field}`. -/
noncomputable def meanFieldOpenLoopJointVF {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (pbar ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d))) (r : ℝ)
    (p : Phase(d)) : Phase(d) :=
  (nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1 +
      meanFieldCtrlTerm ν (kd r) (ko r) (lam r : Measure (Phase(d))).snd p.2,
    pbar • (firstMoment (lam r : Measure (Phase(d))).snd - p.2) +
      meanFieldCtrlTerm ν (kd r) (ko r) (lam r : Measure (Phase(d))).snd p.2)

/-- Defining equality for `meanFieldOpenLoopJointVF`. -/
theorem meanFieldOpenLoopJointVF_def {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (pbar ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d))) :
    meanFieldOpenLoopJointVF P pbar ν kd ko lam = fun r p ↦
      (nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1 +
          meanFieldCtrlTerm ν (kd r) (ko r) (lam r : Measure (Phase(d))).snd p.2,
        pbar • (firstMoment (lam r : Measure (Phase(d))).snd - p.2) +
          meanFieldCtrlTerm ν (kd r) (ko r) (lam r : Measure (Phase(d))).snd p.2) := by rfl

/-- Evaluation of `meanFieldOpenLoopJointVF`. -/
@[simp, grind =]
theorem meanFieldOpenLoopJointVF_apply {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (pbar ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d))) (r : ℝ) (p : Phase(d)) :
    meanFieldOpenLoopJointVF P pbar ν kd ko lam r p =
      (nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1 +
          meanFieldCtrlTerm ν (kd r) (ko r) (lam r : Measure (Phase(d))).snd p.2,
        pbar • (firstMoment (lam r : Measure (Phase(d))).snd - p.2) +
          meanFieldCtrlTerm ν (kd r) (ko r) (lam r : Measure (Phase(d))).snd p.2) := by rfl

/-- Marginal nonlinear velocity field `\eqref{eq:mean-field_nonlinear}` via `condFirstMoment`. -/
noncomputable def meanFieldOpenLoopNonlinearVF {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d))) (r : ℝ) (v : Euc(d)) : Euc(d) :=
  nonlocalDrift P (lam r : Measure (Phase(d))).fst v +
    meanFieldCtrlTerm ν (kd r) (ko r) (lam r : Measure (Phase(d))).snd
      (condFirstMoment (lam r : Measure (Phase(d))) v)

/-- Defining equality for `meanFieldOpenLoopNonlinearVF`. -/
theorem meanFieldOpenLoopNonlinearVF_def {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d))) :
    meanFieldOpenLoopNonlinearVF P ν kd ko lam = fun r v ↦
      nonlocalDrift P (lam r : Measure (Phase(d))).fst v +
        meanFieldCtrlTerm ν (kd r) (ko r) (lam r : Measure (Phase(d))).snd
          (condFirstMoment (lam r : Measure (Phase(d))) v) := by rfl

/-- Evaluation of `meanFieldOpenLoopNonlinearVF`. -/
@[simp, grind =]
theorem meanFieldOpenLoopNonlinearVF_apply {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d))) (r : ℝ) (v : Euc(d)) :
    meanFieldOpenLoopNonlinearVF P ν kd ko lam r v =
      nonlocalDrift P (lam r : Measure (Phase(d))).fst v +
        meanFieldCtrlTerm ν (kd r) (ko r) (lam r : Measure (Phase(d))).snd
          (condFirstMoment (lam r : Measure (Phase(d))) v) := by rfl

/-- Marginal linear surrogate velocity field `\eqref{eq:mean-field_Linear}`. -/
noncomputable def meanFieldLinearVF {d : ℕ} (pbar ν : ℝ) (kd ko : ℝ → ℝ)
    (f : ℝ → Measure (Euc(d))) (r : ℝ) (w : Euc(d)) : Euc(d) :=
  pbar • (firstMoment (f r) - w) + meanFieldCtrlTerm ν (kd r) (ko r) (f r) w

/-- Defining equality for `meanFieldLinearVF`. -/
theorem meanFieldLinearVF_def {d : ℕ} (pbar ν : ℝ) (kd ko : ℝ → ℝ) (f : ℝ → Measure (Euc(d))) :
    meanFieldLinearVF pbar ν kd ko f = fun r w ↦
      pbar • (firstMoment (f r) - w) + meanFieldCtrlTerm ν (kd r) (ko r) (f r) w := by rfl

/-- Evaluation of `meanFieldLinearVF`. -/
@[simp, grind =]
theorem meanFieldLinearVF_apply {d : ℕ} (pbar ν : ℝ) (kd ko : ℝ → ℝ) (f : ℝ → Measure (Euc(d)))
    (r : ℝ) (w : Euc(d)) :
    meanFieldLinearVF pbar ν kd ko f r w =
      pbar • (firstMoment (f r) - w) + meanFieldCtrlTerm ν (kd r) (ko r) (f r) w := by rfl

/-- Joint velocity field for inexact open-loop mean-field control `\eqref{eq:jointmean-field_0}`. -/
noncomputable def meanFieldInexactJointVF {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d)))
    (lam₀ : ProbabilityMeasure (Phase(d))) (r : ℝ) (p : Phase(d)) : Phase(d) :=
  (nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1 +
      meanFieldCtrlTerm ν (kd r) (ko r) (lam₀ : Measure (Phase(d))).snd p.2, 0)

/-- Defining equality for `meanFieldInexactJointVF`. -/
theorem meanFieldInexactJointVF_def {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d)))
    (lam₀ : ProbabilityMeasure (Phase(d))) :
    meanFieldInexactJointVF P ν kd ko lam lam₀ = fun r p ↦
      (nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1 +
          meanFieldCtrlTerm ν (kd r) (ko r) (lam₀ : Measure (Phase(d))).snd p.2, 0) := by rfl

/-- Evaluation of `meanFieldInexactJointVF`. -/
@[simp, grind =]
theorem meanFieldInexactJointVF_apply {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d)))
    (lam₀ : ProbabilityMeasure (Phase(d))) (r : ℝ) (p : Phase(d)) :
    meanFieldInexactJointVF P ν kd ko lam lam₀ r p =
      (nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1 +
          meanFieldCtrlTerm ν (kd r) (ko r) (lam₀ : Measure (Phase(d))).snd p.2, 0) := by rfl

/-- Marginal nonlinear velocity field for inexact open-loop control
`\eqref{eq:mean-field_nonlinear_0}`. -/
noncomputable def meanFieldInexactNonlinearVF {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d)))
    (lam₀ : ProbabilityMeasure (Phase(d))) (r : ℝ) (v : Euc(d)) : Euc(d) :=
  nonlocalDrift P (lam r : Measure (Phase(d))).fst v +
    meanFieldCtrlTerm ν (kd r) (ko r) (lam₀ : Measure (Phase(d))).snd
      (condFirstMoment (lam r : Measure (Phase(d))) v)

/-- Defining equality for `meanFieldInexactNonlinearVF`. -/
theorem meanFieldInexactNonlinearVF_def {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d)))
    (lam₀ : ProbabilityMeasure (Phase(d))) :
    meanFieldInexactNonlinearVF P ν kd ko lam lam₀ = fun r v ↦
      nonlocalDrift P (lam r : Measure (Phase(d))).fst v +
        meanFieldCtrlTerm ν (kd r) (ko r) (lam₀ : Measure (Phase(d))).snd
          (condFirstMoment (lam r : Measure (Phase(d))) v) := by rfl

/-- Evaluation of `meanFieldInexactNonlinearVF`. -/
@[simp, grind =]
theorem meanFieldInexactNonlinearVF_apply {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (lam : ℝ → ProbabilityMeasure (Phase(d)))
    (lam₀ : ProbabilityMeasure (Phase(d))) (r : ℝ) (v : Euc(d)) :
    meanFieldInexactNonlinearVF P ν kd ko lam lam₀ r v =
      nonlocalDrift P (lam r : Measure (Phase(d))).fst v +
        meanFieldCtrlTerm ν (kd r) (ko r) (lam₀ : Measure (Phase(d))).snd
          (condFirstMoment (lam r : Measure (Phase(d))) v) := by rfl

/-- Closed-loop mean-field velocity field `\eqref{eq:MF_FBA}`. -/
noncomputable def meanFieldClosedLoopVF {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (g : ℝ → ProbabilityMeasure (Euc(d))) (r : ℝ) (v : Euc(d)) : Euc(d) :=
  nonlocalDrift P (g r : Measure (Euc(d))) v +
    meanFieldCtrlTerm ν (kd r) (ko r) (g r : Measure (Euc(d))) v

/-- Defining equality for `meanFieldClosedLoopVF`. -/
theorem meanFieldClosedLoopVF_def {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (g : ℝ → ProbabilityMeasure (Euc(d))) :
    meanFieldClosedLoopVF P ν kd ko g = fun r v ↦
      nonlocalDrift P (g r : Measure (Euc(d))) v +
        meanFieldCtrlTerm ν (kd r) (ko r) (g r : Measure (Euc(d))) v := by rfl

/-- Evaluation of `meanFieldClosedLoopVF`. -/
@[simp, grind =]
theorem meanFieldClosedLoopVF_apply {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ)
    (kd ko : ℝ → ℝ) (g : ℝ → ProbabilityMeasure (Euc(d))) (r : ℝ) (v : Euc(d)) :
    meanFieldClosedLoopVF P ν kd ko g r v =
      nonlocalDrift P (g r : Measure (Euc(d))) v +
        meanFieldCtrlTerm ν (kd r) (ko r) (g r : Measure (Euc(d))) v := by rfl

/-- Second-order kinetic Cucker–Smale mean-field velocity field `\eqref{eq:MF_CS}`. -/
noncomputable def kineticMeanFieldVF {d : ℕ} (P : Euc(d) → Euc(d) → ℝ)
    (g : ℝ → ProbabilityMeasure (Phase(d))) (u : ℝ → Phase(d) → Euc(d))
    (r : ℝ) (p : Phase(d)) : Phase(d) :=
  (p.2, kineticNonlocalDrift P (g r : Measure (Phase(d))) p.1 p.2 + u r p)

/-- Defining equality for `kineticMeanFieldVF`. -/
theorem kineticMeanFieldVF_def {d : ℕ} (P : Euc(d) → Euc(d) → ℝ)
    (g : ℝ → ProbabilityMeasure (Phase(d))) (u : ℝ → Phase(d) → Euc(d)) :
    kineticMeanFieldVF P g u = fun r p ↦
      (p.2, kineticNonlocalDrift P (g r : Measure (Phase(d))) p.1 p.2 + u r p) := by rfl

/-- Evaluation of `kineticMeanFieldVF`. -/
@[simp, grind =]
theorem kineticMeanFieldVF_apply {d : ℕ} (P : Euc(d) → Euc(d) → ℝ)
    (g : ℝ → ProbabilityMeasure (Phase(d))) (u : ℝ → Phase(d) → Euc(d))
    (r : ℝ) (p : Phase(d)) :
    kineticMeanFieldVF P g u r p =
      (p.2, kineticNonlocalDrift P (g r : Measure (Phase(d))) p.1 p.2 + u r p) := by rfl

end MeanFieldVectorFields

section MeanFieldSolutionPredicates

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Compactly supported continuity-equation solution predicate for `\eqref{eq:jointmean-field}` on
`[t₀, T]`. -/
def IsMeanFieldOpenLoopSol {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (pbar ν : ℝ) (kd ko : ℝ → ℝ)
    (t₀ T : ℝ) (lam₀ : ProbabilityMeasure (Phase(d)))
    (lam : ℝ → ProbabilityMeasure (Phase(d))) : Prop :=
  ContinuousOn lam (Set.Icc t₀ T) ∧
    (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (lam t : Measure (Phase(d))) R) ∧
    lam t₀ = lam₀ ∧
    TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
      (meanFieldOpenLoopJointVF P pbar ν kd ko lam) t₀ T

/-- Defining equality for `IsMeanFieldOpenLoopSol`. -/
theorem isMeanFieldOpenLoopSol_def {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (pbar ν : ℝ) (kd ko : ℝ → ℝ)
    (t₀ T : ℝ) (lam₀ : ProbabilityMeasure (Phase(d)))
    (lam : ℝ → ProbabilityMeasure (Phase(d))) :
    IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam =
      (ContinuousOn lam (Set.Icc t₀ T) ∧
        (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (lam t : Measure (Phase(d))) R) ∧
        lam t₀ = lam₀ ∧
        TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
          (meanFieldOpenLoopJointVF P pbar ν kd ko lam) t₀ T) := by rfl

/-- Characterization of `IsMeanFieldOpenLoopSol`. -/
@[simp, grind =]
theorem isMeanFieldOpenLoopSol_iff {d : ℕ} {P : Euc(d) → Euc(d) → ℝ} {pbar ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))}
    {lam : ℝ → ProbabilityMeasure (Phase(d))} :
    IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam ↔
      ContinuousOn lam (Set.Icc t₀ T) ∧
        (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (lam t : Measure (Phase(d))) R) ∧
        lam t₀ = lam₀ ∧
        TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
          (meanFieldOpenLoopJointVF P pbar ν kd ko lam) t₀ T := by rfl

/-- Compactly supported continuity-equation solution predicate for `\eqref{eq:jointmean-field_0}` on
`[t₀, T]`. -/
def IsMeanFieldInexactSol {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ) (kd ko : ℝ → ℝ) (t₀ T : ℝ)
    (lam₀ : ProbabilityMeasure (Phase(d))) (lam : ℝ → ProbabilityMeasure (Phase(d))) : Prop :=
  ContinuousOn lam (Set.Icc t₀ T) ∧
    (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (lam t : Measure (Phase(d))) R) ∧
    lam t₀ = lam₀ ∧
    TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
      (meanFieldInexactJointVF P ν kd ko lam lam₀) t₀ T

/-- Defining equality for `IsMeanFieldInexactSol`. -/
theorem isMeanFieldInexactSol_def {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ) (kd ko : ℝ → ℝ)
    (t₀ T : ℝ) (lam₀ : ProbabilityMeasure (Phase(d)))
    (lam : ℝ → ProbabilityMeasure (Phase(d))) :
    IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam =
      (ContinuousOn lam (Set.Icc t₀ T) ∧
        (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (lam t : Measure (Phase(d))) R) ∧
        lam t₀ = lam₀ ∧
        TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
          (meanFieldInexactJointVF P ν kd ko lam lam₀) t₀ T) := by rfl

/-- Characterization of `IsMeanFieldInexactSol`. -/
@[simp, grind =]
theorem isMeanFieldInexactSol_iff {d : ℕ} {P : Euc(d) → Euc(d) → ℝ} {ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))}
    {lam : ℝ → ProbabilityMeasure (Phase(d))} :
    IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam ↔
      ContinuousOn lam (Set.Icc t₀ T) ∧
        (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (lam t : Measure (Phase(d))) R) ∧
        lam t₀ = lam₀ ∧
        TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
          (meanFieldInexactJointVF P ν kd ko lam lam₀) t₀ T := by rfl

/-- Compactly supported continuity-equation solution predicate for `\eqref{eq:MF_FBA}` on
`[t₀, T]`. -/
def IsMeanFieldClosedLoopSol {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ) (kd ko : ℝ → ℝ) (t₀ T : ℝ)
    (g₀ : ProbabilityMeasure (Euc(d))) (g : ℝ → ProbabilityMeasure (Euc(d))) : Prop :=
  ContinuousOn g (Set.Icc t₀ T) ∧
    (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (g t : Measure (Euc(d))) R) ∧
    g t₀ = g₀ ∧
    TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Euc(d))))
      (meanFieldClosedLoopVF P ν kd ko g) t₀ T

/-- Defining equality for `IsMeanFieldClosedLoopSol`. -/
theorem isMeanFieldClosedLoopSol_def {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (ν : ℝ) (kd ko : ℝ → ℝ)
    (t₀ T : ℝ) (g₀ : ProbabilityMeasure (Euc(d))) (g : ℝ → ProbabilityMeasure (Euc(d))) :
    IsMeanFieldClosedLoopSol P ν kd ko t₀ T g₀ g =
      (ContinuousOn g (Set.Icc t₀ T) ∧
        (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (g t : Measure (Euc(d))) R) ∧
        g t₀ = g₀ ∧
        TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Euc(d))))
          (meanFieldClosedLoopVF P ν kd ko g) t₀ T) := by rfl

/-- Characterization of `IsMeanFieldClosedLoopSol`. -/
@[simp, grind =]
theorem isMeanFieldClosedLoopSol_iff {d : ℕ} {P : Euc(d) → Euc(d) → ℝ} {ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ} {g₀ : ProbabilityMeasure (Euc(d))}
    {g : ℝ → ProbabilityMeasure (Euc(d))} :
    IsMeanFieldClosedLoopSol P ν kd ko t₀ T g₀ g ↔
      ContinuousOn g (Set.Icc t₀ T) ∧
        (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (g t : Measure (Euc(d))) R) ∧
        g t₀ = g₀ ∧
        TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Euc(d))))
          (meanFieldClosedLoopVF P ν kd ko g) t₀ T := by rfl

/-- Compactly supported continuity-equation solution predicate for second-order kinetic
Cucker–Smale mean-field dynamics `\eqref{eq:MF_CS}` on `[t₀, T]`. -/
def IsKineticMeanFieldSol {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (u : ℝ → Phase(d) → Euc(d))
    (t₀ T : ℝ) (g₀ : ProbabilityMeasure (Phase(d)))
    (g : ℝ → ProbabilityMeasure (Phase(d))) : Prop :=
  ContinuousOn g (Set.Icc t₀ T) ∧
    (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (g t : Measure (Phase(d))) R) ∧
    g t₀ = g₀ ∧
    TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Phase(d))))
      (kineticMeanFieldVF P g u) t₀ T

/-- Defining equality for `IsKineticMeanFieldSol`. -/
theorem isKineticMeanFieldSol_def {d : ℕ} (P : Euc(d) → Euc(d) → ℝ)
    (u : ℝ → Phase(d) → Euc(d)) (t₀ T : ℝ) (g₀ : ProbabilityMeasure (Phase(d)))
    (g : ℝ → ProbabilityMeasure (Phase(d))) :
    IsKineticMeanFieldSol P u t₀ T g₀ g =
      (ContinuousOn g (Set.Icc t₀ T) ∧
        (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (g t : Measure (Phase(d))) R) ∧
        g t₀ = g₀ ∧
        TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Phase(d))))
          (kineticMeanFieldVF P g u) t₀ T) := by rfl

/-- Characterization of `IsKineticMeanFieldSol`. -/
@[simp, grind =]
theorem isKineticMeanFieldSol_iff {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    {u : ℝ → Phase(d) → Euc(d)} {t₀ T : ℝ} {g₀ : ProbabilityMeasure (Phase(d))}
    {g : ℝ → ProbabilityMeasure (Phase(d))} :
    IsKineticMeanFieldSol P u t₀ T g₀ g ↔
      ContinuousOn g (Set.Icc t₀ T) ∧
        (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (g t : Measure (Phase(d))) R) ∧
        g t₀ = g₀ ∧
        TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Phase(d))))
          (kineticMeanFieldVF P g u) t₀ T := by rfl

private lemma integrable_fderiv_comp_of_isSupportedInBall {d : ℕ} {ψ : Euc(d) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {μ : Measure (Euc(d))} {R : ℝ}
    (hμ : IsSupportedInBall μ R) {F : Euc(d) → Euc(d)} (hF : Integrable F μ) :
    Integrable (fun v ↦ fderiv ℝ ψ v (F v)) μ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc(d)) R).exists_bound_of_continuousOn
    (hψ.continuous_fderiv one_ne_zero).continuousOn
  have hcont : Continuous (fun p : Euc(d) × Euc(d) ↦ fderiv ℝ ψ p.1 p.2) :=
    ((hψ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  have hae : AEStronglyMeasurable (fun v ↦ fderiv ℝ ψ v (F v)) μ :=
    hcont.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hF.aestronglyMeasurable)
  refine (hF.norm.const_mul (max M 0)).mono' hae ?_
  filter_upwards [hμ.ae_mem_closedBall] with v hv
  rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hM v hv).trans (le_max_left M 0)) (norm_nonneg _))

private lemma fst_weak_eq_of_joint {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T R : ℝ} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (hcont : ContinuousOn lam (Set.Icc t₀ T))
    (hsupp : ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (lam t : Measure (Phase(d))) R)
    {V₁ V₂ : ℝ → Phase(d) → Euc(d)}
    (hce : TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
      (fun r p ↦ (V₁ r p, V₂ r p)) t₀ T)
    (f₀ : ℝ → Measure (Euc(d)))
    (hV₁ : ∀ r p, V₁ r p = nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1 +
      meanFieldCtrlTerm ν (kd r) (ko r) (f₀ r) p.2)
    {ψ : Euc(d) → ℝ} (hψ : ContDiff ℝ 1 ψ) {s t : ℝ}
    (hs : s ∈ Set.Icc t₀ T) (ht : t ∈ Set.Icc t₀ T) :
    ∫ v, ψ v ∂(lam t : Measure (Phase(d))).fst -
        ∫ v, ψ v ∂(lam s : Measure (Phase(d))).fst =
      ∫ r in s..t, ∫ v, fderiv ℝ ψ v (nonlocalDrift P (lam r : Measure (Phase(d))).fst v +
          meanFieldCtrlTerm ν (kd r) (ko r) (f₀ r)
            (condFirstMoment (lam r : Measure (Phase(d))) v))
        ∂(lam r : Measure (Phase(d))).fst := by
  let φ : Phase(d) → ℝ := fun p ↦ ψ p.1
  have hφ : ContDiff ℝ 1 φ := hψ.comp contDiff_fst
  have hsub := integral_sub_integral_eq_intervalIntegral_fderiv hce hcont hsupp hφ hs ht
  have hmap : ∀ r, ∫ p, φ p ∂(lam r : Measure (Phase(d))) =
      ∫ v, ψ v ∂(lam r : Measure (Phase(d))).fst := fun r ↦
    (integral_map measurable_fst.aemeasurable hψ.continuous.aestronglyMeasurable).symm
  rw [hmap t, hmap s] at hsub; rw [hsub]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  have hrIcc : r ∈ Set.Icc t₀ T := (uIcc_subset_Icc hs ht) hr
  have hlamR := hsupp r hrIcc
  have hfd : ∀ p : Phase(d), fderiv ℝ φ p (V₁ r p, V₂ r p) = fderiv ℝ ψ p.1 (V₁ r p) := fun p ↦ by
    have hcomp : HasFDerivAt φ
        ((fderiv ℝ ψ p.1).comp (ContinuousLinearMap.fst ℝ (Euc(d)) (Euc(d)))) p :=
      ((hψ.differentiable one_ne_zero p.1).hasFDerivAt).comp p
        (ContinuousLinearMap.fst ℝ (Euc(d)) (Euc(d))).hasFDerivAt
    rw [hcomp.fderiv]; rfl
  simp_rw [hfd, hV₁]
  let c : Euc(d) := (ko r / ν) • firstMoment (f₀ r)
  let base : Euc(d) → ℝ :=
    fun v ↦ fderiv ℝ ψ v (nonlocalDrift P (lam r : Measure (Phase(d))).fst v - c)
  have hsnd_int : Integrable (fun p : Phase(d) ↦ p.2) (lam r : Measure (Phase(d))) :=
    hlamR.integrable_of_continuous continuous_snd
  have h_prod : Integrable (fun p : Phase(d) ↦ fderiv ℝ ψ p.1 p.2) (lam r : Measure (Phase(d))) :=
    hlamR.integrable_of_continuous
      (((hψ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd)
  have h_dis : ∫ p : Phase(d), fderiv ℝ ψ p.1 p.2 ∂(lam r : Measure (Phase(d))) =
      ∫ v, fderiv ℝ ψ v (condFirstMoment (lam r : Measure (Phase(d))) v)
        ∂(lam r : Measure (Phase(d))).fst := by
    rw [← (lam r : Measure (Phase(d))).integral_condKernel h_prod]
    refine integral_congr_ae (hsnd_int.condKernel_ae.mono fun v hv ↦ ?_)
    dsimp only; rw [condFirstMoment_apply]; exact (fderiv ℝ ψ v).integral_comp_comm hv
  have h_base_int : Integrable base (lam r : Measure (Phase(d))).fst :=
    integrable_fderiv_comp_of_isSupportedInBall hψ hlamR.fst
      ((integrable_nonlocalDrift hPm hPb hlamR.fst).sub (integrable_const c))
  have h_base_prod : Integrable (fun p : Phase(d) ↦ base p.1) (lam r : Measure (Phase(d))) :=
    (integrable_map_measure h_base_int.aestronglyMeasurable
      measurable_fst.aemeasurable).mp h_base_int
  have h_cond_int :
      Integrable (fun v ↦ fderiv ℝ ψ v (condFirstMoment (lam r : Measure (Phase(d))) v))
        (lam r : Measure (Phase(d))).fst :=
    h_prod.integral_condKernel.congr (hsnd_int.condKernel_ae.mono fun v hv ↦ by
      dsimp only; rw [condFirstMoment_apply]; exact (fderiv ℝ ψ v).integral_comp_comm hv)
  have h_split_p : ∀ p : Phase(d),
      fderiv ℝ ψ p.1 (nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1 +
          meanFieldCtrlTerm ν (kd r) (ko r) (f₀ r) p.2) =
        base p.1 + (-(kd r / ν)) * fderiv ℝ ψ p.1 p.2 := fun p ↦ by
    dsimp only [base, c]
    simp only [meanFieldCtrlTerm_apply, neg_add, map_add, map_neg, map_smul, smul_eq_mul,
      sub_eq_add_neg]
    ring
  have h_split_v : ∀ v : Euc(d),
      fderiv ℝ ψ v (nonlocalDrift P (lam r : Measure (Phase(d))).fst v +
          meanFieldCtrlTerm ν (kd r) (ko r) (f₀ r)
            (condFirstMoment (lam r : Measure (Phase(d))) v)) =
        base v + (-(kd r / ν)) * fderiv ℝ ψ v (condFirstMoment (lam r : Measure (Phase(d))) v) :=
    fun v ↦ by
      dsimp only [base, c]
      simp only [meanFieldCtrlTerm_apply, neg_add, map_add, map_neg, map_smul, smul_eq_mul,
        sub_eq_add_neg]
      ring
  simp_rw [h_split_p, h_split_v]
  rw [integral_add h_base_prod (h_prod.const_mul _),
    integral_add h_base_int (h_cond_int.const_mul _), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, h_dis]
  have h_base_eq : ∫ p : Phase(d), base p.1 ∂(lam r : Measure (Phase(d))) =
      ∫ v, base v ∂(lam r : Measure (Phase(d))).fst :=
    (integral_map measurable_fst.aemeasurable h_base_int.aestronglyMeasurable).symm
  rw [h_base_eq]

/-- Marginal nonlinear weak identity `\eqref{eq:mean-field_nonlinear}` via conditional
disintegration, derived without requiring joint `(t, v)` measurability of `condFirstMoment`. -/
theorem IsMeanFieldOpenLoopSol.fst_weak_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {pbar ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))}
    {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    {ψ : Euc(d) → ℝ} (hψ : ContDiff ℝ 1 ψ) {s t : ℝ}
    (hs : s ∈ Set.Icc t₀ T) (ht : t ∈ Set.Icc t₀ T) :
    ∫ v, ψ v ∂(lam t : Measure (Phase(d))).fst -
        ∫ v, ψ v ∂(lam s : Measure (Phase(d))).fst =
      ∫ r in s..t, ∫ v, fderiv ℝ ψ v (meanFieldOpenLoopNonlinearVF P ν kd ko lam r v)
        ∂(lam r : Measure (Phase(d))).fst := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isMeanFieldOpenLoopSol_iff.mp h
  simpa only [meanFieldOpenLoopNonlinearVF_apply] using
    fst_weak_eq_of_joint hPm hPb hcont hsupp hce (fun r ↦ (lam r : Measure (Phase(d))).snd)
      (fun _ _ ↦ rfl) hψ hs ht

/-- Marginal nonlinear weak identity `\eqref{eq:mean-field_nonlinear_0}` for inexact open-loop
solutions. -/
theorem IsMeanFieldInexactSol.fst_weak_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))}
    {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    {ψ : Euc(d) → ℝ} (hψ : ContDiff ℝ 1 ψ) {s t : ℝ}
    (hs : s ∈ Set.Icc t₀ T) (ht : t ∈ Set.Icc t₀ T) :
    ∫ v, ψ v ∂(lam t : Measure (Phase(d))).fst -
        ∫ v, ψ v ∂(lam s : Measure (Phase(d))).fst =
      ∫ r in s..t, ∫ v, fderiv ℝ ψ v (meanFieldInexactNonlinearVF P ν kd ko lam lam₀ r v)
        ∂(lam r : Measure (Phase(d))).fst := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isMeanFieldInexactSol_iff.mp h
  simpa only [meanFieldInexactNonlinearVF_apply] using
    fst_weak_eq_of_joint hPm hPb hcont hsupp hce (fun _ ↦ (lam₀ : Measure (Phase(d))).snd)
      (fun _ _ ↦ rfl) hψ hs ht

/-- Second-marginal reduction `\eqref{eq:mean-field_Linear}`: along any `IsMeanFieldOpenLoopSol`,
the second marginal solves `TauCeti.IsContinuityEquation` for `meanFieldLinearVF`. -/
theorem IsMeanFieldOpenLoopSol.snd_isContinuityEquation {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    {pbar ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))}
    {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam) :
    TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))).snd)
      (meanFieldLinearVF pbar ν kd ko (fun t ↦ (lam t : Measure (Phase(d))).snd)) t₀ T := by
  obtain ⟨_, _, _, hce⟩ := isMeanFieldOpenLoopSol_iff.mp h
  have hmeas_snd : Measurable (fun t ↦ (lam t : Measure (Phase(d))).snd) :=
    (Measure.measurable_map Prod.snd measurable_snd).comp hce.measurable
  have hvel_eq : uncurry (meanFieldLinearVF pbar ν kd ko
        (fun t ↦ (lam t : Measure (Phase(d))).snd)) =
      fun q : ℝ × Euc(d) ↦
        (uncurry (meanFieldOpenLoopJointVF P pbar ν kd ko lam) (q.1, ((0 : Euc(d)), q.2))).2 := by
    funext q
    simp only [uncurry, meanFieldLinearVF_apply, meanFieldOpenLoopJointVF_apply]
  have hvel_meas : Measurable (uncurry (meanFieldLinearVF pbar ν kd ko
      (fun t ↦ (lam t : Measure (Phase(d))).snd))) := by
    rw [hvel_eq]
    exact measurable_snd.comp (hce.measurable_velocity.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  refine ⟨hmeas_snd, hvel_meas, ?_, ?_, ?_⟩
  · simpa only [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ] using
      hce.lintegral_measure_univ_lt_top
  · refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall
      fun t _ ↦ ?_)) hce.lintegral_lintegral_enorm_lt_top
    have hf_meas : Measurable (fun x : Euc(d) ↦ ‖meanFieldLinearVF pbar ν kd ko
        (fun r ↦ (lam r : Measure (Phase(d))).snd) t x‖ₑ) :=
      (hvel_meas.comp ((measurable_const (a := t)).prodMk measurable_id)).eNorm
    rw [Measure.snd, lintegral_map hf_meas measurable_snd]
    exact lintegral_mono fun p ↦ eNorm_le_iff_norm_le.mpr
      (norm_snd_le (meanFieldOpenLoopJointVF P pbar ν kd ko lam t p))
  · intro φ hφ hφc hφs
    let Lπ : (ℝ × Phase(d)) →L[ℝ] (ℝ × Euc(d)) :=
      ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.snd ℝ (Euc(d)) (Euc(d)))
    let ψ : ℝ × Phase(d) → ℝ := fun q ↦ φ (Lπ q)
    have hψ : ContDiff ℝ 1 ψ := (hφ.of_le (by simp)).comp Lπ.contDiff
    obtain ⟨C, hC⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hφc.fderiv ℝ)
    have hDψ : ∀ q : ℝ × Phase(d), ‖fderiv ℝ ψ q‖ ≤ C * ‖Lπ‖ := fun q ↦ by
      have hcomp : HasFDerivAt ψ ((fderiv ℝ φ (Lπ q)).comp Lπ) q :=
        ((hφ.differentiable (by simp) (Lπ q)).hasFDerivAt).comp q Lπ.hasFDerivAt
      rw [hcomp.fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hC (Lπ q)) (norm_nonneg _))
    have hψs : tsupport ψ ⊆ Set.Ioo t₀ T ×ˢ Set.univ := by
      intro q hq
      by_contra hnot
      have hq1 : q.1 ∉ Set.Ioo t₀ T := fun ht ↦ hnot ⟨ht, trivial⟩
      have hLnot : Lπ q ∉ tsupport φ := fun hmem ↦ hq1 (hφs hmem).1
      have hev : φ =ᶠ[𝓝 (Lπ q)] 0 := notMem_tsupport_iff_eventuallyEq.mp hLnot
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        (Lπ.continuous.continuousAt.tendsto.eventually hev)) hq
    have hzero := hce.integral_integral_fderiv_eq_zero_of_norm_fderiv_le hψ hDψ hψs
    rw [← hzero]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hv_meas : Measurable (fun w : Euc(d) ↦
        uncurry (meanFieldLinearVF pbar ν kd ko
          (fun r ↦ (lam r : Measure (Phase(d))).snd)) (t, w)) :=
      hvel_meas.comp (measurable_const.prodMk measurable_id)
    let F : Euc(d) × Euc(d) → ℝ := fun q ↦ fderiv ℝ φ (t, q.1) (1, q.2)
    have hF_cont : Continuous F :=
      ((hφ.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_fst)).clm_apply
        (continuous_const.prodMk continuous_snd)
    have hint : AEStronglyMeasurable (fun w : Euc(d) ↦
        F (w, meanFieldLinearVF pbar ν kd ko (fun r ↦ (lam r : Measure (Phase(d))).snd) t w))
        ((lam t : Measure (Phase(d))).snd) :=
      hF_cont.comp_aestronglyMeasurable
        (aestronglyMeasurable_id.prodMk hv_meas.aestronglyMeasurable)
    have hmap_eq : ∫ w : Euc(d),
          fderiv ℝ φ (t, w) (1, meanFieldLinearVF pbar ν kd ko
            (fun r ↦ (lam r : Measure (Phase(d))).snd) t w)
          ∂(lam t : Measure (Phase(d))).snd =
        ∫ p : Phase(d),
          fderiv ℝ φ (t, p.2) (1, meanFieldLinearVF pbar ν kd ko
            (fun r ↦ (lam r : Measure (Phase(d))).snd) t p.2)
          ∂(lam t : Measure (Phase(d))) := by
      rw [Measure.snd]
      exact integral_map measurable_snd.aemeasurable hint
    rw [hmap_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    have hcomp : HasFDerivAt ψ ((fderiv ℝ φ (Lπ (t, p))).comp Lπ) (t, p) :=
      ((hφ.differentiable (by simp) (Lπ (t, p))).hasFDerivAt).comp (t, p) Lπ.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hL1 : Lπ (1, meanFieldOpenLoopJointVF P pbar ν kd ko lam t p) =
        (1, meanFieldLinearVF pbar ν kd ko (fun r ↦ (lam r : Measure (Phase(d))).snd) t p.2) := by
      change (1, (meanFieldOpenLoopJointVF P pbar ν kd ko lam t p).2) = _
      simp only [meanFieldOpenLoopJointVF_apply, meanFieldLinearVF_apply]
    have hL2 : Lπ (t, p) = (t, p.2) := rfl
    rw [hL1, hL2]

/-- For any `IsMeanFieldInexactSol`, the reference second marginal remains invariant on
`[t₀, T]`. -/
theorem IsMeanFieldInexactSol.snd_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ} {ν : ℝ} {kd ko : ℝ → ℝ}
    {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))}
    {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldInexactSol P ν kd ko t₀ T lam₀ lam)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    (lam t : Measure (Phase(d))).snd = (lam₀ : Measure (Phase(d))).snd := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, hce⟩ := isMeanFieldInexactSol_iff.mp h
  have ht₀ : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hobs_eq : ∀ ψ : Euc(d) → ℝ, ContDiff ℝ 1 ψ →
      ∫ w, ψ w ∂(lam t : Measure (Phase(d))).snd =
        ∫ w, ψ w ∂(lam₀ : Measure (Phase(d))).snd := by
    intro ψ hψ
    let φ : Phase(d) → ℝ := fun p ↦ ψ p.2
    have hφ : ContDiff ℝ 1 φ := hψ.comp contDiff_snd
    have hsub := integral_sub_integral_eq_intervalIntegral_fderiv hce hcont hsupp hφ ht₀ ht
    have hzero : ∫ r in t₀..t, ∫ p, fderiv ℝ φ p
        (meanFieldInexactJointVF P ν kd ko lam lam₀ r p)
        ∂(lam r : Measure (Phase(d))) = 0 := by
      have hr0 : ∀ r (p : Phase(d)), fderiv ℝ φ p
          (meanFieldInexactJointVF P ν kd ko lam lam₀ r p) = 0 := fun r p ↦ by
        have hcomp : HasFDerivAt φ
            ((fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ (Euc(d)) (Euc(d)))) p :=
          ((hψ.differentiable one_ne_zero p.2).hasFDerivAt).comp p
            (ContinuousLinearMap.snd ℝ (Euc(d)) (Euc(d))).hasFDerivAt
        simp [hcomp.fderiv]
      simp_rw [hr0, integral_zero, intervalIntegral.integral_zero]
    have hmap : ∀ r, ∫ p, φ p ∂(lam r : Measure (Phase(d))) =
        ∫ w, ψ w ∂(lam r : Measure (Phase(d))).snd := fun r ↦
      (integral_map measurable_snd.aemeasurable hψ.continuous.aestronglyMeasurable).symm
    rw [hzero, sub_eq_zero, hmap t, hmap t₀, hinit] at hsub
    exact hsub
  have hchar : ∀ ξ : Euc(d),
      ∫ w, (Real.fourierChar (inner ℝ w ξ) : ℂ) ∂(lam t : Measure (Phase(d))).snd =
        ∫ w, (Real.fourierChar (inner ℝ w ξ) : ℂ) ∂(lam₀ : Measure (Phase(d))).snd := by
    intro ξ
    have hlin : ContDiff ℝ 1 (fun w : Euc(d) ↦ 2 * π * inner ℝ w ξ) :=
      contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
    have hcos := hobs_eq (fun w ↦ Real.cos (2 * π * inner ℝ w ξ)) hlin.cos
    have hsin := hobs_eq (fun w ↦ Real.sin (2 * π * inner ℝ w ξ)) hlin.sin
    have hsplit : ∀ μ : Measure (Euc(d)), [IsFiniteMeasure μ] →
        ∫ w, (Real.fourierChar (inner ℝ w ξ) : ℂ) ∂μ =
          ((∫ w, Real.cos (2 * π * inner ℝ w ξ) ∂μ : ℝ) : ℂ) +
            Complex.I * ((∫ w, Real.sin (2 * π * inner ℝ w ξ) ∂μ : ℝ) : ℂ) := by
      intro μ _
      have hint_c : Integrable (fun w ↦ Real.cos (2 * π * inner ℝ w ξ)) μ :=
        Integrable.of_bound
          (Real.continuous_cos.comp hlin.continuous).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      have hint_s : Integrable (fun w ↦ Real.sin (2 * π * inner ℝ w ξ)) μ :=
        Integrable.of_bound
          (Real.continuous_sin.comp hlin.continuous).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
      have hint_cC : Integrable (fun w ↦ (Real.cos (2 * π * inner ℝ w ξ) : ℂ)) μ :=
        Complex.ofRealCLM.integrable_comp hint_c
      have hint_sC : Integrable (fun w ↦ (Real.sin (2 * π * inner ℝ w ξ) : ℂ)) μ :=
        Complex.ofRealCLM.integrable_comp hint_s
      have hre : (∫ w, (Real.cos (2 * π * inner ℝ w ξ) : ℂ) ∂μ) =
          ((∫ w, Real.cos (2 * π * inner ℝ w ξ) ∂μ : ℝ) : ℂ) := _root_.integral_ofReal
      have him : (∫ w, Complex.I * (Real.sin (2 * π * inner ℝ w ξ) : ℂ) ∂μ) =
          Complex.I * ((∫ w, Real.sin (2 * π * inner ℝ w ξ) ∂μ : ℝ) : ℂ) := by
        have him_base : (∫ w, (Real.sin (2 * π * inner ℝ w ξ) : ℂ) ∂μ) =
            ((∫ w, Real.sin (2 * π * inner ℝ w ξ) ∂μ : ℝ) : ℂ) := _root_.integral_ofReal
        rw [MeasureTheory.integral_const_mul, him_base]
      have heq_fn : (fun w ↦ (Real.fourierChar (inner ℝ w ξ) : ℂ)) =
          fun w ↦ (Real.cos (2 * π * inner ℝ w ξ) : ℂ) +
            Complex.I * (Real.sin (2 * π * inner ℝ w ξ) : ℂ) := by
        ext w
        rw [Real.fourierChar_apply, Complex.exp_mul_I]
        simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul,
          Complex.ofReal_ofNat, mul_comm Complex.I]
      rw [heq_fn, integral_add hint_cC (hint_sC.const_mul Complex.I), hre, him]
    rw [hsplit _, hsplit _, hcos, hsin]
  let L : Euc(d) →ₗ[ℝ] Euc(d) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (inner ℝ)
    (fun _ _ _ ↦ inner_add_left _ _ _) (fun _ _ _ ↦ inner_smul_left _ _ _)
    (fun _ _ _ ↦ inner_add_right _ _ _) (fun _ _ _ ↦ inner_smul_right _ _ _)
  have hL_cont : Continuous (fun p : Euc(d) × Euc(d) ↦ (L p.1) p.2) :=
    continuous_fst.inner continuous_snd
  exact ext_of_integral_char_eq (L := L) Real.continuous_fourierChar Real.fourierChar_ne_one
    (fun v hv hLv ↦ hv <| (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
      simpa [L] using congrArg (fun f ↦ f v) hLv)
    hL_cont fun ξ ↦ by
      simp_rw [BoundedContinuousFunction.char_apply, L, LinearMap.mk₂_apply]
      exact hchar ξ

end MeanFieldSolutionPredicates

section EmpiricalSolutions

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private lemma continuous_clamp_Icc (t₀ T : ℝ) :
    Continuous (fun t : ℝ ↦ max t₀ (min t T)) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma clamp_Icc_mem {t₀ T : ℝ} (ht : t₀ ≤ T) (t : ℝ) :
    max t₀ (min t T) ∈ Set.Icc t₀ T :=
  ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩

private lemma clamp_Icc_eq_of_mem {t₀ T t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    max t₀ (min t T) = t := by
  rw [min_eq_left ht.2, max_eq_right ht.1]

private lemma hasDerivAt_comp_clamp_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ T t : ℝ} (ht : t ∈ Set.Ioo t₀ T) {f : ℝ → E} {f' : E}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ f (max t₀ (min s T))) f' t :=
  hf.congr_of_eventuallyEq <| (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦ by
    dsimp only; rw [clamp_Icc_eq_of_mem (Ioo_subset_Icc_self hs)]

private lemma norm_inv_nat_sum_le {d N : ℕ} [NeZero N] {M : ℝ} (w : Fin N → Euc(d))
    (hw : ∀ i, ‖w i‖ ≤ M) : ‖(N : ℝ)⁻¹ • ∑ i : Fin N, w i‖ ≤ M := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ hw i)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

private lemma norm_nonlocalDrift_empirical_le {d N : ℕ} [NeZero N] {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    (v : Fin N → Euc(d)) (x : Euc(d)) {M R : ℝ} (hR : ‖x‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖nonlocalDrift P (empiricalMeasure v : Measure (Euc(d))) x‖ ≤
      max |a| |b| * (max M 0 + max R 0) := by
  rw [nonlocalDrift_empiricalMeasure hPm]
  refine norm_inv_nat_sum_le (fun i ↦ P x (v i) • (v i - x)) fun i ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hP_le : |P x (v i)| ≤ max |a| |b| := by
    rw [abs_le]
    have h1 := (hPb x (v i)).1; have h2 := (hPb x (v i)).2
    exact ⟨((neg_le_neg (le_max_left |a| |b|)).trans (by simpa using neg_abs_le (-a))).trans h1,
      h2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have hsub : ‖v i - x‖ ≤ max M 0 + max R 0 :=
    (norm_sub_le _ _).trans (add_le_add ((hv i).trans (le_max_left M 0))
      (hR.trans (le_max_left R 0)))
  exact mul_le_mul hP_le hsub (norm_nonneg _) (by positivity)

private lemma norm_meanFieldCtrlTerm_empirical_le {d N : ℕ} [NeZero N] {ν M_kd M_ko R₀ Mw : ℝ}
    {kd ko : ℝ} (hkd : |kd| ≤ M_kd) (hko : |ko| ≤ M_ko) {x : Euc(d)} (hx : ‖x‖ ≤ R₀)
    (w : Fin N → Euc(d)) (hw : ‖(N : ℝ)⁻¹ • ∑ i : Fin N, w i‖ ≤ Mw) :
    ‖meanFieldCtrlTerm ν kd ko (empiricalMeasure w : Measure (Euc(d))) x‖ ≤
      (M_kd / |ν|) * max R₀ 0 + (M_ko / |ν|) * Mw := by
  have hM_kd_nn : 0 ≤ M_kd := (abs_nonneg _).trans hkd
  have hM_ko_nn : 0 ≤ M_ko := (abs_nonneg _).trans hko
  rw [meanFieldCtrlTerm_apply, norm_neg, firstMoment_empiricalMeasure]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_div]
    exact mul_le_mul (div_le_div_of_nonneg_right hkd (abs_nonneg ν))
      (hx.trans (le_max_left R₀ 0)) (norm_nonneg _) (by positivity)
  · rw [norm_smul, Real.norm_eq_abs, abs_div]
    exact mul_le_mul (div_le_div_of_nonneg_right hko (abs_nonneg ν))
      hw (norm_nonneg _) (by positivity)

private lemma exists_trajectory_gain_bounds {d N : ℕ} [NeZero N] {t₀ T : ℝ} (ht : t₀ ≤ T)
    {kd ko : ℝ → ℝ} (hkd : ContinuousOn kd (Set.Icc t₀ T))
    (hko : ContinuousOn ko (Set.Icc t₀ T)) (v : ℝ → Fin N → Euc(d)) (hv : Continuous v) :
    ∃ M_kd M_ko Mv : ℝ, 0 ≤ M_kd ∧ 0 ≤ M_ko ∧ 0 ≤ Mv ∧
      (∀ t ∈ Set.Icc t₀ T, |kd t| ≤ M_kd ∧ |ko t| ≤ M_ko ∧ ∀ i : Fin N, ‖v t i‖ ≤ Mv) := by
  have _hne : (Set.Icc t₀ T).Nonempty := nonempty_Icc.mpr ht
  obtain ⟨m_kd, hm_kd⟩ := isCompact_Icc.exists_bound_of_continuousOn hkd
  obtain ⟨m_ko, hm_ko⟩ := isCompact_Icc.exists_bound_of_continuousOn hko
  choose m_v hm_v using fun i : Fin N ↦ isCompact_Icc.exists_bound_of_continuousOn
    (((continuous_apply i).comp hv).continuousOn)
  refine ⟨max m_kd 0, max m_ko 0, max 0 (Finset.univ.sup' Finset.univ_nonempty m_v),
    le_max_right _ _, le_max_right _ _, le_max_left _ _, fun t ht_cc ↦ ⟨?_, ?_, fun i ↦ ?_⟩⟩
  · exact (hm_kd t ht_cc).trans (le_max_left _ _)
  · exact (hm_ko t ht_cc).trans (le_max_left _ _)
  · exact (hm_v i t ht_cc).trans ((Finset.le_sup' m_v (Finset.mem_univ i)).trans (le_max_right _ _))

private lemma continuousOn_empiricalJointMeasure_curve {d N : ℕ} [NeZero N] {t₀ T : ℝ}
    {v w : ℝ → Fin N → Euc(d)} (hv : Continuous v) (hw : Continuous w) :
    ContinuousOn (fun t ↦ empiricalJointMeasure (v t) (w t)) (Set.Icc t₀ T) := by
  simp_rw [empiricalJointMeasure_def]
  exact continuousOn_empiricalMeasureOfFintype_curve fun i ↦
    (((continuous_apply i).comp hv).prodMk ((continuous_apply i).comp hw)).continuousOn

private lemma exists_isSupportedInBall_empiricalJointMeasure_curve {d N : ℕ} [NeZero N] {t₀ T : ℝ}
    (ht : t₀ ≤ T) {v w : ℝ → Fin N → Euc(d)} (hv : Continuous v) (hw : Continuous w) :
    ∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T,
      IsSupportedInBall (empiricalJointMeasure (v t) (w t) : Measure (Phase(d))) R := by
  obtain ⟨R, _, hsupp⟩ := exists_isSupportedInBall_empiricalMeasureOfFintype_curve
    (γ := fun i t ↦ (v t i, w t i)) ht fun i ↦
      (((continuous_apply i).comp hv).prodMk ((continuous_apply i).comp hw)).continuousOn
  refine ⟨R, fun t ht_cc ↦ ?_⟩
  rw [empiricalJointMeasure_def]
  exact hsupp t ht_cc

private lemma isContinuityEquation_empiricalMeasure {d N : ℕ} [NeZero N] {t₀ T : ℝ}
    (ht : t₀ ≤ T) {v : ℝ → Fin N → Euc(d)} (hv : Continuous v)
    {V : ℝ → Euc(d) → Euc(d)} (hV_meas : Measurable (uncurry V))
    (hV_bound : ∀ R₀ : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Ioo t₀ T,
      ∀ x ∈ Metric.closedBall (0 : Euc(d)) R₀, ‖V t x‖ ≤ C)
    (hderiv : ∀ i : Fin N, ∀ t ∈ Set.Ioo t₀ T,
      HasDerivAt (fun r ↦ v r i) (V t (v t i)) t) :
    TauCeti.IsContinuityEquation (fun t ↦ (empiricalMeasure (v t) : Measure (Euc(d))))
      V t₀ T := by
  simp_rw [empiricalMeasure_def]
  exact isContinuityEquation_empiricalMeasureOfFintype (γ := fun i t ↦ v t i) ht
    (fun i ↦ ((continuous_apply i).comp hv).measurable)
    (fun i ↦ ((continuous_apply i).comp hv).continuousOn)
    hV_meas hV_bound hderiv

private lemma isContinuityEquation_empiricalJointMeasure {d N : ℕ} [NeZero N] {t₀ T : ℝ}
    (ht : t₀ ≤ T) {v w : ℝ → Fin N → Euc(d)} (hv : Continuous v) (hw : Continuous w)
    {V : ℝ → Phase(d) → Phase(d)} (hV_meas : Measurable (uncurry V))
    (hV_bound : ∀ R₀ : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Ioo t₀ T,
      ∀ p ∈ Metric.closedBall (0 : Phase(d)) R₀, ‖V t p‖ ≤ C)
    (hderiv : ∀ i : Fin N, ∀ t ∈ Set.Ioo t₀ T,
      HasDerivAt (fun r ↦ (v r i, w r i)) (V t (v t i, w t i)) t) :
    TauCeti.IsContinuityEquation (fun t ↦ (empiricalJointMeasure (v t) (w t) : Measure (Phase(d))))
      V t₀ T := by
  simp_rw [empiricalJointMeasure_def]
  exact isContinuityEquation_empiricalMeasureOfFintype (γ := fun i t ↦ (v t i, w t i)) ht
    (fun i ↦ (((continuous_apply i).comp hv).prodMk ((continuous_apply i).comp hw)).measurable)
    (fun i ↦ (((continuous_apply i).comp hv).prodMk ((continuous_apply i).comp hw)).continuousOn)
    hV_meas hV_bound hderiv

private lemma measurable_empirical_nonlocal_fst {d N : ℕ}
    {P : Euc(d) → Euc(d) → ℝ} (hPm : Measurable (Function.uncurry P))
    {v : ℝ → Fin N → Euc(d)} (hv : Continuous v) :
    Measurable (fun q : ℝ × Phase(d) ↦
      (N : ℝ)⁻¹ • ∑ i : Fin N, P q.2.1 (v q.1 i) • (v q.1 i - q.2.1)) := by
  have hv_m : ∀ i : Fin N, Measurable (fun q : ℝ × Phase(d) ↦ v q.1 i) := fun i ↦
    ((continuous_apply i).comp (hv.comp continuous_fst)).measurable
  exact (measurable_const (a := (N : ℝ)⁻¹)).smul <| Finset.measurable_sum Finset.univ fun i _ ↦
    (hPm.comp ((measurable_fst.comp measurable_snd).prodMk (hv_m i))).smul
      ((hv_m i).sub (measurable_fst.comp measurable_snd))

/-- Joint non-vacuity and empirical realization for `\eqref{eq:jointmean-field}`: for any
Lipschitz bounded kernel `P`, measurable/continuous gains `kd, ko`, and `N ≥ 1`, there exist
global trajectories `(v, w)` whose empirical joint measure solves `IsMeanFieldOpenLoopSol`. -/
theorem exists_isMeanFieldOpenLoopSol_empirical {d N : ℕ} [NeZero N] {L : ℝ≥0}
    {P : Euc(d) → Euc(d) → ℝ} (hLip : LipschitzWith L (fun p : Phase(d) ↦ P p.1 p.2 • (p.2 - p.1)))
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {pbar ν t₀ T : ℝ} (ht : t₀ ≤ T) {kd ko : ℝ → ℝ}
    (hkdm : Measurable kd) (hkom : Measurable ko)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    (v₀ : Fin N → Euc(d)) :
    ∃ (v w : ℝ → Fin N → Euc(d)),
      Continuous v ∧ Continuous w ∧ v t₀ = v₀ ∧ w t₀ = v₀ ∧
      IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T (empiricalJointMeasure v₀ v₀)
        (fun t ↦ empiricalJointMeasure (v t) (w t)) := by
  let kd' : ℝ → ℝ := fun t ↦ kd t + ko t / (N : ℝ)
  have hkd' : ContinuousOn kd' (Set.Icc t₀ T) := hkd.fun_add (hko.div_const _)
  obtain ⟨v_raw, w_raw, hmicro⟩ := exists_isMicroOpenLoopSol (pbar := pbar) (ν := ν)
    hLip hkd' hko v₀
  obtain ⟨hv_c, hw_c, hv0, hw0, hderiv⟩ := isMicroOpenLoopSol_iff.mp hmicro
  let v : ℝ → Fin N → Euc(d) := fun t ↦ v_raw (max t₀ (min t T))
  let w : ℝ → Fin N → Euc(d) := fun t ↦ w_raw (max t₀ (min t T))
  have hv_cont : Continuous v :=
    hv_c.comp_continuous (continuous_clamp_Icc t₀ T) (clamp_Icc_mem ht)
  have hw_cont : Continuous w :=
    hw_c.comp_continuous (continuous_clamp_Icc t₀ T) (clamp_Icc_mem ht)
  have hvt0 : v t₀ = v₀ := by dsimp only [v]; rw [clamp_Icc_eq_of_mem (left_mem_Icc.mpr ht), hv0]
  have hwt0 : w t₀ = v₀ := by dsimp only [w]; rw [clamp_Icc_eq_of_mem (left_mem_Icc.mpr ht), hw0]
  let lam : ℝ → ProbabilityMeasure (Phase(d)) := fun t ↦ empiricalJointMeasure (v t) (w t)
  have hlam_cont : ContinuousOn lam (Set.Icc t₀ T) :=
    continuousOn_empiricalJointMeasure_curve hv_cont hw_cont
  obtain ⟨R, hsupp⟩ := exists_isSupportedInBall_empiricalJointMeasure_curve ht hv_cont hw_cont
  have hV_eq : ∀ r (p : Phase(d)),
      meanFieldOpenLoopJointVF P pbar ν kd ko lam r p =
        ((N : ℝ)⁻¹ • ∑ i : Fin N, P p.1 (v r i) • (v r i - p.1) -
            (kd r / ν) • p.2 - (ko r / ν) • ((N : ℝ)⁻¹ • ∑ i : Fin N, w r i),
          pbar • ((N : ℝ)⁻¹ • ∑ i : Fin N, w r i - p.2) -
            (kd r / ν) • p.2 - (ko r / ν) • ((N : ℝ)⁻¹ • ∑ i : Fin N, w r i)) := by
    intro r p
    simp only [meanFieldOpenLoopJointVF_apply, meanFieldCtrlTerm_apply, lam,
      fst_empiricalJointMeasure, snd_empiricalJointMeasure,
      nonlocalDrift_empiricalMeasure hPm, firstMoment_empiricalMeasure]
    ext k <;> simp [sub_eq_add_neg] <;> ring
  have hV_meas : Measurable (uncurry (meanFieldOpenLoopJointVF P pbar ν kd ko lam)) := by
    rw [show uncurry (meanFieldOpenLoopJointVF P pbar ν kd ko lam) = fun q : ℝ × Phase(d) ↦
        ((N : ℝ)⁻¹ • ∑ i : Fin N, P q.2.1 (v q.1 i) • (v q.1 i - q.2.1) -
            (kd q.1 / ν) • q.2.2 - (ko q.1 / ν) • ((N : ℝ)⁻¹ • ∑ i : Fin N, w q.1 i),
          pbar • ((N : ℝ)⁻¹ • ∑ i : Fin N, w q.1 i - q.2.2) -
            (kd q.1 / ν) • q.2.2 - (ko q.1 / ν) • ((N : ℝ)⁻¹ • ∑ i : Fin N, w q.1 i)) from
        funext fun q ↦ hV_eq q.1 q.2]
    have hw_m : ∀ i : Fin N, Measurable (fun q : ℝ × Phase(d) ↦ w q.1 i) := fun i ↦
      ((continuous_apply i).comp (hw_cont.comp continuous_fst)).measurable
    have hm_w : Measurable (fun q : ℝ × Phase(d) ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, w q.1 i) :=
      (measurable_const (a := (N : ℝ)⁻¹)).smul (Finset.measurable_sum Finset.univ fun i _ ↦ hw_m i)
    have hnd_m := measurable_empirical_nonlocal_fst hPm hv_cont
    have hctrl_m : Measurable (fun q : ℝ × Phase(d) ↦ (kd q.1 / ν) • q.2.2) :=
      ((hkdm.comp measurable_fst).div_const _).smul (measurable_snd.comp measurable_snd)
    have hctrl2_m : Measurable (fun q : ℝ × Phase(d) ↦
        (ko q.1 / ν) • ((N : ℝ)⁻¹ • ∑ i : Fin N, w q.1 i)) :=
      ((hkom.comp measurable_fst).div_const _).smul hm_w
    exact ((hnd_m.sub hctrl_m).sub hctrl2_m).prodMk
      ((((measurable_const (a := pbar)).smul (hm_w.sub (measurable_snd.comp measurable_snd))).sub
        hctrl_m).sub hctrl2_m)
  have hV_bound : ∀ R₀ : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Ioo t₀ T,
      ∀ p ∈ Metric.closedBall (0 : Phase(d)) R₀,
        ‖meanFieldOpenLoopJointVF P pbar ν kd ko lam t p‖ ≤ C := by
    intro R₀
    obtain ⟨M_kd, M_ko, M₁, _, _, _, hb₁⟩ :=
      exists_trajectory_gain_bounds ht hkd hko v hv_cont
    obtain ⟨_, _, M₂, _, _, _, hb₂⟩ :=
      exists_trajectory_gain_bounds ht hkd hko w hw_cont
    let C₁ := max |a| |b| * (max M₁ 0 + max R₀ 0) + (M_kd / |ν|) * max R₀ 0 + (M_ko / |ν|) * M₂
    let C₂ := |pbar| * (M₂ + max R₀ 0) + (M_kd / |ν|) * max R₀ 0 + (M_ko / |ν|) * M₂
    refine ⟨max C₁ C₂, fun t ht_oo p hp ↦ ?_⟩
    have ht_cc := Ioo_subset_Icc_self ht_oo
    have hp1 : ‖p.1‖ ≤ R₀ := (norm_fst_le p).trans (mem_closedBall_zero_iff.mp hp)
    have hp2 : ‖p.2‖ ≤ R₀ := (norm_snd_le p).trans (mem_closedBall_zero_iff.mp hp)
    have hm_le : ‖(N : ℝ)⁻¹ • ∑ i : Fin N, w t i‖ ≤ M₂ :=
      norm_inv_nat_sum_le (w t) (hb₂ t ht_cc).2.2
    have hctrl1 : ‖meanFieldCtrlTerm ν (kd t) (ko t) (lam t : Measure (Phase(d))).snd p.2‖ ≤
        (M_kd / |ν|) * max R₀ 0 + (M_ko / |ν|) * M₂ := by
      dsimp only [lam]; rw [snd_empiricalJointMeasure]
      exact norm_meanFieldCtrlTerm_empirical_le (hb₁ t ht_cc).1 (hb₁ t ht_cc).2.1 hp2 (w t) hm_le
    have hnd_le : ‖nonlocalDrift P (lam t : Measure (Phase(d))).fst p.1‖ ≤
        max |a| |b| * (max M₁ 0 + max R₀ 0) := by
      dsimp only [lam]; rw [fst_empiricalJointMeasure]
      exact norm_nonlocalDrift_empirical_le hPm hPb (v t) p.1 hp1 (hb₁ t ht_cc).2.2
    rw [meanFieldOpenLoopJointVF_apply, Prod.norm_def, max_le_iff]
    refine ⟨((norm_add_le _ _).trans (add_le_add hnd_le hctrl1)).trans
      ((le_of_eq (by ring)).trans (le_max_left _ _)), ?_⟩
    have hlin : ‖pbar • (firstMoment (lam t : Measure (Phase(d))).snd - p.2)‖ ≤
        |pbar| * (M₂ + max R₀ 0) := by
      dsimp only [lam]
      rw [snd_empiricalJointMeasure, firstMoment_empiricalMeasure, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hm_le (hp2.trans (le_max_left R₀ 0))))
        (abs_nonneg _)
    exact ((norm_add_le _ _).trans (add_le_add hlin hctrl1)).trans
      ((le_of_eq (by ring)).trans (le_max_right _ _))
  have hce : TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
      (meanFieldOpenLoopJointVF P pbar ν kd ko lam) t₀ T := by
    refine isContinuityEquation_empiricalJointMeasure ht hv_cont hw_cont hV_meas hV_bound
      fun i t ht_oo ↦ ?_
    obtain ⟨hdv, hdw⟩ := hderiv t ht_oo i
    have hdv' := hasDerivAt_comp_clamp_Icc ht_oo hdv
    have hdw' := hasDerivAt_comp_clamp_Icc ht_oo hdw
    have ht_eq : v_raw t = v t ∧ w_raw t = w t := by
      have ht_cc := Ioo_subset_Icc_self ht_oo
      exact ⟨by dsimp only [v]; rw [clamp_Icc_eq_of_mem ht_cc],
        by dsimp only [w]; rw [clamp_Icc_eq_of_mem ht_cc]⟩
    have hv_eq : nonlinearDrift P (v_raw t) i + microRiccatiCtrl ν (kd' t) (ko t) (w_raw t) i =
        (meanFieldOpenLoopJointVF P pbar ν kd ko lam t (v t i, w t i)).1 := by
      rw [ht_eq.1, ht_eq.2]
      dsimp only [kd', lam]
      rw [meanFieldOpenLoopJointVF_apply, fst_empiricalJointMeasure, snd_empiricalJointMeasure,
        nonlocalDrift_empiricalMeasure hPm, nonlinearDrift_apply,
        microRiccatiCtrl_adjusted_eq_meanFieldCtrlTerm]
    have hw_eq : (N : ℝ)⁻¹ • (∑ j : Fin N, pbar • (w_raw t j - w_raw t i)) +
          microRiccatiCtrl ν (kd' t) (ko t) (w_raw t) i =
        (meanFieldOpenLoopJointVF P pbar ν kd ko lam t (v t i, w t i)).2 := by
      rw [ht_eq.2]
      dsimp only [kd', lam]
      rw [meanFieldOpenLoopJointVF_apply, snd_empiricalJointMeasure, firstMoment_empiricalMeasure,
        microRiccatiCtrl_adjusted_eq_meanFieldCtrlTerm]
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hsum : (N : ℝ)⁻¹ • ∑ j : Fin N, pbar • (w t j - w t i) =
          pbar • ((N : ℝ)⁻¹ • ∑ j : Fin N, w t j - w t i) := by
        rw [← Finset.smul_sum, smul_comm (N : ℝ)⁻¹ pbar, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
          inv_smul_smul₀ hN]
      rw [hsum]
    rw [hv_eq] at hdv'; rw [hw_eq] at hdw'
    exact hdv'.prodMk hdw'
  exact ⟨v, w, hv_cont, hw_cont, hvt0, hwt0,
    isMeanFieldOpenLoopSol_iff.mpr ⟨hlam_cont, ⟨R, hsupp⟩,
      show empiricalJointMeasure (v t₀) (w t₀) = empiricalJointMeasure v₀ v₀ from
        by rw [hvt0, hwt0], hce⟩⟩

/-- Joint non-vacuity and empirical realization for `\eqref{eq:jointmean-field_0}`. -/
theorem exists_isMeanFieldInexactSol_empirical {d N : ℕ} [NeZero N] {L : ℝ≥0}
    {P : Euc(d) → Euc(d) → ℝ} (hLip : LipschitzWith L (fun p : Phase(d) ↦ P p.1 p.2 • (p.2 - p.1)))
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {ν t₀ T : ℝ} (ht : t₀ ≤ T) {kd ko : ℝ → ℝ}
    (hkdm : Measurable kd) (hkom : Measurable ko)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    (v₀ : Fin N → Euc(d)) :
    ∃ v : ℝ → Fin N → Euc(d), Continuous v ∧ v t₀ = v₀ ∧
      IsMeanFieldInexactSol P ν kd ko t₀ T (empiricalJointMeasure v₀ v₀)
        (fun t ↦ empiricalJointMeasure (v t) v₀) := by
  let kd' : ℝ → ℝ := fun t ↦ kd t + ko t / (N : ℝ)
  have hkd' : ContinuousOn kd' (Set.Icc t₀ T) := hkd.fun_add (hko.div_const _)
  obtain ⟨v_raw, hmicro⟩ := exists_isMicroInexactOpenLoopSol (ν := ν) hLip hkd' hko v₀
  obtain ⟨hv_c, hv0, hderiv⟩ := isMicroInexactOpenLoopSol_iff.mp hmicro
  let v : ℝ → Fin N → Euc(d) := fun t ↦ v_raw (max t₀ (min t T))
  have hv_cont : Continuous v := hv_c.comp_continuous (continuous_clamp_Icc t₀ T) (clamp_Icc_mem ht)
  have hvt0 : v t₀ = v₀ := by dsimp only [v]; rw [clamp_Icc_eq_of_mem (left_mem_Icc.mpr ht), hv0]
  let lam : ℝ → ProbabilityMeasure (Phase(d)) := fun t ↦ empiricalJointMeasure (v t) v₀
  have hlam_cont : ContinuousOn lam (Set.Icc t₀ T) :=
    continuousOn_empiricalJointMeasure_curve hv_cont continuous_const
  obtain ⟨R, hsupp⟩ :=
    exists_isSupportedInBall_empiricalJointMeasure_curve ht hv_cont continuous_const
  have hV_eq : ∀ r (p : Phase(d)),
      meanFieldInexactJointVF P ν kd ko lam (empiricalJointMeasure v₀ v₀) r p =
        ((N : ℝ)⁻¹ • ∑ i : Fin N, P p.1 (v r i) • (v r i - p.1) -
            (kd r / ν) • p.2 - (ko r / ν) • ((N : ℝ)⁻¹ • ∑ i : Fin N, v₀ i), 0) := by
    intro r p
    simp only [meanFieldInexactJointVF_apply, meanFieldCtrlTerm_apply, lam,
      fst_empiricalJointMeasure, snd_empiricalJointMeasure,
      nonlocalDrift_empiricalMeasure hPm, firstMoment_empiricalMeasure]
    ext k <;> simp [sub_eq_add_neg]; ring
  have hV_meas : Measurable (uncurry (meanFieldInexactJointVF P ν kd ko lam
      (empiricalJointMeasure v₀ v₀))) := by
    rw [show uncurry (meanFieldInexactJointVF P ν kd ko lam (empiricalJointMeasure v₀ v₀)) =
        fun q : ℝ × Phase(d) ↦
          ((N : ℝ)⁻¹ • ∑ i : Fin N, P q.2.1 (v q.1 i) • (v q.1 i - q.2.1) -
              (kd q.1 / ν) • q.2.2 - (ko q.1 / ν) • ((N : ℝ)⁻¹ • ∑ i : Fin N, v₀ i), 0) from
        funext fun q ↦ hV_eq q.1 q.2]
    have hnd_m := measurable_empirical_nonlocal_fst hPm hv_cont
    have hc1 : Measurable (fun q : ℝ × Phase(d) ↦ (kd q.1 / ν) • q.2.2) :=
      ((hkdm.comp measurable_fst).div_const _).smul (measurable_snd.comp measurable_snd)
    have hc2 : Measurable (fun q : ℝ × Phase(d) ↦
        (ko q.1 / ν) • ((N : ℝ)⁻¹ • ∑ i : Fin N, v₀ i)) :=
      ((hkom.comp measurable_fst).div_const _).smul measurable_const
    exact ((hnd_m.sub hc1).sub hc2).prodMk measurable_const
  have hV_bound : ∀ R₀ : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Ioo t₀ T,
      ∀ p ∈ Metric.closedBall (0 : Phase(d)) R₀,
        ‖meanFieldInexactJointVF P ν kd ko lam (empiricalJointMeasure v₀ v₀) t p‖ ≤ C := by
    intro R₀
    obtain ⟨M_kd, M_ko, M₁, _, _, _, hb₁⟩ :=
      exists_trajectory_gain_bounds ht hkd hko v hv_cont
    let M₂ := ‖(N : ℝ)⁻¹ • ∑ i : Fin N, v₀ i‖
    refine ⟨max 0 (max |a| |b| * (max M₁ 0 + max R₀ 0) +
        (M_kd / |ν|) * max R₀ 0 + (M_ko / |ν|) * M₂), fun t ht_oo p hp ↦ ?_⟩
    have ht_cc := Ioo_subset_Icc_self ht_oo
    have hp1 : ‖p.1‖ ≤ R₀ := (norm_fst_le p).trans (mem_closedBall_zero_iff.mp hp)
    have hp2 : ‖p.2‖ ≤ R₀ := (norm_snd_le p).trans (mem_closedBall_zero_iff.mp hp)
    have hnd_le : ‖nonlocalDrift P (lam t : Measure (Phase(d))).fst p.1‖ ≤
        max |a| |b| * (max M₁ 0 + max R₀ 0) := by
      dsimp only [lam]; rw [fst_empiricalJointMeasure]
      exact norm_nonlocalDrift_empirical_le hPm hPb (v t) p.1 hp1 (hb₁ t ht_cc).2.2
    have hctrl_le : ‖meanFieldCtrlTerm ν (kd t) (ko t)
        (empiricalJointMeasure v₀ v₀ : Measure (Phase(d))).snd p.2‖ ≤
        (M_kd / |ν|) * max R₀ 0 + (M_ko / |ν|) * M₂ := by
      rw [snd_empiricalJointMeasure]
      exact norm_meanFieldCtrlTerm_empirical_le (hb₁ t ht_cc).1 (hb₁ t ht_cc).2.1 hp2 v₀ le_rfl
    rw [meanFieldInexactJointVF_apply, Prod.norm_def, norm_zero, max_le_iff]
    exact ⟨((norm_add_le _ _).trans (add_le_add hnd_le hctrl_le)).trans
      ((le_of_eq (by ring)).trans (le_max_right _ _)), le_max_left _ _⟩
  have hce : TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
      (meanFieldInexactJointVF P ν kd ko lam (empiricalJointMeasure v₀ v₀)) t₀ T := by
    refine isContinuityEquation_empiricalJointMeasure ht hv_cont continuous_const hV_meas hV_bound
      fun i t ht_oo ↦ ?_
    have hdv' := hasDerivAt_comp_clamp_Icc ht_oo (hderiv t ht_oo i)
    have ht_eq : v_raw t = v t := by
      dsimp only [v]; rw [clamp_Icc_eq_of_mem (Ioo_subset_Icc_self ht_oo)]
    have hv_eq : nonlinearDrift P (v_raw t) i + microRiccatiCtrl ν (kd' t) (ko t) v₀ i =
        (meanFieldInexactJointVF P ν kd ko lam (empiricalJointMeasure v₀ v₀) t
          (v t i, v₀ i)).1 := by
      rw [ht_eq]
      dsimp only [kd', lam]
      rw [meanFieldInexactJointVF_apply, fst_empiricalJointMeasure, snd_empiricalJointMeasure,
        nonlocalDrift_empiricalMeasure hPm, nonlinearDrift_apply,
        microRiccatiCtrl_adjusted_eq_meanFieldCtrlTerm]
    rw [hv_eq] at hdv'
    exact hdv'.prodMk (hasDerivAt_const t (v₀ i))
  exact ⟨v, hv_cont, hvt0, isMeanFieldInexactSol_iff.mpr ⟨hlam_cont, ⟨R, hsupp⟩,
    show empiricalJointMeasure (v t₀) v₀ = empiricalJointMeasure v₀ v₀ from by rw [hvt0], hce⟩⟩

/-- Joint non-vacuity and empirical realization for `\eqref{eq:MF_FBA}`. -/
theorem exists_isMeanFieldClosedLoopSol_empirical {d N : ℕ} [NeZero N] {L : ℝ≥0}
    {P : Euc(d) → Euc(d) → ℝ} (hLip : LipschitzWith L (fun p : Phase(d) ↦ P p.1 p.2 • (p.2 - p.1)))
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {ν t₀ T : ℝ} (ht : t₀ ≤ T) {kd ko : ℝ → ℝ}
    (hkdm : Measurable kd) (hkom : Measurable ko)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    (v₀ : Fin N → Euc(d)) :
    ∃ v : ℝ → Fin N → Euc(d), Continuous v ∧ v t₀ = v₀ ∧
      IsMeanFieldClosedLoopSol P ν kd ko t₀ T (empiricalMeasure v₀)
        (fun t ↦ empiricalMeasure (v t)) := by
  let kd' : ℝ → ℝ := fun t ↦ kd t + ko t / (N : ℝ)
  have hkd' : ContinuousOn kd' (Set.Icc t₀ T) := hkd.fun_add (hko.div_const _)
  obtain ⟨v_raw, hmicro⟩ := exists_isMicroClosedLoopSol (ν := ν) hLip hkd' hko v₀
  obtain ⟨hv_c, hv0, hderiv⟩ := isMicroClosedLoopSol_iff.mp hmicro
  let v : ℝ → Fin N → Euc(d) := fun t ↦ v_raw (max t₀ (min t T))
  have hv_cont : Continuous v := hv_c.comp_continuous (continuous_clamp_Icc t₀ T) (clamp_Icc_mem ht)
  have hvt0 : v t₀ = v₀ := by dsimp only [v]; rw [clamp_Icc_eq_of_mem (left_mem_Icc.mpr ht), hv0]
  let g : ℝ → ProbabilityMeasure (Euc(d)) := fun t ↦ empiricalMeasure (v t)
  have hg_cont : ContinuousOn g (Set.Icc t₀ T) := by
    simp_rw [g, empiricalMeasure_def]
    exact continuousOn_empiricalMeasureOfFintype_curve fun i ↦
      ((continuous_apply i).comp hv_cont).continuousOn
  obtain ⟨R, _, hsupp⟩ := exists_isSupportedInBall_empiricalMeasureOfFintype_curve
    (γ := fun i t ↦ v t i) ht fun i ↦ ((continuous_apply i).comp hv_cont).continuousOn
  have hg_supp : ∀ t ∈ Set.Icc t₀ T, IsSupportedInBall (g t : Measure (Euc(d))) R :=
    fun t ht_cc ↦ by dsimp only [g]; rw [empiricalMeasure_def]; exact hsupp t ht_cc
  have hV_eq : ∀ r (x : Euc(d)), meanFieldClosedLoopVF P ν kd ko g r x =
      (N : ℝ)⁻¹ • ∑ i : Fin N, P x (v r i) • (v r i - x) -
        (kd r / ν) • x - (ko r / ν) • ((N : ℝ)⁻¹ • ∑ i : Fin N, v r i) := by
    intro r x
    simp only [meanFieldClosedLoopVF_apply, meanFieldCtrlTerm_apply, g,
      nonlocalDrift_empiricalMeasure hPm, firstMoment_empiricalMeasure]
    ext k; simp [sub_eq_add_neg]; ring
  have hV_meas : Measurable (uncurry (meanFieldClosedLoopVF P ν kd ko g)) := by
    rw [show uncurry (meanFieldClosedLoopVF P ν kd ko g) = fun q : ℝ × Euc(d) ↦
        (N : ℝ)⁻¹ • ∑ i : Fin N, P q.2 (v q.1 i) • (v q.1 i - q.2) -
          (kd q.1 / ν) • q.2 - (ko q.1 / ν) • ((N : ℝ)⁻¹ • ∑ i : Fin N, v q.1 i) from
        funext fun q ↦ hV_eq q.1 q.2]
    have hv_m : ∀ i : Fin N, Measurable (fun q : ℝ × Euc(d) ↦ v q.1 i) := fun i ↦
      ((continuous_apply i).comp (hv_cont.comp continuous_fst)).measurable
    have hm_v : Measurable (fun q : ℝ × Euc(d) ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, v q.1 i) :=
      (measurable_const (a := (N : ℝ)⁻¹)).smul (Finset.measurable_sum Finset.univ fun i _ ↦ hv_m i)
    have hnd_m : Measurable (fun q : ℝ × Euc(d) ↦
        (N : ℝ)⁻¹ • ∑ i : Fin N, P q.2 (v q.1 i) • (v q.1 i - q.2)) :=
      (measurable_const (a := (N : ℝ)⁻¹)).smul <| Finset.measurable_sum Finset.univ fun i _ ↦
        (hPm.comp (measurable_snd.prodMk (hv_m i))).smul ((hv_m i).sub measurable_snd)
    exact (hnd_m.sub (((hkdm.comp measurable_fst).div_const _).smul measurable_snd)).sub
      (((hkom.comp measurable_fst).div_const _).smul hm_v)
  have hV_bound : ∀ R₀ : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Ioo t₀ T,
      ∀ x ∈ Metric.closedBall (0 : Euc(d)) R₀,
        ‖meanFieldClosedLoopVF P ν kd ko g t x‖ ≤ C := by
    intro R₀
    obtain ⟨M_kd, M_ko, M₁, _, _, _, hb⟩ :=
      exists_trajectory_gain_bounds ht hkd hko v hv_cont
    refine ⟨max |a| |b| * (max M₁ 0 + max R₀ 0) +
        (M_kd / |ν|) * max R₀ 0 + (M_ko / |ν|) * M₁, fun t ht_oo x hx ↦ ?_⟩
    have ht_cc := Ioo_subset_Icc_self ht_oo
    have hm_le : ‖(N : ℝ)⁻¹ • ∑ i : Fin N, v t i‖ ≤ M₁ :=
      norm_inv_nat_sum_le (v t) (hb t ht_cc).2.2
    have hnd_le := norm_nonlocalDrift_empirical_le hPm hPb (v t) x
      (mem_closedBall_zero_iff.mp hx) (hb t ht_cc).2.2
    have hctrl_le : ‖meanFieldCtrlTerm ν (kd t) (ko t) (g t : Measure (Euc(d))) x‖ ≤
        (M_kd / |ν|) * max R₀ 0 + (M_ko / |ν|) * M₁ := by
      dsimp only [g]
      exact norm_meanFieldCtrlTerm_empirical_le (hb t ht_cc).1 (hb t ht_cc).2.1
        (mem_closedBall_zero_iff.mp hx) (v t) hm_le
    rw [meanFieldClosedLoopVF_apply]
    exact ((norm_add_le _ _).trans (add_le_add hnd_le hctrl_le)).trans_eq (by ring)
  have hce : TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Euc(d))))
      (meanFieldClosedLoopVF P ν kd ko g) t₀ T := by
    refine isContinuityEquation_empiricalMeasure ht hv_cont hV_meas hV_bound fun i t ht_oo ↦ ?_
    have hdv' := hasDerivAt_comp_clamp_Icc ht_oo (hderiv t ht_oo i)
    have ht_eq : v_raw t = v t := by
      dsimp only [v]; rw [clamp_Icc_eq_of_mem (Ioo_subset_Icc_self ht_oo)]
    have hv_eq : nonlinearDrift P (v_raw t) i + microRiccatiCtrl ν (kd' t) (ko t) (v_raw t) i =
        meanFieldClosedLoopVF P ν kd ko g t (v t i) := by
      rw [ht_eq]
      dsimp only [kd', g]
      rw [meanFieldClosedLoopVF_apply, nonlocalDrift_empiricalMeasure hPm, nonlinearDrift_apply,
        microRiccatiCtrl_adjusted_eq_meanFieldCtrlTerm]
    rw [hv_eq] at hdv'; exact hdv'
  exact ⟨v, hv_cont, hvt0, isMeanFieldClosedLoopSol_iff.mpr ⟨hg_cont, ⟨R, hg_supp⟩,
    show empiricalMeasure (v t₀) = empiricalMeasure v₀ from by rw [hvt0], hce⟩⟩

/-- Joint non-vacuity and empirical realization for second-order kinetic dynamics
`\eqref{eq:MF_CS}` under constant kernel `pbar` and state-independent control `u`. -/
theorem exists_isKineticMeanFieldSol_empirical_constKernel {d N : ℕ} [NeZero N] {pbar t₀ T : ℝ}
    (ht : t₀ ≤ T) {u : ℝ → Euc(d)} (hum : Measurable u) (huc : ContinuousOn u (Set.Icc t₀ T))
    (x₀ v₀ : Fin N → Euc(d)) :
    ∃ (x v : ℝ → Fin N → Euc(d)), Continuous x ∧ Continuous v ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧
      IsKineticMeanFieldSol (fun _ _ ↦ pbar) (fun r _ ↦ u r) t₀ T (empiricalJointMeasure x₀ v₀)
        (fun t ↦ empiricalJointMeasure (x t) (v t)) := by
  let uN : ℝ → Fin N → Euc(d) := fun r _ ↦ u r
  have huN : ContinuousOn uN (Set.Icc t₀ T) := continuousOn_pi.mpr fun _ ↦ huc
  obtain ⟨x_raw, v_raw, hmicro⟩ := exists_isSecondOrderMicroSol_constKernel (pbar := pbar) huN x₀ v₀
  obtain ⟨hx_c, hv_c, hx0, hv0, hderiv⟩ := isSecondOrderMicroSol_iff.mp hmicro
  let x : ℝ → Fin N → Euc(d) := fun t ↦ x_raw (max t₀ (min t T))
  let v : ℝ → Fin N → Euc(d) := fun t ↦ v_raw (max t₀ (min t T))
  have hx_cont : Continuous x := hx_c.comp_continuous (continuous_clamp_Icc t₀ T) (clamp_Icc_mem ht)
  have hv_cont : Continuous v := hv_c.comp_continuous (continuous_clamp_Icc t₀ T) (clamp_Icc_mem ht)
  have hxt0 : x t₀ = x₀ := by dsimp only [x]; rw [clamp_Icc_eq_of_mem (left_mem_Icc.mpr ht), hx0]
  have hvt0 : v t₀ = v₀ := by dsimp only [v]; rw [clamp_Icc_eq_of_mem (left_mem_Icc.mpr ht), hv0]
  let g : ℝ → ProbabilityMeasure (Phase(d)) := fun t ↦ empiricalJointMeasure (x t) (v t)
  have hg_cont : ContinuousOn g (Set.Icc t₀ T) :=
    continuousOn_empiricalJointMeasure_curve hx_cont hv_cont
  obtain ⟨R, hsupp⟩ := exists_isSupportedInBall_empiricalJointMeasure_curve ht hx_cont hv_cont
  have hkin_eq : ∀ r (x' v' : Euc(d)),
      kineticNonlocalDrift (fun _ _ ↦ pbar) (g r : Measure (Phase(d))) x' v' =
        (N : ℝ)⁻¹ • ∑ i : Fin N, pbar • (v r i - v') := fun r x' v' ↦ by
    rw [kineticNonlocalDrift_apply]
    exact integral_empiricalJointMeasure (x r) (v r)
      (((continuous_const (y := pbar)).smul
        (continuous_snd.sub (continuous_const (y := v')))).stronglyMeasurable)
  have hV_meas : Measurable (uncurry (kineticMeanFieldVF (fun _ _ ↦ pbar) g (fun r _ ↦ u r))) := by
    rw [show uncurry (kineticMeanFieldVF (fun _ _ ↦ pbar) g (fun r _ ↦ u r)) =
        fun q : ℝ × Phase(d) ↦
          (q.2.2, (N : ℝ)⁻¹ • ∑ i : Fin N, pbar • (v q.1 i - q.2.2) + u q.1) from
        funext fun q ↦ by simp only [uncurry, kineticMeanFieldVF_apply, hkin_eq]]
    have hv_m : ∀ i : Fin N, Measurable (fun q : ℝ × Phase(d) ↦ v q.1 i) := fun i ↦
      ((continuous_apply i).comp (hv_cont.comp continuous_fst)).measurable
    exact (measurable_snd.comp measurable_snd).prodMk
      (((measurable_const (a := (N : ℝ)⁻¹)).smul (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_const (a := pbar)).smul
          ((hv_m i).sub (measurable_snd.comp measurable_snd)))).add
        (hum.comp measurable_fst))
  have hV_bound : ∀ R₀ : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Ioo t₀ T,
      ∀ p ∈ Metric.closedBall (0 : Phase(d)) R₀,
        ‖kineticMeanFieldVF (fun _ _ ↦ pbar) g (fun r _ ↦ u r) t p‖ ≤ C := by
    intro R₀
    obtain ⟨_, _, Mv_max, _, _, _, hb⟩ :=
      exists_trajectory_gain_bounds ht (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _)
        (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _) v hv_cont
    have _hne : (Set.Icc t₀ T).Nonempty := nonempty_Icc.mpr ht
    obtain ⟨m_u, hm_u⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
    let Mu' := max m_u 0
    refine ⟨max (max R₀ 0) (|pbar| * (Mv_max + max R₀ 0) + Mu'), fun t ht_oo p hp ↦ ?_⟩
    have ht_cc := Ioo_subset_Icc_self ht_oo
    have hp2 : ‖p.2‖ ≤ R₀ := (norm_snd_le p).trans (mem_closedBall_zero_iff.mp hp)
    have hkd_le : ‖kineticNonlocalDrift (fun _ _ ↦ pbar) (g t : Measure (Phase(d))) p.1 p.2‖ ≤
        |pbar| * (Mv_max + max R₀ 0) := by
      rw [hkin_eq]
      refine norm_inv_nat_sum_le (fun i ↦ pbar • (v t i - p.2)) fun i ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add ((hb t ht_cc).2.2 i) (hp2.trans (le_max_left R₀ 0))))
        (abs_nonneg _)
    rw [kineticMeanFieldVF_apply, Prod.norm_def, max_le_iff]
    exact ⟨(hp2.trans (le_max_left R₀ 0)).trans (le_max_left _ _),
      ((norm_add_le _ _).trans (add_le_add hkd_le ((hm_u t ht_cc).trans (le_max_left m_u 0)))).trans
        (le_max_right _ _)⟩
  have hce : TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Phase(d))))
      (kineticMeanFieldVF (fun _ _ ↦ pbar) g (fun r _ ↦ u r)) t₀ T := by
    refine isContinuityEquation_empiricalJointMeasure ht hx_cont hv_cont hV_meas hV_bound
      fun i t ht_oo ↦ ?_
    obtain ⟨hdx, hdv⟩ := hderiv t ht_oo i
    have hdx' := hasDerivAt_comp_clamp_Icc ht_oo hdx
    have hdv' := hasDerivAt_comp_clamp_Icc ht_oo hdv
    have ht_eq : v_raw t = v t := by
      dsimp only [v]; rw [clamp_Icc_eq_of_mem (Ioo_subset_Icc_self ht_oo)]
    rw [ht_eq] at hdx' hdv'
    have hdv_eq : (N : ℝ)⁻¹ • ∑ j : Fin N, pbar • (v t j - v t i) + uN t i =
        kineticNonlocalDrift (fun _ _ ↦ pbar) (g t : Measure (Phase(d))) (x t i) (v t i) +
          u t := by
      rw [hkin_eq]
    rw [hdv_eq] at hdv'
    exact hdx'.prodMk hdv'
  exact ⟨x, v, hx_cont, hv_cont, hxt0, hvt0, isKineticMeanFieldSol_iff.mpr
    ⟨hg_cont, ⟨R, hsupp⟩,
      show empiricalJointMeasure (x t₀) (v t₀) = empiricalJointMeasure x₀ v₀ from
        by rw [hxt0, hvt0], hce⟩⟩

end EmpiricalSolutions

end Papers.arxiv_2101_01970
