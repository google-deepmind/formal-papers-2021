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

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2101_01970.RiccatiReduction

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Microscopic Control Trajectories, Mean-Field Riccati Profiles, and Variance Envelopes

Formalizes the first- and second-order microscopic control trajectories, the mean-field
($N \to \infty$) Riccati ODE system and its closed-form hyperbolic solution, and the open-loop,
inexact open-loop, and closed-loop variance envelopes of Giacomo Albi, Michael Herty, Dante
Kalise, and Chiara Segala, *Moment-Driven Predictive Control of Mean-Field Collective Dynamics*
(`arXiv:2101.01970v2`), under standard Lean axioms.

## Source correspondence
* `arXiv:2101.01970v2` (`AHKS21.tex`):
  * Remark 2.2 (`\eqref{order2}`) and Section 2.2 (`\eqref{FBA}`, `\eqref{FFA}`, `\eqref{FFA_0}`):
    `IsMicroClosedLoopSol`, `IsMicroOpenLoopSol`, `IsMicroInexactOpenLoopSol`,
    `IsSecondOrderMicroSol`, `exists_isMicroClosedLoopSol`, `exists_isMicroOpenLoopSol`,
    `exists_isMicroInexactOpenLoopSol`, `exists_isSecondOrderMicroSol_constKernel`,
    `IsSecondOrderMicroSol.hasDerivAt_ensembleMean_pos`,
    `IsSecondOrderMicroSol.hasDerivAt_ensembleMean_vel`.
  * Section 3.1–3.2 (`\eqref{ko_kd_limit}`, `\eqref{B}`, `\eqref{ul_bounds_0}`, `\eqref{sigma_CL}`):
    `riccatiScaleAlpha_tendsto_one`, `tendsto_scaledFeedbackGainA`, `tendsto_scaledRiccatiRHS_kd`,
    `tendsto_scaledRiccatiRHS_ko`, `IsMeanFieldRiccatiSol`,
    `isMeanFieldRiccatiSol_meanFieldKd_meanFieldKo`,
    `IsMeanFieldRiccatiSol.eqOn_meanFieldKd_meanFieldKo`, `riccatiBeta`, `riccatiEnvelopeBPlus`,
    `riccatiEnvelopeBMinus`, `inexactEnvelopeBPlus`, `inexactEnvelopeBMinus`, `closedLoopFactorC`.

## Formalization notes
* `\eqref{B}` (`AHKS21.tex:422–423`) and `\eqref{eq:chk_bound_0}` (`AHKS21.tex:646`): the printed
  definitions write upper integral limit `t - t₀` instead of `t` (and `-2\bar p` in `\beta`);
  `riccatiBeta`, `riccatiEnvelopeBPlus`, `riccatiEnvelopeBMinus`, `inexactEnvelopeBPlus`, and
  `inexactEnvelopeBMinus` implement the repaired upper limit `t` and rate `-\bar p`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff Matrix NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2101_01970

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ## 1. First-Order and Second-Order Microscopic Control Trajectories -/

/-- Trajectory solution predicate on `[t₀, T]` for microscopic closed-loop Riccati control. -/
def IsMicroClosedLoopSol {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) (ν : ℝ) (kd ko : ℝ → ℝ) (t₀ T : ℝ)
    (v₀ : Fin N → ℝ^[d]) (v : ℝ → Fin N → ℝ^[d]) : Prop :=
  ContinuousOn v (Icc t₀ T) ∧ v t₀ = v₀ ∧ ∀ t ∈ Ioo t₀ T, ∀ i : Fin N, HasDerivAt (fun s ↦ v s i)
    (nonlinearDrift P (v t) i + microRiccatiCtrl ν (kd t) (ko t) (v t) i) t
/-- Defining equality for `IsMicroClosedLoopSol`. -/
theorem isMicroClosedLoopSol_def {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) (ν : ℝ) (kd ko : ℝ → ℝ)
    (t₀ T : ℝ) (v₀ : Fin N → ℝ^[d]) (v : ℝ → Fin N → ℝ^[d]) :
    IsMicroClosedLoopSol P ν kd ko t₀ T v₀ v = (ContinuousOn v (Icc t₀ T) ∧ v t₀ = v₀ ∧
      ∀ t ∈ Ioo t₀ T, ∀ i : Fin N, HasDerivAt (fun s ↦ v s i)
        (nonlinearDrift P (v t) i + microRiccatiCtrl ν (kd t) (ko t) (v t) i) t) := by rfl
/-- Characterization of `IsMicroClosedLoopSol`. -/
@[simp, grind =] theorem isMicroClosedLoopSol_iff {d N : ℕ} {P : ℝ^[d] → ℝ^[d] → ℝ} {ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ} {v₀ : Fin N → ℝ^[d]} {v : ℝ → Fin N → ℝ^[d]} :
    IsMicroClosedLoopSol P ν kd ko t₀ T v₀ v ↔ ContinuousOn v (Icc t₀ T) ∧ v t₀ = v₀ ∧
      ∀ t ∈ Ioo t₀ T, ∀ i : Fin N, HasDerivAt (fun s ↦ v s i)
        (nonlinearDrift P (v t) i + microRiccatiCtrl ν (kd t) (ko t) (v t) i) t := by rfl
/-- Trajectory solution predicate on `[t₀, T]` for microscopic open-loop Riccati control. -/
def IsMicroOpenLoopSol {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) (pbar ν : ℝ) (kd ko : ℝ → ℝ) (t₀ T : ℝ)
    (v₀ : Fin N → ℝ^[d]) (v w : ℝ → Fin N → ℝ^[d]) : Prop :=
  ContinuousOn v (Icc t₀ T) ∧ ContinuousOn w (Icc t₀ T) ∧ v t₀ = v₀ ∧ w t₀ = v₀ ∧
    ∀ t ∈ Ioo t₀ T, ∀ i : Fin N, HasDerivAt (fun s ↦ v s i)
        (nonlinearDrift P (v t) i + microRiccatiCtrl ν (kd t) (ko t) (w t) i) t ∧
      HasDerivAt (fun s ↦ w s i) ((N : ℝ)⁻¹ • (∑ j : Fin N, pbar • (w t j - w t i)) +
        microRiccatiCtrl ν (kd t) (ko t) (w t) i) t
/-- Defining equality for `IsMicroOpenLoopSol`. -/
theorem isMicroOpenLoopSol_def {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) (pbar ν : ℝ) (kd ko : ℝ → ℝ)
    (t₀ T : ℝ) (v₀ : Fin N → ℝ^[d]) (v w : ℝ → Fin N → ℝ^[d]) :
    IsMicroOpenLoopSol P pbar ν kd ko t₀ T v₀ v w = (ContinuousOn v (Icc t₀ T) ∧
      ContinuousOn w (Icc t₀ T) ∧ v t₀ = v₀ ∧ w t₀ = v₀ ∧ ∀ t ∈ Ioo t₀ T, ∀ i : Fin N,
        HasDerivAt (fun s ↦ v s i)
          (nonlinearDrift P (v t) i + microRiccatiCtrl ν (kd t) (ko t) (w t) i) t ∧
        HasDerivAt (fun s ↦ w s i) ((N : ℝ)⁻¹ • (∑ j : Fin N, pbar • (w t j - w t i)) +
          microRiccatiCtrl ν (kd t) (ko t) (w t) i) t) := by rfl
/-- Characterization of `IsMicroOpenLoopSol`. -/
@[simp, grind =] theorem isMicroOpenLoopSol_iff {d N : ℕ} {P : ℝ^[d] → ℝ^[d] → ℝ} {pbar ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ} {v₀ : Fin N → ℝ^[d]} {v w : ℝ → Fin N → ℝ^[d]} :
    IsMicroOpenLoopSol P pbar ν kd ko t₀ T v₀ v w ↔ ContinuousOn v (Icc t₀ T) ∧
      ContinuousOn w (Icc t₀ T) ∧ v t₀ = v₀ ∧ w t₀ = v₀ ∧ ∀ t ∈ Ioo t₀ T, ∀ i : Fin N,
        HasDerivAt (fun s ↦ v s i)
          (nonlinearDrift P (v t) i + microRiccatiCtrl ν (kd t) (ko t) (w t) i) t ∧
        HasDerivAt (fun s ↦ w s i) ((N : ℝ)⁻¹ • (∑ j : Fin N, pbar • (w t j - w t i)) +
          microRiccatiCtrl ν (kd t) (ko t) (w t) i) t := by rfl
/-- Trajectory solution predicate on `[t₀, T]` for microscopic inexact open-loop Riccati control. -/
def IsMicroInexactOpenLoopSol {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) (ν : ℝ) (kd ko : ℝ → ℝ)
    (t₀ T : ℝ) (v₀ : Fin N → ℝ^[d]) (v : ℝ → Fin N → ℝ^[d]) : Prop :=
  ContinuousOn v (Icc t₀ T) ∧ v t₀ = v₀ ∧ ∀ t ∈ Ioo t₀ T, ∀ i : Fin N, HasDerivAt (fun s ↦ v s i)
    (nonlinearDrift P (v t) i + microRiccatiCtrl ν (kd t) (ko t) v₀ i) t
/-- Defining equality for `IsMicroInexactOpenLoopSol`. -/
theorem isMicroInexactOpenLoopSol_def {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) (ν : ℝ) (kd ko : ℝ → ℝ)
    (t₀ T : ℝ) (v₀ : Fin N → ℝ^[d]) (v : ℝ → Fin N → ℝ^[d]) :
    IsMicroInexactOpenLoopSol P ν kd ko t₀ T v₀ v = (ContinuousOn v (Icc t₀ T) ∧ v t₀ = v₀ ∧
      ∀ t ∈ Ioo t₀ T, ∀ i : Fin N, HasDerivAt (fun s ↦ v s i)
        (nonlinearDrift P (v t) i + microRiccatiCtrl ν (kd t) (ko t) v₀ i) t) := by rfl
/-- Characterization of `IsMicroInexactOpenLoopSol`. -/
@[simp, grind =] theorem isMicroInexactOpenLoopSol_iff {d N : ℕ} {P : ℝ^[d] → ℝ^[d] → ℝ} {ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ} {v₀ : Fin N → ℝ^[d]} {v : ℝ → Fin N → ℝ^[d]} :
    IsMicroInexactOpenLoopSol P ν kd ko t₀ T v₀ v ↔ ContinuousOn v (Icc t₀ T) ∧ v t₀ = v₀ ∧
      ∀ t ∈ Ioo t₀ T, ∀ i : Fin N, HasDerivAt (fun s ↦ v s i)
        (nonlinearDrift P (v t) i + microRiccatiCtrl ν (kd t) (ko t) v₀ i) t := by rfl
/-- Trajectory solution predicate on `[t₀, T]` for second-order collective dynamics. -/
def IsSecondOrderMicroSol {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) (t₀ T : ℝ) (x₀ v₀ : Fin N → ℝ^[d])
    (x v u : ℝ → Fin N → ℝ^[d]) : Prop :=
  ContinuousOn x (Icc t₀ T) ∧ ContinuousOn v (Icc t₀ T) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧
    ∀ t ∈ Ioo t₀ T, ∀ i : Fin N, HasDerivAt (fun s ↦ x s i) (v t i) t ∧ HasDerivAt (fun s ↦ v s i)
      ((N : ℝ)⁻¹ • (∑ j : Fin N, P (x t i) (x t j) • (v t j - v t i)) + u t i) t
/-- Defining equality for `IsSecondOrderMicroSol`. -/
theorem isSecondOrderMicroSol_def {d N : ℕ} (P : ℝ^[d] → ℝ^[d] → ℝ) (t₀ T : ℝ)
    (x₀ v₀ : Fin N → ℝ^[d]) (x v u : ℝ → Fin N → ℝ^[d]) :
    IsSecondOrderMicroSol P t₀ T x₀ v₀ x v u = (ContinuousOn x (Icc t₀ T) ∧
      ContinuousOn v (Icc t₀ T) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧ ∀ t ∈ Ioo t₀ T, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (v t i) t ∧ HasDerivAt (fun s ↦ v s i)
          ((N : ℝ)⁻¹ • (∑ j : Fin N, P (x t i) (x t j) • (v t j - v t i)) + u t i) t) := by rfl
/-- Characterization of `IsSecondOrderMicroSol`. -/
@[simp, grind =] theorem isSecondOrderMicroSol_iff {d N : ℕ} {P : ℝ^[d] → ℝ^[d] → ℝ} {t₀ T : ℝ}
    {x₀ v₀ : Fin N → ℝ^[d]} {x v u : ℝ → Fin N → ℝ^[d]} :
    IsSecondOrderMicroSol P t₀ T x₀ v₀ x v u ↔ ContinuousOn x (Icc t₀ T) ∧
      ContinuousOn v (Icc t₀ T) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧ ∀ t ∈ Ioo t₀ T, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (v t i) t ∧ HasDerivAt (fun s ↦ v s i)
          ((N : ℝ)⁻¹ • (∑ j : Fin N, P (x t i) (x t j) • (v t j - v t i)) + u t i) t := by rfl

/-- Along any second-order trajectory, `(d/dt) ensembleMean (x t) = ensembleMean (v t)`. -/
theorem IsSecondOrderMicroSol.hasDerivAt_ensembleMean_pos {d N : ℕ} {P : ℝ^[d] → ℝ^[d] → ℝ}
    {t₀ T : ℝ} {x₀ v₀ : Fin N → ℝ^[d]} {x v u : ℝ → Fin N → ℝ^[d]}
    (h : IsSecondOrderMicroSol P t₀ T x₀ v₀ x v u) {t : ℝ} (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun s ↦ ensembleMean (x s)) (ensembleMean (v t)) t := by
  rw [isSecondOrderMicroSol_iff] at h; simp only [ensembleMean_apply]
  exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (h.2.2.2.2 t ht i).1).fun_const_smul (N : ℝ)⁻¹
/-- For symmetric `P`, `(d/dt) ensembleMean (v t) = ensembleMean (u t)`. -/
theorem IsSecondOrderMicroSol.hasDerivAt_ensembleMean_vel {d N : ℕ} {P : ℝ^[d] → ℝ^[d] → ℝ}
    (hP : ∀ a b, P a b = P b a) {t₀ T : ℝ} {x₀ v₀ : Fin N → ℝ^[d]} {x v u : ℝ → Fin N → ℝ^[d]}
    (h : IsSecondOrderMicroSol P t₀ T x₀ v₀ x v u) {t : ℝ} (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun s ↦ ensembleMean (v s)) (ensembleMean (u t)) t := by
  rw [isSecondOrderMicroSol_iff] at h; simp only [ensembleMean_apply]
  refine ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (h.2.2.2.2 t ht i).2).fun_const_smul (N : ℝ)⁻¹).congr_deriv ?_
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  set S : ℝ^[d] := ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) • (v t j - v t i)
  have htwo : (2 : ℝ) • S = 0 := by
    rw [two_smul]
    change (∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) • (v t j - v t i)) +
        ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) • (v t j - v t i) = 0
    nth_rw 2 [Finset.sum_comm]; simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hP (x t j) (x t i), ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
  rw [(smul_eq_zero.mp htwo).resolve_left two_ne_zero, smul_zero, zero_add]

private lemma norm_nonlinearDrift_sub_le {d N : ℕ} {L : ℝ≥0} {P : ℝ^[d] → ℝ^[d] → ℝ}
    (hLip : LipschitzWith L (fun p : ℝ^[d] × ℝ^[d] ↦ P p.1 p.2 • (p.2 - p.1)))
    (u v : Fin N → ℝ^[d]) : ‖nonlinearDrift P u - nonlinearDrift P v‖ ≤ (L : ℝ) * ‖u - v‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ ?_
  rw [Pi.sub_apply, nonlinearDrift_apply, nonlinearDrift_apply, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  have hterm (j : Fin N) : ‖P (u i) (u j) • (u j - u i) - P (v i) (v j) • (v j - v i)‖ ≤
      (L : ℝ) * ‖u - v‖ := (hLip.norm_sub_le (u i, u j) (v i, v j)).trans <|
    mul_le_mul_of_nonneg_left (max_le (norm_le_pi_norm (u - v) i) (norm_le_pi_norm (u - v) j))
      L.coe_nonneg
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j))
    (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  by_cases hN : (N : ℝ) = 0
  · rw [hN, inv_zero, zero_mul, zero_mul]; positivity
  · rw [inv_mul_cancel₀ hN, one_mul]
private lemma norm_microRiccatiCtrl_sub_le {d N : ℕ} (ν kd ko : ℝ) (u v : Fin N → ℝ^[d]) :
    ‖microRiccatiCtrl ν kd ko u - microRiccatiCtrl ν kd ko v‖ ≤
      (|ν|⁻¹ * (|kd - ko / (N : ℝ)| + |ko / (N : ℝ)| * (N : ℝ))) * ‖u - v‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ ?_
  rw [Pi.sub_apply, microRiccatiCtrl_apply, microRiccatiCtrl_apply, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_inv, show ((kd - ko / (N : ℝ)) • u i +
      (ko / (N : ℝ)) • ∑ j : Fin N, u j) - ((kd - ko / (N : ℝ)) • v i +
      (ko / (N : ℝ)) • ∑ j : Fin N, v j) = (kd - ko / (N : ℝ)) • (u i - v i) +
      (ko / (N : ℝ)) • ∑ j : Fin N, (u j - v j) by
      simp only [smul_sub, Finset.sum_sub_distrib]; abel]
  have hsum : ‖∑ j : Fin N, (u j - v j)‖ ≤ (N : ℝ) * ‖u - v‖ :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm (u - v) j).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have h1 : ‖(kd - ko / (N : ℝ)) • (u i - v i) + (ko / (N : ℝ)) • ∑ j : Fin N, (u j - v j)‖ ≤
      (|kd - ko / (N : ℝ)| + |ko / (N : ℝ)| * (N : ℝ)) * ‖u - v‖ := by
    refine (norm_add_le _ _).trans ?_; simp only [norm_smul, Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) i) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
private lemma continuousOn_microRiccatiCtrl_apply {d N : ℕ} {ν : ℝ} {kd ko : ℝ → ℝ} {s : Set ℝ}
    {w : ℝ → Fin N → ℝ^[d]} (hkd : ContinuousOn kd s) (hko : ContinuousOn ko s)
    (hw : ContinuousOn w s) (i : Fin N) :
    ContinuousOn (fun t ↦ microRiccatiCtrl ν (kd t) (ko t) (w t) i) s := by
  simp only [microRiccatiCtrl_apply]
  have hwi (j) : ContinuousOn (fun t ↦ w t j) s := (continuous_apply j).comp_continuousOn hw
  exact (((hkd.sub (hko.div_const _)).fun_smul (hwi i)).fun_add
    ((hko.div_const _).fun_smul (continuousOn_finsetSum _ fun j _ ↦ hwi j))).const_smul (-ν⁻¹)
private lemma hasDerivAt_apply_pi {d N : ℕ} {v : ℝ → Fin N → ℝ^[d]} {f' : Fin N → ℝ^[d]} {t : ℝ}
    (hv : HasDerivAt v f' t) (i : Fin N) : HasDerivAt (fun s ↦ v s i) (f' i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ^[d]) i).hasFDerivAt.comp_hasDerivAt
    t hv
private lemma exists_solution_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t₀ T : ℝ} {f : ℝ → E → E} {L : ℝ → ℝ}
    (hL : ContinuousOn L (Icc t₀ T)) (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Icc t₀ T))
    (hf_lip : ∀ t ∈ Icc t₀ T, ∀ u v : E, ‖f t u - f t v‖ ≤ L t * ‖u - v‖) (x₀ : E) :
    ∃ x : ℝ → E, ContinuousOn x (Icc t₀ T) ∧ x t₀ = x₀ ∧
      ∀ t ∈ Ioo t₀ T, HasDerivAt x (f t (x t)) t := by
  rcases le_or_gt T t₀ with hle | hlt
  · exact ⟨fun _ ↦ x₀, continuousOn_const, rfl, fun t ht ↦ absurd (ht.1.trans ht.2) hle.not_gt⟩
  · let clamp : ℝ → ℝ := fun s ↦ min (t₀ + max s 0) T
    have hclamp_c : Continuous clamp :=
      (continuous_const.add (continuous_id.max continuous_const)).min continuous_const
    have hclamp_m (s) : clamp s ∈ Icc t₀ T :=
      ⟨le_min (le_add_of_nonneg_right (le_max_right s 0)) hlt.le, min_le_right _ _⟩
    obtain ⟨y, hy⟩ := ODE.exists_isGlobalODESolutionIci
      (f := fun s u ↦ f (clamp s) u) (L := fun s ↦ L (clamp s))
      (hL.comp hclamp_c.continuousOn fun s _ ↦ hclamp_m s)
      (fun u ↦ (hf_cont u).comp hclamp_c.continuousOn fun s _ ↦ hclamp_m s)
      (fun s _ u v ↦ hf_lip (clamp s) (hclamp_m s) u v) x₀
    exact ⟨fun t ↦ y (t - t₀), hy.continuousOn.comp
      (continuous_id.sub continuous_const).continuousOn (fun t ht ↦ sub_nonneg.mpr ht.1),
      by simp [hy.apply_zero], fun t ht ↦ ((hy.hasDerivAt (sub_pos.mpr ht.1)).scomp t
        ((hasDerivAt_id t).sub_const t₀)).congr_deriv
        (by simp [clamp, max_eq_left (sub_nonneg.mpr ht.1.le), min_eq_left ht.2.le])⟩
private lemma exists_forced_nonlinearDrift_sol {d N : ℕ} {L : ℝ≥0} {P : ℝ^[d] → ℝ^[d] → ℝ}
    {ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ} {w : ℝ → Fin N → ℝ^[d]}
    (hLip : LipschitzWith L (fun p : ℝ^[d] × ℝ^[d] ↦ P p.1 p.2 • (p.2 - p.1)))
    (hkd : ContinuousOn kd (Icc t₀ T)) (hko : ContinuousOn ko (Icc t₀ T))
    (hw : ContinuousOn w (Icc t₀ T)) (v₀ : Fin N → ℝ^[d]) :
    ∃ v : ℝ → Fin N → ℝ^[d], ContinuousOn v (Icc t₀ T) ∧ v t₀ = v₀ ∧ ∀ t ∈ Ioo t₀ T, ∀ i : Fin N,
      HasDerivAt (fun s ↦ v s i)
        (nonlinearDrift P (v t) i + microRiccatiCtrl ν (kd t) (ko t) (w t) i) t := by
  obtain ⟨v, hv_c, hv0, hv_d⟩ := exists_solution_on_Icc
    (f := fun t u i ↦ nonlinearDrift P u i + microRiccatiCtrl ν (kd t) (ko t) (w t) i)
    (L := fun _ ↦ (L : ℝ)) continuousOn_const
    (fun _ ↦ continuousOn_pi.mpr fun i ↦ continuousOn_const.fun_add
      (continuousOn_microRiccatiCtrl_apply hkd hko hw i))
    (fun t _ u v ↦ by
      rw [show (fun i ↦ nonlinearDrift P u i + microRiccatiCtrl ν (kd t) (ko t) (w t) i) -
          (fun i ↦ nonlinearDrift P v i + microRiccatiCtrl ν (kd t) (ko t) (w t) i) =
          nonlinearDrift P u - nonlinearDrift P v by ext i k; simp]
      exact norm_nonlinearDrift_sub_le hLip u v) v₀
  exact ⟨v, hv_c, hv0, fun t ht i ↦ hasDerivAt_apply_pi (hv_d t ht) i⟩

/-- Global existence of microscopic closed-loop trajectories on `[t₀, T]`. -/
theorem exists_isMicroClosedLoopSol {d N : ℕ} {L : ℝ≥0} {P : ℝ^[d] → ℝ^[d] → ℝ} {ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    (hLip : LipschitzWith L (fun p : ℝ^[d] × ℝ^[d] ↦ P p.1 p.2 • (p.2 - p.1)))
    (hkd : ContinuousOn kd (Icc t₀ T)) (hko : ContinuousOn ko (Icc t₀ T)) (v₀ : Fin N → ℝ^[d]) :
    ∃ v : ℝ → Fin N → ℝ^[d], IsMicroClosedLoopSol P ν kd ko t₀ T v₀ v := by
  let K : ℝ → ℝ := fun t ↦
    (L : ℝ) + |ν|⁻¹ * (|kd t - ko t / (N : ℝ)| + |ko t / (N : ℝ)| * (N : ℝ))
  have hK : ContinuousOn K (Icc t₀ T) := continuousOn_const.fun_add <| continuousOn_const.fun_mul <|
    (hkd.sub (hko.div_const _)).abs.fun_add ((hko.div_const _).abs.fun_mul continuousOn_const)
  obtain ⟨v, hv_c, hv0, hv_d⟩ := exists_solution_on_Icc
    (f := fun t u i ↦ nonlinearDrift P u i + microRiccatiCtrl ν (kd t) (ko t) u i) hK
    (fun _ ↦ continuousOn_pi.mpr fun i ↦ continuousOn_const.fun_add
      (continuousOn_microRiccatiCtrl_apply hkd hko continuousOn_const i))
    (fun t _ u v ↦ by
      rw [show (fun i ↦ nonlinearDrift P u i + microRiccatiCtrl ν (kd t) (ko t) u i) -
          (fun i ↦ nonlinearDrift P v i + microRiccatiCtrl ν (kd t) (ko t) v i) =
          (nonlinearDrift P u - nonlinearDrift P v) +
            (microRiccatiCtrl ν (kd t) (ko t) u - microRiccatiCtrl ν (kd t) (ko t) v) by
        ext i k; simp; abel]
      exact (norm_add_le _ _).trans ((add_le_add (norm_nonlinearDrift_sub_le hLip u v)
        (norm_microRiccatiCtrl_sub_le ν (kd t) (ko t) u v)).trans_eq (by ring))) v₀
  exact ⟨v, isMicroClosedLoopSol_iff.mpr ⟨hv_c, hv0, fun t ht ↦ hasDerivAt_apply_pi (hv_d t ht)⟩⟩
private lemma lipschitzWith_linearPairTerm (d : ℕ) (pbar : ℝ) :
    LipschitzWith (2 * |pbar|).toNNReal (fun p : ℝ^[d] × ℝ^[d] ↦ pbar • (p.2 - p.1)) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), ← smul_sub, norm_smul,
      Real.norm_eq_abs, show (p.2 - p.1) - (q.2 - q.1) = (p.2 - q.2) - (p.1 - q.1) by abel]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (norm_snd_le (p - q)) (norm_fst_le (p - q)))) (abs_nonneg _)).trans_eq (by ring)
/-- Global existence of microscopic open-loop coupled trajectories `(v, w)` on `[t₀, T]`. -/
theorem exists_isMicroOpenLoopSol {d N : ℕ} {L : ℝ≥0} {P : ℝ^[d] → ℝ^[d] → ℝ} {pbar ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    (hLip : LipschitzWith L (fun p : ℝ^[d] × ℝ^[d] ↦ P p.1 p.2 • (p.2 - p.1)))
    (hkd : ContinuousOn kd (Icc t₀ T)) (hko : ContinuousOn ko (Icc t₀ T)) (v₀ : Fin N → ℝ^[d]) :
    ∃ v w : ℝ → Fin N → ℝ^[d], IsMicroOpenLoopSol P pbar ν kd ko t₀ T v₀ v w := by
  obtain ⟨w, hw⟩ := exists_isMicroClosedLoopSol (P := fun _ _ ↦ pbar) (ν := ν)
    (lipschitzWith_linearPairTerm d pbar) hkd hko v₀
  obtain ⟨hw_c, hw0, hw_d⟩ := isMicroClosedLoopSol_iff.mp hw
  obtain ⟨v, hv_c, hv0, hv_d⟩ := exists_forced_nonlinearDrift_sol hLip hkd hko hw_c v₀
  refine ⟨v, w, isMicroOpenLoopSol_iff.mpr ⟨hv_c, hw_c, hv0, hw0, fun t ht i ↦ ⟨hv_d t ht i, ?_⟩⟩⟩
  simpa only [nonlinearDrift_apply] using hw_d t ht i
/-- Global existence of microscopic inexact open-loop trajectories on `[t₀, T]`. -/
theorem exists_isMicroInexactOpenLoopSol {d N : ℕ} {L : ℝ≥0} {P : ℝ^[d] → ℝ^[d] → ℝ} {ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    (hLip : LipschitzWith L (fun p : ℝ^[d] × ℝ^[d] ↦ P p.1 p.2 • (p.2 - p.1)))
    (hkd : ContinuousOn kd (Icc t₀ T)) (hko : ContinuousOn ko (Icc t₀ T)) (v₀ : Fin N → ℝ^[d]) :
    ∃ v : ℝ → Fin N → ℝ^[d], IsMicroInexactOpenLoopSol P ν kd ko t₀ T v₀ v :=
  let ⟨v, hv⟩ := exists_forced_nonlinearDrift_sol hLip hkd hko continuousOn_const v₀
  ⟨v, isMicroInexactOpenLoopSol_iff.mpr hv⟩
/-- Global existence of second-order trajectories on `[t₀, T]` for constant kernel `pbar`. -/
theorem exists_isSecondOrderMicroSol_constKernel {d N : ℕ} {pbar t₀ T : ℝ}
    {u : ℝ → Fin N → ℝ^[d]} (hu : ContinuousOn u (Icc t₀ T)) (x₀ v₀ : Fin N → ℝ^[d]) :
    ∃ x v : ℝ → Fin N → ℝ^[d], IsSecondOrderMicroSol (fun _ _ ↦ pbar) t₀ T x₀ v₀ x v u := by
  obtain ⟨v, hv_c, hv0, hv_d⟩ := exists_solution_on_Icc
    (f := fun t w i ↦ nonlinearDrift (fun _ _ ↦ pbar) w i + u t i)
    (L := fun _ ↦ ((2 * |pbar|).toNNReal : ℝ)) continuousOn_const
    (fun _ ↦ continuousOn_pi.mpr fun i ↦
      continuousOn_const.fun_add ((continuous_apply i).comp_continuousOn hu))
    (fun t _ w₁ w₂ ↦ by
      have hd : (fun i ↦ nonlinearDrift (fun _ _ ↦ pbar) w₁ i + u t i) -
          (fun i ↦ nonlinearDrift (fun _ _ ↦ pbar) w₂ i + u t i) =
          nonlinearDrift (fun _ _ ↦ pbar) w₁ - nonlinearDrift (fun _ _ ↦ pbar) w₂ := by ext; simp
      rw [hd]; exact norm_nonlinearDrift_sub_le (P := fun _ _ ↦ pbar)
        (lipschitzWith_linearPairTerm d pbar) w₁ w₂) v₀
  obtain ⟨x, hx_c, hx0, hx_d⟩ := exists_solution_on_Icc (f := fun t _ ↦ v t) (L := fun _ ↦ 0)
    continuousOn_const (fun _ ↦ hv_c) (fun _ _ _ _ ↦ by simp) x₀
  exact ⟨x, v, isSecondOrderMicroSol_iff.mpr ⟨hx_c, hv_c, hx0, hv0, fun t ht i ↦
    ⟨hasDerivAt_apply_pi (hx_d t ht) i,
      by simpa only [nonlinearDrift_apply] using hasDerivAt_apply_pi (hv_d t ht) i⟩⟩⟩

/-! ## 2. Mean-Field ($N \to \infty$) Riccati System, Closed-Form Profiles, and Scaling Limits -/

private lemma tendsto_inv_natCast_zero : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
/-- Large-population limit `α(N) = (N - 1) / N → 1` as `N → ∞`. -/
theorem riccatiScaleAlpha_tendsto_one : Tendsto riccatiScaleAlpha atTop (𝓝 1) := by
  have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (N : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_natCast_zero
  refine hlim.congr' ((eventually_ne_atTop 0).mono fun N hN ↦ ?_)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [riccatiScaleAlpha_apply, sub_div, div_self hN']
/-- Large-population limit `a^N = (kd - ko / N) / ν → kd / ν` as `N → ∞`. -/
theorem tendsto_scaledFeedbackGainA (ν kd ko : ℝ) :
    Tendsto (fun N : ℕ ↦ (kd - ko / (N : ℝ)) / ν) atTop (𝓝 (kd / ν)) := by
  simpa [div_eq_mul_inv] using
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_natCast_zero)).mul
      tendsto_const_nhds
/-- Convergence of the $N$-scaled diagonal Riccati ODE right-hand side as `N → ∞`. -/
theorem tendsto_scaledRiccatiRHS_kd (pbar ν kd ko : ℝ) :
    Tendsto (fun N : ℕ ↦ -(-2 * pbar * riccatiScaleAlpha N * (kd - ko / (N : ℝ)) -
      ν⁻¹ * (kd ^ 2 + riccatiScaleAlpha N / (N : ℝ) * ko ^ 2) + 1)) atTop
      (𝓝 (2 * pbar * kd + kd ^ 2 / ν - 1)) := by
  have h1 : Tendsto (fun N : ℕ ↦ kd - ko * (N : ℝ)⁻¹) atTop (𝓝 kd) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_natCast_zero)
  have h2 : Tendsto (fun N : ℕ ↦ riccatiScaleAlpha N * (N : ℝ)⁻¹ * ko ^ 2) atTop (𝓝 0) := by
    simpa using (riccatiScaleAlpha_tendsto_one.mul tendsto_inv_natCast_zero).mul tendsto_const_nhds
  have hmain := ((((tendsto_const_nhds (x := -2 * pbar)).mul riccatiScaleAlpha_tendsto_one).mul
    h1).sub ((tendsto_const_nhds (x := ν⁻¹)).mul ((tendsto_const_nhds (x := kd ^ 2)).add h2))).add
    (tendsto_const_nhds (x := (1 : ℝ))) |>.neg
  have heq : -(-2 * pbar * 1 * kd - ν⁻¹ * (kd ^ 2 + 0) + 1) = 2 * pbar * kd + kd ^ 2 / ν - 1 := by
    ring
  exact heq ▸ hmain.congr' (Eventually.of_forall fun _ ↦ by ring)
/-- Convergence of the $N$-scaled off-diagonal Riccati ODE right-hand side as `N → ∞`. -/
theorem tendsto_scaledRiccatiRHS_ko (pbar ν kd ko : ℝ) :
    Tendsto (fun N : ℕ ↦ -(2 * pbar * (kd - ko / (N : ℝ)) -
      ν⁻¹ * (2 * kd * ko + riccatiScaleAlpha N * ko ^ 2 - (N : ℝ)⁻¹ * ko ^ 2))) atTop
      (𝓝 (-2 * pbar * kd + ko / ν * (2 * kd + ko))) := by
  have h1 : Tendsto (fun N : ℕ ↦ kd - ko * (N : ℝ)⁻¹) atTop (𝓝 kd) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_natCast_zero)
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ko ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_inv_natCast_zero.mul tendsto_const_nhds
  have hmain := ((tendsto_const_nhds (x := 2 * pbar).mul h1).sub
    (tendsto_const_nhds (x := ν⁻¹).mul ((tendsto_const_nhds (x := 2 * kd * ko).add
      (riccatiScaleAlpha_tendsto_one.mul (tendsto_const_nhds (x := ko ^ 2)))).sub h2))).neg
  have heq : -(2 * pbar * kd - ν⁻¹ * (2 * kd * ko + 1 * ko ^ 2 - 0)) =
      -2 * pbar * kd + ko / ν * (2 * kd + ko) := by ring
  exact heq ▸ hmain.congr' (Eventually.of_forall fun _ ↦ by ring)

/-- Mean-field ($N \to \infty$) Riccati ODE system on `[0, T]` with terminal condition `0`. -/
def IsMeanFieldRiccatiSol (pbar ν T : ℝ) (kd ko : ℝ → ℝ) : Prop :=
  ContinuousOn kd (Icc 0 T) ∧ ContinuousOn ko (Icc 0 T) ∧ kd T = 0 ∧ ko T = 0 ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt kd (2 * pbar * kd t + kd t ^ 2 / ν - 1) t ∧
      HasDerivAt ko (-2 * pbar * kd t + ko t / ν * (2 * kd t + ko t)) t
/-- Defining equality for `IsMeanFieldRiccatiSol`. -/
theorem isMeanFieldRiccatiSol_def (pbar ν T : ℝ) (kd ko : ℝ → ℝ) :
    IsMeanFieldRiccatiSol pbar ν T kd ko = (ContinuousOn kd (Icc 0 T) ∧
      ContinuousOn ko (Icc 0 T) ∧ kd T = 0 ∧ ko T = 0 ∧ ∀ t ∈ Ioo 0 T,
        HasDerivAt kd (2 * pbar * kd t + kd t ^ 2 / ν - 1) t ∧
        HasDerivAt ko (-2 * pbar * kd t + ko t / ν * (2 * kd t + ko t)) t) := by rfl
/-- Characterization of `IsMeanFieldRiccatiSol`. -/
@[simp, grind =] theorem isMeanFieldRiccatiSol_iff {pbar ν T : ℝ} {kd ko : ℝ → ℝ} :
    IsMeanFieldRiccatiSol pbar ν T kd ko ↔ ContinuousOn kd (Icc 0 T) ∧
      ContinuousOn ko (Icc 0 T) ∧ kd T = 0 ∧ ko T = 0 ∧ ∀ t ∈ Ioo 0 T,
        HasDerivAt kd (2 * pbar * kd t + kd t ^ 2 / ν - 1) t ∧
        HasDerivAt ko (-2 * pbar * kd t + ko t / ν * (2 * kd t + ko t)) t := by rfl
/-- `(meanFieldKd pbar ν T, meanFieldKo pbar ν T)` solves `IsMeanFieldRiccatiSol pbar ν T`. -/
theorem isMeanFieldRiccatiSol_meanFieldKd_meanFieldKo {pbar ν T : ℝ} (hν : 0 < ν) :
    IsMeanFieldRiccatiSol pbar ν T (meanFieldKd pbar ν T) (meanFieldKo pbar ν T) :=
  isMeanFieldRiccatiSol_iff.mpr ⟨(contDiff_meanFieldKd hν T).continuous.continuousOn,
    (contDiff_meanFieldKo hν T).continuous.continuousOn, meanFieldKd_self pbar ν T,
    meanFieldKo_self pbar ν T,
    fun t _ ↦ ⟨hasDerivAt_meanFieldKd hν T t, hasDerivAt_meanFieldKo hν T t⟩⟩
/-- Uniqueness of `IsMeanFieldRiccatiSol` on `[0, T]` when `0 < ν`. -/
theorem IsMeanFieldRiccatiSol.eqOn_meanFieldKd_meanFieldKo {pbar ν T : ℝ} {kd ko : ℝ → ℝ}
    (hν : 0 < ν) (h : IsMeanFieldRiccatiSol pbar ν T kd ko) :
    EqOn kd (meanFieldKd pbar ν T) (Icc 0 T) ∧ EqOn ko (meanFieldKo pbar ν T) (Icc 0 T) := by
  rw [isMeanFieldRiccatiSol_iff] at h
  have hkd_c : ContinuousOn (meanFieldKd pbar ν T) (Icc 0 T) :=
    (contDiff_meanFieldKd hν T).continuous.continuousOn
  have hko_c : ContinuousOn (meanFieldKo pbar ν T) (Icc 0 T) :=
    (contDiff_meanFieldKo hν T).continuous.continuousOn
  have hkd_eq : EqOn kd (meanFieldKd pbar ν T) (Icc 0 T) := fun t ht ↦
    sub_eq_zero.mp <| eqOn_Icc_of_hasDerivAt_mul_of_eq_right
      (Δ := fun r ↦ kd r - meanFieldKd pbar ν T r)
      (q := fun r ↦ 2 * pbar + (kd r + meanFieldKd pbar ν T r) / ν)
      (h.1.sub hkd_c) (continuousOn_const.fun_add ((h.1.fun_add hkd_c).div_const ν))
      (by simp [h.2.2.1])
      (fun r hr ↦ ((h.2.2.2.2 r hr).1.sub (hasDerivAt_meanFieldKd hν T r)).congr_deriv
        (by field_simp [hν.ne']; ring)) ht
  exact ⟨hkd_eq, fun t ht ↦ sub_eq_zero.mp <| eqOn_Icc_of_hasDerivAt_mul_of_eq_right
    (Δ := fun r ↦ ko r - meanFieldKo pbar ν T r)
    (q := fun r ↦ (2 * meanFieldKd pbar ν T r + ko r + meanFieldKo pbar ν T r) / ν)
    (h.2.1.sub hko_c)
    ((((continuousOn_const.fun_mul hkd_c).fun_add h.2.1).fun_add hko_c).div_const ν)
    (by simp [h.2.2.2.1])
    (fun r hr ↦ ((h.2.2.2.2 r hr).2.sub (hasDerivAt_meanFieldKo hν T r)).congr_deriv (by
      rw [hkd_eq (Ioo_subset_Icc_self hr)]; field_simp [hν.ne']; ring)) ht⟩
/-- Sum identity and positivity of `kd` for every solution of `IsMeanFieldRiccatiSol` (`0 < ν`). -/
theorem IsMeanFieldRiccatiSol.sum_and_kd_pos {pbar ν T : ℝ} {kd ko : ℝ → ℝ}
    (hν : 0 < ν) (h : IsMeanFieldRiccatiSol pbar ν T kd ko) :
    (∀ t ∈ Icc 0 T, kd t + ko t = riccatiSumProfile ν T t) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ kd t) ∧ (∀ t ∈ Ico 0 T, 0 < kd t) := by
  obtain ⟨hkd, hko⟩ := h.eqOn_meanFieldKd_meanFieldKo hν
  exact ⟨fun t ht ↦ by rw [hkd ht, hko ht, meanFieldKo_apply, add_sub_cancel],
    fun t ht ↦ hkd ht ▸ meanFieldKd_nonneg hν ht.2,
    fun t ht ↦ hkd (Ico_subset_Icc_self ht) ▸ meanFieldKd_pos hν ht.2⟩

/-! ## 3. Variance-Bound Envelopes and Positivity Properties -/

/-- Linearized variance damping factor `β(t₀, t)`. -/
noncomputable def riccatiBeta (pbar ν : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  exp (-pbar * (t - t₀) - ν⁻¹ * ∫ r in t₀..t, kd r)
/-- Defining equality for `riccatiBeta`. -/
theorem riccatiBeta_def (pbar ν : ℝ) (kd : ℝ → ℝ) :
    riccatiBeta pbar ν kd = fun t₀ t ↦ exp (-pbar * (t - t₀) - ν⁻¹ * ∫ r in t₀..t, kd r) := by rfl
/-- Evaluation of `riccatiBeta`. -/
@[simp, grind =] theorem riccatiBeta_apply (pbar ν : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) :
    riccatiBeta pbar ν kd t₀ t = exp (-pbar * (t - t₀) - ν⁻¹ * ∫ r in t₀..t, kd r) := by rfl
/-- Initial value `riccatiBeta pbar ν kd t₀ t₀ = 1`. -/
theorem riccatiBeta_self (pbar ν) (kd) (t₀) : riccatiBeta pbar ν kd t₀ t₀ = 1 := by
  simp [riccatiBeta_apply]
/-- Strict positivity of `riccatiBeta`. -/
theorem riccatiBeta_pos (pbar ν) (kd) (t₀ t) : 0 < riccatiBeta pbar ν kd t₀ t := exp_pos _
/-- Nonnegativity of `riccatiBeta`. -/
theorem riccatiBeta_nonneg (pbar ν) (kd) (t₀ t) : 0 ≤ riccatiBeta pbar ν kd t₀ t := (exp_pos _).le
/-- Open-loop positive exponential Riccati envelope `B⁺_c(t₀, t)`. -/
noncomputable def riccatiEnvelopeBPlus (pbar ν c : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ν⁻¹ * ∫ s in t₀..t, riccatiBeta pbar ν kd t₀ s * kd s * exp (c * (s - t₀))
/-- Defining equality for `riccatiEnvelopeBPlus`. -/
theorem riccatiEnvelopeBPlus_def (pbar ν c : ℝ) (kd : ℝ → ℝ) : riccatiEnvelopeBPlus pbar ν c kd =
    fun t₀ t ↦ ν⁻¹ * ∫ s in t₀..t, riccatiBeta pbar ν kd t₀ s * kd s * exp (c * (s - t₀)) := by rfl
/-- Evaluation of `riccatiEnvelopeBPlus`. -/
@[simp, grind =] theorem riccatiEnvelopeBPlus_apply (pbar ν c : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) :
    riccatiEnvelopeBPlus pbar ν c kd t₀ t =
      ν⁻¹ * ∫ s in t₀..t, riccatiBeta pbar ν kd t₀ s * kd s * exp (c * (s - t₀)) := by rfl
/-- Initial value `riccatiEnvelopeBPlus pbar ν c kd t₀ t₀ = 0`. -/
theorem riccatiEnvelopeBPlus_self (pbar ν c) (kd) (t₀) :
    riccatiEnvelopeBPlus pbar ν c kd t₀ t₀ = 0 := by simp [riccatiEnvelopeBPlus_apply]
/-- Nonnegativity of `riccatiEnvelopeBPlus` when `0 < ν`, `t₀ ≤ t`, and `0 ≤ kd` on `[t₀, t]`. -/
theorem riccatiEnvelopeBPlus_nonneg {pbar ν c t₀ t : ℝ} {kd : ℝ → ℝ} (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Icc t₀ t, 0 ≤ kd s) : 0 ≤ riccatiEnvelopeBPlus pbar ν c kd t₀ t :=
  mul_nonneg (inv_nonneg.mpr hν.le) <| intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (mul_nonneg (riccatiBeta_nonneg pbar ν kd t₀ s) (hkd s hs)) (exp_pos _).le
/-- Open-loop negative exponential Riccati envelope `B⁻_c(t₀, t)`. -/
noncomputable def riccatiEnvelopeBMinus (pbar ν c : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ν⁻¹ * ∫ s in t₀..t, riccatiBeta pbar ν kd t₀ s * kd s * exp (-c * (s - t₀))
/-- Defining equality for `riccatiEnvelopeBMinus`. -/
theorem riccatiEnvelopeBMinus_def (pbar ν c) (kd) : riccatiEnvelopeBMinus pbar ν c kd =
    fun t₀ t ↦ ν⁻¹ * ∫ s in t₀..t, riccatiBeta pbar ν kd t₀ s * kd s * exp (-c * (s - t₀)) := by rfl
/-- Evaluation of `riccatiEnvelopeBMinus`. -/
@[simp, grind =] theorem riccatiEnvelopeBMinus_apply (pbar ν c : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) :
    riccatiEnvelopeBMinus pbar ν c kd t₀ t =
      ν⁻¹ * ∫ s in t₀..t, riccatiBeta pbar ν kd t₀ s * kd s * exp (-c * (s - t₀)) := by rfl
/-- Initial value `riccatiEnvelopeBMinus pbar ν c kd t₀ t₀ = 0`. -/
theorem riccatiEnvelopeBMinus_self (pbar ν c) (kd) (t₀) :
    riccatiEnvelopeBMinus pbar ν c kd t₀ t₀ = 0 := by simp [riccatiEnvelopeBMinus_apply]
/-- Nonnegativity of `riccatiEnvelopeBMinus` when `0 < ν`, `t₀ ≤ t`, and `0 ≤ kd` on `[t₀, t]`. -/
theorem riccatiEnvelopeBMinus_nonneg {pbar ν c t₀ t : ℝ} {kd : ℝ → ℝ} (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Icc t₀ t, 0 ≤ kd s) : 0 ≤ riccatiEnvelopeBMinus pbar ν c kd t₀ t :=
  mul_nonneg (inv_nonneg.mpr hν.le) <| intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (mul_nonneg (riccatiBeta_nonneg pbar ν kd t₀ s) (hkd s hs)) (exp_pos _).le
/-- Inexact open-loop positive exponential Riccati envelope (`β ≡ 1`). -/
noncomputable def inexactEnvelopeBPlus (ν c : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ν⁻¹ * ∫ s in t₀..t, kd s * exp (c * (s - t₀))
/-- Defining equality for `inexactEnvelopeBPlus`. -/
theorem inexactEnvelopeBPlus_def (ν c : ℝ) (kd : ℝ → ℝ) :
    inexactEnvelopeBPlus ν c kd = fun t₀ t ↦ ν⁻¹ * ∫ s in t₀..t, kd s * exp (c * (s - t₀)) := by rfl
/-- Evaluation of `inexactEnvelopeBPlus`. -/
@[simp, grind =] theorem inexactEnvelopeBPlus_apply (ν c : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) :
    inexactEnvelopeBPlus ν c kd t₀ t = ν⁻¹ * ∫ s in t₀..t, kd s * exp (c * (s - t₀)) := by rfl
/-- Initial value `inexactEnvelopeBPlus ν c kd t₀ t₀ = 0`. -/
theorem inexactEnvelopeBPlus_self (ν c) (kd) (t₀) :
    inexactEnvelopeBPlus ν c kd t₀ t₀ = 0 := by simp [inexactEnvelopeBPlus_apply]
/-- Nonnegativity of `inexactEnvelopeBPlus` when `0 < ν`, `t₀ ≤ t`, and `0 ≤ kd` on `[t₀, t]`. -/
theorem inexactEnvelopeBPlus_nonneg {ν c t₀ t : ℝ} {kd : ℝ → ℝ} (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Icc t₀ t, 0 ≤ kd s) : 0 ≤ inexactEnvelopeBPlus ν c kd t₀ t :=
  mul_nonneg (inv_nonneg.mpr hν.le) <| intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (hkd s hs) (exp_pos _).le
/-- Inexact open-loop negative exponential Riccati envelope (`β ≡ 1`). -/
noncomputable def inexactEnvelopeBMinus (ν c : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ν⁻¹ * ∫ s in t₀..t, kd s * exp (-c * (s - t₀))
/-- Defining equality for `inexactEnvelopeBMinus`. -/
theorem inexactEnvelopeBMinus_def (ν c) (kd) : inexactEnvelopeBMinus ν c kd =
    fun t₀ t ↦ ν⁻¹ * ∫ s in t₀..t, kd s * exp (-c * (s - t₀)) := by rfl
/-- Evaluation of `inexactEnvelopeBMinus`. -/
@[simp, grind =] theorem inexactEnvelopeBMinus_apply (ν c : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) :
    inexactEnvelopeBMinus ν c kd t₀ t = ν⁻¹ * ∫ s in t₀..t, kd s * exp (-c * (s - t₀)) := by rfl
/-- Initial value `inexactEnvelopeBMinus ν c kd t₀ t₀ = 0`. -/
theorem inexactEnvelopeBMinus_self (ν c) (kd) (t₀) :
    inexactEnvelopeBMinus ν c kd t₀ t₀ = 0 := by simp [inexactEnvelopeBMinus_apply]
/-- Nonnegativity of `inexactEnvelopeBMinus` when `0 < ν`, `t₀ ≤ t`, and `0 ≤ kd` on `[t₀, t]`. -/
theorem inexactEnvelopeBMinus_nonneg {ν c t₀ t : ℝ} {kd : ℝ → ℝ} (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Icc t₀ t, 0 ≤ kd s) : 0 ≤ inexactEnvelopeBMinus ν c kd t₀ t :=
  mul_nonneg (inv_nonneg.mpr hν.le) <| intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (hkd s hs) (exp_pos _).le
/-- Closed-loop variance damping factor `C_ν(t₀, t) = exp(-(2 / ν) * ∫_{t₀}^t kd(s) ds)`. -/
noncomputable def closedLoopFactorC (ν : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  exp (-(2 / ν) * ∫ s in t₀..t, kd s)
/-- Defining equality for `closedLoopFactorC`. -/
theorem closedLoopFactorC_def (ν : ℝ) (kd : ℝ → ℝ) :
    closedLoopFactorC ν kd = fun t₀ t ↦ exp (-(2 / ν) * ∫ s in t₀..t, kd s) := by rfl
/-- Evaluation of `closedLoopFactorC`. -/
@[simp, grind =] theorem closedLoopFactorC_apply (ν : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) :
    closedLoopFactorC ν kd t₀ t = exp (-(2 / ν) * ∫ s in t₀..t, kd s) := by rfl
/-- Initial value `closedLoopFactorC ν kd t₀ t₀ = 1`. -/
theorem closedLoopFactorC_self (ν) (kd) (t₀) : closedLoopFactorC ν kd t₀ t₀ = 1 := by
  simp [closedLoopFactorC_apply]
/-- Strict positivity of `closedLoopFactorC`. -/
theorem closedLoopFactorC_pos (ν) (kd) (t₀ t) : 0 < closedLoopFactorC ν kd t₀ t := exp_pos _
/-- Nonnegativity of `closedLoopFactorC`. -/
theorem closedLoopFactorC_nonneg (ν) (kd) (t₀ t) : 0 ≤ closedLoopFactorC ν kd t₀ t := (exp_pos _).le
/-- Contraction bound `closedLoopFactorC ν kd t₀ t ≤ 1` when `0 < ν`, `t₀ ≤ t`, and `0 ≤ kd`. -/
theorem closedLoopFactorC_le_one {ν t₀ t : ℝ} {kd : ℝ → ℝ} (hν : 0 < ν) (ht : t₀ ≤ t)
    (hkd : ∀ s ∈ Icc t₀ t, 0 ≤ kd s) : closedLoopFactorC ν kd t₀ t ≤ 1 := by
  rw [closedLoopFactorC_apply, exp_le_one_iff, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (div_nonneg zero_le_two hν.le)
    (intervalIntegral.integral_nonneg ht hkd))

end Papers.arxiv_2101_01970
