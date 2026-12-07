module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Esquivel, Arun Prakash, Guang Lin,
   "Flow-driven spectral chaos (FSC) method for long-time integration of second-order stochastic
   dynamical systems", arXiv:2105.10544, https://arxiv.org/abs/2105.10544, DOI:
   https://doi.org/10.1016/j.cam.2021.113674. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10544.FunctionSpaces
public import Papers.arxiv_2105_10544.MonteCarloSampling

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-!
# Enriched Stochastic Flow Maps and Dimension-Independent Subspace Bounds

Formalizes Sections 5.1--5.3 and Appendix A (Table 1) of Esquivel, Prakash, and Lin
(`arXiv:2105.10544v2`): standard-form acceleration laws, the order-`M` stochastic flow map and
quantitative `O(|h|^{M+1})` Taylor remainder bounds on `[a, b]` and in `Lp ℝ 2 μ`, higher total
time derivatives along second-order ODE solutions (counterexamples and exact state-affine and
nonlinear chain-rule formulas), the order-`M` enriched stochastic flow map, and the
dimension-independent rank bound `finrank ≤ M + 3` of the flow-driven spectral chaos (FSC) subspace
contrasted against `d`-variate total-degree polynomial chaos.

## Main declarations

* **Flow map & Taylor bounds**: `Papers.arxiv_2105_10544.stdAccelerationRhs`,
  `Papers.arxiv_2105_10544.SatisfiesStochasticIVP.acceleration_eq_stdAccelerationRhs`,
  `Papers.arxiv_2105_10544.stochasticFlowDisp`, `Papers.arxiv_2105_10544.stochasticFlowVel`,
  `Papers.arxiv_2105_10544.stochasticFlowMap`,
  `Papers.arxiv_2105_10544.deriv_stochasticFlowDisp`,
  `Papers.arxiv_2105_10544.hasDerivAt_stochasticFlowDisp`,
  `Papers.arxiv_2105_10544.stochasticFlowMap_four`,
  `Papers.arxiv_2105_10544.norm_sub_taylor_sum_le`,
  `Papers.arxiv_2105_10544.abs_sub_taylor_sum_le`,
  `Papers.arxiv_2105_10544.norm_sub_stochasticFlowDisp_le`,
  `Papers.arxiv_2105_10544.norm_sub_stochasticFlowVel_le`,
  `Papers.arxiv_2105_10544.norm_toLp_sub_stochasticFlowDisp_le`.
* **Higher jets, counterexamples & repairs**:
  `Papers.arxiv_2105_10544.iteratedDeriv_three_eq_totalDeriv1`,
  `Papers.arxiv_2105_10544.paperJet4`,
  `Papers.arxiv_2105_10544.paperJet5`, `Papers.arxiv_2105_10544.paperAutoJet3`,
  `Papers.arxiv_2105_10544.paperAutoJet4`, `Papers.arxiv_2105_10544.paperAutoJet5`,
  `Papers.arxiv_2105_10544.exactNonlinearJet4`, `Papers.arxiv_2105_10544.exactNonlinearJet5`,
  `Papers.arxiv_2105_10544.iteratedDeriv_four_eq_exactNonlinearJet4`,
  `Papers.arxiv_2105_10544.iteratedDeriv_five_eq_exactNonlinearJet5`,
  `Papers.arxiv_2105_10544.exactNonlinearJet4_duffing`,
  `Papers.arxiv_2105_10544.iteratedDeriv_four_eq_paperJet4_of_stateAffine`,
  `Papers.arxiv_2105_10544.iteratedDeriv_five_eq_paperJet5_of_stateAffine`,
  `Papers.arxiv_2105_10544.iteratedDeriv_eq_paperAutoJet_of_autonomousLinear`,
  `Papers.arxiv_2105_10544.invLinearResponse`,
  `Papers.arxiv_2105_10544.satisfiesStochasticIVP_invLinearResponse`,
  `Papers.arxiv_2105_10544.ae_iteratedDeriv_invLinearResponse_ne_paperJet`,
  `Papers.arxiv_2105_10544.duffingAccelAuto`, `Papers.arxiv_2105_10544.duffingProductMeasure`,
  `Papers.arxiv_2105_10544.ae_iteratedDeriv_four_ne_paperAutoJet4_duffingProductMeasure`.
* **Enriched flow map & FSC dimension bounds**: `Papers.arxiv_2105_10544.enrichedFlowMap`,
  `Papers.arxiv_2105_10544.enrichedFlowMap_zero_step`,
  `Papers.arxiv_2105_10544.fscFlowSubspace`,
  `Papers.arxiv_2105_10544.stochasticFlowDisp_mem_fscFlowSubspace`,
  `Papers.arxiv_2105_10544.stochasticFlowVel_mem_fscFlowSubspace`,
  `Papers.arxiv_2105_10544.finrank_fscFlowSubspace_le`,
  `Papers.arxiv_2105_10544.exists_finrank_fscFlowSubspace_eq`,
  `Papers.arxiv_2105_10544.fsc_flowSubspace_dimension_independent`,
  `Papers.arxiv_2105_10544.totalDegreeChaosDim`,
  `Papers.arxiv_2105_10544.tendsto_totalDegreeChaosDim_atTop`,
  `Papers.arxiv_2105_10544.eventually_finrank_fscFlowSubspace_lt_totalDegreeChaosDim`.

## Source correspondence

* `body1.tex`: Section 5.1 (`\label{sec1FSCMet}`, `\tag{\ref{eq1FSCMet1045}*}`); Section 5.2
  (`(12)`--`(13)`, lines 301--322, 375--376); Section 5.3; Section 6.3.
* `appendix1.tex`: Appendix A (`\label{appsec1RanBasTimInt}`, line 42).

## Formalization Notes

In Section 5.1 (`body1.tex`, lines 284--285 and 297), `\eqref{eq1FSCMet1045}b`,
`\eqref{eq1FSCMet1045}c`, and `\tag{\ref{eq1FSCMet1045}*}` apply only $\partial_t$ rather than
$\mathrm{D}_t = \partial_t + \dot{u}\,\partial_u + \ddot{u}\,\partial_{\dot{u}}$ to
$\partial_u \mathscr{f}$ and $\partial_{\dot{u}} \mathscr{f}$. Those formulas hold verbatim for
state-affine laws $\mathscr{f}(t, u, \dot{u}) = a(t) + b(t) u + c(t) \dot{u}$, while general smooth
nonlinear laws require the higher state-derivative terms in
`Papers.arxiv_2105_10544.exactNonlinearJet4`
and `Papers.arxiv_2105_10544.exactNonlinearJet5` (matching Appendix A, Table 1, line 42).
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ContDiff Topology

open ProbabilityTheory

namespace Papers.arxiv_2105_10544

/-! ### 1. Standard-Form Acceleration Law and Order-`M` Stochastic Flow Map -/

section StochasticFlowMap

/-- Standard-form noisy non-autonomous acceleration law `(p(t, ξ) - Fop(t, ξ, s)) / m(t, ξ)`. -/
noncomputable def stdAccelerationRhs {Ξ : Type*} (p m : ℝ → Ξ → ℝ)
    (Fop : ℝ → Ξ → ℝ × ℝ → ℝ) : ℝ → Ξ → ℝ × ℝ → ℝ := fun t xi s ↦ (p t xi - Fop t xi s) / m t xi
theorem stdAccelerationRhs_def {Ξ : Type*} (p m : ℝ → Ξ → ℝ) (Fop : ℝ → Ξ → ℝ × ℝ → ℝ) :
    stdAccelerationRhs p m Fop = fun t xi s ↦ (p t xi - Fop t xi s) / m t xi := rfl
@[simp, grind =]
theorem stdAccelerationRhs_apply {Ξ : Type*} (p m : ℝ → Ξ → ℝ) (Fop : ℝ → Ξ → ℝ × ℝ → ℝ)
    (t : ℝ) (xi : Ξ) (s : ℝ × ℝ) :
    stdAccelerationRhs p m Fop t xi s = (p t xi - Fop t xi s) / m t xi := rfl
/-- Bridge from `SatisfiesStochasticIVP` to `stdAccelerationRhs` along `(u(t, ξ), ∂_t u(t, ξ))`. -/
theorem SatisfiesStochasticIVP.acceleration_eq_stdAccelerationRhs {Ξ : Type*} [MeasurableSpace Ξ]
    {T : ℝ} {μ : Measure Ξ} {u m p : ℝ → Ξ → ℝ} {Fop : ℝ → Ξ → ℝ × ℝ → ℝ} {u₀ v₀ : Ξ → ℝ}
    (h : SatisfiesStochasticIVP T μ u m
      (fun t xi ↦ Fop t xi (u t xi, derivWithin (fun r ↦ u r xi) (temporalInterval T) t)) p u₀ v₀) :
    ∀ᵐ xi ∂μ, ∀ t ∈ temporalInterval T,
      derivWithin (fun s ↦ derivWithin (fun r ↦ u r xi) (temporalInterval T) s)
          (temporalInterval T) t =
        stdAccelerationRhs p m Fop t xi
          (u t xi, derivWithin (fun r ↦ u r xi) (temporalInterval T) t) := by
  filter_upwards [h.acceleration_eq] with xi hxi t ht
  simpa only [stochasticModelInput_zero, stochasticModelInput_one, stochasticModelInput_two,
    stdAccelerationRhs_apply] using hxi t ht

variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}

/-- Displacement component `∑_{j=0}^M (h^j / j!) • ŝ_j` of the order-`M` stochastic flow map. -/
noncomputable def stochasticFlowDisp (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ∑ j : Fin (M + 1), (h ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • ŝ j.castSucc
theorem stochasticFlowDisp_def (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    stochasticFlowDisp M h ŝ =
      ∑ j : Fin (M + 1), (h ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • ŝ j.castSucc := rfl
/-- Velocity component `∑_{j=0}^M (h^j / j!) • ŝ_{j+1}` of the order-`M` stochastic flow map. -/
noncomputable def stochasticFlowVel (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ∑ j : Fin (M + 1), (h ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • ŝ j.succ
theorem stochasticFlowVel_def (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    stochasticFlowVel M h ŝ =
      ∑ j : Fin (M + 1), (h ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • ŝ j.succ := rfl
/-- Bundled order-`M` stochastic flow map `φ(M)(h, ŝ)` in `Lp ℝ 2 μ × Lp ℝ 2 μ`. -/
noncomputable def stochasticFlowMap (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    Lp ℝ 2 μ × Lp ℝ 2 μ := (stochasticFlowDisp M h ŝ, stochasticFlowVel M h ŝ)
theorem stochasticFlowMap_def (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    stochasticFlowMap M h ŝ = (stochasticFlowDisp M h ŝ, stochasticFlowVel M h ŝ) := rfl
@[simp, grind =]
theorem stochasticFlowMap_fst (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    (stochasticFlowMap M h ŝ).1 = stochasticFlowDisp M h ŝ := rfl
@[simp, grind =]
theorem stochasticFlowMap_snd (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    (stochasticFlowMap M h ŝ).2 = stochasticFlowVel M h ŝ := rfl
@[simp, grind =]
theorem stochasticFlowDisp_zero (M : ℕ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    stochasticFlowDisp M 0 ŝ = ŝ 0 := by
  rw [stochasticFlowDisp_def, Fin.sum_univ_succ]
  simp [Nat.factorial_zero, zero_pow (Nat.succ_ne_zero _)]
@[simp, grind =]
theorem stochasticFlowVel_zero (M : ℕ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    stochasticFlowVel M 0 ŝ = ŝ 1 := by
  rw [stochasticFlowVel_def, Fin.sum_univ_succ]
  have h1 : ((0 : Fin (M + 1)).succ : Fin (M + 2)) = 1 := by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < M + 2)]
  simp [h1, Nat.factorial_zero, zero_pow (Nat.succ_ne_zero _)]
@[simp, grind =]
theorem stochasticFlowMap_zero (M : ℕ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    stochasticFlowMap M 0 ŝ = (ŝ 0, ŝ 1) := by
  rw [stochasticFlowMap_def, stochasticFlowDisp_zero, stochasticFlowVel_zero]

private lemma hasDerivAt_stochasticFlowDisp_sub (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    HasDerivAt (fun r ↦ stochasticFlowDisp M r ŝ)
      (stochasticFlowVel M h ŝ - (h ^ M / (M.factorial : ℝ)) • ŝ (Fin.last (M + 1))) h := by
  simp_rw [stochasticFlowDisp_def]
  refine (HasDerivAt.fun_sum fun (j : Fin (M + 1)) _ ↦
    ((hasDerivAt_pow (j : ℕ) h).div_const ((j : ℕ).factorial : ℝ)).smul_const
      (ŝ j.castSucc)).congr_deriv ?_
  rw [Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, zero_smul, zero_add]
  have hsum : ∑ i : Fin M, (((i.succ : Fin (M + 1)) : ℕ) * h ^ (((i.succ : Fin (M + 1)) : ℕ) - 1) /
      (((i.succ : Fin (M + 1)) : ℕ).factorial : ℝ)) • ŝ i.succ.castSucc =
      ∑ i : Fin M, (h ^ (i : ℕ) / ((i : ℕ).factorial : ℝ)) • ŝ i.castSucc.succ :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hne : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      have hfac : (((i : ℕ) + 1 : ℝ) * h ^ (i : ℕ)) / (((i : ℕ) + 1).factorial : ℝ) =
          h ^ (i : ℕ) / ((i : ℕ).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hne]
      rw [Fin.val_succ, Nat.add_sub_cancel, show i.succ.castSucc = i.castSucc.succ by ext; simp]
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (· • ŝ i.castSucc.succ) hfac
  rw [hsum, stochasticFlowVel_def, Fin.sum_univ_castSucc, Fin.val_last, Fin.succ_last,
    add_sub_cancel_right]
  simp only [Fin.val_castSucc]
/-- Step-derivative formula `deriv (fun r ↦ stochasticFlowDisp M r ŝ) h` in `Lp ℝ 2 μ`. -/
theorem deriv_stochasticFlowDisp (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    deriv (fun r ↦ stochasticFlowDisp M r ŝ) h =
      stochasticFlowVel M h ŝ - (h ^ M / (M.factorial : ℝ)) • ŝ (Fin.last (M + 1)) :=
  (hasDerivAt_stochasticFlowDisp_sub M h ŝ).deriv
/-- For `1 ≤ M`, differentiating `stochasticFlowDisp M` yields `stochasticFlowVel (M - 1)`. -/
theorem hasDerivAt_stochasticFlowDisp {M : ℕ} (hM : 1 ≤ M) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    HasDerivAt (fun r ↦ stochasticFlowDisp M r ŝ)
      (stochasticFlowVel (M - 1) h (fun i ↦ ŝ (Fin.castLE (by omega) i))) h := by
  refine (hasDerivAt_stochasticFlowDisp_sub M h ŝ).congr_deriv ?_
  cases M with
  | zero => omega
  | succ k =>
    change stochasticFlowVel (k + 1) h ŝ -
        (h ^ (k + 1) / ((k + 1).factorial : ℝ)) • ŝ (Fin.last (k + 2)) =
      stochasticFlowVel k h (fun i ↦ ŝ (Fin.castLE (by omega) i))
    rw [stochasticFlowVel_def, stochasticFlowVel_def, Fin.sum_univ_castSucc, Fin.val_last,
      Fin.succ_last, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_castSucc]; congr 1
/-- Explicit 5-term fourth-order (`M = 4`) stochastic displacement flow map. -/
theorem stochasticFlowDisp_four (h : ℝ) (ŝ : Fin 6 → Lp ℝ 2 μ) : stochasticFlowDisp 4 h ŝ =
    ŝ 0 + h • ŝ 1 + (h ^ 2 / 2) • ŝ 2 + (h ^ 3 / 6) • ŝ 3 + (h ^ 4 / 24) • ŝ 4 := by
  rw [stochasticFlowDisp_def, Fin.sum_univ_five]
  change (h ^ 0 / (Nat.factorial 0 : ℝ)) • ŝ 0 + (h ^ 1 / (Nat.factorial 1 : ℝ)) • ŝ 1 +
    (h ^ 2 / (Nat.factorial 2 : ℝ)) • ŝ 2 + (h ^ 3 / (Nat.factorial 3 : ℝ)) • ŝ 3 +
    (h ^ 4 / (Nat.factorial 4 : ℝ)) • ŝ 4 = _; norm_num [Nat.factorial]
/-- Explicit 5-term fourth-order (`M = 4`) stochastic velocity flow map. -/
theorem stochasticFlowVel_four (h : ℝ) (ŝ : Fin 6 → Lp ℝ 2 μ) : stochasticFlowVel 4 h ŝ =
    ŝ 1 + h • ŝ 2 + (h ^ 2 / 2) • ŝ 3 + (h ^ 3 / 6) • ŝ 4 + (h ^ 4 / 24) • ŝ 5 := by
  rw [stochasticFlowVel_def, Fin.sum_univ_five]
  change (h ^ 0 / (Nat.factorial 0 : ℝ)) • ŝ 1 + (h ^ 1 / (Nat.factorial 1 : ℝ)) • ŝ 2 +
    (h ^ 2 / (Nat.factorial 2 : ℝ)) • ŝ 3 + (h ^ 3 / (Nat.factorial 3 : ℝ)) • ŝ 4 +
    (h ^ 4 / (Nat.factorial 4 : ℝ)) • ŝ 5 = _; norm_num [Nat.factorial]
/-- Explicit fourth-order (`M = 4`) bundled stochastic flow map. -/
theorem stochasticFlowMap_four (h : ℝ) (ŝ : Fin 6 → Lp ℝ 2 μ) : stochasticFlowMap 4 h ŝ =
    (ŝ 0 + h • ŝ 1 + (h ^ 2 / 2) • ŝ 2 + (h ^ 3 / 6) • ŝ 3 + (h ^ 4 / 24) • ŝ 4,
     ŝ 1 + h • ŝ 2 + (h ^ 2 / 2) • ŝ 3 + (h ^ 3 / 6) • ŝ 4 + (h ^ 4 / 24) • ŝ 5) := by
  rw [stochasticFlowMap_def, stochasticFlowDisp_four, stochasticFlowVel_four]

private lemma iteratedDerivWithin_mono_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {s' s : Set ℝ} {n : ℕ} (hs' : UniqueDiffOn ℝ s') (hs : UniqueDiffOn ℝ s)
    (hsub : s' ⊆ s) (hg : ContDiffOn ℝ n g s) :
    ∀ k ≤ n, ∀ x ∈ s', iteratedDerivWithin k g s' x = iteratedDerivWithin k g s x := by
  intro k hk; induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx; rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hdiff := hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hs
    exact ((hdiff x (hsub hx)).hasDerivWithinAt.mono hsub |>.congr
      (fun y hy ↦ ih (Nat.le_of_succ_le hk) y hy)
      (ih (Nat.le_of_succ_le hk) x hx)).derivWithin (hs' x hx)
private lemma integral_zero_pow_weight (r K : ℝ) (M : ℕ) :
    ∫ x in (0 : ℝ)..r, (x ^ M / (M.factorial : ℝ)) * K =
      K * r ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  have hne : ((M : ℝ) + 1) ≠ 0 := by positivity
  have hprim : ∀ x ∈ Set.uIcc 0 r, HasDerivAt (fun s ↦ K * s ^ (M + 1) / ((M + 1).factorial : ℝ))
      ((x ^ M / (M.factorial : ℝ)) * K) x := fun x _ ↦
    (((hasDerivAt_pow (M + 1) x).const_mul K).div_const ((M + 1).factorial : ℝ)).congr_deriv <| by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hne]; simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous fun x : ℝ ↦ (x ^ M / (M.factorial : ℝ)) * K).intervalIntegrable
      (μ := volume) 0 r)]
  simp only [zero_pow (Nat.succ_ne_zero M), mul_zero, zero_div, sub_zero]

/-- Quantitative Banach-space Taylor remainder bound of order `M` on `[a, b]`. -/
theorem norm_sub_taylor_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b t_i h K : ℝ} {M : ℕ} {g : ℝ → E}
    (hg : ContDiffOn ℝ (M + 1 : ℕ) g (Set.Icc a b))
    (hti : t_i ∈ Set.Icc a b) (htih : t_i + h ∈ Set.Icc a b)
    (hK : ∀ τ ∈ Set.Icc a b, ‖iteratedDerivWithin (M + 1) g (Set.Icc a b) τ‖ ≤ K) :
    ‖g (t_i + h) - ∑ j ∈ Finset.range (M + 1),
        (h ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j g (Set.Icc a b) t_i‖ ≤
      K * |h| ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  by_cases hh : h = 0
  · subst hh; rw [add_zero, Finset.sum_range_succ']; simp
  · have hne : t_i ≠ t_i + h := fun heq ↦ hh (by linarith)
    have hab : a < b := lt_of_not_ge fun hge ↦ hne (by linarith [hti.1, hti.2, htih.1, htih.2])
    have hsub : Set.uIcc t_i (t_i + h) ⊆ Set.Icc a b := Set.uIcc_subset_Icc hti htih
    have hmono := iteratedDerivWithin_mono_eq (uniqueDiffOn_uIcc hne) (uniqueDiffOn_Icc hab) hsub hg
    have htaylor_eq : taylorWithinEval g M (Set.uIcc t_i (t_i + h)) t_i (t_i + h) =
        ∑ j ∈ Finset.range (M + 1),
          (h ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j g (Set.Icc a b) t_i := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [add_sub_cancel_left, hmono j (Nat.le_succ_of_le (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hj))) t_i Set.left_mem_uIcc, div_eq_inv_mul]
    rw [← htaylor_eq, taylor_integral_remainder (hg.mono hsub)]
    have hbound (τ : ℝ) (hτ : τ ∈ Set.uIoc t_i (t_i + h)) :
        ‖((t_i + h - τ) ^ M / (M.factorial : ℝ)) •
          iteratedDerivWithin (M + 1) g (Set.uIcc t_i (t_i + h)) τ‖ ≤
          (|t_i + h - τ| ^ M / (M.factorial : ℝ)) * K := by
      have hτu := Set.uIoc_subset_uIcc hτ
      rw [hmono (M + 1) le_rfl τ hτu, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hK τ (hsub hτu)) (by positivity)
    rcases lt_or_gt_of_ne hh with hneg | hpos
    · have hlt : t_i + h < t_i := by linarith
      rw [intervalIntegral.integral_symm, norm_neg]
      refine (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hlt.le
        (Filter.Eventually.of_forall fun τ hτ ↦ ?_) ((by fun_prop : Continuous fun τ : ℝ ↦
          ((τ - (t_i + h)) ^ M / (M.factorial : ℝ)) * K).intervalIntegrable _ _)).trans_eq ?_
      · have habs : |t_i + h - τ| = τ - (t_i + h) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
        simpa only [habs] using hbound τ (by rwa [Set.uIoc_of_ge hlt.le])
      · rw [intervalIntegral.integral_comp_sub_right (fun x ↦ (x ^ M / (M.factorial : ℝ)) * K)
          (t_i + h), sub_self, show t_i - (t_i + h) = -h by ring, integral_zero_pow_weight,
          abs_of_neg hneg]
    · have hlt : t_i < t_i + h := by linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hlt.le
        (Filter.Eventually.of_forall fun τ hτ ↦ ?_) ((by fun_prop : Continuous fun τ : ℝ ↦
          ((t_i + h - τ) ^ M / (M.factorial : ℝ)) * K).intervalIntegrable _ _)).trans_eq ?_
      · have habs : |t_i + h - τ| = t_i + h - τ := abs_of_nonneg (sub_nonneg.mpr hτ.2)
        simpa only [habs] using hbound τ (by rwa [Set.uIoc_of_le hlt.le])
      · rw [intervalIntegral.integral_comp_sub_left (fun x ↦ (x ^ M / (M.factorial : ℝ)) * K)
          (t_i + h), sub_self, add_sub_cancel_left, integral_zero_pow_weight, abs_of_pos hpos]
/-- Pointwise scalar Taylor remainder bound of order `M` on `[a, b]`. -/
theorem abs_sub_taylor_sum_le {a b t_i h K : ℝ} {M : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (M + 1 : ℕ) g (Set.Icc a b)) (hti : t_i ∈ Set.Icc a b)
    (htih : t_i + h ∈ Set.Icc a b)
    (hK : ∀ τ ∈ Set.Icc a b, |iteratedDerivWithin (M + 1) g (Set.Icc a b) τ| ≤ K) :
    |g (t_i + h) - ∑ j ∈ Finset.range (M + 1),
        (h ^ j / (j.factorial : ℝ)) * iteratedDerivWithin j g (Set.Icc a b) t_i| ≤
      K * |h| ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using
    norm_sub_taylor_sum_le hg hti htih fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using hK τ hτ
/-- Bochner `L²(μ)` Taylor remainder bound for `stochasticFlowDisp` along `U : ℝ → Lp ℝ 2 μ`. -/
theorem norm_sub_stochasticFlowDisp_le {a b t_i h K : ℝ} {M : ℕ} {U : ℝ → Lp ℝ 2 μ}
    {ŝ : Fin (M + 2) → Lp ℝ 2 μ} (hU : ContDiffOn ℝ (M + 1 : ℕ) U (Set.Icc a b))
    (hti : t_i ∈ Set.Icc a b) (htih : t_i + h ∈ Set.Icc a b)
    (hjet : ∀ j : Fin (M + 1), ŝ j.castSucc = iteratedDerivWithin (j : ℕ) U (Set.Icc a b) t_i)
    (hK : ∀ τ ∈ Set.Icc a b, ‖iteratedDerivWithin (M + 1) U (Set.Icc a b) τ‖ ≤ K) :
    ‖U (t_i + h) - stochasticFlowDisp M h ŝ‖ ≤ K * |h| ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  have hsum : stochasticFlowDisp M h ŝ = ∑ j ∈ Finset.range (M + 1),
      (h ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j U (Set.Icc a b) t_i := by
    rw [stochasticFlowDisp_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hjet j]
  rw [hsum]; exact norm_sub_taylor_sum_le hU hti htih hK
/-- Bochner `L²(μ)` Taylor remainder bound for `stochasticFlowVel` along `U : ℝ → Lp ℝ 2 μ`. -/
theorem norm_sub_stochasticFlowVel_le {a b t_i h K : ℝ} {M : ℕ} {U : ℝ → Lp ℝ 2 μ}
    {ŝ : Fin (M + 2) → Lp ℝ 2 μ} (hab : a < b) (hU : ContDiffOn ℝ (M + 2 : ℕ) U (Set.Icc a b))
    (hti : t_i ∈ Set.Icc a b) (htih : t_i + h ∈ Set.Icc a b)
    (hjet : ∀ j : Fin (M + 1), ŝ j.succ = iteratedDerivWithin ((j : ℕ) + 1) U (Set.Icc a b) t_i)
    (hK : ∀ τ ∈ Set.Icc a b, ‖iteratedDerivWithin (M + 2) U (Set.Icc a b) τ‖ ≤ K) :
    ‖derivWithin U (Set.Icc a b) (t_i + h) - stochasticFlowVel M h ŝ‖ ≤
      K * |h| ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  have hU' : ContDiffOn ℝ (M + 1 : ℕ) (derivWithin U (Set.Icc a b)) (Set.Icc a b) :=
    hU.derivWithin (uniqueDiffOn_Icc hab) (by exact_mod_cast le_refl (M + 2))
  have hsum : stochasticFlowVel M h ŝ = ∑ j ∈ Finset.range (M + 1),
      (h ^ j / (j.factorial : ℝ)) •
        iteratedDerivWithin j (derivWithin U (Set.Icc a b)) (Set.Icc a b) t_i := by
    rw [stochasticFlowVel_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hjet j, ← iteratedDerivWithin_succ']
  rw [hsum]; exact norm_sub_taylor_sum_le hU' hti htih fun τ hτ ↦ by
    rw [← iteratedDerivWithin_succ']; exact hK τ hτ
/-- Samplewise-to-`L²(μ)` Taylor remainder bound for `stochasticFlowDisp`. -/
theorem norm_toLp_sub_stochasticFlowDisp_le {a b t_i h : ℝ} {M : ℕ} {u : ℝ → Ξ → ℝ} {K : Ξ → ℝ}
    {u_step : Lp ℝ 2 μ} {ŝ : Fin (M + 2) → Lp ℝ 2 μ}
    (hti : t_i ∈ Set.Icc a b) (htih : t_i + h ∈ Set.Icc a b) (hK : MemLp K 2 μ)
    (hu_step : (u_step : Ξ → ℝ) =ᵐ[μ] fun xi ↦ u (t_i + h) xi)
    (hjet : ∀ j : Fin (M + 1), (ŝ j.castSucc : Ξ → ℝ) =ᵐ[μ] fun xi ↦
      iteratedDerivWithin (j : ℕ) (fun t ↦ u t xi) (Set.Icc a b) t_i)
    (hreg : ∀ᵐ xi ∂μ, ContDiffOn ℝ (M + 1 : ℕ) (fun t ↦ u t xi) (Set.Icc a b) ∧
      ∀ τ ∈ Set.Icc a b, |iteratedDerivWithin (M + 1) (fun t ↦ u t xi) (Set.Icc a b) τ| ≤ K xi) :
    ‖u_step - stochasticFlowDisp M h ŝ‖ ≤
      ‖hK.toLp K‖ * |h| ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  have hdisp_ae : (stochasticFlowDisp M h ŝ : Ξ → ℝ) =ᵐ[μ] fun xi ↦ ∑ j ∈ Finset.range (M + 1),
      (h ^ j / (j.factorial : ℝ)) * iteratedDerivWithin j (fun t ↦ u t xi) (Set.Icc a b) t_i := by
    rw [stochasticFlowDisp_def]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
        (fun j : Fin (M + 1) ↦ (h ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • ŝ j.castSucc),
      Filter.eventually_all.mpr fun j : Fin (M + 1) ↦
        Lp.coeFn_smul (h ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) (ŝ j.castSucc),
      Filter.eventually_all.mpr hjet] with xi hsum hsmul hj
    rw [hsum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsmul j, Pi.smul_apply, smul_eq_mul, hj j]
  set c : ℝ := |h| ^ (M + 1) / ((M + 1).factorial : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ᵐ xi ∂μ, ‖((u_step - stochasticFlowDisp M h ŝ : Lp ℝ 2 μ) : Ξ → ℝ) xi‖ ≤
      ‖((c • hK.toLp K : Lp ℝ 2 μ) : Ξ → ℝ) xi‖ := by
    filter_upwards [Lp.coeFn_sub u_step (stochasticFlowDisp M h ŝ), hu_step, hdisp_ae, hreg,
      Lp.coeFn_smul c (hK.toLp K), MemLp.coeFn_toLp hK] with xi hsub hu hd ⟨hcd, hKb⟩ hcsm hKc
    rw [hsub, Pi.sub_apply, hu, hd, hcsm, Pi.smul_apply, hKc, smul_eq_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0,
      abs_of_nonneg ((abs_nonneg _).trans (hKb t_i hti))]
    exact (abs_sub_taylor_sum_le hcd hti htih hKb).trans_eq (by dsimp [c]; ring)
  exact (show ‖u_step - stochasticFlowDisp M h ŝ‖ ≤ ‖c • hK.toLp K‖ by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hpt)).trans_eq
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]; dsimp [c]; ring)

end StochasticFlowMap

/-! ### 2. Higher Total Time Derivatives, Counterexamples, and Repaired Chain-Rule Identities -/

section HigherTotalDerivatives

/-- Partial time derivative `(∂_t f)(t, x, v)` of a trivariate acceleration law `f`. -/
noncomputable abbrev accelPartialT (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ := deriv (fun s ↦ f s x v) t
/-- Partial displacement derivative `(∂_u f)(t, x, v)` of a trivariate acceleration law `f`. -/
noncomputable abbrev accelPartialU (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ := deriv (fun z ↦ f t z v) x
/-- Partial velocity derivative `(∂_v f)(t, x, v)` of a trivariate acceleration law `f`. -/
noncomputable abbrev accelPartialV (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ := deriv (fun w ↦ f t x w) v

private abbrev uncurry3 (f : ℝ → ℝ → ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
private lemma hasDerivAt_iteratedDeriv {u : ℝ → ℝ} {n k : ℕ} (hu : ContDiff ℝ n u)
    (hk : (k : ℕ∞ω) < n) (t : ℝ) :
    HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u t) t := by
  have hd := (hu.differentiable_iteratedDeriv k hk t).hasDerivAt
  rwa [← congrFun (iteratedDeriv_succ (n := k) (f := u)) t] at hd
private lemma hasDerivAt_one_add_mul (c s : ℝ) : HasDerivAt (fun r : ℝ ↦ 1 + c * r) c s := by
  simpa only [mul_one, id_eq] using ((hasDerivAt_id s).const_mul c).const_add (1 : ℝ)
private lemma deriv_duffing_cubic (c ρ x : ℝ) :
    deriv (fun z : ℝ ↦ -c * (1 + ρ * z ^ 2) * z) x = -c * (1 + 3 * ρ * x ^ 2) := by
  have hd := ((hasDerivAt_id x).const_mul (-c)).sub ((hasDerivAt_pow 3 x).const_mul (c * ρ))
  have heq : (fun z : ℝ ↦ -c * (1 + ρ * z ^ 2) * z) = fun z : ℝ ↦ -c * z - (c * ρ) * z ^ 3 := by
    ext z; ring
  rw [heq]; exact hd.deriv.trans (by ring)
private lemma fderiv_uncurry3_basis {f : ℝ → ℝ → ℝ → ℝ} {t x v : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (t, x, v)) :
    fderiv ℝ (uncurry3 f) (t, x, v) (1, 0, 0) = accelPartialT f t x v ∧
      fderiv ℝ (uncurry3 f) (t, x, v) (0, 1, 0) = accelPartialU f t x v ∧
      fderiv ℝ (uncurry3 f) (t, x, v) (0, 0, 1) = accelPartialV f t x v := by
  have h1 : HasDerivAt (fun s ↦ (s, x, v)) (1, 0, 0) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t v))
  have h2 : HasDerivAt (fun z ↦ (t, z, v)) (0, 1, 0) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))
  have h3 : HasDerivAt (fun w ↦ (t, x, w)) (0, 0, 1) v :=
    (hasDerivAt_const v t).prodMk ((hasDerivAt_const v x).prodMk (hasDerivAt_id v))
  exact ⟨(hf.hasFDerivAt.comp_hasDerivAt t h1).deriv.symm,
    (hf.hasFDerivAt.comp_hasDerivAt x h2).deriv.symm,
    (hf.hasFDerivAt.comp_hasDerivAt v h3).deriv.symm⟩
private lemma uncurry3_partials_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} (hd : Differentiable ℝ (uncurry3 f)) :
    (uncurry3 (accelPartialT f) = fun p ↦ fderiv ℝ (uncurry3 f) p (1, 0, 0)) ∧
      (uncurry3 (accelPartialU f) = fun p ↦ fderiv ℝ (uncurry3 f) p (0, 1, 0)) ∧
      (uncurry3 (accelPartialV f) = fun p ↦ fderiv ℝ (uncurry3 f) p (0, 0, 1)) :=
  ⟨funext fun p ↦ (fderiv_uncurry3_basis (hd p)).1.symm,
    funext fun p ↦ (fderiv_uncurry3_basis (hd p)).2.1.symm,
    funext fun p ↦ (fderiv_uncurry3_basis (hd p)).2.2.symm⟩
private lemma hasDerivAt_along_jet {f : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} (t : ℝ)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 1 (uncurry3 f)) :
    HasDerivAt (fun s ↦ f s (u s) (deriv u s))
      (accelPartialT f t (u t) (deriv u t) + accelPartialU f t (u t) (deriv u t) * deriv u t +
        accelPartialV f t (u t) (deriv u t) * iteratedDeriv 2 u t) t := by
  have hu0 : HasDerivAt u (deriv u t) t := (hu.differentiable (by norm_num) t).hasDerivAt
  have hu1 : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hu (k := 1) (by norm_num) t
  have hγ : HasDerivAt (fun s ↦ (s, u s, deriv u s)) (1, deriv u t, iteratedDeriv 2 u t) t :=
    (hasDerivAt_id t).prodMk (hu0.prodMk hu1)
  have hdf := hf.differentiable (by norm_num) (t, u t, deriv u t)
  obtain ⟨hT, hU, hV⟩ := fderiv_uncurry3_basis hdf
  refine (hdf.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
  have hvec : ((1, deriv u t, iteratedDeriv 2 u t) : ℝ × ℝ × ℝ) =
      (1, 0, 0) + deriv u t • (0, 1, 0) + iteratedDeriv 2 u t • (0, 0, 1) := by ext <;> simp
  rw [hvec, map_add, map_add, map_smul, map_smul, hT, hU, hV, smul_eq_mul, smul_eq_mul]; ring
private lemma contDiff_partial_aux {f : ℝ → ℝ → ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) (uncurry3 f)) :
    ContDiff ℝ n (uncurry3 (accelPartialT f)) ∧ ContDiff ℝ n (uncurry3 (accelPartialU f)) ∧
      ContDiff ℝ n (uncurry3 (accelPartialV f)) := by
  have hfderiv := hf.fderiv_right (m := n) (by exact_mod_cast le_refl (n + 1))
  obtain ⟨hT, hU, hV⟩ := uncurry3_partials_eq_fderiv
    (hf.differentiable (by exact_mod_cast Nat.succ_ne_zero n))
  rw [hT, hU, hV]
  let ev (v : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  exact ⟨(ev (1, 0, 0)).contDiff.comp hfderiv, (ev (0, 1, 0)).contDiff.comp hfderiv,
    (ev (0, 0, 1)).contDiff.comp hfderiv⟩
private lemma partial_comm_eq {f : ℝ → ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (uncurry3 f)) :
    accelPartialU (accelPartialT f) = accelPartialT (accelPartialU f) ∧
      accelPartialV (accelPartialT f) = accelPartialT (accelPartialV f) ∧
      accelPartialV (accelPartialU f) = accelPartialU (accelPartialV f) := by
  have hd_fd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  obtain ⟨hT, hU, hV⟩ := uncurry3_partials_eq_fderiv (hf.differentiable (by norm_num))
  obtain ⟨hcT, hcU, hcV⟩ := contDiff_partial_aux (n := 1) hf
  have hpt (t x v : ℝ) :
      accelPartialU (accelPartialT f) t x v = accelPartialT (accelPartialU f) t x v ∧
        accelPartialV (accelPartialT f) t x v = accelPartialT (accelPartialV f) t x v ∧
        accelPartialV (accelPartialU f) t x v = accelPartialU (accelPartialV f) t x v := by
    have hsymm := (hf.contDiffAt (x := (t, x, v))).isSymmSndFDerivAt (n := 2) (by norm_num)
    have heval (e₁ e₂ : ℝ × ℝ × ℝ) : fderiv ℝ (fun p ↦ fderiv ℝ (uncurry3 f) p e₁) (t, x, v) e₂ =
        fderiv ℝ (fderiv ℝ (uncurry3 f)) (t, x, v) e₂ e₁ :=
      DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp (t, x, v)
        (hd_fd (t, x, v)).hasFDerivAt).fderiv) e₂
    have h1 := fderiv_uncurry3_basis (hcT.differentiable (by norm_num) (t, x, v))
    have h2 := fderiv_uncurry3_basis (hcU.differentiable (by norm_num) (t, x, v))
    have h3 := fderiv_uncurry3_basis (hcV.differentiable (by norm_num) (t, x, v))
    exact ⟨by rw [← h1.2.1, ← h2.1, hT, hU, heval, heval]; exact hsymm.eq (0, 1, 0) (1, 0, 0),
      by rw [← h1.2.2, ← h3.1, hT, hV, heval, heval]; exact hsymm.eq (0, 0, 1) (1, 0, 0),
      by rw [← h2.2.2, ← h3.2.1, hU, hV, heval, heval]; exact hsymm.eq (0, 0, 1) (0, 1, 0)⟩
  exact ⟨funext fun t ↦ funext fun x ↦ funext fun v ↦ (hpt t x v).1,
    funext fun t ↦ funext fun x ↦ funext fun v ↦ (hpt t x v).2.1,
    funext fun t ↦ funext fun x ↦ funext fun v ↦ (hpt t x v).2.2⟩

/-- **Unconditional first total time derivative** for `C³` solutions of `u'' = f(s, u, u')`. -/
theorem iteratedDeriv_three_eq_totalDeriv1 {f : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hode : ∀ s, iteratedDeriv 2 u s = f s (u s) (deriv u s)) (t : ℝ) :
    iteratedDeriv 3 u t = deriv (fun s ↦ f s (u t) (deriv u t)) t +
      deriv (fun x ↦ f t x (deriv u t)) (u t) * deriv u t +
      deriv (fun y ↦ f t (u t) y) (deriv u t) * iteratedDeriv 2 u t := by
  have h3 : iteratedDeriv 3 u t = deriv (fun s ↦ f s (u s) (deriv u s)) t := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, funext hode]
  exact h3.trans (hasDerivAt_along_jet t hu hf).deriv
/-- Stated fourth-derivative formula from Section 5.1. -/
noncomputable def paperJet4 (f : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  let x := u t; let v := deriv u t
  accelPartialT (accelPartialT f) t x v + 2 * accelPartialT (accelPartialU f) t x v * v +
    (2 * accelPartialT (accelPartialV f) t x v + accelPartialU f t x v) * iteratedDeriv 2 u t +
    accelPartialV f t x v * iteratedDeriv 3 u t
theorem paperJet4_def (f : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : paperJet4 f u t =
    let x := u t; let v := deriv u t
    accelPartialT (accelPartialT f) t x v + 2 * accelPartialT (accelPartialU f) t x v * v +
      (2 * accelPartialT (accelPartialV f) t x v + accelPartialU f t x v) * iteratedDeriv 2 u t +
      accelPartialV f t x v * iteratedDeriv 3 u t := rfl
/-- Stated fifth-derivative formula from Section 5.1. -/
noncomputable def paperJet5 (f : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  let x := u t; let v := deriv u t
  accelPartialT (accelPartialT (accelPartialT f)) t x v +
    3 * accelPartialT (accelPartialT (accelPartialU f)) t x v * v +
    3 * (accelPartialT (accelPartialT (accelPartialV f)) t x v +
      accelPartialT (accelPartialU f) t x v) * iteratedDeriv 2 u t +
    (3 * accelPartialT (accelPartialV f) t x v + accelPartialU f t x v) * iteratedDeriv 3 u t +
    accelPartialV f t x v * iteratedDeriv 4 u t
theorem paperJet5_def (f : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : paperJet5 f u t =
    let x := u t; let v := deriv u t
    accelPartialT (accelPartialT (accelPartialT f)) t x v +
      3 * accelPartialT (accelPartialT (accelPartialU f)) t x v * v +
      3 * (accelPartialT (accelPartialT (accelPartialV f)) t x v +
        accelPartialT (accelPartialU f) t x v) * iteratedDeriv 2 u t +
      (3 * accelPartialT (accelPartialV f) t x v + accelPartialU f t x v) * iteratedDeriv 3 u t +
      accelPartialV f t x v * iteratedDeriv 4 u t := rfl
/-- Autonomous third-derivative expression `∂_u g * u' + ∂_v g * u''`. -/
noncomputable def paperAutoJet3 (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun x ↦ g x (deriv u t)) (u t) * deriv u t +
    deriv (fun y ↦ g (u t) y) (deriv u t) * iteratedDeriv 2 u t
theorem paperAutoJet3_def (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : paperAutoJet3 g u t =
    deriv (fun x ↦ g x (deriv u t)) (u t) * deriv u t +
      deriv (fun y ↦ g (u t) y) (deriv u t) * iteratedDeriv 2 u t := rfl
/-- Stated autonomous fourth-derivative expression `∂_u g * u'' + ∂_v g * u^{(3)}`. -/
noncomputable def paperAutoJet4 (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun x ↦ g x (deriv u t)) (u t) * iteratedDeriv 2 u t +
    deriv (fun y ↦ g (u t) y) (deriv u t) * iteratedDeriv 3 u t
theorem paperAutoJet4_def (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : paperAutoJet4 g u t =
    deriv (fun x ↦ g x (deriv u t)) (u t) * iteratedDeriv 2 u t +
      deriv (fun y ↦ g (u t) y) (deriv u t) * iteratedDeriv 3 u t := rfl
/-- Stated autonomous fifth-derivative expression `∂_u g * u^{(3)} + ∂_v g * u^{(4)}`. -/
noncomputable def paperAutoJet5 (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun x ↦ g x (deriv u t)) (u t) * iteratedDeriv 3 u t +
    deriv (fun y ↦ g (u t) y) (deriv u t) * iteratedDeriv 4 u t
theorem paperAutoJet5_def (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : paperAutoJet5 g u t =
    deriv (fun x ↦ g x (deriv u t)) (u t) * iteratedDeriv 3 u t +
      deriv (fun y ↦ g (u t) y) (deriv u t) * iteratedDeriv 4 u t := rfl
@[simp]
theorem paperJet4_const_time (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    paperJet4 (fun _ ↦ g) u t = paperAutoJet4 g u t := by
  simp [paperJet4_def, paperAutoJet4_def, accelPartialT, accelPartialU, accelPartialV]
@[simp]
theorem paperJet5_const_time (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    paperJet5 (fun _ ↦ g) u t = paperAutoJet5 g u t := by
  simp [paperJet5_def, paperAutoJet5_def, accelPartialT, accelPartialU, accelPartialV]
/-- For any `C¹` autonomous law `g`, `paperAutoJet3` holds along any `C³` solution. -/
theorem iteratedDeriv_three_eq_paperAutoJet3 {g : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hode : ∀ s, iteratedDeriv 2 u s = g (u s) (deriv u s)) (t : ℝ) :
    iteratedDeriv 3 u t = paperAutoJet3 g u t := by
  rw [iteratedDeriv_three_eq_totalDeriv1 (f := fun _ ↦ g) hu (hg.comp contDiff_snd) hode t,
    paperAutoJet3_def]; simp
/-- Exact fourth-order total-derivative jet `D_t² f` adding state-Hessian terms to `paperJet4`. -/
noncomputable def exactNonlinearJet4 (f : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  paperJet4 f u t + accelPartialU (accelPartialU f) t (u t) (deriv u t) * (deriv u t) ^ 2 +
    2 * accelPartialU (accelPartialV f) t (u t) (deriv u t) * deriv u t * iteratedDeriv 2 u t +
    accelPartialV (accelPartialV f) t (u t) (deriv u t) * (iteratedDeriv 2 u t) ^ 2
theorem exactNonlinearJet4_def (f : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : exactNonlinearJet4 f u t =
    paperJet4 f u t + accelPartialU (accelPartialU f) t (u t) (deriv u t) * (deriv u t) ^ 2 +
      2 * accelPartialU (accelPartialV f) t (u t) (deriv u t) * deriv u t * iteratedDeriv 2 u t +
      accelPartialV (accelPartialV f) t (u t) (deriv u t) * (iteratedDeriv 2 u t) ^ 2 := rfl
/-- Exact fifth-order total-derivative jet `D_t³ f` for a smooth nonlinear acceleration law `f`. -/
noncomputable def exactNonlinearJet5 (f : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  let x := u t; let v := deriv u t; let a₂ := iteratedDeriv 2 u t; let a₃ := iteratedDeriv 3 u t
  let fT := accelPartialT; let fU := accelPartialU; let fV := accelPartialV
  paperJet5 f u t + (3 * fT (fU (fU f)) t x v + fU (fU (fU f)) t x v * v) * v ^ 2 +
    (6 * fT (fU (fV f)) t x v + 3 * fU (fU (fV f)) t x v * v + 3 * fU (fU f) t x v) * v * a₂ +
    (3 * fT (fV (fV f)) t x v + 3 * fU (fV (fV f)) t x v * v + fV (fV (fV f)) t x v * a₂ +
      3 * fU (fV f) t x v) * a₂ ^ 2 + 3 * (fU (fV f) t x v * v + fV (fV f) t x v * a₂) * a₃
theorem exactNonlinearJet5_def (f : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : exactNonlinearJet5 f u t =
    let x := u t; let v := deriv u t; let a₂ := iteratedDeriv 2 u t; let a₃ := iteratedDeriv 3 u t
    let fT := accelPartialT; let fU := accelPartialU; let fV := accelPartialV
    paperJet5 f u t + (3 * fT (fU (fU f)) t x v + fU (fU (fU f)) t x v * v) * v ^ 2 +
      (6 * fT (fU (fV f)) t x v + 3 * fU (fU (fV f)) t x v * v + 3 * fU (fU f) t x v) * v * a₂ +
      (3 * fT (fV (fV f)) t x v + 3 * fU (fV (fV f)) t x v * v + fV (fV (fV f)) t x v * a₂ +
        3 * fU (fV f) t x v) * a₂ ^ 2 +
      3 * (fU (fV f) t x v * v + fV (fV f) t x v * a₂) * a₃ := rfl
/-- **Exact fourth total time derivative** for smooth nonlinear acceleration laws. -/
theorem iteratedDeriv_four_eq_exactNonlinearJet4 {f : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hode : ∀ s, iteratedDeriv 2 u s = f s (u s) (deriv u s)) (t : ℝ) :
    iteratedDeriv 4 u t = exactNonlinearJet4 f u t := by
  have hd3 : iteratedDeriv 3 u = fun s ↦
      accelPartialT f s (u s) (deriv u s) + accelPartialU f s (u s) (deriv u s) * deriv u s +
        accelPartialV f s (u s) (deriv u s) * iteratedDeriv 2 u s :=
    funext fun s ↦ iteratedDeriv_three_eq_totalDeriv1 (hu.of_le (by norm_num))
      (hf.of_le (by norm_num)) hode s
  obtain ⟨hcT, hcU, hcV⟩ := contDiff_partial_aux (n := 1) hf
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  have hu1 : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hu (k := 1) (by norm_num) t
  have hu2 := hasDerivAt_iteratedDeriv hu (k := 2) (by norm_num) t
  have hsum := ((hasDerivAt_along_jet t hu3 hcT).add ((hasDerivAt_along_jet t hu3 hcU).mul hu1)).add
    ((hasDerivAt_along_jet t hu3 hcV).mul hu2)
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hd3]
  refine hsum.deriv.trans ?_
  obtain ⟨hTU, hTV, hUV⟩ := partial_comm_eq hf
  rw [hTU, hTV, hUV, exactNonlinearJet4_def, paperJet4_def]; ring
/-- **Exact fifth total time derivative** for smooth nonlinear acceleration laws. -/
theorem iteratedDeriv_five_eq_exactNonlinearJet5 {f : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 5 u) (hf : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hode : ∀ s, iteratedDeriv 2 u s = f s (u s) (deriv u s)) (t : ℝ) :
    iteratedDeriv 5 u t = exactNonlinearJet5 f u t := by
  have hd4 : iteratedDeriv 4 u = fun s ↦ exactNonlinearJet4 f u s :=
    funext fun s ↦ iteratedDeriv_four_eq_exactNonlinearJet4 (hu.of_le (by norm_num))
      (hf.of_le (by norm_num)) hode s
  obtain ⟨hcT, hcU, hcV⟩ := contDiff_partial_aux (n := 2) hf
  obtain ⟨hcTT, _, _⟩ := contDiff_partial_aux (n := 1) hcT
  obtain ⟨hcTU, hcUU, _⟩ := contDiff_partial_aux (n := 1) hcU
  obtain ⟨hcTV, hcUV, hcVV⟩ := contDiff_partial_aux (n := 1) hcV
  let d1 {g : ℝ → ℝ → ℝ → ℝ} (hg : ContDiff ℝ 1 (uncurry3 g)) :=
    hasDerivAt_along_jet t (hu.of_le (by norm_num)) hg
  have hu1 : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hu (k := 1) (by norm_num) t
  have hu2 := hasDerivAt_iteratedDeriv hu (k := 2) (by norm_num) t
  have hu3_d := hasDerivAt_iteratedDeriv hu (k := 3) (by norm_num) t
  have hd_u1_sq : HasDerivAt (fun s ↦ deriv u s ^ 2) (2 * deriv u t * iteratedDeriv 2 u t) t :=
    (hu1.fun_pow 2).congr_deriv (by norm_num)
  have hd_u2_sq : HasDerivAt (fun s ↦ iteratedDeriv 2 u s ^ 2)
      (2 * iteratedDeriv 2 u t * iteratedDeriv 3 u t) t := (hu2.fun_pow 2).congr_deriv (by norm_num)
  have htot := (((((d1 hcTT).add (((d1 hcTU).const_mul 2).mul hu1)).add
      ((((d1 hcTV).const_mul 2).add (d1 (hcU.of_le (by norm_num)))).mul hu2)).add
    ((d1 (hcV.of_le (by norm_num))).mul hu3_d)).add ((d1 hcUU).mul hd_u1_sq)).add
    ((((d1 hcUV).const_mul 2).mul hu1).mul hu2) |>.add ((d1 hcVV).mul hd_u2_sq)
  rw [show (5 : ℕ) = 4 + 1 from rfl, iteratedDeriv_succ, hd4]
  refine htot.deriv.trans ?_
  obtain ⟨heq_UT, heq_VT, heq_VU⟩ := partial_comm_eq (hf.of_le (by norm_num))
  obtain ⟨h_TT_U, h_TT_V, _⟩ := partial_comm_eq hcT
  obtain ⟨h_TU_U, h_TU_V, h_UU_V⟩ := partial_comm_eq hcU
  obtain ⟨h_TV_U, h_TV_V, h_UV_V⟩ := partial_comm_eq hcV
  rw [h_TT_U, h_TT_V, heq_UT, heq_VT, h_TU_U, h_TU_V, h_UU_V, heq_VU, h_TV_U, h_TV_V, h_UV_V,
    exactNonlinearJet5_def, paperJet5_def]
  dsimp only [Pi.add_apply, Pi.mul_apply]; ring
/-- Specializing `exactNonlinearJet4` to the cubic Duffing RHS recovers Appendix A, Table 1. -/
theorem exactNonlinearJet4_duffing (k m ρ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    exactNonlinearJet4 (fun _ x _ ↦ -(k / m) * (1 + ρ * x ^ 2) * x) u t =
      -(k / m) * (1 + 3 * ρ * (u t) ^ 2) * iteratedDeriv 2 u t -
        (6 * ρ * k / m) * (deriv u t) ^ 2 * u t := by
  let f : ℝ → ℝ → ℝ → ℝ := fun _ x _ ↦ -(k / m) * (1 + ρ * x ^ 2) * x
  have hfU : accelPartialU f = fun _ x _ ↦ -(k / m) * (1 + 3 * ρ * x ^ 2) :=
    funext fun _ ↦ funext fun x ↦ funext fun _ ↦ deriv_duffing_cubic (k / m) ρ x
  have hfV : accelPartialV f = fun _ _ _ ↦ 0 := by ext s x v; simp [accelPartialV, f]
  have hfUU : accelPartialU (accelPartialU f) t (u t) (deriv u t) = -(6 * ρ * k / m) * u t := by
    rw [hfU]
    exact (((((hasDerivAt_id (u t)).fun_pow 2).const_mul (3 * ρ)).const_add 1).const_mul
      (-(k / m))).deriv.trans (by simp [id_eq]; ring)
  change exactNonlinearJet4 f u t = _
  rw [exactNonlinearJet4_def, paperJet4_const_time, paperAutoJet4_def, hfUU, hfV,
    deriv_duffing_cubic (k / m) ρ (u t)]
  simp only [accelPartialU, accelPartialV, deriv_const]; ring
private lemma stateAffine_partials (a b c : ℝ → ℝ) :
    accelPartialU (fun t x y ↦ a t + b t * x + c t * y) = (fun t _ _ ↦ b t) ∧
      accelPartialV (fun t x y ↦ a t + b t * x + c t * y) = (fun t _ _ ↦ c t) :=
  ⟨by ext t x y
      exact ((((hasDerivAt_id x).const_mul (b t)).const_add (a t)).add_const
        (c t * y)).deriv.trans (by ring),
    by ext t x y
       exact (((hasDerivAt_id y).const_mul (c t)).const_add (a t + b t * x)).deriv.trans (by ring)⟩
/-- **State-affine fourth-derivative theorem**: `paperJet4` holds for `u'' = a + b u + c u'`. -/
theorem iteratedDeriv_four_eq_paperJet4_of_stateAffine {a b c u : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hc : ContDiff ℝ 2 c) (hu : ContDiff ℝ 4 u)
    (hode : ∀ s, iteratedDeriv 2 u s = a s + b s * u s + c s * deriv u s) (t : ℝ) :
    iteratedDeriv 4 u t = paperJet4 (fun s x y ↦ a s + b s * x + c s * y) u t := by
  have hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ a p.1 + b p.1 * p.2.1 + c p.1 * p.2.2) :=
    ((ha.comp contDiff_fst).add ((hb.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd))).add
      ((hc.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
  rw [iteratedDeriv_four_eq_exactNonlinearJet4 (f := fun s x y ↦ a s + b s * x + c s * y)
      hu hf hode t, exactNonlinearJet4_def]
  obtain ⟨hfU, hfV⟩ := stateAffine_partials a b c
  rw [hfU, hfV]; simp [accelPartialU, accelPartialV]
/-- **State-affine fifth-derivative theorem**: `paperJet5` holds for `u'' = a + b u + c u'`. -/
theorem iteratedDeriv_five_eq_paperJet5_of_stateAffine {a b c u : ℝ → ℝ}
    (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) (hc : ContDiff ℝ 3 c) (hu : ContDiff ℝ 5 u)
    (hode : ∀ s, iteratedDeriv 2 u s = a s + b s * u s + c s * deriv u s) (t : ℝ) :
    iteratedDeriv 5 u t = paperJet5 (fun s x y ↦ a s + b s * x + c s * y) u t := by
  have hf : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ a p.1 + b p.1 * p.2.1 + c p.1 * p.2.2) :=
    ((ha.comp contDiff_fst).add ((hb.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd))).add
      ((hc.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
  rw [iteratedDeriv_five_eq_exactNonlinearJet5 (f := fun s x y ↦ a s + b s * x + c s * y)
      hu hf hode t, exactNonlinearJet5_def]
  dsimp only; obtain ⟨hfU, hfV⟩ := stateAffine_partials a b c
  rw [hfU, hfV]; simp [accelPartialT, accelPartialU, accelPartialV]
/-- **Autonomous linear higher-derivative theorem**: `paperAutoJet3/4/5` hold verbatim. -/
theorem iteratedDeriv_eq_paperAutoJet_of_autonomousLinear (a₀ b₀ c₀ : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 5 u) (hode : ∀ s, iteratedDeriv 2 u s = a₀ + b₀ * u s + c₀ * deriv u s)
    (t : ℝ) : let g : ℝ → ℝ → ℝ := fun x y ↦ a₀ + b₀ * x + c₀ * y
    iteratedDeriv 3 u t = paperAutoJet3 g u t ∧ iteratedDeriv 4 u t = paperAutoJet4 g u t ∧
      iteratedDeriv 5 u t = paperAutoJet5 g u t :=
  ⟨iteratedDeriv_three_eq_paperAutoJet3 (hu.of_le (by norm_num)) (by fun_prop) hode t,
    (paperJet4_const_time _ u t).symm ▸ iteratedDeriv_four_eq_paperJet4_of_stateAffine
      contDiff_const contDiff_const contDiff_const (hu.of_le (by norm_num)) hode t,
    (paperJet5_const_time _ u t).symm ▸ iteratedDeriv_five_eq_paperJet5_of_stateAffine
      contDiff_const contDiff_const contDiff_const hu hode t⟩

/-- Analytic inverse-linear stochastic response `u(t, ξ) = (1 + (ξ / 1000) * t)⁻¹`. -/
noncomputable def invLinearResponse (t xi : ℝ) : ℝ := (1 + (xi / 1000) * t)⁻¹
theorem invLinearResponse_def (t xi : ℝ) : invLinearResponse t xi = (1 + (xi / 1000) * t)⁻¹ := rfl
/-- Smooth autonomous cubic acceleration law `f(ξ, x, v) = 2 * (ξ / 1000)^2 * x^3`. -/
noncomputable def cubicAccelAuto (xi x _v : ℝ) : ℝ := 2 * (xi / 1000) ^ 2 * x ^ 3
theorem cubicAccelAuto_def (xi x v : ℝ) : cubicAccelAuto xi x v = 2 * (xi / 1000) ^ 2 * x ^ 3 := rfl
/-- Real-analyticity of `t ↦ invLinearResponse t xi` on `temporalInterval T`. -/
theorem analyticOnNhd_invLinearResponse (T : ℝ) {xi : ℝ} (hxi : xi ∈ Set.Icc (340 : ℝ) 460) :
    AnalyticOnNhd ℝ (fun t ↦ invLinearResponse t xi) (temporalInterval T) := fun t ht ↦ by
  rw [mem_temporalInterval_iff] at ht
  exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).inv
    (by dsimp; nlinarith [hxi.1, ht.1])
/-- Smoothness (`C^∞`) of `t ↦ invLinearResponse t xi` on `temporalInterval T`. -/
theorem contDiffOn_invLinearResponse (T : ℝ) {xi : ℝ} (hxi : xi ∈ Set.Icc (340 : ℝ) 460) :
    ContDiffOn ℝ ∞ (fun t ↦ invLinearResponse t xi) (temporalInterval T) :=
  (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).inv fun t ht ↦ by
    rw [mem_temporalInterval_iff] at ht; dsimp; nlinarith [hxi.1, ht.1]
/-- Square-integrability `MemLp (fun xi ↦ invLinearResponse t xi) 2 (uniformMeasure 340 460)`. -/
theorem memLp_invLinearResponse {T t : ℝ} (ht : t ∈ temporalInterval T) :
    MemLp (fun xi ↦ invLinearResponse t xi) 2 (uniformMeasure 340 460) := by
  rw [mem_temporalInterval_iff] at ht
  refine MemLp.of_bound (by unfold invLinearResponse; fun_prop) 1 ?_
  filter_upwards [ae_mem_Ioc_uniformMeasure] with xi hxi
  have hden : 1 ≤ 1 + (xi / 1000) * t := by nlinarith [hxi.1, ht.1]
  rw [invLinearResponse_def, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ hden
private lemma iteratedDeriv_inv_one_add_mul (c : ℝ) :
    ∀ (k : ℕ) {t : ℝ}, 1 + c * t ≠ 0 → iteratedDeriv k (fun s ↦ (1 + c * s)⁻¹) t =
      (-c) ^ k * (k.factorial : ℝ) * ((1 + c * t) ^ (k + 1))⁻¹ := by
  intro k; induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht; rw [iteratedDeriv_succ]
    have hopen : IsOpen {s : ℝ | 1 + c * s ≠ 0} := isOpen_compl_singleton.preimage (by fun_prop)
    have heq : iteratedDeriv k (fun s ↦ (1 + c * s)⁻¹) =ᶠ[𝓝 t]
        fun s ↦ (-c) ^ k * (k.factorial : ℝ) * ((1 + c * s) ^ (k + 1))⁻¹ :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun _ hs ↦ ih hs
    rw [heq.deriv_eq]
    have hinv := ((hasDerivAt_one_add_mul c t).fun_pow (k + 1)).inv (pow_ne_zero (k + 1) ht)
    exact (hinv.const_mul ((-c) ^ k * (k.factorial : ℝ))).deriv.trans <| by
      rw [Nat.factorial_succ]; push_cast; field_simp [ht]; ring
/-- `invLinearResponse` solves `100 u'' - 200 (ξ / 1000)^2 u^3 = 0` on `[0, T]`. -/
theorem satisfiesStochasticIVP_invLinearResponse {T : ℝ} (hT : 0 < T) :
    SatisfiesStochasticIVP T (uniformMeasure 340 460) invLinearResponse
      (fun _ _ ↦ 100) (fun t xi ↦ -200 * (xi / 1000) ^ 2 * (invLinearResponse t xi) ^ 3)
      (fun _ _ ↦ 0) (fun _ ↦ 1) (fun xi ↦ -(xi / 1000)) := by
  rw [satisfiesStochasticIVP_iff]; refine ⟨hT, fun _ _ _ ↦ by norm_num, ?_⟩
  have huniq := uniqueDiffOn_temporalInterval hT
  filter_upwards [ae_mem_Ioc_uniformMeasure] with xi hxi
  have hcd : ContDiffOn ℝ 2 (fun t ↦ invLinearResponse t xi) (temporalInterval T) :=
    (contDiffOn_invLinearResponse T (Set.Ioc_subset_Icc_self hxi)).of_le (by simp)
  let c : ℝ := xi / 1000
  have hc : 0 < c := by dsimp [c]; linarith [hxi.1]
  have hden : ∀ s ∈ temporalInterval T, 1 + c * s ≠ 0 := fun s hs ↦ by
    rw [mem_temporalInterval_iff] at hs; nlinarith [hc, hs.1]
  have hd1_eq : ∀ s ∈ temporalInterval T,
      derivWithin (fun r ↦ invLinearResponse r xi) (temporalInterval T) s =
        -c * ((1 + c * s) ^ 2)⁻¹ := fun s hs ↦
    (((hasDerivAt_one_add_mul c s).inv (hden s hs)).congr_deriv
      (by field_simp [hden s hs])).hasDerivWithinAt.derivWithin (huniq s hs)
  refine ⟨hcd, by simp [invLinearResponse_def],
    by rw [hd1_eq 0 (zero_mem_temporalInterval hT.le)]; ring, fun t ht ↦ ?_⟩
  have hd2_at : HasDerivAt (fun s : ℝ ↦ -c * ((1 + c * s) ^ 2)⁻¹)
      (2 * c ^ 2 * ((1 + c * t) ^ 3)⁻¹) t :=
    ((((hasDerivAt_one_add_mul c t).fun_pow 2).inv (pow_ne_zero 2 (hden t ht))).const_mul
      (-c)).congr_deriv (by field_simp [hden t ht]; ring)
  rw [derivWithin_congr hd1_eq (hd1_eq t ht), hd2_at.hasDerivWithinAt.derivWithin (huniq t ht),
    invLinearResponse_def]
  change (100 : ℝ) * (2 * c ^ 2 * ((1 + c * t) ^ 3)⁻¹) + -200 * c ^ 2 * (1 + c * t)⁻¹ ^ 3 = 0
  rw [inv_pow]; ring
/-- **Counterexample 2A**: under `uniformMeasure 340 460`, almost surely at `t = 0` both fourth and
fifth derivatives of `invLinearResponse` disagree with `paperAutoJet4/5` and `paperJet4/5`. -/
theorem ae_iteratedDeriv_invLinearResponse_ne_paperJet :
    ∀ᵐ xi ∂(uniformMeasure 340 460),
      iteratedDeriv 4 (fun t ↦ invLinearResponse t xi) 0 ≠
          paperAutoJet4 (cubicAccelAuto xi) (fun t ↦ invLinearResponse t xi) 0 ∧
        iteratedDeriv 4 (fun t ↦ invLinearResponse t xi) 0 ≠
          paperJet4 (fun _ ↦ cubicAccelAuto xi) (fun t ↦ invLinearResponse t xi) 0 ∧
        iteratedDeriv 5 (fun t ↦ invLinearResponse t xi) 0 ≠
          paperAutoJet5 (cubicAccelAuto xi) (fun t ↦ invLinearResponse t xi) 0 ∧
        iteratedDeriv 5 (fun t ↦ invLinearResponse t xi) 0 ≠
          paperJet5 (fun _ ↦ cubicAccelAuto xi) (fun t ↦ invLinearResponse t xi) 0 := by
  filter_upwards [ae_mem_Ioc_uniformMeasure] with xi hxi
  let c : ℝ := xi / 1000
  have hc : 0 < c := by dsimp [c]; linarith [hxi.1]
  have hd (k : ℕ) := iteratedDeriv_inv_one_add_mul c k (by norm_num : 1 + c * (0 : ℝ) ≠ 0)
  have hdu : deriv (fun x : ℝ ↦ cubicAccelAuto xi x (deriv (fun t ↦ invLinearResponse t xi) 0))
      (invLinearResponse 0 xi) = 6 * c ^ 2 := by
    rw [show invLinearResponse 0 xi = 1 by simp [invLinearResponse_def]]
    exact (((hasDerivAt_pow 3 (1 : ℝ)).const_mul (2 * c ^ 2)).congr_deriv
      (show 2 * c ^ 2 * ((3 : ℕ) * (1 : ℝ) ^ (3 - 1)) = 6 * c ^ 2 by norm_num; ring)).deriv
  have hdv : deriv (fun y : ℝ ↦ cubicAccelAuto xi (invLinearResponse 0 xi) y)
      (deriv (fun t ↦ invLinearResponse t xi) 0) = 0 := by simp [cubicAccelAuto_def]
  have hp4 : paperAutoJet4 (cubicAccelAuto xi) (fun t ↦ invLinearResponse t xi) 0 = 12 * c ^ 4 := by
    rw [paperAutoJet4_def, hdu, hdv]; exact (congrArg (fun z ↦ 6 * c ^ 2 * z +
      0 * iteratedDeriv 3 _ 0) (hd 2)).trans (by norm_num [Nat.factorial]; ring)
  have hp5 : paperAutoJet5 (cubicAccelAuto xi) (fun t ↦ invLinearResponse t xi) 0 = -36 * c ^ 5 :=
    by rw [paperAutoJet5_def, hdu, hdv]; exact (congrArg (fun z ↦ 6 * c ^ 2 * z +
        0 * iteratedDeriv 4 _ 0) (hd 3)).trans (by norm_num [Nat.factorial]; ring)
  have hi4 : iteratedDeriv 4 (fun t ↦ invLinearResponse t xi) 0 = 24 * c ^ 4 :=
    (hd 4).trans (by norm_num [Nat.factorial]; ring)
  have hi5 : iteratedDeriv 5 (fun t ↦ invLinearResponse t xi) 0 = -120 * c ^ 5 :=
    (hd 5).trans (by norm_num [Nat.factorial]; ring)
  rw [paperJet4_const_time, paperJet5_const_time, hi4, hi5, hp4, hp5]
  exact ⟨by have := pow_pos hc 4; linarith, by have := pow_pos hc 4; linarith,
    by have := pow_pos hc 5; linarith, by have := pow_pos hc 5; linarith⟩
/-- Autonomous cubic Duffing acceleration law `f(ξ, x, v) = -(ξ_0 / 100) * (1 + ξ_1 * x^2) * x`. -/
noncomputable def duffingAccelAuto (xi : Fin 2 → ℝ) (x _v : ℝ) : ℝ :=
  -(xi 0 / 100) * (1 + xi 1 * x ^ 2) * x
theorem duffingAccelAuto_def (xi : Fin 2 → ℝ) (x v : ℝ) :
    duffingAccelAuto xi x v = -(xi 0 / 100) * (1 + xi 1 * x ^ 2) * x := rfl
/-- Beta × Uniform product probability measure for the Section 6.3 Duffing oscillator. -/
noncomputable def duffingProductMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi ![intervalBetaMeasure 340 460 2 5, uniformMeasure (-30) (-20)]
theorem duffingProductMeasure_def : duffingProductMeasure =
    Measure.pi ![intervalBetaMeasure 340 460 2 5, uniformMeasure (-30) (-20)] := rfl
private lemma isProbabilityMeasure_duffingMarginals (i : Fin 2) :
    IsProbabilityMeasure (![intervalBetaMeasure 340 460 2 5, uniformMeasure (-30) (-20)] i) := by
  fin_cases i
  · exact isProbabilityMeasure_intervalBetaMeasure (by norm_num) (by norm_num)
  · exact isProbabilityMeasure_uniformMeasure (by norm_num)
/-- `Papers.arxiv_2105_10544.duffingProductMeasure` is a probability measure on `Fin 2 → ℝ`. -/
theorem isProbabilityMeasure_duffingProductMeasure :
    IsProbabilityMeasure duffingProductMeasure := by
  have _ := isProbabilityMeasure_duffingMarginals; rw [duffingProductMeasure_def]; infer_instance
/-- Exact fourth-derivative discrepancy at `t = 0` for any `C⁴` trajectory `u` of the cubic Duffing
ODE `u'' = duffingAccelAuto xi u u'` with `u(0) = 1 / 20` and `u'(0) = 1 / 5`. -/
theorem iteratedDeriv_four_sub_paperAutoJet4_duffingAccelAuto (xi : Fin 2 → ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hode : ∀ t, iteratedDeriv 2 u t = duffingAccelAuto xi (u t) (deriv u t))
    (hu0 : u 0 = 1 / 20) (hv0 : deriv u 0 = 1 / 5) :
    iteratedDeriv 4 u 0 - paperAutoJet4 (duffingAccelAuto xi) u 0 =
      -(6 * xi 1 * xi 0 / 100) * (1 / 5) ^ 2 * (1 / 20) := by
  rw [iteratedDeriv_four_eq_exactNonlinearJet4 (f := fun _ ↦ duffingAccelAuto xi) hu
    (by unfold duffingAccelAuto; fun_prop) hode 0]
  have hdv : deriv (fun y ↦ duffingAccelAuto xi (u 0) y) (deriv u 0) = 0 := by
    simp [duffingAccelAuto_def]
  change exactNonlinearJet4 (fun _ x _ ↦ -(xi 0 / 100) * (1 + xi 1 * x ^ 2) * x) u 0 - _ = _
  rw [exactNonlinearJet4_duffing (xi 0) 100 (xi 1) u 0, paperAutoJet4_def,
    show (fun x ↦ duffingAccelAuto xi x (deriv u 0)) =
      fun x ↦ -(xi 0 / 100) * (1 + xi 1 * x ^ 2) * x from rfl,
    deriv_duffing_cubic (xi 0 / 100) (xi 1) (u 0), hdv, hu0, hv0]; ring
/-- **Counterexample 2B**: almost surely under `duffingProductMeasure`, every `C⁴` solution `u` of
the Section 6.3 cubic Duffing ODE with `u(0) = 1 / 20`, `u'(0) = 1 / 5` has
`u^{(4)}(0) ≠ paperAutoJet4 (duffingAccelAuto ξ) u 0`. -/
theorem ae_iteratedDeriv_four_ne_paperAutoJet4_duffingProductMeasure :
    ∀ᵐ xi ∂duffingProductMeasure, ∀ u : ℝ → ℝ, ContDiff ℝ 4 u →
      (∀ t, iteratedDeriv 2 u t = duffingAccelAuto xi (u t) (deriv u t)) →
      u 0 = 1 / 20 → deriv u 0 = 1 / 5 →
      iteratedDeriv 4 u 0 - paperAutoJet4 (duffingAccelAuto xi) u 0 =
          -(6 * xi 1 * xi 0 / 100) * (1 / 5) ^ 2 * (1 / 20) ∧
        iteratedDeriv 4 u 0 ≠ paperAutoJet4 (duffingAccelAuto xi) u 0 := by
  have _ := isProbabilityMeasure_duffingMarginals
  have hae_beta : ∀ᵐ x ∂(intervalBetaMeasure 340 460 2 5), x ∈ Set.Ioo (340 : ℝ) 460 := by
    rw [intervalBetaMeasure_def]
    refine (ae_map_iff (by fun_prop : Measurable fun x : ℝ ↦ 340 + (460 - 340) * x).aemeasurable
      measurableSet_Ioo).mpr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 2 5] with x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [duffingProductMeasure_def]
  filter_upwards [(Measure.quasiMeasurePreserving_eval _ 0).ae hae_beta,
    (Measure.quasiMeasurePreserving_eval _ 1).ae ae_mem_Ioc_uniformMeasure]
    with xi hxi0 hxi1 u hu hode hu0 hv0
  have hgap := iteratedDeriv_four_sub_paperAutoJet4_duffingAccelAuto xi hu hode hu0 hv0
  exact ⟨hgap, fun heq ↦ by rw [heq, sub_self] at hgap; nlinarith [hxi0.1, hxi1.2]⟩
end HigherTotalDerivatives

/-! ### 3. Enriched Stochastic Flow Map and Dimension-Independent FSC Subspace Bounds -/

section EnrichedFlowMap
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} (M : ℕ)
  (jetOp : Fin M → ℝ → Lp ℝ 2 μ × Lp ℝ 2 μ → Lp ℝ 2 μ) (t_i h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ)
/-- Enriched stochastic flow map `φ̂(M)` of order `M` on `Lp ℝ 2 μ`. -/
noncomputable def enrichedFlowMap : Fin (M + 2) → Lp ℝ 2 μ :=
  Fin.cases (stochasticFlowDisp M h ŝ) <|
    Fin.cases (stochasticFlowVel M h ŝ) fun j ↦ jetOp j (t_i + h) (stochasticFlowMap M h ŝ)
theorem enrichedFlowMap_def : enrichedFlowMap M jetOp t_i h ŝ =
    (Fin.cases (stochasticFlowDisp M h ŝ) <|
      Fin.cases (stochasticFlowVel M h ŝ) fun j ↦
        jetOp j (t_i + h) (stochasticFlowMap M h ŝ)) := rfl
@[simp, grind =]
theorem enrichedFlowMap_zero_idx : enrichedFlowMap M jetOp t_i h ŝ 0 = stochasticFlowDisp M h ŝ :=
  rfl
@[simp, grind =]
theorem enrichedFlowMap_one_idx : enrichedFlowMap M jetOp t_i h ŝ 1 = stochasticFlowVel M h ŝ := by
  rw [show (1 : Fin (M + 2)) = (0 : Fin (M + 1)).succ by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < M + 2)]]; rfl
@[simp, grind =]
theorem enrichedFlowMap_succ_succ (j : Fin M) : enrichedFlowMap M jetOp t_i h ŝ j.succ.succ =
    jetOp j (t_i + h) (stochasticFlowMap M h ŝ) := rfl
/-- Zero-step consistency identity `φ̂(M)(0, ŝ) = ŝ` when `ŝ (j + 2) = jetOp j t_i (ŝ 0, ŝ 1)`. -/
theorem enrichedFlowMap_zero_step (hjet : ∀ j : Fin M, ŝ j.succ.succ = jetOp j t_i (ŝ 0, ŝ 1)) :
    enrichedFlowMap M jetOp t_i 0 ŝ = ŝ := by
  ext k; refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i) k
  · simp
  · rw [show (0 : Fin (M + 1)).succ = (1 : Fin (M + 2)) by
      ext; simp [Nat.mod_eq_of_lt (by omega : 1 < M + 2)], enrichedFlowMap_one_idx,
      stochasticFlowVel_zero]
  · rw [enrichedFlowMap_succ_succ, add_zero, stochasticFlowMap_zero, ← hjet j]
end EnrichedFlowMap

section FSCSubspace
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsFiniteMeasure μ]
/-- Flow-driven spectral chaos (FSC) subspace spanned in `Lp ℝ 2 μ` by `rfsUnit μ` and `ŝ`. -/
noncomputable def fscFlowSubspace (M : ℕ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (insert (rfsUnit μ) (Set.range ŝ))
theorem fscFlowSubspace_def (M : ℕ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    fscFlowSubspace M ŝ = Submodule.span ℝ (insert (rfsUnit μ) (Set.range ŝ)) := rfl
@[simp]
theorem stochasticFlowDisp_mem_fscFlowSubspace (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    stochasticFlowDisp M h ŝ ∈ fscFlowSubspace M ŝ := by
  rw [stochasticFlowDisp_def]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j.castSucc, rfl⟩))
@[simp]
theorem stochasticFlowVel_mem_fscFlowSubspace (M : ℕ) (h : ℝ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    stochasticFlowVel M h ŝ ∈ fscFlowSubspace M ŝ := by
  rw [stochasticFlowVel_def]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j.succ, rfl⟩))
private lemma fscFlowSubspace_eq_span_range_cons (M : ℕ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    fscFlowSubspace M ŝ = Submodule.span ℝ (Set.range (Fin.cons (rfsUnit μ) ŝ)) := by
  rw [fscFlowSubspace_def, Fin.range_cons]
/-- `Papers.arxiv_2105_10544.fscFlowSubspace` is always finite-dimensional over `ℝ`. -/
instance finiteDimensional_fscFlowSubspace (M : ℕ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    FiniteDimensional ℝ (fscFlowSubspace M ŝ) :=
  fscFlowSubspace_eq_span_range_cons M ŝ ▸ FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
/-- **Dimension-independent rank bound**: `Module.finrank ℝ (fscFlowSubspace M ŝ) ≤ M + 3`. -/
theorem finrank_fscFlowSubspace_le (M : ℕ) (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    Module.finrank ℝ (fscFlowSubspace M ŝ) ≤ M + 3 := by
  rw [fscFlowSubspace_eq_span_range_cons]; simpa only [Set.finrank, Fintype.card_fin] using
    finrank_range_le_card (R := ℝ) (Fin.cons (rfsUnit μ) ŝ)
/-- Exact `M + 3` dimension of `fscFlowSubspace M ŝ` for linearly independent generators. -/
theorem finrank_fscFlowSubspace_eq_of_linearIndependent (M : ℕ) {ŝ : Fin (M + 2) → Lp ℝ 2 μ}
    (hli : LinearIndependent ℝ (Fin.cons (rfsUnit μ) ŝ)) :
    Module.finrank ℝ (fscFlowSubspace M ŝ) = M + 3 := by
  rw [fscFlowSubspace_eq_span_range_cons, finrank_span_eq_card hli, Fintype.card_fin]
/-- Lower bound `4 ≤ finrank` for `1 ≤ M` and linearly independent `Fin.cons (rfsUnit μ) ŝ`. -/
theorem four_le_finrank_fscFlowSubspace_of_linearIndependent {M : ℕ} (hM : 1 ≤ M)
    {ŝ : Fin (M + 2) → Lp ℝ 2 μ} (hli : LinearIndependent ℝ (Fin.cons (rfsUnit μ) ŝ)) :
    4 ≤ Module.finrank ℝ (fscFlowSubspace M ŝ) := by
  rw [finrank_fscFlowSubspace_eq_of_linearIndependent M hli]; omega
end FSCSubspace

section DimensionIndependence
/-- Sharpness witness on `Lp ℝ 2 (uniformMeasure 340 460)` attaining `finrank = M + 3`. -/
theorem exists_finrank_fscFlowSubspace_eq (M : ℕ) :
    ∃ ŝ : Fin (M + 2) → Lp ℝ 2 (uniformMeasure 340 460),
      Module.finrank ℝ (fscFlowSubspace M ŝ) = M + 3 := by
  have hab : (340 : ℝ) < 460 := by norm_num
  let Ψ := probLegendreLp 340 460 hab
  let ŝ : Fin (M + 2) → Lp ℝ 2 (uniformMeasure 340 460) := fun j ↦ Ψ (j.1 + 1)
  refine ⟨ŝ, finrank_fscFlowSubspace_eq_of_linearIndependent M ?_⟩
  have hli := linearIndependent_of_isRandomOrthogonalFamily
    (isRandomOrthogonalFamily_probLegendreLp 340 460 hab)
  have heq : Fin.cons (rfsUnit (uniformMeasure 340 460)) ŝ = fun i : Fin (M + 3) ↦ Ψ i.1 := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Ψ, ŝ, probLegendreLp_zero]
  rw [heq]; exact hli.comp (fun i : Fin (M + 3) ↦ i.1) Fin.val_injective
/-- **Central FSC Subspace and Dimension-Independence Theorem** on `Fin d → ℝ`. -/
theorem fsc_flowSubspace_dimension_independent (d M : ℕ) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (ŝ : Fin (M + 2) → Lp ℝ 2 μ) (t t_i : ℝ) :
    stochasticFlowDisp M (t - t_i) ŝ ∈ fscFlowSubspace M ŝ ∧
      stochasticFlowVel M (t - t_i) ŝ ∈ fscFlowSubspace M ŝ ∧
      Module.finrank ℝ (fscFlowSubspace M ŝ) ≤ M + 3 :=
  ⟨stochasticFlowDisp_mem_fscFlowSubspace M (t - t_i) ŝ,
    stochasticFlowVel_mem_fscFlowSubspace M (t - t_i) ŝ, finrank_fscFlowSubspace_le M ŝ⟩
/-- Dimension `C(d + p, p)` of the `d`-variate total-degree-`p` polynomial chaos basis. -/
def totalDegreeChaosDim (d p : ℕ) : ℕ := (d + p).choose p
theorem totalDegreeChaosDim_def (d p : ℕ) : totalDegreeChaosDim d p = (d + p).choose p := rfl
@[simp, grind =]
theorem totalDegreeChaosDim_zero_right (d : ℕ) : totalDegreeChaosDim d 0 = 1 := by
  simp [totalDegreeChaosDim_def]
/-- `totalDegreeChaosDim d p` equals `(MvPolynomial.principalLatticeFinset d p).card`. -/
theorem totalDegreeChaosDim_eq_card_principalLatticeFinset (d p : ℕ) :
    totalDegreeChaosDim d p = (MvPolynomial.principalLatticeFinset d p).card :=
  (MvPolynomial.card_principalLatticeFinset d p).symm
/-- `totalDegreeChaosDim d p` equals `finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)`. -/
theorem totalDegreeChaosDim_eq_finrank_restrictTotalDegree (d p : ℕ) : totalDegreeChaosDim d p =
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :=
  (MvPolynomial.finrank_restrictTotalDegree d p).symm
/-- For polynomial degree `1 ≤ p`, `d + 1 ≤ totalDegreeChaosDim d p`. -/
theorem add_one_le_totalDegreeChaosDim (d : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    d + 1 ≤ totalDegreeChaosDim d p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction k with
  | zero => simp [totalDegreeChaosDim_def]
  | succ k ih =>
    have hstep : totalDegreeChaosDim d (k + 1) ≤ totalDegreeChaosDim d (k + 2) := by
      rw [totalDegreeChaosDim_def, totalDegreeChaosDim_def]
      have hsucc : (d + (k + 2)).choose (k + 2) =
          (d + (k + 1)).choose (k + 1) + (d + (k + 1)).choose (k + 2) := by
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
          Nat.choose_succ_succ (d + (k + 1)) (k + 1)
      omega
    exact le_trans (ih (by omega)) hstep
/-- For `1 ≤ p`, `totalDegreeChaosDim d p → ∞` as `d → ∞`. -/
theorem tendsto_totalDegreeChaosDim_atTop {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun d ↦ totalDegreeChaosDim d p) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono
    (fun d ↦ (Nat.le_succ d).trans (add_one_le_totalDegreeChaosDim d hp)) Filter.tendsto_id
/-- Quantitative threshold: for `1 ≤ p` and `M + 3 ≤ d`, `finrank (fscFlowSubspace M ŝ)` is
strictly smaller than `totalDegreeChaosDim d p`. -/
theorem finrank_fscFlowSubspace_lt_totalDegreeChaosDim_of_le {d M p : ℕ} (hp : 1 ≤ p)
    (hd : M + 3 ≤ d) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (ŝ : Fin (M + 2) → Lp ℝ 2 μ) :
    Module.finrank ℝ (fscFlowSubspace M ŝ) < totalDegreeChaosDim d p := by
  have h1 := finrank_fscFlowSubspace_le M ŝ; have h2 := add_one_le_totalDegreeChaosDim d hp; omega
/-- **Asymptotic dimension advantage of FSC over total-degree gPC** as `d → ∞`. -/
theorem eventually_finrank_fscFlowSubspace_lt_totalDegreeChaosDim (M : ℕ) {p : ℕ} (hp : 1 ≤ p)
    (μ : (d : ℕ) → Measure (Fin d → ℝ)) [∀ d, IsFiniteMeasure (μ d)]
    (ŝ : (d : ℕ) → Fin (M + 2) → Lp ℝ 2 (μ d)) :
    ∀ᶠ d in Filter.atTop,
      Module.finrank ℝ (fscFlowSubspace (μ := μ d) M (ŝ d)) < totalDegreeChaosDim d p := by
  filter_upwards [(tendsto_totalDegreeChaosDim_atTop hp).eventually_gt_atTop (M + 3)] with d hd
  exact lt_of_le_of_lt (finrank_fscFlowSubspace_le M (ŝ d)) hd
end DimensionIndependence
end Papers.arxiv_2105_10544
