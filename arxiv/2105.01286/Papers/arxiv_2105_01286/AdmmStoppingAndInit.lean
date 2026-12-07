module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Fu, Lei Xing, Stephen Boyd, "Operator
   Splitting for Adaptive Radiation Therapy with Nonlinear Health Dynamics", arXiv:2105.01286
   (v1), https://arxiv.org/abs/2105.01286. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01286.OperatorSplitting
public import Papers.arxiv_2105_01286.SequentialConvex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# ADMM Residuals, Stopping Criterion, Initialization Heuristic, and Clinical Prostate Instance

This module formalizes the remaining components of Section 6.2 (``) and the
clinical prostate IMRT example of Section 6.3 (``, Table 1,
``) of Fu, Xing, and Boyd (arXiv:2105.01286v2):

1. **Primal and dual residuals & stopping criterion** (Equations (15)–(17),
   `` and ``): definitions of $r_{\text{prim}}^k$,
   $r_{\text{dual}}^k$, adaptive tolerances $\epsilon_{\text{prim}}, \epsilon_{\text{dual}}$,
   positivity of tolerances, and exact saddle-point / consensus optimality when both residuals
   vanish at a fixed point of Algorithm 6.1.
2. **Two-stage initialization heuristic** (Problems (13) and (14), `` and
   ``): static single-session problem (13) with convexity under affine LQ
   dynamics ($\beta_0 = 0$) and a constructive counterexample showing nonconvexity when
   $\beta_{0,i} > 0$, followed by the scalar-rescaled dynamic problem (14) and its exact
   feasibility bridge to Problem (4) when slack vanishes.
3. **Clinical prostate IMRT benchmark** (``, Table 1): full 7-structure,
   45-session, 34,848-beam instance, penalty convexity/monotonicity verification, and closed-form
   untreated PTV progression showing that active irradiation is required.

## Main declarations

* `Papers.arxiv_2105_01286.admmPrimalResidual`,
  `Papers.arxiv_2105_01286.admmDualResidual`,
  `Papers.arxiv_2105_01286.admmPrimalTol`, `Papers.arxiv_2105_01286.admmDualTol`,
  `Papers.arxiv_2105_01286.IsAdmmStopping`,
  `Papers.arxiv_2105_01286.isAdmmSaddlePoint_of_zero_residuals`,
  `Papers.arxiv_2105_01286.isConsensusSolution_of_zero_residuals`: ADMM stopping criterion and
  fixed-point optimality.
* `Papers.arxiv_2105_01286.staticInitObjective`,
  `Papers.arxiv_2105_01286.IsStaticInitFeasible`,
  `Papers.arxiv_2105_01286.IsStaticInitSolution`,
  `Papers.arxiv_2105_01286.convex_setOf_isStaticInitFeasible_zero_beta`,
  `Papers.arxiv_2105_01286.exists_staticInitFeasible_not_convex_pos_beta`: Problem (13) and
  convexity analysis.
* `Papers.arxiv_2105_01286.scaledInitObjective`,
  `Papers.arxiv_2105_01286.IsScaledInitFeasible`,
  `Papers.arxiv_2105_01286.IsScaledInitSolution`,
  `Papers.arxiv_2105_01286.IsScaledInitFeasible.toIsOptimalControlFeasible_of_zero_slack`:
  Problem (14) and exact feasibility bridge.
* `Papers.arxiv_2105_01286.prostateTargets`, `Papers.arxiv_2105_01286.prostateAlpha`,
  `Papers.arxiv_2105_01286.prostateBeta`, `Papers.arxiv_2105_01286.prostateGamma`,
  `Papers.arxiv_2105_01286.prostateInitHealth`, `Papers.arxiv_2105_01286.prostateHealthBounds`,
  `Papers.arxiv_2105_01286.prostateDoseBounds`, `Papers.arxiv_2105_01286.prostateBeamBounds`,
  `Papers.arxiv_2105_01286.prostateHealthPenalty`,
  `Papers.arxiv_2105_01286.prostateDosePenalty`,
  `Papers.arxiv_2105_01286.prostate_untreated_not_healthBounded`: Section 6.3 Table 1 clinical
  prostate IMRT instance.

## Source correspondence

* Section 6.2 (``), Equations (15)–(17) (``,
  ``): `admmPrimalResidual`, `admmDualResidual`, `admmPrimalTol`,
  `admmDualTol`, `IsAdmmStopping`, `isAdmmSaddlePoint_of_zero_residuals`,
  `isConsensusSolution_of_zero_residuals`.
* Section 6.2, Problem (13) (``): `staticInitObjective`,
  `staticInitSlackWeight`, `IsStaticInitFeasible`, `IsStaticInitSolution`,
  `convex_setOf_isStaticInitFeasible_zero_beta`, `exists_staticInitFeasible_not_convex_pos_beta`.
* Section 6.2, Problem (14) (``): `scaledInitObjective`,
  `IsScaledInitFeasible`, `IsScaledInitSolution`, `scaledInit_dose_eq_doseMap_smul_of_one`,
  `IsScaledInitFeasible.toIsOptimalControlFeasible_of_zero_slack`.
* Section 6.3 (``), Table 1 (``):
  `prostateTargets`, `prostateAlpha`, `prostateBeta`, `prostateGamma`, `prostateInitHealth`,
  `prostateHealthBounds`, `prostateDoseBounds`, `prostateBeamBounds`, `prostateHealthPenalty`,
  `prostateDosePenalty`, `prostate_beta_pos`, `prostate_healthPenalty_monotone`,
  `prostate_dosePenalty_convex`, `prostate_untreated_rollout`,
  `prostate_untreated_not_healthBounded`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_01286

open Finset

section AdmmStopping

variable {T K n : ℕ}

/-- Primal consensus residual $r_{\text{prim}}^k = d^k - \tilde d^k$ in Equation (15)
(``). -/
def admmPrimalResidual (d dTilde : Fin T → Fin K → ℝ) : Fin T → Fin K → ℝ :=
  d - dTilde

/-- Definitional unfolding of `admmPrimalResidual`. -/
theorem admmPrimalResidual_def (d dTilde : Fin T → Fin K → ℝ) :
    admmPrimalResidual d dTilde = d - dTilde := by rfl

@[simp, grind =]
theorem admmPrimalResidual_apply (d dTilde : Fin T → Fin K → ℝ) (t : Fin T) (i : Fin K) :
    admmPrimalResidual d dTilde t i = d t i - dTilde t i := by rfl

/-- Dual residual $r_{\text{dual}}^k = \rho(\tilde d^k - \tilde d^{k-1})$ in Equation (16)
(``). -/
def admmDualResidual (ρ : ℝ) (dTilde dTildePrev : Fin T → Fin K → ℝ) : Fin T → Fin K → ℝ :=
  ρ • (dTilde - dTildePrev)

/-- Definitional unfolding of `admmDualResidual`. -/
theorem admmDualResidual_def (ρ : ℝ) (dTilde dTildePrev : Fin T → Fin K → ℝ) :
    admmDualResidual ρ dTilde dTildePrev = ρ • (dTilde - dTildePrev) := by rfl

@[simp, grind =]
theorem admmDualResidual_apply (ρ : ℝ) (dTilde dTildePrev : Fin T → Fin K → ℝ)
    (t : Fin T) (i : Fin K) :
    admmDualResidual ρ dTilde dTildePrev t i = ρ * (dTilde t i - dTildePrev t i) := by rfl

/-- Primal residual stopping tolerance
$\epsilon_{\text{prim}} = \epsilon_{\text{abs}}\sqrt{TK} + \epsilon_{\text{rel}}\max(\|d^k\|_2,
\|\tilde d^k\|_2)$ in Section 6.2. -/
def admmPrimalTol (εAbs εRel : ℝ) (d dTilde : Fin T → Fin K → ℝ) : ℝ :=
  εAbs * Real.sqrt ((T * K : ℕ) : ℝ) + εRel * max ‖toDoseSpace d‖ ‖toDoseSpace dTilde‖

/-- Definitional unfolding of `admmPrimalTol`. -/
theorem admmPrimalTol_def (εAbs εRel : ℝ) (d dTilde : Fin T → Fin K → ℝ) :
    admmPrimalTol εAbs εRel d dTilde =
      εAbs * Real.sqrt ((T * K : ℕ) : ℝ) + εRel * max ‖toDoseSpace d‖ ‖toDoseSpace dTilde‖ := by
  rfl

/-- Dual residual stopping tolerance
$\epsilon_{\text{dual}} = \epsilon_{\text{abs}}\sqrt{TK} + \epsilon_{\text{rel}}\|u^k\|_2$
in Section 6.2. -/
def admmDualTol (εAbs εRel : ℝ) (u : Fin T → Fin K → ℝ) : ℝ :=
  εAbs * Real.sqrt ((T * K : ℕ) : ℝ) + εRel * ‖toDoseSpace u‖

/-- Definitional unfolding of `admmDualTol`. -/
theorem admmDualTol_def (εAbs εRel : ℝ) (u : Fin T → Fin K → ℝ) :
    admmDualTol εAbs εRel u = εAbs * Real.sqrt ((T * K : ℕ) : ℝ) + εRel * ‖toDoseSpace u‖ := by
  rfl

/-- ADMM residual stopping criterion (Equation (17), ``):
$\|r_{\text{prim}}^k\|_2 \le \epsilon_{\text{prim}}$ and
$\|r_{\text{dual}}^k\|_2 \le \epsilon_{\text{dual}}$. -/
def IsAdmmStopping (ρ εAbs εRel : ℝ) (d dTilde dTildePrev u : Fin T → Fin K → ℝ) : Prop :=
  ‖toDoseSpace (admmPrimalResidual d dTilde)‖ ≤ admmPrimalTol εAbs εRel d dTilde ∧
    ‖toDoseSpace (admmDualResidual ρ dTilde dTildePrev)‖ ≤ admmDualTol εAbs εRel u

/-- Definitional unfolding of `IsAdmmStopping`. -/
theorem isAdmmStopping_iff (ρ εAbs εRel : ℝ) (d dTilde dTildePrev u : Fin T → Fin K → ℝ) :
    IsAdmmStopping ρ εAbs εRel d dTilde dTildePrev u ↔
      ‖toDoseSpace (admmPrimalResidual d dTilde)‖ ≤ admmPrimalTol εAbs εRel d dTilde ∧
        ‖toDoseSpace (admmDualResidual ρ dTilde dTildePrev)‖ ≤ admmDualTol εAbs εRel u := by
  rfl

/-- Strict positivity of `admmPrimalTol` when `0 < εAbs`, `0 ≤ εRel`, `0 < T`, and `0 < K`. -/
theorem admmPrimalTol_pos {εAbs εRel : ℝ} (hAbs : 0 < εAbs) (hRel : 0 ≤ εRel)
    (hT : 0 < T) (hK : 0 < K) (d dTilde : Fin T → Fin K → ℝ) :
    0 < admmPrimalTol εAbs εRel d dTilde := by
  rw [admmPrimalTol_def]
  have hTK : (0 : ℝ) < ((T * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT hK)
  have hsq : 0 < Real.sqrt ((T * K : ℕ) : ℝ) := Real.sqrt_pos.mpr hTK
  have hmax : 0 ≤ max ‖toDoseSpace d‖ ‖toDoseSpace dTilde‖ :=
    le_max_of_le_left (norm_nonneg _)
  nlinarith

/-- Strict positivity of `admmDualTol` when `0 < εAbs`, `0 ≤ εRel`, `0 < T`, and `0 < K`. -/
theorem admmDualTol_pos {εAbs εRel : ℝ} (hAbs : 0 < εAbs) (hRel : 0 ≤ εRel)
    (hT : 0 < T) (hK : 0 < K) (u : Fin T → Fin K → ℝ) :
    0 < admmDualTol εAbs εRel u := by
  rw [admmDualTol_def]
  have hTK : (0 : ℝ) < ((T * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT hK)
  have hsq : 0 < Real.sqrt ((T * K : ℕ) : ℝ) := Real.sqrt_pos.mpr hTK
  have hn : 0 ≤ ‖toDoseSpace u‖ := norm_nonneg _
  nlinarith

/-- Vanishing primal residual is equivalent to exact dose consensus $d = \tilde d$. -/
theorem admmPrimalResidual_eq_zero_iff (d dTilde : Fin T → Fin K → ℝ) :
    admmPrimalResidual d dTilde = 0 ↔ d = dTilde := by
  rw [admmPrimalResidual_def, sub_eq_zero]

/-- For `ρ ≠ 0`, vanishing dual residual is equivalent to $\tilde d = \tilde d_{\text{prev}}$. -/
theorem admmDualResidual_eq_zero_iff {ρ : ℝ} (hρ : ρ ≠ 0) (dTilde dTildePrev : Fin T → Fin K → ℝ) :
    admmDualResidual ρ dTilde dTildePrev = 0 ↔ dTilde = dTildePrev := by
  rw [admmDualResidual_def, smul_eq_zero, or_iff_right hρ, sub_eq_zero]

/-- **Zero-residual ADMM saddle-point certificate** (Section 6.1): under affine LQ health
dynamics ($\beta_t = 0$) and convex sessionwise penalties, if `(b, d, h, dTilde, u)` solves the
beam and health ADMM subproblems and updates the dual variable with vanishing primal and dual
residuals ($r_{\text{prim}} = 0$, $r_{\text{dual}} = 0$), then
`(toDoseSpace d, toDoseSpace dTilde, -(ρ • toDoseSpace u))` is an `ADMM.IsAdmmSaddlePoint`. -/
theorem isAdmmSaddlePoint_of_zero_residuals (targets : Set (Fin K))
    {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (h₀ : Fin K → ℝ) (α γ : Fin T → Fin K → ℝ)
    (hφ_conv : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | φ t p.1 ≤ (p.2 : EReal)})
    (hψ_conv : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | ψ t p.1 ≤ (p.2 : EReal)})
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    {ρ : ℝ} (hρ : 0 < ρ)
    {dTildePrev uPrev : Fin T → Fin K → ℝ}
    {b : Fin T → Fin n → ℝ} {d h dTilde u : Fin T → Fin K → ℝ}
    (hBeam : IsBeamSubproblemSol φ A B D ρ dTildePrev uPrev b d)
    (hHealth : IsHealthSubproblemSol targets ψ h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t))
      D H ρ d uPrev h dTilde)
    (hu : u = adaRadAdmmDualUpdate uPrev d dTilde)
    (hprim : admmPrimalResidual d dTilde = 0)
    (hdual : admmDualResidual ρ dTilde dTildePrev = 0)
    (hφ_top : totalDosePenalty φ d ≠ ⊤)
    (hψ_top : totalHealthPenalty ψ
      (rolloutHealth h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t)) dTilde) ≠ ⊤) :
    ADMM.IsAdmmSaddlePoint
      (beamEffObj φ A B D)
      (healthEffObj targets ψ h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t)) D H)
      (ContinuousLinearMap.id ℝ (DoseSpace T K))
      (-ContinuousLinearMap.id ℝ (DoseSpace T K)) 0
      (toDoseSpace d) (toDoseSpace dTilde) (-(ρ • toDoseSpace u)) := by
  set f₀ := fun t ↦ lqHealthStep (α t) 0 (γ t)
  have hd_eq : d = dTilde := (admmPrimalResidual_eq_zero_iff d dTilde).mp hprim
  have hprev_eq : dTilde = dTildePrev :=
    (admmDualResidual_eq_zero_iff hρ.ne' dTilde dTildePrev).mp hdual
  have hu_eq : u = uPrev := by
    rw [hu, adaRadAdmmDualUpdate_def, hd_eq, add_sub_cancel_right]
  obtain ⟨hb_feas_sub, hxmin⟩ :=
    (isBeamSubproblemSol_iff_isAdmmZMin hφ_bot A B D ρ dTildePrev uPrev b d).mp hBeam
  obtain ⟨_, hz_mem, hzmin⟩ :=
    (isHealthSubproblemSol_iff_isAdmmZMin targets hψ_bot h₀ f₀ D H ρ d uPrev h dTilde).mp hHealth
  have hod : ∀ w : Fin T → Fin K → ℝ, ofDoseSpace (toDoseSpace w) = w :=
    fun w ↦ by ext t i; exact ofDoseSpace_toDoseSpace w t i
  have hx_mem : toDoseSpace d ∈ BeamFeasibleSet A B D := by
    obtain ⟨hA, hD, hB⟩ := (forall_isSessionBeamFeasible_iff A B D b d).mp hb_feas_sub
    rw [mem_beamFeasibleSet_iff, hod]; exact ⟨b, hA, hD, hB⟩
  rw [← hprev_eq, ← hd_eq, ← hu_eq] at hxmin
  rw [← hd_eq, ← hu_eq] at hzmin
  set fEff := beamEffObj φ A B D
  set gEff := healthEffObj targets ψ h₀ f₀ D H
  set x := toDoseSpace d
  set lam := -(ρ • toDoseSpace u)
  set idOp := ContinuousLinearMap.id ℝ (DoseSpace T K)
  have hf_bot : ∀ w, fEff w ≠ ⊥ := beamEffObj_ne_bot hφ_bot A B D
  have hg_bot : ∀ w, gEff w ≠ ⊥ := healthEffObj_ne_bot hψ_bot targets h₀ f₀ D H
  have hf_conv : Convex ℝ {p : DoseSpace T K × ℝ | fEff p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_beamEffObj hφ_bot hφ_conv A B D
  have hg_conv : Convex ℝ {p : DoseSpace T K × ℝ | gEff p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_healthEffObj_zero_beta hψ_bot hψ_conv targets h₀ α γ D H
  have hx_top : fEff x ≠ ⊤ := by
    dsimp only [fEff, x]
    rw [beamEffObj_apply, VariationalAnalysis.charIndicator_of_mem hx_mem, add_zero, hod]
    exact hφ_top
  have hz_top : gEff x ≠ ⊤ := by
    dsimp only [gEff, x]
    rw [healthEffObj_apply, VariationalAnalysis.charIndicator_of_mem (hd_eq ▸ hz_mem),
      add_zero, hod]
    exact hd_eq ▸ hψ_top
  rw [← hd_eq]
  have hfeas0 : ContinuousLinearMap.id ℝ (DoseSpace T K) x +
      (-ContinuousLinearMap.id ℝ (DoseSpace T K)) (toDoseSpace d) = 0 := by
    simp [x]
  rw [ADMM.isAdmmSaddlePoint_iff]
  refine ⟨fun lam₁ ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · rw [ADMM.admmLagrangian_of_feasible fEff gEff hfeas0,
      ADMM.admmLagrangian_of_feasible fEff gEff hfeas0]
  · rw [ADMM.admmLagrangian_of_feasible fEff gEff hfeas0, ADMM.admmLagrangian_def]
    simp only [neg_apply, sub_zero]
    by_cases hw₁ : fEff w₁ = ⊤
    · rw [hw₁, EReal.top_add_of_ne_bot (hg_bot w₂), EReal.top_add_coe]; exact le_top
    by_cases hw₂ : gEff w₂ = ⊤
    · rw [hw₂, EReal.add_top_of_ne_bot (hf_bot w₁), EReal.top_add_coe]; exact le_top
    have hsx := ADMM.subgrad_of_isAdmmZMin hρ hf_conv hf_bot hxmin hw₁
    have hsz := ADMM.subgrad_of_isAdmmZMin hρ hg_conv hg_bot hzmin hw₂
    simp only [idOp, ContinuousLinearMap.id_apply, neg_apply, sub_zero, add_neg_cancel,
      neg_add_cancel, smul_zero, add_zero] at hsx hsz
    rw [← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hz_top (hg_bot x),
      ← EReal.coe_toReal hw₁ (hf_bot w₁), ← EReal.coe_toReal hw₂ (hg_bot w₂),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [idOp, ContinuousLinearMap.id_apply]
    have hlin : inner ℝ lam (w₁ + -w₂) = inner ℝ lam (w₁ - x) + inner ℝ lam (-(w₂ - x)) := by
      rw [← inner_add_right]; congr 1; abel
    linarith

/-- Under the hypotheses of `isAdmmSaddlePoint_of_zero_residuals`, `(b, d, dTilde, h)` is an
exact consensus solution (`IsConsensusSolution`) of Problem (12). -/
theorem isConsensusSolution_of_zero_residuals (targets : Set (Fin K))
    {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (h₀ : Fin K → ℝ) (α γ : Fin T → Fin K → ℝ)
    (hφ_conv : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | φ t p.1 ≤ (p.2 : EReal)})
    (hψ_conv : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | ψ t p.1 ≤ (p.2 : EReal)})
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    {ρ : ℝ} (hρ : 0 < ρ)
    {dTildePrev uPrev : Fin T → Fin K → ℝ}
    {b : Fin T → Fin n → ℝ} {d dTilde h u : Fin T → Fin K → ℝ}
    (hBeam : IsBeamSubproblemSol φ A B D ρ dTildePrev uPrev b d)
    (hHealth : IsHealthSubproblemSol targets ψ h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t))
      D H ρ d uPrev h dTilde)
    (hu : u = adaRadAdmmDualUpdate uPrev d dTilde)
    (hprim : admmPrimalResidual d dTilde = 0)
    (hdual : admmDualResidual ρ dTilde dTildePrev = 0)
    (hφ_top : totalDosePenalty φ d ≠ ⊤)
    (hψ_top : totalHealthPenalty ψ
      (rolloutHealth h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t)) dTilde) ≠ ⊤) :
    IsConsensusSolution targets φ ψ h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t))
      A B D H b d dTilde h := by
  set f₀ := fun t ↦ lqHealthStep (α t) 0 (γ t)
  have hsad := isAdmmSaddlePoint_of_zero_residuals targets hφ_bot hψ_bot h₀ α γ hφ_conv hψ_conv
    A B D H hρ hBeam hHealth hu hprim hdual hφ_top hψ_top
  obtain ⟨hb_feas, _⟩ := (isBeamSubproblemSol_iff φ A B D ρ dTildePrev uPrev b d).mp hBeam
  obtain ⟨hh_feas, _⟩ :=
    (isHealthSubproblemSol_iff targets ψ h₀ f₀ D H ρ d uPrev h dTilde).mp hHealth
  obtain ⟨hA, hD, hB⟩ := (forall_isSessionBeamFeasible_iff A B D b d).mp hb_feas
  rw [isHealthSubproblemFeasible_iff] at hh_feas
  rcases hh_feas with ⟨htraj, hDTilde, hH⟩
  have hh_eq : h = rolloutHealth h₀ f₀ dTilde :=
    (isHealthTrajectory_iff_eq_rolloutHealth h₀ f₀ dTilde h).mp htraj
  have hod : ∀ x : Fin T → Fin K → ℝ, ofDoseSpace (toDoseSpace x) = x :=
    fun x ↦ by ext t i; exact ofDoseSpace_toDoseSpace x t i
  have hx_mem : toDoseSpace d ∈ BeamFeasibleSet A B D := by
    rw [mem_beamFeasibleSet_iff, hod]; exact ⟨b, hA, hD, hB⟩
  have hz_mem : toDoseSpace dTilde ∈ HealthFeasibleSet targets h₀ f₀ D H := by
    rw [mem_healthFeasibleSet_iff, hod]; exact ⟨hDTilde, hh_eq ▸ hH⟩
  have hdom : ∃ x₀ z₀, beamEffObj φ A B D x₀ ≠ ⊤ ∧ healthEffObj targets ψ h₀ f₀ D H z₀ ≠ ⊤ := by
    refine ⟨toDoseSpace d, toDoseSpace dTilde, ?_, ?_⟩
    · rw [beamEffObj_apply, VariationalAnalysis.charIndicator_of_mem hx_mem, add_zero, hod]
      exact hφ_top
    · rw [healthEffObj_apply, VariationalAnalysis.charIndicator_of_mem hz_mem, add_zero, hod]
      exact hψ_top
  obtain ⟨hd_eq, bStar, hConsStar⟩ :=
    toIsConsensusSolution_of_isAdmmSaddlePoint hφ_bot hψ_bot hdom hsad
  rw [isConsensusSolution_iff] at hConsStar ⊢
  refine ⟨?_, ?_⟩
  · rw [isConsensusFeasible_iff]
    exact ⟨htraj, hDTilde, hH, hA, hD, hB, hd_eq⟩
  · rw [hh_eq]
    exact hConsStar.2

end AdmmStopping

section InitializationHeuristic

variable {T K n : ℕ}

/-- Static single-session initialization objective
$\phi_1(d_1) + \psi_1(h_1) + \mu \mathbf{1}^T \zeta$ in Problem (13)
(``). -/
def staticInitObjective (φ₁ ψ₁ : (Fin K → ℝ) → EReal) (μ : ℝ)
    (d₁ h₁ ζ : Fin K → ℝ) : EReal :=
  φ₁ d₁ + ψ₁ h₁ + ((μ * ∑ i : Fin K, ζ i : ℝ) : EReal)

/-- Definitional unfolding of `staticInitObjective`. -/
theorem staticInitObjective_def (φ₁ ψ₁ : (Fin K → ℝ) → EReal) (μ : ℝ)
    (d₁ h₁ ζ : Fin K → ℝ) :
    staticInitObjective φ₁ ψ₁ μ d₁ h₁ ζ =
      φ₁ d₁ + ψ₁ h₁ + ((μ * ∑ i : Fin K, ζ i : ℝ) : EReal) := by rfl

/-- Default OAR slack penalty weight $\mu = \frac{1}{K - |\mathcal{T}|}$ for Problem (13). -/
def staticInitSlackWeight (targets : Set (Fin K)) [DecidablePred (· ∈ targets)] : ℝ :=
  1 / ((K - (Finset.univ.filter (· ∈ targets)).card : ℕ) : ℝ)

/-- Feasibility predicate for the static single-session initialization Problem (13)
(``):
$h_1 = f_1(h_0, d_1)$, $\zeta \ge 0$, $h_{1,i} \le H_{T,i}$ ($i \in \mathcal{T}$),
$h_{1,i} \ge H_{T,i} - \zeta_i$ ($i \notin \mathcal{T}$), $d_1 = A_1 b_1$,
$0 \le d_1 \le \sum_{t=1}^T D_t$, and $0 \le b_1 \le \sum_{t=1}^T B_t$. -/
def IsStaticInitFeasible [NeZero T] (targets : Set (Fin K))
    (h₀ : Fin K → ℝ) (f₁ : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A₁ : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    (b₁ : Fin n → ℝ) (d₁ h₁ ζ : Fin K → ℝ) : Prop :=
  h₁ = f₁ h₀ d₁ ∧
    (∀ i, 0 ≤ ζ i) ∧
    (∀ i ∈ targets, ((h₁ i : ℝ) : EReal) ≤ H ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ i) ∧
    (∀ i ∉ targets,
      H ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ i ≤ ((h₁ i + ζ i : ℝ) : EReal)) ∧
    d₁ = doseMap A₁ b₁ ∧
    (∀ i, 0 ≤ d₁ i ∧ ((d₁ i : ℝ) : EReal) ≤ ∑ t : Fin T, D t i) ∧
    (∀ j, 0 ≤ b₁ j ∧ ((b₁ j : ℝ) : EReal) ≤ ∑ t : Fin T, B t j)

/-- Definitional unfolding of `IsStaticInitFeasible`. -/
theorem isStaticInitFeasible_iff [NeZero T] (targets : Set (Fin K))
    (h₀ : Fin K → ℝ) (f₁ : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A₁ : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    (b₁ : Fin n → ℝ) (d₁ h₁ ζ : Fin K → ℝ) :
    IsStaticInitFeasible targets h₀ f₁ A₁ B D H b₁ d₁ h₁ ζ ↔
      h₁ = f₁ h₀ d₁ ∧
        (∀ i, 0 ≤ ζ i) ∧
        (∀ i ∈ targets, ((h₁ i : ℝ) : EReal) ≤ H ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ i) ∧
        (∀ i ∉ targets,
          H ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ i ≤ ((h₁ i + ζ i : ℝ) : EReal)) ∧
        d₁ = doseMap A₁ b₁ ∧
        (∀ i, 0 ≤ d₁ i ∧ ((d₁ i : ℝ) : EReal) ≤ ∑ t : Fin T, D t i) ∧
        (∀ j, 0 ≤ b₁ j ∧ ((b₁ j : ℝ) : EReal) ≤ ∑ t : Fin T, B t j) := by rfl

/-- Optimality predicate for the static initialization Problem (13) (``). -/
def IsStaticInitSolution [NeZero T] (targets : Set (Fin K))
    (φ₁ ψ₁ : (Fin K → ℝ) → EReal) (μ : ℝ)
    (h₀ : Fin K → ℝ) (f₁ : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A₁ : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal)
    (bStar : Fin n → ℝ) (dStar hStar ζStar : Fin K → ℝ) : Prop :=
  IsStaticInitFeasible targets h₀ f₁ A₁ B D H bStar dStar hStar ζStar ∧
    ∀ b₁ d₁ h₁ ζ, IsStaticInitFeasible targets h₀ f₁ A₁ B D H b₁ d₁ h₁ ζ →
      staticInitObjective φ₁ ψ₁ μ dStar hStar ζStar ≤ staticInitObjective φ₁ ψ₁ μ d₁ h₁ ζ

private lemma ereal_coe_combo_le {a b x y : ℝ} {c : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : (x : EReal) ≤ c) (hy : (y : EReal) ≤ c) :
    ((a * x + b * y : ℝ) : EReal) ≤ c := by
  rcases le_total x y with hxy | hyx
  · have hle : a * x + b * y ≤ y := by
      calc a * x + b * y ≤ a * y + b * y := by gcongr
        _ = (a + b) * y := (add_mul a b y).symm
        _ = y := by rw [hab, one_mul]
    exact (EReal.coe_le_coe_iff.mpr hle).trans hy
  · have hle : a * x + b * y ≤ x := by
      calc a * x + b * y ≤ a * x + b * x := by gcongr
        _ = (a + b) * x := (add_mul a b x).symm
        _ = x := by rw [hab, one_mul]
    exact (EReal.coe_le_coe_iff.mpr hle).trans hx

private lemma ereal_le_coe_combo {a b x y : ℝ} {c : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : c ≤ (x : EReal)) (hy : c ≤ (y : EReal)) :
    c ≤ ((a * x + b * y : ℝ) : EReal) := by
  rcases le_total x y with hxy | hyx
  · have hle : x ≤ a * x + b * y := by
      calc x = (a + b) * x := by rw [hab, one_mul]
        _ = a * x + b * x := add_mul a b x
        _ ≤ a * x + b * y := by gcongr
    exact hx.trans (EReal.coe_le_coe_iff.mpr hle)
  · have hle : y ≤ a * x + b * y := by
      calc y = (a + b) * y := by rw [hab, one_mul]
        _ = a * y + b * y := add_mul a b y
        _ ≤ a * x + b * y := by gcongr
    exact hy.trans (EReal.coe_le_coe_iff.mpr hle)

/-- **Convexity of Problem (13) under affine LQ dynamics ($\beta_1 = 0$)**: when the single-session
transition map is affine ($\beta_1 = 0$), the feasible set of Problem (13) in
`(b₁, d₁, h₁, ζ)` is convex. -/
theorem convex_setOf_isStaticInitFeasible_zero_beta [NeZero T] (targets : Set (Fin K))
    (h₀ α₁ γ₁ : Fin K → ℝ) (A₁ : Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal) :
    Convex ℝ
      {p : (Fin n → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) |
        IsStaticInitFeasible targets h₀ (lqHealthStep α₁ 0 γ₁) A₁ B D H
          p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hhp, hζp, hTp, hOp, hAp, hDp, hBp⟩ := hp
  obtain ⟨hhq, hζq, hTq, hOq, hAq, hDq, hBq⟩ := hq
  refine ⟨?_, fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, fun i ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · ext i
    have h1 := congrFun hhp i
    have h2 := congrFun hhq i
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, lqHealthStep_apply, Pi.zero_apply, zero_mul, sub_zero] at h1 h2 ⊢
    linear_combination a * h1 + b * h2 + (h₀ i + γ₁ i) * hab
  · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hζp i, hζq i]
  · simp only [Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    exact ereal_coe_combo_le ha hb hab (hTp i hi) (hTq i hi)
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hlin : (a * p.2.2.1 i + b * q.2.2.1 i) + (a * p.2.2.2 i + b * q.2.2.2 i) =
        a * (p.2.2.1 i + p.2.2.2 i) + b * (q.2.2.1 i + q.2.2.2 i) := by ring
    rw [hlin]
    exact ereal_le_coe_combo ha hb hab (hOp i hi) (hOq i hi)
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      doseMap_add, doseMap_smul, hAp, hAq]
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hDp i).1, (hDq i).1]
  · simp only [Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    exact ereal_coe_combo_le ha hb hab (hDp i).2 (hDq i).2
  · simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hBp j).1, (hBq j).1]
  · simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply]
    exact ereal_coe_combo_le ha hb hab (hBp j).2 (hBq j).2

/-- **Nonconvexity counterexample for Problem (13) when $\beta_{1,i} > 0$**: contrary to the
unconditional convexity claim in Section 6.2 (``), retaining the nonlinear
LQ equality $h_1 = f_1(h_0, d_1)$ makes the feasible set of Problem (13) nonconvex whenever
$\beta_{1,i} > 0$. Here $T = K = n = 1$, $\mathcal{T} = \emptyset$, $\alpha_1 = 0$,
$\beta_1 = 1$, $\gamma_1 = 0$, $h_0 = 0$, $A_1 = I_1$, $H_{1,0} = -10$, and
$D_{1,0} = B_{1,0} = 10$; both $b^{(0)} = 0$ and $b^{(1)} = 1$ are feasible with $\zeta = 0$,
but their convex combination with weights $(1/2, 1/2)$ violates $h_1 = f_1(h_0, d_1)$. -/
theorem exists_staticInitFeasible_not_convex_pos_beta :
    ∃ (targets : Set (Fin 1)) (h₀ α₁ β₁ γ₁ : Fin 1 → ℝ)
      (A₁ : Matrix (Fin 1) (Fin 1) ℝ) (B D H : Fin 1 → Fin 1 → EReal),
      (∀ i, 0 < β₁ i) ∧
      ¬ Convex ℝ
        {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) |
          IsStaticInitFeasible targets h₀ (lqHealthStep α₁ β₁ γ₁) A₁ B D H
            p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  let targets : Set (Fin 1) := ∅
  let h₀ : Fin 1 → ℝ := 0
  let α₁ : Fin 1 → ℝ := 0
  let β₁ : Fin 1 → ℝ := fun _ ↦ 1
  let γ₁ : Fin 1 → ℝ := 0
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Fin 1 → Fin 1 → EReal := fun _ _ ↦ ((10 : ℝ) : EReal)
  let D : Fin 1 → Fin 1 → EReal := fun _ _ ↦ ((10 : ℝ) : EReal)
  let H : Fin 1 → Fin 1 → EReal := fun _ _ ↦ ((-10 : ℝ) : EReal)
  refine ⟨targets, h₀, α₁, β₁, γ₁, A₁, B, D, H, fun _ ↦ zero_lt_one, fun hConv ↦ ?_⟩
  let p₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 0, 0, 0)
  let p₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ -1, 0)
  have hp₀ : p₀ ∈ {p | IsStaticInitFeasible targets h₀ (lqHealthStep α₁ β₁ γ₁) A₁ B D H
      p.1 p.2.1 p.2.2.1 p.2.2.2} := by
    refine ⟨?_, fun _ ↦ le_rfl, fun _ hi ↦ False.elim hi, fun i _ ↦ ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · ext i; simp [p₀, h₀, α₁, β₁, γ₁, lqHealthStep_apply]
    · simp [H, p₀]
    · ext i; simp [p₀, A₁, doseMap_apply]
    · simp [D, p₀]
    · simp [B, p₀]
  have hp₁ : p₁ ∈ {p | IsStaticInitFeasible targets h₀ (lqHealthStep α₁ β₁ γ₁) A₁ B D H
      p.1 p.2.1 p.2.2.1 p.2.2.2} := by
    refine ⟨?_, fun _ ↦ le_rfl, fun _ hi ↦ False.elim hi, fun i _ ↦ ?_, ?_,
      fun _ ↦ ⟨by norm_num [p₁], ?_⟩, fun _ ↦ ⟨by norm_num [p₁], ?_⟩⟩
    · ext i; fin_cases i; simp [p₁, h₀, α₁, β₁, γ₁, lqHealthStep_apply]
    · dsimp only [H, p₁, Pi.zero_apply]
      exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · ext i; fin_cases i; simp [p₁, A₁, doseMap_apply]
    · simp only [D, p₁, Fin.sum_univ_one]
      exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · simp only [B, p₁, Fin.sum_univ_one]
      exact EReal.coe_le_coe_iff.mpr (by norm_num)
  have hmid := hConv hp₀ hp₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have heq := congrFun hmid.1 0
  simp only [p₀, p₁, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, lqHealthStep_apply, h₀, α₁, β₁, γ₁] at heq
  norm_num at heq

/-- Scalar-rescaled dynamic initialization objective
$\sum_{t=1}^T \phi_t(d_t) + \sum_{t=1}^T \psi_t(h_t) + \mu \sum_{t=1}^T \mathbf{1}^T \zeta_t$
in Problem (14) (``). -/
def scaledInitObjective (φ ψ : Fin T → (Fin K → ℝ) → EReal) (μ : ℝ)
    (d h ζ : Fin T → Fin K → ℝ) : EReal :=
  totalDosePenalty φ d + totalHealthPenalty ψ h +
    ((μ * ∑ t : Fin T, ∑ i : Fin K, ζ t i : ℝ) : EReal)

/-- Feasibility predicate for the scalar-rescaled dynamic initialization Problem (14)
(``):
$h_t = f_t(h_{t-1}, d_t)$, $\zeta_t \ge 0$, $h_{t,i} \le H_{t,i}$ ($i \in \mathcal{T}$),
$h_{t,i} \ge H_{t,i} - \zeta_{t,i}$ ($i \notin \mathcal{T}$), $d_t = \nu_t b^{\text{stat}}$,
$0 \le d_t \le D_t$, and $\nu_t \ge 0$. -/
def IsScaledInitFeasible (targets : Set (Fin K))
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (bStat : Fin K → ℝ)
    (ν : Fin T → ℝ) (d h ζ : Fin T → Fin K → ℝ) : Prop :=
  IsHealthTrajectory h₀ f d h ∧
    (∀ t i, 0 ≤ ζ t i) ∧
    (∀ t, ∀ i ∈ targets, ((h t i : ℝ) : EReal) ≤ H t i) ∧
    (∀ t, ∀ i ∉ targets, H t i ≤ ((h t i + ζ t i : ℝ) : EReal)) ∧
    (∀ t, d t = ν t • bStat) ∧
    IsDoseBounded D d ∧
    (∀ t, 0 ≤ ν t)

/-- Optimality predicate for the scalar-rescaled dynamic initialization Problem (14)
(``). -/
def IsScaledInitSolution (targets : Set (Fin K))
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (μ : ℝ)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (bStat : Fin K → ℝ)
    (νStar : Fin T → ℝ) (dStar hStar ζStar : Fin T → Fin K → ℝ) : Prop :=
  IsScaledInitFeasible targets h₀ f D H bStat νStar dStar hStar ζStar ∧
    ∀ ν d h ζ, IsScaledInitFeasible targets h₀ f D H bStat ν d h ζ →
      scaledInitObjective φ ψ μ dStar hStar ζStar ≤ scaledInitObjective φ ψ μ d h ζ

/-- When $n = K$ and $A_t = 1$ (identity dose matrix), Problem (14)'s dose law
$d_t = \nu_t b^{\text{stat}}$ coincides with the physical beam-to-dose mapping
$d_t = A_t (\nu_t b^{\text{stat}})$. -/
theorem scaledInit_dose_eq_doseMap_smul_of_one (ν : ℝ) (bStat : Fin K → ℝ) :
    ν • bStat = doseMap (1 : Matrix (Fin K) (Fin K) ℝ) (ν • bStat) := by
  rw [doseMap_def, Matrix.one_mulVec]

/-- When $n = K$, $A_t = 1$, slack vanishes ($\zeta = 0$), and the scaled beams satisfy
$\nu_t b^{\text{stat}} \le B_t$, any feasible trajectory of Problem (14) yields a feasible
trajectory `(fun t ↦ ν t • bStat, d, h)` of the exact optimal control Problem (4). -/
theorem IsScaledInitFeasible.toIsOptimalControlFeasible_of_zero_slack
    {targets : Set (Fin K)} {h₀ : Fin K → ℝ}
    {f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)}
    {B D H : Fin T → Fin K → EReal} {bStat : Fin K → ℝ}
    {ν : Fin T → ℝ} {d h : Fin T → Fin K → ℝ}
    (hfeas : IsScaledInitFeasible targets h₀ f D H bStat ν d h 0)
    (hbNonneg : ∀ i, 0 ≤ bStat i)
    (hbUpper : ∀ t i, (((ν t • bStat) i : ℝ) : EReal) ≤ B t i) :
    IsOptimalControlFeasible targets h₀ f (fun _ ↦ 1) B D H
      (fun t ↦ ν t • bStat) d h := by
  obtain ⟨hh, _, hT, hO, hd_eq, hD, hν⟩ := hfeas
  rw [isOptimalControlFeasible_iff, isHealthBounded_iff, isBeamBounded_iff]
  refine ⟨hh, ⟨hT, fun t i hi ↦ ?_⟩, fun t ↦ ?_, hD, fun t i ↦ ⟨?_, hbUpper t i⟩⟩
  · have hOi := hO t i hi
    simpa only [Pi.zero_apply, add_zero] using hOi
  · rw [hd_eq t]
    exact scaledInit_dose_eq_doseMap_smul_of_one (ν t) bStat
  · exact mul_nonneg (hν t) (hbNonneg i)

end InitializationHeuristic

section ClinicalProstateInstance

/-- Target structure set $\mathcal{T} = \{0\}$ (1-indexed $i = 1$, Prostate PTV) for the clinical
prostate IMRT instance in Section 6.3 (``, Table 1). -/
def prostateTargets : Set (Fin 7) := {0}

/-- Membership characterization for `prostateTargets`. -/
@[simp, grind =]
theorem mem_prostateTargets_iff (i : Fin 7) : i ∈ prostateTargets ↔ i = 0 := by rfl

/-- Linear LQ radiosensitivity parameters $\alpha_{t,i}$ from Table 1
(``): $0.15$ for Prostate PTV ($i = 0$) and $1$ for all six OAR /
body structures ($i = 1,\dots,6$). -/
def prostateAlpha : Fin 7 → ℝ := ![0.15, 1, 1, 1, 1, 1, 1]

/-- Definitional unfolding of `prostateAlpha`. -/
theorem prostateAlpha_def : prostateAlpha = ![0.15, 1, 1, 1, 1, 1, 1] := by rfl

/-- Quadratic LQ radiosensitivity parameters $\beta_{t,i}$ from Table 1
(``): $0.05$ (Prostate), $0.2$ (Urethra, Bladder, Rectum),
$0.25$ (L./R. Femoral Heads), and $0.3333$ (Body). -/
def prostateBeta : Fin 7 → ℝ := ![0.05, 0.2, 0.2, 0.2, 0.25, 0.25, 0.3333]

/-- Definitional unfolding of `prostateBeta`. -/
theorem prostateBeta_def : prostateBeta = ![0.05, 0.2, 0.2, 0.2, 0.25, 0.25, 0.3333] := by rfl

/-- Time-dependent tumor repopulation / tissue recovery parameters $\gamma_{t,i}$ from Table 1
(``): for Prostate PTV ($i = 0$), $\gamma_{t,0} = 0$ for
$t_{\text{1-idx}} \le 28$ (`t.val < 28`) and $0.0173$ for $t_{\text{1-idx}} > 28$
(`28 ≤ t.val`); for all other structures ($i \ne 0$), $\gamma_{t,i} = 0$. -/
def prostateGamma (t : Fin 45) (i : Fin 7) : ℝ :=
  if i = 0 then (if t.val < 28 then 0 else 0.0173) else 0

/-- Definitional unfolding of `prostateGamma`. -/
theorem prostateGamma_def :
    prostateGamma = fun (t : Fin 45) (i : Fin 7) ↦
      if i = 0 then (if t.val < 28 then 0 else 0.0173) else 0 := by rfl

@[simp, grind =]
theorem prostateGamma_apply (t : Fin 45) (i : Fin 7) :
    prostateGamma t i = if i = 0 then (if t.val < 28 then 0 else 0.0173) else 0 := by rfl

/-- Initial health status vector $h_0$ from Table 1 (``):
$h_{0,0} = 5.8579$ for Prostate PTV and $h_{0,i} = 0$ for $i = 1,\dots,6$. -/
def prostateInitHealth : Fin 7 → ℝ := ![5.8579, 0, 0, 0, 0, 0, 0]

/-- Definitional unfolding of `prostateInitHealth`. -/
theorem prostateInitHealth_def : prostateInitHealth = ![5.8579, 0, 0, 0, 0, 0, 0] := by rfl

/-- Sessionwise health status bounds $H_{t,i}$ from Table 1 (``):
for Prostate PTV ($i = 0$), $5.8579$ ($t_{\text{1-idx}} \le 14$), $4.4716$
($15 \le t_{\text{1-idx}} \le 31$), and $0$ ($t_{\text{1-idx}} > 31$); for Urethra, Bladder, and
Rectum ($i = 1,2,3$), $-4.8$; for L./R. Femoral Heads ($i = 4,5$), $-3.0$; for Body ($i = 6$),
$-6.0$. -/
def prostateHealthBounds (t : Fin 45) (i : Fin 7) : EReal :=
  ((![if t.val < 14 then (5.8579 : ℝ) else if t.val < 31 then 4.4716 else 0,
      -4.8, -4.8, -4.8, -3.0, -3.0, -6.0] i : ℝ) : EReal)

/-- Definitional unfolding of `prostateHealthBounds`. -/
theorem prostateHealthBounds_def :
    prostateHealthBounds = fun (t : Fin 45) (i : Fin 7) ↦
      ((![if t.val < 14 then (5.8579 : ℝ) else if t.val < 31 then 4.4716 else 0,
          -4.8, -4.8, -4.8, -3.0, -3.0, -6.0] i : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem prostateHealthBounds_apply (t : Fin 45) (i : Fin 7) :
    prostateHealthBounds t i =
      ((![if t.val < 14 then (5.8579 : ℝ) else if t.val < 31 then 4.4716 else 0,
          -4.8, -4.8, -4.8, -3.0, -3.0, -6.0] i : ℝ) : EReal) := by rfl

/-- Uniform sessionwise dose upper bound $D_{t,i} = 10$ Gy from Table 1
(``). -/
def prostateDoseBounds : Fin 45 → Fin 7 → EReal := fun _ _ ↦ ((10 : ℝ) : EReal)

@[simp, grind =]
theorem prostateDoseBounds_apply (t : Fin 45) (i : Fin 7) :
    prostateDoseBounds t i = ((10 : ℝ) : EReal) := by rfl

/-- Uniform sessionwise beam intensity upper bound $B_{t,j} = 0.025$ across all $n = 34{,}848$
beams and $T = 45$ sessions in Section 6.3 (``). -/
def prostateBeamBounds : Fin 45 → Fin 34848 → EReal := fun _ _ ↦ ((0.025 : ℝ) : EReal)

@[simp, grind =]
theorem prostateBeamBounds_apply (t : Fin 45) (j : Fin 34848) :
    prostateBeamBounds t j = ((0.025 : ℝ) : EReal) := by rfl

/-- Clinical prostate session health penalty
$\psi_t(h_t) = (h_{t,1})_+ + \frac{1}{6}\sum_{i=2}^7 (h_{t,i})_-$ in Section 6.3
(``). -/
def prostateHealthPenalty (h : Fin 7 → ℝ) : ℝ :=
  posPart (h 0) + (1 / 6 : ℝ) * ∑ i ∈ Finset.univ.erase 0, negPart (h i)

/-- Definitional unfolding of `prostateHealthPenalty`. -/
theorem prostateHealthPenalty_def :
    prostateHealthPenalty = fun (h : Fin 7 → ℝ) ↦
      posPart (h 0) + (1 / 6 : ℝ) * ∑ i ∈ Finset.univ.erase 0, negPart (h i) := by rfl

@[simp, grind =]
theorem prostateHealthPenalty_apply (h : Fin 7 → ℝ) :
    prostateHealthPenalty h =
      posPart (h 0) + (1 / 6 : ℝ) * ∑ i ∈ Finset.univ.erase 0, negPart (h i) := by rfl

/-- Clinical prostate session dose penalty
$\phi_t(d_t) = \sum_{i=1}^6 d_{t,i}^2 + 0.25\, d_{t,7}^2$ in Section 6.3
(``). -/
def prostateDosePenalty (d : Fin 7 → ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.erase 6, (d i) ^ 2) + 0.25 * (d 6) ^ 2

/-- Definitional unfolding of `prostateDosePenalty`. -/
theorem prostateDosePenalty_def :
    prostateDosePenalty = fun (d : Fin 7 → ℝ) ↦
      (∑ i ∈ Finset.univ.erase 6, (d i) ^ 2) + 0.25 * (d 6) ^ 2 := by rfl

@[simp, grind =]
theorem prostateDosePenalty_apply (d : Fin 7 → ℝ) :
    prostateDosePenalty d =
      (∑ i ∈ Finset.univ.erase 6, (d i) ^ 2) + 0.25 * (d 6) ^ 2 := by rfl

/-- Every structure in Table 1 has strictly positive quadratic radiosensitivity $\beta_i > 0$. -/
theorem prostate_beta_pos (i : Fin 7) : 0 < prostateBeta i := by
  rw [prostateBeta_def]; fin_cases i <;> norm_num

/-- Identification of `prostateHealthPenalty` with `hingeHealthPenalty`. -/
theorem prostateHealthPenalty_eq_hingeHealthPenalty (h : Fin 7 → ℝ) :
    prostateHealthPenalty h =
      hingeHealthPenalty ![1, 0, 0, 0, 0, 0, 0]
        ![0, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6] 0 h := by
  rw [prostateHealthPenalty_apply, hingeHealthPenalty_apply, ← add_sum_erase _ _ (mem_univ 0),
    mul_sum]
  simp only [Pi.zero_apply, sub_zero, Matrix.cons_val_zero, one_mul, zero_mul, add_zero]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ 0 := ne_of_mem_erase hi
  fin_cases i <;> first | exact absurd rfl hne | simp

/-- Weak coordinatewise health monotonicity and convexity of `prostateHealthPenalty`. -/
theorem prostate_healthPenalty_monotone :
    IsCoordHealthMonotone prostateTargets (fun h ↦ (prostateHealthPenalty h : EReal)) ∧
    ConvexOn ℝ Set.univ prostateHealthPenalty := by
  rw [funext prostateHealthPenalty_eq_hingeHealthPenalty]
  refine ⟨isCoordHealthMonotone_hingeHealthPenalty 0
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i hi ↦ by rw [mem_prostateTargets_iff] at hi; subst hi; rfl)
    (fun i hi ↦ by
      rw [mem_prostateTargets_iff] at hi
      fin_cases i <;> first | exact absurd rfl hi | rfl),
    convexOn_hingeHealthPenalty (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) 0⟩

/-- Identification of `prostateDosePenalty` with `quadDosePenalty` for
$\xi = (1, 1, 1, 1, 1, 1, 0.25)$. -/
theorem prostateDosePenalty_eq_quadDosePenalty (d : Fin 7 → ℝ) :
    prostateDosePenalty d = quadDosePenalty 0 ![1, 1, 1, 1, 1, 1, 0.25] d := by
  rw [prostateDosePenalty_apply, quadDosePenalty_apply, ← sum_erase_add _ _ (mem_univ (6 : Fin 7))]
  congr 1
  · refine sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ 6 := ne_of_mem_erase hi
    fin_cases i <;> first | exact absurd rfl hne | simp
  · simp

/-- Convexity and nonnegativity of `prostateDosePenalty`. -/
theorem prostate_dosePenalty_convex :
    ConvexOn ℝ Set.univ prostateDosePenalty ∧ ∀ d, 0 ≤ prostateDosePenalty d := by
  refine ⟨?_, fun d ↦ ?_⟩
  · rw [funext prostateDosePenalty_eq_quadDosePenalty]
    exact convexOn_quadDosePenalty fun i ↦ by fin_cases i <;> norm_num
  · rw [prostateDosePenalty_apply]
    exact add_nonneg (sum_nonneg fun i _ ↦ sq_nonneg (d i)) (by positivity)

/-- Under zero radiation dose ($d = 0$), the untreated Prostate PTV health status remains
at $5.8579$ through session $28$ (`t.val < 28`) and increases thereafter by $0.0173$ per
session ($5.8579 + 0.0173\,(t - 27)$ for $t \ge 28$), while all six OAR / body structures
remain at $0$. -/
theorem prostate_untreated_rollout (t : Fin 45) :
    let hZero := rolloutHealth prostateInitHealth
      (fun s ↦ lqHealthStep prostateAlpha prostateBeta (prostateGamma s)) 0
    hZero t 0 = 5.8579 + (if t.val < 28 then 0 else 0.0173 * ((t.val : ℝ) - 27)) ∧
    ∀ i : Fin 7, i ≠ 0 → hZero t i = 0 := by
  intro hZero
  have hSpec := (isHealthTrajectory_iff prostateInitHealth
    (fun s ↦ lqHealthStep prostateAlpha prostateBeta (prostateGamma s)) 0 hZero).mp
    (rolloutHealth_spec prostateInitHealth
      (fun s ↦ lqHealthStep prostateAlpha prostateBeta (prostateGamma s)) 0)
  suffices hInd : ∀ (k : ℕ) (hk : k < 45),
      hZero ⟨k, hk⟩ 0 = 5.8579 + (if k < 28 then 0 else 0.0173 * ((k : ℝ) - 27)) ∧
      ∀ i : Fin 7, i ≠ 0 → hZero ⟨k, hk⟩ i = 0 from hInd t.val t.isLt
  intro k; induction k with
  | zero =>
    intro hk; have h0 := hSpec ⟨0, hk⟩
    rw [prevHealth_of_val_eq_zero prostateInitHealth hZero rfl] at h0
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [congrFun h0 0, Pi.zero_apply, lqHealthStep_zero_dose, prostateInitHealth_def,
        prostateGamma_apply]
      norm_num
    · rw [congrFun h0 i, Pi.zero_apply, lqHealthStep_zero_dose, prostateInitHealth_def,
        prostateGamma_apply]
      fin_cases i <;> first | exact absurd rfl hi | norm_num
  | succ m ihm =>
    intro hk; have hm := hSpec ⟨m + 1, hk⟩
    rw [prevHealth_of_val_pos prostateInitHealth hZero (Nat.succ_pos m)] at hm
    simp only [Nat.add_sub_cancel] at hm
    obtain ⟨ih0, ihOar⟩ := ihm (Nat.lt_of_succ_lt hk)
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [congrFun hm 0, Pi.zero_apply, lqHealthStep_zero_dose, ih0, prostateGamma_apply]
      simp only [↓reduceIte]
      by_cases hm28 : m + 1 < 28
      · have hm' : m < 28 := by omega
        simp only [hm28, hm', ↓reduceIte]; norm_num
      · simp only [hm28, ↓reduceIte]
        by_cases hm27 : m < 28
        · have hmEq : m = 27 := by omega
          subst hmEq; simp only [hm27, ↓reduceIte]; push_cast; norm_num
        · simp only [hm27, ↓reduceIte]; push_cast; ring
    · rw [congrFun hm i, Pi.zero_apply, lqHealthStep_zero_dose, ihOar i hi, prostateGamma_apply]
      fin_cases i <;> first | exact absurd rfl hi | norm_num

/-- Delivering zero radiation dose violates the Prostate PTV health bound $H_{t,0} = 0$ for
$t \ge 31$ ($t_{\text{1-idx}} > 31$), proving that active irradiation is strictly required in the
clinical prostate IMRT instance. -/
theorem prostate_untreated_not_healthBounded :
    ¬ IsHealthBounded prostateTargets prostateHealthBounds
      (rolloutHealth prostateInitHealth
        (fun s ↦ lqHealthStep prostateAlpha prostateBeta (prostateGamma s)) 0) := by
  intro hBound
  rw [isHealthBounded_iff] at hBound
  let t31 : Fin 45 := ⟨31, by omega⟩
  have hle := hBound.1 t31 0 (mem_prostateTargets_iff 0 |>.mpr rfl)
  rw [prostateHealthBounds_apply, (prostate_untreated_rollout t31).1] at hle
  simp only [t31, Nat.not_lt.mpr (by omega : 14 ≤ 31), Nat.not_lt.mpr (by omega : 31 ≤ 31),
    Nat.not_lt.mpr (by omega : 28 ≤ 31), ↓reduceIte, Matrix.cons_val_zero,
    EReal.coe_le_coe_iff] at hle
  norm_num at hle

end ClinicalProstateInstance

end Papers.arxiv_2105_01286
