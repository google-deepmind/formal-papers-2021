module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Petrakova, Olga Krivorotko,
   "Mean field game for modeling of COVID-19 spread", arXiv:2112.12313 (v1),
   https://arxiv.org/abs/2112.12313, DOI: https://doi.org/10.1016/j.jmaa.2022.126271. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2112_12313.ContinuousMFG

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mean Field Game SIRC Saddle-Point Lagrangian, HJB System, and Optimality Conditions

Lean 4 formalization (under standard Lean axioms) of the Mean Field Game (MFG) saddle-point
Lagrangian, coupled Hamilton–Jacobi–Bellman (HJB) first variations, unique feedback control
inversion, and external corrective control optimality of Petrakova and Krivorotko, *Mean field game
for modeling of COVID-19 spread* (`ArticleMFG_COVID.tex`,
Section 2.3 and Section 3, Eqs. (21)–(29)).

## Main declarations

- **Lagrangian saddle-point structure (Eqs. (21)–(22))**:
  `mfgLagrangian`, `mfgLagrangian_zero_test`, `mfgLagrangian_eq_sub_four`,
  `mfgLagrangian_eq_cost_of_weakResidual_eq_zero`,
  `sSup_mfgLagrangian_eq_cost_of_weakResidual_eq_zero`,
  `mfgLagrangian_unbounded_of_sum_weakResidual_ne_zero`.
- **Coupled HJB system and density first variations (Eq. (23))**:
  `hjbReactionCoupling`, `hjbResidual`, `hasDerivAt_mfgLagrangian_m`,
  `hasDerivAt_mfgLagrangian_m_eq_zero_of_hjb`,
  `hasDerivAt_mfgLagrangian_m_eq_zero_of_zeroTerminal`.
- **Control first variation and unique feedback inversion (Eqs. (24)–(25))**:
  `hasDerivAt_mfgLagrangian_alpha`, `SatisfiesControlOptimality`, `optimalControl`,
  `satisfiesControlOptimality_optimalControl`, `satisfiesZeroBoundaryControl_optimalControl`,
  `exists_unique_controlOptimality_and_zeroBoundary`,
  `hasDerivAt_mfgLagrangian_alpha_eq_zero_of_optimality`.
- **External corrective influence (Eqs. (26)–(29))**:
  `externalMfgCostFunctional`, `externalMfgLagrangian`, `SatisfiesExternalControlOptimality`,
  `SatisfiesZeroBoundaryControl.totalControlWithExternal_correctiveControl`,
  `hasDerivAt_externalMfgLagrangian_alphaHat`,
  `hasDerivAt_externalMfgLagrangian_alphaHat_eq_zero_of_optimality`,
  `externalOptimality_correctiveControl_of_neg`, `externalOptimality_correctiveControl_of_pos`.

## Source correspondence

- Section 2.3 (Eqs. (21)–(25)) and Section 3 (Eqs. (26)–(29)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12313

/-! ### 1. Saddle-Point Lagrangian Structure -/

/-- Mean Field Game Lagrangian `ℑ(m, α, v) = J(m, α) - ∑_i L_i(m, α, v)` coupling the social
cost functional with the four weak PDE residuals. -/
noncomputable def mfgLagrangian (T β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α v : SIRCCompartment → ℝ → ℝ → ℝ) : ℝ :=
  mfgCostFunctional T c₁ c₂ m α -
    ∑ i : SIRCCompartment, weakResidual T β μ ε γ δ σ m₀ m α v i

theorem mfgLagrangian_def (T β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α v : SIRCCompartment → ℝ → ℝ → ℝ) :
    mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ m α v =
      mfgCostFunctional T c₁ c₂ m α -
        ∑ i : SIRCCompartment, weakResidual T β μ ε γ δ σ m₀ m α v i := by rfl

@[simp, grind =]
theorem mfgLagrangian_zero_test (T β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α : SIRCCompartment → ℝ → ℝ → ℝ) :
    mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ m α 0 = mfgCostFunctional T c₁ c₂ m α := by
  simp [mfgLagrangian_def]

/-- Explicit four-compartment expansion `J(m, α) - L_S - L_I - L_R - L_C` of `mfgLagrangian`. -/
theorem mfgLagrangian_eq_sub_four (T β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m α v : SIRCCompartment → ℝ → ℝ → ℝ) :
    mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ m α v =
      mfgCostFunctional T c₁ c₂ m α -
        weakResidual T β μ ε γ δ σ m₀ m α v .S -
        weakResidual T β μ ε γ δ σ m₀ m α v .I -
        weakResidual T β μ ε γ δ σ m₀ m α v .R -
        weakResidual T β μ ε γ δ σ m₀ m α v .C := by
  rw [mfgLagrangian_def, sum_sircCompartment]
  ring

/-- Saddle-point primal evaluation: whenever all four weak residuals vanish for every smooth
homogeneous-Neumann test field `v`, `mfgLagrangian` equals `mfgCostFunctional` for every such
`v`. -/
theorem mfgLagrangian_eq_cost_of_weakResidual_eq_zero {T β μ ε γ δ : ℝ}
    {σ c₁ c₂ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m α v : SIRCCompartment → ℝ → ℝ → ℝ}
    (hweak : ∀ w : SIRCCompartment → ℝ → ℝ → ℝ, SatisfiesNeumannBC w T →
      (∀ i : SIRCCompartment, ContDiff ℝ ⊤ (Function.uncurry (w i))) →
      ∀ i : SIRCCompartment, weakResidual T β μ ε γ δ σ m₀ m α w i = 0)
    (hv_bc : SatisfiesNeumannBC v T)
    (hv_smooth : ∀ i : SIRCCompartment, ContDiff ℝ ⊤ (Function.uncurry (v i))) :
    mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ m α v = mfgCostFunctional T c₁ c₂ m α := by
  rw [mfgLagrangian_def, Finset.sum_eq_zero fun i _ ↦ hweak v hv_bc hv_smooth i, sub_zero]

/-- Saddle-point supremum equivalence (feasible direction): when all four weak residuals vanish on
smooth homogeneous-Neumann test fields, the image of `mfgLagrangian` over those test fields is
nonempty and bounded above, with supremum equal to `mfgCostFunctional T c₁ c₂ m α`. -/
theorem sSup_mfgLagrangian_eq_cost_of_weakResidual_eq_zero {T β μ ε γ δ : ℝ}
    {σ c₁ c₂ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m α : SIRCCompartment → ℝ → ℝ → ℝ}
    (hweak : ∀ v : SIRCCompartment → ℝ → ℝ → ℝ, SatisfiesNeumannBC v T →
      (∀ i : SIRCCompartment, ContDiff ℝ ⊤ (Function.uncurry (v i))) →
      ∀ i : SIRCCompartment, weakResidual T β μ ε γ δ σ m₀ m α v i = 0) :
    let S := mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ m α ''
      {v : SIRCCompartment → ℝ → ℝ → ℝ |
        SatisfiesNeumannBC v T ∧ ∀ i : SIRCCompartment, ContDiff ℝ ⊤ (Function.uncurry (v i))}
    S.Nonempty ∧ BddAbove S ∧ sSup S = mfgCostFunctional T c₁ c₂ m α := by
  intro S
  have hS_eq : S = {mfgCostFunctional T c₁ c₂ m α} := by
    ext y
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, ⟨hv_bc, hv_sm⟩, rfl⟩
      exact mfgLagrangian_eq_cost_of_weakResidual_eq_zero hweak hv_bc hv_sm
    · rintro rfl
      exact ⟨0, ⟨satisfiesNeumannBC_zero T, fun _ ↦ contDiff_const⟩,
        mfgLagrangian_zero_test T β μ ε γ δ σ c₁ c₂ m₀ m α⟩
  rw [hS_eq]
  exact ⟨Set.singleton_nonempty _, bddAbove_singleton, csSup_singleton _⟩

/-- Saddle-point penalty property (infeasible direction): if some smooth homogeneous-Neumann test
field `v₀` has nonzero total weak residual `∑_i L_i(m, α, v₀) ≠ 0`, then `mfgLagrangian` is
unbounded above along rays `c • v₀`. -/
theorem mfgLagrangian_unbounded_of_sum_weakResidual_ne_zero {T β μ ε γ δ : ℝ}
    {σ c₁ c₂ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m α v₀ : SIRCCompartment → ℝ → ℝ → ℝ}
    (hv₀_bc : SatisfiesNeumannBC v₀ T)
    (hv₀_smooth : ∀ i : SIRCCompartment, ContDiff ℝ ⊤ (Function.uncurry (v₀ i)))
    (hsum_ne : ∑ i : SIRCCompartment, weakResidual T β μ ε γ δ σ m₀ m α v₀ i ≠ 0)
    (B : ℝ) :
    ∃ v : SIRCCompartment → ℝ → ℝ → ℝ,
      SatisfiesNeumannBC v T ∧
      (∀ i : SIRCCompartment, ContDiff ℝ ⊤ (Function.uncurry (v i))) ∧
      B < mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ m α v := by
  let S : ℝ := ∑ i : SIRCCompartment, weakResidual T β μ ε γ δ σ m₀ m α v₀ i
  let J : ℝ := mfgCostFunctional T c₁ c₂ m α
  let c : ℝ := -(max 0 (B - J) + 1) / S
  refine ⟨c • v₀, hv₀_bc.smul c, fun i ↦ ?_, ?_⟩
  · exact contDiff_const.mul (hv₀_smooth i)
  · rw [mfgLagrangian_def]
    have hscale : ∑ i : SIRCCompartment, weakResidual T β μ ε γ δ σ m₀ m α (c • v₀) i =
        c * S := by simp only [S, weakResidual_smul_test, ← Finset.mul_sum]
    have hprod : c * S = -(max 0 (B - J) + 1) := div_mul_cancel₀ _ hsum_ne
    have hle : B - J ≤ max 0 (B - J) := le_max_right 0 (B - J)
    rw [hscale]
    dsimp only [J] at hprod hle
    linarith

/-! ### 2. Coupled Hamilton–Jacobi–Bellman System and Density First Variations -/

/-- Adjoint SIRC reaction coupling terms entering the four coupled Hamilton–Jacobi–Bellman
equations. -/
def hjbReactionCoupling (β μ ε γ δ : ℝ) (m v : SIRCCompartment → ℝ) :
    SIRCCompartment → ℝ
  | .S => β * m .I * (v .I - v .S)
  | .I => β * m .S * (v .I - v .S) + β * m .C * (v .R - v .C) +
      (ε * β * m .C - γ) * (v .I - v .R)
  | .R => δ * (v .C - v .R)
  | .C => μ * (v .S - v .C) + ε * β * m .I * (v .I - v .R) + β * m .I * (v .R - v .C)

theorem hjbReactionCoupling_def (β μ ε γ δ : ℝ) (m v : SIRCCompartment → ℝ)
    (i : SIRCCompartment) :
    hjbReactionCoupling β μ ε γ δ m v i =
      match i with
      | .S => β * m .I * (v .I - v .S)
      | .I => β * m .S * (v .I - v .S) + β * m .C * (v .R - v .C) +
          (ε * β * m .C - γ) * (v .I - v .R)
      | .R => δ * (v .C - v .R)
      | .C => μ * (v .S - v .C) + ε * β * m .I * (v .I - v .R) +
          β * m .I * (v .R - v .C) := by rfl

@[simp, grind =]
theorem hjbReactionCoupling_S (β μ ε γ δ : ℝ) (m v : SIRCCompartment → ℝ) :
    hjbReactionCoupling β μ ε γ δ m v .S = β * m .I * (v .I - v .S) := by rfl

@[simp, grind =]
theorem hjbReactionCoupling_I (β μ ε γ δ : ℝ) (m v : SIRCCompartment → ℝ) :
    hjbReactionCoupling β μ ε γ δ m v .I =
      β * m .S * (v .I - v .S) + β * m .C * (v .R - v .C) +
        (ε * β * m .C - γ) * (v .I - v .R) := by rfl

@[simp, grind =]
theorem hjbReactionCoupling_R (β μ ε γ δ : ℝ) (m v : SIRCCompartment → ℝ) :
    hjbReactionCoupling β μ ε γ δ m v .R = δ * (v .C - v .R) := by rfl

@[simp, grind =]
theorem hjbReactionCoupling_C (β μ ε γ δ : ℝ) (m v : SIRCCompartment → ℝ) :
    hjbReactionCoupling β μ ε γ δ m v .C =
      μ * (v .S - v .C) + ε * β * m .I * (v .I - v .R) + β * m .I * (v .R - v .C) := by rfl

/-- Pointwise interior residual of the coupled four-compartment Hamilton–Jacobi–Bellman system. -/
noncomputable def hjbResidual (β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
    (m α v : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
    α i t x * deriv (fun y ↦ v i t y) x +
    hjbReactionCoupling β μ ε γ δ (fun j ↦ m j t x) (fun j ↦ v j t x) i +
    strategyCostField i (α i t x) t x + statePaymentDerivM c₁ c₂ i t x (m i t x)

theorem hjbResidual_def (β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
    (m α v : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) :
    hjbResidual β μ ε γ δ σ c₁ c₂ m α v i t x =
      deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
        α i t x * deriv (fun y ↦ v i t y) x +
        hjbReactionCoupling β μ ε γ δ (fun j ↦ m j t x) (fun j ↦ v j t x) i +
        strategyCostField i (α i t x) t x + statePaymentDerivM c₁ c₂ i t x (m i t x) := by rfl

private lemma hasDerivAt_shifted_quad (A B C η₀ : ℝ) :
    HasDerivAt (fun η : ℝ ↦ A + B * (η - η₀) + C * (η - η₀) ^ 2) B η₀ := by
  have hshift : HasDerivAt (fun η : ℝ ↦ η - η₀) 1 η₀ := (hasDerivAt_id' η₀).sub_const η₀
  have hlin : HasDerivAt (fun η : ℝ ↦ A + B * (η - η₀)) (B * 1) η₀ :=
    (hshift.const_mul B).const_add A
  have hsq : HasDerivAt (fun η : ℝ ↦ C * (η - η₀) ^ 2)
      (C * (2 * (η₀ - η₀) ^ (2 - 1) * 1)) η₀ :=
    (hshift.fun_pow 2).const_mul C
  convert hlin.add hsq using 1
  ring

private lemma hasDerivAt_sum_sircReaction_mul (β μ ε γ δ : ℝ)
    (u du w : SIRCCompartment → ℝ) (η₀ : ℝ) :
    HasDerivAt
      (fun η : ℝ ↦
        ∑ i : SIRCCompartment, sircReaction β μ ε γ δ (fun j ↦ u j + η * du j) i * w i)
      (∑ i : SIRCCompartment,
        hjbReactionCoupling β μ ε γ δ (fun j ↦ u j + η₀ * du j) w i * du i) η₀ := by
  let u₀ : SIRCCompartment → ℝ := fun j ↦ u j + η₀ * du j
  let A : ℝ := ∑ i : SIRCCompartment, sircReaction β μ ε γ δ u₀ i * w i
  let B : ℝ := ∑ i : SIRCCompartment, hjbReactionCoupling β μ ε γ δ u₀ w i * du i
  let C : ℝ := (-β * du .S * du .I) * w .S +
    (β * du .S * du .I + ε * β * du .C * du .I) * w .I +
    ((1 - ε) * β * du .C * du .I) * w .R + (-β * du .C * du .I) * w .C
  refine (hasDerivAt_shifted_quad A B C η₀).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only [A, B, C, u₀]
  rw [sum_sircCompartment, sum_sircCompartment, sum_sircCompartment]
  simp only [sircReaction_S, sircReaction_I, sircReaction_R, sircReaction_C,
    hjbReactionCoupling_S, hjbReactionCoupling_I, hjbReactionCoupling_R, hjbReactionCoupling_C]
  ring

private lemma continuousOn_statePayment_perturbed (c₁ c₂ : SIRCCompartment → ℝ)
    (i : SIRCCompartment) {T r : ℝ} {m dm : SIRCCompartment → ℝ → ℝ → ℝ}
    (hm : Continuous (Function.uncurry (m i)))
    (hdm : Continuous (Function.uncurry (dm i)))
    (hden : ∀ η ∈ Set.Icc (-r) r, ∀ t ∈ Set.uIcc 0 T, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      1 + c₂ i * (m i t x + η * dm i t x) ≠ 0) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦
        statePayment c₁ c₂ i q.2.1 q.2.2 (m i q.2.1 q.2.2 + q.1 * dm i q.2.1 q.2.2))
      (Set.Icc (-r) r ×ˢ (Set.uIcc 0 T ×ˢ Set.Icc 0 1)) := by
  have hm_q : Continuous (fun q : ℝ × ℝ × ℝ ↦ m i q.2.1 q.2.2) := hm.comp continuous_snd
  have hdm_q : Continuous (fun q : ℝ × ℝ × ℝ ↦ dm i q.2.1 q.2.2) := hdm.comp continuous_snd
  have hpert : Continuous (fun q : ℝ × ℝ × ℝ ↦ m i q.2.1 q.2.2 + q.1 * dm i q.2.1 q.2.2) :=
    hm_q.add (continuous_fst.mul hdm_q)
  cases i with
  | S =>
    simp only [statePayment_S]
    exact ((continuous_const.mul (continuous_const.sub (continuous_snd.comp continuous_snd))).mul
      hpert).continuousOn.div (continuous_const.add (continuous_const.mul hpert)).continuousOn
      fun q hq ↦ hden q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2
  | I =>
    simp only [statePayment_I]
    exact ((continuous_const.mul hpert).mul (continuous_snd.comp continuous_snd)).continuousOn
  | R =>
    simp only [statePayment_R]
    exact ((continuous_const.mul (continuous_const.sub (continuous_snd.comp continuous_snd))).mul
      hpert).continuousOn.div (continuous_const.add (continuous_const.mul hpert)).continuousOn
      fun q hq ↦ hden q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2
  | C =>
    simp only [statePayment_C]
    exact ((continuous_const.mul (continuous_const.sub (continuous_snd.comp continuous_snd))).mul
      hpert).continuousOn.div (continuous_const.add (continuous_const.mul hpert)).continuousOn
      fun q hq ↦ hden q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2

private lemma continuousOn_statePaymentDerivM_perturbed (c₁ c₂ : SIRCCompartment → ℝ)
    (i : SIRCCompartment) {T r : ℝ} {m dm : SIRCCompartment → ℝ → ℝ → ℝ}
    (hm : Continuous (Function.uncurry (m i)))
    (hdm : Continuous (Function.uncurry (dm i)))
    (hden : ∀ η ∈ Set.Icc (-r) r, ∀ t ∈ Set.uIcc 0 T, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      1 + c₂ i * (m i t x + η * dm i t x) ≠ 0) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦
        statePaymentDerivM c₁ c₂ i q.2.1 q.2.2 (m i q.2.1 q.2.2 + q.1 * dm i q.2.1 q.2.2))
      (Set.Icc (-r) r ×ˢ (Set.uIcc 0 T ×ˢ Set.Icc 0 1)) := by
  have hm_q : Continuous (fun q : ℝ × ℝ × ℝ ↦ m i q.2.1 q.2.2) := hm.comp continuous_snd
  have hdm_q : Continuous (fun q : ℝ × ℝ × ℝ ↦ dm i q.2.1 q.2.2) := hdm.comp continuous_snd
  have hpert : Continuous (fun q : ℝ × ℝ × ℝ ↦ m i q.2.1 q.2.2 + q.1 * dm i q.2.1 q.2.2) :=
    hm_q.add (continuous_fst.mul hdm_q)
  cases i with
  | S =>
    simp only [statePaymentDerivM_S]
    exact (continuous_const.mul
      (continuous_const.sub (continuous_snd.comp continuous_snd))).continuousOn.div
      ((continuous_const.add (continuous_const.mul hpert)).pow 2).continuousOn
      fun q hq ↦ pow_ne_zero 2 (hden q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
  | I =>
    simp only [statePaymentDerivM_I]
    exact (continuous_const.mul (continuous_snd.comp continuous_snd)).continuousOn
  | R =>
    simp only [statePaymentDerivM_R]
    exact (continuous_const.mul
      (continuous_const.sub (continuous_snd.comp continuous_snd))).continuousOn.div
      ((continuous_const.add (continuous_const.mul hpert)).pow 2).continuousOn
      fun q hq ↦ pow_ne_zero 2 (hden q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
  | C =>
    simp only [statePaymentDerivM_C]
    exact (continuous_const.mul
      (continuous_const.sub (continuous_snd.comp continuous_snd))).continuousOn.div
      ((continuous_const.add (continuous_const.mul hpert)).pow 2).continuousOn
      fun q hq ↦ pow_ne_zero 2 (hden q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)

private lemma m_variation_radius_pos {T : ℝ} (hT : 0 ≤ T)
    (c₂ : SIRCCompartment → ℝ) {m dm : SIRCCompartment → ℝ → ℝ → ℝ}
    (hm_nonneg : ∀ i : SIRCCompartment,
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, 0 ≤ m i t x)
    (hdm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (dm i)))
    (hc₂ : ∀ i : SIRCCompartment, 0 ≤ c₂ i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : SIRCCompartment, ∀ η ∈ Set.Icc (-r) r,
      ∀ t ∈ Set.uIcc 0 T, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        1 + c₂ i * (m i t x + η * dm i t x) ≠ 0 := by
  have hK : IsCompact (Set.uIcc 0 T ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_uIcc.prod isCompact_Icc
  have hne : (Set.uIcc 0 T ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), Set.left_mem_uIcc, le_rfl, zero_le_one⟩
  have hsum_dm_cont : Continuous
      (fun p : ℝ × ℝ ↦ ∑ i : SIRCCompartment, |c₂ i * dm i p.1 p.2|) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_const.mul (hdm_cont i)).abs
  obtain ⟨pMax, _, hpMax⟩ := hK.exists_isMaxOn hne hsum_dm_cont.continuousOn
  let M : ℝ := (∑ i : SIRCCompartment, |c₂ i * dm i pMax.1 pMax.2|) + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : SIRCCompartment, |c₂ i * dm i pMax.1 pMax.2| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [M]
    linarith
  refine ⟨1 / (2 * M), by positivity, fun i η hη t ht x hx ↦ ?_⟩
  have ht' : t ∈ Set.Icc 0 T := by rwa [Set.uIcc_of_le hT] at ht
  have hbase : 0 ≤ c₂ i * m i t x := mul_nonneg (hc₂ i) (hm_nonneg i t ht' x hx)
  have hterm_le : |c₂ i * dm i t x| ≤ M := by
    have h1 : |c₂ i * dm i t x| ≤ ∑ j : SIRCCompartment, |c₂ j * dm j t x| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (c₂ j * dm j t x)) (Finset.mem_univ i)
    have h2 : ∑ j : SIRCCompartment, |c₂ j * dm j t x| ≤
        ∑ j : SIRCCompartment, |c₂ j * dm j pMax.1 pMax.2| :=
      isMaxOn_iff.mp hpMax (t, x) ⟨ht, hx⟩
    dsimp only [M]
    linarith
  have hη_abs : |η| ≤ 1 / (2 * M) := abs_le.mpr hη
  have hprod_abs : |η * (c₂ i * dm i t x)| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |η| * |c₂ i * dm i t x|
      _ ≤ (1 / (2 * M)) * M := mul_le_mul hη_abs hterm_le (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hlow : -(1 / 2) ≤ η * (c₂ i * dm i t x) := (abs_le.mp hprod_abs).1
  have hpos_den : 0 < 1 + c₂ i * (m i t x + η * dm i t x) := by linarith
  exact hpos_den.ne'

/-- Exact Gâteaux directional derivative of `mfgLagrangian` with respect to density `m` along a
continuous perturbation `dm` at `η = 0`, exhibiting both the interior coupled HJB residuals on
`[0, T] × [0, 1]` and the terminal boundary impulse `(m_I(T, x) - v_I(T, x)) dm_I(T, x) -
∑_{i ≠ I} v_i(T, x) dm_i(T, x)` on `[0, 1]`. -/
theorem hasDerivAt_mfgLagrangian_m {T β μ ε γ δ : ℝ}
    {σ c₁ c₂ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m dm α v : SIRCCompartment → ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hc₂ : ∀ i : SIRCCompartment, 0 ≤ c₂ i)
    (hm_nonneg : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, 0 ≤ m i t x)
    (hm₀_cont : ∀ i : SIRCCompartment, ContinuousOn (m₀ i) (Set.Icc 0 1))
    (hm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (m i)))
    (hdm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (dm i)))
    (hα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (α i)))
    (hv_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (v i))) :
    HasDerivAt
      (fun η : ℝ ↦
        mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ (fun i t x ↦ m i t x + η * dm i t x) α v)
      ((∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          ∑ i : SIRCCompartment, hjbResidual β μ ε γ δ σ c₁ c₂ m α v i t x * dm i t x) +
        ∫ x in (0 : ℝ)..1,
          ((m .I T x - v .I T x) * dm .I T x - v .S T x * dm .S T x -
            v .R T x * dm .R T x - v .C T x * dm .C T x)) 0 := by
  obtain ⟨r, hr_pos, hden_ne⟩ := m_variation_radius_pos hT c₂ hm_nonneg hdm_cont hc₂
  let adjOp : SIRCCompartment → ℝ → ℝ → ℝ := fun i t x ↦
    deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
      α i t x * deriv (fun y ↦ v i t y) x
  have hadj_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (adjOp i)) := by
    intro i
    have hv_c1 : ContDiff ℝ 1 (Function.uncurry (v i)) := (hv_reg i).of_le one_le_two
    exact ((continuous_deriv_left_of_contDiff_one hv_c1).add
      (continuous_const.mul (continuous_deriv2_right_of_contDiff_two (hv_reg i)))).add
      ((hα_cont i).mul (continuous_deriv_right_of_contDiff_one hv_c1))
  have hd_cost2D : HasDerivAt
      (fun η : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment,
          (strategyCostField i (α i t x) t x * (m i t x + η * dm i t x) +
            statePayment c₁ c₂ i t x (m i t x + η * dm i t x)))
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment,
          (strategyCostField i (α i t x) t x + statePaymentDerivM c₁ c₂ i t x (m i t x)) *
            dm i t x) 0 := by
    have h1 := hasDerivAt_double_intervalIntegral
      (Φ := fun η t x ↦ ∑ i : SIRCCompartment,
        (strategyCostField i (α i t x) t x * (m i t x + η * dm i t x) +
          statePayment c₁ c₂ i t x (m i t x + η * dm i t x)))
      (Φ' := fun η t x ↦ ∑ i : SIRCCompartment,
        (strategyCostField i (α i t x) t x +
          statePaymentDerivM c₁ c₂ i t x (m i t x + η * dm i t x)) * dm i t x)
      (T := T) hr_pos ?_ ?_ ?_
    · simpa only [zero_mul, add_zero] using h1
    · refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hF_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
          strategyCostField i (α i q.2.1 q.2.2) q.2.1 q.2.2 *
            (m i q.2.1 q.2.2 + q.1 * dm i q.2.1 q.2.2)) := by
        simp only [strategyCostField_apply]
        exact (continuous_strategyCost.comp ((hα_cont i).comp continuous_snd)).mul
          (((hm_cont i).comp continuous_snd).add
            (continuous_fst.mul ((hdm_cont i).comp continuous_snd)))
      exact hF_cont.continuousOn.add
        (continuousOn_statePayment_perturbed c₁ c₂ i (hm_cont i) (hdm_cont i) (hden_ne i))
    · refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hF_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
          strategyCostField i (α i q.2.1 q.2.2) q.2.1 q.2.2) := by
        simp only [strategyCostField_apply]
        exact continuous_strategyCost.comp ((hα_cont i).comp continuous_snd)
      exact (hF_cont.continuousOn.add
        (continuousOn_statePaymentDerivM_perturbed c₁ c₂ i (hm_cont i) (hdm_cont i)
          (hden_ne i))).mul ((hdm_cont i).comp continuous_snd).continuousOn
    · intro η hη t ht x hx
      refine hasDerivAt_sum_sirc fun i ↦ ?_
      have haff : HasDerivAt (fun s : ℝ ↦ m i t x + s * dm i t x) (dm i t x) η := by
        simpa only [one_mul] using ((hasDerivAt_id' η).mul_const (dm i t x)).const_add (m i t x)
      have hterm1 : HasDerivAt
          (fun s : ℝ ↦ strategyCostField i (α i t x) t x * (m i t x + s * dm i t x))
          (strategyCostField i (α i t x) t x * dm i t x) η :=
        haff.const_mul (strategyCostField i (α i t x) t x)
      have hterm2 : HasDerivAt
          (fun s : ℝ ↦ statePayment c₁ c₂ i t x (m i t x + s * dm i t x))
          (statePaymentDerivM c₁ c₂ i t x (m i t x + η * dm i t x) * dm i t x) η :=
        HasDerivAt.comp (h₂ := fun y ↦ statePayment c₁ c₂ i t x y) η
          (hasDerivAt_statePayment c₁ c₂ i t x (m i t x + η * dm i t x)
            (hden_ne i η hη t ht x hx)) haff
      exact (hterm1.add hterm2).congr_deriv (by ring)
  have hd_costTerm : HasDerivAt
      (fun η : ℝ ↦ ∫ x in (0 : ℝ)..1, (m .I T x + η * dm .I T x) ^ 2 / 2)
      (∫ x in (0 : ℝ)..1, m .I T x * dm .I T x) 0 := by
    have h1 := hasDerivAt_intervalIntegral_of_continuousOn
      (F := fun η x ↦ (m .I T x + η * dm .I T x) ^ 2 / 2)
      (F' := fun η x ↦ (m .I T x + η * dm .I T x) * dm .I T x)
      (a := 0) (b := 1) (η₀ := 0) (r := 1) zero_lt_one ?_ ?_ ?_
    · simpa only [zero_mul, add_zero] using h1
    · have hmT : Continuous (fun p : ℝ × ℝ ↦ m .I T p.2) :=
        (hm_cont .I).comp (continuous_const.prodMk continuous_snd)
      have hdmT : Continuous (fun p : ℝ × ℝ ↦ dm .I T p.2) :=
        (hdm_cont .I).comp (continuous_const.prodMk continuous_snd)
      exact (((hmT.add (continuous_fst.mul hdmT)).pow 2).div_const 2).continuousOn
    · have hmT : Continuous (fun p : ℝ × ℝ ↦ m .I T p.2) :=
        (hm_cont .I).comp (continuous_const.prodMk continuous_snd)
      have hdmT : Continuous (fun p : ℝ × ℝ ↦ dm .I T p.2) :=
        (hdm_cont .I).comp (continuous_const.prodMk continuous_snd)
      exact ((hmT.add (continuous_fst.mul hdmT)).mul hdmT).continuousOn
    · intro η _ x _
      have haff : HasDerivAt (fun s : ℝ ↦ m .I T x + s * dm .I T x) (dm .I T x) η := by
        simpa only [one_mul] using
          ((hasDerivAt_id' η).mul_const (dm .I T x)).const_add (m .I T x)
      convert (haff.fun_pow 2).div_const 2 using 1
      ring
  have hd_adj : ∀ i : SIRCCompartment, HasDerivAt
      (fun η : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        adjOp i t x * (m i t x + η * dm i t x))
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, adjOp i t x * dm i t x) 0 := by
    intro i
    refine hasDerivAt_double_intervalIntegral
      (Φ := fun η t x ↦ adjOp i t x * (m i t x + η * dm i t x))
      (Φ' := fun _ t x ↦ adjOp i t x * dm i t x)
      zero_lt_one ?_ ?_ ?_
    · exact (((hadj_cont i).comp continuous_snd).mul
        (((hm_cont i).comp continuous_snd).add
          (continuous_fst.mul ((hdm_cont i).comp continuous_snd)))).continuousOn
    · exact (((hadj_cont i).comp continuous_snd).mul
        ((hdm_cont i).comp continuous_snd)).continuousOn
    · intro η _ t _ x _
      have haff : HasDerivAt (fun s : ℝ ↦ m i t x + s * dm i t x) (dm i t x) η := by
        simpa only [one_mul] using ((hasDerivAt_id' η).mul_const (dm i t x)).const_add (m i t x)
      exact haff.const_mul _
  have hd_react_each : ∀ i : SIRCCompartment, Continuous
      (fun q : ℝ × ℝ × ℝ ↦
        (-sircReaction β μ ε γ δ (fun j ↦ m j q.2.1 q.2.2 + q.1 * dm j q.2.1 q.2.2) i) *
          v i q.2.1 q.2.2) := by
    intro i
    have hm_q : ∀ j, Continuous (fun q : ℝ × ℝ × ℝ ↦
        m j q.2.1 q.2.2 + q.1 * dm j q.2.1 q.2.2) :=
      fun j ↦ ((hm_cont j).comp continuous_snd).add
        (continuous_fst.mul ((hdm_cont j).comp continuous_snd))
    have hv_q : Continuous (fun q : ℝ × ℝ × ℝ ↦ v i q.2.1 q.2.2) :=
      (hv_reg i).continuous.comp continuous_snd
    cases i <;>
      simp only [sircReaction_S, sircReaction_I, sircReaction_R, sircReaction_C] <;>
      fun_prop
  have hd_react_sum : HasDerivAt
      (fun η : ℝ ↦ ∑ i : SIRCCompartment,
        ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (-sircReaction β μ ε γ δ (fun j ↦ m j t x + η * dm j t x) i) * v i t x)
      (-(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment,
          hjbReactionCoupling β μ ε γ δ (fun j ↦ m j t x) (fun j ↦ v j t x) i * dm i t x)) 0 := by
    have hsum_eq : ∀ η : ℝ,
        (∑ i : SIRCCompartment,
          ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
            (-sircReaction β μ ε γ δ (fun j ↦ m j t x + η * dm j t x) i) * v i t x) =
        -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          ∑ i : SIRCCompartment,
            sircReaction β μ ε γ δ (fun j ↦ m j t x + η * dm j t x) i * v i t x) := by
      intro η
      have h_slice : ∀ t : ℝ,
          (∑ i : SIRCCompartment,
            ∫ x in (0 : ℝ)..1,
              (-sircReaction β μ ε γ δ (fun j ↦ m j t x + η * dm j t x) i) * v i t x) =
          -(∫ x in (0 : ℝ)..1,
            ∑ i : SIRCCompartment,
              sircReaction β μ ε γ δ (fun j ↦ m j t x + η * dm j t x) i * v i t x) := by
        intro t
        rw [← intervalIntegral.integral_finsetSum, ← intervalIntegral.integral_neg]
        · refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp only [← Finset.sum_neg_distrib, neg_mul]
        · intro i _
          exact ((hd_react_each i).comp
            ((continuous_const : Continuous fun _ : ℝ ↦ η).prodMk
              ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk
                continuous_id))).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_finsetSum]
      · simp_rw [h_slice, intervalIntegral.integral_neg]
      · intro i _
        have hc_i : Continuous (Function.uncurry fun t x ↦
            (-sircReaction β μ ε γ δ (fun j ↦ m j t x + η * dm j t x) i) * v i t x) :=
          (hd_react_each i).comp (continuous_const.prodMk continuous_id)
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := MeasureTheory.volume) hc_i 0 1).intervalIntegrable 0 T
    simp_rw [hsum_eq]
    have h1 := hasDerivAt_double_intervalIntegral
      (Φ := fun η t x ↦ ∑ i : SIRCCompartment,
        sircReaction β μ ε γ δ (fun j ↦ m j t x + η * dm j t x) i * v i t x)
      (Φ' := fun η t x ↦ ∑ i : SIRCCompartment,
        hjbReactionCoupling β μ ε γ δ (fun j ↦ m j t x + η * dm j t x)
          (fun j ↦ v j t x) i * dm i t x)
      (T := T) (r := 1) zero_lt_one ?_ ?_ ?_
    · refine (h1.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [zero_mul, add_zero]
    · refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hpos : Continuous (fun q : ℝ × ℝ × ℝ ↦
          sircReaction β μ ε γ δ (fun j ↦ m j q.2.1 q.2.2 + q.1 * dm j q.2.1 q.2.2) i *
            v i q.2.1 q.2.2) := by
        have hneg : Continuous (fun q : ℝ × ℝ × ℝ ↦
            -((-sircReaction β μ ε γ δ (fun j ↦ m j q.2.1 q.2.2 + q.1 * dm j q.2.1 q.2.2) i) *
              v i q.2.1 q.2.2)) := (hd_react_each i).neg
        simpa only [neg_mul, neg_neg] using hneg
      exact hpos.continuousOn
    · refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hm_q : ∀ j, Continuous (fun q : ℝ × ℝ × ℝ ↦
          m j q.2.1 q.2.2 + q.1 * dm j q.2.1 q.2.2) :=
        fun j ↦ ((hm_cont j).comp continuous_snd).add
          (continuous_fst.mul ((hdm_cont j).comp continuous_snd))
      have hv_q : ∀ j, Continuous (fun q : ℝ × ℝ × ℝ ↦ v j q.2.1 q.2.2) :=
        fun j ↦ (hv_reg j).continuous.comp continuous_snd
      have hdm_i : Continuous (fun q : ℝ × ℝ × ℝ ↦ dm i q.2.1 q.2.2) :=
        (hdm_cont i).comp continuous_snd
      have hcpl : Continuous (fun q : ℝ × ℝ × ℝ ↦
          hjbReactionCoupling β μ ε γ δ
            (fun j ↦ m j q.2.1 q.2.2 + q.1 * dm j q.2.1 q.2.2)
            (fun j ↦ v j q.2.1 q.2.2) i * dm i q.2.1 q.2.2) := by
        cases i <;>
          simp only [hjbReactionCoupling_S, hjbReactionCoupling_I, hjbReactionCoupling_R,
            hjbReactionCoupling_C] <;>
          fun_prop
      exact hcpl.continuousOn
    · intro η _ t _ x _
      exact hasDerivAt_sum_sircReaction_mul β μ ε γ δ
        (fun j ↦ m j t x) (fun j ↦ dm j t x) (fun j ↦ v j t x) η
  have hd_bnd : ∀ i : SIRCCompartment, HasDerivAt
      (fun η : ℝ ↦ ∫ x in (0 : ℝ)..1,
        (v i T x * (m i T x + η * dm i T x) - v i 0 x * m₀ i x))
      (∫ x in (0 : ℝ)..1, v i T x * dm i T x) 0 := by
    intro i
    refine hasDerivAt_intervalIntegral_of_continuousOn
      (F := fun η x ↦ v i T x * (m i T x + η * dm i T x) - v i 0 x * m₀ i x)
      (F' := fun _ x ↦ v i T x * dm i T x)
      (a := 0) (b := 1) (η₀ := 0) (r := 1) zero_lt_one ?_ ?_ ?_
    · rw [Set.uIcc_of_le zero_le_one]
      have hvT : Continuous (fun p : ℝ × ℝ ↦ v i T p.2) :=
        (hv_reg i).continuous.comp (continuous_const.prodMk continuous_snd)
      have hmT : Continuous (fun p : ℝ × ℝ ↦ m i T p.2) :=
        (hm_cont i).comp (continuous_const.prodMk continuous_snd)
      have hdmT : Continuous (fun p : ℝ × ℝ ↦ dm i T p.2) :=
        (hdm_cont i).comp (continuous_const.prodMk continuous_snd)
      have hv0 : Continuous (fun p : ℝ × ℝ ↦ v i 0 p.2) :=
        (hv_reg i).continuous.comp (continuous_const.prodMk continuous_snd)
      have hm0_p : ContinuousOn (fun p : ℝ × ℝ ↦ m₀ i p.2)
          (Set.Icc (0 - 1) (0 + 1) ×ˢ Set.Icc 0 1) :=
        (hm₀_cont i).comp continuousOn_snd fun p hp ↦ hp.2
      exact (hvT.mul (hmT.add (continuous_fst.mul hdmT))).continuousOn.sub
        (hv0.continuousOn.mul hm0_p)
    · have hvT : Continuous (fun p : ℝ × ℝ ↦ v i T p.2) :=
        (hv_reg i).continuous.comp (continuous_const.prodMk continuous_snd)
      have hdmT : Continuous (fun p : ℝ × ℝ ↦ dm i T p.2) :=
        (hdm_cont i).comp (continuous_const.prodMk continuous_snd)
      exact (hvT.mul hdmT).continuousOn
    · intro η _ x _
      have haff : HasDerivAt (fun s : ℝ ↦ m i T x + s * dm i T x) (dm i T x) η := by
        simpa only [one_mul] using ((hasDerivAt_id' η).mul_const (dm i T x)).const_add (m i T x)
      exact (haff.const_mul (v i T x)).sub_const (v i 0 x * m₀ i x)
  have hd_adj_sum := hasDerivAt_sum_sirc fun i ↦ (hd_adj i).neg
  have hd_bnd_sum := hasDerivAt_sum_sirc hd_bnd
  have hd_weak_sum : HasDerivAt
      (fun η : ℝ ↦ ∑ i : SIRCCompartment,
        weakResidual T β μ ε γ δ σ m₀ (fun j t x ↦ m j t x + η * dm j t x) α v i)
      ((∑ i : SIRCCompartment,
          -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, adjOp i t x * dm i t x)) +
        (-(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          ∑ i : SIRCCompartment,
            hjbReactionCoupling β μ ε γ δ (fun j ↦ m j t x) (fun j ↦ v j t x) i * dm i t x)) +
        ∑ i : SIRCCompartment, ∫ x in (0 : ℝ)..1, v i T x * dm i T x) 0 := by
    have hsplit_sum : ∀ η : ℝ,
        (∑ i : SIRCCompartment,
          weakResidual T β μ ε γ δ σ m₀ (fun j t x ↦ m j t x + η * dm j t x) α v i) =
        (∑ i : SIRCCompartment,
          -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
            adjOp i t x * (m i t x + η * dm i t x))) +
        (∑ i : SIRCCompartment,
          ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
            (-sircReaction β μ ε γ δ (fun j ↦ m j t x + η * dm j t x) i) * v i t x) +
        (∑ i : SIRCCompartment,
          ∫ x in (0 : ℝ)..1,
            (v i T x * (m i T x + η * dm i T x) - v i 0 x * m₀ i x)) := by
      intro η
      simp only [weakResidual_def, adjOp, Finset.sum_add_distrib]
    simp_rw [hsplit_sum]
    exact (hd_adj_sum.add hd_react_sum).add hd_bnd_sum
  have hd_total := (hd_cost2D.add hd_costTerm).sub hd_weak_sum
  have h_outer_on : ∀ {G : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry G) (Set.uIcc 0 T ×ˢ Set.Icc (0 : ℝ) 1) →
      IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..1, G t x) MeasureTheory.volume 0 T :=
    fun hG ↦ (continuousOn_unit_intervalIntegral hG).intervalIntegrable
  have hadj_merge :
      (∑ i : SIRCCompartment,
        -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, adjOp i t x * dm i t x)) =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment, adjOp i t x * dm i t x) :=
    sum_neg_double_intervalIntegral_eq fun i ↦ (hadj_cont i).mul (hdm_cont i)
  have hcost0_on : ContinuousOn
      (Function.uncurry fun t x ↦
        ∑ i : SIRCCompartment,
          (strategyCostField i (α i t x) t x + statePaymentDerivM c₁ c₂ i t x (m i t x)) *
            dm i t x)
      (Set.uIcc 0 T ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hF : Continuous (fun p : ℝ × ℝ ↦ strategyCostField i (α i p.1 p.2) p.1 p.2) := by
      simp only [strategyCostField_apply]
      exact continuous_strategyCost.comp (hα_cont i)
    have hstate0 : ContinuousOn
        (fun p : ℝ × ℝ ↦ statePaymentDerivM c₁ c₂ i p.1 p.2 (m i p.1 p.2))
        (Set.uIcc 0 T ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hsub := (continuousOn_statePaymentDerivM_perturbed c₁ c₂ i (hm_cont i) (hdm_cont i)
        (hden_ne i)).comp (continuousOn_const.prodMk continuousOn_id)
        (fun p hp ↦ ⟨⟨neg_nonpos.mpr hr_pos.le, hr_pos.le⟩, hp⟩)
      exact hsub.congr fun p _ ↦ by simp
    exact (hF.continuousOn.add hstate0).mul (hdm_cont i).continuousOn
  have hadj0_cont : Continuous
      (Function.uncurry fun t x ↦ ∑ i : SIRCCompartment, adjOp i t x * dm i t x) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (hadj_cont i).mul (hdm_cont i)
  have hreact0_cont : Continuous
      (Function.uncurry fun t x ↦
        ∑ i : SIRCCompartment,
          hjbReactionCoupling β μ ε γ δ (fun j ↦ m j t x) (fun j ↦ v j t x) i * dm i t x) := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hm_p : ∀ j, Continuous (fun p : ℝ × ℝ ↦ m j p.1 p.2) := fun j ↦ hm_cont j
    have hv_p : ∀ j, Continuous (fun p : ℝ × ℝ ↦ v j p.1 p.2) := fun j ↦ (hv_reg j).continuous
    have hdm_p : Continuous (fun p : ℝ × ℝ ↦ dm i p.1 p.2) := hdm_cont i
    cases i <;>
      simp only [hjbReactionCoupling_S, hjbReactionCoupling_I, hjbReactionCoupling_R,
        hjbReactionCoupling_C] <;>
      fun_prop
  have hhjb_merge :
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment,
          (strategyCostField i (α i t x) t x + statePaymentDerivM c₁ c₂ i t x (m i t x)) *
            dm i t x) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment, adjOp i t x * dm i t x) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment,
          hjbReactionCoupling β μ ε γ δ (fun j ↦ m j t x) (fun j ↦ v j t x) i * dm i t x) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment, hjbResidual β μ ε γ δ σ c₁ c₂ m α v i t x * dm i t x := by
    have ho1 := h_outer_on hcost0_on
    have ho2 := h_outer_on hadj0_cont.continuousOn
    have ho3 := h_outer_on hreact0_cont.continuousOn
    rw [← intervalIntegral.integral_add ho1 ho2, ← intervalIntegral.integral_add (ho1.add ho2) ho3]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hi1 : IntervalIntegrable
        (fun x ↦ ∑ i : SIRCCompartment,
          (strategyCostField i (α i t x) t x + statePaymentDerivM c₁ c₂ i t x (m i t x)) *
            dm i t x) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact hcost0_on.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
    have h_slice_c : ∀ (G : ℝ → ℝ → ℝ), Continuous (Function.uncurry G) →
        IntervalIntegrable (G t) MeasureTheory.volume 0 1 := fun _ hG ↦
      (hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk
        continuous_id)).intervalIntegrable 0 1
    have hi2 := h_slice_c _ hadj0_cont
    have hi3 := h_slice_c _ hreact0_cont
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [adjOp]
    rw [hjbResidual_def]
    ring
  have hterm_merge :
      (∫ x in (0 : ℝ)..1, m .I T x * dm .I T x) -
      (∑ i : SIRCCompartment, ∫ x in (0 : ℝ)..1, v i T x * dm i T x) =
      ∫ x in (0 : ℝ)..1,
        ((m .I T x - v .I T x) * dm .I T x - v .S T x * dm .S T x -
          v .R T x * dm .R T x - v .C T x * dm .C T x) := by
    have hint_mI : IntervalIntegrable (fun x ↦ m .I T x * dm .I T x) MeasureTheory.volume 0 1 :=
      (((hm_cont .I).comp (continuous_const.prodMk continuous_id)).mul
        ((hdm_cont .I).comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
    have hint_v : ∀ i : SIRCCompartment,
        IntervalIntegrable (fun x ↦ v i T x * dm i T x) MeasureTheory.volume 0 1 :=
      fun i ↦ (((hv_reg i).continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((hdm_cont i).comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hint_v i)]
    have hint_sum_v : IntervalIntegrable (fun x ↦ ∑ i : SIRCCompartment, v i T x * dm i T x)
        MeasureTheory.volume 0 1 := by
      have hc_sum : Continuous (fun x ↦ ∑ i : SIRCCompartment, v i T x * dm i T x) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          ((hv_reg i).continuous.comp ((continuous_const : Continuous fun _ : ℝ ↦ T).prodMk
            continuous_id)).mul
          ((hdm_cont i).comp ((continuous_const : Continuous fun _ : ℝ ↦ T).prodMk continuous_id))
      exact hc_sum.intervalIntegrable 0 1
    change (∫ x in (0 : ℝ)..1, m .I T x * dm .I T x) -
        (∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, v i T x * dm i T x) = _
    rw [← intervalIntegral.integral_sub hint_mI hint_sum_v]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [sum_sircCompartment]
    ring
  have hval_eq :
      ((∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          ∑ i : SIRCCompartment,
            (strategyCostField i (α i t x) t x + statePaymentDerivM c₁ c₂ i t x (m i t x)) *
              dm i t x) +
        ∫ x in (0 : ℝ)..1, m .I T x * dm .I T x) -
      ((∑ i : SIRCCompartment,
          -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, adjOp i t x * dm i t x)) +
        (-(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          ∑ i : SIRCCompartment,
            hjbReactionCoupling β μ ε γ δ (fun j ↦ m j t x) (fun j ↦ v j t x) i * dm i t x)) +
        ∑ i : SIRCCompartment, ∫ x in (0 : ℝ)..1, v i T x * dm i T x) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment, hjbResidual β μ ε γ δ σ c₁ c₂ m α v i t x * dm i t x) +
      ∫ x in (0 : ℝ)..1,
        ((m .I T x - v .I T x) * dm .I T x - v .S T x * dm .S T x -
          v .R T x * dm .R T x - v .C T x * dm .C T x) := by
    rw [hadj_merge]
    linarith [hhjb_merge, hterm_merge]
  have hlag_fn :
      (fun η : ℝ ↦
        mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ (fun i t x ↦ m i t x + η * dm i t x) α v) =
      ((fun η : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment,
          (strategyCostField i (α i t x) t x * (m i t x + η * dm i t x) +
            statePayment c₁ c₂ i t x (m i t x + η * dm i t x))) +
        fun η : ℝ ↦ ∫ x in (0 : ℝ)..1, (m .I T x + η * dm .I T x) ^ 2 / 2) -
      (fun η : ℝ ↦ ∑ i : SIRCCompartment,
        weakResidual T β μ ε γ δ σ m₀ (fun j t x ↦ m j t x + η * dm j t x) α v i) := by
    ext η; simp [mfgLagrangian_def, mfgCostFunctional_def]
  rw [hlag_fn]
  exact hd_total.congr_deriv hval_eq

/-- Stationarity of `mfgLagrangian` with respect to arbitrary continuous density variations `dm`
when `v` solves the interior HJB system `hjbResidual = 0` on `[0, T] × [0, 1]` and matches the
terminal infected-density impulse `v_I(T, x) = m_I(T, x)` with `v_S(T, x) = v_R(T, x) =
v_C(T, x) = 0` on `[0, 1]`. -/
theorem hasDerivAt_mfgLagrangian_m_eq_zero_of_hjb {T β μ ε γ δ : ℝ}
    {σ c₁ c₂ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m dm α v : SIRCCompartment → ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hc₂ : ∀ i : SIRCCompartment, 0 ≤ c₂ i)
    (hm_nonneg : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, 0 ≤ m i t x)
    (hm₀_cont : ∀ i : SIRCCompartment, ContinuousOn (m₀ i) (Set.Icc 0 1))
    (hm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (m i)))
    (hdm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (dm i)))
    (hα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (α i)))
    (hv_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (v i)))
    (hhjb : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
      hjbResidual β μ ε γ δ σ c₁ c₂ m α v i t x = 0)
    (htermI : ∀ x ∈ Set.Icc 0 1, v .I T x = m .I T x)
    (htermS : ∀ x ∈ Set.Icc 0 1, v .S T x = 0)
    (htermR : ∀ x ∈ Set.Icc 0 1, v .R T x = 0)
    (htermC : ∀ x ∈ Set.Icc 0 1, v .C T x = 0) :
    HasDerivAt
      (fun η : ℝ ↦
        mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ (fun i t x ↦ m i t x + η * dm i t x) α v)
      0 0 := by
  have hd := hasDerivAt_mfgLagrangian_m (β := β) (μ := μ) (ε := ε) (γ := γ) (δ := δ)
    (σ := σ) (c₁ := c₁) hT hc₂ hm_nonneg hm₀_cont hm_cont hdm_cont hα_cont hv_reg
  have hint_zero : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      ∑ i : SIRCCompartment, hjbResidual β μ ε γ δ σ c₁ c₂ m α v i t x * dm i t x) = 0 :=
    (intervalIntegral.integral_congr fun t ht ↦ (intervalIntegral.integral_congr fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Set.uIcc_of_le hT] at ht; rw [Set.uIcc_of_le zero_le_one] at hx
        simp [hhjb i t ht x hx]).trans intervalIntegral.integral_zero).trans
      intervalIntegral.integral_zero
  have hterm_zero : (∫ x in (0 : ℝ)..1,
      ((m .I T x - v .I T x) * dm .I T x - v .S T x * dm .S T x -
        v .R T x * dm .R T x - v .C T x * dm .C T x)) = 0 :=
    (intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp [htermI x hx, htermS x hx, htermR x hx, htermC x hx]).trans
      intervalIntegral.integral_zero
  rwa [hint_zero, hterm_zero, add_zero] at hd

/-- Interior-variation stationarity of `mfgLagrangian` under homogeneous terminal multipliers
`v_i(T, x) = 0` for density perturbations satisfying `dm_I(T, x) = 0` on `[0, 1]`. -/
theorem hasDerivAt_mfgLagrangian_m_eq_zero_of_zeroTerminal {T β μ ε γ δ : ℝ}
    {σ c₁ c₂ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m dm α v : SIRCCompartment → ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hc₂ : ∀ i : SIRCCompartment, 0 ≤ c₂ i)
    (hm_nonneg : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, 0 ≤ m i t x)
    (hm₀_cont : ∀ i : SIRCCompartment, ContinuousOn (m₀ i) (Set.Icc 0 1))
    (hm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (m i)))
    (hdm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (dm i)))
    (hα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (α i)))
    (hv_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (v i)))
    (hhjb : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
      hjbResidual β μ ε γ δ σ c₁ c₂ m α v i t x = 0)
    (hvT : ∀ i : SIRCCompartment, ∀ x ∈ Set.Icc 0 1, v i T x = 0)
    (hdmT : ∀ x ∈ Set.Icc 0 1, dm .I T x = 0) :
    HasDerivAt
      (fun η : ℝ ↦
        mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ (fun i t x ↦ m i t x + η * dm i t x) α v)
      0 0 := by
  have hd := hasDerivAt_mfgLagrangian_m (β := β) (μ := μ) (ε := ε) (γ := γ) (δ := δ)
    (σ := σ) (c₁ := c₁) hT hc₂ hm_nonneg hm₀_cont hm_cont hdm_cont hα_cont hv_reg
  have hint_zero : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      ∑ i : SIRCCompartment, hjbResidual β μ ε γ δ σ c₁ c₂ m α v i t x * dm i t x) = 0 :=
    (intervalIntegral.integral_congr fun t ht ↦ (intervalIntegral.integral_congr fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Set.uIcc_of_le hT] at ht; rw [Set.uIcc_of_le zero_le_one] at hx
        simp [hhjb i t ht x hx]).trans intervalIntegral.integral_zero).trans
      intervalIntegral.integral_zero
  have hterm_zero : (∫ x in (0 : ℝ)..1,
      ((m .I T x - v .I T x) * dm .I T x - v .S T x * dm .S T x -
        v .R T x * dm .R T x - v .C T x * dm .C T x)) = 0 :=
    (intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp [hvT .I x hx, hvT .S x hx, hvT .R x hx, hvT .C x hx, hdmT x hx]).trans
      intervalIntegral.integral_zero
  rwa [hint_zero, hterm_zero, add_zero] at hd

/-! ### 3. Control First Variation and Unique Feedback Inversion -/

private lemma hasDerivAt_cost_control_variation {T : ℝ} {c₁ c₂ : SIRCCompartment → ℝ}
    {m α dα : SIRCCompartment → ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hc₂ : ∀ i : SIRCCompartment, 0 ≤ c₂ i)
    (hm_nonneg : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, 0 ≤ m i t x)
    (hm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (m i)))
    (hα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (α i)))
    (hdα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (dα i))) :
    HasDerivAt
      (fun η : ℝ ↦ mfgCostFunctional T c₁ c₂ m (fun i t x ↦ α i t x + η * dα i t x))
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment, strategyCostDeriv (α i t x) * m i t x * dα i t x) 0 := by
  have hden_ne0 : ∀ (i : SIRCCompartment), ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      ∀ t ∈ Set.uIcc 0 T, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        1 + c₂ i * (m i t x + η * (0 : ℝ)) ≠ 0 := by
    intro i _ _ t ht x hx
    rw [Set.uIcc_of_le hT] at ht
    have hnn : 0 ≤ c₂ i * m i t x := mul_nonneg (hc₂ i) (hm_nonneg i t ht x hx)
    linarith
  have hd_run : HasDerivAt
      (fun η : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment,
          (strategyCostField i (α i t x + η * dα i t x) t x * m i t x +
            statePayment c₁ c₂ i t x (m i t x)))
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment, strategyCostDeriv (α i t x) * m i t x * dα i t x) 0 := by
    have h1 := hasDerivAt_double_intervalIntegral
      (Φ := fun η t x ↦ ∑ i : SIRCCompartment,
        (strategyCostField i (α i t x + η * dα i t x) t x * m i t x +
          statePayment c₁ c₂ i t x (m i t x)))
      (Φ' := fun η t x ↦ ∑ i : SIRCCompartment,
        strategyCostDeriv (α i t x + η * dα i t x) * m i t x * dα i t x)
      (T := T) (r := 1) zero_lt_one ?_ ?_ ?_
    · simpa only [zero_mul, add_zero] using h1
    · refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hF : Continuous (fun q : ℝ × ℝ × ℝ ↦
          strategyCostField i (α i q.2.1 q.2.2 + q.1 * dα i q.2.1 q.2.2) q.2.1 q.2.2 *
            m i q.2.1 q.2.2) := by
        simp only [strategyCostField_apply]
        exact (continuous_strategyCost.comp
          (((hα_cont i).comp continuous_snd).add
            (continuous_fst.mul ((hdα_cont i).comp continuous_snd)))).mul
          ((hm_cont i).comp continuous_snd)
      have hstate : ContinuousOn
          (fun q : ℝ × ℝ × ℝ ↦ statePayment c₁ c₂ i q.2.1 q.2.2 (m i q.2.1 q.2.2))
          (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.uIcc 0 T ×ˢ Set.Icc (0 : ℝ) 1)) := by
        have h0 := continuousOn_statePayment_perturbed (dm := fun _ _ _ ↦ 0) c₁ c₂ i (hm_cont i)
          continuous_const (hden_ne0 i)
        exact h0.congr fun q _ ↦ by simp
      exact hF.continuousOn.add hstate
    · refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      exact (((continuous_strategyCostDeriv.comp
        (((hα_cont i).comp continuous_snd).add
          (continuous_fst.mul ((hdα_cont i).comp continuous_snd)))).mul
        ((hm_cont i).comp continuous_snd)).mul
        ((hdα_cont i).comp continuous_snd)).continuousOn
    · intro η _ t _ x _
      refine hasDerivAt_sum_sirc fun i ↦ ?_
      simp only [strategyCostField_apply]
      have haff : HasDerivAt (fun s : ℝ ↦ α i t x + s * dα i t x) (dα i t x) η := by
        simpa only [one_mul] using
          ((hasDerivAt_id' η).mul_const (dα i t x)).const_add (α i t x)
      have hsc : HasDerivAt
          (fun s : ℝ ↦ strategyCost (α i t x + s * dα i t x) * m i t x +
            statePayment c₁ c₂ i t x (m i t x))
          (strategyCostDeriv (α i t x + η * dα i t x) * m i t x * dα i t x) η := by
        have h1 := ((hasDerivAt_strategyCost (α i t x + η * dα i t x)).comp η haff).mul_const
          (m i t x)
        have h2 := h1.add_const (statePayment c₁ c₂ i t x (m i t x))
        simpa only [mul_assoc, mul_comm (dα i t x) (m i t x), Function.comp_apply] using h2
      exact hsc
  have hfn_eq : (fun η : ℝ ↦ mfgCostFunctional T c₁ c₂ m (fun i t x ↦ α i t x + η * dα i t x)) =
      (fun η : ℝ ↦
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          ∑ i : SIRCCompartment,
            (strategyCostField i (α i t x + η * dα i t x) t x * m i t x +
              statePayment c₁ c₂ i t x (m i t x))) +
        ∫ x in (0 : ℝ)..1, (m .I T x) ^ 2 / 2) := by
    ext η
    rw [mfgCostFunctional_def]
  rw [hfn_eq]
  exact hd_run.add_const (∫ x in (0 : ℝ)..1, (m .I T x) ^ 2 / 2)

private lemma combine_control_variation_integral {T : ℝ}
    {m dα : SIRCCompartment → ℝ → ℝ → ℝ} {coeff₁ coeff₂ : SIRCCompartment → ℝ → ℝ → ℝ}
    (hc₁ : ∀ i : SIRCCompartment, Continuous (Function.uncurry (coeff₁ i)))
    (hc₂ : ∀ i : SIRCCompartment, Continuous (Function.uncurry (coeff₂ i)))
    (hm : ∀ i : SIRCCompartment, Continuous (Function.uncurry (m i)))
    (hdα : ∀ i : SIRCCompartment, Continuous (Function.uncurry (dα i))) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      ∑ i : SIRCCompartment, coeff₁ i t x * m i t x * dα i t x) -
    (∑ i : SIRCCompartment,
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, coeff₂ i t x * m i t x * dα i t x)) =
    ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      ∑ i : SIRCCompartment, (coeff₁ i t x + coeff₂ i t x) * m i t x * dα i t x := by
  have h1_cont : Continuous (Function.uncurry fun t x ↦
      ∑ i : SIRCCompartment, coeff₁ i t x * m i t x * dα i t x) :=
    continuous_finsetSum Finset.univ fun i _ ↦ ((hc₁ i).mul (hm i)).mul (hdα i)
  have h2_each : ∀ i : SIRCCompartment, Continuous (Function.uncurry fun t x ↦
      coeff₂ i t x * m i t x * dα i t x) :=
    fun i ↦ ((hc₂ i).mul (hm i)).mul (hdα i)
  have h2_cont : Continuous (Function.uncurry fun t x ↦
      ∑ i : SIRCCompartment, coeff₂ i t x * m i t x * dα i t x) :=
    continuous_finsetSum Finset.univ fun i _ ↦ h2_each i
  rw [sum_neg_double_intervalIntegral_eq h2_each, sub_neg_eq_add]
  have h_outer_int : ∀ (G : ℝ → ℝ → ℝ), Continuous (Function.uncurry G) →
      IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..1, G t x) MeasureTheory.volume 0 T :=
    fun _ hG ↦ (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hG 0 1).intervalIntegrable 0 T
  have ho1 := h_outer_int _ h1_cont
  have ho2 := h_outer_int _ h2_cont
  rw [← intervalIntegral.integral_add ho1 ho2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h_slice_int : ∀ (G : ℝ → ℝ → ℝ), Continuous (Function.uncurry G) →
      IntervalIntegrable (G t) MeasureTheory.volume 0 1 := fun _ hG ↦
    (hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk
      continuous_id)).intervalIntegrable 0 1
  have hi1 := h_slice_int _ h1_cont
  have hi2 := h_slice_int _ h2_cont
  rw [← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact Gâteaux directional derivative of `mfgLagrangian` with respect to control `α` along a
continuous perturbation `dα` at `η = 0`. -/
theorem hasDerivAt_mfgLagrangian_alpha {T β μ ε γ δ : ℝ}
    {σ c₁ c₂ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m α dα v : SIRCCompartment → ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hc₂ : ∀ i : SIRCCompartment, 0 ≤ c₂ i)
    (hm_nonneg : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, 0 ≤ m i t x)
    (hm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (m i)))
    (hα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (α i)))
    (hdα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (dα i)))
    (hv_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (v i))) :
    HasDerivAt
      (fun η : ℝ ↦
        mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ m (fun i t x ↦ α i t x + η * dα i t x) v)
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment,
          (strategyCostDeriv (α i t x) + deriv (fun y ↦ v i t y) x) * m i t x * dα i t x) 0 := by
  have hd_cost := hasDerivAt_cost_control_variation (c₁ := c₁) hT hc₂ hm_nonneg hm_cont hα_cont
    hdα_cont
  have hd_weak : ∀ i : SIRCCompartment, HasDerivAt
      (fun η : ℝ ↦
        weakResidual T β μ ε γ δ σ m₀ m (fun j t x ↦ α j t x + η * dα j t x) v i)
      (-(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        deriv (fun y ↦ v i t y) x * m i t x * dα i t x)) 0 := by
    intro i
    have hv_c1 : ContDiff ℝ 1 (Function.uncurry (v i)) := (hv_reg i).of_le one_le_two
    have hv_t := continuous_deriv_left_of_contDiff_one hv_c1
    have hv_x := continuous_deriv_right_of_contDiff_one hv_c1
    have hv_xx := continuous_deriv2_right_of_contDiff_two (hv_reg i)
    have hd1 : HasDerivAt
        (fun η : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
            (α i t x + η * dα i t x) * deriv (fun y ↦ v i t y) x) * m i t x)
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          deriv (fun y ↦ v i t y) x * m i t x * dα i t x) 0 := by
      refine hasDerivAt_double_intervalIntegral
        (Φ := fun η t x ↦
          (deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
            (α i t x + η * dα i t x) * deriv (fun y ↦ v i t y) x) * m i t x)
        (Φ' := fun _ t x ↦ deriv (fun y ↦ v i t y) x * m i t x * dα i t x)
        zero_lt_one ?_ ?_ ?_
      · exact ((((hv_t.comp continuous_snd).add
          (continuous_const.mul (hv_xx.comp continuous_snd))).add
          ((((hα_cont i).comp continuous_snd).add
            (continuous_fst.mul ((hdα_cont i).comp continuous_snd))).mul
            (hv_x.comp continuous_snd))).mul
          ((hm_cont i).comp continuous_snd)).continuousOn
      · exact (((hv_x.comp continuous_snd).mul ((hm_cont i).comp continuous_snd)).mul
          ((hdα_cont i).comp continuous_snd)).continuousOn
      · intro η _ t _ x _
        have haff : HasDerivAt (fun s : ℝ ↦ α i t x + s * dα i t x) (dα i t x) η := by
          simpa only [one_mul] using ((hasDerivAt_id' η).mul_const (dα i t x)).const_add (α i t x)
        have hlin := ((haff.mul_const (deriv (fun y ↦ v i t y) x)).const_add
          (deriv (fun s ↦ v i s x) t +
            (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x)).mul_const (m i t x)
        exact hlin.congr_deriv (by ring)
    have hfn_eq : (fun η : ℝ ↦
        weakResidual T β μ ε γ δ σ m₀ m (fun j t x ↦ α j t x + η * dα j t x) v i) =
        (fun η : ℝ ↦
          (-(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
            (deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
              (α i t x + η * dα i t x) * deriv (fun y ↦ v i t y) x) * m i t x) +
            ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
              (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * v i t x) +
          ∫ x in (0 : ℝ)..1, (v i T x * m i T x - v i 0 x * m₀ i x)) := by
      ext η; rw [weakResidual_def]
    rw [hfn_eq]
    exact (hd1.neg.add_const _).add_const _
  have hd_total := hd_cost.sub (hasDerivAt_sum_sirc hd_weak)
  have hmerge := combine_control_variation_integral (T := T) (m := m) (dα := dα)
    (coeff₁ := fun i t x ↦ strategyCostDeriv (α i t x))
    (coeff₂ := fun i t x ↦ deriv (fun y ↦ v i t y) x)
    (fun i ↦ continuous_strategyCostDeriv.comp (hα_cont i))
    (fun i ↦ continuous_deriv_right_of_contDiff_one ((hv_reg i).of_le one_le_two))
    hm_cont hdα_cont
  rwa [hmerge] at hd_total

/-- Pointwise first-order control optimality condition
`(∂F_i / ∂α_i)(α_i, t, x) + ∂_x v_i(t, x) = 0` on `[0, T] × [0, 1]` across all four SIRC
compartments, with spatial differentiability of `v_i(t, ·)` at `x`. -/
def SatisfiesControlOptimality (α v : SIRCCompartment → ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
    DifferentiableAt ℝ (fun y ↦ v i t y) x ∧
    strategyCostDeriv (α i t x) + deriv (fun y ↦ v i t y) x = 0

theorem satisfiesControlOptimality_def (α v : SIRCCompartment → ℝ → ℝ → ℝ) (T : ℝ) :
    SatisfiesControlOptimality α v T =
      (∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
        DifferentiableAt ℝ (fun y ↦ v i t y) x ∧
        strategyCostDeriv (α i t x) + deriv (fun y ↦ v i t y) x = 0) := by rfl

@[simp, grind =]
theorem satisfiesControlOptimality_iff {α v : SIRCCompartment → ℝ → ℝ → ℝ} {T : ℝ} :
    SatisfiesControlOptimality α v T ↔
      ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
        DifferentiableAt ℝ (fun y ↦ v i t y) x ∧
        strategyCostDeriv (α i t x) + deriv (fun y ↦ v i t y) x = 0 := Iff.rfl

/-- Unique feedback control map `optimalControl v i t x = (∂F_i / ∂α_i)⁻¹(-∂_x v_i(t, x))` solving
the first-order control optimality equation. -/
noncomputable def optimalControl (v : SIRCCompartment → ℝ → ℝ → ℝ)
    (i : SIRCCompartment) (t x : ℝ) : ℝ :=
  invStrategyCostDeriv (-deriv (fun y ↦ v i t y) x)

theorem optimalControl_def (v : SIRCCompartment → ℝ → ℝ → ℝ)
    (i : SIRCCompartment) (t x : ℝ) :
    optimalControl v i t x = invStrategyCostDeriv (-deriv (fun y ↦ v i t y) x) := by rfl

@[simp, grind =]
theorem optimalControl_zero (i : SIRCCompartment) (t x : ℝ) :
    optimalControl 0 i t x = 0 := by
  simp [optimalControl_def]

/-- `optimalControl v` satisfies `SatisfiesControlOptimality` on `[0, T] × [0, 1]` for every
spatially differentiable multiplier field `v` and horizon `T`. -/
theorem satisfiesControlOptimality_optimalControl (v : SIRCCompartment → ℝ → ℝ → ℝ) (T : ℝ)
    (hv_diff : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
      DifferentiableAt ℝ (fun y ↦ v i t y) x) :
    SatisfiesControlOptimality (optimalControl v) v T := by
  intro i t ht x hx
  exact ⟨hv_diff i t ht x hx,
    by rw [optimalControl_def, strategyCostDeriv_invStrategyCostDeriv, neg_add_cancel]⟩

/-- Whenever `v` satisfies homogeneous Neumann boundary conditions `SatisfiesNeumannBC v T`, the
optimal feedback control `optimalControl v` automatically satisfies homogeneous Dirichlet boundary
conditions `SatisfiesZeroBoundaryControl (optimalControl v) T`. -/
theorem satisfiesZeroBoundaryControl_optimalControl {v : SIRCCompartment → ℝ → ℝ → ℝ} {T : ℝ}
    (hv_bc : SatisfiesNeumannBC v T) :
    SatisfiesZeroBoundaryControl (optimalControl v) T := by
  rw [satisfiesZeroBoundaryControl_iff]
  intro i t ht
  obtain ⟨h0, h1⟩ := satisfiesNeumannBC_iff.mp hv_bc i t ht
  simp [optimalControl_def, h0.deriv, h1.deriv]

/-- Unique solvability and automatic boundary-condition preservation for the control optimality
equation: for every spatially differentiable multiplier `v` satisfying `SatisfiesNeumannBC v T`,
`optimalControl v` solves `SatisfiesControlOptimality` and `SatisfiesZeroBoundaryControl`, and
every control `α` solving `SatisfiesControlOptimality α v T` agrees with `optimalControl v` on
`[0, T] × [0, 1]` and therefore satisfies `SatisfiesZeroBoundaryControl α T`. -/
theorem exists_unique_controlOptimality_and_zeroBoundary
    {v : SIRCCompartment → ℝ → ℝ → ℝ} {T : ℝ} (hv_bc : SatisfiesNeumannBC v T)
    (hv_diff : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
      DifferentiableAt ℝ (fun y ↦ v i t y) x) :
    SatisfiesControlOptimality (optimalControl v) v T ∧
    SatisfiesZeroBoundaryControl (optimalControl v) T ∧
    ∀ α : SIRCCompartment → ℝ → ℝ → ℝ, SatisfiesControlOptimality α v T →
      (∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
        α i t x = optimalControl v i t x) ∧
      SatisfiesZeroBoundaryControl α T := by
  refine ⟨satisfiesControlOptimality_optimalControl v T hv_diff,
    satisfiesZeroBoundaryControl_optimalControl hv_bc, fun α hα ↦ ?_⟩
  have heq : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
      α i t x = optimalControl v i t x := by
    intro i t ht x hx
    have hopt := (hα i t ht x hx).2
    have hval : strategyCostDeriv (α i t x) = -deriv (fun y ↦ v i t y) x := by linarith
    rw [optimalControl_def, ← hval, invStrategyCostDeriv_strategyCostDeriv]
  refine ⟨heq, satisfiesZeroBoundaryControl_iff.mpr fun i t ht ↦ ?_⟩
  obtain ⟨h0, h1⟩ :=
    satisfiesZeroBoundaryControl_iff.mp (satisfiesZeroBoundaryControl_optimalControl hv_bc) i t ht
  exact ⟨(heq i t ht 0 ⟨le_rfl, zero_le_one⟩).trans h0,
    (heq i t ht 1 ⟨zero_le_one, le_rfl⟩).trans h1⟩

/-- Under `SatisfiesControlOptimality α v T`, the Gâteaux directional derivative of
`mfgLagrangian` with respect to `α` vanishes in every continuous perturbation direction `dα`. -/
theorem hasDerivAt_mfgLagrangian_alpha_eq_zero_of_optimality {T β μ ε γ δ : ℝ}
    {σ c₁ c₂ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m α dα v : SIRCCompartment → ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hc₂ : ∀ i : SIRCCompartment, 0 ≤ c₂ i)
    (hm_nonneg : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, 0 ≤ m i t x)
    (hm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (m i)))
    (hα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (α i)))
    (hdα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (dα i)))
    (hv_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (v i)))
    (hopt : SatisfiesControlOptimality α v T) :
    HasDerivAt
      (fun η : ℝ ↦
        mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ m (fun i t x ↦ α i t x + η * dα i t x) v)
      0 0 := by
  have hd := hasDerivAt_mfgLagrangian_alpha (β := β) (μ := μ) (ε := ε) (γ := γ) (δ := δ)
    (σ := σ) (c₁ := c₁) (m₀ := m₀) hT hc₂ hm_nonneg hm_cont hα_cont hdα_cont hv_reg
  have hzero : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      ∑ i : SIRCCompartment,
        (strategyCostDeriv (α i t x) + deriv (fun y ↦ v i t y) x) * m i t x * dα i t x) = 0 :=
    (intervalIntegral.integral_congr fun t ht ↦ (intervalIntegral.integral_congr fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Set.uIcc_of_le hT] at ht; rw [Set.uIcc_of_le zero_le_one] at hx
        simp [(hopt i t ht x hx).2]).trans intervalIntegral.integral_zero).trans
      intervalIntegral.integral_zero
  rwa [hzero] at hd

/-! ### 4. Optimal Control with External Influence and Novosibirsk Benchmark -/

/-- Representative-agent social cost functional `J(m, αHat)` under external corrective control,
evaluating running strategy costs solely on the agent's personal strategy `αHat` while omitting
external enforcement costs. -/
noncomputable def externalMfgCostFunctional (T : ℝ) (c₁ c₂ : SIRCCompartment → ℝ)
    (m αHat : SIRCCompartment → ℝ → ℝ → ℝ) : ℝ :=
  mfgCostFunctional T c₁ c₂ m αHat

theorem externalMfgCostFunctional_def (T : ℝ) (c₁ c₂ : SIRCCompartment → ℝ)
    (m αHat : SIRCCompartment → ℝ → ℝ → ℝ) :
    externalMfgCostFunctional T c₁ c₂ m αHat = mfgCostFunctional T c₁ c₂ m αHat := by rfl

@[simp, grind =]
theorem externalMfgCostFunctional_apply (T : ℝ) (c₁ c₂ : SIRCCompartment → ℝ)
    (m αHat : SIRCCompartment → ℝ → ℝ → ℝ) :
    externalMfgCostFunctional T c₁ c₂ m αHat = mfgCostFunctional T c₁ c₂ m αHat := by rfl

/-- Mean Field Game Lagrangian under external corrective control `ρ`, pairing the personal-strategy
cost `externalMfgCostFunctional T c₁ c₂ m αHat` with the weak PDE residuals evaluated at the total
effective control `totalControlWithExternal ρ αHat`. -/
noncomputable def externalMfgLagrangian (T β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (m αHat v : SIRCCompartment → ℝ → ℝ → ℝ) : ℝ :=
  mfgCostFunctional T c₁ c₂ m αHat -
    ∑ i : SIRCCompartment,
      weakResidual T β μ ε γ δ σ m₀ m (totalControlWithExternal ρ αHat) v i

theorem externalMfgLagrangian_def (T β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (m αHat v : SIRCCompartment → ℝ → ℝ → ℝ) :
    externalMfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ ρ m αHat v =
      mfgCostFunctional T c₁ c₂ m αHat -
        ∑ i : SIRCCompartment,
          weakResidual T β μ ε γ δ σ m₀ m (totalControlWithExternal ρ αHat) v i := by rfl

@[simp, grind =]
theorem externalMfgLagrangian_zero_external (T β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m αHat v : SIRCCompartment → ℝ → ℝ → ℝ) :
    externalMfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ 0 m αHat v =
      mfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ m αHat v := by
  have htot : totalControlWithExternal 0 αHat = αHat := by
    ext i t x
    simp
  rw [externalMfgLagrangian_def, mfgLagrangian_def, htot]

/-- Preservation of homogeneous Dirichlet boundary conditions by the piecewise corrective control
`correctiveControl c₃`: if `SatisfiesZeroBoundaryControl αHat T`, then the total control
`totalControlWithExternal (correctiveControl c₃) αHat` also satisfies
`SatisfiesZeroBoundaryControl`. -/
theorem SatisfiesZeroBoundaryControl.totalControlWithExternal_correctiveControl
    {αHat : SIRCCompartment → ℝ → ℝ → ℝ} {T : ℝ}
    (hbc : SatisfiesZeroBoundaryControl αHat T) (c₃ : SIRCCompartment → ℝ) :
    SatisfiesZeroBoundaryControl
      (totalControlWithExternal (correctiveControl c₃) αHat) T := by
  rw [satisfiesZeroBoundaryControl_iff]
  intro i t ht
  exact totalControlWithExternal_correctiveControl_boundary c₃
    (fun s hs j ↦ satisfiesZeroBoundaryControl_iff.mp hbc j s hs) t ht i

/-- Pointwise first-order control optimality condition under external corrective influence `ρ`:
`∂F_i / ∂αHat_i + (1 + ∂ρ_i / ∂αHat_i) ∂_x v_i = 0` on `[0, T] × [0, 1]`, with differentiability
of `a ↦ ρ_i(a, t, x)` at `αHat_i(t, x)` and of `y ↦ v_i(t, y)` at `x`. -/
def SatisfiesExternalControlOptimality (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (αHat v : SIRCCompartment → ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
    DifferentiableAt ℝ (fun a ↦ ρ i a t x) (αHat i t x) ∧
    DifferentiableAt ℝ (fun y ↦ v i t y) x ∧
    strategyCostDeriv (αHat i t x) +
      (1 + deriv (fun a ↦ ρ i a t x) (αHat i t x)) * deriv (fun y ↦ v i t y) x = 0

theorem satisfiesExternalControlOptimality_def (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (αHat v : SIRCCompartment → ℝ → ℝ → ℝ) (T : ℝ) :
    SatisfiesExternalControlOptimality ρ αHat v T =
      (∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
        DifferentiableAt ℝ (fun a ↦ ρ i a t x) (αHat i t x) ∧
        DifferentiableAt ℝ (fun y ↦ v i t y) x ∧
        strategyCostDeriv (αHat i t x) +
          (1 + deriv (fun a ↦ ρ i a t x) (αHat i t x)) * deriv (fun y ↦ v i t y) x = 0) := by rfl

@[simp, grind =]
theorem satisfiesExternalControlOptimality_iff {ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ}
    {αHat v : SIRCCompartment → ℝ → ℝ → ℝ} {T : ℝ} :
    SatisfiesExternalControlOptimality ρ αHat v T ↔
      ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1,
        DifferentiableAt ℝ (fun a ↦ ρ i a t x) (αHat i t x) ∧
        DifferentiableAt ℝ (fun y ↦ v i t y) x ∧
        strategyCostDeriv (αHat i t x) +
          (1 + deriv (fun a ↦ ρ i a t x) (αHat i t x)) *
            deriv (fun y ↦ v i t y) x = 0 := Iff.rfl

/-- Vanishing external influence reduces external optimality to `SatisfiesControlOptimality`. -/
theorem satisfiesExternalControlOptimality_zero {αHat v : SIRCCompartment → ℝ → ℝ → ℝ}
    {T : ℝ} :
    SatisfiesExternalControlOptimality 0 αHat v T ↔ SatisfiesControlOptimality αHat v T := by
  simp [satisfiesExternalControlOptimality_iff, satisfiesControlOptimality_iff]

/-- Exact Gâteaux directional derivative of `externalMfgLagrangian` with respect to the personal
strategy `αHat` along a continuous perturbation `dαHat` at `η = 0`, yielding the external-control
optimality operator `∂F_i / ∂αHat_i + (1 + ∂ρ_i / ∂αHat_i) ∂_x v_i`. -/
theorem hasDerivAt_externalMfgLagrangian_alphaHat {T β μ ε γ δ : ℝ}
    {σ c₁ c₂ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ}
    {m αHat dαHat v : SIRCCompartment → ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hc₂ : ∀ i : SIRCCompartment, 0 ≤ c₂ i)
    (hm_nonneg : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, 0 ≤ m i t x)
    (hm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (m i)))
    (hα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (αHat i)))
    (hdα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (dαHat i)))
    (hρ_reg : ∀ i : SIRCCompartment,
      ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ ρ i q.1 q.2.1 q.2.2))
    (hv_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (v i))) :
    HasDerivAt
      (fun η : ℝ ↦
        externalMfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ ρ m
          (fun i t x ↦ αHat i t x + η * dαHat i t x) v)
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ∑ i : SIRCCompartment,
          (strategyCostDeriv (αHat i t x) +
            (1 + deriv (fun a ↦ ρ i a t x) (αHat i t x)) * deriv (fun y ↦ v i t y) x) *
            m i t x * dαHat i t x) 0 := by
  have hρ_deriv_cont : ∀ i : SIRCCompartment,
      Continuous (fun q : ℝ × ℝ × ℝ ↦ deriv (fun a ↦ ρ i a q.2.1 q.2.2) q.1) := by
    intro i
    have hF : ContDiff ℝ 1
        (Function.uncurry fun (q : ℝ × ℝ × ℝ) (a : ℝ) ↦ ρ i a q.2.1 q.2.2) :=
      (hρ_reg i).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (ContDiff.fderiv_apply (n := 0) hF contDiff_fst contDiff_const
      (by norm_num)).continuous
  have hd_cost := hasDerivAt_cost_control_variation (c₁ := c₁) hT hc₂ hm_nonneg hm_cont hα_cont
    hdα_cont
  have hd_weak : ∀ i : SIRCCompartment, HasDerivAt
      (fun η : ℝ ↦
        weakResidual T β μ ε γ δ σ m₀ m
          (totalControlWithExternal ρ (fun j t x ↦ αHat j t x + η * dαHat j t x)) v i)
      (-(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
        ((1 + deriv (fun a ↦ ρ i a t x) (αHat i t x)) * deriv (fun y ↦ v i t y) x) *
          m i t x * dαHat i t x)) 0 := by
    intro i
    have hv_c1 : ContDiff ℝ 1 (Function.uncurry (v i)) := (hv_reg i).of_le one_le_two
    have hv_t : Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ v i s x) t) :=
      continuous_deriv_left_of_contDiff_one hv_c1
    have hv_x : Continuous (Function.uncurry fun t x ↦ deriv (fun y ↦ v i t y) x) :=
      continuous_deriv_right_of_contDiff_one hv_c1
    have hv_xx : Continuous (Function.uncurry fun t x ↦ deriv (deriv (fun y ↦ v i t y)) x) :=
      continuous_deriv2_right_of_contDiff_two (hv_reg i)
    have hα_pert : Continuous (fun q : ℝ × ℝ × ℝ ↦
        αHat i q.2.1 q.2.2 + q.1 * dαHat i q.2.1 q.2.2) :=
      ((hα_cont i).comp continuous_snd).add
        (continuous_fst.mul ((hdα_cont i).comp continuous_snd))
    have hd1 : HasDerivAt
        (fun η : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          (deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
            totalControlWithExternal ρ (fun j τ y ↦ αHat j τ y + η * dαHat j τ y) i t x *
              deriv (fun y ↦ v i t y) x) * m i t x)
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
          ((1 + deriv (fun a ↦ ρ i a t x) (αHat i t x)) * deriv (fun y ↦ v i t y) x) *
            m i t x * dαHat i t x) 0 := by
      have hsub := hasDerivAt_double_intervalIntegral
        (Φ := fun η t x ↦
          (deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
            totalControlWithExternal ρ (fun j τ y ↦ αHat j τ y + η * dαHat j τ y) i t x *
              deriv (fun y ↦ v i t y) x) * m i t x)
        (Φ' := fun η t x ↦
          ((1 + deriv (fun a ↦ ρ i a t x) (αHat i t x + η * dαHat i t x)) *
            deriv (fun y ↦ v i t y) x) * m i t x * dαHat i t x)
        (T := T) (r := 1) zero_lt_one ?_ ?_ ?_
      · simpa only [zero_mul, add_zero] using hsub
      · have htot_q : Continuous (fun q : ℝ × ℝ × ℝ ↦
            totalControlWithExternal ρ
              (fun j τ y ↦ αHat j τ y + q.1 * dαHat j τ y) i q.2.1 q.2.2) := by
          simp only [totalControlWithExternal_apply]
          exact hα_pert.add ((hρ_reg i).continuous.comp (hα_pert.prodMk continuous_snd))
        exact ((((hv_t.comp continuous_snd).add
          (continuous_const.mul (hv_xx.comp continuous_snd))).add
          (htot_q.mul (hv_x.comp continuous_snd))).mul
          ((hm_cont i).comp continuous_snd)).continuousOn
      · have hρd_q : Continuous (fun q : ℝ × ℝ × ℝ ↦
            deriv (fun a ↦ ρ i a q.2.1 q.2.2)
              (αHat i q.2.1 q.2.2 + q.1 * dαHat i q.2.1 q.2.2)) :=
          (hρ_deriv_cont i).comp (hα_pert.prodMk continuous_snd)
        exact (((((continuous_const.add hρd_q).mul (hv_x.comp continuous_snd)).mul
          ((hm_cont i).comp continuous_snd))).mul
          ((hdα_cont i).comp continuous_snd)).continuousOn
      · intro η _ t _ x _
        simp only [totalControlWithExternal_apply]
        have haff : HasDerivAt (fun s : ℝ ↦ αHat i t x + s * dαHat i t x) (dαHat i t x) η := by
          simpa only [one_mul] using
            ((hasDerivAt_id' η).mul_const (dαHat i t x)).const_add (αHat i t x)
        have hρ_slice : ContDiff ℝ 1 (fun a ↦ ρ i a t x) :=
          (hρ_reg i).comp
            (contDiff_id.prodMk (contDiff_const : ContDiff ℝ 1 fun _ : ℝ ↦ (t, x)))
        have hρ_d := (hasDerivAt_of_contDiff_one hρ_slice
          (αHat i t x + η * dαHat i t x)).comp η haff
        have htot_d := haff.add hρ_d
        have hlin := ((htot_d.mul_const (deriv (fun y ↦ v i t y) x)).const_add
          (deriv (fun s ↦ v i s x) t +
            (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x)).mul_const (m i t x)
        refine (hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
        · simp only [Pi.add_apply, Function.comp_apply]
        · ring
    have hfn_eq : (fun η : ℝ ↦
        weakResidual T β μ ε γ δ σ m₀ m
          (totalControlWithExternal ρ (fun j t x ↦ αHat j t x + η * dαHat j t x)) v i) =
        (fun η : ℝ ↦
          (-(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
            (deriv (fun s ↦ v i s x) t + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ v i t y)) x +
              totalControlWithExternal ρ (fun j τ y ↦ αHat j τ y + η * dαHat j τ y) i t x *
                deriv (fun y ↦ v i t y) x) * m i t x) +
            ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
              (-sircReaction β μ ε γ δ (fun j ↦ m j t x) i) * v i t x) +
          ∫ x in (0 : ℝ)..1, (v i T x * m i T x - v i 0 x * m₀ i x)) := by
      ext η
      rw [weakResidual_def]
    rw [hfn_eq]
    exact (hd1.neg.add_const _).add_const _
  have hd_total := hd_cost.sub (hasDerivAt_sum_sirc hd_weak)
  have hc₂_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry fun t x ↦
      (1 + deriv (fun a ↦ ρ i a t x) (αHat i t x)) * deriv (fun y ↦ v i t y) x) := by
    intro i
    have h1 : Continuous (Function.uncurry fun t x ↦ deriv (fun a ↦ ρ i a t x) (αHat i t x)) :=
      (hρ_deriv_cont i).comp ((hα_cont i).prodMk continuous_id)
    exact (continuous_const.add h1).mul
      (continuous_deriv_right_of_contDiff_one ((hv_reg i).of_le one_le_two))
  have hmerge := combine_control_variation_integral (T := T) (m := m) (dα := dαHat)
    (coeff₁ := fun i t x ↦ strategyCostDeriv (αHat i t x))
    (coeff₂ := fun i t x ↦
      (1 + deriv (fun a ↦ ρ i a t x) (αHat i t x)) * deriv (fun y ↦ v i t y) x)
    (fun i ↦ continuous_strategyCostDeriv.comp (hα_cont i))
    hc₂_cont hm_cont hdα_cont
  rwa [hmerge] at hd_total

/-- Under `SatisfiesExternalControlOptimality ρ αHat v T`, the Gâteaux directional derivative of
`externalMfgLagrangian` with respect to `αHat` vanishes in every continuous perturbation direction
`dαHat`. -/
theorem hasDerivAt_externalMfgLagrangian_alphaHat_eq_zero_of_optimality {T β μ ε γ δ : ℝ}
    {σ c₁ c₂ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ}
    {m αHat dαHat v : SIRCCompartment → ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hc₂ : ∀ i : SIRCCompartment, 0 ≤ c₂ i)
    (hm_nonneg : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, 0 ≤ m i t x)
    (hm_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (m i)))
    (hα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (αHat i)))
    (hdα_cont : ∀ i : SIRCCompartment, Continuous (Function.uncurry (dαHat i)))
    (hρ_reg : ∀ i : SIRCCompartment,
      ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ ρ i q.1 q.2.1 q.2.2))
    (hv_reg : ∀ i : SIRCCompartment, ContDiff ℝ 2 (Function.uncurry (v i)))
    (hopt : SatisfiesExternalControlOptimality ρ αHat v T) :
    HasDerivAt
      (fun η : ℝ ↦
        externalMfgLagrangian T β μ ε γ δ σ c₁ c₂ m₀ ρ m
          (fun i t x ↦ αHat i t x + η * dαHat i t x) v)
      0 0 := by
  have hd := hasDerivAt_externalMfgLagrangian_alphaHat (β := β) (μ := μ) (ε := ε) (γ := γ)
    (δ := δ) (σ := σ) (c₁ := c₁) (m₀ := m₀) hT hc₂ hm_nonneg hm_cont hα_cont hdα_cont hρ_reg hv_reg
  have hzero : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1,
      ∑ i : SIRCCompartment,
        (strategyCostDeriv (αHat i t x) +
          (1 + deriv (fun a ↦ ρ i a t x) (αHat i t x)) * deriv (fun y ↦ v i t y) x) *
          m i t x * dαHat i t x) = 0 :=
    (intervalIntegral.integral_congr fun t ht ↦ (intervalIntegral.integral_congr fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Set.uIcc_of_le hT] at ht; rw [Set.uIcc_of_le zero_le_one] at hx
        simp [(hopt i t ht x hx).2.2]).trans intervalIntegral.integral_zero).trans
      intervalIntegral.integral_zero
  rwa [hzero] at hd

/-- In the quarantine-compliant regime `αHat i t x < 0`, the external optimality expression for
`correctiveControl c₃` reduces to the unmodified personal optimality operator
`strategyCostDeriv (αHat i t x) + deriv (fun y ↦ v i t y) x`. -/
theorem externalOptimality_correctiveControl_of_neg (c₃ : SIRCCompartment → ℝ)
    {αHat v : SIRCCompartment → ℝ → ℝ → ℝ} {i : SIRCCompartment} {t x : ℝ}
    (hneg : αHat i t x < 0) :
    strategyCostDeriv (αHat i t x) +
      (1 + deriv (fun a ↦ correctiveControl c₃ i a t x) (αHat i t x)) *
        deriv (fun y ↦ v i t y) x =
      strategyCostDeriv (αHat i t x) + deriv (fun y ↦ v i t y) x := by
  rw [(hasDerivAt_correctiveControl_of_neg c₃ i t x hneg).deriv]
  ring

/-- In the quarantine-violating regime `0 < αHat i t x`, the external optimality expression for
`correctiveControl c₃` scales the value-gradient term by `1 - c₃ i`. -/
theorem externalOptimality_correctiveControl_of_pos (c₃ : SIRCCompartment → ℝ)
    {αHat v : SIRCCompartment → ℝ → ℝ → ℝ} {i : SIRCCompartment} {t x : ℝ}
    (hpos : 0 < αHat i t x) :
    strategyCostDeriv (αHat i t x) +
      (1 + deriv (fun a ↦ correctiveControl c₃ i a t x) (αHat i t x)) *
        deriv (fun y ↦ v i t y) x =
      strategyCostDeriv (αHat i t x) + (1 - c₃ i) * deriv (fun y ↦ v i t y) x := by
  rw [(hasDerivAt_correctiveControl_of_pos c₃ i t x hpos).deriv]
  ring

end Papers.arxiv_2112_12313
