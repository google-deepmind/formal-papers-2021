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

public import Papers.arxiv_2112_12313.OptimalityMFG
public import Papers.arxiv_2112_12313.ShaydurovMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Discrete Adjoint HJB Scheme, Maximum-Norm Stability, and Control Optimality

Lean 4 formalization (under standard Lean axioms) of the discrete optimal control problem from
Section 4.2 (Eqs. (47)–(60) and Proposition 3,
Eqs. (58)–(59)) of Petrakova and Krivorotko, *Mean field game for
modeling of COVID-19 spread* (`ArticleMFG_COVID.tex`): the discrete
Mean Field Game cost functional, weak FPK residual, saddle-point Lagrangian and equivalence,
backward adjoint HJB scheme, errata disproofs, sharp repaired discrete maximum-norm bounds, and
feedback control optimality.

## Main declarations

- **Discrete running cost and objective functional (Eqs. (47)–(48))**:
  `discRunningCost`, `discMfgCostFunctional`, `discMfgCostFunctional_nonneg`.
- **Discrete weak FPK residual and summation by parts (Eq. (51))**:
  `discWeakResidual`, `discWeakResidual_smul_test`, `discWeakResidual_eq_zero_of_step`,
  `discWeakResidual_eq_adjoint_sum`.
- **Discrete Lagrangian, saddle-point equivalence, and adjoint HJB system (Eqs. (52)–(57))**:
  `discMfgLagrangian`, `discMfgLagrangian_eq_cost_of_step`,
  `sSup_discMfgLagrangian_eq_cost_of_step`, `discMfgLagrangian_unbounded_of_step_ne`,
  `discHJBSource`, `IsDiscHJBSolution`, `IsDiscHJBScaledSolution`, `solveDiscHJBFromTerm`,
  `solveDiscHJB`, `solveDiscHJBScaled`, `existsUnique_isDiscHJBSolution`,
  `existsUnique_isDiscHJBScaledSolution`, `hasDerivAt_discMfgLagrangian_v`,
  `hasDerivAt_discMfgLagrangian_m_interior`, `hasDerivAt_discMfgLagrangian_m_last_of_ne_I`,
  `hasDerivAt_discMfgLagrangian_m_last_I`.
- **Errata disproofs and sharp repaired discrete $L^\infty$ bounds (Proposition 3,
  Eqs. (58)–(59))**:
  `exists_discHJB_violates_linfty_bound_without_zero_boundary_S`,
  `exists_discHJB_violates_linfty_bound_I_of_tau_gt_one`, `gridLinftyNorm_le_of_backward_step`,
  `IsDiscHJBSolution.sup_gridLinftyNorm_le_of_ne_I`,
  `IsDiscHJBSolution.sup_gridLinftyNorm_I_le_tau`,
  `IsDiscHJBSolution.sup_gridLinftyNorm_I_le_of_timeStep_le_one`,
  `IsDiscHJBScaledSolution.sup_gridLinftyNorm_I_le`.
- **Discrete control optimality and unique feedback inversion (Eq. (60))**:
  `SatisfiesDiscControlOptimality`, `discOptimalControl`,
  `satisfiesDiscControlOptimality_discOptimalControl`,
  `eq_discOptimalControl_of_satisfiesDiscControlOptimality`,
  `existsUnique_discControlOptimality_and_zeroBoundary`.

## Source correspondence

- `ArticleMFG_COVID.tex`, Section 4.2 (Eqs. (47)–(60), Proposition 3, Eqs. (58)–(59)).

## Formalization Notes

- **Equation (57) missing $\tau$-factor**: Differentiating Eq. (52) in $m_M^I$
  gives $\tau \mathbb{A} v_M^I = m_M^I$ (`IsDiscHJBScaledSolution`), whereas Eq. (57) writes
  $\mathbb{A} v_M^I = m_M^I$ (`IsDiscHJBSolution`); see `hasDerivAt_discMfgLagrangian_m_last_I`.
- **Proposition 3 missing zero-boundary-drift hypothesis and $\tau$-factor on $I$**:
  1. Nonzero boundary drift breaks the $S$-compartment bound under both CFL conditions
     (`exists_discHJB_violates_linfty_bound_without_zero_boundary_S`).
  2. Unscaled Eq. (57) forces $\|v_M^I\|_{\infty, h} = \tau \|m_M^I\|_{\infty, h}$ for
     $\tau > 1$ (`exists_discHJB_violates_linfty_bound_I_of_tau_gt_one`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2112_12313

/-! ### 1. Discrete Running Cost and Objective Functional -/

section CostFunctional

variable (T : ℝ) {M N : ℕ} (c₁ c₂ : SIRCCompartment → ℝ)
  (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
  (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)

/-- Trapezoidal cell-averaged running strategy cost on spatial cell `j` at time layer `k`. -/
noncomputable def discRunningCost (i : SIRCCompartment) (k : Fin M) (j : Fin N) : ℝ :=
  strategyCostField i (α i k.castSucc j.castSucc) (timeNode T M k.1) (spaceInterface N j.1) / 2 +
    strategyCostField i (α i k.castSucc j.succ) (timeNode T M k.1) (spaceInterface N (j.1 + 1)) / 2

theorem discRunningCost_def (i : SIRCCompartment) (k : Fin M) (j : Fin N) :
    discRunningCost T α i k j =
      strategyCostField i (α i k.castSucc j.castSucc) (timeNode T M k.1)
          (spaceInterface N j.1) / 2 +
        strategyCostField i (α i k.castSucc j.succ) (timeNode T M k.1)
          (spaceInterface N (j.1 + 1)) / 2 := by rfl

@[simp, grind =]
theorem discRunningCost_eq (i : SIRCCompartment) (k : Fin M) (j : Fin N) :
    discRunningCost T α i k j =
      strategyCost (α i k.castSucc j.castSucc) / 2 + strategyCost (α i k.castSucc j.succ) / 2 := by
  rw [discRunningCost_def, strategyCostField_apply, strategyCostField_apply]

/-- Nonnegativity of the cell-averaged discrete running strategy cost `discRunningCost`. -/
theorem discRunningCost_nonneg (i : SIRCCompartment) (k : Fin M) (j : Fin N) :
    0 ≤ discRunningCost T α i k j := by
  rw [discRunningCost_eq]
  exact add_nonneg (div_nonneg (strategyCost_nonneg _) zero_le_two)
    (div_nonneg (strategyCost_nonneg _) zero_le_two)

/-- Discrete Mean Field Game social cost functional `J^h(m, α)` on the uniform space-time grid. -/
noncomputable def discMfgCostFunctional : ℝ :=
  (∑ i : SIRCCompartment, ∑ k : Fin M, ∑ j : Fin N,
    (discRunningCost T α i k j * m i k.castSucc j +
      statePayment c₁ c₂ i (timeNode T M k.1) (cellCenter N (j : ℤ))
        (m i k.castSucc j)) * timeStep T M * spaceStep N) +
    ∑ j : Fin N, spaceStep N * ((m .I (Fin.last M) j) ^ 2 / 2)

theorem discMfgCostFunctional_def :
    discMfgCostFunctional T c₁ c₂ m α =
      (∑ i : SIRCCompartment, ∑ k : Fin M, ∑ j : Fin N,
        (discRunningCost T α i k j * m i k.castSucc j +
          statePayment c₁ c₂ i (timeNode T M k.1) (cellCenter N (j : ℤ))
            (m i k.castSucc j)) * timeStep T M * spaceStep N) +
        ∑ j : Fin N, spaceStep N * ((m .I (Fin.last M) j) ^ 2 / 2) := by rfl

end CostFunctional

@[simp]
theorem discRunningCost_zero (T : ℝ) (M N : ℕ) :
    discRunningCost T (0 : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) = 0 := by
  ext i k j; simp

private lemma cellCenter_mem_Icc_zero_one {N : ℕ} (j : Fin N) :
    cellCenter N (j : ℤ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  have hj_lt : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
  rw [cellCenter_def, spaceStep_def]
  refine ⟨mul_nonneg (by positivity) (by positivity), ?_⟩
  rw [mul_one_div, div_le_one hNpos]; push_cast; linarith

private lemma statePayment_nonneg_of_mem_Icc {c₁ c₂ : SIRCCompartment → ℝ}
    (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ i, 0 ≤ c₂ i) (i : SIRCCompartment) (t : ℝ)
    {x m : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hm : 0 ≤ m) :
    0 ≤ statePayment c₁ c₂ i t x m := by
  have hx0 : 0 ≤ x := hx.1; have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hc1i : 0 ≤ c₁ i := hc₁ i; have hc2i : 0 ≤ c₂ i := hc₂ i
  cases i <;> simp only [statePayment_S, statePayment_I, statePayment_R, statePayment_C] <;>
    positivity

/-- Nonnegativity of `discMfgCostFunctional` for `0 ≤ T`, `c₁, c₂ ≥ 0`, and `m ≥ 0`. -/
theorem discMfgCostFunctional_nonneg {T : ℝ} {M N : ℕ} {c₁ c₂ : SIRCCompartment → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hT : 0 ≤ T) (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ i, 0 ≤ c₂ i) (hm : ∀ i k j, 0 ≤ m i k j) :
    0 ≤ discMfgCostFunctional T c₁ c₂ m α := by
  rw [discMfgCostFunctional_def]
  have hτ : 0 ≤ timeStep T M := by rw [timeStep_def]; positivity
  have hh : 0 ≤ spaceStep N := by rw [spaceStep_def]; positivity
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg hh (div_nonneg (sq_nonneg _) zero_le_two))
  have hrun := mul_nonneg (discRunningCost_nonneg T α i k j) (hm i k.castSucc j)
  have hpay := statePayment_nonneg_of_mem_Icc hc₁ hc₂ i (timeNode T M k.1)
    (cellCenter_mem_Icc_zero_one j) (hm i k.castSucc j)
  exact mul_nonneg (mul_nonneg (add_nonneg hrun hpay) hτ) hh

/-! ### 2. Discrete Weak Residual and Summation by Parts in Time -/

private lemma sum_succ_eq_last_sub_zero_add_sum_castSucc {M : ℕ} (g : Fin (M + 1) → ℝ) :
    (∑ k : Fin M, g k.succ) = -g 0 + g (Fin.last M) + ∑ k : Fin M, g k.castSucc := by
  linarith [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]

section WeakResidual

variable (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N] (σ : SIRCCompartment → ℝ)
  (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
  (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
  (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)

/-- Discrete weak Fokker–Planck–Kolmogorov residual `L^{i,h}` for compartment `i`. -/
noncomputable def discWeakResidual (i : SIRCCompartment) : ℝ :=
  timeStep T M * ∑ k : Fin M,
    (gridInner (spaceStep N) (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ)
        (v i k.succ) -
      gridInner (spaceStep N)
        (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc) (v i k.succ) -
      gridInner (spaceStep N) (v i k.succ)
        (fun j ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i))

theorem discWeakResidual_def (i : SIRCCompartment) :
    discWeakResidual T β μ ε γ δ σ m α v i =
      timeStep T M * ∑ k : Fin M,
        (gridInner (spaceStep N) (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ)
            (v i k.succ) -
          gridInner (spaceStep N)
            (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc) (v i k.succ) -
          gridInner (spaceStep N) (v i k.succ)
            (fun j ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i)) := by rfl

@[simp, grind =]
theorem discWeakResidual_zero_test (i : SIRCCompartment) :
    discWeakResidual T β μ ε γ δ σ m α 0 i = 0 := by simp [discWeakResidual_def]

/-- Linearity of `discWeakResidual` under scalar multiplication of the test multiplier `v`. -/
theorem discWeakResidual_smul_test (c : ℝ) (i : SIRCCompartment) :
    discWeakResidual T β μ ε γ δ σ m α (c • v) i = c * discWeakResidual T β μ ε γ δ σ m α v i := by
  rw [discWeakResidual_def, discWeakResidual_def]
  have hterm : ∀ k : Fin M,
      gridInner (spaceStep N) (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ)
          ((c • v) i k.succ) -
        gridInner (spaceStep N)
          (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc)
          ((c • v) i k.succ) -
        gridInner (spaceStep N) ((c • v) i k.succ)
          (fun j ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i) =
      c * (gridInner (spaceStep N) (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ)
            (v i k.succ) -
          gridInner (spaceStep N)
            (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc) (v i k.succ) -
          gridInner (spaceStep N) (v i k.succ)
            (fun j ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i)) := fun k ↦ by
    simp only [gridInner_eq_mul_dotProduct, Pi.smul_apply, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Discrete summation by parts in time and spatial transpose-adjoint identity for
`discWeakResidual`, isolating the initial `k = 0` and terminal `k = M` boundary inner products. -/
theorem discWeakResidual_eq_adjoint_sum (i : SIRCCompartment) :
    discWeakResidual T β μ ε γ δ σ m α v i =
      -gridInner (spaceStep N) (m i 0)
          (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i 0) * timeStep T M +
        gridInner (spaceStep N) (m i (Fin.last M))
          (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i (Fin.last M)) * timeStep T M +
        timeStep T M * ∑ k : Fin M,
          (gridInner (spaceStep N) (m i k.castSucc)
              (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i k.castSucc) -
            gridInner (spaceStep N) (m i k.castSucc)
              ((shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v i k.succ) -
            gridInner (spaceStep N) (v i k.succ)
              (fun j ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i)) := by
  let τ := timeStep T M; let h := spaceStep N; let A := shaydurovA (N := N) τ h (σ i)
  have hA_adj : ∀ r : Fin (M + 1), gridInner h (A *ᵥ m i r) (v i r) =
      gridInner h (m i r) (A *ᵥ v i r) := fun r ↦ by
    rw [gridInner_mulVec_left, isSymm_shaydurovA τ h (σ i)]
  have hB_adj : ∀ k : Fin M,
      gridInner h (shaydurovB τ h (α i k.succ) *ᵥ m i k.castSucc) (v i k.succ) =
        gridInner h (m i k.castSucc) ((shaydurovB τ h (α i k.succ))ᵀ *ᵥ v i k.succ) :=
    fun k ↦ gridInner_mulVec_left h _ _ _
  rw [discWeakResidual_def]
  change τ * ∑ k : Fin M, (gridInner h (A *ᵥ m i k.succ) (v i k.succ) -
      gridInner h (shaydurovB τ h (α i k.succ) *ᵥ m i k.castSucc) (v i k.succ) -
      gridInner h (v i k.succ)
        (fun j ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i)) = _
  simp_rw [hA_adj, hB_adj, sub_eq_add_neg, Finset.sum_add_distrib,
    sum_succ_eq_last_sub_zero_add_sum_castSucc (fun r ↦ gridInner h (m i r) (A *ᵥ v i r))]
  ring

end WeakResidual

/-- If `(m, α)` satisfies the forward Shaydurov Fokker–Planck–Kolmogorov step at every time level
`k` for compartment `i`, then `discWeakResidual` vanishes for every discrete multiplier `v`. -/
theorem discWeakResidual_eq_zero_of_step {T β μ ε γ δ : ℝ} {M N : ℕ} [NeZero N]
    {σ : SIRCCompartment → ℝ} {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    {v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ} {i : SIRCCompartment}
    (hstep : ∀ k : Fin M,
      shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ =
        shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc +
          fun j ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i) :
    discWeakResidual T β μ ε γ δ σ m α v i = 0 := by
  rw [discWeakResidual_def]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
  rw [hstep k]
  simp only [gridInner_eq_mul_dotProduct, add_dotProduct, dotProduct_comm (v i k.succ)]
  ring

/-! ### 3. Discrete Lagrangian, Adjoint HJB System, and First Variations -/

section Source

variable (T β μ ε γ δ : ℝ) {M N : ℕ} (c₁ c₂ : SIRCCompartment → ℝ)
  (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
  (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
  (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)

/-- Discrete adjoint HJB source term `z_{k, j + 1/2}^{i, h}` evaluated at `(m_k, v_{k+1})`. -/
noncomputable def discHJBSource (i : SIRCCompartment) (k : Fin M) (j : Fin N) : ℝ :=
  statePaymentDerivM c₁ c₂ i (timeNode T M k.1) (cellCenter N (j : ℤ)) (m i k.castSucc j) +
    discRunningCost T α i k j +
    hjbReactionCoupling β μ ε γ δ (fun l ↦ m l k.castSucc j) (fun l ↦ v l k.succ j) i

theorem discHJBSource_def (i : SIRCCompartment) (k : Fin M) (j : Fin N) :
    discHJBSource T β μ ε γ δ c₁ c₂ m α v i k j =
      statePaymentDerivM c₁ c₂ i (timeNode T M k.1) (cellCenter N (j : ℤ)) (m i k.castSucc j) +
        discRunningCost T α i k j +
        hjbReactionCoupling β μ ε γ δ (fun l ↦ m l k.castSucc j) (fun l ↦ v l k.succ j) i := by rfl

/-- Explicit susceptible-compartment (`S`) expansion of `discHJBSource`. -/
theorem discHJBSource_S (k : Fin M) (j : Fin N) :
    discHJBSource T β μ ε γ δ c₁ c₂ m α v .S k j =
      c₁ .S * (1 - cellCenter N (j : ℤ)) / (1 + c₂ .S * m .S k.castSucc j) ^ 2 +
        discRunningCost T α .S k j + β * m .I k.castSucc j * (v .I k.succ j - v .S k.succ j) := by
  rw [discHJBSource_def, statePaymentDerivM_S, hjbReactionCoupling_S]

/-- Explicit infected-compartment (`I`) expansion of `discHJBSource`. -/
theorem discHJBSource_I (k : Fin M) (j : Fin N) :
    discHJBSource T β μ ε γ δ c₁ c₂ m α v .I k j =
      c₁ .I * cellCenter N (j : ℤ) + discRunningCost T α .I k j +
        (β * m .S k.castSucc j * (v .I k.succ j - v .S k.succ j) +
          β * m .C k.castSucc j * (v .R k.succ j - v .C k.succ j) +
          (ε * β * m .C k.castSucc j - γ) * (v .I k.succ j - v .R k.succ j)) := by
  rw [discHJBSource_def, statePaymentDerivM_I, hjbReactionCoupling_I]

/-- Explicit recovered-compartment (`R`) expansion of `discHJBSource`. -/
theorem discHJBSource_R (k : Fin M) (j : Fin N) :
    discHJBSource T β μ ε γ δ c₁ c₂ m α v .R k j =
      c₁ .R * (1 - cellCenter N (j : ℤ)) / (1 + c₂ .R * m .R k.castSucc j) ^ 2 +
        discRunningCost T α .R k j + δ * (v .C k.succ j - v .R k.succ j) := by
  rw [discHJBSource_def, statePaymentDerivM_R, hjbReactionCoupling_R]

/-- Explicit cross-immune-compartment (`C`) expansion of `discHJBSource`. -/
theorem discHJBSource_C (k : Fin M) (j : Fin N) :
    discHJBSource T β μ ε γ δ c₁ c₂ m α v .C k j =
      c₁ .C * (1 - cellCenter N (j : ℤ)) / (1 + c₂ .C * m .C k.castSucc j) ^ 2 +
        discRunningCost T α .C k j +
        (μ * (v .S k.succ j - v .C k.succ j) +
          ε * β * m .I k.castSucc j * (v .I k.succ j - v .R k.succ j) +
          β * m .I k.castSucc j * (v .R k.succ j - v .C k.succ j)) := by
  rw [discHJBSource_def, statePaymentDerivM_C, hjbReactionCoupling_C]

end Source

section LagrangianAndPredicates

variable (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N] (σ c₁ c₂ : SIRCCompartment → ℝ)
  (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
  (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
  (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)

/-- Discrete Mean Field Game saddle-point Lagrangian `ℑ^h(m, α, v) = J^h(m, α) - ∑_i L^{i,h}`. -/
noncomputable def discMfgLagrangian : ℝ :=
  discMfgCostFunctional T c₁ c₂ m α - ∑ i : SIRCCompartment, discWeakResidual T β μ ε γ δ σ m α v i

theorem discMfgLagrangian_def :
    discMfgLagrangian T β μ ε γ δ σ c₁ c₂ m α v =
      discMfgCostFunctional T c₁ c₂ m α -
        ∑ i : SIRCCompartment, discWeakResidual T β μ ε γ δ σ m α v i := by rfl

@[simp, grind =]
theorem discMfgLagrangian_zero_test :
    discMfgLagrangian T β μ ε γ δ σ c₁ c₂ m α 0 = discMfgCostFunctional T c₁ c₂ m α := by
  simp [discMfgLagrangian_def]

/-- Discrete backward adjoint HJB solution predicate with unscaled terminal `𝔸 v_M^I = m_M^I`. -/
def IsDiscHJBSolution : Prop :=
  (∀ i : SIRCCompartment, i ≠ .I → v i (Fin.last M) = 0) ∧
  shaydurovA (timeStep T M) (spaceStep N) (σ .I) *ᵥ v .I (Fin.last M) = m .I (Fin.last M) ∧
  ∀ (i : SIRCCompartment) (k : Fin M),
    shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i k.castSucc =
      (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v i k.succ +
        discHJBSource T β μ ε γ δ c₁ c₂ m α v i k

theorem isDiscHJBSolution_def :
    IsDiscHJBSolution T β μ ε γ δ σ c₁ c₂ m α v =
      ((∀ i : SIRCCompartment, i ≠ .I → v i (Fin.last M) = 0) ∧
       shaydurovA (timeStep T M) (spaceStep N) (σ .I) *ᵥ v .I (Fin.last M) = m .I (Fin.last M) ∧
       ∀ (i : SIRCCompartment) (k : Fin M),
         shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i k.castSucc =
           (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v i k.succ +
             discHJBSource T β μ ε γ δ c₁ c₂ m α v i k) := by rfl

/-- Discrete backward adjoint HJB solution predicate with scaled terminal `τ • (𝔸 v_M^I) = m_M^I`.
-/
def IsDiscHJBScaledSolution : Prop :=
  (∀ i : SIRCCompartment, i ≠ .I → v i (Fin.last M) = 0) ∧
  timeStep T M • (shaydurovA (timeStep T M) (spaceStep N) (σ .I) *ᵥ v .I (Fin.last M)) =
    m .I (Fin.last M) ∧
  ∀ (i : SIRCCompartment) (k : Fin M),
    shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i k.castSucc =
      (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v i k.succ +
        discHJBSource T β μ ε γ δ c₁ c₂ m α v i k

theorem isDiscHJBScaledSolution_def :
    IsDiscHJBScaledSolution T β μ ε γ δ σ c₁ c₂ m α v =
      ((∀ i : SIRCCompartment, i ≠ .I → v i (Fin.last M) = 0) ∧
       timeStep T M • (shaydurovA (timeStep T M) (spaceStep N) (σ .I) *ᵥ v .I (Fin.last M)) =
         m .I (Fin.last M) ∧
       ∀ (i : SIRCCompartment) (k : Fin M),
         shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i k.castSucc =
           (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v i k.succ +
             discHJBSource T β μ ε γ δ c₁ c₂ m α v i k) := by rfl

/-- General backward adjoint HJB solver propagating a prescribed terminal value `vTerm` from
`k = M` backward across `0 ≤ k ≤ M`. -/
noncomputable def solveDiscHJBFromTerm (vTerm : SIRCCompartment → Fin N → ℝ)
    (i : SIRCCompartment) (r : Fin (M + 1)) : Fin N → ℝ :=
  (Nat.rec (motive := fun _ ↦ SIRCCompartment → Fin N → ℝ) vTerm
    (fun p vNext ↦
      if hp : p < M then
        let k : Fin M := ⟨M - 1 - p, by omega⟩
        fun l ↦ (shaydurovA (timeStep T M) (spaceStep N) (σ l))⁻¹ *ᵥ
          ((shaydurovB (timeStep T M) (spaceStep N) (α l k.succ))ᵀ *ᵥ vNext l +
            fun j : Fin N ↦ statePaymentDerivM c₁ c₂ l (timeNode T M k.1) (cellCenter N (j : ℤ))
                (m l k.castSucc j) + discRunningCost T α l k j +
              hjbReactionCoupling β μ ε γ δ (fun q ↦ m q k.castSucc j) (fun q ↦ vNext q j) l)
      else vTerm)
    (M - r.1)) i

@[simp, grind =]
theorem solveDiscHJBFromTerm_last (vTerm : SIRCCompartment → Fin N → ℝ) (i : SIRCCompartment) :
    solveDiscHJBFromTerm T β μ ε γ δ σ c₁ c₂ m α vTerm i (Fin.last M) = vTerm i := by
  simp [solveDiscHJBFromTerm]

/-- Explicit backward solver for `IsDiscHJBSolution` from terminal condition `𝔸 v_M^I = m_M^I`. -/
noncomputable def solveDiscHJB : SIRCCompartment → Fin (M + 1) → Fin N → ℝ :=
  solveDiscHJBFromTerm T β μ ε γ δ σ c₁ c₂ m α fun i ↦
    if i = .I then (shaydurovA (timeStep T M) (spaceStep N) (σ .I))⁻¹ *ᵥ m .I (Fin.last M) else 0

theorem solveDiscHJB_def :
    solveDiscHJB T β μ ε γ δ σ c₁ c₂ m α =
      solveDiscHJBFromTerm T β μ ε γ δ σ c₁ c₂ m α fun i ↦
        if i = .I then (shaydurovA (timeStep T M) (spaceStep N) (σ .I))⁻¹ *ᵥ m .I (Fin.last M)
        else 0 := by rfl

/-- Explicit backward solver for `IsDiscHJBScaledSolution` from `τ • (𝔸 v_M^I) = m_M^I`. -/
noncomputable def solveDiscHJBScaled : SIRCCompartment → Fin (M + 1) → Fin N → ℝ :=
  solveDiscHJBFromTerm T β μ ε γ δ σ c₁ c₂ m α fun i ↦
    if i = .I then
      (timeStep T M)⁻¹ •
        ((shaydurovA (timeStep T M) (spaceStep N) (σ .I))⁻¹ *ᵥ m .I (Fin.last M))
    else 0

theorem solveDiscHJBScaled_def :
    solveDiscHJBScaled T β μ ε γ δ σ c₁ c₂ m α =
      solveDiscHJBFromTerm T β μ ε γ δ σ c₁ c₂ m α fun i ↦
        if i = .I then
          (timeStep T M)⁻¹ •
            ((shaydurovA (timeStep T M) (spaceStep N) (σ .I))⁻¹ *ᵥ m .I (Fin.last M))
        else 0 := by rfl

end LagrangianAndPredicates

section SaddlePointAndPredicates

variable {T β μ ε γ δ : ℝ} {M N : ℕ} [NeZero N] {σ c₁ c₂ : SIRCCompartment → ℝ}
  {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
  {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
  {v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}

@[simp, grind =]
theorem isDiscHJBSolution_iff :
    IsDiscHJBSolution T β μ ε γ δ σ c₁ c₂ m α v ↔
      (∀ i : SIRCCompartment, i ≠ .I → v i (Fin.last M) = 0) ∧
      shaydurovA (timeStep T M) (spaceStep N) (σ .I) *ᵥ v .I (Fin.last M) = m .I (Fin.last M) ∧
      ∀ (i : SIRCCompartment) (k : Fin M),
        shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i k.castSucc =
          (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v i k.succ +
            discHJBSource T β μ ε γ δ c₁ c₂ m α v i k := Iff.rfl

@[simp, grind =]
theorem isDiscHJBScaledSolution_iff :
    IsDiscHJBScaledSolution T β μ ε γ δ σ c₁ c₂ m α v ↔
      (∀ i : SIRCCompartment, i ≠ .I → v i (Fin.last M) = 0) ∧
      timeStep T M • (shaydurovA (timeStep T M) (spaceStep N) (σ .I) *ᵥ v .I (Fin.last M)) =
        m .I (Fin.last M) ∧
      ∀ (i : SIRCCompartment) (k : Fin M),
        shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i k.castSucc =
          (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v i k.succ +
            discHJBSource T β μ ε γ δ c₁ c₂ m α v i k := Iff.rfl

/-- Discrete saddle-point primal evaluation: whenever `(m, α)` satisfies the forward Shaydurov
Fokker–Planck–Kolmogorov step at every compartment and time level, `discMfgLagrangian` equals
`discMfgCostFunctional` for every discrete multiplier `v`. -/
theorem discMfgLagrangian_eq_cost_of_step
    (hstep : ∀ (i : SIRCCompartment) (k : Fin M),
      shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ =
        shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc +
          fun j ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i) :
    discMfgLagrangian T β μ ε γ δ σ c₁ c₂ m α v = discMfgCostFunctional T c₁ c₂ m α := by
  rw [discMfgLagrangian_def,
    Finset.sum_eq_zero fun i _ ↦ discWeakResidual_eq_zero_of_step (hstep i), sub_zero]

/-- Discrete saddle-point supremum equivalence (feasible direction): whenever `(m, α)` satisfies
the forward Shaydurov Fokker–Planck–Kolmogorov step at every compartment and time level, the range
of `discMfgLagrangian` over all discrete multipliers `v` is nonempty and bounded above, with
supremum equal to `discMfgCostFunctional T c₁ c₂ m α`. -/
theorem sSup_discMfgLagrangian_eq_cost_of_step
    (hstep : ∀ (i : SIRCCompartment) (k : Fin M),
      shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ =
        shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc +
          fun j ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i) :
    let S : Set ℝ := Set.range (discMfgLagrangian T β μ ε γ δ σ c₁ c₂ m α)
    S.Nonempty ∧ BddAbove S ∧ sSup S = discMfgCostFunctional T c₁ c₂ m α := by
  intro S
  have hS_eq : S = {discMfgCostFunctional T c₁ c₂ m α} := by
    ext y; simp only [S, Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ discMfgLagrangian_eq_cost_of_step hstep,
      fun hy ↦ ⟨0, hy ▸ discMfgLagrangian_zero_test T β μ ε γ δ σ c₁ c₂ m α⟩⟩
  rw [hS_eq]; exact ⟨Set.singleton_nonempty _, bddAbove_singleton, csSup_singleton _⟩

end SaddlePointAndPredicates

private lemma timeStep_pos_of_pos {T : ℝ} {M : ℕ} [NeZero M] (hT : 0 < T) :
    0 < timeStep T M := by
  rw [timeStep_def]; exact div_pos hT (Nat.cast_pos.mpr (NeZero.pos M))

/-- Discrete saddle-point penalty property (infeasible direction): if `0 < T` and the forward
Shaydurov Fokker–Planck–Kolmogorov step fails at some `(i, k, j)`, then `discMfgLagrangian` is
unbounded above as `v` varies. -/
theorem discMfgLagrangian_unbounded_of_step_ne {T β μ ε γ δ : ℝ} {M N : ℕ} [NeZero M] [NeZero N]
    {σ c₁ c₂ : SIRCCompartment → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hT : 0 < T) {i : SIRCCompartment} {k : Fin M} {j : Fin N}
    (hne : (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ) j ≠
      (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc) j +
        sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i)
    (B : ℝ) :
    ∃ v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ,
      B < discMfgLagrangian T β μ ε γ δ σ c₁ c₂ m α v := by
  let v₀ : SIRCCompartment → Fin (M + 1) → Fin N → ℝ :=
    fun l r q ↦ if l = i ∧ r = k.succ ∧ q = j then 1 else 0
  let R : ℝ := (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ) j -
    (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc) j -
    sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i
  have hR : R ≠ 0 := fun h ↦ hne (by dsimp only [R] at h; linarith)
  have hinner_single : ∀ u : Fin N → ℝ,
      gridInner (spaceStep N) u (fun q ↦ if q = j then (1 : ℝ) else 0) =
        spaceStep N * u j := fun u ↦ by rw [gridInner_def]; congr 1; simp
  have hres_i : discWeakResidual T β μ ε γ δ σ m α v₀ i = timeStep T M * (spaceStep N * R) := by
    rw [discWeakResidual_def]; congr 1; rw [Finset.sum_eq_single k]
    · simp only [v₀, true_and,
        gridInner_comm (spaceStep N) (fun q ↦ if q = j then (1 : ℝ) else 0), hinner_single]
      dsimp only [R]; ring
    · intro s _ hsk; simp [v₀, Fin.succ_inj, hsk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hsum : ∑ l : SIRCCompartment, discWeakResidual T β μ ε γ δ σ m α v₀ l =
      timeStep T M * (spaceStep N * R) := by
    rw [Finset.sum_eq_single i]
    · exact hres_i
    · intro l _ hli; simp [discWeakResidual_def, v₀, hli]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let S : ℝ := timeStep T M * (spaceStep N * R)
  have hS_ne : S ≠ 0 :=
    mul_ne_zero (timeStep_pos_of_pos hT).ne' (mul_ne_zero (spaceStep_pos N).ne' hR)
  let J : ℝ := discMfgCostFunctional T c₁ c₂ m α
  let c : ℝ := -(max 0 (B - J) + 1) / S
  refine ⟨c • v₀, ?_⟩
  have hscale : ∑ l : SIRCCompartment, discWeakResidual T β μ ε γ δ σ m α (c • v₀) l = c * S := by
    simp only [discWeakResidual_smul_test, ← Finset.mul_sum, hsum]; rfl
  have hprod : c * S = -(max 0 (B - J) + 1) := div_mul_cancel₀ _ hS_ne
  have hle : B - J ≤ max 0 (B - J) := le_max_right 0 (B - J)
  rw [discMfgLagrangian_def, hscale]; dsimp only [J] at hprod hle; linarith

private lemma isUnit_det_shaydurovA_of_cfl {T : ℝ} {M N : ℕ} [NeZero M] [NeZero N]
    (hT : 0 < T) {σ₀ : ℝ} (hcfl : (spaceStep N) ^ 2 ≤ 4 * timeStep T M * σ₀ ^ 2) :
    IsUnit (shaydurovA (N := N) (timeStep T M) (spaceStep N) σ₀).det :=
  isUnit_iff_ne_zero.mpr
    (isNonsingularMMatrix_shaydurovA (N := N) (timeStep_pos_of_pos hT)
      (spaceStep_pos N) hcfl).det_ne_zero

private lemma inv_shaydurovA_mulVec_of_eq {T : ℝ} {M N : ℕ} [NeZero M] [NeZero N]
    (hT : 0 < T) {σ₀ : ℝ} (hcfl : (spaceStep N) ^ 2 ≤ 4 * timeStep T M * σ₀ ^ 2)
    {u y : Fin N → ℝ} (h : shaydurovA (timeStep T M) (spaceStep N) σ₀ *ᵥ u = y) :
    u = (shaydurovA (timeStep T M) (spaceStep N) σ₀)⁻¹ *ᵥ y := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_det_shaydurovA_of_cfl (N := N) hT hcfl), Matrix.one_mulVec]

private lemma eq_of_shaydurovA_mulVec_eq {T : ℝ} {M N : ℕ} [NeZero M] [NeZero N]
    (hT : 0 < T) {σ₀ : ℝ} (hcfl : (spaceStep N) ^ 2 ≤ 4 * timeStep T M * σ₀ ^ 2)
    {u₁ u₂ : Fin N → ℝ}
    (h : shaydurovA (timeStep T M) (spaceStep N) σ₀ *ᵥ u₁ =
      shaydurovA (timeStep T M) (spaceStep N) σ₀ *ᵥ u₂) : u₁ = u₂ :=
  (inv_shaydurovA_mulVec_of_eq hT hcfl h).trans (inv_shaydurovA_mulVec_of_eq hT hcfl rfl).symm

section SolversAndUniqueness

variable {T : ℝ} (β μ ε γ δ : ℝ) {M N : ℕ} [NeZero M] [NeZero N]
  {σ : SIRCCompartment → ℝ} (c₁ c₂ : SIRCCompartment → ℝ)
  (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
  (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)

private lemma solveDiscHJBFromTerm_step (hT : 0 < T)
    (hcfl_diff : ∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2)
    (vTerm : SIRCCompartment → Fin N → ℝ) (i : SIRCCompartment) (k : Fin M) :
    let v := solveDiscHJBFromTerm T β μ ε γ δ σ c₁ c₂ m α vTerm
    shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i k.castSucc =
      (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v i k.succ +
        discHJBSource T β μ ε γ δ c₁ c₂ m α v i k := by
  intro v; let p : ℕ := M - 1 - k.1
  have hp : p < M := by omega
  have hcast : M - k.castSucc.1 = p + 1 := by simp [p]; omega
  have hsucc : M - k.succ.1 = p := by simp [p]; omega
  have hk_val : M - 1 - p = k.1 := by simp [p]; omega
  have hv_cast : v i k.castSucc =
      (shaydurovA (timeStep T M) (spaceStep N) (σ i))⁻¹ *ᵥ
        ((shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v i k.succ +
          discHJBSource T β μ ε γ δ c₁ c₂ m α v i k) := by
    dsimp only [v, solveDiscHJBFromTerm]; rw [hcast]; dsimp only; simp only [hp, ↓reduceDIte]
    congr 1; ext j; simp only [Pi.add_apply, hk_val, discHJBSource_def, solveDiscHJBFromTerm, hsucc]
  rw [hv_cast, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_det_shaydurovA_of_cfl (N := N) hT (hcfl_diff i)), Matrix.one_mulVec]

private lemma eq_of_same_term_and_backward_step {β μ ε γ δ : ℝ} {c₁ c₂ : SIRCCompartment → ℝ}
    {m v₁ v₂ : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ} (hT : 0 < T)
    (hcfl_diff : ∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2)
    (hterm : ∀ i : SIRCCompartment, v₁ i (Fin.last M) = v₂ i (Fin.last M))
    (hstep₁ : ∀ (i : SIRCCompartment) (k : Fin M),
      shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v₁ i k.castSucc =
        (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v₁ i k.succ +
          discHJBSource T β μ ε γ δ c₁ c₂ m α v₁ i k)
    (hstep₂ : ∀ (i : SIRCCompartment) (k : Fin M),
      shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v₂ i k.castSucc =
        (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ))ᵀ *ᵥ v₂ i k.succ +
          discHJBSource T β μ ε γ δ c₁ c₂ m α v₂ i k) : v₁ = v₂ := by
  have hind : ∀ p : ℕ, ∀ r : Fin (M + 1), M - r.1 = p → ∀ i, v₁ i r = v₂ i r := by
    intro p; induction p with
    | zero => intro r hr i; rw [show r = Fin.last M by ext; simp; omega]; exact hterm i
    | succ p ih =>
      intro r hr i; let k : Fin M := ⟨r.1, by omega⟩
      have hsucc_eq : ∀ l, v₁ l k.succ = v₂ l k.succ := ih k.succ (by simp [k]; omega)
      have hsrc : discHJBSource T β μ ε γ δ c₁ c₂ m α v₁ i k =
          discHJBSource T β μ ε γ δ c₁ c₂ m α v₂ i k := by
        ext j; simp only [discHJBSource_def, hsucc_eq]
      exact eq_of_shaydurovA_mulVec_eq hT (hcfl_diff i)
        (show shaydurovA _ _ _ *ᵥ v₁ i k.castSucc = shaydurovA _ _ _ *ᵥ v₂ i k.castSucc by
          rw [hstep₁ i k, hstep₂ i k, hsucc_eq i, hsrc])
  ext i r j; exact congrFun (hind (M - r.1) r rfl i) j

/-- Under `0 < T` and `h^2 ≤ 4 τ σ_i^2`, `solveDiscHJB` satisfies `IsDiscHJBSolution`. -/
theorem isDiscHJBSolution_solveDiscHJB (hT : 0 < T)
    (hcfl_diff : ∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2) :
    IsDiscHJBSolution T β μ ε γ δ σ c₁ c₂ m α (solveDiscHJB T β μ ε γ δ σ c₁ c₂ m α) := by
  refine ⟨fun i hi ↦ by simp [solveDiscHJB, solveDiscHJBFromTerm_last, hi], ?_, fun i k ↦
    solveDiscHJBFromTerm_step β μ ε γ δ c₁ c₂ m α hT hcfl_diff _ i k⟩
  simp only [solveDiscHJB, solveDiscHJBFromTerm_last, ↓reduceIte]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_det_shaydurovA_of_cfl (N := N) hT (hcfl_diff .I)), Matrix.one_mulVec]

/-- Existence and uniqueness of `IsDiscHJBSolution` under `0 < T` and `h^2 ≤ 4 τ σ_i^2`. -/
theorem existsUnique_isDiscHJBSolution (hT : 0 < T)
    (hcfl_diff : ∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2) :
    ∃! v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ,
      IsDiscHJBSolution T β μ ε γ δ σ c₁ c₂ m α v := by
  have hsol := isDiscHJBSolution_solveDiscHJB β μ ε γ δ c₁ c₂ m α hT hcfl_diff
  refine ⟨_, hsol, fun v hv ↦ eq_of_same_term_and_backward_step hT hcfl_diff (fun i ↦ ?_)
    hv.2.2 hsol.2.2⟩
  by_cases hi : i = .I
  · subst hi; exact eq_of_shaydurovA_mulVec_eq hT (hcfl_diff .I) (hv.2.1.trans hsol.2.1.symm)
  · rw [hv.1 i hi, hsol.1 i hi]

/-- Under `0 < T` and `h^2 ≤ 4 τ σ_i^2`, `solveDiscHJBScaled` satisfies
`IsDiscHJBScaledSolution`. -/
theorem isDiscHJBScaledSolution_solveDiscHJBScaled (hT : 0 < T)
    (hcfl_diff : ∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2) :
    IsDiscHJBScaledSolution T β μ ε γ δ σ c₁ c₂ m α
      (solveDiscHJBScaled T β μ ε γ δ σ c₁ c₂ m α) := by
  refine ⟨fun i hi ↦ by simp [solveDiscHJBScaled, solveDiscHJBFromTerm_last, hi], ?_, fun i k ↦
    solveDiscHJBFromTerm_step β μ ε γ δ c₁ c₂ m α hT hcfl_diff _ i k⟩
  simp only [solveDiscHJBScaled, solveDiscHJBFromTerm_last, ↓reduceIte, Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_det_shaydurovA_of_cfl (N := N) hT (hcfl_diff .I)), Matrix.one_mulVec, smul_smul,
    mul_inv_cancel₀ (timeStep_pos_of_pos hT).ne', one_smul]

/-- Existence and uniqueness of `IsDiscHJBScaledSolution` under `0 < T` and `h^2 ≤ 4 τ σ_i^2`. -/
theorem existsUnique_isDiscHJBScaledSolution (hT : 0 < T)
    (hcfl_diff : ∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2) :
    ∃! v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ,
      IsDiscHJBScaledSolution T β μ ε γ δ σ c₁ c₂ m α v := by
  have hsol := isDiscHJBScaledSolution_solveDiscHJBScaled β μ ε γ δ c₁ c₂ m α hT hcfl_diff
  have hτ : timeStep T M ≠ 0 := (timeStep_pos_of_pos hT).ne'
  refine ⟨_, hsol, fun v hv ↦ eq_of_same_term_and_backward_step hT hcfl_diff (fun i ↦ ?_)
    hv.2.2 hsol.2.2⟩
  by_cases hi : i = .I
  · subst hi; refine eq_of_shaydurovA_mulVec_eq hT (hcfl_diff .I) ?_
    simpa only [smul_smul, inv_mul_cancel₀ hτ, one_smul] using
      congrArg ((timeStep T M)⁻¹ • ·) (hv.2.1.trans hsol.2.1.symm)
  · rw [hv.1 i hi, hsol.1 i hi]

end SolversAndUniqueness

private lemma hasDerivAt_sum_eq_single {ι : Type*} [Fintype ι]
    (i : ι) {F : ι → ℝ → ℝ} {d : ℝ} (hF : HasDerivAt (F i) d 0)
    (hc : ∀ l ≠ i, ∀ η, F l η = F l 0) :
    HasDerivAt (fun η ↦ ∑ l : ι, F l η) d 0 := by
  classical
  have hall : ∀ l ∈ (Finset.univ : Finset ι), HasDerivAt (F l) (if l = i then d else 0) 0 := by
    intro l _; by_cases h : l = i
    · subst h; simpa only [↓reduceIte] using hF
    · simpa only [h, ↓reduceIte] using (hasDerivAt_const (0 : ℝ) (F l 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun η ↦ hc l h η)
  simpa only [Finset.sum_fn, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    HasDerivAt.sum hall

private lemma hasDerivAt_shift {f : ℝ → ℝ} {a f' : ℝ} (hf : HasDerivAt f f' a) :
    HasDerivAt (fun η : ℝ ↦ f (a + η)) f' 0 := by
  have haff : HasDerivAt (fun η : ℝ ↦ a + η) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) a).fun_add (hasDerivAt_id' (0 : ℝ))
  have hf0 : HasDerivAt f f' (a + 0) := by rwa [add_zero]
  exact (hf0.comp (0 : ℝ) haff).congr_deriv (mul_one f')

private lemma hasDerivAt_gridInner_left (h : ℝ) {N : ℕ} (u w : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun η : ℝ ↦ gridInner h (fun q ↦ u q + if q = j then η else 0) w) (h * w j) 0 := by
  have hd := hasDerivAt_sum_eq_single j (d := w j)
    (F := fun q η ↦ (u q + if q = j then η else 0) * w q)
    (by simpa only [↓reduceIte, one_mul] using
      (hasDerivAt_shift (hasDerivAt_id' (u j))).mul_const (w j))
    (fun q hqj η ↦ by simp only [hqj, ↓reduceIte, add_zero])
  simpa only [gridInner_def] using hd.const_mul h

private lemma hasDerivAt_sircReaction_coord (β μ ε γ δ : ℝ)
    (u w : SIRCCompartment → ℝ) (i : SIRCCompartment) :
    HasDerivAt (fun η : ℝ ↦ ∑ l : SIRCCompartment,
      w l * sircReaction β μ ε γ δ (fun p ↦ u p + if p = i then η else 0) l)
      (hjbReactionCoupling β μ ε γ δ u w i) 0 := by
  let du : SIRCCompartment → ℝ := fun p ↦ if p = i then 1 else 0
  let B : ℝ := hjbReactionCoupling β μ ε γ δ u w i
  let C : ℝ := (-β * du .S * du .I) * w .S +
    (β * du .S * du .I + ε * β * du .C * du .I) * w .I +
    ((1 - ε) * β * du .C * du .I) * w .R + (-β * du .C * du .I) * w .C
  have hpoly : HasDerivAt (fun η : ℝ ↦
      (∑ l : SIRCCompartment, w l * sircReaction β μ ε γ δ u l) + B * η + C * η ^ 2) B 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul B).const_add
      (∑ l : SIRCCompartment, w l * sircReaction β μ ε γ δ u l)).fun_add
      (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul C)).congr_deriv (by ring)
  refine hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only [B, C, du]; rw [sum_sircCompartment, sum_sircCompartment]
  cases i <;>
    simp only [sircReaction_S, sircReaction_I, sircReaction_R, sircReaction_C,
      hjbReactionCoupling_S, hjbReactionCoupling_I, hjbReactionCoupling_R,
      hjbReactionCoupling_C, reduceCtorEq, ↓reduceIte, add_zero] <;>
    ring

section FirstVariations

variable (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N] (σ c₁ c₂ : SIRCCompartment → ℝ)
  (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
  (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
  (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)

/-- Single-coordinate derivative of `discMfgLagrangian` with respect to `v i k.succ j`, recovering
the forward Shaydurov Fokker–Planck–Kolmogorov residual at `(i, k, j)`. -/
theorem hasDerivAt_discMfgLagrangian_v (i : SIRCCompartment) (k : Fin M) (j : Fin N) :
    HasDerivAt
      (fun η : ℝ ↦ discMfgLagrangian T β μ ε γ δ σ c₁ c₂ m α
        (fun l r q ↦ v l r q + if l = i ∧ r = k.succ ∧ q = j then η else 0))
      (-timeStep T M * spaceStep N *
        ((shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ) j -
          (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc) j -
          sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i)) 0 := by
  let τ := timeStep T M; let h := spaceStep N
  have hd_step : HasDerivAt (fun η : ℝ ↦
      gridInner h (shaydurovA τ h (σ i) *ᵥ m i k.succ)
          (fun q ↦ v i k.succ q + if q = j then η else 0) -
        gridInner h (shaydurovB τ h (α i k.succ) *ᵥ m i k.castSucc)
          (fun q ↦ v i k.succ q + if q = j then η else 0) -
        gridInner h (fun q ↦ v i k.succ q + if q = j then η else 0)
          (fun q ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc q) i))
      (h * ((shaydurovA τ h (σ i) *ᵥ m i k.succ) j -
        (shaydurovB τ h (α i k.succ) *ᵥ m i k.castSucc) j -
        sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc j) i)) 0 := by
    have h1 := hasDerivAt_gridInner_left h (v i k.succ) (shaydurovA τ h (σ i) *ᵥ m i k.succ) j
    have h2 := hasDerivAt_gridInner_left h (v i k.succ)
      (shaydurovB τ h (α i k.succ) *ᵥ m i k.castSucc) j
    have h3 := hasDerivAt_gridInner_left h (v i k.succ)
      (fun q ↦ sircReaction β μ ε γ δ (fun l ↦ m l k.castSucc q) i) j
    simp_rw [gridInner_comm h _ (fun q ↦ v i k.succ q + if q = j then _ else 0)]
    exact ((h1.fun_sub h2).fun_sub h3).congr_deriv (by ring)
  have hd_res := hasDerivAt_sum_eq_single i
    (F := fun l η ↦ discWeakResidual T β μ ε γ δ σ m α
      (fun l' r q ↦ v l' r q + if l' = i ∧ r = k.succ ∧ q = j then η else 0) l)
    (by
      simp_rw [discWeakResidual_def, true_and]
      exact (hasDerivAt_sum_eq_single k (by simpa only [true_and] using hd_step)
        (fun s hsk η ↦ by simp only [Fin.succ_inj, hsk, false_and, ↓reduceIte, add_zero])).const_mul
        τ)
    (fun l hli η ↦ by simp only [discWeakResidual_def, hli, false_and, ↓reduceIte, add_zero])
  simp_rw [discMfgLagrangian_def]
  exact (hd_res.const_sub (discMfgCostFunctional T c₁ c₂ m α)).congr_deriv (by dsimp [τ, h]; ring)

/-- Single-coordinate derivative of `discMfgLagrangian` with respect to an interior density entry
`m i s.castSucc j` (`0 < s.1`, `1 + c₂ i * m i s.castSucc j ≠ 0`), recovering the backward
discrete HJB residual at `(i, s, j)`. -/
theorem hasDerivAt_discMfgLagrangian_m_interior (i : SIRCCompartment) (s : Fin M) (hs : 0 < s.1)
    (j : Fin N) (hden : 1 + c₂ i * m i s.castSucc j ≠ 0) :
    HasDerivAt
      (fun η : ℝ ↦ discMfgLagrangian T β μ ε γ δ σ c₁ c₂
        (fun l r q ↦ m l r q + if l = i ∧ r = s.castSucc ∧ q = j then η else 0) α v)
      (timeStep T M * spaceStep N *
        (discHJBSource T β μ ε γ δ c₁ c₂ m α v i s j +
          ((shaydurovB (timeStep T M) (spaceStep N) (α i s.succ))ᵀ *ᵥ v i s.succ) j -
          (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i s.castSucc) j)) 0 := by
  let τ := timeStep T M; let h := spaceStep N
  have hs0 : (0 : Fin (M + 1)) ≠ s.castSucc := fun heq ↦ by
    have hv := congrArg Fin.val heq; simp at hv; omega
  have hslast : Fin.last M ≠ s.castSucc := fun heq ↦ by
    have hv := congrArg Fin.val heq; simp at hv; omega
  have hd_cell : HasDerivAt (fun η : ℝ ↦
      (discRunningCost T α i s j * (m i s.castSucc j + η) +
        statePayment c₁ c₂ i (timeNode T M s.1) (cellCenter N (j : ℤ))
          (m i s.castSucc j + η)) * τ * h)
      ((discRunningCost T α i s j + statePaymentDerivM c₁ c₂ i (timeNode T M s.1)
        (cellCenter N (j : ℤ)) (m i s.castSucc j)) * τ * h) 0 := by
    have h1 := (hasDerivAt_shift (hasDerivAt_id' (m i s.castSucc j))).const_mul
      (discRunningCost T α i s j)
    have h2 := hasDerivAt_shift (hasDerivAt_statePayment c₁ c₂ i (timeNode T M s.1)
      (cellCenter N (j : ℤ)) (m i s.castSucc j) hden)
    exact (((h1.fun_add h2).mul_const τ).mul_const h).congr_deriv (by ring)
  have hd_cost : HasDerivAt (fun η : ℝ ↦ discMfgCostFunctional T c₁ c₂
      (fun l r q ↦ m l r q + if l = i ∧ r = s.castSucc ∧ q = j then η else 0) α)
      ((discRunningCost T α i s j + statePaymentDerivM c₁ c₂ i (timeNode T M s.1)
        (cellCenter N (j : ℤ)) (m i s.castSucc j)) * τ * h) 0 := by
    have hd_sum := hasDerivAt_sum_eq_single i
      (F := fun l η ↦ ∑ r : Fin M, ∑ q : Fin N,
        (discRunningCost T α l r q *
            (m l r.castSucc q + if l = i ∧ r.castSucc = s.castSucc ∧ q = j then η else 0) +
          statePayment c₁ c₂ l (timeNode T M r.1) (cellCenter N (q : ℤ))
            (m l r.castSucc q + if l = i ∧ r.castSucc = s.castSucc ∧ q = j then η else 0)) *
          τ * h)
      (hasDerivAt_sum_eq_single s
        (hasDerivAt_sum_eq_single j (by simpa only [and_self, ↓reduceIte] using hd_cell)
          (fun q hqj η ↦ by simp only [hqj, and_false, ↓reduceIte, add_zero]))
        (fun r hrs η ↦ Finset.sum_congr rfl fun q _ ↦ by
          simp only [Fin.castSucc_inj, hrs, false_and, and_false, ↓reduceIte, add_zero]))
      (fun l hli η ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        simp only [hli, false_and, ↓reduceIte, add_zero])
    refine (hd_sum.add_const
      (∑ q : Fin N, h * ((m .I (Fin.last M) q) ^ 2 / 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [discMfgCostFunctional_def]
    simp only [hslast, false_and, and_false, ↓reduceIte, add_zero, τ, h]
  have hd_react_all : HasDerivAt (fun η : ℝ ↦ ∑ l : SIRCCompartment,
      gridInner h (v l s.succ) (fun q ↦ sircReaction β μ ε γ δ
        (fun p ↦ m p s.castSucc q + if p = i ∧ q = j then η else 0) l))
      (h * hjbReactionCoupling β μ ε γ δ (fun p ↦ m p s.castSucc j)
        (fun p ↦ v p s.succ j) i) 0 := by
    have hd_q := hasDerivAt_sum_eq_single j
      (d := hjbReactionCoupling β μ ε γ δ (fun p ↦ m p s.castSucc j) (fun p ↦ v p s.succ j) i)
      (F := fun q η ↦ ∑ l : SIRCCompartment, v l s.succ q * sircReaction β μ ε γ δ
        (fun p ↦ m p s.castSucc q + if p = i ∧ q = j then η else 0) l)
      (by simpa only [and_true] using (hasDerivAt_sircReaction_coord β μ ε γ δ
        (fun p ↦ m p s.castSucc j) (fun p ↦ v p s.succ j) i))
      (fun q hqj η ↦ Finset.sum_congr rfl fun l _ ↦ by
        simp only [hqj, and_false, ↓reduceIte, add_zero])
    refine (hd_q.const_mul h).congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; simp_rw [gridInner_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hd_lin_all := hasDerivAt_sum_eq_single i
    (F := fun l η ↦ gridInner h (fun q ↦ m l s.castSucc q + if l = i ∧ q = j then η else 0)
        (shaydurovA τ h (σ l) *ᵥ v l s.castSucc) -
      gridInner h (fun q ↦ m l s.castSucc q + if l = i ∧ q = j then η else 0)
        ((shaydurovB τ h (α l s.succ))ᵀ *ᵥ v l s.succ))
    (by
      simp only [true_and]
      exact (hasDerivAt_gridInner_left h (m i s.castSucc)
        (shaydurovA τ h (σ i) *ᵥ v i s.castSucc) j).fun_sub
        (hasDerivAt_gridInner_left h (m i s.castSucc)
          ((shaydurovB τ h (α i s.succ))ᵀ *ᵥ v i s.succ) j))
    (fun l hli η ↦ by simp only [hli, false_and, ↓reduceIte, add_zero])
  have hd_at_s : HasDerivAt (fun η : ℝ ↦ ∑ l : SIRCCompartment,
      (gridInner h (fun q ↦ m l s.castSucc q + if l = i ∧ q = j then η else 0)
          (shaydurovA τ h (σ l) *ᵥ v l s.castSucc) -
        gridInner h (fun q ↦ m l s.castSucc q + if l = i ∧ q = j then η else 0)
          ((shaydurovB τ h (α l s.succ))ᵀ *ᵥ v l s.succ) -
        gridInner h (v l s.succ) (fun q ↦ sircReaction β μ ε γ δ
          (fun p ↦ m p s.castSucc q + if p = i ∧ q = j then η else 0) l)))
      ((h * (shaydurovA τ h (σ i) *ᵥ v i s.castSucc) j -
        h * ((shaydurovB τ h (α i s.succ))ᵀ *ᵥ v i s.succ) j) -
        h * hjbReactionCoupling β μ ε γ δ (fun p ↦ m p s.castSucc j)
          (fun p ↦ v p s.succ j) i) 0 :=
    (hd_lin_all.fun_sub hd_react_all).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ by dsimp only; simp_rw [Finset.sum_sub_distrib])
  have hd_time_s := hasDerivAt_sum_eq_single s
    (F := fun r η ↦ ∑ l : SIRCCompartment,
      (gridInner h (fun q ↦ m l r.castSucc q + if l = i ∧ r = s ∧ q = j then η else 0)
          (shaydurovA τ h (σ l) *ᵥ v l r.castSucc) -
        gridInner h (fun q ↦ m l r.castSucc q + if l = i ∧ r = s ∧ q = j then η else 0)
          ((shaydurovB τ h (α l r.succ))ᵀ *ᵥ v l r.succ) -
        gridInner h (v l r.succ) (fun q ↦ sircReaction β μ ε γ δ
          (fun p ↦ m p r.castSucc q + if p = i ∧ r = s ∧ q = j then η else 0) l)))
    (by simpa only [true_and] using hd_at_s)
    (fun r hrs η ↦ Finset.sum_congr rfl fun l _ ↦ by
      simp only [hrs, false_and, and_false, ↓reduceIte, add_zero])
  let B₀ : ℝ := ∑ l : SIRCCompartment,
    (-gridInner h (m l 0) (shaydurovA τ h (σ l) *ᵥ v l 0) * τ +
      gridInner h (m l (Fin.last M)) (shaydurovA τ h (σ l) *ᵥ v l (Fin.last M)) * τ)
  have hd_weak : HasDerivAt (fun η : ℝ ↦ ∑ l : SIRCCompartment, discWeakResidual T β μ ε γ δ σ
      (fun l' r q ↦ m l' r q + if l' = i ∧ r = s.castSucc ∧ q = j then η else 0) α v l)
      (τ * ((h * (shaydurovA τ h (σ i) *ᵥ v i s.castSucc) j -
        h * ((shaydurovB τ h (α i s.succ))ᵀ *ᵥ v i s.succ) j) -
        h * hjbReactionCoupling β μ ε γ δ (fun p ↦ m p s.castSucc j)
          (fun p ↦ v p s.succ j) i)) 0 := by
    refine ((hd_time_s.const_mul τ).const_add B₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    have hl : ∀ l : SIRCCompartment, discWeakResidual T β μ ε γ δ σ
        (fun l' r q ↦ m l' r q + if l' = i ∧ r = s.castSucc ∧ q = j then η else 0) α v l =
        (-gridInner h (m l 0) (shaydurovA τ h (σ l) *ᵥ v l 0) * τ +
          gridInner h (m l (Fin.last M)) (shaydurovA τ h (σ l) *ᵥ v l (Fin.last M)) * τ) +
        τ * ∑ r : Fin M,
          (gridInner h (fun q ↦ m l r.castSucc q + if l = i ∧ r = s ∧ q = j then η else 0)
              (shaydurovA τ h (σ l) *ᵥ v l r.castSucc) -
            gridInner h (fun q ↦ m l r.castSucc q + if l = i ∧ r = s ∧ q = j then η else 0)
              ((shaydurovB τ h (α l r.succ))ᵀ *ᵥ v l r.succ) -
            gridInner h (v l r.succ) (fun q ↦ sircReaction β μ ε γ δ
              (fun p ↦ m p r.castSucc q + if p = i ∧ r = s ∧ q = j then η else 0) l)) := fun l ↦ by
      rw [discWeakResidual_eq_adjoint_sum]
      simp only [hs0, hslast, Fin.castSucc_inj, false_and, and_false, ↓reduceIte, add_zero, τ, h]
    simp_rw [hl]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [discMfgLagrangian_def]
  refine (hd_cost.fun_sub hd_weak).congr_deriv ?_
  rw [discHJBSource_def]; dsimp only [τ, h]; ring

end FirstVariations

section TerminalVariations

variable (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero M] [NeZero N] (σ c₁ c₂ : SIRCCompartment → ℝ)
  (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
  (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
  (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)

private lemma hasDerivAt_discWeakResidual_m_last (i : SIRCCompartment) (j : Fin N) :
    HasDerivAt (fun η : ℝ ↦ ∑ l : SIRCCompartment, discWeakResidual T β μ ε γ δ σ
      (fun l' r q ↦ m l' r q + if l' = i ∧ r = Fin.last M ∧ q = j then η else 0) α v l)
      (timeStep T M * spaceStep N *
        (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i (Fin.last M)) j) 0 := by
  let τ := timeStep T M; let h := spaceStep N
  have h0_ne : (0 : Fin (M + 1)) ≠ Fin.last M := fun heq ↦
    NeZero.ne M (congrArg Fin.val heq).symm
  have hcast_ne : ∀ r : Fin M, r.castSucc ≠ Fin.last M := fun r heq ↦
    r.2.ne (congrArg Fin.val heq)
  refine hasDerivAt_sum_eq_single i (d := τ * h * (shaydurovA τ h (σ i) *ᵥ v i (Fin.last M)) j)
    (F := fun l η ↦ discWeakResidual T β μ ε γ δ σ
      (fun l' r q ↦ m l' r q + if l' = i ∧ r = Fin.last M ∧ q = j then η else 0) α v l)
    ?_ (fun l hli η ↦ ?_)
  · let C_rest : ℝ := -gridInner h (m i 0) (shaydurovA τ h (σ i) *ᵥ v i 0) * τ +
      τ * ∑ r : Fin M,
        (gridInner h (m i r.castSucc) (shaydurovA τ h (σ i) *ᵥ v i r.castSucc) -
          gridInner h (m i r.castSucc) ((shaydurovB τ h (α i r.succ))ᵀ *ᵥ v i r.succ) -
          gridInner h (v i r.succ)
            (fun q ↦ sircReaction β μ ε γ δ (fun p ↦ m p r.castSucc q) i))
    have hd_last : HasDerivAt (fun η : ℝ ↦
        gridInner h (fun q ↦ m i (Fin.last M) q + if q = j then η else 0)
          (shaydurovA τ h (σ i) *ᵥ v i (Fin.last M)) * τ + C_rest)
        (τ * h * (shaydurovA τ h (σ i) *ᵥ v i (Fin.last M)) j) 0 :=
      (((hasDerivAt_gridInner_left h (m i (Fin.last M))
        (shaydurovA τ h (σ i) *ᵥ v i (Fin.last M)) j).mul_const τ).add_const C_rest).congr_deriv
        (by dsimp only [τ, h]; ring)
    refine hd_last.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [discWeakResidual_eq_adjoint_sum]
    simp only [h0_ne, hcast_ne, true_and, false_and, and_false, ↓reduceIte, add_zero]
    dsimp only [C_rest, τ, h]; ring
  · rw [discWeakResidual_eq_adjoint_sum, discWeakResidual_eq_adjoint_sum]
    simp only [h0_ne, hcast_ne, hli, false_and, and_false, ↓reduceIte, add_zero]

/-- Single-coordinate derivative of `discMfgLagrangian` with respect to a terminal non-infected
density entry `m i (Fin.last M) j` (`i ≠ .I`), yielding `-τ h (𝔸 v_M^i)_j`. -/
theorem hasDerivAt_discMfgLagrangian_m_last_of_ne_I {i : SIRCCompartment} (hi : i ≠ .I)
    (j : Fin N) :
    HasDerivAt
      (fun η : ℝ ↦ discMfgLagrangian T β μ ε γ δ σ c₁ c₂
        (fun l r q ↦ m l r q + if l = i ∧ r = Fin.last M ∧ q = j then η else 0) α v)
      (-timeStep T M * spaceStep N *
        (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ v i (Fin.last M)) j) 0 := by
  have hcast_ne : ∀ r : Fin M, r.castSucc ≠ Fin.last M := fun r heq ↦
    r.2.ne (congrArg Fin.val heq)
  have hd_cost : HasDerivAt (fun η : ℝ ↦ discMfgCostFunctional T c₁ c₂
      (fun l r q ↦ m l r q + if l = i ∧ r = Fin.last M ∧ q = j then η else 0) α) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (discMfgCostFunctional T c₁ c₂ m α)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ by
        dsimp only; rw [discMfgCostFunctional_def, discMfgCostFunctional_def]
        simp only [hcast_ne, hi.symm, false_and, and_false, ↓reduceIte, add_zero])
  simp_rw [discMfgLagrangian_def]
  exact (hd_cost.fun_sub (hasDerivAt_discWeakResidual_m_last T β μ ε γ δ σ m α v i j)).congr_deriv
    (by ring)

/-- Single-coordinate derivative of `discMfgLagrangian` with respect to a terminal infected density
entry `m .I (Fin.last M) j`, yielding `h (m_{M, j}^I - τ (𝔸 v_M^I)_j)`. -/
theorem hasDerivAt_discMfgLagrangian_m_last_I (j : Fin N) :
    HasDerivAt
      (fun η : ℝ ↦ discMfgLagrangian T β μ ε γ δ σ c₁ c₂
        (fun l r q ↦ m l r q + if l = .I ∧ r = Fin.last M ∧ q = j then η else 0) α v)
      (spaceStep N * (m .I (Fin.last M) j -
        timeStep T M * (shaydurovA (timeStep T M) (spaceStep N) (σ .I) *ᵥ v .I (Fin.last M)) j))
      0 := by
  have hcast_ne : ∀ r : Fin M, r.castSucc ≠ Fin.last M := fun r heq ↦
    r.2.ne (congrArg Fin.val heq)
  let C_run : ℝ := ∑ l : SIRCCompartment, ∑ r : Fin M, ∑ q : Fin N,
    (discRunningCost T α l r q * m l r.castSucc q +
      statePayment c₁ c₂ l (timeNode T M r.1) (cellCenter N (q : ℤ))
        (m l r.castSucc q)) * timeStep T M * spaceStep N
  have hd_term := hasDerivAt_sum_eq_single j (d := spaceStep N * m .I (Fin.last M) j)
    (F := fun q η ↦ spaceStep N * ((m .I (Fin.last M) q + if q = j then η else 0) ^ 2 / 2))
    (by
      have hsq := (((hasDerivAt_shift (hasDerivAt_id' (m .I (Fin.last M) j))).fun_pow 2).div_const
        2).const_mul (spaceStep N)
      simpa only [↓reduceIte] using hsq.congr_deriv (by ring))
    (fun q hqj η ↦ by simp only [hqj, ↓reduceIte, add_zero])
  have hd_cost : HasDerivAt (fun η : ℝ ↦ discMfgCostFunctional T c₁ c₂
      (fun l r q ↦ m l r q + if l = .I ∧ r = Fin.last M ∧ q = j then η else 0) α)
      (spaceStep N * m .I (Fin.last M) j) 0 := by
    refine (hd_term.const_add C_run).congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [discMfgCostFunctional_def]
    simp only [hcast_ne, false_and, and_false, ↓reduceIte, add_zero, true_and]; rfl
  simp_rw [discMfgLagrangian_def]
  exact (hd_cost.fun_sub (hasDerivAt_discWeakResidual_m_last T β μ ε γ δ σ m α v .I j)).congr_deriv
    (by ring)

end TerminalVariations

/-! ### 4. Errata Disproofs and Sharp Repaired Discrete Maximum-Norm Bounds -/

/-- Counterexample showing that without `α_{k,0}^i = α_{k,N}^i = 0`, a solution of
`IsDiscHJBSolution` on `(M, N, T) = (2, 2, 2)` satisfying both Courant–Friedrichs–Lewy bounds can
violate the discrete `L^∞` bound for compartment `S`. -/
theorem exists_discHJB_violates_linfty_bound_without_zero_boundary_S :
    ∃ (T β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
      (m : SIRCCompartment → Fin (2 + 1) → Fin 2 → ℝ)
      (α : SIRCCompartment → Fin (2 + 1) → Fin (2 + 1) → ℝ)
      (v : SIRCCompartment → Fin (2 + 1) → Fin 2 → ℝ),
      0 < T ∧ (∀ i : SIRCCompartment, (spaceStep 2) ^ 2 ≤ 4 * timeStep T 2 * (σ i) ^ 2) ∧
      (∀ (i : SIRCCompartment) (k : Fin 2) (r : Fin (2 + 1)),
        timeStep T 2 * |α i k.succ r| ≤ spaceStep 2 / 4) ∧
      (∀ k : Fin 2, α .S k.succ 0 = 1 / 8) ∧ IsDiscHJBSolution T β μ ε γ δ σ c₁ c₂ m α v ∧
      T * (Finset.univ.sup' Finset.univ_nonempty fun s : Fin 2 ↦
        gridLinftyNorm (discHJBSource T β μ ε γ δ c₁ c₂ m α v .S s)) <
        gridLinftyNorm (v .S 0) := by
  let σ : SIRCCompartment → ℝ := fun _ ↦ 1 / 4
  let α : SIRCCompartment → Fin (2 + 1) → Fin (2 + 1) → ℝ :=
    fun i _ r ↦ if i = .S ∧ r = 0 then 1 / 8 else 0
  let v := solveDiscHJB 2 0 0 0 0 0 σ 0 0 (0 : SIRCCompartment → Fin (2 + 1) → Fin 2 → ℝ) α
  have hτ : timeStep 2 2 = 1 := by rw [timeStep_def]; norm_num
  have hh : spaceStep 2 = 1 / 2 := by rw [spaceStep_def]; norm_num
  have hcfl_d : ∀ i : SIRCCompartment, (spaceStep 2) ^ 2 ≤ 4 * timeStep 2 2 * (σ i) ^ 2 := by
    intro i; rw [hτ, hh]; dsimp [σ]; norm_num
  have hcfl_a : ∀ (i : SIRCCompartment) (k : Fin 2) (r : Fin (2 + 1)),
      timeStep 2 2 * |α i k.succ r| ≤ spaceStep 2 / 4 := by
    intro i k r; rw [hτ, hh]; dsimp [α]; split_ifs <;> norm_num
  have hv_sol : IsDiscHJBSolution 2 0 0 0 0 0 σ 0 0 0 α v :=
    isDiscHJBSolution_solveDiscHJB 0 0 0 0 0 0 0 0 α two_pos hcfl_d
  refine ⟨2, 0, 0, 0, 0, 0, σ, 0, 0, 0, α, v, two_pos, hcfl_d, hcfl_a, fun _ ↦ rfl, hv_sol, ?_⟩
  let r₀ : ℝ := strategyCost (1 / 8) / 2
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]; rw [strategyCost_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; norm_num
  have hA_id : ∀ u : Fin 2 → ℝ, shaydurovA (timeStep 2 2) (spaceStep 2) (σ .S) *ᵥ u = u := by
    intro u; ext j; rw [shaydurovA_mulVec, hτ, hh]; dsimp [σ]; ring
  have hsrc_eq : ∀ s : Fin 2, discHJBSource 2 0 0 0 0 0 0 0 0 α v .S s =
      fun j : Fin 2 ↦ if j = 0 then r₀ else 0 := fun s ↦ by
    ext j; fin_cases j <;> simp [discHJBSource_S, discRunningCost_eq, α, r₀]
  have hsrc_norm : ∀ s : Fin 2,
      gridLinftyNorm (discHJBSource 2 0 0 0 0 0 0 0 0 α v .S s) = r₀ := fun s ↦ by
    rw [hsrc_eq s]; refine le_antisymm ((gridLinftyNorm_le_iff _ hr₀_pos.le).mpr fun j ↦ ?_) ?_
    · fin_cases j <;> simp [abs_of_pos hr₀_pos, hr₀_pos.le]
    · simpa [abs_of_pos hr₀_pos] using abs_le_gridLinftyNorm
        (fun j : Fin 2 ↦ if j = 0 then r₀ else 0) 0
  have hsup_src : (Finset.univ.sup' Finset.univ_nonempty fun s : Fin 2 ↦
      gridLinftyNorm (discHJBSource 2 0 0 0 0 0 0 0 0 α v .S s)) = r₀ := by
    simp only [hsrc_norm, Finset.sup'_const]
  have hv1 : v .S 1 = fun j : Fin 2 ↦ if j = 0 then r₀ else 0 := by
    have h1 := hv_sol.2.2 .S 1
    rw [hA_id, show (1 : Fin 2).succ = Fin.last 2 from rfl, hv_sol.1 .S (by decide),
      Matrix.mulVec_zero, zero_add, hsrc_eq 1] at h1; exact h1
  have hv0_0 : v .S 0 0 = (17 / 8) * r₀ := by
    have h0 := congrFun (hv_sol.2.2 .S 0) 0
    rw [hA_id, show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl,
      hv1, hsrc_eq 0] at h0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      shaydurovB_apply, leftCellIdx_def, rightCellIdx_def, shaydurovGamma1_def,
      shaydurovGamma2_def, shaydurovGamma3_def, hτ, hh, α] at h0
    norm_num at h0; linarith
  have habs := abs_le_gridLinftyNorm (v .S 0) 0
  rw [hv0_0, abs_of_pos (by positivity)] at habs; rw [hsup_src]; linarith

/-- Counterexample showing that when `τ = T / M > 1`, even under both Courant–Friedrichs–Lewy
bounds and zero boundary drift `α = 0`, the unscaled terminal condition `𝔸 v_M^I = m_M^I` of
`IsDiscHJBSolution` violates the `τ`-unscaled infected `L^∞` bound on `(M, N, T) = (1, 2, 10)`. -/
theorem exists_discHJB_violates_linfty_bound_I_of_tau_gt_one :
    ∃ (T β μ ε γ δ : ℝ) (σ c₁ c₂ : SIRCCompartment → ℝ)
      (m : SIRCCompartment → Fin (1 + 1) → Fin 2 → ℝ)
      (α : SIRCCompartment → Fin (1 + 1) → Fin (2 + 1) → ℝ)
      (v : SIRCCompartment → Fin (1 + 1) → Fin 2 → ℝ),
      0 < T ∧ (∀ i : SIRCCompartment, (spaceStep 2) ^ 2 ≤ 4 * timeStep T 1 * (σ i) ^ 2) ∧
      (∀ (i : SIRCCompartment) (k : Fin 1) (r : Fin (2 + 1)),
        timeStep T 1 * |α i k.succ r| ≤ spaceStep 2 / 4) ∧
      (∀ (i : SIRCCompartment) (k : Fin 1), α i k.succ 0 = 0 ∧ α i k.succ (Fin.last 2) = 0) ∧
      IsDiscHJBSolution T β μ ε γ δ σ c₁ c₂ m α v ∧
      gridLinftyNorm (m .I (Fin.last 1)) +
        T * (Finset.univ.sup' Finset.univ_nonempty fun s : Fin 1 ↦
          gridLinftyNorm (discHJBSource T β μ ε γ δ c₁ c₂ m α v .I s)) <
        gridLinftyNorm (v .I (Fin.last 1)) := by
  let σ : SIRCCompartment → ℝ := fun _ ↦ 1
  let m : SIRCCompartment → Fin (1 + 1) → Fin 2 → ℝ :=
    fun i k _ ↦ if i = .I ∧ k = Fin.last 1 then 1 else 0
  let α : SIRCCompartment → Fin (1 + 1) → Fin (2 + 1) → ℝ := 0
  let v := solveDiscHJB 10 0 0 0 0 0 σ 0 0 m α
  have hτ : timeStep 10 1 = 10 := by rw [timeStep_def]; norm_num
  have hh : spaceStep 2 = 1 / 2 := by rw [spaceStep_def]; norm_num
  have hcfl_d : ∀ i : SIRCCompartment, (spaceStep 2) ^ 2 ≤ 4 * timeStep 10 1 * (σ i) ^ 2 := by
    intro i; rw [hτ, hh]; dsimp [σ]; norm_num
  have hcfl_a : ∀ (i : SIRCCompartment) (k : Fin 1) (r : Fin (2 + 1)),
      timeStep 10 1 * |α i k.succ r| ≤ spaceStep 2 / 4 := by
    intro i k r; rw [hτ, hh]; simp only [α, Pi.zero_apply, abs_zero, mul_zero]; positivity
  have hv_sol := isDiscHJBSolution_solveDiscHJB 0 0 0 0 0 0 0 m α (by norm_num) hcfl_d
  refine ⟨10, 0, 0, 0, 0, 0, σ, 0, 0, m, α, v, by norm_num, hcfl_d, hcfl_a,
    fun _ _ ↦ ⟨rfl, rfl⟩, hv_sol, ?_⟩
  have hm_last : m .I (Fin.last 1) = fun _ : Fin 2 ↦ (1 : ℝ) := rfl
  have hv_last : v .I (Fin.last 1) = fun _ : Fin 2 ↦ (10 : ℝ) := by
    unfold v solveDiscHJB; simp only [solveDiscHJBFromTerm_last, ↓reduceIte, hm_last]
    rw [inv_shaydurovA_mulVec_ones (by rw [hτ]; norm_num) (spaceStep_pos 2) (hcfl_d .I)]
    ext; rw [hτ]
  have hsrc0 : ∀ s : Fin 1, discHJBSource 10 0 0 0 0 0 0 0 m α v .I s = 0 := fun s ↦ by
    fin_cases s; ext j; simp [discHJBSource_I, α, m]
  have hnorm_c : ∀ c : ℝ, 0 ≤ c → gridLinftyNorm (fun _ : Fin 2 ↦ c) = c := fun c hc ↦
    le_antisymm ((gridLinftyNorm_le_iff _ hc).mpr fun _ ↦ by rw [abs_of_nonneg hc])
      (by have h0 := abs_le_gridLinftyNorm (fun _ : Fin 2 ↦ c) 0; rwa [abs_of_nonneg hc] at h0)
  have hnorm0 : gridLinftyNorm (0 : Fin 2 → ℝ) = 0 := by rw [gridLinftyNorm_def, norm_zero]
  simp only [hm_last, hv_last, hsrc0, hnorm_c 1 zero_le_one, hnorm_c 10 (by norm_num),
    hnorm0, Finset.sup'_const]; norm_num

/-- General backward time-stepping discrete `L^∞` stability bound: for any grid trajectory `w`
solving `𝔸 w_k = (𝔹_{k+1})ᵀ w_{k+1} + z_k` under the Courant–Friedrichs–Lewy bounds and zero
boundary drift, `‖w_k‖_{∞,h} ≤ ‖w_M‖_{∞,h} + (M - k) τ max_s ‖z_s‖_{∞,h}`. -/
theorem gridLinftyNorm_le_of_backward_step {T σ₀ : ℝ} {M N : ℕ} [NeZero M] [NeZero N]
    (hT : 0 < T) (hcfl_diff : (spaceStep N) ^ 2 ≤ 4 * timeStep T M * σ₀ ^ 2)
    {α : Fin (M + 1) → Fin (N + 1) → ℝ}
    (hcfl_adv : ∀ (k : Fin M) (r : Fin (N + 1)), timeStep T M * |α k.succ r| ≤ spaceStep N / 4)
    (hbc : ∀ k : Fin M, α k.succ 0 = 0 ∧ α k.succ (Fin.last N) = 0)
    {w : Fin (M + 1) → Fin N → ℝ} {z : Fin M → Fin N → ℝ}
    (hstep : ∀ k : Fin M, shaydurovA (timeStep T M) (spaceStep N) σ₀ *ᵥ w k.castSucc =
      (shaydurovB (timeStep T M) (spaceStep N) (α k.succ))ᵀ *ᵥ w k.succ + z k)
    (k : Fin (M + 1)) :
    gridLinftyNorm (w k) ≤ gridLinftyNorm (w (Fin.last M)) +
      ((M - k.1 : ℕ) : ℝ) * timeStep T M *
        (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ gridLinftyNorm (z s)) := by
  let τ := timeStep T M; let h := spaceStep N
  have hτ : 0 < τ := timeStep_pos_of_pos hT
  have hh : 0 < h := spaceStep_pos N
  let Z : ℝ := Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ gridLinftyNorm (z s)
  have hone_step : ∀ s : Fin M, gridLinftyNorm (w s.castSucc) ≤
      gridLinftyNorm (w s.succ) + τ * Z := fun s ↦ by
    have hw_eq := inv_shaydurovA_mulVec_of_eq hT hcfl_diff (hstep s)
    have hA_bd := gridLinftyNorm_inv_shaydurovA_mulVec_le hτ hh hcfl_diff
      ((shaydurovB τ h (α s.succ))ᵀ *ᵥ w s.succ + z s)
    have htri : gridLinftyNorm ((shaydurovB τ h (α s.succ))ᵀ *ᵥ w s.succ + z s) ≤
        gridLinftyNorm ((shaydurovB τ h (α s.succ))ᵀ *ᵥ w s.succ) + gridLinftyNorm (z s) := by
      simpa only [gridLinftyNorm_def] using
        norm_add_le ((shaydurovB τ h (α s.succ))ᵀ *ᵥ w s.succ) (z s)
    have hB_bd := gridLinftyNorm_transpose_shaydurovB_mulVec_le hτ hh (hcfl_adv s)
      (hbc s).1 (hbc s).2 (w s.succ)
    have hz_le : gridLinftyNorm (z s) ≤ Z :=
      Finset.le_sup' (f := fun r : Fin M ↦ gridLinftyNorm (z r)) (Finset.mem_univ s)
    rw [hw_eq]
    calc gridLinftyNorm ((shaydurovA τ h σ₀)⁻¹ *ᵥ ((shaydurovB τ h (α s.succ))ᵀ *ᵥ w s.succ + z s))
        ≤ τ * (gridLinftyNorm ((shaydurovB τ h (α s.succ))ᵀ *ᵥ w s.succ) +
            gridLinftyNorm (z s)) := hA_bd.trans (mul_le_mul_of_nonneg_left htri hτ.le)
      _ ≤ τ * ((1 / τ) * gridLinftyNorm (w s.succ) + Z) :=
          mul_le_mul_of_nonneg_left (add_le_add hB_bd hz_le) hτ.le
      _ = gridLinftyNorm (w s.succ) + τ * Z := by
          rw [mul_add, ← mul_assoc, mul_one_div_cancel hτ.ne', one_mul]
  have hind : ∀ p : ℕ, ∀ r : Fin (M + 1), M - r.1 = p →
      gridLinftyNorm (w r) ≤ gridLinftyNorm (w (Fin.last M)) + (p : ℝ) * τ * Z := by
    intro p; induction p with
    | zero => intro r hr; rw [show r = Fin.last M by ext; simp; omega]; simp
    | succ p ih =>
      intro r hr; let s : Fin M := ⟨r.1, by omega⟩
      have hih := ih s.succ (by simp [s]; omega)
      change gridLinftyNorm (w s.castSucc) ≤ _; push_cast; linarith [hone_step s]
  exact hind (M - k.1) k rfl

private lemma sup_gridLinftyNorm_le_term_add_horizon {T σ₀ : ℝ} {M N : ℕ} [NeZero M] [NeZero N]
    (hT : 0 < T) (hcfl_diff : (spaceStep N) ^ 2 ≤ 4 * timeStep T M * σ₀ ^ 2)
    {α : Fin (M + 1) → Fin (N + 1) → ℝ}
    (hcfl_adv : ∀ (k : Fin M) (r : Fin (N + 1)), timeStep T M * |α k.succ r| ≤ spaceStep N / 4)
    (hbc : ∀ k : Fin M, α k.succ 0 = 0 ∧ α k.succ (Fin.last N) = 0)
    {w : Fin (M + 1) → Fin N → ℝ} {z : Fin M → Fin N → ℝ}
    (hstep : ∀ k : Fin M, shaydurovA (timeStep T M) (spaceStep N) σ₀ *ᵥ w k.castSucc =
      (shaydurovB (timeStep T M) (spaceStep N) (α k.succ))ᵀ *ᵥ w k.succ + z k) :
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (M + 1) ↦ gridLinftyNorm (w k)) ≤
      gridLinftyNorm (w (Fin.last M)) +
        T * (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ gridLinftyNorm (z s)) := by
  let s0 : Fin M := ⟨0, NeZero.pos M⟩
  have hZ : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ gridLinftyNorm (z s) :=
    le_trans (by rw [gridLinftyNorm_def]; exact norm_nonneg _)
      (Finset.le_sup' (f := fun s : Fin M ↦ gridLinftyNorm (z s)) (Finset.mem_univ s0))
  have hτ : 0 < timeStep T M := timeStep_pos_of_pos hT
  have hM_mul : (M : ℝ) * timeStep T M = T := by
    rw [timeStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]
  rw [Finset.sup'_le_iff]; intro k _
  have hle_M : ((M - k.1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M k.1
  have hhor : ((M - k.1 : ℕ) : ℝ) * timeStep T M *
      (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ gridLinftyNorm (z s)) ≤
      T * (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ gridLinftyNorm (z s)) := by
    calc ((M - k.1 : ℕ) : ℝ) * timeStep T M * _
        ≤ ((M : ℝ) * timeStep T M) * _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_M hτ.le) hZ
      _ = T * _ := by rw [hM_mul]
  linarith [gridLinftyNorm_le_of_backward_step hT hcfl_diff hcfl_adv hbc hstep k]

section RepairedBounds

variable {T β μ ε γ δ : ℝ} {M N : ℕ} [NeZero M] [NeZero N] {σ c₁ c₂ : SIRCCompartment → ℝ}
  {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
  {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
  {v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}

/-- Sharp repaired discrete `L^∞` bound for non-infected compartments (`i ≠ .I`) of
`IsDiscHJBSolution` under the Courant–Friedrichs–Lewy conditions and zero boundary drift. -/
theorem IsDiscHJBSolution.sup_gridLinftyNorm_le_of_ne_I
    (hv : IsDiscHJBSolution T β μ ε γ δ σ c₁ c₂ m α v) (hT : 0 < T)
    (hcfl_diff : ∀ l : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ l) ^ 2)
    (hcfl_adv : ∀ (l : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)),
      timeStep T M * |α l k.succ r| ≤ spaceStep N / 4)
    (hbc : ∀ (l : SIRCCompartment) (k : Fin M),
      α l k.succ 0 = 0 ∧ α l k.succ (Fin.last N) = 0)
    {i : SIRCCompartment} (hi : i ≠ .I) :
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (M + 1) ↦ gridLinftyNorm (v i k)) ≤
      T * (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦
        gridLinftyNorm (discHJBSource T β μ ε γ δ c₁ c₂ m α v i s)) := by
  have h := sup_gridLinftyNorm_le_term_add_horizon hT (hcfl_diff i) (hcfl_adv i) (hbc i) (hv.2.2 i)
  rwa [hv.1 i hi, gridLinftyNorm_def, norm_zero, zero_add] at h

/-- Sharp repaired discrete `L^∞` bound for the infected compartment `I` of `IsDiscHJBSolution`,
exhibiting the exact `τ = timeStep T M` terminal factor under Courant–Friedrichs–Lewy and zero
boundary drift conditions. -/
theorem IsDiscHJBSolution.sup_gridLinftyNorm_I_le_tau
    (hv : IsDiscHJBSolution T β μ ε γ δ σ c₁ c₂ m α v) (hT : 0 < T)
    (hcfl_diff : ∀ l : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ l) ^ 2)
    (hcfl_adv : ∀ (l : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)),
      timeStep T M * |α l k.succ r| ≤ spaceStep N / 4)
    (hbc : ∀ (l : SIRCCompartment) (k : Fin M),
      α l k.succ 0 = 0 ∧ α l k.succ (Fin.last N) = 0) :
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (M + 1) ↦ gridLinftyNorm (v .I k)) ≤
      timeStep T M * gridLinftyNorm (m .I (Fin.last M)) +
        T * (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦
          gridLinftyNorm (discHJBSource T β μ ε γ δ c₁ c₂ m α v .I s)) := by
  have hterm : gridLinftyNorm (v .I (Fin.last M)) ≤
      timeStep T M * gridLinftyNorm (m .I (Fin.last M)) := by
    rw [inv_shaydurovA_mulVec_of_eq hT (hcfl_diff .I) hv.2.1]
    exact gridLinftyNorm_inv_shaydurovA_mulVec_le (timeStep_pos_of_pos hT) (spaceStep_pos N)
      (hcfl_diff .I) (m .I (Fin.last M))
  linarith [sup_gridLinftyNorm_le_term_add_horizon hT (hcfl_diff .I) (hcfl_adv .I) (hbc .I)
    (hv.2.2 .I)]

/-- When `timeStep T M ≤ 1`, the infected multiplier of `IsDiscHJBSolution` satisfies the
`τ`-independent discrete `L^∞` bound `‖v^I‖_{∞,h} ≤ ‖m_M^I‖_{∞,h} + T max_s ‖z_s^I‖_{∞,h}`. -/
theorem IsDiscHJBSolution.sup_gridLinftyNorm_I_le_of_timeStep_le_one
    (hv : IsDiscHJBSolution T β μ ε γ δ σ c₁ c₂ m α v) (hT : 0 < T)
    (hτ_le : timeStep T M ≤ 1)
    (hcfl_diff : ∀ l : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ l) ^ 2)
    (hcfl_adv : ∀ (l : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)),
      timeStep T M * |α l k.succ r| ≤ spaceStep N / 4)
    (hbc : ∀ (l : SIRCCompartment) (k : Fin M),
      α l k.succ 0 = 0 ∧ α l k.succ (Fin.last N) = 0) :
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (M + 1) ↦ gridLinftyNorm (v .I k)) ≤
      gridLinftyNorm (m .I (Fin.last M)) +
        T * (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦
          gridLinftyNorm (discHJBSource T β μ ε γ δ c₁ c₂ m α v .I s)) := by
  have hmnn : 0 ≤ gridLinftyNorm (m .I (Fin.last M)) := by
    rw [gridLinftyNorm_def]; exact norm_nonneg _
  linarith [hv.sup_gridLinftyNorm_I_le_tau hT hcfl_diff hcfl_adv hbc,
    mul_le_mul_of_nonneg_right hτ_le hmnn]

/-- Unconditional `τ`-independent discrete `L^∞` bound for the infected compartment `I` of
`IsDiscHJBScaledSolution` across all positive horizons `0 < T` under the Courant–Friedrichs–Lewy
and zero-boundary-drift conditions. -/
theorem IsDiscHJBScaledSolution.sup_gridLinftyNorm_I_le
    (hv : IsDiscHJBScaledSolution T β μ ε γ δ σ c₁ c₂ m α v) (hT : 0 < T)
    (hcfl_diff : ∀ l : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ l) ^ 2)
    (hcfl_adv : ∀ (l : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)),
      timeStep T M * |α l k.succ r| ≤ spaceStep N / 4)
    (hbc : ∀ (l : SIRCCompartment) (k : Fin M),
      α l k.succ 0 = 0 ∧ α l k.succ (Fin.last N) = 0) :
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (M + 1) ↦ gridLinftyNorm (v .I k)) ≤
      gridLinftyNorm (m .I (Fin.last M)) +
        T * (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦
          gridLinftyNorm (discHJBSource T β μ ε γ δ c₁ c₂ m α v .I s)) := by
  have hτ : 0 < timeStep T M := timeStep_pos_of_pos hT
  have hA_eq : shaydurovA (timeStep T M) (spaceStep N) (σ .I) *ᵥ v .I (Fin.last M) =
      (timeStep T M)⁻¹ • m .I (Fin.last M) := by
    simpa only [smul_smul, inv_mul_cancel₀ hτ.ne', one_smul] using
      congrArg ((timeStep T M)⁻¹ • ·) hv.2.1
  have hterm : gridLinftyNorm (v .I (Fin.last M)) ≤ gridLinftyNorm (m .I (Fin.last M)) := by
    rw [inv_shaydurovA_mulVec_of_eq hT (hcfl_diff .I) hA_eq, Matrix.mulVec_smul,
      gridLinftyNorm_def, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hτ).le, ← gridLinftyNorm_def]
    calc (timeStep T M)⁻¹ * gridLinftyNorm
          ((shaydurovA (timeStep T M) (spaceStep N) (σ .I))⁻¹ *ᵥ m .I (Fin.last M))
        ≤ (timeStep T M)⁻¹ * (timeStep T M * gridLinftyNorm (m .I (Fin.last M))) :=
          mul_le_mul_of_nonneg_left (gridLinftyNorm_inv_shaydurovA_mulVec_le hτ (spaceStep_pos N)
            (hcfl_diff .I) (m .I (Fin.last M))) (inv_pos.mpr hτ).le
      _ = gridLinftyNorm (m .I (Fin.last M)) := inv_mul_cancel_left₀ hτ.ne' _
  linarith [sup_gridLinftyNorm_le_term_add_horizon hT (hcfl_diff .I) (hcfl_adv .I) (hbc .I)
    (hv.2.2 .I)]

end RepairedBounds

/-! ### 5. Discrete Control Optimality and Unique Feedback Inversion -/

section ControlOptimality

variable {M N : ℕ}

/-- Discrete interior control optimality condition
`strategyCostDeriv (α_{k+1, r}^i) + (v_{k+1, r + 1/2}^i - v_{k+1, r - 1/2}^i) / h = 0` at
`1 ≤ r < N`. -/
def SatisfiesDiscControlOptimality
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) : Prop :=
  ∀ (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)) (hr0 : 1 ≤ r.1) (hrN : r.1 < N),
    strategyCostDeriv (α i k.succ r) +
      (v i k.succ ⟨r.1, hrN⟩ -
        v i k.succ ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrN⟩) /
        spaceStep N = 0

theorem satisfiesDiscControlOptimality_def
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) :
    SatisfiesDiscControlOptimality α v =
      (∀ (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)) (hr0 : 1 ≤ r.1) (hrN : r.1 < N),
        strategyCostDeriv (α i k.succ r) +
          (v i k.succ ⟨r.1, hrN⟩ -
            v i k.succ ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrN⟩) /
            spaceStep N = 0) := by rfl

@[simp, grind =]
theorem satisfiesDiscControlOptimality_iff
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    {v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ} :
    SatisfiesDiscControlOptimality α v ↔
      ∀ (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)) (hr0 : 1 ≤ r.1) (hrN : r.1 < N),
        strategyCostDeriv (α i k.succ r) +
          (v i k.succ ⟨r.1, hrN⟩ -
            v i k.succ ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrN⟩) /
            spaceStep N = 0 := Iff.rfl

/-- Discrete feedback optimal control on spatial interfaces, inverting `strategyCostDeriv` at
interior interfaces `1 ≤ r < N` and imposing zero boundary drift at `r = 0` and `r = N`. -/
noncomputable def discOptimalControl (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (i : SIRCCompartment) (k : Fin (M + 1)) (r : Fin (N + 1)) : ℝ :=
  if hr : 1 ≤ r.1 ∧ r.1 < N then
    invStrategyCostDeriv (-(v i k ⟨r.1, hr.2⟩ -
      v i k ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr.1 Nat.one_pos) hr.2⟩) / spaceStep N)
  else 0

theorem discOptimalControl_def (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (i : SIRCCompartment) (k : Fin (M + 1)) (r : Fin (N + 1)) :
    discOptimalControl v i k r =
      if hr : 1 ≤ r.1 ∧ r.1 < N then
        invStrategyCostDeriv (-(v i k ⟨r.1, hr.2⟩ -
          v i k ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr.1 Nat.one_pos) hr.2⟩) / spaceStep N)
      else 0 := by rfl

@[simp, grind =]
theorem discOptimalControl_zero_interface (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (i : SIRCCompartment) (k : Fin (M + 1)) :
    discOptimalControl v i k 0 = 0 := by simp [discOptimalControl_def]

@[simp, grind =]
theorem discOptimalControl_last_interface (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (i : SIRCCompartment) (k : Fin (M + 1)) :
    discOptimalControl v i k (Fin.last N) = 0 := by simp [discOptimalControl_def]

@[simp, grind =]
theorem discOptimalControl_zero (i : SIRCCompartment) (k : Fin (M + 1)) (r : Fin (N + 1)) :
    discOptimalControl (0 : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) i k r = 0 := by
  simp [discOptimalControl_def]

/-- For every discrete multiplier trajectory `v`, `discOptimalControl v` satisfies
`SatisfiesDiscControlOptimality`. -/
theorem satisfiesDiscControlOptimality_discOptimalControl
    (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) :
    SatisfiesDiscControlOptimality (discOptimalControl v) v := by
  intro i k r hr0 hrN
  simp only [discOptimalControl_def, hr0, hrN, and_self, ↓reduceDIte,
    strategyCostDeriv_invStrategyCostDeriv]
  ring

/-- Unique interior characterization of `SatisfiesDiscControlOptimality`: any control `α` solving
`SatisfiesDiscControlOptimality α v` coincides with `discOptimalControl v` at `1 ≤ r < N` and
`k.succ`. -/
theorem eq_discOptimalControl_of_satisfiesDiscControlOptimality
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    {v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    (hopt : SatisfiesDiscControlOptimality α v)
    (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)) (hr0 : 1 ≤ r.1) (hrN : r.1 < N) :
    α i k.succ r = discOptimalControl v i k.succ r := by
  have heq := hopt i k r hr0 hrN
  have hval : strategyCostDeriv (α i k.succ r) =
      -(v i k.succ ⟨r.1, hrN⟩ -
          v i k.succ ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrN⟩) /
        spaceStep N := by rw [neg_div]; linarith
  simp only [discOptimalControl_def, hr0, hrN, and_self, ↓reduceDIte, ← hval,
    invStrategyCostDeriv_strategyCostDeriv]

/-- Joint existence, zero boundary drift, and uniqueness for discrete control optimality: for every
discrete multiplier trajectory `v`, `discOptimalControl v` satisfies
`SatisfiesDiscControlOptimality` and vanishes at the boundary interfaces `r = 0` and `r = N` at
every time level, and any control `α` satisfying `SatisfiesDiscControlOptimality α v` and zero
boundary drift coincides with `discOptimalControl v` at every interface `r` for every active step
`k.succ`. -/
theorem existsUnique_discControlOptimality_and_zeroBoundary
    (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) :
    SatisfiesDiscControlOptimality (discOptimalControl v) v ∧
    (∀ (i : SIRCCompartment) (k : Fin (M + 1)),
      discOptimalControl v i k 0 = 0 ∧ discOptimalControl v i k (Fin.last N) = 0) ∧
    ∀ α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ,
      SatisfiesDiscControlOptimality α v →
      (∀ (i : SIRCCompartment) (k : Fin M), α i k.succ 0 = 0 ∧ α i k.succ (Fin.last N) = 0) →
      ∀ (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)),
        α i k.succ r = discOptimalControl v i k.succ r := by
  refine ⟨satisfiesDiscControlOptimality_discOptimalControl v,
    fun i k ↦ ⟨discOptimalControl_zero_interface v i k, discOptimalControl_last_interface v i k⟩,
    fun α hopt hbc i k r ↦ ?_⟩
  by_cases hr0 : r.1 = 0
  · rw [show r = 0 from Fin.ext hr0, (hbc i k).1, discOptimalControl_zero_interface]
  · by_cases hrN : r.1 = N
    · rw [show r = Fin.last N from Fin.ext hrN, (hbc i k).2, discOptimalControl_last_interface]
    · exact eq_discOptimalControl_of_satisfiesDiscControlOptimality hopt i k r
        (by omega) (by omega)

end ControlOptimality

end Papers.arxiv_2112_12313
