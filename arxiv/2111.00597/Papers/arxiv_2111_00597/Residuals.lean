module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saskia Dietze, Martin A. Grepl, "Reduced
   Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations",
   arXiv:2111.00597, https://arxiv.org/abs/2111.00597. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00597.Defs

/-!
# Residuals, Energy Norms, and Fundamental Error-Residual Identities

Defines the state, adjoint, and control residuals (`defi:Residuals`), spatio-temporal energy norms
and standard residual error bounds (`eq:st-energy-norm`–`eq:st-energy-norm-bound`), Galerkin
orthogonality on `Y_N`, and the fundamental error-residual equations (`eq:StateResEq`,
`eq:AdjResEq`, `eq:AdjResEqFinal`) from Section 2.2 of Saskia Dietze and Martin A. Grepl,
*"Reduced Order Model Predictive Control for Parametrized Parabolic Partial Differential
Equations"* (`arXiv:2111.00597v2`, updated `2022-10-25`, compiled source `rb_mpc_arxiv.tex`).

## Main declarations

- `Papers.arxiv_2111_00597.ParabolicOcp.stateResidual`: state residual functional $r_y^k$.
- `Papers.arxiv_2111_00597.ParabolicOcp.adjointResidual`: adjoint residual functional $r_p^k$.
- `Papers.arxiv_2111_00597.ParabolicOcp.controlResidualCoeff`: control residual vector
  $\tilde{r}_u$.
- `Papers.arxiv_2111_00597.ParabolicOcp.stateEnergyNorm`,
  `Papers.arxiv_2111_00597.ParabolicOcp.adjointEnergyNorm`: spatio-temporal energy norms.
- `Papers.arxiv_2111_00597.ParabolicOcp.deltaState`,
  `Papers.arxiv_2111_00597.ParabolicOcp.deltaAdjoint`: standard residual bounds $\Delta_N^{y,k}$
  and $\Delta_N^{p,k}$.
- `Papers.arxiv_2111_00597.ParabolicOcp.stateResidual_error_eq`,
  `Papers.arxiv_2111_00597.ParabolicOcp.adjointResidual_error_eq`,
  `Papers.arxiv_2111_00597.ParabolicOcp.adjointResidual_final_error_eq`,
  `Papers.arxiv_2111_00597.ParabolicOcp.control_variational_error_nonpos`: error-residual
  equations and control optimality monotonicity.

## Source correspondence

- `rb_mpc_arxiv.tex`: Section 2.2 (`defi:Residuals`,
  `eq:st-energy-norm`–`eq:st-energy-norm-bound`).
- `AuxLem_OptErrState_Proof.tex`: `eq:StateResEq`.
- `AuxLem_OptErrAdj_Proof.tex`: `eq:AdjResEq`, `eq:AdjResEqFinal`.
- `OptControlErrBound_Proof.tex`: line 39 monotonicity.

## Formalization Notes

None in the residuals or error-residual equations.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2111_00597

namespace ParabolicOcp

variable {Y H H_D : Type*} {m K : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (S : ParabolicOcp Y H H_D m)

/-! ### 1. Residuals and Energy Norms (`defi:Residuals`, `eq:st-energy-norm`) -/

/-- The state residual functional `r_y^k(·; μ) ∈ StrongDual ℝ Y` (`defi:Residuals`a):
`r_y^k(φ) = b(u_N^k, φ) - a(y_N^k, φ) - (1/τ) m(y_N^k - y_N^{k-1}, φ)`. -/
def stateResidual (y_N : Fin (K + 1) → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m))
    (k : Fin K) : StrongDual ℝ Y :=
  S.controlDual (u_N k) - S.a (y_N k.succ) -
    (1 / S.τ) • S.embed.gelfandDual (S.embed (y_N k.succ - y_N k.castSucc))

theorem stateResidual_def (y_N : Fin (K + 1) → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m))
    (k : Fin K) :
    S.stateResidual y_N u_N k =
      S.controlDual (u_N k) - S.a (y_N k.succ) -
        (1 / S.τ) • S.embed.gelfandDual (S.embed (y_N k.succ - y_N k.castSucc)) := by rfl

@[simp, grind =]
theorem stateResidual_apply (y_N : Fin (K + 1) → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m))
    (k : Fin K) (φ : Y) :
    S.stateResidual y_N u_N k φ =
      S.controlForm (u_N k) φ - S.a (y_N k.succ) φ -
        (1 / S.τ) * S.mass (y_N k.succ - y_N k.castSucc) φ := by
  simp only [stateResidual_def, sub_apply, smul_apply, smul_eq_mul, controlDual_apply,
    ContinuousLinearMap.gelfandDual_apply, ← mass_def]

/-- Galerkin orthogonality of the state residual on `Y_N`: for any reduced state solution
`y_N` and `φ ∈ Y_N`, `r_y^k(φ) = 0`. -/
theorem stateResidual_eq_zero_of_mem {Y_N : Submodule ℝ Y} {y₀ : Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y}
    (hy_N : S.IsReducedStateSolution Y_N y₀ u_N y_N) (k : Fin K) {φ : Y} (hφ : φ ∈ Y_N) :
    S.stateResidual y_N u_N k φ = 0 := by
  rw [stateResidual_apply]
  have h := hy_N.2.2 k φ hφ
  have hτne : S.τ ≠ 0 := S.hτ_pos.ne'
  field_simp [hτne]
  linarith

/-- The adjoint residual functional `r_p^k(·; μ) ∈ StrongDual ℝ Y` (`defi:Residuals`b–c). -/
def adjointResidual (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (k : Fin K) : StrongDual ℝ Y :=
  if hk : k.val + 1 < K then
    S.σ₁ • S.obsDual (y_d k - y_N k.succ) - S.a.flip (p_N k) -
      (1 / S.τ) • S.embed.gelfandDual (S.embed (p_N k - p_N ⟨k.val + 1, hk⟩))
  else
    (S.σ₁ + S.σ₂ / S.τ) • S.obsDual (y_d k - y_N k.succ) - S.a.flip (p_N k) -
      (1 / S.τ) • S.embed.gelfandDual (S.embed (p_N k))

theorem adjointResidual_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (k : Fin K) :
    S.adjointResidual y_d y_N p_N k =
      if hk : k.val + 1 < K then
        S.σ₁ • S.obsDual (y_d k - y_N k.succ) - S.a.flip (p_N k) -
          (1 / S.τ) • S.embed.gelfandDual (S.embed (p_N k - p_N ⟨k.val + 1, hk⟩))
      else
        (S.σ₁ + S.σ₂ / S.τ) • S.obsDual (y_d k - y_N k.succ) - S.a.flip (p_N k) -
          (1 / S.τ) • S.embed.gelfandDual (S.embed (p_N k)) := by rfl

theorem adjointResidual_apply_of_lt (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    {k : Fin K} (hk : k.val + 1 < K) (φ : Y) :
    S.adjointResidual y_d y_N p_N k φ =
      S.σ₁ * S.obsInner (y_d k - y_N k.succ) φ - S.a φ (p_N k) -
        (1 / S.τ) * S.mass φ (p_N k - p_N ⟨k.val + 1, hk⟩) := by
  simp only [adjointResidual_def, hk, ↓reduceDIte, sub_apply, smul_apply, smul_eq_mul,
    obsDual_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.gelfandDual_apply,
    ← mass_def, S.mass_comm _ φ]

theorem adjointResidual_apply_last (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y)
    (p_N : Fin K → Y) (φ : Y) :
    S.adjointResidual y_d y_N p_N (lastStep hK) φ =
      (S.σ₁ + S.σ₂ / S.τ) * S.obsInner (y_d (lastStep hK) - y_N (Fin.last K)) φ -
        S.a φ (p_N (lastStep hK)) - (1 / S.τ) * S.mass φ (p_N (lastStep hK)) := by
  have hnot : ¬ (lastStep hK).val + 1 < K := not_lastStep_add_lt hK
  simp only [adjointResidual_def, hnot, ↓reduceDIte, sub_apply, smul_apply, smul_eq_mul,
    obsDual_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.gelfandDual_apply,
    lastStep_succ, ← mass_def, S.mass_comm _ φ]

/-- Galerkin orthogonality of the adjoint residual on `Y_N`. -/
theorem adjointResidual_eq_zero_of_mem {Y_N : Submodule ℝ Y} {hK : 0 < K} {y_d : Fin K → Y}
    {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    (hp_N : S.IsReducedAdjointSolution Y_N hK y_d y_N p_N) (k : Fin K) {φ : Y} (hφ : φ ∈ Y_N) :
    S.adjointResidual y_d y_N p_N k φ = 0 := by
  have hτne : S.τ ≠ 0 := S.hτ_pos.ne'
  by_cases hk : k.val + 1 < K
  · rw [S.adjointResidual_apply_of_lt _ _ _ hk]
    have h := hp_N.2.1 k hk φ hφ
    field_simp [hτne]
    linarith
  · have hk_eq : k = lastStep hK := by
      ext; simp only [lastStep_val]; omega
    subst hk_eq
    rw [S.adjointResidual_apply_last hK]
    have h := hp_N.2.2 φ hφ
    field_simp [hτne]
    linarith

/-- The control residual vector `r̃_u = λ (u_N - u_d) - B⋆ p_N` (`defi:Residuals`d and
`prop:OptCostInitErrBound`). -/
def controlResidualCoeff (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    Fin K → EuclideanSpace ℝ (Fin m) :=
  S.lam • (u_N - u_d) - S.controlAdjoint p_N

theorem controlResidualCoeff_def (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.controlResidualCoeff u_d p_N u_N = S.lam • (u_N - u_d) - S.controlAdjoint p_N := by rfl

@[simp, grind =]
theorem controlResidualCoeff_apply (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) (i : Fin m) :
    S.controlResidualCoeff u_d p_N u_N k i =
      S.lam * (u_N k i - u_d k i) - S.b i (p_N k) := by
  simp [controlResidualCoeff_def]

/-- Squared state energy norm `⫼v^k⫼_y² = m(v^k, v^k) + τ ∑_{k'=1}^k a(v^{k'}, v^{k'})`
(`eq:st-energy-norm` left), indexed at `k : Fin K` (representing step `k + 1`). -/
def stateEnergyNormSq (v : Fin (K + 1) → Y) (k : Fin K) : ℝ :=
  S.mass (v k.succ) (v k.succ) +
    S.τ * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), S.a (v j.succ) (v j.succ)

theorem stateEnergyNormSq_def (v : Fin (K + 1) → Y) (k : Fin K) :
    S.stateEnergyNormSq v k =
      S.mass (v k.succ) (v k.succ) +
        S.τ * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), S.a (v j.succ) (v j.succ) := by rfl

theorem stateEnergyNormSq_last (hK : 0 < K) (v : Fin (K + 1) → Y) :
    S.stateEnergyNormSq v (lastStep hK) =
      S.mass (v (Fin.last K)) (v (Fin.last K)) +
        S.τ * ∑ j : Fin K, S.a (v j.succ) (v j.succ) := by
  rw [stateEnergyNormSq_def, lastStep_succ]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  change j.val ≤ (lastStep hK).val
  rw [lastStep_val]
  exact Nat.le_sub_one_of_lt j.isLt

theorem stateEnergyNormSq_nonneg (v : Fin (K + 1) → Y) (k : Fin K) :
    0 ≤ S.stateEnergyNormSq v k := by
  rw [stateEnergyNormSq_def]
  have hm := S.mass_self_nonneg (v k.succ)
  have ha : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), S.a (v j.succ) (v j.succ) :=
    Finset.sum_nonneg fun j _ ↦ S.isCoercive_a.apply_self_nonneg (v j.succ)
  have hτ := S.hτ_pos.le
  positivity

/-- State energy norm `⫼v^k⫼_y = √(⫼v^k⫼_y²)` (`eq:st-energy-norm` left). -/
def stateEnergyNorm (v : Fin (K + 1) → Y) (k : Fin K) : ℝ :=
  Real.sqrt (S.stateEnergyNormSq v k)

theorem stateEnergyNorm_def (v : Fin (K + 1) → Y) (k : Fin K) :
    S.stateEnergyNorm v k = Real.sqrt (S.stateEnergyNormSq v k) := by rfl

theorem stateEnergyNorm_nonneg (v : Fin (K + 1) → Y) (k : Fin K) :
    0 ≤ S.stateEnergyNorm v k :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem stateEnergyNorm_sq (v : Fin (K + 1) → Y) (k : Fin K) :
    S.stateEnergyNorm v k ^ 2 = S.stateEnergyNormSq v k :=
  Real.sq_sqrt (S.stateEnergyNormSq_nonneg v k)

/-- Squared adjoint energy norm `⫼v^k⫼_p² = m(v^k, v^k) + τ ∑_{k'=k}^K a(v^{k'}, v^{k'})`
(`eq:st-energy-norm` right). -/
def adjointEnergyNormSq (v : Fin K → Y) (k : Fin K) : ℝ :=
  S.mass (v k) (v k) +
    S.τ * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), S.a (v j) (v j)

theorem adjointEnergyNormSq_def (v : Fin K → Y) (k : Fin K) :
    S.adjointEnergyNormSq v k =
      S.mass (v k) (v k) +
        S.τ * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), S.a (v j) (v j) := by rfl

theorem adjointEnergyNormSq_zero (hK : 0 < K) (v : Fin K → Y) :
    S.adjointEnergyNormSq v ⟨0, hK⟩ =
      S.mass (v ⟨0, hK⟩) (v ⟨0, hK⟩) + S.τ * ∑ j : Fin K, S.a (v j) (v j) := by
  rw [adjointEnergyNormSq_def]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Nat.zero_le _

theorem adjointEnergyNormSq_nonneg (v : Fin K → Y) (k : Fin K) :
    0 ≤ S.adjointEnergyNormSq v k := by
  rw [adjointEnergyNormSq_def]
  have hm := S.mass_self_nonneg (v k)
  have ha : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), S.a (v j) (v j) :=
    Finset.sum_nonneg fun j _ ↦ S.isCoercive_a.apply_self_nonneg (v j)
  have hτ := S.hτ_pos.le
  positivity

/-- Adjoint energy norm `⫼v^k⫼_p = √(⫼v^k⫼_p²)` (`eq:st-energy-norm` right). -/
def adjointEnergyNorm (v : Fin K → Y) (k : Fin K) : ℝ :=
  Real.sqrt (S.adjointEnergyNormSq v k)

theorem adjointEnergyNorm_def (v : Fin K → Y) (k : Fin K) :
    S.adjointEnergyNorm v k = Real.sqrt (S.adjointEnergyNormSq v k) := by rfl

theorem adjointEnergyNorm_nonneg (v : Fin K → Y) (k : Fin K) :
    0 ≤ S.adjointEnergyNorm v k :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem adjointEnergyNorm_sq (v : Fin K → Y) (k : Fin K) :
    S.adjointEnergyNorm v k ^ 2 = S.adjointEnergyNormSq v k :=
  Real.sq_sqrt (S.adjointEnergyNormSq_nonneg v k)

/-- Standard spatio-temporal state residual bound
`Δ_N^{y,k}(μ) = √((τ / α_LB) ∑_{k'=1}^k ‖r_y^{k'}‖_{Y'}²)` (`eq:st-energy-norm-bound` left). -/
def deltaState (y_N : Fin (K + 1) → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m))
    (k : Fin K) : ℝ :=
  Real.sqrt ((S.τ / S.αLB) *
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ‖S.stateResidual y_N u_N j‖ ^ 2)

theorem deltaState_def (y_N : Fin (K + 1) → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m))
    (k : Fin K) :
    S.deltaState y_N u_N k =
      Real.sqrt ((S.τ / S.αLB) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ‖S.stateResidual y_N u_N j‖ ^ 2) := by
  rfl

theorem deltaState_nonneg (y_N : Fin (K + 1) → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m))
    (k : Fin K) : 0 ≤ S.deltaState y_N u_N k :=
  Real.sqrt_nonneg _

theorem deltaState_last (hK : 0 < K) (y_N : Fin (K + 1) → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.deltaState y_N u_N (lastStep hK) =
      Real.sqrt ((S.τ / S.αLB) * ∑ j : Fin K, ‖S.stateResidual y_N u_N j‖ ^ 2) := by
  rw [deltaState_def]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  change j.val ≤ (lastStep hK).val
  rw [lastStep_val]
  exact Nat.le_sub_one_of_lt j.isLt

/-- Standard spatio-temporal adjoint residual bound
`Δ_N^{p,k}(μ) = √((τ / α_LB) ∑_{k'=k}^K ‖r_p^{k'}‖_{Y'}²)` (`eq:st-energy-norm-bound` right). -/
def deltaAdjoint (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (k : Fin K) : ℝ :=
  Real.sqrt ((S.τ / S.αLB) *
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖S.adjointResidual y_d y_N p_N j‖ ^ 2)

theorem deltaAdjoint_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (k : Fin K) :
    S.deltaAdjoint y_d y_N p_N k =
      Real.sqrt ((S.τ / S.αLB) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          ‖S.adjointResidual y_d y_N p_N j‖ ^ 2) := by rfl

theorem deltaAdjoint_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (k : Fin K) : 0 ≤ S.deltaAdjoint y_d y_N p_N k :=
  Real.sqrt_nonneg _

theorem deltaAdjoint_zero (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y)
    (p_N : Fin K → Y) :
    S.deltaAdjoint y_d y_N p_N ⟨0, hK⟩ =
      Real.sqrt ((S.τ / S.αLB) * ∑ j : Fin K, ‖S.adjointResidual y_d y_N p_N j‖ ^ 2) := by
  rw [deltaAdjoint_def]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Nat.zero_le _

/-! ### 2. Fundamental Error-Residual Equations -/

/-- State error-residual equation (`eq:StateResEq`):
`m(e_y^k - e_y^{k-1}, φ) + τ a(e_y^k, φ) - τ b(e_u^k, φ) = τ r_y^k(φ)`. -/
theorem stateResidual_error_eq {y₀ : Y}
    {u u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    {y y_N : Fin (K + 1) → Y}
    (hy : S.IsStateSolution y₀ u y) (k : Fin K) (φ : Y) :
    S.mass ((y k.succ - y_N k.succ) - (y k.castSucc - y_N k.castSucc)) φ +
      S.τ * S.a (y k.succ - y_N k.succ) φ - S.τ * S.controlForm (u k - u_N k) φ =
      S.τ * S.stateResidual y_N u_N k φ := by
  have h1 := hy.2 k φ
  have hsub : (y k.succ - y_N k.succ) - (y k.castSucc - y_N k.castSucc) =
      (y k.succ - y k.castSucc) - (y_N k.succ - y_N k.castSucc) := by abel
  rw [hsub, S.mass_sub_left, map_sub, sub_apply, S.controlForm_sub_left, S.stateResidual_apply]
  have hτne : S.τ ≠ 0 := S.hτ_pos.ne'
  field_simp [hτne]
  simp only [mul_sub]
  linarith

/-- Interior adjoint error-residual equation (`eq:AdjResEq`):
for `k < K - 1`, `m(φ, e_p^k - e_p^{k+1}) + τ a(φ, e_p^k) + τ σ₁ (e_y^k, φ)_D = τ r_p^k(φ)`. -/
theorem adjointResidual_error_eq {hK : 0 < K} {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (hp : S.IsAdjointSolution hK y_d y p) {k : Fin K} (hk : k.val + 1 < K) (φ : Y) :
    S.mass φ ((p k - p_N k) - (p ⟨k.val + 1, hk⟩ - p_N ⟨k.val + 1, hk⟩)) +
      S.τ * S.a φ (p k - p_N k) + S.τ * S.σ₁ * S.obsInner (y k.succ - y_N k.succ) φ =
      S.τ * S.adjointResidual y_d y_N p_N k φ := by
  have h1 := hp.1 k hk φ
  have hsub : (p k - p_N k) - (p ⟨k.val + 1, hk⟩ - p_N ⟨k.val + 1, hk⟩) =
      (p k - p ⟨k.val + 1, hk⟩) - (p_N k - p_N ⟨k.val + 1, hk⟩) := by abel
  have hobs_sub : S.obsInner (y_d k - y_N k.succ) φ - S.obsInner (y_d k - y k.succ) φ =
      S.obsInner (y k.succ - y_N k.succ) φ := by
    simp only [obsInner_def, map_sub, inner_sub_left]; ring
  rw [hsub, S.mass_sub_right, map_sub, S.adjointResidual_apply_of_lt _ _ _ hk]
  have hτne : S.τ ≠ 0 := S.hτ_pos.ne'
  field_simp [hτne]
  have hobs' :
      S.τ * (S.σ₁ * S.obsInner (y k.succ - y_N k.succ) φ) =
        S.τ * S.σ₁ * S.obsInner (y_d k - y_N k.succ) φ -
          S.τ * S.σ₁ * S.obsInner (y_d k - y k.succ) φ := by
    rw [← hobs_sub]; ring
  simp only [mul_sub, ← mul_assoc]
  linarith

/-- Final-step adjoint error-residual equation (`eq:AdjResEqFinal`):
`m(φ, e_p^K) + τ a(φ, e_p^K) + (τ σ₁ + σ₂) (e_y^K, φ)_D = τ r_p^K(φ)`. -/
theorem adjointResidual_final_error_eq {hK : 0 < K} {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (hp : S.IsAdjointSolution hK y_d y p) (φ : Y) :
    S.mass φ (p (lastStep hK) - p_N (lastStep hK)) +
      S.τ * S.a φ (p (lastStep hK) - p_N (lastStep hK)) +
      (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y (Fin.last K) - y_N (Fin.last K)) φ =
      S.τ * S.adjointResidual y_d y_N p_N (lastStep hK) φ := by
  have h1 := hp.2 φ
  have hobs_sub :
      S.obsInner (y_d (lastStep hK) - y_N (Fin.last K)) φ -
        S.obsInner (y_d (lastStep hK) - y (Fin.last K)) φ =
      S.obsInner (y (Fin.last K) - y_N (Fin.last K)) φ := by
    simp only [obsInner_def, map_sub, inner_sub_left]; ring
  rw [S.mass_sub_right, map_sub, S.adjointResidual_apply_last hK]
  have hτne : S.τ ≠ 0 := S.hτ_pos.ne'
  field_simp [hτne]
  have hobs' :
      S.τ * (S.σ₁ * S.obsInner (y (Fin.last K) - y_N (Fin.last K)) φ) +
        S.σ₂ * S.obsInner (y (Fin.last K) - y_N (Fin.last K)) φ =
        (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y_d (lastStep hK) - y_N (Fin.last K)) φ -
          (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y_d (lastStep hK) - y (Fin.last K)) φ := by
    rw [← hobs_sub]; ring
  simp only [add_mul, mul_sub]
  simp only [← mul_assoc] at hobs' ⊢
  linarith

/-- Monotonicity of the truth and reduced control optimality inequalities:
`(λ e_u - B⋆ e_p, e_u)_U ≤ 0` whenever both `u*` and `u_N*` satisfy the optimality inequality
over the same admissible set `U_ad` (used in `OptControlErrBound_Proof.tex`, line 39). -/
theorem control_variational_error_nonpos {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {p p_N : Fin K → Y}
    {u u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    (hu : S.IsControlOptimal U_ad u_d p u) (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) :
    controlInner S.τ (S.lam • (u - u_N) - S.controlAdjoint (p - p_N)) (u - u_N) ≤ 0 := by
  have h1 := hu.2 u_N hu_N.1
  have h2 := hu_N.2 u hu.1
  have hlin : S.controlAdjoint (p - p_N) = S.controlAdjoint p - S.controlAdjoint p_N :=
    S.controlAdjoint_sub p p_N
  have hneg : u_N - u = -(u - u_N) := by abel
  rw [hneg, controlInner_neg_right] at h1
  have hsum :
      controlInner S.τ (S.lam • (u - u_N) - S.controlAdjoint (p - p_N)) (u - u_N) =
      controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (u - u_N) -
        controlInner S.τ (S.lam • (u_N - u_d) - S.controlAdjoint p_N) (u - u_N) := by
    rw [hlin, ← controlInner_sub_left]
    congr 1
    funext k; ext i
    simp [controlAdjoint_apply]
    ring
  linarith

end ParabolicOcp

end Papers.arxiv_2111_00597
