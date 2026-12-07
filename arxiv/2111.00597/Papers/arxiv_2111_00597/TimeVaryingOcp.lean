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

public import Papers.arxiv_2111_00597.CostErrorBounds

/-!
# Time-Varying Coercive Discrete Parabolic Optimal Control Problem

Formalizes the time-discrete coercive parabolic optimal control problem with step-dependent cost
weights `0 ≤ σ₁Step k ≤ σ₁_max` and `0 < lam_min ≤ lamStep k` (`(\hat{P})` and `(\hat{P}_N)` in
Section 4.2, lines 1210–1246 of `rb_mpc_arxiv.tex`) of Saskia Dietze and Martin A. Grepl,
*"Reduced Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations"*
(`arXiv:2111.00597v2`, updated `2022-10-25`), under standard Lean axioms:

- `TimeVaryingParabolicOcp`: bundles a coercive `base : ParabolicOcp Y H H_D m` (recording the
  extremal weights `σ₁_max = base.σ₁`, `σ₂ = base.σ₂`, `lam_min = base.lam` and sharing the
  forward state equation theory) with step-varying weights `σ₁Step` and `lamStep`.
- Time-varying cost functional `tvCostFunctional`, optimality predicates (`IsTvAdjointSolution`,
  `IsTvControlOptimal`, `IsTvOptimalityTriple`, `IsReducedTvAdjointSolution`,
  `IsReducedTvOptimalityTriple`), and residuals (`tvAdjointResidual`, `tvControlResidualCoeff`).
- Truth and reduced backward adjoint solvers (`tvAdjointTrajectory`, `reducedTvAdjointTrajectory`),
  KKT necessity and sufficiency (`isMinOn_tvCostFunctional_iff`,
  `isMinOn_reducedTvCostFunctional_iff`), and existence and uniqueness of truth and reduced
  optimality triples (`existsUnique_tvOptimalityTriple`, `existsUnique_reducedTvOptimalityTriple`,
  `tvOptimalTriple`, `tvOptimalValue`, `reducedTvOptimalTriple`, `reducedTvOptimalValue`).
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2111_00597

/-- Time-varying coercive discrete parabolic optimal control problem (`(\hat{P})` in Section 4.2),
wrapping a coercive `base : ParabolicOcp Y H H_D m` whose weights store the horizon bounds
`σ₁_max = base.σ₁`, `σ₂ = base.σ₂`, and `lam_min = base.lam` (eq. (81), lines 1214–1216), together
with step-dependent distributed observation weights `0 ≤ σ₁Step k ≤ base.σ₁` and control
regularization weights `base.lam ≤ lamStep k` for `k : Fin K`. -/
structure TimeVaryingParabolicOcp (Y H H_D : Type*) (m K : ℕ)
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D] where
  /-- Underlying coercive spatial problem and extremal cost bounds
  (`σ₁_max = base.σ₁`, `σ₂ = base.σ₂`, `lam_min = base.lam`). -/
  base : ParabolicOcp Y H H_D m
  /-- Step-dependent distributed state cost weight `\hat{σ}_1^k` (`k : Fin K`). -/
  σ₁Step : Fin K → ℝ
  /-- Nonnegativity `0 ≤ σ₁Step k` for all `k : Fin K`. -/
  hσ₁_step_nonneg : ∀ k : Fin K, 0 ≤ σ₁Step k
  /-- Uniform upper bound `σ₁Step k ≤ base.σ₁` (`\hat{σ}_1^k ≤ \hat{σ}_{1,\max}`). -/
  hσ₁_step_le : ∀ k : Fin K, σ₁Step k ≤ base.σ₁
  /-- Step-dependent control regularization weight `\hat{λ}^k` (`k : Fin K`). -/
  lamStep : Fin K → ℝ
  /-- Uniform positive lower bound `base.lam ≤ lamStep k` (`\hat{λ}_{\min} ≤ \hat{λ}^k`). -/
  hlam_step_ge : ∀ k : Fin K, base.lam ≤ lamStep k

namespace TimeVaryingParabolicOcp

section Helpers

private lemma two_mul_tau_le_sq {τ α a b x : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) (hx : x ≤ a * b) :
    2 * τ * x ≤ (2 * τ / α) * a ^ 2 + (τ * α * b ^ 2) / 2 := by
  have h1 : 2 * τ * x ≤ 2 * τ * (a * b) := mul_le_mul_of_nonneg_left hx (by positivity)
  have h2 : (2 * τ / α) * a ^ 2 + (τ * α * b ^ 2) / 2 - 2 * τ * (a * b) =
      (τ * α / 2) * (2 / α * a - b) ^ 2 := by field_simp [hα.ne']; ring
  linarith [mul_nonneg (by positivity : 0 ≤ τ * α / 2) (sq_nonneg (2 / α * a - b))]

private lemma filter_zero_le {K : ℕ} (hK : 0 < K) :
    Finset.univ.filter (fun j : Fin K ↦ (⟨0, hK⟩ : Fin K) ≤ j) = Finset.univ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
  exact Nat.zero_le _

private lemma sum_filter_ite_last {K : ℕ} (hK : 0 < K) (k : Fin K) (c : ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
      (if j.val + 1 < K then (0 : ℝ) else c) = c := by
  rw [Finset.sum_eq_single ⟨K - 1, Nat.sub_lt hK one_pos⟩]
  · simp [show ¬ K - 1 + 1 < K by omega]
  · intro j _ hj; have := Fin.val_ne_of_ne hj; dsimp at this; simp [show j.val + 1 < K by omega]
  · intro hm; exact absurd (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt)⟩) hm

end Helpers

variable {Y H H_D : Type*} {m K : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (T : TimeVaryingParabolicOcp Y H H_D m K)

theorem hlam_step_pos (k : Fin K) : 0 < T.lamStep k := by
  exact T.base.hlam_pos.trans_le (T.hlam_step_ge k)

theorem hlam_step_nonneg (k : Fin K) : 0 ≤ T.lamStep k := by
  exact (T.hlam_step_pos k).le

/-! ### 1. Cost Functional, Optimality System, and Residuals -/

/-- Stepwise control scaling `(Λ v)^k = lamStep k • v^k`. -/
def tvLamSmul (v : Fin K → EuclideanSpace ℝ (Fin m)) : Fin K → EuclideanSpace ℝ (Fin m) :=
  fun k ↦ T.lamStep k • v k

theorem tvLamSmul_def (v : Fin K → EuclideanSpace ℝ (Fin m)) :
    T.tvLamSmul v = fun k ↦ T.lamStep k • v k := by rfl

@[simp, grind =]
theorem tvLamSmul_apply (v : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    T.tvLamSmul v k = T.lamStep k • v k := by rfl

/-- Time-varying finite-horizon discretized cost functional `\hat{J}(y, u; μ)`:
`(τ/2) ∑_{k=1}^K \hat{σ}_1^k |y^k - y_d^k|_D² + (\hat{σ}_2/2) |y^K - y_d^K|_D² +
(τ/2) ∑_{k=1}^K \hat{λ}^k ‖u^k - u_d^k‖²`. -/
def tvCostFunctional (hK : 0 < K)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (T.base.τ / 2) * ∑ k : Fin K,
      T.σ₁Step k * T.base.obsInner (y k.succ - y_d k) (y k.succ - y_d k) +
    (T.base.σ₂ / 2) * T.base.obsInner (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
      (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK)) +
    (T.base.τ / 2) * ∑ k : Fin K, T.lamStep k * ‖u k - u_d k‖ ^ 2

theorem tvCostFunctional_def (hK : 0 < K)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    T.tvCostFunctional hK y_d u_d y u =
      (T.base.τ / 2) * ∑ k : Fin K,
          T.σ₁Step k * T.base.obsInner (y k.succ - y_d k) (y k.succ - y_d k) +
        (T.base.σ₂ / 2) * T.base.obsInner (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
          (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK)) +
        (T.base.τ / 2) * ∑ k : Fin K, T.lamStep k * ‖u k - u_d k‖ ^ 2 := by rfl

theorem tvCostFunctional_nonneg (hK : 0 < K)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ T.tvCostFunctional hK y_d u_d y u := by
  rw [tvCostFunctional_def]
  have h1 : 0 ≤ ∑ k : Fin K,
      T.σ₁Step k * T.base.obsInner (y k.succ - y_d k) (y k.succ - y_d k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (T.hσ₁_step_nonneg k) (T.base.obsInner_self_nonneg _)
  have h2 := T.base.obsInner_self_nonneg (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
  have h3 : 0 ≤ ∑ k : Fin K, T.lamStep k * ‖u k - u_d k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (T.hlam_step_nonneg k) (sq_nonneg _)
  have hτ := T.base.hτ_pos.le; have hσ₂ := T.base.hσ₂_nonneg
  positivity

/-- Truth time-varying discrete adjoint equation (`eq:TransformedOCPSystem`c–d discretized). -/
def IsTvAdjointSolution (hK : 0 < K) (y_d : Fin K → Y)
    (y : Fin (K + 1) → Y) (p : Fin K → Y) : Prop :=
  (∀ (k : Fin K) (hk : k.val + 1 < K) (φ : Y),
    T.base.mass φ (p k - p ⟨k.val + 1, hk⟩) + T.base.τ * T.base.a φ (p k) =
      T.base.τ * T.σ₁Step k * T.base.obsInner (y_d k - y k.succ) φ) ∧
  (∀ φ : Y,
    T.base.mass φ (p (ParabolicOcp.lastStep hK)) +
        T.base.τ * T.base.a φ (p (ParabolicOcp.lastStep hK)) =
      (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
        T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y (Fin.last K)) φ)

theorem isTvAdjointSolution_iff (hK : 0 < K) (y_d : Fin K → Y)
    (y : Fin (K + 1) → Y) (p : Fin K → Y) :
    T.IsTvAdjointSolution hK y_d y p ↔
      (∀ (k : Fin K) (hk : k.val + 1 < K) (φ : Y),
        T.base.mass φ (p k - p ⟨k.val + 1, hk⟩) + T.base.τ * T.base.a φ (p k) =
          T.base.τ * T.σ₁Step k * T.base.obsInner (y_d k - y k.succ) φ) ∧
      (∀ φ : Y,
        T.base.mass φ (p (ParabolicOcp.lastStep hK)) +
            T.base.τ * T.base.a φ (p (ParabolicOcp.lastStep hK)) =
          (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
            T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y (Fin.last K)) φ) := by
  exact Iff.rfl

/-- Time-varying control optimality variational inequality
`(\hat{λ}(u - u_d) - B⋆ p, ψ - u)_U ≥ 0` for all `ψ ∈ U_ad`. -/
def IsTvControlOptimal (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (p : Fin K → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) : Prop :=
  u ∈ U_ad ∧
    ∀ ψ ∈ U_ad,
      0 ≤ controlInner T.base.τ (T.tvLamSmul (u - u_d) - T.base.controlAdjoint p) (ψ - u)

theorem isTvControlOptimal_iff (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (p : Fin K → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    T.IsTvControlOptimal U_ad u_d p u ↔
      u ∈ U_ad ∧
        ∀ ψ ∈ U_ad,
          0 ≤ controlInner T.base.τ (T.tvLamSmul (u - u_d) - T.base.controlAdjoint p) (ψ - u) := by
  exact Iff.rfl

/-- Truth first-order optimality triple `(ŷ*, p̂*, û*)` for `(\hat{P})`. -/
def IsTvOptimalityTriple (hK : 0 < K) (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (p : Fin K → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) : Prop :=
  T.base.IsStateSolution y₀ u y ∧
  T.IsTvAdjointSolution hK y_d y p ∧
  T.IsTvControlOptimal U_ad u_d p u

theorem isTvOptimalityTriple_iff (hK : 0 < K) (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (p : Fin K → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u ↔
      T.base.IsStateSolution y₀ u y ∧
        T.IsTvAdjointSolution hK y_d y p ∧
        T.IsTvControlOptimal U_ad u_d p u := by exact Iff.rfl

/-- Reduced basis time-varying discrete adjoint equation on `Y_N ≤ Y`. -/
def IsReducedTvAdjointSolution (Y_N : Submodule ℝ Y) (hK : 0 < K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) : Prop :=
  (∀ k : Fin K, p_N k ∈ Y_N) ∧
  (∀ (k : Fin K) (hk : k.val + 1 < K) (φ : Y), φ ∈ Y_N →
    T.base.mass φ (p_N k - p_N ⟨k.val + 1, hk⟩) + T.base.τ * T.base.a φ (p_N k) =
      T.base.τ * T.σ₁Step k * T.base.obsInner (y_d k - y_N k.succ) φ) ∧
  (∀ φ ∈ Y_N,
    T.base.mass φ (p_N (ParabolicOcp.lastStep hK)) +
        T.base.τ * T.base.a φ (p_N (ParabolicOcp.lastStep hK)) =
      (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
        T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y_N (Fin.last K)) φ)

theorem isReducedTvAdjointSolution_iff (Y_N : Submodule ℝ Y) (hK : 0 < K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    T.IsReducedTvAdjointSolution Y_N hK y_d y_N p_N ↔
      (∀ k : Fin K, p_N k ∈ Y_N) ∧
      (∀ (k : Fin K) (hk : k.val + 1 < K) (φ : Y), φ ∈ Y_N →
        T.base.mass φ (p_N k - p_N ⟨k.val + 1, hk⟩) + T.base.τ * T.base.a φ (p_N k) =
          T.base.τ * T.σ₁Step k * T.base.obsInner (y_d k - y_N k.succ) φ) ∧
      (∀ φ ∈ Y_N,
        T.base.mass φ (p_N (ParabolicOcp.lastStep hK)) +
            T.base.τ * T.base.a φ (p_N (ParabolicOcp.lastStep hK)) =
          (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
            T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y_N (Fin.last K)) φ) := by
  exact Iff.rfl

/-- Reduced basis first-order optimality triple `(ŷ_N*, p̂_N*, û_N*)` for `(\hat{P}_N)`. -/
def IsReducedTvOptimalityTriple (Y_N : Submodule ℝ Y) (hK : 0 < K)
    (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : Prop :=
  T.base.IsReducedStateSolution Y_N y₀ u_N y_N ∧
  T.IsReducedTvAdjointSolution Y_N hK y_d y_N p_N ∧
  T.IsTvControlOptimal U_ad u_d p_N u_N

theorem isReducedTvOptimalityTriple_iff (Y_N : Submodule ℝ Y) (hK : 0 < K)
    (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    T.IsReducedTvOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N ↔
      T.base.IsReducedStateSolution Y_N y₀ u_N y_N ∧
        T.IsReducedTvAdjointSolution Y_N hK y_d y_N p_N ∧
        T.IsTvControlOptimal U_ad u_d p_N u_N := by exact Iff.rfl

/-- Time-varying adjoint residual functional `\hat{r}_p^k ∈ StrongDual ℝ Y` (eq. (86), line 1243).
-/
def tvAdjointResidual (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (k : Fin K) : StrongDual ℝ Y :=
  if hk : k.val + 1 < K then
    T.σ₁Step k • T.base.obsDual (y_d k - y_N k.succ) - T.base.a.flip (p_N k) -
      (1 / T.base.τ) • T.base.embed.gelfandDual (T.base.embed (p_N k - p_N ⟨k.val + 1, hk⟩))
  else
    (T.σ₁Step k + T.base.σ₂ / T.base.τ) • T.base.obsDual (y_d k - y_N k.succ) -
      T.base.a.flip (p_N k) - (1 / T.base.τ) • T.base.embed.gelfandDual (T.base.embed (p_N k))

theorem tvAdjointResidual_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (k : Fin K) :
    T.tvAdjointResidual y_d y_N p_N k =
      if hk : k.val + 1 < K then
        T.σ₁Step k • T.base.obsDual (y_d k - y_N k.succ) - T.base.a.flip (p_N k) -
          (1 / T.base.τ) • T.base.embed.gelfandDual (T.base.embed (p_N k - p_N ⟨k.val + 1, hk⟩))
      else
        (T.σ₁Step k + T.base.σ₂ / T.base.τ) • T.base.obsDual (y_d k - y_N k.succ) -
          T.base.a.flip (p_N k) -
          (1 / T.base.τ) • T.base.embed.gelfandDual (T.base.embed (p_N k)) := by rfl

theorem tvAdjointResidual_apply_of_lt (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    {k : Fin K} (hk : k.val + 1 < K) (φ : Y) :
    T.tvAdjointResidual y_d y_N p_N k φ =
      T.σ₁Step k * T.base.obsInner (y_d k - y_N k.succ) φ - T.base.a φ (p_N k) -
        (1 / T.base.τ) * T.base.mass φ (p_N k - p_N ⟨k.val + 1, hk⟩) := by
  simp only [tvAdjointResidual_def, hk, ↓reduceDIte, sub_apply, smul_apply, smul_eq_mul,
    ParabolicOcp.obsDual_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.gelfandDual_apply, ← ParabolicOcp.mass_def, T.base.mass_comm _ φ]

theorem tvAdjointResidual_apply_last (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y)
    (p_N : Fin K → Y) (φ : Y) :
    T.tvAdjointResidual y_d y_N p_N (ParabolicOcp.lastStep hK) φ =
      (T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂ / T.base.τ) *
          T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y_N (Fin.last K)) φ -
        T.base.a φ (p_N (ParabolicOcp.lastStep hK)) -
        (1 / T.base.τ) * T.base.mass φ (p_N (ParabolicOcp.lastStep hK)) := by
  have hnot : ¬ (ParabolicOcp.lastStep hK).val + 1 < K := ParabolicOcp.not_lastStep_add_lt hK
  simp only [tvAdjointResidual_def, hnot, ↓reduceDIte, sub_apply, smul_apply, smul_eq_mul,
    ParabolicOcp.obsDual_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.gelfandDual_apply, ParabolicOcp.lastStep_succ, ← ParabolicOcp.mass_def,
    T.base.mass_comm _ φ]

theorem tvAdjointResidual_eq_zero_of_mem {Y_N : Submodule ℝ Y} {hK : 0 < K} {y_d : Fin K → Y}
    {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    (hp_N : T.IsReducedTvAdjointSolution Y_N hK y_d y_N p_N) (k : Fin K) {φ : Y} (hφ : φ ∈ Y_N) :
    T.tvAdjointResidual y_d y_N p_N k φ = 0 := by
  have hτne : T.base.τ ≠ 0 := T.base.hτ_pos.ne'
  by_cases hk : k.val + 1 < K
  · rw [T.tvAdjointResidual_apply_of_lt _ _ _ hk]
    have h := hp_N.2.1 k hk φ hφ; field_simp [hτne]; linarith
  · have hk_eq : k = ParabolicOcp.lastStep hK := by
      ext; simp only [ParabolicOcp.lastStep_val]; omega
    subst hk_eq; rw [T.tvAdjointResidual_apply_last hK]
    have h := hp_N.2.2 φ hφ; field_simp [hτne]; linarith

/-- Time-varying control residual vector `\hat{\tilde{r}}_u = \hat{λ} (u_N - u_d) - B⋆ p_N`. -/
def tvControlResidualCoeff (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    Fin K → EuclideanSpace ℝ (Fin m) :=
  T.tvLamSmul (u_N - u_d) - T.base.controlAdjoint p_N

theorem tvControlResidualCoeff_def (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    T.tvControlResidualCoeff u_d p_N u_N =
      T.tvLamSmul (u_N - u_d) - T.base.controlAdjoint p_N := by rfl

@[simp, grind =]
theorem tvControlResidualCoeff_apply (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) (i : Fin m) :
    T.tvControlResidualCoeff u_d p_N u_N k i =
      T.lamStep k * (u_N k i - u_d k i) - T.base.b i (p_N k) := by
  simp [tvControlResidualCoeff_def]

theorem tvAdjointResidual_error_eq {hK : 0 < K} {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (hp : T.IsTvAdjointSolution hK y_d y p) {k : Fin K} (hk : k.val + 1 < K) (φ : Y) :
    T.base.mass φ ((p k - p_N k) - (p ⟨k.val + 1, hk⟩ - p_N ⟨k.val + 1, hk⟩)) +
      T.base.τ * T.base.a φ (p k - p_N k) +
      T.base.τ * T.σ₁Step k * T.base.obsInner (y k.succ - y_N k.succ) φ =
      T.base.τ * T.tvAdjointResidual y_d y_N p_N k φ := by
  have h1 := hp.1 k hk φ
  have hsub : (p k - p_N k) - (p ⟨k.val + 1, hk⟩ - p_N ⟨k.val + 1, hk⟩) =
      (p k - p ⟨k.val + 1, hk⟩) - (p_N k - p_N ⟨k.val + 1, hk⟩) := by abel
  have hobs : T.base.obsInner (y_d k - y_N k.succ) φ - T.base.obsInner (y_d k - y k.succ) φ =
      T.base.obsInner (y k.succ - y_N k.succ) φ := by
    simp only [ParabolicOcp.obsInner_def, map_sub, inner_sub_left]; ring
  rw [hsub, T.base.mass_sub_right, map_sub, T.tvAdjointResidual_apply_of_lt _ _ _ hk]
  field_simp [T.base.hτ_pos.ne']
  have hobs' : T.base.τ * (T.σ₁Step k * T.base.obsInner (y k.succ - y_N k.succ) φ) =
      T.base.τ * T.σ₁Step k * T.base.obsInner (y_d k - y_N k.succ) φ -
        T.base.τ * T.σ₁Step k * T.base.obsInner (y_d k - y k.succ) φ := by rw [← hobs]; ring
  simp only [mul_sub, ← mul_assoc]; linarith

theorem tvAdjointResidual_final_error_eq {hK : 0 < K} {y_d : Fin K → Y}
    {y y_N : Fin (K + 1) → Y} {p p_N : Fin K → Y}
    (hp : T.IsTvAdjointSolution hK y_d y p) (φ : Y) :
    T.base.mass φ (p (ParabolicOcp.lastStep hK) - p_N (ParabolicOcp.lastStep hK)) +
      T.base.τ * T.base.a φ (p (ParabolicOcp.lastStep hK) - p_N (ParabolicOcp.lastStep hK)) +
      (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
        T.base.obsInner (y (Fin.last K) - y_N (Fin.last K)) φ =
      T.base.τ * T.tvAdjointResidual y_d y_N p_N (ParabolicOcp.lastStep hK) φ := by
  have h1 := hp.2 φ
  have hobs : T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y_N (Fin.last K)) φ -
        T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y (Fin.last K)) φ =
      T.base.obsInner (y (Fin.last K) - y_N (Fin.last K)) φ := by
    simp only [ParabolicOcp.obsInner_def, map_sub, inner_sub_left]; ring
  rw [T.base.mass_sub_right, map_sub, T.tvAdjointResidual_apply_last hK]
  field_simp [T.base.hτ_pos.ne']
  have hobs' : T.base.τ * (T.σ₁Step (ParabolicOcp.lastStep hK) *
          T.base.obsInner (y (Fin.last K) - y_N (Fin.last K)) φ) +
        T.base.σ₂ * T.base.obsInner (y (Fin.last K) - y_N (Fin.last K)) φ =
      (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
        T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y_N (Fin.last K)) φ -
      (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
        T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y (Fin.last K)) φ := by
    rw [← hobs]; ring
  simp only [add_mul, mul_sub]; simp only [← mul_assoc] at hobs' ⊢; linarith

theorem tvControl_variational_error_nonpos {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {p p_N : Fin K → Y}
    {u u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    (hu : T.IsTvControlOptimal U_ad u_d p u) (hu_N : T.IsTvControlOptimal U_ad u_d p_N u_N) :
    controlInner T.base.τ (T.tvLamSmul (u - u_N) - T.base.controlAdjoint (p - p_N)) (u - u_N) ≤
      0 := by
  have h1 := hu.2 u_N hu_N.1; have h2 := hu_N.2 u hu.1
  rw [show u_N - u = -(u - u_N) by abel, controlInner_neg_right] at h1
  have hsum : controlInner T.base.τ
        (T.tvLamSmul (u - u_N) - T.base.controlAdjoint (p - p_N)) (u - u_N) =
      controlInner T.base.τ (T.tvLamSmul (u - u_d) - T.base.controlAdjoint p) (u - u_N) -
        controlInner T.base.τ (T.tvLamSmul (u_N - u_d) - T.base.controlAdjoint p_N) (u - u_N) := by
    rw [T.base.controlAdjoint_sub, ← controlInner_sub_left]; congr 1
    funext k; ext i; simp [ParabolicOcp.controlAdjoint_apply]; ring
  linarith

/-! ### 2. Backward Adjoint Trajectories and Well-Posedness of `(\hat{P})` and `(\hat{P}_N)` -/

private def tvAdjointDescGen (step : StrongDual ℝ Y → Y) (hK : 0 < K) (y_d : Fin K → Y)
    (y : Fin (K + 1) → Y) : ℕ → Y
  | 0 =>
      step ((T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) •
        T.base.obsDual (y_d (ParabolicOcp.lastStep hK) - y (Fin.last K)))
  | d + 1 =>
      let prev := tvAdjointDescGen step hK y_d y d
      if hd : K - 1 - (d + 1) < K then
        let k : Fin K := ⟨K - 1 - (d + 1), hd⟩
        step (T.base.embed.gelfandDual (T.base.embed prev) +
          (T.base.τ * T.σ₁Step k) • T.base.obsDual (y_d k - y k.succ))
      else 0

/-- Truth backward adjoint trajectory solving `IsTvAdjointSolution hK y_d y`. -/
def tvAdjointTrajectory (hK : 0 < K) (y_d : Fin K → Y) (y : Fin (K + 1) → Y) (k : Fin K) : Y :=
  tvAdjointDescGen T T.base.adjointStep hK y_d y (K - 1 - k.val)

/-- Reduced backward adjoint trajectory on `Y_N ≤ Y` solving `IsReducedTvAdjointSolution`. -/
def reducedTvAdjointTrajectory (Y_N : Submodule ℝ Y) [CompleteSpace Y_N] (hK : 0 < K)
    (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (k : Fin K) : Y :=
  tvAdjointDescGen T (T.base.reducedAdjointStep Y_N) hK y_d y_N (K - 1 - k.val)

theorem reducedTvAdjointTrajectory_mem (Y_N : Submodule ℝ Y) [CompleteSpace Y_N] (hK : 0 < K)
    (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (k : Fin K) :
    T.reducedTvAdjointTrajectory Y_N hK y_d y_N k ∈ Y_N := by
  dsimp only [reducedTvAdjointTrajectory]
  cases hd : K - 1 - k.val with
  | zero => exact T.base.reducedAdjointStep_mem Y_N _
  | succ d =>
    have hlt : K - 1 - (d + 1) < K := by omega
    simp only [tvAdjointDescGen, hlt, ↓reduceDIte]
    exact T.base.reducedAdjointStep_mem Y_N _

private lemma apply_tvAdjointDescGen (step : StrongDual ℝ Y → Y) (P : Y → Prop)
    (hstep : ∀ (rhs : StrongDual ℝ Y) (φ : Y), P φ →
      T.base.mass φ (step rhs) + T.base.τ * T.base.a φ (step rhs) = rhs φ)
    (hK : 0 < K) (y_d : Fin K → Y) (y : Fin (K + 1) → Y) :
    (∀ (k : Fin K), k.val + 1 < K → ∀ (φ : Y), P φ →
      T.base.mass φ (tvAdjointDescGen T step hK y_d y (K - 1 - k.val) -
          tvAdjointDescGen T step hK y_d y (K - 1 - (k.val + 1))) +
        T.base.τ * T.base.a φ (tvAdjointDescGen T step hK y_d y (K - 1 - k.val)) =
      T.base.τ * T.σ₁Step k * T.base.obsInner (y_d k - y k.succ) φ) ∧
    (∀ φ : Y, P φ →
      T.base.mass φ (tvAdjointDescGen T step hK y_d y (K - 1 - (ParabolicOcp.lastStep hK).val)) +
        T.base.τ * T.base.a φ
          (tvAdjointDescGen T step hK y_d y (K - 1 - (ParabolicOcp.lastStep hK).val)) =
      (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
        T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y (Fin.last K)) φ) := by
  refine ⟨fun k hk φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · have hstep_idx : K - 1 - k.val = (K - 1 - (k.val + 1)) + 1 := by omega
    have hd : K - 1 - ((K - 1 - (k.val + 1)) + 1) < K := by omega
    have hkeq : (⟨K - 1 - ((K - 1 - (k.val + 1)) + 1), hd⟩ : Fin K) = k := by
      ext; dsimp only [Fin.val_mk]; omega
    rw [hstep_idx, tvAdjointDescGen]; simp only [hd, ↓reduceDIte]
    set k' : Fin K := ⟨K - 1 - ((K - 1 - (k.val + 1)) + 1), hd⟩
    set prev := tvAdjointDescGen T step hK y_d y (K - 1 - (k.val + 1))
    set rhs := T.base.embed.gelfandDual (T.base.embed prev) +
      (T.base.τ * T.σ₁Step k') • T.base.obsDual (y_d k' - y k'.succ)
    have h := hstep rhs φ hφ
    rw [add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
      ParabolicOcp.obsDual_apply, ← ParabolicOcp.mass_def, T.base.mass_comm _ φ, hkeq] at h
    rw [T.base.mass_sub_right]; linarith
  · rw [ParabolicOcp.lastStep_val, Nat.sub_self, tvAdjointDescGen]
    set rhs := (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) •
      T.base.obsDual (y_d (ParabolicOcp.lastStep hK) - y (Fin.last K))
    simpa only [rhs, smul_apply, smul_eq_mul, ParabolicOcp.obsDual_apply] using hstep rhs φ hφ

theorem isTvAdjointSolution_tvAdjointTrajectory (hK : 0 < K) (y_d : Fin K → Y)
    (y : Fin (K + 1) → Y) :
    T.IsTvAdjointSolution hK y_d y (T.tvAdjointTrajectory hK y_d y) := by
  have h := apply_tvAdjointDescGen T T.base.adjointStep (fun _ ↦ True)
    (fun rhs φ _ ↦ T.base.apply_adjointStep_eq rhs φ) hK y_d y
  exact ⟨fun k hk φ ↦ h.1 k hk φ trivial, fun φ ↦ h.2 φ trivial⟩

theorem isTvAdjointSolution_iff_eq_tvAdjointTrajectory (hK : 0 < K) (y_d : Fin K → Y)
    (y : Fin (K + 1) → Y) (p : Fin K → Y) :
    T.IsTvAdjointSolution hK y_d y p ↔ p = T.tvAdjointTrajectory hK y_d y := by
  refine ⟨fun ⟨hp_lt, hp_last⟩ ↦ funext fun k ↦ ?_,
    fun h ↦ h ▸ T.isTvAdjointSolution_tvAdjointTrajectory hK y_d y⟩
  have htr := T.isTvAdjointSolution_tvAdjointTrajectory hK y_d y
  have haux : ∀ d : ℕ, ∀ j : Fin K, K - 1 - j.val = d →
      p j = T.tvAdjointTrajectory hK y_d y j := by
    intro d; induction d with
    | zero =>
      intro j hj
      have hj_eq : j = ParabolicOcp.lastStep hK := by
        ext; rw [ParabolicOcp.lastStep_val]; omega
      subst hj_eq
      set rhs := (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) •
        T.base.obsDual (y_d (ParabolicOcp.lastStep hK) - y (Fin.last K))
      exact (T.base.eq_adjointStep (rhs := rhs) (p := p (ParabolicOcp.lastStep hK)) fun φ ↦ by
        simpa only [rhs, smul_apply, smul_eq_mul, ParabolicOcp.obsDual_apply] using hp_last φ).trans
        (T.base.eq_adjointStep (rhs := rhs)
          (p := T.tvAdjointTrajectory hK y_d y (ParabolicOcp.lastStep hK)) fun φ ↦ by
            simpa only [rhs, smul_apply, smul_eq_mul, ParabolicOcp.obsDual_apply]
              using htr.2 φ).symm
    | succ d ih =>
      intro j hj
      have hj1 : j.val + 1 < K := by omega
      have ih_next := ih ⟨j.val + 1, hj1⟩ (by dsimp; omega)
      set rhs := T.base.embed.gelfandDual
          (T.base.embed (T.tvAdjointTrajectory hK y_d y ⟨j.val + 1, hj1⟩)) +
        (T.base.τ * T.σ₁Step j) • T.base.obsDual (y_d j - y j.succ)
      have h1 := T.base.eq_adjointStep (rhs := rhs) (p := p j) fun φ ↦ by
        have h' := hp_lt j hj1 φ; rw [T.base.mass_sub_right, ih_next] at h'
        simp only [rhs, add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
          ParabolicOcp.obsDual_apply, ← ParabolicOcp.mass_def, T.base.mass_comm _ φ]; linarith
      have h2 := T.base.eq_adjointStep (rhs := rhs)
          (p := T.tvAdjointTrajectory hK y_d y j) fun φ ↦ by
        have h' := htr.1 j hj1 φ; rw [T.base.mass_sub_right] at h'
        simp only [rhs, add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
          ParabolicOcp.obsDual_apply, ← ParabolicOcp.mass_def, T.base.mass_comm _ φ]; linarith
      exact h1.trans h2.symm
  exact haux (K - 1 - k.val) k rfl

theorem tvAdjointTrajectory_sub (hK : 0 < K) (y_d₁ y_d₂ : Fin K → Y) (y₁ y₂ : Fin (K + 1) → Y) :
    T.tvAdjointTrajectory hK (y_d₁ - y_d₂) (y₁ - y₂) =
      T.tvAdjointTrajectory hK y_d₁ y₁ - T.tvAdjointTrajectory hK y_d₂ y₂ := by
  symm; rw [← T.isTvAdjointSolution_iff_eq_tvAdjointTrajectory]
  have h1 := T.isTvAdjointSolution_tvAdjointTrajectory hK y_d₁ y₁
  have h2 := T.isTvAdjointSolution_tvAdjointTrajectory hK y_d₂ y₂
  refine ⟨fun k hk φ ↦ ?_, fun φ ↦ ?_⟩
  · have h1k := h1.1 k hk φ; have h2k := h2.1 k hk φ
    have hobs : T.base.obsInner ((y_d₁ - y_d₂) k - (y₁ - y₂) k.succ) φ =
        T.base.obsInner (y_d₁ k - y₁ k.succ) φ - T.base.obsInner (y_d₂ k - y₂ k.succ) φ := by
      simp only [ParabolicOcp.obsInner_def, Pi.sub_apply, map_sub, inner_sub_left]; ring
    simp only [Pi.sub_apply] at hobs ⊢
    rw [show (T.tvAdjointTrajectory hK y_d₁ y₁ k - T.tvAdjointTrajectory hK y_d₂ y₂ k) -
        (T.tvAdjointTrajectory hK y_d₁ y₁ ⟨k.val + 1, hk⟩ -
          T.tvAdjointTrajectory hK y_d₂ y₂ ⟨k.val + 1, hk⟩) =
        (T.tvAdjointTrajectory hK y_d₁ y₁ k - T.tvAdjointTrajectory hK y_d₁ y₁ ⟨k.val + 1, hk⟩) -
        (T.tvAdjointTrajectory hK y_d₂ y₂ k - T.tvAdjointTrajectory hK y_d₂ y₂ ⟨k.val + 1, hk⟩)
        by abel, T.base.mass_sub_right, map_sub (T.base.a φ), hobs]; linarith
  · have h1l := h1.2 φ; have h2l := h2.2 φ
    have hobs : T.base.obsInner ((y_d₁ - y_d₂) (ParabolicOcp.lastStep hK) -
          (y₁ - y₂) (Fin.last K)) φ =
        T.base.obsInner (y_d₁ (ParabolicOcp.lastStep hK) - y₁ (Fin.last K)) φ -
          T.base.obsInner (y_d₂ (ParabolicOcp.lastStep hK) - y₂ (Fin.last K)) φ := by
      simp only [ParabolicOcp.obsInner_def, Pi.sub_apply, map_sub, inner_sub_left]; ring
    simp only [Pi.sub_apply] at hobs ⊢; rw [T.base.mass_sub_right, map_sub (T.base.a φ), hobs]
    linarith

theorem isReducedTvAdjointSolution_reducedTvAdjointTrajectory (Y_N : Submodule ℝ Y)
    [CompleteSpace Y_N] (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) :
    T.IsReducedTvAdjointSolution Y_N hK y_d y_N
      (T.reducedTvAdjointTrajectory Y_N hK y_d y_N) := by
  have h := apply_tvAdjointDescGen T (T.base.reducedAdjointStep Y_N) (· ∈ Y_N)
    (fun rhs _ hφ ↦ T.base.apply_reducedAdjointStep_eq Y_N rhs hφ) hK y_d y_N
  exact ⟨T.reducedTvAdjointTrajectory_mem Y_N hK y_d y_N, h.1, h.2⟩

theorem isReducedTvAdjointSolution_iff_eq (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    T.IsReducedTvAdjointSolution Y_N hK y_d y_N p_N ↔
      p_N = T.reducedTvAdjointTrajectory Y_N hK y_d y_N := by
  refine ⟨fun ⟨hp_mem, hp_lt, hp_last⟩ ↦ funext fun k ↦ ?_,
    fun h ↦ h ▸ T.isReducedTvAdjointSolution_reducedTvAdjointTrajectory Y_N hK y_d y_N⟩
  have htr := T.isReducedTvAdjointSolution_reducedTvAdjointTrajectory Y_N hK y_d y_N
  have haux : ∀ d : ℕ, ∀ j : Fin K, K - 1 - j.val = d →
      p_N j = T.reducedTvAdjointTrajectory Y_N hK y_d y_N j := by
    intro d; induction d with
    | zero =>
      intro j hj
      have hj_eq : j = ParabolicOcp.lastStep hK := by
        ext; rw [ParabolicOcp.lastStep_val]; omega
      subst hj_eq
      set rhs := (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) •
        T.base.obsDual (y_d (ParabolicOcp.lastStep hK) - y_N (Fin.last K))
      exact (T.base.eq_reducedAdjointStep Y_N (rhs := rhs) (hp_mem _) fun φ hφ ↦ by
        simpa only [rhs, smul_apply, smul_eq_mul, ParabolicOcp.obsDual_apply] using
          hp_last φ hφ).trans
        (T.base.eq_reducedAdjointStep Y_N (rhs := rhs) (htr.1 _) fun φ hφ ↦ by
          simpa only [rhs, smul_apply, smul_eq_mul, ParabolicOcp.obsDual_apply] using
            htr.2.2 φ hφ).symm
    | succ d ih =>
      intro j hj
      have hj1 : j.val + 1 < K := by omega
      have ih_next := ih ⟨j.val + 1, hj1⟩ (by dsimp; omega)
      set rhs := T.base.embed.gelfandDual
          (T.base.embed (T.reducedTvAdjointTrajectory Y_N hK y_d y_N ⟨j.val + 1, hj1⟩)) +
        (T.base.τ * T.σ₁Step j) • T.base.obsDual (y_d j - y_N j.succ)
      have h1 := T.base.eq_reducedAdjointStep Y_N (rhs := rhs) (hp_mem j) fun φ hφ ↦ by
        have h' := hp_lt j hj1 φ hφ; rw [T.base.mass_sub_right, ih_next] at h'
        simp only [rhs, add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
          ParabolicOcp.obsDual_apply, ← ParabolicOcp.mass_def, T.base.mass_comm _ φ]; linarith
      have h2 := T.base.eq_reducedAdjointStep Y_N (rhs := rhs) (htr.1 j) fun φ hφ ↦ by
        have h' := htr.2.1 j hj1 φ hφ; rw [T.base.mass_sub_right] at h'
        simp only [rhs, add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
          ParabolicOcp.obsDual_apply, ← ParabolicOcp.mass_def, T.base.mass_comm _ φ]; linarith
      exact h1.trans h2.symm
  exact haux (K - 1 - k.val) k rfl

theorem reducedTvAdjointTrajectory_sub (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d₁ y_d₂ : Fin K → Y) (y₁ y₂ : Fin (K + 1) → Y) :
    T.reducedTvAdjointTrajectory Y_N hK (y_d₁ - y_d₂) (y₁ - y₂) =
      T.reducedTvAdjointTrajectory Y_N hK y_d₁ y₁ -
        T.reducedTvAdjointTrajectory Y_N hK y_d₂ y₂ := by
  symm; rw [← T.isReducedTvAdjointSolution_iff_eq]
  have h1 := T.isReducedTvAdjointSolution_reducedTvAdjointTrajectory Y_N hK y_d₁ y₁
  have h2 := T.isReducedTvAdjointSolution_reducedTvAdjointTrajectory Y_N hK y_d₂ y₂
  refine ⟨fun k ↦ Y_N.sub_mem (h1.1 k) (h2.1 k), fun k hk φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · have h1k := h1.2.1 k hk φ hφ; have h2k := h2.2.1 k hk φ hφ
    have hobs : T.base.obsInner ((y_d₁ - y_d₂) k - (y₁ - y₂) k.succ) φ =
        T.base.obsInner (y_d₁ k - y₁ k.succ) φ - T.base.obsInner (y_d₂ k - y₂ k.succ) φ := by
      simp only [ParabolicOcp.obsInner_def, Pi.sub_apply, map_sub, inner_sub_left]; ring
    simp only [Pi.sub_apply] at hobs ⊢
    rw [show (T.reducedTvAdjointTrajectory Y_N hK y_d₁ y₁ k -
          T.reducedTvAdjointTrajectory Y_N hK y_d₂ y₂ k) -
        (T.reducedTvAdjointTrajectory Y_N hK y_d₁ y₁ ⟨k.val + 1, hk⟩ -
          T.reducedTvAdjointTrajectory Y_N hK y_d₂ y₂ ⟨k.val + 1, hk⟩) =
        (T.reducedTvAdjointTrajectory Y_N hK y_d₁ y₁ k -
          T.reducedTvAdjointTrajectory Y_N hK y_d₁ y₁ ⟨k.val + 1, hk⟩) -
        (T.reducedTvAdjointTrajectory Y_N hK y_d₂ y₂ k -
          T.reducedTvAdjointTrajectory Y_N hK y_d₂ y₂ ⟨k.val + 1, hk⟩)
        by abel, T.base.mass_sub_right, map_sub (T.base.a φ), hobs]; linarith
  · have h1l := h1.2.2 φ hφ; have h2l := h2.2.2 φ hφ
    have hobs : T.base.obsInner ((y_d₁ - y_d₂) (ParabolicOcp.lastStep hK) -
          (y₁ - y₂) (Fin.last K)) φ =
        T.base.obsInner (y_d₁ (ParabolicOcp.lastStep hK) - y₁ (Fin.last K)) φ -
          T.base.obsInner (y_d₂ (ParabolicOcp.lastStep hK) - y₂ (Fin.last K)) φ := by
      simp only [ParabolicOcp.obsInner_def, Pi.sub_apply, map_sub, inner_sub_left]; ring
    simp only [Pi.sub_apply] at hobs ⊢; rw [T.base.mass_sub_right, map_sub (T.base.a φ), hobs]
    linarith

private lemma tv_sum_obsInner_eq_controlInner_of_eq (hK : 0 < K) {y_d : Fin K → Y}
    {y z : Fin (K + 1) → Y} {p : Fin K → Y} {h : Fin K → EuclideanSpace ℝ (Fin m)}
    (hz0 : z 0 = 0)
    (hz_step : ∀ k : Fin K, T.base.mass (z k.succ - z k.castSucc) (p k) +
      T.base.τ * T.base.a (z k.succ) (p k) = T.base.τ * T.base.controlForm (h k) (p k))
    (hp_lt : ∀ (k : Fin K) (hk : k.val + 1 < K),
      T.base.mass (z k.succ) (p k - p ⟨k.val + 1, hk⟩) + T.base.τ * T.base.a (z k.succ) (p k) =
        T.base.τ * T.σ₁Step k * T.base.obsInner (y_d k - y k.succ) (z k.succ))
    (hp_last : T.base.mass (z (Fin.last K)) (p (ParabolicOcp.lastStep hK)) +
        T.base.τ * T.base.a (z (Fin.last K)) (p (ParabolicOcp.lastStep hK)) =
      (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
        T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y (Fin.last K)) (z (Fin.last K))) :
    T.base.τ * ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (y k.succ - y_d k) (z k.succ) +
        T.base.σ₂ * T.base.obsInner (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
          (z (Fin.last K)) = -controlInner T.base.τ (T.base.controlAdjoint p) h := by
  have hsbp := T.base.sum_mass_diff_eq hK z p
  rw [hz0, ParabolicOcp.mass_zero_left, add_zero] at hsbp
  have hlhs : ∑ k : Fin K, T.base.mass (z k.succ - z k.castSucc) (p k) +
      T.base.τ * ∑ k : Fin K, T.base.a (z k.succ) (p k) =
      controlInner T.base.τ (T.base.controlAdjoint p) h := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, T.base.controlInner_controlAdjoint,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hz_step k
  have hrhs_term : ∀ k : Fin K,
      (if hk : k.val + 1 < K then T.base.mass (z k.succ) (p k - p ⟨k.val + 1, hk⟩)
        else T.base.mass (z k.succ) (p k)) + T.base.τ * T.base.a (z k.succ) (p k) =
        -(T.base.τ * (T.σ₁Step k * T.base.obsInner (y k.succ - y_d k) (z k.succ))) -
          if k.val + 1 < K then 0
          else T.base.σ₂ * T.base.obsInner (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
            (z (Fin.last K)) := by
    intro k
    have hneg : ∀ a b : Y, T.base.obsInner (a - b) (z k.succ) =
        -T.base.obsInner (b - a) (z k.succ) := by
      intro a b; simp only [ParabolicOcp.obsInner_def, map_sub, inner_sub_left]; ring
    by_cases hk : k.val + 1 < K
    · simp only [hk, ↓reduceDIte, ↓reduceIte, sub_zero, hp_lt k hk]
      rw [hneg (y_d k) (y k.succ)]; ring
    · have hk_eq : k = ParabolicOcp.lastStep hK := by
        ext; rw [ParabolicOcp.lastStep_val]; omega
      subst hk_eq
      simp only [ParabolicOcp.not_lastStep_add_lt hK, ↓reduceDIte, ↓reduceIte]
      rw [ParabolicOcp.lastStep_succ hK, hp_last, ← ParabolicOcp.lastStep_succ hK,
        hneg (y_d (ParabolicOcp.lastStep hK)) (y (ParabolicOcp.lastStep hK).succ),
        ParabolicOcp.lastStep_succ hK]; ring
  have hlast := sum_filter_ite_last hK ⟨0, hK⟩
    (T.base.σ₂ * T.base.obsInner (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK)) (z (Fin.last K)))
  rw [filter_zero_le hK] at hlast
  have hrhs : ∑ k : Fin K,
      ((if hk : k.val + 1 < K then T.base.mass (z k.succ) (p k - p ⟨k.val + 1, hk⟩)
          else T.base.mass (z k.succ) (p k)) + T.base.τ * T.base.a (z k.succ) (p k)) =
      -(T.base.τ * ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (y k.succ - y_d k) (z k.succ)) -
        T.base.σ₂ * T.base.obsInner (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
          (z (Fin.last K)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hrhs_term k, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hlast]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hrhs; linarith

private lemma tv_sum_a_adjoint_le_of_adjointEq (hK : 0 < K) {δy : Fin (K + 1) → Y} {δp : Fin K → Y}
    (hlt : ∀ (k : Fin K) (hk : k.val + 1 < K),
      T.base.mass (δp k) (δp k - δp ⟨k.val + 1, hk⟩) + T.base.τ * T.base.a (δp k) (δp k) =
        T.base.τ * T.σ₁Step k * T.base.obsInner (-δy k.succ) (δp k))
    (hlast : T.base.mass (δp (ParabolicOcp.lastStep hK)) (δp (ParabolicOcp.lastStep hK)) +
        T.base.τ * T.base.a (δp (ParabolicOcp.lastStep hK)) (δp (ParabolicOcp.lastStep hK)) =
      (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
        T.base.obsInner (-δy (Fin.last K)) (δp (ParabolicOcp.lastStep hK))) :
    T.base.mass (δp ⟨0, hK⟩) (δp ⟨0, hK⟩) + T.base.τ * ∑ k : Fin K, T.base.a (δp k) (δp k) ≤
      (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 * T.base.τ / T.base.αLB) *
          ∑ k : Fin K, T.base.obsInner (δy k.succ) (δy k.succ) +
        T.base.σ₂ ^ 2 * T.base.obsInner (δy (Fin.last K)) (δy (Fin.last K)) := by
  have hterm : ∀ k : Fin K,
      (if hk : k.val + 1 < K then
          T.base.mass (δp k) (δp k) - T.base.mass (δp ⟨k.val + 1, hk⟩) (δp ⟨k.val + 1, hk⟩)
        else T.base.mass (δp k) (δp k)) + T.base.τ * T.base.a (δp k) (δp k) ≤
        (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 * T.base.τ / T.base.αLB) *
            T.base.obsInner (δy k.succ) (δy k.succ) +
          if k.val + 1 < K then 0
          else T.base.σ₂ ^ 2 * T.base.obsInner (δy (Fin.last K)) (δy (Fin.last K)) := by
    intro k
    have hτ := T.base.hτ_pos.le; have hα := T.base.hαLB_pos
    have hσk := T.hσ₁_step_nonneg k; have hCD := T.base.hC_D_nonneg
    have h1 := (le_abs_self _).trans (T.base.abs_obsInner_le (-δy k.succ) (δp k))
    rw [map_neg, norm_neg, ← Real.sqrt_sq (norm_nonneg _), ← ParabolicOcp.obsInner_self] at h1
    have h2 : T.σ₁Step k * T.base.obsInner (-δy k.succ) (δp k) ≤
        (T.base.cD * T.base.σ₁ * Real.sqrt (T.base.obsInner (δy k.succ) (δy k.succ))) * ‖δp k‖ :=
      ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
        (T.base.hobs_le_C_D _) (Real.sqrt_nonneg _))) hσk).trans
        (mul_le_mul_of_nonneg_right (T.hσ₁_step_le k) (by positivity))).trans_eq (by ring)
    have hy := two_mul_tau_le_sq hτ hα h2
    rw [mul_pow, mul_pow, Real.sq_sqrt (T.base.obsInner_self_nonneg _)] at hy
    have hτa : T.base.τ * T.base.αLB * ‖δp k‖ ^ 2 ≤ T.base.τ * T.base.a (δp k) (δp k) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (T.base.ha_coercive _) hτ
    have hnn : 0 ≤ T.base.τ * T.base.αLB * ‖δp k‖ ^ 2 := by positivity
    by_cases hk : k.val + 1 < K
    · simp only [hk, ↓reduceDIte, ↓reduceIte, add_zero]
      have heq := hlt k hk; rw [T.base.mass_sub_right] at heq
      have hm2 := T.base.two_mul_mass_le (δp k) (δp ⟨k.val + 1, hk⟩)
      have hy' : 2 * (T.base.τ * T.σ₁Step k * T.base.obsInner (-δy k.succ) (δp k)) ≤
          (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 * T.base.τ / T.base.αLB) *
            T.base.obsInner (δy k.succ) (δy k.succ) + (T.base.τ * T.base.αLB * ‖δp k‖ ^ 2) / 2 :=
        (by ring : 2 * (T.base.τ * T.σ₁Step k * T.base.obsInner (-δy k.succ) (δp k)) =
          2 * T.base.τ * (T.σ₁Step k * T.base.obsInner (-δy k.succ) (δp k))).trans_le
          (hy.trans_eq (by ring))
      linarith
    · have hk_eq : k = ParabolicOcp.lastStep hK := by
        ext; rw [ParabolicOcp.lastStep_val]; omega
      subst hk_eq
      simp only [ParabolicOcp.not_lastStep_add_lt hK, ↓reduceDIte, ↓reduceIte,
        ParabolicOcp.lastStep_succ]
      have hobs2 : 2 * T.base.σ₂ * T.base.obsInner (-δy (Fin.last K))
            (δp (ParabolicOcp.lastStep hK)) ≤
          T.base.σ₂ ^ 2 * T.base.obsInner (δy (Fin.last K)) (δy (Fin.last K)) +
            T.base.mass (δp (ParabolicOcp.lastStep hK)) (δp (ParabolicOcp.lastStep hK)) := by
        have ha1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          (T.base.abs_obsInner_le (-δy (Fin.last K)) (δp (ParabolicOcp.lastStep hK))))
          (mul_nonneg zero_le_two T.base.hσ₂_nonneg)
        rw [map_neg, norm_neg] at ha1
        have ha2 := (ha1.trans_eq (by ring)).trans (two_mul_le_add_sq
          (T.base.σ₂ * ‖T.base.obs (δy (Fin.last K))‖)
          ‖T.base.obs (δp (ParabolicOcp.lastStep hK))‖)
        rw [mul_pow, ← ParabolicOcp.obsInner_self, ← ParabolicOcp.obsInner_self] at ha2
        linarith [T.base.obsInner_self_le_mass (δp (ParabolicOcp.lastStep hK))]
      rw [ParabolicOcp.lastStep_succ hK] at hy
      have hy' : 2 * (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) *
            T.base.obsInner (-δy (Fin.last K)) (δp (ParabolicOcp.lastStep hK))) ≤
          (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 * T.base.τ / T.base.αLB) *
            T.base.obsInner (δy (Fin.last K)) (δy (Fin.last K)) +
          (T.base.τ * T.base.αLB * ‖δp (ParabolicOcp.lastStep hK)‖ ^ 2) / 2 :=
        (by ring : 2 * (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) *
            T.base.obsInner (-δy (Fin.last K)) (δp (ParabolicOcp.lastStep hK))) =
          2 * T.base.τ * (T.σ₁Step (ParabolicOcp.lastStep hK) *
            T.base.obsInner (-δy (Fin.last K)) (δp (ParabolicOcp.lastStep hK)))).trans_le
          (hy.trans_eq (by ring))
      have hlast' := hlast; rw [add_mul] at hlast'
      linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  have htel := ParabolicOcp.sum_backward_diff_eq hK (fun k ↦ T.base.mass (δp k) (δp k))
  have hlast_sum := sum_filter_ite_last hK ⟨0, hK⟩
    (T.base.σ₂ ^ 2 * T.base.obsInner (δy (Fin.last K)) (δy (Fin.last K)))
  rw [filter_zero_le hK] at hlast_sum
  rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    hlast_sum] at hsum
  exact hsum

private lemma existsUnique_tvControlOptimal_of_maps (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (stateMap homStateMap : (Fin K → EuclideanSpace ℝ (Fin m)) → (Fin (K + 1) → Y))
    (adjMap homAdjMap : (Fin (K + 1) → Y) → (Fin K → Y))
    (hstate_sub : ∀ u₁ u₂, stateMap u₁ - stateMap u₂ = homStateMap (u₁ - u₂))
    (hadj_sub : ∀ y₁ y₂, adjMap y₁ - adjMap y₂ = homAdjMap (y₁ - y₂))
    (hhom0 : ∀ δu, homStateMap δu 0 = 0)
    (hhom_self : ∀ δu k, T.base.mass (homStateMap δu k.succ - homStateMap δu k.castSucc)
        (homStateMap δu k.succ) + T.base.τ * T.base.a (homStateMap δu k.succ)
        (homStateMap δu k.succ) = T.base.τ * T.base.controlForm (δu k) (homStateMap δu k.succ))
    (hhom_p : ∀ δu k, T.base.mass (homStateMap δu k.succ - homStateMap δu k.castSucc)
        (homAdjMap (homStateMap δu) k) + T.base.τ * T.base.a (homStateMap δu k.succ)
        (homAdjMap (homStateMap δu) k) =
        T.base.τ * T.base.controlForm (δu k) (homAdjMap (homStateMap δu) k))
    (hadj_lt : ∀ δu (k : Fin K) (hk : k.val + 1 < K),
      T.base.mass (homStateMap δu k.succ)
          (homAdjMap (homStateMap δu) k - homAdjMap (homStateMap δu) ⟨k.val + 1, hk⟩) +
        T.base.τ * T.base.a (homStateMap δu k.succ) (homAdjMap (homStateMap δu) k) =
        T.base.τ * T.σ₁Step k * T.base.obsInner (-homStateMap δu k.succ) (homStateMap δu k.succ))
    (hadj_last : ∀ δu,
      T.base.mass (homStateMap δu (Fin.last K))
          (homAdjMap (homStateMap δu) (ParabolicOcp.lastStep hK)) +
        T.base.τ * T.base.a (homStateMap δu (Fin.last K))
          (homAdjMap (homStateMap δu) (ParabolicOcp.lastStep hK)) =
        (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
          T.base.obsInner (-homStateMap δu (Fin.last K)) (homStateMap δu (Fin.last K)))
    (hadj_self_lt : ∀ δy (k : Fin K) (hk : k.val + 1 < K),
      T.base.mass (homAdjMap δy k) (homAdjMap δy k - homAdjMap δy ⟨k.val + 1, hk⟩) +
        T.base.τ * T.base.a (homAdjMap δy k) (homAdjMap δy k) =
        T.base.τ * T.σ₁Step k * T.base.obsInner (-δy k.succ) (homAdjMap δy k))
    (hadj_self_last : ∀ δy,
      T.base.mass (homAdjMap δy (ParabolicOcp.lastStep hK))
          (homAdjMap δy (ParabolicOcp.lastStep hK)) +
        T.base.τ * T.base.a (homAdjMap δy (ParabolicOcp.lastStep hK))
          (homAdjMap δy (ParabolicOcp.lastStep hK)) =
        (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
          T.base.obsInner (-δy (Fin.last K)) (homAdjMap δy (ParabolicOcp.lastStep hK))) :
    ∃! u : Fin K → EuclideanSpace ℝ (Fin m),
      T.IsTvControlOptimal U_ad u_d (adjMap (stateMap u)) u := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin m))
  let E := PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin m))
  let K_lp : Set E := e ⁻¹' U_ad
  have hK_ne : K_lp.Nonempty := let ⟨u, hu⟩ := hne; ⟨e.symm u, by simpa [K_lp] using hu⟩
  have hK_closed : IsClosed K_lp := hclosed.preimage e.continuous
  have hK_conv : Convex ℝ K_lp := hconv.linear_preimage e.toLinearMap
  let G : E → E := fun u ↦ e.symm (T.tvLamSmul (e u - u_d) -
    T.base.controlAdjoint (adjMap (stateMap (e u))))
  have hG_diff : ∀ u₁ u₂ : E,
      G u₁ - G u₂ = e.symm (T.tvLamSmul (e u₁ - e u₂) -
        T.base.controlAdjoint (homAdjMap (homStateMap (e u₁ - e u₂)))) := by
    intro u₁ u₂; rw [← map_sub]; congr 1
    have hdp : adjMap (stateMap (e u₁)) - adjMap (stateMap (e u₂)) =
        homAdjMap (homStateMap (e u₁ - e u₂)) := by rw [hadj_sub, hstate_sub]
    ext k i; simp only [Pi.sub_apply, tvLamSmul_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, ParabolicOcp.controlAdjoint_apply]
    rw [← hdp, Pi.sub_apply, map_sub (T.base.b i)]; ring
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K_lp T.base.lam G := by
    intro u₁ _ u₂ _
    set δu := e u₁ - e u₂; set δy := homStateMap δu; set δp := homAdjMap δy
    rw [hG_diff u₁ u₂]
    have hinner : ⟪e.symm (T.tvLamSmul δu - T.base.controlAdjoint δp), u₁ - u₂⟫_ℝ =
        ∑ k : Fin K, T.lamStep k * ‖(u₁ - u₂).ofLp k‖ ^ 2 -
          ∑ k : Fin K, T.base.controlForm (δu k) (δp k) := by
      rw [PiLp.inner_apply]
      have hterm : ∀ k : Fin K,
          ⟪(e.symm (T.tvLamSmul δu - T.base.controlAdjoint δp)).ofLp k,
            (u₁ - u₂).ofLp k⟫_ℝ =
            T.lamStep k * ‖(u₁ - u₂).ofLp k‖ ^ 2 - T.base.controlForm (δu k) (δp k) := by
        intro k
        rw [ParabolicOcp.controlAdjoint_def]
        change ⟪T.lamStep k • (u₁ - u₂).ofLp k - T.base.controlAdjointVec (δp k),
          (u₁ - u₂).ofLp k⟫_ℝ = _
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          T.base.inner_controlAdjointVec]; rfl
      simp_rw [hterm, Finset.sum_sub_distrib]
    rw [hinner]
    have hlam_sum : T.base.lam * ‖u₁ - u₂‖ ^ 2 ≤
        ∑ k : Fin K, T.lamStep k * ‖(u₁ - u₂).ofLp k‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 _ (u₁ - u₂), Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (T.hlam_step_ge k) (sq_nonneg _)
    have hdual : -controlInner T.base.τ (T.base.controlAdjoint δp) δu =
        T.base.τ * ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (δy k.succ) (δy k.succ) +
          T.base.σ₂ * T.base.obsInner (δy (Fin.last K)) (δy (Fin.last K)) := by
      have h1 := T.tv_sum_obsInner_eq_controlInner_of_eq hK (y_d := 0) (y := δy) (z := δy)
        (p := δp) (h := δu) (hhom0 δu) (hhom_p δu)
        (fun k hk ↦ by simp only [Pi.zero_apply, zero_sub]; exact hadj_lt δu k hk)
        (by simp only [Pi.zero_apply, zero_sub]; exact hadj_last δu)
      simpa only [Pi.zero_apply, sub_zero] using h1.symm
    have hnn : 0 ≤ T.base.τ * ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (δy k.succ) (δy k.succ) +
        T.base.σ₂ * T.base.obsInner (δy (Fin.last K)) (δy (Fin.last K)) :=
      add_nonneg (mul_nonneg T.base.hτ_pos.le (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (T.hσ₁_step_nonneg k) (T.base.obsInner_self_nonneg _)))
        (mul_nonneg T.base.hσ₂_nonneg (T.base.obsInner_self_nonneg _))
    have h_nonpos : ∑ k : Fin K, T.base.controlForm (δu k) (δp k) ≤ 0 := by
      have h_neg : controlInner T.base.τ (T.base.controlAdjoint δp) δu ≤ 0 := by linarith
      rw [T.base.controlInner_controlAdjoint δp δu] at h_neg
      exact le_of_mul_le_mul_left (by simpa only [mul_zero] using h_neg) T.base.hτ_pos
    linarith
  set lamMax : ℝ := T.base.lam + ∑ j : Fin K, T.lamStep j
  have hlamMax_nn : 0 ≤ lamMax :=
    add_nonneg T.base.hlam_pos.le (Finset.sum_nonneg fun j _ ↦ T.hlam_step_nonneg j)
  set Cp : ℝ := (T.base.controlDualNormSq / T.base.αLB ^ 2) *
      (2 * T.base.cD ^ 4 * T.base.σ₁ ^ 2 / T.base.αLB ^ 2 + T.base.σ₂ ^ 2)
  have hCp_nn : 0 ≤ Cp := by
    have := T.base.controlDualNormSq_nonneg; have := T.base.hαLB_pos.le
    have := T.base.hC_D_nonneg; have := T.base.hσ₁_nonneg; have := T.base.hσ₂_nonneg; positivity
  set L : ℝ := lamMax + Real.sqrt (T.base.controlDualNormSq * Cp)
  have hL : T.base.lam ≤ L := by
    have : 0 ≤ ∑ j : Fin K, T.lamStep j := Finset.sum_nonneg fun j _ ↦ T.hlam_step_nonneg j
    linarith [Real.sqrt_nonneg (T.base.controlDualNormSq * Cp)]
  have hlip : ∀ u₁ ∈ K_lp, ∀ u₂ ∈ K_lp, ‖G u₁ - G u₂‖ ≤ L * ‖u₁ - u₂‖ := by
    intro u₁ _ u₂ _
    set δu := e u₁ - e u₂; set δy := homStateMap δu; set δp := homAdjMap δy
    rw [hG_diff u₁ u₂, map_sub]
    have htri := norm_sub_le (e.symm (T.tvLamSmul δu)) (e.symm (T.base.controlAdjoint δp))
    have h_lam_sq : ‖e.symm (T.tvLamSmul δu)‖ ^ 2 ≤ (lamMax * ‖u₁ - u₂‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 _ (e.symm (T.tvLamSmul δu)), mul_pow,
        PiLp.norm_sq_eq_of_L2 _ (u₁ - u₂), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      change ‖T.lamStep k • (u₁ - u₂).ofLp k‖ ^ 2 ≤ lamMax ^ 2 * ‖(u₁ - u₂).ofLp k‖ ^ 2
      rw [norm_smul, Real.norm_of_nonneg (T.hlam_step_nonneg k), mul_pow]
      have hk_le : T.lamStep k ≤ lamMax := by
        have hsum_ge : T.lamStep k ≤ ∑ j : Fin K, T.lamStep j :=
          Finset.single_le_sum (fun j _ ↦ T.hlam_step_nonneg j) (Finset.mem_univ k)
        linarith [T.base.hlam_pos]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.hlam_step_nonneg k) hk_le 2)
        (sq_nonneg _)
    have h_lam : ‖e.symm (T.tvLamSmul δu)‖ ≤ lamMax * ‖u₁ - u₂‖ :=
      le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hlamMax_nn (norm_nonneg _)) h_lam_sq
    have h_y : T.base.mass (δy (Fin.last K)) (δy (Fin.last K)) +
        T.base.τ * ∑ k : Fin K, T.base.a (δy k.succ) (δy k.succ) ≤
        (T.base.controlDualNormSq / T.base.αLB) * (T.base.τ * ‖u₁ - u₂‖ ^ 2) := by
      have h := T.base.mass_last_add_sum_a_le_of_stateEq (y := δy) (u := δu) (hhom0 δu)
        (hhom_self δu)
      have hc : controlNormSq T.base.τ δu = T.base.τ * ‖u₁ - u₂‖ ^ 2 := by
        rw [controlNormSq_def, PiLp.norm_sq_eq_of_L2 _ (u₁ - u₂)]; rfl
      simp only [hK, ↓reduceIte] at h; rwa [hc] at h
    have h_p := T.tv_sum_a_adjoint_le_of_adjointEq hK (hadj_self_lt δy) (hadj_self_last δy)
    have hobs_sum : T.base.τ * ∑ k : Fin K, T.base.obsInner (δy k.succ) (δy k.succ) ≤
        (T.base.cD ^ 2 / T.base.αLB) *
          (T.base.τ * ∑ k : Fin K, T.base.a (δy k.succ) (δy k.succ)) := by
      have h1 : ∑ k : Fin K, T.base.obsInner (δy k.succ) (δy k.succ) ≤
          (T.base.cD ^ 2 / T.base.αLB) * ∑ k : Fin K, T.base.a (δy k.succ) (δy k.succ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        have hα := T.base.hαLB_pos
        calc T.base.obsInner (δy k.succ) (δy k.succ)
            ≤ T.base.cD ^ 2 * ‖δy k.succ‖ ^ 2 := T.base.obsInner_self_le_C_D_sq _
          _ = (T.base.cD ^ 2 / T.base.αLB) * (T.base.αLB * ‖δy k.succ‖ ^ 2) := by
              field_simp [hα.ne']
          _ ≤ (T.base.cD ^ 2 / T.base.αLB) * T.base.a (δy k.succ) (δy k.succ) :=
              mul_le_mul_of_nonneg_left (T.base.ha_coercive _) (div_nonneg (sq_nonneg _) hα.le)
      nlinarith [T.base.hτ_pos.le]
    have h_ey : T.base.τ * ∑ k : Fin K, T.base.a (δy k.succ) (δy k.succ) ≤
        (T.base.controlDualNormSq / T.base.αLB) * (T.base.τ * ‖u₁ - u₂‖ ^ 2) := by
      linarith [T.base.mass_self_nonneg (δy (Fin.last K))]
    have h_mK : T.base.obsInner (δy (Fin.last K)) (δy (Fin.last K)) ≤
        (T.base.controlDualNormSq / T.base.αLB) * (T.base.τ * ‖u₁ - u₂‖ ^ 2) :=
      (T.base.obsInner_self_le_mass _).trans (by
        have : 0 ≤ T.base.τ * ∑ k : Fin K, T.base.a (δy k.succ) (δy k.succ) :=
          mul_nonneg T.base.hτ_pos.le
            (Finset.sum_nonneg fun k _ ↦ T.base.isCoercive_a.apply_self_nonneg _)
        linarith)
    have h_p_a : T.base.τ * (T.base.αLB * ∑ k : Fin K, ‖δp k‖ ^ 2) ≤
        T.base.τ * ∑ k : Fin K, T.base.a (δp k) (δp k) := by
      refine mul_le_mul_of_nonneg_left ?_ T.base.hτ_pos.le
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ T.base.ha_coercive (δp k)
    have h_p_sq : ∑ k : Fin K, ‖δp k‖ ^ 2 ≤ Cp * ‖u₁ - u₂‖ ^ 2 := by
      have h1 : T.base.τ * (T.base.αLB * ∑ k : Fin K, ‖δp k‖ ^ 2) ≤
          (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 / T.base.αLB) *
              (T.base.τ * ∑ k : Fin K, T.base.obsInner (δy k.succ) (δy k.succ)) +
            T.base.σ₂ ^ 2 * T.base.obsInner (δy (Fin.last K)) (δy (Fin.last K)) := by
        linarith [T.base.mass_self_nonneg (δp ⟨0, hK⟩), show
          (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 * T.base.τ / T.base.αLB) *
              ∑ k : Fin K, T.base.obsInner (δy k.succ) (δy k.succ) =
            (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 / T.base.αLB) *
              (T.base.τ * ∑ k : Fin K, T.base.obsInner (δy k.succ) (δy k.succ)) by ring]
      have hα_pos := T.base.hαLB_pos; have hσ₁ := T.base.hσ₁_nonneg; have hCD := T.base.hC_D_nonneg
      have h_first := mul_le_mul_of_nonneg_left (hobs_sum.trans
        (mul_le_mul_of_nonneg_left h_ey (by positivity)))
        (by positivity : 0 ≤ 2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 / T.base.αLB)
      have h_second := mul_le_mul_of_nonneg_left h_mK (sq_nonneg T.base.σ₂)
      have h_eq : (2 * T.base.cD ^ 2 * T.base.σ₁ ^ 2 / T.base.αLB) *
            ((T.base.cD ^ 2 / T.base.αLB) *
              ((T.base.controlDualNormSq / T.base.αLB) * (T.base.τ * ‖u₁ - u₂‖ ^ 2))) +
          T.base.σ₂ ^ 2 *
            ((T.base.controlDualNormSq / T.base.αLB) * (T.base.τ * ‖u₁ - u₂‖ ^ 2)) =
          T.base.τ * (T.base.αLB * (Cp * ‖u₁ - u₂‖ ^ 2)) := by
        dsimp only [Cp]; field_simp [hα_pos.ne']
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left (by linarith) T.base.hτ_pos) hα_pos
    have h_adj_sq : ‖e.symm (T.base.controlAdjoint δp)‖ ^ 2 ≤
        (Real.sqrt (T.base.controlDualNormSq * Cp) * ‖u₁ - u₂‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg T.base.controlDualNormSq_nonneg hCp_nn),
        PiLp.norm_sq_eq_of_L2 _ (e.symm (T.base.controlAdjoint δp))]
      calc ∑ k : Fin K, ‖(e.symm (T.base.controlAdjoint δp)).ofLp k‖ ^ 2
          ≤ ∑ k : Fin K, T.base.controlDualNormSq * ‖δp k‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [ParabolicOcp.controlAdjoint_def]
            change ‖T.base.controlAdjointVec (δp k)‖ ^ 2 ≤ _
            rw [EuclideanSpace.norm_sq_eq, ParabolicOcp.controlDualNormSq_def, Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simp only [ParabolicOcp.controlAdjointVec_apply, Real.norm_eq_abs, sq_abs]
            exact ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
              ((T.base.b i).le_opNorm (δp k)) 2)).trans_eq (by ring)
        _ = T.base.controlDualNormSq * ∑ k : Fin K, ‖δp k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ T.base.controlDualNormSq * (Cp * ‖u₁ - u₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h_p_sq T.base.controlDualNormSq_nonneg
        _ = _ := by dsimp only [Cp]; ring
    have h_adj : ‖e.symm (T.base.controlAdjoint δp)‖ ≤
        Real.sqrt (T.base.controlDualNormSq * Cp) * ‖u₁ - u₂‖ :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h_adj_sq
    linarith [show lamMax * ‖u₁ - u₂‖ + Real.sqrt (T.base.controlDualNormSq * Cp) * ‖u₁ - u₂‖ =
      L * ‖u₁ - u₂‖ by ring]
  obtain ⟨u_lp, hu_vi, hu_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hK_ne hK_closed.isComplete hK_conv T.base.hlam_pos hL hstrong hlip
  have hiff : ∀ u : Fin K → EuclideanSpace ℝ (Fin m),
      T.IsTvControlOptimal U_ad u_d (adjMap (stateMap u)) u ↔
        GameTheory.IsVariationalInequalitySol K_lp G (e.symm u) := by
    intro u
    rw [isTvControlOptimal_iff, GameTheory.isVariationalInequalitySol_iff]
    refine and_congr (by simp [K_lp]) ⟨fun h ψ hψ ↦ ?_, fun h ψ hψ ↦ ?_⟩
    · have h1 := (mul_nonneg_iff_of_pos_left T.base.hτ_pos).mp
        (by rw [← controlInner_def]; exact h (e ψ) hψ)
      rw [PiLp.inner_apply]; exact le_trans h1 (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ rfl))
    · rw [controlInner_def]; refine mul_nonneg T.base.hτ_pos.le ?_
      have h1 := h (e.symm ψ) (by simpa [K_lp] using hψ)
      rw [PiLp.inner_apply] at h1
      exact le_trans h1 (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ rfl))
  refine ⟨e u_lp, (hiff (e u_lp)).mpr (by simpa only [e.symm_apply_apply] using hu_vi),
    fun u hu ↦ ?_⟩
  rw [← e.apply_symm_apply u, hu_uniq (e.symm u) ((hiff u).mp hu)]

/-- **Existence and uniqueness of the truth optimality triple** `(ŷ*, p̂*, û*)` for `(\hat{P})`. -/
theorem existsUnique_tvOptimalityTriple (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    ∃! t : (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)),
      T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d t.1 t.2.1 t.2.2 := by
  obtain ⟨u, hu, hu_uniq⟩ := T.existsUnique_tvControlOptimal_of_maps hK hne hclosed hconv u_d
    (T.base.stateTrajectory y₀) (T.base.stateTrajectory 0)
    (T.tvAdjointTrajectory hK y_d) (T.tvAdjointTrajectory hK 0)
    (fun u₁ u₂ ↦ by rw [← T.base.stateTrajectory_sub, sub_self])
    (fun y₁ y₂ ↦ by rw [← T.tvAdjointTrajectory_sub, sub_self])
    (fun δu ↦ T.base.stateTrajectory_zero 0 δu)
    (fun δu k ↦ (T.base.isStateSolution_stateTrajectory 0 δu).2 k _)
    (fun δu k ↦ (T.base.isStateSolution_stateTrajectory 0 δu).2 k _)
    (fun δu k hk ↦ by simpa only [Pi.zero_apply, zero_sub] using
      (T.isTvAdjointSolution_tvAdjointTrajectory hK 0
        (T.base.stateTrajectory 0 δu)).1 k hk (T.base.stateTrajectory 0 δu k.succ))
    (fun δu ↦ by simpa only [Pi.zero_apply, zero_sub] using
      (T.isTvAdjointSolution_tvAdjointTrajectory hK 0
        (T.base.stateTrajectory 0 δu)).2 (T.base.stateTrajectory 0 δu (Fin.last K)))
    (fun δy k hk ↦ by simpa only [Pi.zero_apply, zero_sub] using
      (T.isTvAdjointSolution_tvAdjointTrajectory hK 0 δy).1 k hk _)
    (fun δy ↦ by simpa only [Pi.zero_apply, zero_sub] using
      (T.isTvAdjointSolution_tvAdjointTrajectory hK 0 δy).2 _)
  refine ⟨⟨T.base.stateTrajectory y₀ u, T.tvAdjointTrajectory hK y_d (T.base.stateTrajectory y₀ u),
      u⟩, ⟨T.base.isStateSolution_stateTrajectory y₀ u,
      T.isTvAdjointSolution_tvAdjointTrajectory hK y_d _, hu⟩, ?_⟩
  rintro ⟨y', p', u'⟩ ⟨hy', hp', hu'⟩
  dsimp only at hy' hp' hu'
  rw [T.base.isStateSolution_iff_eq_stateTrajectory] at hy'; subst hy'
  rw [T.isTvAdjointSolution_iff_eq_tvAdjointTrajectory] at hp'; subst hp'
  rw [hu_uniq u' hu']

/-- **Existence and uniqueness of the reduced optimality triple** given `y_N₀ ∈ Y_N` with
`m(y_N₀, φ) = m(y₀, φ)` on `Y_N`. -/
theorem existsUnique_reducedTvOptimalityTriple_of_init (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    {y₀ y_N₀ : Y} (hy₀_mem : y_N₀ ∈ Y_N)
    (hy₀_mass : ∀ φ ∈ Y_N, T.base.mass y_N₀ φ = T.base.mass y₀ φ)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    ∃! t : (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)),
      t.1 0 = y_N₀ ∧ T.IsReducedTvOptimalityTriple Y_N hK U_ad y₀ y_d u_d t.1 t.2.1 t.2.2 := by
  have htr0 := fun δy ↦ T.isReducedTvAdjointSolution_reducedTvAdjointTrajectory Y_N hK 0 δy
  obtain ⟨u, hu, hu_uniq⟩ := T.existsUnique_tvControlOptimal_of_maps hK hne hclosed hconv u_d
    (T.base.reducedStateTrajectory Y_N y_N₀) (T.base.reducedStateTrajectory Y_N 0)
    (T.reducedTvAdjointTrajectory Y_N hK y_d) (T.reducedTvAdjointTrajectory Y_N hK 0)
    (fun u₁ u₂ ↦ by rw [← T.base.reducedStateTrajectory_sub, sub_self])
    (fun y₁ y₂ ↦ by rw [← T.reducedTvAdjointTrajectory_sub, sub_self])
    (fun δu ↦ T.base.reducedStateTrajectory_zero Y_N 0 δu)
    (fun δu k ↦ by
      have := T.base.apply_reducedStateStep_eq Y_N
        (T.base.reducedStateTrajectory Y_N 0 δu k.castSucc) (δu k)
        (T.base.reducedStateTrajectory_mem Y_N Y_N.zero_mem δu k.succ)
      rwa [← T.base.reducedStateTrajectory_succ Y_N 0 δu k] at this)
    (fun δu k ↦ by
      have := T.base.apply_reducedStateStep_eq Y_N
        (T.base.reducedStateTrajectory Y_N 0 δu k.castSucc) (δu k)
        (T.reducedTvAdjointTrajectory_mem Y_N hK 0 (T.base.reducedStateTrajectory Y_N 0 δu) k)
      rwa [← T.base.reducedStateTrajectory_succ Y_N 0 δu k] at this)
    (fun δu k hk ↦ by
      simpa only [Pi.zero_apply, zero_sub] using
        (htr0 (T.base.reducedStateTrajectory Y_N 0 δu)).2.1 k hk _
          (T.base.reducedStateTrajectory_mem Y_N Y_N.zero_mem δu k.succ))
    (fun δu ↦ by
      simpa only [Pi.zero_apply, zero_sub] using
        (htr0 (T.base.reducedStateTrajectory Y_N 0 δu)).2.2 _
          (T.base.reducedStateTrajectory_mem Y_N Y_N.zero_mem δu (Fin.last K)))
    (fun δy k hk ↦ by
      simpa only [Pi.zero_apply, zero_sub] using
        (htr0 δy).2.1 k hk _ (T.reducedTvAdjointTrajectory_mem Y_N hK 0 δy k))
    (fun δy ↦ by
      simpa only [Pi.zero_apply, zero_sub] using
        (htr0 δy).2.2 _ (T.reducedTvAdjointTrajectory_mem Y_N hK 0 δy (ParabolicOcp.lastStep hK)))
  refine ⟨⟨T.base.reducedStateTrajectory Y_N y_N₀ u,
      T.reducedTvAdjointTrajectory Y_N hK y_d (T.base.reducedStateTrajectory Y_N y_N₀ u), u⟩,
    ⟨T.base.reducedStateTrajectory_zero Y_N y_N₀ u,
      T.base.isReducedStateSolution_reducedStateTrajectory Y_N hy₀_mem hy₀_mass u,
      T.isReducedTvAdjointSolution_reducedTvAdjointTrajectory Y_N hK y_d _, hu⟩, ?_⟩
  rintro ⟨y', p', u'⟩ ⟨h0, hy', hp', hu'⟩
  dsimp only at h0 hy' hp' hu'
  have hy_eq := T.base.eq_reducedStateTrajectory_of_init Y_N u' h0 hy'
  subst hy_eq
  rw [T.isReducedTvAdjointSolution_iff_eq] at hp'; subst hp'
  rw [hu_uniq u' hu']

/-- **Existence and uniqueness of the reduced optimality triple** `(ŷ_N*, p̂_N*, û_N*)` for
`(\hat{P}_N)` when `T.base.massBilin` is coercive on `Y_N`. -/
theorem existsUnique_reducedTvOptimalityTriple (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (T.base.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    ∃! t : (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)),
      T.IsReducedTvOptimalityTriple Y_N hK U_ad y₀ y_d u_d t.1 t.2.1 t.2.2 := by
  set y_N₀ := T.base.reducedInitProj Y_N hm y₀
  obtain ⟨t, ⟨-, ht⟩, ht_uniq⟩ := T.existsUnique_reducedTvOptimalityTriple_of_init Y_N hK
    hne hclosed hconv (T.base.reducedInitProj_mem Y_N hm y₀)
    (fun φ hφ ↦ T.base.apply_reducedInitProj_eq Y_N hm y₀ hφ) y_d u_d
  refine ⟨t, ht, fun s hs ↦ ht_uniq s ⟨?_, hs⟩⟩
  have hs0 : (s.1 0 : Y) - y_N₀ = 0 := by
    have hdiff := Y_N.sub_mem (hs.1.1 0) (T.base.reducedInitProj_mem Y_N hm y₀)
    have hm0 : T.base.mass (s.1 0 - y_N₀) (s.1 0 - y_N₀) = 0 := by
      rw [T.base.mass_sub_left, hs.1.2.1 _ hdiff,
        T.base.apply_reducedInitProj_eq Y_N hm y₀ hdiff, sub_self]
    obtain ⟨c, hc_pos, hc⟩ := hm
    have h1 := hc ⟨s.1 0 - y_N₀, hdiff⟩
    simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
      ParabolicOcp.massBilin_apply, hm0] at h1
    have hsq0 : ‖(⟨s.1 0 - y_N₀, hdiff⟩ : Y_N)‖ ^ 2 ≤ 0 :=
      le_of_mul_le_mul_left (by simpa only [mul_zero] using (by ring :
        c * ‖(⟨s.1 0 - y_N₀, hdiff⟩ : Y_N)‖ ^ 2 =
          c * ‖(⟨s.1 0 - y_N₀, hdiff⟩ : Y_N)‖ * ‖(⟨s.1 0 - y_N₀, hdiff⟩ : Y_N)‖).trans_le h1)
        hc_pos
    exact congr_arg Subtype.val
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
  exact sub_eq_zero.mp hs0

/-- Quadratic Taylor expansion of `tvCostFunctional` along trajectories satisfying the difference
state equation and time-varying adjoint equation. -/
theorem tvCostFunctional_sub_eq_of_eq (hK : 0 < K)
    {y_d : Fin K → Y} {u_d u v : Fin K → EuclideanSpace ℝ (Fin m)}
    {y_u y_v : Fin (K + 1) → Y} {p_u : Fin K → Y}
    (hy_zero : y_v 0 - y_u 0 = 0)
    (hz_step : ∀ k : Fin K,
      T.base.mass ((y_v k.succ - y_u k.succ) - (y_v k.castSucc - y_u k.castSucc)) (p_u k) +
        T.base.τ * T.base.a (y_v k.succ - y_u k.succ) (p_u k) =
        T.base.τ * T.base.controlForm (v k - u k) (p_u k))
    (hp_lt : ∀ (k : Fin K) (hk : k.val + 1 < K),
      T.base.mass (y_v k.succ - y_u k.succ) (p_u k - p_u ⟨k.val + 1, hk⟩) +
        T.base.τ * T.base.a (y_v k.succ - y_u k.succ) (p_u k) =
        T.base.τ * T.σ₁Step k * T.base.obsInner (y_d k - y_u k.succ) (y_v k.succ - y_u k.succ))
    (hp_last : T.base.mass (y_v (Fin.last K) - y_u (Fin.last K))
          (p_u (ParabolicOcp.lastStep hK)) +
        T.base.τ * T.base.a (y_v (Fin.last K) - y_u (Fin.last K))
          (p_u (ParabolicOcp.lastStep hK)) =
      (T.base.τ * T.σ₁Step (ParabolicOcp.lastStep hK) + T.base.σ₂) *
        T.base.obsInner (y_d (ParabolicOcp.lastStep hK) - y_u (Fin.last K))
          (y_v (Fin.last K) - y_u (Fin.last K))) :
    T.tvCostFunctional hK y_d u_d y_v v - T.tvCostFunctional hK y_d u_d y_u u =
      controlInner T.base.τ (T.tvLamSmul (u - u_d) - T.base.controlAdjoint p_u) (v - u) +
        ((T.base.τ / 2) * ∑ k : Fin K, T.σ₁Step k *
            T.base.obsInner (y_v k.succ - y_u k.succ) (y_v k.succ - y_u k.succ) +
          (T.base.σ₂ / 2) * T.base.obsInner (y_v (Fin.last K) - y_u (Fin.last K))
            (y_v (Fin.last K) - y_u (Fin.last K)) +
          (T.base.τ / 2) * ∑ k : Fin K, T.lamStep k * ‖v k - u k‖ ^ 2) := by
  have hobs_quad : ∀ a b c : Y,
      T.base.obsInner (b - c) (b - c) - T.base.obsInner (a - c) (a - c) =
        2 * T.base.obsInner (a - c) (b - a) + T.base.obsInner (b - a) (b - a) := fun a b c ↦ by
    rw [show b - c = (a - c) + (b - a) by abel, ParabolicOcp.obsInner_def,
      ParabolicOcp.obsInner_def, ParabolicOcp.obsInner_def, ParabolicOcp.obsInner_def, map_add,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (T.base.obs (b - a)) (T.base.obs (a - c))]; ring
  have hctrl_quad : ∀ k : Fin K,
      ‖v k - u_d k‖ ^ 2 - ‖u k - u_d k‖ ^ 2 =
        2 * ⟪u k - u_d k, v k - u k⟫_ℝ + ‖v k - u k‖ ^ 2 := fun k ↦ by
    rw [show v k - u_d k = (u k - u_d k) + (v k - u k) by abel, norm_add_sq_real]; ring
  have hdual := T.tv_sum_obsInner_eq_controlInner_of_eq hK (y_d := y_d) (y := y_u) (p := p_u)
    (z := y_v - y_u) (h := v - u) hy_zero hz_step hp_lt hp_last
  simp only [Pi.sub_apply] at hdual
  have hinner_split :
      controlInner T.base.τ (T.tvLamSmul (u - u_d) - T.base.controlAdjoint p_u) (v - u) =
        T.base.τ * ∑ k : Fin K, T.lamStep k * ⟪u k - u_d k, v k - u k⟫_ℝ -
          controlInner T.base.τ (T.base.controlAdjoint p_u) (v - u) := by
    rw [controlInner_sub_left]; congr 1
    rw [controlInner_def]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [tvLamSmul_apply, Pi.sub_apply, real_inner_smul_left]
  have hsum_obs :
      ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (y_v k.succ - y_d k) (y_v k.succ - y_d k) -
        ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (y_u k.succ - y_d k) (y_u k.succ - y_d k) =
      2 * ∑ k : Fin K,
          T.σ₁Step k * T.base.obsInner (y_u k.succ - y_d k) (y_v k.succ - y_u k.succ) +
        ∑ k : Fin K,
          T.σ₁Step k * T.base.obsInner (y_v k.succ - y_u k.succ) (y_v k.succ - y_u k.succ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, hobs_quad (y_u k.succ) (y_v k.succ) (y_d k)]; ring
  have hsum_ctrl :
      ∑ k : Fin K, T.lamStep k * ‖v k - u_d k‖ ^ 2 -
        ∑ k : Fin K, T.lamStep k * ‖u k - u_d k‖ ^ 2 =
      2 * ∑ k : Fin K, T.lamStep k * ⟪u k - u_d k, v k - u k⟫_ℝ +
        ∑ k : Fin K, T.lamStep k * ‖v k - u k‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, hctrl_quad k]; ring
  have hlast_obs := hobs_quad (y_u (Fin.last K)) (y_v (Fin.last K)) (y_d (ParabolicOcp.lastStep hK))
  rw [tvCostFunctional_def, tvCostFunctional_def, hinner_split]
  linarith [show (T.base.τ / 2) * ∑ k : Fin K,
        T.σ₁Step k * T.base.obsInner (y_v k.succ - y_d k) (y_v k.succ - y_d k) -
      (T.base.τ / 2) * ∑ k : Fin K,
        T.σ₁Step k * T.base.obsInner (y_u k.succ - y_d k) (y_u k.succ - y_d k) =
    T.base.τ * ∑ k : Fin K,
        T.σ₁Step k * T.base.obsInner (y_u k.succ - y_d k) (y_v k.succ - y_u k.succ) +
      (T.base.τ / 2) * ∑ k : Fin K,
        T.σ₁Step k * T.base.obsInner (y_v k.succ - y_u k.succ) (y_v k.succ - y_u k.succ) by
      rw [← mul_sub, hsum_obs]; ring,
    show (T.base.τ / 2) * ∑ k : Fin K, T.lamStep k * ‖v k - u_d k‖ ^ 2 -
      (T.base.τ / 2) * ∑ k : Fin K, T.lamStep k * ‖u k - u_d k‖ ^ 2 =
    T.base.τ * ∑ k : Fin K, T.lamStep k * ⟪u k - u_d k, v k - u k⟫_ℝ +
      (T.base.τ / 2) * ∑ k : Fin K, T.lamStep k * ‖v k - u k‖ ^ 2 by
      rw [← mul_sub, hsum_ctrl]; ring,
    show (T.base.σ₂ / 2) * T.base.obsInner (y_v (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
          (y_v (Fin.last K) - y_d (ParabolicOcp.lastStep hK)) -
      (T.base.σ₂ / 2) * T.base.obsInner (y_u (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
          (y_u (Fin.last K) - y_d (ParabolicOcp.lastStep hK)) =
    T.base.σ₂ * T.base.obsInner (y_u (Fin.last K) - y_d (ParabolicOcp.lastStep hK))
        (y_v (Fin.last K) - y_u (Fin.last K)) +
      (T.base.σ₂ / 2) * T.base.obsInner (y_v (Fin.last K) - y_u (Fin.last K))
        (y_v (Fin.last K) - y_u (Fin.last K)) by
      rw [← mul_sub, hlast_obs]; ring]

private lemma isMinOn_tvCostFunctional_iff_of_maps (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (stateMap homStateMap : (Fin K → EuclideanSpace ℝ (Fin m)) → (Fin (K + 1) → Y))
    (p : Fin K → Y) {u : Fin K → EuclideanSpace ℝ (Fin m)} (hu : u ∈ U_ad)
    (hstate_aff : ∀ (t : ℝ) δu, stateMap (u + t • δu) - stateMap u = t • homStateMap δu)
    (hexp : ∀ v, T.tvCostFunctional hK y_d u_d (stateMap v) v -
        T.tvCostFunctional hK y_d u_d (stateMap u) u =
      controlInner T.base.τ (T.tvLamSmul (u - u_d) - T.base.controlAdjoint p) (v - u) +
        ((T.base.τ / 2) * ∑ k : Fin K, T.σ₁Step k *
            T.base.obsInner (stateMap v k.succ - stateMap u k.succ)
              (stateMap v k.succ - stateMap u k.succ) +
          (T.base.σ₂ / 2) * T.base.obsInner (stateMap v (Fin.last K) - stateMap u (Fin.last K))
            (stateMap v (Fin.last K) - stateMap u (Fin.last K)) +
          (T.base.τ / 2) * ∑ k : Fin K, T.lamStep k * ‖v k - u k‖ ^ 2)) :
    IsMinOn (fun v ↦ T.tvCostFunctional hK y_d u_d (stateMap v) v) U_ad u ↔
      T.IsTvControlOptimal U_ad u_d p u := by
  rw [isTvControlOptimal_iff]; simp only [hu, true_and]
  refine ⟨fun hmin v hv ↦ ?_, fun hvi v hv ↦ ?_⟩
  · set g := T.tvLamSmul (u - u_d) - T.base.controlAdjoint p
    set a : ℝ := controlInner T.base.τ g (v - u); set z := homStateMap (v - u)
    set b : ℝ := (T.base.τ / 2) * ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (z k.succ) (z k.succ) +
        (T.base.σ₂ / 2) * T.base.obsInner (z (Fin.last K)) (z (Fin.last K)) +
        (T.base.τ / 2) * ∑ k : Fin K, T.lamStep k * ‖v k - u k‖ ^ 2
    have hb_nn : 0 ≤ b := by
      have h1 : 0 ≤ ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (z k.succ) (z k.succ) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (T.hσ₁_step_nonneg k) (T.base.obsInner_self_nonneg _)
      have h2 := T.base.obsInner_self_nonneg (z (Fin.last K))
      have h3 : 0 ≤ ∑ k : Fin K, T.lamStep k * ‖v k - u k‖ ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (T.hlam_step_nonneg k) (sq_nonneg _)
      have hτ := T.base.hτ_pos.le; have hσ₂ := T.base.hσ₂_nonneg; positivity
    have hlin : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ a + t * b := fun t ht0 ht1 ↦ by
      have hmem : u + t • (v - u) ∈ U_ad := by
        rw [show u + t • (v - u) = (1 - t) • u + t • v by module]
        exact hconv hu hv (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
      have hle : T.tvCostFunctional hK y_d u_d (stateMap u) u ≤
        T.tvCostFunctional hK y_d u_d (stateMap (u + t • (v - u))) (u + t • (v - u)) := hmin hmem
      have htraj := hstate_aff t (v - u)
      have h_obs : ∀ i : Fin (K + 1),
          T.base.obsInner (stateMap (u + t • (v - u)) i - stateMap u i)
            (stateMap (u + t • (v - u)) i - stateMap u i) = t ^ 2 * T.base.obsInner (z i) (z i) :=
        fun i ↦ by
          have hi := congr_fun htraj i; simp only [Pi.sub_apply, Pi.smul_apply] at hi
          rw [hi, ParabolicOcp.obsInner_def, ParabolicOcp.obsInner_def, map_smul,
            real_inner_smul_left, real_inner_smul_right]; ring
      have hexp_t := hexp (u + t • (v - u))
      rw [show u + t • (v - u) - u = t • (v - u) by abel, controlInner_smul_right] at hexp_t
      have hsum1 : ∑ k : Fin K, T.σ₁Step k *
            T.base.obsInner (stateMap (u + t • (v - u)) k.succ - stateMap u k.succ)
              (stateMap (u + t • (v - u)) k.succ - stateMap u k.succ) =
          t ^ 2 * ∑ k : Fin K, T.σ₁Step k * T.base.obsInner (z k.succ) (z k.succ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [h_obs k.succ]; ring
      have hsum2 : ∑ k : Fin K, T.lamStep k * ‖(u + t • (v - u)) k - u k‖ ^ 2 =
          t ^ 2 * ∑ k : Fin K, T.lamStep k * ‖v k - u k‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht0.le, mul_pow]; ring
      rw [hsum1, hsum2, h_obs (Fin.last K)] at hexp_t
      exact (mul_nonneg_iff_of_pos_left ht0).mp (by dsimp only [a, b, g]; linarith)
    by_contra ha; push Not at ha
    rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
    · linarith [hlin 1 zero_lt_one le_rfl]
    · set t : ℝ := min 1 ((-a) / (2 * b))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by linarith))
      have htb : t * b ≤ (-a) / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hb_pos.le).trans_eq
          (by field_simp [hb_pos.ne'])
      linarith [hlin t ht0 (min_le_left _ _)]
  · have hexp_v := hexp v; have h1 := hvi v hv
    have h2 : 0 ≤ ∑ k : Fin K, T.σ₁Step k *
        T.base.obsInner (stateMap v k.succ - stateMap u k.succ)
          (stateMap v k.succ - stateMap u k.succ) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (T.hσ₁_step_nonneg k) (T.base.obsInner_self_nonneg _)
    have h3 := T.base.obsInner_self_nonneg (stateMap v (Fin.last K) - stateMap u (Fin.last K))
    have h4 : 0 ≤ ∑ k : Fin K, T.lamStep k * ‖v k - u k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (T.hlam_step_nonneg k) (sq_nonneg _)
    have hτ := T.base.hτ_pos.le; have hσ₂ := T.base.hσ₂_nonneg
    have hq : 0 ≤ (T.base.τ / 2) * ∑ k : Fin K, T.σ₁Step k *
            T.base.obsInner (stateMap v k.succ - stateMap u k.succ)
              (stateMap v k.succ - stateMap u k.succ) +
          (T.base.σ₂ / 2) * T.base.obsInner (stateMap v (Fin.last K) - stateMap u (Fin.last K))
            (stateMap v (Fin.last K) - stateMap u (Fin.last K)) +
          (T.base.τ / 2) * ∑ k : Fin K, T.lamStep k * ‖v k - u k‖ ^ 2 := by positivity
    change T.tvCostFunctional hK y_d u_d (stateMap u) u ≤
      T.tvCostFunctional hK y_d u_d (stateMap v) v
    linarith

/-- **KKT necessity and sufficiency** for the truth time-varying problem `(\hat{P})`. -/
theorem isMinOn_tvCostFunctional_iff (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    {u : Fin K → EuclideanSpace ℝ (Fin m)} (hu : u ∈ U_ad) :
    IsMinOn (fun v ↦ T.tvCostFunctional hK y_d u_d (T.base.stateTrajectory y₀ v) v) U_ad u ↔
      T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d (T.base.stateTrajectory y₀ u)
        (T.tvAdjointTrajectory hK y_d (T.base.stateTrajectory y₀ u)) u := by
  set y := T.base.stateTrajectory y₀ u; set p := T.tvAdjointTrajectory hK y_d y
  have hsy : T.base.IsStateSolution y₀ u y := T.base.isStateSolution_stateTrajectory y₀ u
  have htr : T.IsTvAdjointSolution hK y_d y p := T.isTvAdjointSolution_tvAdjointTrajectory hK y_d y
  rw [isTvOptimalityTriple_iff]
  simp only [hsy, htr, true_and]
  refine T.isMinOn_tvCostFunctional_iff_of_maps hK hconv y_d u_d
    (T.base.stateTrajectory y₀) (T.base.stateTrajectory 0) p hu
    (fun t δu ↦ by
      rw [← T.base.stateTrajectory_sub, sub_self, add_sub_cancel_left]
      simpa only [smul_zero] using T.base.stateTrajectory_smul t 0 δu)
    fun v ↦ T.tvCostFunctional_sub_eq_of_eq hK (by simp) (fun k ↦ ?_)
      (fun k hk ↦ htr.1 k hk _) (htr.2 _)
  have h1 := (T.base.isStateSolution_stateTrajectory y₀ v).2 k (p k)
  have h2 := (T.base.isStateSolution_stateTrajectory y₀ u).2 k (p k)
  rw [show (T.base.stateTrajectory y₀ v k.succ - y k.succ) -
      (T.base.stateTrajectory y₀ v k.castSucc - y k.castSucc) =
      (T.base.stateTrajectory y₀ v k.succ - T.base.stateTrajectory y₀ v k.castSucc) -
      (y k.succ - y k.castSucc) by abel,
    T.base.mass_sub_left, map_sub, sub_apply, T.base.controlForm_sub_left]; linarith

/-- **KKT necessity and sufficiency** for the reduced time-varying problem `(\hat{P}_N)`. -/
theorem isMinOn_reducedTvCostFunctional_iff (Y_N : Submodule ℝ Y) [CompleteSpace Y_N] (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} (hconv : Convex ℝ U_ad)
    {y₀ y_N₀ : Y} (hy₀_mem : y_N₀ ∈ Y_N)
    (hy₀_mass : ∀ φ ∈ Y_N, T.base.mass y_N₀ φ = T.base.mass y₀ φ)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    {u : Fin K → EuclideanSpace ℝ (Fin m)} (hu : u ∈ U_ad) :
    IsMinOn (fun v ↦ T.tvCostFunctional hK y_d u_d
        (T.base.reducedStateTrajectory Y_N y_N₀ v) v) U_ad u ↔
      T.IsReducedTvOptimalityTriple Y_N hK U_ad y₀ y_d u_d
        (T.base.reducedStateTrajectory Y_N y_N₀ u)
        (T.reducedTvAdjointTrajectory Y_N hK y_d (T.base.reducedStateTrajectory Y_N y_N₀ u)) u := by
  set y := T.base.reducedStateTrajectory Y_N y_N₀ u
  set p := T.reducedTvAdjointTrajectory Y_N hK y_d y
  have hsy : T.base.IsReducedStateSolution Y_N y₀ u y :=
    T.base.isReducedStateSolution_reducedStateTrajectory Y_N hy₀_mem hy₀_mass u
  have htr : T.IsReducedTvAdjointSolution Y_N hK y_d y p :=
    T.isReducedTvAdjointSolution_reducedTvAdjointTrajectory Y_N hK y_d y
  rw [isReducedTvOptimalityTriple_iff]
  simp only [hsy, htr, true_and]
  refine T.isMinOn_tvCostFunctional_iff_of_maps hK hconv y_d u_d
    (T.base.reducedStateTrajectory Y_N y_N₀) (T.base.reducedStateTrajectory Y_N 0) p hu
    (fun t δu ↦ by
      rw [← T.base.reducedStateTrajectory_sub, sub_self, add_sub_cancel_left]
      simpa only [smul_zero] using T.base.reducedStateTrajectory_smul Y_N t 0 δu)
    fun v ↦ T.tvCostFunctional_sub_eq_of_eq hK (by simp) (fun k ↦ ?_)
      (fun k hk ↦ htr.2.1 k hk _ (Y_N.sub_mem
        (T.base.reducedStateTrajectory_mem Y_N hy₀_mem v k.succ)
        (T.base.reducedStateTrajectory_mem Y_N hy₀_mem u k.succ)))
      (htr.2.2 _ (Y_N.sub_mem
        (T.base.reducedStateTrajectory_mem Y_N hy₀_mem v (Fin.last K))
        (T.base.reducedStateTrajectory_mem Y_N hy₀_mem u (Fin.last K))))
  have h1 := T.base.apply_reducedStateStep_eq Y_N
    (T.base.reducedStateTrajectory Y_N y_N₀ v k.castSucc) (v k) (htr.1 k)
  have h2 := T.base.apply_reducedStateStep_eq Y_N (y k.castSucc) (u k) (htr.1 k)
  rw [← T.base.reducedStateTrajectory_succ Y_N y_N₀ v k] at h1
  rw [← T.base.reducedStateTrajectory_succ Y_N y_N₀ u k] at h2
  rw [show (T.base.reducedStateTrajectory Y_N y_N₀ v k.succ - y k.succ) -
      (T.base.reducedStateTrajectory Y_N y_N₀ v k.castSucc - y k.castSucc) =
      (T.base.reducedStateTrajectory Y_N y_N₀ v k.succ -
        T.base.reducedStateTrajectory Y_N y_N₀ v k.castSucc) -
      (y k.succ - y k.castSucc) by abel,
    T.base.mass_sub_left, map_sub, sub_apply, T.base.controlForm_sub_left]; linarith

/-- Unique truth optimality triple `(ŷ*, p̂*, û*)` solving `(\hat{P})`. -/
def tvOptimalTriple (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)) :=
  (T.existsUnique_tvOptimalityTriple hK hne hclosed hconv y₀ y_d u_d).choose

theorem tvOptimalTriple_spec (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    let t := T.tvOptimalTriple hK hne hclosed hconv y₀ y_d u_d
    T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d t.1 t.2.1 t.2.2 :=
  (T.existsUnique_tvOptimalityTriple hK hne hclosed hconv y₀ y_d u_d).choose_spec.1

theorem eq_tvOptimalTriple (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    {y₀ : Y} {y_d : Fin K → Y} {u_d : Fin K → EuclideanSpace ℝ (Fin m)}
    {y : Fin (K + 1) → Y} {p : Fin K → Y} {u : Fin K → EuclideanSpace ℝ (Fin m)}
    (ht : T.IsTvOptimalityTriple hK U_ad y₀ y_d u_d y p u) :
    (y, p, u) = T.tvOptimalTriple hK hne hclosed hconv y₀ y_d u_d :=
  (T.existsUnique_tvOptimalityTriple hK hne hclosed hconv y₀ y_d u_d).choose_spec.2 (y, p, u) ht

/-- Truth optimal value `\hat{J}*(y₀)` of `(\hat{P})`. -/
def tvOptimalValue (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let t := T.tvOptimalTriple hK hne hclosed hconv y₀ y_d u_d
  T.tvCostFunctional hK y_d u_d t.1 t.2.2

theorem tvOptimalValue_def (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    T.tvOptimalValue hK hne hclosed hconv y₀ y_d u_d =
      T.tvCostFunctional hK y_d u_d
        (T.tvOptimalTriple hK hne hclosed hconv y₀ y_d u_d).1
        (T.tvOptimalTriple hK hne hclosed hconv y₀ y_d u_d).2.2 := by rfl

/-- Unique reduced optimality triple `(ŷ_N*, p̂_N*, û_N*)` solving `(\hat{P}_N)`. -/
def reducedTvOptimalTriple (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (T.base.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)) :=
  (T.existsUnique_reducedTvOptimalityTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).choose

theorem reducedTvOptimalTriple_spec (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (T.base.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    let t := T.reducedTvOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
    T.IsReducedTvOptimalityTriple Y_N hK U_ad y₀ y_d u_d t.1 t.2.1 t.2.2 :=
  (T.existsUnique_reducedTvOptimalityTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).choose_spec.1

theorem eq_reducedTvOptimalTriple (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (T.base.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    {y₀ : Y} {y_d : Fin K → Y} {u_d : Fin K → EuclideanSpace ℝ (Fin m)}
    {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y} {u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    (ht : T.IsReducedTvOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N) :
    (y_N, p_N, u_N) = T.reducedTvOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d :=
  (T.existsUnique_reducedTvOptimalityTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).choose_spec.2
    (y_N, p_N, u_N) ht

/-- Reduced optimal value `\hat{J}_N*(y_{N,0})` of `(\hat{P}_N)`. -/
def reducedTvOptimalValue (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (T.base.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let t := T.reducedTvOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
  T.tvCostFunctional hK y_d u_d t.1 t.2.2

theorem reducedTvOptimalValue_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (T.base.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    T.reducedTvOptimalValue Y_N hm hK hne hclosed hconv y₀ y_d u_d =
      T.tvCostFunctional hK y_d u_d
        (T.reducedTvOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).1
        (T.reducedTvOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).2.2 := by rfl

end TimeVaryingParabolicOcp

end Papers.arxiv_2111_00597
