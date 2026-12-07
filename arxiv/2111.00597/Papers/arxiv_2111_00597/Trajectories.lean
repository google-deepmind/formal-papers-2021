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
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.Optimization.Control.StateRollout

/-!
# Forward State and Backward Adjoint Trajectories

Constructs the single-step implicit Euler forward state solver, infinite-horizon and closed-loop
MPC state rollouts via `Dynamics.stateRollout`, finite-horizon state and backward adjoint
trajectories, and the discrete energy stability estimates shared by truth and reduced-basis
trajectories from Sections 1.4, 1.5, and 2.2 of Saskia Dietze and Martin A. Grepl, *"Reduced
Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations"*
(`arXiv:2111.00597v2`, updated `2022-10-25`, compiled source `rb_mpc_arxiv.tex`).

## Main declarations

- `Papers.arxiv_2111_00597.ParabolicOcp.stateStep`,
  `Papers.arxiv_2111_00597.ParabolicOcp.stateTrajectory`,
  `Papers.arxiv_2111_00597.ParabolicOcp.infiniteStateTrajectory`,
  `Papers.arxiv_2111_00597.ParabolicOcp.closedLoopTrajectory`: forward implicit Euler solver
  and rollouts.
- `Papers.arxiv_2111_00597.ParabolicOcp.IsInfiniteStateSolution`,
  `Papers.arxiv_2111_00597.ParabolicOcp.isInfiniteStateSolution_iff_eq`,
  `Papers.arxiv_2111_00597.ParabolicOcp.isClosedLoopTrajectory_iff_eq`,
  `Papers.arxiv_2111_00597.ParabolicOcp.isStateSolution_iff_eq_stateTrajectory`: characterization
  and uniqueness of discrete state trajectories.
- `Papers.arxiv_2111_00597.ParabolicOcp.mass_last_add_sum_a_le_of_stateEq`: discrete energy
  stability bound for homogeneous forward state trajectories.
- `Papers.arxiv_2111_00597.ParabolicOcp.adjointStep`,
  `Papers.arxiv_2111_00597.ParabolicOcp.adjointTrajectory`,
  `Papers.arxiv_2111_00597.ParabolicOcp.sum_a_adjoint_le_of_adjointEq`: backward discrete
  adjoint solver and energy stability estimate.

## Source correspondence

- `rb_mpc_arxiv.tex`:
  - Section 1.4 (`eq:FE_OCP`–`eq:FE_OCPSystem`, `eq:FE_PDEConstraint`): `stateStep`,
    `stateTrajectory`, `infiniteStateTrajectory`, `adjointStep`, `adjointTrajectory`.
  - Section 1.5 (`eq:ClosedLoopSystem`): `closedLoopTrajectory`, `isClosedLoopTrajectory_iff_eq`.
  - Section 2.2 (`lem:Hilfslem_OptStateErr`, `lem:Hilfslem_OptAdjErr`):
    `mass_last_add_sum_a_le_of_stateEq`, `sum_a_adjoint_le_of_adjointEq`.

## Formalization Notes

None.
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

/-! ### 1. Discrete Telescoping Helpers -/

private lemma sum_fin_succ_sub_castSucc :
    ∀ {N : ℕ} (f : Fin (N + 1) → ℝ),
      ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0
  | 0, f => by simp
  | N + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc (fun i : Fin (N + 1) ↦ f i.castSucc)
    have hcongr : ∑ i : Fin N, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin N, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hcongr, ih]
    have h2 : (Fin.last N : Fin (N + 1)).succ = Fin.last (N + 1) := rfl
    have h3 : (0 : Fin (N + 1)).castSucc = 0 := rfl
    rw [h2, h3]
    ring

/-- Telescoping identity for backward finite differences:
`∑ k : Fin K, (if hk : k.val + 1 < K then f k - f ⟨k.val + 1, hk⟩ else f k) = f ⟨0, hK⟩`. -/
theorem sum_backward_diff_eq (hK : 0 < K) (f : Fin K → ℝ) :
    ∑ k : Fin K, (if hk : k.val + 1 < K then f k - f ⟨k.val + 1, hk⟩ else f k) = f ⟨0, hK⟩ := by
  let q : Fin (K + 1) → ℝ := fun i ↦ if hi : i.val < K then f ⟨i.val, hi⟩ else 0
  have hterm : ∀ k : Fin K,
      (if hk : k.val + 1 < K then f k - f ⟨k.val + 1, hk⟩ else f k) =
        q k.castSucc - q k.succ := by
    intro k
    have hk_q : q k.castSucc = f k := by
      simp only [q, Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta]
    rw [hk_q]
    by_cases hk : k.val + 1 < K
    · simp only [hk, ↓reduceDIte, q, Fin.val_succ]
    · simp only [hk, ↓reduceDIte, q, Fin.val_succ, sub_zero]
  simp_rw [hterm]
  have htel := sum_fin_succ_sub_castSucc q
  have hneg : ∑ k : Fin K, (q k.castSucc - q k.succ) =
      -∑ k : Fin K, (q k.succ - q k.castSucc) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hq0 : q 0 = f ⟨0, hK⟩ := by simp [q, hK]
  have hqK : q (Fin.last K) = 0 := by simp [q]
  linarith

/-! ### 2. Truth Forward State Step, Infinite Rollouts, and Finite Trajectories -/

/-- Single implicit Euler state step solving `m(y - y_prev, φ) + τ a(y, φ) = τ b(u, φ)` for all
`φ : Y` via Lax–Milgram on `S.stepForm`. -/
def stateStep (y_prev : Y) (u_k : EuclideanSpace ℝ (Fin m)) : Y :=
  S.isCoercive_stepForm.solutionOfFunctional
    (S.embed.gelfandDual (S.embed y_prev) + S.τ • S.controlDual u_k)

theorem stateStep_def (y_prev : Y) (u_k : EuclideanSpace ℝ (Fin m)) :
    S.stateStep y_prev u_k = S.isCoercive_stepForm.solutionOfFunctional
      (S.embed.gelfandDual (S.embed y_prev) + S.τ • S.controlDual u_k) := by rfl

theorem apply_stateStep_eq (y_prev : Y) (u_k : EuclideanSpace ℝ (Fin m)) (φ : Y) :
    S.mass (S.stateStep y_prev u_k - y_prev) φ + S.τ * S.a (S.stateStep y_prev u_k) φ =
      S.τ * S.controlForm u_k φ := by
  have h := S.isCoercive_stepForm.apply_solutionOfFunctional_eq
    (S.embed.gelfandDual (S.embed y_prev) + S.τ • S.controlDual u_k) φ
  rw [← stateStep_def, stepForm_apply, add_apply,
    ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
    controlDual_apply, ← mass_def] at h
  rw [S.mass_sub_left]
  linarith

theorem eq_stateStep {y_prev y : Y} {u_k : EuclideanSpace ℝ (Fin m)}
    (hy : ∀ φ : Y, S.mass (y - y_prev) φ + S.τ * S.a y φ = S.τ * S.controlForm u_k φ) :
    y = S.stateStep y_prev u_k := by
  rw [stateStep_def]
  refine S.isCoercive_stepForm.eq_solutionOfFunctional fun φ ↦ ?_
  have h := hy φ
  rw [S.mass_sub_left] at h
  rw [stepForm_apply, add_apply, ContinuousLinearMap.gelfandDual_apply,
    smul_apply, smul_eq_mul, controlDual_apply, ← mass_def]
  linarith

/-- Infinite-horizon discrete state trajectory (`eq:FE_PDEConstraint`) implemented via
`PaperLib.Dynamics.stateRollout`. -/
def infiniteStateTrajectory (y₀ : Y) (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℕ → Y :=
  PaperLib.Dynamics.stateRollout (fun _ y v ↦ S.stateStep y v) y₀ u

theorem infiniteStateTrajectory_def (y₀ : Y) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    S.infiniteStateTrajectory y₀ u =
      PaperLib.Dynamics.stateRollout (fun _ y v ↦ S.stateStep y v) y₀ u := by rfl

@[simp, grind =]
theorem infiniteStateTrajectory_zero (y₀ : Y) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    S.infiniteStateTrajectory y₀ u 0 = y₀ := by rfl

@[simp, grind =]
theorem infiniteStateTrajectory_succ (y₀ : Y) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    S.infiniteStateTrajectory y₀ u (k + 1) =
      S.stateStep (S.infiniteStateTrajectory y₀ u k) (u k) := by rfl

/-- Infinite-horizon discrete PDE state constraint (`eq:FE_PDEConstraint`). -/
@[expose] def IsInfiniteStateSolution (y₀ : Y) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (y : ℕ → Y) : Prop :=
  y 0 = y₀ ∧
    ∀ (k : ℕ) (φ : Y),
      S.mass (y (k + 1) - y k) φ + S.τ * S.a (y (k + 1)) φ = S.τ * S.controlForm (u k) φ

theorem isInfiniteStateSolution_def (y₀ : Y) (u : ℕ → EuclideanSpace ℝ (Fin m)) (y : ℕ → Y) :
    S.IsInfiniteStateSolution y₀ u y =
      (y 0 = y₀ ∧ ∀ (k : ℕ) (φ : Y),
        S.mass (y (k + 1) - y k) φ + S.τ * S.a (y (k + 1)) φ = S.τ * S.controlForm (u k) φ) := by
  rfl

theorem isInfiniteStateSolution_iff_eq (y₀ : Y) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (y : ℕ → Y) :
    S.IsInfiniteStateSolution y₀ u y ↔ y = S.infiniteStateTrajectory y₀ u := by
  rw [infiniteStateTrajectory_def, ← PaperLib.Dynamics.isStateTrajectory_iff_eq_stateRollout]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  exact ⟨fun h ↦ S.eq_stateStep h, fun h φ ↦ h ▸ S.apply_stateStep_eq (y k) (u k) φ⟩

/-- Closed-loop trajectory `y_κ` (`eq:ClosedLoopSystem`) under a feedback law
`κ : Y → EuclideanSpace ℝ (Fin m)`, defined via `PaperLib.Dynamics.stateRollout`. -/
def closedLoopTrajectory (κ : Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) : ℕ → Y :=
  PaperLib.Dynamics.stateRollout (fun _ y _ ↦ S.stateStep y (κ y)) y₀ (fun _ ↦ 0)

theorem closedLoopTrajectory_def (κ : Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.closedLoopTrajectory κ y₀ =
      PaperLib.Dynamics.stateRollout (fun _ y _ ↦ S.stateStep y (κ y)) y₀ (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem closedLoopTrajectory_zero (κ : Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.closedLoopTrajectory κ y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem closedLoopTrajectory_succ (κ : Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) (k : ℕ) :
    S.closedLoopTrajectory κ y₀ (k + 1) =
      S.stateStep (S.closedLoopTrajectory κ y₀ k) (κ (S.closedLoopTrajectory κ y₀ k)) := by rfl

theorem closedLoopTrajectory_eq_infiniteStateTrajectory (κ : Y → EuclideanSpace ℝ (Fin m))
    (y₀ : Y) :
    S.closedLoopTrajectory κ y₀ =
      S.infiniteStateTrajectory y₀ (fun k ↦ κ (S.closedLoopTrajectory κ y₀ k)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [closedLoopTrajectory_succ, infiniteStateTrajectory_succ, ih]

theorem isClosedLoopTrajectory_iff_eq (κ : Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) (y : ℕ → Y) :
    (y 0 = y₀ ∧
      ∀ (k : ℕ) (φ : Y),
        S.mass (y (k + 1) - y k) φ + S.τ * S.a (y (k + 1)) φ =
          S.τ * S.controlForm (κ (y k)) φ) ↔
      y = S.closedLoopTrajectory κ y₀ := by
  rw [closedLoopTrajectory_def, ← PaperLib.Dynamics.isStateTrajectory_iff_eq_stateRollout]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  exact ⟨fun h ↦ S.eq_stateStep h, fun h φ ↦ h ▸ S.apply_stateStep_eq (y k) (κ (y k)) φ⟩

/-- Finite-horizon discrete state trajectory solving `IsStateSolution y₀ u`. -/
def stateTrajectory (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin (K + 1)) : Y :=
  S.infiniteStateTrajectory y₀ (fun i ↦ if hi : i < K then u ⟨i, hi⟩ else 0) k.val

theorem stateTrajectory_def (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.stateTrajectory y₀ u =
      fun k : Fin (K + 1) ↦
        S.infiniteStateTrajectory y₀ (fun i ↦ if hi : i < K then u ⟨i, hi⟩ else 0) k.val := by rfl

@[simp, grind =]
theorem stateTrajectory_zero (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.stateTrajectory y₀ u 0 = y₀ := by rfl

@[simp, grind =]
theorem stateTrajectory_succ (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    S.stateTrajectory y₀ u k.succ =
      S.stateStep (S.stateTrajectory y₀ u k.castSucc) (u k) := by
  simp only [stateTrajectory_def, Fin.val_succ, infiniteStateTrajectory_succ, k.isLt, ↓reduceDIte,
    Fin.eta, Fin.val_castSucc]

theorem isStateSolution_stateTrajectory (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.IsStateSolution y₀ u (S.stateTrajectory y₀ u) := by
  refine ⟨S.stateTrajectory_zero y₀ u, fun k φ ↦ ?_⟩
  rw [S.stateTrajectory_succ]
  exact S.apply_stateStep_eq (S.stateTrajectory y₀ u k.castSucc) (u k) φ

theorem isStateSolution_iff_eq_stateTrajectory (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) :
    S.IsStateSolution y₀ u y ↔ y = S.stateTrajectory y₀ u := by
  refine ⟨fun ⟨hy0, hstep⟩ ↦ ?_, fun h ↦ h ▸ S.isStateSolution_stateTrajectory y₀ u⟩
  funext ⟨i, hi⟩
  induction i with
  | zero => exact hy0
  | succ i ih =>
    have hiK : i < K := Nat.lt_of_succ_lt_succ hi
    have hstep_i := S.eq_stateStep (hstep ⟨i, hiK⟩)
    have ih' := ih (Nat.lt_of_succ_lt hi)
    have hcast : (⟨i, hiK⟩ : Fin K).castSucc = ⟨i, Nat.lt_of_succ_lt hi⟩ := rfl
    change y (⟨i, hiK⟩ : Fin K).succ = S.stateTrajectory y₀ u (⟨i, hiK⟩ : Fin K).succ
    rw [S.stateTrajectory_succ, hstep_i, hcast, ih']

theorem stateTrajectory_add (y₁ y₂ : Y) (u₁ u₂ : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.stateTrajectory (y₁ + y₂) (u₁ + u₂) =
      S.stateTrajectory y₁ u₁ + S.stateTrajectory y₂ u₂ := by
  symm
  rw [← S.isStateSolution_iff_eq_stateTrajectory]
  refine ⟨by simp, fun k φ ↦ ?_⟩
  have h1 := (S.isStateSolution_stateTrajectory y₁ u₁).2 k φ
  have h2 := (S.isStateSolution_stateTrajectory y₂ u₂).2 k φ
  have hsub : (S.stateTrajectory y₁ u₁ + S.stateTrajectory y₂ u₂) k.succ -
      (S.stateTrajectory y₁ u₁ + S.stateTrajectory y₂ u₂) k.castSucc =
      (S.stateTrajectory y₁ u₁ k.succ - S.stateTrajectory y₁ u₁ k.castSucc) +
        (S.stateTrajectory y₂ u₂ k.succ - S.stateTrajectory y₂ u₂ k.castSucc) := by
    simp only [Pi.add_apply]; abel
  simp only [Pi.add_apply] at hsub ⊢
  rw [hsub, S.mass_add_left, map_add, add_apply, S.controlForm_add_left]
  linarith

theorem stateTrajectory_sub (y₁ y₂ : Y) (u₁ u₂ : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.stateTrajectory (y₁ - y₂) (u₁ - u₂) =
      S.stateTrajectory y₁ u₁ - S.stateTrajectory y₂ u₂ := by
  symm
  rw [← S.isStateSolution_iff_eq_stateTrajectory]
  refine ⟨by simp, fun k φ ↦ ?_⟩
  have h1 := (S.isStateSolution_stateTrajectory y₁ u₁).2 k φ
  have h2 := (S.isStateSolution_stateTrajectory y₂ u₂).2 k φ
  have hsub : (S.stateTrajectory y₁ u₁ - S.stateTrajectory y₂ u₂) k.succ -
      (S.stateTrajectory y₁ u₁ - S.stateTrajectory y₂ u₂) k.castSucc =
      (S.stateTrajectory y₁ u₁ k.succ - S.stateTrajectory y₁ u₁ k.castSucc) -
        (S.stateTrajectory y₂ u₂ k.succ - S.stateTrajectory y₂ u₂ k.castSucc) := by
    simp only [Pi.sub_apply]; abel
  simp only [Pi.sub_apply] at hsub ⊢
  rw [hsub, S.mass_sub_left, map_sub, sub_apply, S.controlForm_sub_left]
  linarith

theorem stateTrajectory_smul (c : ℝ) (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.stateTrajectory (c • y₀) (c • u) = c • S.stateTrajectory y₀ u := by
  symm
  rw [← S.isStateSolution_iff_eq_stateTrajectory]
  refine ⟨by simp, fun k φ ↦ ?_⟩
  have h := (S.isStateSolution_stateTrajectory y₀ u).2 k φ
  simp only [Pi.smul_apply]
  rw [← smul_sub, S.mass_smul_left, map_smul, smul_apply, smul_eq_mul, S.controlForm_smul_left]
  calc c * S.mass (S.stateTrajectory y₀ u k.succ - S.stateTrajectory y₀ u k.castSucc) φ +
        S.τ * (c * S.a (S.stateTrajectory y₀ u k.succ) φ)
      = c * (S.mass (S.stateTrajectory y₀ u k.succ - S.stateTrajectory y₀ u k.castSucc) φ +
          S.τ * S.a (S.stateTrajectory y₀ u k.succ) φ) := by ring
    _ = c * (S.τ * S.controlForm (u k) φ) := by rw [h]
    _ = S.τ * (c * S.controlForm (u k) φ) := by ring

theorem stateTrajectory_eq_add (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.stateTrajectory y₀ u = S.stateTrajectory y₀ 0 + S.stateTrajectory 0 u := by
  simpa only [add_zero, zero_add] using S.stateTrajectory_add y₀ 0 0 u

theorem stateTrajectory_zero_zero :
    S.stateTrajectory (0 : Y) (0 : Fin K → EuclideanSpace ℝ (Fin m)) = 0 := by
  symm
  rw [← S.isStateSolution_iff_eq_stateTrajectory]
  exact ⟨rfl, fun k φ ↦ by simp [controlForm_def]⟩

/-- Energy stability bound shared by truth and Galerkin homogeneous state equations:
`m(y^K, y^K) + τ ∑_{k=1}^K a(y^k, y^k) ≤ (controlDualNormSq / α_LB) ‖u‖_U²`. -/
theorem mass_last_add_sum_a_le_of_stateEq {u : Fin K → EuclideanSpace ℝ (Fin m)}
    {y : Fin (K + 1) → Y} (hy0 : y 0 = 0)
    (hstep : ∀ k : Fin K, S.mass (y k.succ - y k.castSucc) (y k.succ) +
      S.τ * S.a (y k.succ) (y k.succ) = S.τ * S.controlForm (u k) (y k.succ)) :
    (if 0 < K then S.mass (y (Fin.last K)) (y (Fin.last K)) else 0) +
        S.τ * ∑ k : Fin K, S.a (y k.succ) (y k.succ) ≤
      (S.controlDualNormSq / S.αLB) * controlNormSq S.τ u := by
  have hk_bound : ∀ k : Fin K,
      S.mass (y k.succ) (y k.succ) - S.mass (y k.castSucc) (y k.castSucc) +
        S.τ * S.a (y k.succ) (y k.succ) ≤
        (S.τ * S.controlDualNormSq / S.αLB) * ‖u k‖ ^ 2 := by
    intro k
    have h := hstep k
    rw [S.mass_sub_left] at h
    have hm2 := S.two_mul_mass_le (y k.castSucc) (y k.succ)
    have hb_abs := (le_abs_self _).trans (S.abs_controlForm_le (u k) (y k.succ))
    have hyoung : 2 * (Real.sqrt S.controlDualNormSq * ‖u k‖ * ‖y k.succ‖) ≤
        (S.controlDualNormSq / S.αLB) * ‖u k‖ ^ 2 + S.αLB * ‖y k.succ‖ ^ 2 := by
      have hα := S.hαLB_pos
      have hrt : Real.sqrt S.αLB ^ 2 = S.αLB := Real.sq_sqrt hα.le
      have hcd : Real.sqrt S.controlDualNormSq ^ 2 = S.controlDualNormSq :=
        Real.sq_sqrt S.controlDualNormSq_nonneg
      have h_ab := two_mul_le_add_sq
        (Real.sqrt S.controlDualNormSq * ‖u k‖ / Real.sqrt S.αLB)
        (Real.sqrt S.αLB * ‖y k.succ‖)
      have h_lhs : 2 * (Real.sqrt S.controlDualNormSq * ‖u k‖ / Real.sqrt S.αLB) *
          (Real.sqrt S.αLB * ‖y k.succ‖) =
          2 * (Real.sqrt S.controlDualNormSq * ‖u k‖ * ‖y k.succ‖) := by
        have hne : Real.sqrt S.αLB ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
        field_simp [hne]
      have h_rhs : (Real.sqrt S.controlDualNormSq * ‖u k‖ / Real.sqrt S.αLB) ^ 2 +
            (Real.sqrt S.αLB * ‖y k.succ‖) ^ 2 =
          (S.controlDualNormSq / S.αLB) * ‖u k‖ ^ 2 + S.αLB * ‖y k.succ‖ ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, hrt, hcd]; ring
      linarith
    have hτ := S.hτ_pos.le
    have h_ctrl : 2 * S.τ * S.controlForm (u k) (y k.succ) ≤
        (S.τ * S.controlDualNormSq / S.αLB) * ‖u k‖ ^ 2 + S.τ * S.αLB * ‖y k.succ‖ ^ 2 := by
      calc 2 * S.τ * S.controlForm (u k) (y k.succ)
          ≤ 2 * S.τ * (Real.sqrt S.controlDualNormSq * ‖u k‖ * ‖y k.succ‖) :=
            mul_le_mul_of_nonneg_left hb_abs (by positivity)
        _ = S.τ * (2 * (Real.sqrt S.controlDualNormSq * ‖u k‖ * ‖y k.succ‖)) := by ring
        _ ≤ S.τ * ((S.controlDualNormSq / S.αLB) * ‖u k‖ ^ 2 + S.αLB * ‖y k.succ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hyoung hτ
        _ = (S.τ * S.controlDualNormSq / S.αLB) * ‖u k‖ ^ 2 + S.τ * S.αLB * ‖y k.succ‖ ^ 2 := by
            ring
    have h_coer : S.τ * S.αLB * ‖y k.succ‖ ^ 2 ≤ S.τ * S.a (y k.succ) (y k.succ) := by
      have := mul_le_mul_of_nonneg_left (S.ha_coercive (y k.succ)) hτ
      linarith
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hk_bound k
  have htel : ∑ k : Fin K,
      (S.mass (y k.succ) (y k.succ) - S.mass (y k.castSucc) (y k.castSucc)) =
      if 0 < K then S.mass (y (Fin.last K)) (y (Fin.last K)) else 0 := by
    by_cases hK : 0 < K
    · simp only [hK, ↓reduceIte]
      rw [sum_fin_succ_sub_castSucc (fun i : Fin (K + 1) ↦ S.mass (y i) (y i))]
      simp only [hy0, mass_zero_left, sub_zero]
    · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK
      subst hK0
      simp
  rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum] at hsum
  have hrhs : ∑ x : Fin K, (S.τ * S.controlDualNormSq / S.αLB * ‖u x‖ ^ 2) =
      (S.controlDualNormSq / S.αLB) * controlNormSq S.τ u := by
    rw [← Finset.mul_sum, controlNormSq_def]
    ring
  exact hsum.trans_eq hrhs

/-! ### 3. Truth Backward Adjoint Solver and Energy Stability -/

/-- Single backward Euler adjoint step solving `m(φ, p) + τ a(φ, p) = rhs φ` for all `φ : Y`. -/
def adjointStep (rhs : StrongDual ℝ Y) : Y :=
  S.isCoercive_stepForm.flip.solutionOfFunctional rhs

theorem adjointStep_def (rhs : StrongDual ℝ Y) :
    S.adjointStep rhs = S.isCoercive_stepForm.flip.solutionOfFunctional rhs := by rfl

theorem apply_adjointStep_eq (rhs : StrongDual ℝ Y) (φ : Y) :
    S.mass φ (S.adjointStep rhs) + S.τ * S.a φ (S.adjointStep rhs) = rhs φ := by
  have h := S.isCoercive_stepForm.flip.apply_solutionOfFunctional_eq rhs φ
  rw [← adjointStep_def, ContinuousLinearMap.flip_apply, stepForm_apply] at h
  exact h

theorem eq_adjointStep {rhs : StrongDual ℝ Y} {p : Y}
    (hp : ∀ φ : Y, S.mass φ p + S.τ * S.a φ p = rhs φ) :
    p = S.adjointStep rhs := by
  rw [adjointStep_def]
  exact S.isCoercive_stepForm.flip.eq_solutionOfFunctional fun φ ↦ by
    rw [ContinuousLinearMap.flip_apply, stepForm_apply]; exact hp φ

/-- Recursive backward adjoint descent indexed by reverse offset `d = K - 1 - k`. -/
def adjointDesc (hK : 0 < K) (y_d : Fin K → Y) (y : Fin (K + 1) → Y) : ℕ → Y :=
  Nat.rec
    (S.adjointStep ((S.τ * S.σ₁ + S.σ₂) • S.obsDual (y_d (lastStep hK) - y (Fin.last K))))
    fun d prev ↦
      if hd : K - 1 - (d + 1) < K then
        let k : Fin K := ⟨K - 1 - (d + 1), hd⟩
        S.adjointStep (S.embed.gelfandDual (S.embed prev) +
          (S.τ * S.σ₁) • S.obsDual (y_d k - y k.succ))
      else 0

theorem adjointDesc_zero (hK : 0 < K) (y_d : Fin K → Y) (y : Fin (K + 1) → Y) :
    S.adjointDesc hK y_d y 0 =
      S.adjointStep ((S.τ * S.σ₁ + S.σ₂) • S.obsDual (y_d (lastStep hK) - y (Fin.last K))) := by rfl

theorem adjointDesc_succ (hK : 0 < K) (y_d : Fin K → Y) (y : Fin (K + 1) → Y) (d : ℕ) :
    S.adjointDesc hK y_d y (d + 1) =
      if hd : K - 1 - (d + 1) < K then
        let k : Fin K := ⟨K - 1 - (d + 1), hd⟩
        S.adjointStep (S.embed.gelfandDual (S.embed (S.adjointDesc hK y_d y d)) +
          (S.τ * S.σ₁) • S.obsDual (y_d k - y k.succ))
      else 0 := by rfl

/-- Backward discrete adjoint trajectory solving `IsAdjointSolution hK y_d y`. -/
def adjointTrajectory (hK : 0 < K) (y_d : Fin K → Y) (y : Fin (K + 1) → Y) (k : Fin K) : Y :=
  S.adjointDesc hK y_d y (K - 1 - k.val)

theorem adjointTrajectory_def (hK : 0 < K) (y_d : Fin K → Y) (y : Fin (K + 1) → Y) (k : Fin K) :
    S.adjointTrajectory hK y_d y k = S.adjointDesc hK y_d y (K - 1 - k.val) := by rfl

theorem apply_adjointTrajectory_last (hK : 0 < K) (y_d : Fin K → Y) (y : Fin (K + 1) → Y)
    (φ : Y) :
    S.mass φ (S.adjointTrajectory hK y_d y (lastStep hK)) +
        S.τ * S.a φ (S.adjointTrajectory hK y_d y (lastStep hK)) =
      (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y_d (lastStep hK) - y (Fin.last K)) φ := by
  rw [adjointTrajectory_def, lastStep_val, Nat.sub_self, adjointDesc_zero]
  simpa only [smul_apply, smul_eq_mul, obsDual_apply] using
    S.apply_adjointStep_eq
      ((S.τ * S.σ₁ + S.σ₂) • S.obsDual (y_d (lastStep hK) - y (Fin.last K))) φ

theorem apply_adjointTrajectory_lt (hK : 0 < K) (y_d : Fin K → Y) (y : Fin (K + 1) → Y)
    {k : Fin K} (hk : k.val + 1 < K) (φ : Y) :
    S.mass φ (S.adjointTrajectory hK y_d y k -
          S.adjointTrajectory hK y_d y ⟨k.val + 1, hk⟩) +
        S.τ * S.a φ (S.adjointTrajectory hK y_d y k) =
      S.τ * S.σ₁ * S.obsInner (y_d k - y k.succ) φ := by
  have hstep : K - 1 - k.val = (K - 1 - (k.val + 1)) + 1 := by omega
  have hd : K - 1 - ((K - 1 - (k.val + 1)) + 1) < K := by omega
  have hkeq : (⟨K - 1 - ((K - 1 - (k.val + 1)) + 1), hd⟩ : Fin K) = k := by
    ext; dsimp only [Fin.val_mk]; omega
  rw [adjointTrajectory_def, hstep, adjointDesc_succ]
  simp only [hd, ↓reduceDIte]
  have h := S.apply_adjointStep_eq
    (S.embed.gelfandDual (S.embed (S.adjointDesc hK y_d y (K - 1 - (k.val + 1)))) +
      (S.τ * S.σ₁) • S.obsDual
        (y_d ⟨K - 1 - ((K - 1 - (k.val + 1)) + 1), hd⟩ -
          y (⟨K - 1 - ((K - 1 - (k.val + 1)) + 1), hd⟩ : Fin K).succ)) φ
  rw [add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul, obsDual_apply,
    ← mass_def, S.mass_comm _ φ, hkeq] at h
  rw [S.mass_sub_right, adjointTrajectory_def, hkeq]
  dsimp only [Fin.val_mk]
  linarith

theorem isAdjointSolution_adjointTrajectory (hK : 0 < K) (y_d : Fin K → Y)
    (y : Fin (K + 1) → Y) :
    S.IsAdjointSolution hK y_d y (S.adjointTrajectory hK y_d y) :=
  ⟨fun _ hk φ ↦ S.apply_adjointTrajectory_lt hK y_d y hk φ,
    fun φ ↦ S.apply_adjointTrajectory_last hK y_d y φ⟩

theorem isAdjointSolution_iff_eq_adjointTrajectory (hK : 0 < K) (y_d : Fin K → Y)
    (y : Fin (K + 1) → Y) (p : Fin K → Y) :
    S.IsAdjointSolution hK y_d y p ↔ p = S.adjointTrajectory hK y_d y := by
  refine ⟨fun ⟨hp_lt, hp_last⟩ ↦ funext fun k ↦ ?_,
    fun h ↦ h ▸ S.isAdjointSolution_adjointTrajectory hK y_d y⟩
  have haux : ∀ d : ℕ, ∀ j : Fin K, K - 1 - j.val = d →
      p j = S.adjointTrajectory hK y_d y j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj_eq : j = lastStep hK := by ext; rw [lastStep_val]; omega
      subst hj_eq
      rw [adjointTrajectory_def, lastStep_val, Nat.sub_self, adjointDesc_zero]
      exact S.eq_adjointStep fun φ ↦ by
        simpa only [smul_apply, smul_eq_mul, obsDual_apply] using hp_last φ
    | succ d ih =>
      intro j hj
      have hj1 : j.val + 1 < K := by omega
      have ih_next := ih ⟨j.val + 1, hj1⟩ (by dsimp; omega)
      have h1 : ∀ φ, S.mass φ (p j) + S.τ * S.a φ (p j) =
          S.mass φ (S.adjointTrajectory hK y_d y ⟨j.val + 1, hj1⟩) +
            S.τ * S.σ₁ * S.obsInner (y_d j - y j.succ) φ := by
        intro φ
        have h' := hp_lt j hj1 φ
        rw [S.mass_sub_right, ih_next] at h'
        linarith
      have h2 : ∀ φ, S.mass φ (S.adjointTrajectory hK y_d y j) +
            S.τ * S.a φ (S.adjointTrajectory hK y_d y j) =
          S.mass φ (S.adjointTrajectory hK y_d y ⟨j.val + 1, hj1⟩) +
            S.τ * S.σ₁ * S.obsInner (y_d j - y j.succ) φ := by
        intro φ
        have h' := S.apply_adjointTrajectory_lt hK y_d y hj1 φ
        rw [S.mass_sub_right] at h'
        linarith
      have h1' := S.eq_adjointStep (rhs := S.embed.gelfandDual
          (S.embed (S.adjointTrajectory hK y_d y ⟨j.val + 1, hj1⟩)) +
        (S.τ * S.σ₁) • S.obsDual (y_d j - y j.succ)) fun φ ↦ by
          rw [add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
            obsDual_apply, ← mass_def, S.mass_comm _ φ]
          exact h1 φ
      have h2' := S.eq_adjointStep (rhs := S.embed.gelfandDual
          (S.embed (S.adjointTrajectory hK y_d y ⟨j.val + 1, hj1⟩)) +
        (S.τ * S.σ₁) • S.obsDual (y_d j - y j.succ)) fun φ ↦ by
          rw [add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
            obsDual_apply, ← mass_def, S.mass_comm _ φ]
          exact h2 φ
      exact h1'.trans h2'.symm
  exact haux (K - 1 - k.val) k rfl

theorem adjointTrajectory_sub (hK : 0 < K) (y_d₁ y_d₂ : Fin K → Y) (y₁ y₂ : Fin (K + 1) → Y) :
    S.adjointTrajectory hK (y_d₁ - y_d₂) (y₁ - y₂) =
      S.adjointTrajectory hK y_d₁ y₁ - S.adjointTrajectory hK y_d₂ y₂ := by
  symm
  rw [← S.isAdjointSolution_iff_eq_adjointTrajectory]
  constructor
  · intro k hk φ
    have h1 := S.apply_adjointTrajectory_lt hK y_d₁ y₁ hk φ
    have h2 := S.apply_adjointTrajectory_lt hK y_d₂ y₂ hk φ
    have hsub : (S.adjointTrajectory hK y_d₁ y₁ - S.adjointTrajectory hK y_d₂ y₂) k -
        (S.adjointTrajectory hK y_d₁ y₁ - S.adjointTrajectory hK y_d₂ y₂) ⟨k.val + 1, hk⟩ =
        (S.adjointTrajectory hK y_d₁ y₁ k -
          S.adjointTrajectory hK y_d₁ y₁ ⟨k.val + 1, hk⟩) -
        (S.adjointTrajectory hK y_d₂ y₂ k -
          S.adjointTrajectory hK y_d₂ y₂ ⟨k.val + 1, hk⟩) := by
      simp only [Pi.sub_apply]; abel
    have hobs : S.obsInner ((y_d₁ - y_d₂) k - (y₁ - y₂) k.succ) φ =
        S.obsInner (y_d₁ k - y₁ k.succ) φ - S.obsInner (y_d₂ k - y₂ k.succ) φ := by
      simp only [obsInner_def, Pi.sub_apply, map_sub, inner_sub_left]; ring
    simp only [Pi.sub_apply] at hsub hobs ⊢
    rw [hsub, S.mass_sub_right, map_sub (S.a φ), hobs]
    linarith
  · intro φ
    have h1 := S.apply_adjointTrajectory_last hK y_d₁ y₁ φ
    have h2 := S.apply_adjointTrajectory_last hK y_d₂ y₂ φ
    have hobs : S.obsInner ((y_d₁ - y_d₂) (lastStep hK) - (y₁ - y₂) (Fin.last K)) φ =
        S.obsInner (y_d₁ (lastStep hK) - y₁ (Fin.last K)) φ -
          S.obsInner (y_d₂ (lastStep hK) - y₂ (Fin.last K)) φ := by
      simp only [obsInner_def, Pi.sub_apply, map_sub, inner_sub_left]; ring
    simp only [Pi.sub_apply] at hobs ⊢
    rw [S.mass_sub_right, map_sub (S.a φ), hobs]
    linarith

/-- Adjoint energy stability bound for homogeneous desired state `y_d = 0` and state `-δy`:
`m(δp^1, δp^1) + τ ∑_{k=1}^K a(δp^k, δp^k) ≤
(2 C_D^2 σ₁^2 τ / α_LB) ∑_{k=1}^K |δy^k|_D² + σ₂^2 |δy^K|_D²`. -/
theorem sum_a_adjoint_le_of_adjointEq (hK : 0 < K) {δy : Fin (K + 1) → Y} {δp : Fin K → Y}
    (hlt : ∀ (k : Fin K) (hk : k.val + 1 < K),
      S.mass (δp k) (δp k - δp ⟨k.val + 1, hk⟩) + S.τ * S.a (δp k) (δp k) =
        S.τ * S.σ₁ * S.obsInner (-δy k.succ) (δp k))
    (hlast : S.mass (δp (lastStep hK)) (δp (lastStep hK)) +
        S.τ * S.a (δp (lastStep hK)) (δp (lastStep hK)) =
      (S.τ * S.σ₁ + S.σ₂) * S.obsInner (-δy (Fin.last K)) (δp (lastStep hK))) :
    S.mass (δp ⟨0, hK⟩) (δp ⟨0, hK⟩) + S.τ * ∑ k : Fin K, S.a (δp k) (δp k) ≤
      (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) *
          ∑ k : Fin K, S.obsInner (δy k.succ) (δy k.succ) +
        S.σ₂ ^ 2 * S.obsInner (δy (Fin.last K)) (δy (Fin.last K)) := by
  have hterm : ∀ k : Fin K,
      (if hk : k.val + 1 < K then
          S.mass (δp k) (δp k) - S.mass (δp ⟨k.val + 1, hk⟩) (δp ⟨k.val + 1, hk⟩)
        else S.mass (δp k) (δp k)) + S.τ * S.a (δp k) (δp k) ≤
        (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) * S.obsInner (δy k.succ) (δy k.succ) +
          if k.val + 1 < K then 0 else S.σ₂ ^ 2 * S.obsInner (δy k.succ) (δy k.succ) := by
    intro k
    have hα := S.hαLB_pos
    have hτ := S.hτ_pos.le
    have hσ₁ := S.hσ₁_nonneg
    have hσ₂ := S.hσ₂_nonneg
    have hCD := S.hC_D_nonneg
    have hobs_p : |S.obsInner (-δy k.succ) (δp k)| ≤
        Real.sqrt (S.obsInner (δy k.succ) (δy k.succ)) * (S.cD * ‖δp k‖) := by
      have h1 := S.abs_obsInner_le (-δy k.succ) (δp k)
      have h2 : ‖S.obs (-δy k.succ)‖ = Real.sqrt (S.obsInner (δy k.succ) (δy k.succ)) := by
        rw [map_neg, norm_neg, obsInner_self, Real.sqrt_sq (norm_nonneg _)]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (S.hobs_le_C_D (δp k)) (Real.sqrt_nonneg _))
    have hyoung1 : 2 * S.τ * S.σ₁ *
        (Real.sqrt (S.obsInner (δy k.succ) (δy k.succ)) * (S.cD * ‖δp k‖)) ≤
        (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) * S.obsInner (δy k.succ) (δy k.succ) +
          S.τ * S.αLB * ‖δp k‖ ^ 2 := by
      have hrt1 : Real.sqrt S.τ ^ 2 = S.τ := Real.sq_sqrt hτ
      have hrt2 : Real.sqrt (S.obsInner (δy k.succ) (δy k.succ)) ^ 2 =
          S.obsInner (δy k.succ) (δy k.succ) := Real.sq_sqrt (S.obsInner_self_nonneg _)
      have hrt3 : Real.sqrt (S.αLB / 2) ^ 2 = S.αLB / 2 := Real.sq_sqrt (by positivity)
      have hrt4 : Real.sqrt (S.τ * (S.αLB / 2)) ^ 2 = S.τ * (S.αLB / 2) :=
        Real.sq_sqrt (by positivity)
      have hprod : Real.sqrt S.τ * Real.sqrt (S.τ * (S.αLB / 2)) / Real.sqrt (S.αLB / 2) =
          S.τ := by
        have hne : Real.sqrt (S.αLB / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        rw [Real.sqrt_mul hτ, ← mul_assoc, mul_div_cancel_right₀ _ hne,
          ← Real.sqrt_mul hτ, ← pow_two, Real.sqrt_sq hτ]
      have h_ab := two_mul_le_add_sq
        (Real.sqrt S.τ * S.σ₁ * S.cD * Real.sqrt (S.obsInner (δy k.succ) (δy k.succ)) /
          Real.sqrt (S.αLB / 2))
        (Real.sqrt (S.τ * (S.αLB / 2)) * ‖δp k‖)
      have h_lhs : 2 * (Real.sqrt S.τ * S.σ₁ * S.cD *
          Real.sqrt (S.obsInner (δy k.succ) (δy k.succ)) / Real.sqrt (S.αLB / 2)) *
          (Real.sqrt (S.τ * (S.αLB / 2)) * ‖δp k‖) =
          2 * S.τ * S.σ₁ * (Real.sqrt (S.obsInner (δy k.succ) (δy k.succ)) *
            (S.cD * ‖δp k‖)) := by
        calc _ = 2 * S.σ₁ * S.cD * Real.sqrt (S.obsInner (δy k.succ) (δy k.succ)) * ‖δp k‖ *
            (Real.sqrt S.τ * Real.sqrt (S.τ * (S.αLB / 2)) / Real.sqrt (S.αLB / 2)) := by ring
          _ = _ := by rw [hprod]; ring
      have h_rhs : (Real.sqrt S.τ * S.σ₁ * S.cD *
            Real.sqrt (S.obsInner (δy k.succ) (δy k.succ)) / Real.sqrt (S.αLB / 2)) ^ 2 +
            (Real.sqrt (S.τ * (S.αLB / 2)) * ‖δp k‖) ^ 2 =
          (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) * S.obsInner (δy k.succ) (δy k.succ) +
            (S.τ * S.αLB * ‖δp k‖ ^ 2) / 2 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hrt1, hrt2, hrt3, hrt4]; ring
      nlinarith [mul_nonneg hτ (mul_nonneg hα.le (sq_nonneg ‖δp k‖))]
    have hτa : S.τ * S.αLB * ‖δp k‖ ^ 2 ≤ S.τ * S.a (δp k) (δp k) := by
      have := mul_le_mul_of_nonneg_left (S.ha_coercive (δp k)) hτ
      linarith
    by_cases hk : k.val + 1 < K
    · simp only [hk, ↓reduceDIte, ↓reduceIte, add_zero]
      have h := hlt k hk
      rw [S.mass_sub_right] at h
      have hm2 := S.two_mul_mass_le (δp k) (δp ⟨k.val + 1, hk⟩)
      have hobs_pos : 2 * S.τ * S.σ₁ * S.obsInner (-δy k.succ) (δp k) ≤
          2 * S.τ * S.σ₁ * (Real.sqrt (S.obsInner (δy k.succ) (δy k.succ)) * (S.cD * ‖δp k‖)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hobs_p) (by positivity)
      linarith
    · have hk_eq : k = lastStep hK := by ext; rw [lastStep_val]; omega
      subst hk_eq
      simp only [not_lastStep_add_lt hK, ↓reduceDIte, ↓reduceIte, lastStep_succ]
      have h := hlast
      have hobs_K : S.obsInner (-δy (Fin.last K)) (δp (lastStep hK)) ≤
          Real.sqrt (S.obsInner (δy (Fin.last K)) (δy (Fin.last K))) *
            (S.cD * ‖δp (lastStep hK)‖) := by
        rw [← lastStep_succ hK]
        exact (le_abs_self _).trans hobs_p
      have hobs_last : |S.obsInner (-δy (Fin.last K)) (δp (lastStep hK))| ≤
          Real.sqrt (S.obsInner (δy (Fin.last K)) (δy (Fin.last K))) *
            Real.sqrt (S.obsInner (δp (lastStep hK)) (δp (lastStep hK))) := by
        have h1 := S.abs_obsInner_le (-δy (Fin.last K)) (δp (lastStep hK))
        have h2 : ‖S.obs (-δy (Fin.last K))‖ =
            Real.sqrt (S.obsInner (δy (Fin.last K)) (δy (Fin.last K))) := by
          rw [map_neg, norm_neg, obsInner_self, Real.sqrt_sq (norm_nonneg _)]
        have h3 : ‖S.obs (δp (lastStep hK))‖ =
            Real.sqrt (S.obsInner (δp (lastStep hK)) (δp (lastStep hK))) := by
          rw [obsInner_self, Real.sqrt_sq (norm_nonneg _)]
        rwa [h2, h3] at h1
      have hyoung2 : 2 * S.σ₂ * S.obsInner (-δy (Fin.last K)) (δp (lastStep hK)) ≤
          S.σ₂ ^ 2 * S.obsInner (δy (Fin.last K)) (δy (Fin.last K)) +
            S.mass (δp (lastStep hK)) (δp (lastStep hK)) := by
        have h1 : 2 * S.σ₂ * S.obsInner (-δy (Fin.last K)) (δp (lastStep hK)) ≤
            2 * (S.σ₂ * Real.sqrt (S.obsInner (δy (Fin.last K)) (δy (Fin.last K)))) *
              Real.sqrt (S.obsInner (δp (lastStep hK)) (δp (lastStep hK))) := by
          have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hobs_last)
            (by positivity : 0 ≤ 2 * S.σ₂)
          linarith
        have h2 := two_mul_le_add_sq
          (S.σ₂ * Real.sqrt (S.obsInner (δy (Fin.last K)) (δy (Fin.last K))))
          (Real.sqrt (S.obsInner (δp (lastStep hK)) (δp (lastStep hK))))
        rw [mul_pow, Real.sq_sqrt (S.obsInner_self_nonneg _),
          Real.sq_sqrt (S.obsInner_self_nonneg _)] at h2
        linarith [S.obsInner_self_le_mass (δp (lastStep hK))]
      have h_split :
          (S.τ * S.σ₁ + S.σ₂) * S.obsInner (-δy (Fin.last K)) (δp (lastStep hK)) =
          S.τ * S.σ₁ * S.obsInner (-δy (Fin.last K)) (δp (lastStep hK)) +
            S.σ₂ * S.obsInner (-δy (Fin.last K)) (δp (lastStep hK)) := by ring
      rw [h_split] at h
      have hobs_pos : 2 * S.τ * S.σ₁ * S.obsInner (-δy (Fin.last K)) (δp (lastStep hK)) ≤
          2 * S.τ * S.σ₁ * (Real.sqrt (S.obsInner (δy (Fin.last K)) (δy (Fin.last K))) *
            (S.cD * ‖δp (lastStep hK)‖)) :=
        mul_le_mul_of_nonneg_left hobs_K (by positivity)
      rw [lastStep_succ hK] at hyoung1
      linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  have htel := sum_backward_diff_eq hK (fun k ↦ S.mass (δp k) (δp k))
  have hlast_sum : ∑ k : Fin K, (if k.val + 1 < K then 0
      else S.σ₂ ^ 2 * S.obsInner (δy k.succ) (δy k.succ)) =
      S.σ₂ ^ 2 * S.obsInner (δy (Fin.last K)) (δy (Fin.last K)) := by
    rw [Finset.sum_eq_single (lastStep hK)]
    · simp only [not_lastStep_add_lt hK, ↓reduceIte, lastStep_succ]
    · intro k _ hk_ne
      have hk_lt : k.val + 1 < K := by
        have := Fin.val_ne_of_ne hk_ne
        rw [lastStep_val] at this
        omega
      simp [hk_lt]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    hlast_sum] at hsum
  exact hsum

end ParabolicOcp

end Papers.arxiv_2111_00597
