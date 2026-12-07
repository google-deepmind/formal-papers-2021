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
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Reduced Basis Projection and Galerkin State/Adjoint Trajectories

Constructs the $L^2$-orthogonal initial projection and the Galerkin-projected state and backward
adjoint trajectories on a complete (in particular, finite-dimensional) subspace `Y_N ≤ Y` from
Section 2.1 of Saskia Dietze and Martin A. Grepl, *"Reduced Order Model Predictive Control for
Parametrized Parabolic Partial Differential Equations"* (`arXiv:2111.00597v2`, updated
`2022-10-25`, compiled source `rb_mpc_arxiv.tex`).

## Main declarations

- `Papers.arxiv_2111_00597.ParabolicOcp.isCoercive_massBilin_of_finiteDimensional`: coercivity
  of the mass form `m` on finite-dimensional subspaces where `embed` is injective.
- `Papers.arxiv_2111_00597.ParabolicOcp.reducedInitProj`: $L^2$-orthogonal Galerkin initial
  projection $y_{N,0} \in Y_N$.
- `Papers.arxiv_2111_00597.ParabolicOcp.reducedStateStep`,
  `Papers.arxiv_2111_00597.ParabolicOcp.reducedStateTrajectory`: Galerkin forward state solver.
- `Papers.arxiv_2111_00597.ParabolicOcp.reducedAdjointStep`,
  `Papers.arxiv_2111_00597.ParabolicOcp.reducedAdjointTrajectory`: Galerkin backward adjoint
  solver.

## Source correspondence

- `rb_mpc_arxiv.tex`: Section 2.1 (`eq:RB_OCP`–`eq:RB_OCPSystem`).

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

/-! ### 1. Mass Coercivity on `Y_N` and Initial Projection -/

/-- On any finite-dimensional subspace `Y_N ≤ Y` where `S.embed` is injective, `S.massBilin`
restricted to `Y_N` is coercive via compactness of the unit sphere. -/
theorem isCoercive_massBilin_of_finiteDimensional (Y_N : Submodule ℝ Y) [FiniteDimensional ℝ Y_N]
    (hinj : ∀ v ∈ Y_N, S.embed v = 0 → v = 0) :
    IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL) := by
  by_cases hnt : Nontrivial Y_N
  · obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (isCompact_sphere (0 : Y_N) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
      (S.embed.comp Y_N.subtypeL).continuous.norm.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_mem
    have hpos : 0 < ‖S.embed (v₀ : Y)‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hv₀0 : (v₀ : Y) = 0 := hinj v₀.1 v₀.2 h0
      have hv₀' : v₀ = 0 := Subtype.ext hv₀0
      rw [hv₀', norm_zero] at hv₀_norm
      exact zero_ne_one hv₀_norm
    refine ⟨‖S.embed (v₀ : Y)‖ ^ 2, sq_pos_of_pos hpos, fun v ↦ ?_⟩
    simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply, massBilin_apply,
      mass_self]
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hu_mem : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : Y_N) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
          inv_mul_cancel₀ hnv.ne']
      have hle : ‖S.embed (v₀ : Y)‖ ≤ ‖S.embed ((‖v‖⁻¹ • v : Y_N) : Y)‖ := hv₀_min hu_mem
      have hscale : ‖S.embed ((‖v‖⁻¹ • v : Y_N) : Y)‖ = ‖v‖⁻¹ * ‖S.embed (v : Y)‖ := by
        change ‖S.embed (‖v‖⁻¹ • (v : Y))‖ = _
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le)]
      rw [hscale] at hle
      have hmul : ‖S.embed (v₀ : Y)‖ * ‖v‖ ≤ ‖S.embed (v : Y)‖ := by
        calc ‖S.embed (v₀ : Y)‖ * ‖v‖
            ≤ (‖v‖⁻¹ * ‖S.embed (v : Y)‖) * ‖v‖ := mul_le_mul_of_nonneg_right hle hnv.le
          _ = ‖S.embed (v : Y)‖ * (‖v‖⁻¹ * ‖v‖) := by ring
          _ = ‖S.embed (v : Y)‖ := by rw [inv_mul_cancel₀ hnv.ne', mul_one]
      have hsq := pow_le_pow_left₀ (by positivity) hmul 2
      calc ‖S.embed (v₀ : Y)‖ ^ 2 * ‖v‖ * ‖v‖
          = (‖S.embed (v₀ : Y)‖ * ‖v‖) ^ 2 := by ring
        _ ≤ ‖S.embed (v : Y)‖ ^ 2 := hsq
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    rw [not_nontrivial_iff_subsingleton] at hnt
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]

/-- `L^2`-orthogonal Galerkin projection `y_{N,0} ∈ Y_N` solving `m(y_{N,0}, φ) = m(y₀, φ)`
for all `φ ∈ Y_N`, given coercivity of `S.massBilin` on `Y_N`. -/
def reducedInitProj (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL)) (y₀ : Y) : Y :=
  (hm.solutionOfFunctional ((S.embed.gelfandDual (S.embed y₀)).comp Y_N.subtypeL) : Y)

theorem reducedInitProj_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL)) (y₀ : Y) :
    S.reducedInitProj Y_N hm y₀ =
      (hm.solutionOfFunctional ((S.embed.gelfandDual (S.embed y₀)).comp Y_N.subtypeL) : Y) := by rfl

theorem reducedInitProj_mem (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL)) (y₀ : Y) :
    S.reducedInitProj Y_N hm y₀ ∈ Y_N :=
  (hm.solutionOfFunctional ((S.embed.gelfandDual (S.embed y₀)).comp Y_N.subtypeL)).2

theorem apply_reducedInitProj_eq (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))
    (y₀ : Y) {φ : Y} (hφ : φ ∈ Y_N) :
    S.mass (S.reducedInitProj Y_N hm y₀) φ = S.mass y₀ φ := by
  have h := hm.apply_solutionOfFunctional_eq
    ((S.embed.gelfandDual (S.embed y₀)).comp Y_N.subtypeL) ⟨φ, hφ⟩
  rw [reducedInitProj_def]
  simpa only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, massBilin_apply, ContinuousLinearMap.gelfandDual_apply,
    ← mass_def] using h

/-! ### 2. Reduced Basis Galerkin State Step and Trajectory -/

/-- Single Galerkin RB state step on `Y_N ≤ Y` (`[CompleteSpace Y_N]`). -/
def reducedStateStep (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (y_prev : Y) (u_k : EuclideanSpace ℝ (Fin m)) : Y :=
  (S.isCoercive_stepForm.galerkinSolution Y_N
    (S.embed.gelfandDual (S.embed y_prev) + S.τ • S.controlDual u_k) : Y)

theorem reducedStateStep_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (y_prev : Y) (u_k : EuclideanSpace ℝ (Fin m)) :
    S.reducedStateStep Y_N y_prev u_k =
      (S.isCoercive_stepForm.galerkinSolution Y_N
        (S.embed.gelfandDual (S.embed y_prev) + S.τ • S.controlDual u_k) : Y) := by rfl

theorem reducedStateStep_mem (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (y_prev : Y) (u_k : EuclideanSpace ℝ (Fin m)) :
    S.reducedStateStep Y_N y_prev u_k ∈ Y_N :=
  (S.isCoercive_stepForm.galerkinSolution Y_N _).2

theorem apply_reducedStateStep_eq (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (y_prev : Y) (u_k : EuclideanSpace ℝ (Fin m)) {φ : Y} (hφ : φ ∈ Y_N) :
    S.mass (S.reducedStateStep Y_N y_prev u_k - y_prev) φ +
      S.τ * S.a (S.reducedStateStep Y_N y_prev u_k) φ = S.τ * S.controlForm u_k φ := by
  have h := S.isCoercive_stepForm.apply_galerkinSolution_eq Y_N
    (S.embed.gelfandDual (S.embed y_prev) + S.τ • S.controlDual u_k) hφ
  rw [← reducedStateStep_def, stepForm_apply, add_apply,
    ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
    controlDual_apply, ← mass_def] at h
  rw [S.mass_sub_left]
  linarith

theorem eq_reducedStateStep (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    {y_prev y : Y} {u_k : EuclideanSpace ℝ (Fin m)} (hy_mem : y ∈ Y_N)
    (hy : ∀ φ ∈ Y_N, S.mass (y - y_prev) φ + S.τ * S.a y φ = S.τ * S.controlForm u_k φ) :
    y = S.reducedStateStep Y_N y_prev u_k := by
  have h := S.isCoercive_stepForm.eq_galerkinSolution Y_N (u_W := ⟨y, hy_mem⟩)
    (ℓ := S.embed.gelfandDual (S.embed y_prev) + S.τ • S.controlDual u_k) fun φ hφ ↦ by
      have h1 := hy φ hφ
      rw [S.mass_sub_left] at h1
      rw [stepForm_apply, add_apply, ContinuousLinearMap.gelfandDual_apply,
        smul_apply, smul_eq_mul, controlDual_apply, ← mass_def]
      linarith
  exact congr_arg Subtype.val h

/-- Galerkin RB state trajectory solving `IsReducedStateSolution` starting from `y_N₀`. -/
def reducedStateTrajectory (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (y_N₀ : Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin (K + 1)) : Y :=
  PaperLib.Dynamics.stateRollout (fun _ y v ↦ S.reducedStateStep Y_N y v) y_N₀
    (fun i ↦ if hi : i < K then u_N ⟨i, hi⟩ else 0) k.val

theorem reducedStateTrajectory_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (y_N₀ : Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.reducedStateTrajectory Y_N y_N₀ u_N =
      fun k : Fin (K + 1) ↦
        PaperLib.Dynamics.stateRollout (fun _ y v ↦ S.reducedStateStep Y_N y v) y_N₀
          (fun i ↦ if hi : i < K then u_N ⟨i, hi⟩ else 0) k.val := by rfl

@[simp, grind =]
theorem reducedStateTrajectory_zero (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (y_N₀ : Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.reducedStateTrajectory Y_N y_N₀ u_N 0 = y_N₀ := by rfl

@[simp, grind =]
theorem reducedStateTrajectory_succ (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (y_N₀ : Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    S.reducedStateTrajectory Y_N y_N₀ u_N k.succ =
      S.reducedStateStep Y_N (S.reducedStateTrajectory Y_N y_N₀ u_N k.castSucc) (u_N k) := by
  simp only [reducedStateTrajectory_def, Fin.val_succ, PaperLib.Dynamics.stateRollout_succ,
    k.isLt, ↓reduceDIte, Fin.eta, Fin.val_castSucc]

theorem reducedStateTrajectory_mem (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    {y_N₀ : Y} (hy₀ : y_N₀ ∈ Y_N) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin (K + 1)) :
    S.reducedStateTrajectory Y_N y_N₀ u_N k ∈ Y_N := by
  rcases k with ⟨i, hi⟩
  induction i with
  | zero => exact hy₀
  | succ i _ =>
    have hiK : i < K := Nat.lt_of_succ_lt_succ hi
    rw [show (⟨i + 1, hi⟩ : Fin (K + 1)) = (⟨i, hiK⟩ : Fin K).succ from rfl,
      S.reducedStateTrajectory_succ]
    exact S.reducedStateStep_mem Y_N _ _

theorem isReducedStateSolution_reducedStateTrajectory (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    {y₀ y_N₀ : Y} (hy₀_mem : y_N₀ ∈ Y_N) (hy₀_mass : ∀ φ ∈ Y_N, S.mass y_N₀ φ = S.mass y₀ φ)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.IsReducedStateSolution Y_N y₀ u_N (S.reducedStateTrajectory Y_N y_N₀ u_N) :=
  ⟨fun k ↦ S.reducedStateTrajectory_mem Y_N hy₀_mem u_N k,
    fun φ hφ ↦ by rw [reducedStateTrajectory_zero]; exact hy₀_mass φ hφ,
    fun k φ hφ ↦ by
      rw [S.reducedStateTrajectory_succ]
      exact S.apply_reducedStateStep_eq Y_N _ (u_N k) hφ⟩

theorem eq_reducedStateTrajectory_of_init (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    {y₀ y_N₀ : Y} (u_N : Fin K → EuclideanSpace ℝ (Fin m)) {y_N : Fin (K + 1) → Y}
    (h0 : y_N 0 = y_N₀) (hy : S.IsReducedStateSolution Y_N y₀ u_N y_N) :
    y_N = S.reducedStateTrajectory Y_N y_N₀ u_N := by
  funext ⟨i, hi⟩
  induction i with
  | zero => exact h0
  | succ i ih =>
    have hiK : i < K := Nat.lt_of_succ_lt_succ hi
    have hstep := S.eq_reducedStateStep Y_N (hy.1 (⟨i, hiK⟩ : Fin K).succ) (hy.2.2 ⟨i, hiK⟩)
    have ih' := ih (Nat.lt_of_succ_lt hi)
    have hcast : (⟨i, hiK⟩ : Fin K).castSucc = ⟨i, Nat.lt_of_succ_lt hi⟩ := rfl
    change y_N (⟨i, hiK⟩ : Fin K).succ =
      S.reducedStateTrajectory Y_N y_N₀ u_N (⟨i, hiK⟩ : Fin K).succ
    rw [hstep, S.reducedStateTrajectory_succ, hcast, ← ih']

theorem reducedStateTrajectory_sub (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (y₁ y₂ : Y) (u₁ u₂ : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.reducedStateTrajectory Y_N (y₁ - y₂) (u₁ - u₂) =
      S.reducedStateTrajectory Y_N y₁ u₁ - S.reducedStateTrajectory Y_N y₂ u₂ := by
  funext ⟨i, hi⟩
  induction i with
  | zero => simp [reducedStateTrajectory_def]
  | succ i ih =>
    have hiK : i < K := Nat.lt_of_succ_lt_succ hi
    have ih' := ih (Nat.lt_of_succ_lt hi)
    have hcast : (⟨i, hiK⟩ : Fin K).castSucc = ⟨i, Nat.lt_of_succ_lt hi⟩ := rfl
    change S.reducedStateTrajectory Y_N (y₁ - y₂) (u₁ - u₂) (⟨i, hiK⟩ : Fin K).succ =
      S.reducedStateTrajectory Y_N y₁ u₁ (⟨i, hiK⟩ : Fin K).succ -
      S.reducedStateTrajectory Y_N y₂ u₂ (⟨i, hiK⟩ : Fin K).succ
    rw [S.reducedStateTrajectory_succ, S.reducedStateTrajectory_succ,
      S.reducedStateTrajectory_succ, hcast, ih']
    symm
    set p₁ := S.reducedStateTrajectory Y_N y₁ u₁ (⟨i, hiK⟩ : Fin K).castSucc
    set p₂ := S.reducedStateTrajectory Y_N y₂ u₂ (⟨i, hiK⟩ : Fin K).castSucc
    set s₁ := S.reducedStateStep Y_N p₁ (u₁ ⟨i, hiK⟩)
    set s₂ := S.reducedStateStep Y_N p₂ (u₂ ⟨i, hiK⟩)
    refine S.eq_reducedStateStep Y_N (Y_N.sub_mem (S.reducedStateStep_mem Y_N p₁ (u₁ ⟨i, hiK⟩))
      (S.reducedStateStep_mem Y_N p₂ (u₂ ⟨i, hiK⟩))) fun φ hφ ↦ ?_
    have h1 := S.apply_reducedStateStep_eq Y_N p₁ (u₁ ⟨i, hiK⟩) hφ
    have h2 := S.apply_reducedStateStep_eq Y_N p₂ (u₂ ⟨i, hiK⟩) hφ
    have hsub : (s₁ - s₂) - (p₁ - p₂) = (s₁ - p₁) - (s₂ - p₂) := by abel
    simp only [Pi.sub_apply]
    change S.mass ((s₁ - s₂) - (p₁ - p₂)) φ + S.τ * S.a (s₁ - s₂) φ =
      S.τ * S.controlForm (u₁ ⟨i, hiK⟩ - u₂ ⟨i, hiK⟩) φ
    rw [hsub, S.mass_sub_left, map_sub, sub_apply, S.controlForm_sub_left]
    linarith

theorem reducedStateTrajectory_smul (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (c : ℝ) (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.reducedStateTrajectory Y_N (c • y₀) (c • u) = c • S.reducedStateTrajectory Y_N y₀ u := by
  funext ⟨i, hi⟩
  induction i with
  | zero => simp [reducedStateTrajectory_def]
  | succ i ih =>
    have hiK : i < K := Nat.lt_of_succ_lt_succ hi
    have ih' := ih (Nat.lt_of_succ_lt hi)
    have hcast : (⟨i, hiK⟩ : Fin K).castSucc = ⟨i, Nat.lt_of_succ_lt hi⟩ := rfl
    change S.reducedStateTrajectory Y_N (c • y₀) (c • u) (⟨i, hiK⟩ : Fin K).succ =
      c • S.reducedStateTrajectory Y_N y₀ u (⟨i, hiK⟩ : Fin K).succ
    rw [S.reducedStateTrajectory_succ, S.reducedStateTrajectory_succ, hcast, ih']
    symm
    set p := S.reducedStateTrajectory Y_N y₀ u (⟨i, hiK⟩ : Fin K).castSucc
    set s := S.reducedStateStep Y_N p (u ⟨i, hiK⟩)
    refine S.eq_reducedStateStep Y_N
      (Y_N.smul_mem c (S.reducedStateStep_mem Y_N p (u ⟨i, hiK⟩))) fun φ hφ ↦ ?_
    have h := S.apply_reducedStateStep_eq Y_N p (u ⟨i, hiK⟩) hφ
    simp only [Pi.smul_apply]
    change S.mass (c • s - c • p) φ + S.τ * S.a (c • s) φ =
      S.τ * S.controlForm (c • u ⟨i, hiK⟩) φ
    rw [← smul_sub, S.mass_smul_left, map_smul, smul_apply, smul_eq_mul, S.controlForm_smul_left]
    calc c * S.mass (s - p) φ + S.τ * (c * S.a s φ)
        = c * (S.mass (s - p) φ + S.τ * S.a s φ) := by ring
      _ = c * (S.τ * S.controlForm (u ⟨i, hiK⟩) φ) := by rw [h]
      _ = S.τ * (c * S.controlForm (u ⟨i, hiK⟩) φ) := by ring

/-! ### 3. Reduced Basis Galerkin Adjoint Step and Trajectory -/

/-- Single backward Galerkin RB adjoint step on `Y_N ≤ Y`. -/
def reducedAdjointStep (Y_N : Submodule ℝ Y) [CompleteSpace Y_N] (rhs : StrongDual ℝ Y) : Y :=
  (S.isCoercive_stepForm.flip.galerkinSolution Y_N rhs : Y)

theorem reducedAdjointStep_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (rhs : StrongDual ℝ Y) :
    S.reducedAdjointStep Y_N rhs =
      (S.isCoercive_stepForm.flip.galerkinSolution Y_N rhs : Y) := by rfl

theorem reducedAdjointStep_mem (Y_N : Submodule ℝ Y) [CompleteSpace Y_N] (rhs : StrongDual ℝ Y) :
    S.reducedAdjointStep Y_N rhs ∈ Y_N :=
  (S.isCoercive_stepForm.flip.galerkinSolution Y_N rhs).2

theorem apply_reducedAdjointStep_eq (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (rhs : StrongDual ℝ Y) {φ : Y} (hφ : φ ∈ Y_N) :
    S.mass φ (S.reducedAdjointStep Y_N rhs) + S.τ * S.a φ (S.reducedAdjointStep Y_N rhs) =
      rhs φ := by
  have h := S.isCoercive_stepForm.flip.apply_galerkinSolution_eq Y_N rhs hφ
  rw [← reducedAdjointStep_def, ContinuousLinearMap.flip_apply, stepForm_apply] at h
  exact h

theorem eq_reducedAdjointStep (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    {rhs : StrongDual ℝ Y} {p : Y} (hp_mem : p ∈ Y_N)
    (hp : ∀ φ ∈ Y_N, S.mass φ p + S.τ * S.a φ p = rhs φ) :
    p = S.reducedAdjointStep Y_N rhs := by
  have h := S.isCoercive_stepForm.flip.eq_galerkinSolution Y_N (u_W := ⟨p, hp_mem⟩)
    (ℓ := rhs) fun φ hφ ↦ by
      rw [ContinuousLinearMap.flip_apply, stepForm_apply]; exact hp φ hφ
  exact congr_arg Subtype.val h

/-- Recursive backward Galerkin RB adjoint descent indexed by reverse offset `d = K - 1 - k`. -/
def reducedAdjointDesc (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) : ℕ → Y :=
  Nat.rec
    (S.reducedAdjointStep Y_N
      ((S.τ * S.σ₁ + S.σ₂) • S.obsDual (y_d (lastStep hK) - y_N (Fin.last K))))
    fun d prev ↦
      if hd : K - 1 - (d + 1) < K then
        let k : Fin K := ⟨K - 1 - (d + 1), hd⟩
        S.reducedAdjointStep Y_N
          (S.embed.gelfandDual (S.embed prev) +
            (S.τ * S.σ₁) • S.obsDual (y_d k - y_N k.succ))
      else 0

theorem reducedAdjointDesc_zero (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) :
    S.reducedAdjointDesc Y_N hK y_d y_N 0 =
      S.reducedAdjointStep Y_N
        ((S.τ * S.σ₁ + S.σ₂) • S.obsDual (y_d (lastStep hK) - y_N (Fin.last K))) := by rfl

theorem reducedAdjointDesc_succ (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (d : ℕ) :
    S.reducedAdjointDesc Y_N hK y_d y_N (d + 1) =
      if hd : K - 1 - (d + 1) < K then
        let k : Fin K := ⟨K - 1 - (d + 1), hd⟩
        S.reducedAdjointStep Y_N
          (S.embed.gelfandDual (S.embed (S.reducedAdjointDesc Y_N hK y_d y_N d)) +
            (S.τ * S.σ₁) • S.obsDual (y_d k - y_N k.succ))
      else 0 := by rfl

/-- Galerkin RB adjoint trajectory solving `IsReducedAdjointSolution`. -/
def reducedAdjointTrajectory (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (k : Fin K) : Y :=
  S.reducedAdjointDesc Y_N hK y_d y_N (K - 1 - k.val)

theorem reducedAdjointTrajectory_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (k : Fin K) :
    S.reducedAdjointTrajectory Y_N hK y_d y_N k =
      S.reducedAdjointDesc Y_N hK y_d y_N (K - 1 - k.val) := by rfl

theorem reducedAdjointTrajectory_mem (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (k : Fin K) :
    S.reducedAdjointTrajectory Y_N hK y_d y_N k ∈ Y_N := by
  rw [reducedAdjointTrajectory_def]
  cases hd : K - 1 - k.val with
  | zero => exact S.reducedAdjointStep_mem Y_N _
  | succ d =>
    have hlt : K - 1 - (d + 1) < K := by omega
    rw [reducedAdjointDesc_succ]
    simp only [hlt, ↓reduceDIte]
    exact S.reducedAdjointStep_mem Y_N _

theorem apply_reducedAdjointTrajectory_last (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) {φ : Y} (hφ : φ ∈ Y_N) :
    S.mass φ (S.reducedAdjointTrajectory Y_N hK y_d y_N (lastStep hK)) +
        S.τ * S.a φ (S.reducedAdjointTrajectory Y_N hK y_d y_N (lastStep hK)) =
      (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y_d (lastStep hK) - y_N (Fin.last K)) φ := by
  rw [reducedAdjointTrajectory_def, lastStep_val, Nat.sub_self, reducedAdjointDesc_zero]
  simpa only [smul_apply, smul_eq_mul, obsDual_apply] using
    S.apply_reducedAdjointStep_eq Y_N
      ((S.τ * S.σ₁ + S.σ₂) • S.obsDual (y_d (lastStep hK) - y_N (Fin.last K))) hφ

theorem apply_reducedAdjointTrajectory_lt (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y)
    {k : Fin K} (hk : k.val + 1 < K) {φ : Y} (hφ : φ ∈ Y_N) :
    S.mass φ (S.reducedAdjointTrajectory Y_N hK y_d y_N k -
          S.reducedAdjointTrajectory Y_N hK y_d y_N ⟨k.val + 1, hk⟩) +
        S.τ * S.a φ (S.reducedAdjointTrajectory Y_N hK y_d y_N k) =
      S.τ * S.σ₁ * S.obsInner (y_d k - y_N k.succ) φ := by
  have hstep : K - 1 - k.val = (K - 1 - (k.val + 1)) + 1 := by omega
  have hd : K - 1 - ((K - 1 - (k.val + 1)) + 1) < K := by omega
  have hkeq : (⟨K - 1 - ((K - 1 - (k.val + 1)) + 1), hd⟩ : Fin K) = k := by
    ext; dsimp only [Fin.val_mk]; omega
  rw [reducedAdjointTrajectory_def, hstep, reducedAdjointDesc_succ]
  simp only [hd, ↓reduceDIte]
  have h := S.apply_reducedAdjointStep_eq Y_N
    (S.embed.gelfandDual (S.embed (S.reducedAdjointDesc Y_N hK y_d y_N (K - 1 - (k.val + 1)))) +
      (S.τ * S.σ₁) • S.obsDual
        (y_d ⟨K - 1 - ((K - 1 - (k.val + 1)) + 1), hd⟩ -
          y_N (⟨K - 1 - ((K - 1 - (k.val + 1)) + 1), hd⟩ : Fin K).succ)) hφ
  rw [add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul, obsDual_apply,
    ← mass_def, S.mass_comm _ φ, hkeq] at h
  rw [S.mass_sub_right, reducedAdjointTrajectory_def, hkeq]
  dsimp only [Fin.val_mk]
  linarith

theorem isReducedAdjointSolution_reducedAdjointTrajectory (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) :
    S.IsReducedAdjointSolution Y_N hK y_d y_N (S.reducedAdjointTrajectory Y_N hK y_d y_N) :=
  ⟨S.reducedAdjointTrajectory_mem Y_N hK y_d y_N,
    fun _ hk _ hφ ↦ S.apply_reducedAdjointTrajectory_lt Y_N hK y_d y_N hk hφ,
    fun _ hφ ↦ S.apply_reducedAdjointTrajectory_last Y_N hK y_d y_N hφ⟩

theorem isReducedAdjointSolution_iff_eq (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    S.IsReducedAdjointSolution Y_N hK y_d y_N p_N ↔
      p_N = S.reducedAdjointTrajectory Y_N hK y_d y_N := by
  refine ⟨fun ⟨hp_mem, hp_lt, hp_last⟩ ↦ funext fun k ↦ ?_,
    fun h ↦ h ▸ S.isReducedAdjointSolution_reducedAdjointTrajectory Y_N hK y_d y_N⟩
  have haux : ∀ d : ℕ, ∀ j : Fin K, K - 1 - j.val = d →
      p_N j = S.reducedAdjointTrajectory Y_N hK y_d y_N j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj_eq : j = lastStep hK := by ext; rw [lastStep_val]; omega
      subst hj_eq
      rw [reducedAdjointTrajectory_def, lastStep_val, Nat.sub_self, reducedAdjointDesc_zero]
      exact S.eq_reducedAdjointStep Y_N (hp_mem _) fun φ hφ ↦ by
        simpa only [smul_apply, smul_eq_mul, obsDual_apply] using hp_last φ hφ
    | succ d ih =>
      intro j hj
      have hj1 : j.val + 1 < K := by omega
      have ih_next := ih ⟨j.val + 1, hj1⟩ (by dsimp; omega)
      have h1 : ∀ φ ∈ Y_N, S.mass φ (p_N j) + S.τ * S.a φ (p_N j) =
          S.mass φ (S.reducedAdjointTrajectory Y_N hK y_d y_N ⟨j.val + 1, hj1⟩) +
            S.τ * S.σ₁ * S.obsInner (y_d j - y_N j.succ) φ := by
        intro φ hφ
        have h' := hp_lt j hj1 φ hφ
        rw [S.mass_sub_right, ih_next] at h'
        linarith
      have h2 : ∀ φ ∈ Y_N, S.mass φ (S.reducedAdjointTrajectory Y_N hK y_d y_N j) +
            S.τ * S.a φ (S.reducedAdjointTrajectory Y_N hK y_d y_N j) =
          S.mass φ (S.reducedAdjointTrajectory Y_N hK y_d y_N ⟨j.val + 1, hj1⟩) +
            S.τ * S.σ₁ * S.obsInner (y_d j - y_N j.succ) φ := by
        intro φ hφ
        have h' := S.apply_reducedAdjointTrajectory_lt Y_N hK y_d y_N hj1 hφ
        rw [S.mass_sub_right] at h'
        linarith
      have h1' := S.eq_reducedAdjointStep Y_N (hp_mem j) (rhs := S.embed.gelfandDual
          (S.embed (S.reducedAdjointTrajectory Y_N hK y_d y_N ⟨j.val + 1, hj1⟩)) +
        (S.τ * S.σ₁) • S.obsDual (y_d j - y_N j.succ)) fun φ hφ ↦ by
          rw [add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
            obsDual_apply, ← mass_def, S.mass_comm _ φ]
          exact h1 φ hφ
      have h2' := S.eq_reducedAdjointStep Y_N
        (S.reducedAdjointTrajectory_mem Y_N hK y_d y_N j) (rhs := S.embed.gelfandDual
          (S.embed (S.reducedAdjointTrajectory Y_N hK y_d y_N ⟨j.val + 1, hj1⟩)) +
        (S.τ * S.σ₁) • S.obsDual (y_d j - y_N j.succ)) fun φ hφ ↦ by
          rw [add_apply, ContinuousLinearMap.gelfandDual_apply, smul_apply, smul_eq_mul,
            obsDual_apply, ← mass_def, S.mass_comm _ φ]
          exact h2 φ hφ
      exact h1'.trans h2'.symm
  exact haux (K - 1 - k.val) k rfl

theorem reducedAdjointTrajectory_sub (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hK : 0 < K) (y_d₁ y_d₂ : Fin K → Y) (y₁ y₂ : Fin (K + 1) → Y) :
    S.reducedAdjointTrajectory Y_N hK (y_d₁ - y_d₂) (y₁ - y₂) =
      S.reducedAdjointTrajectory Y_N hK y_d₁ y₁ -
        S.reducedAdjointTrajectory Y_N hK y_d₂ y₂ := by
  symm
  rw [← S.isReducedAdjointSolution_iff_eq]
  refine ⟨fun k ↦ Y_N.sub_mem (S.reducedAdjointTrajectory_mem Y_N hK y_d₁ y₁ k)
      (S.reducedAdjointTrajectory_mem Y_N hK y_d₂ y₂ k), ?_, ?_⟩
  · intro k hk φ hφ
    have h1 := S.apply_reducedAdjointTrajectory_lt Y_N hK y_d₁ y₁ hk hφ
    have h2 := S.apply_reducedAdjointTrajectory_lt Y_N hK y_d₂ y₂ hk hφ
    have hsub : (S.reducedAdjointTrajectory Y_N hK y_d₁ y₁ -
          S.reducedAdjointTrajectory Y_N hK y_d₂ y₂) k -
        (S.reducedAdjointTrajectory Y_N hK y_d₁ y₁ -
          S.reducedAdjointTrajectory Y_N hK y_d₂ y₂) ⟨k.val + 1, hk⟩ =
        (S.reducedAdjointTrajectory Y_N hK y_d₁ y₁ k -
          S.reducedAdjointTrajectory Y_N hK y_d₁ y₁ ⟨k.val + 1, hk⟩) -
        (S.reducedAdjointTrajectory Y_N hK y_d₂ y₂ k -
          S.reducedAdjointTrajectory Y_N hK y_d₂ y₂ ⟨k.val + 1, hk⟩) := by
      simp only [Pi.sub_apply]; abel
    have hobs : S.obsInner ((y_d₁ - y_d₂) k - (y₁ - y₂) k.succ) φ =
        S.obsInner (y_d₁ k - y₁ k.succ) φ - S.obsInner (y_d₂ k - y₂ k.succ) φ := by
      simp only [obsInner_def, Pi.sub_apply, map_sub, inner_sub_left]; ring
    simp only [Pi.sub_apply] at hsub hobs ⊢
    rw [hsub, S.mass_sub_right, map_sub (S.a φ), hobs]
    linarith
  · intro φ hφ
    have h1 := S.apply_reducedAdjointTrajectory_last Y_N hK y_d₁ y₁ hφ
    have h2 := S.apply_reducedAdjointTrajectory_last Y_N hK y_d₂ y₂ hφ
    have hobs : S.obsInner ((y_d₁ - y_d₂) (lastStep hK) - (y₁ - y₂) (Fin.last K)) φ =
        S.obsInner (y_d₁ (lastStep hK) - y₁ (Fin.last K)) φ -
          S.obsInner (y_d₂ (lastStep hK) - y₂ (Fin.last K)) φ := by
      simp only [obsInner_def, Pi.sub_apply, map_sub, inner_sub_left]; ring
    simp only [Pi.sub_apply] at hobs ⊢
    rw [S.mass_sub_right, map_sub (S.a φ), hobs]
    linarith

end ParabolicOcp

end Papers.arxiv_2111_00597
