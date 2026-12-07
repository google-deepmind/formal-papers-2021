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

public import Papers.arxiv_2105_01286.Penalties
import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Optimal Control Problem and Lossless Relaxation

This module formalizes Problem (4) from Section 2 (``) and Problem (5) and
Proposition 1 from Section 3 (``) of Fu, Xing, and Boyd
(arXiv:2105.01286v2), together with an erratum counterexample under non-strict hinge penalties
and an intended-domain non-vacuity witness with strictly positive beam intensities and doses.

## Main declarations

* `Papers.arxiv_2105_01286.IsOptimalControlFeasible`,
  `Papers.arxiv_2105_01286.IsOptimalControlSolution`,
  `Papers.arxiv_2105_01286.convex_setOf_isOptimalControlFeasible_zero_beta`: Problem (4).
* `Papers.arxiv_2105_01286.IsRelaxedHealthDynamics`,
  `Papers.arxiv_2105_01286.IsRelaxedFeasible`,
  `Papers.arxiv_2105_01286.convex_setOf_oarRelaxedConstraint`,
  `Papers.arxiv_2105_01286.IsRelaxedSolution`: Problem (5).
* `Papers.arxiv_2105_01286.relaxed_lq_dynamics_tight_of_strictMono`,
  `Papers.arxiv_2105_01286.isRelaxedSolution_iff_isOptimalControlSolution`,
  `Papers.arxiv_2105_01286.rolloutHealth_optimal_of_isRelaxedSolution_of_mono`: Proposition 1
  tightness, equivalence, and weak-monotone rollout optimality.
* `Papers.arxiv_2105_01286.exists_hinge_relaxedSolution_not_tight`,
  `Papers.arxiv_2105_01286.exists_nondegenerate_optimalControlSolution`: hinge-penalty
  counterexample and strictly positive $2$-session, $2$-structure, $2$-beam witness.

## Source correspondence

* Section 2, Problem (4) (``): `IsOptimalControlFeasible`,
  `IsOptimalControlSolution`, `convex_setOf_isOptimalControlFeasible_zero_beta`.
* Section 3 (``), Problem (5) (``) and Proposition 1
  (``): `IsRelaxedHealthDynamics`, `IsRelaxedFeasible`,
  `IsRelaxedSolution`, `relaxed_lq_dynamics_tight_of_strictMono`,
  `isRelaxedSolution_iff_isOptimalControlSolution`.

## Formalization Notes

* In Section 2 (``), the hinge penalty is only weakly coordinatewise
  monotone (`not_isStrictCoordHealthMonotone_hingeHealthPenalty`), whereas Proposition 1
  (``) requires strict monotonicity (`IsStrictCoordHealthMonotone`) and
  finiteness of the optimal objective (`totalObjective φ ψ dStar hStar ≠ ⊤`) to force exact
  equality $h_t^\star = f_t(h_{t-1}^\star, d_t^\star)$ at every relaxed optimum
  (`exists_hinge_relaxedSolution_not_tight`). Under weak monotonicity, exact rollout preserves
  feasibility and does not worsen the objective
  (`rolloutHealth_optimal_of_isRelaxedSolution_of_mono`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_01286

open Finset

/-! ### Section 2: Optimal Control Problem (4) -/

section OptimalControlProblem

variable {T K n : ℕ}

/-- Feasibility predicate for the discrete-time optimal control problem (Problem (4)):
$h_t = f_t(h_{t-1}, d_t)$, extended-real health bounds $H_t$, linear dose map $d_t = A_t b_t$,
extended-real dose bounds $0 \le d_t \le D_t$, and beam bounds $0 \le b_t \le B_t$. -/
def IsOptimalControlFeasible (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ) (d h : Fin T → Fin K → ℝ) : Prop :=
  IsHealthTrajectory h₀ f d h ∧ IsHealthBounded targets H h ∧
    (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧ IsDoseBounded D d ∧ IsBeamBounded B b

/-- Definitional unfolding of `IsOptimalControlFeasible`. -/
theorem isOptimalControlFeasible_def (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ)
    (d h : Fin T → Fin K → ℝ) : IsOptimalControlFeasible targets h₀ f A B D H b d h =
      (IsHealthTrajectory h₀ f d h ∧ IsHealthBounded targets H h ∧
      (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧ IsDoseBounded D d ∧ IsBeamBounded B b) := by rfl

@[simp, grind =]
theorem isOptimalControlFeasible_iff (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ)
    (d h : Fin T → Fin K → ℝ) : IsOptimalControlFeasible targets h₀ f A B D H b d h ↔
      IsHealthTrajectory h₀ f d h ∧ IsHealthBounded targets H h ∧
      (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧ IsDoseBounded D d ∧ IsBeamBounded B b := Iff.rfl

/-- Global optimality predicate for the discrete-time optimal control problem (Problem (4)):
$(b^\star, d^\star, h^\star)$ is feasible and minimizes $\phi(d) + \psi(h)$ among all feasible
triples $(b, d, h)$. -/
def IsOptimalControlSolution (targets : Set (Fin K))
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar hStar : Fin T → Fin K → ℝ) : Prop :=
  IsOptimalControlFeasible targets h₀ f A B D H bStar dStar hStar ∧
  ∀ b d h, IsOptimalControlFeasible targets h₀ f A B D H b d h →
    totalObjective φ ψ dStar hStar ≤ totalObjective φ ψ d h

/-- Definitional unfolding of `IsOptimalControlSolution`. -/
theorem isOptimalControlSolution_def (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ) (dStar hStar : Fin T → Fin K → ℝ) :
    IsOptimalControlSolution targets φ ψ h₀ f A B D H bStar dStar hStar =
      (IsOptimalControlFeasible targets h₀ f A B D H bStar dStar hStar ∧
      ∀ b d h, IsOptimalControlFeasible targets h₀ f A B D H b d h →
        totalObjective φ ψ dStar hStar ≤ totalObjective φ ψ d h) := by rfl

@[simp, grind =]
theorem isOptimalControlSolution_iff (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ) (dStar hStar : Fin T → Fin K → ℝ) :
    IsOptimalControlSolution targets φ ψ h₀ f A B D H bStar dStar hStar ↔
      IsOptimalControlFeasible targets h₀ f A B D H bStar dStar hStar ∧
      ∀ b d h, IsOptimalControlFeasible targets h₀ f A B D H b d h →
        totalObjective φ ψ dStar hStar ≤ totalObjective φ ψ d h := Iff.rfl

/-- When the quadratic dose effect in the LQ health dynamics vanishes ($\beta_t = 0$), the
feasible set of the optimal control problem (Problem (4)) is convex. -/
theorem convex_setOf_isOptimalControlFeasible_zero_beta (targets : Set (Fin K))
    (h₀ : Fin K → ℝ) (α γ : Fin T → Fin K → ℝ) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D H : Fin T → Fin K → EReal) :
    Convex ℝ
      {p : (Fin T → Fin n → ℝ) × (Fin T → Fin K → ℝ) × (Fin T → Fin K → ℝ) |
        IsOptimalControlFeasible targets h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t))
          A B D H p.1 p.2.1 p.2.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isOptimalControlFeasible_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨htraj₁, hH₁, hdA₁, hD₁, hB₁⟩
  rcases hp₂ with ⟨htraj₂, hH₂, hdA₂, hD₂, hB₂⟩
  refine ⟨?_, convex_setOf_isHealthBounded targets H hH₁ hH₂ ha hb hab, ?_,
    convex_setOf_isDoseBounded D hD₁ hD₂ ha hb hab,
    convex_setOf_isBeamBounded B hB₁ hB₂ ha hb hab⟩
  · rw [isHealthTrajectory_def]
    intro t
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
    rw [prevHealth_combo h₀ p₁.2.2 p₂.2.2 hab t]
    change a • p₁.2.2 t + b • p₂.2.2 t =
      lqHealthStep (α t) 0 (γ t)
        (a • prevHealth h₀ p₁.2.2 t + b • prevHealth h₀ p₂.2.2 t)
        (a • p₁.2.1 t + b • p₂.2.1 t)
    have h1 := (isHealthTrajectory_iff _ _ _ _).mp htraj₁ t
    have h2 := (isHealthTrajectory_iff _ _ _ _).mp htraj₂ t
    rw [lqHealthStep_zero_beta_combo (α t) (γ t) _ _ _ _ hab, ← h1, ← h2]
  · intro t
    change a • p₁.2.1 t + b • p₂.2.1 t = doseMap (A t) (a • p₁.1 t + b • p₂.1 t)
    rw [doseMap_add, doseMap_smul, doseMap_smul, ← hdA₁ t, ← hdA₂ t]

end OptimalControlProblem

/-! ### Section 3: Lossless Relaxation Problem (5) and Proposition 1 -/

section LosslessRelaxation

variable {T K n : ℕ}

/-- Relaxed health dynamics constraints in Problem (5):
$h_{t,i} \ge f_{t,i}(h_{t-1}, d_t)$ for targets $i \in \mathcal{T}$ and
$h_{t,i} \le f_{t,i}(h_{t-1}, d_t)$ for organs-at-risk $i \notin \mathcal{T}$. -/
def IsRelaxedHealthDynamics (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (d h : Fin T → Fin K → ℝ) : Prop :=
  (∀ t : Fin T, ∀ i ∈ targets, f t (prevHealth h₀ h t) (d t) i ≤ h t i) ∧
  (∀ t : Fin T, ∀ i ∉ targets, h t i ≤ f t (prevHealth h₀ h t) (d t) i)

/-- Definitional unfolding of `IsRelaxedHealthDynamics`. -/
theorem isRelaxedHealthDynamics_def (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (d h : Fin T → Fin K → ℝ) :
    IsRelaxedHealthDynamics targets h₀ f d h =
      ((∀ t : Fin T, ∀ i ∈ targets, f t (prevHealth h₀ h t) (d t) i ≤ h t i) ∧
      (∀ t : Fin T, ∀ i ∉ targets, h t i ≤ f t (prevHealth h₀ h t) (d t) i)) := by rfl

@[simp, grind =]
theorem isRelaxedHealthDynamics_iff (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)) (d h : Fin T → Fin K → ℝ) :
    IsRelaxedHealthDynamics targets h₀ f d h ↔
      (∀ t : Fin T, ∀ i ∈ targets, f t (prevHealth h₀ h t) (d t) i ≤ h t i) ∧
      (∀ t : Fin T, ∀ i ∉ targets, h t i ≤ f t (prevHealth h₀ h t) (d t) i) := Iff.rfl

/-- Any exact health trajectory $h_t = f_t(h_{t-1}, d_t)$ satisfies the relaxed health dynamics
inequalities. -/
theorem IsHealthTrajectory.toIsRelaxedHealthDynamics
    {targets : Set (Fin K)} {h₀ : Fin K → ℝ}
    {f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)}
    {d h : Fin T → Fin K → ℝ} (hh : IsHealthTrajectory h₀ f d h) :
    IsRelaxedHealthDynamics targets h₀ f d h := by
  rw [isHealthTrajectory_iff] at hh
  exact ⟨fun t i _ ↦ le_of_eq (congrFun (hh t).symm i), fun t i _ ↦ le_of_eq (congrFun (hh t) i)⟩

/-- Feasibility predicate for the relaxed problem (Problem (5)). -/
def IsRelaxedFeasible (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ) (d h : Fin T → Fin K → ℝ) : Prop :=
  IsRelaxedHealthDynamics targets h₀ f d h ∧ IsHealthBounded targets H h ∧
    (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧ IsDoseBounded D d ∧ IsBeamBounded B b

/-- Definitional unfolding of `IsRelaxedFeasible`. -/
theorem isRelaxedFeasible_def (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ) (d h : Fin T → Fin K → ℝ) :
    IsRelaxedFeasible targets h₀ f A B D H b d h =
      (IsRelaxedHealthDynamics targets h₀ f d h ∧ IsHealthBounded targets H h ∧
      (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧ IsDoseBounded D d ∧ IsBeamBounded B b) := by rfl

@[simp, grind =]
theorem isRelaxedFeasible_iff (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ) (d h : Fin T → Fin K → ℝ) :
    IsRelaxedFeasible targets h₀ f A B D H b d h ↔
      IsRelaxedHealthDynamics targets h₀ f d h ∧ IsHealthBounded targets H h ∧
      (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧ IsDoseBounded D d ∧ IsBeamBounded B b := Iff.rfl

/-- Every feasible point of the exact optimal control problem (Problem (4)) is feasible for the
relaxed problem (Problem (5)). -/
theorem IsOptimalControlFeasible.toIsRelaxedFeasible
    {targets : Set (Fin K)} {h₀ : Fin K → ℝ}
    {f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {b : Fin T → Fin n → ℝ} {d h : Fin T → Fin K → ℝ}
    (hfeas : IsOptimalControlFeasible targets h₀ f A B D H b d h) :
    IsRelaxedFeasible targets h₀ f A B D H b d h := by
  rw [isOptimalControlFeasible_iff] at hfeas
  exact ⟨hfeas.1.toIsRelaxedHealthDynamics, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2⟩

/-- When $\beta_{t,i} \ge 0$ for all organs-at-risk $i \notin \mathcal{T}$, the relaxed OAR health
dynamics constraint set is convex. -/
theorem convex_setOf_oarRelaxedConstraint (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (α β γ : Fin T → Fin K → ℝ) (hβ : ∀ t, ∀ i ∉ targets, 0 ≤ β t i) :
    Convex ℝ
      {p : (Fin T → Fin K → ℝ) × (Fin T → Fin K → ℝ) |
        ∀ t : Fin T, ∀ i ∉ targets,
          p.2 t i ≤ lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ p.2 t) (p.1 t) i} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab t i hi
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
  rw [prevHealth_combo h₀ p₁.2 p₂.2 hab t]
  have hconc := (concaveOn_lqHealthStep_coord (α t) (β t) (γ t) (hβ t i hi)).2
    trivial trivial ha hb hab
    (x := (prevHealth h₀ p₁.2 t, p₁.1 t)) (y := (prevHealth h₀ p₂.2 t, p₂.1 t))
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hconc
  have hle1 := mul_le_mul_of_nonneg_left (hp₁ t i hi) ha
  have hle2 := mul_le_mul_of_nonneg_left (hp₂ t i hi) hb
  exact (add_le_add hle1 hle2).trans hconc

/-- Global optimality predicate for the relaxed problem (Problem (5)). -/
def IsRelaxedSolution (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar hStar : Fin T → Fin K → ℝ) : Prop :=
  IsRelaxedFeasible targets h₀ f A B D H bStar dStar hStar ∧
  ∀ b d h, IsRelaxedFeasible targets h₀ f A B D H b d h →
    totalObjective φ ψ dStar hStar ≤ totalObjective φ ψ d h

/-- Definitional unfolding of `IsRelaxedSolution`. -/
theorem isRelaxedSolution_def (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar hStar : Fin T → Fin K → ℝ) :
    IsRelaxedSolution targets φ ψ h₀ f A B D H bStar dStar hStar =
      (IsRelaxedFeasible targets h₀ f A B D H bStar dStar hStar ∧
      ∀ b d h, IsRelaxedFeasible targets h₀ f A B D H b d h →
        totalObjective φ ψ dStar hStar ≤ totalObjective φ ψ d h) := by rfl

@[simp, grind =]
theorem isRelaxedSolution_iff (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar hStar : Fin T → Fin K → ℝ) :
    IsRelaxedSolution targets φ ψ h₀ f A B D H bStar dStar hStar ↔
      IsRelaxedFeasible targets h₀ f A B D H bStar dStar hStar ∧
      ∀ b d h, IsRelaxedFeasible targets h₀ f A B D H b d h →
        totalObjective φ ψ dStar hStar ≤ totalObjective φ ψ d h := Iff.rfl

private theorem update_coord_apply_of_ne (h : Fin T → Fin K → ℝ)
    (t s : Fin T) {i j : Fin K} (v : ℝ) (hji : j ≠ i) :
    Function.update h t (Function.update (h t) i v) s j = h s j := by
  by_cases hst : s = t
  · subst hst; simp [Function.update_of_ne hji]
  · simp [Function.update_of_ne hst]

private theorem prevHealth_update_coord_apply (h₀ : Fin K → ℝ) (h : Fin T → Fin K → ℝ)
    (t s : Fin T) (i j : Fin K) (v : ℝ) :
    prevHealth h₀ (Function.update h t (Function.update (h t) i v)) s j =
      if s.val = 0 then h₀ j
      else if (⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le s.val 1) s.isLt⟩ : Fin T) = t ∧ j = i
        then v else prevHealth h₀ h s j := by
  by_cases hs : s.val = 0
  · simp [hs, prevHealth_of_val_eq_zero _ _ hs]
  · have hpos : 0 < s.val := Nat.pos_of_ne_zero hs
    simp only [hs, ↓reduceIte]
    rw [prevHealth_of_val_pos _ _ hpos, prevHealth_of_val_pos _ _ hpos]
    by_cases hst : (⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le s.val 1) s.isLt⟩ : Fin T) = t
    · by_cases hji : j = i
      · subst hst hji; simp
      · simp [hst, hji]
    · simp [hst]

private theorem prevHealth_update_coord_le (h₀ : Fin K → ℝ) (h : Fin T → Fin K → ℝ)
    (t s : Fin T) (i : Fin K) {v : ℝ} (hv : v ≤ h t i) :
    prevHealth h₀ (Function.update h t (Function.update (h t) i v)) s i ≤ prevHealth h₀ h s i := by
  rw [prevHealth_update_coord_apply]; split_ifs with hs hc
  · simp [prevHealth_of_val_eq_zero _ _ hs]
  · rw [prevHealth_of_val_pos _ _ (Nat.pos_of_ne_zero hs), hc.1]; exact hv
  · exact le_rfl

private theorem prevHealth_update_coord_ge (h₀ : Fin K → ℝ) (h : Fin T → Fin K → ℝ)
    (t s : Fin T) (i : Fin K) {v : ℝ} (hv : h t i ≤ v) :
    prevHealth h₀ h s i ≤ prevHealth h₀ (Function.update h t (Function.update (h t) i v)) s i := by
  rw [prevHealth_update_coord_apply]; split_ifs with hs hc
  · simp [prevHealth_of_val_eq_zero _ _ hs]
  · rw [prevHealth_of_val_pos _ _ (Nat.pos_of_ne_zero hs), hc.1]; exact hv
  · exact le_rfl

private theorem prevHealth_update_coord_ne (h₀ : Fin K → ℝ) (h : Fin T → Fin K → ℝ)
    (t s : Fin T) {i j : Fin K} (v : ℝ) (hji : j ≠ i) :
    prevHealth h₀ (Function.update h t (Function.update (h t) i v)) s j = prevHealth h₀ h s j := by
  rw [prevHealth_update_coord_apply]; split_ifs with hs hc
  · simp [prevHealth_of_val_eq_zero _ _ hs]
  · exact absurd hc.2 hji
  · rfl

private theorem sum_lt_sum_ereal_at {ι : Type*} (s : Finset ι) {f g : ι → EReal}
    {t : ι} (ht : t ∈ s) (hle : ∀ i ∈ s, f i ≤ g i) (hlt : f t < g t)
    (hfbot : ∀ i ∈ s, f i ≠ ⊥) (hgtop : ∀ i ∈ s, g i ≠ ⊤) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  have hftop : ∀ i ∈ s, f i ≠ ⊤ := fun i hi ↦ ne_top_of_le_ne_top (hgtop i hi) (hle i hi)
  have hgbot : ∀ i ∈ s, g i ≠ ⊥ := fun i hi ↦ fun hb ↦ hfbot i hi (le_bot_iff.mp (hb ▸ hle i hi))
  have hf_eq : ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    exact sum_congr rfl fun i hi ↦ (EReal.coe_toReal (hftop i hi) (hfbot i hi)).symm
  have hg_eq : ∑ i ∈ s, g i = ((∑ i ∈ s, (g i).toReal : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    exact sum_congr rfl fun i hi ↦ (EReal.coe_toReal (hgtop i hi) (hgbot i hi)).symm
  rw [hf_eq, hg_eq, EReal.coe_lt_coe_iff]
  refine sum_lt_sum (fun i hi ↦ EReal.toReal_le_toReal (hle i hi) (hfbot i hi) (hgtop i hi))
    ⟨t, ht, ?_⟩
  rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hftop t ht) (hfbot t ht),
    EReal.coe_toReal (hgtop t ht) (hgbot t ht)]
  exact hlt

/-- **Tightness of the relaxed linear-quadratic health dynamics**: if $(b^\star, d^\star, h^\star)$
is a finite-objective optimal solution of the relaxed problem (Problem (5)) with LQ health dynamics
and every session health penalty $\psi_t$ is strictly coordinatewise monotone
(`IsStrictCoordHealthMonotone`), then $h_t^\star = f_t(h_{t-1}^\star, d_t^\star)$ for all
$t = 1, \ldots, T$. -/
theorem relaxed_lq_dynamics_tight_of_strictMono
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {bStar : Fin T → Fin n → ℝ}
    {dStar hStar : Fin T → Fin K → ℝ}
    (hsol : IsRelaxedSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar)
    (hmono : ∀ t : Fin T, IsStrictCoordHealthMonotone targets (ψ t))
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (hFin : totalObjective φ ψ dStar hStar ≠ ⊤) :
    IsHealthTrajectory h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) dStar hStar := by
  have hdbot : totalDosePenalty φ dStar ≠ ⊥ := totalDosePenalty_ne_bot hφ_bot dStar
  have hhbot : totalHealthPenalty ψ hStar ≠ ⊥ := totalHealthPenalty_ne_bot hψ_bot hStar
  rw [totalObjective_apply] at hFin
  have hdtop : totalDosePenalty φ dStar ≠ ⊤ :=
    ((EReal.add_ne_top_iff_ne_top₂ hdbot hhbot).mp hFin).1
  have hhtop : totalHealthPenalty ψ hStar ≠ ⊤ :=
    ((EReal.add_ne_top_iff_ne_top₂ hdbot hhbot).mp hFin).2
  have hψtop : ∀ s : Fin T, ψ s (hStar s) ≠ ⊤ := (totalHealthPenalty_ne_top hψ_bot).mp hhtop
  have hmono' : ∀ s,
      (∀ h : Fin K → ℝ, ∀ i ∈ targets, ∀ x y : ℝ,
        x < y → ψ s (Function.update h i y) ≠ ⊤ →
          ψ s (Function.update h i x) < ψ s (Function.update h i y)) ∧
      (∀ h : Fin K → ℝ, ∀ i ∉ targets, ∀ x y : ℝ,
        x < y → ψ s (Function.update h i x) ≠ ⊤ →
          ψ s (Function.update h i y) < ψ s (Function.update h i x)) :=
    fun s ↦ (isStrictCoordHealthMonotone_iff targets (ψ s)).mp (hmono s)
  rw [isRelaxedSolution_iff, isRelaxedFeasible_iff, isRelaxedHealthDynamics_iff,
    isHealthBounded_iff] at hsol
  rcases hsol with ⟨⟨⟨hTargetDyn, hOarDyn⟩, ⟨hTargetH, hOarH⟩, hdA, hD, hB⟩, hOpt⟩
  rw [isHealthTrajectory_iff]
  intro t; ext i
  let v := lqHealthStep (α t) (β t) (γ t) (prevHealth h₀ hStar t) (dStar t) i
  let hHat : Fin T → Fin K → ℝ := Function.update hStar t (Function.update (hStar t) i v)
  have hprev_self : prevHealth h₀ hHat t = prevHealth h₀ hStar t :=
    prevHealth_update_of_ne h₀ hStar t t _ (Nat.ne_of_gt (Nat.lt_succ_self t.val))
  have hLowerContra (hFeasHat : IsRelaxedFeasible targets h₀
      (fun s ↦ lqHealthStep (α s) (β s) (γ s)) A B D H bStar dStar hHat)
      (hψlt : ψ t (hHat t) < ψ t (hStar t)) : False := by
    have hSumLt : totalHealthPenalty ψ hHat < totalHealthPenalty ψ hStar := by
      rw [totalHealthPenalty_apply, totalHealthPenalty_apply]
      refine sum_lt_sum_ereal_at univ (mem_univ t) (fun s _ ↦ ?_) hψlt
        (fun s _ ↦ hψ_bot s _) (fun s _ ↦ hψtop s)
      by_cases hst : s = t
      · subst hst; exact hψlt.le
      · simp [hHat, Function.update_of_ne hst]
    have hObjLt : totalObjective φ ψ dStar hHat < totalObjective φ ψ dStar hStar := by
      rw [totalObjective_apply, totalObjective_apply, ← EReal.coe_toReal hdtop hdbot]
      exact EReal.add_lt_add_left_coe hSumLt _
    exact not_le_of_gt hObjLt (hOpt bStar dStar hHat hFeasHat)
  by_cases hi : i ∈ targets
  · refine le_antisymm ?_ (hTargetDyn t i hi)
    by_contra! hlt
    have hψlt : ψ t (hHat t) < ψ t (hStar t) := by
      simpa [hHat, Function.update_eq_self] using
        (hmono' t).1 (hStar t) i hi v (hStar t i) hlt
          (by simpa [Function.update_eq_self] using hψtop t)
    refine hLowerContra ?_ hψlt
    rw [isRelaxedFeasible_iff, isRelaxedHealthDynamics_iff, isHealthBounded_iff]
    refine ⟨⟨fun s j hj ↦ ?_, fun s j hj ↦ ?_⟩, ⟨fun s j hj ↦ ?_, fun s j hj ↦ ?_⟩, hdA, hD, hB⟩
    · by_cases hji : j = i
      · subst hji; by_cases hst : s = t
        · subst hst; rw [hprev_self]; simp [hHat, v]
        · simp only [hHat, Function.update_of_ne hst]
          exact (lqHealthStep_mono_prev _ _ _ _
            (prevHealth_update_coord_le h₀ hStar t s j hlt.le)).trans (hTargetDyn s j hj)
      · dsimp only [hHat]; rw [update_coord_apply_of_ne hStar t s v hji,
          lqHealthStep_congr_coord _ _ _ (prevHealth_update_coord_ne h₀ hStar t s v hji) rfl]
        exact hTargetDyn s j hj
    · have hji : j ≠ i := fun hEq ↦ hj (hEq ▸ hi)
      dsimp only [hHat]; rw [update_coord_apply_of_ne hStar t s v hji,
        lqHealthStep_congr_coord _ _ _ (prevHealth_update_coord_ne h₀ hStar t s v hji) rfl]
      exact hOarDyn s j hj
    · by_cases hji : j = i
      · subst hji; by_cases hst : s = t
        · subst hst; simp only [hHat, Function.update_self]
          exact (EReal.coe_le_coe_iff.mpr hlt.le).trans (hTargetH s j hj)
        · simp [hHat, Function.update_of_ne hst, hTargetH s j hj]
      · dsimp only [hHat]; rw [update_coord_apply_of_ne hStar t s v hji]; exact hTargetH s j hj
    · have hji : j ≠ i := fun hEq ↦ hj (hEq ▸ hi)
      dsimp only [hHat]; rw [update_coord_apply_of_ne hStar t s v hji]; exact hOarH s j hj
  · refine le_antisymm (hOarDyn t i hi) ?_
    by_contra! hlt
    have hψlt : ψ t (hHat t) < ψ t (hStar t) := by
      simpa [hHat, Function.update_eq_self] using
        (hmono' t).2 (hStar t) i hi (hStar t i) v hlt
          (by simpa [Function.update_eq_self] using hψtop t)
    refine hLowerContra ?_ hψlt
    rw [isRelaxedFeasible_iff, isRelaxedHealthDynamics_iff, isHealthBounded_iff]
    refine ⟨⟨fun s j hj ↦ ?_, fun s j hj ↦ ?_⟩, ⟨fun s j hj ↦ ?_, fun s j hj ↦ ?_⟩, hdA, hD, hB⟩
    · have hji : j ≠ i := fun hEq ↦ hi (hEq ▸ hj)
      dsimp only [hHat]; rw [update_coord_apply_of_ne hStar t s v hji,
        lqHealthStep_congr_coord _ _ _ (prevHealth_update_coord_ne h₀ hStar t s v hji) rfl]
      exact hTargetDyn s j hj
    · by_cases hji : j = i
      · subst hji; by_cases hst : s = t
        · subst hst; rw [hprev_self]; simp [hHat, v]
        · simp only [hHat, Function.update_of_ne hst]
          exact (hOarDyn s j hj).trans (lqHealthStep_mono_prev _ _ _ _
            (prevHealth_update_coord_ge h₀ hStar t s j hlt.le))
      · dsimp only [hHat]; rw [update_coord_apply_of_ne hStar t s v hji,
          lqHealthStep_congr_coord _ _ _ (prevHealth_update_coord_ne h₀ hStar t s v hji) rfl]
        exact hOarDyn s j hj
    · have hji : j ≠ i := fun hEq ↦ hi (hEq ▸ hj)
      dsimp only [hHat]; rw [update_coord_apply_of_ne hStar t s v hji]; exact hTargetH s j hj
    · by_cases hji : j = i
      · subst hji; by_cases hst : s = t
        · subst hst; simp only [hHat, Function.update_self]
          exact (hOarH s j hj).trans (EReal.coe_le_coe_iff.mpr hlt.le)
        · simp [hHat, Function.update_of_ne hst, hOarH s j hj]
      · dsimp only [hHat]; rw [update_coord_apply_of_ne hStar t s v hji]; exact hOarH s j hj

/-- Real-valued specialization of `relaxed_lq_dynamics_tight_of_strictMono`, requiring no
finiteness or `≠ ⊥` side conditions. -/
theorem relaxed_lq_dynamics_tight_of_strictMono_real
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → ℝ}
    {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {bStar : Fin T → Fin n → ℝ}
    {dStar hStar : Fin T → Fin K → ℝ}
    (hsol : IsRelaxedSolution targets (fun t x ↦ (φ t x : EReal)) (fun t x ↦ (ψ t x : EReal))
      h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar)
    (hmono : ∀ t : Fin T, IsStrictCoordHealthMonotone targets (fun x ↦ (ψ t x : EReal))) :
    IsHealthTrajectory h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) dStar hStar :=
  relaxed_lq_dynamics_tight_of_strictMono hsol hmono (fun _ _ ↦ EReal.coe_ne_bot _)
    (fun _ _ ↦ EReal.coe_ne_bot _) (by rw [totalObjective_coe]; exact EReal.coe_ne_top _)

/-- Under weak coordinatewise monotonicity (`IsCoordHealthMonotone`), rolling out the exact
trajectory `rolloutHealth h₀ f d` from any relaxed-feasible `(b, d, h)` produces a feasible point
of the exact problem (Problem (4)) whose health penalty does not exceed `totalHealthPenalty ψ h`. -/
theorem rolloutHealth_feasible_and_le_of_relaxedFeasible
    {targets : Set (Fin K)} {ψ : Fin T → (Fin K → ℝ) → EReal}
    {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {b : Fin T → Fin n → ℝ} {d h : Fin T → Fin K → ℝ}
    (hfeas : IsRelaxedFeasible targets h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H b d h)
    (hmono : ∀ t : Fin T, IsCoordHealthMonotone targets (ψ t)) :
    let hExact := rolloutHealth h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) d
    IsOptimalControlFeasible targets h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H b d hExact ∧
    totalHealthPenalty ψ hExact ≤ totalHealthPenalty ψ h := by
  intro hExact
  rw [isRelaxedFeasible_iff, isRelaxedHealthDynamics_iff, isHealthBounded_iff] at hfeas
  rcases hfeas with ⟨⟨hTargetDyn, hOarDyn⟩, ⟨hTargetH, hOarH⟩, hdA, hD, hB⟩
  have hExactSpec : IsHealthTrajectory h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) d hExact :=
    rolloutHealth_spec h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) d
  have hExactApply := (isHealthTrajectory_iff _ _ _ _).mp hExactSpec
  have hBoundStep : ∀ (k : ℕ) (hk : k < T),
      (∀ i ∈ targets, hExact ⟨k, hk⟩ i ≤ h ⟨k, hk⟩ i) ∧
      (∀ i ∉ targets, h ⟨k, hk⟩ i ≤ hExact ⟨k, hk⟩ i) := by
    intro k
    induction k with
    | zero =>
      intro hk; have h0 := hExactApply ⟨0, hk⟩
      rw [prevHealth_of_val_eq_zero h₀ hExact rfl] at h0
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hd0 := hTargetDyn ⟨0, hk⟩ i hi; rw [prevHealth_of_val_eq_zero h₀ h rfl] at hd0
        exact (congrFun h0 i).le.trans hd0
      · have hd0 := hOarDyn ⟨0, hk⟩ i hi; rw [prevHealth_of_val_eq_zero h₀ h rfl] at hd0
        exact hd0.trans (congrFun h0 i).symm.le
    | succ m ih =>
      intro hk; have hm := hExactApply ⟨m + 1, hk⟩
      rw [prevHealth_of_val_pos h₀ hExact (Nat.succ_pos m)] at hm
      simp only [Nat.add_sub_cancel] at hm
      have ihm := ih (Nat.lt_of_succ_lt hk)
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hdm := hTargetDyn ⟨m + 1, hk⟩ i hi
        rw [prevHealth_of_val_pos h₀ h (Nat.succ_pos m)] at hdm
        simp only [Nat.add_sub_cancel] at hdm
        exact (congrFun hm i).le.trans ((lqHealthStep_mono_prev _ _ _ _ (ihm.1 i hi)).trans hdm)
      · have hdm := hOarDyn ⟨m + 1, hk⟩ i hi
        rw [prevHealth_of_val_pos h₀ h (Nat.succ_pos m)] at hdm
        simp only [Nat.add_sub_cancel] at hdm
        exact (hdm.trans (lqHealthStep_mono_prev _ _ _ _ (ihm.2 i hi))).trans
          (congrFun hm i).symm.le
  refine ⟨?_, ?_⟩
  · rw [isOptimalControlFeasible_iff, isHealthBounded_iff]
    exact ⟨hExactSpec, ⟨fun ⟨k, hk⟩ i hi ↦
        (EReal.coe_le_coe_iff.mpr ((hBoundStep k hk).1 i hi)).trans (hTargetH ⟨k, hk⟩ i hi),
      fun ⟨k, hk⟩ i hi ↦
        (hOarH ⟨k, hk⟩ i hi).trans (EReal.coe_le_coe_iff.mpr ((hBoundStep k hk).2 i hi))⟩,
      hdA, hD, hB⟩
  · rw [totalHealthPenalty_apply, totalHealthPenalty_apply]
    exact sum_le_sum fun t _ ↦
      apply_le_apply_of_isCoordHealthMonotone (hmono t) (hBoundStep t.val t.isLt).1
        (hBoundStep t.val t.isLt).2

/-- **Weak-monotone rollout equivalence**: even when $\psi_t$ is only weakly coordinatewise monotone
(`IsCoordHealthMonotone`), if $(b^\star, d^\star, h^\star)$ solves Problem (5), then replacing
$h^\star$ with the exact trajectory `rolloutHealth h₀ f dStar` gives an optimal solution to BOTH
Problem (4) and Problem (5). -/
theorem rolloutHealth_optimal_of_isRelaxedSolution_of_mono
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {bStar : Fin T → Fin n → ℝ}
    {dStar hStar : Fin T → Fin K → ℝ}
    (hsol : IsRelaxedSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar)
    (hmono : ∀ t : Fin T, IsCoordHealthMonotone targets (ψ t)) :
    let hExact := rolloutHealth h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) dStar
    IsOptimalControlSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hExact ∧
    IsRelaxedSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hExact := by
  intro hExact
  rw [isRelaxedSolution_iff] at hsol
  obtain ⟨hExactFeas, hHealthLe⟩ := rolloutHealth_feasible_and_le_of_relaxedFeasible hsol.1 hmono
  have hObjLe : totalObjective φ ψ dStar hExact ≤ totalObjective φ ψ dStar hStar := by
    rw [totalObjective_apply, totalObjective_apply]; exact add_le_add le_rfl hHealthLe
  have hRelaxOpt : IsRelaxedSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hExact := by
    rw [isRelaxedSolution_iff]
    exact ⟨hExactFeas.toIsRelaxedFeasible, fun b d h hfeas ↦ hObjLe.trans (hsol.2 b d h hfeas)⟩
  rw [isOptimalControlSolution_iff]
  exact ⟨⟨hExactFeas, fun b d h hfeas ↦
    hObjLe.trans (hsol.2 b d h hfeas.toIsRelaxedFeasible)⟩, hRelaxOpt⟩

/-- **Lossless relaxation equivalence**: under LQ health dynamics and strictly coordinatewise
monotone health penalties $\psi_t$, a finite-objective triple $(b^\star, d^\star, h^\star)$ is an
optimal solution of Problem (5) if and only if it is an optimal solution of Problem (4). -/
theorem isRelaxedSolution_iff_isOptimalControlSolution
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {bStar : Fin T → Fin n → ℝ}
    {dStar hStar : Fin T → Fin K → ℝ}
    (hmono : ∀ t : Fin T, IsStrictCoordHealthMonotone targets (ψ t))
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (hFin : totalObjective φ ψ dStar hStar ≠ ⊤) :
    IsRelaxedSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar ↔
    IsOptimalControlSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar := by
  constructor
  · intro hsol
    have htraj := relaxed_lq_dynamics_tight_of_strictMono hsol hmono hφ_bot hψ_bot hFin
    rw [isRelaxedSolution_iff, isRelaxedFeasible_iff] at hsol
    rcases hsol with ⟨⟨_, hH, hdA, hD, hB⟩, hOpt⟩
    rw [isOptimalControlSolution_iff, isOptimalControlFeasible_iff]
    exact ⟨⟨htraj, hH, hdA, hD, hB⟩, fun b d h hfeas ↦ hOpt b d h hfeas.toIsRelaxedFeasible⟩
  · rintro ⟨hfeasStar, hOptStar⟩
    refine ⟨hfeasStar.toIsRelaxedFeasible, fun b d h hfeas ↦ ?_⟩
    obtain ⟨hExactFeas, hExactLe⟩ :=
      rolloutHealth_feasible_and_le_of_relaxedFeasible hfeas
        (fun t ↦ (hmono t).toIsCoordHealthMonotone)
    have hStarLe := hOptStar b d
      (rolloutHealth h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) d) hExactFeas
    exact hStarLe.trans (by
      rw [totalObjective_apply, totalObjective_apply]
      exact add_le_add le_rfl hExactLe)

/-- Real-valued specialization of `isRelaxedSolution_iff_isOptimalControlSolution`. -/
theorem isRelaxedSolution_iff_isOptimalControlSolution_real
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → ℝ}
    {h₀ : Fin K → ℝ} {α β γ : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {bStar : Fin T → Fin n → ℝ}
    {dStar hStar : Fin T → Fin K → ℝ}
    (hmono : ∀ t : Fin T, IsStrictCoordHealthMonotone targets (fun x ↦ (ψ t x : EReal))) :
    IsRelaxedSolution targets (fun t x ↦ (φ t x : EReal)) (fun t x ↦ (ψ t x : EReal)) h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar ↔
    IsOptimalControlSolution targets (fun t x ↦ (φ t x : EReal)) (fun t x ↦ (ψ t x : EReal)) h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar :=
  isRelaxedSolution_iff_isOptimalControlSolution hmono (fun _ _ ↦ EReal.coe_ne_bot _)
    (fun _ _ ↦ EReal.coe_ne_bot _) (by rw [totalObjective_coe]; exact EReal.coe_ne_top _)

/-- **Counterexample under non-strict hinge health penalty monotonicity**: with $T = 1$, $K = 1$,
$n = 1$, $\mathcal{T} = \{0\}$, $h_0 = 1$, $\alpha_1 = 1$, $\beta_1 = 1$, $\gamma_1 = 0$,
$A_1 = 1$, $\phi_1(d_1) = -2 d_{1,0} + d_{1,0}^2$, and hinge penalty
$\psi_1(h_1) = (h_{1,0})_+$, the triple $(b^\star, d^\star, h^\star) = (1, 1, 0)$ solves
Problem (5) globally yet $h_1^\star = 0 \neq -1 = f_1(h_0, d_1^\star)$. -/
theorem exists_hinge_relaxedSolution_not_tight :
    let targets : Set (Fin 1) := Set.univ
    let h₀ : Fin 1 → ℝ := fun _ ↦ 1
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let β : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let γ : Fin 1 → Fin 1 → ℝ := 0
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of (fun _ _ ↦ 1)
    let B : Fin 1 → Fin 1 → EReal := fun _ _ ↦ (2 : ℝ)
    let D : Fin 1 → Fin 1 → EReal := fun _ _ ↦ (2 : ℝ)
    let H : Fin 1 → Fin 1 → EReal := 0
    let φ : Fin 1 → (Fin 1 → ℝ) → EReal :=
      fun _ d ↦ (quadDosePenalty (fun _ ↦ -2) (fun _ ↦ 1) d : EReal)
    let ψ : Fin 1 → (Fin 1 → ℝ) → EReal :=
      fun _ h ↦ (hingeHealthPenalty (fun _ ↦ 1) 0 0 h : EReal)
    let bStar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let dStar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let hStar : Fin 1 → Fin 1 → ℝ := 0
    (∀ t, IsCoordHealthMonotone targets (ψ t)) ∧
    IsRelaxedSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar ∧
    ¬ IsHealthTrajectory h₀ (fun t ↦ lqHealthStep (α t) (β t) (γ t)) dStar hStar := by
  intro targets h₀ α β γ A B D H φ ψ bStar dStar hStar
  refine ⟨fun _ ↦ isCoordHealthMonotone_hingeHealthPenalty 0 (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ _ ↦ rfl) (fun _ h ↦ (h (Set.mem_univ _)).elim), ?_, ?_⟩
  · rw [isRelaxedSolution_iff, isRelaxedFeasible_iff, isRelaxedHealthDynamics_iff,
      isHealthBounded_iff, isDoseBounded_iff, isBeamBounded_iff]
    refine ⟨⟨⟨?_, fun _ i hi ↦ (hi (Set.mem_univ i)).elim⟩,
      ⟨?_, fun _ i hi ↦ (hi (Set.mem_univ i)).elim⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro t i _; fin_cases t; fin_cases i
      simp [lqHealthStep_apply, prevHealth_of_val_eq_zero, h₀, α, β, γ, dStar, hStar]
    · intro t i _; fin_cases t; fin_cases i; simp [hStar, H]
    · intro t; ext i; fin_cases t; fin_cases i; simp [dStar, A, bStar]
    · intro t i; fin_cases t; fin_cases i
      dsimp only [dStar, D]; exact ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    · intro t j; fin_cases t; fin_cases j
      dsimp only [bStar, B]; exact ⟨by norm_num, EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    · intro b d h _
      change totalObjective (fun t x ↦ (quadDosePenalty (fun _ ↦ -2) (fun _ ↦ 1) x : EReal))
        (fun t x ↦ (hingeHealthPenalty (fun _ ↦ 1) 0 0 x : EReal)) dStar hStar ≤
        totalObjective (fun t x ↦ (quadDosePenalty (fun _ ↦ -2) (fun _ ↦ 1) x : EReal))
          (fun t x ↦ (hingeHealthPenalty (fun _ ↦ 1) 0 0 x : EReal)) d h
      rw [totalObjective_coe, totalObjective_coe, EReal.coe_le_coe_iff]
      have hDose : quadDosePenalty (fun _ ↦ -2) (fun _ ↦ 1) (dStar 0) ≤
          quadDosePenalty (fun _ ↦ -2) (fun _ ↦ 1) (d 0) := by
        simp only [quadDosePenalty_apply, Fin.sum_univ_one, dStar]
        have hsq : 0 ≤ (d 0 0 - 1) ^ 2 := sq_nonneg (d 0 0 - 1)
        linarith
      have hHealthStar : hingeHealthPenalty (fun _ ↦ 1) 0 0 (hStar 0) = 0 := by
        simp [hingeHealthPenalty_apply, hStar]
      have hHealthNonneg : 0 ≤ hingeHealthPenalty (fun _ ↦ 1) 0 0 (h 0) :=
        hingeHealthPenalty_nonneg (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 0 (h 0)
      simp only [Fin.sum_univ_one]
      linarith
  · intro htraj
    have h0 := congrFun ((isHealthTrajectory_iff _ _ _ _).mp htraj 0) 0
    simp [lqHealthStep_apply, prevHealth_of_val_eq_zero, h₀, α, β, γ, dStar, hStar] at h0

/-- **Non-vacuity witness with strictly positive treatment**: for $T = 2$ sessions, $K = 2$
structures (target $0 \in \mathcal{T}$ and OAR $1 \notin \mathcal{T}$), $n = 2$ beams with
coupled deposition matrix $A_t = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$, positive LQ
parameters $\alpha_{t,i} = 1 > 0$ and $\beta_{t,i} = 1 > 0$, strictly positive quadratic dose
weights $\xi_t$, and strictly coordinatewise monotone convex health penalty
$\psi_t(h_t) = 10 h_{t,0} - h_{t,1}$, there exists an explicit strictly nonzero optimal plan
$b^\star > 0$ and $d^\star > 0$ solving both Problem (4) and Problem (5) simultaneously. -/
theorem exists_nondegenerate_optimalControlSolution :
    let targets : Set (Fin 2) := {0}
    let h₀ : Fin 2 → ℝ := ![2, 0]
    let α : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let β : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let γ : Fin 2 → Fin 2 → ℝ := 0
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![1, 1], ![0, 1]]
    let B : Fin 2 → Fin 2 → EReal := fun _ j ↦ if j = 0 then ((1 / 4 : ℝ) : EReal) else (1 : ℝ)
    let D : Fin 2 → Fin 2 → EReal := fun _ _ ↦ (2 : ℝ)
    let H : Fin 2 → Fin 2 → EReal := fun _ i ↦ if i = 0 then (2 : ℝ) else ((-2 : ℝ) : EReal)
    let ξ : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![36, 2] else ![18, 1]
    let φ : Fin 2 → (Fin 2 → ℝ) → EReal := fun t d ↦ (quadDosePenalty 0 (ξ t) d : EReal)
    let ψ : Fin 2 → (Fin 2 → ℝ) → EReal := fun _ h ↦ ((10 * h 0 - h 1 : ℝ) : EReal)
    let bStar : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
    let dStar : Fin 2 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 / 2 else 1 / 4
    let hStar : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![5 / 4, -5 / 16] else ![1 / 2, -5 / 8]
    (∀ t j, 0 < bStar t j) ∧ (∀ t i, 0 < dStar t i) ∧
    (∀ t, IsStrictCoordHealthMonotone targets (ψ t)) ∧
    IsOptimalControlSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar ∧
    IsRelaxedSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar := by
  intro targets h₀ α β γ A B D H ξ φ ψ bStar dStar hStar
  have hbPos : ∀ t j, 0 < bStar t j := fun _ _ ↦ by norm_num [bStar]
  have hdPos : ∀ t i, 0 < dStar t i := fun _ i ↦ by fin_cases i <;> norm_num [dStar]
  have hNot0 {i : Fin 2} (hi : i ∉ targets) : i = 1 := by
    fin_cases i
    · exact (hi (Set.mem_singleton 0)).elim
    · rfl
  have hStrict : ∀ t : Fin 2, IsStrictCoordHealthMonotone targets (ψ t) := fun _ ↦ by
    rw [isStrictCoordHealthMonotone_coe_iff]
    refine ⟨fun h i hi x y hxy ↦ ?_, fun h i hi x y hxy ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hi; subst hi; simp [Function.update_self]; linarith
    · rw [hNot0 hi]; simp [Function.update_self]; linarith
  have hOptCtrl : IsOptimalControlSolution targets φ ψ h₀
      (fun t ↦ lqHealthStep (α t) (β t) (γ t)) A B D H bStar dStar hStar := by
    rw [isOptimalControlSolution_iff]; refine ⟨?_, ?_⟩
    · rw [isOptimalControlFeasible_iff]
      have hH_eq : H = fun _ i ↦ ((if i = 0 then (2 : ℝ) else -2 : ℝ) : EReal) := by
        ext _ i; fin_cases i <;> simp [H]
      have hB_eq : B = fun _ j ↦ ((if j = 0 then (1 / 4 : ℝ) else 1 : ℝ) : EReal) := by
        ext _ j; fin_cases j <;> simp [B]
      rw [hH_eq, hB_eq, isHealthBounded_coe_iff, isDoseBounded_coe_iff, isBeamBounded_coe_iff]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [isHealthTrajectory_iff]; intro t; ext i; fin_cases t <;> fin_cases i <;>
          simp [hStar, dStar, prevHealth_def, h₀, α, β, γ] <;> norm_num
      · intro t i hi; rw [Set.mem_singleton_iff] at hi; subst hi
        fin_cases t <;> simp [hStar] <;> norm_num
      · intro t i hi; rw [hNot0 hi]; fin_cases t <;> simp [hStar] <;> norm_num
      · intro t; ext i; fin_cases t <;> fin_cases i <;> simp [dStar, bStar, A] <;> norm_num
      · intro t i; fin_cases t <;> fin_cases i <;> simp [dStar] <;> norm_num
      · intro t j; fin_cases t <;> fin_cases j <;> simp [bStar] <;> norm_num
    · intro b d h hfeas
      rw [isOptimalControlFeasible_iff, isBeamBounded_iff] at hfeas
      rcases hfeas with ⟨htraj, _, hdA, _, hB⟩
      have hh := (isHealthTrajectory_iff _ _ _ _).mp htraj
      have hh00 := congrFun (hh 0) 0; have hh01 := congrFun (hh 0) 1
      have hh10 := congrFun (hh 1) 0; have hh11 := congrFun (hh 1) 1
      rw [prevHealth_zero] at hh00 hh01
      change h 1 0 = lqHealthStep (α 1) (β 1) (γ 1) (prevHealth h₀ h (Fin.succ 0)) (d 1) 0 at hh10
      change h 1 1 = lqHealthStep (α 1) (β 1) (γ 1) (prevHealth h₀ h (Fin.succ 0)) (d 1) 1 at hh11
      rw [prevHealth_succ] at hh10 hh11
      simp only [lqHealthStep_apply, h₀, α, β, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, one_mul, add_zero, Fin.castSucc_zero] at hh00 hh01 hh10 hh11
      have hd00_eq := congrFun (hdA 0) 0; have hd01_eq := congrFun (hdA 0) 1
      have hd10_eq := congrFun (hdA 1) 0; have hd11_eq := congrFun (hdA 1) 1
      simp only [doseMap_apply, A, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, zero_add] at hd00_eq hd01_eq hd10_eq hd11_eq
      have hb00 : b 0 0 ≤ 1 / 4 := by simpa [B] using EReal.coe_le_coe_iff.mp (hB 0 0).2
      have hb10 : b 1 0 ≤ 1 / 4 := by simpa [B] using EReal.coe_le_coe_iff.mp (hB 1 0).2
      have hsq00 := sq_nonneg (d 0 0 - 1 / 2); have hsq01 := sq_nonneg (d 0 1 - 1 / 4)
      have hsq10 := sq_nonneg (d 1 0 - 1 / 2); have hsq11 := sq_nonneg (d 1 1 - 1 / 4)
      change totalObjective (fun t x ↦ (quadDosePenalty 0 (ξ t) x : EReal))
        (fun _ h ↦ ((10 * h 0 - h 1 : ℝ) : EReal)) dStar hStar ≤
        totalObjective (fun t x ↦ (quadDosePenalty 0 (ξ t) x : EReal))
          (fun _ h ↦ ((10 * h 0 - h 1 : ℝ) : EReal)) d h
      rw [totalObjective_coe, totalObjective_coe, EReal.coe_le_coe_iff]
      simp only [Fin.sum_univ_two, quadDosePenalty_apply, Pi.zero_apply, zero_mul, zero_add,
        ξ, ↓reduceIte, Fin.one_eq_zero_iff, dStar, hStar,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num; linarith
  exact ⟨hbPos, hdPos, hStrict, hOptCtrl,
    (isRelaxedSolution_iff_isOptimalControlSolution_real hStrict).mpr hOptCtrl⟩

end LosslessRelaxation

end Papers.arxiv_2105_01286
