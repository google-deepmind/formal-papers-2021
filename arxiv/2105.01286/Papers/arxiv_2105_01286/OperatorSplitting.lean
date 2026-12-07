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

public import PaperLib.Optimization.ADMM.Convergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2105_01286.ProblemFormulation
import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Operator Splitting and ADMM for Radiation Treatment Planning

This module formalizes Sections 6.1 and 6.2 (``, ``,
``) of Fu, Xing, and Boyd (arXiv:2105.01286v2): the consensus reformulation
Problem (12) (``) and the distributed alternating direction method of
multipliers (Algorithm 6.1, ``) bridged to `ADMM.IsAdmmSaddlePoint`,
`ADMM.IsAdmmZMin`, `ADMM.admmDualUpdate`, and $O(1/N)$ ergodic convergence at $\beta_t = 0$.
Primal-dual residuals, stopping criteria, initialization problems, and the clinical prostate IMRT
instance are formalized in `Papers.arxiv_2105_01286.AdmmStoppingAndInit`.

## Main declarations

* `Papers.arxiv_2105_01286.IsConsensusFeasible`,
  `Papers.arxiv_2105_01286.IsConsensusSolution`,
  `Papers.arxiv_2105_01286.isConsensusFeasible_iff_isOptimalControlFeasible`,
  `Papers.arxiv_2105_01286.isConsensusSolution_iff_isOptimalControlSolution`: consensus
  reformulation Problem (12) (``) and equivalence with Problem (4).
* `Papers.arxiv_2105_01286.DoseSpace`, `Papers.arxiv_2105_01286.toDoseSpace`,
  `Papers.arxiv_2105_01286.ofDoseSpace`, `Papers.arxiv_2105_01286.sessionSqNorm`: Euclidean
  dose Hilbert space $\mathbb{R}^{T \times K}$ and ergodic-average bridges.
* `Papers.arxiv_2105_01286.IsSessionBeamFeasible`,
  `Papers.arxiv_2105_01286.IsSessionBeamSubproblemSol`,
  `Papers.arxiv_2105_01286.IsBeamSubproblemSol`,
  `Papers.arxiv_2105_01286.isBeamSubproblemSol_iff_forall_session`,
  `Papers.arxiv_2105_01286.IsHealthSubproblemFeasible`,
  `Papers.arxiv_2105_01286.IsHealthSubproblemSol`,
  `Papers.arxiv_2105_01286.adaRadAdmmDualUpdate`,
  `Papers.arxiv_2105_01286.IsAdaRadAdmmTraj`: distributed ADMM subproblems and trajectory
  predicate for Algorithm 6.1 (``).
* `Papers.arxiv_2105_01286.BeamFeasibleSet`, `Papers.arxiv_2105_01286.beamEffObj`,
  `Papers.arxiv_2105_01286.HealthFeasibleSet`, `Papers.arxiv_2105_01286.healthEffObj`,
  `Papers.arxiv_2105_01286.toIsConsensusSolution_of_isAdmmSaddlePoint`,
  `Papers.arxiv_2105_01286.isBeamSubproblemSol_iff_isAdmmZMin`,
  `Papers.arxiv_2105_01286.isHealthSubproblemSol_iff_isAdmmZMin`,
  `Papers.arxiv_2105_01286.adaRadAdmmDualUpdate_toDoseSpace`, and
  `Papers.arxiv_2105_01286.adaRadAdmm_ergodic_rate_zero_beta`: canonical `ADMM` bridge and
  $O(1/N)$ ergodic convergence under affine LQ dynamics ($\beta_t = 0$).

## Source correspondence

* Section 6.1 (``), Problem (12) (``):
  `IsConsensusFeasible`, `IsConsensusSolution`,
  `isConsensusFeasible_iff_isOptimalControlFeasible`,
  `isConsensusSolution_iff_isOptimalControlSolution`.
* Section 6.2 (``), Algorithm 6.1 (``):
  `IsSessionBeamSubproblemSol`, `IsBeamSubproblemSol`, `isBeamSubproblemSol_iff_forall_session`,
  `IsHealthSubproblemSol`, `adaRadAdmmDualUpdate`, `IsAdaRadAdmmTraj`,
  `toIsConsensusSolution_of_isAdmmSaddlePoint`, `adaRadAdmm_ergodic_rate_zero_beta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_01286

open Finset
open scoped InnerProductSpace

/-! ### Section 6.1: Consensus Reformulation -/

section ConsensusProblem

variable {T K n : ℕ}

/-- Feasibility predicate for the consensus reformulation with auxiliary health-side dose
sequence `dTilde`, splitting the radiation physics constraints on `(b, d)` from the health
dynamics constraints on `(dTilde, h)` linked by `d = dTilde`. -/
def IsConsensusFeasible (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ)
    (d dTilde h : Fin T → Fin K → ℝ) : Prop :=
  IsHealthTrajectory h₀ f dTilde h ∧ IsDoseBounded D dTilde ∧ IsHealthBounded targets H h ∧
    (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧ IsDoseBounded D d ∧ IsBeamBounded B b ∧
    d = dTilde

/-- Definitional unfolding of `IsConsensusFeasible`. -/
theorem isConsensusFeasible_def (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ)
    (d dTilde h : Fin T → Fin K → ℝ) :
    IsConsensusFeasible targets h₀ f A B D H b d dTilde h =
      (IsHealthTrajectory h₀ f dTilde h ∧ IsDoseBounded D dTilde ∧
        IsHealthBounded targets H h ∧ (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧
        IsDoseBounded D d ∧ IsBeamBounded B b ∧ d = dTilde) := by rfl

@[simp, grind =]
theorem isConsensusFeasible_iff (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ)
    (d dTilde h : Fin T → Fin K → ℝ) :
    IsConsensusFeasible targets h₀ f A B D H b d dTilde h ↔
      IsHealthTrajectory h₀ f dTilde h ∧ IsDoseBounded D dTilde ∧
        IsHealthBounded targets H h ∧ (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧
        IsDoseBounded D d ∧ IsBeamBounded B b ∧ d = dTilde := by rfl

/-- Global optimality predicate for the consensus treatment planning problem. -/
def IsConsensusSolution (targets : Set (Fin K))
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar dTildeStar hStar : Fin T → Fin K → ℝ) : Prop :=
  IsConsensusFeasible targets h₀ f A B D H bStar dStar dTildeStar hStar ∧
    ∀ b d dTilde h, IsConsensusFeasible targets h₀ f A B D H b d dTilde h →
      totalObjective φ ψ dStar hStar ≤ totalObjective φ ψ d h

/-- Definitional unfolding of `IsConsensusSolution`. -/
theorem isConsensusSolution_def (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar dTildeStar hStar : Fin T → Fin K → ℝ) :
    IsConsensusSolution targets φ ψ h₀ f A B D H bStar dStar dTildeStar hStar =
      (IsConsensusFeasible targets h₀ f A B D H bStar dStar dTildeStar hStar ∧
        ∀ b d dTilde h, IsConsensusFeasible targets h₀ f A B D H b d dTilde h →
          totalObjective φ ψ dStar hStar ≤ totalObjective φ ψ d h) := by rfl

@[simp, grind =]
theorem isConsensusSolution_iff (targets : Set (Fin K)) (φ ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar dTildeStar hStar : Fin T → Fin K → ℝ) :
    IsConsensusSolution targets φ ψ h₀ f A B D H bStar dStar dTildeStar hStar ↔
      IsConsensusFeasible targets h₀ f A B D H bStar dStar dTildeStar hStar ∧
        ∀ b d dTilde h, IsConsensusFeasible targets h₀ f A B D H b d dTilde h →
          totalObjective φ ψ dStar hStar ≤ totalObjective φ ψ d h := by rfl

/-- Exact equivalence between consensus feasibility of `(b, d, dTilde, h)` and optimal-control
feasibility of `(b, d, h)` together with `d = dTilde`. -/
theorem isConsensusFeasible_iff_isOptimalControlFeasible (targets : Set (Fin K))
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (b : Fin T → Fin n → ℝ)
    (d dTilde h : Fin T → Fin K → ℝ) :
    IsConsensusFeasible targets h₀ f A B D H b d dTilde h ↔
      IsOptimalControlFeasible targets h₀ f A B D H b d h ∧ d = dTilde := by
  rw [isConsensusFeasible_iff, isOptimalControlFeasible_iff]
  constructor
  · rintro ⟨htraj, _, hH, hdA, hD, hB, rfl⟩
    exact ⟨⟨htraj, hH, hdA, hD, hB⟩, rfl⟩
  · rintro ⟨⟨htraj, hH, hdA, hD, hB⟩, rfl⟩
    exact ⟨htraj, hD, hH, hdA, hD, hB, rfl⟩

/-- Exact equivalence between global optimality for the consensus problem and global optimality
for the original optimal control problem together with `dStar = dTildeStar`. -/
theorem isConsensusSolution_iff_isOptimalControlSolution (targets : Set (Fin K))
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (bStar : Fin T → Fin n → ℝ)
    (dStar dTildeStar hStar : Fin T → Fin K → ℝ) :
    IsConsensusSolution targets φ ψ h₀ f A B D H bStar dStar dTildeStar hStar ↔
      IsOptimalControlSolution targets φ ψ h₀ f A B D H bStar dStar hStar ∧
        dStar = dTildeStar := by
  rw [isConsensusSolution_iff, isOptimalControlSolution_iff,
    isConsensusFeasible_iff_isOptimalControlFeasible]
  constructor
  · rintro ⟨⟨hfeasStar, rfl⟩, hOpt⟩
    refine ⟨⟨hfeasStar, fun b d h hfeas ↦ hOpt b d d h ?_⟩, rfl⟩
    exact (isConsensusFeasible_iff_isOptimalControlFeasible _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hfeas, rfl⟩
  · rintro ⟨⟨hfeasStar, hOpt⟩, rfl⟩
    refine ⟨⟨hfeasStar, rfl⟩, fun b d dTilde h hfeas ↦ ?_⟩
    exact hOpt b d h
      ((isConsensusFeasible_iff_isOptimalControlFeasible _ _ _ _ _ _ _ _ _ _ _).mp hfeas).1

end ConsensusProblem

/-! ### Section 6.2: Euclidean Dose Space and Distributed ADMM -/

section DoseSpaceAndSubproblems

variable {T K n : ℕ}

/-- Real finite-dimensional Hilbert space $\mathbb{R}^{T \times K}$ equipped with the Euclidean
$\ell_2$ inner product and norm for stacked session-structure dose plans. -/
abbrev DoseSpace (T K : ℕ) : Type := EuclideanSpace ℝ (Fin T × Fin K)

/-- Embedding of a session-indexed dose sequence `d : Fin T → Fin K → ℝ` into `DoseSpace T K`. -/
def toDoseSpace (d : Fin T → Fin K → ℝ) : DoseSpace T K :=
  WithLp.toLp 2 (fun p : Fin T × Fin K ↦ d p.1 p.2)

/-- Coordinate extraction of a session-indexed dose sequence from `x : DoseSpace T K`. -/
def ofDoseSpace (x : DoseSpace T K) (t : Fin T) (i : Fin K) : ℝ :=
  x.ofLp (t, i)

/-- Definitional unfolding of `toDoseSpace`. -/
theorem toDoseSpace_def (d : Fin T → Fin K → ℝ) :
    toDoseSpace d = WithLp.toLp 2 (fun p : Fin T × Fin K ↦ d p.1 p.2) := by rfl

/-- Definitional unfolding of `ofDoseSpace`. -/
theorem ofDoseSpace_def (x : DoseSpace T K) (t : Fin T) (i : Fin K) :
    ofDoseSpace x t i = x.ofLp (t, i) := by rfl

@[simp, grind =]
theorem ofDoseSpace_toDoseSpace (d : Fin T → Fin K → ℝ) (t : Fin T) (i : Fin K) :
    ofDoseSpace (toDoseSpace d) t i = d t i := by rfl

@[simp, grind =]
theorem toDoseSpace_ofDoseSpace (x : DoseSpace T K) :
    toDoseSpace (ofDoseSpace x) = x := by
  ext ⟨t, i⟩; rfl

/-- Coordinatewise extensionality on `DoseSpace T K`. -/
theorem doseSpace_ext {x y : DoseSpace T K}
    (h : ∀ t i, ofDoseSpace x t i = ofDoseSpace y t i) : x = y := by
  rw [← toDoseSpace_ofDoseSpace x, ← toDoseSpace_ofDoseSpace y]
  congr 1; ext t i; exact h t i

@[simp] theorem toDoseSpace_zero : toDoseSpace (0 : Fin T → Fin K → ℝ) = 0 := by rfl
@[simp] theorem toDoseSpace_add (d₁ d₂ : Fin T → Fin K → ℝ) :
    toDoseSpace (d₁ + d₂) = toDoseSpace d₁ + toDoseSpace d₂ := by rfl
@[simp] theorem toDoseSpace_sub (d₁ d₂ : Fin T → Fin K → ℝ) :
    toDoseSpace (d₁ - d₂) = toDoseSpace d₁ - toDoseSpace d₂ := by rfl
@[simp] theorem toDoseSpace_neg (d : Fin T → Fin K → ℝ) :
    toDoseSpace (-d) = -toDoseSpace d := by rfl
@[simp] theorem toDoseSpace_smul (c : ℝ) (d : Fin T → Fin K → ℝ) :
    toDoseSpace (c • d) = c • toDoseSpace d := by rfl
@[simp] theorem ofDoseSpace_zero : ofDoseSpace (0 : DoseSpace T K) = 0 := by rfl
@[simp] theorem ofDoseSpace_add (x y : DoseSpace T K) :
    ofDoseSpace (x + y) = ofDoseSpace x + ofDoseSpace y := by rfl
@[simp] theorem ofDoseSpace_sub (x y : DoseSpace T K) :
    ofDoseSpace (x - y) = ofDoseSpace x - ofDoseSpace y := by rfl
@[simp] theorem ofDoseSpace_neg (x : DoseSpace T K) : ofDoseSpace (-x) = -ofDoseSpace x := by rfl
@[simp] theorem ofDoseSpace_smul (c : ℝ) (x : DoseSpace T K) :
    ofDoseSpace (c • x) = c • ofDoseSpace x := by rfl

/-- Compatibility of `toDoseSpace` with `ADMM.ergodicAvg`. -/
theorem toDoseSpace_ergodicAvg (d : ℕ → Fin T → Fin K → ℝ) (N : ℕ) :
    toDoseSpace (ADMM.ergodicAvg d N) = ADMM.ergodicAvg (fun k ↦ toDoseSpace (d k)) N := by
  let L : (Fin T → Fin K → ℝ) →ₗ[ℝ] DoseSpace T K :=
    { toFun := toDoseSpace, map_add' := toDoseSpace_add, map_smul' := toDoseSpace_smul }
  exact ADMM.map_ergodicAvg L d N

/-- Compatibility of `ofDoseSpace` with `ADMM.ergodicAvg`. -/
theorem ofDoseSpace_ergodicAvg (x : ℕ → DoseSpace T K) (N : ℕ) :
    ofDoseSpace (ADMM.ergodicAvg x N) = ADMM.ergodicAvg (fun k ↦ ofDoseSpace (x k)) N := by
  let L : DoseSpace T K →ₗ[ℝ] (Fin T → Fin K → ℝ) :=
    { toFun := ofDoseSpace, map_add' := ofDoseSpace_add, map_smul' := ofDoseSpace_smul }
  exact ADMM.map_ergodicAvg L x N

/-- Single-session squared Euclidean norm $\|v\|_2^2 = \sum_{i=1}^K v_i^2$. -/
def sessionSqNorm (v : Fin K → ℝ) : ℝ := ∑ i : Fin K, (v i) ^ 2

/-- Definitional unfolding of `sessionSqNorm`. -/
theorem sessionSqNorm_def (v : Fin K → ℝ) : sessionSqNorm v = ∑ i : Fin K, (v i) ^ 2 := by rfl

@[simp, grind =]
theorem sessionSqNorm_apply (v : Fin K → ℝ) : sessionSqNorm v = ∑ i : Fin K, (v i) ^ 2 := by rfl

/-- Nonnegativity of `sessionSqNorm`. -/
theorem sessionSqNorm_nonneg (v : Fin K → ℝ) : 0 ≤ sessionSqNorm v :=
  sum_nonneg fun i _ ↦ sq_nonneg (v i)

/-- Explicit coordinate sum formula for the inner product on `DoseSpace T K`. -/
theorem inner_toDoseSpace (d₁ d₂ : Fin T → Fin K → ℝ) :
    ⟪toDoseSpace d₁, toDoseSpace d₂⟫_ℝ = ∑ t : Fin T, ∑ i : Fin K, d₁ t i * d₂ t i := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp [toDoseSpace_def, mul_comm]

/-- Squared $\ell_2$-norm identity on `DoseSpace T K`:
$\|\mathrm{toDoseSpace}(d)\|_2^2 = \sum_{t=1}^T \sum_{i=1}^K d_{t,i}^2$. -/
theorem norm_toDoseSpace_sq (d : Fin T → Fin K → ℝ) :
    ‖toDoseSpace d‖ ^ 2 = ∑ t : Fin T, ∑ i : Fin K, (d t i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toDoseSpace]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ (sq (d t i)).symm

/-- Decomposition of the squared $\ell_2$-norm across sessions via `sessionSqNorm`. -/
theorem norm_toDoseSpace_sq_eq_sum_sessionSqNorm (d : Fin T → Fin K → ℝ) :
    ‖toDoseSpace d‖ ^ 2 = ∑ t : Fin T, sessionSqNorm (d t) := by
  rw [norm_toDoseSpace_sq]
  exact sum_congr rfl fun t _ ↦ (sessionSqNorm_apply (d t)).symm

/-- Single-session radiation physics feasibility: $d_t = A_t b_t$, $0 \le d_t \le D_t$, and
$0 \le b_t \le B_t$. -/
def IsSessionBeamFeasible (A_t : Matrix (Fin K) (Fin n) ℝ)
    (B_t : Fin n → EReal) (D_t : Fin K → EReal)
    (b_t : Fin n → ℝ) (d_t : Fin K → ℝ) : Prop :=
  d_t = doseMap A_t b_t ∧
    (∀ i : Fin K, 0 ≤ d_t i ∧ (d_t i : EReal) ≤ D_t i) ∧
    (∀ j : Fin n, 0 ≤ b_t j ∧ (b_t j : EReal) ≤ B_t j)

/-- Definitional unfolding of `IsSessionBeamFeasible`. -/
theorem isSessionBeamFeasible_def (A_t : Matrix (Fin K) (Fin n) ℝ)
    (B_t : Fin n → EReal) (D_t : Fin K → EReal) (b_t : Fin n → ℝ) (d_t : Fin K → ℝ) :
    IsSessionBeamFeasible A_t B_t D_t b_t d_t =
      (d_t = doseMap A_t b_t ∧
        (∀ i : Fin K, 0 ≤ d_t i ∧ (d_t i : EReal) ≤ D_t i) ∧
        (∀ j : Fin n, 0 ≤ b_t j ∧ (b_t j : EReal) ≤ B_t j)) := by rfl

@[simp, grind =]
theorem isSessionBeamFeasible_iff (A_t : Matrix (Fin K) (Fin n) ℝ)
    (B_t : Fin n → EReal) (D_t : Fin K → EReal) (b_t : Fin n → ℝ) (d_t : Fin K → ℝ) :
    IsSessionBeamFeasible A_t B_t D_t b_t d_t ↔
      d_t = doseMap A_t b_t ∧
        (∀ i : Fin K, 0 ≤ d_t i ∧ (d_t i : EReal) ≤ D_t i) ∧
        (∀ j : Fin n, 0 ≤ b_t j ∧ (b_t j : EReal) ≤ B_t j) := by rfl

/-- Equivalence between sessionwise beam feasibility and joint dose-map, dose-box, and beam-box
constraints across all sessions. -/
theorem forall_isSessionBeamFeasible_iff (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal)
    (b : Fin T → Fin n → ℝ) (d : Fin T → Fin K → ℝ) :
    (∀ t : Fin T, IsSessionBeamFeasible (A t) (B t) (D t) (b t) (d t)) ↔
      (∀ t : Fin T, d t = doseMap (A t) (b t)) ∧ IsDoseBounded D d ∧ IsBeamBounded B b := by
  simp only [isSessionBeamFeasible_iff, isDoseBounded_iff, isBeamBounded_iff]
  exact ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2.1, fun t ↦ (h t).2.2⟩,
    fun ⟨hA, hD, hB⟩ t ↦ ⟨hA t, hD t, hB t⟩⟩

/-- Augmented session objective $\phi_t(d_t) + \frac{\rho}{2} \|d_t - \tilde d_t - u_t\|_2^2$
for the single-session beam update. -/
def sessionBeamAugObj (φ_t : (Fin K → ℝ) → EReal) (ρ : ℝ)
    (dTilde_t u_t d_t : Fin K → ℝ) : EReal :=
  φ_t d_t + (((ρ / 2) * sessionSqNorm (d_t - dTilde_t - u_t) : ℝ) : EReal)

/-- Definitional unfolding of `sessionBeamAugObj`. -/
theorem sessionBeamAugObj_def (φ_t : (Fin K → ℝ) → EReal) (ρ : ℝ)
    (dTilde_t u_t d_t : Fin K → ℝ) :
    sessionBeamAugObj φ_t ρ dTilde_t u_t d_t =
      φ_t d_t + (((ρ / 2) * sessionSqNorm (d_t - dTilde_t - u_t) : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem sessionBeamAugObj_apply (φ_t : (Fin K → ℝ) → EReal) (ρ : ℝ)
    (dTilde_t u_t d_t : Fin K → ℝ) :
    sessionBeamAugObj φ_t ρ dTilde_t u_t d_t =
      φ_t d_t + (((ρ / 2) * sessionSqNorm (d_t - dTilde_t - u_t) : ℝ) : EReal) := by rfl

/-- Optimality predicate for the single-session beam subproblem at session `t`. -/
def IsSessionBeamSubproblemSol (φ_t : (Fin K → ℝ) → EReal)
    (A_t : Matrix (Fin K) (Fin n) ℝ) (B_t : Fin n → EReal) (D_t : Fin K → EReal)
    (ρ : ℝ) (dTilde_t u_t : Fin K → ℝ)
    (bNext_t : Fin n → ℝ) (dNext_t : Fin K → ℝ) : Prop :=
  IsSessionBeamFeasible A_t B_t D_t bNext_t dNext_t ∧
    ∀ (b_t : Fin n → ℝ) (d_t : Fin K → ℝ), IsSessionBeamFeasible A_t B_t D_t b_t d_t →
      sessionBeamAugObj φ_t ρ dTilde_t u_t dNext_t ≤
        sessionBeamAugObj φ_t ρ dTilde_t u_t d_t

/-- Definitional unfolding of `IsSessionBeamSubproblemSol`. -/
theorem isSessionBeamSubproblemSol_def (φ_t : (Fin K → ℝ) → EReal)
    (A_t : Matrix (Fin K) (Fin n) ℝ) (B_t : Fin n → EReal) (D_t : Fin K → EReal)
    (ρ : ℝ) (dTilde_t u_t : Fin K → ℝ) (bNext_t : Fin n → ℝ) (dNext_t : Fin K → ℝ) :
    IsSessionBeamSubproblemSol φ_t A_t B_t D_t ρ dTilde_t u_t bNext_t dNext_t =
      (IsSessionBeamFeasible A_t B_t D_t bNext_t dNext_t ∧
        ∀ (b_t : Fin n → ℝ) (d_t : Fin K → ℝ), IsSessionBeamFeasible A_t B_t D_t b_t d_t →
          sessionBeamAugObj φ_t ρ dTilde_t u_t dNext_t ≤
            sessionBeamAugObj φ_t ρ dTilde_t u_t d_t) := by rfl

@[simp, grind =]
theorem isSessionBeamSubproblemSol_iff (φ_t : (Fin K → ℝ) → EReal)
    (A_t : Matrix (Fin K) (Fin n) ℝ) (B_t : Fin n → EReal) (D_t : Fin K → EReal)
    (ρ : ℝ) (dTilde_t u_t : Fin K → ℝ) (bNext_t : Fin n → ℝ) (dNext_t : Fin K → ℝ) :
    IsSessionBeamSubproblemSol φ_t A_t B_t D_t ρ dTilde_t u_t bNext_t dNext_t ↔
      IsSessionBeamFeasible A_t B_t D_t bNext_t dNext_t ∧
        ∀ (b_t : Fin n → ℝ) (d_t : Fin K → ℝ), IsSessionBeamFeasible A_t B_t D_t b_t d_t →
          sessionBeamAugObj φ_t ρ dTilde_t u_t dNext_t ≤
            sessionBeamAugObj φ_t ρ dTilde_t u_t d_t := by rfl

/-- Joint across-sessions augmented objective
$\phi(d) + \frac{\rho}{2} \|d - \tilde d - u\|_2^2$ for the beam update. -/
def beamSubproblemAugObj (φ : Fin T → (Fin K → ℝ) → EReal) (ρ : ℝ)
    (dTilde u d : Fin T → Fin K → ℝ) : EReal :=
  totalDosePenalty φ d + (((ρ / 2) * ‖toDoseSpace (d - dTilde - u)‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `beamSubproblemAugObj`. -/
theorem beamSubproblemAugObj_def (φ : Fin T → (Fin K → ℝ) → EReal) (ρ : ℝ)
    (dTilde u d : Fin T → Fin K → ℝ) :
    beamSubproblemAugObj φ ρ dTilde u d =
      totalDosePenalty φ d + (((ρ / 2) * ‖toDoseSpace (d - dTilde - u)‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem beamSubproblemAugObj_apply (φ : Fin T → (Fin K → ℝ) → EReal) (ρ : ℝ)
    (dTilde u d : Fin T → Fin K → ℝ) :
    beamSubproblemAugObj φ ρ dTilde u d =
      totalDosePenalty φ d + (((ρ / 2) * ‖toDoseSpace (d - dTilde - u)‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Joint across-sessions beam subproblem optimality predicate. -/
def IsBeamSubproblemSol (φ : Fin T → (Fin K → ℝ) → EReal)
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) (ρ : ℝ) (dTilde u : Fin T → Fin K → ℝ)
    (bNext : Fin T → Fin n → ℝ) (dNext : Fin T → Fin K → ℝ) : Prop :=
  (∀ t : Fin T, IsSessionBeamFeasible (A t) (B t) (D t) (bNext t) (dNext t)) ∧
    ∀ (b : Fin T → Fin n → ℝ) (d : Fin T → Fin K → ℝ),
      (∀ t : Fin T, IsSessionBeamFeasible (A t) (B t) (D t) (b t) (d t)) →
        beamSubproblemAugObj φ ρ dTilde u dNext ≤ beamSubproblemAugObj φ ρ dTilde u d

/-- Definitional unfolding of `IsBeamSubproblemSol`. -/
theorem isBeamSubproblemSol_def (φ : Fin T → (Fin K → ℝ) → EReal)
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) (ρ : ℝ) (dTilde u : Fin T → Fin K → ℝ)
    (bNext : Fin T → Fin n → ℝ) (dNext : Fin T → Fin K → ℝ) :
    IsBeamSubproblemSol φ A B D ρ dTilde u bNext dNext =
      ((∀ t : Fin T, IsSessionBeamFeasible (A t) (B t) (D t) (bNext t) (dNext t)) ∧
        ∀ (b : Fin T → Fin n → ℝ) (d : Fin T → Fin K → ℝ),
          (∀ t : Fin T, IsSessionBeamFeasible (A t) (B t) (D t) (b t) (d t)) →
            beamSubproblemAugObj φ ρ dTilde u dNext ≤ beamSubproblemAugObj φ ρ dTilde u d) := by rfl

@[simp, grind =]
theorem isBeamSubproblemSol_iff (φ : Fin T → (Fin K → ℝ) → EReal)
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) (ρ : ℝ) (dTilde u : Fin T → Fin K → ℝ)
    (bNext : Fin T → Fin n → ℝ) (dNext : Fin T → Fin K → ℝ) :
    IsBeamSubproblemSol φ A B D ρ dTilde u bNext dNext ↔
      (∀ t : Fin T, IsSessionBeamFeasible (A t) (B t) (D t) (bNext t) (dNext t)) ∧
        ∀ (b : Fin T → Fin n → ℝ) (d : Fin T → Fin K → ℝ),
          (∀ t : Fin T, IsSessionBeamFeasible (A t) (B t) (D t) (b t) (d t)) →
            beamSubproblemAugObj φ ρ dTilde u dNext ≤ beamSubproblemAugObj φ ρ dTilde u d := by rfl

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf i (mem_insert_self i s), ih fun j hj ↦ hf j (mem_insert_of_mem hj)⟩

private lemma finset_sum_ereal_eq_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) {i : ι} (his : i ∈ s) (htop : f i = ⊤) :
    ∑ j ∈ s, f j = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd his (notMem_empty i)
  | insert k s hk ih =>
    rw [sum_insert hk]
    rcases mem_insert.mp his with rfl | his'
    · rw [htop, EReal.top_add_of_ne_bot
        (finset_sum_ereal_ne_bot s fun j hj ↦ hbot j (mem_insert_of_mem hj))]
    · rw [ih (fun j hj ↦ hbot j (mem_insert_of_mem hj)) his',
        EReal.add_top_of_ne_bot (hbot k (mem_insert_self k s))]

/-- Separability of the joint beam augmented objective into the sum of single-session augmented
objectives whenever no session penalty takes $-\infty$. -/
theorem beamSubproblemAugObj_eq_sum_session {φ : Fin T → (Fin K → ℝ) → EReal}
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) (ρ : ℝ) (dTilde u d : Fin T → Fin K → ℝ) :
    beamSubproblemAugObj φ ρ dTilde u d =
      ∑ t : Fin T, sessionBeamAugObj (φ t) ρ (dTilde t) (u t) (d t) := by
  rw [beamSubproblemAugObj_apply, norm_toDoseSpace_sq_eq_sum_sessionSqNorm, mul_sum]
  by_cases htop : totalDosePenalty φ d = ⊤
  · rw [htop, EReal.top_add_coe]
    have hnotAll : ¬ ∀ t : Fin T, φ t (d t) ≠ ⊤ := fun hall ↦
      (totalDosePenalty_ne_top hφ_bot).mpr hall htop
    push Not at hnotAll
    obtain ⟨t₀, ht₀⟩ := hnotAll
    symm
    refine finset_sum_ereal_eq_top univ (fun t _ ↦ ?_) (mem_univ t₀) ?_
    · rw [sessionBeamAugObj_apply]
      exact EReal.add_ne_bot_iff.mpr ⟨hφ_bot t (d t), EReal.coe_ne_bot _⟩
    · rw [sessionBeamAugObj_apply, ht₀, EReal.top_add_coe]
  · have hall : ∀ t : Fin T, φ t (d t) ≠ ⊤ := (totalDosePenalty_ne_top hφ_bot).mp htop
    have hsum_eq : totalDosePenalty φ d = ((∑ t : Fin T, (φ t (d t)).toReal : ℝ) : EReal) := by
      rw [totalDosePenalty_apply, EReal.coe_finsetSum]
      exact sum_congr rfl fun t _ ↦ (EReal.coe_toReal (hall t) (hφ_bot t (d t))).symm
    rw [hsum_eq, ← EReal.coe_add, ← sum_add_distrib, EReal.coe_finsetSum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [sessionBeamAugObj_apply, EReal.coe_add, EReal.coe_toReal (hall t) (hφ_bot t (d t))]
    rfl

/-- Sessionwise solutions of `IsSessionBeamSubproblemSol` assemble into a joint solution of
`IsBeamSubproblemSol`. -/
theorem isBeamSubproblemSol_of_forall_session {φ : Fin T → (Fin K → ℝ) → EReal}
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) {A : Fin T → Matrix (Fin K) (Fin n) ℝ}
    {B : Fin T → Fin n → EReal} {D : Fin T → Fin K → EReal} {ρ : ℝ}
    {dTilde u : Fin T → Fin K → ℝ} {bNext : Fin T → Fin n → ℝ} {dNext : Fin T → Fin K → ℝ}
    (hsess : ∀ t : Fin T,
      IsSessionBeamSubproblemSol (φ t) (A t) (B t) (D t) ρ
        (dTilde t) (u t) (bNext t) (dNext t)) :
    IsBeamSubproblemSol φ A B D ρ dTilde u bNext dNext := by
  rw [isBeamSubproblemSol_iff]
  refine ⟨fun t ↦ ((isSessionBeamSubproblemSol_iff _ _ _ _ _ _ _ _ _).mp (hsess t)).1,
    fun b d hfeas ↦ ?_⟩
  rw [beamSubproblemAugObj_eq_sum_session hφ_bot, beamSubproblemAugObj_eq_sum_session hφ_bot]
  exact sum_le_sum fun t _ ↦
    ((isSessionBeamSubproblemSol_iff _ _ _ _ _ _ _ _ _).mp (hsess t)).2 (b t) (d t) (hfeas t)

/-- **Sessionwise parallelization equivalence for the beam update**: when no session dose penalty
takes $-\infty$ and `totalDosePenalty φ dNext ≠ ⊤`, `(bNext, dNext)` solves the joint beam
subproblem if and only if `(bNext t, dNext t)` solves the single-session beam subproblem
independently for every session `t`. -/
theorem isBeamSubproblemSol_iff_forall_session {φ : Fin T → (Fin K → ℝ) → EReal}
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) {A : Fin T → Matrix (Fin K) (Fin n) ℝ}
    {B : Fin T → Fin n → EReal} {D : Fin T → Fin K → EReal} {ρ : ℝ}
    {dTilde u : Fin T → Fin K → ℝ} {bNext : Fin T → Fin n → ℝ} {dNext : Fin T → Fin K → ℝ}
    (hFin : totalDosePenalty φ dNext ≠ ⊤) :
    IsBeamSubproblemSol φ A B D ρ dTilde u bNext dNext ↔
      ∀ t : Fin T,
        IsSessionBeamSubproblemSol (φ t) (A t) (B t) (D t) ρ
          (dTilde t) (u t) (bNext t) (dNext t) := by
  refine ⟨fun hjoint t ↦ ?_, isBeamSubproblemSol_of_forall_session hφ_bot⟩
  classical
  rw [isBeamSubproblemSol_iff] at hjoint
  rw [isSessionBeamSubproblemSol_iff]
  refine ⟨hjoint.1 t, fun b_t d_t hbt ↦ ?_⟩
  let b' := Function.update bNext t b_t
  let d' := Function.update dNext t d_t
  have hfeas' : ∀ s : Fin T, IsSessionBeamFeasible (A s) (B s) (D s) (b' s) (d' s) := fun s ↦ by
    by_cases hst : s = t
    · subst hst; simpa [b', d'] using hbt
    · simpa [b', d', Function.update_of_ne hst] using hjoint.1 s
  have hle := hjoint.2 b' d' hfeas'
  rw [beamSubproblemAugObj_eq_sum_session hφ_bot,
    beamSubproblemAugObj_eq_sum_session hφ_bot,
    ← add_sum_erase univ _ (mem_univ t), ← add_sum_erase univ _ (mem_univ t)] at hle
  have herase_eq :
      (∑ s ∈ univ.erase t, sessionBeamAugObj (φ s) ρ (dTilde s) (u s) (d' s)) =
        ∑ s ∈ univ.erase t, sessionBeamAugObj (φ s) ρ (dTilde s) (u s) (dNext s) := by
    refine sum_congr rfl fun s hs ↦ ?_
    simp [d', Function.update_of_ne (ne_of_mem_erase hs)]
  have hall : ∀ s : Fin T, φ s (dNext s) ≠ ⊤ := (totalDosePenalty_ne_top hφ_bot).mp hFin
  set rest : ℝ := ∑ s ∈ univ.erase t,
    ((φ s (dNext s)).toReal + (ρ / 2) * sessionSqNorm (dNext s - dTilde s - u s))
  have hrest_eq :
      (∑ s ∈ univ.erase t, sessionBeamAugObj (φ s) ρ (dTilde s) (u s) (dNext s)) =
        (rest : EReal) := by
    dsimp only [rest]
    rw [EReal.coe_finsetSum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sessionBeamAugObj_apply, EReal.coe_add, EReal.coe_toReal (hall s) (hφ_bot s (dNext s))]
  rw [herase_eq, hrest_eq] at hle
  simp only [d', Function.update_self] at hle
  have hsub := add_le_add hle (le_rfl : ((-rest : ℝ) : EReal) ≤ _)
  rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
    add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hsub

/-- Feasibility predicate for the health trajectory ADMM subproblem: exact health dynamics
$h_t = f_t(h_{t-1}, \tilde d_t)$, dose bounds $0 \le \tilde d_t \le D_t$, and health bounds
$H_t$. -/
def IsHealthSubproblemFeasible (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (h dTilde : Fin T → Fin K → ℝ) : Prop :=
  IsHealthTrajectory h₀ f dTilde h ∧ IsDoseBounded D dTilde ∧ IsHealthBounded targets H h

/-- Definitional unfolding of `IsHealthSubproblemFeasible`. -/
theorem isHealthSubproblemFeasible_def (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (h dTilde : Fin T → Fin K → ℝ) :
    IsHealthSubproblemFeasible targets h₀ f D H h dTilde =
      (IsHealthTrajectory h₀ f dTilde h ∧ IsDoseBounded D dTilde ∧
        IsHealthBounded targets H h) := by rfl

@[simp, grind =]
theorem isHealthSubproblemFeasible_iff (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (h dTilde : Fin T → Fin K → ℝ) :
    IsHealthSubproblemFeasible targets h₀ f D H h dTilde ↔
      IsHealthTrajectory h₀ f dTilde h ∧ IsDoseBounded D dTilde ∧
        IsHealthBounded targets H h := by rfl

/-- Augmented objective $\psi(h) + \frac{\rho}{2} \|\tilde d - d + u\|_2^2$ for the health
trajectory ADMM subproblem. -/
def healthSubproblemAugObj (ψ : Fin T → (Fin K → ℝ) → EReal) (ρ : ℝ)
    (dNext u h dTilde : Fin T → Fin K → ℝ) : EReal :=
  totalHealthPenalty ψ h + (((ρ / 2) * ‖toDoseSpace (dTilde - dNext + u)‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `healthSubproblemAugObj`. -/
theorem healthSubproblemAugObj_def (ψ : Fin T → (Fin K → ℝ) → EReal) (ρ : ℝ)
    (dNext u h dTilde : Fin T → Fin K → ℝ) :
    healthSubproblemAugObj ψ ρ dNext u h dTilde =
      totalHealthPenalty ψ h +
        (((ρ / 2) * ‖toDoseSpace (dTilde - dNext + u)‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem healthSubproblemAugObj_apply (ψ : Fin T → (Fin K → ℝ) → EReal) (ρ : ℝ)
    (dNext u h dTilde : Fin T → Fin K → ℝ) :
    healthSubproblemAugObj ψ ρ dNext u h dTilde =
      totalHealthPenalty ψ h +
        (((ρ / 2) * ‖toDoseSpace (dTilde - dNext + u)‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Optimality predicate for the health trajectory ADMM subproblem. -/
def IsHealthSubproblemSol (targets : Set (Fin K)) (ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (ρ : ℝ) (dNext u : Fin T → Fin K → ℝ)
    (hNext dTildeNext : Fin T → Fin K → ℝ) : Prop :=
  IsHealthSubproblemFeasible targets h₀ f D H hNext dTildeNext ∧
    ∀ (h dTilde : Fin T → Fin K → ℝ), IsHealthSubproblemFeasible targets h₀ f D H h dTilde →
      healthSubproblemAugObj ψ ρ dNext u hNext dTildeNext ≤
        healthSubproblemAugObj ψ ρ dNext u h dTilde

/-- Definitional unfolding of `IsHealthSubproblemSol`. -/
theorem isHealthSubproblemSol_def (targets : Set (Fin K)) (ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (ρ : ℝ) (dNext u : Fin T → Fin K → ℝ)
    (hNext dTildeNext : Fin T → Fin K → ℝ) :
    IsHealthSubproblemSol targets ψ h₀ f D H ρ dNext u hNext dTildeNext =
      (IsHealthSubproblemFeasible targets h₀ f D H hNext dTildeNext ∧
        ∀ (h dTilde : Fin T → Fin K → ℝ), IsHealthSubproblemFeasible targets h₀ f D H h dTilde →
          healthSubproblemAugObj ψ ρ dNext u hNext dTildeNext ≤
            healthSubproblemAugObj ψ ρ dNext u h dTilde) := by rfl

@[simp, grind =]
theorem isHealthSubproblemSol_iff (targets : Set (Fin K)) (ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (ρ : ℝ) (dNext u : Fin T → Fin K → ℝ)
    (hNext dTildeNext : Fin T → Fin K → ℝ) :
    IsHealthSubproblemSol targets ψ h₀ f D H ρ dNext u hNext dTildeNext ↔
      IsHealthSubproblemFeasible targets h₀ f D H hNext dTildeNext ∧
        ∀ (h dTilde : Fin T → Fin K → ℝ), IsHealthSubproblemFeasible targets h₀ f D H h dTilde →
          healthSubproblemAugObj ψ ρ dNext u hNext dTildeNext ≤
            healthSubproblemAugObj ψ ρ dNext u h dTilde := by rfl

/-- Scaled dual variable update $u^{k+1} := u^k + \tilde d^{k+1} - d^{k+1}$. -/
def adaRadAdmmDualUpdate (u dNext dTildeNext : Fin T → Fin K → ℝ) : Fin T → Fin K → ℝ :=
  u + dTildeNext - dNext

/-- Definitional unfolding of `adaRadAdmmDualUpdate`. -/
theorem adaRadAdmmDualUpdate_def (u dNext dTildeNext : Fin T → Fin K → ℝ) :
    adaRadAdmmDualUpdate u dNext dTildeNext = u + dTildeNext - dNext := by rfl

@[simp, grind =]
theorem adaRadAdmmDualUpdate_apply (u dNext dTildeNext : Fin T → Fin K → ℝ)
    (t : Fin T) (i : Fin K) :
    adaRadAdmmDualUpdate u dNext dTildeNext t i = u t i + dTildeNext t i - dNext t i := by rfl

/-- Trajectory predicate for the distributed radiation-planning ADMM iteration: at each step `k`,
`(b (k + 1) t, d (k + 1) t)` solves the session-`t` beam subproblem, `(h (k + 1), dTilde (k + 1))`
solves the health trajectory subproblem, and `u (k + 1)` updates the scaled dual variables. -/
def IsAdaRadAdmmTraj (targets : Set (Fin K))
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (ρ : ℝ)
    (b : ℕ → Fin T → Fin n → ℝ) (d dTilde h u : ℕ → Fin T → Fin K → ℝ) : Prop :=
  ∀ k : ℕ,
    (∀ t : Fin T,
      IsSessionBeamSubproblemSol (φ t) (A t) (B t) (D t) ρ
        (dTilde k t) (u k t) (b (k + 1) t) (d (k + 1) t)) ∧
      IsHealthSubproblemSol targets ψ h₀ f D H ρ
        (d (k + 1)) (u k) (h (k + 1)) (dTilde (k + 1)) ∧
      u (k + 1) = adaRadAdmmDualUpdate (u k) (d (k + 1)) (dTilde (k + 1))

/-- Definitional unfolding of `IsAdaRadAdmmTraj`. -/
theorem isAdaRadAdmmTraj_def (targets : Set (Fin K))
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (ρ : ℝ)
    (b : ℕ → Fin T → Fin n → ℝ) (d dTilde h u : ℕ → Fin T → Fin K → ℝ) :
    IsAdaRadAdmmTraj targets φ ψ h₀ f A B D H ρ b d dTilde h u =
      ∀ k : ℕ,
        (∀ t : Fin T,
          IsSessionBeamSubproblemSol (φ t) (A t) (B t) (D t) ρ
            (dTilde k t) (u k t) (b (k + 1) t) (d (k + 1) t)) ∧
          IsHealthSubproblemSol targets ψ h₀ f D H ρ
            (d (k + 1)) (u k) (h (k + 1)) (dTilde (k + 1)) ∧
          u (k + 1) = adaRadAdmmDualUpdate (u k) (d (k + 1)) (dTilde (k + 1)) := by rfl

@[simp, grind =]
theorem isAdaRadAdmmTraj_iff (targets : Set (Fin K))
    (φ ψ : Fin T → (Fin K → ℝ) → EReal) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D H : Fin T → Fin K → EReal) (ρ : ℝ)
    (b : ℕ → Fin T → Fin n → ℝ) (d dTilde h u : ℕ → Fin T → Fin K → ℝ) :
    IsAdaRadAdmmTraj targets φ ψ h₀ f A B D H ρ b d dTilde h u ↔
      ∀ k : ℕ,
        (∀ t : Fin T,
          IsSessionBeamSubproblemSol (φ t) (A t) (B t) (D t) ρ
            (dTilde k t) (u k t) (b (k + 1) t) (d (k + 1) t)) ∧
          IsHealthSubproblemSol targets ψ h₀ f D H ρ
            (d (k + 1)) (u k) (h (k + 1)) (dTilde (k + 1)) ∧
          u (k + 1) = adaRadAdmmDualUpdate (u k) (d (k + 1)) (dTilde (k + 1)) := by rfl

end DoseSpaceAndSubproblems

/-! ### Canonical Bridge to `ADMM` and $O(1/N)$ Ergodic Convergence -/

section AdmmBridgeAndConvergence

variable {T K n : ℕ}

/-- Set of dose vectors in `DoseSpace T K` realizable by bounded beam intensities under the
sessionwise dose maps and box constraints. -/
def BeamFeasibleSet (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal) : Set (DoseSpace T K) :=
  {x | ∃ b : Fin T → Fin n → ℝ,
    (∀ t : Fin T, ofDoseSpace x t = doseMap (A t) (b t)) ∧
      IsDoseBounded D (ofDoseSpace x) ∧ IsBeamBounded B b}

/-- Definitional unfolding of `BeamFeasibleSet`. -/
theorem beamFeasibleSet_def (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal) :
    BeamFeasibleSet A B D =
      {x | ∃ b : Fin T → Fin n → ℝ,
        (∀ t : Fin T, ofDoseSpace x t = doseMap (A t) (b t)) ∧
          IsDoseBounded D (ofDoseSpace x) ∧ IsBeamBounded B b} := by rfl

@[simp, grind =]
theorem mem_beamFeasibleSet_iff {A : Fin T → Matrix (Fin K) (Fin n) ℝ}
    {B : Fin T → Fin n → EReal} {D : Fin T → Fin K → EReal} {x : DoseSpace T K} :
    x ∈ BeamFeasibleSet A B D ↔
      ∃ b : Fin T → Fin n → ℝ,
        (∀ t : Fin T, ofDoseSpace x t = doseMap (A t) (b t)) ∧
          IsDoseBounded D (ofDoseSpace x) ∧ IsBeamBounded B b := by rfl

/-- Convexity of `BeamFeasibleSet A B D` in `DoseSpace T K`. -/
theorem convex_beamFeasibleSet (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal) :
    Convex ℝ (BeamFeasibleSet A B D) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_beamFeasibleSet_iff] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨b₁, hA₁, hD₁, hB₁⟩
  rcases hx₂ with ⟨b₂, hA₂, hD₂, hB₂⟩
  have hD : a • ofDoseSpace x₁ + b • ofDoseSpace x₂ ∈ {d | IsDoseBounded D d} :=
    convex_setOf_isDoseBounded D hD₁ hD₂ ha hb hab
  have hB : a • b₁ + b • b₂ ∈ {b | IsBeamBounded B b} :=
    convex_setOf_isBeamBounded B hB₁ hB₂ ha hb hab
  refine ⟨a • b₁ + b • b₂, fun t ↦ ?_, ?_, hB⟩
  · simp only [ofDoseSpace_add, ofDoseSpace_smul, Pi.add_apply, Pi.smul_apply,
      doseMap_add, doseMap_smul, hA₁ t, hA₂ t]
  · rw [ofDoseSpace_add, ofDoseSpace_smul]; exact hD

/-- Extended-real effective beam objective on `DoseSpace T K` combining `totalDosePenalty` with
the characteristic indicator of `BeamFeasibleSet`. -/
def beamEffObj (φ : Fin T → (Fin K → ℝ) → EReal)
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) (x : DoseSpace T K) : EReal :=
  totalDosePenalty φ (ofDoseSpace x) +
    VariationalAnalysis.charIndicator (BeamFeasibleSet A B D) x

/-- Definitional unfolding of `beamEffObj`. -/
theorem beamEffObj_def (φ : Fin T → (Fin K → ℝ) → EReal)
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) (x : DoseSpace T K) :
    beamEffObj φ A B D x =
      totalDosePenalty φ (ofDoseSpace x) +
        VariationalAnalysis.charIndicator (BeamFeasibleSet A B D) x := by rfl

@[simp, grind =]
theorem beamEffObj_apply (φ : Fin T → (Fin K → ℝ) → EReal)
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) (x : DoseSpace T K) :
    beamEffObj φ A B D x =
      totalDosePenalty φ (ofDoseSpace x) +
        VariationalAnalysis.charIndicator (BeamFeasibleSet A B D) x := by rfl

/-- When no session dose penalty takes $-\infty$, `beamEffObj` never takes $-\infty$. -/
theorem beamEffObj_ne_bot {φ : Fin T → (Fin K → ℝ) → EReal} (hφ_bot : ∀ t x, φ t x ≠ ⊥)
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) (x : DoseSpace T K) :
    beamEffObj φ A B D x ≠ ⊥ := by
  rw [beamEffObj_apply]
  exact EReal.add_ne_bot_iff.mpr
    ⟨totalDosePenalty_ne_bot hφ_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩

/-- Set of dose vectors in `DoseSpace T K` satisfying the dose box bounds and rolled-out health
bounds. -/
def HealthFeasibleSet (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) : Set (DoseSpace T K) :=
  {z | IsDoseBounded D (ofDoseSpace z) ∧
    IsHealthBounded targets H (rolloutHealth h₀ f (ofDoseSpace z))}

/-- Definitional unfolding of `HealthFeasibleSet`. -/
theorem healthFeasibleSet_def (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) :
    HealthFeasibleSet targets h₀ f D H =
      {z | IsDoseBounded D (ofDoseSpace z) ∧
        IsHealthBounded targets H (rolloutHealth h₀ f (ofDoseSpace z))} := by rfl

@[simp, grind =]
theorem mem_healthFeasibleSet_iff {targets : Set (Fin K)} {h₀ : Fin K → ℝ}
    {f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)}
    {D H : Fin T → Fin K → EReal} {z : DoseSpace T K} :
    z ∈ HealthFeasibleSet targets h₀ f D H ↔
      IsDoseBounded D (ofDoseSpace z) ∧
        IsHealthBounded targets H (rolloutHealth h₀ f (ofDoseSpace z)) := by rfl

/-- Characterization of `IsHealthSubproblemFeasible` via `rolloutHealth` and `HealthFeasibleSet`. -/
theorem isHealthSubproblemFeasible_iff_mem_healthFeasibleSet (targets : Set (Fin K))
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (h dTilde : Fin T → Fin K → ℝ) :
    IsHealthSubproblemFeasible targets h₀ f D H h dTilde ↔
      h = rolloutHealth h₀ f dTilde ∧
        toDoseSpace dTilde ∈ HealthFeasibleSet targets h₀ f D H := by
  rw [isHealthSubproblemFeasible_iff, isHealthTrajectory_iff_eq_rolloutHealth,
    mem_healthFeasibleSet_iff]
  have hod : ofDoseSpace (toDoseSpace dTilde) = dTilde := by ext t i; rfl
  rw [hod]
  exact ⟨fun ⟨rfl, hD, hH⟩ ↦ ⟨rfl, hD, hH⟩, fun ⟨rfl, hD, hH⟩ ↦ ⟨rfl, hD, hH⟩⟩

/-- When $\beta_t = 0$ for all sessions, `HealthFeasibleSet` is convex in `DoseSpace T K`. -/
theorem convex_healthFeasibleSet_zero_beta (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (α γ : Fin T → Fin K → ℝ) (D H : Fin T → Fin K → EReal) :
    Convex ℝ (HealthFeasibleSet targets h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t)) D H) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_healthFeasibleSet_iff] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨hD₁, hH₁⟩
  rcases hz₂ with ⟨hD₂, hH₂⟩
  have hD : a • ofDoseSpace z₁ + b • ofDoseSpace z₂ ∈ {d | IsDoseBounded D d} :=
    convex_setOf_isDoseBounded D hD₁ hD₂ ha hb hab
  have hH := convex_setOf_isHealthBounded targets H hH₁ hH₂ ha hb hab
  rw [ofDoseSpace_add, ofDoseSpace_smul, ofDoseSpace_smul]
  refine ⟨hD, ?_⟩
  rw [rolloutHealth_zero_beta_combo h₀ α γ (ofDoseSpace z₁) (ofDoseSpace z₂) hab]
  exact hH

/-- Extended-real effective health objective on `DoseSpace T K` evaluating `totalHealthPenalty`
along `rolloutHealth` plus the characteristic indicator of `HealthFeasibleSet`. -/
def healthEffObj (targets : Set (Fin K)) (ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (z : DoseSpace T K) : EReal :=
  totalHealthPenalty ψ (rolloutHealth h₀ f (ofDoseSpace z)) +
    VariationalAnalysis.charIndicator (HealthFeasibleSet targets h₀ f D H) z

/-- Definitional unfolding of `healthEffObj`. -/
theorem healthEffObj_def (targets : Set (Fin K)) (ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (z : DoseSpace T K) :
    healthEffObj targets ψ h₀ f D H z =
      totalHealthPenalty ψ (rolloutHealth h₀ f (ofDoseSpace z)) +
        VariationalAnalysis.charIndicator (HealthFeasibleSet targets h₀ f D H) z := by rfl

@[simp, grind =]
theorem healthEffObj_apply (targets : Set (Fin K)) (ψ : Fin T → (Fin K → ℝ) → EReal)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (z : DoseSpace T K) :
    healthEffObj targets ψ h₀ f D H z =
      totalHealthPenalty ψ (rolloutHealth h₀ f (ofDoseSpace z)) +
        VariationalAnalysis.charIndicator (HealthFeasibleSet targets h₀ f D H) z := by rfl

/-- When no session health penalty takes $-\infty$, `healthEffObj` never takes $-\infty$. -/
theorem healthEffObj_ne_bot {ψ : Fin T → (Fin K → ℝ) → EReal} (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (targets : Set (Fin K)) (h₀ : Fin K → ℝ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (z : DoseSpace T K) :
    healthEffObj targets ψ h₀ f D H z ≠ ⊥ := by
  rw [healthEffObj_apply]
  exact EReal.add_ne_bot_iff.mpr
    ⟨totalHealthPenalty_ne_bot hψ_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩

private lemma convex_epigraph_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {F G : E → EReal} (hF_bot : ∀ x, F x ≠ ⊥) (hG_bot : ∀ x, G x ≠ ⊥)
    (hF : Convex ℝ {p : E × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hG : Convex ℝ {p : E × ℝ | G p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | F p.1 + G p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have hF₁ : F p₁.1 ≠ ⊤ := fun ht ↦ EReal.coe_ne_top p₁.2
    (top_le_iff.mp (by rwa [ht, EReal.top_add_of_ne_bot (hG_bot _)] at hp₁))
  have hG₁ : G p₁.1 ≠ ⊤ := fun ht ↦ EReal.coe_ne_top p₁.2
    (top_le_iff.mp (by rwa [ht, EReal.add_top_of_ne_bot (hF_bot _)] at hp₁))
  have hF₂ : F p₂.1 ≠ ⊤ := fun ht ↦ EReal.coe_ne_top p₂.2
    (top_le_iff.mp (by rwa [ht, EReal.top_add_of_ne_bot (hG_bot _)] at hp₂))
  have hG₂ : G p₂.1 ≠ ⊤ := fun ht ↦ EReal.coe_ne_top p₂.2
    (top_le_iff.mp (by rwa [ht, EReal.add_top_of_ne_bot (hF_bot _)] at hp₂))
  have hcF := TauCeti.le_coe_of_convex_epigraph hF hF₁ hF₂ ha hb hab
  have hcG := TauCeti.le_coe_of_convex_epigraph hG hG₁ hG₂ ha hb hab
  have hr₁ : (F p₁.1).toReal + (G p₁.1).toReal ≤ p₁.2 := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hF₁ (hF_bot _),
      EReal.coe_toReal hG₁ (hG_bot _)]
  have hr₂ : (F p₂.1).toReal + (G p₂.1).toReal ≤ p₂.2 := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hF₂ (hF_bot _),
      EReal.coe_toReal hG₂ (hG_bot _)]
  refine (add_le_add hcF hcG).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith

/-- Epigraph convexity of `beamEffObj` whenever all session dose penalties have convex epigraphs
and never take $-\infty$. -/
theorem convex_epigraph_beamEffObj {φ : Fin T → (Fin K → ℝ) → EReal}
    (hφ_bot : ∀ t x, φ t x ≠ ⊥)
    (hφ : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | φ t p.1 ≤ (p.2 : EReal)})
    (A : Fin T → Matrix (Fin K) (Fin n) ℝ) (B : Fin T → Fin n → EReal)
    (D : Fin T → Fin K → EReal) :
    Convex ℝ {p : DoseSpace T K × ℝ | beamEffObj φ A B D p.1 ≤ (p.2 : EReal)} := by
  simp only [beamEffObj_apply]
  refine convex_epigraph_add (fun x ↦ totalDosePenalty_ne_bot hφ_bot (ofDoseSpace x))
    (VariationalAnalysis.charIndicator_ne_bot (BeamFeasibleSet A B D)) ?_
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_beamFeasibleSet A B D))
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    ofDoseSpace_add, ofDoseSpace_smul]
  exact convex_epigraph_totalDosePenalty hφ_bot hφ (x := (ofDoseSpace p₁.1, p₁.2))
    (y := (ofDoseSpace p₂.1, p₂.2)) hp₁ hp₂ ha hb hab

/-- Epigraph convexity of `healthEffObj` under affine LQ health dynamics ($\beta_t = 0$) whenever
all session health penalties have convex epigraphs and never take $-\infty$. -/
theorem convex_epigraph_healthEffObj_zero_beta {ψ : Fin T → (Fin K → ℝ) → EReal}
    (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (hψ : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | ψ t p.1 ≤ (p.2 : EReal)})
    (targets : Set (Fin K)) (h₀ : Fin K → ℝ) (α γ : Fin T → Fin K → ℝ)
    (D H : Fin T → Fin K → EReal) :
    Convex ℝ
      {p : DoseSpace T K × ℝ |
        healthEffObj targets ψ h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t)) D H p.1 ≤
          (p.2 : EReal)} := by
  set f₀ := fun t ↦ lqHealthStep (α t) 0 (γ t)
  simp only [healthEffObj_apply]
  refine convex_epigraph_add
    (fun z ↦ totalHealthPenalty_ne_bot hψ_bot (rolloutHealth h₀ f₀ (ofDoseSpace z)))
    (VariationalAnalysis.charIndicator_ne_bot (HealthFeasibleSet targets h₀ f₀ D H)) ?_
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr
      (convex_healthFeasibleSet_zero_beta targets h₀ α γ D H))
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    ofDoseSpace_add, ofDoseSpace_smul, f₀,
    rolloutHealth_zero_beta_combo h₀ α γ (ofDoseSpace p₁.1) (ofDoseSpace p₂.1) hab]
  exact convex_epigraph_totalHealthPenalty hψ_bot hψ
    (x := (rolloutHealth h₀ f₀ (ofDoseSpace p₁.1), p₁.2))
    (y := (rolloutHealth h₀ f₀ (ofDoseSpace p₂.1), p₂.2))
    hp₁ hp₂ ha hb hab

/-- **ADMM saddle-point optimality bridge**: any saddle point
`(toDoseSpace dStar, toDoseSpace dTildeStar, lamStar)` of `ADMM.IsAdmmSaddlePoint` for
`(beamEffObj, healthEffObj)` satisfies consensus `dStar = dTildeStar` and yields a global
`IsConsensusSolution` (and hence an `IsOptimalControlSolution`). -/
theorem toIsConsensusSolution_of_isAdmmSaddlePoint
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    {h₀ : Fin K → ℝ} {f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ)}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal}
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (hdom : ∃ x₀ z₀, beamEffObj φ A B D x₀ ≠ ⊤ ∧ healthEffObj targets ψ h₀ f D H z₀ ≠ ⊤)
    {dStar dTildeStar : Fin T → Fin K → ℝ} {lamStar : DoseSpace T K}
    (hsad : ADMM.IsAdmmSaddlePoint (beamEffObj φ A B D) (healthEffObj targets ψ h₀ f D H)
      (ContinuousLinearMap.id ℝ (DoseSpace T K))
      (-ContinuousLinearMap.id ℝ (DoseSpace T K)) 0
      (toDoseSpace dStar) (toDoseSpace dTildeStar) lamStar) :
    dStar = dTildeStar ∧
      ∃ bStar : Fin T → Fin n → ℝ,
        IsConsensusSolution targets φ ψ h₀ f A B D H bStar dStar dTildeStar
          (rolloutHealth h₀ f dTildeStar) := by
  have hpf := hsad.primal_feasible (beamEffObj_ne_bot hφ_bot A B D)
    (healthEffObj_ne_bot hψ_bot targets h₀ f D H) hdom
  have hd_eq : dStar = dTildeStar := by
    have hres := hpf.2.2.2.2
    simp only [ContinuousLinearMap.id_apply, neg_apply, add_neg_eq_zero] at hres
    ext t i
    simpa using congrArg (fun x ↦ ofDoseSpace x t i) hres
  have hx_mem : toDoseSpace dStar ∈ BeamFeasibleSet A B D := by
    by_contra hx
    apply hpf.2.1
    rw [beamEffObj_apply, VariationalAnalysis.charIndicator_of_notMem hx,
      EReal.add_top_of_ne_bot (totalDosePenalty_ne_bot hφ_bot _)]
  have hz_mem : toDoseSpace dTildeStar ∈ HealthFeasibleSet targets h₀ f D H := by
    by_contra hz
    apply hpf.2.2.2.1
    rw [healthEffObj_apply, VariationalAnalysis.charIndicator_of_notMem hz,
      EReal.add_top_of_ne_bot (totalHealthPenalty_ne_bot hψ_bot _)]
  obtain ⟨bStar, hAStar, hDStar, hBStar⟩ := mem_beamFeasibleSet_iff.mp hx_mem
  obtain ⟨hDTildeStar, hHStar⟩ := mem_healthFeasibleSet_iff.mp hz_mem
  have hod1 : ofDoseSpace (toDoseSpace dStar) = dStar := by ext t i; rfl
  have hod2 : ofDoseSpace (toDoseSpace dTildeStar) = dTildeStar := by ext t i; rfl
  rw [hod1] at hAStar hDStar
  rw [hod2] at hDTildeStar hHStar
  refine ⟨hd_eq, bStar, ?_⟩
  rw [isConsensusSolution_iff]
  refine ⟨?_, fun b d dTilde h hfeas ↦ ?_⟩
  · rw [isConsensusFeasible_iff]
    exact ⟨rolloutHealth_spec h₀ f dTildeStar, hDTildeStar, hHStar, hAStar, hDStar, hBStar, hd_eq⟩
  · rw [isConsensusFeasible_iff] at hfeas
    rcases hfeas with ⟨htraj, hDTilde, hH, hdA, hD, hB, hd_eq'⟩
    have hh_eq : h = rolloutHealth h₀ f dTilde :=
      (isHealthTrajectory_iff_eq_rolloutHealth h₀ f dTilde h).mp htraj
    have hod_d : ofDoseSpace (toDoseSpace d) = d := by ext t i; rfl
    have hod_dt : ofDoseSpace (toDoseSpace dTilde) = dTilde := by ext t i; rfl
    have hxd_mem : toDoseSpace d ∈ BeamFeasibleSet A B D := by
      rw [mem_beamFeasibleSet_iff, hod_d]; exact ⟨b, hdA, hD, hB⟩
    have hzd_mem : toDoseSpace dTilde ∈ HealthFeasibleSet targets h₀ f D H := by
      rw [mem_healthFeasibleSet_iff, hod_dt]; exact ⟨hDTilde, hh_eq ▸ hH⟩
    have hopt := hsad.primal_optimal (beamEffObj_ne_bot hφ_bot A B D)
      (healthEffObj_ne_bot hψ_bot targets h₀ f D H) hdom (x := toDoseSpace d)
      (z := toDoseSpace dTilde) (by simp [hd_eq'])
    simpa only [beamEffObj_apply, healthEffObj_apply,
      VariationalAnalysis.charIndicator_of_mem hx_mem,
      VariationalAnalysis.charIndicator_of_mem hz_mem,
      VariationalAnalysis.charIndicator_of_mem hxd_mem,
      VariationalAnalysis.charIndicator_of_mem hzd_mem,
      add_zero, hod1, hod2, hod_d, hod_dt, ← hh_eq, totalObjective_apply] using hopt

private lemma add_const_le_add_const_ereal_iff {a b : EReal} (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  constructor
  · intro h
    have hsub := add_le_add h (le_rfl : ((-c : ℝ) : EReal) ≤ _)
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hsub
  · exact fun h ↦ add_le_add h le_rfl

/-- **Beam subproblem bridge to `ADMM.IsAdmmZMin`**: `(bNext, dNext)` solves the joint beam
subproblem if and only if `bNext` realizes `dNext` in `BeamFeasibleSet` and `toDoseSpace dNext`
satisfies `ADMM.IsAdmmZMin` with multiplier `-(ρ • toDoseSpace u)`. -/
theorem isBeamSubproblemSol_iff_isAdmmZMin {φ : Fin T → (Fin K → ℝ) → EReal}
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) (A : Fin T → Matrix (Fin K) (Fin n) ℝ)
    (B : Fin T → Fin n → EReal) (D : Fin T → Fin K → EReal) (ρ : ℝ)
    (dTilde u : Fin T → Fin K → ℝ) (bNext : Fin T → Fin n → ℝ) (dNext : Fin T → Fin K → ℝ) :
    IsBeamSubproblemSol φ A B D ρ dTilde u bNext dNext ↔
      (∀ t : Fin T, IsSessionBeamFeasible (A t) (B t) (D t) (bNext t) (dNext t)) ∧
        ADMM.IsAdmmZMin (beamEffObj φ A B D)
          (-ContinuousLinearMap.id ℝ (DoseSpace T K))
          (ContinuousLinearMap.id ℝ (DoseSpace T K)) 0 ρ
          (toDoseSpace dTilde) (-(ρ • toDoseSpace u)) (toDoseSpace dNext) := by
  set z₀ : DoseSpace T K := toDoseSpace dTilde
  set u₀ : DoseSpace T K := toDoseSpace u
  set c₀ : ℝ := ρ * ⟪z₀, u₀⟫_ℝ + (ρ / 2) * ‖u₀‖ ^ 2
  have hquad : ∀ w : DoseSpace T K,
      (ρ / 2) * ‖w - z₀ - u₀‖ ^ 2 =
        (⟪-(ρ • u₀), (ContinuousLinearMap.id ℝ (DoseSpace T K)) w⟫_ℝ +
          (ρ / 2) * ‖(-ContinuousLinearMap.id ℝ (DoseSpace T K)) z₀ +
            (ContinuousLinearMap.id ℝ (DoseSpace T K)) w - 0‖ ^ 2) + c₀ := fun w ↦ by
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero,
      inner_neg_left, real_inner_smul_left]
    rw [show -z₀ + w = w - z₀ by abel, norm_sub_sq_real (w - z₀) u₀, inner_sub_left,
      real_inner_comm u₀ w]
    dsimp only [c₀]
    ring
  rw [isBeamSubproblemSol_iff, ADMM.isAdmmZMin_iff]
  refine and_congr_right fun hfeasNext ↦ ?_
  have hxNext_mem : toDoseSpace dNext ∈ BeamFeasibleSet A B D := by
    obtain ⟨hA, hD, hB⟩ := (forall_isSessionBeamFeasible_iff A B D bNext dNext).mp hfeasNext
    have hod : ofDoseSpace (toDoseSpace dNext) = dNext := by ext t i; rfl
    rw [mem_beamFeasibleSet_iff, hod]
    exact ⟨bNext, hA, hD, hB⟩
  have hodNext : ofDoseSpace (toDoseSpace dNext) = dNext := by ext t i; rfl
  constructor
  · intro hmin w
    by_cases hw : w ∈ BeamFeasibleSet A B D
    · obtain ⟨b, hAb, hDb, hBb⟩ := mem_beamFeasibleSet_iff.mp hw
      have hfeas_w := (forall_isSessionBeamFeasible_iff A B D b (ofDoseSpace w)).mpr ⟨hAb, hDb, hBb⟩
      have hle := hmin b (ofDoseSpace w) hfeas_w
      refine (add_const_le_add_const_ereal_iff c₀).mp ?_
      rw [beamEffObj_apply, VariationalAnalysis.charIndicator_of_mem hxNext_mem, add_zero, hodNext,
        beamEffObj_apply, VariationalAnalysis.charIndicator_of_mem hw, add_zero,
        add_assoc, ← EReal.coe_add, ← hquad (toDoseSpace dNext),
        add_assoc, ← EReal.coe_add, ← hquad w,
        ← toDoseSpace_sub, ← toDoseSpace_sub, ← beamSubproblemAugObj_apply]
      rw [beamSubproblemAugObj_apply, beamSubproblemAugObj_apply, toDoseSpace_sub, toDoseSpace_sub,
        toDoseSpace_sub, toDoseSpace_sub, toDoseSpace_ofDoseSpace] at hle
      exact hle
    · rw [beamEffObj_apply, beamEffObj_apply, VariationalAnalysis.charIndicator_of_mem hxNext_mem,
        add_zero, VariationalAnalysis.charIndicator_of_notMem hw,
        EReal.add_top_of_ne_bot (totalDosePenalty_ne_bot hφ_bot _), EReal.top_add_coe]
      exact le_top
  · intro hmin b d hfeas
    have hod : ofDoseSpace (toDoseSpace d) = d := by ext t i; rfl
    have hd_mem : toDoseSpace d ∈ BeamFeasibleSet A B D := by
      rw [mem_beamFeasibleSet_iff, hod]
      exact ⟨b, (forall_isSessionBeamFeasible_iff A B D b d).mp hfeas⟩
    have hle := hmin (toDoseSpace d)
    rw [beamEffObj_apply, VariationalAnalysis.charIndicator_of_mem hxNext_mem, add_zero, hodNext,
      beamEffObj_apply, VariationalAnalysis.charIndicator_of_mem hd_mem, add_zero, hod] at hle
    have hle' := (add_const_le_add_const_ereal_iff c₀).mpr hle
    rwa [add_assoc, ← EReal.coe_add, ← hquad (toDoseSpace dNext),
      add_assoc, ← EReal.coe_add, ← hquad (toDoseSpace d),
      ← toDoseSpace_sub, ← toDoseSpace_sub, ← beamSubproblemAugObj_apply,
      ← toDoseSpace_sub, ← toDoseSpace_sub, ← beamSubproblemAugObj_apply] at hle'

/-- **Health trajectory subproblem bridge to `ADMM.IsAdmmZMin`**: `(hNext, dTildeNext)` solves the
health trajectory subproblem if and only if `(hNext, dTildeNext)` is health-subproblem feasible and
`toDoseSpace dTildeNext` satisfies `ADMM.IsAdmmZMin` with multiplier `-(ρ • toDoseSpace u)`. -/
theorem isHealthSubproblemSol_iff_isAdmmZMin (targets : Set (Fin K))
    {ψ : Fin T → (Fin K → ℝ) → EReal} (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (h₀ : Fin K → ℝ) (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (D H : Fin T → Fin K → EReal) (ρ : ℝ)
    (dNext u hNext dTildeNext : Fin T → Fin K → ℝ) :
    IsHealthSubproblemSol targets ψ h₀ f D H ρ dNext u hNext dTildeNext ↔
      hNext = rolloutHealth h₀ f dTildeNext ∧
        toDoseSpace dTildeNext ∈ HealthFeasibleSet targets h₀ f D H ∧
        ADMM.IsAdmmZMin (healthEffObj targets ψ h₀ f D H)
          (ContinuousLinearMap.id ℝ (DoseSpace T K))
          (-ContinuousLinearMap.id ℝ (DoseSpace T K)) 0 ρ
          (toDoseSpace dNext) (-(ρ • toDoseSpace u)) (toDoseSpace dTildeNext) := by
  set x₁ : DoseSpace T K := toDoseSpace dNext
  set u₀ : DoseSpace T K := toDoseSpace u
  set c₁ : ℝ := -ρ * ⟪x₁, u₀⟫_ℝ + (ρ / 2) * ‖u₀‖ ^ 2
  have hquad : ∀ w : DoseSpace T K,
      (ρ / 2) * ‖w - x₁ + u₀‖ ^ 2 =
        (⟪-(ρ • u₀), (-ContinuousLinearMap.id ℝ (DoseSpace T K)) w⟫_ℝ +
          (ρ / 2) * ‖(ContinuousLinearMap.id ℝ (DoseSpace T K)) x₁ +
            (-ContinuousLinearMap.id ℝ (DoseSpace T K)) w - 0‖ ^ 2) + c₁ := fun w ↦ by
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, inner_neg_left,
      inner_neg_right, neg_neg, real_inner_smul_left]
    have hnorm : ‖x₁ + -w‖ ^ 2 = ‖w - x₁‖ ^ 2 := by
      rw [show x₁ + -w = -(w - x₁) by abel, norm_neg]
    rw [hnorm, norm_add_sq_real (w - x₁) u₀, inner_sub_left, real_inner_comm u₀ w]
    dsimp only [c₁]
    ring
  rw [isHealthSubproblemSol_iff, isHealthSubproblemFeasible_iff_mem_healthFeasibleSet,
    and_assoc, ADMM.isAdmmZMin_iff]
  refine and_congr_right fun hhEq ↦ and_congr_right fun hzNext_mem ↦ ?_
  have hodNext : ofDoseSpace (toDoseSpace dTildeNext) = dTildeNext := by ext t i; rfl
  constructor
  · intro hmin w
    by_cases hw : w ∈ HealthFeasibleSet targets h₀ f D H
    · have hfeas_w : IsHealthSubproblemFeasible targets h₀ f D H
          (rolloutHealth h₀ f (ofDoseSpace w)) (ofDoseSpace w) := by
        rw [isHealthSubproblemFeasible_iff_mem_healthFeasibleSet, toDoseSpace_ofDoseSpace]
        exact ⟨rfl, hw⟩
      have hle := hmin _ (ofDoseSpace w) hfeas_w
      refine (add_const_le_add_const_ereal_iff c₁).mp ?_
      rw [healthEffObj_apply, VariationalAnalysis.charIndicator_of_mem hzNext_mem, add_zero,
        hodNext, healthEffObj_apply, VariationalAnalysis.charIndicator_of_mem hw, add_zero,
        add_assoc, ← EReal.coe_add, ← hquad (toDoseSpace dTildeNext),
        add_assoc, ← EReal.coe_add, ← hquad w,
        ← toDoseSpace_sub, ← toDoseSpace_add, ← healthSubproblemAugObj_apply]
      rw [healthSubproblemAugObj_apply, healthSubproblemAugObj_apply, hhEq, toDoseSpace_add,
        toDoseSpace_sub, toDoseSpace_add, toDoseSpace_sub, toDoseSpace_ofDoseSpace] at hle
      exact hle
    · rw [healthEffObj_apply, healthEffObj_apply,
        VariationalAnalysis.charIndicator_of_mem hzNext_mem, add_zero,
        VariationalAnalysis.charIndicator_of_notMem hw,
        EReal.add_top_of_ne_bot (totalHealthPenalty_ne_bot hψ_bot _), EReal.top_add_coe]
      exact le_top
  · intro hmin h dTilde hfeas
    obtain ⟨rfl, hd_mem⟩ :=
      (isHealthSubproblemFeasible_iff_mem_healthFeasibleSet targets h₀ f D H h dTilde).mp hfeas
    have hod : ofDoseSpace (toDoseSpace dTilde) = dTilde := by ext t i; rfl
    have hle := hmin (toDoseSpace dTilde)
    rw [healthEffObj_apply, VariationalAnalysis.charIndicator_of_mem hzNext_mem, add_zero, hodNext,
      healthEffObj_apply, VariationalAnalysis.charIndicator_of_mem hd_mem, add_zero, hod] at hle
    have hle' := (add_const_le_add_const_ereal_iff c₁).mpr hle
    rw [hhEq]
    rwa [add_assoc, ← EReal.coe_add, ← hquad (toDoseSpace dTildeNext),
      add_assoc, ← EReal.coe_add, ← hquad (toDoseSpace dTilde),
      ← toDoseSpace_sub, ← toDoseSpace_add, ← healthSubproblemAugObj_apply,
      ← toDoseSpace_sub, ← toDoseSpace_add, ← healthSubproblemAugObj_apply] at hle'

/-- **Dual update bridge to `ADMM.admmDualUpdate`**: under the rescaling
`lam = -(ρ • toDoseSpace u)`, the scaled dual update `adaRadAdmmDualUpdate` coincides with
`ADMM.admmDualUpdate`. -/
theorem adaRadAdmmDualUpdate_toDoseSpace (ρ : ℝ)
    (u dNext dTildeNext : Fin T → Fin K → ℝ) :
    -(ρ • toDoseSpace (adaRadAdmmDualUpdate u dNext dTildeNext)) =
      ADMM.admmDualUpdate
        (ContinuousLinearMap.id ℝ (DoseSpace T K))
        (-ContinuousLinearMap.id ℝ (DoseSpace T K)) 0 ρ
        (toDoseSpace dNext) (toDoseSpace dTildeNext) (-(ρ • toDoseSpace u)) := by
  rw [ADMM.admmDualUpdate_def, adaRadAdmmDualUpdate_def]
  simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, toDoseSpace_sub,
    toDoseSpace_add, smul_sub, smul_add]
  exact doseSpace_ext fun t i ↦ by simp [toDoseSpace]; ring

private lemma exact_step_lyapunov_identity {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ρ : ℝ} (hρ : ρ ≠ 0) (v μ r q p : H) :
    ⟪(v + μ) + ρ • p, q - r⟫_ℝ + ⟪v + μ, -q⟫_ℝ + ⟪μ, r⟫_ℝ =
      (1 / (2 * ρ)) * (‖v - ρ • r‖ ^ 2 - ‖v‖ ^ 2) +
        (ρ / 2) * (‖q + p‖ ^ 2 - ‖q‖ ^ 2) -
        (ρ / 2) * ‖r + p‖ ^ 2 := by
  have hnr : ‖ρ • r‖ ^ 2 = ρ ^ 2 * ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [norm_sub_sq_real v (ρ • r), hnr, norm_add_sq_real q p, norm_add_sq_real r p]
  simp only [inner_add_left, inner_sub_right, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm q p, real_inner_comm r p]
  field_simp [hρ]
  ring

private theorem adaRadAdmm_telescoping_bound
    {fEff gEff : DoseSpace T K → EReal} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_bot : ∀ w, fEff w ≠ ⊥) (hg_bot : ∀ w, gEff w ≠ ⊥)
    (hf_conv : Convex ℝ {p : DoseSpace T K × ℝ | fEff p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : DoseSpace T K × ℝ | gEff p.1 ≤ (p.2 : EReal)})
    {x z lam : ℕ → DoseSpace T K} {xStar zStar : DoseSpace T K}
    (hxStar_eq : xStar = zStar) (hxStar_top : fEff xStar ≠ ⊤) (hzStar_top : gEff zStar ≠ ⊤)
    (hstep_x : ∀ k, ADMM.IsAdmmZMin fEff (-ContinuousLinearMap.id ℝ (DoseSpace T K))
      (ContinuousLinearMap.id ℝ (DoseSpace T K)) 0 ρ (z k) (lam k) (x (k + 1)))
    (hstep_z : ∀ k, ADMM.IsAdmmZMin gEff (ContinuousLinearMap.id ℝ (DoseSpace T K))
      (-ContinuousLinearMap.id ℝ (DoseSpace T K)) 0 ρ (x (k + 1)) (lam k) (z (k + 1)))
    (hstep_lam : ∀ k, lam (k + 1) = lam k + ρ • (x (k + 1) - z (k + 1)))
    {N : ℕ} (hN : 0 < N) (μ : DoseSpace T K) :
    (fEff (ADMM.ergodicAvg x N)).toReal - (fEff xStar).toReal +
        (gEff (ADMM.ergodicAvg z N)).toReal - (gEff zStar).toReal +
        ⟪μ, ADMM.ergodicAvg x N - ADMM.ergodicAvg z N⟫_ℝ ≤
      ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 + (ρ / 2) * ‖z 0 - zStar‖ ^ 2) / (N : ℝ) := by
  set idOp := ContinuousLinearMap.id ℝ (DoseSpace T K)
  have hx_top : ∀ k, fEff (x (k + 1)) ≠ ⊤ := fun k ↦ (hstep_x k).ne_top_of_ne_top hxStar_top
  have hz_top : ∀ k, gEff (z (k + 1)) ≠ ⊤ := fun k ↦ (hstep_z k).ne_top_of_ne_top hzStar_top
  set E : ℕ → ℝ := fun k ↦ (1 / (2 * ρ)) * ‖lam k - μ‖ ^ 2 + (ρ / 2) * ‖z k - zStar‖ ^ 2
  have hone : ∀ k ∈ range N,
      (fEff (x (k + 1))).toReal - (fEff xStar).toReal +
          (gEff (z (k + 1))).toReal - (gEff zStar).toReal +
          ⟪μ, x (k + 1) - z (k + 1)⟫_ℝ ≤ E k - E (k + 1) := by
    intro k _
    have hsx := ADMM.subgrad_of_isAdmmZMin hρ hf_conv hf_bot (hstep_x k) hxStar_top
    have hsz := ADMM.subgrad_of_isAdmmZMin hρ hg_conv hg_bot (hstep_z k) hzStar_top
    simp only [idOp, ContinuousLinearMap.id_apply, neg_apply, sub_zero] at hsx hsz
    set v := lam (k + 1) - μ
    set r := x (k + 1) - z (k + 1)
    set q := zStar - z (k + 1)
    set p := z (k + 1) - z k
    have h1 : lam k + ρ • (-z k + x (k + 1)) = (v + μ) + ρ • p :=
      doseSpace_ext fun t i ↦ by dsimp only [v, p]; rw [hstep_lam k]; simp; ring
    have h2 : xStar - x (k + 1) = q - r := by dsimp only [q, r]; rw [hxStar_eq]; abel
    have h3 : lam k + ρ • (x (k + 1) + -z (k + 1)) = v + μ := by
      dsimp only [v]; rw [hstep_lam k, ← sub_eq_add_neg]; abel
    have h4 : -(zStar - z (k + 1)) = -q := rfl
    rw [h1, h2] at hsx
    rw [h3, h4] at hsz
    have hlyap := exact_step_lyapunov_identity hρ.ne' v μ r q p
    have hv_eq : v - ρ • r = lam k - μ := by dsimp only [v, r]; rw [hstep_lam k]; abel
    have hqp : ‖q + p‖ ^ 2 = ‖z k - zStar‖ ^ 2 := by
      rw [show q + p = -(z k - zStar) by dsimp only [q, p]; abel, norm_neg]
    have hqn : ‖q‖ ^ 2 = ‖z (k + 1) - zStar‖ ^ 2 := by
      rw [show q = -(z (k + 1) - zStar) by dsimp only [q]; abel, norm_neg]
    rw [hv_eq, hqp, hqn] at hlyap
    have hdamp : 0 ≤ (ρ / 2) * ‖r + p‖ ^ 2 := by positivity
    dsimp only [E]
    linarith
  have hsum := (sum_le_sum hone).trans_eq (sum_range_sub' E N)
  have hEN : 0 ≤ E N := by dsimp only [E]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hf_jen := ADMM.convexOn_eval_ergodicAvg (TauCeti.convexOn_toReal hf_conv hf_bot) hN
    fun k _ ↦ hx_top k
  have hg_jen := ADMM.convexOn_eval_ergodicAvg (TauCeti.convexOn_toReal hg_conv hg_bot) hN
    fun k _ ↦ hz_top k
  have hconst : ∀ c : ℝ, (N : ℝ)⁻¹ * ∑ _k ∈ range N, c = c := fun c ↦ by
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hin_avg : ⟪μ, ADMM.ergodicAvg x N - ADMM.ergodicAvg z N⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ k ∈ range N, ⟪μ, x (k + 1) - z (k + 1)⟫_ℝ := by
    rw [← ADMM.ergodicAvg_sub, ADMM.ergodicAvg_def, real_inner_smul_right, inner_sum]
  have hsum_split :
      (∑ k ∈ range N, (fEff (x (k + 1))).toReal) - (∑ _k ∈ range N, (fEff xStar).toReal) +
        (∑ k ∈ range N, (gEff (z (k + 1))).toReal) - (∑ _k ∈ range N, (gEff zStar).toReal) +
        (∑ k ∈ range N, ⟪μ, x (k + 1) - z (k + 1)⟫_ℝ) ≤ E 0 := by
    have hs : ∑ k ∈ range N, ((fEff (x (k + 1))).toReal - (fEff xStar).toReal +
      (gEff (z (k + 1))).toReal - (gEff zStar).toReal + ⟪μ, x (k + 1) - z (k + 1)⟫_ℝ) ≤ E 0 := by
      linarith
    simpa only [sum_add_distrib, sum_sub_distrib] using hs
  have hmul := mul_le_mul_of_nonneg_left hsum_split (inv_nonneg.mpr hN_pos.le)
  simp only [mul_add, mul_sub, hconst, ← hin_avg] at hmul
  rw [div_eq_inv_mul _ (N : ℝ)]
  dsimp only [E] at hmul
  linarith

/-- **Constrained $O(1/N)$ ergodic convergence of distributed ADMM at $\beta_t = 0$**: for any
`ρ > 0`, convex session penalties `φ` and `ψ` not taking `⊥`, affine LQ health dynamics
($\beta_t = 0$), and saddle point `(toDoseSpace dStar, toDoseSpace dTildeStar, lamStar)`, the
$N$-step ergodic averages of any `IsAdaRadAdmmTraj` satisfy all sessionwise beam and health
constraints and achieve $O(1/N)$ rates in Lagrangian optimality gap, consensus residual, and
objective value gap. -/
theorem adaRadAdmm_ergodic_rate_zero_beta
    {targets : Set (Fin K)} {φ ψ : Fin T → (Fin K → ℝ) → EReal}
    (hφ_bot : ∀ t x, φ t x ≠ ⊥) (hψ_bot : ∀ t x, ψ t x ≠ ⊥)
    (hφ_conv : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | φ t p.1 ≤ (p.2 : EReal)})
    (hψ_conv : ∀ t, Convex ℝ {p : (Fin K → ℝ) × ℝ | ψ t p.1 ≤ (p.2 : EReal)})
    {h₀ : Fin K → ℝ} {α γ : Fin T → Fin K → ℝ}
    {A : Fin T → Matrix (Fin K) (Fin n) ℝ} {B : Fin T → Fin n → EReal}
    {D H : Fin T → Fin K → EReal} {ρ : ℝ} (hρ : 0 < ρ)
    (hdom : ∃ x₀ z₀, beamEffObj φ A B D x₀ ≠ ⊤ ∧
      healthEffObj targets ψ h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t)) D H z₀ ≠ ⊤)
    {b : ℕ → Fin T → Fin n → ℝ} {d dTilde h u : ℕ → Fin T → Fin K → ℝ}
    (htraj : IsAdaRadAdmmTraj targets φ ψ h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t))
      A B D H ρ b d dTilde h u)
    {dStar dTildeStar : Fin T → Fin K → ℝ} {lamStar : DoseSpace T K}
    (hsad : ADMM.IsAdmmSaddlePoint (beamEffObj φ A B D)
      (healthEffObj targets ψ h₀ (fun t ↦ lqHealthStep (α t) 0 (γ t)) D H)
      (ContinuousLinearMap.id ℝ (DoseSpace T K))
      (-ContinuousLinearMap.id ℝ (DoseSpace T K)) 0
      (toDoseSpace dStar) (toDoseSpace dTildeStar) lamStar)
    {N : ℕ} (hN : 0 < N) :
    let f₀ := fun t ↦ lqHealthStep (α t) 0 (γ t)
    let dBar := ADMM.ergodicAvg d N
    let dTildeBar := ADMM.ergodicAvg dTilde N
    let bBar := ADMM.ergodicAvg b N
    let hBar := rolloutHealth h₀ f₀ dTildeBar
    let lam₀ := -(ρ • toDoseSpace (u 0))
    let D₀ : ℝ :=
      (1 / (2 * ρ)) * ‖lam₀ - lamStar‖ ^ 2 +
        (ρ / 2) * ‖toDoseSpace (dTilde 0 - dTildeStar)‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam₀ - lamStar‖ + 1) ^ 2 +
        (ρ / 2) * ‖toDoseSpace (dTilde 0 - dTildeStar)‖ ^ 2
    let objBar : ℝ := (totalDosePenalty φ dBar).toReal + (totalHealthPenalty ψ hBar).toReal
    let objStar : ℝ :=
      (totalObjective φ ψ dStar (rolloutHealth h₀ f₀ dTildeStar)).toReal
    let gap : ℝ := objBar + ⟪lamStar, toDoseSpace (dBar - dTildeBar)⟫_ℝ - objStar
    (∀ t : Fin T, IsSessionBeamFeasible (A t) (B t) (D t) (bBar t) (dBar t)) ∧
      IsHealthSubproblemFeasible targets h₀ f₀ D H hBar dTildeBar ∧
      (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ)) ∧
      ‖toDoseSpace (dBar - dTildeBar)‖ ≤ D₀Plus / (N : ℝ) ∧
      |objBar - objStar| ≤ (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) := by
  dsimp only
  set f₀ := fun t ↦ lqHealthStep (α t) 0 (γ t)
  set fEff := beamEffObj φ A B D
  set gEff := healthEffObj targets ψ h₀ f₀ D H
  set idOp := ContinuousLinearMap.id ℝ (DoseSpace T K)
  set x : ℕ → DoseSpace T K := fun k ↦ toDoseSpace (d k)
  set z : ℕ → DoseSpace T K := fun k ↦ toDoseSpace (dTilde k)
  set lam : ℕ → DoseSpace T K := fun k ↦ -(ρ • toDoseSpace (u k))
  set xStar : DoseSpace T K := toDoseSpace dStar
  set zStar : DoseSpace T K := toDoseSpace dTildeStar
  have hf_bot : ∀ w, fEff w ≠ ⊥ := beamEffObj_ne_bot hφ_bot A B D
  have hg_bot : ∀ w, gEff w ≠ ⊥ := healthEffObj_ne_bot hψ_bot targets h₀ f₀ D H
  have hf_conv := convex_epigraph_beamEffObj hφ_bot hφ_conv A B D
  have hg_conv := convex_epigraph_healthEffObj_zero_beta hψ_bot hψ_conv targets h₀ α γ D H
  have hpf := hsad.primal_feasible hf_bot hg_bot hdom
  have hxStar_eq : xStar = zStar := by
    have hr := hpf.2.2.2.2
    simp only [idOp, ContinuousLinearMap.id_apply, neg_apply] at hr
    exact add_neg_eq_zero.mp hr
  have hstep_x : ∀ k, (∀ t, IsSessionBeamFeasible (A t) (B t) (D t) (b (k + 1) t) (d (k + 1) t)) ∧
      ADMM.IsAdmmZMin fEff (-idOp) idOp 0 ρ (z k) (lam k) (x (k + 1)) := fun k ↦
    (isBeamSubproblemSol_iff_isAdmmZMin hφ_bot A B D ρ (dTilde k) (u k) (b (k + 1)) (d (k + 1))).mp
      (isBeamSubproblemSol_of_forall_session hφ_bot ((isAdaRadAdmmTraj_iff _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _).mp htraj k).1)
  have hstep_z : ∀ k, h (k + 1) = rolloutHealth h₀ f₀ (dTilde (k + 1)) ∧
      z (k + 1) ∈ HealthFeasibleSet targets h₀ f₀ D H ∧
      ADMM.IsAdmmZMin gEff idOp (-idOp) 0 ρ (x (k + 1)) (lam k) (z (k + 1)) := fun k ↦
    (isHealthSubproblemSol_iff_isAdmmZMin targets hψ_bot h₀ f₀ D H ρ (d (k + 1)) (u k)
      (h (k + 1)) (dTilde (k + 1))).mp
      ((isAdaRadAdmmTraj_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp htraj k).2.1
  have hstep_lam : ∀ k, lam (k + 1) = lam k + ρ • (x (k + 1) - z (k + 1)) := fun k ↦ by
    have hu := ((isAdaRadAdmmTraj_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp htraj k).2.2
    dsimp only [lam, x, z]
    rw [hu, adaRadAdmmDualUpdate_toDoseSpace, ADMM.admmDualUpdate_def]
    simp [sub_eq_add_neg]
  have hx_top : ∀ k, fEff (x (k + 1)) ≠ ⊤ := fun k ↦ (hstep_x k).2.ne_top_of_ne_top hpf.2.1
  have hz_top : ∀ k, gEff (z (k + 1)) ≠ ⊤ := fun k ↦ (hstep_z k).2.2.ne_top_of_ne_top hpf.2.2.2.1
  have hbBar_feas : ∀ t, IsSessionBeamFeasible (A t) (B t) (D t)
      (ADMM.ergodicAvg b N t) (ADMM.ergodicAvg d N t) := by
    rw [forall_isSessionBeamFeasible_iff]
    have hA_k : ∀ k, ∀ t, d (k + 1) t = doseMap (A t) (b (k + 1) t) := fun k ↦
      ((forall_isSessionBeamFeasible_iff A B D (b (k + 1)) (d (k + 1))).mp (hstep_x k).1).1
    have hD_k : ∀ k < N, d (k + 1) ∈ {w | IsDoseBounded D w} := fun k _ ↦
      ((forall_isSessionBeamFeasible_iff A B D (b (k + 1)) (d (k + 1))).mp (hstep_x k).1).2.1
    have hB_k : ∀ k < N, b (k + 1) ∈ {w | IsBeamBounded B w} := fun k _ ↦
      ((forall_isSessionBeamFeasible_iff A B D (b (k + 1)) (d (k + 1))).mp (hstep_x k).1).2.2
    refine ⟨fun t ↦ ?_, ADMM.ergodicAvg_mem_of_convex (convex_setOf_isDoseBounded D) hN hD_k,
      ADMM.ergodicAvg_mem_of_convex (convex_setOf_isBeamBounded B) hN hB_k⟩
    let Lt : (Fin T → Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
      { toFun := fun w ↦ w t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let Lb : (Fin T → Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun w ↦ w t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let LA : (Fin n → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
      { toFun := doseMap (A t), map_add' := doseMap_add (A t), map_smul' := doseMap_smul (A t) }
    calc ADMM.ergodicAvg d N t = Lt (ADMM.ergodicAvg d N) := rfl
      _ = ADMM.ergodicAvg (fun k ↦ d k t) N := ADMM.map_ergodicAvg Lt d N
      _ = ADMM.ergodicAvg (fun k ↦ LA (b k t)) N := ADMM.ergodicAvg_congr fun k _ ↦ hA_k k t
      _ = LA (ADMM.ergodicAvg (fun k ↦ b k t) N) := (ADMM.map_ergodicAvg LA _ N).symm
      _ = LA (Lb (ADMM.ergodicAvg b N)) := congrArg LA (ADMM.map_ergodicAvg Lb b N).symm
      _ = doseMap (A t) (ADMM.ergodicAvg b N t) := rfl
  have hxBar_mem : ADMM.ergodicAvg x N ∈ BeamFeasibleSet A B D := by
    rw [← toDoseSpace_ergodicAvg, mem_beamFeasibleSet_iff]
    exact ⟨ADMM.ergodicAvg b N, (forall_isSessionBeamFeasible_iff _ _ _ _ _).mp hbBar_feas⟩
  have hzBar_mem : ADMM.ergodicAvg z N ∈ HealthFeasibleSet targets h₀ f₀ D H :=
    ADMM.ergodicAvg_mem_of_convex (convex_healthFeasibleSet_zero_beta targets h₀ α γ D H) hN
      fun k _ ↦ (hstep_z k).2.1
  have hhBar_feas : IsHealthSubproblemFeasible targets h₀ f₀ D H
      (rolloutHealth h₀ f₀ (ADMM.ergodicAvg dTilde N)) (ADMM.ergodicAvg dTilde N) := by
    rw [isHealthSubproblemFeasible_iff_mem_healthFeasibleSet, toDoseSpace_ergodicAvg]
    exact ⟨rfl, hzBar_mem⟩
  have htele : ∀ μ : DoseSpace T K,
      (fEff (ADMM.ergodicAvg x N)).toReal - (fEff xStar).toReal +
          (gEff (ADMM.ergodicAvg z N)).toReal - (gEff zStar).toReal +
          ⟪μ, ADMM.ergodicAvg x N - ADMM.ergodicAvg z N⟫_ℝ ≤
        ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 + (ρ / 2) * ‖z 0 - zStar‖ ^ 2) / (N : ℝ) :=
    fun μ ↦ adaRadAdmm_telescoping_bound hρ hf_bot hg_bot hf_conv hg_conv hxStar_eq
      hpf.2.1 hpf.2.2.2.1 (fun k ↦ (hstep_x k).2) (fun k ↦ (hstep_z k).2.2) hstep_lam hN μ
  have hxStar_mem : xStar ∈ BeamFeasibleSet A B D := by
    by_contra hx
    exact hpf.2.1 (by
      dsimp only [fEff]
      rw [beamEffObj_apply, VariationalAnalysis.charIndicator_of_notMem hx,
        EReal.add_top_of_ne_bot (totalDosePenalty_ne_bot hφ_bot _)])
  have hzStar_mem : zStar ∈ HealthFeasibleSet targets h₀ f₀ D H := by
    by_contra hz
    exact hpf.2.2.2.1 (by
      dsimp only [gEff]
      rw [healthEffObj_apply, VariationalAnalysis.charIndicator_of_notMem hz,
        EReal.add_top_of_ne_bot (totalHealthPenalty_ne_bot hψ_bot _)])
  have hod_xBar : ofDoseSpace (ADMM.ergodicAvg x N) = ADMM.ergodicAvg d N := by
    rw [← toDoseSpace_ergodicAvg]; rfl
  have hod_zBar : ofDoseSpace (ADMM.ergodicAvg z N) = ADMM.ergodicAvg dTilde N := by
    rw [← toDoseSpace_ergodicAvg]; rfl
  have hfBar_eq : (fEff (ADMM.ergodicAvg x N)).toReal =
      (totalDosePenalty φ (ADMM.ergodicAvg d N)).toReal := by
    simp [fEff, beamEffObj_apply, VariationalAnalysis.charIndicator_of_mem hxBar_mem, hod_xBar]
  have hgBar_eq : (gEff (ADMM.ergodicAvg z N)).toReal =
      (totalHealthPenalty ψ (rolloutHealth h₀ f₀ (ADMM.ergodicAvg dTilde N))).toReal := by
    simp [gEff, healthEffObj_apply, VariationalAnalysis.charIndicator_of_mem hzBar_mem, hod_zBar]
  have hStar_eq : (totalObjective φ ψ dStar (rolloutHealth h₀ f₀ dTildeStar)).toReal =
      (fEff xStar).toReal + (gEff zStar).toReal := by
    have h1 : fEff xStar = totalDosePenalty φ dStar := by
      simp only [fEff, beamEffObj_apply, VariationalAnalysis.charIndicator_of_mem hxStar_mem,
        add_zero]; rfl
    have h2 : gEff zStar = totalHealthPenalty ψ (rolloutHealth h₀ f₀ dTildeStar) := by
      simp only [gEff, healthEffObj_apply, VariationalAnalysis.charIndicator_of_mem hzStar_mem,
        add_zero]; rfl
    rw [totalObjective_apply, ← h1, ← h2, ← EReal.coe_toReal hpf.2.1 (hf_bot _),
      ← EReal.coe_toReal hpf.2.2.2.1 (hg_bot _), ← EReal.coe_add, EReal.toReal_coe,
      EReal.toReal_coe, EReal.toReal_coe]
  have hrBar_eq : ADMM.ergodicAvg x N - ADMM.ergodicAvg z N =
      toDoseSpace (ADMM.ergodicAvg d N - ADMM.ergodicAvg dTilde N) := by
    rw [toDoseSpace_sub, toDoseSpace_ergodicAvg, toDoseSpace_ergodicAvg]
  have hz0_eq : z 0 - zStar = toDoseSpace (dTilde 0 - dTildeStar) := (toDoseSpace_sub _ _).symm
  have hxBar_top : fEff (ADMM.ergodicAvg x N) ≠ ⊤ :=
    ADMM.ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hf_conv) hN (fun k _ ↦ hx_top k)
  have hzBar_top : gEff (ADMM.ergodicAvg z N) ≠ ⊤ :=
    ADMM.ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hg_conv) hN (fun k _ ↦ hz_top k)
  have hnonneg : 0 ≤ (fEff (ADMM.ergodicAvg x N)).toReal + (gEff (ADMM.ergodicAvg z N)).toReal +
      ⟪lamStar, ADMM.ergodicAvg x N - ADMM.ergodicAvg z N⟫_ℝ -
      ((fEff xStar).toReal + (gEff zStar).toReal) := by
    have hle := (ADMM.isAdmmSaddlePoint_iff.mp hsad).2 (ADMM.ergodicAvg x N) (ADMM.ergodicAvg z N)
    rw [ADMM.admmLagrangian_of_feasible _ _ hpf.2.2.2.2, ADMM.admmLagrangian_def,
      ← EReal.coe_toReal hpf.2.1 (hf_bot _), ← EReal.coe_toReal hpf.2.2.2.1 (hg_bot _),
      ← EReal.coe_toReal hxBar_top (hf_bot _), ← EReal.coe_toReal hzBar_top (hg_bot _)] at hle
    simp only [idOp, ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  set rBar := toDoseSpace (ADMM.ergodicAvg d N - ADMM.ergodicAvg dTilde N)
  set D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 +
    (ρ / 2) * ‖toDoseSpace (dTilde 0 - dTildeStar)‖ ^ 2
  set D₀Plus : ℝ := (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
    (ρ / 2) * ‖toDoseSpace (dTilde 0 - dTildeStar)‖ ^ 2
  have hgap_le : (fEff (ADMM.ergodicAvg x N)).toReal + (gEff (ADMM.ergodicAvg z N)).toReal +
      ⟪lamStar, rBar⟫_ℝ - ((fEff xStar).toReal + (gEff zStar).toReal) ≤ D₀ / (N : ℝ) := by
    have ht := htele lamStar
    rw [hrBar_eq, hz0_eq] at ht
    dsimp only [D₀]; linarith
  have hball : ∀ μ : DoseSpace T K, ‖μ - lamStar‖ ≤ 1 →
      (fEff (ADMM.ergodicAvg x N)).toReal - (fEff xStar).toReal +
        (gEff (ADMM.ergodicAvg z N)).toReal - (gEff zStar).toReal +
        ⟪μ, rBar⟫_ℝ ≤ D₀Plus / (N : ℝ) := by
    intro μ hμ
    have ht := htele μ
    rw [hrBar_eq, hz0_eq] at ht
    refine ht.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N))
    have htri : ‖lam 0 - μ‖ ≤ ‖lam 0 - lamStar‖ + 1 := by
      calc ‖lam 0 - μ‖ = ‖(lam 0 - lamStar) - (μ - lamStar)‖ := by congr 1; abel
        _ ≤ ‖lam 0 - lamStar‖ + ‖μ - lamStar‖ := norm_sub_le _ _
        _ ≤ ‖lam 0 - lamStar‖ + 1 := by linarith
    have hsq : ‖lam 0 - μ‖ ^ 2 ≤ (‖lam 0 - lamStar‖ + 1) ^ 2 := by
      nlinarith [norm_nonneg (lam 0 - μ), norm_nonneg (lam 0 - lamStar)]
    have hc : 0 ≤ 1 / (2 * ρ) := by positivity
    dsimp only [D₀Plus]; nlinarith
  have hres_le : ‖rBar‖ ≤ D₀Plus / (N : ℝ) := by
    by_cases hr : rBar = 0
    · rw [hr, norm_zero]; dsimp only [D₀Plus]; positivity
    · have hr_pos : 0 < ‖rBar‖ := norm_pos_iff.mpr hr
      set μ := lamStar + ‖rBar‖⁻¹ • rBar
      have hμ_norm : ‖μ - lamStar‖ ≤ 1 := by
        rw [show μ - lamStar = ‖rBar‖⁻¹ • rBar by dsimp only [μ]; abel, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
      have hb := hball μ hμ_norm
      have hin : ⟪μ, rBar⟫_ℝ = ⟪lamStar, rBar⟫_ℝ + ‖rBar‖ := by
        dsimp only [μ]
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
          inv_mul_cancel_left₀ hr_pos.ne']
      rw [hin] at hb
      rw [hrBar_eq] at hnonneg
      linarith
  have hcs1 : -⟪lamStar, rBar⟫_ℝ ≤ ‖lamStar‖ * (D₀Plus / (N : ℝ)) :=
    ((neg_le_abs _).trans (abs_real_inner_le_norm lamStar rBar)).trans
      (mul_le_mul_of_nonneg_left hres_le (norm_nonneg lamStar))
  have hcs2 : ⟪lamStar, rBar⟫_ℝ ≤ ‖lamStar‖ * (D₀Plus / (N : ℝ)) :=
    (real_inner_le_norm lamStar rBar).trans
      (mul_le_mul_of_nonneg_left hres_le (norm_nonneg lamStar))
  rw [hrBar_eq] at hnonneg
  rw [hfBar_eq, hgBar_eq] at hnonneg hgap_le
  rw [hStar_eq]
  refine ⟨hbBar_feas, hhBar_feas, ⟨hnonneg, hgap_le⟩, hres_le, ?_⟩
  rw [abs_le, add_div, mul_div_assoc]
  exact ⟨by linarith, by linarith⟩

end AdmmBridgeAndConvergence

end Papers.arxiv_2105_01286
