module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Guadalupe Romero, Bowen Yi, "Immersion
   and invariance orbital stabilization of underactuated mechanical systems with collocated
   pre-feedback", arXiv:2109.06724 (v2), https://arxiv.org/abs/2109.06724. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core Definitions for I&I Orbital Stabilization of Underactuated Mechanical Systems

This module gathers the canonical Euclidean state-space carriers, Immersion and Invariance (I&I)
definitions, 2-DOF underactuated Euler-Lagrange system model (Assumption **A1**), constructive
orbital-stabilizing design structure (Assumptions **A2** and **A3(a)–(c)**), and benchmark
parameter structures for Romero and Yi (`arXiv:2109.06724v2`).

## Main declarations

- `StateVec`, `mulVecState`, `mulVecStateLin`: canonical Euclidean vectors `ℝ^n` and matrix
  actions.
- `fbiResidual`, `IsFBISolution`, `IsImplicitManifold`, `canonicalImmersionControl`,
  `IsTrajectoryOf`, `IsNonTrivialPeriodicOrbit`, `closedLoopVectorField`,
  `IsAugmentedTrajectory`: general I&I orbital stabilization predicates.
- `Underactuated2DOFSystem`, `inertiaMatrix`, `schurComplementInertia`, `collocatedPreFeedback`,
  `Satisfies2DOFEulerLagrange`, `SatisfiesPreFeedbackDynamics`, `preFeedbackDrift`,
  `preFeedbackInputVec`, `preFeedbackInputMat`, `annihilatorMap`: 2-DOF underactuated
  mechanical systems and collocated partial feedback linearization.
- `IIOrbitalDesign`, `targetVectorField`, `targetHamiltonian`, `targetSymplecticMat`,
  `immersionMap`, `manifoldMap`, `immersionBoundaryControl`, `augmentedControl`,
  `orbitalController`, `energyPerturbEps1`, `energyPerturbEps2`: constructive I&I orbital
  stabilization controller and target Hamiltonian definitions.
- `FurutaParams`, `PendubotParams`: physical parameter structures for the two benchmarks.

## Source correspondence

- Section 2, Section 3, Section 5, and
  Appendix of `arXiv:2109.06724v2`.

## Formalization Notes

- Section 2 (`arXiv:2109.06724v2`, lines 412–413 and 418): `Satisfies2DOFEulerLagrange` includes
  the inertial coupling `+ m_{au}(q_u) q̈_a` omitted from row 1 of `\eqref{newelsys1}` and the
  actuated `c_{act,uu}(q_u) q̇_u^2` Coriolis term present in the benchmarks. See
  `Papers/arxiv_2109_06724/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2109_06724

open scoped Matrix

section StateSpaceAndII

variable {n m p q r : ℕ}

/-- State vector in `ℝ^n` modeled on `EuclideanSpace ℝ (Fin n)`. -/
abbrev StateVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Action of an `n × m` real matrix on a Euclidean state vector in `StateVec m`. -/
noncomputable def mulVecState (M : Matrix (Fin n) (Fin m) ℝ) (u : StateVec m) : StateVec n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (M.mulVec ((WithLp.equiv 2 (Fin m → ℝ)) u))

theorem mulVecState_def (M : Matrix (Fin n) (Fin m) ℝ) (u : StateVec m) :
    mulVecState M u =
      (WithLp.equiv 2 (Fin n → ℝ)).symm (M.mulVec ((WithLp.equiv 2 (Fin m → ℝ)) u)) := by rfl

@[simp]
theorem mulVecState_apply (M : Matrix (Fin n) (Fin m) ℝ) (u : StateVec m) (i : Fin n) :
    mulVecState M u i = M.mulVec ((WithLp.equiv 2 (Fin m → ℝ)) u) i := by rfl

/-- Linear map version of `mulVecState`. -/
noncomputable def mulVecStateLin (M : Matrix (Fin n) (Fin m) ℝ) : StateVec m →ₗ[ℝ] StateVec n where
  toFun := mulVecState M
  map_add' u v := by
    ext i
    simp [mulVecState_apply, Matrix.mulVec_add]
  map_smul' c u := by
    ext i
    simp [mulVecState_apply, Matrix.mulVec_smul]

@[simp]
theorem mulVecStateLin_apply (M : Matrix (Fin n) (Fin m) ℝ) (u : StateVec m) :
    mulVecStateLin M u = mulVecState M u := by rfl

@[simp]
theorem mulVecState_mul {k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ)
    (u : StateVec m) :
    mulVecState (A * B) u = mulVecState A (mulVecState B u) := by
  ext i
  have h : (WithLp.equiv 2 (Fin k → ℝ)) (mulVecState B u) =
      B *ᵥ (WithLp.equiv 2 (Fin m → ℝ)) u := by
    ext j
    exact mulVecState_apply B u j
  rw [mulVecState_apply, mulVecState_apply, h, Matrix.mulVec_mulVec]

@[simp]
theorem mulVecState_one (u : StateVec n) :
    mulVecState (1 : Matrix (Fin n) (Fin n) ℝ) u = u := by
  ext i
  simp [mulVecState_apply, Matrix.one_mulVec]

@[simp]
theorem mulVecState_neg (M : Matrix (Fin n) (Fin m) ℝ) (u : StateVec m) :
    mulVecState M (-u) = -mulVecState M u := by
  ext i
  simp [mulVecState_apply, Matrix.mulVec_neg]

@[simp]
theorem mulVecState_add (M : Matrix (Fin n) (Fin m) ℝ) (u v : StateVec m) :
    mulVecState M (u + v) = mulVecState M u + mulVecState M v :=
  (mulVecStateLin M).map_add u v

@[simp]
theorem mulVecState_smul (M : Matrix (Fin n) (Fin m) ℝ) (c : ℝ) (u : StateVec m) :
    mulVecState M (c • u) = c • mulVecState M u :=
  (mulVecStateLin M).map_smul c u

/-- Francis-Byrnes-Isidori (FBI) immersion residual `ϖ(ξ) := f(π(ξ)) - Dπ(ξ) α(ξ)`. -/
noncomputable def fbiResidual (f : StateVec n → StateVec n) (α : StateVec p → StateVec p)
    (π : StateVec p → StateVec n) (ξ : StateVec p) : StateVec n :=
  f (π ξ) - fderiv ℝ π ξ (α ξ)

theorem fbiResidual_def (f : StateVec n → StateVec n) (α : StateVec p → StateVec p)
    (π : StateVec p → StateVec n) (ξ : StateVec p) :
    fbiResidual f α π ξ = f (π ξ) - fderiv ℝ π ξ (α ξ) := by rfl

/-- The FBI immersion condition `g^⊥(π(ξ)) ϖ(ξ) = 0` for all `ξ ∈ ℝ^p` (`\eqref{fbi}`). -/
def IsFBISolution (f : StateVec n → StateVec n)
    (gPerp : StateVec n → StateVec n →ₗ[ℝ] StateVec q)
    (α : StateVec p → StateVec p) (π : StateVec p → StateVec n) : Prop :=
  ∀ ξ : StateVec p, gPerp (π ξ) (fbiResidual f α π ξ) = 0

@[simp]
theorem isFBISolution_iff (f : StateVec n → StateVec n)
    (gPerp : StateVec n → StateVec n →ₗ[ℝ] StateVec q)
    (α : StateVec p → StateVec p) (π : StateVec p → StateVec n) :
    IsFBISolution f gPerp α π ↔ ∀ ξ : StateVec p, gPerp (π ξ) (fbiResidual f α π ξ) = 0 :=
  Iff.rfl

/-- Implicit manifold characterization `ℳ := {x | φ(x) = 0} = range π` (`\eqref{impman}`). -/
def IsImplicitManifold (π : StateVec p → StateVec n) (φ : StateVec n → StateVec r) : Prop :=
  {x : StateVec n | φ x = 0} = Set.range π

@[simp]
theorem isImplicitManifold_iff (π : StateVec p → StateVec n) (φ : StateVec n → StateVec r) :
    IsImplicitManifold π φ ↔ {x : StateVec n | φ x = 0} = Set.range π := Iff.rfl

/-- Canonical invariance control `c(π(ξ)) := -[gᵀ(π(ξ)) g(π(ξ))]⁻¹ gᵀ(π(ξ)) ϖ(ξ)`
(`\eqref{c}`). -/
noncomputable def canonicalImmersionControl (f : StateVec n → StateVec n)
    (g : StateVec n → Matrix (Fin n) (Fin m) ℝ)
    (α : StateVec p → StateVec p) (π : StateVec p → StateVec n) (ξ : StateVec p) : StateVec m :=
  -(mulVecState (((g (π ξ))ᵀ * g (π ξ))⁻¹)
    (mulVecState (g (π ξ))ᵀ (fbiResidual f α π ξ)))

theorem canonicalImmersionControl_def (f : StateVec n → StateVec n)
    (g : StateVec n → Matrix (Fin n) (Fin m) ℝ)
    (α : StateVec p → StateVec p) (π : StateVec p → StateVec n) (ξ : StateVec p) :
    canonicalImmersionControl f g α π ξ =
      -(mulVecState (((g (π ξ))ᵀ * g (π ξ))⁻¹)
        (mulVecState (g (π ξ))ᵀ (fbiResidual f α π ξ))) := by rfl

/-- Forward-time trajectory `x : ℝ → ℝ^n` solving `ẋ(t) = vecField(x(t))` for all `t ≥ 0`. -/
def IsTrajectoryOf (vecField : StateVec n → StateVec n) (x : ℝ → StateVec n) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt x (vecField (x t)) t

@[simp]
theorem isTrajectoryOf_iff (vecField : StateVec n → StateVec n) (x : ℝ → StateVec n) :
    IsTrajectoryOf vecField x ↔ ∀ t : ℝ, 0 ≤ t → HasDerivAt x (vecField (x t)) t := Iff.rfl

/-- A non-trivial periodic orbit `X : ℝ → ℝ^n` of period `T > 0` for `vecField`. -/
def IsNonTrivialPeriodicOrbit (vecField : StateVec n → StateVec n)
    (X : ℝ → StateVec n) (T : ℝ) : Prop :=
  0 < T ∧ (∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ X t₁ ≠ X t₂) ∧
    IsTrajectoryOf vecField X ∧ (∀ t : ℝ, 0 ≤ t → X (t + T) = X t)

@[simp]
theorem isNonTrivialPeriodicOrbit_iff (vecField : StateVec n → StateVec n)
    (X : ℝ → StateVec n) (T : ℝ) :
    IsNonTrivialPeriodicOrbit vecField X T ↔
      0 < T ∧ (∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ X t₁ ≠ X t₂) ∧
        IsTrajectoryOf vecField X ∧ (∀ t : ℝ, 0 ≤ t → X (t + T) = X t) := Iff.rfl

/-- Closed-loop control-affine vector field `x ↦ f(x) + g(x) v(x, φ(x))`. -/
noncomputable def closedLoopVectorField (f : StateVec n → StateVec n)
    (g : StateVec n → Matrix (Fin n) (Fin m) ℝ)
    (v : StateVec n → StateVec r → StateVec m)
    (φ : StateVec n → StateVec r) (x : StateVec n) : StateVec n :=
  f x + mulVecState (g x) (v x (φ x))

@[simp]
theorem closedLoopVectorField_apply (f : StateVec n → StateVec n)
    (g : StateVec n → Matrix (Fin n) (Fin m) ℝ)
    (v : StateVec n → StateVec r → StateVec m)
    (φ : StateVec n → StateVec r) (x : StateVec n) :
    closedLoopVectorField f g v φ x = f x + mulVecState (g x) (v x (φ x)) := by rfl

/-- Augmented `(x, z)` dynamics `\eqref{auxsys}` in the I&I attractivity condition **Y4**. -/
def IsAugmentedTrajectory (f : StateVec n → StateVec n)
    (g : StateVec n → Matrix (Fin n) (Fin m) ℝ)
    (v : StateVec n → StateVec r → StateVec m)
    (φ : StateVec n → StateVec r)
    (x : ℝ → StateVec n) (z : ℝ → StateVec r) : Prop :=
  z 0 = φ (x 0) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t) + mulVecState (g (x t)) (v (x t) (z t))) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt z
      (fderiv ℝ φ (x t) (f (x t) + mulVecState (g (x t)) (v (x t) (z t)))) t)

@[simp]
theorem isAugmentedTrajectory_iff (f : StateVec n → StateVec n)
    (g : StateVec n → Matrix (Fin n) (Fin m) ℝ)
    (v : StateVec n → StateVec r → StateVec m)
    (φ : StateVec n → StateVec r)
    (x : ℝ → StateVec n) (z : ℝ → StateVec r) :
    IsAugmentedTrajectory f g v φ x z ↔
      z 0 = φ (x 0) ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t) + mulVecState (g (x t)) (v (x t) (z t))) t) ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt z
          (fderiv ℝ φ (x t) (f (x t) + mulVecState (g (x t)) (v (x t) (z t)))) t) := Iff.rfl

end StateSpaceAndII

section MechanicalSystem

/-- A 2-DOF mechanical system with underactuation degree one (`q = (q_u, q_a)`) satisfying
Assumption **A1**: the `2 × 2` inertia matrix depends only on the unactuated coordinate `q_u`
and is symmetric positive definite for all `q_u ∈ ℝ`. -/
structure Underactuated2DOFSystem where
  /-- `(1,1)` inertia entry `m_{uu}(q_u)` corresponding to the unactuated coordinate. -/
  m_uu : ℝ → ℝ
  /-- Off-diagonal inertia coupling `m_{au}(q_u)`. -/
  m_au : ℝ → ℝ
  /-- `(2,2)` inertia entry `m_{aa}(q_u)` corresponding to the actuated coordinate. -/
  m_aa : ℝ → ℝ
  /-- Unactuated centrifugal coefficient `c_a(q_u)` multiplying `q̇_u^2`. -/
  c_a : ℝ → ℝ
  /-- Unactuated cross-centrifugal coefficient `c̄_u(q_u)` multiplying `q̇_a^2`. -/
  c_bar_u : ℝ → ℝ
  /-- Actuated centrifugal coefficient `c_{act,uu}(q_u)` multiplying `q̇_u^2`. -/
  c_act_uu : ℝ → ℝ
  /-- Actuated Coriolis coefficient `c_p(q_u)` multiplying `q̇_a q̇_u`. -/
  c_p : ℝ → ℝ
  /-- Actuated centrifugal coefficient `c_s(q_u)` multiplying `q̇_a^2`. -/
  c_s : ℝ → ℝ
  /-- Potential energy `V_u(q_u, q_a)`. -/
  V_u : ℝ → ℝ → ℝ
  /-- Partial derivative `∇_u V_u(q_u, q_a) = ∂V_u / ∂q_u`. -/
  gradU_V : ℝ → ℝ → ℝ
  /-- Partial derivative `∇_a V_u(q_u, q_a) = ∂V_u / ∂q_a`. -/
  gradA_V : ℝ → ℝ → ℝ
  /-- Positivity of `m_{uu}(q_u)` (**A1**). -/
  m_uu_pos : ∀ q_u : ℝ, 0 < m_uu q_u
  /-- Positivity of `m_{aa}(q_u)` (**A1**). -/
  m_aa_pos : ∀ q_u : ℝ, 0 < m_aa q_u
  /-- Positive determinant `m_{uu}(q_u) m_{aa}(q_u) - m_{au}(q_u)^2 > 0` (**A1**). -/
  det_inertia_pos : ∀ q_u : ℝ, 0 < m_uu q_u * m_aa q_u - (m_au q_u) ^ 2
  /-- Partial derivative coupling `∂V_u / ∂q_u = gradU_V`. -/
  hasDerivAt_V_u : ∀ q_u q_a : ℝ, HasDerivAt (fun x => V_u x q_a) (gradU_V q_u q_a) q_u
  /-- Partial derivative coupling `∂V_u / ∂q_a = gradA_V`. -/
  hasDerivAt_V_a : ∀ q_u q_a : ℝ, HasDerivAt (fun y => V_u q_u y) (gradA_V q_u q_a) q_a

namespace Underactuated2DOFSystem

variable (sys : Underactuated2DOFSystem)

/-- The `2 × 2` generalized inertia matrix `M(q_u)` in `\eqref{matM}`. -/
def inertiaMatrix (q_u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => sys.m_uu q_u
    | 0, 1 => sys.m_au q_u
    | 1, 0 => sys.m_au q_u
    | 1, 1 => sys.m_aa q_u

@[simp]
theorem inertiaMatrix_apply_00 (q_u : ℝ) : sys.inertiaMatrix q_u 0 0 = sys.m_uu q_u := by rfl

@[simp]
theorem inertiaMatrix_apply_01 (q_u : ℝ) : sys.inertiaMatrix q_u 0 1 = sys.m_au q_u := by rfl

@[simp]
theorem inertiaMatrix_apply_10 (q_u : ℝ) : sys.inertiaMatrix q_u 1 0 = sys.m_au q_u := by rfl

@[simp]
theorem inertiaMatrix_apply_11 (q_u : ℝ) : sys.inertiaMatrix q_u 1 1 = sys.m_aa q_u := by rfl

/-- Schur complement `R(q_u) := m_{aa}(q_u) - m_{au}(q_u)^2 / m_{uu}(q_u)`. -/
noncomputable def schurComplementInertia (q_u : ℝ) : ℝ :=
  sys.m_aa q_u - (sys.m_au q_u) ^ 2 / sys.m_uu q_u

theorem schurComplementInertia_def (q_u : ℝ) :
    sys.schurComplementInertia q_u = sys.m_aa q_u - (sys.m_au q_u) ^ 2 / sys.m_uu q_u := by rfl

/-- Spong's collocated partial linearizing pre-feedback `u_{\mathrm{PL}}(q, q̇)` using the Schur
complement `R(q_u)` and canceling all actuated Coriolis, centrifugal, and gravity terms. -/
noncomputable def collocatedPreFeedback (q_u q_a dq_u dq_a u : ℝ) : ℝ :=
  sys.schurComplementInertia q_u * u +
    sys.c_act_uu q_u * dq_u ^ 2 + sys.c_p q_u * dq_a * dq_u + sys.c_s q_u * dq_a ^ 2 +
    sys.gradA_V q_u q_a -
    sys.m_au q_u / sys.m_uu q_u *
      (sys.c_bar_u q_u * dq_a ^ 2 + sys.c_a q_u * dq_u ^ 2 + sys.gradU_V q_u q_a)

theorem collocatedPreFeedback_def (q_u q_a dq_u dq_a u : ℝ) :
    sys.collocatedPreFeedback q_u q_a dq_u dq_a u =
      sys.schurComplementInertia q_u * u +
        sys.c_act_uu q_u * dq_u ^ 2 + sys.c_p q_u * dq_a * dq_u + sys.c_s q_u * dq_a ^ 2 +
        sys.gradA_V q_u q_a -
        sys.m_au q_u / sys.m_uu q_u *
          (sys.c_bar_u q_u * dq_a ^ 2 + sys.c_a q_u * dq_u ^ 2 + sys.gradU_V q_u q_a) := by rfl

/-- Componentwise 2-DOF Euler-Lagrange equations `\eqref{lagr}` under Assumption **A1**. -/
def Satisfies2DOFEulerLagrange (q_u q_a dq_u dq_a ddq_u ddq_a τ : ℝ) : Prop :=
  sys.m_uu q_u * ddq_u + sys.m_au q_u * ddq_a + sys.c_a q_u * dq_u ^ 2 +
      sys.c_bar_u q_u * dq_a ^ 2 + sys.gradU_V q_u q_a = 0 ∧
    sys.m_au q_u * ddq_u + sys.m_aa q_u * ddq_a + sys.c_act_uu q_u * dq_u ^ 2 +
      sys.c_p q_u * dq_a * dq_u + sys.c_s q_u * dq_a ^ 2 + sys.gradA_V q_u q_a = τ

@[simp]
theorem satisfies2DOFEulerLagrange_iff (q_u q_a dq_u dq_a ddq_u ddq_a τ : ℝ) :
    sys.Satisfies2DOFEulerLagrange q_u q_a dq_u dq_a ddq_u ddq_a τ ↔
      sys.m_uu q_u * ddq_u + sys.m_au q_u * ddq_a + sys.c_a q_u * dq_u ^ 2 +
          sys.c_bar_u q_u * dq_a ^ 2 + sys.gradU_V q_u q_a = 0 ∧
        sys.m_au q_u * ddq_u + sys.m_aa q_u * ddq_a + sys.c_act_uu q_u * dq_u ^ 2 +
          sys.c_p q_u * dq_a * dq_u + sys.c_s q_u * dq_a ^ 2 + sys.gradA_V q_u q_a = τ :=
  Iff.rfl

/-- Partially feedback-linearized dynamics `\eqref{newelsys}` after applying
`τ = u_{\mathrm{PL}}`. -/
def SatisfiesPreFeedbackDynamics (q_u q_a dq_u dq_a ddq_u ddq_a u : ℝ) : Prop :=
  ddq_a = u ∧
    sys.m_uu q_u * ddq_u + sys.c_bar_u q_u * dq_a ^ 2 + sys.c_a q_u * dq_u ^ 2 +
      sys.gradU_V q_u q_a = -sys.m_au q_u * u

@[simp]
theorem satisfiesPreFeedbackDynamics_iff (q_u q_a dq_u dq_a ddq_u ddq_a u : ℝ) :
    sys.SatisfiesPreFeedbackDynamics q_u q_a dq_u dq_a ddq_u ddq_a u ↔
      ddq_a = u ∧
        sys.m_uu q_u * ddq_u + sys.c_bar_u q_u * dq_a ^ 2 + sys.c_a q_u * dq_u ^ 2 +
          sys.gradU_V q_u q_a = -sys.m_au q_u * u := Iff.rfl

/-- State-space drift vector field `f(x)` in `\eqref{fx}` for `x = (q_u, q_a, q̇_u, q̇_a)`. -/
noncomputable def preFeedbackDrift (x : StateVec 4) : StateVec 4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
    match i with
    | 0 => x 2
    | 1 => x 3
    | 2 => -(1 / sys.m_uu (x 0)) *
        (sys.c_bar_u (x 0) * (x 3) ^ 2 + sys.c_a (x 0) * (x 2) ^ 2 +
          sys.gradU_V (x 0) (x 1))
    | 3 => 0

@[simp]
theorem preFeedbackDrift_apply_0 (x : StateVec 4) : sys.preFeedbackDrift x 0 = x 2 := by rfl

@[simp]
theorem preFeedbackDrift_apply_1 (x : StateVec 4) : sys.preFeedbackDrift x 1 = x 3 := by rfl

@[simp]
theorem preFeedbackDrift_apply_2 (x : StateVec 4) :
    sys.preFeedbackDrift x 2 =
      -(1 / sys.m_uu (x 0)) *
        (sys.c_bar_u (x 0) * (x 3) ^ 2 + sys.c_a (x 0) * (x 2) ^ 2 +
          sys.gradU_V (x 0) (x 1)) := by rfl

@[simp]
theorem preFeedbackDrift_apply_3 (x : StateVec 4) : sys.preFeedbackDrift x 3 = 0 := by rfl

/-- State-space input vector field `g(x)` in `\eqref{gx}`. -/
noncomputable def preFeedbackInputVec (x : StateVec 4) : StateVec 4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
    match i with
    | 0 => 0
    | 1 => 0
    | 2 => -(sys.m_au (x 0) / sys.m_uu (x 0))
    | 3 => 1

@[simp]
theorem preFeedbackInputVec_apply_0 (x : StateVec 4) : sys.preFeedbackInputVec x 0 = 0 := by rfl

@[simp]
theorem preFeedbackInputVec_apply_1 (x : StateVec 4) : sys.preFeedbackInputVec x 1 = 0 := by rfl

@[simp]
theorem preFeedbackInputVec_apply_2 (x : StateVec 4) :
    sys.preFeedbackInputVec x 2 = -(sys.m_au (x 0) / sys.m_uu (x 0)) := by rfl

@[simp]
theorem preFeedbackInputVec_apply_3 (x : StateVec 4) : sys.preFeedbackInputVec x 3 = 1 := by rfl

/-- Matrix form `g(x) : Matrix (Fin 4) (Fin 1) ℝ` of the single-input vector field `\eqref{gx}`. -/
noncomputable def preFeedbackInputMat (x : StateVec 4) : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun i _ => sys.preFeedbackInputVec x i

@[simp]
theorem preFeedbackInputMat_apply (x : StateVec 4) (i : Fin 4) (j : Fin 1) :
    sys.preFeedbackInputMat x i j = sys.preFeedbackInputVec x i := by rfl

/-- Full-rank left annihilator map `g^⊥(x) : ℝ^4 →ₗ[ℝ] ℝ^3` of `g(x)` whose third component
is `[0, 0, 1, m_{au}(x_1)/m_{uu}(x_1)]`. -/
noncomputable def annihilatorMap (x : StateVec 4) : StateVec 4 →ₗ[ℝ] StateVec 3 where
  toFun v := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    match i with
    | 0 => v 0
    | 1 => v 1
    | 2 => v 2 + (sys.m_au (x 0) / sys.m_uu (x 0)) * v 3
  map_add' u v := by
    ext i
    fin_cases i
    · simp
    · simp
    · simp; ring
  map_smul' c v := by
    ext i
    fin_cases i
    · simp
    · simp
    · simp; ring

@[simp]
theorem annihilatorMap_apply_0 (x v : StateVec 4) : sys.annihilatorMap x v 0 = v 0 := by rfl

@[simp]
theorem annihilatorMap_apply_1 (x v : StateVec 4) : sys.annihilatorMap x v 1 = v 1 := by rfl

@[simp]
theorem annihilatorMap_apply_2 (x v : StateVec 4) :
    sys.annihilatorMap x v 2 = v 2 + (sys.m_au (x 0) / sys.m_uu (x 0)) * v 3 := by rfl

end Underactuated2DOFSystem

end MechanicalSystem

section OrbitalDesign

/-- Constructive design functions `𝔰(x₁), 𝒦(x₁), m(x₁), U(x₁)` for a 2-DOF underactuated
mechanical system `sys` on an open interval/domain `dom ⊆ ℝ` satisfying Assumptions **A2** and
**A3(a)–(c)** together with `C¹` continuity of the closed-loop coefficients and mixed potential
derivative `∂²V_u / ∂x₂ ∂x₁`. -/
structure IIOrbitalDesign (sys : Underactuated2DOFSystem) where
  /-- Open interval domain `dom ⊆ ℝ` for the unactuated coordinate `x₁`. -/
  dom : Set ℝ
  /-- Openness of `dom`. -/
  dom_open : IsOpen dom
  /-- Free nonzero design function `𝔰(x₁)` in **A3**. -/
  s_fn : ℝ → ℝ
  /-- Immersion shaping function `𝒦(x₁)` in **A3**. -/
  K_fn : ℝ → ℝ
  /-- First derivative `𝒦'(x₁)`. -/
  dK_fn : ℝ → ℝ
  /-- Second derivative `𝒦''(x₁)`. -/
  d2K_fn : ℝ → ℝ
  /-- Target inertia function `m(x₁)` in **A3(b)**. -/
  m_fn : ℝ → ℝ
  /-- Target potential energy `U(x₁)` in **A3(c)**. -/
  U_fn : ℝ → ℝ
  /-- Mixed second partial derivative `∂²V_u / ∂x₂ ∂x₁` (for `\eqref{dot_Hx}`). -/
  gradA_gradU_V : ℝ → ℝ → ℝ
  /-- Non-vanishing of `m_{au}(x₁)` on `dom` (**A2**). -/
  m_au_ne_zero : ∀ x₁ ∈ dom, sys.m_au x₁ ≠ 0
  /-- Non-vanishing of `𝔰(x₁)` on `dom` (**A3**). -/
  s_ne_zero : ∀ x₁ ∈ dom, s_fn x₁ ≠ 0
  /-- Continuity of `m_{uu}` on `dom`. -/
  cont_m_uu : ContinuousOn sys.m_uu dom
  /-- Continuity of `m_{au}` on `dom`. -/
  cont_m_au : ContinuousOn sys.m_au dom
  /-- Continuity of `c_a` on `dom`. -/
  cont_c_a : ContinuousOn sys.c_a dom
  /-- Continuity of `c̄_u` on `dom`. -/
  cont_c_bar_u : ContinuousOn sys.c_bar_u dom
  /-- Continuity of `𝔰` on `dom`. -/
  cont_s : ContinuousOn s_fn dom
  /-- Continuity of `𝒦''` on `dom`. -/
  cont_d2K : ContinuousOn d2K_fn dom
  /-- `C¹` regularity of `ρ(x₁)` on `dom` for target ODE existence and uniqueness. -/
  contDiff_rho : ContDiffOn ℝ 1 (fun x₁ => -(sys.gradU_V x₁ (K_fn x₁) / s_fn x₁)) dom
  /-- `C¹` regularity of `β(x₁)` on `dom` for target ODE existence and uniqueness. -/
  contDiff_beta : ContDiffOn ℝ 1
    (fun x₁ => -((sys.c_bar_u x₁ * (dK_fn x₁) ^ 2 + sys.c_a x₁ +
      sys.m_au x₁ * d2K_fn x₁) / s_fn x₁)) dom
  /-- Differentiability of `𝒦` on `dom`. -/
  hasDerivAt_K : ∀ x₁ ∈ dom, HasDerivAt K_fn (dK_fn x₁) x₁
  /-- Differentiability of `𝒦'` on `dom`. -/
  hasDerivAt_dK : ∀ x₁ ∈ dom, HasDerivAt dK_fn (d2K_fn x₁) x₁
  /-- Matching condition `𝒦'(x₁) = (𝔰(x₁) - m_{uu}(x₁)) / m_{au}(x₁)`
  (**A3(a)**, `\eqref{maths}`). -/
  dK_eq : ∀ x₁ ∈ dom, dK_fn x₁ = (s_fn x₁ - sys.m_uu x₁) / sys.m_au x₁
  /-- Positivity of target inertia `m(x₁) > 0` on `dom` (**A3(b)**). -/
  m_pos : ∀ x₁ ∈ dom, 0 < m_fn x₁
  /-- Differential law `m'(x₁) = -2 β(x₁) m(x₁)` from `\eqref{m}` (**A3(b)**). -/
  hasDerivAt_m : ∀ x₁ ∈ dom,
    HasDerivAt m_fn
      (-2 * (-((sys.c_bar_u x₁ * (dK_fn x₁) ^ 2 + sys.c_a x₁ +
        sys.m_au x₁ * d2K_fn x₁) / s_fn x₁)) * m_fn x₁) x₁
  /-- Differential law `U'(x₁) = -ρ(x₁) m(x₁)` from `\eqref{pote}` (**A3(c)**). -/
  hasDerivAt_U : ∀ x₁ ∈ dom,
    HasDerivAt U_fn ((sys.gradU_V x₁ (K_fn x₁) / s_fn x₁) * m_fn x₁) x₁
  /-- Mixed derivative relation `∂_{x₂} (∇_u V_u)(x₁, x₂) = gradA_gradU_V x₁ x₂`. -/
  hasDerivAt_gradU_V : ∀ x₁ ∈ dom, ∀ x₂ : ℝ,
    HasDerivAt (sys.gradU_V x₁) (gradA_gradU_V x₁ x₂) x₂
  /-- Joint continuity of `∂²V_u / ∂x₂ ∂x₁` on `dom × ℝ`. -/
  cont_gradA_gradU_V : ContinuousOn (Function.uncurry gradA_gradU_V) (dom ×ˢ Set.univ)
  /-- Isolated strict local minimum `ξ₁* ∈ dom` of `U(x₁)` (**A3(c)**). -/
  ξ₁_star : ℝ
  /-- Left neighborhood endpoint `a_min < ξ₁*` inside `dom`. -/
  a_min : ℝ
  /-- Right neighborhood endpoint `ξ₁* < b_min` inside `dom`. -/
  b_min : ℝ
  /-- Inclusion `[a_min, b_min] ⊆ dom`. -/
  Icc_sub_dom : Set.Icc a_min b_min ⊆ dom
  /-- Ordering `a_min < ξ₁*`. -/
  a_min_lt : a_min < ξ₁_star
  /-- Ordering `ξ₁* < b_min`. -/
  lt_b_min : ξ₁_star < b_min
  /-- Global lower bound `U(ξ₁*) ≤ U(x₁)` on `dom`. -/
  U_min_le : ∀ x₁ ∈ dom, U_fn ξ₁_star ≤ U_fn x₁
  /-- Strict decrease of `U` on `(a_min, ξ₁*)` (`U'(x₁) < 0`). -/
  U_deriv_neg_left : ∀ x₁ ∈ Set.Ioo a_min ξ₁_star,
    (sys.gradU_V x₁ (K_fn x₁) / s_fn x₁) * m_fn x₁ < 0
  /-- Strict increase of `U` on `(ξ₁*, b_min)` (`0 < U'(x₁)`). -/
  U_deriv_pos_right : ∀ x₁ ∈ Set.Ioo ξ₁_star b_min,
    0 < (sys.gradU_V x₁ (K_fn x₁) / s_fn x₁) * m_fn x₁

namespace IIOrbitalDesign

variable {sys : Underactuated2DOFSystem} (design : IIOrbitalDesign sys)

/-- Auxiliary function `β(x₁)` in `\eqref{bet}` (line 514). -/
noncomputable def beta (x₁ : ℝ) : ℝ :=
  -((sys.c_bar_u x₁ * (design.dK_fn x₁) ^ 2 + sys.c_a x₁ +
    sys.m_au x₁ * design.d2K_fn x₁) / design.s_fn x₁)

theorem beta_def (x₁ : ℝ) :
    design.beta x₁ =
      -((sys.c_bar_u x₁ * (design.dK_fn x₁) ^ 2 + sys.c_a x₁ +
        sys.m_au x₁ * design.d2K_fn x₁) / design.s_fn x₁) := by rfl

/-- Auxiliary function `ρ(x₁)` in `\eqref{rho}` (line 527). -/
noncomputable def rho (x₁ : ℝ) : ℝ :=
  -(sys.gradU_V x₁ (design.K_fn x₁) / design.s_fn x₁)

theorem rho_def (x₁ : ℝ) :
    design.rho x₁ = -(sys.gradU_V x₁ (design.K_fn x₁) / design.s_fn x₁) := by rfl

/-- Target 2D vector field `α(ξ) = (ξ₂, ρ(ξ₁) + β(ξ₁) ξ₂²)` in `\eqref{tsys}`. -/
noncomputable def targetVectorField (ξ : StateVec 2) : StateVec 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i =>
    match i with
    | 0 => ξ 1
    | 1 => design.rho (ξ 0) + design.beta (ξ 0) * (ξ 1) ^ 2

@[simp]
theorem targetVectorField_apply_0 (ξ : StateVec 2) : design.targetVectorField ξ 0 = ξ 1 := by rfl

@[simp]
theorem targetVectorField_apply_1 (ξ : StateVec 2) :
    design.targetVectorField ξ 1 = design.rho (ξ 0) + design.beta (ξ 0) * (ξ 1) ^ 2 := by rfl

/-- Target Hamiltonian `ℋ(ξ) = ½ m(ξ₁) ξ₂² + U(ξ₁)` in `\eqref{Hxi}`. -/
noncomputable def targetHamiltonian (ξ : StateVec 2) : ℝ :=
  (1 / 2) * design.m_fn (ξ 0) * (ξ 1) ^ 2 + design.U_fn (ξ 0)

theorem targetHamiltonian_def (ξ : StateVec 2) :
    design.targetHamiltonian ξ =
      (1 / 2) * design.m_fn (ξ 0) * (ξ 1) ^ 2 + design.U_fn (ξ 0) := by rfl

/-- Skew-symmetric interconnection matrix `J(ξ)` in `\eqref{tsyst_H}`. -/
noncomputable def targetSymplecticMat (ξ : StateVec 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1 / design.m_fn (ξ 0)
    | 1, 0 => -(1 / design.m_fn (ξ 0))
    | 1, 1 => 0

@[simp]
theorem targetSymplecticMat_apply_00 (ξ : StateVec 2) :
    design.targetSymplecticMat ξ 0 0 = 0 := by rfl

@[simp]
theorem targetSymplecticMat_apply_01 (ξ : StateVec 2) :
    design.targetSymplecticMat ξ 0 1 = 1 / design.m_fn (ξ 0) := by rfl

@[simp]
theorem targetSymplecticMat_apply_10 (ξ : StateVec 2) :
    design.targetSymplecticMat ξ 1 0 = -(1 / design.m_fn (ξ 0)) := by rfl

@[simp]
theorem targetSymplecticMat_apply_11 (ξ : StateVec 2) :
    design.targetSymplecticMat ξ 1 1 = 0 := by rfl

/-- Immersion mapping `π(ξ) = (ξ₁, 𝒦(ξ₁), ξ₂, 𝒦'(ξ₁) ξ₂)` in `\eqref{pi}`. -/
noncomputable def immersionMap (ξ : StateVec 2) : StateVec 4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
    match i with
    | 0 => ξ 0
    | 1 => design.K_fn (ξ 0)
    | 2 => ξ 1
    | 3 => design.dK_fn (ξ 0) * ξ 1

@[simp]
theorem immersionMap_apply_0 (ξ : StateVec 2) : design.immersionMap ξ 0 = ξ 0 := by rfl

@[simp]
theorem immersionMap_apply_1 (ξ : StateVec 2) :
    design.immersionMap ξ 1 = design.K_fn (ξ 0) := by rfl

@[simp]
theorem immersionMap_apply_2 (ξ : StateVec 2) : design.immersionMap ξ 2 = ξ 1 := by rfl

@[simp]
theorem immersionMap_apply_3 (ξ : StateVec 2) :
    design.immersionMap ξ 3 = design.dK_fn (ξ 0) * ξ 1 := by rfl

/-- Implicit manifold mapping `φ(x) = (x₂ - 𝒦(x₁), x₄ - 𝒦'(x₁) x₃)` in `\eqref{phi}`. -/
noncomputable def manifoldMap (x : StateVec 4) : StateVec 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i =>
    match i with
    | 0 => x 1 - design.K_fn (x 0)
    | 1 => x 3 - design.dK_fn (x 0) * x 2

@[simp]
theorem manifoldMap_apply_0 (x : StateVec 4) :
    design.manifoldMap x 0 = x 1 - design.K_fn (x 0) := by rfl

@[simp]
theorem manifoldMap_apply_1 (x : StateVec 4) :
    design.manifoldMap x 1 = x 3 - design.dK_fn (x 0) * x 2 := by rfl

/-- Boundary invariance control `c(π(ξ))` in `\eqref{controlc}` (lines 666–668). -/
noncomputable def immersionBoundaryControl (ξ : StateVec 2) : ℝ :=
  -(1 / design.s_fn (ξ 0)) *
    (design.dK_fn (ξ 0) * (sys.c_bar_u (ξ 0) * (design.dK_fn (ξ 0)) ^ 2 + sys.c_a (ξ 0)) *
        (ξ 1) ^ 2 +
      design.dK_fn (ξ 0) * sys.gradU_V (ξ 0) (design.K_fn (ξ 0)) -
      sys.m_uu (ξ 0) * design.d2K_fn (ξ 0) * (ξ 1) ^ 2)

theorem immersionBoundaryControl_def (ξ : StateVec 2) :
    design.immersionBoundaryControl ξ =
      -(1 / design.s_fn (ξ 0)) *
        (design.dK_fn (ξ 0) * (sys.c_bar_u (ξ 0) * (design.dK_fn (ξ 0)) ^ 2 + sys.c_a (ξ 0)) *
            (ξ 1) ^ 2 +
          design.dK_fn (ξ 0) * sys.gradU_V (ξ 0) (design.K_fn (ξ 0)) -
          sys.m_uu (ξ 0) * design.d2K_fn (ξ 0) * (ξ 1) ^ 2) := by rfl

/-- Augmented control law `v(x, z)` in `\eqref{controlv}` (lines 706–707). -/
noncomputable def augmentedControl (γ₁ γ₂ : ℝ) (x : StateVec 4) (z : StateVec 2) : ℝ :=
  (-design.dK_fn (x 0) * (sys.c_bar_u (x 0) * (x 3) ^ 2 + sys.c_a (x 0) * (x 2) ^ 2) -
    design.dK_fn (x 0) * sys.gradU_V (x 0) (x 1) +
    sys.m_uu (x 0) * design.d2K_fn (x 0) * (x 2) ^ 2) / design.s_fn (x 0) -
    (sys.m_uu (x 0) * (γ₁ * z 0 + γ₂ * z 1)) / design.s_fn (x 0)

theorem augmentedControl_def (γ₁ γ₂ : ℝ) (x : StateVec 4) (z : StateVec 2) :
    design.augmentedControl γ₁ γ₂ x z =
      (-design.dK_fn (x 0) * (sys.c_bar_u (x 0) * (x 3) ^ 2 + sys.c_a (x 0) * (x 2) ^ 2) -
        design.dK_fn (x 0) * sys.gradU_V (x 0) (x 1) +
        sys.m_uu (x 0) * design.d2K_fn (x 0) * (x 2) ^ 2) / design.s_fn (x 0) -
        (sys.m_uu (x 0) * (γ₁ * z 0 + γ₂ * z 1)) / design.s_fn (x 0) := by rfl

/-- Analytic orbital-stabilizing controller `u(x)` in `\eqref{controlu}` (lines 553–557). -/
noncomputable def orbitalController (γ₁ γ₂ : ℝ) (x : StateVec 4) : ℝ :=
  -((design.dK_fn (x 0) * ((x 3) ^ 2 * sys.c_bar_u (x 0) + (x 2) ^ 2 * sys.c_a (x 0)) -
      sys.m_uu (x 0) * design.d2K_fn (x 0) * (x 2) ^ 2) / design.s_fn (x 0)) -
    (design.dK_fn (x 0) * sys.gradU_V (x 0) (x 1) +
      sys.m_uu (x 0) * (γ₁ * (design.manifoldMap x 0) + γ₂ * (design.manifoldMap x 1))) /
      design.s_fn (x 0)

theorem orbitalController_def (γ₁ γ₂ : ℝ) (x : StateVec 4) :
    design.orbitalController γ₁ γ₂ x =
      -((design.dK_fn (x 0) * ((x 3) ^ 2 * sys.c_bar_u (x 0) + (x 2) ^ 2 * sys.c_a (x 0)) -
          sys.m_uu (x 0) * design.d2K_fn (x 0) * (x 2) ^ 2) / design.s_fn (x 0)) -
        (design.dK_fn (x 0) * sys.gradU_V (x 0) (x 1) +
          sys.m_uu (x 0) * (γ₁ * (design.manifoldMap x 0) + γ₂ * (design.manifoldMap x 1))) /
          design.s_fn (x 0) := by rfl

/-- Closed-loop 4D vector field `f(x) + g(x) u(x)` under `\eqref{controlu}`. -/
noncomputable def closedLoopField (γ₁ γ₂ : ℝ) (x : StateVec 4) : StateVec 4 :=
  sys.preFeedbackDrift x + design.orbitalController γ₁ γ₂ x • sys.preFeedbackInputVec x

theorem closedLoopField_def (γ₁ γ₂ : ℝ) (x : StateVec 4) :
    design.closedLoopField γ₁ γ₂ x =
      sys.preFeedbackDrift x +
        design.orbitalController γ₁ γ₂ x • sys.preFeedbackInputVec x := by rfl

/-- First perturbation coefficient `ε₁(x, z)` in `\eqref{dot_Hx}` (line 797). -/
noncomputable def energyPerturbEps1 (x : StateVec 4) (z : StateVec 2) : ℝ :=
  -2 * (sys.c_bar_u (x 0) * design.dK_fn (x 0) * z 1 * design.m_fn (x 0)) / design.s_fn (x 0)

theorem energyPerturbEps1_def (x : StateVec 4) (z : StateVec 2) :
    design.energyPerturbEps1 x z =
      -2 * (sys.c_bar_u (x 0) * design.dK_fn (x 0) * z 1 * design.m_fn (x 0)) /
        design.s_fn (x 0) := by rfl

/-- Second perturbation coefficient `ε₂(x, z)` in `\eqref{dot_Hx}` (lines 801–807). -/
noncomputable def energyPerturbEps2 (γ₁ γ₂ : ℝ) (x : StateVec 4) (z : StateVec 2) : ℝ :=
  ((sys.gradU_V (x 0) (design.K_fn (x 0)) - sys.gradU_V (x 0) (design.K_fn (x 0) + z 0)) /
      design.s_fn (x 0)) * design.m_fn (x 0) -
    (sys.c_bar_u (x 0) * (z 1) ^ 2 * design.m_fn (x 0)) / design.s_fn (x 0) +
    (design.m_fn (x 0) / design.s_fn (x 0)) * sys.m_au (x 0) * (γ₁ * z 0 + γ₂ * z 1)

theorem energyPerturbEps2_def (γ₁ γ₂ : ℝ) (x : StateVec 4) (z : StateVec 2) :
    design.energyPerturbEps2 γ₁ γ₂ x z =
      ((sys.gradU_V (x 0) (design.K_fn (x 0)) - sys.gradU_V (x 0) (design.K_fn (x 0) + z 0)) /
          design.s_fn (x 0)) * design.m_fn (x 0) -
        (sys.c_bar_u (x 0) * (z 1) ^ 2 * design.m_fn (x 0)) / design.s_fn (x 0) +
        (design.m_fn (x 0) / design.s_fn (x 0)) * sys.m_au (x 0) * (γ₁ * z 0 + γ₂ * z 1) := by rfl

end IIOrbitalDesign

end OrbitalDesign

section BenchmarkParams

/-- Physical parameters `(𝒥, a₁, a₂, a₃)` of the Furuta pendulum (Section 5.1). -/
structure FurutaParams where
  /-- Moment of inertia `𝒥 > 0` of the pendulum. -/
  J_pend : ℝ
  /-- Dimensionless coupling constant `a₁ = m r l / 𝒥 > 0`. -/
  a₁ : ℝ
  /-- Dimensionless arm inertia constant `a₂ = (𝒥_a + m r²) / 𝒥 > a₁²`. -/
  a₂ : ℝ
  /-- Gravity constant `a₃ = m g l > 0`. -/
  a₃ : ℝ
  /-- Positivity of `𝒥`. -/
  J_pos : 0 < J_pend
  /-- Positivity of `a₁`. -/
  a₁_pos : 0 < a₁
  /-- Positive-definiteness condition `a₁² < a₂`. -/
  a₂_gt_a₁_sq : a₁ ^ 2 < a₂
  /-- Positivity of `a₃`. -/
  a₃_pos : 0 < a₃

/-- Physical lumped parameters `(c₁, c₂, c₃, c₄, c₅, g)` of the Pendubot (Section 5.2). -/
structure PendubotParams where
  /-- Lumped inertia constant `c₁ = m₁ l_{c1}² + m₂ l₁² + I₁ > 0`. -/
  c₁ : ℝ
  /-- Lumped inertia constant `c₂ = m₂ l_{c2}² + I₂ > 0`. -/
  c₂ : ℝ
  /-- Lumped coupling constant `c₃ = m₂ l₁ l_{c2} > 0`. -/
  c₃ : ℝ
  /-- First link gravity moment `c₄ = m₁ l_{c1} + m₂ l₁ > 0`. -/
  c₄ : ℝ
  /-- Second link gravity moment `c₅ = m₂ l_{c2} > 0`. -/
  c₅ : ℝ
  /-- Gravitational acceleration `g > 0`. -/
  g : ℝ
  /-- Positivity of `c₁`. -/
  c₁_pos : 0 < c₁
  /-- Positivity of `c₂`. -/
  c₂_pos : 0 < c₂
  /-- Positivity of `c₃`. -/
  c₃_pos : 0 < c₃
  /-- Positivity of `c₄`. -/
  c₄_pos : 0 < c₄
  /-- Positivity of `c₅`. -/
  c₅_pos : 0 < c₅
  /-- Positivity of `g`. -/
  g_pos : 0 < g
  /-- Positive-definiteness of `M(q_u)`: `c₃² < c₁ c₂`. -/
  det_pos : c₃ ^ 2 < c₁ * c₂
  /-- Positivity of the `k₂ = -1` shaping function `𝔰(x₁) = 2 c₂ + c₃ cos(x₁)`: `c₃ < 2 c₂`. -/
  s_neg_one_pos : c₃ < 2 * c₂

end BenchmarkParams

end Papers.arxiv_2109_06724
