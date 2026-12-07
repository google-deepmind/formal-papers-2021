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

import Mathlib.Analysis.Calculus.Deriv.Comp
public import Papers.arxiv_2109_06724.Defs
public import Papers.arxiv_2109_06724.EnergyDecayComparison
public import Papers.arxiv_2109_06724.TargetPotentialWell

/-!
# Multi-DOF Underactuated Mechanical Extension

Formalizes the extension to `(d + 1)`-DOF mechanical systems (`q_u ∈ ℝ`, `q_a ∈ ℝ^d`) with
underactuation degree one from Section 2 (Footnote 2, line 383) and Section 4 (Discussion **D2**,
lines 895–900) of Romero and Yi (`arXiv:2109.06724v2`) under standard Lean axioms.

## Main declarations

- `outerVecMat`, `mulVecState_outerVecMat`: rank-one outer-product matrix `v vᵀ` on `StateVec d`.
- `UnderactuatedNDOFSystem`: `(d + 1)`-DOF Euler-Lagrange system with `q_u ∈ ℝ`, `q_a ∈ StateVec d`,
  `m_{uu}(q_u) > 0`, symmetric `m_{aa}(q_u)`, and positive-definite `d × d` Schur complement.
- `UnderactuatedNDOFSystem.collocatedPreFeedback`,
  `UnderactuatedNDOFSystem.ndof_collocated_preFeedback_iff`: equivalence between `(d + 1)`-DOF
  Euler-Lagrange equations under collocated pre-feedback and the partially linearized normal form.
- `ndofCanonicalShapingDeriv`, `ndofCanonicalShapingDeriv_matching`: explicit analytic vector
  solution `𝒦'(x₁) = ((𝔰(x₁) - m_{uu}(x₁)) / ‖m_{au}(x₁)‖²) m_{au}(x₁)` of the matching identity
  `m_{uu}(x₁) + ⟨m_{au}(x₁), 𝒦'(x₁)⟩ = 𝔰(x₁)` whenever `m_{au}(x₁) ≠ 0` (Discussion **D2**).
- `ndofOrbitalController`, `NDOFTrajectory`, `IsNDOFClosedLoopTrajectory`,
  `ndofImmersionTrajectory`, `UnderactuatedNDOFSystem.ndof_offManifold_dynamics`,
  `ndof_lift_periodic_orbit`, `ndof_closedLoop_energy_bound_Icc`,
  `ndof_closedLoop_orbital_stabilization`: full `(d + 1)`-DOF closed-loop trajectories,
  periodic-orbit lifting onto `ℳ`, exponential manifold convergence `z(t) → 0`, and uniform
  full-state boundedness.

## Source correspondence

- Section 2 (`\label{sec3}`, Footnote 2, line 383) and Section 4 (`\label{sec:discussion}`,
  Discussion **D2**, lines 895–900) of `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology
open scoped Matrix

/-- Rank-one outer-product matrix `v vᵀ` on `StateVec d`. -/
def outerVecMat {d : ℕ} (v : StateVec d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ v i * v j

@[simp] theorem outerVecMat_apply {d : ℕ} (v : StateVec d) (i j : Fin d) :
    outerVecMat v i j = v i * v j := by rfl

theorem outerVecMat_def {d : ℕ} (v : StateVec d) :
    outerVecMat v = Matrix.of fun i j ↦ v i * v j := by rfl

@[simp] theorem mulVecState_outerVecMat {d : ℕ} (v u : StateVec d) :
    mulVecState (outerVecMat v) u = inner ℝ v u • v := by
  ext i
  simp only [mulVecState_apply, Matrix.mulVec, dotProduct, outerVecMat_apply, PiLp.smul_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, Finset.sum_mul,
    WithLp.equiv_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Mechanical system with `d` actuated degrees of freedom `q_a ∈ ℝ^d` and one unactuated degree of
freedom `q_u ∈ ℝ` (`n = d + 1` total DOF) with `m_{uu}(q_u) > 0` and positive-definite Schur
complement `R(q_u)`. -/
structure UnderactuatedNDOFSystem (d : ℕ) where
  /-- Unactuated scalar inertia `m_{uu}(q_u) > 0`. -/
  m_uu : ℝ → ℝ
  /-- Off-diagonal inertial coupling vector `m_{au}(q_u) ∈ ℝ^d`. -/
  m_au : ℝ → StateVec d
  /-- Actuated `d × d` inertia block `m_{aa}(q_u)`. -/
  m_aa : ℝ → Matrix (Fin d) (Fin d) ℝ
  /-- Unactuated Coriolis and centrifugal scalar force `C_u(q_u, q̇_u, q̇_a)`. -/
  C_u : ℝ → ℝ → StateVec d → ℝ
  /-- Actuated Coriolis and centrifugal vector force `C_a(q_u, q̇_u, q̇_a) ∈ ℝ^d`. -/
  C_a : ℝ → ℝ → StateVec d → StateVec d
  /-- Potential energy `V(q_u, q_a)`. -/
  V_pot : ℝ → StateVec d → ℝ
  /-- Unactuated potential gradient `∇_u V(q_u, q_a) ∈ ℝ`. -/
  gradU_V : ℝ → StateVec d → ℝ
  /-- Actuated potential gradient `∇_a V(q_u, q_a) ∈ ℝ^d`. -/
  gradA_V : ℝ → StateVec d → StateVec d
  /-- Positivity of `m_{uu}(q_u)`. -/
  m_uu_pos : ∀ q_u : ℝ, 0 < m_uu q_u
  /-- Symmetry of `m_{aa}(q_u)`. -/
  m_aa_isSymm : ∀ q_u : ℝ, (m_aa q_u).IsSymm
  /-- Positive definiteness of `m_{aa}(q_u) - m_{au}(q_u) m_{au}(q_u)ᵀ / m_{uu}(q_u)`. -/
  schur_posDef : ∀ q_u : ℝ, (m_aa q_u - (1 / m_uu q_u) • outerVecMat (m_au q_u)).PosDef
  /-- Partial derivative coupling `∂V / ∂q_u = gradU_V`. -/
  hasDerivAt_V_u : ∀ q_u : ℝ, ∀ q_a : StateVec d,
    HasDerivAt (fun x ↦ V_pot x q_a) (gradU_V q_u q_a) q_u
  /-- Fréchet gradient coupling `∇_{q_a} V = gradA_V`. -/
  hasFDerivAt_V_a : ∀ q_u : ℝ, ∀ q_a : StateVec d,
    HasFDerivAt (V_pot q_u) (innerSL ℝ (gradA_V q_u q_a)) q_a

namespace UnderactuatedNDOFSystem

variable {d : ℕ} (sys : UnderactuatedNDOFSystem d)

/-- `d × d` Schur complement `R(q_u) := m_{aa}(q_u) - (1 / m_{uu}(q_u)) m_{au}(q_u) m_{au}(q_u)ᵀ`.
-/
noncomputable def schurComplementMat (q_u : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  sys.m_aa q_u - (1 / sys.m_uu q_u) • outerVecMat (sys.m_au q_u)

theorem schurComplementMat_def (q_u : ℝ) :
    sys.schurComplementMat q_u =
      sys.m_aa q_u - (1 / sys.m_uu q_u) • outerVecMat (sys.m_au q_u) := by rfl

/-- Collocated partial feedback linearizing torque `τ ∈ ℝ^d` for the `(d + 1)`-DOF system. -/
noncomputable def collocatedPreFeedback (q_u : ℝ) (q_a : StateVec d) (dq_u : ℝ)
    (dq_a u : StateVec d) : StateVec d :=
  mulVecState (sys.schurComplementMat q_u) u + sys.C_a q_u dq_u dq_a + sys.gradA_V q_u q_a -
    ((sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a) / sys.m_uu q_u) • sys.m_au q_u

theorem collocatedPreFeedback_def (q_u : ℝ) (q_a : StateVec d) (dq_u : ℝ)
    (dq_a u : StateVec d) :
    sys.collocatedPreFeedback q_u q_a dq_u dq_a u =
      mulVecState (sys.schurComplementMat q_u) u + sys.C_a q_u dq_u dq_a + sys.gradA_V q_u q_a -
        ((sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a) / sys.m_uu q_u) • sys.m_au q_u := by rfl

/-- Full `(d + 1)`-DOF Euler-Lagrange equations with block inertia `M(q_u)`. -/
def SatisfiesNDOFEulerLagrange (q_u : ℝ) (q_a : StateVec d) (dq_u : ℝ) (dq_a : StateVec d)
    (ddq_u : ℝ) (ddq_a τ : StateVec d) : Prop :=
  sys.m_uu q_u * ddq_u + inner ℝ (sys.m_au q_u) ddq_a + sys.C_u q_u dq_u dq_a +
      sys.gradU_V q_u q_a = 0 ∧
    ddq_u • sys.m_au q_u + mulVecState (sys.m_aa q_u) ddq_a + sys.C_a q_u dq_u dq_a +
      sys.gradA_V q_u q_a = τ

@[simp] theorem satisfiesNDOFEulerLagrange_iff (q_u : ℝ) (q_a : StateVec d) (dq_u : ℝ)
    (dq_a : StateVec d) (ddq_u : ℝ) (ddq_a τ : StateVec d) :
    sys.SatisfiesNDOFEulerLagrange q_u q_a dq_u dq_a ddq_u ddq_a τ ↔
      sys.m_uu q_u * ddq_u + inner ℝ (sys.m_au q_u) ddq_a + sys.C_u q_u dq_u dq_a +
          sys.gradU_V q_u q_a = 0 ∧
        ddq_u • sys.m_au q_u + mulVecState (sys.m_aa q_u) ddq_a + sys.C_a q_u dq_u dq_a +
          sys.gradA_V q_u q_a = τ := Iff.rfl

/-- Partially feedback-linearized `(d + 1)`-DOF normal form (`q̈_a = u` and scalar unactuated row).
-/
def SatisfiesNDOFPreFeedback (q_u : ℝ) (q_a : StateVec d) (dq_u : ℝ) (dq_a : StateVec d)
    (ddq_u : ℝ) (ddq_a u : StateVec d) : Prop :=
  ddq_a = u ∧ sys.m_uu q_u * ddq_u + sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a =
    -inner ℝ (sys.m_au q_u) u

@[simp] theorem satisfiesNDOFPreFeedback_iff (q_u : ℝ) (q_a : StateVec d) (dq_u : ℝ)
    (dq_a : StateVec d) (ddq_u : ℝ) (ddq_a u : StateVec d) :
    sys.SatisfiesNDOFPreFeedback q_u q_a dq_u dq_a ddq_u ddq_a u ↔
      ddq_a = u ∧ sys.m_uu q_u * ddq_u + sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a =
        -inner ℝ (sys.m_au q_u) u := Iff.rfl

private lemma mulVecState_posDef_eq_zero {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef)
    {z : StateVec d} (hz : mulVecState R z = 0) : z = 0 := by
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, z i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by ext i; exact hall i)
  let v : Fin d →₀ ℝ := Finsupp.onFinset Finset.univ (fun i ↦ z i) (fun _ _ ↦ Finset.mem_univ _)
  have hv_ne : v ≠ 0 := fun hv0 ↦ hi₀ (by
    simpa [v] using congrArg (fun f : Fin d →₀ ℝ ↦ f i₀) hv0)
  have hpos := hR.2 hv_ne
  have hsum_zero : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * R i j * xj) = 0 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finsupp.sum_fintype, mul_zero, implies_true, star_trivial, v, Finsupp.onFinset_apply]
    have hrow : ∀ i : Fin d, (∑ x : Fin d, z i * R i x * z x) = z i * mulVecState R z i := by
      intro i; rw [mulVecState_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [WithLp.equiv_apply]; ring
    simp_rw [hrow, hz, PiLp.zero_apply, mul_zero, Finset.sum_const_zero]
  linarith

/-- Exact equivalence between `(d + 1)`-DOF Euler-Lagrange equations under `collocatedPreFeedback`
and `SatisfiesNDOFPreFeedback`. -/
theorem ndof_collocated_preFeedback_iff (q_u : ℝ) (q_a : StateVec d) (dq_u : ℝ)
    (dq_a : StateVec d) (ddq_u : ℝ) (ddq_a u : StateVec d) :
    sys.SatisfiesNDOFEulerLagrange q_u q_a dq_u dq_a ddq_u ddq_a
        (sys.collocatedPreFeedback q_u q_a dq_u dq_a u) ↔
      sys.SatisfiesNDOFPreFeedback q_u q_a dq_u dq_a ddq_u ddq_a u := by
  have hmu : sys.m_uu q_u ≠ 0 := (sys.m_uu_pos q_u).ne'
  have hsub_mat : ∀ w : StateVec d, mulVecState (sys.schurComplementMat q_u) w =
      mulVecState (sys.m_aa q_u) w -
        (inner ℝ (sys.m_au q_u) w / sys.m_uu q_u) • sys.m_au q_u := fun w ↦ by
    ext i
    have houter := congrArg (fun v : StateVec d ↦ v i) (mulVecState_outerVecMat (sys.m_au q_u) w)
    simp only [mulVecState_apply, PiLp.smul_apply, smul_eq_mul] at houter
    simp only [schurComplementMat_def, mulVecState_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply, houter]; ring
  rw [satisfiesNDOFEulerLagrange_iff, satisfiesNDOFPreFeedback_iff]; constructor
  · rintro ⟨heq1, heq2⟩
    have hddq_u : ddq_u = -(inner ℝ (sys.m_au q_u) ddq_a + sys.C_u q_u dq_u dq_a +
        sys.gradU_V q_u q_a) / sys.m_uu q_u := eq_div_of_mul_eq hmu (by linarith)
    have hschur_eq : mulVecState (sys.schurComplementMat q_u) (ddq_a - u) = 0 := by
      rw [sub_eq_add_neg, mulVecState_add, mulVecState_neg]; rw [collocatedPreFeedback_def] at heq2
      have h1 : ddq_u • sys.m_au q_u + mulVecState (sys.m_aa q_u) ddq_a =
          mulVecState (sys.schurComplementMat q_u) ddq_a -
            ((sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a) / sys.m_uu q_u) • sys.m_au q_u := by
        rw [hsub_mat ddq_a, hddq_u]; ext i; simp; ring
      ext i
      have hi := congrArg (fun w : StateVec d ↦ w i) heq2
      have h1i := congrArg (fun w : StateVec d ↦ w i) h1
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] at hi h1i ⊢
      linarith
    have hddq_a := sub_eq_zero.mp (mulVecState_posDef_eq_zero (sys.schur_posDef q_u) hschur_eq)
    exact ⟨hddq_a, by rw [hddq_a] at heq1; linarith⟩
  · rintro ⟨hddq_a, heq1⟩; rw [hddq_a]; refine ⟨by linarith, ?_⟩
    have hddq_u : ddq_u = -(inner ℝ (sys.m_au q_u) u + sys.C_u q_u dq_u dq_a +
        sys.gradU_V q_u q_a) / sys.m_uu q_u := eq_div_of_mul_eq hmu (by linarith)
    rw [collocatedPreFeedback_def, hsub_mat u, hddq_u]; ext i; simp; ring

end UnderactuatedNDOFSystem

/-- Explicit analytic vector shaping derivative `𝒦'(x₁) ∈ ℝ^d` solving the `(d + 1)`-DOF matching
condition `m_{uu}(x₁) + ⟨m_{au}(x₁), 𝒦'(x₁)⟩ = 𝔰(x₁)` whenever `m_{au}(x₁) ≠ 0`. -/
noncomputable def ndofCanonicalShapingDeriv {d : ℕ} (m_uu s_fn : ℝ → ℝ)
    (m_au : ℝ → StateVec d) (x₁ : ℝ) : StateVec d :=
  ((s_fn x₁ - m_uu x₁) / ‖m_au x₁‖ ^ 2) • m_au x₁

/-- Verification that `ndofCanonicalShapingDeriv` solves
`m_{uu}(x₁) + ⟨m_{au}(x₁), 𝒦'(x₁)⟩ = 𝔰(x₁)` whenever `m_{au}(x₁) ≠ 0`. -/
theorem ndofCanonicalShapingDeriv_matching {d : ℕ} (m_uu s_fn : ℝ → ℝ)
    (m_au : ℝ → StateVec d) {x₁ : ℝ} (hmau : m_au x₁ ≠ 0) :
    m_uu x₁ + inner ℝ (m_au x₁) (ndofCanonicalShapingDeriv m_uu s_fn m_au x₁) = s_fn x₁ := by
  have hnorm : ‖m_au x₁‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hmau)).ne'
  rw [ndofCanonicalShapingDeriv, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hnorm]; ring

/-- Sherman-Morrison vector I&I orbital-stabilizing controller `u ∈ ℝ^d` for a `(d + 1)`-DOF
underactuated mechanical system. -/
noncomputable def ndofOrbitalController {d : ℕ} (sys : UnderactuatedNDOFSystem d)
    (s_fn : ℝ → ℝ) (dK_fn d2K_fn : ℝ → StateVec d) (γ₁ γ₂ : ℝ)
    (q_u : ℝ) (q_a : StateVec d) (dq_u : ℝ) (dq_a z dz : StateVec d) : StateVec d :=
  -(((sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a) / s_fn q_u) • dK_fn q_u) +
    (dq_u ^ 2) • (d2K_fn q_u - (inner ℝ (sys.m_au q_u) (d2K_fn q_u) / s_fn q_u) • dK_fn q_u) -
    (γ₁ • z + γ₂ • dz) +
    (inner ℝ (sys.m_au q_u) (γ₁ • z + γ₂ • dz) / s_fn q_u) • dK_fn q_u

theorem ndofOrbitalController_def {d : ℕ} (sys : UnderactuatedNDOFSystem d)
    (s_fn : ℝ → ℝ) (dK_fn d2K_fn : ℝ → StateVec d) (γ₁ γ₂ : ℝ)
    (q_u : ℝ) (q_a : StateVec d) (dq_u : ℝ) (dq_a z dz : StateVec d) :
    ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂ q_u q_a dq_u dq_a z dz =
      -(((sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a) / s_fn q_u) • dK_fn q_u) +
        (dq_u ^ 2) • (d2K_fn q_u - (inner ℝ (sys.m_au q_u) (d2K_fn q_u) / s_fn q_u) • dK_fn q_u) -
        (γ₁ • z + γ₂ • dz) +
        (inner ℝ (sys.m_au q_u) (γ₁ • z + γ₂ • dz) / s_fn q_u) • dK_fn q_u := by rfl

/-- Closed-loop `(d + 1)`-DOF mechanical trajectory in coordinates
`(q_u, q_a, dq_u, dq_a) : ℝ × StateVec d × ℝ × StateVec d`. -/
structure NDOFTrajectory (d : ℕ) where
  /-- Unactuated position trajectory `q_u(t) ∈ ℝ`. -/
  q_u : ℝ → ℝ
  /-- Actuated position trajectory `q_a(t) ∈ ℝ^d`. -/
  q_a : ℝ → StateVec d
  /-- Unactuated velocity trajectory `q̇_u(t) ∈ ℝ`. -/
  dq_u : ℝ → ℝ
  /-- Actuated velocity trajectory `q̇_a(t) ∈ ℝ^d`. -/
  dq_a : ℝ → StateVec d

/-- Closed-loop ODE trajectory predicate for the partially linearized `(d + 1)`-DOF system under
`ndofOrbitalController`: `(q_u, q_a, dq_u, dq_a)` solves `q̇ = dq`,
`m_{uu} q̈_u + C_u + ∇_u V = -⟨m_{au}, u⟩`, and `q̈_a = u`. -/
def IsNDOFClosedLoopTrajectory {d : ℕ} (sys : UnderactuatedNDOFSystem d)
    (s_fn : ℝ → ℝ) (K_fn dK_fn d2K_fn : ℝ → StateVec d) (γ₁ γ₂ : ℝ)
    (tr : NDOFTrajectory d) : Prop :=
  ∀ t ≥ 0,
    HasDerivAt tr.q_u (tr.dq_u t) t ∧
    HasDerivAt tr.q_a (tr.dq_a t) t ∧
    HasDerivAt tr.dq_u
      (-(sys.C_u (tr.q_u t) (tr.dq_u t) (tr.dq_a t) +
          sys.gradU_V (tr.q_u t) (tr.q_a t) +
          inner ℝ (sys.m_au (tr.q_u t))
            (ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂
              (tr.q_u t) (tr.q_a t) (tr.dq_u t) (tr.dq_a t)
              (tr.q_a t - K_fn (tr.q_u t)) (tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t)))) /
        sys.m_uu (tr.q_u t)) t ∧
    HasDerivAt tr.dq_a
      (ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂
        (tr.q_u t) (tr.q_a t) (tr.dq_u t) (tr.dq_a t)
        (tr.q_a t - K_fn (tr.q_u t)) (tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t))) t

@[simp] theorem isNDOFClosedLoopTrajectory_iff {d : ℕ} (sys : UnderactuatedNDOFSystem d)
    (s_fn : ℝ → ℝ) (K_fn dK_fn d2K_fn : ℝ → StateVec d) (γ₁ γ₂ : ℝ)
    (tr : NDOFTrajectory d) :
    IsNDOFClosedLoopTrajectory sys s_fn K_fn dK_fn d2K_fn γ₁ γ₂ tr ↔
      ∀ t ≥ 0,
        HasDerivAt tr.q_u (tr.dq_u t) t ∧
        HasDerivAt tr.q_a (tr.dq_a t) t ∧
        HasDerivAt tr.dq_u
          (-(sys.C_u (tr.q_u t) (tr.dq_u t) (tr.dq_a t) +
              sys.gradU_V (tr.q_u t) (tr.q_a t) +
              inner ℝ (sys.m_au (tr.q_u t))
                (ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂
                  (tr.q_u t) (tr.q_a t) (tr.dq_u t) (tr.dq_a t)
                  (tr.q_a t - K_fn (tr.q_u t))
                  (tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t)))) /
            sys.m_uu (tr.q_u t)) t ∧
        HasDerivAt tr.dq_a
          (ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂
            (tr.q_u t) (tr.q_a t) (tr.dq_u t) (tr.dq_a t)
            (tr.q_a t - K_fn (tr.q_u t)) (tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t))) t :=
  Iff.rfl

/-- Immersed target manifold map `π(ξ) = (ξ₁, 𝒦(ξ₁), ξ₂, ξ₂ 𝒦'(ξ₁))` for `(d + 1)`-DOF systems. -/
def ndofImmersionTrajectory {d : ℕ} (K_fn dK_fn : ℝ → StateVec d) (X : ℝ → StateVec 2) :
    NDOFTrajectory d :=
  ⟨fun t ↦ X t 0, fun t ↦ K_fn (X t 0), fun t ↦ X t 1, fun t ↦ X t 1 • dK_fn (X t 0)⟩

@[simp] theorem ndofImmersionTrajectory_q_u {d : ℕ} (K_fn dK_fn : ℝ → StateVec d)
    (X : ℝ → StateVec 2) (t : ℝ) :
    (ndofImmersionTrajectory K_fn dK_fn X).q_u t = X t 0 := by rfl

@[simp] theorem ndofImmersionTrajectory_q_a {d : ℕ} (K_fn dK_fn : ℝ → StateVec d)
    (X : ℝ → StateVec 2) (t : ℝ) :
    (ndofImmersionTrajectory K_fn dK_fn X).q_a t = K_fn (X t 0) := by rfl

@[simp] theorem ndofImmersionTrajectory_dq_u {d : ℕ} (K_fn dK_fn : ℝ → StateVec d)
    (X : ℝ → StateVec 2) (t : ℝ) :
    (ndofImmersionTrajectory K_fn dK_fn X).dq_u t = X t 1 := by rfl

@[simp] theorem ndofImmersionTrajectory_dq_a {d : ℕ} (K_fn dK_fn : ℝ → StateVec d)
    (X : ℝ → StateVec 2) (t : ℝ) :
    (ndofImmersionTrajectory K_fn dK_fn X).dq_a t = X t 1 • dK_fn (X t 0) := by rfl

/-- Vector I&I reduction for `(d + 1)`-DOF systems: under `u = ndofOrbitalController`, the
off-manifold error `z = q_a - 𝒦(q_u) ∈ ℝ^d` obeys `z̈ = -γ₁ z - γ₂ ż`, and on `z = 0, ż = 0` with
quadratic Coriolis structure `C_u`, the unactuated dynamics reduces to the 1-DOF target form. -/
theorem UnderactuatedNDOFSystem.ndof_offManifold_dynamics {d : ℕ}
    (sys : UnderactuatedNDOFSystem d) {s_fn : ℝ → ℝ} {K_fn dK_fn d2K_fn : ℝ → StateVec d}
    {γ₁ γ₂ q_u dq_u ddq_u : ℝ} {q_a dq_a ddq_a : StateVec d}
    (hs_ne : s_fn q_u ≠ 0)
    (hmatch : s_fn q_u = sys.m_uu q_u + inner ℝ (sys.m_au q_u) (dK_fn q_u))
    (hpre : sys.SatisfiesNDOFPreFeedback q_u q_a dq_u dq_a ddq_u ddq_a
      (ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂ q_u q_a dq_u dq_a
        (q_a - K_fn q_u) (dq_a - dq_u • dK_fn q_u))) :
    let z := q_a - K_fn q_u
    let dz := dq_a - dq_u • dK_fn q_u
    let ddz := ddq_a - (dq_u ^ 2) • d2K_fn q_u - ddq_u • dK_fn q_u
    ddz = -(γ₁ • z) - γ₂ • dz ∧
      (∀ (c_a : ℝ → ℝ) (C_bar_u : ℝ → Matrix (Fin d) (Fin d) ℝ),
        sys.C_u q_u dq_u (dq_u • dK_fn q_u) =
          c_a q_u * dq_u ^ 2 +
            inner ℝ (dq_u • dK_fn q_u) (mulVecState (C_bar_u q_u) (dq_u • dK_fn q_u)) →
        z = 0 → dz = 0 →
        ddq_u = -(sys.gradU_V q_u (K_fn q_u) / s_fn q_u) +
          (-((inner ℝ (dK_fn q_u) (mulVecState (C_bar_u q_u) (dK_fn q_u)) + c_a q_u +
              inner ℝ (sys.m_au q_u) (d2K_fn q_u)) / s_fn q_u)) * dq_u ^ 2) := by
  intro z dz ddz
  have hmu : sys.m_uu q_u ≠ 0 := (sys.m_uu_pos q_u).ne'
  rw [satisfiesNDOFPreFeedback_iff] at hpre; rcases hpre with ⟨hddq_a, hu_row⟩
  set u := ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂ q_u q_a dq_u dq_a z dz
  have hinner_dK : inner ℝ (sys.m_au q_u) (dK_fn q_u) = s_fn q_u - sys.m_uu q_u := by linarith
  have hinner_u : inner ℝ (sys.m_au q_u) u =
      -((sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a) * (s_fn q_u - sys.m_uu q_u) / s_fn q_u) +
      (sys.m_uu q_u / s_fn q_u) * dq_u ^ 2 * inner ℝ (sys.m_au q_u) (d2K_fn q_u) -
      (sys.m_uu q_u / s_fn q_u) * inner ℝ (sys.m_au q_u) (γ₁ • z + γ₂ • dz) := by
    dsimp [u, ndofOrbitalController]
    simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right, hinner_dK]
    field_simp [hs_ne]; ring
  have hddq_u : ddq_u =
      -((sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a) / s_fn q_u) -
      (inner ℝ (sys.m_au q_u) (d2K_fn q_u) / s_fn q_u) * dq_u ^ 2 +
      (inner ℝ (sys.m_au q_u) (γ₁ • z + γ₂ • dz) / s_fn q_u) := by
    apply mul_left_cancel₀ hmu
    have hrow : sys.m_uu q_u * ddq_u =
        -(sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a) - inner ℝ (sys.m_au q_u) u := by linarith
    rw [hrow, hinner_u]; field_simp [hs_ne]; ring
  refine ⟨?_, fun c_a C_bar_u hCu hz0 hdz0 ↦ ?_⟩
  · dsimp [ddz]; rw [hddq_a, hddq_u]; dsimp [u, ndofOrbitalController]; ext i; simp; ring
  · rw [hddq_u, hz0, hdz0, sub_eq_zero.mp hz0, sub_eq_zero.mp hdz0, hCu]
    simp only [smul_zero, add_zero, inner_zero_right, zero_div, mulVecState_smul,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]; field_simp [hs_ne]; ring

private lemma ndof_controller_accel_eq {d : ℕ} (sys : UnderactuatedNDOFSystem d)
    {s_fn : ℝ → ℝ} {K_fn dK_fn d2K_fn : ℝ → StateVec d} {γ₁ γ₂ q_u dq_u : ℝ}
    {q_a dq_a : StateVec d} (hs_ne : s_fn q_u ≠ 0)
    (hmatch : s_fn q_u = sys.m_uu q_u + inner ℝ (sys.m_au q_u) (dK_fn q_u)) :
    let z := q_a - K_fn q_u
    let dz := dq_a - dq_u • dK_fn q_u
    let u := ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂ q_u q_a dq_u dq_a z dz
    let ddq_u := -(sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a +
      inner ℝ (sys.m_au q_u) u) / sys.m_uu q_u
    ddq_u = -(sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a) / s_fn q_u -
        (inner ℝ (sys.m_au q_u) (d2K_fn q_u) / s_fn q_u) * dq_u ^ 2 +
        inner ℝ (sys.m_au q_u) (γ₁ • z + γ₂ • dz) / s_fn q_u ∧
      u - (dq_u ^ 2) • d2K_fn q_u - ddq_u • dK_fn q_u = -(γ₁ • z) - γ₂ • dz := by
  intro z dz u ddq_u
  have hmu : sys.m_uu q_u ≠ 0 := (sys.m_uu_pos q_u).ne'
  have hpre : sys.SatisfiesNDOFPreFeedback q_u q_a dq_u dq_a ddq_u u u := by
    refine ⟨rfl, ?_⟩
    dsimp [ddq_u]
    field_simp [hmu]
    ring
  have hdyn := sys.ndof_offManifold_dynamics hs_ne hmatch hpre
  have hinner_dK : inner ℝ (sys.m_au q_u) (dK_fn q_u) = s_fn q_u - sys.m_uu q_u := by linarith
  have hinner_u : inner ℝ (sys.m_au q_u) u =
      -((sys.C_u q_u dq_u dq_a + sys.gradU_V q_u q_a) * (s_fn q_u - sys.m_uu q_u) / s_fn q_u) +
      (sys.m_uu q_u / s_fn q_u) * dq_u ^ 2 * inner ℝ (sys.m_au q_u) (d2K_fn q_u) -
      (sys.m_uu q_u / s_fn q_u) * inner ℝ (sys.m_au q_u) (γ₁ • z + γ₂ • dz) := by
    dsimp [u, ndofOrbitalController]
    simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right, hinner_dK]
    field_simp [hs_ne]; ring
  refine ⟨?_, hdyn.1⟩
  dsimp [ddq_u]
  rw [hinner_u]
  field_simp [hmu, hs_ne]
  ring

/-- Lifting any non-trivial periodic orbit `X` of the 1-DOF target system `conservativeTargetVF ρ β`
along `π(ξ) = (ξ₁, 𝒦(ξ₁), ξ₂, ξ₂ 𝒦'(ξ₁))` produces a non-trivial `T`-periodic closed-loop
trajectory of the `(d + 1)`-DOF system lying identically on `ℳ = {z = 0, ż = 0}`
(**D2**, **Y1–Y3**). -/
theorem ndof_lift_periodic_orbit {d : ℕ} (sys : UnderactuatedNDOFSystem d)
    {dom : Set ℝ} {s_fn rho beta : ℝ → ℝ} {K_fn dK_fn d2K_fn : ℝ → StateVec d}
    {c_a : ℝ → ℝ} {C_bar_u : ℝ → Matrix (Fin d) (Fin d) ℝ} (γ₁ γ₂ : ℝ)
    (hs_ne : ∀ x₁ ∈ dom, s_fn x₁ ≠ 0)
    (hmatch : ∀ x₁ ∈ dom, s_fn x₁ = sys.m_uu x₁ + inner ℝ (sys.m_au x₁) (dK_fn x₁))
    (hK : ∀ x₁ ∈ dom, HasDerivAt K_fn (dK_fn x₁) x₁)
    (hdK : ∀ x₁ ∈ dom, HasDerivAt dK_fn (d2K_fn x₁) x₁)
    (hCu : ∀ x₁ dq_u : ℝ, sys.C_u x₁ dq_u (dq_u • dK_fn x₁) =
      c_a x₁ * dq_u ^ 2 +
        inner ℝ (dq_u • dK_fn x₁) (mulVecState (C_bar_u x₁) (dq_u • dK_fn x₁)))
    (hρ : ∀ x₁ ∈ dom, rho x₁ = -(sys.gradU_V x₁ (K_fn x₁) / s_fn x₁))
    (hβ : ∀ x₁ ∈ dom, beta x₁ =
      -((inner ℝ (dK_fn x₁) (mulVecState (C_bar_u x₁) (dK_fn x₁)) + c_a x₁ +
        inner ℝ (sys.m_au x₁) (d2K_fn x₁)) / s_fn x₁))
    {X : ℝ → StateVec 2} {T : ℝ}
    (hX_dom : ∀ t : ℝ, X t 0 ∈ dom)
    (hX_per : IsNonTrivialPeriodicOrbit (conservativeTargetVF rho beta) X T) :
    let tr := ndofImmersionTrajectory K_fn dK_fn X
    0 < T ∧
      (∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ (tr.q_u t₁ ≠ tr.q_u t₂ ∨ tr.dq_u t₁ ≠ tr.dq_u t₂)) ∧
      (∀ t ≥ 0, tr.q_u (t + T) = tr.q_u t ∧ tr.q_a (t + T) = tr.q_a t ∧
        tr.dq_u (t + T) = tr.dq_u t ∧ tr.dq_a (t + T) = tr.dq_a t) ∧
      IsNDOFClosedLoopTrajectory sys s_fn K_fn dK_fn d2K_fn γ₁ γ₂ tr ∧
      (∀ t : ℝ, tr.q_a t - K_fn (tr.q_u t) = 0 ∧
        tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t) = 0) := by
  intro tr
  rw [isNonTrivialPeriodicOrbit_iff, isTrajectoryOf_iff] at hX_per
  rcases hX_per with ⟨hT, ⟨t₁, t₂, ht₁, ht₂, hne⟩, hX_ode, hper⟩
  have hne_coord : tr.q_u t₁ ≠ tr.q_u t₂ ∨ tr.dq_u t₁ ≠ tr.dq_u t₂ := by
    by_contra h
    push Not at h
    exact hne (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  refine ⟨hT, ⟨t₁, t₂, ht₁, ht₂, hne_coord⟩, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ↦ ⟨by simp [tr, ndofImmersionTrajectory], by simp [tr, ndofImmersionTrajectory]⟩⟩
  · have ht' := hper t ht
    have h0 : X (t + T) 0 = X t 0 := congrArg (fun v : StateVec 2 ↦ v 0) ht'
    have h1 : X (t + T) 1 = X t 1 := congrArg (fun v : StateVec 2 ↦ v 1) ht'
    refine ⟨h0, by dsimp [tr, ndofImmersionTrajectory]; rw [h0], h1, ?_⟩
    dsimp [tr, ndofImmersionTrajectory]; rw [h0, h1]
  · have hx_comp := hasDerivAt_stateVec_iff.mp (hX_ode t ht)
    have hqu0 : HasDerivAt (fun s ↦ X s 0) (X t 1) t := by
      simpa [conservativeTargetVF_apply_0] using hx_comp 0
    have hqu : HasDerivAt tr.q_u (tr.dq_u t) t := by
      simpa [tr, ndofImmersionTrajectory] using hqu0
    have hdqu0 : HasDerivAt (fun s ↦ X s 1) (rho (X t 0) + beta (X t 0) * (X t 1) ^ 2) t := by
      simpa [conservativeTargetVF_apply_1] using hx_comp 1
    have hdqu : HasDerivAt tr.dq_u (rho (X t 0) + beta (X t 0) * (X t 1) ^ 2) t := by
      simpa [tr, ndofImmersionTrajectory] using hdqu0
    have hqa : HasDerivAt tr.q_a (tr.dq_a t) t := by
      rw [hasDerivAt_stateVec_iff]
      intro i
      have hk_i : HasDerivAt (fun x ↦ K_fn x i) (dK_fn (X t 0) i) (X t 0) :=
        (hasDerivAt_stateVec_iff.mp (hK (X t 0) (hX_dom t))) i
      exact (hk_i.comp t hqu0).congr_deriv (by
        change dK_fn (X t 0) i * X t 1 = tr.dq_a t i
        dsimp [tr, ndofImmersionTrajectory]
        ring)
    have hdqa : HasDerivAt tr.dq_a
        ((rho (X t 0) + beta (X t 0) * (X t 1) ^ 2) • dK_fn (X t 0) +
          (X t 1) • (X t 1 • d2K_fn (X t 0))) t := by
      rw [hasDerivAt_stateVec_iff]
      intro i
      have hdk_i : HasDerivAt (fun x ↦ dK_fn x i) (d2K_fn (X t 0) i) (X t 0) :=
        (hasDerivAt_stateVec_iff.mp (hdK (X t 0) (hX_dom t))) i
      exact (hdqu0.fun_mul (hdk_i.comp t hqu0)).congr_deriv (by
        change (rho (X t 0) + beta (X t 0) * (X t 1) ^ 2) * dK_fn (X t 0) i +
          X t 1 * (d2K_fn (X t 0) i * X t 1) =
          ((rho (X t 0) + beta (X t 0) * (X t 1) ^ 2) • dK_fn (X t 0) +
            (X t 1) • (X t 1 • d2K_fn (X t 0))) i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have hpre_pt : sys.SatisfiesNDOFPreFeedback (tr.q_u t) (tr.q_a t) (tr.dq_u t) (tr.dq_a t)
        (rho (X t 0) + beta (X t 0) * (X t 1) ^ 2)
        ((rho (X t 0) + beta (X t 0) * (X t 1) ^ 2) • dK_fn (X t 0) +
          (X t 1) • (X t 1 • d2K_fn (X t 0)))
        (ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂ (tr.q_u t) (tr.q_a t)
          (tr.dq_u t) (tr.dq_a t) (tr.q_a t - K_fn (tr.q_u t))
          (tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t))) := by
      set u_pt := ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂ (tr.q_u t) (tr.q_a t)
        (tr.dq_u t) (tr.dq_a t) (tr.q_a t - K_fn (tr.q_u t))
        (tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t))
      have hdyn := ndof_controller_accel_eq sys (hs_ne (X t 0) (hX_dom t))
        (hmatch (X t 0) (hX_dom t)) (K_fn := K_fn) (d2K_fn := d2K_fn)
        (q_u := tr.q_u t) (q_a := tr.q_a t) (dq_u := tr.dq_u t) (dq_a := tr.dq_a t)
        (γ₁ := γ₁) (γ₂ := γ₂)
      have hz0 : tr.q_a t - K_fn (tr.q_u t) = 0 := by simp [tr, ndofImmersionTrajectory]
      have hdz0 : tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t) = 0 := by
        simp [tr, ndofImmersionTrajectory]
      have hddqu_eq : rho (X t 0) + beta (X t 0) * (X t 1) ^ 2 =
          -(sys.C_u (tr.q_u t) (tr.dq_u t) (tr.dq_a t) + sys.gradU_V (tr.q_u t) (tr.q_a t) +
            inner ℝ (sys.m_au (tr.q_u t)) u_pt) / sys.m_uu (tr.q_u t) := by
        rw [hdyn.1]
        simp only [hz0, hdz0, smul_zero, add_zero, inner_zero_right, zero_div]
        dsimp [tr, ndofImmersionTrajectory]
        rw [hCu (X t 0) (X t 1), hρ (X t 0) (hX_dom t), hβ (X t 0) (hX_dom t)]
        simp only [mulVecState_smul, inner_smul_left, inner_smul_right, conj_trivial]
        have hs' := hs_ne (X t 0) (hX_dom t)
        field_simp [hs']; ring
      have hu_eq : (rho (X t 0) + beta (X t 0) * (X t 1) ^ 2) • dK_fn (X t 0) +
          (X t 1) • (X t 1 • d2K_fn (X t 0)) = u_pt := by
        have h2 := hdyn.2
        have hu_pt0 : u_pt = ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂ (tr.q_u t)
            (tr.q_a t) (tr.dq_u t) (tr.dq_a t) 0 0 := by
          simp only [u_pt, hz0, hdz0]
        simp only [hz0, hdz0, smul_zero, neg_zero, sub_zero] at h2
        rw [← hu_pt0, ← hddqu_eq] at h2
        dsimp [tr, ndofImmersionTrajectory] at h2
        rw [sub_sub] at h2
        have h2' := sub_eq_zero.mp h2
        rw [h2', smul_smul, ← sq, add_comm]
      refine ⟨hu_eq, ?_⟩
      have hmu := (sys.m_uu_pos (X t 0)).ne'
      rw [hddqu_eq]; dsimp [tr, ndofImmersionTrajectory]
      field_simp [hmu]; ring
    rw [UnderactuatedNDOFSystem.satisfiesNDOFPreFeedback_iff] at hpre_pt
    have hu_eq : (rho (X t 0) + beta (X t 0) * (X t 1) ^ 2) • dK_fn (X t 0) +
        (X t 1) • (X t 1 • d2K_fn (X t 0)) =
        ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂ (tr.q_u t) (tr.q_a t) (tr.dq_u t)
          (tr.dq_a t) (tr.q_a t - K_fn (tr.q_u t)) (tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t)) :=
      hpre_pt.1
    have hddqu_eq : rho (X t 0) + beta (X t 0) * (X t 1) ^ 2 =
        -(sys.C_u (tr.q_u t) (tr.dq_u t) (tr.dq_a t) + sys.gradU_V (tr.q_u t) (tr.q_a t) +
          inner ℝ (sys.m_au (tr.q_u t))
            (ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂ (tr.q_u t) (tr.q_a t)
              (tr.dq_u t) (tr.dq_a t) (tr.q_a t - K_fn (tr.q_u t))
              (tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t)))) / sys.m_uu (tr.q_u t) := by
      have hmu := (sys.m_uu_pos (tr.q_u t)).ne'
      apply eq_div_of_mul_eq hmu
      linarith [hpre_pt.2]
    refine ⟨hqu, hqa, ?_, ?_⟩
    · rwa [← hddqu_eq]
    · rwa [← hu_eq]

/-- Finite-interval `[0, T]` energy, velocity, and off-manifold exponential decay bounds for any
`(d + 1)`-DOF trajectory solving the closed-loop ODE on `[0, T]` inside `dom`. -/
theorem ndof_closedLoop_energy_bound_Icc {d : ℕ} (sys : UnderactuatedNDOFSystem d)
    {dom : Set ℝ} {s_fn m_fn U_fn : ℝ → ℝ} {K_fn dK_fn d2K_fn : ℝ → StateVec d}
    {c_a : ℝ → ℝ} {C_bar_u : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {γ₁ γ₂ T : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {tr : NDOFTrajectory d} (hdom : ∀ s ∈ Set.Icc 0 T, tr.q_u s ∈ dom)
    (htr : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt tr.q_u (tr.dq_u s) s ∧
      HasDerivAt tr.q_a (tr.dq_a s) s ∧
      HasDerivAt tr.dq_u
        (-(sys.C_u (tr.q_u s) (tr.dq_u s) (tr.dq_a s) +
            sys.gradU_V (tr.q_u s) (tr.q_a s) +
            inner ℝ (sys.m_au (tr.q_u s))
              (ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂
                (tr.q_u s) (tr.q_a s) (tr.dq_u s) (tr.dq_a s)
                (tr.q_a s - K_fn (tr.q_u s))
                (tr.dq_a s - tr.dq_u s • dK_fn (tr.q_u s)))) /
          sys.m_uu (tr.q_u s)) s ∧
      HasDerivAt tr.dq_a
        (ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂
          (tr.q_u s) (tr.q_a s) (tr.dq_u s) (tr.dq_a s)
          (tr.q_a s - K_fn (tr.q_u s)) (tr.dq_a s - tr.dq_u s • dK_fn (tr.q_u s))) s)
    (hs_ne : ∀ x₁ ∈ dom, s_fn x₁ ≠ 0)
    (hmatch : ∀ x₁ ∈ dom, s_fn x₁ = sys.m_uu x₁ + inner ℝ (sys.m_au x₁) (dK_fn x₁))
    (hK : ∀ x₁ ∈ dom, HasDerivAt K_fn (dK_fn x₁) x₁)
    (hdK : ∀ x₁ ∈ dom, HasDerivAt dK_fn (d2K_fn x₁) x₁)
    (hm_pos : ∀ x₁ ∈ dom, 0 < m_fn x₁)
    (hm_deriv : ∀ x₁ ∈ dom,
      HasDerivAt m_fn
        (-2 * (-((inner ℝ (dK_fn x₁) (mulVecState (C_bar_u x₁) (dK_fn x₁)) + c_a x₁ +
          inner ℝ (sys.m_au x₁) (d2K_fn x₁)) / s_fn x₁)) * m_fn x₁) x₁)
    (hU_deriv : ∀ x₁ ∈ dom,
      HasDerivAt U_fn ((sys.gradU_V x₁ (K_fn x₁) / s_fn x₁) * m_fn x₁) x₁)
    (hCu_decomp : ∀ x₁ dq_u : ℝ, ∀ dq_a : StateVec d,
      sys.C_u x₁ dq_u dq_a =
        c_a x₁ * dq_u ^ 2 + inner ℝ dq_a (mulVecState (C_bar_u x₁) dq_a))
    (hCbar_symm : ∀ x₁ ∈ dom, (C_bar_u x₁).IsSymm)
    {m_min U_min M_ratio M_gradU M_dK r₀ : ℝ}
    (hm_min_pos : 0 < m_min) (hm_min_le : ∀ s ∈ Set.Icc 0 T, m_min ≤ m_fn (tr.q_u s))
    (hU_min_le : ∀ s ∈ Set.Icc 0 T, U_min ≤ U_fn (tr.q_u s))
    (hM_ratio : ∀ s ∈ Set.Icc 0 T,
      |m_fn (tr.q_u s) / s_fn (tr.q_u s)| ≤ M_ratio ∧
      (∀ v : StateVec d, ‖mulVecState (C_bar_u (tr.q_u s)) v‖ ≤ M_ratio * ‖v‖) ∧
      ‖sys.m_au (tr.q_u s)‖ ≤ M_ratio)
    (hM_gradU : ∀ s ∈ Set.Icc 0 T,
      |sys.gradU_V (tr.q_u s) (K_fn (tr.q_u s)) -
          sys.gradU_V (tr.q_u s) (tr.q_a s)| ≤
        M_gradU * ‖tr.q_a s - K_fn (tr.q_u s)‖)
    (hM_dK : ∀ s ∈ Set.Icc 0 T, ‖dK_fn (tr.q_u s)‖ ≤ M_dK)
    (hr₀_pos : 0 < r₀)
    (hH₀ : targetHamiltonianVal m_fn U_fn (tr.q_u 0) (tr.dq_u 0) - U_min ≤ r₀) :
    let z : ℝ → StateVec d := fun t ↦ tr.q_a t - K_fn (tr.q_u t)
    let dz : ℝ → StateVec d := fun t ↦ tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t)
    let C_z := dampedOscillatorBoundC γ₁ γ₂
    let lam := dampedOscillatorDecayRate γ₁ γ₂
    let Z₀ := Real.sqrt (C_z * (‖z 0‖ ^ 2 + ‖dz 0‖ ^ 2))
    let M_r := max M_ratio 0
    let M_g := max M_gradU 0
    let M_k := max M_dK 0
    let a₁ := 2 * M_r ^ 2 * M_k * Z₀
    let a₂ := M_r * (M_g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)
    let tilde_a₁ := (2 / m_min) * a₁
    let tilde_a₂ := Real.sqrt (2 / m_min) * a₂
    let k₁ := lam / 2
    let R_max := ((Real.sqrt r₀ + tilde_a₂ / (2 * k₁)) * Real.exp (tilde_a₁ / (2 * k₁))) ^ 2
    ∀ t ∈ Set.Icc 0 T,
      (‖z t‖ ≤ Z₀ * Real.exp (-k₁ * t) ∧ ‖dz t‖ ≤ Z₀ * Real.exp (-k₁ * t)) ∧
        (targetHamiltonianVal m_fn U_fn (tr.q_u t) (tr.dq_u t) - U_min ≤ R_max) ∧
        (|tr.dq_u t| ≤ Real.sqrt ((2 / m_min) * R_max)) ∧
        (‖tr.dq_a t‖ ≤ M_k * Real.sqrt ((2 / m_min) * R_max) + Z₀) := by
  intro z dz C_z lam Z₀ M_r M_g M_k a₁ a₂ tilde_a₁ tilde_a₂ k₁ R_max
  have hz_ode : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt z (dz s) s ∧ HasDerivAt dz (-(γ₁ • z s) - γ₂ • dz s) s := by
    intro s hs
    obtain ⟨hqu, hqa, hdqu, hdqa⟩ := htr s hs
    have hK_t : HasDerivAt (fun r ↦ K_fn (tr.q_u r)) (tr.dq_u s • dK_fn (tr.q_u s)) s :=
      (hK (tr.q_u s) (hdom s hs)).scomp s hqu
    have hdK_t : HasDerivAt (fun r ↦ tr.dq_u r • dK_fn (tr.q_u r))
        ((tr.dq_u s ^ 2) • d2K_fn (tr.q_u s) +
          (-(sys.C_u (tr.q_u s) (tr.dq_u s) (tr.dq_a s) +
              sys.gradU_V (tr.q_u s) (tr.q_a s) +
              inner ℝ (sys.m_au (tr.q_u s))
                (ndofOrbitalController sys s_fn dK_fn d2K_fn γ₁ γ₂
                  (tr.q_u s) (tr.q_a s) (tr.dq_u s) (tr.dq_a s) (z s) (dz s))) /
            sys.m_uu (tr.q_u s)) • dK_fn (tr.q_u s)) s := by
      have hdK_comp : HasDerivAt (fun r ↦ dK_fn (tr.q_u r)) (tr.dq_u s • d2K_fn (tr.q_u s)) s :=
        (hdK (tr.q_u s) (hdom s hs)).scomp s hqu
      refine (hdqu.smul hdK_comp).congr_deriv ?_
      rw [smul_smul, ← sq, add_comm]
    have hdyn := ndof_controller_accel_eq sys (hs_ne (tr.q_u s) (hdom s hs))
      (hmatch (tr.q_u s) (hdom s hs)) (K_fn := K_fn) (d2K_fn := d2K_fn)
      (q_u := tr.q_u s) (q_a := tr.q_a s) (dq_u := tr.dq_u s) (dq_a := tr.dq_a s)
      (γ₁ := γ₁) (γ₂ := γ₂)
    refine ⟨hqa.fun_sub hK_t, ?_⟩
    convert hdqa.fun_sub hdK_t using 1
    rw [sub_add_eq_sub_sub, hdyn.2]
  have hz_comp_ode : ∀ (i : Fin d) (s : ℝ), s ∈ Set.Icc 0 T →
      HasDerivAt (fun r ↦ z r i) (dz s i) s ∧
      HasDerivAt (fun r ↦ dz r i) (-γ₁ * z s i - γ₂ * dz s i) s := fun i s hs ↦ by
    obtain ⟨hz_s, hdz_s⟩ := hz_ode s hs
    refine ⟨(hasDerivAt_stateVec_iff.mp hz_s) i, ?_⟩
    simpa [sub_eq_add_neg, neg_mul] using (hasDerivAt_stateVec_iff.mp hdz_s) i
  have hCz_pos : 0 < C_z := dampedOscillatorBoundC_pos hγ₁ γ₂
  have hlam_pos : 0 < lam := dampedOscillatorDecayRate_pos hγ₁ hγ₂
  have hz_comp_sq : ∀ (i : Fin d) (t : ℝ), t ∈ Set.Icc 0 T →
      (z t i) ^ 2 + (dz t i) ^ 2 ≤
        C_z * ((z 0 i) ^ 2 + (dz 0 i) ^ 2) * Real.exp (-lam * t) := fun i t ht ↦
    damped_oscillator_exp_decay_Icc hγ₁ hγ₂
      (fun s hs ↦ (hz_comp_ode i s ⟨hs.1, hs.2.trans ht.2⟩).1)
      (fun s hs ↦ (hz_comp_ode i s ⟨hs.1, hs.2.trans ht.2⟩).2)
      t ⟨ht.1, le_rfl⟩
  have hZ₀_nonneg : 0 ≤ Z₀ := Real.sqrt_nonneg _
  have hz_norm_sq : ∀ t ∈ Set.Icc 0 T,
      ‖z t‖ ^ 2 + ‖dz t‖ ^ 2 ≤ Z₀ ^ 2 * Real.exp (-lam * t) := fun t ht ↦ by
    have hsum : ∑ i : Fin d, ((z t i) ^ 2 + (dz t i) ^ 2) ≤
        ∑ i : Fin d, (C_z * ((z 0 i) ^ 2 + (dz 0 i) ^ 2) * Real.exp (-lam * t)) :=
      Finset.sum_le_sum fun i _ ↦ hz_comp_sq i t ht
    have hnorm_z : ‖z t‖ ^ 2 = ∑ i : Fin d, (z t i) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hnorm_dz : ‖dz t‖ ^ 2 = ∑ i : Fin d, (dz t i) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hnorm_z0 : ‖z 0‖ ^ 2 = ∑ i : Fin d, (z 0 i) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hnorm_dz0 : ‖dz 0‖ ^ 2 = ∑ i : Fin d, (dz 0 i) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hZ₀_sq : Z₀ ^ 2 = C_z * (‖z 0‖ ^ 2 + ‖dz 0‖ ^ 2) := Real.sq_sqrt (by positivity)
    rw [hnorm_z, hnorm_dz, hZ₀_sq, hnorm_z0, hnorm_dz0]
    rw [Finset.sum_add_distrib] at hsum
    calc ∑ i : Fin d, (z t i) ^ 2 + ∑ i : Fin d, (dz t i) ^ 2
        ≤ ∑ i : Fin d, (C_z * ((z 0 i) ^ 2 + (dz 0 i) ^ 2) * Real.exp (-lam * t)) := hsum
      _ = C_z * (∑ i : Fin d, (z 0 i) ^ 2 + ∑ i : Fin d, (dz 0 i) ^ 2) *
            Real.exp (-lam * t) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
  have hk₁_pos : 0 < k₁ := half_pos hlam_pos
  have hz_norm_bd : ∀ t ∈ Set.Icc 0 T,
      ‖z t‖ ≤ Z₀ * Real.exp (-k₁ * t) ∧ ‖dz t‖ ≤ Z₀ * Real.exp (-k₁ * t) := by
    intro t ht
    have hsq := hz_norm_sq t ht
    have hexp : Real.exp (-lam * t) = (Real.exp (-k₁ * t)) ^ 2 := by
      dsimp [k₁]; rw [← Real.exp_nat_mul]; ring_nf
    have h1 : ‖z t‖ ^ 2 ≤ (Z₀ * Real.exp (-k₁ * t)) ^ 2 := by
      calc ‖z t‖ ^ 2 ≤ ‖z t‖ ^ 2 + ‖dz t‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ Z₀ ^ 2 * Real.exp (-lam * t) := hsq
        _ = (Z₀ * Real.exp (-k₁ * t)) ^ 2 := by rw [hexp]; ring
    have h2 : ‖dz t‖ ^ 2 ≤ (Z₀ * Real.exp (-k₁ * t)) ^ 2 := by
      calc ‖dz t‖ ^ 2 ≤ ‖z t‖ ^ 2 + ‖dz t‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
        _ ≤ Z₀ ^ 2 * Real.exp (-lam * t) := hsq
        _ = (Z₀ * Real.exp (-k₁ * t)) ^ 2 := by rw [hexp]; ring
    exact ⟨le_of_sq_le_sq h1 (mul_nonneg hZ₀_nonneg (Real.exp_nonneg _)),
      le_of_sq_le_sq h2 (mul_nonneg hZ₀_nonneg (Real.exp_nonneg _))⟩
  let H_shift : ℝ → ℝ := fun t ↦
    targetHamiltonianVal m_fn U_fn (tr.q_u t) (tr.dq_u t) - U_min
  let H'_fn : ℝ → ℝ := fun t ↦
    m_fn (tr.q_u t) / s_fn (tr.q_u t) * (
      -2 * tr.dq_u t ^ 2 * inner ℝ (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dK_fn (tr.q_u t))) +
      tr.dq_u t * (
        (sys.gradU_V (tr.q_u t) (K_fn (tr.q_u t)) - sys.gradU_V (tr.q_u t) (tr.q_a t)) -
        inner ℝ (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dz t)) +
        inner ℝ (sys.m_au (tr.q_u t)) (γ₁ • z t + γ₂ • dz t)))
  have hH_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt H_shift (H'_fn t) t := by
    intro t ht
    obtain ⟨hqu, _, hdqu, _⟩ := htr t ht
    have hdyn := ndof_controller_accel_eq sys (hs_ne (tr.q_u t) (hdom t ht))
      (hmatch (tr.q_u t) (hdom t ht)) (K_fn := K_fn) (d2K_fn := d2K_fn)
      (q_u := tr.q_u t) (q_a := tr.q_a t) (dq_u := tr.dq_u t) (dq_a := tr.dq_a t)
      (γ₁ := γ₁) (γ₂ := γ₂)
    have hddqu_deriv : HasDerivAt tr.dq_u (
        -(sys.C_u (tr.q_u t) (tr.dq_u t) (tr.dq_a t) + sys.gradU_V (tr.q_u t) (tr.q_a t)) /
          s_fn (tr.q_u t) -
        (inner ℝ (sys.m_au (tr.q_u t)) (d2K_fn (tr.q_u t)) / s_fn (tr.q_u t)) *
          tr.dq_u t ^ 2 +
        inner ℝ (sys.m_au (tr.q_u t)) (γ₁ • z t + γ₂ • dz t) / s_fn (tr.q_u t)) t := by
      rwa [← hdyn.1]
    have hm_t := (hm_deriv (tr.q_u t) (hdom t ht)).comp t hqu
    have hU_t := (hU_deriv (tr.q_u t) (hdom t ht)).comp t hqu
    have hsq_t : HasDerivAt (fun s ↦ (tr.dq_u s) ^ 2)
        (2 * tr.dq_u t * (
          -(sys.C_u (tr.q_u t) (tr.dq_u t) (tr.dq_a t) + sys.gradU_V (tr.q_u t) (tr.q_a t)) /
            s_fn (tr.q_u t) -
          (inner ℝ (sys.m_au (tr.q_u t)) (d2K_fn (tr.q_u t)) / s_fn (tr.q_u t)) *
            tr.dq_u t ^ 2 +
          inner ℝ (sys.m_au (tr.q_u t)) (γ₁ • z t + γ₂ • dz t) / s_fn (tr.q_u t))) t := by
      convert hddqu_deriv.fun_mul hddqu_deriv using 1
      · ext s; ring
      · ring
    have hkin := (hm_t.fun_mul hsq_t).const_mul (1 / 2)
    have htot := (hkin.fun_add hU_t).sub_const U_min
    convert htot using 1
    · ext s; simp only [H_shift, targetHamiltonianVal_def, Function.comp_apply, mul_assoc]
    · have hCbar := hCbar_symm (tr.q_u t) (hdom t ht)
      have hsymm_eq : ∀ u v : StateVec d,
          inner ℝ u (mulVecState (C_bar_u (tr.q_u t)) v) =
          inner ℝ v (mulVecState (C_bar_u (tr.q_u t)) u) := fun u v ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVecState_apply,
          Matrix.mulVec, dotProduct, WithLp.equiv_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : C_bar_u (tr.q_u t) j i = C_bar_u (tr.q_u t) i j :=
          congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hCbar.eq
        rw [hij]; ring
      have hdqa_eq : tr.dq_a t = tr.dq_u t • dK_fn (tr.q_u t) + dz t := by simp [dz]
      have hCu_exp : sys.C_u (tr.q_u t) (tr.dq_u t) (tr.dq_a t) =
          c_a (tr.q_u t) * tr.dq_u t ^ 2 +
          tr.dq_u t ^ 2 * inner ℝ (dK_fn (tr.q_u t))
            (mulVecState (C_bar_u (tr.q_u t)) (dK_fn (tr.q_u t))) +
          2 * tr.dq_u t * inner ℝ (dz t)
            (mulVecState (C_bar_u (tr.q_u t)) (dK_fn (tr.q_u t))) +
          inner ℝ (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dz t)) := by
        rw [hCu_decomp, hdqa_eq]
        simp only [mulVecState_add, mulVecState_smul, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, conj_trivial, hsymm_eq (dK_fn (tr.q_u t)) (dz t)]
        ring
      have hs' := hs_ne (tr.q_u t) (hdom t ht)
      dsimp [H'_fn]
      rw [hCu_exp]
      field_simp [hs']; ring
  have hH_ineq : ∀ t ∈ Set.Icc 0 T, H'_fn t ≤
      tilde_a₁ * Real.exp (-k₁ * t) * H_shift t +
        tilde_a₂ * Real.exp (-k₁ * t) * Real.sqrt (H_shift t) := by
    intro t ht
    have hH_eq : H_shift t =
        (1 / 2) * m_fn (tr.q_u t) * (tr.dq_u t) ^ 2 + U_fn (tr.q_u t) - U_min := by
      dsimp [H_shift]; rw [targetHamiltonianVal_def]
    have hH_nneg : 0 ≤ H_shift t := by
      have h1 : 0 ≤ (1 / 2) * m_fn (tr.q_u t) * (tr.dq_u t) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (hm_pos (tr.q_u t) (hdom t ht)).le) (sq_nonneg _)
      have h2 := hU_min_le t ht
      linarith
    have hdqu_sq : (tr.dq_u t) ^ 2 ≤ (2 / m_min) * H_shift t := by
      have hm_le := hm_min_le t ht
      have h2 := hU_min_le t ht
      have hkin : (1 / 2) * m_min * (tr.dq_u t) ^ 2 ≤
          (1 / 2) * m_fn (tr.q_u t) * (tr.dq_u t) ^ 2 := by gcongr
      have hle : (1 / 2) * m_min * (tr.dq_u t) ^ 2 ≤ H_shift t := by linarith
      calc (tr.dq_u t) ^ 2 = (2 / m_min) * ((1 / 2) * m_min * (tr.dq_u t) ^ 2) := by
            field_simp [hm_min_pos.ne']
        _ ≤ (2 / m_min) * H_shift t := mul_le_mul_of_nonneg_left hle (by positivity)
    have hdqu_abs : |tr.dq_u t| ≤ Real.sqrt (2 / m_min) * Real.sqrt (H_shift t) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hdqu_sq
    obtain ⟨hr1, hr2, hr3⟩ := hM_ratio t ht
    have hr1' := hr1.trans (le_max_left M_ratio 0)
    have hr2' : ∀ v : StateVec d, ‖mulVecState (C_bar_u (tr.q_u t)) v‖ ≤ M_r * ‖v‖ := fun v ↦
      (hr2 v).trans (mul_le_mul_of_nonneg_right (le_max_left M_ratio 0) (norm_nonneg v))
    have hr3' := hr3.trans (le_max_left M_ratio 0)
    have hk' := (hM_dK t ht).trans (le_max_left M_dK 0)
    obtain ⟨hz_bd, hdz_bd⟩ := hz_norm_bd t ht
    have hexp_le : Real.exp (-k₁ * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hk₁_pos, ht.1]
    have hdz_sq : ‖dz t‖ ^ 2 ≤ Z₀ ^ 2 * Real.exp (-k₁ * t) := by
      calc ‖dz t‖ ^ 2 ≤ (Z₀ * Real.exp (-k₁ * t)) ^ 2 := by gcongr
        _ = Z₀ ^ 2 * Real.exp (-k₁ * t) * Real.exp (-k₁ * t) := by ring
        _ ≤ Z₀ ^ 2 * Real.exp (-k₁ * t) * 1 := by gcongr
        _ = Z₀ ^ 2 * Real.exp (-k₁ * t) := by ring
    have h_inner_1 : |inner ℝ (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dK_fn (tr.q_u t)))| ≤
        M_r * M_k * Z₀ * Real.exp (-k₁ * t) := by
      have hcs := abs_real_inner_le_norm (dz t)
        (mulVecState (C_bar_u (tr.q_u t)) (dK_fn (tr.q_u t)))
      have hmul := hr2' (dK_fn (tr.q_u t))
      calc _ ≤ ‖dz t‖ * ‖mulVecState (C_bar_u (tr.q_u t)) (dK_fn (tr.q_u t))‖ := hcs
        _ ≤ ‖dz t‖ * (M_r * ‖dK_fn (tr.q_u t)‖) := by gcongr
        _ ≤ (Z₀ * Real.exp (-k₁ * t)) * (M_r * M_k) := by gcongr
        _ = M_r * M_k * Z₀ * Real.exp (-k₁ * t) := by ring
    have h_inner_2 : |inner ℝ (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dz t))| ≤
        M_r * Z₀ ^ 2 * Real.exp (-k₁ * t) := by
      have hcs := abs_real_inner_le_norm (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dz t))
      have hmul := hr2' (dz t)
      calc _ ≤ ‖dz t‖ * ‖mulVecState (C_bar_u (tr.q_u t)) (dz t)‖ := hcs
        _ ≤ ‖dz t‖ * (M_r * ‖dz t‖) := by gcongr
        _ = M_r * ‖dz t‖ ^ 2 := by ring
        _ ≤ M_r * (Z₀ ^ 2 * Real.exp (-k₁ * t)) := by gcongr
        _ = M_r * Z₀ ^ 2 * Real.exp (-k₁ * t) := by ring
    have h_inner_3 : |inner ℝ (sys.m_au (tr.q_u t)) (γ₁ • z t + γ₂ • dz t)| ≤
        M_r * (γ₁ + γ₂) * Z₀ * Real.exp (-k₁ * t) := by
      have hcs := abs_real_inner_le_norm (sys.m_au (tr.q_u t)) (γ₁ • z t + γ₂ • dz t)
      have hnorm_sum : ‖γ₁ • z t + γ₂ • dz t‖ ≤ (γ₁ + γ₂) * Z₀ * Real.exp (-k₁ * t) := by
        calc ‖γ₁ • z t + γ₂ • dz t‖ ≤ ‖γ₁ • z t‖ + ‖γ₂ • dz t‖ := norm_add_le _ _
          _ = γ₁ * ‖z t‖ + γ₂ * ‖dz t‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hγ₁.le, Real.norm_of_nonneg hγ₂.le]
          _ ≤ γ₁ * (Z₀ * Real.exp (-k₁ * t)) + γ₂ * (Z₀ * Real.exp (-k₁ * t)) := by gcongr
          _ = (γ₁ + γ₂) * Z₀ * Real.exp (-k₁ * t) := by ring
      calc _ ≤ ‖sys.m_au (tr.q_u t)‖ * ‖γ₁ • z t + γ₂ • dz t‖ := hcs
        _ ≤ M_r * ((γ₁ + γ₂) * Z₀ * Real.exp (-k₁ * t)) := by gcongr
        _ = M_r * (γ₁ + γ₂) * Z₀ * Real.exp (-k₁ * t) := by ring
    have h_grad : |sys.gradU_V (tr.q_u t) (K_fn (tr.q_u t)) - sys.gradU_V (tr.q_u t) (tr.q_a t)| ≤
        M_g * Z₀ * Real.exp (-k₁ * t) := by
      calc _ ≤ M_g * ‖tr.q_a t - K_fn (tr.q_u t)‖ :=
            (hM_gradU t ht).trans
              (mul_le_mul_of_nonneg_right (le_max_left M_gradU 0) (norm_nonneg _))
        _ ≤ M_g * (Z₀ * Real.exp (-k₁ * t)) := by gcongr
        _ = M_g * Z₀ * Real.exp (-k₁ * t) := by ring
    have htri1 :
        |m_fn (tr.q_u t) / s_fn (tr.q_u t) *
          (-2 * tr.dq_u t ^ 2 *
            inner ℝ (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dK_fn (tr.q_u t))))| ≤
          tilde_a₁ * Real.exp (-k₁ * t) * H_shift t := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_pow, sq_abs]
      calc _ ≤ M_r * (2 * ((2 / m_min) * H_shift t) * (M_r * M_k * Z₀ * Real.exp (-k₁ * t))) := by
            gcongr
        _ = tilde_a₁ * Real.exp (-k₁ * t) * H_shift t := by
            dsimp [tilde_a₁, a₁]; ring
    have htri2 :
        |m_fn (tr.q_u t) / s_fn (tr.q_u t) * (tr.dq_u t *
          ((sys.gradU_V (tr.q_u t) (K_fn (tr.q_u t)) - sys.gradU_V (tr.q_u t) (tr.q_a t)) -
            inner ℝ (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dz t)) +
            inner ℝ (sys.m_au (tr.q_u t)) (γ₁ • z t + γ₂ • dz t)))| ≤
          tilde_a₂ * Real.exp (-k₁ * t) * Real.sqrt (H_shift t) := by
      have hsum3 :
          |(sys.gradU_V (tr.q_u t) (K_fn (tr.q_u t)) - sys.gradU_V (tr.q_u t) (tr.q_a t)) -
              inner ℝ (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dz t)) +
              inner ℝ (sys.m_au (tr.q_u t)) (γ₁ • z t + γ₂ • dz t)| ≤
            (M_g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀) * Real.exp (-k₁ * t) := by
        have h12 := (abs_sub _ _).trans (add_le_add h_grad h_inner_2)
        have h123 := (abs_add_le _ _).trans (add_le_add h12 h_inner_3)
        linarith
      rw [abs_mul, abs_mul]
      calc _ ≤ M_r * (Real.sqrt (2 / m_min) * Real.sqrt (H_shift t) *
            ((M_g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀) * Real.exp (-k₁ * t))) := by
            gcongr
        _ = tilde_a₂ * Real.exp (-k₁ * t) * Real.sqrt (H_shift t) := by
            dsimp [tilde_a₂, a₂]; ring
    have hsplit : H'_fn t =
        m_fn (tr.q_u t) / s_fn (tr.q_u t) *
          (-2 * tr.dq_u t ^ 2 *
            inner ℝ (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dK_fn (tr.q_u t)))) +
        m_fn (tr.q_u t) / s_fn (tr.q_u t) * (tr.dq_u t *
          ((sys.gradU_V (tr.q_u t) (K_fn (tr.q_u t)) - sys.gradU_V (tr.q_u t) (tr.q_a t)) -
            inner ℝ (dz t) (mulVecState (C_bar_u (tr.q_u t)) (dz t)) +
            inner ℝ (sys.m_au (tr.q_u t)) (γ₁ • z t + γ₂ • dz t))) := by
      dsimp [H'_fn]; ring
    calc H'_fn t ≤ |H'_fn t| := le_abs_self _
      _ ≤ _ := by rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add htri1 htri2)
  have hH_bd : ∀ t ∈ Set.Icc 0 T, H_shift t ≤ R_max := fun t ht ↦
    (energy_le_comparisonSol_Icc (by positivity) (by positivity) hk₁_pos hr₀_pos hH_deriv
      hH_ineq hH₀ ht).trans
      (comparisonSol_le_bound (by positivity) (by positivity) hk₁_pos hk₁_pos ht.1)
  set V_u : ℝ := Real.sqrt ((2 / m_min) * R_max)
  have hdqu_bd : ∀ t ∈ Set.Icc 0 T, |tr.dq_u t| ≤ V_u := fun t ht ↦ by
    have hm_le := hm_min_le t ht
    have h2 := hU_min_le t ht
    have hH_eq : H_shift t =
        (1 / 2) * m_fn (tr.q_u t) * (tr.dq_u t) ^ 2 + U_fn (tr.q_u t) - U_min := by
      dsimp [H_shift]; rw [targetHamiltonianVal_def]
    have hkin : (1 / 2) * m_min * (tr.dq_u t) ^ 2 ≤ H_shift t := by
      have h1 : (1 / 2) * m_min * (tr.dq_u t) ^ 2 ≤
          (1 / 2) * m_fn (tr.q_u t) * (tr.dq_u t) ^ 2 := by gcongr
      linarith
    have hsq : (tr.dq_u t) ^ 2 ≤ (2 / m_min) * R_max := by
      have h1 : (tr.dq_u t) ^ 2 ≤ (2 / m_min) * H_shift t := by
        calc (tr.dq_u t) ^ 2 = (2 / m_min) * ((1 / 2) * m_min * (tr.dq_u t) ^ 2) := by
              field_simp [hm_min_pos.ne']
          _ ≤ (2 / m_min) * H_shift t := mul_le_mul_of_nonneg_left hkin (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_left (hH_bd t ht) (by positivity))
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs] at hrt
  have hexp_bd : ∀ t ∈ Set.Icc 0 T, Real.exp (-k₁ * t) ≤ 1 := fun t ht ↦ by
    rw [Real.exp_le_one_iff]; nlinarith [hk₁_pos, ht.1]
  have hdqa_bd : ∀ t ∈ Set.Icc 0 T, ‖tr.dq_a t‖ ≤ M_k * V_u + Z₀ := fun t ht ↦ by
    have heq : tr.dq_a t = tr.dq_u t • dK_fn (tr.q_u t) + dz t := by simp [dz]
    rw [heq]
    calc ‖tr.dq_u t • dK_fn (tr.q_u t) + dz t‖
        ≤ ‖tr.dq_u t • dK_fn (tr.q_u t)‖ + ‖dz t‖ := norm_add_le _ _
      _ = |tr.dq_u t| * ‖dK_fn (tr.q_u t)‖ + ‖dz t‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ V_u * M_k + Z₀ := add_le_add
          (mul_le_mul (hdqu_bd t ht) ((hM_dK t ht).trans (le_max_left _ _)) (norm_nonneg _)
            (Real.sqrt_nonneg _))
          ((hz_norm_bd t ht).2.trans (mul_le_of_le_one_right hZ₀_nonneg (hexp_bd t ht)))
      _ = M_k * V_u + Z₀ := by ring
  intro t ht
  exact ⟨hz_norm_bd t ht, hH_bd t ht, hdqu_bd t ht, hdqa_bd t ht⟩

/-- **N-DOF Orbital Stabilization (Section 4, **D2**)**: under `IsNDOFClosedLoopTrajectory` on a
domain `dom` with matching `s_fn = m_uu + ⟨m_au, dK_fn⟩` and uniform bounds on `(m, s_fn, m_au, c_a,
C_bar_u, gradU_V, K_fn, dK_fn)` along the trajectory (obtained automatically on compact `x₁` domains
or `2π`-periodic `AddCircle (2 * Real.pi)` domains), the off-manifold vector error
`z(t) = q_a(t) - 𝒦(q_u(t)) ∈ ℝ^d` and `ż(t) = q̇_a(t) - q̇_u(t) 𝒦'(q_u(t)) ∈ ℝ^d` decay
exponentially to `0`, and `q̇_u(t)`, `q̇_a(t)`, and (when `K_fn(q_u(t))` is bounded) `q_a(t)` remain
uniformly bounded. -/
theorem ndof_closedLoop_orbital_stabilization {d : ℕ} (sys : UnderactuatedNDOFSystem d)
    {dom : Set ℝ} {s_fn m_fn U_fn : ℝ → ℝ} {K_fn dK_fn d2K_fn : ℝ → StateVec d}
    {c_a : ℝ → ℝ} {C_bar_u : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {tr : NDOFTrajectory d} (hdom : ∀ t ≥ 0, tr.q_u t ∈ dom)
    (htr : IsNDOFClosedLoopTrajectory sys s_fn K_fn dK_fn d2K_fn γ₁ γ₂ tr)
    (hs_ne : ∀ x₁ ∈ dom, s_fn x₁ ≠ 0)
    (hmatch : ∀ x₁ ∈ dom, s_fn x₁ = sys.m_uu x₁ + inner ℝ (sys.m_au x₁) (dK_fn x₁))
    (hK : ∀ x₁ ∈ dom, HasDerivAt K_fn (dK_fn x₁) x₁)
    (hdK : ∀ x₁ ∈ dom, HasDerivAt dK_fn (d2K_fn x₁) x₁)
    (hm_pos : ∀ x₁ ∈ dom, 0 < m_fn x₁)
    (hm_deriv : ∀ x₁ ∈ dom,
      HasDerivAt m_fn
        (-2 * (-((inner ℝ (dK_fn x₁) (mulVecState (C_bar_u x₁) (dK_fn x₁)) + c_a x₁ +
          inner ℝ (sys.m_au x₁) (d2K_fn x₁)) / s_fn x₁)) * m_fn x₁) x₁)
    (hU_deriv : ∀ x₁ ∈ dom,
      HasDerivAt U_fn ((sys.gradU_V x₁ (K_fn x₁) / s_fn x₁) * m_fn x₁) x₁)
    (hCu_decomp : ∀ x₁ dq_u : ℝ, ∀ dq_a : StateVec d,
      sys.C_u x₁ dq_u dq_a =
        c_a x₁ * dq_u ^ 2 + inner ℝ dq_a (mulVecState (C_bar_u x₁) dq_a))
    (hCbar_symm : ∀ x₁ ∈ dom, (C_bar_u x₁).IsSymm)
    {m_min U_min M_ratio M_gradU M_dK : ℝ}
    (hm_min_pos : 0 < m_min) (hm_min_le : ∀ t ≥ 0, m_min ≤ m_fn (tr.q_u t))
    (hU_min_le : ∀ t ≥ 0, U_min ≤ U_fn (tr.q_u t))
    (hM_ratio : ∀ t ≥ 0,
      |m_fn (tr.q_u t) / s_fn (tr.q_u t)| ≤ M_ratio ∧
      (∀ v : StateVec d, ‖mulVecState (C_bar_u (tr.q_u t)) v‖ ≤ M_ratio * ‖v‖) ∧
      ‖sys.m_au (tr.q_u t)‖ ≤ M_ratio)
    (hM_gradU : ∀ t ≥ 0,
      |sys.gradU_V (tr.q_u t) (K_fn (tr.q_u t)) -
          sys.gradU_V (tr.q_u t) (tr.q_a t)| ≤
        M_gradU * ‖tr.q_a t - K_fn (tr.q_u t)‖)
    (hM_dK : ∀ t ≥ 0, ‖dK_fn (tr.q_u t)‖ ≤ M_dK) :
    let z : ℝ → StateVec d := fun t ↦ tr.q_a t - K_fn (tr.q_u t)
    let dz : ℝ → StateVec d := fun t ↦ tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t)
    Tendsto z atTop (𝓝 0) ∧ Tendsto dz atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ t ≥ 0, |tr.dq_u t| ≤ B ∧ ‖tr.dq_a t‖ ≤ B) ∧
      ((∃ M_K : ℝ, ∀ t ≥ 0, ‖K_fn (tr.q_u t)‖ ≤ M_K) →
        ∃ B_q : ℝ, ∀ t ≥ 0, ‖tr.q_a t‖ ≤ B_q) := by
  intro z dz
  let r₀ := max (targetHamiltonianVal m_fn U_fn (tr.q_u 0) (tr.dq_u 0) - U_min) 1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ t ≥ 0,
      let C_z := dampedOscillatorBoundC γ₁ γ₂
      let lam := dampedOscillatorDecayRate γ₁ γ₂
      let Z₀ := Real.sqrt (C_z * (‖z 0‖ ^ 2 + ‖dz 0‖ ^ 2))
      let M_r := max M_ratio 0
      let M_g := max M_gradU 0
      let M_k := max M_dK 0
      let a₁ := 2 * M_r ^ 2 * M_k * Z₀
      let a₂ := M_r * (M_g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)
      let tilde_a₁ := (2 / m_min) * a₁
      let tilde_a₂ := Real.sqrt (2 / m_min) * a₂
      let k₁ := lam / 2
      let R_max := ((Real.sqrt r₀ + tilde_a₂ / (2 * k₁)) * Real.exp (tilde_a₁ / (2 * k₁))) ^ 2
      (‖z t‖ ≤ Z₀ * Real.exp (-k₁ * t) ∧ ‖dz t‖ ≤ Z₀ * Real.exp (-k₁ * t)) ∧
        (targetHamiltonianVal m_fn U_fn (tr.q_u t) (tr.dq_u t) - U_min ≤ R_max) ∧
        (|tr.dq_u t| ≤ Real.sqrt ((2 / m_min) * R_max)) ∧
        (‖tr.dq_a t‖ ≤ M_k * Real.sqrt ((2 / m_min) * R_max) + Z₀) := fun t ht ↦
    ndof_closedLoop_energy_bound_Icc sys hγ₁ hγ₂ (T := t) (fun s hs ↦ hdom s hs.1)
      (fun s hs ↦ htr s hs.1) hs_ne hmatch hK hdK hm_pos hm_deriv hU_deriv hCu_decomp
      hCbar_symm hm_min_pos (fun s hs ↦ hm_min_le s hs.1) (fun s hs ↦ hU_min_le s hs.1)
      (fun s hs ↦ hM_ratio s hs.1) (fun s hs ↦ hM_gradU s hs.1) (fun s hs ↦ hM_dK s hs.1)
      hr₀_pos (le_max_left _ _) t ⟨ht, le_rfl⟩
  set C_z := dampedOscillatorBoundC γ₁ γ₂
  set lam := dampedOscillatorDecayRate γ₁ γ₂
  set Z₀ : ℝ := Real.sqrt (C_z * (‖z 0‖ ^ 2 + ‖dz 0‖ ^ 2))
  set k₁ := lam / 2
  have hZ₀_nonneg : 0 ≤ Z₀ := Real.sqrt_nonneg _
  have hk₁_pos : 0 < k₁ := half_pos (dampedOscillatorDecayRate_pos hγ₁ hγ₂)
  have h_exp_tend : Tendsto (fun t : ℝ ↦ Z₀ * Real.exp (-k₁ * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -k₁ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk₁_pos) tendsto_id
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  have hz_tend : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_tend
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hbound t ht).1.1
  have hdz_tend : Tendsto dz atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_tend
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hbound t ht).1.2
  have hexp_bd : ∀ t ≥ 0, Real.exp (-k₁ * t) ≤ 1 := fun t ht ↦ by
    rw [Real.exp_le_one_iff]; nlinarith [hk₁_pos]
  set M_r := max M_ratio 0
  set M_g := max M_gradU 0
  set M_k := max M_dK 0
  set a₁ := 2 * M_r ^ 2 * M_k * Z₀
  set a₂ := M_r * (M_g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)
  set tilde_a₁ := (2 / m_min) * a₁
  set tilde_a₂ := Real.sqrt (2 / m_min) * a₂
  set R_max := ((Real.sqrt r₀ + tilde_a₂ / (2 * k₁)) * Real.exp (tilde_a₁ / (2 * k₁))) ^ 2
  set V_u := Real.sqrt ((2 / m_min) * R_max)
  refine ⟨hz_tend, hdz_tend, ⟨max V_u (M_k * V_u + Z₀), fun t ht ↦
    ⟨(hbound t ht).2.2.1.trans (le_max_left _ _),
      (hbound t ht).2.2.2.trans (le_max_right _ _)⟩⟩,
    fun ⟨M_K, hMK⟩ ↦ ⟨M_K + Z₀, fun t ht ↦ ?_⟩⟩
  have heq : tr.q_a t = K_fn (tr.q_u t) + z t := by simp [z]
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (hMK t ht)
    ((hbound t ht).1.1.trans (mul_le_of_le_one_right hZ₀_nonneg (hexp_bd t ht))))

end Papers.arxiv_2109_06724
