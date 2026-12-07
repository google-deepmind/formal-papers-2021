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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2109_06724.ImmersionInvariance

/-!
# Underactuated 2-DOF Mechanical Systems and Collocated Pre-Feedback

This module formalizes Section 2 of Romero and Yi (`arXiv:2109.06724v2`):
properties of the `2 × 2` inertia matrix under Assumption **A1**, Spong's collocated partial
feedback linearization `u_{\mathrm{PL}}`, equivalence with the 4D state-space control-affine model
`ẋ = f(x) + g(x) u`, left-annihilator exactness and Gram invertibility, and the three structural
properties of `\eqref{newelsys}` (non-Lagrangian obstruction, non-passivity for mechanical
total energy, and potential non-separability).

## Main declarations

- `Underactuated2DOFSystem.inertiaMatrix_isSymm`, `Underactuated2DOFSystem.inertiaMatrix_posDef`,
  `Underactuated2DOFSystem.schurComplementInertia_pos`: symmetry and positive definiteness of
  `M(q_u)` and its Schur complement `R(q_u)` (**A1**, `\eqref{matM}`).
- `Underactuated2DOFSystem.collocated_preFeedback_iff`,
  `Underactuated2DOFSystem.preFeedback_stateSpace_iff`: exact equivalence between the 2-DOF
  Euler-Lagrange equations `\eqref{lagr}`, the pre-feedback system `\eqref{newelsys}`, and the
  4D state-space model `\eqref{fx}`–`\eqref{gx}`.
- `Underactuated2DOFSystem.omitted_mau_term_counterexample`,
  `Underactuated2DOFSystem.omitted_c_act_uu_mismatch`: formal verification of the Section 2
  pre-feedback discrepancy (lines 411–428).
- `Underactuated2DOFSystem.annihilatorMap_comp_inputMat_eq_zero`,
  `Underactuated2DOFSystem.ker_annihilatorMap_le_range_inputMat`,
  `Underactuated2DOFSystem.gram_inputMat_isUnit`: exactness and invertibility properties of
  `g^⊥(x)` and `g(x)`.
- `lagrangianELResidual_u`, `lagrangianELResidual_a`, `non_lagrangian_obstruction`,
  `mechanicalEnergy`, `non_passive_mechanical_energy_obstruction`,
  `non_separable_potential_criterion`: structural properties 1, 2, and 3 of `\eqref{newelsys}`.

## Source correspondence

- Section 2, Assumption **A1**, equations `\eqref{lagr}`, `\eqref{matM}`,
  `\eqref{newelsys1}`, `\eqref{newelsys}`, `\eqref{fx}`, `\eqref{gx}`, and Structural Properties
  1–3 (lines 433–442) of `arXiv:2109.06724v2`.

## Formalization Notes

- Section 2 pre-feedback discrepancy (`arXiv:2109.06724v2`, lines 411–428): `\eqref{newelsys1}`
  omits the inertial coupling `+ m_{au}(q_u) q̈_a` from row 1 and writes
  `c_p q̇_a q̇_u + c_s q̇_a^2` in row 2 without `c_{act,uu}(q_u) q̇_u^2`. See
  `Papers/arxiv_2109_06724/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2109_06724

open scoped Matrix

section MechanicalProperties

namespace Underactuated2DOFSystem

variable (sys : Underactuated2DOFSystem)

/-- Symmetry of the `2 × 2` inertia matrix `M(q_u)` (`\eqref{matM}`). -/
theorem inertiaMatrix_isSymm (q_u : ℝ) : (sys.inertiaMatrix q_u).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Positive definiteness of `M(q_u)` under Assumption **A1**. -/
theorem inertiaMatrix_posDef (q_u : ℝ) : (sys.inertiaMatrix q_u).PosDef := by
  refine ⟨sys.inertiaMatrix_isSymm q_u, fun v hv => ?_⟩
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hmu : sys.m_uu q_u ≠ 0 := (sys.m_uu_pos q_u).ne'
  have hsum :
      (v.sum fun i xi => v.sum fun j xj => star xi * sys.inertiaMatrix q_u i j * xj) =
        sys.m_uu q_u * (v 0 + (sys.m_au q_u / sys.m_uu q_u) * v 1) ^ 2 +
          ((sys.m_uu q_u * sys.m_aa q_u - (sys.m_au q_u) ^ 2) / sys.m_uu q_u) * (v 1) ^ 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [Finsupp.sum_fintype, mul_zero, implies_true, Fin.sum_univ_two, star_trivial,
      inertiaMatrix_apply_00, inertiaMatrix_apply_01, inertiaMatrix_apply_10,
      inertiaMatrix_apply_11]
    field_simp [hmu]
    ring
  rw [hsum]
  have hmu_pos := sys.m_uu_pos q_u
  have hdet_pos := sys.det_inertia_pos q_u
  have h1 : 0 ≤ sys.m_uu q_u * (v 0 + (sys.m_au q_u / sys.m_uu q_u) * v 1) ^ 2 :=
    mul_nonneg hmu_pos.le (sq_nonneg _)
  rcases hne with hv0 | hv1
  · by_cases hv1' : v 1 = 0
    · simp only [hv1', mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_pos hmu_pos (sq_pos_of_ne_zero hv0)
    · have h2 : 0 < ((sys.m_uu q_u * sys.m_aa q_u - (sys.m_au q_u) ^ 2) / sys.m_uu q_u) *
          (v 1) ^ 2 :=
        mul_pos (div_pos hdet_pos hmu_pos) (sq_pos_of_ne_zero hv1')
      linarith
  · have h2 : 0 < ((sys.m_uu q_u * sys.m_aa q_u - (sys.m_au q_u) ^ 2) / sys.m_uu q_u) *
        (v 1) ^ 2 :=
      mul_pos (div_pos hdet_pos hmu_pos) (sq_pos_of_ne_zero hv1)
    linarith

/-- Positivity of the Schur complement `R(q_u) > 0` under Assumption **A1**. -/
theorem schurComplementInertia_pos (q_u : ℝ) : 0 < sys.schurComplementInertia q_u := by
  have hmu : sys.m_uu q_u ≠ 0 := (sys.m_uu_pos q_u).ne'
  have heq : sys.schurComplementInertia q_u =
      (sys.m_uu q_u * sys.m_aa q_u - (sys.m_au q_u) ^ 2) / sys.m_uu q_u := by
    rw [schurComplementInertia_def]
    field_simp [hmu]
  rw [heq]
  exact div_pos (sys.det_inertia_pos q_u) (sys.m_uu_pos q_u)

/-- Under `τ = collocatedPreFeedback q_u q_a dq_u dq_a u`, the 2-DOF Euler-Lagrange equations
`\eqref{lagr}` are algebraically equivalent to `\eqref{newelsys}`. -/
theorem collocated_preFeedback_iff (q_u q_a dq_u dq_a ddq_u ddq_a u : ℝ) :
    sys.Satisfies2DOFEulerLagrange q_u q_a dq_u dq_a ddq_u ddq_a
        (sys.collocatedPreFeedback q_u q_a dq_u dq_a u) ↔
      sys.SatisfiesPreFeedbackDynamics q_u q_a dq_u dq_a ddq_u ddq_a u := by
  have hmu : sys.m_uu q_u ≠ 0 := (sys.m_uu_pos q_u).ne'
  have hdet : sys.m_uu q_u * sys.m_aa q_u - (sys.m_au q_u) ^ 2 ≠ 0 :=
    (sys.det_inertia_pos q_u).ne'
  rw [satisfies2DOFEulerLagrange_iff, satisfiesPreFeedbackDynamics_iff]
  constructor
  · rintro ⟨heq1, heq2⟩
    have hddq_u : ddq_u =
        -(sys.m_au q_u * ddq_a + sys.c_a q_u * dq_u ^ 2 + sys.c_bar_u q_u * dq_a ^ 2 +
            sys.gradU_V q_u q_a) / sys.m_uu q_u := by
      apply eq_div_of_mul_eq hmu
      linarith
    have hddq_a : ddq_a = u := by
      rw [collocatedPreFeedback_def, schurComplementInertia_def] at heq2
      rw [hddq_u] at heq2
      field_simp [hmu] at heq2
      have hfac : (sys.m_uu q_u * sys.m_aa q_u - (sys.m_au q_u) ^ 2) * (ddq_a - u) = 0 := by
        linear_combination heq2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdet)
    refine ⟨hddq_a, ?_⟩
    rw [hddq_a] at heq1
    linarith
  · rintro ⟨hddq_a, heq1⟩
    rw [hddq_a]
    refine ⟨by linarith, ?_⟩
    have hddq_u : ddq_u =
        -(sys.c_bar_u q_u * dq_a ^ 2 + sys.c_a q_u * dq_u ^ 2 + sys.gradU_V q_u q_a +
            sys.m_au q_u * u) / sys.m_uu q_u := by
      apply eq_div_of_mul_eq hmu
      linarith
    rw [collocatedPreFeedback_def, schurComplementInertia_def, hddq_u]
    field_simp [hmu]
    ring

/-- Vector-form equivalence between `SatisfiesPreFeedbackDynamics` (`\eqref{newelsys}`) and the
4D state-space dynamics `f(x) + u g(x)` (`\eqref{fx}`, `\eqref{gx}`). -/
theorem preFeedback_stateSpace_iff (x : StateVec 4) (ddq_u ddq_a u : ℝ) :
    sys.SatisfiesPreFeedbackDynamics (x 0) (x 1) (x 2) (x 3) ddq_u ddq_a u ↔
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm
          (fun i => match i with | 0 => x 2 | 1 => x 3 | 2 => ddq_u | 3 => ddq_a) =
        sys.preFeedbackDrift x + u • sys.preFeedbackInputVec x := by
  have hmu : sys.m_uu (x 0) ≠ 0 := (sys.m_uu_pos (x 0)).ne'
  rw [satisfiesPreFeedbackDynamics_iff]
  constructor
  · rintro ⟨hddq_a, heq1⟩
    ext i
    fin_cases i
    · simp
    · simp
    · change ddq_u = sys.preFeedbackDrift x 2 + u * sys.preFeedbackInputVec x 2
      rw [preFeedbackDrift_apply_2, preFeedbackInputVec_apply_2]
      field_simp [hmu]
      linarith
    · simp [hddq_a]
  · intro hvec
    have h2 : ddq_u =
        -(1 / sys.m_uu (x 0)) * (sys.c_bar_u (x 0) * (x 3) ^ 2 +
          sys.c_a (x 0) * (x 2) ^ 2 + sys.gradU_V (x 0) (x 1)) +
          u * -(sys.m_au (x 0) / sys.m_uu (x 0)) := by
      simpa using congrArg (fun w : StateVec 4 => w 2) hvec
    have h3 : ddq_a = 0 + u * 1 := by
      simpa using congrArg (fun w : StateVec 4 => w 3) hvec
    refine ⟨by linarith, ?_⟩
    field_simp [hmu] at h2
    linarith

/-- Omitting the `m_{au}(q_u) q̈_a` term in line 412 (`\eqref{newelsys1}`) prevents
`\eqref{newelsys}` from holding whenever `m_{au}(q_u) ≠ 0` and `u ≠ 0`
(Section 2 pre-feedback discrepancy, lines 411–428). -/
theorem omitted_mau_term_counterexample {q_u q_a dq_u dq_a ddq_u ddq_a u : ℝ}
    (hmau : sys.m_au q_u ≠ 0) (hu : u ≠ 0)
    (hrow1_omitted : sys.m_uu q_u * ddq_u + sys.c_a q_u * dq_u ^ 2 +
      sys.c_bar_u q_u * dq_a ^ 2 + sys.gradU_V q_u q_a = 0) :
    ¬ sys.SatisfiesPreFeedbackDynamics q_u q_a dq_u dq_a ddq_u ddq_a u := by
  rw [satisfiesPreFeedbackDynamics_iff]
  rintro ⟨_, heq1⟩
  have hzero : sys.m_au q_u * u = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact hmau h1
  · exact hu h2

/-- Omitting the `c_{act,uu}(q_u) q̇_u^2` term from `u_{\mathrm{PL}}` (line 418) violates the
second Euler-Lagrange equation whenever `c_{act,uu}(q_u) ≠ 0` and `q̇_u ≠ 0`. -/
theorem omitted_c_act_uu_mismatch {q_u q_a dq_u dq_a ddq_u ddq_a u : ℝ}
    (hcact : sys.c_act_uu q_u ≠ 0) (hdqu : dq_u ≠ 0)
    (hpre : sys.SatisfiesPreFeedbackDynamics q_u q_a dq_u dq_a ddq_u ddq_a u) :
    ¬ sys.Satisfies2DOFEulerLagrange q_u q_a dq_u dq_a ddq_u ddq_a
        (sys.collocatedPreFeedback q_u q_a dq_u dq_a u - sys.c_act_uu q_u * dq_u ^ 2) := by
  intro hel
  have heq := (sys.collocated_preFeedback_iff q_u q_a dq_u dq_a ddq_u ddq_a u).mpr hpre
  rw [satisfies2DOFEulerLagrange_iff] at hel heq
  have hzero : sys.c_act_uu q_u * dq_u ^ 2 = 0 := by linarith [hel.2, heq.2]
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact hcact h1
  · exact hdqu (sq_eq_zero_iff.mp h2)

/-- Action of the `4 × 1` input matrix `g(x)` on a `1`-vector `u` equals `(u 0) • g(x)`. -/
@[simp]
theorem mulVecState_preFeedbackInputMat (x : StateVec 4) (u : StateVec 1) :
    mulVecState (sys.preFeedbackInputMat x) u = (u 0) • sys.preFeedbackInputVec x := by
  ext i
  fin_cases i <;>
    simp [mulVecState_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- `g^⊥(x)` annihilates the column space of `g(x)`. -/
theorem annihilatorMap_comp_inputMat_eq_zero (x : StateVec 4) (u : StateVec 1) :
    sys.annihilatorMap x (mulVecState (sys.preFeedbackInputMat x) u) = 0 := by
  ext i
  fin_cases i <;> simp

/-- Exactness of `g^⊥(x)`: `ker g^⊥(x) ≤ range g(x)`. -/
theorem ker_annihilatorMap_le_range_inputMat (x : StateVec 4) :
    LinearMap.ker (sys.annihilatorMap x) ≤
      LinearMap.range (mulVecStateLin (sys.preFeedbackInputMat x)) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hv0 : v 0 = 0 := by simpa using congrArg (fun w => w 0) hv
  have hv1 : v 1 = 0 := by simpa using congrArg (fun w => w 1) hv
  have hv2 : v 2 + (sys.m_au (x 0) / sys.m_uu (x 0)) * v 3 = 0 := by
    simpa using congrArg (fun w => w 2) hv
  refine ⟨(WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ => v 3, ?_⟩
  rw [mulVecStateLin_apply, mulVecState_preFeedbackInputMat]
  ext i
  fin_cases i
  · simp [hv0]
  · simp [hv1]
  · simp only [PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply]
    change v 3 * sys.preFeedbackInputVec x 2 = v 2
    rw [preFeedbackInputVec_apply_2]
    linarith
  · simp

/-- Invertibility of the `1 × 1` Gram matrix `g(x)ᵀ g(x)` in `\eqref{c}`. -/
theorem gram_inputMat_isUnit (x : StateVec 4) :
    IsUnit (((sys.preFeedbackInputMat x)ᵀ * sys.preFeedbackInputMat x).det) := by
  have hdet : ((sys.preFeedbackInputMat x)ᵀ * sys.preFeedbackInputMat x).det =
      1 + (sys.m_au (x 0) / sys.m_uu (x 0)) ^ 2 := by
    simp [Matrix.det_unique, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  rw [hdet]
  exact Ne.isUnit (by positivity)

end Underactuated2DOFSystem

end MechanicalProperties

section StructuralProperties

/-- Standard basis vector `eᵢ` in `StateVec 4`. -/
noncomputable def basisVec4 (i : Fin 4) : StateVec 4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun j => if j = i then 1 else 0

@[simp]
theorem basisVec4_apply (i j : Fin 4) :
    basisVec4 i j = if j = i then 1 else 0 := by rfl

/-- Coordinate embedding `(u₀, u₁, u₂, u₃) ↦ u₀ e₀ + u₁ e₁ + u₂ e₂ + u₃ e₃` in `StateVec 4`. -/
noncomputable def statePt4 (u₀ u₁ u₂ u₃ : ℝ) : StateVec 4 :=
  u₀ • basisVec4 0 + u₁ • basisVec4 1 + u₂ • basisVec4 2 + u₃ • basisVec4 3

@[simp]
theorem statePt4_apply_0 (u₀ u₁ u₂ u₃ : ℝ) : statePt4 u₀ u₁ u₂ u₃ 0 = u₀ := by
  simp [statePt4]

@[simp]
theorem statePt4_apply_1 (u₀ u₁ u₂ u₃ : ℝ) : statePt4 u₀ u₁ u₂ u₃ 1 = u₁ := by
  simp [statePt4]

@[simp]
theorem statePt4_apply_2 (u₀ u₁ u₂ u₃ : ℝ) : statePt4 u₀ u₁ u₂ u₃ 2 = u₂ := by
  simp [statePt4]

@[simp]
theorem statePt4_apply_3 (u₀ u₁ u₂ u₃ : ℝ) : statePt4 u₀ u₁ u₂ u₃ 3 = u₃ := by
  simp [statePt4]

/-- Unactuated Euler-Lagrange operator `d/dt(∂L/∂q̇_u) - ∂L/∂q_u` evaluated at state `x` and
accelerations `(ddq_u, ddq_a)`. -/
noncomputable def lagrangianELResidual_u (L : StateVec 4 → ℝ) (x : StateVec 4)
    (ddq_u ddq_a : ℝ) : ℝ :=
  let v := x 2 • basisVec4 0 + x 3 • basisVec4 1 + ddq_u • basisVec4 2 + ddq_a • basisVec4 3
  fderiv ℝ (fun y => fderiv ℝ L y (basisVec4 2)) x v - fderiv ℝ L x (basisVec4 0)

theorem lagrangianELResidual_u_def (L : StateVec 4 → ℝ) (x : StateVec 4) (ddq_u ddq_a : ℝ) :
    lagrangianELResidual_u L x ddq_u ddq_a =
      fderiv ℝ (fun y => fderiv ℝ L y (basisVec4 2)) x
        (x 2 • basisVec4 0 + x 3 • basisVec4 1 + ddq_u • basisVec4 2 + ddq_a • basisVec4 3) -
        fderiv ℝ L x (basisVec4 0) := by rfl

/-- Actuated Euler-Lagrange operator `d/dt(∂L/∂q̇_a) - ∂L/∂q_a` evaluated at state `x` and
accelerations `(ddq_u, ddq_a)`. -/
noncomputable def lagrangianELResidual_a (L : StateVec 4 → ℝ) (x : StateVec 4)
    (ddq_u ddq_a : ℝ) : ℝ :=
  let v := x 2 • basisVec4 0 + x 3 • basisVec4 1 + ddq_u • basisVec4 2 + ddq_a • basisVec4 3
  fderiv ℝ (fun y => fderiv ℝ L y (basisVec4 3)) x v - fderiv ℝ L x (basisVec4 1)

theorem lagrangianELResidual_a_def (L : StateVec 4 → ℝ) (x : StateVec 4) (ddq_u ddq_a : ℝ) :
    lagrangianELResidual_a L x ddq_u ddq_a =
      fderiv ℝ (fun y => fderiv ℝ L y (basisVec4 3)) x
        (x 2 • basisVec4 0 + x 3 • basisVec4 1 + ddq_u • basisVec4 2 + ddq_a • basisVec4 3) -
        fderiv ℝ L x (basisVec4 1) := by rfl

private lemma hasDerivAt_fderiv_basis {F : StateVec 4 → ℝ} (hF : ContDiff ℝ 1 F)
    (x₀ : StateVec 4) (e : StateVec 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (x₀ + s • e)) (fderiv ℝ F (x₀ + t • e) e) t := by
  have hline : HasDerivAt (fun s : ℝ => x₀ + s • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x₀
  have hdiff : HasFDerivAt F (fderiv ℝ F (x₀ + t • e)) (x₀ + t • e) :=
    (hF.differentiable one_ne_zero (x₀ + t • e)).hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hdiff.comp t hline.hasFDerivAt).hasDerivAt

private lemma contDiff_partial {L : StateVec 4 → ℝ} (hL : ContDiff ℝ 2 L) (e : StateVec 4) :
    ContDiff ℝ 1 (fun y => fderiv ℝ L y e) :=
  (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp (hL.fderiv_right (by norm_num))

/-- **Structural Property 1** (Section 2, line 433): if `c̄_u(q_u) ≠ 0`, there does not exist a
`C²` Lagrangian `L : StateVec 4 → ℝ` whose 2-DOF Euler-Lagrange equations agree with
`\eqref{newelsys}` at `u = 0` on a neighborhood `(q_u - ε, q_u + ε)` of `q_u`. -/
theorem non_lagrangian_obstruction (sys : Underactuated2DOFSystem) {q_u ε : ℝ}
    (hε : 0 < ε) (hc : sys.c_bar_u q_u ≠ 0) :
    ¬ ∃ L : StateVec 4 → ℝ, ContDiff ℝ 2 L ∧
      ∀ (x : StateVec 4) (ddq_u ddq_a : ℝ), x 0 ∈ Set.Ioo (q_u - ε) (q_u + ε) →
        lagrangianELResidual_u L x ddq_u ddq_a =
          sys.m_uu (x 0) * ddq_u + sys.c_bar_u (x 0) * (x 3) ^ 2 +
            sys.c_a (x 0) * (x 2) ^ 2 + sys.gradU_V (x 0) (x 1) ∧
        lagrangianELResidual_a L x ddq_u ddq_a = ddq_a := by
  rintro ⟨L, hL, hEL⟩
  let g2 : StateVec 4 → ℝ := fun y => fderiv ℝ L y (basisVec4 2)
  let g3 : StateVec 4 → ℝ := fun y => fderiv ℝ L y (basisVec4 3)
  have hg2_c1 : ContDiff ℝ 1 g2 := contDiff_partial hL (basisVec4 2)
  have hg3_c1 : ContDiff ℝ 1 g3 := contDiff_partial hL (basisVec4 3)
  have hL_c1 : ContDiff ℝ 1 L := hL.of_le (by norm_num)
  have hg3_e3 : ∀ y : StateVec 4, y 0 ∈ Set.Ioo (q_u - ε) (q_u + ε) →
      fderiv ℝ g3 y (basisVec4 3) = 1 := by
    intro y hy
    have h1 := (hEL y 0 1 hy).2
    have h0 := (hEL y 0 0 hy).2
    have heq1 : lagrangianELResidual_a L y 0 1 - lagrangianELResidual_a L y 0 0 = 1 := by
      linarith
    rw [lagrangianELResidual_a_def, lagrangianELResidual_a_def] at heq1
    have hdiff_lin :
        fderiv ℝ g3 y (y 2 • basisVec4 0 + y 3 • basisVec4 1 + (0 : ℝ) • basisVec4 2 +
            (1 : ℝ) • basisVec4 3) -
          fderiv ℝ g3 y (y 2 • basisVec4 0 + y 3 • basisVec4 1 + (0 : ℝ) • basisVec4 2 +
            (0 : ℝ) • basisVec4 3) = fderiv ℝ g3 y (basisVec4 3) := by
      rw [← map_sub]
      congr 1
      module
    rw [← hdiff_lin]
    change fderiv ℝ (fun z => fderiv ℝ L z (basisVec4 3)) y _ -
      fderiv ℝ (fun z => fderiv ℝ L z (basisVec4 3)) y _ = 1
    linarith
  have hg3_e2 : ∀ y : StateVec 4, y 0 ∈ Set.Ioo (q_u - ε) (q_u + ε) →
      fderiv ℝ g3 y (basisVec4 2) = 0 := by
    intro y hy
    have h1 := (hEL y 1 0 hy).2
    have h0 := (hEL y 0 0 hy).2
    have heq1 : lagrangianELResidual_a L y 1 0 - lagrangianELResidual_a L y 0 0 = 0 := by
      linarith
    rw [lagrangianELResidual_a_def, lagrangianELResidual_a_def] at heq1
    have hdiff_lin :
        fderiv ℝ g3 y (y 2 • basisVec4 0 + y 3 • basisVec4 1 + (1 : ℝ) • basisVec4 2 +
            (0 : ℝ) • basisVec4 3) -
          fderiv ℝ g3 y (y 2 • basisVec4 0 + y 3 • basisVec4 1 + (0 : ℝ) • basisVec4 2 +
            (0 : ℝ) • basisVec4 3) = fderiv ℝ g3 y (basisVec4 2) := by
      rw [← map_sub]
      congr 1
      module
    rw [← hdiff_lin]
    change fderiv ℝ (fun z => fderiv ℝ L z (basisVec4 3)) y _ -
      fderiv ℝ (fun z => fderiv ℝ L z (basisVec4 3)) y _ = 0
    linarith
  have hg3_formula : ∀ (u₀ u₁ u₂ w : ℝ), u₀ ∈ Set.Ioo (q_u - ε) (q_u + ε) →
      g3 (statePt4 u₀ u₁ u₂ w) = w + g3 (statePt4 u₀ u₁ 0 0) := by
    intro u₀ u₁ u₂ w hu₀
    have hw_eq : g3 (statePt4 u₀ u₁ u₂ w) = w + g3 (statePt4 u₀ u₁ u₂ 0) := by
      let f : ℝ → ℝ := fun s => g3 (statePt4 u₀ u₁ u₂ 0 + s • basisVec4 3) - s
      have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
        intro s
        have hy : (statePt4 u₀ u₁ u₂ 0 + s • basisVec4 3) 0 ∈ Set.Ioo (q_u - ε) (q_u + ε) := by
          simpa using hu₀
        have hd := (hasDerivAt_fderiv_basis hg3_c1 (statePt4 u₀ u₁ u₂ 0) (basisVec4 3) s).fun_sub
          (hasDerivAt_id s)
        simpa [f, hg3_e3 _ hy] using hd
      have hconst := is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
        (fun s => (hf_deriv s).deriv) w 0
      have hpt : statePt4 u₀ u₁ u₂ 0 + w • basisVec4 3 = statePt4 u₀ u₁ u₂ w := by
        simp [statePt4, add_assoc]
      have hpt0 : statePt4 u₀ u₁ u₂ 0 + (0 : ℝ) • basisVec4 3 = statePt4 u₀ u₁ u₂ 0 := by simp
      dsimp [f] at hconst
      rw [hpt, hpt0, sub_zero] at hconst
      linarith
    have hu2_eq : g3 (statePt4 u₀ u₁ u₂ 0) = g3 (statePt4 u₀ u₁ 0 0) := by
      let f : ℝ → ℝ := fun s => g3 (statePt4 u₀ u₁ 0 0 + s • basisVec4 2)
      have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
        intro s
        have hy : (statePt4 u₀ u₁ 0 0 + s • basisVec4 2) 0 ∈ Set.Ioo (q_u - ε) (q_u + ε) := by
          simpa using hu₀
        have hd := hasDerivAt_fderiv_basis hg3_c1 (statePt4 u₀ u₁ 0 0) (basisVec4 2) s
        simpa [f, hg3_e2 _ hy] using hd
      have hconst := is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
        (fun s => (hf_deriv s).deriv) u₂ 0
      have hpt : statePt4 u₀ u₁ 0 0 + u₂ • basisVec4 2 = statePt4 u₀ u₁ u₂ 0 := by
        simp [statePt4]
      have hpt0 : statePt4 u₀ u₁ 0 0 + (0 : ℝ) • basisVec4 2 = statePt4 u₀ u₁ 0 0 := by simp
      dsimp [f] at hconst
      rwa [hpt, hpt0] at hconst
    linarith
  have hL_formula : ∀ (u₀ u₁ u₂ w : ℝ), u₀ ∈ Set.Ioo (q_u - ε) (q_u + ε) →
      L (statePt4 u₀ u₁ u₂ w) =
        L (statePt4 u₀ u₁ u₂ 0) + g3 (statePt4 u₀ u₁ 0 0) * w + (1 / 2) * w ^ 2 := by
    intro u₀ u₁ u₂ w hu₀
    let α : ℝ := g3 (statePt4 u₀ u₁ 0 0)
    let F : ℝ → ℝ := fun s =>
      L (statePt4 u₀ u₁ u₂ 0 + s • basisVec4 3) - (α * s + (1 / 2) * s ^ 2)
    have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := by
      intro s
      have hd1 := hasDerivAt_fderiv_basis hL_c1 (statePt4 u₀ u₁ u₂ 0) (basisVec4 3) s
      have hpt : statePt4 u₀ u₁ u₂ 0 + s • basisVec4 3 = statePt4 u₀ u₁ u₂ s := by
        simp [statePt4, add_assoc]
      rw [hpt] at hd1
      have hd1' : HasDerivAt (fun r => L (statePt4 u₀ u₁ u₂ 0 + r • basisVec4 3))
          (s + α) s := by
        have hg3_eq : fderiv ℝ L (statePt4 u₀ u₁ u₂ s) (basisVec4 3) = s + α :=
          hg3_formula u₀ u₁ u₂ s hu₀
        rwa [hg3_eq] at hd1
      have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
        simpa [sq, two_mul] using (hasDerivAt_id s).fun_mul (hasDerivAt_id s)
      have hd2 : HasDerivAt (fun r : ℝ => α * r + (1 / 2) * r ^ 2) (α + s) s := by
        have hlin : HasDerivAt (fun r : ℝ => α * r) α s := by
          simpa [mul_one] using (hasDerivAt_id s).const_mul α
        have hhalf : HasDerivAt (fun r : ℝ => (1 / 2 : ℝ) * r ^ 2) s s := by
          convert hsq.const_mul (1 / 2 : ℝ) using 1
          ring
        exact hlin.fun_add hhalf
      convert hd1'.fun_sub hd2 using 1
      ring
    have hconst := is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
      (fun s => (hF_deriv s).deriv) w 0
    have hpt : statePt4 u₀ u₁ u₂ 0 + w • basisVec4 3 = statePt4 u₀ u₁ u₂ w := by
      simp [statePt4, add_assoc]
    have hpt0 : statePt4 u₀ u₁ u₂ 0 + (0 : ℝ) • basisVec4 3 = statePt4 u₀ u₁ u₂ 0 := by simp
    dsimp [F] at hconst
    rw [hpt, hpt0] at hconst
    linarith
  have hqu_mem : q_u ∈ Set.Ioo (q_u - ε) (q_u + ε) := ⟨by linarith, by linarith⟩
  have h_e0_affine : ∀ w : ℝ,
      fderiv ℝ L (statePt4 q_u 0 0 w) (basisVec4 0) =
        fderiv ℝ L (statePt4 q_u 0 0 0) (basisVec4 0) +
          fderiv ℝ g3 (statePt4 q_u 0 0 0) (basisVec4 0) * w := by
    intro w
    have hball : Set.Ioo (q_u - ε) (q_u + ε) ∈ nhds q_u := isOpen_Ioo.mem_nhds hqu_mem
    have hev_eq :
        (fun u₀ => L (statePt4 u₀ 0 0 w)) =ᶠ[nhds q_u]
        (fun u₀ => L (statePt4 u₀ 0 0 0) + g3 (statePt4 u₀ 0 0 0) * w + (1 / 2) * w ^ 2) := by
      filter_upwards [hball] with u₀ hu₀
      exact hL_formula u₀ 0 0 w hu₀
    have hd_lhs : HasDerivAt (fun u₀ => L (statePt4 u₀ 0 0 w))
        (fderiv ℝ L (statePt4 q_u 0 0 w) (basisVec4 0)) q_u := by
      have h1 := hasDerivAt_fderiv_basis hL_c1 (statePt4 0 0 0 w) (basisVec4 0) q_u
      have hfun : (fun s : ℝ => L (statePt4 0 0 0 w + s • basisVec4 0)) =
          (fun s => L (statePt4 s 0 0 w)) := by
        ext s; congr 1; simp [statePt4]; abel
      have hpt : statePt4 0 0 0 w + q_u • basisVec4 0 = statePt4 q_u 0 0 w := by
        simp [statePt4]; abel
      rw [hfun, hpt] at h1
      exact h1
    have hd_L0 : HasDerivAt (fun u₀ => L (statePt4 u₀ 0 0 0))
        (fderiv ℝ L (statePt4 q_u 0 0 0) (basisVec4 0)) q_u := by
      have h1 := hasDerivAt_fderiv_basis hL_c1 (statePt4 0 0 0 0) (basisVec4 0) q_u
      have hfun : (fun s : ℝ => L (statePt4 0 0 0 0 + s • basisVec4 0)) =
          (fun s => L (statePt4 s 0 0 0)) := by
        ext s; congr 1; simp [statePt4]
      have hpt : statePt4 0 0 0 0 + q_u • basisVec4 0 = statePt4 q_u 0 0 0 := by
        simp [statePt4]
      rw [hfun, hpt] at h1
      exact h1
    have hd_g3 : HasDerivAt (fun u₀ => g3 (statePt4 u₀ 0 0 0))
        (fderiv ℝ g3 (statePt4 q_u 0 0 0) (basisVec4 0)) q_u := by
      have h1 := hasDerivAt_fderiv_basis hg3_c1 (statePt4 0 0 0 0) (basisVec4 0) q_u
      have hfun : (fun s : ℝ => g3 (statePt4 0 0 0 0 + s • basisVec4 0)) =
          (fun s => g3 (statePt4 s 0 0 0)) := by
        ext s; congr 1; simp [statePt4]
      have hpt : statePt4 0 0 0 0 + q_u • basisVec4 0 = statePt4 q_u 0 0 0 := by
        simp [statePt4]
      rw [hfun, hpt] at h1
      exact h1
    have hd_rhs : HasDerivAt
        (fun u₀ => L (statePt4 u₀ 0 0 0) + g3 (statePt4 u₀ 0 0 0) * w + (1 / 2) * w ^ 2)
        (fderiv ℝ L (statePt4 q_u 0 0 0) (basisVec4 0) +
          fderiv ℝ g3 (statePt4 q_u 0 0 0) (basisVec4 0) * w) q_u :=
      (hd_L0.fun_add (hd_g3.mul_const w)).add_const ((1 / 2) * w ^ 2)
    exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev_eq)
  have hg2_indep : ∀ u₁ w : ℝ, g2 (statePt4 q_u u₁ 0 w) = g2 (statePt4 q_u u₁ 0 0) := by
    intro u₁ w
    have hfun : (fun u₂ => L (statePt4 q_u u₁ u₂ w)) =
        (fun u₂ => L (statePt4 q_u u₁ u₂ 0) + g3 (statePt4 q_u u₁ 0 0) * w + (1 / 2) * w ^ 2) := by
      ext u₂
      exact hL_formula q_u u₁ u₂ w hqu_mem
    have hd_lhs : HasDerivAt (fun u₂ => L (statePt4 q_u u₁ u₂ w))
        (g2 (statePt4 q_u u₁ 0 w)) 0 := by
      have h1 := hasDerivAt_fderiv_basis hL_c1 (statePt4 q_u u₁ 0 w) (basisVec4 2) 0
      have hfun2 : (fun s : ℝ => L (statePt4 q_u u₁ 0 w + s • basisVec4 2)) =
          (fun s => L (statePt4 q_u u₁ s w)) := by
        ext s; congr 1; simp [statePt4]; abel
      have hpt : statePt4 q_u u₁ 0 w + (0 : ℝ) • basisVec4 2 = statePt4 q_u u₁ 0 w := by simp
      rw [hfun2, hpt] at h1
      exact h1
    have hd_rhs : HasDerivAt
        (fun u₂ => L (statePt4 q_u u₁ u₂ 0) + g3 (statePt4 q_u u₁ 0 0) * w + (1 / 2) * w ^ 2)
        (g2 (statePt4 q_u u₁ 0 0)) 0 := by
      have h1 := hasDerivAt_fderiv_basis hL_c1 (statePt4 q_u u₁ 0 0) (basisVec4 2) 0
      have hfun2 : (fun s : ℝ => L (statePt4 q_u u₁ 0 0 + s • basisVec4 2)) =
          (fun s => L (statePt4 q_u u₁ s 0)) := by
        ext s; congr 1; simp [statePt4]
      have hpt : statePt4 q_u u₁ 0 0 + (0 : ℝ) • basisVec4 2 = statePt4 q_u u₁ 0 0 := by simp
      rw [hfun2, hpt] at h1
      exact (h1.add_const _).add_const _
    rw [hfun] at hd_lhs
    exact hd_lhs.unique hd_rhs
  have hg2_e1_indep : ∀ w : ℝ,
      fderiv ℝ g2 (statePt4 q_u 0 0 w) (basisVec4 1) =
        fderiv ℝ g2 (statePt4 q_u 0 0 0) (basisVec4 1) := by
    intro w
    have hd_lhs : HasDerivAt (fun u₁ => g2 (statePt4 q_u u₁ 0 w))
        (fderiv ℝ g2 (statePt4 q_u 0 0 w) (basisVec4 1)) 0 := by
      have h1 := hasDerivAt_fderiv_basis hg2_c1 (statePt4 q_u 0 0 w) (basisVec4 1) 0
      have hfun1 : (fun s : ℝ => g2 (statePt4 q_u 0 0 w + s • basisVec4 1)) =
          (fun s => g2 (statePt4 q_u s 0 w)) := by
        ext s; congr 1; simp [statePt4]; abel
      have hpt : statePt4 q_u 0 0 w + (0 : ℝ) • basisVec4 1 = statePt4 q_u 0 0 w := by simp
      rw [hfun1, hpt] at h1
      exact h1
    have hd_rhs : HasDerivAt (fun u₁ => g2 (statePt4 q_u u₁ 0 0))
        (fderiv ℝ g2 (statePt4 q_u 0 0 0) (basisVec4 1)) 0 := by
      have h1 := hasDerivAt_fderiv_basis hg2_c1 (statePt4 q_u 0 0 0) (basisVec4 1) 0
      have hfun1 : (fun s : ℝ => g2 (statePt4 q_u 0 0 0 + s • basisVec4 1)) =
          (fun s => g2 (statePt4 q_u s 0 0)) := by
        ext s; congr 1; simp [statePt4]
      have hpt : statePt4 q_u 0 0 0 + (0 : ℝ) • basisVec4 1 = statePt4 q_u 0 0 0 := by simp
      rw [hfun1, hpt] at h1
      exact h1
    have hfun : (fun u₁ => g2 (statePt4 q_u u₁ 0 w)) = (fun u₁ => g2 (statePt4 q_u u₁ 0 0)) := by
      ext u₁; exact hg2_indep u₁ w
    rw [hfun] at hd_lhs
    exact hd_lhs.unique hd_rhs
  have hEL_affine : ∀ w : ℝ,
      sys.c_bar_u q_u * w ^ 2 + sys.gradU_V q_u 0 =
        w * fderiv ℝ g2 (statePt4 q_u 0 0 0) (basisVec4 1) -
          (fderiv ℝ L (statePt4 q_u 0 0 0) (basisVec4 0) +
            fderiv ℝ g3 (statePt4 q_u 0 0 0) (basisVec4 0) * w) := by
    intro w
    have hy0 : (statePt4 q_u 0 0 w) 0 ∈ Set.Ioo (q_u - ε) (q_u + ε) := by simpa using hqu_mem
    have h := (hEL (statePt4 q_u 0 0 w) 0 0 hy0).1
    rw [lagrangianELResidual_u_def] at h
    have hv : (statePt4 q_u 0 0 w) 2 • basisVec4 0 + (statePt4 q_u 0 0 w) 3 • basisVec4 1 +
        (0 : ℝ) • basisVec4 2 + (0 : ℝ) • basisVec4 3 = w • basisVec4 1 := by
      simp
    have hlhs : fderiv ℝ (fun y => fderiv ℝ L y (basisVec4 2)) (statePt4 q_u 0 0 w)
          (w • basisVec4 1) - fderiv ℝ L (statePt4 q_u 0 0 w) (basisVec4 0) =
        w * fderiv ℝ g2 (statePt4 q_u 0 0 0) (basisVec4 1) -
          (fderiv ℝ L (statePt4 q_u 0 0 0) (basisVec4 0) +
            fderiv ℝ g3 (statePt4 q_u 0 0 0) (basisVec4 0) * w) := by
      change fderiv ℝ g2 (statePt4 q_u 0 0 w) (w • basisVec4 1) -
        fderiv ℝ L (statePt4 q_u 0 0 w) (basisVec4 0) = _
      rw [map_smul, smul_eq_mul, hg2_e1_indep w, h_e0_affine w]
    rw [hv] at h
    have hrhs : sys.m_uu ((statePt4 q_u 0 0 w) 0) * 0 +
        sys.c_bar_u ((statePt4 q_u 0 0 w) 0) * ((statePt4 q_u 0 0 w) 3) ^ 2 +
        sys.c_a ((statePt4 q_u 0 0 w) 0) * ((statePt4 q_u 0 0 w) 2) ^ 2 +
        sys.gradU_V ((statePt4 q_u 0 0 w) 0) ((statePt4 q_u 0 0 w) 1) =
        sys.c_bar_u q_u * w ^ 2 + sys.gradU_V q_u 0 := by
      simp
    linarith [h, hlhs, hrhs]
  have h1 := hEL_affine 1
  have h0 := hEL_affine 0
  have hm1 := hEL_affine (-1)
  have hc0 : 2 * sys.c_bar_u q_u = 0 := by linarith
  exact hc (by linarith)

/-- Mechanical kinetic-plus-potential energy function
`H(x) = ½ (M_{uu}(x₁) x₃² + 2 M_{au}(x₁) x₃ x₄ + M_{aa}(x₁) x₄²) + Ṽ(x₁, x₂)`. -/
noncomputable def mechanicalEnergy (M_uu M_au M_aa : ℝ → ℝ) (V_tilde : ℝ → ℝ → ℝ)
    (x : StateVec 4) : ℝ :=
  (1 / 2) * (M_uu (x 0) * (x 2) ^ 2 + 2 * M_au (x 0) * x 2 * x 3 + M_aa (x 0) * (x 3) ^ 2) +
    V_tilde (x 0) (x 1)

theorem mechanicalEnergy_def (M_uu M_au M_aa : ℝ → ℝ) (V_tilde : ℝ → ℝ → ℝ) (x : StateVec 4) :
    mechanicalEnergy M_uu M_au M_aa V_tilde x =
      (1 / 2) * (M_uu (x 0) * (x 2) ^ 2 + 2 * M_au (x 0) * x 2 * x 3 +
        M_aa (x 0) * (x 3) ^ 2) + V_tilde (x 0) (x 1) := by rfl

/-- Time derivative of `mechanicalEnergy` along `ẋ = f(x) + u g(x)`. -/
noncomputable def mechanicalEnergyRate (M_uu M_au M_aa M_uu' M_au' M_aa' : ℝ → ℝ)
    (gV_u gV_a : ℝ → ℝ → ℝ) (sys : Underactuated2DOFSystem) (x : StateVec 4) (u : ℝ) : ℝ :=
  let v := sys.preFeedbackDrift x + u • sys.preFeedbackInputVec x
  (1 / 2) * (M_uu' (x 0) * (x 2) ^ 2 + 2 * M_au' (x 0) * x 2 * x 3 +
      M_aa' (x 0) * (x 3) ^ 2) * v 0 +
    (M_uu (x 0) * x 2 + M_au (x 0) * x 3) * v 2 +
    (M_au (x 0) * x 2 + M_aa (x 0) * x 3) * v 3 +
    gV_u (x 0) (x 1) * v 0 + gV_a (x 0) (x 1) * v 1

theorem mechanicalEnergyRate_def (M_uu M_au M_aa M_uu' M_au' M_aa' : ℝ → ℝ)
    (gV_u gV_a : ℝ → ℝ → ℝ) (sys : Underactuated2DOFSystem) (x : StateVec 4) (u : ℝ) :
    mechanicalEnergyRate M_uu M_au M_aa M_uu' M_au' M_aa' gV_u gV_a sys x u =
      let v := sys.preFeedbackDrift x + u • sys.preFeedbackInputVec x
      (1 / 2) * (M_uu' (x 0) * (x 2) ^ 2 + 2 * M_au' (x 0) * x 2 * x 3 +
          M_aa' (x 0) * (x 3) ^ 2) * v 0 +
        (M_uu (x 0) * x 2 + M_au (x 0) * x 3) * v 2 +
        (M_au (x 0) * x 2 + M_aa (x 0) * x 3) * v 3 +
        gV_u (x 0) (x 1) * v 0 + gV_a (x 0) (x 1) * v 1 := by rfl

/-- Exact chain rule for `mechanicalEnergy` along any trajectory of `ẋ = f(x) + u g(x)`. -/
theorem hasDerivAt_mechanicalEnergy {M_uu M_au M_aa M_uu' M_au' M_aa' : ℝ → ℝ}
    {V_tilde gV_u gV_a : ℝ → ℝ → ℝ} {sys : Underactuated2DOFSystem}
    {x : ℝ → StateVec 4} {t u : ℝ}
    (hx : HasDerivAt x (sys.preFeedbackDrift (x t) + u • sys.preFeedbackInputVec (x t)) t)
    (hM_uu : HasDerivAt M_uu (M_uu' (x t 0)) (x t 0))
    (hM_au : HasDerivAt M_au (M_au' (x t 0)) (x t 0))
    (hM_aa : HasDerivAt M_aa (M_aa' (x t 0)) (x t 0))
    (hV : HasFDerivAt (Function.uncurry V_tilde)
      (gV_u (x t 0) (x t 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gV_a (x t 0) (x t 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x t 0, x t 1)) :
    HasDerivAt (fun s => mechanicalEnergy M_uu M_au M_aa V_tilde (x s))
      (mechanicalEnergyRate M_uu M_au M_aa M_uu' M_au' M_aa' gV_u gV_a sys (x t) u) t := by
  let v := sys.preFeedbackDrift (x t) + u • sys.preFeedbackInputVec (x t)
  have hx0 : HasDerivAt (fun s => x s 0) (v 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt t hx
  have hx1 : HasDerivAt (fun s => x s 1) (v 1) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp_hasDerivAt t hx
  have hx2 : HasDerivAt (fun s => x s 2) (v 2) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt t hx
  have hx3 : HasDerivAt (fun s => x s 3) (v 3) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt t hx
  have hMu : HasDerivAt (fun s => M_uu (x s 0)) (M_uu' (x t 0) * v 0) t :=
    HasDerivAt.comp t hM_uu hx0
  have hMa : HasDerivAt (fun s => M_au (x s 0)) (M_au' (x t 0) * v 0) t :=
    HasDerivAt.comp t hM_au hx0
  have hMaa : HasDerivAt (fun s => M_aa (x s 0)) (M_aa' (x t 0) * v 0) t :=
    HasDerivAt.comp t hM_aa hx0
  have hx2sq : HasDerivAt (fun s => (x s 2) ^ 2) (2 * x t 2 * v 2) t := by
    convert hx2.fun_mul hx2 using 1
    · ext s; ring
    · ring
  have hx3sq : HasDerivAt (fun s => (x s 3) ^ 2) (2 * x t 3 * v 3) t := by
    convert hx3.fun_mul hx3 using 1
    · ext s; ring
    · ring
  have ht1 := hMu.fun_mul hx2sq
  have ht2 := ((hMa.const_mul 2).fun_mul hx2).fun_mul hx3
  have ht3 := hMaa.fun_mul hx3sq
  have hkin := ((ht1.fun_add ht2).fun_add ht3).const_mul (1 / 2)
  have hpair : HasDerivAt (fun s => (x s 0, x s 1)) (v 0, v 1) t := hx0.prodMk hx1
  have hpot : HasDerivAt (fun s => V_tilde (x s 0) (x s 1))
      (gV_u (x t 0) (x t 1) * v 0 + gV_a (x t 0) (x t 1) * v 1) t := by
    simpa [Function.comp_def, smul_eq_mul] using HasFDerivAt.comp_hasDerivAt t hV hpair
  convert hkin.fun_add hpot using 1
  · ext s; exact (mechanicalEnergy_def M_uu M_au M_aa V_tilde (x s)).symm
  · rw [mechanicalEnergyRate_def]
    dsimp [v]
    ring

/-- **Structural Property 2** (Section 2, line 440): when `m_{au}(q_u) ≠ 0` and `c̄_u(q_u) ≠ 0`,
no mechanical total energy `H(q, q̇) = ½ q̇ᵀ M̃(q_u) q̇ + Ṽ(q)` with `M̃_{uu}(q_u) > 0` verifies
passivity `Ḣ ≤ q̇_a u` along `\eqref{newelsys}`. -/
theorem non_passive_mechanical_energy_obstruction (sys : Underactuated2DOFSystem)
    {q_u q_a : ℝ} (hmau : sys.m_au q_u ≠ 0) (hc : sys.c_bar_u q_u ≠ 0)
    {M_uu M_au M_aa M_uu' M_au' M_aa' : ℝ → ℝ} {gV_u gV_a : ℝ → ℝ → ℝ}
    (hM_uu_pos : 0 < M_uu q_u) :
    ¬ ∀ (dq_u dq_a u : ℝ),
      mechanicalEnergyRate M_uu M_au M_aa M_uu' M_au' M_aa' gV_u gV_a sys
        (statePt4 q_u q_a dq_u dq_a) u ≤ dq_a * u := by
  intro hpass
  have hmu : sys.m_uu q_u ≠ 0 := (sys.m_uu_pos q_u).ne'
  have hrate_coeff : ∀ dq_u dq_a u : ℝ,
      mechanicalEnergyRate M_uu M_au M_aa M_uu' M_au' M_aa' gV_u gV_a sys
        (statePt4 q_u q_a dq_u dq_a) u =
      mechanicalEnergyRate M_uu M_au M_aa M_uu' M_au' M_aa' gV_u gV_a sys
        (statePt4 q_u q_a dq_u dq_a) 0 +
      ((M_au q_u - M_uu q_u * (sys.m_au q_u / sys.m_uu q_u)) * dq_u +
        (M_aa q_u - M_au q_u * (sys.m_au q_u / sys.m_uu q_u)) * dq_a) * u := by
    intro dq_u dq_a u
    rw [mechanicalEnergyRate_def, mechanicalEnergyRate_def]
    simp only [statePt4_apply_0, statePt4_apply_1, statePt4_apply_2, statePt4_apply_3,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Underactuated2DOFSystem.preFeedbackDrift_apply_0,
      Underactuated2DOFSystem.preFeedbackDrift_apply_1,
      Underactuated2DOFSystem.preFeedbackDrift_apply_2,
      Underactuated2DOFSystem.preFeedbackDrift_apply_3,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_0,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_1,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_2,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_3]
    ring
  have hlin_u : ∀ dq_u dq_a : ℝ,
      (M_au q_u - M_uu q_u * (sys.m_au q_u / sys.m_uu q_u)) * dq_u +
        (M_aa q_u - M_au q_u * (sys.m_au q_u / sys.m_uu q_u)) * dq_a = dq_a := by
    intro dq_u dq_a
    set A := mechanicalEnergyRate M_uu M_au M_aa M_uu' M_au' M_aa' gV_u gV_a sys
      (statePt4 q_u q_a dq_u dq_a) 0
    set B := (M_au q_u - M_uu q_u * (sys.m_au q_u / sys.m_uu q_u)) * dq_u +
      (M_aa q_u - M_au q_u * (sys.m_au q_u / sys.m_uu q_u)) * dq_a
    have hu_le : ∀ u : ℝ, (B - dq_a) * u ≤ -A := fun u => by
      have hp := hpass dq_u dq_a u
      rw [hrate_coeff dq_u dq_a u] at hp
      linarith
    by_contra hne
    have hp1 := hu_le ((-A + 1) / (B - dq_a))
    have hmul : (B - dq_a) * ((-A + 1) / (B - dq_a)) = -A + 1 :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr hne)
    linarith
  have hMau_eq : M_au q_u = M_uu q_u * (sys.m_au q_u / sys.m_uu q_u) := by
    have h1 := hlin_u 1 0
    linarith
  have hMau_ne : M_au q_u ≠ 0 := by
    rw [hMau_eq]
    exact mul_ne_zero hM_uu_pos.ne' (div_ne_zero hmau hmu)
  have hdrift : ∀ dq_a : ℝ,
      mechanicalEnergyRate M_uu M_au M_aa M_uu' M_au' M_aa' gV_u gV_a sys
        (statePt4 q_u q_a 0 dq_a) 0 =
      -(M_au q_u / sys.m_uu q_u) * sys.c_bar_u q_u * dq_a ^ 3 +
        (gV_a q_u q_a - (M_au q_u / sys.m_uu q_u) * sys.gradU_V q_u q_a) * dq_a := by
    intro dq_a
    rw [mechanicalEnergyRate_def]
    simp only [statePt4_apply_0, statePt4_apply_1, statePt4_apply_2, statePt4_apply_3,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Underactuated2DOFSystem.preFeedbackDrift_apply_0,
      Underactuated2DOFSystem.preFeedbackDrift_apply_1,
      Underactuated2DOFSystem.preFeedbackDrift_apply_2,
      Underactuated2DOFSystem.preFeedbackDrift_apply_3,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_0,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_1,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_2,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_3]
    ring
  have hodd_le : ∀ dq_a : ℝ,
      -(M_au q_u / sys.m_uu q_u) * sys.c_bar_u q_u * dq_a ^ 3 +
        (gV_a q_u q_a - (M_au q_u / sys.m_uu q_u) * sys.gradU_V q_u q_a) * dq_a ≤ 0 := by
    intro dq_a
    have h := hpass 0 dq_a 0
    rw [mul_zero, hdrift dq_a] at h
    exact h
  have hcubic : ∀ dq_a : ℝ,
      -(M_au q_u / sys.m_uu q_u) * sys.c_bar_u q_u * dq_a ^ 3 +
        (gV_a q_u q_a - (M_au q_u / sys.m_uu q_u) * sys.gradU_V q_u q_a) * dq_a = 0 := by
    intro dq_a
    have hpos := hodd_le dq_a
    have hneg := hodd_le (-dq_a)
    linarith [show (-dq_a) ^ 3 = -(dq_a ^ 3) by ring]
  have h1 := hcubic 1
  have h2 := hcubic 2
  have hzero : -(M_au q_u / sys.m_uu q_u) * sys.c_bar_u q_u = 0 := by linarith
  exact (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hMau_ne hmu)) hc) hzero

/-- **Structural Property 3** (Section 2, line 441): if `∇_u V_u(q_u, q_a)` varies with `q_a`,
then `V_u` cannot be decomposed as a separable sum `V_x(q_a) + V_y(q_u)`. -/
theorem non_separable_potential_criterion (sys : Underactuated2DOFSystem)
    {q_u q_a₁ q_a₂ : ℝ}
    (hne : sys.gradU_V q_u q_a₁ ≠ sys.gradU_V q_u q_a₂) :
    ¬ ∃ (V_x V_y : ℝ → ℝ), ∀ u a : ℝ, sys.V_u u a = V_x a + V_y u := by
  rintro ⟨V_x, V_y, hsep⟩
  have h1 : HasDerivAt (fun u => V_x q_a₁ + V_y u) (sys.gradU_V q_u q_a₁) q_u := by
    have heq : (fun u => V_x q_a₁ + V_y u) = (fun u => sys.V_u u q_a₁) := by
      ext u; exact (hsep u q_a₁).symm
    rw [heq]; exact sys.hasDerivAt_V_u q_u q_a₁
  have h2 : HasDerivAt (fun u => V_x q_a₂ + V_y u) (sys.gradU_V q_u q_a₂) q_u := by
    have heq : (fun u => V_x q_a₂ + V_y u) = (fun u => sys.V_u u q_a₂) := by
      ext u; exact (hsep u q_a₂).symm
    rw [heq]; exact sys.hasDerivAt_V_u q_u q_a₂
  have h1' : HasDerivAt V_y (sys.gradU_V q_u q_a₁) q_u := by
    simpa using h1.const_add (-V_x q_a₁)
  have h2' : HasDerivAt V_y (sys.gradU_V q_u q_a₂) q_u := by
    simpa using h2.const_add (-V_x q_a₂)
  exact hne (h1'.unique h2')

end StructuralProperties

end Papers.arxiv_2109_06724
