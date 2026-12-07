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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2109_06724.ConservativePeriodicOrbits
public import Papers.arxiv_2109_06724.Defs
public import Papers.arxiv_2109_06724.EnergyDecayComparison
public import Papers.arxiv_2109_06724.MultiDOFMechanical
public import Papers.arxiv_2109_06724.TargetPotentialWell
public import Papers.arxiv_2109_06724.UnderactuatedMechanical

/-!
# 2-DOF Embedding, 3-DOF Furuta–Reaction-Wheel Instantiation, and Serial-Arm A1 Obstruction

Provides the canonical embedding `Underactuated2DOFSystem.toNDOF` at `d = 1`, a physical
Euler–Lagrange Christoffel-consistent 3-DOF (`d = 2`) Furuta pendulum with coaxial actuated
reaction wheel (`furutaReactionWheel3DOF`) satisfying Assumption **A1**, its lifted periodic orbits,
global closed-loop attractivity/boundedness, non-vacuous off-manifold global forward trajectory
existence via `ODE.existsUnique_globalForward_of_compactTrapping`, and the structural obstruction
showing that a serial 3-link rotary double pendulum violates **A1**.

## Main declarations

- `Underactuated2DOFSystem.toNDOF`: canonical embedding of `Underactuated2DOFSystem` at `d = 1`.
- `furutaReactionWheel3DOF`, `furutaReactionWheel3DOF_eulerLagrange_consistent`,
  `furutaReactionWheel3DOF_matching`: Euler–Lagrange Christoffel consistency and global matching on
  the 3-DOF (`d = 2`) Furuta pendulum with coaxial actuated reaction wheel.
- `furutaReactionWheel3DOF_orbital_stabilization`: lifted `T`-periodic non-trivial orbits on `ℳ`
  for every energy `c ∈ (0, 2)` and global attractivity/boundedness of every closed-loop trajectory.
- `furutaReactionWheel3DOF_offManifold_global_trajectory_exists`: non-vacuous global forward
  closed-loop trajectory starting strictly off `ℳ` (`z(0) = (1/1000, 0)ᵀ ≠ 0`).
- `serialRotaryDoublePendulum_violates_A1`: structural obstruction showing that a serial 3-link
  rotary double pendulum's arm-inertia entry depends on the actuated inner-pendulum coordinate
  `q_{a,2}` and therefore violates Assumption **A1**.

## Source correspondence

- Section 2 (`\label{sec3}`, Footnote 2, line 383) and Section 4 (`\label{sec:discussion}`,
  Discussion **D2**, lines 895–900) of `arXiv:2109.06724v2`.

## Formalization Notes

- Section 4 Discussion **D2** (`arxiv_v6.tex`, lines 895–900) cites the 3-DOF rotary double
  pendulum as an example of the `(d + 1)`-DOF extension under Assumption **A1** (`M = M(q_u)`).
  For a serial 3-link rotary double pendulum, the actuated arm inertia
  `J₀ + c₁ sin² q_{a,2} + c₂ sin²(q_{a,2} + q_u)` depends non-trivially on the actuated inner
  pendulum coordinate `q_{a,2}`, violating **A1** (`serialRotaryDoublePendulum_violates_A1`).
  A 3-DOF Furuta pendulum augmented with a coaxial actuated reaction wheel
  (`furutaReactionWheel3DOF`) genuinely satisfies **A1** and realizes the full `(d + 1)`-DOF
  orbital stabilization framework.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology
open scoped Matrix

/-- Canonical embedding of any `Underactuated2DOFSystem` as `UnderactuatedNDOFSystem 1`. -/
noncomputable def Underactuated2DOFSystem.toNDOF (sys : Underactuated2DOFSystem) :
    UnderactuatedNDOFSystem 1 :=
  { m_uu := sys.m_uu, m_au := fun q_u ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ sys.m_au q_u,
    m_aa := fun q_u ↦ Matrix.of fun _ _ ↦ sys.m_aa q_u,
    C_u := fun q_u dq_u dq_a ↦ sys.c_a q_u * dq_u ^ 2 + sys.c_bar_u q_u * (dq_a 0) ^ 2,
    C_a := fun q_u dq_u dq_a ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦
      sys.c_act_uu q_u * dq_u ^ 2 + sys.c_p q_u * dq_a 0 * dq_u + sys.c_s q_u * (dq_a 0) ^ 2,
    V_pot := fun q_u q_a ↦ sys.V_u q_u (q_a 0), gradU_V := fun q_u q_a ↦ sys.gradU_V q_u (q_a 0),
    gradA_V := fun q_u q_a ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ sys.gradA_V q_u (q_a 0),
    m_uu_pos := sys.m_uu_pos, m_aa_isSymm := fun _ ↦ by ext i j; rfl,
    schur_posDef := fun q_u ↦ by
      refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv ↦ ?_⟩
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [Finsupp.sum_fintype, mul_zero, implies_true, Fintype.sum_unique,
        Fin.default_eq_zero, star_trivial, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        outerVecMat_apply, WithLp.equiv_symm_apply, smul_eq_mul]
      have hpos := sys.schurComplementInertia_pos q_u; rw [sys.schurComplementInertia_def] at hpos
      rw [show v 0 * (sys.m_aa q_u - 1 / sys.m_uu q_u * (sys.m_au q_u * sys.m_au q_u)) * v 0 =
        (sys.m_aa q_u - sys.m_au q_u ^ 2 / sys.m_uu q_u) * (v 0) ^ 2 by ring]
      exact mul_pos hpos (sq_pos_of_ne_zero hv0)
    hasDerivAt_V_u := fun q_u q_a ↦ sys.hasDerivAt_V_u q_u (q_a 0)
    hasFDerivAt_V_a := fun q_u q_a ↦ by
      have h0 : HasFDerivAt (fun a : StateVec 1 ↦ a 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          q_a := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
      have hcomp := (sys.hasDerivAt_V_a q_u (q_a 0)).hasFDerivAt.comp q_a h0
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_unique, Fin.default_eq_zero, WithLp.equiv_symm_apply]
      rfl }

/-- Physical Euler–Lagrange Christoffel-consistent 3-DOF (`d = 2`) Furuta pendulum with coaxial
actuated reaction wheel satisfying Assumption **A1** (`J = 1`, `J_w = 1`, `a₁ = 1`, `a₂ = 2`,
`a₃ = 1`): `m_{uu} = 2`, `m_{au}(q_u) = (cos q_u, 1)ᵀ`, `m_{aa}(q_u) = diag(2 + sin² q_u, 1)`,
Christoffel Coriolis terms `C_u = -sin q_u cos q_u q̇_{a,1}²` and
`C_a = (-sin q_u q̇_u² + 2 sin q_u cos q_u q̇_{a,1} q̇_u, 0)ᵀ`, and gravity potential
`V(q_u, q_a) = cos q_u`. -/
noncomputable def furutaReactionWheel3DOF : UnderactuatedNDOFSystem 2 :=
  { m_uu := fun _ ↦ 2
    m_au := fun q_u ↦ statePt2 (Real.cos q_u) 1
    m_aa := fun q_u ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 + (Real.sin q_u) ^ 2
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 1
    C_u := fun q_u _ dq_a ↦ -Real.sin q_u * Real.cos q_u * (dq_a 0) ^ 2
    C_a := fun q_u dq_u dq_a ↦
      statePt2 (-Real.sin q_u * dq_u ^ 2 + 2 * Real.sin q_u * Real.cos q_u * dq_a 0 * dq_u) 0
    V_pot := fun q_u _ ↦ Real.cos q_u
    gradU_V := fun q_u _ ↦ -Real.sin q_u
    gradA_V := fun _ _ ↦ 0
    m_uu_pos := fun _ ↦ by norm_num
    m_aa_isSymm := fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
    schur_posDef := fun q_u ↦ by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [outerVecMat_apply, mul_comm],
        fun v hv ↦ ?_⟩
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hv (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
      have hcos2 : (Real.cos q_u) ^ 2 = 1 - (Real.sin q_u) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq q_u]
      have hquad : 0 <
          v 0 * (2 + (Real.sin q_u) ^ 2 - 1 / 2 * (Real.cos q_u * Real.cos q_u)) * v 0 +
          v 0 * (-(1 / 2 * (Real.cos q_u * 1))) * v 1 +
          (v 1 * (-(1 / 2 * (1 * Real.cos q_u))) * v 0 +
            v 1 * (1 - 1 / 2 * (1 * 1)) * v 1) := by
        have hid :
            v 0 * (2 + (Real.sin q_u) ^ 2 - 1 / 2 * (Real.cos q_u * Real.cos q_u)) * v 0 +
            v 0 * (-(1 / 2 * (Real.cos q_u * 1))) * v 1 +
            (v 1 * (-(1 / 2 * (1 * Real.cos q_u))) * v 0 +
              v 1 * (1 - 1 / 2 * (1 * 1)) * v 1) =
            (1 + 2 * (Real.sin q_u) ^ 2) * (v 0) ^ 2 +
              (1 / 2) * (v 1 - Real.cos q_u * v 0) ^ 2 := by
          calc _ = (2 + (Real.sin q_u) ^ 2 - (Real.cos q_u) ^ 2) * (v 0) ^ 2 +
                (1 / 2) * (v 1 - Real.cos q_u * v 0) ^ 2 := by ring
            _ = _ := by rw [hcos2]; ring
        rw [hid]
        by_cases h0 : v 0 = 0
        · have h1 : v 1 ≠ 0 := hne.resolve_left (not_not.mpr h0)
          rw [h0]; simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_add]
          exact mul_pos (by norm_num) (sq_pos_of_ne_zero h1)
        · have hp : 0 < (1 + 2 * (Real.sin q_u) ^ 2) * (v 0) ^ 2 :=
            mul_pos (by positivity) (sq_pos_of_ne_zero h0)
          linarith [sq_nonneg (v 1 - Real.cos q_u * v 0)]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [Finsupp.sum_fintype, mul_zero, implies_true, Fin.sum_univ_two, star_trivial,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, outerVecMat_apply, smul_eq_mul,
        statePt2_apply_0, statePt2_apply_1, zero_sub]
      exact hquad
    hasDerivAt_V_u := fun q_u _ ↦ Real.hasDerivAt_cos q_u
    hasFDerivAt_V_a := fun q_u q_a ↦ by
      simpa only [map_zero] using hasFDerivAt_const (Real.cos q_u) q_a }

/-- Exact Euler–Lagrange Christoffel derivative consistency and potential partial derivatives for
`furutaReactionWheel3DOF` (`d = 2`). -/
theorem furutaReactionWheel3DOF_eulerLagrange_consistent (q_u : ℝ) (q_a : StateVec 2)
    (dq_u : ℝ) (dq_a : StateVec 2) :
    HasDerivAt furutaReactionWheel3DOF.m_uu 0 q_u ∧
      HasDerivAt (fun q ↦ furutaReactionWheel3DOF.m_au q 0) (-Real.sin q_u) q_u ∧
      HasDerivAt (fun q ↦ furutaReactionWheel3DOF.m_au q 1) 0 q_u ∧
      HasDerivAt (fun q ↦ furutaReactionWheel3DOF.m_aa q 0 0)
        (2 * Real.sin q_u * Real.cos q_u) q_u ∧
      HasDerivAt (fun q ↦ furutaReactionWheel3DOF.m_aa q 1 1) 0 q_u ∧
      furutaReactionWheel3DOF.C_u q_u dq_u dq_a =
        -(1 / 2 : ℝ) * (2 * Real.sin q_u * Real.cos q_u) * (dq_a 0) ^ 2 ∧
      furutaReactionWheel3DOF.C_a q_u dq_u dq_a 0 =
        (-Real.sin q_u) * dq_u ^ 2 + (2 * Real.sin q_u * Real.cos q_u) * dq_a 0 * dq_u ∧
      furutaReactionWheel3DOF.C_a q_u dq_u dq_a 1 = 0 ∧
      HasDerivAt (fun u ↦ furutaReactionWheel3DOF.V_pot u q_a)
        (furutaReactionWheel3DOF.gradU_V q_u q_a) q_u ∧
      HasFDerivAt (fun a : StateVec 2 ↦ furutaReactionWheel3DOF.V_pot q_u a)
        (innerSL ℝ (furutaReactionWheel3DOF.gradA_V q_u q_a)) q_a := by
  refine ⟨hasDerivAt_const q_u (2 : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    furutaReactionWheel3DOF.hasDerivAt_V_u q_u q_a,
    furutaReactionWheel3DOF.hasFDerivAt_V_a q_u q_a⟩
  · simpa [furutaReactionWheel3DOF] using Real.hasDerivAt_cos q_u
  · simpa [furutaReactionWheel3DOF] using hasDerivAt_const q_u (1 : ℝ)
  · have hsq : HasDerivAt (fun q ↦ (Real.sin q) ^ 2) (2 * Real.sin q_u * Real.cos q_u) q_u := by
      convert (Real.hasDerivAt_sin q_u).fun_mul (Real.hasDerivAt_sin q_u) using 1
      · ext q; ring
      · ring
    simpa [furutaReactionWheel3DOF] using hsq.const_add (2 : ℝ)
  · simpa [furutaReactionWheel3DOF] using hasDerivAt_const q_u (1 : ℝ)
  · change -Real.sin q_u * Real.cos q_u * (dq_a 0) ^ 2 = _; ring
  · simp [furutaReactionWheel3DOF]
  · simp [furutaReactionWheel3DOF]

/-- Global matching non-vacuity on `furutaReactionWheel3DOF` (`d = 2`): `m_{au}(q_u) ≠ 0` and
`ndofCanonicalShapingDeriv` solves the `(d + 1)`-DOF matching identity for all `q_u ∈ ℝ`. -/
theorem furutaReactionWheel3DOF_matching (s_fn : ℝ → ℝ) (q_u : ℝ) :
    furutaReactionWheel3DOF.m_au q_u ≠ 0 ∧
      furutaReactionWheel3DOF.m_uu q_u +
        inner ℝ (furutaReactionWheel3DOF.m_au q_u)
          (ndofCanonicalShapingDeriv furutaReactionWheel3DOF.m_uu s_fn
            furutaReactionWheel3DOF.m_au q_u) = s_fn q_u := by
  have hmau : furutaReactionWheel3DOF.m_au q_u ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun w : StateVec 2 ↦ w 1) h0
    simp [furutaReactionWheel3DOF] at h1
  exact ⟨hmau, ndofCanonicalShapingDeriv_matching _ _ _ hmau⟩

private noncomputable def furutaRW_Cbar (q_u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -Real.sin q_u * Real.cos q_u
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 0

private lemma furutaRW_Cbar_isSymm (q_u : ℝ) : (furutaRW_Cbar q_u).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [furutaRW_Cbar]

private lemma furutaRW_Cbar_mulVec_dK (q_u : ℝ) :
    mulVecState (furutaRW_Cbar q_u) (statePt2 0 (-3)) = 0 := by
  ext i; fin_cases i <;>
    simp [furutaRW_Cbar, mulVecState_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma furutaRW_C_u_decomp (x₁ dq_u : ℝ) (dq_a : StateVec 2) :
    furutaReactionWheel3DOF.C_u x₁ dq_u dq_a =
      (0 : ℝ) * dq_u ^ 2 + inner ℝ dq_a (mulVecState (furutaRW_Cbar x₁) dq_a) := by
  simp only [furutaReactionWheel3DOF, furutaRW_Cbar, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, mulVecState_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, WithLp.equiv_apply]
  ring

private lemma furutaRW_match (x₁ : ℝ) :
    (-1 : ℝ) = furutaReactionWheel3DOF.m_uu x₁ +
      inner ℝ (furutaReactionWheel3DOF.m_au x₁) (statePt2 0 (-3)) := by
  simp only [furutaReactionWheel3DOF, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two, statePt2_apply_0, statePt2_apply_1]; ring

private lemma furutaRW_hasDerivAt_K (x₁ : ℝ) :
    HasDerivAt (fun x ↦ statePt2 0 (-3 * x)) (statePt2 0 (-3)) x₁ := by
  rw [hasDerivAt_stateVec_iff]
  intro i; fin_cases i
  · simpa using hasDerivAt_const x₁ (0 : ℝ)
  · simpa using (hasDerivAt_id x₁).const_mul (-3 : ℝ)

private lemma furutaRW_hm_deriv (x₁ : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (1 : ℝ))
      (-2 * (-((inner ℝ (statePt2 0 (-3))
        (mulVecState (furutaRW_Cbar x₁) (statePt2 0 (-3))) + 0 +
        inner ℝ (furutaReactionWheel3DOF.m_au x₁) 0) / (-1 : ℝ))) * 1) x₁ := by
  rw [furutaRW_Cbar_mulVec_dK, inner_zero_right, inner_zero_right]
  convert hasDerivAt_const x₁ (1 : ℝ) using 1; ring

private lemma furutaRW_hU_deriv (x₁ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u)
      ((furutaReactionWheel3DOF.gradU_V x₁ (statePt2 0 (-3 * x₁)) / (-1 : ℝ)) * 1) x₁ := by
  convert (hasDerivAt_const x₁ (1 : ℝ)).sub (Real.hasDerivAt_cos x₁) using 1
  simp only [furutaReactionWheel3DOF]; ring

private lemma furutaRW_M_ratio (q_u : ℝ) :
    |(1 : ℝ) / (-1 : ℝ)| ≤ (3 / 2 : ℝ) ∧
    (∀ v : StateVec 2, ‖mulVecState (furutaRW_Cbar q_u) v‖ ≤ (3 / 2 : ℝ) * ‖v‖) ∧
    ‖furutaReactionWheel3DOF.m_au q_u‖ ≤ (3 / 2 : ℝ) := by
  refine ⟨by norm_num, fun v ↦ ?_, ?_⟩
  · have hv0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v (0 : Fin 2)
    have hnorm : ‖mulVecState (furutaRW_Cbar q_u) v‖ = |-Real.sin q_u * Real.cos q_u * v 0| := by
      have hsq : ‖mulVecState (furutaRW_Cbar q_u) v‖ ^ 2 =
          (-Real.sin q_u * Real.cos q_u * v 0) ^ 2 := by
        simp [furutaRW_Cbar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mulVecState_apply,
          Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
      have hrt := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at hrt
    rw [hnorm, abs_mul, abs_mul, abs_neg]
    calc |Real.sin q_u| * |Real.cos q_u| * |v 0|
        ≤ 1 * 1 * ‖v‖ := by gcongr; exacts [Real.abs_sin_le_one q_u, Real.abs_cos_le_one q_u]
      _ ≤ (3 / 2 : ℝ) * ‖v‖ := by linarith [norm_nonneg v]
  · have hsq : ‖furutaReactionWheel3DOF.m_au q_u‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      simp only [furutaReactionWheel3DOF, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        statePt2_apply_0, statePt2_apply_1, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.cos_sq_le_one q_u]
    exact le_of_sq_le_sq hsq (by norm_num)

private lemma furutaRW_dK_norm_le : ‖statePt2 (0 : ℝ) (-3)‖ ≤ 3 :=
  le_of_sq_le_sq (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs])
    (by norm_num)

/-- Closed-loop `(d + 1)`-DOF orbital stabilization instantiation on `furutaReactionWheel3DOF`
(`d = 2`) with `𝒦(x₁) = (0, -3 x₁)ᵀ` (`m_{uu} + ⟨m_{au}, 𝒦'⟩ = -1 = 𝔰(x₁)`), `m(x₁) = 1`,
`U(x₁) = 1 - cos x₁`: non-trivial `T`-periodic target orbits exist for every energy `c ∈ (0, 2)`
and lift onto `ℳ`, and every closed-loop trajectory has `z(t) → 0`, `ż(t) → 0`, uniform velocity
bounds, and bounded `q_a` whenever `q_u` is bounded. -/
theorem furutaReactionWheel3DOF_orbital_stabilization {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    let K_fn : ℝ → StateVec 2 := fun x₁ ↦ statePt2 0 (-3 * x₁)
    let dK_fn : ℝ → StateVec 2 := fun _ ↦ statePt2 0 (-3)
    let d2K_fn : ℝ → StateVec 2 := fun _ ↦ 0
    let s_fn : ℝ → ℝ := fun _ ↦ -1
    (∀ c ∈ Set.Ioo (0 : ℝ) 2, ∃ (X : ℝ → StateVec 2) (T : ℝ),
      let tr := ndofImmersionTrajectory K_fn dK_fn X
      0 < T ∧
        IsNDOFClosedLoopTrajectory furutaReactionWheel3DOF s_fn K_fn dK_fn d2K_fn γ₁ γ₂ tr ∧
        (∀ t ≥ 0, tr.q_u (t + T) = tr.q_u t ∧ tr.q_a (t + T) = tr.q_a t ∧
          tr.dq_u (t + T) = tr.dq_u t ∧ tr.dq_a (t + T) = tr.dq_a t) ∧
        (∃ t₁ ≥ 0, ∃ t₂ ≥ 0, tr.q_u t₁ ≠ tr.q_u t₂) ∧
        (∀ t : ℝ, tr.q_a t - K_fn (tr.q_u t) = 0 ∧
          tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t) = 0) ∧
        (∀ t : ℝ, targetHamiltonianVal (fun _ ↦ 1) (fun x₁ ↦ 1 - Real.cos x₁)
          (tr.q_u t) (tr.dq_u t) = c)) ∧
    (∀ tr : NDOFTrajectory 2,
      IsNDOFClosedLoopTrajectory furutaReactionWheel3DOF s_fn K_fn dK_fn d2K_fn γ₁ γ₂ tr →
      Tendsto (fun t ↦ tr.q_a t - K_fn (tr.q_u t)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t)) atTop (𝓝 0) ∧
        (∃ B : ℝ, ∀ t ≥ 0, |tr.dq_u t| ≤ B ∧ ‖tr.dq_a t‖ ≤ B) ∧
        (∀ M : ℝ, (∀ t ≥ 0, |tr.q_u t| ≤ M) → ∃ B : ℝ, ∀ t ≥ 0, ‖tr.q_a t‖ ≤ B)) := by
  intro K_fn dK_fn d2K_fn s_fn
  refine ⟨fun c hc ↦ ?_, fun tr htr ↦ ?_⟩
  · have hU_eq : ∀ x₁ : ℝ, -(fun x : ℝ ↦ -Real.sin x) x₁ * 1 = Real.sin x₁ := fun _ ↦ by ring
    obtain ⟨X, T, hX_per, _, _, _, hX_H, _⟩ := conservative_1dof_periodic_orbit_at_level
      (dom := Set.univ) (m := fun _ ↦ 1) (U := fun x ↦ 1 - Real.cos x)
      (rho := fun x ↦ -Real.sin x) (beta := fun _ ↦ 0)
      (a_min := -Real.pi) (ξ₁_star := 0) (b_min := Real.pi) (c := c)
      isOpen_univ (fun _ _ ↦ trivial) (by linarith [Real.pi_pos]) Real.pi_pos
      (fun _ _ ↦ zero_lt_one) (fun x _ ↦ by simpa using hasDerivAt_const x (1 : ℝ))
      (fun x _ ↦ by convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1; ring)
      (Real.contDiff_sin.neg.contDiffOn) (contDiff_const.contDiffOn)
      (fun x hx ↦ by rw [hU_eq]; exact Real.sin_neg_of_neg_of_neg_pi_lt hx.2 hx.1)
      (fun x hx ↦ by rw [hU_eq]; exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
      (by
        simpa [Real.cos_zero, Real.cos_neg, Real.cos_pi, show (1 : ℝ) - -1 =
          2 by norm_num] using hc)
    obtain ⟨hT, ⟨t₁, t₂, ht₁, ht₂, hne⟩, hper, htr_ode, hman⟩ := ndof_lift_periodic_orbit
      furutaReactionWheel3DOF (dom := Set.univ) (s_fn := s_fn) (rho := fun x ↦ -Real.sin x)
      (beta := fun _ ↦ 0) (K_fn := K_fn) (dK_fn := dK_fn) (d2K_fn := d2K_fn) (c_a := fun _ ↦ 0)
      (C_bar_u := furutaRW_Cbar) γ₁ γ₂ (fun _ _ ↦ by norm_num [s_fn]) (fun x₁ _ ↦ furutaRW_match x₁)
      (fun x₁ _ ↦ furutaRW_hasDerivAt_K x₁) (fun x₁ _ ↦ hasDerivAt_const x₁ (statePt2 0 (-3)))
      (fun x₁ dq_u ↦ furutaRW_C_u_decomp x₁ dq_u (dq_u • dK_fn x₁))
      (fun x₁ _ ↦ by simp [furutaReactionWheel3DOF, s_fn])
      (fun x₁ _ ↦ by
        dsimp only [dK_fn, d2K_fn, s_fn]
        rw [furutaRW_Cbar_mulVec_dK, inner_zero_right, inner_zero_right]; ring)
      (fun _ ↦ trivial) hX_per
    set tr := ndofImmersionTrajectory K_fn dK_fn X
    have htr_ode' := (isNDOFClosedLoopTrajectory_iff ..).mp htr_ode
    have hqu_ne : ∃ s₁ ≥ 0, ∃ s₂ ≥ 0, tr.q_u s₁ ≠ tr.q_u s₂ := by
      by_contra hconst
      push Not at hconst
      have hdqu_pos : ∀ s > 0, tr.dq_u s = 0 := fun s hs ↦ by
        have hev : tr.q_u =ᶠ[𝓝 s] fun _ ↦ tr.q_u 0 := by
          filter_upwards [Ioi_mem_nhds hs] with r hr using hconst r hr.le 0 le_rfl
        exact (htr_ode' s hs.le).1.unique
          ((hasDerivAt_const s (tr.q_u 0)).congr_of_eventuallyEq hev)
      have hdqu_zero : tr.dq_u 0 = 0 := by
        have hcont : Tendsto tr.dq_u (𝓝[>] 0) (𝓝 (tr.dq_u 0)) :=
          (htr_ode' 0 le_rfl).2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim0 : Tendsto tr.dq_u (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with s hs using (hdqu_pos s hs).symm)
        exact tendsto_nhds_unique hcont hlim0
      have hdqu_all : ∀ s ≥ 0, tr.dq_u s = 0 := fun s hs ↦
        (eq_or_lt_of_le hs).elim (fun h ↦ h ▸ hdqu_zero) (hdqu_pos s)
      exact hne.elim (fun h1 ↦ h1 (hconst t₁ ht₁ t₂ ht₂))
        (fun h2 ↦ h2 ((hdqu_all t₁ ht₁).trans (hdqu_all t₂ ht₂).symm))
    exact ⟨X, T, hT, htr_ode, hper, hqu_ne, hman, fun t ↦ by simpa using hX_H t⟩
  · obtain ⟨hz, hdz, hvel, hqa_bd⟩ := ndof_closedLoop_orbital_stabilization
      furutaReactionWheel3DOF (dom := Set.univ) (s_fn := s_fn) (m_fn := fun _ ↦ 1)
      (U_fn := fun x₁ ↦ 1 - Real.cos x₁) (K_fn := K_fn) (dK_fn := dK_fn) (d2K_fn := d2K_fn)
      (c_a := fun _ ↦ 0) (C_bar_u := furutaRW_Cbar) hγ₁ hγ₂ (fun _ _ ↦ trivial) htr
      (fun _ _ ↦ by norm_num [s_fn]) (fun x₁ _ ↦ furutaRW_match x₁)
      (fun x₁ _ ↦ furutaRW_hasDerivAt_K x₁) (fun x₁ _ ↦ hasDerivAt_const x₁ (statePt2 0 (-3)))
      (fun _ _ ↦ zero_lt_one) (fun x₁ _ ↦ furutaRW_hm_deriv x₁) (fun x₁ _ ↦ furutaRW_hU_deriv x₁)
      furutaRW_C_u_decomp (fun x₁ _ ↦ furutaRW_Cbar_isSymm x₁) (m_min := 1) (U_min := 0)
      (M_gradU := 0) zero_lt_one (fun _ _ ↦ le_rfl)
      (fun t _ ↦ by linarith [Real.cos_le_one (tr.q_u t)])
      (fun t _ ↦ furutaRW_M_ratio (tr.q_u t)) (fun _ _ ↦ by simp [furutaReactionWheel3DOF])
      (fun _ _ ↦ furutaRW_dK_norm_le)
    refine ⟨hz, hdz, hvel, fun M hM ↦ hqa_bd ⟨3 * M, fun t ht ↦ ?_⟩⟩
    have hK_norm : ‖K_fn (tr.q_u t)‖ = 3 * |tr.q_u t| := by
      have hsq : ‖K_fn (tr.q_u t)‖ ^ 2 = (3 * |tr.q_u t|) ^ 2 := by
        simp only [K_fn, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, statePt2_apply_0,
          statePt2_apply_1, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, mul_pow, sq_abs]; ring
      have hrt := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    rw [hK_norm]; linarith [hM t ht]

private noncomputable def furutaRWClosedLoopVF (y : StateVec 6) : StateVec 6 :=
  let q_u := y 0
  let q_a := statePt2 (y 1) (y 2)
  let dq_u := y 3
  let dq_a := statePt2 (y 4) (y 5)
  let u := ndofOrbitalController furutaReactionWheel3DOF (fun _ ↦ -1)
    (fun _ ↦ statePt2 0 (-3)) (fun _ ↦ 0) 1 1 q_u q_a dq_u dq_a
    (q_a - statePt2 0 (-3 * q_u)) (dq_a - dq_u • statePt2 0 (-3))
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i ↦
    match i with
    | 0 => dq_u
    | 1 => dq_a 0
    | 2 => dq_a 1
    | 3 => -(furutaReactionWheel3DOF.C_u q_u dq_u dq_a +
        furutaReactionWheel3DOF.gradU_V q_u q_a +
        inner ℝ (furutaReactionWheel3DOF.m_au q_u) u) / furutaReactionWheel3DOF.m_uu q_u
    | 4 => u 0
    | 5 => u 1

private lemma furutaRW_hasDerivAt_of_vf {γ : ℝ → StateVec 6} {s : ℝ}
    (hγ : HasDerivAt γ (furutaRWClosedLoopVF (γ s)) s) :
    let tr : NDOFTrajectory 2 :=
      ⟨fun r ↦ γ r 0, fun r ↦ statePt2 (γ r 1) (γ r 2),
        fun r ↦ γ r 3, fun r ↦ statePt2 (γ r 4) (γ r 5)⟩
    HasDerivAt tr.q_u (tr.dq_u s) s ∧
    HasDerivAt tr.q_a (tr.dq_a s) s ∧
    HasDerivAt tr.dq_u
      (-(furutaReactionWheel3DOF.C_u (tr.q_u s) (tr.dq_u s) (tr.dq_a s) +
          furutaReactionWheel3DOF.gradU_V (tr.q_u s) (tr.q_a s) +
          inner ℝ (furutaReactionWheel3DOF.m_au (tr.q_u s))
            (ndofOrbitalController furutaReactionWheel3DOF (fun _ ↦ -1)
              (fun _ ↦ statePt2 0 (-3)) (fun _ ↦ 0) 1 1
              (tr.q_u s) (tr.q_a s) (tr.dq_u s) (tr.dq_a s)
              (tr.q_a s - statePt2 0 (-3 * tr.q_u s))
              (tr.dq_a s - tr.dq_u s • statePt2 0 (-3)))) /
        furutaReactionWheel3DOF.m_uu (tr.q_u s)) s ∧
    HasDerivAt tr.dq_a
      (ndofOrbitalController furutaReactionWheel3DOF (fun _ ↦ -1)
        (fun _ ↦ statePt2 0 (-3)) (fun _ ↦ 0) 1 1
        (tr.q_u s) (tr.q_a s) (tr.dq_u s) (tr.dq_a s)
        (tr.q_a s - statePt2 0 (-3 * tr.q_u s))
        (tr.dq_a s - tr.dq_u s • statePt2 0 (-3))) s := by
  intro tr
  have hd := hasDerivAt_stateVec_iff.mp hγ
  refine ⟨hd 0, ?_, hd 3, ?_⟩
  · rw [hasDerivAt_stateVec_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simpa only [tr, furutaRWClosedLoopVF, WithLp.equiv_symm_apply, statePt2_apply_0] using hd 1
    · simpa only [tr, furutaRWClosedLoopVF, WithLp.equiv_symm_apply, statePt2_apply_1] using hd 2
  · rw [hasDerivAt_stateVec_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simpa only [tr, furutaRWClosedLoopVF, WithLp.equiv_symm_apply, statePt2_apply_0] using hd 4
    · simpa only [tr, furutaRWClosedLoopVF, WithLp.equiv_symm_apply, statePt2_apply_1] using hd 5

private lemma contDiff_furutaRWClosedLoopVF : ContDiff ℝ 1 furutaRWClosedLoopVF := by
  have hp : ∀ i : Fin 6, ContDiff ℝ 1 (fun y : StateVec 6 ↦ y i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hsin : ContDiff ℝ 1 (fun y : StateVec 6 ↦ Real.sin (y 0)) := Real.contDiff_sin.comp (hp 0)
  have hcos : ContDiff ℝ 1 (fun y : StateVec 6 ↦ Real.cos (y 0)) := Real.contDiff_cos.comp (hp 0)
  let gu : StateVec 6 → ℝ := fun y ↦ -Real.sin (y 0) * Real.cos (y 0) * (y 4) ^ 2 - Real.sin (y 0)
  have hgu : ContDiff ℝ 1 gu := ((hsin.neg.mul hcos).mul ((hp 4).pow 2)).sub hsin
  let z0 : StateVec 6 → ℝ := fun y ↦ y 1 + y 4
  let z1 : StateVec 6 → ℝ := fun y ↦ (y 2 + 3 * y 0) + (y 5 + 3 * y 3)
  have hz0 : ContDiff ℝ 1 z0 := (hp 1).add (hp 4)
  have hz1 : ContDiff ℝ 1 z1 :=
    ((hp 2).add (contDiff_const.mul (hp 0))).add ((hp 5).add (contDiff_const.mul (hp 3)))
  let u0 : StateVec 6 → ℝ := fun y ↦ -z0 y
  let u1 : StateVec 6 → ℝ := fun y ↦ -3 * gu y + 3 * Real.cos (y 0) * z0 y + 2 * z1 y
  have hu0 : ContDiff ℝ 1 u0 := hz0.neg
  have hu1 : ContDiff ℝ 1 u1 :=
    ((contDiff_const.mul hgu).add ((contDiff_const.mul hcos).mul hz0)).add (contDiff_const.mul hz1)
  have hpi : ContDiff ℝ 1 (fun y : StateVec 6 ↦ fun i : Fin 6 ↦ furutaRWClosedLoopVF y i) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact hp 3
    · convert hp 4 using 1; ext y; simp [furutaRWClosedLoopVF]
    · convert hp 5 using 1; ext y; simp [furutaRWClosedLoopVF]
    · convert ((hgu.add (hcos.mul hu0)).add hu1).neg.div_const 2 using 1
      ext y; dsimp only [furutaRWClosedLoopVF, furutaReactionWheel3DOF, gu, z0, z1, u0, u1]
      rw [ndofOrbitalController_def]; dsimp only [furutaReactionWheel3DOF]
      simp only [WithLp.equiv_symm_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        PiLp.neg_apply, PiLp.zero_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, statePt2_apply_0, statePt2_apply_1, smul_eq_mul, one_mul, mul_zero,
        zero_mul, zero_div, add_zero, sub_zero]; ring
    · convert hu0 using 1
      ext y; dsimp only [furutaRWClosedLoopVF, furutaReactionWheel3DOF, z0, u0]
      rw [ndofOrbitalController_def]; dsimp only [furutaReactionWheel3DOF]
      simp only [WithLp.equiv_symm_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        PiLp.neg_apply, PiLp.zero_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, statePt2_apply_0, statePt2_apply_1, smul_eq_mul, one_mul, mul_zero,
        zero_mul, zero_div, add_zero, sub_zero]; ring
    · convert hu1 using 1
      ext y; dsimp only [furutaRWClosedLoopVF, furutaReactionWheel3DOF, gu, z0, z1, u1]
      rw [ndofOrbitalController_def]; dsimp only [furutaReactionWheel3DOF]
      simp only [WithLp.equiv_symm_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        PiLp.neg_apply, PiLp.zero_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, statePt2_apply_0, statePt2_apply_1, smul_eq_mul, one_mul, mul_zero,
        zero_mul, zero_div, add_zero, sub_zero]; ring
  rw [show furutaRWClosedLoopVF = fun y : StateVec 6 ↦
    (EuclideanSpace.equiv (Fin 6) ℝ).symm (fun i ↦ furutaRWClosedLoopVF y i) by
    ext y i; simp [EuclideanSpace.equiv]]
  exact ((EuclideanSpace.equiv (Fin 6) ℝ).symm : (Fin 6 → ℝ) →L[ℝ] StateVec 6).contDiff.comp hpi

private lemma extend_forward_hasDerivAt6 {v : StateVec 6 → StateVec 6} {x₀ : StateVec 6} {T : ℝ}
    (hT : 0 < T) {γ : ℝ → StateVec 6} (hγ0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt γ (v (γ t)) (Set.Ici 0) t) :
    let γ_ext : ℝ → StateVec 6 := fun t ↦ if t < 0 then x₀ + t • v x₀ else γ t
    (∀ t ≥ 0, γ_ext t = γ t) ∧ ∀ t ∈ Set.Ico 0 T, HasDerivAt γ_ext (v (γ_ext t)) t := by
  intro γ_ext
  have hge : ∀ t ≥ (0 : ℝ), γ_ext t = γ t := fun t ht ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)
  have h0 : γ_ext 0 = x₀ := (hge 0 le_rfl).trans hγ0
  refine ⟨hge, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • v x₀) (v x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v x₀)).const_add x₀
    have hL : HasDerivWithinAt γ_ext (v x₀) (Set.Iic 0) 0 :=
      hlin.hasDerivWithinAt.congr (fun s hs ↦ (lt_or_eq_of_le hs).elim
        (fun hlt ↦ by dsimp [γ_ext]; split_ifs with h <;> [rfl; exact absurd hlt h])
        (fun h ↦ by simp [h, h0])) (by simp [h0])
    have hR : HasDerivWithinAt γ_ext (v x₀) (Set.Ici 0) 0 :=
      (hγ0 ▸ hγ 0 ⟨le_rfl, hT⟩).congr hge (h0.trans hγ0.symm)
    rw [h0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hL.union hR
  · rw [hge t ht.1]
    exact ((hγ t ht).hasDerivAt (Ici_mem_nhds ht_pos)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht_pos] with s hs using hge s hs.le)

private lemma furutaRW_Icc_trapping_bounds {t : ℝ} (ht : 0 ≤ t) {tr : NDOFTrajectory 2}
    (hq0 : tr.q_u 0 = 0) (hqa0 : tr.q_a 0 = statePt2 (1 / 1000) 0)
    (hdq0 : tr.dq_u 0 = 0) (hdqa0 : tr.dq_a 0 = 0)
    (htr : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt tr.q_u (tr.dq_u s) s ∧
      HasDerivAt tr.q_a (tr.dq_a s) s ∧
      HasDerivAt tr.dq_u
        (-(furutaReactionWheel3DOF.C_u (tr.q_u s) (tr.dq_u s) (tr.dq_a s) +
            furutaReactionWheel3DOF.gradU_V (tr.q_u s) (tr.q_a s) +
            inner ℝ (furutaReactionWheel3DOF.m_au (tr.q_u s))
              (ndofOrbitalController furutaReactionWheel3DOF (fun _ ↦ -1)
                (fun _ ↦ statePt2 0 (-3)) (fun _ ↦ 0) 1 1
                (tr.q_u s) (tr.q_a s) (tr.dq_u s) (tr.dq_a s)
                (tr.q_a s - statePt2 0 (-3 * tr.q_u s))
                (tr.dq_a s - tr.dq_u s • statePt2 0 (-3)))) /
          furutaReactionWheel3DOF.m_uu (tr.q_u s)) s ∧
      HasDerivAt tr.dq_a
        (ndofOrbitalController furutaReactionWheel3DOF (fun _ ↦ -1)
          (fun _ ↦ statePt2 0 (-3)) (fun _ ↦ 0) 1 1
          (tr.q_u s) (tr.q_a s) (tr.dq_u s) (tr.dq_a s)
          (tr.q_a s - statePt2 0 (-3 * tr.q_u s))
          (tr.dq_a s - tr.dq_u s • statePt2 0 (-3))) s) :
    |tr.q_u t| ≤ Real.pi ∧ ‖tr.q_a t‖ ≤ 13 ∧ |tr.dq_u t| ≤ 1 ∧ ‖tr.dq_a t‖ ≤ 4 := by
  let K_fn : ℝ → StateVec 2 := fun x₁ ↦ statePt2 0 (-3 * x₁)
  let dK_fn : ℝ → StateVec 2 := fun _ ↦ statePt2 0 (-3)
  let d2K_fn : ℝ → StateVec 2 := fun _ ↦ 0
  let s_fn : ℝ → ℝ := fun _ ↦ -1
  have hH₀ : targetHamiltonianVal (fun _ ↦ 1) (fun x₁ ↦ 1 - Real.cos x₁)
      (tr.q_u 0) (tr.dq_u 0) - 0 ≤ (1 / 100 : ℝ) := by
    simp [hq0, hdq0, targetHamiltonianVal_def, Real.cos_zero]
  have hbds := ndof_closedLoop_energy_bound_Icc furutaReactionWheel3DOF (dom := Set.univ)
    (s_fn := s_fn) (m_fn := fun _ ↦ 1) (U_fn := fun x₁ ↦ 1 - Real.cos x₁) (K_fn := K_fn)
    (dK_fn := dK_fn) (d2K_fn := d2K_fn) (c_a := fun _ ↦ 0) (C_bar_u := furutaRW_Cbar)
    zero_lt_one zero_lt_one (fun _ _ ↦ trivial) htr (fun _ _ ↦ by norm_num [s_fn])
    (fun x₁ _ ↦ furutaRW_match x₁) (fun x₁ _ ↦ furutaRW_hasDerivAt_K x₁)
    (fun x₁ _ ↦ hasDerivAt_const x₁ (statePt2 0 (-3))) (fun _ _ ↦ zero_lt_one)
    (fun x₁ _ ↦ furutaRW_hm_deriv x₁) (fun x₁ _ ↦ furutaRW_hU_deriv x₁) furutaRW_C_u_decomp
    (fun x₁ _ ↦ furutaRW_Cbar_isSymm x₁) (m_min := 1) (U_min := 0) (M_gradU := 0) zero_lt_one
    (fun _ _ ↦ le_rfl) (fun s _ ↦ by linarith [Real.cos_le_one (tr.q_u s)])
    (fun s _ ↦ furutaRW_M_ratio (tr.q_u s)) (fun _ _ ↦ by simp [furutaReactionWheel3DOF])
    (fun _ _ ↦ furutaRW_dK_norm_le) (r₀ := 1 / 100) (by norm_num) hH₀
  have hC_eq : dampedOscillatorBoundC 1 1 = 8 := by rw [dampedOscillatorBoundC_def]; norm_num
  have hlam_eq : dampedOscillatorDecayRate 1 1 = 1 / 4 := by
    rw [dampedOscillatorDecayRate_def]; norm_num
  have hz0_norm : ‖tr.q_a 0 - K_fn (tr.q_u 0)‖ ^ 2 = (1 / 1000 : ℝ) ^ 2 := by
    simp only [hq0, hqa0, K_fn, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
      statePt2_apply_0, statePt2_apply_1, Real.norm_eq_abs, sq_abs]
    norm_num
  have hdz0_norm : ‖tr.dq_a 0 - tr.dq_u 0 • dK_fn (tr.q_u 0)‖ ^ 2 = 0 := by simp [hdq0, hdqa0]
  set Z₀ := Real.sqrt (dampedOscillatorBoundC 1 1 *
    (‖tr.q_a 0 - K_fn (tr.q_u 0)‖ ^ 2 + ‖tr.dq_a 0 - tr.dq_u 0 • dK_fn (tr.q_u 0)‖ ^ 2))
  have hZ₀_le : Z₀ ≤ 3 / 1000 := by
    dsimp only [Z₀]; rw [hC_eq, hz0_norm, hdz0_norm]
    exact (Real.sqrt_le_sqrt (by norm_num : (8 : ℝ) * ((1 / 1000) ^ 2 + 0) ≤
      (3 / 1000) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hZ₀_nn : 0 ≤ Z₀ := Real.sqrt_nonneg _
  set lam := dampedOscillatorDecayRate 1 1
  set k₁ := lam / 2
  set a₁ := 2 * (max (3 / 2 : ℝ) 0) ^ 2 * max (3 : ℝ) 0 * Z₀
  set a₂ := max (3 / 2 : ℝ) 0 *
    (max (0 : ℝ) 0 * Z₀ + max (3 / 2 : ℝ) 0 * Z₀ ^ 2 + max (3 / 2 : ℝ) 0 * (1 + 1) * Z₀)
  set tilde_a₁ := (2 / (1 : ℝ)) * a₁
  set tilde_a₂ := Real.sqrt (2 / (1 : ℝ)) * a₂
  set R_max := ((Real.sqrt (1 / 100) + tilde_a₂ / (2 * k₁)) *
    Real.exp (tilde_a₁ / (2 * k₁))) ^ 2
  have hk1_eq : 2 * k₁ = 1 / 4 := by dsimp only [k₁]; rw [hlam_eq]; norm_num
  have hsqrt_2 : Real.sqrt (2 / (1 : ℝ)) ≤ 2 := by rw [div_one, Real.sqrt_le_iff]; norm_num
  have hsqrt_r0 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp_bound : Real.exp (tilde_a₁ / (2 * k₁)) ≤ 3 / 2 := by
    have hta1 : tilde_a₁ / (2 * k₁) = 108 * Z₀ := by
      dsimp [tilde_a₁, a₁]; rw [hk1_eq]; norm_num; ring
    have hu_le : tilde_a₁ / (2 * k₁) ≤ 1 / 3 := by linarith only [hta1, hZ₀_le]
    have h2 : (2 / 3 : ℝ) * Real.exp (tilde_a₁ / (2 * k₁)) ≤ 1 := by
      calc (2 / 3 : ℝ) * Real.exp (tilde_a₁ / (2 * k₁))
          ≤ (-(tilde_a₁ / (2 * k₁)) + 1) * Real.exp (tilde_a₁ / (2 * k₁)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hu_le]) (Real.exp_nonneg _)
        _ ≤ Real.exp (-(tilde_a₁ / (2 * k₁))) * Real.exp (tilde_a₁ / (2 * k₁)) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith only [h2]
  have ha2_le : a₂ ≤ 14 / 1000 := by
    have ha2_eq : a₂ = (9 / 4 : ℝ) * Z₀ ^ 2 + (9 / 2 : ℝ) * Z₀ := by dsimp [a₂]; norm_num; ring
    nlinarith only [ha2_eq, hZ₀_le, hZ₀_nn]
  have hR_le : R_max ≤ 1 / 4 := by
    have hta2 : tilde_a₂ / (2 * k₁) ≤ 1 / 8 := by
      have hm : Real.sqrt (2 / (1 : ℝ)) * a₂ ≤ 2 * a₂ :=
        mul_le_mul_of_nonneg_right hsqrt_2 (by dsimp [a₂]; positivity)
      dsimp [tilde_a₂]; rw [hk1_eq]; linarith only [hm, ha2_le]
    have hbase_le : (Real.sqrt (1 / 100) + tilde_a₂ / (2 * k₁)) *
        Real.exp (tilde_a₁ / (2 * k₁)) ≤ 1 / 2 :=
      calc _ ≤ (1 / 10 + 1 / 8) * (3 / 2) :=
            mul_le_mul (by linarith only [hsqrt_r0, hta2]) hexp_bound
              (Real.exp_nonneg _) (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    exact (pow_le_pow_left₀ (by dsimp [tilde_a₂, a₂]; positivity) hbase_le 2).trans_eq (by norm_num)
  have hcont_qu : ContinuousOn (fun s ↦ tr.q_u s) (Set.Icc 0 t) := fun s hs ↦
    (htr s hs).1.continuousAt.continuousWithinAt
  have hqu_pi : |tr.q_u t| ≤ Real.pi := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      obtain ⟨s, hs, hsq⟩ := intermediate_value_Icc' ht hcont_qu
        ⟨hlt.le, by linarith only [hq0, Real.pi_pos]⟩
      have hHs : 1 / 2 * 1 * tr.dq_u s ^ 2 + (1 - -1) - 0 ≤ R_max := by
        simpa only [targetHamiltonianVal_def, hsq, Real.cos_neg, Real.cos_pi] using (hbds s hs).2.1
      nlinarith only [hHs, hR_le, sq_nonneg (tr.dq_u s)]
    · by_contra hlt; push Not at hlt
      obtain ⟨s, hs, hsq⟩ := intermediate_value_Icc ht hcont_qu
        ⟨by linarith only [hq0, Real.pi_pos], hlt.le⟩
      have hHs : 1 / 2 * 1 * tr.dq_u s ^ 2 + (1 - -1) - 0 ≤ R_max := by
        simpa only [targetHamiltonianVal_def, hsq, Real.cos_pi] using (hbds s hs).2.1
      nlinarith only [hHs, hR_le, sq_nonneg (tr.dq_u s)]
  have hbt := hbds t ⟨ht, le_rfl⟩
  have hexp_le1 : Real.exp (-k₁ * t) ≤ 1 := by
    have hk1_pos : 0 < k₁ := half_pos (dampedOscillatorDecayRate_pos zero_lt_one zero_lt_one)
    rw [Real.exp_le_one_iff]; nlinarith only [ht, hk1_pos]
  have hz_norm : ‖tr.q_a t - K_fn (tr.q_u t)‖ ≤ 1 :=
    hbt.1.1.trans ((mul_le_mul_of_nonneg_left hexp_le1 hZ₀_nn).trans
      (by rw [mul_one]; exact hZ₀_le.trans (by norm_num)))
  have hK_norm : ‖K_fn (tr.q_u t)‖ ≤ 12 := le_of_sq_le_sq (by
    have habs : |tr.q_u t| ≤ 4 := hqu_pi.trans (by linarith only [Real.pi_lt_four])
    simp only [K_fn, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, statePt2_apply_0,
      statePt2_apply_1, Real.norm_eq_abs, sq_abs]
    nlinarith only [abs_le.mp habs]) (by norm_num)
  have hqa_norm : ‖tr.q_a t‖ ≤ 13 := by
    rw [show tr.q_a t = K_fn (tr.q_u t) + (tr.q_a t - K_fn (tr.q_u t)) by abel]
    exact (norm_add_le _ _).trans (by linarith only [hK_norm, hz_norm])
  have hsqrt_bd : Real.sqrt ((2 / (1 : ℝ)) * R_max) ≤ 1 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by linarith only [hR_le]⟩
  have hdqa_bd : max (3 : ℝ) 0 * Real.sqrt ((2 / (1 : ℝ)) * R_max) + Z₀ ≤ 4 := by
    rw [max_eq_left (by norm_num)]; linarith only [hsqrt_bd, hZ₀_le]
  exact ⟨hqu_pi, hqa_norm, hbt.2.2.1.trans hsqrt_bd, hbt.2.2.2.trans hdqa_bd⟩

/-- Non-vacuous off-manifold global closed-loop trajectory existence on `furutaReactionWheel3DOF`
(`d = 2`, `γ₁ = 1, γ₂ = 1`) starting strictly off `ℳ` from `q_u(0) = 0`, `q_a(0) = (1/1000, 0)ᵀ`,
`q̇_u(0) = 0`, `q̇_a(0) = (0, 0)ᵀ`, proving global forward existence, `|q_u(t)| ≤ π`, exponential
convergence `z(t) → 0`, `ż(t) → 0`, and uniform full-state boundedness via
`ODE.existsUnique_globalForward_of_compactTrapping`. -/
theorem furutaReactionWheel3DOF_offManifold_global_trajectory_exists :
    let K_fn : ℝ → StateVec 2 := fun x₁ ↦ statePt2 0 (-3 * x₁)
    let dK_fn : ℝ → StateVec 2 := fun _ ↦ statePt2 0 (-3)
    let d2K_fn : ℝ → StateVec 2 := fun _ ↦ 0
    let s_fn : ℝ → ℝ := fun _ ↦ -1
    ∃ tr : NDOFTrajectory 2,
      tr.q_a 0 - K_fn (tr.q_u 0) ≠ 0 ∧
      IsNDOFClosedLoopTrajectory furutaReactionWheel3DOF s_fn K_fn dK_fn d2K_fn 1 1 tr ∧
      (∀ t ≥ 0, |tr.q_u t| ≤ Real.pi) ∧
      Tendsto (fun t ↦ tr.q_a t - K_fn (tr.q_u t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ tr.dq_a t - tr.dq_u t • dK_fn (tr.q_u t)) atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ t ≥ 0,
        |tr.q_u t| ≤ B ∧ ‖tr.q_a t‖ ≤ B ∧ |tr.dq_u t| ≤ B ∧ ‖tr.dq_a t‖ ≤ B) := by
  intro K_fn dK_fn d2K_fn s_fn
  let x₀ : StateVec 6 := (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i ↦
    match i with
    | 1 => 1 / 1000
    | _ => 0
  let K_trap : Set (StateVec 6) := Metric.closedBall 0 20
  have htrap : ∀ (T : ℝ) (γ : ℝ → StateVec 6), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Set.Ico 0 T,
        γ t ∈ (Set.univ : Set (StateVec 6)) ∧
          HasDerivWithinAt γ (furutaRWClosedLoopVF (γ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, γ t ∈ K_trap := by
    intro T γ hT hγ0 hγ t ht
    obtain ⟨hge, hd_ext⟩ := extend_forward_hasDerivAt6 hT hγ0 fun s hs ↦ (hγ s hs).2
    obtain ⟨hqu_pi, hqa_norm, hdqu_le, hdqa_norm⟩ := furutaRW_Icc_trapping_bounds ht.1
      (by simp [hγ0, x₀]) (by ext i; fin_cases i <;> simp [hγ0, x₀])
      (by simp [hγ0, x₀]) (by ext i; fin_cases i <;> simp [hγ0, x₀])
      (fun s hs ↦ furutaRW_hasDerivAt_of_vf (hd_ext s ⟨hs.1, hs.2.trans_lt ht.2⟩))
    have hge_ext : (if t < 0 then x₀ + t • furutaRWClosedLoopVF x₀ else γ t) = γ t := hge t ht.1
    dsimp only at hqu_pi hqa_norm hdqu_le hdqa_norm
    rw [hge_ext] at hqu_pi hqa_norm hdqu_le hdqa_norm
    have hqu_sq : (γ t 0) ^ 2 ≤ 16 := by
      rw [← sq_abs]; nlinarith only [hqu_pi.trans Real.pi_lt_four.le, abs_nonneg (γ t 0)]
    have hqa_sq : (γ t 1) ^ 2 + (γ t 2) ^ 2 ≤ 169 := by
      rw [show (γ t 1) ^ 2 + (γ t 2) ^ 2 = ‖statePt2 (γ t 1) (γ t 2)‖ ^ 2 by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]]
      nlinarith only [hqa_norm, norm_nonneg (statePt2 (γ t 1) (γ t 2))]
    have hdqu_sq : (γ t 3) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hdqu_le, abs_nonneg (γ t 3)]
    have hdqa_sq : (γ t 4) ^ 2 + (γ t 5) ^ 2 ≤ 16 := by
      rw [show (γ t 4) ^ 2 + (γ t 5) ^ 2 = ‖statePt2 (γ t 4) (γ t 5)‖ ^ 2 by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]]
      nlinarith only [hdqa_norm, norm_nonneg (statePt2 (γ t 4) (γ t 5))]
    have hsum : ‖γ t‖ ^ 2 = (γ t 0) ^ 2 + (γ t 1) ^ 2 + (γ t 2) ^ 2 +
        (γ t 3) ^ 2 + (γ t 4) ^ 2 + (γ t 5) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]; simp [Real.norm_eq_abs, sq_abs, add_assoc]
    simpa [K_trap, Metric.mem_closedBall, dist_zero_right] using
      le_of_sq_le_sq (by linarith only [hsum, hqu_sq, hqa_sq, hdqu_sq, hdqa_sq]) (by norm_num)
  obtain ⟨γ, hγ0, hγ_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ contDiff_furutaRWClosedLoopVF.contDiffOn (Set.mem_univ x₀)
    (isCompact_closedBall 0 20) (Set.subset_univ _) htrap
  let tr : NDOFTrajectory 2 :=
    ⟨fun t ↦ γ t 0, fun t ↦ statePt2 (γ t 1) (γ t 2),
      fun t ↦ γ t 3, fun t ↦ statePt2 (γ t 4) (γ t 5)⟩
  have htr_ode :
      IsNDOFClosedLoopTrajectory furutaReactionWheel3DOF s_fn K_fn dK_fn d2K_fn 1 1 tr :=
    (isNDOFClosedLoopTrajectory_iff ..).mpr fun t ht ↦ furutaRW_hasDerivAt_of_vf (hγ_sol t ht).2.2
  have hne : tr.q_a 0 - K_fn (tr.q_u 0) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : StateVec 2 ↦ v 0) h0
    simp only [tr, hγ0, x₀, K_fn, PiLp.sub_apply, statePt2_apply_0, WithLp.equiv_symm_apply,
      sub_zero, PiLp.zero_apply] at h; norm_num at h
  have hall_bds : ∀ t ≥ 0,
      |tr.q_u t| ≤ Real.pi ∧ ‖tr.q_a t‖ ≤ 13 ∧ |tr.dq_u t| ≤ 1 ∧ ‖tr.dq_a t‖ ≤ 4 := fun t ht ↦
    furutaRW_Icc_trapping_bounds ht (by simp [tr, hγ0, x₀])
      (by ext i; fin_cases i <;> simp [tr, hγ0, x₀]) (by simp [tr, hγ0, x₀])
      (by ext i; fin_cases i <;> simp [tr, hγ0, x₀])
      (fun s hs ↦ (isNDOFClosedLoopTrajectory_iff ..).mp htr_ode s hs.1)
  obtain ⟨hz, hdz, _, _⟩ :=
    (furutaReactionWheel3DOF_orbital_stabilization zero_lt_one zero_lt_one).2 tr htr_ode
  refine ⟨tr, hne, htr_ode, fun t ht ↦ (hall_bds t ht).1, hz, hdz, ⟨13, fun t ht ↦ ?_⟩⟩
  obtain ⟨hqu, hqa, hdqu, hdqa⟩ := hall_bds t ht
  exact ⟨hqu.trans (by linarith only [Real.pi_lt_four]), hqa, by linarith, by linarith⟩

/-- Structural **A1** obstruction for the serial 3-link rotary double pendulum: for any positive
pendulum inertia parameters `c₁, c₂ > 0`, the actuated rotary-arm inertia entry
`J₀ + c₁ sin² q_{a,2} + c₂ sin²(q_{a,2} + q_u)` depends non-trivially on the actuated inner
pendulum angle `q_{a,2}` and therefore cannot be represented by any `UnderactuatedNDOFSystem 2`
satisfying Assumption **A1** (`M = M(q_u)`). -/
theorem serialRotaryDoublePendulum_violates_A1 {J₀ c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ¬ ∃ sys : UnderactuatedNDOFSystem 2, ∀ q_u q_a2 : ℝ,
      sys.m_aa q_u 0 0 = J₀ + c₁ * (Real.sin q_a2) ^ 2 + c₂ * (Real.sin (q_a2 + q_u)) ^ 2 := by
  rintro ⟨sys, h⟩
  have h0 := h 0 0
  have hpi := h 0 (Real.pi / 2)
  simp only [Real.sin_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    Real.sin_pi_div_two, one_pow, mul_one] at h0 hpi
  linarith

end Papers.arxiv_2109_06724
