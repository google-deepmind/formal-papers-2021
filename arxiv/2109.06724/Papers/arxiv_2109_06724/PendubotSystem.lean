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

public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2109_06724.Defs
public import Papers.arxiv_2109_06724.ImmersionDesign
public import Papers.arxiv_2109_06724.MainOrbitalStabilization
public import Papers.arxiv_2109_06724.MultiplePotentialWells
public import Papers.arxiv_2109_06724.UnderactuatedMechanical

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pendubot System Model, Target Energy Shaping, and Orbital Stabilization

Formalizes Section 5.2 (`\subsection{Pendubot system}`, `arxiv_v6.tex` lines 1121–1239) of Romero
and Yi (`arXiv:2109.06724v2`): 2-DOF Euler-Lagrange instantiation, Structural Properties 1–3,
gain-`k₂` and `k₂ = -1` target shaping (`\eqref{rhopen}`–`\eqref{mpend}`), global `IIOrbitalDesign`
construction, circular-domain and well-trapped orbital stabilization, and Toan et al. non-vacuity.

## Main declarations

- `PendubotParams.toSystem`, `pendubotCoriolisMatrix`, `pendubot_matrix_eulerLagrange_iff`,
  `pendubot_non_lagrangian`, `pendubot_non_passive_mechanical_energy`,
  `pendubot_potential_non_separable`, `pendubot_section2_preFeedback_witnesses`.
- `pendubotShapingS`, `pendubotShapingK`, `pendubot_rho_k2_eq`,
  `pendubot_printed_rhopen_sign_mismatch`, `pendubot_beta_k2_eq`,
  `pendubot_printed_betapen_sign_mismatch`, `pendubotTargetU`, `pendubotTargetM`,
  `pendubot_integral_m_and_U_eq`, `pendubot_integral_m_and_U_at_zero_ne`,
  `pendubotTargetU_min_at_odd_pi`, `pendubotTargetU_even_pi_gt_odd_pi`,
  `pendubotTargetU_strict_local_min_at_even_pi`.
- `PendubotParams.toIIOrbitalDesign`, `contDiff_pendubot_closedLoop`,
  `pendubot_orbital_stabilization`, `pendubot_periodic_domain_stabilization`,
  `pendubot_well_trapped_stabilization`, `pendubotPhysicalParams`, `pendubotPhysicalDesign`,
  `pendubotPhysical_periodic_orbit_exists`, `pendubotPhysical_well_trapped_nonvacuous`.

## Formalization Notes

- Section 5.2 (`arXiv:2109.06724v2`, lines 1152–1165): `\eqref{rhopen}`–`\eqref{betapen}` replace
  `𝔰(x₁)` by `-𝔰(x₁)` without flipping the leading minus sign
  (`pendubot_printed_rhopen_sign_mismatch`, `pendubot_printed_betapen_sign_mismatch`), while
  `\eqref{Upend}`–`\eqref{mpend}` use the unflipped `\eqref{rho}`–`\eqref{bet}` signs and omit the
  positive scale `(2 c₂ + c₃)²` and offset `-U(0)` of `\eqref{m}`–`\eqref{pote}`
  (`pendubot_integral_m_and_U_eq`, `pendubot_integral_m_and_U_at_zero_ne`). In `\eqref{Udpen}`,
  `n > 1` omits `n = 1` (`q_u = π`, line 1170) and includes even `n`, where `2 k π` is a non-global
  strict local minimum (`pendubotTargetU_strict_local_min_at_even_pi`) with `U(π) < U(2 k π)` and
  downward `q_a = 2 k π` (`pendubotTargetU_even_pi_gt_odd_pi`). See
  `Papers/arxiv_2109_06724/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology
open scoped Matrix

section MechanicalModel

private lemma pendubot_det_pos (p : PendubotParams) (q_u : ℝ) :
    0 < p.c₂ * (p.c₁ + p.c₂ + 2 * p.c₃ * Real.cos q_u) - (p.c₂ + p.c₃ * Real.cos q_u) ^ 2 := by
  have hid : p.c₂ * (p.c₁ + p.c₂ + 2 * p.c₃ * Real.cos q_u) -
      (p.c₂ + p.c₃ * Real.cos q_u) ^ 2 = p.c₁ * p.c₂ - p.c₃ ^ 2 * (Real.cos q_u) ^ 2 := by ring
  rw [hid]; nlinarith [p.det_pos, p.c₃_pos, Real.cos_sq_le_one q_u]

namespace PendubotParams

/-- Instantiation of the Pendubot as an `Underactuated2DOFSystem` satisfying Assumption **A1**. -/
noncomputable def toSystem (p : PendubotParams) : Underactuated2DOFSystem where
  m_uu _ := p.c₂
  m_au q_u := p.c₂ + p.c₃ * Real.cos q_u
  m_aa q_u := p.c₁ + p.c₂ + 2 * p.c₃ * Real.cos q_u
  c_a _ := 0
  c_bar_u q_u := p.c₃ * Real.sin q_u
  c_act_uu q_u := -p.c₃ * Real.sin q_u
  c_p q_u := -2 * p.c₃ * Real.sin q_u
  c_s _ := 0
  V_u q_u q_a := -p.c₄ * p.g * Real.cos q_a - p.c₅ * p.g * Real.cos (q_a + q_u)
  gradU_V q_u q_a := p.c₅ * p.g * Real.sin (q_a + q_u)
  gradA_V q_u q_a := p.c₄ * p.g * Real.sin q_a + p.c₅ * p.g * Real.sin (q_a + q_u)
  m_uu_pos _ := p.c₂_pos
  m_aa_pos q_u := (mul_pos_iff_of_pos_left p.c₂_pos).mp
    (by nlinarith [pendubot_det_pos p q_u, sq_nonneg (p.c₂ + p.c₃ * Real.cos q_u)])
  det_inertia_pos := pendubot_det_pos p
  hasDerivAt_V_u q_u q_a := by
    have hs : HasDerivAt (fun u => q_a + u) 1 q_u := by
      simpa using (hasDerivAt_id q_u).const_add q_a
    convert ((hs.cos).const_mul (p.c₅ * p.g)).const_sub (-p.c₄ * p.g * Real.cos q_a)
      using 1; simp
  hasDerivAt_V_a q_u q_a := by
    have hc1 : HasDerivAt (fun a => -p.c₄ * p.g * Real.cos a)
        (p.c₄ * p.g * Real.sin q_a) q_a := by
      convert (Real.hasDerivAt_cos q_a).const_mul (-p.c₄ * p.g) using 1; ring
    have hs : HasDerivAt (fun a => a + q_u) 1 q_a := by
      simpa using (hasDerivAt_id q_a).add_const q_u
    convert hc1.fun_sub ((hs.cos).const_mul (p.c₅ * p.g)) using 1; simp

section
variable (p : PendubotParams) (q u a : ℝ)
@[simp] theorem toSystem_m_uu : p.toSystem.m_uu q = p.c₂ := by rfl
@[simp] theorem toSystem_m_au : p.toSystem.m_au q = p.c₂ + p.c₃ * Real.cos q := by rfl
@[simp] theorem toSystem_m_aa : p.toSystem.m_aa q = p.c₁ + p.c₂ + 2 * p.c₃ * Real.cos q := by rfl
@[simp] theorem toSystem_c_a : p.toSystem.c_a q = 0 := by rfl
@[simp] theorem toSystem_c_bar_u : p.toSystem.c_bar_u q = p.c₃ * Real.sin q := by rfl
@[simp] theorem toSystem_c_act_uu : p.toSystem.c_act_uu q = -p.c₃ * Real.sin q := by rfl
@[simp] theorem toSystem_c_p : p.toSystem.c_p q = -2 * p.c₃ * Real.sin q := by rfl
@[simp] theorem toSystem_c_s : p.toSystem.c_s q = 0 := by rfl
@[simp] theorem toSystem_V_u :
    p.toSystem.V_u u a = -p.c₄ * p.g * Real.cos a - p.c₅ * p.g * Real.cos (a + u) := by rfl
@[simp] theorem toSystem_gradU_V : p.toSystem.gradU_V u a = p.c₅ * p.g * Real.sin (a + u) := by rfl
@[simp] theorem toSystem_gradA_V :
    p.toSystem.gradA_V u a = p.c₄ * p.g * Real.sin a + p.c₅ * p.g * Real.sin (a + u) := by rfl
end

end PendubotParams

/-- The `2 × 2` Coriolis and centrifugal matrix `C(q, q̇)` of the Pendubot. -/
noncomputable def pendubotCoriolisMatrix (p : PendubotParams) (q_u dq_u dq_a : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => 0
    | 0, 1 => p.c₃ * Real.sin q_u * dq_a
    | 1, 0 => p.c₃ * Real.sin q_u * (-dq_u - dq_a)
    | 1, 1 => p.c₃ * Real.sin q_u * (-dq_u)

/-- Explicit expansion of `C(q, q̇) q̇`, exhibiting `-c₃ sin(q_u) q̇_u²` (`c_{act,uu}`). -/
theorem pendubotCoriolisMatrix_mulVec (p : PendubotParams) (q_u dq_u dq_a : ℝ) :
    pendubotCoriolisMatrix p q_u dq_u dq_a *ᵥ ![dq_u, dq_a] =
      ![p.c₃ * Real.sin q_u * dq_a ^ 2,
        -p.c₃ * Real.sin q_u * dq_u ^ 2 - 2 * p.c₃ * Real.sin q_u * dq_a * dq_u] := by
  ext i; fin_cases i <;>
    · simp only [pendubotCoriolisMatrix, Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Exact partial derivatives `∂V / ∂q_u = gradU_V` and `∂V / ∂q_a = gradA_V` for the Pendubot. -/
theorem hasDerivAt_pendubot_V (p : PendubotParams) (q_u q_a : ℝ) :
    HasDerivAt (fun u => p.toSystem.V_u u q_a) (p.toSystem.gradU_V q_u q_a) q_u ∧
      HasDerivAt (fun a => p.toSystem.V_u q_u a) (p.toSystem.gradA_V q_u q_a) q_a :=
  ⟨p.toSystem.hasDerivAt_V_u q_u q_a, p.toSystem.hasDerivAt_V_a q_u q_a⟩

/-- Equivalence between `M(q_u) q̈ + C(q, q̇) q̇ + ∇V(q) = G τ` and `Satisfies2DOFEulerLagrange`. -/
theorem pendubot_matrix_eulerLagrange_iff (p : PendubotParams)
    (q_u q_a dq_u dq_a ddq_u ddq_a τ : ℝ) :
    p.toSystem.inertiaMatrix q_u *ᵥ ![ddq_u, ddq_a] +
        pendubotCoriolisMatrix p q_u dq_u dq_a *ᵥ ![dq_u, dq_a] +
        ![p.toSystem.gradU_V q_u q_a, p.toSystem.gradA_V q_u q_a] = τ • ![(0 : ℝ), 1] ↔
      p.toSystem.Satisfies2DOFEulerLagrange q_u q_a dq_u dq_a ddq_u ddq_a τ := by
  rw [Underactuated2DOFSystem.satisfies2DOFEulerLagrange_iff, pendubotCoriolisMatrix_mulVec,
    funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Underactuated2DOFSystem.inertiaMatrix_apply_00, Underactuated2DOFSystem.inertiaMatrix_apply_01,
    Underactuated2DOFSystem.inertiaMatrix_apply_10, Underactuated2DOFSystem.inertiaMatrix_apply_11,
    Matrix.cons_val_zero, Matrix.cons_val_one, PendubotParams.toSystem_m_uu,
    PendubotParams.toSystem_m_au, PendubotParams.toSystem_m_aa, PendubotParams.toSystem_c_a,
    PendubotParams.toSystem_c_bar_u, PendubotParams.toSystem_c_act_uu, PendubotParams.toSystem_c_p,
    PendubotParams.toSystem_c_s, PendubotParams.toSystem_gradU_V, PendubotParams.toSystem_gradA_V]
  exact ⟨fun ⟨h0, h1⟩ => ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ => ⟨by linarith, by linarith⟩⟩

/-- Non-Lagrangian obstruction on the Pendubot around `q_u = π / 2`. -/
theorem pendubot_non_lagrangian (p : PendubotParams) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ L : StateVec 4 → ℝ, ContDiff ℝ 2 L ∧ ∀ (x : StateVec 4) (ddq_u ddq_a : ℝ),
        x 0 ∈ Set.Ioo (Real.pi / 2 - ε) (Real.pi / 2 + ε) →
        lagrangianELResidual_u L x ddq_u ddq_a = p.toSystem.m_uu (x 0) * ddq_u +
          p.toSystem.c_bar_u (x 0) * (x 3) ^ 2 + p.toSystem.c_a (x 0) * (x 2) ^ 2 +
          p.toSystem.gradU_V (x 0) (x 1) ∧ lagrangianELResidual_a L x ddq_u ddq_a = ddq_a :=
  non_lagrangian_obstruction p.toSystem hε (by simp [Real.sin_pi_div_two, p.c₃_pos.ne'])

/-- Non-passivity obstruction on the Pendubot at `q_u = π / 2` for any mechanical energy. -/
theorem pendubot_non_passive_mechanical_energy (p : PendubotParams) (q_a : ℝ)
    {M_uu M_au M_aa M_uu' M_au' M_aa' : ℝ → ℝ} {gV_u gV_a : ℝ → ℝ → ℝ}
    (hM_uu_pos : 0 < M_uu (Real.pi / 2)) :
    ¬ ∀ (dq_u dq_a u : ℝ), mechanicalEnergyRate M_uu M_au M_aa M_uu' M_au' M_aa' gV_u gV_a
        p.toSystem (statePt4 (Real.pi / 2) q_a dq_u dq_a) u ≤ dq_a * u :=
  non_passive_mechanical_energy_obstruction p.toSystem
    (by simp [Real.cos_pi_div_two, p.c₂_pos.ne'])
    (by simp [Real.sin_pi_div_two, p.c₃_pos.ne']) hM_uu_pos

/-- Non-separability of the Pendubot gravitational potential energy `V(q_u, q_a)`. -/
theorem pendubot_potential_non_separable (p : PendubotParams) :
    ¬ ∃ (V_x V_y : ℝ → ℝ), ∀ u a : ℝ, p.toSystem.V_u u a = V_x a + V_y u := by
  refine non_separable_potential_criterion p.toSystem (q_u := 0) (q_a₁ := 0)
    (q_a₂ := Real.pi / 2) ?_
  simp only [PendubotParams.toSystem_gradU_V, add_zero, Real.sin_zero, mul_zero,
    Real.sin_pi_div_two, mul_one]; exact (mul_pos p.c₅_pos p.g_pos).ne

/-- Concrete Pendubot counterexamples for the omitted `+ m_{au}(q_u) q̈_a` and
`c_{act,uu}(q_u) q̇_u²` terms in the pre-feedback derivation. -/
theorem pendubot_section2_preFeedback_witnesses (p : PendubotParams) :
    ¬ p.toSystem.SatisfiesPreFeedbackDynamics 0 0 0 0 0 1 1 ∧
      ¬ p.toSystem.Satisfies2DOFEulerLagrange (Real.pi / 2) (-(Real.pi / 2)) 1 0 0 0
          (p.toSystem.collocatedPreFeedback (Real.pi / 2) (-(Real.pi / 2)) 1 0 0 -
            p.toSystem.c_act_uu (Real.pi / 2) * 1 ^ 2) := by
  have hmau0 : p.toSystem.m_au 0 ≠ 0 := by
    simp only [PendubotParams.toSystem_m_au, Real.cos_zero, mul_one]; linarith [p.c₂_pos, p.c₃_pos]
  exact ⟨p.toSystem.omitted_mau_term_counterexample (q_u := 0) hmau0 one_ne_zero (by simp),
    p.toSystem.omitted_c_act_uu_mismatch (by simp [Real.sin_pi_div_two, p.c₃_pos.ne'])
      one_ne_zero (by rw [Underactuated2DOFSystem.satisfiesPreFeedbackDynamics_iff]; simp)⟩

end MechanicalModel

section TargetShaping

/-- General gain-`k₂` design function `𝔰(x₁) = -k₂ (c₂ + c₃ cos x₁) + c₂` for the Pendubot. -/
noncomputable def pendubotShapingS (p : PendubotParams) (k₂ x₁ : ℝ) : ℝ :=
  -k₂ * (p.c₂ + p.c₃ * Real.cos x₁) + p.c₂

theorem pendubotShapingS_def (p : PendubotParams) (k₂ x₁ : ℝ) :
    pendubotShapingS p k₂ x₁ = -k₂ * (p.c₂ + p.c₃ * Real.cos x₁) + p.c₂ := by rfl

/-- General gain-`k₂` immersion function `𝒦(x₁) = -k₂ x₁` for the Pendubot. -/
def pendubotShapingK (k₂ x₁ : ℝ) : ℝ := -k₂ * x₁

theorem pendubotShapingK_def (k₂ x₁ : ℝ) : pendubotShapingK k₂ x₁ = -k₂ * x₁ := by rfl

/-- Matching identity `𝒦'(x₁) = (𝔰(x₁) - m_{uu}(x₁)) / m_{au}(x₁) = -k₂` when `m_{au}(x₁) ≠ 0`. -/
theorem pendubot_matching_k2 (p : PendubotParams) (k₂ x₁ : ℝ) (hmau : p.toSystem.m_au x₁ ≠ 0) :
    HasDerivAt (pendubotShapingK k₂) (-k₂) x₁ ∧ HasDerivAt (fun _ : ℝ => -k₂) 0 x₁ ∧
      -k₂ = (pendubotShapingS p k₂ x₁ - p.toSystem.m_uu x₁) / p.toSystem.m_au x₁ := by
  refine ⟨?_, hasDerivAt_const x₁ (-k₂), ?_⟩
  · convert (hasDerivAt_id x₁).const_mul (-k₂) using 1 <;> [ext x; skip]
    · simp [pendubotShapingK_def]
    · ring
  · simp only [PendubotParams.toSystem_m_au, PendubotParams.toSystem_m_uu,
      pendubotShapingS_def] at hmau ⊢; field_simp [hmau]; ring

/-- Evaluation of `ρ(x₁) = -∇_u V_u(x₁, 𝒦(x₁)) / 𝔰(x₁)` for general gain `k₂`. -/
theorem pendubot_rho_k2_eq (p : PendubotParams) (k₂ x₁ : ℝ) :
    -(p.toSystem.gradU_V x₁ (pendubotShapingK k₂ x₁) / pendubotShapingS p k₂ x₁) =
      p.c₅ * p.g * Real.sin ((1 - k₂) * x₁) / (k₂ * (p.c₂ + p.c₃ * Real.cos x₁) - p.c₂) := by
  simp only [PendubotParams.toSystem_gradU_V, pendubotShapingK_def, pendubotShapingS_def]
  rw [show -k₂ * x₁ + x₁ = (1 - k₂) * x₁ by ring, show -k₂ * (p.c₂ + p.c₃ * Real.cos x₁) + p.c₂ =
    -(k₂ * (p.c₂ + p.c₃ * Real.cos x₁) - p.c₂) by ring, div_neg, neg_neg]

/-- Sign mismatch witness at `k₂ = -1, x₁ = π / 4` for the leading sign in `\eqref{rhopen}`. -/
theorem pendubot_printed_rhopen_sign_mismatch (p : PendubotParams) :
    -(p.c₅ * p.g * Real.sin ((1 - (-1 : ℝ)) * (Real.pi / 4)) /
        ((-1 : ℝ) * (p.c₂ + p.c₃ * Real.cos (Real.pi / 4)) - p.c₂)) ≠
      -(p.toSystem.gradU_V (Real.pi / 4) (pendubotShapingK (-1) (Real.pi / 4)) /
          pendubotShapingS p (-1) (Real.pi / 4)) := by
  rw [pendubot_rho_k2_eq]
  have hsin : Real.sin ((1 - (-1 : ℝ)) * (Real.pi / 4)) = 1 := by
    rw [show (1 - (-1 : ℝ)) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hs_pos : 0 < 2 * p.c₂ + p.c₃ * Real.cos (Real.pi / 4) := by
    nlinarith [p.s_neg_one_pos, p.c₃_pos, Real.neg_one_le_cos (Real.pi / 4)]
  have hden : (-1 : ℝ) * (p.c₂ + p.c₃ * Real.cos (Real.pi / 4)) - p.c₂ =
      -(2 * p.c₂ + p.c₃ * Real.cos (Real.pi / 4)) := by ring
  rw [hsin, hden, mul_one, div_neg, neg_neg]
  intro heq
  have hzero : p.c₅ * p.g / (2 * p.c₂ + p.c₃ * Real.cos (Real.pi / 4)) = 0 := by linarith
  exact (div_pos (mul_pos p.c₅_pos p.g_pos) hs_pos).ne' hzero

/-- Evaluation of `β(x₁) = -c̄_u(x₁) 𝒦'(x₁)² / 𝔰(x₁)` for general gain `k₂`. -/
theorem pendubot_beta_k2_eq (p : PendubotParams) (k₂ x₁ : ℝ) :
    -((p.toSystem.c_bar_u x₁ * (-k₂) ^ 2 + p.toSystem.c_a x₁ +
        p.toSystem.m_au x₁ * 0) / pendubotShapingS p k₂ x₁) =
      p.c₃ * k₂ ^ 2 * Real.sin x₁ / (k₂ * (p.c₂ + p.c₃ * Real.cos x₁) - p.c₂) := by
  simp only [PendubotParams.toSystem_c_bar_u, PendubotParams.toSystem_c_a,
    PendubotParams.toSystem_m_au, pendubotShapingS_def, mul_zero, add_zero]
  rw [show p.c₃ * Real.sin x₁ * (-k₂) ^ 2 = p.c₃ * k₂ ^ 2 * Real.sin x₁ by ring,
    show -k₂ * (p.c₂ + p.c₃ * Real.cos x₁) + p.c₂ =
      -(k₂ * (p.c₂ + p.c₃ * Real.cos x₁) - p.c₂) by ring, div_neg, neg_neg]

/-- Sign mismatch witness at `k₂ = -1, x₁ = π / 2` for the leading sign in `\eqref{betapen}`. -/
theorem pendubot_printed_betapen_sign_mismatch (p : PendubotParams) :
    -(p.c₃ * (-1 : ℝ) ^ 2 * Real.sin (Real.pi / 2) /
        ((-1 : ℝ) * (p.c₂ + p.c₃ * Real.cos (Real.pi / 2)) - p.c₂)) ≠
      -((p.toSystem.c_bar_u (Real.pi / 2) * (-(-1 : ℝ)) ^ 2 + p.toSystem.c_a (Real.pi / 2) +
          p.toSystem.m_au (Real.pi / 2) * 0) / pendubotShapingS p (-1) (Real.pi / 2)) := by
  rw [pendubot_beta_k2_eq]
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, add_zero, mul_one]; intro heq
  have hzero : p.c₃ / (2 * p.c₂) = 0 := by field_simp [p.c₂_pos.ne'] at heq ⊢; linarith
  exact (div_pos p.c₃_pos (by linarith [p.c₂_pos])).ne' hzero

/-- Under `c₃ < c₂`, `m_{au}(x₁) ≥ c₂ - c₃ > 0` for all `x₁`, while `c̄_u(k π) = 0`. -/
theorem pendubot_a2_coefficients (p : PendubotParams) (hc : p.c₃ < p.c₂) (x₁ : ℝ) (k : ℤ) :
    p.c₂ - p.c₃ ≤ p.toSystem.m_au x₁ ∧ 0 < p.toSystem.m_au x₁ ∧
      p.toSystem.c_bar_u (k * Real.pi) = 0 := by
  refine ⟨?_, ?_, by simp [Real.sin_int_mul_pi]⟩ <;>
    · simp only [PendubotParams.toSystem_m_au]; nlinarith [p.c₃_pos, Real.neg_one_le_cos x₁]

/-- Target potential energy `U(x₁)` for `k₂ = -1` (`\eqref{Upend}`). -/
noncomputable def pendubotTargetU (p : PendubotParams) (x₁ : ℝ) : ℝ :=
  2 * p.c₅ * p.g * (p.c₂ + p.c₃ * Real.cos x₁) /
    (p.c₃ ^ 2 * (4 * p.c₂ ^ 2 + 4 * p.c₂ * p.c₃ * Real.cos x₁ + p.c₃ ^ 2 * (Real.cos x₁) ^ 2))

theorem pendubotTargetU_def (p : PendubotParams) (x₁ : ℝ) :
    pendubotTargetU p x₁ = 2 * p.c₅ * p.g * (p.c₂ + p.c₃ * Real.cos x₁) /
      (p.c₃ ^ 2 * (4 * p.c₂ ^ 2 + 4 * p.c₂ * p.c₃ * Real.cos x₁ +
        p.c₃ ^ 2 * (Real.cos x₁) ^ 2)) := by rfl

/-- Factored denominator representation of `pendubotTargetU`. -/
theorem pendubotTargetU_eq_div_sq (p : PendubotParams) (x₁ : ℝ) :
    pendubotTargetU p x₁ = 2 * p.c₅ * p.g * (p.c₂ + p.c₃ * Real.cos x₁) /
      (p.c₃ ^ 2 * (2 * p.c₂ + p.c₃ * Real.cos x₁) ^ 2) := by
  rw [pendubotTargetU_def]; congr 2; ring

/-- Target inertia function `m(x₁) = 1 / (2 c₂ + c₃ cos x₁)²` for `k₂ = -1` (`\eqref{mpend}`). -/
noncomputable def pendubotTargetM (p : PendubotParams) (x₁ : ℝ) : ℝ :=
  1 / (2 * p.c₂ + p.c₃ * Real.cos x₁) ^ 2

theorem pendubotTargetM_def (p : PendubotParams) (x₁ : ℝ) :
    pendubotTargetM p x₁ = 1 / (2 * p.c₂ + p.c₃ * Real.cos x₁) ^ 2 := by rfl

/-- Uniform positive lower and upper bounds on `𝔰(x₁) = 2 c₂ + c₃ cos x₁` for `k₂ = -1`. -/
theorem pendubotShapingS_neg_one_bounds (p : PendubotParams) (x₁ : ℝ) :
    0 < 2 * p.c₂ - p.c₃ ∧ 2 * p.c₂ - p.c₃ ≤ 2 * p.c₂ + p.c₃ * Real.cos x₁ ∧
      2 * p.c₂ + p.c₃ * Real.cos x₁ ≤ 2 * p.c₂ + p.c₃ :=
  ⟨by linarith [p.s_neg_one_pos], by nlinarith [p.c₃_pos, Real.neg_one_le_cos x₁],
    by nlinarith [p.c₃_pos, Real.cos_le_one x₁]⟩

private lemma pendubot_s_neg_one_pos (p : PendubotParams) (x₁ : ℝ) :
    0 < 2 * p.c₂ + p.c₃ * Real.cos x₁ :=
  (pendubotShapingS_neg_one_bounds p x₁).1.trans_le (pendubotShapingS_neg_one_bounds p x₁).2.1
private lemma hasDerivAt_s_neg_one (p : PendubotParams) (x₁ : ℝ) :
    HasDerivAt (fun x => 2 * p.c₂ + p.c₃ * Real.cos x) (-p.c₃ * Real.sin x₁) x₁ := by
  convert ((Real.hasDerivAt_cos x₁).const_mul p.c₃).const_add (2 * p.c₂) using 1; ring
private lemma hasDerivAt_s_sq (p : PendubotParams) (x₁ : ℝ) :
    HasDerivAt (fun x => (2 * p.c₂ + p.c₃ * Real.cos x) ^ 2)
      (2 * (2 * p.c₂ + p.c₃ * Real.cos x₁) * (-p.c₃ * Real.sin x₁)) x₁ := by
  have hd := hasDerivAt_s_neg_one p x₁
  convert hd.fun_mul hd using 1 <;> [ext x; skip] <;> ring

/-- Positivity of `pendubotTargetM` across all `x₁ ∈ ℝ`. -/
theorem pendubotTargetM_pos (p : PendubotParams) (x₁ : ℝ) : 0 < pendubotTargetM p x₁ := by
  rw [pendubotTargetM_def]; have hs := pendubot_s_neg_one_pos p x₁; positivity

/-- Differential law `m'(x₁) = -2 β(x₁) m(x₁)` for `pendubotTargetM` at `k₂ = -1`. -/
theorem hasDerivAt_pendubotTargetM (p : PendubotParams) (x₁ : ℝ) :
    HasDerivAt (pendubotTargetM p)
      (-2 * (-(p.c₃ * Real.sin x₁ / (2 * p.c₂ + p.c₃ * Real.cos x₁))) *
        pendubotTargetM p x₁) x₁ := by
  have hs_ne := (pendubot_s_neg_one_pos p x₁).ne'
  convert (hasDerivAt_s_sq p x₁).fun_inv (pow_ne_zero 2 hs_ne) using 1
  · ext x; rw [pendubotTargetM_def, one_div]
  · rw [pendubotTargetM_def]; field_simp [hs_ne]

/-- Differential law `U'(x₁) = -ρ(x₁) m(x₁)` for `pendubotTargetU` and `pendubotTargetM`. -/
theorem hasDerivAt_pendubotTargetU (p : PendubotParams) (x₁ : ℝ) :
    HasDerivAt (pendubotTargetU p)
      ((p.c₅ * p.g * Real.sin (x₁ + x₁) / (2 * p.c₂ + p.c₃ * Real.cos x₁)) *
        pendubotTargetM p x₁) x₁ := by
  have hs_pos := pendubot_s_neg_one_pos p x₁; have hc3_pos := p.c₃_pos
  have hc : HasDerivAt (fun x => p.c₂ + p.c₃ * Real.cos x) (-p.c₃ * Real.sin x₁) x₁ := by
    convert ((Real.hasDerivAt_cos x₁).const_mul p.c₃).const_add p.c₂ using 1; ring
  convert (hc.const_mul (2 * p.c₅ * p.g)).div
    ((hasDerivAt_s_sq p x₁).const_mul (p.c₃ ^ 2)) (by positivity) using 1
  · ext x; exact pendubotTargetU_eq_div_sq p x
  · rw [pendubotTargetM_def, show x₁ + x₁ = 2 * x₁ by ring, Real.sin_two_mul]
    field_simp [hs_pos.ne', hc3_pos.ne']; ring

/-- Exact scaling and offset relation between `\eqref{m}`–`\eqref{pote}` and
`pendubotTargetM`–`pendubotTargetU` (`\eqref{mpend}`–`\eqref{Upend}`). -/
theorem pendubot_integral_m_and_U_eq (p : PendubotParams) (x₁ : ℝ) :
    let β := fun s => -(p.c₃ * Real.sin s / (2 * p.c₂ + p.c₃ * Real.cos s))
    let m_int := fun s => Real.exp (-2 * ∫ u in (0 : ℝ)..s, β u)
    let ρ := fun s => -(p.c₅ * p.g * Real.sin (s + s) / (2 * p.c₂ + p.c₃ * Real.cos s))
    m_int x₁ = (2 * p.c₂ + p.c₃) ^ 2 * pendubotTargetM p x₁ ∧
      (-(∫ s in (0 : ℝ)..x₁, ρ s * m_int s)) =
        (2 * p.c₂ + p.c₃) ^ 2 * (pendubotTargetU p x₁ - pendubotTargetU p 0) := by
  intro β m_int ρ
  have hc_den : Continuous (fun s : ℝ => 2 * p.c₂ + p.c₃ * Real.cos s) :=
    continuous_const.add (continuous_const.mul Real.continuous_cos)
  have h0_pos : 0 < 2 * p.c₂ + p.c₃ := by linarith [p.c₂_pos, p.c₃_pos]
  have hm_eq : ∀ y : ℝ, m_int y = (2 * p.c₂ + p.c₃) ^ 2 * pendubotTargetM p y := fun y => by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun u => Real.log (2 * p.c₂ + p.c₃ * Real.cos u)) (β s) s := fun s _ => by
      convert (hasDerivAt_s_neg_one p s).log (pendubot_s_neg_one_pos p s).ne' using 1
      dsimp [β]; ring
    have hβ_c : Continuous β := Continuous.neg <| Continuous.div
      (continuous_const.mul Real.continuous_sin) hc_den
      fun s => (pendubot_s_neg_one_pos p s).ne'
    dsimp [m_int]; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hβ_c.intervalIntegrable 0 y), Real.cos_zero, mul_one]
    have hs_y := pendubot_s_neg_one_pos p y
    have hlog : -2 * (Real.log (2 * p.c₂ + p.c₃ * Real.cos y) - Real.log (2 * p.c₂ + p.c₃)) =
        Real.log (((2 * p.c₂ + p.c₃) / (2 * p.c₂ + p.c₃ * Real.cos y)) ^ 2) := by
      rw [Real.log_pow, Real.log_div h0_pos.ne' hs_y.ne']; ring
    rw [hlog, Real.exp_log (by positivity), pendubotTargetM_def]; field_simp [hs_y.ne']
  have hfun : (fun s => ρ s * m_int s) = fun s => -((2 * p.c₂ + p.c₃) ^ 2 *
      ((p.c₅ * p.g * Real.sin (s + s) / (2 * p.c₂ + p.c₃ * Real.cos s)) *
        pendubotTargetM p s)) := by ext s; dsimp [ρ]; rw [hm_eq s]; ring
  have hc_m : Continuous (pendubotTargetM p) := by
    rw [funext (pendubotTargetM_def p)]
    exact continuous_const.div (hc_den.pow 2)
      fun s => pow_ne_zero 2 (pendubot_s_neg_one_pos p s).ne'
  have hcont : Continuous (fun s => -((2 * p.c₂ + p.c₃) ^ 2 *
      ((p.c₅ * p.g * Real.sin (s + s) / (2 * p.c₂ + p.c₃ * Real.cos s)) *
        pendubotTargetM p s))) :=
    (continuous_const.mul (((continuous_const.mul
      (Real.continuous_sin.comp (continuous_id.add continuous_id))).div hc_den
        fun s => (pendubot_s_neg_one_pos p s).ne').mul hc_m)).neg
  refine ⟨hm_eq x₁, ?_⟩
  rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => ((hasDerivAt_pendubotTargetU p s).const_mul ((2 * p.c₂ + p.c₃) ^ 2)).fun_neg)
    (hcont.intervalIntegrable 0 x₁)]; ring

/-- `pendubotTargetU` achieves its strict global minimum at every odd multiple `(2 k + 1) π`
(including `x₁ = π`), where `q_a = 𝒦(x₁) = x₁` is upright (`cos q_a = -1`). -/
theorem pendubotTargetU_min_at_odd_pi (p : PendubotParams) (k : ℤ) (x₁ : ℝ) :
    pendubotTargetU p ((2 * k + 1 : ℤ) * Real.pi) ≤ pendubotTargetU p x₁ ∧
      (Real.cos x₁ ≠ -1 → pendubotTargetU p ((2 * k + 1 : ℤ) * Real.pi) < pendubotTargetU p x₁) ∧
      Real.cos (pendubotShapingK (-1) ((2 * k + 1 : ℤ) * Real.pi)) = -1 := by
  have hc5 := p.c₅_pos; have hg := p.g_pos; have hs1 := pendubot_s_neg_one_pos p x₁
  have h2c : 0 < 2 * p.c₂ - p.c₃ := by linarith [p.s_neg_one_pos]
  have hcos_odd : Real.cos ((2 * k + 1 : ℤ) * Real.pi) = -1 := by
    push_cast; rw [show (2 * (k : ℝ) + 1) * Real.pi = Real.pi + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hdiff : pendubotTargetU p x₁ - pendubotTargetU p ((2 * k + 1 : ℤ) * Real.pi) =
      2 * p.c₅ * p.g * (1 + Real.cos x₁) *
        ((1 + Real.cos x₁) / 2 * p.c₃ + (1 - Real.cos x₁) / 2 * (2 * p.c₂ - p.c₃)) /
        ((2 * p.c₂ + p.c₃ * Real.cos x₁) ^ 2 * (2 * p.c₂ - p.c₃) ^ 2) := by
    rw [pendubotTargetU_eq_div_sq, pendubotTargetU_eq_div_sq, hcos_odd,
      show 2 * p.c₂ + p.c₃ * (-1 : ℝ) = 2 * p.c₂ - p.c₃ by ring,
      show p.c₂ + p.c₃ * (-1 : ℝ) = p.c₂ - p.c₃ by ring]
    field_simp [hs1.ne', h2c.ne', p.c₃_pos.ne']; ring
  have h1_add : 0 ≤ 1 + Real.cos x₁ := by linarith [Real.neg_one_le_cos x₁]
  have hcomb : 0 < (1 + Real.cos x₁) / 2 * p.c₃ + (1 - Real.cos x₁) / 2 * (2 * p.c₂ - p.c₃) := by
    by_cases hc : Real.cos x₁ ≤ 0
    · linarith [mul_pos (show 0 < (1 - Real.cos x₁) / 2 by linarith [Real.cos_le_one x₁]) h2c,
        mul_nonneg (show 0 ≤ (1 + Real.cos x₁) / 2 by linarith) p.c₃_pos.le]
    · push Not at hc
      linarith [mul_pos (show 0 < (1 + Real.cos x₁) / 2 by linarith) p.c₃_pos,
        mul_nonneg (show 0 ≤ (1 - Real.cos x₁) / 2 by linarith [Real.cos_le_one x₁]) h2c.le]
  refine ⟨?_, fun hne => ?_, by rw [pendubotShapingK_def,
    show -(-1 : ℝ) * ((2 * k + 1 : ℤ) * Real.pi) = (2 * k + 1 : ℤ) * Real.pi by ring, hcos_odd]⟩
  · linarith [show 0 ≤ pendubotTargetU p x₁ - pendubotTargetU p ((2 * k + 1 : ℤ) * Real.pi) by
      rw [hdiff]; exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) h1_add) hcomb.le)
        (by positivity)]
  · have h1_pos : 0 < 1 + Real.cos x₁ := lt_of_le_of_ne h1_add fun h0 => hne (by linarith)
    linarith [show 0 < pendubotTargetU p x₁ - pendubotTargetU p ((2 * k + 1 : ℤ) * Real.pi) by
      rw [hdiff]; exact div_pos (mul_pos (mul_pos (by positivity) h1_pos) hcomb) (by positivity)]

/-- `pendubotTargetU` achieves its global maximum `c₅ g / (2 c₂ c₃²)` at `(2 k + 1) (π / 2)`. -/
theorem pendubotTargetU_max_at_half_pi (p : PendubotParams) (k : ℤ) (x₁ : ℝ) :
    pendubotTargetU p x₁ ≤ pendubotTargetU p ((2 * k + 1 : ℤ) * (Real.pi / 2)) ∧
      pendubotTargetU p ((2 * k + 1 : ℤ) * (Real.pi / 2)) =
        p.c₅ * p.g / (2 * p.c₂ * p.c₃ ^ 2) := by
  have hc2 := p.c₂_pos; have hc5 := p.c₅_pos; have hg := p.g_pos
  have hcos_half : Real.cos ((2 * k + 1 : ℤ) * (Real.pi / 2)) = 0 := by
    push_cast; rw [show (2 * (k : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + k * Real.pi by ring,
      Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  have hval : pendubotTargetU p ((2 * k + 1 : ℤ) * (Real.pi / 2)) =
      p.c₅ * p.g / (2 * p.c₂ * p.c₃ ^ 2) := by
    rw [pendubotTargetU_eq_div_sq, hcos_half, mul_zero, add_zero]
    field_simp [hc2.ne', p.c₃_pos.ne']; ring
  refine ⟨?_, hval⟩
  rw [hval, pendubotTargetU_eq_div_sq]; have hs := pendubot_s_neg_one_pos p x₁
  have hdiff : p.c₅ * p.g / (2 * p.c₂ * p.c₃ ^ 2) -
      2 * p.c₅ * p.g * (p.c₂ + p.c₃ * Real.cos x₁) /
        (p.c₃ ^ 2 * (2 * p.c₂ + p.c₃ * Real.cos x₁) ^ 2) =
      p.c₅ * p.g * (Real.cos x₁) ^ 2 / (2 * p.c₂ * (2 * p.c₂ + p.c₃ * Real.cos x₁) ^ 2) := by
    field_simp [hc2.ne', p.c₃_pos.ne', hs.ne']; ring
  linarith [show 0 ≤ p.c₅ * p.g * (Real.cos x₁) ^ 2 /
    (2 * p.c₂ * (2 * p.c₂ + p.c₃ * Real.cos x₁) ^ 2) by positivity]

/-- At even multiples `2 k π` (`n = 2` in `\eqref{Udpen}`), `pendubotTargetU` exceeds `U(π)`
strictly and the actuated link is downward (`cos q_a = 1`). -/
theorem pendubotTargetU_even_pi_gt_odd_pi (p : PendubotParams) (k : ℤ) :
    pendubotTargetU p Real.pi < pendubotTargetU p (2 * k * Real.pi) ∧
      Real.cos (pendubotShapingK (-1) (2 * k * Real.pi)) = 1 := by
  have hcos_even : Real.cos (2 * k * Real.pi) = 1 := by
    rw [show (2 : ℝ) * k * Real.pi = (0 : ℝ) + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hmin := pendubotTargetU_min_at_odd_pi p 0 (2 * k * Real.pi)
  simp only [mul_zero, zero_add, Int.cast_one, one_mul] at hmin
  exact ⟨hmin.2.1 (by rw [hcos_even]; norm_num),
    by rw [pendubotShapingK_def, show -(-1 : ℝ) * (2 * k * Real.pi) = 2 * k * Real.pi by ring,
      hcos_even]⟩

/-- Even multiples `2 k π` are non-global strict local minima of `pendubotTargetU` on
`(-π/2 + 2 k π, π/2 + 2 k π)` with `U(π) < U(2 k π) < U(x)` whenever `0 < |x - 2 k π| < π / 2`
and `U(x) < U(π/2)`. -/
theorem pendubotTargetU_strict_local_min_at_even_pi (p : PendubotParams) (k : ℤ) {x : ℝ}
    (hx_ne : x ≠ 2 * k * Real.pi) (hx_dist : |x - 2 * k * Real.pi| < Real.pi / 2) :
    pendubotTargetU p Real.pi < pendubotTargetU p (2 * k * Real.pi) ∧
      pendubotTargetU p (2 * k * Real.pi) < pendubotTargetU p x ∧
      pendubotTargetU p x < pendubotTargetU p (Real.pi / 2) := by
  have hc2 := p.c₂_pos; have hc3 := p.c₃_pos; have hc5 := p.c₅_pos; have hg := p.g_pos
  have h2c : 0 < 2 * p.c₂ - p.c₃ := by linarith [p.s_neg_one_pos]
  have hcos_even : Real.cos (2 * k * Real.pi) = 1 := by
    rw [show (2 : ℝ) * k * Real.pi = (0 : ℝ) + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hcos_x_eq : Real.cos x = Real.cos (x - 2 * k * Real.pi) := by
    conv_lhs => rw [show x = (x - 2 * k * Real.pi) + k * (2 * Real.pi) by ring]
    rw [Real.cos_add_int_mul_two_pi]
  have hcos_pos : 0 < Real.cos x := by
    rw [hcos_x_eq]
    have habs := abs_lt.mp hx_dist
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_lt_one : Real.cos x < 1 := by
    rw [hcos_x_eq]
    have hsub := abs_lt.mp hx_dist
    have hsin_nz : Real.sin (x - 2 * k * Real.pi) ≠ 0 := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hx_ne) with hneg | hpos
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [Real.pi_pos])).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])).ne'
    have hsq : Real.cos (x - 2 * k * Real.pi) ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (x - 2 * k * Real.pi), sq_pos_of_ne_zero hsin_nz]
    exact lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ by rw [h1] at hsq; norm_num at hsq
  have hden1 : 0 < 2 * p.c₂ + p.c₃ * Real.cos x := pendubot_s_neg_one_pos p x
  have hden0 : 0 < 2 * p.c₂ + p.c₃ := by linarith
  have hnum_pos : 0 < p.c₂ + (p.c₂ + p.c₃) * Real.cos x := by nlinarith
  have hdiff_loc : pendubotTargetU p x - pendubotTargetU p (2 * k * Real.pi) =
      2 * p.c₅ * p.g * (1 - Real.cos x) * (p.c₂ + (p.c₂ + p.c₃) * Real.cos x) /
        ((2 * p.c₂ + p.c₃ * Real.cos x) ^ 2 * (2 * p.c₂ + p.c₃) ^ 2) := by
    rw [pendubotTargetU_eq_div_sq, pendubotTargetU_eq_div_sq, hcos_even, mul_one]
    field_simp [hden1.ne', hden0.ne', hc3.ne']; ring
  have hlt_x : pendubotTargetU p (2 * k * Real.pi) < pendubotTargetU p x := by
    have hpos : 0 < pendubotTargetU p x - pendubotTargetU p (2 * k * Real.pi) := by
      rw [hdiff_loc]
      exact div_pos (mul_pos (mul_pos (by positivity) (by linarith)) hnum_pos) (by positivity)
    linarith
  have hdiff_max : pendubotTargetU p (Real.pi / 2) - pendubotTargetU p x =
      p.c₅ * p.g * (Real.cos x) ^ 2 / (2 * p.c₂ * (2 * p.c₂ + p.c₃ * Real.cos x) ^ 2) := by
    have hmax := (pendubotTargetU_max_at_half_pi p 0 0).2
    norm_num at hmax
    rw [hmax, pendubotTargetU_eq_div_sq]
    field_simp [hc2.ne', hc3.ne', hden1.ne']; ring
  have hlt_max : pendubotTargetU p x < pendubotTargetU p (Real.pi / 2) := by
    have hpos : 0 < pendubotTargetU p (Real.pi / 2) - pendubotTargetU p x := by
      rw [hdiff_max]; exact div_pos (mul_pos (mul_pos hc5 hg) (sq_pos_of_pos hcos_pos))
        (by positivity)
    linarith
  exact ⟨(pendubotTargetU_even_pi_gt_odd_pi p k).1, hlt_x, hlt_max⟩

/-- Normalization mismatch at `x₁ = 0` between zero-based `\eqref{m}`–`\eqref{pote}` and the
printed `\eqref{mpend}`–`\eqref{Upend}` expressions. -/
theorem pendubot_integral_m_and_U_at_zero_ne (p : PendubotParams)
    (hne : 2 * p.c₂ + p.c₃ ≠ 1) :
    (1 : ℝ) ≠ pendubotTargetM p 0 ∧ (0 : ℝ) ≠ pendubotTargetU p 0 := by
  have hm0 : pendubotTargetM p 0 = 1 / (2 * p.c₂ + p.c₃) ^ 2 := by
    rw [pendubotTargetM_def, Real.cos_zero, mul_one]
  have h0_pos : 0 < 2 * p.c₂ + p.c₃ := by linarith [p.c₂_pos, p.c₃_pos]
  have hu0_pos : 0 < pendubotTargetU p 0 := by
    rw [pendubotTargetU_eq_div_sq, Real.cos_zero, mul_one]
    have hc2 := p.c₂_pos; have hc3 := p.c₃_pos; have hc5 := p.c₅_pos; have hg := p.g_pos
    positivity
  refine ⟨fun hm1 ↦ hne ?_, hu0_pos.ne⟩
  rw [hm0, one_div] at hm1
  have hsq : (2 * p.c₂ + p.c₃) ^ 2 = 1 ^ 2 := by
    have hin : ((2 * p.c₂ + p.c₃) ^ 2)⁻¹ = 1 := hm1.symm
    rw [inv_eq_one] at hin
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · linarith

/-- Exact depth of the Pendubot potential well on `[π / 2, 3 π / 2]`. -/
theorem pendubotTargetU_well_depth (p : PendubotParams) :
    min (pendubotTargetU p (Real.pi / 2)) (pendubotTargetU p (3 * Real.pi / 2)) -
        pendubotTargetU p Real.pi =
      p.c₅ * p.g / (2 * p.c₂ * (2 * p.c₂ - p.c₃) ^ 2) ∧
      0 < p.c₅ * p.g / (2 * p.c₂ * (2 * p.c₂ - p.c₃) ^ 2) := by
  have hc2 := p.c₂_pos; have hc5 := p.c₅_pos; have hg := p.g_pos
  have h1 : pendubotTargetU p (Real.pi / 2) = p.c₅ * p.g / (2 * p.c₂ * p.c₃ ^ 2) := by
    simpa using (pendubotTargetU_max_at_half_pi p 0 0).2
  have h3 : pendubotTargetU p (3 * Real.pi / 2) = p.c₅ * p.g / (2 * p.c₂ * p.c₃ ^ 2) := by
    have hm := (pendubotTargetU_max_at_half_pi p 1 0).2; norm_num at hm
    rwa [show (3 : ℝ) * (Real.pi / 2) = 3 * Real.pi / 2 by ring] at hm
  have hpi : pendubotTargetU p Real.pi =
      2 * p.c₅ * p.g * (p.c₂ - p.c₃) / (p.c₃ ^ 2 * (2 * p.c₂ - p.c₃) ^ 2) := by
    rw [pendubotTargetU_eq_div_sq, Real.cos_pi]; ring
  have hs_pos : 0 < 2 * p.c₂ - p.c₃ := by linarith [p.s_neg_one_pos]
  rw [h1, h3, min_self, hpi]; refine ⟨?_, by positivity⟩
  field_simp [hc2.ne', p.c₃_pos.ne', hs_pos.ne']; ring

end TargetShaping

section OrbitalStabilization

namespace PendubotParams

/-- Constructive `IIOrbitalDesign` for the Pendubot on `dom = Set.univ` with `k₂ = -1` and
isolated potential minimum `ξ₁* = π ∈ (π / 2, 3 π / 2)`, assuming `c₃ < c₂`. -/
noncomputable def toIIOrbitalDesign (p : PendubotParams) (hc : p.c₃ < p.c₂) :
    IIOrbitalDesign p.toSystem where
  dom := Set.univ
  dom_open := isOpen_univ
  s_fn x₁ := 2 * p.c₂ + p.c₃ * Real.cos x₁
  K_fn x₁ := x₁
  dK_fn _ := 1
  d2K_fn _ := 0
  m_fn := pendubotTargetM p
  U_fn := pendubotTargetU p
  gradA_gradU_V q_u q_a := p.c₅ * p.g * Real.cos (q_a + q_u)
  m_au_ne_zero x₁ _ := (pendubot_a2_coefficients p hc x₁ 0).2.1.ne'
  s_ne_zero x₁ _ := (pendubot_s_neg_one_pos p x₁).ne'
  cont_m_uu := continuous_const.continuousOn
  cont_m_au := (continuous_const.add (continuous_const.mul Real.continuous_cos)).continuousOn
  cont_c_a := continuous_const.continuousOn
  cont_c_bar_u := (continuous_const.mul Real.continuous_sin).continuousOn
  cont_s := (continuous_const.add (continuous_const.mul Real.continuous_cos)).continuousOn
  cont_d2K := continuous_const.continuousOn
  contDiff_rho := ContDiff.contDiffOn <| ContDiff.neg <| ContDiff.div
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.add contDiff_id)))
    (contDiff_const.add (contDiff_const.mul Real.contDiff_cos))
    fun x₁ => (pendubot_s_neg_one_pos p x₁).ne'
  contDiff_beta := by
    refine ContDiff.contDiffOn (ContDiff.neg (ContDiff.div ?_
      (contDiff_const.add (contDiff_const.mul Real.contDiff_cos))
      fun x₁ => (pendubot_s_neg_one_pos p x₁).ne'))
    simp only [toSystem_c_bar_u, toSystem_c_a, toSystem_m_au, one_pow, mul_one, mul_zero, add_zero]
    exact contDiff_const.mul Real.contDiff_sin
  hasDerivAt_K x₁ _ := hasDerivAt_id x₁
  hasDerivAt_dK x₁ _ := hasDerivAt_const x₁ 1
  dK_eq x₁ _ := by
    have hmau := (pendubot_a2_coefficients p hc x₁ 0).2.1.ne'
    simp only [toSystem_m_uu, toSystem_m_au] at hmau ⊢
    rw [show 2 * p.c₂ + p.c₃ * Real.cos x₁ - p.c₂ = p.c₂ + p.c₃ * Real.cos x₁ by ring,
      div_self hmau]
  m_pos x₁ _ := pendubotTargetM_pos p x₁
  hasDerivAt_m x₁ _ := by simpa using hasDerivAt_pendubotTargetM p x₁
  hasDerivAt_U x₁ _ := hasDerivAt_pendubotTargetU p x₁
  hasDerivAt_gradU_V x₁ _ x₂ := by
    have hs : HasDerivAt (fun a => a + x₁) 1 x₂ := by simpa using (hasDerivAt_id x₂).add_const x₁
    convert (hs.sin).const_mul (p.c₅ * p.g) using 1 <;> [ext a; skip] <;> simp
  cont_gradA_gradU_V := (continuous_const.mul (Real.continuous_cos.comp
    (continuous_snd.add continuous_fst))).continuousOn
  ξ₁_star := Real.pi
  a_min := Real.pi / 2
  b_min := 3 * Real.pi / 2
  Icc_sub_dom := Set.subset_univ _
  a_min_lt := by linarith [Real.pi_pos]
  lt_b_min := by linarith [Real.pi_pos]
  U_min_le x₁ _ := by simpa using (pendubotTargetU_min_at_odd_pi p 0 x₁).1
  U_deriv_neg_left x₁ hx := by
    have hsin : Real.sin (x₁ + x₁) < 0 := by
      rw [show x₁ + x₁ = (2 * x₁ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2]))
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos p.c₅_pos p.g_pos) hsin) (pendubot_s_neg_one_pos p x₁))
      (pendubotTargetM_pos p x₁)
  U_deriv_pos_right x₁ hx := by
    have hsin : 0 < Real.sin (x₁ + x₁) := by
      rw [show x₁ + x₁ = (2 * x₁ - 2 * Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    exact mul_pos (div_pos (mul_pos (mul_pos p.c₅_pos p.g_pos) hsin)
      (pendubot_s_neg_one_pos p x₁)) (pendubotTargetM_pos p x₁)

section
variable (p : PendubotParams) (h : p.c₃ < p.c₂) (x : ℝ)
@[simp] theorem toIIOrbitalDesign_dom : (p.toIIOrbitalDesign h).dom = Set.univ := by rfl
@[simp] theorem toIIOrbitalDesign_s_fn :
    (p.toIIOrbitalDesign h).s_fn x = 2 * p.c₂ + p.c₃ * Real.cos x := by rfl
@[simp] theorem toIIOrbitalDesign_K_fn : (p.toIIOrbitalDesign h).K_fn x = x := by rfl
@[simp] theorem toIIOrbitalDesign_dK_fn : (p.toIIOrbitalDesign h).dK_fn x = 1 := by rfl
@[simp] theorem toIIOrbitalDesign_d2K_fn : (p.toIIOrbitalDesign h).d2K_fn x = 0 := by rfl
@[simp] theorem toIIOrbitalDesign_m_fn : (p.toIIOrbitalDesign h).m_fn = pendubotTargetM p := by rfl
@[simp] theorem toIIOrbitalDesign_U_fn : (p.toIIOrbitalDesign h).U_fn = pendubotTargetU p := by rfl
@[simp] theorem toIIOrbitalDesign_ξ₁_star : (p.toIIOrbitalDesign h).ξ₁_star = Real.pi := by rfl
@[simp] theorem toIIOrbitalDesign_a_min : (p.toIIOrbitalDesign h).a_min = Real.pi / 2 := by rfl
@[simp] theorem toIIOrbitalDesign_b_min : (p.toIIOrbitalDesign h).b_min = 3 * Real.pi / 2 := by rfl
end

end PendubotParams

/-- End-to-end I&I orbital stabilization for the Pendubot around `x₁ = π`: continuum of lifted
closed-loop periodic orbits on `ℳ`, compact-`x₁` boundedness, `ω`-limit convergence `ω(x) ⊆ ℳ`,
and augmented-trajectory attractivity. -/
theorem pendubot_orbital_stabilization (p : PendubotParams) (hc : p.c₃ < p.c₂) {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    let design := p.toIIOrbitalDesign hc
    (∀ ξ₀ : StateVec 2, ξ₀ 0 ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) →
      design.targetHamiltonian ξ₀ ∈ Set.Ioo (pendubotTargetU p Real.pi)
          (min (pendubotTargetU p (Real.pi / 2)) (pendubotTargetU p (3 * Real.pi / 2))) →
      ∃ (X : ℝ → StateVec 2) (T : ℝ), X 0 = ξ₀ ∧
        IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂) (design.immersionMap ∘ X) T ∧
        ∀ t : ℝ, (design.immersionMap ∘ X) t ∈ {y : StateVec 4 | design.manifoldMap y = 0}) ∧
    (∀ (K_dom : Set ℝ), IsCompact K_dom → ∀ (x : ℝ → StateVec 4),
      (∀ t ≥ 0, x t 0 ∈ K_dom) → IsTrajectoryOf (design.closedLoopField γ₁ γ₂) x →
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) ∧
        Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
        (ODE.omegaLimitSet x).Nonempty ∧ IsCompact (ODE.omegaLimitSet x) ∧
        ODE.omegaLimitSet x ⊆ {y : StateVec 4 | design.manifoldMap y = 0} ∧
        Tendsto (fun t => Metric.infDist (x t) {y : StateVec 4 | design.manifoldMap y = 0})
          atTop (𝓝 0)) ∧
    (∀ (K_dom : Set ℝ), IsCompact K_dom → ∀ (x : ℝ → StateVec 4) (z : ℝ → StateVec 2),
      (∀ t ≥ 0, x t 0 ∈ K_dom) →
      IsAugmentedTrajectory p.toSystem.preFeedbackDrift p.toSystem.preFeedbackInputMat
        (design.augmentedControlVec γ₁ γ₂) design.manifoldMap x z →
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) ∧
        Tendsto z atTop (𝓝 0)) :=
  (p.toIIOrbitalDesign hc).proposition2_ii_orbital_stabilization hγ₁ hγ₂ (by simp)

/-- Unconditional circular-domain orbital stabilization of the Pendubot on
`AddCircle (2 * Real.pi)` for every initial condition and arbitrary positive gains `γ₁, γ₂ > 0`. -/
theorem pendubot_periodic_domain_stabilization (p : PendubotParams) (hc : p.c₃ < p.c₂)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {x : ℝ → StateVec 4}
    (hx : ∀ t ≥ 0, HasDerivAt x ((p.toIIOrbitalDesign hc).closedLoopField γ₁ γ₂ (x t)) t) :
    let design := p.toIIOrbitalDesign hc
    Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
      ∃ B_v : ℝ, (∀ t ≥ 0, |x t 2| ≤ B_v ∧ |x t 3| ≤ B_v) ∧
      ∃ K : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) × ℝ × ℝ), IsCompact K ∧
        ∀ t ≥ 0, ((x t 0 : AddCircle (2 * Real.pi)), (x t 1 : AddCircle (2 * Real.pi)),
          x t 2, x t 3) ∈ K := by
  refine (p.toIIOrbitalDesign hc).proposition2_of_periodic_domain hγ₁ hγ₂ (by simp)
    (fun x₁ => by simp [pendubotTargetM_def, Real.cos_add_two_pi])
    (fun x₁ => by simp [Real.cos_add_two_pi]) (fun x₁ => by simp [Real.sin_add_two_pi])
    (fun x₁ => by simp [Real.cos_add_two_pi]) (fun x₁ => by simp) (fun x₁ y => ?_) hx
  change p.c₅ * p.g * Real.cos (((x₁ + 2 * Real.pi) + y) + (x₁ + 2 * Real.pi)) =
    p.c₅ * p.g * Real.cos ((x₁ + y) + x₁)
  rw [show ((x₁ + 2 * Real.pi) + y) + (x₁ + 2 * Real.pi) =
    (((x₁ + y) + x₁) + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi]

/-- Explicit Bernoulli energy-comparison upper bound `R_max` for the Pendubot on
`[π / 2, 3 π / 2]`. -/
noncomputable abbrev pendubotWellBound (p : PendubotParams) (γ₁ γ₂ r₀ z₀ z₁ : ℝ) : ℝ :=
  let m_min := 1 / (2 * p.c₂ + p.c₃) ^ 2
  let M_r := max (1 / (2 * p.c₂ - p.c₃) ^ 3) (p.c₂ + p.c₃)
  let Z₀ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ * (z₀ ^ 2 + z₁ ^ 2))
  let a₁ := 2 * M_r ^ 2 * 1 * Z₀
  let a₂ := M_r * (p.c₅ * p.g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)
  let k₁ := dampedOscillatorDecayRate γ₁ γ₂ / 2
  ((Real.sqrt r₀ + Real.sqrt (2 / m_min) * a₂ / (2 * k₁)) *
    Real.exp ((2 / m_min) * a₁ / (2 * k₁))) ^ 2

/-- Global `C¹` regularity of the Pendubot closed-loop vector field
`(p.toIIOrbitalDesign hc).closedLoopField γ₁ γ₂` on `ℝ⁴`. -/
theorem contDiff_pendubot_closedLoop (p : PendubotParams) (hc : p.c₃ < p.c₂) (γ₁ γ₂ : ℝ) :
    ContDiff ℝ 1 ((p.toIIOrbitalDesign hc).closedLoopField γ₁ γ₂) := by
  let design := p.toIIOrbitalDesign hc
  have hp : ∀ i : Fin 4, ContDiff ℝ 1 (fun y : StateVec 4 => y i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hsin0 : ContDiff ℝ 1 (fun y : StateVec 4 => Real.sin (y 0)) :=
    Real.contDiff_sin.comp (hp 0)
  have hcos0 : ContDiff ℝ 1 (fun y : StateVec 4 => Real.cos (y 0)) :=
    Real.contDiff_cos.comp (hp 0)
  have hsin10 : ContDiff ℝ 1 (fun y : StateVec 4 => Real.sin (y 1 + y 0)) :=
    Real.contDiff_sin.comp ((hp 1).add (hp 0))
  have hs0 : ContDiff ℝ 1 (fun y : StateVec 4 => 2 * p.c₂ + p.c₃ * Real.cos (y 0)) :=
    contDiff_const.add (contDiff_const.mul hcos0)
  have hs0_ne : ∀ y : StateVec 4, 2 * p.c₂ + p.c₃ * Real.cos (y 0) ≠ 0 :=
    fun y => (pendubot_s_neg_one_pos p (y 0)).ne'
  have hu : ContDiff ℝ 1 (design.orbitalController γ₁ γ₂) := by
    have h1 : ContDiff ℝ 1 (fun y : StateVec 4 =>
        -((1 * ((y 3) ^ 2 * (p.c₃ * Real.sin (y 0)) + (y 2) ^ 2 * 0) -
          p.c₂ * 0 * (y 2) ^ 2) / (2 * p.c₂ + p.c₃ * Real.cos (y 0)))) :=
      (((contDiff_const.mul (((hp 3).pow 2).mul (contDiff_const.mul hsin0) |>.add
        (((hp 2).pow 2).mul contDiff_const))).sub
          ((contDiff_const.mul contDiff_const).mul ((hp 2).pow 2))).div hs0 hs0_ne).neg
    have h2 : ContDiff ℝ 1 (fun y : StateVec 4 =>
        (1 * (p.c₅ * p.g * Real.sin (y 1 + y 0)) +
          p.c₂ * (γ₁ * (y 1 - y 0) + γ₂ * (y 3 - 1 * y 2))) /
          (2 * p.c₂ + p.c₃ * Real.cos (y 0))) :=
      ((contDiff_const.mul (contDiff_const.mul hsin10)).add (contDiff_const.mul
        ((contDiff_const.mul ((hp 1).sub (hp 0))).add
          (contDiff_const.mul ((hp 3).sub (contDiff_const.mul (hp 2))))))).div hs0 hs0_ne
    convert h1.sub h2 using 1
    ext y
    rw [IIOrbitalDesign.orbitalController_def]
    simp only [IIOrbitalDesign.manifoldMap_apply_0, IIOrbitalDesign.manifoldMap_apply_1,
      PendubotParams.toIIOrbitalDesign_K_fn, PendubotParams.toIIOrbitalDesign_dK_fn,
      PendubotParams.toIIOrbitalDesign_d2K_fn, PendubotParams.toIIOrbitalDesign_s_fn,
      PendubotParams.toSystem_m_uu, PendubotParams.toSystem_c_bar_u,
      PendubotParams.toSystem_c_a, PendubotParams.toSystem_gradU_V, design]
  have hpi : ContDiff ℝ 1
      (fun y : StateVec 4 => fun i : Fin 4 => design.closedLoopField γ₁ γ₂ y i) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · simpa [IIOrbitalDesign.closedLoopField_def] using hp 2
    · simpa [IIOrbitalDesign.closedLoopField_def] using hp 3
    · have hdrift2 : ContDiff ℝ 1 (fun y : StateVec 4 =>
          -(1 / p.c₂) * ((p.c₃ * Real.sin (y 0)) * (y 3) ^ 2 +
            0 * (y 2) ^ 2 + p.c₅ * p.g * Real.sin (y 1 + y 0)) +
          design.orbitalController γ₁ γ₂ y * -((p.c₂ + p.c₃ * Real.cos (y 0)) / p.c₂)) :=
        (contDiff_const.mul ((((contDiff_const.mul hsin0).mul ((hp 3).pow 2)).add
          (contDiff_const.mul ((hp 2).pow 2))).add (contDiff_const.mul hsin10))).add
            (hu.mul ((contDiff_const.add (contDiff_const.mul hcos0)).div_const p.c₂).neg)
      convert hdrift2 using 1
      ext y
      change (design.closedLoopField γ₁ γ₂ y 2) = _
      rw [IIOrbitalDesign.closedLoopField_def]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Underactuated2DOFSystem.preFeedbackDrift_apply_2,
        Underactuated2DOFSystem.preFeedbackInputVec_apply_2,
        PendubotParams.toSystem_m_uu, PendubotParams.toSystem_m_au,
        PendubotParams.toSystem_c_bar_u, PendubotParams.toSystem_c_a,
        PendubotParams.toSystem_gradU_V, design]
    · simpa [IIOrbitalDesign.closedLoopField_def] using hu
  have heq : design.closedLoopField γ₁ γ₂ =
      fun y : StateVec 4 =>
        (EuclideanSpace.equiv (Fin 4) ℝ).symm
          (fun i => design.closedLoopField γ₁ γ₂ y i) := by
    ext y i; rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm :
    (Fin 4 → ℝ) →L[ℝ] StateVec 4).contDiff.comp hpi

private lemma pendubot_well_Icc_bounds (p : PendubotParams) (hc : p.c₃ < p.c₂)
    (γ₁ γ₂ : ℝ) (x₀ : StateVec 4) :
    let design := p.toIIOrbitalDesign hc
    let m_min := 1 / (2 * p.c₂ + p.c₃) ^ 2
    let M_ratio := max (1 / (2 * p.c₂ - p.c₃) ^ 3) (p.c₂ + p.c₃)
    (0 < m_min) ∧
    (∀ u ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2), m_min ≤ design.m_fn u) ∧
    (∀ u ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2),
      |design.m_fn u / design.s_fn u| ≤ M_ratio ∧ |p.toSystem.c_bar_u u| ≤ M_ratio ∧
      |p.toSystem.m_au u| ≤ M_ratio) ∧
    (∀ u ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2), ∀ z₁ : ℝ,
      |z₁| ≤ Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
        ((design.manifoldMap x₀ 0) ^ 2 + (design.manifoldMap x₀ 1) ^ 2)) →
        |p.toSystem.gradU_V u (design.K_fn u) -
          p.toSystem.gradU_V u (design.K_fn u + z₁)| ≤ (p.c₅ * p.g) * |z₁|) ∧
    (∀ u ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2), |design.dK_fn u| ≤ 1) ∧
    (∀ r₀ : ℝ, design.wellEnergyBound γ₁ γ₂ x₀ m_min M_ratio (p.c₅ * p.g) 1 r₀ =
      pendubotWellBound p γ₁ γ₂ r₀ (design.manifoldMap x₀ 0) (design.manifoldMap x₀ 1)) := by
  intro design m_min M_ratio
  have h23_pos : 0 < 2 * p.c₂ + p.c₃ := by linarith [p.c₂_pos, p.c₃_pos]
  have hc_pos : 0 < p.c₂ + p.c₃ := by linarith [p.c₂_pos, p.c₃_pos]
  have hMr_nn : 0 ≤ M_ratio := le_trans hc_pos.le (le_max_right _ _)
  have hMg_pos : 0 < p.c₅ * p.g := mul_pos p.c₅_pos p.g_pos
  refine ⟨div_pos zero_lt_one (pow_pos h23_pos 2), ?_, ?_, ?_, fun u _ => by simp [design], ?_⟩
  · intro u _; rw [PendubotParams.toIIOrbitalDesign_m_fn, pendubotTargetM_def]
    have hb := pendubotShapingS_neg_one_bounds p u; have hs := pendubot_s_neg_one_pos p u
    exact one_div_le_one_div_of_le (pow_pos hs 2) (pow_le_pow_left₀ hs.le hb.2.2 2)
  · intro u _
    have hb := pendubotShapingS_neg_one_bounds p u
    have hs := pendubot_s_neg_one_pos p u
    refine ⟨?_, ?_, ?_⟩
    · have hms : |design.m_fn u / design.s_fn u| = 1 / (2 * p.c₂ + p.c₃ * Real.cos u) ^ 3 := by
        simp only [design, PendubotParams.toIIOrbitalDesign_m_fn,
          PendubotParams.toIIOrbitalDesign_s_fn, pendubotTargetM_def]
        rw [abs_of_pos (by positivity)]; field_simp [hs.ne']
      rw [hms]; exact (one_div_le_one_div_of_le (pow_pos hb.1 3)
        (pow_le_pow_left₀ hb.1.le hb.2.1 3)).trans (le_max_left _ _)
    · simp only [PendubotParams.toSystem_c_bar_u, abs_mul, abs_of_pos p.c₃_pos]
      exact (show p.c₃ * |Real.sin u| ≤ p.c₂ + p.c₃ by
        nlinarith [Real.abs_sin_le_one u, p.c₂_pos, p.c₃_pos]).trans (le_max_right _ _)
    · simp only [PendubotParams.toSystem_m_au]
      exact ((abs_add_le _ _).trans (by
        rw [abs_of_pos p.c₂_pos, abs_mul, abs_of_pos p.c₃_pos]
        exact add_le_add le_rfl (mul_le_of_le_one_right p.c₃_pos.le
          (Real.abs_cos_le_one u)))).trans (le_max_right _ _)
  · intro u _ z₁ _; refine design.gradU_V_lipschitz_of_bound (by simp [design]) fun s _ => ?_
    change |p.c₅ * p.g * Real.cos ((u + s * z₁) + u)| ≤ p.c₅ * p.g
    rw [abs_mul, abs_of_pos hMg_pos]
    exact mul_le_of_le_one_right hMg_pos.le (Real.abs_cos_le_one _)
  · intro r₀
    rw [IIOrbitalDesign.wellEnergyBound_def]
    dsimp only [pendubotWellBound]
    rw [max_eq_left hMr_nn, max_eq_left hMg_pos.le, max_eq_left zero_le_one]

/-- Potential-well trapping, Euclidean `ℝ⁴` boundedness, `ω`-limit convergence `ω(x) ⊆ ℳ`, and
distance convergence `infDist(x(t), ℳ) → 0` for the Pendubot on `(π / 2, 3 π / 2)` whenever
`pendubotWellBound` lies below `c₅ g / (2 c₂ (2 c₂ - c₃)²)`. -/
theorem pendubot_well_trapped_stabilization (p : PendubotParams) (hc : p.c₃ < p.c₂)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {x : ℝ → StateVec 4}
    (hx0_Ioo : x 0 0 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2))
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx : ∀ t ≥ 0, HasDerivAt x ((p.toIIOrbitalDesign hc).closedLoopField γ₁ γ₂ (x t)) t)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hH₀ : targetHamiltonianVal (pendubotTargetM p) (pendubotTargetU p) (x 0 0) (x 0 2) -
      pendubotTargetU p Real.pi ≤ r₀)
    (hR_well : pendubotWellBound p γ₁ γ₂ r₀
      ((p.toIIOrbitalDesign hc).manifoldMap (x 0) 0)
      ((p.toIIOrbitalDesign hc).manifoldMap (x 0) 1) <
        p.c₅ * p.g / (2 * p.c₂ * (2 * p.c₂ - p.c₃) ^ 2)) :
    (∀ t ≥ 0, x t 0 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) ∧
      Tendsto (fun t => (p.toIIOrbitalDesign hc).manifoldMap (x t)) atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ B) ∧
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) ∧
      (ODE.omegaLimitSet x).Nonempty ∧
      IsCompact (ODE.omegaLimitSet x) ∧
      ODE.omegaLimitSet x ⊆ {y : StateVec 4 | (p.toIIOrbitalDesign hc).manifoldMap y = 0} ∧
      Tendsto (fun t => Metric.infDist (x t)
        {y : StateVec 4 | (p.toIIOrbitalDesign hc).manifoldMap y = 0}) atTop (𝓝 0) := by
  let design := p.toIIOrbitalDesign hc
  obtain ⟨hm_pos, hm_Icc, hMr_Icc, hMg_Icc, hdK_Icc, _⟩ :=
    pendubot_well_Icc_bounds p hc γ₁ γ₂ (x 0)
  have hMr_nn : 0 ≤ max (1 / (2 * p.c₂ - p.c₃) ^ 3) (p.c₂ + p.c₃) :=
    le_trans (by linarith [p.c₂_pos, p.c₃_pos]) (le_max_right _ _)
  have hMg_pos : 0 < p.c₅ * p.g := mul_pos p.c₅_pos p.g_pos
  obtain ⟨htrap, hφ, B, hB⟩ := design.proposition2_well_trapped hγ₁ hγ₂ hx0_Ioo hx_cont
    (fun t ht _ => hx t ht) hm_pos hm_Icc hMr_Icc hMg_Icc hdK_Icc hr₀_pos hH₀
    (by simp only [max_eq_left hMr_nn, max_eq_left hMg_pos.le, max_eq_left zero_le_one, design,
          PendubotParams.toIIOrbitalDesign_U_fn, PendubotParams.toIIOrbitalDesign_a_min,
          PendubotParams.toIIOrbitalDesign_b_min, PendubotParams.toIIOrbitalDesign_ξ₁_star,
          (pendubotTargetU_well_depth p).1]
        exact hR_well)
  have hbdd : Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) :=
    (Metric.isBounded_iff_subset_closedBall (0 : StateVec 4)).mpr
      ⟨B, by rintro _ ⟨⟨t, ht⟩, rfl⟩; simpa [dist_zero_right] using hB t ht⟩
  obtain ⟨hne, hcomp_om, hsub_om, hinf⟩ :=
    closedLoop_omegaLimit_subset_manifold (design.continuous_manifoldMap rfl) hbdd hφ
  exact ⟨htrap, hφ, ⟨B, hB⟩, hbdd, hne, hcomp_om, hsub_om, hinf⟩

/-- Physical Pendubot parameters from Toan et al. (`arxiv_v6.tex` line 1168). -/
noncomputable def pendubotPhysicalParams : PendubotParams :=
  { c₁ := 0.2 * 0.13 ^ 2 + 0.052 * 0.2 ^ 2 + 0.338, c₂ := 0.052 * 0.15 ^ 2 + 0.00117,
    c₃ := 0.052 * 0.2 * 0.15, c₄ := 0.2 * 0.13 + 0.052 * 0.2, c₅ := 0.052 * 0.15, g := 9.81,
    c₁_pos := by norm_num, c₂_pos := by norm_num, c₃_pos := by norm_num, c₄_pos := by norm_num,
    c₅_pos := by norm_num, g_pos := by norm_num, det_pos := by norm_num,
    s_neg_one_pos := by norm_num }

/-- Strict coupling dominance `c₃ < c₂` (`0.00156 < 0.00234`) for `pendubotPhysicalParams`. -/
theorem pendubotPhysicalParams_c3_lt_c2 :
    pendubotPhysicalParams.c₃ < pendubotPhysicalParams.c₂ := by
  simp only [pendubotPhysicalParams]; norm_num

/-- Global `IIOrbitalDesign` instantiated on `pendubotPhysicalParams`. -/
noncomputable abbrev pendubotPhysicalDesign : IIOrbitalDesign pendubotPhysicalParams.toSystem :=
  pendubotPhysicalParams.toIIOrbitalDesign pendubotPhysicalParams_c3_lt_c2

/-- Concrete non-trivial closed-loop periodic orbit on `ℳ` around `x₁ = π` for the physical
Pendubot under the simulation gains `(γ₁, γ₂) = (10, 5)` (`arxiv_v6.tex` line 1170). -/
theorem pendubotPhysical_periodic_orbit_exists :
    let ξ₀ := statePt2 Real.pi 1
    ∃ (X : ℝ → StateVec 2) (T : ℝ), X 0 = ξ₀ ∧
      IsNonTrivialPeriodicOrbit (pendubotPhysicalDesign.closedLoopField 10 5)
        (pendubotPhysicalDesign.immersionMap ∘ X) T ∧
      ∀ t : ℝ, (pendubotPhysicalDesign.immersionMap ∘ X) t ∈
        {y : StateVec 4 | pendubotPhysicalDesign.manifoldMap y = 0} := by
  intro ξ₀
  have horb := (pendubot_orbital_stabilization pendubotPhysicalParams
    pendubotPhysicalParams_c3_lt_c2 (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 5)).1
  refine horb ξ₀ ⟨by simp [ξ₀]; linarith [Real.pi_pos], by simp [ξ₀]; linarith [Real.pi_pos]⟩ ?_
  rw [IIOrbitalDesign.targetHamiltonian_def]
  simp only [PendubotParams.toIIOrbitalDesign_m_fn, PendubotParams.toIIOrbitalDesign_U_fn, ξ₀,
    statePt2_apply_0, statePt2_apply_1, one_pow, mul_one]
  have hdepth := (pendubotTargetU_well_depth pendubotPhysicalParams).1
  have hlt : (1 / 2) * pendubotTargetM pendubotPhysicalParams Real.pi <
      pendubotPhysicalParams.c₅ * pendubotPhysicalParams.g / (2 * pendubotPhysicalParams.c₂ *
        (2 * pendubotPhysicalParams.c₂ - pendubotPhysicalParams.c₃) ^ 2) := by
    rw [pendubotTargetM_def, Real.cos_pi]; simp only [pendubotPhysicalParams]; norm_num
  exact ⟨by linarith [pendubotTargetM_pos pendubotPhysicalParams Real.pi], by linarith⟩

/-- Non-vacuity of `pendubot_well_trapped_stabilization` on `pendubotPhysicalParams` with
simulation gains `(γ₁, γ₂) = (10, 5)` at the off-manifold initial state
`x₀ = (π, π + 5 × 10⁻¹⁹, 1, 1 + 7 × 10⁻¹⁹)` (`φ(x₀) ≠ 0`, `x₀ 2 ≠ 0`), explicitly constructing
the global forward closed-loop trajectory `x` via `existsUnique_well_trapped_trajectory` and
retaining the universal trajectory implication. -/
theorem pendubotPhysical_well_trapped_nonvacuous :
    let x₀ := statePt4 Real.pi (Real.pi + 5 / 10 ^ 19) 1 (1 + 7 / 10 ^ 19)
    x₀ 0 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) ∧
      pendubotPhysicalDesign.manifoldMap x₀ ≠ 0 ∧ x₀ 2 ≠ 0 ∧
      (∃ (x : ℝ → StateVec 4), x 0 = x₀ ∧
        (∀ t ≥ 0, x t 0 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) ∧
          HasDerivAt x (pendubotPhysicalDesign.closedLoopField 10 5 (x t)) t) ∧
        Tendsto (fun t => pendubotPhysicalDesign.manifoldMap (x t)) atTop (𝓝 0) ∧
        (∃ B : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ B) ∧
        (ODE.omegaLimitSet x).Nonempty ∧ IsCompact (ODE.omegaLimitSet x) ∧
        ODE.omegaLimitSet x ⊆ {y : StateVec 4 |
          pendubotPhysicalDesign.manifoldMap y = 0 ∧
          y 0 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)}) ∧
      ∀ x : ℝ → StateVec 4, x 0 = x₀ → ContinuousOn x (Set.Ici 0) →
        (∀ t ≥ 0, HasDerivAt x (pendubotPhysicalDesign.closedLoopField 10 5 (x t)) t) →
        (∀ t ≥ 0, x t 0 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) ∧
          Tendsto (fun t => pendubotPhysicalDesign.manifoldMap (x t)) atTop (𝓝 0) ∧
          (∃ B : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ B) ∧
          Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) ∧
          (ODE.omegaLimitSet x).Nonempty ∧ IsCompact (ODE.omegaLimitSet x) ∧
          ODE.omegaLimitSet x ⊆ {y : StateVec 4 | pendubotPhysicalDesign.manifoldMap y = 0} ∧
          Tendsto (fun t => Metric.infDist (x t)
            {y : StateVec 4 | pendubotPhysicalDesign.manifoldMap y = 0}) atTop (𝓝 0) := by
  intro x₀
  have hx0_Ioo : x₀ 0 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
    ⟨by simp [x₀]; linarith [Real.pi_pos], by simp [x₀]; linarith [Real.pi_pos]⟩
  have hφ0 : pendubotPhysicalDesign.manifoldMap x₀ 0 = 5 / 10 ^ 19 ∧
      pendubotPhysicalDesign.manifoldMap x₀ 1 = 7 / 10 ^ 19 := ⟨by simp [x₀], by simp [x₀]⟩
  have hφ_ne : pendubotPhysicalDesign.manifoldMap x₀ ≠ 0 := fun h0 => by
    have h := congrArg (fun v : StateVec 2 => v 0) h0; rw [hφ0.1] at h; norm_num at h
  have hH₀ : targetHamiltonianVal (pendubotTargetM pendubotPhysicalParams)
      (pendubotTargetU pendubotPhysicalParams) (x₀ 0) (x₀ 2) -
      pendubotTargetU pendubotPhysicalParams Real.pi ≤ (250 : ℝ) ^ 2 := by
    simp only [x₀, statePt4_apply_0, statePt4_apply_2, targetHamiltonianVal_def,
      pendubotTargetM_def, Real.cos_pi, pendubotPhysicalParams]; norm_num
  have hR_well : pendubotWellBound pendubotPhysicalParams 10 5 ((250 : ℝ) ^ 2)
      (pendubotPhysicalDesign.manifoldMap x₀ 0) (pendubotPhysicalDesign.manifoldMap x₀ 1) <
      pendubotPhysicalParams.c₅ * pendubotPhysicalParams.g /
        (2 * pendubotPhysicalParams.c₂ *
          (2 * pendubotPhysicalParams.c₂ - pendubotPhysicalParams.c₃) ^ 2) := by
    dsimp only [pendubotWellBound]
    rw [hφ0.1, hφ0.2, dampedOscillatorBoundC_def, dampedOscillatorDecayRate_def]
    set p := pendubotPhysicalParams
    have hZ : Real.sqrt (((10 + 5 ^ 2 + 2) / 2 / min (10 / 2) (1 / 4)) *
        ((5 / 10 ^ 19 : ℝ) ^ 2 + (7 / 10 ^ 19) ^ 2)) = 74 / 10 ^ 19 := by
      rw [show ((10 + 5 ^ 2 + 2) / 2 / min (10 / 2) (1 / 4)) *
        ((5 / 10 ^ 19 : ℝ) ^ 2 + (7 / 10 ^ 19) ^ 2) = (74 / 10 ^ 19 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hZ, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 250)]
    set M_r := max (1 / (2 * p.c₂ - p.c₃) ^ 3) (p.c₂ + p.c₃)
    set k2 := 2 * (min ((10 : ℝ) * 5 / 2) (5 / 2) / ((10 + 5 ^ 2 + 2) / 2) / 2)
    set u := 2 / (1 / (2 * p.c₂ + p.c₃) ^ 2) * (2 * M_r ^ 2 * 1 * (74 / 10 ^ 19)) / k2
    have hu_le : u ≤ 1 / 2 := by dsimp [u, M_r, k2, p, pendubotPhysicalParams]; norm_num
    have hexp_le : Real.exp u ≤ 2 := by
      have h1 : (1 : ℝ) / 2 ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hp : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos u]
    set sm := Real.sqrt (2 / (1 / (2 * p.c₂ + p.c₃) ^ 2))
    have hsm : 0 ≤ sm ∧ sm ≤ 1 := ⟨Real.sqrt_nonneg _,
      by dsimp [sm, p, pendubotPhysicalParams]; rw [Real.sqrt_le_iff]; norm_num⟩
    set c_a2 := M_r * (p.c₅ * p.g * (74 / 10 ^ 19) + M_r * (74 / 10 ^ 19) ^ 2 +
      M_r * (10 + 5) * (74 / 10 ^ 19)) / k2
    have hca2 : 0 ≤ c_a2 ∧ c_a2 ≤ 16 := by
      dsimp [c_a2, M_r, k2, p, pendubotPhysicalParams]; norm_num
    rw [mul_div_assoc sm _ k2]
    have hbase_nn : 0 ≤ (250 + sm * c_a2) * Real.exp u :=
      mul_nonneg (by nlinarith [hsm.1, hca2.1]) (Real.exp_nonneg _)
    have hbase_le : (250 + sm * c_a2) * Real.exp u ≤ 532 :=
      (mul_le_mul (show 250 + sm * c_a2 ≤ 266 by nlinarith [hsm.1, hsm.2, hca2.1, hca2.2])
        hexp_le (Real.exp_nonneg _) (by norm_num)).trans (by norm_num)
    exact (pow_le_pow_left₀ hbase_nn hbase_le 2).trans_lt
      (by dsimp [p, pendubotPhysicalParams]; norm_num)
  refine ⟨hx0_Ioo, hφ_ne, by simp [x₀], ?_, ?_⟩
  · obtain ⟨hm_pos, hm_Icc, hMr_Icc, hMg_Icc, hdK_Icc, hwell_eq⟩ :=
      pendubot_well_Icc_bounds pendubotPhysicalParams pendubotPhysicalParams_c3_lt_c2 10 5 x₀
    obtain ⟨x, hx0_eq, hx_sol, hφ_lim, hB, ⟨hne, hcomp_om, hsub_om⟩, _⟩ :=
      pendubotPhysicalDesign.canonicalWell.existsUnique_well_trapped_trajectory
        (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 5)
        (contDiff_pendubot_closedLoop pendubotPhysicalParams pendubotPhysicalParams_c3_lt_c2
          10 5).contDiffOn
        (x₀ := x₀) (by simpa using hx0_Ioo)
        hm_pos (by simpa only [IIOrbitalDesign.canonicalWell_a_min,
              IIOrbitalDesign.canonicalWell_b_min, PendubotParams.toIIOrbitalDesign_a_min,
              PendubotParams.toIIOrbitalDesign_b_min] using hm_Icc)
        (M_ratio := max (1 / (2 * pendubotPhysicalParams.c₂ - pendubotPhysicalParams.c₃) ^ 3)
          (pendubotPhysicalParams.c₂ + pendubotPhysicalParams.c₃))
        (by simpa only [IIOrbitalDesign.canonicalWell_a_min, IIOrbitalDesign.canonicalWell_b_min,
              PendubotParams.toIIOrbitalDesign_a_min, PendubotParams.toIIOrbitalDesign_b_min,
              PendubotParams.toIIOrbitalDesign_m_fn, PendubotParams.toIIOrbitalDesign_s_fn] using
            hMr_Icc)
        (M_gradU := pendubotPhysicalParams.c₅ * pendubotPhysicalParams.g)
        (by simpa only [IIOrbitalDesign.canonicalWell_a_min, IIOrbitalDesign.canonicalWell_b_min,
              PendubotParams.toIIOrbitalDesign_a_min, PendubotParams.toIIOrbitalDesign_b_min,
              PendubotParams.toIIOrbitalDesign_K_fn] using hMg_Icc)
        (M_dK := 1)
        (by simpa only [IIOrbitalDesign.canonicalWell_a_min, IIOrbitalDesign.canonicalWell_b_min,
              PendubotParams.toIIOrbitalDesign_a_min, PendubotParams.toIIOrbitalDesign_b_min,
              PendubotParams.toIIOrbitalDesign_dK_fn] using hdK_Icc)
        (r₀ := (250 : ℝ) ^ 2) (by norm_num)
        (by simpa only [IIOrbitalDesign.canonicalWell_ξ₁_star,
              PendubotParams.toIIOrbitalDesign_m_fn, PendubotParams.toIIOrbitalDesign_U_fn,
              PendubotParams.toIIOrbitalDesign_ξ₁_star] using hH₀)
        (by simp only [IIOrbitalDesign.canonicalWell_a_min, IIOrbitalDesign.canonicalWell_b_min,
              IIOrbitalDesign.canonicalWell_ξ₁_star, PendubotParams.toIIOrbitalDesign_U_fn,
              PendubotParams.toIIOrbitalDesign_a_min, PendubotParams.toIIOrbitalDesign_b_min,
              PendubotParams.toIIOrbitalDesign_ξ₁_star,
              (pendubotTargetU_well_depth pendubotPhysicalParams).1]
            rw [hwell_eq]
            exact hR_well)
    refine ⟨x, hx0_eq, ?_, hφ_lim, hB, hne, hcomp_om, ?_⟩
    · simpa only [IIOrbitalDesign.canonicalWell_a_min, IIOrbitalDesign.canonicalWell_b_min,
        PendubotParams.toIIOrbitalDesign_a_min, PendubotParams.toIIOrbitalDesign_b_min] using
        hx_sol
    · simpa only [IIOrbitalDesign.canonicalWell_a_min, IIOrbitalDesign.canonicalWell_b_min,
        PendubotParams.toIIOrbitalDesign_a_min, PendubotParams.toIIOrbitalDesign_b_min] using
        hsub_om
  · intro x hx_init hx_cont hx_deriv
    exact pendubot_well_trapped_stabilization pendubotPhysicalParams
      pendubotPhysicalParams_c3_lt_c2 (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 5)
      (by rwa [hx_init]) hx_cont hx_deriv (r₀ := (250 : ℝ) ^ 2) (by norm_num)
      (by rwa [hx_init]) (by rwa [hx_init])

end OrbitalStabilization

end Papers.arxiv_2109_06724
