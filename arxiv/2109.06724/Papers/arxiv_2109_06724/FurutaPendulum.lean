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

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2109_06724.Defs
public import Papers.arxiv_2109_06724.ImmersionDesign
public import Papers.arxiv_2109_06724.MainOrbitalStabilization
public import Papers.arxiv_2109_06724.MultiplePotentialWells
public import Papers.arxiv_2109_06724.UnderactuatedMechanical

/-!
# Furuta Pendulum Benchmark: Mechanical Model, Constructive Design, and Orbital Stabilization

Formalizes Section 5.1 of Romero and Yi (`arXiv:2109.06724v2`) on the Furuta pendulum around its
upright equilibrium `q_u = 0` on `(-π/2, π/2)`.

## Main declarations

- `furutaPhysicalParams`, `FurutaParams.toSystem`, `FurutaParams.coriolisMatrix`,
  `FurutaParams.matrix_euler_lagrange_iff`: Acosta (2010) parameters, **A1** mechanical model,
  matrix Euler-Lagrange equivalence, and non-Lagrangian/non-passive obstructions.
- `furutaDom`, `FurutaParams.furutaS`, `FurutaParams.furutaK`, `FurutaParams.furutaDK`,
  `FurutaParams.furutaD2K`, `FurutaParams.kappa1`, `FurutaParams.kappa2`, `FurutaParams.furutaBeta`,
  `FurutaParams.furutaRho`, `FurutaParams.furutaM`, `FurutaParams.furutaU`, plus
  `furutaPhysical_printed_s_mismatch`, `furutaPhysical_printed_rho_mismatch`,
  `furutaPhysical_printed_m_mismatch`, `furutaPhysical_printed_U_mismatch`: closed-form I&I design
  and discrepancy witnesses.
- `FurutaParams.toIIOrbitalDesignOn`, `FurutaParams.toIIOrbitalDesign`,
  `FurutaParams.periodic_orbits_on_manifold`, `FurutaParams.periodic_orbit_from_initial_angle`,
  `FurutaParams.periodic_orbit_from_initial_angle_in_furutaDom`,
  `FurutaParams.well_trapped_orbital_stabilization`, `FurutaParams.contDiffOn_closedLoop`,
  `furutaPhysicalParams_well_trapped_nonvacuous`: `IIOrbitalDesign` instances, periodic orbits,
  well-trapped stabilization, `C¹` closed-loop regularity, and `π/9` non-vacuity.

## Source correspondence

- Section 5.1 (lines 964–1058) and `\eqref{Ud}` of `arXiv:2109.06724v2`.

## Formalization Notes

- Section 5.1 (`arXiv:2109.06724v2`, lines 990, 1001, 1007–1008): matching `\mathcal{K}'(x₁)` in
  `\eqref{maths}` for `𝒥 ≠ 1` requires `𝔰 = -𝒥 k₁` (`furutaS`), giving `ρ = -(a₃ / (𝒥 k₁)) sin x₁`
  (`furutaRho`), `m = cos(x₁)^{-2 κ₁}` (`furutaM`), and `U = (a₃ / (𝒥 κ₂)) (cos(x₁)^{-κ₂ / k₁} - 1)`
  (`furutaU`); also `c_{act,uu}(q_u) = -𝒥 a₁ sin q_u ≠ 0`. See `Papers/arxiv_2109_06724/README.md`
  (`## Formalization Notes`).
-/

public section
namespace Papers.arxiv_2109_06724
open Filter Topology
open scoped Matrix

section FurutaMechanicalModel

/-- Physical parameters of the Furuta pendulum from Acosta (2010) (`m = 0.0679` kg, `l = 0.14` m,
`r = 0.235` m, `𝒥 = 0.0012` kg m², `𝒥_a = 0.005` kg m², `g = 9.81` m/s²). -/
noncomputable def furutaPhysicalParams : FurutaParams :=
  { J_pend := 0.0012, a₁ := 0.0679 * 0.235 * 0.14 / 0.0012
    a₂ := (0.005 + 0.0679 * 0.235 ^ 2) / 0.0012, a₃ := 0.0679 * 9.81 * 0.14
    J_pos := by norm_num, a₁_pos := by norm_num
    a₂_gt_a₁_sq := by norm_num, a₃_pos := by norm_num }

@[simp] theorem furutaPhysicalParams_J_pend : furutaPhysicalParams.J_pend = 0.0012 := by rfl
@[simp] theorem furutaPhysicalParams_a₁ :
    furutaPhysicalParams.a₁ = 0.0679 * 0.235 * 0.14 / 0.0012 := by rfl
@[simp] theorem furutaPhysicalParams_a₂ :
    furutaPhysicalParams.a₂ = (0.005 + 0.0679 * 0.235 ^ 2) / 0.0012 := by rfl
@[simp] theorem furutaPhysicalParams_a₃ : furutaPhysicalParams.a₃ = 0.0679 * 9.81 * 0.14 := by rfl

namespace FurutaParams
variable (p : FurutaParams)

/-- Instantiation of the Furuta pendulum as an `Underactuated2DOFSystem`. -/
noncomputable def toSystem : Underactuated2DOFSystem :=
  { m_uu := fun _ => p.J_pend, m_au := fun q_u => p.J_pend * p.a₁ * Real.cos q_u
    m_aa := fun q_u => p.J_pend * (p.a₂ + (Real.sin q_u) ^ 2), c_a := fun _ => 0
    c_bar_u := fun q_u => -p.J_pend * Real.sin q_u * Real.cos q_u
    c_act_uu := fun q_u => -p.J_pend * p.a₁ * Real.sin q_u
    c_p := fun q_u => 2 * p.J_pend * Real.sin q_u * Real.cos q_u, c_s := fun _ => 0
    V_u := fun q_u _ => p.a₃ * Real.cos q_u, gradU_V := fun q_u _ => -p.a₃ * Real.sin q_u
    gradA_V := fun _ _ => 0, m_uu_pos := fun _ => p.J_pos
    m_aa_pos := fun _ => mul_pos p.J_pos
      (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (sq_nonneg p.a₁) p.a₂_gt_a₁_sq) (sq_nonneg _))
    det_inertia_pos := fun q_u => by
      have hid : p.J_pend * (p.J_pend * (p.a₂ + (Real.sin q_u) ^ 2)) -
          (p.J_pend * p.a₁ * Real.cos q_u) ^ 2 =
          p.J_pend ^ 2 * ((p.a₂ - p.a₁ ^ 2) + (1 + p.a₁ ^ 2) * (Real.sin q_u) ^ 2) := by
        linear_combination -p.J_pend ^ 2 * p.a₁ ^ 2 * Real.cos_sq' q_u
      rw [hid]; exact mul_pos (sq_pos_of_pos p.J_pos)
        (add_pos_of_pos_of_nonneg (sub_pos.mpr p.a₂_gt_a₁_sq) (by positivity))
    hasDerivAt_V_u := fun q_u _ => by
      simpa [neg_mul] using (Real.hasDerivAt_cos q_u).const_mul p.a₃
    hasDerivAt_V_a := fun q_u q_a => by
      simpa using hasDerivAt_const q_a (p.a₃ * Real.cos q_u) }

section
variable (q_u q_a : ℝ)
@[simp] theorem toSystem_m_uu : p.toSystem.m_uu q_u = p.J_pend := by rfl
@[simp] theorem toSystem_m_au : p.toSystem.m_au q_u = p.J_pend * p.a₁ * Real.cos q_u := by rfl
@[simp] theorem toSystem_m_aa :
    p.toSystem.m_aa q_u = p.J_pend * (p.a₂ + (Real.sin q_u) ^ 2) := by rfl
@[simp] theorem toSystem_c_a : p.toSystem.c_a q_u = 0 := by rfl
@[simp] theorem toSystem_c_bar_u :
    p.toSystem.c_bar_u q_u = -p.J_pend * Real.sin q_u * Real.cos q_u := by rfl
@[simp] theorem toSystem_c_act_uu :
    p.toSystem.c_act_uu q_u = -p.J_pend * p.a₁ * Real.sin q_u := by rfl
@[simp] theorem toSystem_c_p :
    p.toSystem.c_p q_u = 2 * p.J_pend * Real.sin q_u * Real.cos q_u := by rfl
@[simp] theorem toSystem_c_s : p.toSystem.c_s q_u = 0 := by rfl
@[simp] theorem toSystem_V_u : p.toSystem.V_u q_u q_a = p.a₃ * Real.cos q_u := by rfl
@[simp] theorem toSystem_gradU_V : p.toSystem.gradU_V q_u q_a = -p.a₃ * Real.sin q_u := by rfl
@[simp] theorem toSystem_gradA_V : p.toSystem.gradA_V q_u q_a = 0 := by rfl
end

/-- Partial derivatives of the gravitational potential `V_u(q_u, q_a) = a₃ cos(q_u)`. -/
theorem hasDerivAt_V_u (q_u q_a : ℝ) :
    HasDerivAt (fun u => p.toSystem.V_u u q_a) (p.toSystem.gradU_V q_u q_a) q_u ∧
      HasDerivAt (fun a => p.toSystem.V_u q_u a) (p.toSystem.gradA_V q_u q_a) q_a :=
  ⟨by simpa [neg_mul] using (Real.hasDerivAt_cos q_u).const_mul p.a₃,
    by simpa using hasDerivAt_const q_a (p.a₃ * Real.cos q_u)⟩

/-- The `2 × 2` Coriolis and centrifugal matrix `C(q_u, q̇)` of the Furuta pendulum. -/
noncomputable def coriolisMatrix (q_u dq_u dq_a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -p.J_pend * dq_a * Real.sin q_u * Real.cos q_u
    | 1, 0 => p.J_pend * (-p.a₁ * dq_u * Real.sin q_u + dq_a * Real.sin q_u * Real.cos q_u)
    | 1, 1 => p.J_pend * dq_u * Real.sin q_u * Real.cos q_u

section
variable (q_u dq_u dq_a : ℝ)
@[simp] theorem coriolisMatrix_apply_00 : p.coriolisMatrix q_u dq_u dq_a 0 0 = 0 := by rfl
@[simp] theorem coriolisMatrix_apply_01 :
    p.coriolisMatrix q_u dq_u dq_a 0 1 = -p.J_pend * dq_a * Real.sin q_u * Real.cos q_u := by rfl
@[simp] theorem coriolisMatrix_apply_10 : p.coriolisMatrix q_u dq_u dq_a 1 0 =
    p.J_pend * (-p.a₁ * dq_u * Real.sin q_u + dq_a * Real.sin q_u * Real.cos q_u) := by rfl
@[simp] theorem coriolisMatrix_apply_11 :
    p.coriolisMatrix q_u dq_u dq_a 1 1 = p.J_pend * dq_u * Real.sin q_u * Real.cos q_u := by rfl
end

/-- Equivalence of `M(q_u) q̈ + C(q_u, q̇) q̇ + ∇V(q_u) = G τ` and `Satisfies2DOFEulerLagrange`. -/
theorem matrix_euler_lagrange_iff (q_u q_a dq_u dq_a ddq_u ddq_a τ : ℝ) :
    mulVecState (p.toSystem.inertiaMatrix q_u) (statePt2 ddq_u ddq_a) +
        mulVecState (p.coriolisMatrix q_u dq_u dq_a) (statePt2 dq_u dq_a) +
        statePt2 (-p.a₃ * Real.sin q_u) 0 = statePt2 0 τ ↔
      p.toSystem.Satisfies2DOFEulerLagrange q_u q_a dq_u dq_a ddq_u ddq_a τ := by
  have h0_eq : (mulVecState (p.toSystem.inertiaMatrix q_u) (statePt2 ddq_u ddq_a) +
      mulVecState (p.coriolisMatrix q_u dq_u dq_a) (statePt2 dq_u dq_a) +
      statePt2 (-p.a₃ * Real.sin q_u) 0) 0 = p.toSystem.m_uu q_u * ddq_u +
        p.toSystem.m_au q_u * ddq_a + p.toSystem.c_a q_u * dq_u ^ 2 +
        p.toSystem.c_bar_u q_u * dq_a ^ 2 + p.toSystem.gradU_V q_u q_a := by
    simp [mulVecState_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h1_eq : (mulVecState (p.toSystem.inertiaMatrix q_u) (statePt2 ddq_u ddq_a) +
      mulVecState (p.coriolisMatrix q_u dq_u dq_a) (statePt2 dq_u dq_a) +
      statePt2 (-p.a₃ * Real.sin q_u) 0) 1 = p.toSystem.m_au q_u * ddq_u +
        p.toSystem.m_aa q_u * ddq_a + p.toSystem.c_act_uu q_u * dq_u ^ 2 +
        p.toSystem.c_p q_u * dq_a * dq_u + p.toSystem.c_s q_u * dq_a ^ 2 +
        p.toSystem.gradA_V q_u q_a := by
    simp [mulVecState_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [Underactuated2DOFSystem.satisfies2DOFEulerLagrange_iff]
  refine ⟨fun h => ⟨(h0_eq.symm.trans (congrArg (fun v : StateVec 2 => v 0) h)).trans
      (statePt2_apply_0 0 τ),
    (h1_eq.symm.trans (congrArg (fun v : StateVec 2 => v 1) h)).trans (statePt2_apply_1 0 τ)⟩,
    fun ⟨e0, e1⟩ => ?_⟩
  ext i; fin_cases i
  · exact (h0_eq.trans e0).trans (statePt2_apply_0 0 τ).symm
  · exact (h1_eq.trans e1).trans (statePt2_apply_1 0 τ).symm

/-- At `q_u = 0`, `m_{au}(0) = 𝒥 a₁ ≠ 0`, so omitting `m_{au}(0) q̈_a` fails pre-feedback row 1. -/
theorem omitted_mau_counterexample_at_zero {q_a dq_u dq_a ddq_u ddq_a u : ℝ} (hu : u ≠ 0)
    (hrow1 : p.toSystem.m_uu 0 * ddq_u + p.toSystem.c_a 0 * dq_u ^ 2 +
      p.toSystem.c_bar_u 0 * dq_a ^ 2 + p.toSystem.gradU_V 0 q_a = 0) :
    ¬ p.toSystem.SatisfiesPreFeedbackDynamics 0 q_a dq_u dq_a ddq_u ddq_a u :=
  p.toSystem.omitted_mau_term_counterexample (by simp [p.J_pos.ne', p.a₁_pos.ne']) hu hrow1

private lemma coeffs_pi_div_four_ne_zero :
    p.toSystem.c_act_uu (Real.pi / 4) ≠ 0 ∧
      p.toSystem.m_au (Real.pi / 4) ≠ 0 ∧ p.toSystem.c_bar_u (Real.pi / 4) ≠ 0 := by
  have hsc : (Real.sqrt 2 / 2 : ℝ) ≠ 0 := by positivity
  exact ⟨by rw [toSystem_c_act_uu, Real.sin_pi_div_four]; exact
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr p.J_pos.ne') p.a₁_pos.ne') hsc,
    by rw [toSystem_m_au, Real.cos_pi_div_four]; exact
      mul_ne_zero (mul_ne_zero p.J_pos.ne' p.a₁_pos.ne') hsc,
    by rw [toSystem_c_bar_u, Real.sin_pi_div_four, Real.cos_pi_div_four]; exact
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr p.J_pos.ne') hsc) hsc⟩

/-- At `q_u = π/4`, omitting `c_{act,uu}(π/4) q̇_u^2` from `collocatedPreFeedback` fails row 2. -/
theorem omitted_c_act_uu_mismatch_at_pi_div_four {q_a dq_u dq_a ddq_u ddq_a u : ℝ} (hdqu : dq_u ≠ 0)
    (hpre : p.toSystem.SatisfiesPreFeedbackDynamics (Real.pi / 4) q_a dq_u dq_a ddq_u ddq_a u) :
    ¬ p.toSystem.Satisfies2DOFEulerLagrange (Real.pi / 4) q_a dq_u dq_a ddq_u ddq_a
        (p.toSystem.collocatedPreFeedback (Real.pi / 4) q_a dq_u dq_a u -
          p.toSystem.c_act_uu (Real.pi / 4) * dq_u ^ 2) :=
  p.toSystem.omitted_c_act_uu_mismatch p.coeffs_pi_div_four_ne_zero.1 hdqu hpre

/-- Absence of a `C²` Lagrangian and of a passive mechanical energy on the Furuta pendulum at
`q_u = π/4` whenever `M_{uu}(π/4) > 0`. -/
theorem non_lagrangian_and_non_passive_at_pi_div_four {ε : ℝ} (hε : 0 < ε) (q_a : ℝ)
    {M_uu M_au M_aa M_uu' M_au' M_aa' : ℝ → ℝ} {gV_u gV_a : ℝ → ℝ → ℝ}
    (hM_uu_pos : 0 < M_uu (Real.pi / 4)) :
    (¬ ∃ L : StateVec 4 → ℝ, ContDiff ℝ 2 L ∧ ∀ (x : StateVec 4) (ddq_u ddq_a : ℝ),
        x 0 ∈ Set.Ioo (Real.pi / 4 - ε) (Real.pi / 4 + ε) →
          lagrangianELResidual_u L x ddq_u ddq_a = p.toSystem.m_uu (x 0) * ddq_u +
            p.toSystem.c_bar_u (x 0) * (x 3) ^ 2 + p.toSystem.c_a (x 0) * (x 2) ^ 2 +
            p.toSystem.gradU_V (x 0) (x 1) ∧ lagrangianELResidual_a L x ddq_u ddq_a = ddq_a) ∧
    (¬ ∀ (dq_u dq_a u : ℝ), mechanicalEnergyRate M_uu M_au M_aa M_uu' M_au' M_aa' gV_u gV_a
        p.toSystem (statePt4 (Real.pi / 4) q_a dq_u dq_a) u ≤ dq_a * u) :=
  ⟨non_lagrangian_obstruction p.toSystem hε p.coeffs_pi_div_four_ne_zero.2.2,
    non_passive_mechanical_energy_obstruction p.toSystem
      p.coeffs_pi_div_four_ne_zero.2.1 p.coeffs_pi_div_four_ne_zero.2.2 hM_uu_pos⟩

end FurutaParams
end FurutaMechanicalModel

section FurutaDesignAndDiscrepancies

/-- Upper half-plane open domain `(-π/2, π/2)` for the Furuta pendulum angle `x₁`. -/
noncomputable def furutaDom : Set ℝ := Set.Ioo (-Real.pi / 2) (Real.pi / 2)
theorem furutaDom_def : furutaDom = Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by rfl
@[simp] theorem mem_furutaDom_iff (x₁ : ℝ) :
    x₁ ∈ furutaDom ↔ -Real.pi / 2 < x₁ ∧ x₁ < Real.pi / 2 := Iff.rfl

private lemma cos_pos_of_mem_furutaDom {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) : 0 < Real.cos x₁ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx₁.1], hx₁.2⟩

private lemma one_add_sin_pos_of_mem_furutaDom {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) :
    0 < 1 + Real.sin x₁ := by
  have hsq : (Real.sin x₁) ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq x₁, sq_pos_of_pos (cos_pos_of_mem_furutaDom hx₁)]
  linarith [(abs_lt.mp ((sq_lt_one_iff_abs_lt_one (Real.sin x₁)).mp hsq)).1]

private lemma uIcc_zero_sub_furutaDom {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) :
    Set.uIcc (0 : ℝ) x₁ ⊆ furutaDom := fun _ hy =>
  ⟨lt_of_lt_of_le (lt_min (by linarith [Real.pi_pos]) hx₁.1) hy.1,
    lt_of_le_of_lt hy.2 (max_lt (by linarith [Real.pi_pos]) hx₁.2)⟩

namespace FurutaParams
variable (p : FurutaParams)

/-- Scaled nonzero design function `𝔰(x₁) = -𝒥 k₁`. -/
noncomputable def furutaS (k₁ _ : ℝ) : ℝ := -p.J_pend * k₁
/-- Immersion shaping function `𝒦(x₁) = -(1 + k₁) ln(sec x₁ + tan x₁) / a₁` on `(-π/2, π/2)`. -/
noncomputable def furutaK (k₁ x₁ : ℝ) : ℝ :=
  -(1 + k₁) * Real.log ((Real.cos x₁)⁻¹ + Real.tan x₁) / p.a₁
/-- First derivative `𝒦'(x₁) = -(1 + k₁) / (a₁ cos x₁)` on `(-π/2, π/2)`. -/
noncomputable def furutaDK (k₁ x₁ : ℝ) : ℝ := -(1 + k₁) / (p.a₁ * Real.cos x₁)
/-- Second derivative `𝒦''(x₁) = -(1 + k₁) sin x₁ / (a₁ cos² x₁)` on `(-π/2, π/2)`. -/
noncomputable def furutaD2K (k₁ x₁ : ℝ) : ℝ :=
  -(1 + k₁) * Real.sin x₁ / (p.a₁ * (Real.cos x₁) ^ 2)
/-- Dimensionless constant `κ₁ = (1 + k₁)(1 + k₁ + a₁²) / (a₁² k₁)`. -/
noncomputable def kappa1 (k₁ : ℝ) : ℝ := (1 + k₁) * (1 + k₁ + p.a₁ ^ 2) / (p.a₁ ^ 2 * k₁)
/-- Dimensionless constant `κ₂ = (2 + 4 k₁ + 2 a₁² + 2 k₁² + k₁ a₁²) / a₁²`. -/
noncomputable def kappa2 (k₁ : ℝ) : ℝ :=
  (2 + 4 * k₁ + 2 * p.a₁ ^ 2 + 2 * k₁ ^ 2 + k₁ * p.a₁ ^ 2) / p.a₁ ^ 2
/-- Target velocity-squared coefficient `β(x₁) = -κ₁ tan x₁`. -/
noncomputable def furutaBeta (k₁ x₁ : ℝ) : ℝ := -p.kappa1 k₁ * Real.tan x₁
/-- Target gravity-like coefficient `ρ(x₁) = -(a₃ / (𝒥 k₁)) sin x₁`. -/
noncomputable def furutaRho (k₁ x₁ : ℝ) : ℝ := -(p.a₃ / (p.J_pend * k₁)) * Real.sin x₁
/-- Closed-form target inertia `m(x₁) = cos(x₁)^{-2 κ₁}` on `(-π/2, π/2)`. -/
noncomputable def furutaM (k₁ x₁ : ℝ) : ℝ := (Real.cos x₁) ^ (-2 * p.kappa1 k₁)
/-- Closed-form target potential `U(x₁) = (a₃ / (𝒥 κ₂)) (cos(x₁)^{-κ₂ / k₁} - 1)`. -/
noncomputable def furutaU (k₁ x₁ : ℝ) : ℝ :=
  (p.a₃ / (p.J_pend * p.kappa2 k₁)) * ((Real.cos x₁) ^ (-(p.kappa2 k₁ / k₁)) - 1)

section
variable (k₁ x₁ : ℝ)
@[simp] theorem furutaS_apply : p.furutaS k₁ x₁ = -p.J_pend * k₁ := by rfl
theorem furutaK_def :
    p.furutaK k₁ x₁ = -(1 + k₁) * Real.log ((Real.cos x₁)⁻¹ + Real.tan x₁) / p.a₁ := by rfl
theorem furutaDK_def : p.furutaDK k₁ x₁ = -(1 + k₁) / (p.a₁ * Real.cos x₁) := by rfl
theorem furutaD2K_def :
    p.furutaD2K k₁ x₁ = -(1 + k₁) * Real.sin x₁ / (p.a₁ * (Real.cos x₁) ^ 2) := by rfl
theorem kappa1_def : p.kappa1 k₁ = (1 + k₁) * (1 + k₁ + p.a₁ ^ 2) / (p.a₁ ^ 2 * k₁) := by rfl
theorem kappa2_def :
    p.kappa2 k₁ = (2 + 4 * k₁ + 2 * p.a₁ ^ 2 + 2 * k₁ ^ 2 + k₁ * p.a₁ ^ 2) / p.a₁ ^ 2 := by rfl
theorem furutaBeta_def : p.furutaBeta k₁ x₁ = -p.kappa1 k₁ * Real.tan x₁ := by rfl
theorem furutaRho_def : p.furutaRho k₁ x₁ = -(p.a₃ / (p.J_pend * k₁)) * Real.sin x₁ := by rfl
theorem furutaM_def : p.furutaM k₁ x₁ = (Real.cos x₁) ^ (-2 * p.kappa1 k₁) := by rfl
theorem furutaU_def : p.furutaU k₁ x₁ =
    (p.a₃ / (p.J_pend * p.kappa2 k₁)) * ((Real.cos x₁) ^ (-(p.kappa2 k₁ / k₁)) - 1) := by rfl
end

/-- Positivity `0 < κ₁` for `0 < k₁`. -/
theorem kappa1_pos {k₁ : ℝ} (hk₁ : 0 < k₁) : 0 < p.kappa1 k₁ := by
  rw [kappa1_def]; have := p.a₁_pos; positivity

/-- Positivity `0 < κ₂` for `0 < k₁`. -/
theorem kappa2_pos {k₁ : ℝ} (hk₁ : 0 < k₁) : 0 < p.kappa2 k₁ := by
  rw [kappa2_def]; have := p.a₁_pos; positivity

/-- Exact algebraic relation `2 κ₁ - 1 = κ₂ / k₁` for `k₁ ≠ 0`. -/
theorem two_mul_kappa1_sub_one {k₁ : ℝ} (hk₁ : k₁ ≠ 0) :
    2 * p.kappa1 k₁ - 1 = p.kappa2 k₁ / k₁ := by
  have ha₁ := p.a₁_pos.ne'; rw [kappa1_def, kappa2_def]
  apply (mul_right_inj' (mul_ne_zero (pow_ne_zero 2 ha₁) hk₁)).mp; field_simp [ha₁, hk₁]; ring

/-- Matching identity `𝒦'(x₁) = (𝔰(x₁) - m_{uu}(x₁)) / m_{au}(x₁)` on `furutaDom`. -/
theorem furutaDK_eq_matching (k₁ : ℝ) {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) :
    p.furutaDK k₁ x₁ = (p.furutaS k₁ x₁ - p.toSystem.m_uu x₁) / p.toSystem.m_au x₁ := by
  rw [furutaDK_def, furutaS_apply, toSystem_m_uu, toSystem_m_au]
  field_simp [(cos_pos_of_mem_furutaDom hx₁).ne', p.J_pos.ne', p.a₁_pos.ne']; ring

/-- Differentiability of `𝒦` with derivative `𝒦'` on `(-π/2, π/2)`. -/
theorem hasDerivAt_furutaK (k₁ : ℝ) {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) :
    HasDerivAt (p.furutaK k₁) (p.furutaDK k₁ x₁) x₁ := by
  have hcos := cos_pos_of_mem_furutaDom hx₁; have h1sin := one_add_sin_pos_of_mem_furutaDom hx₁
  refine (?_ : HasDerivAt (fun u => -(1 + k₁) *
      (Real.log (1 + Real.sin u) - Real.log (Real.cos u)) / p.a₁) (p.furutaDK k₁ x₁) x₁)
    |>.congr_of_eventuallyEq ?_
  · convert (((((Real.hasDerivAt_sin x₁).const_add 1).log h1sin.ne').sub
      ((Real.hasDerivAt_cos x₁).log hcos.ne')).const_mul (-(1 + k₁))).div_const p.a₁ using 1
    rw [furutaDK_def]; field_simp [hcos.ne', h1sin.ne', p.a₁_pos.ne']; rw [Real.cos_sq' x₁]; ring
  · filter_upwards [isOpen_Ioo.mem_nhds hx₁] with u hu
    have hc := cos_pos_of_mem_furutaDom hu
    rw [furutaK_def, show (Real.cos u)⁻¹ + Real.tan u = (1 + Real.sin u) / Real.cos u by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hc.ne'],
      Real.log_div (one_add_sin_pos_of_mem_furutaDom hu).ne' hc.ne']

/-- Differentiability of `𝒦'` with derivative `𝒦''` on `(-π/2, π/2)`. -/
theorem hasDerivAt_furutaDK (k₁ : ℝ) {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) :
    HasDerivAt (p.furutaDK k₁) (p.furutaD2K k₁ x₁) x₁ := by
  have hcos := (cos_pos_of_mem_furutaDom hx₁).ne'
  convert (hasDerivAt_const x₁ (-(1 + k₁))).div
    ((Real.hasDerivAt_cos x₁).const_mul p.a₁) (mul_ne_zero p.a₁_pos.ne' hcos) using 1
  · ext u; exact p.furutaDK_def k₁ u
  · rw [furutaD2K_def]; field_simp [hcos, p.a₁_pos.ne']; ring

/-- Algebraic reduction of the target quadratic-velocity coefficient to `-κ₁ tan x₁`. -/
theorem furutaBeta_eq {k₁ : ℝ} (hk₁ : k₁ ≠ 0) {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) :
    -((p.toSystem.c_bar_u x₁ * (p.furutaDK k₁ x₁) ^ 2 + p.toSystem.c_a x₁ +
        p.toSystem.m_au x₁ * p.furutaD2K k₁ x₁) / p.furutaS k₁ x₁) = p.furutaBeta k₁ x₁ := by
  have hcos := (cos_pos_of_mem_furutaDom hx₁).ne'; have ha₁ := p.a₁_pos.ne'
  rw [toSystem_c_bar_u, toSystem_c_a, toSystem_m_au, furutaDK_def, furutaD2K_def, furutaS_apply,
    furutaBeta_def, kappa1_def, Real.tan_eq_sin_div_cos]
  apply (mul_right_inj' (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha₁) hk₁) (pow_ne_zero 2 hcos))).mp
  field_simp [hcos, p.J_pos.ne', ha₁, hk₁]; ring

/-- Algebraic reduction of the target gravity-like term to `-(a₃ / (𝒥 k₁)) sin x₁`. -/
theorem furutaRho_eq {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (x₁ : ℝ) :
    -(p.toSystem.gradU_V x₁ (p.furutaK k₁ x₁) / p.furutaS k₁ x₁) = p.furutaRho k₁ x₁ := by
  rw [toSystem_gradU_V, furutaS_apply, furutaRho_def]; field_simp [p.J_pos.ne', hk₁]

/-- Positivity of target inertia `0 < m(x₁)` on `(-π/2, π/2)`. -/
theorem furutaM_pos (k₁ : ℝ) {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) : 0 < p.furutaM k₁ x₁ :=
  Real.rpow_pos_of_pos (cos_pos_of_mem_furutaDom hx₁) _

/-- Differential identity `m'(x₁) = -2 β(x₁) m(x₁)` on `(-π/2, π/2)`. -/
theorem hasDerivAt_furutaM (k₁ : ℝ) {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) :
    HasDerivAt (p.furutaM k₁) (-2 * p.furutaBeta k₁ x₁ * p.furutaM k₁ x₁) x₁ := by
  have hcos := cos_pos_of_mem_furutaDom hx₁
  convert (Real.hasDerivAt_cos x₁).rpow_const (p := -2 * p.kappa1 k₁) (Or.inl hcos.ne') using 1
  · ext u; exact p.furutaM_def k₁ u
  · rw [furutaBeta_def, furutaM_def, Real.tan_eq_sin_div_cos, sub_eq_add_neg, Real.rpow_add hcos,
      Real.rpow_neg_one]; field_simp [hcos.ne']

/-- Differential identity `U'(x₁) = -ρ(x₁) m(x₁)` on `(-π/2, π/2)` for `0 < k₁`. -/
theorem hasDerivAt_furutaU {k₁ : ℝ} (hk₁ : 0 < k₁) {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) :
    HasDerivAt (p.furutaU k₁) (-p.furutaRho k₁ x₁ * p.furutaM k₁ x₁) x₁ := by
  have hcos := cos_pos_of_mem_furutaDom hx₁; have hκ₂ := (p.kappa2_pos hk₁).ne'
  convert (((Real.hasDerivAt_cos x₁).rpow_const
    (p := -(p.kappa2 k₁ / k₁)) (Or.inl hcos.ne')).sub_const 1).const_mul
      (p.a₃ / (p.J_pend * p.kappa2 k₁)) using 1
  · ext u; exact p.furutaU_def k₁ u
  · rw [show -(p.kappa2 k₁ / k₁) - 1 = -2 * p.kappa1 k₁ by
      linarith [p.two_mul_kappa1_sub_one hk₁.ne'], furutaRho_def, furutaM_def]
    field_simp [p.J_pos.ne', hκ₂, hk₁.ne']

/-- Exact agreement between `furutaM` and `exp(-2 ∫₀^{x₁} β(s) ds)` on `(-π/2, π/2)`. -/
theorem furutaM_eq_integral (k₁ : ℝ) {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) :
    p.furutaM k₁ x₁ = Real.exp (-2 * ∫ s in (0 : ℝ)..x₁, p.furutaBeta k₁ s) := by
  have hsub := uIcc_zero_sub_furutaDom hx₁
  have htan : ContinuousOn Real.tan (Set.uIcc 0 x₁) :=
    (funext Real.tan_eq_sin_div_cos) ▸ Real.continuous_sin.continuousOn.div
      Real.continuous_cos.continuousOn fun _ hy => (cos_pos_of_mem_furutaDom (hsub hy)).ne'
  have hprim : ∀ y ∈ Set.uIcc (0 : ℝ) x₁,
      HasDerivAt (fun u => -Real.log (Real.cos u)) (Real.tan y) y := fun y hy => by
    convert ((Real.hasDerivAt_cos y).log (cos_pos_of_mem_furutaDom (hsub hy)).ne').neg using 1
    rw [Real.tan_eq_sin_div_cos]; ring
  have hint : ∫ s in (0 : ℝ)..x₁, Real.tan s = -Real.log (Real.cos x₁) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hprim htan.intervalIntegrable
  rw [show p.furutaBeta k₁ = fun s => (-p.kappa1 k₁) * Real.tan s by
      ext s; exact p.furutaBeta_def k₁ s, intervalIntegral.integral_const_mul, hint,
    furutaM_def, Real.rpow_def_of_pos (cos_pos_of_mem_furutaDom hx₁)]; congr 1; ring

@[simp] theorem furutaU_zero (k₁ : ℝ) : p.furutaU k₁ 0 = 0 := by simp [furutaU_def]

/-- Even symmetry `U(-x₁) = U(x₁)` of the Furuta target potential. -/
theorem furutaU_even (k₁ x₁ : ℝ) : p.furutaU k₁ (-x₁) = p.furutaU k₁ x₁ := by
  simp [furutaU_def, Real.cos_neg]

/-- Exact agreement between `furutaU` and `-∫₀^{x₁} ρ(s) m(s) ds` on `(-π/2, π/2)` for `0 < k₁`. -/
theorem furutaU_eq_integral {k₁ : ℝ} (hk₁ : 0 < k₁) {x₁ : ℝ} (hx₁ : x₁ ∈ furutaDom) :
    p.furutaU k₁ x₁ = -∫ s in (0 : ℝ)..x₁, p.furutaRho k₁ s * p.furutaM k₁ s := by
  have hsub := uIcc_zero_sub_furutaDom hx₁
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x₁,
      HasDerivAt (fun u => -p.furutaU k₁ u) (p.furutaRho k₁ y * p.furutaM k₁ y) y := fun y hy => by
    convert (p.hasDerivAt_furutaU hk₁ (hsub hy)).neg using 1; ring
  have hcont : ContinuousOn (fun y => p.furutaRho k₁ y * p.furutaM k₁ y) (Set.uIcc 0 x₁) :=
    fun y hy => ((((Real.continuous_sin.const_mul _).continuousAt.congr_of_eventuallyEq
      (Eventually.of_forall fun u => (p.furutaRho_def k₁ u).symm))).mul
        (p.hasDerivAt_furutaM k₁ (hsub hy)).continuousAt).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [furutaU_zero, neg_zero, sub_zero] at hint; linarith

/-- Strict monotonicity of `furutaU` in `|x₁|` on `(-π/2, π/2)`. -/
theorem furutaU_lt_of_abs_lt {k₁ x₁ y₁ : ℝ} (hk₁ : 0 < k₁) (hy₁ : y₁ ∈ furutaDom)
    (habs : |x₁| < |y₁|) : p.furutaU k₁ x₁ < p.furutaU k₁ y₁ := by
  have hy_abs : |y₁| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hy₁.1], hy₁.2⟩
  have hcos_gt := Real.strictAntiOn_cos ⟨abs_nonneg x₁, by linarith [Real.pi_pos]⟩
    ⟨abs_nonneg y₁, by linarith [Real.pi_pos]⟩ habs
  rw [Real.cos_abs, Real.cos_abs] at hcos_gt
  have hcos_y := cos_pos_of_mem_furutaDom hy₁; have hκ₂ := p.kappa2_pos hk₁
  have hrpow_lt : (Real.cos x₁) ^ (-(p.kappa2 k₁ / k₁)) <
      (Real.cos y₁) ^ (-(p.kappa2 k₁ / k₁)) := by
    rw [Real.rpow_neg (hcos_y.trans hcos_gt).le, Real.rpow_neg hcos_y.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hcos_y _)
      (Real.rpow_lt_rpow hcos_y.le hcos_gt (div_pos hκ₂ hk₁))
  rw [furutaU_def, furutaU_def]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hrpow_lt 1)
    (div_pos p.a₃_pos (mul_pos p.J_pos hκ₂))

/-- Strict positivity `0 < U(x₁)` on `(-π/2, π/2) \ {0}` for `0 < k₁`. -/
theorem furutaU_pos_of_ne_zero {k₁ x₁ : ℝ} (hk₁ : 0 < k₁) (hx₁ : x₁ ∈ furutaDom)
    (hne : x₁ ≠ 0) : 0 < p.furutaU k₁ x₁ := by
  simpa using p.furutaU_lt_of_abs_lt hk₁ hx₁ (x₁ := 0) (by simpa using abs_pos.mpr hne)

/-- Nonnegativity `0 ≤ U(x₁)` across `(-π/2, π/2)` for `0 < k₁`. -/
theorem furutaU_nonneg {k₁ x₁ : ℝ} (hk₁ : 0 < k₁) (hx₁ : x₁ ∈ furutaDom) :
    0 ≤ p.furutaU k₁ x₁ := by
  by_cases h0 : x₁ = 0; · simp [h0]
  · exact (p.furutaU_pos_of_ne_zero hk₁ hx₁ h0).le

/-- Strict well inequality `U(x₁) < U(π/3)` whenever `x₁ ∈ (-π/3, π/3)` and `0 < k₁`. -/
theorem furutaU_lt_pi_div_three {k₁ x₁ : ℝ} (hk₁ : 0 < k₁)
    (hx₁ : x₁ ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) :
    p.furutaU k₁ x₁ < p.furutaU k₁ (Real.pi / 3) :=
  p.furutaU_lt_of_abs_lt hk₁ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by rw [abs_of_pos (div_pos Real.pi_pos (by norm_num))]; exact
      abs_lt.mpr ⟨by linarith [hx₁.1], hx₁.2⟩)

end FurutaParams

/-- Unscaled `𝔰 = -k₁` fails `(𝔰 - m_{uu}) / m_{au} = 𝒦'` on `furutaPhysicalParams` (`k₁ = 5`). -/
theorem furutaPhysical_printed_s_mismatch :
    ((-5 : ℝ) - furutaPhysicalParams.toSystem.m_uu 0) / furutaPhysicalParams.toSystem.m_au 0 ≠
      furutaPhysicalParams.furutaDK 5 0 := by
  rw [FurutaParams.toSystem_m_uu, FurutaParams.toSystem_m_au, FurutaParams.furutaDK_def,
    Real.cos_zero]; norm_num

/-- Unscaled `-(a₃ / 𝒥) sin(x₁)` differs from `-∇_u V / 𝔰` on `furutaPhysicalParams` (`k₁ = 5`). -/
theorem furutaPhysical_printed_rho_mismatch :
    -(furutaPhysicalParams.a₃ / furutaPhysicalParams.J_pend) * Real.sin (Real.pi / 6) ≠
      -(furutaPhysicalParams.toSystem.gradU_V (Real.pi / 6)
          (furutaPhysicalParams.furutaK 5 (Real.pi / 6)) /
        furutaPhysicalParams.furutaS 5 (Real.pi / 6)) := by
  rw [furutaPhysicalParams.furutaRho_eq (by norm_num) (Real.pi / 6), FurutaParams.furutaRho_def,
    Real.sin_pi_div_six]; norm_num

/-- `cos(x₁)^{-κ₁}` differs from `exp(-2 ∫₀^{x₁} β)` on `furutaPhysicalParams` (`k₁ = 5`). -/
theorem furutaPhysical_printed_m_mismatch :
    (Real.cos (Real.pi / 3)) ^ (-furutaPhysicalParams.kappa1 5) ≠
      Real.exp (-2 * ∫ s in (0 : ℝ)..(Real.pi / 3), furutaPhysicalParams.furutaBeta 5 s) := by
  rw [← furutaPhysicalParams.furutaM_eq_integral 5 ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩, FurutaParams.furutaM_def, Real.cos_pi_div_three]
  have := furutaPhysicalParams.kappa1_pos (k₁ := 5) (by norm_num)
  exact (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)).ne

/-- Exponent `-κ₂` differs from `-∫₀^{x₁} ρ m` on `furutaPhysicalParams` (`k₁ = 5`, `x₁ = π/3`). -/
theorem furutaPhysical_printed_U_mismatch :
    (furutaPhysicalParams.a₃ / (furutaPhysicalParams.J_pend * furutaPhysicalParams.kappa2 5)) *
        ((Real.cos (Real.pi / 3)) ^ (-furutaPhysicalParams.kappa2 5) - 1) ≠
      -∫ s in (0 : ℝ)..(Real.pi / 3),
        furutaPhysicalParams.furutaRho 5 s * furutaPhysicalParams.furutaM 5 s := by
  rw [← furutaPhysicalParams.furutaU_eq_integral (by norm_num) ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩, FurutaParams.furutaU_def, Real.cos_pi_div_three]
  have hκ₂ := furutaPhysicalParams.kappa2_pos (k₁ := 5) (by norm_num)
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right
    (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)) 1)
    (div_pos furutaPhysicalParams.a₃_pos (mul_pos furutaPhysicalParams.J_pos hκ₂))).ne'

end FurutaDesignAndDiscrepancies

section FurutaOrbitalStabilization
namespace FurutaParams
variable (p : FurutaParams)

/-- Full `IIOrbitalDesign` instantiation for the Furuta pendulum on `(-π/2, π/2)` with symmetric
potential well `[-a, a] ⊂ (-π/2, π/2)` around the upright equilibrium `ξ₁* = 0` for `0 < k₁`. -/
noncomputable def toIIOrbitalDesignOn {k₁ a : ℝ} (hk₁ : 0 < k₁) (ha_pos : 0 < a)
    (ha_lt : a < Real.pi / 2) : IIOrbitalDesign p.toSystem :=
  { dom := furutaDom, dom_open := isOpen_Ioo, s_fn := p.furutaS k₁, K_fn := p.furutaK k₁
    dK_fn := p.furutaDK k₁, d2K_fn := p.furutaD2K k₁, m_fn := p.furutaM k₁, U_fn := p.furutaU k₁
    gradA_gradU_V := fun _ _ => 0, cont_gradA_gradU_V := continuousOn_const
    m_au_ne_zero := fun _ hx₁ =>
      mul_ne_zero (mul_ne_zero p.J_pos.ne' p.a₁_pos.ne') (cos_pos_of_mem_furutaDom hx₁).ne'
    s_ne_zero := fun _ _ => mul_ne_zero (neg_ne_zero.mpr p.J_pos.ne') hk₁.ne'
    cont_m_uu := continuousOn_const, cont_c_a := continuousOn_const, cont_s := continuousOn_const
    cont_m_au := (Real.continuous_cos.const_mul (p.J_pend * p.a₁)).continuousOn
    cont_c_bar_u :=
      ((Real.continuous_sin.const_mul (-p.J_pend)).mul Real.continuous_cos).continuousOn
    cont_d2K := ((Real.continuous_sin.const_mul (-(1 + k₁))).continuousOn).div
      (((Real.continuous_cos.pow 2).const_mul p.a₁).continuousOn) fun _ hx₁ =>
        mul_ne_zero p.a₁_pos.ne' (pow_ne_zero 2 (cos_pos_of_mem_furutaDom hx₁).ne')
    contDiff_rho :=
      (((contDiff_const.mul (Real.contDiff_sin (n := 1))).div_const (-p.J_pend * k₁)).neg)
        |>.contDiffOn
    contDiff_beta := by
      have hsin : ContDiffOn ℝ 1 Real.sin furutaDom := (Real.contDiff_sin (n := 1)).contDiffOn
      have hcos : ContDiffOn ℝ 1 Real.cos furutaDom := (Real.contDiff_cos (n := 1)).contDiffOn
      have hdK : ContDiffOn ℝ 1 (p.furutaDK k₁) furutaDom :=
        contDiffOn_const.div (contDiffOn_const.mul hcos) fun _ hx₁ =>
          mul_ne_zero p.a₁_pos.ne' (cos_pos_of_mem_furutaDom hx₁).ne'
      have hd2K : ContDiffOn ℝ 1 (p.furutaD2K k₁) furutaDom :=
        (contDiffOn_const.mul hsin).div (contDiffOn_const.mul (hcos.pow 2)) fun _ hx₁ =>
          mul_ne_zero p.a₁_pos.ne' (pow_ne_zero 2 (cos_pos_of_mem_furutaDom hx₁).ne')
      exact (((((contDiffOn_const.mul hsin).mul hcos).mul (hdK.pow 2)).add contDiffOn_const).add
        ((contDiffOn_const.mul hcos).mul hd2K)).div_const (-p.J_pend * k₁) |>.neg
    hasDerivAt_K := fun _ hx₁ => p.hasDerivAt_furutaK k₁ hx₁
    hasDerivAt_dK := fun _ hx₁ => p.hasDerivAt_furutaDK k₁ hx₁
    dK_eq := fun _ hx₁ => p.furutaDK_eq_matching k₁ hx₁
    m_pos := fun _ hx₁ => p.furutaM_pos k₁ hx₁
    hasDerivAt_m := fun _ hx₁ => by
      rw [p.furutaBeta_eq hk₁.ne' hx₁]; exact p.hasDerivAt_furutaM k₁ hx₁
    hasDerivAt_U := fun x₁ hx₁ => by
      have h := p.hasDerivAt_furutaU hk₁ hx₁; rwa [← p.furutaRho_eq hk₁.ne' x₁, neg_neg] at h
    hasDerivAt_gradU_V := fun x₁ _ x₂ => hasDerivAt_const x₂ (-p.a₃ * Real.sin x₁)
    ξ₁_star := 0, a_min := -a, b_min := a
    Icc_sub_dom := fun _ hx₁ => ⟨by linarith [hx₁.1, ha_lt], by linarith [hx₁.2, ha_lt]⟩
    a_min_lt := by linarith [ha_pos]
    lt_b_min := ha_pos
    U_min_le := fun _ hx₁ => by rw [furutaU_zero]; exact p.furutaU_nonneg hk₁ hx₁
    U_deriv_neg_left := fun x₁ hx₁ => by
      rw [show p.toSystem.gradU_V x₁ (p.furutaK k₁ x₁) / p.furutaS k₁ x₁ =
          (p.a₃ / (p.J_pend * k₁)) * Real.sin x₁ by
        linarith [p.furutaRho_eq hk₁.ne' x₁, p.furutaRho_def k₁ x₁]]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos p.a₃_pos (mul_pos p.J_pos hk₁))
        (Real.sin_neg_of_neg_of_neg_pi_lt hx₁.2 (by linarith [hx₁.1, ha_lt, Real.pi_pos])))
        (p.furutaM_pos k₁ ⟨by linarith [hx₁.1, ha_lt], by linarith [hx₁.2, Real.pi_pos]⟩)
    U_deriv_pos_right := fun x₁ hx₁ => by
      rw [show p.toSystem.gradU_V x₁ (p.furutaK k₁ x₁) / p.furutaS k₁ x₁ =
          (p.a₃ / (p.J_pend * k₁)) * Real.sin x₁ by
        linarith [p.furutaRho_eq hk₁.ne' x₁, p.furutaRho_def k₁ x₁]]
      exact mul_pos (mul_pos (div_pos p.a₃_pos (mul_pos p.J_pos hk₁))
        (Real.sin_pos_of_pos_of_lt_pi hx₁.1 (by linarith [hx₁.2, ha_lt, Real.pi_pos])))
        (p.furutaM_pos k₁ ⟨by linarith [hx₁.1, Real.pi_pos], by linarith [hx₁.2, ha_lt]⟩) }

section
variable {k₁ a : ℝ} (hk₁ : 0 < k₁) (ha_pos : 0 < a) (ha_lt : a < Real.pi / 2)
@[simp] theorem toIIOrbitalDesignOn_dom :
    (p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt).dom = furutaDom := by rfl
@[simp] theorem toIIOrbitalDesignOn_s_fn :
    (p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt).s_fn = p.furutaS k₁ := by rfl
@[simp] theorem toIIOrbitalDesignOn_K_fn :
    (p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt).K_fn = p.furutaK k₁ := by rfl
@[simp] theorem toIIOrbitalDesignOn_dK_fn :
    (p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt).dK_fn = p.furutaDK k₁ := by rfl
@[simp] theorem toIIOrbitalDesignOn_d2K_fn :
    (p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt).d2K_fn = p.furutaD2K k₁ := by rfl
@[simp] theorem toIIOrbitalDesignOn_m_fn :
    (p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt).m_fn = p.furutaM k₁ := by rfl
@[simp] theorem toIIOrbitalDesignOn_U_fn :
    (p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt).U_fn = p.furutaU k₁ := by rfl
@[simp] theorem toIIOrbitalDesignOn_xi1_star :
    (p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt).ξ₁_star = 0 := by rfl
@[simp] theorem toIIOrbitalDesignOn_a_min :
    (p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt).a_min = -a := by rfl
@[simp] theorem toIIOrbitalDesignOn_b_min :
    (p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt).b_min = a := by rfl
end

/-- Full `IIOrbitalDesign` instantiation for the Furuta pendulum on `(-π/2, π/2)` with well
`[-π/3, π/3]` around the upright equilibrium `ξ₁* = 0` for any `0 < k₁`. -/
noncomputable def toIIOrbitalDesign {k₁ : ℝ} (hk₁ : 0 < k₁) : IIOrbitalDesign p.toSystem :=
  p.toIIOrbitalDesignOn (a := Real.pi / 3) hk₁ (by positivity) (by linarith [Real.pi_pos])

section
variable {k₁ : ℝ} (hk₁ : 0 < k₁)
@[simp] theorem toIIOrbitalDesign_dom : (p.toIIOrbitalDesign hk₁).dom = furutaDom := by rfl
@[simp] theorem toIIOrbitalDesign_s_fn : (p.toIIOrbitalDesign hk₁).s_fn = p.furutaS k₁ := by rfl
@[simp] theorem toIIOrbitalDesign_K_fn : (p.toIIOrbitalDesign hk₁).K_fn = p.furutaK k₁ := by rfl
@[simp] theorem toIIOrbitalDesign_dK_fn : (p.toIIOrbitalDesign hk₁).dK_fn = p.furutaDK k₁ := by rfl
@[simp] theorem toIIOrbitalDesign_d2K_fn :
    (p.toIIOrbitalDesign hk₁).d2K_fn = p.furutaD2K k₁ := by rfl
@[simp] theorem toIIOrbitalDesign_m_fn : (p.toIIOrbitalDesign hk₁).m_fn = p.furutaM k₁ := by rfl
@[simp] theorem toIIOrbitalDesign_U_fn : (p.toIIOrbitalDesign hk₁).U_fn = p.furutaU k₁ := by rfl
@[simp] theorem toIIOrbitalDesign_xi1_star : (p.toIIOrbitalDesign hk₁).ξ₁_star = 0 := by rfl
@[simp] theorem toIIOrbitalDesign_a_min : (p.toIIOrbitalDesign hk₁).a_min = -Real.pi / 3 := by
  rw [toIIOrbitalDesign, toIIOrbitalDesignOn_a_min, neg_div]
@[simp] theorem toIIOrbitalDesign_b_min : (p.toIIOrbitalDesign hk₁).b_min = Real.pi / 3 := by rfl
end

/-- Continuum of non-trivial closed-loop periodic orbits on `ℳ` around `x₁ = 0`. -/
theorem periodic_orbits_on_manifold {k₁ : ℝ} (hk₁ : 0 < k₁) (γ₁ γ₂ : ℝ) {ξ₀ : StateVec 2}
    (hξ₀_Icc : ξ₀ 0 ∈ Set.Icc (-Real.pi / 3) (Real.pi / 3))
    (hc : (p.toIIOrbitalDesign hk₁).targetHamiltonian ξ₀ ∈
      Set.Ioo 0 (p.furutaU k₁ (Real.pi / 3))) :
    ∃ (X : ℝ → StateVec 2) (T : ℝ), X 0 = ξ₀ ∧
      IsNonTrivialPeriodicOrbit ((p.toIIOrbitalDesign hk₁).closedLoopField γ₁ γ₂)
        ((p.toIIOrbitalDesign hk₁).immersionMap ∘ X) T ∧
      (∀ t : ℝ, (p.toIIOrbitalDesign hk₁).manifoldMap
        (((p.toIIOrbitalDesign hk₁).immersionMap ∘ X) t) = 0) ∧
      (∀ t : ℝ, X t 0 ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) ∧
      (∀ t : ℝ, (p.toIIOrbitalDesign hk₁).targetHamiltonian (X t) =
        (p.toIIOrbitalDesign hk₁).targetHamiltonian ξ₀) := by
  obtain ⟨X, T, hX0, hX_per, hX_Ioo, hX_dom, hX_H⟩ :=
    (p.toIIOrbitalDesign hk₁).target_periodic_orbits_in_well
      (by simpa [toIIOrbitalDesign_a_min, toIIOrbitalDesign_b_min] using hξ₀_Icc)
      (by simpa [neg_div, furutaU_even] using hc)
  obtain ⟨hlift, hman⟩ := (p.toIIOrbitalDesign hk₁).lift_target_periodic_orbit γ₁ γ₂ hX_dom hX_per
  exact ⟨X, T, hX0, hlift, hman,
    fun t => by simpa [toIIOrbitalDesign_a_min, toIIOrbitalDesign_b_min] using hX_Ioo t, hX_H⟩

/-- Amplitude-parameterized closed-loop periodic orbits from rest at `θ₀ ∈ (-π/3, π/3) \ {0}` with
`k₁`-independent amplitude bound `|X t 0| ≤ |θ₀|`. -/
theorem periodic_orbit_from_initial_angle {k₁ θ₀ : ℝ} (hk₁ : 0 < k₁) (γ₁ γ₂ : ℝ)
    (hθ₀ : θ₀ ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) (hne : θ₀ ≠ 0) :
    ∃ (X : ℝ → StateVec 2) (T : ℝ), X 0 = statePt2 θ₀ 0 ∧
      IsNonTrivialPeriodicOrbit ((p.toIIOrbitalDesign hk₁).closedLoopField γ₁ γ₂)
        ((p.toIIOrbitalDesign hk₁).immersionMap ∘ X) T ∧
      (∀ t : ℝ, (p.toIIOrbitalDesign hk₁).manifoldMap
        (((p.toIIOrbitalDesign hk₁).immersionMap ∘ X) t) = 0) ∧
      (∀ t : ℝ, X t 0 ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) ∧ (∀ t : ℝ, |X t 0| ≤ |θ₀|) := by
  have hdom : θ₀ ∈ furutaDom := ⟨by linarith [hθ₀.1, Real.pi_pos], by linarith [hθ₀.2, Real.pi_pos]⟩
  have hc : (p.toIIOrbitalDesign hk₁).targetHamiltonian (statePt2 θ₀ 0) ∈
      Set.Ioo 0 (p.furutaU k₁ (Real.pi / 3)) := by
    rw [IIOrbitalDesign.targetHamiltonian_def]
    simpa using ⟨p.furutaU_pos_of_ne_zero hk₁ hdom hne, p.furutaU_lt_pi_div_three hk₁ hθ₀⟩
  obtain ⟨X, T, hX0, hlift, hman, hIoo, hH⟩ := p.periodic_orbits_on_manifold hk₁ γ₁ γ₂
    (by simpa using (⟨hθ₀.1.le, hθ₀.2.le⟩ : θ₀ ∈ Set.Icc (-Real.pi / 3) (Real.pi / 3))) hc
  refine ⟨X, T, hX0, hlift, hman, hIoo, fun t => le_of_not_gt fun hgt => ?_⟩
  have hXt_dom : X t 0 ∈ furutaDom :=
    ⟨by linarith [(hIoo t).1, Real.pi_pos], by linarith [(hIoo t).2, Real.pi_pos]⟩
  have hHt := hH t
  simp only [IIOrbitalDesign.targetHamiltonian_def, toIIOrbitalDesign_m_fn,
    toIIOrbitalDesign_U_fn, statePt2_apply_0, statePt2_apply_1] at hHt
  rw [zero_pow two_ne_zero, mul_zero, zero_add] at hHt
  have hkin : 0 ≤ 1 / 2 * p.furutaM k₁ (X t 0) * (X t 1) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (p.furutaM_pos k₁ hXt_dom).le) (sq_nonneg _)
  linarith [p.furutaU_lt_of_abs_lt hk₁ hXt_dom hgt]

/-- Amplitude-parameterized closed-loop periodic orbits from rest at any `θ₀ ∈ (-π/2, π/2) \ {0}`
using the symmetric potential well `[-a, a]` with `a = (|θ₀| + π/2) / 2`. -/
theorem periodic_orbit_from_initial_angle_in_furutaDom {k₁ θ₀ : ℝ} (hk₁ : 0 < k₁) (γ₁ γ₂ : ℝ)
    (hθ₀ : θ₀ ∈ furutaDom) (hne : θ₀ ≠ 0) :
    ∃ (X : ℝ → StateVec 2) (T : ℝ), X 0 = statePt2 θ₀ 0 ∧
      IsNonTrivialPeriodicOrbit ((p.toIIOrbitalDesign hk₁).closedLoopField γ₁ γ₂)
        ((p.toIIOrbitalDesign hk₁).immersionMap ∘ X) T ∧
      (∀ t : ℝ, (p.toIIOrbitalDesign hk₁).manifoldMap
        (((p.toIIOrbitalDesign hk₁).immersionMap ∘ X) t) = 0) ∧
      (∀ t : ℝ, X t 0 ∈ furutaDom) ∧ (∀ t : ℝ, |X t 0| ≤ |θ₀|) := by
  set a : ℝ := (|θ₀| + Real.pi / 2) / 2
  have hθ_abs : |θ₀| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hθ₀.1], hθ₀.2⟩
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < Real.pi / 2 := by dsimp [a]; linarith
  have hθ_lt_a : |θ₀| < a := by dsimp [a]; linarith
  have hθ_Ioo : θ₀ ∈ Set.Ioo (-a) a := abs_lt.mp hθ_lt_a
  let design := p.toIIOrbitalDesignOn hk₁ ha_pos ha_lt
  have ha_dom : a ∈ furutaDom := ⟨by linarith [ha_pos, Real.pi_pos], ha_lt⟩
  have hc : design.targetHamiltonian (statePt2 θ₀ 0) ∈
      Set.Ioo (design.U_fn design.ξ₁_star)
        (min (design.U_fn design.a_min) (design.U_fn design.b_min)) := by
    simp only [design, IIOrbitalDesign.targetHamiltonian_def, toIIOrbitalDesignOn_m_fn,
      toIIOrbitalDesignOn_U_fn, toIIOrbitalDesignOn_xi1_star, toIIOrbitalDesignOn_a_min,
      toIIOrbitalDesignOn_b_min, statePt2_apply_0, statePt2_apply_1, furutaU_zero, furutaU_even,
      min_self]
    rw [zero_pow two_ne_zero, mul_zero, zero_add]
    exact ⟨p.furutaU_pos_of_ne_zero hk₁ hθ₀ hne,
      p.furutaU_lt_of_abs_lt hk₁ ha_dom (by rw [abs_of_pos ha_pos]; exact hθ_lt_a)⟩
  obtain ⟨X, T, hX0, hX_per, _, hX_dom, hX_H⟩ := design.target_periodic_orbits_in_well
    (by simp only [design, toIIOrbitalDesignOn_a_min, toIIOrbitalDesignOn_b_min, statePt2_apply_0]
        exact ⟨hθ_Ioo.1.le, hθ_Ioo.2.le⟩) hc
  obtain ⟨hlift, hman⟩ := design.lift_target_periodic_orbit γ₁ γ₂ hX_dom hX_per
  have hcl_eq : design.closedLoopField γ₁ γ₂ =
      (p.toIIOrbitalDesign hk₁).closedLoopField γ₁ γ₂ := by
    ext y i
    simp [design, IIOrbitalDesign.closedLoopField_def, IIOrbitalDesign.orbitalController_def]
  have himm_eq : design.immersionMap = (p.toIIOrbitalDesign hk₁).immersionMap := by
    ext ξ i; fin_cases i <;> simp [design]
  have hman_eq : design.manifoldMap = (p.toIIOrbitalDesign hk₁).manifoldMap := by
    ext y i; fin_cases i <;> simp [design]
  rw [hcl_eq, himm_eq] at hlift
  rw [hman_eq, himm_eq] at hman
  refine ⟨X, T, hX0, hlift, hman, fun t => by simpa [design] using hX_dom t,
    fun t => le_of_not_gt fun hgt => ?_⟩
  have hXt_dom : X t 0 ∈ furutaDom := by simpa [design] using hX_dom t
  have hHt := hX_H t
  simp only [design, IIOrbitalDesign.targetHamiltonian_def, toIIOrbitalDesignOn_m_fn,
    toIIOrbitalDesignOn_U_fn, statePt2_apply_0, statePt2_apply_1] at hHt
  rw [zero_pow two_ne_zero, mul_zero, zero_add] at hHt
  have hkin : 0 ≤ 1 / 2 * p.furutaM k₁ (X t 0) * (X t 1) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (p.furutaM_pos k₁ hXt_dom).le) (sq_nonneg _)
  linarith [p.furutaU_lt_of_abs_lt hk₁ hXt_dom hgt]

/-- Explicit closed-loop energy comparison bound on `[-π/3, π/3]` for the Furuta pendulum. -/
noncomputable def furutaComparisonBound (k₁ γ₁ γ₂ r₀ : ℝ) (z : StateVec 2) : ℝ :=
  let Z₀ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ * ((z 0) ^ 2 + (z 1) ^ 2))
  let M_r := max ((2 : ℝ) ^ (2 * p.kappa1 k₁) / (p.J_pend * k₁)) (max p.J_pend (p.J_pend * p.a₁))
  let k_dec := dampedOscillatorDecayRate γ₁ γ₂ / 2
  ((Real.sqrt r₀ + (Real.sqrt 2 * (M_r * (M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀))) / (2 * k_dec)) *
    Real.exp ((2 * (2 * M_r ^ 2 * (2 * (1 + k₁) / p.a₁) * Z₀)) / (2 * k_dec))) ^ 2

theorem furutaComparisonBound_def (k₁ γ₁ γ₂ r₀ : ℝ) (z : StateVec 2) :
    p.furutaComparisonBound k₁ γ₁ γ₂ r₀ z =
      let Z₀ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ * ((z 0) ^ 2 + (z 1) ^ 2))
      let M_r := max ((2 : ℝ) ^ (2 * p.kappa1 k₁) / (p.J_pend * k₁))
        (max p.J_pend (p.J_pend * p.a₁))
      let k_dec := dampedOscillatorDecayRate γ₁ γ₂ / 2
      ((Real.sqrt r₀ +
          (Real.sqrt 2 * (M_r * (M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀))) / (2 * k_dec)) *
        Real.exp ((2 * (2 * M_r ^ 2 * (2 * (1 + k₁) / p.a₁) * Z₀)) / (2 * k_dec))) ^ 2 := by rfl

private lemma well_Icc_bounds {k₁ : ℝ} (hk₁ : 0 < k₁) :
    let M_ratio := max ((2 : ℝ) ^ (2 * p.kappa1 k₁) / (p.J_pend * k₁))
      (max p.J_pend (p.J_pend * p.a₁))
    (∀ u ∈ Set.Icc (-Real.pi / 3) (Real.pi / 3), 1 ≤ p.furutaM k₁ u) ∧
    (∀ u ∈ Set.Icc (-Real.pi / 3) (Real.pi / 3), |p.furutaM k₁ u / p.furutaS k₁ u| ≤ M_ratio ∧
      |p.toSystem.c_bar_u u| ≤ M_ratio ∧ |p.toSystem.m_au u| ≤ M_ratio) ∧
    (∀ u ∈ Set.Icc (-Real.pi / 3) (Real.pi / 3), |p.furutaDK k₁ u| ≤ 2 * (1 + k₁) / p.a₁) := by
  intro M_ratio; have hκ₁_pos := p.kappa1_pos hk₁
  have hcos_lb : ∀ u ∈ Set.Icc (-Real.pi / 3) (Real.pi / 3), 1 / 2 ≤ Real.cos u := fun u hu => by
    have habs : |u| ≤ Real.pi / 3 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    simpa [Real.cos_abs, Real.cos_pi_div_three] using Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg u, by linarith [habs, Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      habs
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [furutaM_def]; rcases lt_or_eq_of_le (Real.cos_le_one u) with hlt | heq
    · exact (Real.one_lt_rpow_of_pos_of_lt_one_of_neg
        (lt_of_lt_of_le (by norm_num) (hcos_lb u hu)) hlt (by linarith)).le
    · simp [heq]
  · have hcos_ge := hcos_lb u hu
    have hcos_pos : 0 < Real.cos u := lt_of_lt_of_le (by norm_num) hcos_ge
    have hm_ub : p.furutaM k₁ u ≤ (2 : ℝ) ^ (2 * p.kappa1 k₁) := by
      rw [furutaM_def, show -2 * p.kappa1 k₁ = -(2 * p.kappa1 k₁) by ring,
        Real.rpow_neg hcos_pos.le]
      exact (inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hcos_ge (by positivity))).trans_eq
          (by rw [one_div, Real.inv_rpow zero_le_two, inv_inv])
    have hm_pos := p.furutaM_pos k₁ (x₁ := u)
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [furutaS_apply, abs_div, abs_of_pos hm_pos, abs_mul, abs_neg, abs_of_pos p.J_pos,
        abs_of_pos hk₁]
      exact (div_le_div_of_nonneg_right hm_ub (mul_pos p.J_pos hk₁).le).trans (le_max_left _ _)
    · rw [toSystem_c_bar_u, abs_mul, abs_mul, abs_neg, abs_of_pos p.J_pos]
      have hsc : |Real.sin u| * |Real.cos u| ≤ 1 := by
        nlinarith [Real.abs_sin_le_one u, Real.abs_cos_le_one u, abs_nonneg (Real.sin u),
          abs_nonneg (Real.cos u)]
      exact (by nlinarith [p.J_pos, hsc] : p.J_pend * |Real.sin u| * |Real.cos u| ≤ p.J_pend).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [toSystem_m_au, abs_mul, abs_mul, abs_of_pos p.J_pos, abs_of_pos p.a₁_pos]
      exact (mul_le_of_le_one_right (mul_pos p.J_pos p.a₁_pos).le (Real.abs_cos_le_one u)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · have hcos_ge := hcos_lb u hu
    rw [furutaDK_def, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + k₁), abs_mul,
      abs_of_pos p.a₁_pos, abs_of_pos (lt_of_lt_of_le (by norm_num) hcos_ge)]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith [p.a₁_pos])
      (mul_le_mul_of_nonneg_left hcos_ge p.a₁_pos.le)).trans_eq (by ring)

/-- End-to-end well-trapped closed-loop orbital stabilization of the Furuta pendulum: trapping in
`(-π/3, π/3)`, boundedness in `ℝ⁴`, `φ(x(t)) → 0`, nonempty compact `ω(x) ⊆ ℳ`, and
`infDist(x(t), ℳ) → 0`. -/
theorem well_trapped_orbital_stabilization {k₁ γ₁ γ₂ : ℝ}
    (hk₁ : 0 < k₁) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {x : ℝ → StateVec 4}
    (hx0_Ioo : x 0 0 ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_ode : ∀ t ≥ 0, x t 0 ∈ furutaDom →
      HasDerivAt x ((p.toIIOrbitalDesign hk₁).closedLoopField γ₁ γ₂ (x t)) t)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hH₀ : targetHamiltonianVal (p.furutaM k₁) (p.furutaU k₁) (x 0 0) (x 0 2) ≤ r₀)
    (hR_well : p.furutaComparisonBound k₁ γ₁ γ₂ r₀
      ((p.toIIOrbitalDesign hk₁).manifoldMap (x 0)) < p.furutaU k₁ (Real.pi / 3)) :
    let design := p.toIIOrbitalDesign hk₁
    (∀ t ≥ 0, x t 0 ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) ∧
      Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) ∧
      Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
      (ODE.omegaLimitSet x).Nonempty ∧ IsCompact (ODE.omegaLimitSet x) ∧
      ODE.omegaLimitSet x ⊆ {y : StateVec 4 | design.manifoldMap y = 0} ∧
      Tendsto (fun t => Metric.infDist (x t) {y : StateVec 4 | design.manifoldMap y = 0})
        atTop (𝓝 0) := by
  intro design; obtain ⟨hm_Icc, hMr_Icc, hMdK_Icc⟩ := p.well_Icc_bounds hk₁
  have hMr_nn : 0 ≤ max ((2 : ℝ) ^ (2 * p.kappa1 k₁) / (p.J_pend * k₁))
      (max p.J_pend (p.J_pend * p.a₁)) :=
    p.J_pos.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hMk_nn : 0 ≤ 2 * (1 + k₁) / p.a₁ := by have := p.a₁_pos; positivity
  obtain ⟨htrap, hφ, B, hB⟩ := design.proposition2_well_trapped hγ₁ hγ₂
    (by simpa [design] using hx0_Ioo) hx_cont hx_ode zero_lt_one
    (by simpa [design] using hm_Icc)
    (M_ratio := max ((2 : ℝ) ^ (2 * p.kappa1 k₁) / (p.J_pend * k₁))
      (max p.J_pend (p.J_pend * p.a₁)))
    (by simpa only [design, toIIOrbitalDesign_a_min, toIIOrbitalDesign_b_min,
      toIIOrbitalDesign_m_fn, toIIOrbitalDesign_s_fn] using hMr_Icc)
    (M_gradU := 0) (fun _ _ _ _ => by simp) (M_dK := 2 * (1 + k₁) / p.a₁)
    (by simpa only [design, toIIOrbitalDesign_a_min, toIIOrbitalDesign_b_min,
      toIIOrbitalDesign_dK_fn] using hMdK_Icc)
    hr₀_pos (by simpa [design] using hH₀)
    (by dsimp only; rw [max_eq_left hMr_nn, max_self, max_eq_left hMk_nn]
        simpa [design, furutaComparisonBound_def, neg_div, furutaU_even] using hR_well)
  have htrap' : ∀ t ≥ 0, x t 0 ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3) := fun t ht => by
    simpa [design] using htrap t ht
  have hbdd : Bornology.IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1)) :=
    (Metric.isBounded_iff_subset_closedBall (0 : StateVec 4)).mpr
      ⟨B, by rintro _ ⟨⟨t, ht⟩, rfl⟩; simpa [dist_zero_right] using hB t ht⟩
  have hcomp_cl : IsCompact (closure (x '' Set.Ici (0 : ℝ))) := by
    rw [show x '' Set.Ici (0 : ℝ) = Set.range (fun t : {t : ℝ // 0 ≤ t} => x t.1) by
      ext y; simp [Set.mem_image, Set.mem_range]]
    exact hbdd.isCompact_closure
  have hne := ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp_cl
  have hsub_om : ODE.omegaLimitSet x ⊆ {y : StateVec 4 | design.manifoldMap y = 0} := fun y hy => by
    obtain ⟨t, ht0, ht_top, hlim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hy
    have hy_Icc : y 0 ∈ Set.Icc (-Real.pi / 3) (Real.pi / 3) :=
      isClosed_Icc.mem_of_tendsto
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.tendsto y).comp hlim)
        (Eventually.of_forall fun k => ⟨(htrap' (t k) (ht0 k)).1.le, (htrap' (t k) (ht0 k)).2.le⟩)
    exact tendsto_nhds_unique
      (((design.differentiableAt_manifoldMap
          (design.Icc_sub_dom (by simpa [design] using hy_Icc))).continuousAt.tendsto).comp
        hlim) (hφ.comp ht_top)
  exact ⟨htrap', hbdd, hφ, hne, ODE.isCompact_omegaLimitSet_of_isCompact_closure hcomp_cl, hsub_om,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp_cl)
      (Eventually.of_forall fun _ => Metric.infDist_nonneg)
      (Eventually.of_forall fun _ => Metric.infDist_le_infDist_of_subset hsub_om hne)⟩

/-- `C¹` regularity of the closed-loop Furuta vector field on `{y | y 0 ∈ furutaDom}`. -/
theorem contDiffOn_closedLoop {k₁ : ℝ} (hk₁ : 0 < k₁) (γ₁ γ₂ : ℝ) :
    ContDiffOn ℝ 1 ((p.toIIOrbitalDesign hk₁).closedLoopField γ₁ γ₂)
      {y : StateVec 4 | y 0 ∈ furutaDom} := by
  let S : Set (StateVec 4) := {y : StateVec 4 | y 0 ∈ furutaDom}
  have hp : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun y : StateVec 4 => y i) S :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  have hsin0 : ContDiffOn ℝ 1 (fun y : StateVec 4 => Real.sin (y 0)) S :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).contDiffOn
  have hcos0 : ContDiffOn ℝ 1 (fun y : StateVec 4 => Real.cos (y 0)) S :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).contDiffOn
  have hK : ContDiffOn ℝ 1 (fun y : StateVec 4 => p.furutaK k₁ (y 0)) S := by
    have hlog_sin : ContDiffOn ℝ 1 (fun y : StateVec 4 => Real.log (1 + Real.sin (y 0))) S :=
      (contDiffOn_const.add hsin0).log fun y hy => (one_add_sin_pos_of_mem_furutaDom hy).ne'
    have hlog_cos : ContDiffOn ℝ 1 (fun y : StateVec 4 => Real.log (Real.cos (y 0))) S :=
      hcos0.log fun y hy => (cos_pos_of_mem_furutaDom hy).ne'
    have hK_alt : ContDiffOn ℝ 1 (fun y : StateVec 4 =>
        -(1 + k₁) * (Real.log (1 + Real.sin (y 0)) - Real.log (Real.cos (y 0))) / p.a₁) S :=
      (contDiffOn_const.mul (hlog_sin.sub hlog_cos)).div_const p.a₁
    refine hK_alt.congr fun y hy => ?_
    have hcos_pos := cos_pos_of_mem_furutaDom hy
    have h1sin_pos := one_add_sin_pos_of_mem_furutaDom hy
    rw [furutaK_def, show (Real.cos (y 0))⁻¹ + Real.tan (y 0) =
        (1 + Real.sin (y 0)) / Real.cos (y 0) by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne'],
      Real.log_div h1sin_pos.ne' hcos_pos.ne']
  have hdK : ContDiffOn ℝ 1 (fun y : StateVec 4 => p.furutaDK k₁ (y 0)) S := by
    refine ((contDiffOn_const (c := -(1 + k₁))).div (contDiffOn_const.mul hcos0) fun y hy =>
      mul_ne_zero p.a₁_pos.ne' (cos_pos_of_mem_furutaDom hy).ne').congr fun y _ => ?_
    exact p.furutaDK_def k₁ (y 0)
  have hd2K : ContDiffOn ℝ 1 (fun y : StateVec 4 => p.furutaD2K k₁ (y 0)) S := by
    refine (((contDiffOn_const (c := -(1 + k₁))).mul hsin0).div
      ((contDiffOn_const (c := p.a₁)).mul (hcos0.pow 2)) fun y hy =>
        mul_ne_zero p.a₁_pos.ne'
          (pow_ne_zero 2 (cos_pos_of_mem_furutaDom hy).ne')).congr fun y _ => ?_
    exact p.furutaD2K_def k₁ (y 0)
  have hu : ContDiffOn ℝ 1 ((p.toIIOrbitalDesign hk₁).orbitalController γ₁ γ₂) S := by
    have hcbar : ContDiffOn ℝ 1
        (fun y : StateVec 4 => -p.J_pend * Real.sin (y 0) * Real.cos (y 0)) S :=
      (contDiffOn_const.mul hsin0).mul hcos0
    have hgrad : ContDiffOn ℝ 1 (fun y : StateVec 4 => -p.a₃ * Real.sin (y 0)) S :=
      contDiffOn_const.mul hsin0
    have hφ0 : ContDiffOn ℝ 1 (fun y : StateVec 4 => y 1 - p.furutaK k₁ (y 0)) S :=
      (hp 1).sub hK
    have hφ1 : ContDiffOn ℝ 1 (fun y : StateVec 4 => y 3 - p.furutaDK k₁ (y 0) * y 2) S :=
      (hp 3).sub (hdK.mul (hp 2))
    have h1 : ContDiffOn ℝ 1 (fun y : StateVec 4 =>
        -((p.furutaDK k₁ (y 0) * ((y 3) ^ 2 * (-p.J_pend * Real.sin (y 0) * Real.cos (y 0)) +
            (y 2) ^ 2 * 0) - p.J_pend * p.furutaD2K k₁ (y 0) * (y 2) ^ 2) /
          (-p.J_pend * k₁))) S :=
      (((hdK.mul (((hp 3).pow 2).mul hcbar |>.add (((hp 2).pow 2).mul contDiffOn_const))).sub
        ((contDiffOn_const.mul hd2K).mul ((hp 2).pow 2))).div_const (-p.J_pend * k₁)).neg
    have h2 : ContDiffOn ℝ 1 (fun y : StateVec 4 =>
        (p.furutaDK k₁ (y 0) * (-p.a₃ * Real.sin (y 0)) +
          p.J_pend * (γ₁ * (y 1 - p.furutaK k₁ (y 0)) +
            γ₂ * (y 3 - p.furutaDK k₁ (y 0) * y 2))) / (-p.J_pend * k₁)) S :=
      ((hdK.mul hgrad).add (contDiffOn_const.mul
        ((contDiffOn_const.mul hφ0).add (contDiffOn_const.mul hφ1)))).div_const (-p.J_pend * k₁)
    refine (h1.sub h2).congr fun y _ => ?_
    simp [IIOrbitalDesign.orbitalController_def]
  have hpi : ContDiffOn ℝ 1
      (fun y : StateVec 4 => fun i : Fin 4 =>
        (p.toIIOrbitalDesign hk₁).closedLoopField γ₁ γ₂ y i) S := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact (hp 2).congr fun y _ => by simp [IIOrbitalDesign.closedLoopField_def]
    · exact (hp 3).congr fun y _ => by simp [IIOrbitalDesign.closedLoopField_def]
    · have hdrift2 : ContDiffOn ℝ 1 (fun y : StateVec 4 =>
          -(1 / p.J_pend) * ((-p.J_pend * Real.sin (y 0) * Real.cos (y 0)) * (y 3) ^ 2 +
            0 * (y 2) ^ 2 + (-p.a₃ * Real.sin (y 0))) +
          (p.toIIOrbitalDesign hk₁).orbitalController γ₁ γ₂ y *
            -(p.J_pend * p.a₁ * Real.cos (y 0) / p.J_pend)) S :=
        (contDiffOn_const.mul
          ((((contDiffOn_const.mul hsin0).mul hcos0).mul ((hp 3).pow 2)).add
            (contDiffOn_const.mul ((hp 2).pow 2)) |>.add
            (contDiffOn_const.mul hsin0))).add
          (hu.mul (((contDiffOn_const.mul hcos0).div_const p.J_pend).neg))
      exact hdrift2.congr fun y _ => by rw [IIOrbitalDesign.closedLoopField_def]; simp
    · exact hu.congr fun y _ => by simp [IIOrbitalDesign.closedLoopField_def]
  have heq : (p.toIIOrbitalDesign hk₁).closedLoopField γ₁ γ₂ =
      fun y : StateVec 4 =>
        (EuclideanSpace.equiv (Fin 4) ℝ).symm
          (fun i => (p.toIIOrbitalDesign hk₁).closedLoopField γ₁ γ₂ y i) := by
    ext y i; rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm :
    (Fin 4 → ℝ) →L[ℝ] StateVec 4).contDiff.comp_contDiffOn hpi

end FurutaParams

/-- Concrete off-manifold initial-state and global periodic-trajectory non-vacuity on
`furutaPhysicalParams` with gains `k₁ = 5`, `γ₁ = 5`, `γ₂ = 5` at initial angle `π/9`. -/
theorem furutaPhysicalParams_well_trapped_nonvacuous :
    let p := furutaPhysicalParams; let hk₁ : (0 : ℝ) < 5 := by norm_num
    let design := p.toIIOrbitalDesign hk₁
    (∃ (x₀ : StateVec 4) (r₀ : ℝ),
      x₀ 0 = Real.pi / 9 ∧ x₀ ≠ 0 ∧ design.manifoldMap x₀ ≠ 0 ∧
      x₀ 0 ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3) ∧ 0 < r₀ ∧
      targetHamiltonianVal (p.furutaM 5) (p.furutaU 5) (x₀ 0) (x₀ 2) ≤ r₀ ∧
      p.furutaComparisonBound 5 5 5 r₀ (design.manifoldMap x₀) < p.furutaU 5 (Real.pi / 3) ∧
      (∃ (x : ℝ → StateVec 4),
        x 0 = x₀ ∧ design.manifoldMap (x 0) ≠ 0 ∧
        (∀ t ≥ 0, x t 0 ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3) ∧
          HasDerivAt x (design.closedLoopField 5 5 (x t)) t) ∧
        Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0) ∧
        (∃ B : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ B) ∧
        (ODE.omegaLimitSet x).Nonempty ∧ IsCompact (ODE.omegaLimitSet x) ∧
        ODE.omegaLimitSet x ⊆ {y : StateVec 4 |
          design.manifoldMap y = 0 ∧ y 0 ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)}) ∧
      ∀ x : ℝ → StateVec 4, x 0 = x₀ → ContinuousOn x (Set.Ici 0) →
        (∀ t ≥ 0, x t 0 ∈ furutaDom → HasDerivAt x (design.closedLoopField 5 5 (x t)) t) →
        (∀ t ≥ 0, x t 0 ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) ∧
          Tendsto (fun t => design.manifoldMap (x t)) atTop (𝓝 0)) ∧
    (∃ (x : ℝ → StateVec 4) (T r₀ : ℝ),
      x 0 0 = Real.pi / 9 ∧ IsNonTrivialPeriodicOrbit (design.closedLoopField 5 5) x T ∧
      ContinuousOn x (Set.Ici 0) ∧
      (∀ t ≥ 0, x t 0 ∈ furutaDom → HasDerivAt x (design.closedLoopField 5 5 (x t)) t) ∧
      0 < r₀ ∧ targetHamiltonianVal (p.furutaM 5) (p.furutaU 5) (x 0 0) (x 0 2) ≤ r₀ ∧
      p.furutaComparisonBound 5 5 5 r₀ (design.manifoldMap (x 0)) < p.furutaU 5 (Real.pi / 3)) := by
  intro p hk₁ design
  have hpi9_Ioo : Real.pi / 9 ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpi9_dom : Real.pi / 9 ∈ furutaDom := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set r₀ : ℝ := p.furutaU 5 (Real.pi / 9)
  have hr₀_pos : 0 < r₀ := p.furutaU_pos_of_ne_zero hk₁ hpi9_dom (by positivity)
  have hr₀_lt : r₀ < p.furutaU 5 (Real.pi / 3) := p.furutaU_lt_pi_div_three hk₁ hpi9_Ioo
  refine ⟨?_, ?_⟩
  · have hR_cont : Continuous fun δ => p.furutaComparisonBound 5 5 5 r₀ (statePt2 δ 0) := by
      simp only [FurutaParams.furutaComparisonBound_def, statePt2_apply_0, statePt2_apply_1]
      fun_prop
    have hR0_lt : p.furutaComparisonBound 5 5 5 r₀ (statePt2 0 0) < p.furutaU 5 (Real.pi / 3) := by
      rw [FurutaParams.furutaComparisonBound_def]; simp [Real.sq_sqrt hr₀_pos.le, hr₀_lt]
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp
      ((hR_cont.tendsto 0).eventually (gt_mem_nhds hR0_lt))
    set δ := ε / 2; have hδ_pos : 0 < δ := half_pos hε_pos
    let x₀ := statePt4 (Real.pi / 9) (p.furutaK 5 (Real.pi / 9) + δ) 0 0
    have hφ_eq : design.manifoldMap x₀ = statePt2 δ 0 := by ext i; fin_cases i <;> simp [design, x₀]
    have hH₀ : targetHamiltonianVal (p.furutaM 5) (p.furutaU 5) (x₀ 0) (x₀ 2) ≤ r₀ := by
      rw [targetHamiltonianVal_def]; simp [x₀, r₀]
    have hR_x₀ : p.furutaComparisonBound 5 5 5 r₀ (design.manifoldMap x₀) <
        p.furutaU 5 (Real.pi / 3) := by
      rw [hφ_eq]; apply hε_ball
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hε_pos
    have hφ_ne : design.manifoldMap x₀ ≠ 0 := by
      intro h0; have h := congrArg (fun v : StateVec 2 => v 0) (hφ_eq.symm.trans h0)
      simp only [statePt2_apply_0, PiLp.zero_apply] at h; exact hδ_pos.ne' h
    obtain ⟨hm_Icc, hMr_Icc, hMdK_Icc⟩ := p.well_Icc_bounds hk₁
    have hMr_nn : 0 ≤ max ((2 : ℝ) ^ (2 * p.kappa1 5) / (p.J_pend * 5))
        (max p.J_pend (p.J_pend * p.a₁)) :=
      p.J_pos.le.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hMk_nn : 0 ≤ 2 * (1 + (5 : ℝ)) / p.a₁ := by have := p.a₁_pos; positivity
    obtain ⟨x_sol, hx_sol0, hx_sol_ode, hφ_lim, ⟨B, hB⟩, ⟨hne_om, hcomp_om, hsub_om⟩, _⟩ :=
      design.canonicalWell.existsUnique_well_trapped_trajectory (by norm_num) (by norm_num)
        (p.contDiffOn_closedLoop hk₁ 5 5) (x₀ := x₀) (by simpa [design, x₀] using hpi9_Ioo)
        zero_lt_one (by simpa [design] using hm_Icc)
        (M_ratio := max ((2 : ℝ) ^ (2 * p.kappa1 5) / (p.J_pend * 5))
          (max p.J_pend (p.J_pend * p.a₁)))
        (by simpa only [design, IIOrbitalDesign.canonicalWell_a_min,
              IIOrbitalDesign.canonicalWell_b_min, FurutaParams.toIIOrbitalDesign_a_min,
              FurutaParams.toIIOrbitalDesign_b_min, FurutaParams.toIIOrbitalDesign_m_fn,
              FurutaParams.toIIOrbitalDesign_s_fn] using hMr_Icc)
        (M_gradU := 0) (fun _ _ _ _ => by simp)
        (M_dK := 2 * (1 + (5 : ℝ)) / p.a₁)
        (by simpa only [design, IIOrbitalDesign.canonicalWell_a_min,
              IIOrbitalDesign.canonicalWell_b_min, FurutaParams.toIIOrbitalDesign_a_min,
              FurutaParams.toIIOrbitalDesign_b_min, FurutaParams.toIIOrbitalDesign_dK_fn] using
            hMdK_Icc)
        hr₀_pos
        (by simpa [design] using hH₀)
        (by rw [IIOrbitalDesign.wellEnergyBound_def, IIOrbitalDesign.canonicalWell_a_min,
              IIOrbitalDesign.canonicalWell_b_min, IIOrbitalDesign.canonicalWell_ξ₁_star]
            dsimp only
            rw [max_eq_left hMr_nn, max_self, max_eq_left hMk_nn]
            simpa [design, FurutaParams.furutaComparisonBound_def, neg_div,
              FurutaParams.furutaU_even] using hR_x₀)
    refine ⟨x₀, r₀, by simp [x₀], ?_, hφ_ne, by simpa [x₀] using hpi9_Ioo, hr₀_pos, hH₀, hR_x₀,
      ⟨x_sol, hx_sol0, hx_sol0.symm ▸ hφ_ne, by simpa [design] using hx_sol_ode, hφ_lim,
        ⟨B, hB⟩, hne_om, hcomp_om, by simpa [design] using hsub_om⟩,
      fun x hx0 hcont hode => ?_⟩
    · intro h0; have h := congrArg (fun v : StateVec 4 => v 0) h0
      simp only [statePt4_apply_0, PiLp.zero_apply, x₀] at h; linarith [Real.pi_pos]
    · have hstab := p.well_trapped_orbital_stabilization hk₁ (by norm_num) (by norm_num)
        (by rw [hx0]; simpa [x₀] using hpi9_Ioo) hcont hode hr₀_pos (by rwa [hx0]) (by rwa [hx0])
      exact ⟨hstab.1, hstab.2.2.1⟩
  · obtain ⟨X, T, hX0, hper, hman, _, _⟩ :=
      p.periodic_orbit_from_initial_angle hk₁ 5 5 hpi9_Ioo (by positivity)
    let x := design.immersionMap ∘ X
    have hx0_0 : x 0 0 = Real.pi / 9 := by simp [x, design, hX0]
    have hx0_2 : x 0 2 = 0 := by simp [x, design, hX0]
    have hx_ode : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField 5 5 (x t)) t :=
      (isTrajectoryOf_iff _ _).mp ((isNonTrivialPeriodicOrbit_iff _ _ _).mp hper).2.2.1
    refine ⟨x, T, r₀, hx0_0, hper, fun t ht => (hx_ode t ht).continuousAt.continuousWithinAt,
      fun t ht _ => hx_ode t ht, hr₀_pos,
      by rw [targetHamiltonianVal_def, hx0_0, hx0_2]; simp [r₀], ?_⟩
    rw [hman 0, FurutaParams.furutaComparisonBound_def]; simp [Real.sq_sqrt hr₀_pos.le, hr₀_lt]

end FurutaOrbitalStabilization
end Papers.arxiv_2109_06724
