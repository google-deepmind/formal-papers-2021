module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Ghosh, Barbara Niethammer, Juan J.
   L. Velazquez, "Revisiting Shikhmurzaev's approach to the contact line problem",
   arXiv:2112.12406 (v4), https://arxiv.org/abs/2112.12406. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12406.OnsagerConstitutive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hydrodynamically Ideal Interfaces, Young's Law, and Contact-Line Missing Condition

Uniform gas pressure on connected open gas domains `(2.63)`, hydrodynamically ideal interfacial
stress `(2.64)` and surface divergence `(2.65)`, chemical-potential linearization and relaxation
mass transfer `(2.66)`–`(2.69)`, capillary Young–Laplace `(2.71)`, Marangoni `(2.72)`, liquid–gas
tangential velocity `(2.73)`, generalized Navier slip `(2.75)`, solid interfacial velocity
`(2.94e)`, linear barotropic equation of state `(2.74)`, and contact-line mass `(2.77)`, Young's
law `(2.78)`, entropy reduction `(2.79)`, chemical-potential jump `(2.80)`, and missing condition
`(2.81)` (`arXiv:2112.12406v4`, Section 2.3.3), together with errata counterexamples and joint
non-vacuity witnesses, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_12406.exists_const_gasPressure_of_isGasMomentumBalance`,
  `Papers.arxiv_2112_12406.idealSurfaceStress`,
  `Papers.arxiv_2112_12406.tensorSurfaceDiv_idealSurfaceStress`,
  `Papers.arxiv_2112_12406.idealSurfaceStressDivSource`,
  `Papers.arxiv_2112_12406.exists_curved_idealSurfaceStressDiv_ne_source`: uniform gas pressure
  `(2.63)`, ideal surface stress `(2.64)`, and curved spherical-patch counterexample to `(2.65)`.
* `Papers.arxiv_2112_12406.linearizedSurfaceChemPotential`,
  `Papers.arxiv_2112_12406.interfacialRelaxationTime`,
  `Papers.arxiv_2112_12406.IsRelaxationMassTransfer`,
  `Papers.arxiv_2112_12406.isRelaxationMassTransfer_of_onsager`,
  `Papers.arxiv_2112_12406.surfaceMassResidual_relaxation_iff`: relaxation mass-transfer laws
  `(2.66)`–`(2.69)`.
* `Papers.arxiv_2112_12406.IsCapillaryMomentumBalance`,
  `Papers.arxiv_2112_12406.normal_capillaryMomentum_eq`,
  `Papers.arxiv_2112_12406.liquidGas_marangoni_eq`,
  `Papers.arxiv_2112_12406.liquidGas_tangentialVelocity_eq`,
  `Papers.arxiv_2112_12406.generalized_navier_slip_liquidSolid`,
  `Papers.arxiv_2112_12406.liquidSolid_surfaceTangentialVel_eq`,
  `Papers.arxiv_2112_12406.exists_liquidSolid_marangoni_counterexample`,
  `Papers.arxiv_2112_12406.barotropicSurfacePressure`,
  `Papers.arxiv_2112_12406.barotropicSurfacePressureSource`: capillary, Marangoni, slip, and
  barotropic laws `(2.70)`–`(2.75)`, `(2.94e)`, and errata witnesses for `(2.72)` and `(2.74)`.
* `Papers.arxiv_2112_12406.IsCapillaryContactLineBalance`,
  `Papers.arxiv_2112_12406.IsYoungsLaw`,
  `Papers.arxiv_2112_12406.youngs_law_of_capillaryContactLine`,
  `Papers.arxiv_2112_12406.contactLineEntropyReducedResidual`,
  `Papers.arxiv_2112_12406.contactLineEntropy_eq_reducedResidual`,
  `Papers.arxiv_2112_12406.IsContactLineChemPotentialJump`,
  `Papers.arxiv_2112_12406.IsContactLineMissingCondition`,
  `Papers.arxiv_2112_12406.contactLine_missing_condition_of_chemJump`,
  `Papers.arxiv_2112_12406.exists_nonvacuous_constitutiveAndContactLineSystem`,
  `Papers.arxiv_2112_12406.exists_nonvacuous_acuteYoungsLaw_and_secondLaw`: contact-line
  conservation, Young's law, missing condition, and non-vacuity witnesses `(2.76)`–`(2.81)`.

## Source correspondence

* `Revision_new.tex`: Section 2.3.3
  (`(2.63)`–`(2.81)`, lines 691–862) and Section 2.4 (`(2.93g)`, `(2.95a)`–`(2.95c)`,
  lines 984, 995–996).

## Formalization Notes

* `(2.65)` (line 714): writes `-∇_τ p^s_i - p^s_i κ_Σ n_i` for `div_Σ (-p^s_i P_i)`,
  opposite to `+p^s_i κ_Σ n_i` from `div_Σ P_i = -κ_Σ n_i` (as used in `(2.71)`).
* `(2.72)` (line 765): asserts `(b^L / T)[(D v^L) n_i]_τ - ∇_τ p^s_i = 0` for
  `i = 1, 2`; on `Σ₂` (`i = 2`), solid shear traction `-[S^S n_2]_τ` remains (yielding `(2.75)`).
* `(2.74)` (line 778): writes `p^s_i = γ_i (ρ^s_{i,0} - ρ^s_i)`, opposite in sign to
  `p^s_i = γ_i (ρ^s_i - ρ^s_{i,0})` in `(2.93g)`, `(2.94f)`, and `σ_{1e} > 0` (line 1045).
-/

public section

open Filter Function Matrix MeasureTheory Metric Set TangentialCalculus
open scoped ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2112_12406
private lemma tangentialComp_add_cl (u v n : Fin 3 → ℝ) :
    tangentialComp (u + v) n = tangentialComp u n + tangentialComp v n := by
  rw [tangentialComp_def, tangentialComp_def, tangentialComp_def, mulVec_add]

private lemma tangentialComp_sub_cl (u v n : Fin 3 → ℝ) :
    tangentialComp (u - v) n = tangentialComp u n - tangentialComp v n := by
  rw [tangentialComp_def, tangentialComp_def, tangentialComp_def, mulVec_sub]

private lemma tangentialComp_smul_cl (c : ℝ) (u n : Fin 3 → ℝ) :
    tangentialComp (c • u) n = c • tangentialComp u n := by
  rw [tangentialComp_def, tangentialComp_def, mulVec_smul]

private lemma tangentialComp_smul_normal_cl {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (c : ℝ) :
    tangentialComp (c • n) n = 0 := by
  rw [tangentialComp_def, mulVec_smul, tangentProj_mulVec_self hn, smul_zero]

private lemma differentiableAt_matrix_cl {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hA : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    DifferentiableAt ℝ A x := by
  have hsum : A = fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3, A y i j • Matrix.single i j (1 : ℝ) := by
    funext y; ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hsum]; exact DifferentiableAt.fun_sum fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ (hA i j).smul_const _

private lemma differentiableAt_tangentProj_cl {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hd : DifferentiableAt ℝ nField x) : DifferentiableAt ℝ (fun y ↦ tangentProj (nField y)) x :=
  differentiableAt_matrix_cl fun i j ↦ by
    simp only [tangentProj_apply]
    exact (differentiableAt_const _).sub
      ((differentiableAt_pi.mp hd i).fun_mul (differentiableAt_pi.mp hd j))


/-! ### 1. Ideal Interfaces, Young's Law, Contact-Line Jump, and Missing Condition
(`(2.63)`–`(2.81)`) -/

section FurtherConstitutiveAndContactLine

/-! #### 1a. Uniform Gas Pressure (`(2.63)`) and Ideal Surface Stress (`(2.64)`–`(2.65)`) -/

theorem ambientDivTensor_neg_smul_one (pG : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    ambientDivTensor (fun y ↦ -pG y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x = -ambientGrad pG x := by
  rw [ambientDivTensor_smul_one]; ext i; simp [ambientGrad_apply]

/-- **Gas Pressure Uniformity (`(2.63)`)**: on a connected open gas
domain `ΩG` with `b^G = c^G = 0`, `IsGasMomentumBalance` implies `p^G` is constant on `ΩG`. -/
theorem exists_const_gasPressure_of_isGasMomentumBalance {pG : (Fin 3 → ℝ) → ℝ}
    {ΩG : Set (Fin 3 → ℝ)} (hΩG_open : IsOpen ΩG) (hΩG_conn : IsConnected ΩG)
    (hpG_diff : DifferentiableOn ℝ pG ΩG)
    (hmom : IsGasMomentumBalance (fun y ↦ -pG y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ΩG) :
    ∃ c : ℝ, ∀ x ∈ ΩG, pG x = c := by
  refine hΩG_open.exists_is_const_of_fderiv_eq_zero hΩG_conn.isPreconnected hpG_diff fun x hx ↦ ?_
  have hgrad0 : ambientGrad pG x = 0 := by
    have h0 := (isGasMomentumBalance_iff _ _).mp hmom x hx
    rw [ambientDivTensor_neg_smul_one] at h0; exact neg_eq_zero.mp h0
  ext v
  have hv : v = ∑ i : Fin 3, v i • (Pi.single i (1 : ℝ)) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    have hi : fderiv ℝ pG x (Pi.single i 1) = 0 := by
      simpa [ambientGrad_apply] using congrFun hgrad0 i
    rw [map_smul, hi, smul_zero]

/-- Hydrodynamically ideal interfacial stress tensor `S^s_i = -p^s_i (I - n_i ⊗ n_i)` (`(2.64)`,
line 702). -/
def idealSurfaceStress (n : Fin 3 → ℝ) (ps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := -ps • tangentProj n
theorem idealSurfaceStress_def (n : Fin 3 → ℝ) (ps : ℝ) :
    idealSurfaceStress n ps = -ps • tangentProj n := by rfl
@[simp, grind =] theorem idealSurfaceStress_apply (n : Fin 3 → ℝ) (ps : ℝ) (i j : Fin 3) :
    idealSurfaceStress n ps i j = -ps * tangentProj n i j := by rfl

@[simp] theorem transpose_idealSurfaceStress (n : Fin 3 → ℝ) (ps : ℝ) :
    (idealSurfaceStress n ps)ᵀ = idealSurfaceStress n ps := by
  rw [idealSurfaceStress_def, transpose_smul, transpose_tangentProj]

theorem isInPlaneTensor_idealSurfaceStress {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (ps : ℝ) :
    IsInPlaneTensor n (idealSurfaceStress n ps) := (isInPlaneTensor_tangentProj hn).smul (-ps)

theorem surfaceMechPressure_idealSurfaceStress {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (ps : ℝ) :
    surfaceMechPressure (idealSurfaceStress n ps) = ps := by
  rw [surfaceMechPressure_def, idealSurfaceStress_def, trace_smul, trace_tangentProj_eq_two hn,
    smul_eq_mul]; ring

theorem surfaceTracelessStress_idealSurfaceStress {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (ps : ℝ) :
    surfaceTracelessStress n (idealSurfaceStress n ps) = 0 := by
  rw [surfaceTracelessStress_def, surfaceMechPressure_idealSurfaceStress hn, idealSurfaceStress_def,
    neg_smul, neg_add_cancel]

theorem surfaceViscousStress_ideal_eq (n : Fin 3 → ℝ) (ps T : ℝ)
    (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    surfaceViscousStressSource n ps 0 T vs x = idealSurfaceStress n ps ∧
      surfaceViscousStressDeviatoric n ps 0 T vs x = idealSurfaceStress n ps := by
  simp [surfaceViscousStressSource_def, surfaceViscousStressDeviatoric_def, idealSurfaceStress_def]

/-- **Exact Surface Divergence of Ideal Surface Stress (`(2.65)` repaired)**:
`div_Σ (-p^s_i (I - n_i ⊗ n_i)) = -∇_τ p^s_i + (p^s_i κ_Σ) n_i`. -/
theorem tensorSurfaceDiv_idealSurfaceStress {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ps : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hn_unit : IsUnitNormal (nField x))
    (hn_diff : DifferentiableAt ℝ nField x) (hps : DifferentiableAt ℝ ps x) :
    tensorSurfaceDiv (nField x) (fun y ↦ idealSurfaceStress (nField y) (ps y)) x =
      -scalarTangentialGrad (nField x) ps x + (ps x * meanCurvature nField x) • nField x := by
  have hneg_ps : scalarTangentialGrad (nField x) (-ps) x =
      -scalarTangentialGrad (nField x) ps x := by
    change scalarTangentialGrad (nField x) (fun y ↦ -ps y) x = -scalarTangentialGrad (nField x) ps x
    rw [show (fun y ↦ -ps y) = fun y ↦ (-1 : ℝ) * ps y from funext fun y ↦ by ring,
      scalarTangentialGrad_smul (nField x) (-1) hps, neg_one_smul]
  have hP_grad : tangentProj (nField x) *ᵥ (-scalarTangentialGrad (nField x) ps x) =
      -scalarTangentialGrad (nField x) ps x := by
    rw [mulVec_neg, tangentProj_mulVec,
      (isTangentialVec_iff _ _).mp (isTangentialVec_scalarTangentialGrad hn_unit ps x), zero_smul,
      sub_zero]
  rw [show (fun y ↦ idealSurfaceStress (nField y) (ps y)) =
      fun y ↦ (-ps) y • tangentProj (nField y) from rfl,
    tensorSurfaceDiv_scalar_mul (nField x) hps.neg (differentiableAt_tangentProj_cl hn_diff),
    tensorSurfaceDiv_tangentProj hn_unit hn_diff, hneg_ps, hP_grad, smul_smul]
  simp only [Pi.neg_apply, neg_mul_neg, add_comm]

/-- Exact source text of `(2.65)` (line 714): `-∇_τ p^s_i - p^s_i κ_Σ n_i`. -/
def idealSurfaceStressDivSource (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ps : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -scalarTangentialGrad (nField x) ps x - (ps x * meanCurvature nField x) • nField x
theorem idealSurfaceStressDivSource_def (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ps : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : idealSurfaceStressDivSource nField ps x =
      -scalarTangentialGrad (nField x) ps x - (ps x * meanCurvature nField x) • nField x := by rfl
@[simp, grind =] theorem idealSurfaceStressDivSource_apply (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ps : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    idealSurfaceStressDivSource nField ps x i =
      -scalarTangentialGrad (nField x) ps x i - ps x * meanCurvature nField x * nField x i := by rfl

/-- Exact discrepancy between `tensorSurfaceDiv_idealSurfaceStress` and source `(2.65)`:
`2 * p^s_i * κ_Σ • n_i`. -/
theorem tensorSurfaceDiv_idealSurfaceStress_sub_source {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ps : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hn_unit : IsUnitNormal (nField x))
    (hn_diff : DifferentiableAt ℝ nField x) (hps : DifferentiableAt ℝ ps x) :
    tensorSurfaceDiv (nField x) (fun y ↦ idealSurfaceStress (nField y) (ps y)) x -
        idealSurfaceStressDivSource nField ps x =
      (2 * ps x * meanCurvature nField x) • nField x := by
  rw [tensorSurfaceDiv_idealSurfaceStress hn_unit hn_diff hps, idealSurfaceStressDivSource_def]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Curved upper-sphere-patch counterexample to `(2.65)`**: on `𝕊²` (`κ = 2`)
with `p^s = 1`, `div_Σ (-P) = 2 • x ≠ -2 • x = idealSurfaceStressDivSource`. -/
theorem exists_curved_idealSurfaceStressDiv_ne_source :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (ps : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ),
      IsCompactOrientedC2Surface Γ dΓ nField nBdry ∧ x ∈ Γ ∧ ps x ≠ 0 ∧
        meanCurvature nField x ≠ 0 ∧
        tensorSurfaceDiv (nField x) (fun y ↦ idealSurfaceStress (nField y) (ps y)) x ≠
          idealSurfaceStressDivSource nField ps x := by
  let a : Fin 2 → ℝ := ![-1 / 2, -1 / 2]; let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hlt : ∀ α : Fin 2, a α < b α := fun α ↦ by fin_cases α <;> norm_num [a, b]
  have hdisk : ∀ ξ ∈ closedParamBox a b, ξ 0 ^ 2 + ξ 1 ^ 2 < 1 := by
    rintro ξ ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one] at h0l h0u h1l h1u; nlinarith
  let x₀ : Fin 3 → ℝ := ![0, 0, 1]
  have hx0_u : IsUnitNormal x₀ := by
    rw [isUnitNormal_def]; simp [x₀, dotProduct, Fin.sum_univ_three]
  have hmem : x₀ ∈ WithLp.ofLp '' (upperSphereGraphChart '' closedParamBox a b) := by
    refine ⟨upperSphereGraphChart (WithLp.toLp 2 ![0, 0]),
      ⟨WithLp.toLp 2 ![0, 0], (TangentialCalculus.mem_closedParamBox_iff a b _).mpr
        ⟨⟨by dsimp [a]; norm_num, by simp [b]⟩, ⟨by dsimp [a]; norm_num, by simp [b]⟩⟩, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp [x₀, upperSphereGraphChart_def, mongeGraphChart_def,
      upperSphereHeight_def]
  have hκ : meanCurvature sphereUnitNormal x₀ ≠ 0 := by
    rw [meanCurvature_sphereUnitNormal_of_isUnitNormal hx0_u]; norm_num
  have hne : tensorSurfaceDiv (sphereUnitNormal x₀)
      (fun y ↦ idealSurfaceStress (sphereUnitNormal y) 1) x₀ ≠
      idealSurfaceStressDivSource sphereUnitNormal (fun _ ↦ 1) x₀ := by
    have hd := tensorSurfaceDiv_idealSurfaceStress_sub_source (nField := sphereUnitNormal)
      (ps := fun _ ↦ 1) (isUnitNormal_sphereUnitNormal hx0_u.ne_zero)
      (differentiableAt_sphereUnitNormal hx0_u.ne_zero) (differentiableAt_const 1)
    intro heq
    rw [heq, sub_self, meanCurvature_sphereUnitNormal_of_isUnitNormal hx0_u,
      sphereUnitNormal_eq_self hx0_u] at hd
    have h2 := congrFun hd.symm 2; simp [x₀] at h2
  exact ⟨_, _, sphereUnitNormal, mongeGraphBdryConormal upperSphereHeight a b, fun _ ↦ 1, x₀,
    isCompactOrientedC2Surface_upperSpherePatch hlt hdisk, hmem, one_ne_zero, hκ, hne⟩

/-! #### 1b. Relaxation Mass Transfer (`(2.66)`–`(2.69)`) -/

/-- Linearized surface chemical potential `μ^s_i = μ^s_{ie} + m_i (ρ^s_i - ρ^s_{ie})` (`(2.67)`,
line 728). -/
def linearizedSurfaceChemPotential (μse m ρse ρs : ℝ) : ℝ := μse + m * (ρs - ρse)
theorem linearizedSurfaceChemPotential_def (μse m ρse ρs : ℝ) :
    linearizedSurfaceChemPotential μse m ρse ρs = μse + m * (ρs - ρse) := by rfl
@[simp, grind =] theorem linearizedSurfaceChemPotential_apply (μse m ρse ρs : ℝ) :
    linearizedSurfaceChemPotential μse m ρse ρs = μse + m * (ρs - ρse) := by rfl

/-- Interfacial density relaxation time `τ_i = (k_i T m_i)⁻¹` (line 736). -/
def interfacialRelaxationTime (k T m : ℝ) : ℝ := (k * T * m)⁻¹
theorem interfacialRelaxationTime_def (k T m : ℝ) :
    interfacialRelaxationTime k T m = (k * T * m)⁻¹ := by rfl
@[simp, grind =] theorem interfacialRelaxationTime_apply (k T m : ℝ) :
    interfacialRelaxationTime k T m = (k * T * m)⁻¹ := by rfl

/-- Linear relaxation interfacial normal mass-transfer law
`ρ^L (v^L_n - v^s_{i,n}) = (ρ^s_i - ρ^s_{ie}) / τ_i` (`(2.68)`, line 733). -/
def IsRelaxationMassTransfer (ρL vLn vsn ρs ρse τ : ℝ) : Prop := ρL * (vLn - vsn) = (ρs - ρse) / τ
theorem isRelaxationMassTransfer_def (ρL vLn vsn ρs ρse τ : ℝ) :
    IsRelaxationMassTransfer ρL vLn vsn ρs ρse τ ↔ ρL * (vLn - vsn) = (ρs - ρse) / τ := Iff.rfl
@[simp, grind =] theorem isRelaxationMassTransfer_iff (ρL vLn vsn ρs ρse τ : ℝ) :
    IsRelaxationMassTransfer ρL vLn vsn ρs ρse τ ↔ ρL * (vLn - vsn) = (ρs - ρse) / τ := Iff.rfl

/-- Neglecting hydrodynamic stress `(S^L + p^L I) n_i` in `(2.58)` with `(2.66)` (`μ^s_{ie} = μ^L`)
and `(2.67)` yields relaxation mass transfer `(2.68)` with `τ_i = (k_i T m_i)⁻¹`. -/
theorem isRelaxationMassTransfer_of_onsager {ρL vLn vsn k T μs μse μL pL m ρs ρse : ℝ}
    {SL : Matrix (Fin 3) (Fin 3) ℝ} {n : Fin 3 → ℝ}
    (hmass : IsOnsagerMassTransferLaw ρL vLn vsn k T μs μL pL SL n)
    (hneg_hydro : dotProduct n ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ n) = 0)
    (heq : μse = μL) (hlin : μs = linearizedSurfaceChemPotential μse m ρse ρs) :
    IsRelaxationMassTransfer ρL vLn vsn ρs ρse (interfacialRelaxationTime k T m) := by
  rw [isOnsagerMassTransferLaw_iff] at hmass
  rw [isRelaxationMassTransfer_iff, hmass, hneg_hydro, mul_zero, add_zero, hlin, heq,
    linearizedSurfaceChemPotential_def, interfacialRelaxationTime_def]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
  ring

/-- Substituting `(2.68)` into `surfaceMassResidual = 0` yields the surface density relaxation
equation `(2.69)` (line 743). -/
theorem surfaceMassResidual_relaxation_iff {nField vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρs : (Fin 3 → ℝ) → ℝ} {dtSigmaρs vsn ρL vLn ρse τ : ℝ} {x : Fin 3 → ℝ}
    (hrel : IsRelaxationMassTransfer ρL vLn vsn (ρs x) ρse τ) :
    surfaceMassResidual nField dtSigmaρs ρs vτ vsn ρL vLn x = 0 ↔
      dtSigmaρs + vecSurfaceDiv (nField x) (fun y ↦ ρs y • vτ y) x +
          meanCurvature nField x * ρs x * vsn = -(ρs x - ρse) / τ := by
  rw [surfaceMassResidual_def, (isRelaxationMassTransfer_iff _ _ _ _ _ _).mp hrel, neg_div]
  constructor <;> intro h <;> linarith

/-! #### 1c. Capillary Momentum, Young–Laplace, Marangoni, Slip, & Barotropic Laws
(`(2.70)`–`(2.75)`) -/

/-- Capillary interfacial momentum balance `div_Σ S^s_i + (S^L - S^ξ) n_i = 0` (`(2.70)`, line
752) for ideal surface stress `S^s_i = -p^s_i (I - n_i ⊗ n_i)`. -/
def IsCapillaryMomentumBalance (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ps : (Fin 3 → ℝ) → ℝ)
    (SL Sξ : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Prop :=
  tensorSurfaceDiv (nField x) (fun y ↦ idealSurfaceStress (nField y) (ps y)) x +
      (SL - Sξ) *ᵥ nField x = 0
theorem isCapillaryMomentumBalance_def (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ps : (Fin 3 → ℝ) → ℝ) (SL Sξ : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    IsCapillaryMomentumBalance nField ps SL Sξ x ↔
      tensorSurfaceDiv (nField x) (fun y ↦ idealSurfaceStress (nField y) (ps y)) x +
        (SL - Sξ) *ᵥ nField x = 0 := Iff.rfl
@[simp, grind =] theorem isCapillaryMomentumBalance_iff (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ps : (Fin 3 → ℝ) → ℝ) (SL Sξ : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    IsCapillaryMomentumBalance nField ps SL Sξ x ↔
      tensorSurfaceDiv (nField x) (fun y ↦ idealSurfaceStress (nField y) (ps y)) x +
        (SL - Sξ) *ᵥ nField x = 0 := Iff.rfl

theorem liquidInterfaceMomentumResidual_capillary_ideal_iff
    {nField vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs ps : (Fin 3 → ℝ) → ℝ}
    {vsn ρL : ℝ} {vL : Fin 3 → ℝ} {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hρs : ∀ y, ρs y = 0) :
    liquidInterfaceMomentumResidual nField 0 ρs vs vτ
        (fun y ↦ idealSurfaceStress (nField y) (ps y)) vsn ρL vsn vL SL Sξ x = 0 ↔
      IsCapillaryMomentumBalance nField ps SL Sξ x :=
  liquidInterfaceMomentumResidual_capillary_iff hρs

private lemma tangentialComp_capillary_diff_cl {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ps : (Fin 3 → ℝ) → ℝ} {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hn_unit : IsUnitNormal (nField x)) (hn_diff : DifferentiableAt ℝ nField x)
    (hps : DifferentiableAt ℝ ps x) (hcap : IsCapillaryMomentumBalance nField ps SL Sξ x) :
    tangentialComp ((SL - Sξ) *ᵥ nField x) (nField x) = scalarTangentialGrad (nField x) ps x := by
  have hproj := congrArg (fun w ↦ tangentialComp w (nField x))
    ((isCapillaryMomentumBalance_iff _ _ _ _ _).mp hcap)
  have h0 : tangentialComp (0 : Fin 3 → ℝ) (nField x) = 0 := by rw [tangentialComp_def, mulVec_zero]
  have hP : tangentialComp (-scalarTangentialGrad (nField x) ps x) (nField x) =
      -scalarTangentialGrad (nField x) ps x := by
    rw [tangentialComp_def, mulVec_neg, tangentProj_mulVec,
      (isTangentialVec_iff _ _).mp (isTangentialVec_scalarTangentialGrad hn_unit ps x), zero_smul,
      sub_zero]
  rw [tangentialComp_add_cl, tensorSurfaceDiv_idealSurfaceStress hn_unit hn_diff hps,
    tangentialComp_add_cl, tangentialComp_smul_normal_cl hn_unit, add_zero, hP, h0] at hproj
  ext i; have hi := congrFun hproj i; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
  linarith

/-- **Normal Capillary Balance / Young–Laplace (`(2.71)`, line 760)**:
`(p^ξ - p^L) + (b^L / T) (n_i ⬝ᵥ (Dv^L n_i)) + p^s_i κ_Σ = 0`. -/
theorem normal_capillaryMomentum_eq {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ps : (Fin 3 → ℝ) → ℝ} {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {pL pξ bL T : ℝ}
    {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hn_unit : IsUnitNormal (nField x)) (hn_diff : DifferentiableAt ℝ nField x)
    (hps : DifferentiableAt ℝ ps x) (hcap : IsCapillaryMomentumBalance nField ps SL Sξ x)
    (hSL : SL = liquidNewtonianStress pL bL T vL x)
    (hSξ : dotProduct (nField x) (Sξ *ᵥ nField x) = -pξ) :
    (pξ - pL) + (bL / T) * dotProduct (nField x) (symmGradVec vL x *ᵥ nField x) +
      ps x * meanCurvature nField x = 0 := by
  have hdot := congrArg (dotProduct (nField x))
    ((isCapillaryMomentumBalance_iff _ _ _ _ _).mp hcap)
  have ht := (isTangentialVec_iff _ _).mp (isTangentialVec_scalarTangentialGrad hn_unit ps x)
  rw [dotProduct_add, tensorSurfaceDiv_idealSurfaceStress hn_unit hn_diff hps, dotProduct_add,
    dotProduct_neg, ht, neg_zero, zero_add, dotProduct_smul, smul_eq_mul, hn_unit.dotProduct_self,
    mul_one, sub_mulVec, dotProduct_sub, hSL, liquidNewtonianStress_def, add_mulVec, smul_mulVec,
    one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, hn_unit.dotProduct_self, mul_one, hSξ, dotProduct_zero] at hdot
  linarith

/-- Exact tangential projection of `(2.70)` under `liquidNewtonianStress`:
`(b^L / T) [(Dv^L) n_i]_τ - ∇_τ p^s_i - [S^ξ n_i]_τ = 0`. -/
theorem tangential_capillaryMomentum_eq {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ps : (Fin 3 → ℝ) → ℝ} {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {pL bL T : ℝ}
    {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hn_unit : IsUnitNormal (nField x)) (hn_diff : DifferentiableAt ℝ nField x)
    (hps : DifferentiableAt ℝ ps x) (hcap : IsCapillaryMomentumBalance nField ps SL Sξ x)
    (hSL : SL = liquidNewtonianStress pL bL T vL x) :
    (bL / T) • tangentialComp (symmGradVec vL x *ᵥ nField x) (nField x) -
        scalarTangentialGrad (nField x) ps x - tangentialComp (Sξ *ᵥ nField x) (nField x) = 0 := by
  have htr := tangentialComp_capillary_diff_cl hn_unit hn_diff hps hcap
  rw [sub_mulVec, tangentialComp_sub_cl] at htr
  have hSL_τ : tangentialComp (SL *ᵥ nField x) (nField x) =
      (bL / T) • tangentialComp (symmGradVec vL x *ᵥ nField x) (nField x) := by
    rw [hSL, liquidNewtonianStress_def, add_mulVec, smul_mulVec, one_mulVec, tangentialComp_add_cl,
      tangentialComp_smul_normal_cl hn_unit, zero_add, smul_mulVec, tangentialComp_smul_cl]
  rw [← hSL_τ, sub_right_comm, htr, sub_self]

/-- **Marangoni Condition on `Σ₁` (`(2.72)`, line 765)**: for inviscid gas stress
`S^G = -p^G I`, `(b^L / T) [(Dv^L) n_1]_τ - ∇_τ p^s_1 = 0`. -/
theorem liquidGas_marangoni_eq {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ps1 : (Fin 3 → ℝ) → ℝ}
    {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {pL pG bL T : ℝ} {SL : Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hn_unit : IsUnitNormal (nField x))
    (hn_diff : DifferentiableAt ℝ nField x) (hps : DifferentiableAt ℝ ps1 x)
    (hcap : IsCapillaryMomentumBalance nField ps1 SL (-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x)
    (hSL : SL = liquidNewtonianStress pL bL T vL x) :
    (bL / T) • tangentialComp (symmGradVec vL x *ᵥ nField x) (nField x) -
      scalarTangentialGrad (nField x) ps1 x = 0 := by
  have h := tangential_capillaryMomentum_eq hn_unit hn_diff hps hcap hSL
  rwa [smul_mulVec, one_mulVec, tangentialComp_smul_normal_cl hn_unit, sub_zero] at h

/-- **Liquid–Gas Tangential Velocity Equation (`(2.73)`, line 772)**: eliminating
`v^G_τ` between `(2.59)` and `(2.60)` using `S^G = -p^G I` and `(2.70)` yields
`T (1 + 4 α_1 β_1) ∇_τ p^s_1 + 4 β_1 (v^s_{1,τ} - v^L_τ) = 0`. -/
theorem liquidGas_tangentialVelocity_eq {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ps1 : (Fin 3 → ℝ) → ℝ} {SL : Matrix (Fin 3) (Fin 3) ℝ} {pG α1 β1 T : ℝ}
    {vL vG vs1 x : Fin 3 → ℝ} (hn_unit : IsUnitNormal (nField x))
    (hn_diff : DifferentiableAt ℝ nField x) (hps : DifferentiableAt ℝ ps1 x) (hT0 : T ≠ 0)
    (hcap : IsCapillaryMomentumBalance nField ps1 SL (-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x)
    (hslip : IsOnsagerTangentialSlipLaw SL (-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ)) vL vG
      (nField x) β1 T)
    (hvel : IsOnsagerSurfaceTangentialVelLaw vs1 SL (-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      vL vG (nField x) α1 T) :
    (T * (1 + 4 * α1 * β1)) • scalarTangentialGrad (nField x) ps1 x +
      (4 * β1) • (tangentialComp vs1 (nField x) - tangentialComp vL (nField x)) = 0 := by
  have hSG_τ :
      tangentialComp ((-pG • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x) (nField x) = 0 := by
    rw [smul_mulVec, one_mulVec, tangentialComp_smul_normal_cl hn_unit]
  have hdiff := tangentialComp_capillary_diff_cl hn_unit hn_diff hps hcap
  have hSL_τ :
      tangentialComp (SL *ᵥ nField x) (nField x) = scalarTangentialGrad (nField x) ps1 x := by
    rw [sub_mulVec, tangentialComp_sub_cl, hSG_τ, sub_zero] at hdiff; exact hdiff
  have hsum : tangentialComp ((SL + -pG • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x) (nField x) =
      scalarTangentialGrad (nField x) ps1 x := by
    rw [add_mulVec, tangentialComp_add_cl, hSL_τ, hSG_τ, add_zero]
  have hsl : (2 : ℝ)⁻¹ • scalarTangentialGrad (nField x) ps1 x =
      (β1 / T) • (tangentialComp vL (nField x) - tangentialComp vG (nField x)) := by
    simpa only [isOnsagerTangentialSlipLaw_iff, hsum, tangentialComp_sub_cl] using hslip
  have hvl : tangentialComp vs1 (nField x) =
      (2 : ℝ)⁻¹ • (tangentialComp vL (nField x) + tangentialComp vG (nField x)) -
        (α1 * T) • scalarTangentialGrad (nField x) ps1 x := by
    simpa only [isOnsagerSurfaceTangentialVelLaw_iff, onsagerSurfaceTangentialVel_def, hdiff,
      tangentialComp_add_cl] using hvel
  ext i
  have hs_i := congrFun hsl i; have hv_i := congrFun hvl i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hs_i hv_i ⊢
  have hvG : β1 * tangentialComp vG (nField x) i =
      β1 * tangentialComp vL (nField x) i - (T / 2) * scalarTangentialGrad (nField x) ps1 x i := by
    have hs2 := congrArg (· * T) hs_i; field_simp [hT0] at hs2; linarith
  rw [hv_i]
  calc (T * (1 + 4 * α1 * β1)) * scalarTangentialGrad (nField x) ps1 x i +
        4 * β1 * (2⁻¹ * (tangentialComp vL (nField x) i + tangentialComp vG (nField x) i) -
          α1 * T * scalarTangentialGrad (nField x) ps1 x i - tangentialComp vL (nField x) i) =
      (T * (1 + 4 * α1 * β1) - 4 * α1 * β1 * T) * scalarTangentialGrad (nField x) ps1 x i +
        2 * (β1 * tangentialComp vG (nField x) i - β1 * tangentialComp vL (nField x) i) := by ring
    _ = 0 := by rw [hvG]; ring

/-- **Generalized Navier Slip on `Σ₂` (`(2.75)`, line 785)**: eliminating `S^S n_2`
between `(2.59)` and `(2.70)` yields
`(b^L / T) [(Dv^L) n_2]_τ - (1/2) ∇_τ p^s_2 = (β_2 / T) (v^L - v^S)_τ`. -/
theorem generalized_navier_slip_liquidSolid {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ps2 : (Fin 3 → ℝ) → ℝ} {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {pL bL β2 T : ℝ}
    {SL SS : Matrix (Fin 3) (Fin 3) ℝ} {vLx vS x : Fin 3 → ℝ}
    (hn_unit : IsUnitNormal (nField x)) (hn_diff : DifferentiableAt ℝ nField x)
    (hps : DifferentiableAt ℝ ps2 x) (hcap : IsCapillaryMomentumBalance nField ps2 SL SS x)
    (hSL : SL = liquidNewtonianStress pL bL T vL x)
    (hslip : IsOnsagerTangentialSlipLaw SL SS vLx vS (nField x) β2 T) :
    (bL / T) • tangentialComp (symmGradVec vL x *ᵥ nField x) (nField x) -
        (2 : ℝ)⁻¹ • scalarTangentialGrad (nField x) ps2 x =
      (β2 / T) • tangentialComp (vLx - vS) (nField x) := by
  have hSS := tangential_capillaryMomentum_eq hn_unit hn_diff hps hcap hSL
  have hSL_τ : tangentialComp (SL *ᵥ nField x) (nField x) =
      (bL / T) • tangentialComp (symmGradVec vL x *ᵥ nField x) (nField x) := by
    rw [hSL, liquidNewtonianStress_def, add_mulVec, smul_mulVec, one_mulVec, tangentialComp_add_cl,
      tangentialComp_smul_normal_cl hn_unit, zero_add, smul_mulVec, tangentialComp_smul_cl]
  have hsum : tangentialComp ((SL + SS) *ᵥ nField x) (nField x) =
      (2 : ℝ) • ((bL / T) • tangentialComp (symmGradVec vL x *ᵥ nField x) (nField x)) -
        scalarTangentialGrad (nField x) ps2 x := by
    rw [add_mulVec, tangentialComp_add_cl, hSL_τ]
    ext i; have hi := congrFun hSS i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  rw [isOnsagerTangentialSlipLaw_iff, hsum] at hslip
  rw [← hslip]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Liquid–Solid Interfacial Tangential Velocity (`(2.60)` + `(2.70)` → `(2.94e)`, line 995)**:
`v^s_{2,τ} = (1/2) (v^L + v^S)_τ - α_2 T ∇_τ p^s_2` (which gives `(2.94e)` under `α_2 T → α_2`). -/
theorem liquidSolid_surfaceTangentialVel_eq {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ps2 : (Fin 3 → ℝ) → ℝ} {SL SS : Matrix (Fin 3) (Fin 3) ℝ} {α2 T : ℝ}
    {vs2 vL vS x : Fin 3 → ℝ} (hn_unit : IsUnitNormal (nField x))
    (hn_diff : DifferentiableAt ℝ nField x) (hps : DifferentiableAt ℝ ps2 x)
    (hcap : IsCapillaryMomentumBalance nField ps2 SL SS x)
    (hvel : IsOnsagerSurfaceTangentialVelLaw vs2 SL SS vL vS (nField x) α2 T) :
    tangentialComp vs2 (nField x) =
      (2 : ℝ)⁻¹ • tangentialComp (vL + vS) (nField x) -
        (α2 * T) • scalarTangentialGrad (nField x) ps2 x := by
  have hdiff := tangentialComp_capillary_diff_cl hn_unit hn_diff hps hcap
  rwa [isOnsagerSurfaceTangentialVelLaw_iff, onsagerSurfaceTangentialVel_def, hdiff] at hvel

/-- **Counterexample to `(2.72)` on `Σ₂` (line 765)**: whenever `β₂ > 0` and
`(v^L - v^S)_τ ≠ 0`, a shear flow satisfying `(2.59)` and `(2.70)` satisfies `(2.75)` and violates
`(2.72)` on `Σ₂`. -/
theorem exists_liquidSolid_marangoni_counterexample :
    ∃ (ps2 : (Fin 3 → ℝ) → ℝ) (nVec vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (vS vs2 x : Fin 3 → ℝ)
      (SL SS : Matrix (Fin 3) (Fin 3) ℝ) (pL bL α2 β2 T : ℝ),
      IsUnitNormal (nVec x) ∧ 0 < β2 ∧ 0 < T ∧ SL = liquidNewtonianStress pL bL T vL x ∧
        tangentialComp (vL x - vS) (nVec x) ≠ 0 ∧ IsCapillaryMomentumBalance nVec ps2 SL SS x ∧
        IsOnsagerTangentialSlipLaw SL SS (vL x) vS (nVec x) β2 T ∧
        IsOnsagerSurfaceTangentialVelLaw vs2 SL SS (vL x) vS (nVec x) α2 T ∧
        (bL / T) • tangentialComp (symmGradVec vL x *ᵥ nVec x) (nVec x) -
          scalarTangentialGrad (nVec x) ps2 x ≠ 0 := by
  let x₀ : Fin 3 → ℝ := 0
  let ps2 : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
  let vL : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ ![y 2 + 1, 0, 0]
  let SL := liquidNewtonianStress 0 2 1 vL x₀
  let vs2 : Fin 3 → ℝ := ![1 / 2, 0, 0]
  have hfd0 : fderiv ℝ (fun y : Fin 3 → ℝ ↦ vL y 0) x₀ = ContinuousLinearMap.proj (R := ℝ) 2 := by
    have hproj2 : (fun y : Fin 3 → ℝ ↦ y 2) = ContinuousLinearMap.proj (R := ℝ) 2 := rfl
    rw [show (fun y : Fin 3 → ℝ ↦ vL y 0) = fun y ↦ (fun z : Fin 3 → ℝ ↦ z 2) y + 1 from rfl,
      fderiv_add_const, hproj2, ContinuousLinearMap.fderiv]
  have hfd1 : fderiv ℝ (fun y : Fin 3 → ℝ ↦ vL y 1) x₀ = 0 := by
    change fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) x₀ = 0; simp
  have hfd2 : fderiv ℝ (fun y : Fin 3 → ℝ ↦ vL y 2) x₀ = 0 := by
    change fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) x₀ = 0; simp
  have hsym_n : symmGradVec vL x₀ *ᵥ planeNormal x₀ = ![1 / 2, 0, 0] := by
    ext i; fin_cases i <;> simp [symmGradVec_apply, ambientJacobian_apply, hfd0, hfd1, hfd2,
      planeNormal_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hSL_mul : SL *ᵥ planeNormal x₀ = ![1, 0, 0] := by
    rw [show SL = liquidNewtonianStress 0 2 1 vL x₀ from rfl, liquidNewtonianStress_def, neg_zero,
      zero_smul, zero_add, div_one, smul_mulVec, hsym_n]; ext i; fin_cases i <;> norm_num
  have htang1 : tangentialComp ![1, 0, 0] (planeNormal x₀) = ![1, 0, 0] := by
    rw [tangentialComp_def, tangentProj_planeNormal]; ext i; fin_cases i <;> simp [mulVec_diagonal]
  have htang_half : tangentialComp ![1 / 2, 0, 0] (planeNormal x₀) = ![1 / 2, 0, 0] := by
    rw [tangentialComp_def, tangentProj_planeNormal]; ext i; fin_cases i <;> simp [mulVec_diagonal]
  have hcap : IsCapillaryMomentumBalance planeNormal ps2 SL SL x₀ := by
    rw [isCapillaryMomentumBalance_iff, show (fun y ↦ idealSurfaceStress (planeNormal y) (ps2 y)) =
        fun _ ↦ idealSurfaceStress ![0, 0, 1] 1 from funext fun y ↦ by rw [planeNormal_def],
      tensorSurfaceDiv_const, sub_self, zero_mulVec, add_zero]
  have hslip : IsOnsagerTangentialSlipLaw SL SL (vL x₀) 0 (planeNormal x₀) 1 1 := by
    rw [isOnsagerTangentialSlipLaw_iff, add_mulVec, hSL_mul, show (![1, 0, 0] : Fin 3 → ℝ) +
        ![1, 0, 0] = (2 : ℝ) • ![1, 0, 0] by ext i; fin_cases i <;> norm_num,
      tangentialComp_smul_cl, htang1, smul_smul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, one_smul,
      div_one, one_smul, sub_zero, show vL x₀ = ![1, 0, 0] by ext i; fin_cases i <;> simp [vL, x₀],
      htang1]
  have hvel : IsOnsagerSurfaceTangentialVelLaw vs2 SL SL (vL x₀) 0 (planeNormal x₀) 1 1 := by
    simp only [isOnsagerSurfaceTangentialVelLaw_iff, onsagerSurfaceTangentialVel_def, sub_self,
      zero_mulVec, tangentialComp_def, mulVec_zero, smul_zero, sub_zero, add_zero]
    rw [← tangentialComp_def, ← tangentialComp_def,
      show vL x₀ = ![1, 0, 0] by ext i; fin_cases i <;> simp [vL, x₀], htang1,
      show vs2 = ![1 / 2, 0, 0] from rfl, htang_half]
    ext i; fin_cases i <;> norm_num
  have hne : (2 / 1 : ℝ) • tangentialComp (symmGradVec vL x₀ *ᵥ planeNormal x₀) (planeNormal x₀) -
      scalarTangentialGrad (planeNormal x₀) ps2 x₀ ≠ 0 := by
    rw [hsym_n, htang_half, scalarTangentialGrad_const, sub_zero]
    intro h0; have h := congrFun h0 0; norm_num at h
  refine ⟨ps2, planeNormal, vL, 0, vs2, x₀, SL, SL, 0, 2, 1, 1, 1,
    isUnitNormal_planeNormal x₀, one_pos, one_pos, rfl, ?_, hcap, hslip, hvel, hne⟩
  rw [sub_zero, show vL x₀ = ![1, 0, 0] by ext i; fin_cases i <;> simp [vL, x₀], htang1]
  intro h0; have h := congrFun h0 0; norm_num at h

/-- Repaired linear barotropic surface pressure `p^s_i = γ_i (ρ^s_i - ρ^s_{i,0})` matching
`(2.93g)`, `(2.94f)`, and `σ_{1e} > 0`. -/
def barotropicSurfacePressure (γ ρs0 ρs : ℝ) : ℝ := γ * (ρs - ρs0)
theorem barotropicSurfacePressure_def (γ ρs0 ρs : ℝ) :
    barotropicSurfacePressure γ ρs0 ρs = γ * (ρs - ρs0) := by rfl
@[simp, grind =] theorem barotropicSurfacePressure_apply (γ ρs0 ρs : ℝ) :
    barotropicSurfacePressure γ ρs0 ρs = γ * (ρs - ρs0) := by rfl

/-- Exact source text of `(2.74)` (line 778): `p^s_i = γ_i (ρ^s_{i,0} - ρ^s_i)`. -/
def barotropicSurfacePressureSource (γ ρs0 ρs : ℝ) : ℝ := γ * (ρs0 - ρs)
theorem barotropicSurfacePressureSource_def (γ ρs0 ρs : ℝ) :
    barotropicSurfacePressureSource γ ρs0 ρs = γ * (ρs0 - ρs) := by rfl
@[simp, grind =] theorem barotropicSurfacePressureSource_apply (γ ρs0 ρs : ℝ) :
    barotropicSurfacePressureSource γ ρs0 ρs = γ * (ρs0 - ρs) := by rfl

theorem barotropicSurfacePressure_eq_neg_source (γ ρs0 ρs : ℝ) :
    barotropicSurfacePressure γ ρs0 ρs = -barotropicSurfacePressureSource γ ρs0 ρs := by
  rw [barotropicSurfacePressure_def, barotropicSurfacePressureSource_def]; ring

/-- **Counterexample to `(2.74)` (line 778)**: when `γ > 0` and `ρ^s_{ie} < ρ^s_{i,0}`
(required for positive equilibrium surface tension `σ_{ie} = -p^s_i(ρ^s_{ie}) > 0` on line 1045),
`barotropicSurfacePressureSource > 0` gives negative equilibrium surface tension `< 0`. -/
theorem exists_barotropicSurfacePressureSource_sign_erratum :
    ∃ γ ρs0 ρse : ℝ, 0 < γ ∧ ρse < ρs0 ∧
      0 < -barotropicSurfacePressure γ ρs0 ρse ∧
      -barotropicSurfacePressureSource γ ρs0 ρse < 0 :=
  ⟨1, 2, 1, one_pos, by norm_num, by rw [barotropicSurfacePressure_def]; norm_num,
    by rw [barotropicSurfacePressureSource_def]; norm_num⟩

/-! #### 1d. Contact-Line Mass, Young's Law, Entropy Jump, & Missing Condition
(`(2.76)`–`(2.81)`) -/

/-- **Contact-Line Mass Conservation (`(2.76)`–`(2.77)`)**:
when `ρ^s_3 = 0` (`ρs 2 = 0`), `contactLineMassResidual = 0` reduces to the two liquid-adjacent
interface fluxes. -/
theorem contactLineMassResidual_gasSolid_zero_iff {ρs : Fin 3 → ℝ} {vτ : Fin 3 → Fin 3 → ℝ}
    {vc : Fin 3 → ℝ} {ν : Fin 3 → Fin 3 → ℝ} (hρ3 : ρs 2 = 0) :
    contactLineMassResidual ρs vτ vc ν = 0 ↔
      ρs 0 * dotProduct (vτ 0 - vc) (ν 0) + ρs 1 * dotProduct (vτ 1 - vc) (ν 1) = 0 := by
  rw [contactLineMassResidual_def, Fin.sum_univ_three, hρ3, zero_mul, add_zero]

/-- Capillary contact-line force balance `∑_{i=1}^3 S^s_i ν_i = 0` for `S^s_i = idealSurfaceStress`
(line 813). -/
def IsCapillaryContactLineBalance (n : Fin 3 → Fin 3 → ℝ) (ps : Fin 3 → ℝ)
    (ν : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∑ i : Fin 3, idealSurfaceStress (n i) (ps i) *ᵥ ν i = 0
theorem isCapillaryContactLineBalance_def (n : Fin 3 → Fin 3 → ℝ) (ps : Fin 3 → ℝ)
    (ν : Fin 3 → Fin 3 → ℝ) : IsCapillaryContactLineBalance n ps ν ↔
      ∑ i : Fin 3, idealSurfaceStress (n i) (ps i) *ᵥ ν i = 0 := Iff.rfl
@[simp, grind =] theorem isCapillaryContactLineBalance_iff (n : Fin 3 → Fin 3 → ℝ)
    (ps : Fin 3 → ℝ) (ν : Fin 3 → Fin 3 → ℝ) : IsCapillaryContactLineBalance n ps ν ↔
      ∑ i : Fin 3, idealSurfaceStress (n i) (ps i) *ᵥ ν i = 0 := Iff.rfl

/-- Equilibrium Young's contact-angle law `p^s_1 cos θ = p^s_3 - p^s_2` (`(2.78)`).
-/
def IsYoungsLaw (ps0 ps1 ps2 θ1 : ℝ) : Prop := ps0 * Real.cos θ1 = ps2 - ps1
theorem isYoungsLaw_def (ps0 ps1 ps2 θ1 : ℝ) :
    IsYoungsLaw ps0 ps1 ps2 θ1 ↔ ps0 * Real.cos θ1 = ps2 - ps1 := Iff.rfl
@[simp, grind =] theorem isYoungsLaw_iff (ps0 ps1 ps2 θ1 : ℝ) :
    IsYoungsLaw ps0 ps1 ps2 θ1 ↔ ps0 * Real.cos θ1 = ps2 - ps1 := Iff.rfl

/-- Projecting `IsCapillaryContactLineBalance` onto the liquid-solid conormal `ν 1` (`ν_2`) gives
`-p^s_1 cos θ_1 - p^s_2 - p^s_3 cos θ_2 = 0` (line 817). -/
theorem capillaryContactLineBalance_proj_solid {n ν : Fin 3 → Fin 3 → ℝ} {ps : Fin 3 → ℝ}
    {θ1 θ2 : ℝ} (hbal : IsCapillaryContactLineBalance n ps ν)
    (htang : ∀ i, IsTangentialVec (n i) (ν i)) (hν1 : dotProduct (ν 1) (ν 1) = 1)
    (hθ1 : dotProduct (ν 0) (ν 1) = Real.cos θ1) (hθ2 : dotProduct (ν 1) (ν 2) = Real.cos θ2) :
    -ps 0 * Real.cos θ1 - ps 1 - ps 2 * Real.cos θ2 = 0 := by
  have hmul (i : Fin 3) : idealSurfaceStress (n i) (ps i) *ᵥ ν i = -ps i • ν i := by
    rw [idealSurfaceStress_def, smul_mulVec, tangentProj_mulVec,
      (isTangentialVec_iff _ _).mp (htang i), zero_smul, sub_zero]
  have hproj := congrArg (dotProduct (ν 1)) ((isCapillaryContactLineBalance_iff _ _ _).mp hbal)
  simp_rw [dotProduct_sum, hmul, dotProduct_smul, smul_eq_mul, Fin.sum_univ_three] at hproj
  rw [dotProduct_comm (ν 1) (ν 0), hθ1, hν1, hθ2, dotProduct_zero] at hproj; linarith

/-- **Young's Law (`(2.78)`)**: specializing `θ₂ = π` in
`capillaryContactLineBalance_proj_solid` gives `p^s_1 cos θ_1 = p^s_3 - p^s_2`. -/
theorem youngs_law_of_capillaryContactLine {n ν : Fin 3 → Fin 3 → ℝ} {ps : Fin 3 → ℝ} {θ1 : ℝ}
    (hbal : IsCapillaryContactLineBalance n ps ν) (htang : ∀ i, IsTangentialVec (n i) (ν i))
    (hν1 : dotProduct (ν 1) (ν 1) = 1) (hθ1 : dotProduct (ν 0) (ν 1) = Real.cos θ1)
    (hθ2 : dotProduct (ν 1) (ν 2) = Real.cos Real.pi) : IsYoungsLaw (ps 0) (ps 1) (ps 2) θ1 := by
  have h := capillaryContactLineBalance_proj_solid hbal htang hν1 hθ1 hθ2
  rw [Real.cos_pi] at h; rw [isYoungsLaw_iff]; linarith

/-- Reduced contact-line entropy balance `(2.79)` (line 835). -/
def contactLineEntropyReducedResidual (ρs μs : Fin 3 → ℝ) (vs vτ : Fin 3 → Fin 3 → ℝ)
    (vc : Fin 3 → ℝ) (ν : Fin 3 → Fin 3 → ℝ) (T : ℝ) : ℝ :=
  ∑ i : Fin 3, (T⁻¹ * ρs i * dotProduct (vτ i - vc) (ν i)) *
    (μs i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc))
theorem contactLineEntropyReducedResidual_def (ρs μs : Fin 3 → ℝ) (vs vτ : Fin 3 → Fin 3 → ℝ)
    (vc : Fin 3 → ℝ) (ν : Fin 3 → Fin 3 → ℝ) (T : ℝ) :
    contactLineEntropyReducedResidual ρs μs vs vτ vc ν T = ∑ i : Fin 3,
      (T⁻¹ * ρs i * dotProduct (vτ i - vc) (ν i)) *
        (μs i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc)) := by rfl
@[simp, grind =] theorem contactLineEntropyReducedResidual_apply (ρs μs : Fin 3 → ℝ)
    (vs vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ) (ν : Fin 3 → Fin 3 → ℝ) (T : ℝ) :
    contactLineEntropyReducedResidual ρs μs vs vτ vc ν T = ∑ i : Fin 3,
      (T⁻¹ * ρs i * dotProduct (vτ i - vc) (ν i)) *
        (μs i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc)) := by rfl

/-- **Contact-Line Entropy Reduction (`(2.79)`)**: combining
`contactLineEntropyResidual = 0`, `contactLineInternalEnergyResidual = 0`, `J_s = T⁻¹ J_q`, the
Gibbs–Euler relation, and `S^s_i = idealSurfaceStress` yields
`contactLineEntropyReducedResidual = 0`. -/
theorem contactLineEntropy_eq_reducedResidual {ρs ss us μs ps : Fin 3 → ℝ}
    {vs vτ Jqs Jss ν n : Fin 3 → Fin 3 → ℝ} {vc : Fin 3 → ℝ}
    {Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {T : ℝ}
    (hent : contactLineEntropyResidual ρs ss vτ vc Jss ν = 0)
    (hen : contactLineInternalEnergyResidual ρs us vs vτ vc Ss Jqs ν = 0)
    (hJss : ∀ i, Jss i = surfaceEntropyFlux (Jqs i) T)
    (heuler : ∀ i, ρs i * ss i = gibbsEulerEntropyDensity (us i) (ρs i) (μs i) (ps i) T)
    (hSs : ∀ i, Ss i = idealSurfaceStress (n i) (ps i))
    (htang : ∀ i, IsTangentialVec (n i) (ν i)) :
    contactLineEntropyReducedResidual ρs μs vs vτ vc ν T = 0 := by
  have hterm (i : Fin 3) :
      dotProduct ((ρs i * ss i) • (vτ i - vc) + Jss i) (ν i) -
          T⁻¹ * dotProduct ((ρs i * (us i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc))) •
            (vτ i - vc) - Ss i *ᵥ (vτ i - vc) + Jqs i) (ν i) =
        -((T⁻¹ * ρs i * dotProduct (vτ i - vc) (ν i)) *
          (μs i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc))) := by
    have hSν : dotProduct (Ss i *ᵥ (vτ i - vc)) (ν i) = -ps i * dotProduct (vτ i - vc) (ν i) := by
      have hsym : (Ss i)ᵀ = Ss i := hSs i ▸ transpose_idealSurfaceStress (n i) (ps i)
      have hS_n : Ss i *ᵥ ν i = -ps i • ν i := by
        rw [hSs i, idealSurfaceStress_def, smul_mulVec, tangentProj_mulVec,
          (isTangentialVec_iff _ _).mp (htang i), zero_smul, sub_zero]
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsym, hS_n, smul_dotProduct,
        smul_eq_mul, dotProduct_comm]
    simp only [heuler i, gibbsEulerEntropyDensity_def, hJss i, surfaceEntropyFlux_def,
      add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, hSν]
    ring
  have hdiff := congrArg₂ (· - T⁻¹ * ·) hent hen
  rw [mul_zero, sub_zero, contactLineEntropyResidual_def, contactLineInternalEnergyResidual_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib] at hdiff
  simp_rw [hterm, Finset.sum_neg_distrib, neg_eq_zero] at hdiff; exact hdiff

/-- Total-energy formulation of `(2.79)` using `contactLineTotalEnergyResidual = 0`,
`contactLineMassResidual = 0`, and `contactLineMomentumResidual = 0` via `EnergyLaws`. -/
theorem contactLineEntropy_eq_reducedResidual_of_totalEnergy {ρs ss us es μs ps : Fin 3 → ℝ}
    {vs vτ Jqs Jss ν n : Fin 3 → Fin 3 → ℝ} {vc : Fin 3 → ℝ}
    {Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {T : ℝ}
    (hent : contactLineEntropyResidual ρs ss vτ vc Jss ν = 0)
    (htot : contactLineTotalEnergyResidual ρs es vs vτ vc Ss Jqs ν = 0)
    (hmass : contactLineMassResidual ρs vτ vc ν = 0)
    (hmom : contactLineMomentumResidual ρs vs vτ vc Ss ν = 0)
    (hJss : ∀ i, Jss i = surfaceEntropyFlux (Jqs i) T)
    (heuler : ∀ i, ρs i * ss i = gibbsEulerEntropyDensity (us i) (ρs i) (μs i) (ps i) T)
    (hSs : ∀ i, Ss i = idealSurfaceStress (n i) (ps i))
    (hunit : ∀ i, IsUnitNormal (n i)) (htang : ∀ i, IsTangentialVec (n i) (ν i))
    (hvτ : ∀ i, vτ i = tangentialComp (vs i) (n i))
    (hes : ∀ i, es i = specificTotalEnergy (vs i) (us i)) :
    contactLineEntropyReducedResidual ρs μs vs vτ vc ν T = 0 :=
  contactLineEntropy_eq_reducedResidual hent
    ((contactLineTotalEnergyResidual_iff_internalEnergy hmass hmom
      (fun i ↦ hSs i ▸ transpose_idealSurfaceStress (n i) (ps i))
      (fun i ↦ hSs i ▸ isInPlaneTensor_idealSurfaceStress (hunit i) (ps i)) hvτ hes).mp htot)
    hJss heuler hSs htang

/-- Contact-line chemical-potential jump condition `(2.80)` (line 841). -/
def IsContactLineChemPotentialJump (ρs μs : Fin 3 → ℝ) (vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ)
    (ν : Fin 3 → Fin 3 → ℝ) : Prop :=
  ρs 0 * μs 0 * dotProduct (vτ 0 - vc) (ν 0) + ρs 1 * μs 1 * dotProduct (vτ 1 - vc) (ν 1) = 0
theorem isContactLineChemPotentialJump_def (ρs μs : Fin 3 → ℝ) (vτ : Fin 3 → Fin 3 → ℝ)
    (vc : Fin 3 → ℝ) (ν : Fin 3 → Fin 3 → ℝ) : IsContactLineChemPotentialJump ρs μs vτ vc ν ↔
      ρs 0 * μs 0 * dotProduct (vτ 0 - vc) (ν 0) +
        ρs 1 * μs 1 * dotProduct (vτ 1 - vc) (ν 1) = 0 := Iff.rfl
@[simp, grind =] theorem isContactLineChemPotentialJump_iff (ρs μs : Fin 3 → ℝ)
    (vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ) (ν : Fin 3 → Fin 3 → ℝ) :
    IsContactLineChemPotentialJump ρs μs vτ vc ν ↔
      ρs 0 * μs 0 * dotProduct (vτ 0 - vc) (ν 0) +
        ρs 1 * μs 1 * dotProduct (vτ 1 - vc) (ν 1) = 0 := Iff.rfl

theorem contactLine_chemJump_of_entropy_neglect_kinetic {ρs μs : Fin 3 → ℝ}
    {vs vτ : Fin 3 → Fin 3 → ℝ} {vc : Fin 3 → ℝ} {ν : Fin 3 → Fin 3 → ℝ} {T : ℝ}
    (hT0 : T ≠ 0) (hρ3 : ρs 2 = 0)
    (hred : contactLineEntropyReducedResidual ρs μs vs vτ vc ν T = 0)
    (hkin : ∑ i : Fin 3,
      ρs i * dotProduct (vτ i - vc) (ν i) * ((2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc)) =
        0) :
    IsContactLineChemPotentialJump ρs μs vτ vc ν := by
  have hmul := congrArg (T * ·) hred
  rw [contactLineEntropyReducedResidual_def, Finset.mul_sum, mul_zero] at hmul
  have hT_cancel (i : Fin 3) : T * ((T⁻¹ * ρs i * dotProduct (vτ i - vc) (ν i)) *
      (μs i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc))) =
      ρs i * μs i * dotProduct (vτ i - vc) (ν i) +
        ρs i * dotProduct (vτ i - vc) (ν i) *
          ((2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc)) := by
    have : T * T⁻¹ = 1 := mul_inv_cancel₀ hT0
    calc T * ((T⁻¹ * ρs i * dotProduct (vτ i - vc) (ν i)) *
          (μs i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc))) =
          (T * T⁻¹) * (ρs i * dotProduct (vτ i - vc) (ν i) *
            (μs i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc))) := by ring
      _ = _ := by rw [this, one_mul]; ring
  simp_rw [hT_cancel, Finset.sum_add_distrib, hkin, add_zero, Fin.sum_univ_three, hρ3, zero_mul,
    add_zero] at hmul
  exact hmul

/-- **Contact-Line Missing Condition (`(2.81)`, line 858)**:
`(m_1 / m_2)(ρ^s_1 - ρ^s_{1e}) - (ρ^s_2 - ρ^s_{2e}) = 0`. -/
def IsContactLineMissingCondition (m1 m2 ρs1 ρs1e ρs2 ρs2e : ℝ) : Prop :=
  (m1 / m2) * (ρs1 - ρs1e) - (ρs2 - ρs2e) = 0
theorem isContactLineMissingCondition_def (m1 m2 ρs1 ρs1e ρs2 ρs2e : ℝ) :
    IsContactLineMissingCondition m1 m2 ρs1 ρs1e ρs2 ρs2e ↔
      (m1 / m2) * (ρs1 - ρs1e) - (ρs2 - ρs2e) = 0 := Iff.rfl
@[simp, grind =] theorem isContactLineMissingCondition_iff (m1 m2 ρs1 ρs1e ρs2 ρs2e : ℝ) :
    IsContactLineMissingCondition m1 m2 ρs1 ρs1e ρs2 ρs2e ↔
      (m1 / m2) * (ρs1 - ρs1e) - (ρs2 - ρs2e) = 0 := Iff.rfl

/-- Deriving `(2.81)` from `(2.77)`, `(2.80)`, and linearized chemical potentials when `m₂ ≠ 0`,
`ρ^s_1 ≠ 0`, and `(v^s_{1,τ} - v^c) ⬝ᵥ ν_1 ≠ 0`. -/
theorem contactLine_missing_condition_of_chemJump {ρs μs : Fin 3 → ℝ}
    {vτ : Fin 3 → Fin 3 → ℝ} {vc : Fin 3 → ℝ} {ν : Fin 3 → Fin 3 → ℝ}
    {μLe m1 m2 ρs1e ρs2e : ℝ} (hρ3 : ρs 2 = 0)
    (hmass : contactLineMassResidual ρs vτ vc ν = 0)
    (hjump : IsContactLineChemPotentialJump ρs μs vτ vc ν)
    (hμ1 : μs 0 = linearizedSurfaceChemPotential μLe m1 ρs1e (ρs 0))
    (hμ2 : μs 1 = linearizedSurfaceChemPotential μLe m2 ρs2e (ρs 1))
    (hm2 : m2 ≠ 0) (hρ1 : ρs 0 ≠ 0) (hv1 : dotProduct (vτ 0 - vc) (ν 0) ≠ 0) :
    IsContactLineMissingCondition m1 m2 (ρs 0) ρs1e (ρs 1) ρs2e := by
  have hm := (contactLineMassResidual_gasSolid_zero_iff hρ3).mp hmass
  have hj := (isContactLineChemPotentialJump_iff _ _ _ _ _).mp hjump
  rw [hμ1, hμ2, linearizedSurfaceChemPotential_def, linearizedSurfaceChemPotential_def] at hj
  have hfac : ρs 0 * dotProduct (vτ 0 - vc) (ν 0) *
      (m1 * (ρs 0 - ρs1e) - m2 * (ρs 1 - ρs2e)) = 0 := by
    linear_combination hj - (μLe + m2 * (ρs 1 - ρs2e)) * hm
  have hlin : m1 * (ρs 0 - ρs1e) - m2 * (ρs 1 - ρs2e) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hρ1 hv1)
  rw [isContactLineMissingCondition_iff]; field_simp [hm2]; linarith

/-! #### 1e. Joint Non-Vacuity Witnesses for Contact-Line & Acute Young's-Law Systems -/

/-- **Non-vacuity witness for the full contact-line system**: moving contact line (`v^c ≠ 0`),
positive surface tensions (`-p^s_i > 0`), non-equilibrium surface densities (`ρ^s_i ≠ ρ^s_{ie}`),
nonzero mass flux (`(v^s_{1,τ} - v^c) ⬝ᵥ ν_1 ≠ 0`), full capillary balance, Young's law `(2.78)`,
and contact-line conservation/jump/missing conditions `(2.77)`, `(2.79)`–`(2.81)`. -/
theorem exists_nonvacuous_constitutiveAndContactLineSystem :
    ∃ (n ν vs vτ Jqs : Fin 3 → Fin 3 → ℝ) (ρs ss us es μs ps : Fin 3 → ℝ)
      (vc : Fin 3 → ℝ) (Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
      (T μLe m1 m2 ρs1e ρs2e θ1 : ℝ),
      0 < T ∧ m2 ≠ 0 ∧ ρs 0 ≠ 0 ∧ ρs 2 = 0 ∧ vc ≠ 0 ∧ ρs 0 ≠ ρs1e ∧ ρs 1 ≠ ρs2e ∧
        dotProduct (vτ 0 - vc) (ν 0) ≠ 0 ∧ (∀ i, IsUnitNormal (n i)) ∧
        (∀ i, IsTangentialVec (n i) (ν i)) ∧ (∀ i, 0 < -ps i) ∧
        (∀ i, es i = specificTotalEnergy (vs i) (us i)) ∧
        μs 0 = linearizedSurfaceChemPotential μLe m1 ρs1e (ρs 0) ∧
        μs 1 = linearizedSurfaceChemPotential μLe m2 ρs2e (ρs 1) ∧
        dotProduct (ν 0) (ν 1) = Real.cos θ1 ∧ dotProduct (ν 1) (ν 2) = Real.cos Real.pi ∧
        IsCapillaryContactLineBalance n ps ν ∧ IsYoungsLaw (ps 0) (ps 1) (ps 2) θ1 ∧
        contactLineMassResidual ρs vτ vc ν = 0 ∧
        contactLineMomentumResidual ρs vs vτ vc Ss ν = 0 ∧
        contactLineTotalEnergyResidual ρs es vs vτ vc Ss Jqs ν = 0 ∧
        contactLineEntropyResidual ρs ss vτ vc (fun i ↦ surfaceEntropyFlux (Jqs i) T) ν = 0 ∧
        contactLineEntropyReducedResidual ρs μs vs vτ vc ν T = 0 ∧
        IsContactLineChemPotentialJump ρs μs vτ vc ν ∧
        IsContactLineMissingCondition m1 m2 (ρs 0) ρs1e (ρs 1) ρs2e := by
  let n : Fin 3 → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
  let ν : Fin 3 → Fin 3 → ℝ := ![ ![1, 0, 0], ![-1, 0, 0], ![1, 0, 0] ]
  let ps : Fin 3 → ℝ := ![-1, -2, -1]
  let ρs : Fin 3 → ℝ := ![1, 1, 0]
  let ss : Fin 3 → ℝ := ![1, 1, 0]
  let μs : Fin 3 → ℝ := ![-1, -1, 0]
  let vc : Fin 3 → ℝ := ![1, 0, 0]
  let Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ idealSurfaceStress (n i) (ps i)
  have hn : ∀ i, IsUnitNormal (n i) := fun _ ↦ by
    rw [isUnitNormal_def]; simp [n, dotProduct, Fin.sum_univ_three]
  have htang : ∀ i, IsTangentialVec (n i) (ν i) := fun i ↦ by
    rw [isTangentialVec_def]; fin_cases i <;> simp [n, ν, dotProduct, Fin.sum_univ_three]
  have hbal : IsCapillaryContactLineBalance n ps ν := by
    rw [isCapillaryContactLineBalance_iff, Fin.sum_univ_three]
    have hmul (i : Fin 3) : idealSurfaceStress (n i) (ps i) *ᵥ ν i = -ps i • ν i := by
      rw [idealSurfaceStress_def, smul_mulVec, tangentProj_mulVec,
        (isTangentialVec_iff _ _).mp (htang i), zero_smul, sub_zero]
    simp_rw [hmul]; ext j; fin_cases j <;> simp [ps, ν]; norm_num
  have hν01 : dotProduct (ν 0) (ν 1) = Real.cos Real.pi := by
    simp [ν, dotProduct, Fin.sum_univ_three, Real.cos_pi]
  have hν12 : dotProduct (ν 1) (ν 2) = Real.cos Real.pi := by
    simp [ν, dotProduct, Fin.sum_univ_three, Real.cos_pi]
  have hν11 : dotProduct (ν 1) (ν 1) = 1 := by simp [ν, dotProduct, Fin.sum_univ_three]
  have hyoung := youngs_law_of_capillaryContactLine hbal htang hν11 hν01 hν12
  have hmass : contactLineMassResidual ρs 0 vc ν = 0 := by
    rw [contactLineMassResidual_def, Fin.sum_univ_three]
    simp [ρs, vc, ν, dotProduct, Fin.sum_univ_three]
  have hmom : contactLineMomentumResidual ρs 0 0 vc Ss ν = 0 := by
    rw [contactLineMomentumResidual_def]
    have hz (i : Fin 3) :
        (ρs i • Matrix.vecMulVec ((0 : Fin 3 → Fin 3 → ℝ) i) ((0 : Fin 3 → Fin 3 → ℝ) i - vc) -
            Ss i) *ᵥ ν i = -(Ss i *ᵥ ν i) := by
      simp [Matrix.zero_vecMulVec, neg_mulVec]
    rw [Finset.sum_congr rfl fun i _ ↦ hz i, Finset.sum_neg_distrib, neg_eq_zero]
    exact (isCapillaryContactLineBalance_iff _ _ _).mp hbal
  have hent_tot : contactLineTotalEnergyResidual ρs 0 0 0 vc Ss 0 ν = 0 := by
    rw [contactLineTotalEnergyResidual_def, Fin.sum_univ_three]
    have hSν (i : Fin 3) :
        dotProduct (Ss i *ᵥ (0 - vc)) (ν i) = -ps i * dotProduct (-vc) (ν i) := by
      have hsym : (Ss i)ᵀ = Ss i := transpose_idealSurfaceStress (n i) (ps i)
      have hSn : Ss i *ᵥ ν i = -ps i • ν i := by
        dsimp only [Ss]
        rw [idealSurfaceStress_def, smul_mulVec, tangentProj_mulVec,
          (isTangentialVec_iff _ _).mp (htang i), zero_smul, sub_zero]
      rw [zero_sub, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsym, hSn,
        smul_dotProduct, smul_eq_mul, dotProduct_comm]
    simp [vc, ν, dotProduct, Fin.sum_univ_three]
  have hent_s : contactLineEntropyResidual ρs ss 0 vc (fun i ↦ surfaceEntropyFlux 0 1) ν = 0 := by
    rw [contactLineEntropyResidual_def, Fin.sum_univ_three]
    simp [surfaceEntropyFlux_def, ρs, ss, vc, ν, dotProduct, Fin.sum_univ_three]
  have hred : contactLineEntropyReducedResidual ρs μs 0 0 vc ν 1 = 0 := by
    rw [contactLineEntropyReducedResidual_def, Fin.sum_univ_three]
    simp [ρs, μs, vc, ν, dotProduct, Fin.sum_univ_three]
  have hjump : IsContactLineChemPotentialJump ρs μs 0 vc ν := by
    rw [isContactLineChemPotentialJump_iff]
    simp [ρs, μs, vc, ν, dotProduct, Fin.sum_univ_three]
  have hmiss : IsContactLineMissingCondition 1 2 (ρs 0) 3 (ρs 1) 2 := by
    rw [isContactLineMissingCondition_iff]; simp [ρs]; norm_num
  refine ⟨n, ν, 0, 0, 0, ρs, ss, 0, 0, μs, ps, vc, Ss, 1, 1, 1, 2, 3, 2, Real.pi,
    one_pos, two_ne_zero, by simp [ρs], by simp [ρs], fun h ↦ by simpa [vc] using congrFun h 0,
    by simp [ρs], by simp [ρs], by simp [vc, ν, dotProduct, Fin.sum_univ_three], hn, htang,
    fun i ↦ by fin_cases i <;> simp [ps], fun _ ↦ by simp,
    by simp [μs, ρs]; norm_num, by simp [μs, ρs]; norm_num,
    hν01, hν12, hbal, hyoung, hmass, hmom, hent_tot, hent_s, hred, hjump, hmiss⟩

/-- **Acute contact-angle (`θ₁ = π / 3`) and strict Second-Law positivity witness**: demonstrates
projected capillary contact-line balance and Young's law `(2.78)` at `θ₁ = π / 3` together with
strictly positive bulk and interfacial entropy production (`σ^L > 0`, `σ^s_i > 0`). -/
theorem exists_nonvacuous_acuteYoungsLaw_and_secondLaw :
    ∃ (n ν : Fin 3 → Fin 3 → ℝ) (ps : Fin 3 → ℝ) (θ1 : ℝ)
      (nField vs vτ Jqs : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (psF μs T : (Fin 3 → ℝ) → ℝ)
      (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ),
      0 < θ1 ∧ θ1 < Real.pi / 2 ∧ (∀ i, 0 < -ps i) ∧ (∀ i, IsUnitNormal (n i)) ∧
        (∀ i, IsTangentialVec (n i) (ν i)) ∧ dotProduct (ν 0) (ν 1) = Real.cos θ1 ∧
        dotProduct (ν 1) (ν 2) = Real.cos Real.pi ∧
        dotProduct (ν 1) (∑ i : Fin 3, idealSurfaceStress (n i) (ps i) *ᵥ ν i) = 0 ∧
        IsYoungsLaw (ps 0) (ps 1) (ps 2) θ1 ∧ 0 < T x ∧
        0 < bulkEntropyProductionExpr (fourierBulkHeatFlux 1 T)
          (liquidNewtonianStress 0 1 (T x) vL x) vL T x ∧
        0 < liquidInterfaceEntropyProductionSource nField vs vτ Ss Jqs psF μs 0 1 0 0 0
          (vL x) 0 (liquidNewtonianStress 0 1 (T x) vL x) 0 T x := by
  let n : Fin 3 → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
  let ν : Fin 3 → Fin 3 → ℝ := ![ ![1 / 2, Real.sqrt 3 / 2, 0], ![1, 0, 0], ![-1, 0, 0] ]
  let ps : Fin 3 → ℝ := ![-2, -1, -2]
  have htang : ∀ i, IsTangentialVec (n i) (ν i) := fun i ↦ by
    rw [isTangentialVec_def]; fin_cases i <;> simp [n, ν, dotProduct, Fin.sum_univ_three]
  have hν01 : dotProduct (ν 0) (ν 1) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]; simp [ν, dotProduct, Fin.sum_univ_three]
  have hν12 : dotProduct (ν 1) (ν 2) = Real.cos Real.pi := by
    rw [Real.cos_pi]; simp [ν, dotProduct, Fin.sum_univ_three]
  have hproj : dotProduct (ν 1) (∑ i : Fin 3, idealSurfaceStress (n i) (ps i) *ᵥ ν i) = 0 := by
    have hmul (i : Fin 3) : idealSurfaceStress (n i) (ps i) *ᵥ ν i = -ps i • ν i := by
      rw [idealSurfaceStress_def, smul_mulVec, tangentProj_mulVec,
        (isTangentialVec_iff _ _).mp (htang i), zero_smul, sub_zero]
    simp_rw [dotProduct_sum, hmul, dotProduct_smul, smul_eq_mul, Fin.sum_univ_three]
    simp [ps, ν, dotProduct, Fin.sum_univ_three]; norm_num
  have hyoung : IsYoungsLaw (ps 0) (ps 1) (ps 2) (Real.pi / 3) := by
    rw [isYoungsLaw_iff, Real.cos_pi_div_three]; simp [ps]; norm_num
  let T : (Fin 3 → ℝ) → ℝ := fun y ↦ y 0 + 1
  let vL : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ 0
  let x₀ : Fin 3 → ℝ := 0
  have hT_diff : DifferentiableAt ℝ T x₀ := by
    rw [show T = fun y ↦ (fun z : Fin 3 → ℝ ↦ z 0) y + 1 from rfl]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).differentiableAt).add
      (differentiableAt_const 1)
  have hT0 : T x₀ = 1 := by simp [T, x₀]
  have hgrad_inv : ambientGrad (fun y ↦ (T y)⁻¹) x₀ = ![-1, 0, 0] := by
    have hfdT : fderiv ℝ T x₀ = ContinuousLinearMap.proj (R := ℝ) 0 := by
      have hproj0 : (fun y : Fin 3 → ℝ ↦ y 0) = ContinuousLinearMap.proj (R := ℝ) 0 := rfl
      rw [show T = fun y ↦ (fun z : Fin 3 → ℝ ↦ z 0) y + 1 from rfl, fderiv_add_const, hproj0,
        ContinuousLinearMap.fderiv]
    rw [ambientGrad_inv hT_diff (by rw [hT0]; exact one_ne_zero), hT0, one_pow, inv_one]
    ext i; fin_cases i <;> simp [ambientGrad_apply, hfdT]
  have hbulk_pos : 0 < bulkEntropyProductionExpr (fourierBulkHeatFlux 1 T)
      (liquidNewtonianStress 0 1 (T x₀) vL x₀) vL T x₀ := by
    have hdiv : ambientDivVec vL x₀ = 0 := by
      rw [ambientDivVec_def, ambientJacobian_const, trace_zero]
    rw [bulkEntropyProductionExpr_def, fourierBulkHeatFlux_eq_smul_ambientGrad_inv 1 hT_diff
        (by rw [hT0]; exact one_ne_zero),
      bulkTracelessStress_liquidNewtonianStress_of_div_eq_zero 0 1 (T x₀) hdiv,
      one_smul, hgrad_inv]
    simp [vL, symmGradVec_def, dotProduct, Fin.sum_univ_three]
  have hs_pos : 0 < liquidInterfaceEntropyProductionSource planeNormal (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ surfaceViscousStressDeviatoric ![0, 0, 1] 0 0 1 (fun _ ↦ 0) x₀)
      (fun _ ↦ fourierSurfaceHeatFlux 1 ![0, 0, 1] T x₀) (fun _ ↦ 0) (fun _ ↦ 0) 0 1 0 0 0
      0 0 (liquidNewtonianStress 0 1 (T x₀) vL x₀) 0 T x₀ := by
    have hSG_τ : scalarTangentialGrad (planeNormal x₀) (fun y ↦ (T y)⁻¹) x₀ = ![-1, 0, 0] := by
      rw [scalarTangentialGrad_def, tangentProj_planeNormal, hgrad_inv]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
    rw [liquidInterfaceEntropyProductionSource_def, planeNormal_def,
      fourierSurfaceHeatFlux_eq_smul_scalarTangentialGrad_inv 1 ![0, 0, 1] hT_diff
        (by rw [hT0]; exact one_ne_zero)]
    have hp : planeNormal x₀ = ![0, 0, 1] := planeNormal_def x₀
    rw [← hp, hSG_τ]
    simp [vL, liquidNewtonianStress_def, symmGradVec_def, surfaceViscousStressDeviatoric_def,
      surfaceSymmGrad_def, surfaceTracelessStress_def, vecSurfaceDiv_def, dirVecSurfaceGrad_def,
      meanCurvature_planeNormal_eq_zero, dotProduct, Fin.sum_univ_three, hp]
  refine ⟨n, ν, ps, Real.pi / 3, planeNormal, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ fourierSurfaceHeatFlux 1 ![0, 0, 1] T x₀,
    fun _ ↦ surfaceViscousStressDeviatoric ![0, 0, 1] 0 0 1 (fun _ ↦ 0) x₀,
    fun _ ↦ 0, fun _ ↦ 0, T, vL, x₀, by positivity, by linarith [Real.pi_pos],
    fun i ↦ by fin_cases i <;> simp [ps],
    fun _ ↦ by rw [isUnitNormal_def]; simp [n, dotProduct, Fin.sum_univ_three],
    htang, hν01, hν12, hproj, hyoung, by rw [hT0]; exact one_pos, hbulk_pos, hs_pos⟩

end FurtherConstitutiveAndContactLine

end Papers.arxiv_2112_12406

end
