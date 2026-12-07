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


public import Papers.arxiv_2112_12406.MomentumLaws
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Three-Phase Energy Conservation Laws and Kinetic/Internal Reductions

Strong bulk, gas-phase, interfacial, and contact-line total and internal energy equations, bulk and
interfacial kinetic energy subtraction theorems, and contact-line Galilean energy equivalence for
Shikhmurzaev's contact-line model (`arXiv:2112.12406v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_12406.bulkTotalEnergyResidual`,
  `Papers.arxiv_2112_12406.IsGasEnergyBalance`,
  `Papers.arxiv_2112_12406.liquidInterfaceTotalEnergyResidual`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceTotalEnergyResidual`,
  `Papers.arxiv_2112_12406.contactLineTotalEnergyResidual`,
  `Papers.arxiv_2112_12406.bulkInternalEnergyGenResidual`,
  `Papers.arxiv_2112_12406.liquidInterfaceInternalEnergyResidual`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceInternalEnergyResidual`,
  `Papers.arxiv_2112_12406.contactLineInternalEnergyResidual`: strong total and internal energy
  residuals across bulk phases, liquid-adjacent and gas-solid interfaces, and contact line.
* `Papers.arxiv_2112_12406.bulkKineticEnergy_of_momentum`,
  `Papers.arxiv_2112_12406.bulkInternalEnergyGenResidual_of_totalEnergy`,
  `Papers.arxiv_2112_12406.surface_convective_kinetic_identity`,
  `Papers.arxiv_2112_12406.normalTimeDeriv_kinetic_eq`,
  `Papers.arxiv_2112_12406.surfaceKineticEnergy_eq_of_mass_momentum`,
  `Papers.arxiv_2112_12406.liquidInterfaceInternalEnergyResidual_of_totalEnergy`,
  `Papers.arxiv_2112_12406.gasSolidSurfaceKineticEnergy_eq_of_mass_momentum`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceInternalEnergyResidual_of_totalEnergy`,
  `Papers.arxiv_2112_12406.contactLineTotalEnergyResidual_iff_internalEnergy`: kinetic energy
  balances, kinetic subtraction derivations, and contact-line Galilean internal energy equivalence.
* `Papers.arxiv_2112_12406.exists_nonvacuous_bulkKineticAndInternalEnergy`,
  `Papers.arxiv_2112_12406.exists_nonvacuous_contactLineGalileanAndSharpness`: non-vacuous shear
  and moving contact-line energy witnesses plus sharpness when contact-line momentum balance fails.

## Source correspondence

* `Revision_new.tex`, Section 2.2.3 (`(2.26)`–`(2.34)`, lines 409–502).

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Metric Set TangentialCalculus
open scoped ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2112_12406

private def matrixEntryCLM_en (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j)

private lemma matrix_eq_sum_single_en (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    A = fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3, A y i j • Matrix.single i j (1 : ℝ) := by
  funext y; ext a b; rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma differentiableAt_matrix_en {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ}
    (hA : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ A y i j) x) : DifferentiableAt ℝ A x := by
  rw [matrix_eq_sum_single_en A]
  exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hA i j).smul_const _

private lemma differentiableAt_vecMulVec_en {a b : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun y ↦ Matrix.vecMulVec (a y) (b y)) x :=
  differentiableAt_matrix_en fun i j ↦
    (differentiableAt_pi.mp ha i).fun_mul (differentiableAt_pi.mp hb j)

private lemma differentiableAt_matrix_mulVec_en {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hA : DifferentiableAt ℝ A x)
    (hv : DifferentiableAt ℝ v x) : DifferentiableAt ℝ (fun y ↦ A y *ᵥ v y) x :=
  differentiableAt_pi.mpr fun i ↦ by
    change DifferentiableAt ℝ (fun y ↦ ∑ j ∈ Finset.univ, matrixEntryCLM_en i j (A y) * v y j) x
    exact DifferentiableAt.fun_sum fun j _ ↦
      ((matrixEntryCLM_en i j).differentiableAt.comp x hA).fun_mul (differentiableAt_pi.mp hv j)

private lemma ambientDivTensor_const_en (C : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ambientDivTensor (fun _ ↦ C) x = 0 := by ext i; simp [ambientDivTensor_apply]

/-! ### 1. Total Energy, Kinetic Energy, Internal Energy, and Galilean Equivalence -/

section EnergyEquations

/-- Strong bulk total energy residual `ρ ∂_t e + div_x (ρ e v - S v + J_q)`. -/
def bulkTotalEnergyResidual (ρ dte : ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ)
    (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : ℝ :=
  ρ * dte + ambientDivVec
    (fun y ↦ bulkEnergyFlux ρ (specificTotalEnergy (v y) (u y)) (v y) (S y) (Jq y)) x

theorem bulkTotalEnergyResidual_def (ρ dte : ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (u : (Fin 3 → ℝ) → ℝ) (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : bulkTotalEnergyResidual ρ dte v u S Jq x =
      ρ * dte + ambientDivVec
        (fun y ↦ bulkEnergyFlux ρ (specificTotalEnergy (v y) (u y)) (v y) (S y) (Jq y)) x := by rfl

@[simp, grind =] theorem bulkTotalEnergyResidual_apply (ρ dte : ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (u : (Fin 3 → ℝ) → ℝ) (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : bulkTotalEnergyResidual ρ dte v u S Jq x =
      ρ * dte + ambientDivVec
        (fun y ↦ bulkEnergyFlux ρ (specificTotalEnergy (v y) (u y)) (v y) (S y) (Jq y)) x := by rfl

/-- Strong general-flux bulk internal energy residual
`ρ ∂_t u + div_x (ρ u v + J_q) - ⟪S, ∇_x v⟫_ℝ`. -/
def bulkInternalEnergyGenResidual (ρ dtu : ℝ) (u : (Fin 3 → ℝ) → ℝ)
    (v Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  ρ * dtu + ambientDivVec (fun y ↦ (ρ * u y) • v y + Jq y) x - ⟪S x, ambientJacobian v x⟫_ℝ

theorem bulkInternalEnergyGenResidual_def (ρ dtu : ℝ) (u : (Fin 3 → ℝ) → ℝ)
    (v Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : bulkInternalEnergyGenResidual ρ dtu u v Jq S x =
      ρ * dtu + ambientDivVec (fun y ↦ (ρ * u y) • v y + Jq y) x - ⟪S x, ambientJacobian v x⟫_ℝ :=
  by rfl

@[simp, grind =] theorem bulkInternalEnergyGenResidual_apply (ρ dtu : ℝ) (u : (Fin 3 → ℝ) → ℝ)
    (v Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : bulkInternalEnergyGenResidual ρ dtu u v Jq S x =
      ρ * dtu + ambientDivVec (fun y ↦ (ρ * u y) • v y + Jq y) x - ⟪S x, ambientJacobian v x⟫_ℝ :=
  by rfl

/-- Zero-density gas-phase energy balance `div_x J_q^G = div_x (S^G v^G)` on `ΩG`. -/
def IsGasEnergyBalance (vG JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (ΩG : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ ΩG, ambientDivVec JqG x = ambientDivVec (fun y ↦ SG y *ᵥ vG y) x

theorem isGasEnergyBalance_def (vG JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (ΩG : Set (Fin 3 → ℝ)) :
    IsGasEnergyBalance vG JqG SG ΩG ↔
      ∀ x ∈ ΩG, ambientDivVec JqG x = ambientDivVec (fun y ↦ SG y *ᵥ vG y) x := Iff.rfl

@[simp, grind =] theorem isGasEnergyBalance_iff (vG JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (ΩG : Set (Fin 3 → ℝ)) :
    IsGasEnergyBalance vG JqG SG ΩG ↔
      ∀ x ∈ ΩG, ambientDivVec JqG x = ambientDivVec (fun y ↦ SG y *ᵥ vG y) x := Iff.rfl

/-- Equivalence between `IsGasEnergyBalance` and `div_x (gasEnergyFlux) = 0` on `ΩG`. -/
theorem isGasEnergyBalance_iff_ambientDivVec_gasEnergyFlux
    {vG JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {ΩG : Set (Fin 3 → ℝ)} (hv : ∀ x ∈ ΩG, DifferentiableAt ℝ vG x)
    (hSG : ∀ x ∈ ΩG, DifferentiableAt ℝ SG x) (hJq : ∀ x ∈ ΩG, DifferentiableAt ℝ JqG x) :
    IsGasEnergyBalance vG JqG SG ΩG ↔
      ∀ x ∈ ΩG, ambientDivVec (fun y ↦ gasEnergyFlux (vG y) (SG y) (JqG y)) x = 0 := by
  have hfl : (fun y ↦ gasEnergyFlux (vG y) (SG y) (JqG y)) = fun y ↦ JqG y - SG y *ᵥ vG y :=
    funext fun y ↦ by rw [gasEnergyFlux_def, neg_add_eq_sub]
  constructor <;> intro h x hx
  · rw [hfl, ambientDivVec_sub (hJq x hx) (differentiableAt_matrix_mulVec_en (hSG x hx) (hv x hx)),
      h x hx, sub_self]
  · have hx0 := h x hx
    rw [hfl, ambientDivVec_sub (hJq x hx) (differentiableAt_matrix_mulVec_en (hSG x hx) (hv x hx))]
      at hx0; exact sub_eq_zero.mp hx0

/-- Under `IsGasMomentumBalance SG ΩG` and `(SG y)ᵀ = SG y`, `IsGasEnergyBalance` reduces to
`div_x J_q^G = ⟪S^G, ∇_x v^G⟫_ℝ`. -/
theorem isGasEnergyBalance_iff_frobenius_of_momentum
    {vG JqG : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {ΩG : Set (Fin 3 → ℝ)} (hmom : IsGasMomentumBalance SG ΩG) (hsymm : ∀ y, (SG y)ᵀ = SG y)
    (hv : ∀ x ∈ ΩG, DifferentiableAt ℝ vG x) (hSG : ∀ x ∈ ΩG, DifferentiableAt ℝ SG x) :
    IsGasEnergyBalance vG JqG SG ΩG ↔
      ∀ x ∈ ΩG, ambientDivVec JqG x = ⟪SG x, ambientJacobian vG x⟫_ℝ := by
  refine forall₂_congr fun x hx ↦ ?_
  rw [ambientDivVec_mulVec_of_isSymm (hSG x hx) (hv x hx) hsymm,
    (isGasMomentumBalance_iff SG ΩG).mp hmom x hx, zero_dotProduct, zero_add]

section LiqEnergyDefs
variable (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (dtSigma : ℝ) (ρs eus : (Fin 3 → ℝ) → ℝ)
  (vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
  (Jqs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (vsn ρL euL vLn : ℝ) (vL vξ : Fin 3 → ℝ)
  (SL Sξ : Matrix (Fin 3) (Fin 3) ℝ) (JqL Jqξ : Fin 3 → ℝ) (x : Fin 3 → ℝ)

/-- Strong interfacial total energy residual on liquid-adjacent interfaces. -/
def liquidInterfaceTotalEnergyResidual : ℝ :=
  dtSigma + TangentialCalculus.vecSurfaceDiv (nField x)
      (fun y ↦ surfaceEnergyFlux (ρs y) (eus y) (vs y) (vτ y) (Ss y) (Jqs y)) x +
    TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn + ρL * euL * (vLn - vsn) -
    dotProduct (SL *ᵥ vL - JqL - Sξ *ᵥ vξ + Jqξ) (nField x)

theorem liquidInterfaceTotalEnergyResidual_def :
    liquidInterfaceTotalEnergyResidual nField dtSigma ρs eus vs vτ Ss Jqs vsn ρL euL vLn
      vL vξ SL Sξ JqL Jqξ x = dtSigma + TangentialCalculus.vecSurfaceDiv (nField x)
        (fun y ↦ surfaceEnergyFlux (ρs y) (eus y) (vs y) (vτ y) (Ss y) (Jqs y)) x +
      TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn + ρL * euL * (vLn - vsn) -
      dotProduct (SL *ᵥ vL - JqL - Sξ *ᵥ vξ + Jqξ) (nField x) := by rfl

@[simp, grind =] theorem liquidInterfaceTotalEnergyResidual_apply :
    liquidInterfaceTotalEnergyResidual nField dtSigma ρs eus vs vτ Ss Jqs vsn ρL euL vLn
      vL vξ SL Sξ JqL Jqξ x = dtSigma + TangentialCalculus.vecSurfaceDiv (nField x)
        (fun y ↦ surfaceEnergyFlux (ρs y) (eus y) (vs y) (vτ y) (Ss y) (Jqs y)) x +
      TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn + ρL * euL * (vLn - vsn) -
      dotProduct (SL *ᵥ vL - JqL - Sξ *ᵥ vξ + Jqξ) (nField x) := by rfl

/-- Strong interfacial internal energy residual on liquid-adjacent interfaces. -/
def liquidInterfaceInternalEnergyResidual : ℝ :=
  dtSigma + TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * eus y) • vτ y + Jqs y) x +
    TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn + ρL * euL * (vLn - vsn) -
    (⟪Ss x, TangentialCalculus.dirVecSurfaceGrad (nField x) vs x⟫_ℝ +
      dotProduct (nField x) (SL *ᵥ (vL - vs x)) - dotProduct (nField x) (Sξ *ᵥ (vξ - vs x)) -
      dotProduct (JqL - Jqξ) (nField x) -
      (2 : ℝ)⁻¹ * ρL * (vLn - vsn) * dotProduct (vL - vs x) (vL - vs x))

theorem liquidInterfaceInternalEnergyResidual_def :
    liquidInterfaceInternalEnergyResidual nField dtSigma ρs eus vs vτ Ss Jqs vsn ρL euL vLn
      vL vξ SL Sξ JqL Jqξ x = dtSigma +
      TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * eus y) • vτ y + Jqs y) x +
      TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn + ρL * euL * (vLn - vsn) -
      (⟪Ss x, TangentialCalculus.dirVecSurfaceGrad (nField x) vs x⟫_ℝ +
        dotProduct (nField x) (SL *ᵥ (vL - vs x)) - dotProduct (nField x) (Sξ *ᵥ (vξ - vs x)) -
        dotProduct (JqL - Jqξ) (nField x) -
        (2 : ℝ)⁻¹ * ρL * (vLn - vsn) * dotProduct (vL - vs x) (vL - vs x)) := by rfl

@[simp, grind =] theorem liquidInterfaceInternalEnergyResidual_apply :
    liquidInterfaceInternalEnergyResidual nField dtSigma ρs eus vs vτ Ss Jqs vsn ρL euL vLn
      vL vξ SL Sξ JqL Jqξ x = dtSigma +
      TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * eus y) • vτ y + Jqs y) x +
      TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn + ρL * euL * (vLn - vsn) -
      (⟪Ss x, TangentialCalculus.dirVecSurfaceGrad (nField x) vs x⟫_ℝ +
        dotProduct (nField x) (SL *ᵥ (vL - vs x)) - dotProduct (nField x) (Sξ *ᵥ (vξ - vs x)) -
        dotProduct (JqL - Jqξ) (nField x) -
        (2 : ℝ)⁻¹ * ρL * (vLn - vsn) * dotProduct (vL - vs x) (vL - vs x)) := by rfl
end LiqEnergyDefs

section GSEnergyDefs
variable (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (dtSigma : ℝ) (ρs eus : (Fin 3 → ℝ) → ℝ)
  (vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
  (Jqs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (vsn : ℝ) (vG vS : Fin 3 → ℝ)
  (SG SS : Matrix (Fin 3) (Fin 3) ℝ) (JqG JqS : Fin 3 → ℝ) (x : Fin 3 → ℝ)

/-- Strong interfacial total energy residual on the gas–solid interface `Σ₃`. -/
def gasSolidInterfaceTotalEnergyResidual : ℝ :=
  dtSigma + TangentialCalculus.vecSurfaceDiv (nField x)
      (fun y ↦ surfaceEnergyFlux (ρs y) (eus y) (vs y) (vτ y) (Ss y) (Jqs y)) x +
    TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn -
    dotProduct (SG *ᵥ vG - JqG - SS *ᵥ vS + JqS) (nField x)

theorem gasSolidInterfaceTotalEnergyResidual_def :
    gasSolidInterfaceTotalEnergyResidual nField dtSigma ρs eus vs vτ Ss Jqs vsn vG vS SG SS
      JqG JqS x = dtSigma + TangentialCalculus.vecSurfaceDiv (nField x)
        (fun y ↦ surfaceEnergyFlux (ρs y) (eus y) (vs y) (vτ y) (Ss y) (Jqs y)) x +
      TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn -
      dotProduct (SG *ᵥ vG - JqG - SS *ᵥ vS + JqS) (nField x) := by rfl

@[simp, grind =] theorem gasSolidInterfaceTotalEnergyResidual_apply :
    gasSolidInterfaceTotalEnergyResidual nField dtSigma ρs eus vs vτ Ss Jqs vsn vG vS SG SS
      JqG JqS x = dtSigma + TangentialCalculus.vecSurfaceDiv (nField x)
        (fun y ↦ surfaceEnergyFlux (ρs y) (eus y) (vs y) (vτ y) (Ss y) (Jqs y)) x +
      TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn -
      dotProduct (SG *ᵥ vG - JqG - SS *ᵥ vS + JqS) (nField x) := by rfl

/-- `gasSolidInterfaceTotalEnergyResidual` equals `liquidInterfaceTotalEnergyResidual` at
`ρL = 0`. -/
theorem gasSolidInterfaceTotalEnergyResidual_eq_liquidInterfaceTotalEnergyResidual_zero
    (eL vLn : ℝ) : gasSolidInterfaceTotalEnergyResidual nField dtSigma ρs eus vs vτ Ss Jqs vsn
      vG vS SG SS JqG JqS x = liquidInterfaceTotalEnergyResidual nField dtSigma ρs eus vs vτ Ss
      Jqs vsn 0 eL vLn vG vS SG SS JqG JqS x := by
  rw [gasSolidInterfaceTotalEnergyResidual_def, liquidInterfaceTotalEnergyResidual_def]
  simp only [zero_mul, add_zero]

/-- Strong interfacial internal energy residual on the gas–solid interface `Σ₃`. -/
def gasSolidInterfaceInternalEnergyResidual : ℝ :=
  dtSigma + TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * eus y) • vτ y + Jqs y) x +
    TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn -
    (⟪Ss x, TangentialCalculus.dirVecSurfaceGrad (nField x) vs x⟫_ℝ +
      dotProduct (nField x) (SG *ᵥ (vG - vs x)) - dotProduct (nField x) (SS *ᵥ (vS - vs x)) -
      dotProduct (JqG - JqS) (nField x))

theorem gasSolidInterfaceInternalEnergyResidual_def :
    gasSolidInterfaceInternalEnergyResidual nField dtSigma ρs eus vs vτ Ss Jqs vsn vG vS SG SS
      JqG JqS x = dtSigma +
      TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * eus y) • vτ y + Jqs y) x +
      TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn -
      (⟪Ss x, TangentialCalculus.dirVecSurfaceGrad (nField x) vs x⟫_ℝ +
        dotProduct (nField x) (SG *ᵥ (vG - vs x)) - dotProduct (nField x) (SS *ᵥ (vS - vs x)) -
        dotProduct (JqG - JqS) (nField x)) := by rfl

@[simp, grind =] theorem gasSolidInterfaceInternalEnergyResidual_apply :
    gasSolidInterfaceInternalEnergyResidual nField dtSigma ρs eus vs vτ Ss Jqs vsn vG vS SG SS
      JqG JqS x = dtSigma +
      TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ (ρs y * eus y) • vτ y + Jqs y) x +
      TangentialCalculus.meanCurvature nField x * ρs x * eus x * vsn -
      (⟪Ss x, TangentialCalculus.dirVecSurfaceGrad (nField x) vs x⟫_ℝ +
        dotProduct (nField x) (SG *ᵥ (vG - vs x)) - dotProduct (nField x) (SS *ᵥ (vS - vs x)) -
        dotProduct (JqG - JqS) (nField x)) := by rfl

/-- `gasSolidInterfaceInternalEnergyResidual` equals `liquidInterfaceInternalEnergyResidual` at
`ρL = 0`. -/
theorem gasSolidInterfaceInternalEnergyResidual_eq_liquidInterfaceInternalEnergyResidual_zero
    (uL vLn : ℝ) : gasSolidInterfaceInternalEnergyResidual nField dtSigma ρs eus vs vτ Ss Jqs vsn
      vG vS SG SS JqG JqS x = liquidInterfaceInternalEnergyResidual nField dtSigma ρs eus vs vτ Ss
      Jqs vsn 0 uL vLn vG vS SG SS JqG JqS x := by
  rw [gasSolidInterfaceInternalEnergyResidual_def, liquidInterfaceInternalEnergyResidual_def]
  simp only [zero_mul, mul_zero, add_zero, sub_zero]
end GSEnergyDefs

section ContactLineEnergyDefs
variable (ρs eus : Fin 3 → ℝ) (vs vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ)
  (Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (Jqs ν : Fin 3 → Fin 3 → ℝ)

/-- Strong contact-line total energy residual. -/
def contactLineTotalEnergyResidual : ℝ :=
  ∑ i : Fin 3,
    (ρs i * eus i * dotProduct (vτ i - vc) (ν i) + dotProduct (-(Ss i *ᵥ vs i) + Jqs i) (ν i))

theorem contactLineTotalEnergyResidual_def :
    contactLineTotalEnergyResidual ρs eus vs vτ vc Ss Jqs ν = ∑ i : Fin 3,
      (ρs i * eus i * dotProduct (vτ i - vc) (ν i) + dotProduct (-(Ss i *ᵥ vs i) + Jqs i) (ν i)) :=
  by rfl

@[simp, grind =] theorem contactLineTotalEnergyResidual_apply :
    contactLineTotalEnergyResidual ρs eus vs vτ vc Ss Jqs ν = ∑ i : Fin 3,
      (ρs i * eus i * dotProduct (vτ i - vc) (ν i) + dotProduct (-(Ss i *ᵥ vs i) + Jqs i) (ν i)) :=
  by rfl

/-- Strong contact-line internal energy residual in the moving contact-line frame. -/
def contactLineInternalEnergyResidual : ℝ :=
  ∑ i : Fin 3, dotProduct ((ρs i * (eus i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc))) •
    (vτ i - vc) - Ss i *ᵥ (vτ i - vc) + Jqs i) (ν i)

theorem contactLineInternalEnergyResidual_def :
    contactLineInternalEnergyResidual ρs eus vs vτ vc Ss Jqs ν =
      ∑ i : Fin 3, dotProduct ((ρs i * (eus i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc))) •
        (vτ i - vc) - Ss i *ᵥ (vτ i - vc) + Jqs i) (ν i) := by rfl

@[simp, grind =] theorem contactLineInternalEnergyResidual_apply :
    contactLineInternalEnergyResidual ρs eus vs vτ vc Ss Jqs ν =
      ∑ i : Fin 3, dotProduct ((ρs i * (eus i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc))) •
        (vτ i - vc) - Ss i *ᵥ (vτ i - vc) + Jqs i) (ν i) := by rfl
end ContactLineEnergyDefs

/-! ### Kinetic and Internal Energy Reductions -/

private lemma hasDerivAt_half_dotProduct_self {w : ℝ → (Fin 3 → ℝ)} {t : ℝ}
    (hw : DifferentiableAt ℝ w t) :
    HasDerivAt (fun s ↦ (2 : ℝ)⁻¹ * dotProduct (w s) (w s)) (dotProduct (w t) (deriv w t)) t := by
  have hcoord (i : Fin 3) : HasDerivAt (fun s ↦ w s i) ((deriv w t) i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hw.hasDerivAt
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 3, w s i * w s i)
      (∑ i : Fin 3, (deriv w t i * w t i + w t i * deriv w t i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hcoord i).mul (hcoord i)
  exact (hsum.const_mul (2 : ℝ)⁻¹).congr_deriv (by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma differentiableAt_half_dotProduct_self {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ (2 : ℝ)⁻¹ * dotProduct (v y) (v y)) x :=
  (DifferentiableAt.fun_sum fun i _ ↦
    (differentiableAt_pi.mp hv i).fun_mul (differentiableAt_pi.mp hv i)).const_mul _

private lemma ambientGrad_half_dotProduct_self {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hv : DifferentiableAt ℝ v x) :
    ambientGrad (fun y ↦ (2 : ℝ)⁻¹ * dotProduct (v y) (v y)) x =
      (ambientJacobian v x)ᵀ *ᵥ v x := by
  have hvi (i : Fin 3) := differentiableAt_pi.mp hv i
  ext j; rw [show (fun y ↦ (2 : ℝ)⁻¹ * dotProduct (v y) (v y)) =
      fun y ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 3, v y i * v y i from rfl,
    ambientGrad_smul (2 : ℝ)⁻¹ (DifferentiableAt.fun_sum fun i _ ↦ (hvi i).fun_mul (hvi i)),
    ambientGrad_sum Finset.univ (fun i _ ↦ (hvi i).fun_mul (hvi i))]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ambientGrad_mul (hvi _) (hvi _),
    Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply, ambientJacobian_apply,
    ambientGrad_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma ambientDivVec_half_dotProduct_smul (ρ : ℝ) {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hv : DifferentiableAt ℝ v x) :
    ambientDivVec (fun y ↦ (ρ * ((2 : ℝ)⁻¹ * dotProduct (v y) (v y))) • v y) x =
      ρ * ((2 : ℝ)⁻¹ * dotProduct (v x) (v x)) * ambientDivVec v x +
        ρ * dotProduct (v x) (convectiveDerivVec v x) := by
  rw [ambientDivVec_smul ((differentiableAt_half_dotProduct_self hv).const_mul ρ) hv,
    ambientGrad_smul ρ (differentiableAt_half_dotProduct_self hv),
    ambientGrad_half_dotProduct_self hv, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
    ← mulVec_transpose, transpose_transpose, ← convectiveDerivVec_def,
    dotProduct_comm (convectiveDerivVec v x) (v x)]

/-- **Bulk Kinetic Energy Balance** (line 432): for an incompressible differentiable flow `vt`
with differentiable stress `S`, vanishing of `bulkMomentumResidual` yields
`ρ ∂_t ((1/2)|v|²) + div_x ((ρ (1/2)|v|²) v) = v ⬝ᵥ div_x S`. -/
theorem bulkKineticEnergy_of_momentum {ρ t : ℝ} {vt : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)}
    {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hvt_t : DifferentiableAt ℝ (vt x) t) (hvt_x : DifferentiableAt ℝ (fun y ↦ vt y t) x)
    (hS : DifferentiableAt ℝ S x) (hdiv : ambientDivVec (fun y ↦ vt y t) x = 0)
    (hmom : bulkMomentumResidual ρ (deriv (vt x) t) (fun y ↦ vt y t) S x = 0) :
    ρ * deriv (fun s ↦ (2 : ℝ)⁻¹ * dotProduct (vt x s) (vt x s)) t +
        ambientDivVec (fun y ↦ (ρ * ((2 : ℝ)⁻¹ * dotProduct (vt y t) (vt y t))) • vt y t) x =
      dotProduct (vt x t) (ambientDivTensor S x) := by
  rw [(hasDerivAt_half_dotProduct_self hvt_t).deriv, ambientDivVec_half_dotProduct_smul ρ hvt_x,
    hdiv, mul_zero, zero_add]
  have hmom' := congrArg (dotProduct (vt x t)) hmom
  rw [bulkMomentumResidual_of_div_eq_zero hvt_x hS hdiv, dotProduct_sub, dotProduct_smul,
    dotProduct_add, smul_eq_mul, dotProduct_zero] at hmom'; linarith

/-- Pointwise decomposition relating bulk total energy, momentum, and internal energy residuals. -/
theorem bulkTotalEnergyResidual_eq_dotProduct_momentum_add_internalEnergy
    {ρ t : ℝ} {vt : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {ut : (Fin 3 → ℝ) → ℝ → ℝ}
    {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hvt_t : DifferentiableAt ℝ (vt x) t) (hut_t : DifferentiableAt ℝ (ut x) t)
    (hvt_x : DifferentiableAt ℝ (fun y ↦ vt y t) x) (hut_x : DifferentiableAt ℝ (fun y ↦ ut y t) x)
    (hS : DifferentiableAt ℝ S x) (hJq : DifferentiableAt ℝ Jq x)
    (hdiv : ambientDivVec (fun y ↦ vt y t) x = 0) (hsymm : ∀ y, (S y)ᵀ = S y) :
    bulkTotalEnergyResidual ρ (deriv (fun s ↦ specificTotalEnergy (vt x s) (ut x s)) t)
        (fun y ↦ vt y t) (fun y ↦ ut y t) S Jq x =
      dotProduct (vt x t) (bulkMomentumResidual ρ (deriv (vt x) t) (fun y ↦ vt y t) S x) +
        bulkInternalEnergyGenResidual ρ (deriv (ut x) t) (fun y ↦ ut y t) (fun y ↦ vt y t) Jq S
          x := by
  have hd_e : deriv (fun s ↦ specificTotalEnergy (vt x s) (ut x s)) t =
      dotProduct (vt x t) (deriv (vt x) t) + deriv (ut x) t := by
    rw [show (fun s ↦ specificTotalEnergy (vt x s) (ut x s)) =
        fun s ↦ (2 : ℝ)⁻¹ * dotProduct (vt x s) (vt x s) + ut x s from
      funext fun s ↦ specificTotalEnergy_def _ _]
    exact ((hasDerivAt_half_dotProduct_self hvt_t).fun_add hut_t.hasDerivAt).deriv
  have hk_x := ((differentiableAt_half_dotProduct_self hvt_x).const_mul ρ).fun_smul hvt_x
  have hu_x := ((hut_x.const_mul ρ).fun_smul hvt_x).fun_add hJq
  rw [bulkTotalEnergyResidual_def, hd_e, show (fun y ↦ bulkEnergyFlux ρ
        (specificTotalEnergy (vt y t) (ut y t)) (vt y t) (S y) (Jq y)) =
      fun y ↦ ((ρ * ((2 : ℝ)⁻¹ * dotProduct (vt y t) (vt y t))) • vt y t +
        ((ρ * ut y t) • vt y t + Jq y)) - S y *ᵥ vt y t from
    funext fun y ↦ by simp only [bulkEnergyFlux_def, specificTotalEnergy_def]; ext i; simp; ring,
    ambientDivVec_sub (hk_x.fun_add hu_x) (differentiableAt_matrix_mulVec_en hS hvt_x),
    ambientDivVec_add hk_x hu_x, ambientDivVec_half_dotProduct_smul ρ hvt_x, hdiv, mul_zero,
    zero_add, ambientDivVec_mulVec_of_isSymm hS hvt_x hsymm,
    bulkMomentumResidual_of_div_eq_zero hvt_x hS hdiv, bulkInternalEnergyGenResidual_def,
    dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul,
    dotProduct_comm (ambientDivTensor S x) (vt x t)]; ring

/-- **Bulk Internal Energy Balance**: subtracting the kinetic energy balance from
`bulkTotalEnergyResidual = 0` yields `bulkInternalEnergyGenResidual = 0`. -/
theorem bulkInternalEnergyGenResidual_of_totalEnergy
    {ρ t : ℝ} {vt : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {ut : (Fin 3 → ℝ) → ℝ → ℝ}
    {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hvt_t : DifferentiableAt ℝ (vt x) t) (hut_t : DifferentiableAt ℝ (ut x) t)
    (hvt_x : DifferentiableAt ℝ (fun y ↦ vt y t) x) (hut_x : DifferentiableAt ℝ (fun y ↦ ut y t) x)
    (hS : DifferentiableAt ℝ S x) (hJq : DifferentiableAt ℝ Jq x)
    (hdiv : ambientDivVec (fun y ↦ vt y t) x = 0) (hsymm : ∀ y, (S y)ᵀ = S y)
    (hmom : bulkMomentumResidual ρ (deriv (vt x) t) (fun y ↦ vt y t) S x = 0)
    (htot : bulkTotalEnergyResidual ρ (deriv (fun s ↦ specificTotalEnergy (vt x s) (ut x s)) t)
      (fun y ↦ vt y t) (fun y ↦ ut y t) S Jq x = 0) :
    bulkInternalEnergyGenResidual ρ (deriv (ut x) t) (fun y ↦ ut y t) (fun y ↦ vt y t) Jq S x =
      0 := by
  have hdecomp := bulkTotalEnergyResidual_eq_dotProduct_momentum_add_internalEnergy
    (ρ := ρ) hvt_t hut_t hvt_x hut_x hS hJq hdiv hsymm
  rw [htot, hmom, dotProduct_zero, zero_add] at hdecomp; exact hdecomp.symm

/-- **Surface Convective Kinetic Identity** (lines 449–453):
`-(1/2)|v^s|² div_Σ(ρ^s v_τ) + v^s ⬝ᵥ div_Σ(ρ^s v^s ⊗ v_τ) = div_Σ(ρ^s ((1/2)|v^s|²) v_τ)`. -/
theorem surface_convective_kinetic_identity {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρs : (Fin 3 → ℝ) → ℝ} {vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hρs : DifferentiableAt ℝ ρs x) (hvs : DifferentiableAt ℝ vs x)
    (hvτ : DifferentiableAt ℝ vτ x) :
    -(2 : ℝ)⁻¹ * dotProduct (vs x) (vs x) *
          TangentialCalculus.vecSurfaceDiv (nField x) (fun y ↦ ρs y • vτ y) x +
        dotProduct (vs x) (TangentialCalculus.tensorSurfaceDiv (nField x)
            (fun y ↦ ρs y • Matrix.vecMulVec (vs y) (vτ y)) x) =
      TangentialCalculus.vecSurfaceDiv (nField x)
        (fun y ↦ (ρs y * ((2 : ℝ)⁻¹ * dotProduct (vs y) (vs y))) • vτ y) x := by
  have hρvτ : DifferentiableAt ℝ (fun y ↦ ρs y • vτ y) x := hρs.smul hvτ
  have hgrad_k : TangentialCalculus.scalarTangentialGrad (nField x)
      (fun y ↦ (2 : ℝ)⁻¹ * dotProduct (vs y) (vs y)) x =
      (TangentialCalculus.dirVecSurfaceGrad (nField x) vs x)ᵀ *ᵥ vs x := by
    rw [TangentialCalculus.scalarTangentialGrad_def, ambientGrad_half_dotProduct_self hvs,
      TangentialCalculus.dirVecSurfaceGrad_def, Matrix.transpose_mul,
      TangentialCalculus.transpose_tangentProj, mulVec_mulVec]
  rw [show (fun y ↦ ρs y • Matrix.vecMulVec (vs y) (vτ y)) =
      fun y ↦ Matrix.vecMulVec (vs y) (ρs y • vτ y) from
    funext fun y ↦ by ext i j; simp [Matrix.vecMulVec_apply]; ring,
    TangentialCalculus.tensorSurfaceDiv_vecMulVec (nField x) hvs hρvτ,
    show (fun y ↦ (ρs y * ((2 : ℝ)⁻¹ * dotProduct (vs y) (vs y))) • vτ y) =
      fun y ↦ ((2 : ℝ)⁻¹ * dotProduct (vs y) (vs y)) • (ρs y • vτ y) from
    funext fun y ↦ by rw [mul_comm, mul_smul],
    TangentialCalculus.vecSurfaceDiv_scalar_mul (nField x)
      (differentiableAt_half_dotProduct_self hvs) hρvτ,
    hgrad_k, dotProduct_add, dotProduct_smul, smul_eq_mul]
  conv_rhs => rw [mulVec_transpose, ← dotProduct_mulVec]
  ring

/-- **Normal-Time-Derivative Kinetic Identity**: along a surface trajectory `t ↦ σ t`,
`∂_t^Σ (ρ^s (1/2)|v^s|²) = v^s ⬝ᵥ ∂_t^Σ (ρ^s v^s) - (1/2)|v^s|² ∂_t^Σ ρ^s`. -/
theorem normalTimeDeriv_kinetic_eq {σ : ℝ → (Fin 3 → ℝ)} {ρs : (Fin 3 → ℝ) → ℝ → ℝ}
    {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {t₀ : ℝ}
    (hρs : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hvs : DifferentiableAt ℝ (fun t ↦ vs (σ t) t) t₀) :
    deriv (fun t ↦ ρs (σ t) t * ((2 : ℝ)⁻¹ * dotProduct (vs (σ t) t) (vs (σ t) t))) t₀ =
      dotProduct (vs (σ t₀) t₀) (deriv (fun t ↦ ρs (σ t) t • vs (σ t) t) t₀) -
        (2 : ℝ)⁻¹ * dotProduct (vs (σ t₀) t₀) (vs (σ t₀) t₀) * deriv (fun t ↦ ρs (σ t) t) t₀ := by
  rw [(hρs.hasDerivAt.fun_mul (hasDerivAt_half_dotProduct_self hvs)).deriv,
    (hρs.hasDerivAt.fun_smul hvs.hasDerivAt).deriv, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma normalTimeDeriv_totalEnergy_eq {σ : ℝ → (Fin 3 → ℝ)}
    {ρs us : (Fin 3 → ℝ) → ℝ → ℝ} {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {t₀ : ℝ}
    (hρs : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hvs : DifferentiableAt ℝ (fun t ↦ vs (σ t) t) t₀)
    (hus : DifferentiableAt ℝ (fun t ↦ us (σ t) t) t₀) :
    deriv (fun t ↦ ρs (σ t) t * specificTotalEnergy (vs (σ t) t) (us (σ t) t)) t₀ =
      deriv (fun t ↦ ρs (σ t) t * ((2 : ℝ)⁻¹ * dotProduct (vs (σ t) t) (vs (σ t) t))) t₀ +
        deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀ := by
  rw [show (fun t ↦ ρs (σ t) t * specificTotalEnergy (vs (σ t) t) (us (σ t) t)) =
      fun t ↦ ρs (σ t) t * ((2 : ℝ)⁻¹ * dotProduct (vs (σ t) t) (vs (σ t) t)) +
        ρs (σ t) t * us (σ t) t from funext fun t ↦ by rw [specificTotalEnergy_def, mul_add],
    deriv_fun_add (hρs.fun_mul (hasDerivAt_half_dotProduct_self hvs).differentiableAt)
      (hρs.fun_mul hus)]

private lemma dotProduct_liquidInterfaceMomentum_sub_kinetic
    {σ : ℝ → (Fin 3 → ℝ)} {nField vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs : (Fin 3 → ℝ) → ℝ → ℝ}
    {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {vsn ρL vLn : ℝ} {vL : Fin 3 → ℝ} {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (hρs_t : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hvs_t : DifferentiableAt ℝ (fun t ↦ vs (σ t) t) t₀)
    (hρs_x : DifferentiableAt ℝ (fun y ↦ ρs y t₀) (σ t₀))
    (hvs_x : DifferentiableAt ℝ (fun y ↦ vs y t₀) (σ t₀))
    (hvτ_x : DifferentiableAt ℝ vτ (σ t₀)) (hSs_x : DifferentiableAt ℝ Ss (σ t₀))
    (hSL : SLᵀ = SL) (hSξ : Sξᵀ = Sξ) :
    dotProduct (vs (σ t₀) t₀) (liquidInterfaceMomentumResidual nField
          (deriv (fun t ↦ ρs (σ t) t • vs (σ t) t) t₀) (fun y ↦ ρs y t₀) (fun y ↦ vs y t₀)
          vτ Ss vsn ρL vLn vL SL Sξ (σ t₀)) -
        ((2 : ℝ)⁻¹ * dotProduct (vs (σ t₀) t₀) (vs (σ t₀) t₀)) *
          surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀) (fun y ↦ ρs y t₀) vτ vsn
            ρL vLn (σ t₀) =
      deriv (fun t ↦ ρs (σ t) t * ((2 : ℝ)⁻¹ * dotProduct (vs (σ t) t) (vs (σ t) t))) t₀ +
        TangentialCalculus.vecSurfaceDiv (nField (σ t₀))
          (fun y ↦ (ρs y t₀ * ((2 : ℝ)⁻¹ * dotProduct (vs y t₀) (vs y t₀))) • vτ y) (σ t₀) -
        dotProduct (vs (σ t₀) t₀) (TangentialCalculus.tensorSurfaceDiv (nField (σ t₀)) Ss (σ t₀)) +
        TangentialCalculus.meanCurvature nField (σ t₀) * ρs (σ t₀) t₀ * vsn *
          ((2 : ℝ)⁻¹ * dotProduct (vs (σ t₀) t₀) (vs (σ t₀) t₀)) +
        ρL * dotProduct (vs (σ t₀) t₀) (vL - (2 : ℝ)⁻¹ • vs (σ t₀) t₀) * (vLn - vsn) -
        dotProduct (nField (σ t₀)) ((SL - Sξ) *ᵥ vs (σ t₀) t₀) := by
  have hkin_t := normalTimeDeriv_kinetic_eq hρs_t hvs_t
  have hkin_x := surface_convective_kinetic_identity (nField := nField) hρs_x hvs_x hvτ_x
  have hten_diff := hρs_x.fun_smul (differentiableAt_vecMulVec_en hvs_x hvτ_x)
  have hsymm_jump : dotProduct (vs (σ t₀) t₀) ((SL - Sξ) *ᵥ nField (σ t₀)) =
      dotProduct (nField (σ t₀)) ((SL - Sξ) *ᵥ vs (σ t₀) t₀) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_sub, hSL, hSξ, dotProduct_comm]
  rw [liquidInterfaceMomentumResidual_def, show (fun y ↦ surfaceMomentumFlux (ρs y t₀) (vs y t₀)
      (vτ y) (Ss y)) = fun y ↦ ρs y t₀ • Matrix.vecMulVec (vs y t₀) (vτ y) - Ss y from
    funext fun y ↦ surfaceMomentumFlux_def _ _ _ _,
    TangentialCalculus.tensorSurfaceDiv_sub (nField (σ t₀)) hten_diff hSs_x,
    surfaceMassResidual_def]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [hkin_t, hkin_x, hsymm_jump]

/-- **Interfacial Kinetic Energy Equation** (lines 441–444): subtracting
`(1/2)|v^s|² * surfaceMassResidual` from `v^s ⬝ᵥ liquidInterfaceMomentumResidual`. -/
theorem surfaceKineticEnergy_eq_of_mass_momentum {σ : ℝ → (Fin 3 → ℝ)}
    {nField vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs : (Fin 3 → ℝ) → ℝ → ℝ}
    {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {vsn ρL vLn : ℝ} {vL : Fin 3 → ℝ} {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (hρs_t : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hvs_t : DifferentiableAt ℝ (fun t ↦ vs (σ t) t) t₀)
    (hρs_x : DifferentiableAt ℝ (fun y ↦ ρs y t₀) (σ t₀))
    (hvs_x : DifferentiableAt ℝ (fun y ↦ vs y t₀) (σ t₀))
    (hvτ_x : DifferentiableAt ℝ vτ (σ t₀)) (hSs_x : DifferentiableAt ℝ Ss (σ t₀))
    (hSL : SLᵀ = SL) (hSξ : Sξᵀ = Sξ)
    (hmass : surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀) (fun y ↦ ρs y t₀)
      vτ vsn ρL vLn (σ t₀) = 0)
    (hmom : liquidInterfaceMomentumResidual nField (deriv (fun t ↦ ρs (σ t) t • vs (σ t) t) t₀)
      (fun y ↦ ρs y t₀) (fun y ↦ vs y t₀) vτ Ss vsn ρL vLn vL SL Sξ (σ t₀) = 0) :
    deriv (fun t ↦ ρs (σ t) t * ((2 : ℝ)⁻¹ * dotProduct (vs (σ t) t) (vs (σ t) t))) t₀ +
        TangentialCalculus.vecSurfaceDiv (nField (σ t₀))
          (fun y ↦ (ρs y t₀ * ((2 : ℝ)⁻¹ * dotProduct (vs y t₀) (vs y t₀))) • vτ y) (σ t₀) +
        TangentialCalculus.meanCurvature nField (σ t₀) * ρs (σ t₀) t₀ * vsn *
          ((2 : ℝ)⁻¹ * dotProduct (vs (σ t₀) t₀) (vs (σ t₀) t₀)) +
        ρL * dotProduct (vs (σ t₀) t₀) (vL - (2 : ℝ)⁻¹ • vs (σ t₀) t₀) * (vLn - vsn) -
        dotProduct (nField (σ t₀)) ((SL - Sξ) *ᵥ vs (σ t₀) t₀) =
      dotProduct (vs (σ t₀) t₀)
        (TangentialCalculus.tensorSurfaceDiv (nField (σ t₀)) Ss (σ t₀)) := by
  have h := dotProduct_liquidInterfaceMomentum_sub_kinetic (nField := nField) (vsn := vsn)
    (ρL := ρL) (vLn := vLn) (vL := vL) hρs_t hvs_t hρs_x hvs_x hvτ_x hSs_x hSL hSξ
  rw [hmom, hmass, dotProduct_zero, mul_zero, sub_zero] at h; linarith

/-- Exact interfacial total-to-internal energy decomposition on `Σ₁, Σ₂`. -/
theorem liquidInterfaceTotalEnergyResidual_eq {σ : ℝ → (Fin 3 → ℝ)}
    {nField vτ Jqs : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs us : (Fin 3 → ℝ) → ℝ → ℝ}
    {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {vsn ρL uL vLn : ℝ} {vL vξ : Fin 3 → ℝ} {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ}
    {JqL Jqξ : Fin 3 → ℝ} {t₀ : ℝ} (hρs_t : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hvs_t : DifferentiableAt ℝ (fun t ↦ vs (σ t) t) t₀)
    (hus_t : DifferentiableAt ℝ (fun t ↦ us (σ t) t) t₀)
    (hρs_x : DifferentiableAt ℝ (fun y ↦ ρs y t₀) (σ t₀))
    (hvs_x : DifferentiableAt ℝ (fun y ↦ vs y t₀) (σ t₀))
    (hus_x : DifferentiableAt ℝ (fun y ↦ us y t₀) (σ t₀))
    (hvτ_x : DifferentiableAt ℝ vτ (σ t₀)) (hSs_x : DifferentiableAt ℝ Ss (σ t₀))
    (hJqs_x : DifferentiableAt ℝ Jqs (σ t₀)) (hSs_symm : ∀ y, (Ss y)ᵀ = Ss y)
    (hSL : SLᵀ = SL) (hSξ : Sξᵀ = Sξ) :
    liquidInterfaceTotalEnergyResidual nField
        (deriv (fun t ↦ ρs (σ t) t * specificTotalEnergy (vs (σ t) t) (us (σ t) t)) t₀)
        (fun y ↦ ρs y t₀) (fun y ↦ specificTotalEnergy (vs y t₀) (us y t₀)) (fun y ↦ vs y t₀)
        vτ Ss Jqs vsn ρL (specificTotalEnergy vL uL) vLn vL vξ SL Sξ JqL Jqξ (σ t₀) =
      (dotProduct (vs (σ t₀) t₀) (liquidInterfaceMomentumResidual nField
          (deriv (fun t ↦ ρs (σ t) t • vs (σ t) t) t₀) (fun y ↦ ρs y t₀) (fun y ↦ vs y t₀)
          vτ Ss vsn ρL vLn vL SL Sξ (σ t₀)) -
        ((2 : ℝ)⁻¹ * dotProduct (vs (σ t₀) t₀) (vs (σ t₀) t₀)) *
          surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀) (fun y ↦ ρs y t₀) vτ vsn
            ρL vLn (σ t₀)) +
        liquidInterfaceInternalEnergyResidual nField (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀)
          (fun y ↦ ρs y t₀) (fun y ↦ us y t₀) (fun y ↦ vs y t₀) vτ Ss Jqs vsn ρL uL vLn
          vL vξ SL Sξ JqL Jqξ (σ t₀) := by
  have hkin := dotProduct_liquidInterfaceMomentum_sub_kinetic (nField := nField) (vsn := vsn)
    (ρL := ρL) (vLn := vLn) (vL := vL) (SL := SL) (Sξ := Sξ)
    hρs_t hvs_t hρs_x hvs_x hvτ_x hSs_x hSL hSξ
  have hk_v := (hρs_x.fun_mul (differentiableAt_half_dotProduct_self hvs_x)).fun_smul hvτ_x
  have hu_v := ((hρs_x.fun_mul hus_x).fun_smul hvτ_x).fun_add hJqs_x
  rw [liquidInterfaceTotalEnergyResidual_def, normalTimeDeriv_totalEnergy_eq hρs_t hvs_t hus_t,
    show (fun y ↦ surfaceEnergyFlux (ρs y t₀) (specificTotalEnergy (vs y t₀) (us y t₀))
        (vs y t₀) (vτ y) (Ss y) (Jqs y)) =
      fun y ↦ ((ρs y t₀ * ((2 : ℝ)⁻¹ * dotProduct (vs y t₀) (vs y t₀))) • vτ y +
        ((ρs y t₀ * us y t₀) • vτ y + Jqs y)) - Ss y *ᵥ vs y t₀ from
      funext fun y ↦ by
        simp only [surfaceEnergyFlux_def, specificTotalEnergy_def]; ext i; simp; ring,
    TangentialCalculus.vecSurfaceDiv_sub (nField (σ t₀)) (hk_v.fun_add hu_v)
      (differentiableAt_matrix_mulVec_en hSs_x hvs_x),
    TangentialCalculus.vecSurfaceDiv_add (nField (σ t₀)) hk_v hu_v,
    TangentialCalculus.vecSurfaceDiv_mulVec_of_isSymm (nField (σ t₀)) hSs_x hvs_x hSs_symm,
    liquidInterfaceInternalEnergyResidual_def, specificTotalEnergy_def, specificTotalEnergy_def]
  have hrel_sq : dotProduct (vL - vs (σ t₀) t₀) (vL - vs (σ t₀) t₀) =
      dotProduct vL vL - 2 * dotProduct (vs (σ t₀) t₀) vL +
        dotProduct (vs (σ t₀) t₀) (vs (σ t₀) t₀) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm vL (vs (σ t₀) t₀)]; ring
  rw [sub_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hkin
  rw [hkin, mulVec_sub SL, mulVec_sub Sξ, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (nField (σ t₀)) (SL *ᵥ vL), dotProduct_comm (nField (σ t₀)) (Sξ *ᵥ vξ),
    hrel_sq,
    dotProduct_comm (TangentialCalculus.tensorSurfaceDiv (nField (σ t₀)) Ss (σ t₀)) (vs (σ t₀) t₀)]
  simp only [sub_dotProduct, add_dotProduct]; ring

/-- **Interfacial Internal Energy Equation**: on `Σ₁, Σ₂`, vanishing of mass,
momentum, and total energy residuals implies `liquidInterfaceInternalEnergyResidual = 0`. -/
theorem liquidInterfaceInternalEnergyResidual_of_totalEnergy {σ : ℝ → (Fin 3 → ℝ)}
    {nField vτ Jqs : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs us : (Fin 3 → ℝ) → ℝ → ℝ}
    {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {vsn ρL uL vLn : ℝ} {vL vξ : Fin 3 → ℝ} {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ}
    {JqL Jqξ : Fin 3 → ℝ} {t₀ : ℝ} (hρs_t : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hvs_t : DifferentiableAt ℝ (fun t ↦ vs (σ t) t) t₀)
    (hus_t : DifferentiableAt ℝ (fun t ↦ us (σ t) t) t₀)
    (hρs_x : DifferentiableAt ℝ (fun y ↦ ρs y t₀) (σ t₀))
    (hvs_x : DifferentiableAt ℝ (fun y ↦ vs y t₀) (σ t₀))
    (hus_x : DifferentiableAt ℝ (fun y ↦ us y t₀) (σ t₀))
    (hvτ_x : DifferentiableAt ℝ vτ (σ t₀)) (hSs_x : DifferentiableAt ℝ Ss (σ t₀))
    (hJqs_x : DifferentiableAt ℝ Jqs (σ t₀)) (hSs_symm : ∀ y, (Ss y)ᵀ = Ss y)
    (hSL : SLᵀ = SL) (hSξ : Sξᵀ = Sξ)
    (hmass : surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀) (fun y ↦ ρs y t₀)
      vτ vsn ρL vLn (σ t₀) = 0)
    (hmom : liquidInterfaceMomentumResidual nField (deriv (fun t ↦ ρs (σ t) t • vs (σ t) t) t₀)
      (fun y ↦ ρs y t₀) (fun y ↦ vs y t₀) vτ Ss vsn ρL vLn vL SL Sξ (σ t₀) = 0)
    (htot : liquidInterfaceTotalEnergyResidual nField
      (deriv (fun t ↦ ρs (σ t) t * specificTotalEnergy (vs (σ t) t) (us (σ t) t)) t₀)
      (fun y ↦ ρs y t₀) (fun y ↦ specificTotalEnergy (vs y t₀) (us y t₀)) (fun y ↦ vs y t₀)
      vτ Ss Jqs vsn ρL (specificTotalEnergy vL uL) vLn vL vξ SL Sξ JqL Jqξ (σ t₀) = 0) :
    liquidInterfaceInternalEnergyResidual nField (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀)
      (fun y ↦ ρs y t₀) (fun y ↦ us y t₀) (fun y ↦ vs y t₀) vτ Ss Jqs vsn ρL uL vLn
      vL vξ SL Sξ JqL Jqξ (σ t₀) = 0 := by
  have hdecomp := liquidInterfaceTotalEnergyResidual_eq (nField := nField) (vτ := vτ) (Jqs := Jqs)
    (vsn := vsn) (ρL := ρL) (uL := uL) (vLn := vLn) (vL := vL) (vξ := vξ) (SL := SL) (Sξ := Sξ)
    (JqL := JqL) (Jqξ := Jqξ) hρs_t hvs_t hus_t hρs_x hvs_x hus_x hvτ_x hSs_x hJqs_x
    hSs_symm hSL hSξ
  rw [htot, hmom, hmass, dotProduct_zero, mul_zero, sub_zero, zero_add] at hdecomp
  exact hdecomp.symm

/-- **Gas–Solid Interfacial Kinetic Energy Equation** (lines 458–461): specialization to `Σ₃`. -/
theorem gasSolidSurfaceKineticEnergy_eq_of_mass_momentum {σ : ℝ → (Fin 3 → ℝ)}
    {nField vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs : (Fin 3 → ℝ) → ℝ → ℝ}
    {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {vsn : ℝ} {SG SS : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (hρs_t : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hvs_t : DifferentiableAt ℝ (fun t ↦ vs (σ t) t) t₀)
    (hρs_x : DifferentiableAt ℝ (fun y ↦ ρs y t₀) (σ t₀))
    (hvs_x : DifferentiableAt ℝ (fun y ↦ vs y t₀) (σ t₀))
    (hvτ_x : DifferentiableAt ℝ vτ (σ t₀)) (hSs_x : DifferentiableAt ℝ Ss (σ t₀))
    (hSG : SGᵀ = SG) (hSS : SSᵀ = SS)
    (hmass : surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀) (fun y ↦ ρs y t₀)
      vτ vsn 0 0 (σ t₀) = 0)
    (hmom : gasSolidInterfaceMomentumResidual nField (deriv (fun t ↦ ρs (σ t) t • vs (σ t) t) t₀)
      (fun y ↦ ρs y t₀) (fun y ↦ vs y t₀) vτ Ss vsn SG SS (σ t₀) = 0) :
    deriv (fun t ↦ ρs (σ t) t * ((2 : ℝ)⁻¹ * dotProduct (vs (σ t) t) (vs (σ t) t))) t₀ +
        TangentialCalculus.vecSurfaceDiv (nField (σ t₀))
          (fun y ↦ (ρs y t₀ * ((2 : ℝ)⁻¹ * dotProduct (vs y t₀) (vs y t₀))) • vτ y) (σ t₀) +
        TangentialCalculus.meanCurvature nField (σ t₀) * ρs (σ t₀) t₀ * vsn *
          ((2 : ℝ)⁻¹ * dotProduct (vs (σ t₀) t₀) (vs (σ t₀) t₀)) -
        dotProduct (nField (σ t₀)) ((SG - SS) *ᵥ vs (σ t₀) t₀) =
      dotProduct (vs (σ t₀) t₀)
        (TangentialCalculus.tensorSurfaceDiv (nField (σ t₀)) Ss (σ t₀)) := by
  rw [gasSolidInterfaceMomentumResidual_eq_liquidInterfaceMomentumResidual_zero
    (vLn := 0) (vL := 0)] at hmom
  simpa using surfaceKineticEnergy_eq_of_mass_momentum hρs_t hvs_t hρs_x hvs_x hvτ_x hSs_x hSG hSS
    hmass hmom

/-- **Gas–Solid Interfacial Internal Energy Equation**: on `Σ₃`, vanishing
of mass, momentum, and total energy residuals implies
`gasSolidInterfaceInternalEnergyResidual = 0`. -/
theorem gasSolidInterfaceInternalEnergyResidual_of_totalEnergy {σ : ℝ → (Fin 3 → ℝ)}
    {nField vτ Jqs : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs us : (Fin 3 → ℝ) → ℝ → ℝ}
    {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {vsn : ℝ} {vG vS : Fin 3 → ℝ} {SG SS : Matrix (Fin 3) (Fin 3) ℝ}
    {JqG JqS : Fin 3 → ℝ} {t₀ : ℝ} (hρs_t : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hvs_t : DifferentiableAt ℝ (fun t ↦ vs (σ t) t) t₀)
    (hus_t : DifferentiableAt ℝ (fun t ↦ us (σ t) t) t₀)
    (hρs_x : DifferentiableAt ℝ (fun y ↦ ρs y t₀) (σ t₀))
    (hvs_x : DifferentiableAt ℝ (fun y ↦ vs y t₀) (σ t₀))
    (hus_x : DifferentiableAt ℝ (fun y ↦ us y t₀) (σ t₀))
    (hvτ_x : DifferentiableAt ℝ vτ (σ t₀)) (hSs_x : DifferentiableAt ℝ Ss (σ t₀))
    (hJqs_x : DifferentiableAt ℝ Jqs (σ t₀)) (hSs_symm : ∀ y, (Ss y)ᵀ = Ss y)
    (hSG : SGᵀ = SG) (hSS : SSᵀ = SS)
    (hmass : surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀) (fun y ↦ ρs y t₀)
      vτ vsn 0 0 (σ t₀) = 0)
    (hmom : gasSolidInterfaceMomentumResidual nField (deriv (fun t ↦ ρs (σ t) t • vs (σ t) t) t₀)
      (fun y ↦ ρs y t₀) (fun y ↦ vs y t₀) vτ Ss vsn SG SS (σ t₀) = 0)
    (htot : gasSolidInterfaceTotalEnergyResidual nField
      (deriv (fun t ↦ ρs (σ t) t * specificTotalEnergy (vs (σ t) t) (us (σ t) t)) t₀)
      (fun y ↦ ρs y t₀) (fun y ↦ specificTotalEnergy (vs y t₀) (us y t₀)) (fun y ↦ vs y t₀)
      vτ Ss Jqs vsn vG vS SG SS JqG JqS (σ t₀) = 0) :
    gasSolidInterfaceInternalEnergyResidual nField (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀)
      (fun y ↦ ρs y t₀) (fun y ↦ us y t₀) (fun y ↦ vs y t₀) vτ Ss Jqs vsn vG vS SG SS
      JqG JqS (σ t₀) = 0 := by
  rw [gasSolidInterfaceMomentumResidual_eq_liquidInterfaceMomentumResidual_zero
    (vLn := 0) (vL := vG)] at hmom
  rw [gasSolidInterfaceTotalEnergyResidual_eq_liquidInterfaceTotalEnergyResidual_zero
    (eL := specificTotalEnergy vG 0) (vLn := 0)] at htot
  rw [gasSolidInterfaceInternalEnergyResidual_eq_liquidInterfaceInternalEnergyResidual_zero
    (uL := 0) (vLn := 0)]
  exact liquidInterfaceInternalEnergyResidual_of_totalEnergy hρs_t hvs_t hus_t hρs_x hvs_x hus_x
    hvτ_x hSs_x hJqs_x hSs_symm hSG hSS hmass hmom htot

/-- Exact decomposition relating `contactLineInternalEnergyResidual` to total energy, momentum,
and mass residuals at the contact line. -/
theorem contactLineInternalEnergyResidual_eq {ρs es us : Fin 3 → ℝ}
    {vs vτ : Fin 3 → Fin 3 → ℝ} {vc : Fin 3 → ℝ} {Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    {Jqs ν n : Fin 3 → Fin 3 → ℝ} (hSs_symm : ∀ i, (Ss i)ᵀ = Ss i)
    (hSs_inPlane : ∀ i, IsInPlaneTensor (n i) (Ss i))
    (hvτ : ∀ i, vτ i = tangentialComp (vs i) (n i))
    (hes : ∀ i, es i = specificTotalEnergy (vs i) (us i)) :
    contactLineInternalEnergyResidual ρs us vs vτ vc Ss Jqs ν =
      contactLineTotalEnergyResidual ρs es vs vτ vc Ss Jqs ν -
        dotProduct vc (contactLineMomentumResidual ρs vs vτ vc Ss ν) +
        (2 : ℝ)⁻¹ * dotProduct vc vc * contactLineMassResidual ρs vτ vc ν := by
  have hterm (i : Fin 3) :
      dotProduct ((ρs i * (us i + (2 : ℝ)⁻¹ * dotProduct (vs i - vc) (vs i - vc))) •
          (vτ i - vc) - Ss i *ᵥ (vτ i - vc) + Jqs i) (ν i) =
        (ρs i * es i * dotProduct (vτ i - vc) (ν i) +
            dotProduct (-(Ss i *ᵥ vs i) + Jqs i) (ν i)) -
          dotProduct vc (dotProduct (vτ i - vc) (ν i) • (ρs i • vs i) - Ss i *ᵥ ν i) +
          (2 : ℝ)⁻¹ * dotProduct vc vc * (ρs i * dotProduct (vτ i - vc) (ν i)) := by
    have hSvs : Ss i *ᵥ vτ i = Ss i *ᵥ vs i := by
      conv_rhs => rw [eq_tangentialComp_add_normalComp (vs i) (n i)]
      rw [mulVec_add, mulVec_smul, (hSs_inPlane i).1, smul_zero, add_zero, hvτ i]
    have hSvc : dotProduct (Ss i *ᵥ vc) (ν i) = dotProduct vc (Ss i *ᵥ ν i) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSs_symm i, dotProduct_comm]
    have hrel : dotProduct (vs i - vc) (vs i - vc) =
        dotProduct (vs i) (vs i) - 2 * dotProduct vc (vs i) + dotProduct vc vc := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (vs i) vc]; ring
    rw [hrel]; simp only [hes i, specificTotalEnergy_def, add_dotProduct, sub_dotProduct,
      smul_dotProduct, mulVec_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul, neg_dotProduct,
      hSvs, hSvc]; ring
  rw [contactLineInternalEnergyResidual_def, contactLineTotalEnergyResidual_def,
    contactLineMomentumResidual_eq, contactLineMassResidual_def, dotProduct_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- **Contact-Line Galilean Energy Equivalence (`(2.33)` ↔ `(2.34)`)**:
under contact-line mass and momentum balance, symmetry and in-plane stress,
`v_τ = tangentialComp v^s n`, and `e^s = (1/2)|v^s|² + u^s`, total energy balance holds iff
internal energy balance holds. -/
theorem contactLineTotalEnergyResidual_iff_internalEnergy {ρs es us : Fin 3 → ℝ}
    {vs vτ : Fin 3 → Fin 3 → ℝ} {vc : Fin 3 → ℝ} {Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    {Jqs ν n : Fin 3 → Fin 3 → ℝ} (hmass : contactLineMassResidual ρs vτ vc ν = 0)
    (hmom : contactLineMomentumResidual ρs vs vτ vc Ss ν = 0)
    (hSs_symm : ∀ i, (Ss i)ᵀ = Ss i) (hSs_inPlane : ∀ i, IsInPlaneTensor (n i) (Ss i))
    (hvτ : ∀ i, vτ i = tangentialComp (vs i) (n i))
    (hes : ∀ i, es i = specificTotalEnergy (vs i) (us i)) :
    contactLineTotalEnergyResidual ρs es vs vτ vc Ss Jqs ν = 0 ↔
      contactLineInternalEnergyResidual ρs us vs vτ vc Ss Jqs ν = 0 := by
  have heq := contactLineInternalEnergyResidual_eq (ρs := ρs) (es := es) (us := us) (vs := vs)
    (vτ := vτ) (vc := vc) (Ss := Ss) (Jqs := Jqs) (ν := ν) (n := n) hSs_symm hSs_inPlane hvτ hes
  rw [hmass, hmom, dotProduct_zero, mul_zero, sub_zero, add_zero] at heq; rw [heq]

end EnergyEquations

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

/-- Non-vacuity witness for `bulkMomentumResidual = 0`, `bulkTotalEnergyResidual = 0`, and
`bulkInternalEnergyGenResidual = 0` on a steady incompressible shear flow `v(y) = (y₁, 0, 0)`
with nonzero symmetric stress `S_{01} = S_{10} = 1`, `⟪S, ∇v⟫ = 1`, and `∂_t u = 1`. -/
theorem exists_nonvacuous_bulkKineticAndInternalEnergy :
    ∃ (ρ t : ℝ) (vt : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (ut : (Fin 3 → ℝ) → ℝ → ℝ)
      (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (Jq : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (x : Fin 3 → ℝ),
      ρ ≠ 0 ∧ x 1 ≠ 0 ∧ vt x t ≠ 0 ∧ S x ≠ 0 ∧ (∀ y, (S y)ᵀ = S y) ∧
        DifferentiableAt ℝ (vt x) t ∧ DifferentiableAt ℝ (ut x) t ∧
        DifferentiableAt ℝ (fun y ↦ vt y t) x ∧ DifferentiableAt ℝ (fun y ↦ ut y t) x ∧
        DifferentiableAt ℝ S x ∧ DifferentiableAt ℝ Jq x ∧
        ⟪S x, ambientJacobian (fun y ↦ vt y t) x⟫_ℝ ≠ 0 ∧
        ambientDivVec (fun y ↦ vt y t) x = 0 ∧
        bulkMomentumResidual ρ (deriv (vt x) t) (fun y ↦ vt y t) S x = 0 ∧
        bulkTotalEnergyResidual ρ (deriv (fun s ↦ specificTotalEnergy (vt x s) (ut x s)) t)
          (fun y ↦ vt y t) (fun y ↦ ut y t) S Jq x = 0 ∧
        bulkInternalEnergyGenResidual ρ (deriv (ut x) t) (fun y ↦ ut y t) (fun y ↦ vt y t) Jq S
          x = 0 := by
  let vt : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) := fun y _ i ↦ if i = 0 then y 1 else 0
  let ut : (Fin 3 → ℝ) → ℝ → ℝ := fun _ s ↦ s
  let S₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
  let S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ S₀; let x : Fin 3 → ℝ := ![0, 1, 0]
  have hvx : DifferentiableAt ℝ (fun y ↦ vt y 0) x := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact (differentiableAt_pi.mp differentiableAt_id 1).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
  have hvt_ne : vt x 0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [vt, x] at h0
  have hS_ne : S x ≠ 0 := fun h ↦ by simpa [S, S₀] using congrFun (congrFun h 0) 1
  have hsymm : ∀ y, (S y)ᵀ = S y := fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [S, S₀]
  have hJ : ambientJacobian (fun y ↦ vt y 0) x =
      Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]] := by
    ext i j; rw [ambientJacobian_apply]; fin_cases i
    · have hp : (fun y : Fin 3 → ℝ ↦ vt y 0 0) = ContinuousLinearMap.proj (R := ℝ) 1 := rfl
      change (fderiv ℝ (fun y ↦ vt y 0 0) x) (Pi.single j 1) = _
      rw [hp, ContinuousLinearMap.fderiv]; fin_cases j <;> simp
    · fin_cases j <;> simp [vt]
    · fin_cases j <;> simp [vt]
  have hdiss : ⟪S x, ambientJacobian (fun y ↦ vt y 0) x⟫_ℝ ≠ 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, hJ]
    simp [S, S₀, Fin.sum_univ_three]
  have hdiv : ambientDivVec (fun y ↦ vt y 0) x = 0 := by
    rw [ambientDivVec_def, hJ]; simp [Matrix.trace, Fin.sum_univ_three]
  have hconv : convectiveDerivVec (fun y ↦ vt y 0) x = 0 := by
    rw [convectiveDerivVec_def, hJ]; ext i; fin_cases i <;> simp [vt, x, mulVec, dotProduct]
  have hmom : bulkMomentumResidual 1 (deriv (vt x) 0) (fun y ↦ vt y 0) S x = 0 := by
    rw [bulkMomentumResidual_of_div_eq_zero hvx (differentiableAt_const _) hdiv,
      show deriv (vt x) 0 = 0 from deriv_const _ _, hconv, add_zero, smul_zero,
      ambientDivTensor_const_en, sub_zero]
  have hint : bulkInternalEnergyGenResidual 1 (deriv (ut x) 0) (fun y ↦ ut y 0)
      (fun y ↦ vt y 0) (fun _ ↦ 0) S x = 0 := by
    rw [bulkInternalEnergyGenResidual_def, show deriv (ut x) 0 = 1 from deriv_id (0 : ℝ),
      show (fun y ↦ (1 * ut y 0) • vt y 0 + (0 : Fin 3 → ℝ)) = fun _ ↦ 0 from
        funext fun y ↦ by simp [ut],
      ambientDivVec_const, Matrix.frobenius_real_inner_eq_sum_mul, hJ]
    simp [S, S₀, Fin.sum_univ_three]
  have htot := bulkTotalEnergyResidual_eq_dotProduct_momentum_add_internalEnergy (ρ := 1)
    (vt := vt) (ut := ut) (S := S) (Jq := fun _ ↦ 0) (x := x) (t := 0)
    (differentiableAt_const _) differentiableAt_id hvx (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _) hdiv hsymm
  rw [hmom, hint, dotProduct_zero, zero_add] at htot
  exact ⟨1, 0, vt, ut, S, fun _ ↦ 0, x, one_ne_zero, by simp [x], hvt_ne, hS_ne, hsymm,
    differentiableAt_const _, differentiableAt_id, hvx, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, hdiss, hdiv, hmom, htot, hint⟩

/-- Non-vacuity and sharpness witness for `contactLineTotalEnergyResidual_iff_internalEnergy`:
moving contact line (`v^c ≠ 0`) with nonzero stresses satisfying all residuals, and a sharp
counterexample when `contactLineMomentumResidual ≠ 0`. -/
theorem exists_nonvacuous_contactLineGalileanAndSharpness :
    (∃ (ρs es us : Fin 3 → ℝ) (vs vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ)
      (Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (Jqs ν n : Fin 3 → Fin 3 → ℝ),
      vc ≠ 0 ∧ (∀ i, Ss i ≠ 0) ∧ (∀ i, (Ss i)ᵀ = Ss i) ∧
        (∀ i, IsInPlaneTensor (n i) (Ss i)) ∧ (∀ i, vτ i = tangentialComp (vs i) (n i)) ∧
        (∀ i, es i = specificTotalEnergy (vs i) (us i)) ∧
        contactLineMassResidual ρs vτ vc ν = 0 ∧
        contactLineMomentumResidual ρs vs vτ vc Ss ν = 0 ∧
        contactLineTotalEnergyResidual ρs es vs vτ vc Ss Jqs ν = 0 ∧
        contactLineInternalEnergyResidual ρs us vs vτ vc Ss Jqs ν = 0) ∧
    (∃ (ρs es us : Fin 3 → ℝ) (vs vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ)
      (Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (Jqs ν n : Fin 3 → Fin 3 → ℝ),
      contactLineMassResidual ρs vτ vc ν = 0 ∧ (∀ i, (Ss i)ᵀ = Ss i) ∧
        (∀ i, IsInPlaneTensor (n i) (Ss i)) ∧ (∀ i, vτ i = tangentialComp (vs i) (n i)) ∧
        (∀ i, es i = specificTotalEnergy (vs i) (us i)) ∧
        contactLineTotalEnergyResidual ρs es vs vτ vc Ss Jqs ν = 0 ∧
        contactLineInternalEnergyResidual ρs us vs vτ vc Ss Jqs ν ≠ 0) := by
  let n₀ : Fin 3 → ℝ := ![0, 0, 1]; let n : Fin 3 → Fin 3 → ℝ := fun _ ↦ n₀
  let P₀ : Matrix (Fin 3) (Fin 3) ℝ := tangentProj n₀
  let ν : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0]]
  let vc : Fin 3 → ℝ := ![1, 0, 0]
  let vs : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![1, 0, 0], ![1, 2, 0]]
  let vτ : Fin 3 → Fin 3 → ℝ := fun i ↦ tangentialComp (vs i) (n i)
  let Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := ![(-1 : ℝ) • P₀, (-5 : ℝ) • P₀, (4 : ℝ) • P₀]
  let Jqs : Fin 3 → Fin 3 → ℝ := ![![10, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  let ρs : Fin 3 → ℝ := ![1, 1, 1]; let us : Fin 3 → ℝ := ![1, 1, 1]
  let es : Fin 3 → ℝ := fun i ↦ specificTotalEnergy (vs i) (us i)
  have hn₀_u : IsUnitNormal n₀ := by
    rw [TangentialCalculus.isUnitNormal_def]
    simp [n₀, dotProduct, Fin.sum_univ_three]
  have hP_symm : P₀ᵀ = P₀ := transpose_tangentProj n₀
  have hP_inPlane : IsInPlaneTensor n₀ P₀ := isInPlaneTensor_tangentProj hn₀_u
  have hP_mul (w : Fin 3 → ℝ) : P₀ *ᵥ w = ![w 0, w 1, 0] := by
    ext k; fin_cases k <;> simp [P₀, tangentProj_apply, n₀, mulVec, dotProduct, Fin.sum_univ_three]
  have hvc_ne : vc ≠ 0 := fun h ↦ by simpa [vc] using congrFun h 0
  have hSs_ne : ∀ i, Ss i ≠ 0 := fun i h ↦ by
    have h00 : Ss i 0 0 = 0 := congrFun (congrFun h 0) 0
    fin_cases i <;> simp [Ss, P₀, tangentProj_apply, n₀] at h00
  have hvτ_eq : vτ = vs := funext fun i ↦ by
    fin_cases i <;> ext k <;> fin_cases k <;>
      simp [vτ, tangentialComp_def, n, show tangentProj n₀ = P₀ from rfl, hP_mul, vs]
  have hmass1 : contactLineMassResidual ρs vτ vc ν = 0 := by
    rw [hvτ_eq, contactLineMassResidual_def, Fin.sum_univ_three]
    norm_num [ρs, vs, vc, ν, dotProduct, Fin.sum_univ_three]
  have hmom1 : contactLineMomentumResidual ρs vs vτ vc Ss ν = 0 := by
    rw [hvτ_eq, contactLineMomentumResidual_eq, Fin.sum_univ_three]
    ext k; fin_cases k <;> dsimp only [ρs, vs, vc, ν, Ss] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_mulVec, hP_mul,
        dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] <;> norm_num
  have htot1 : contactLineTotalEnergyResidual ρs es vs vτ vc Ss Jqs ν = 0 := by
    rw [hvτ_eq, contactLineTotalEnergyResidual_def, Fin.sum_univ_three]
    dsimp only [es, ρs, us, vs, vc, ν, Ss, Jqs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, specificTotalEnergy_def,
      smul_mulVec, hP_mul, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
  have hSs_symm_w : ∀ i, (Ss i)ᵀ = Ss i := fun i ↦ by
    fin_cases i <;> simp [Ss, transpose_smul, hP_symm]
  have hSs_in_w : ∀ i, IsInPlaneTensor (n i) (Ss i) := fun i ↦ by
    fin_cases i <;> exact hP_inPlane.smul _
  have hint1 := (contactLineTotalEnergyResidual_iff_internalEnergy hmass1 hmom1 hSs_symm_w hSs_in_w
    (fun _ ↦ rfl) (fun _ ↦ rfl)).mp htot1
  refine ⟨⟨ρs, es, us, vs, vτ, vc, Ss, Jqs, ν, n, hvc_ne, hSs_ne, hSs_symm_w, hSs_in_w,
    fun _ ↦ rfl, fun _ ↦ rfl, hmass1, hmom1, htot1, hint1⟩,
    ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, vc, ![P₀, 0, 0], fun _ ↦ 0, ν, n,
      by simp, fun i ↦ by fin_cases i <;> simp [hP_symm],
      fun i ↦ by fin_cases i <;> [exact hP_inPlane; exact isInPlaneTensor_zero n₀;
        exact isInPlaneTensor_zero n₀],
      fun _ ↦ by simp [tangentialComp_def], fun _ ↦ by simp, by simp, ?_⟩⟩
  simp [Fin.sum_univ_three, vc, ν, hP_mul, dotProduct]

end NonVacuityAndSharpness

end Papers.arxiv_2112_12406

end
