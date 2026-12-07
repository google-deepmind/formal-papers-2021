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


public import Papers.arxiv_2112_12406.ConservationLaws

/-!
# Three-Phase Momentum Conservation Laws and Spatial Integration by Parts

Strong bulk, gas-phase, interfacial, capillary, and contact-line momentum conservation equations,
spatial tensor integration by parts across three-phase smooth domains and interfaces, and curved-
surface capillary non-vacuity and divergence-condition sharpness witnesses for Shikhmurzaev's
contact-line model (`arXiv:2112.12406v4`), proved under standard Lean axioms on
`TauCeti.PDE.IsCompactSmoothDomain` and `TangentialCalculus.IsCompactOrientedC2Surface`.

## Main declarations

* `Papers.arxiv_2112_12406.bulkMomentumResidual`,
  `Papers.arxiv_2112_12406.bulkMomentumResidual_of_div_eq_zero`,
  `Papers.arxiv_2112_12406.IsGasMomentumBalance`,
  `Papers.arxiv_2112_12406.liquidInterfaceMomentumResidual`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceMomentumResidual`,
  `Papers.arxiv_2112_12406.liquidInterfaceMomentumResidual_capillary_iff`,
  `Papers.arxiv_2112_12406.contactLineMomentumResidual`: strong momentum balance residuals and
  incompressible/capillary/zero-density reductions.
* `Papers.arxiv_2112_12406.bulk_tensor_ibp`,
  `Papers.arxiv_2112_12406.interface_momentum_ibp`,
  `Papers.arxiv_2112_12406.spatialMomentumFluxPairing_eq_ibp`,
  `Papers.arxiv_2112_12406.spatialMomentumFluxPairing_eq_ibp_threePhaseJumps`: spatial
  momentum integration-by-parts theorems yielding bulk equations, three-phase interfacial traction
  jumps, and contact-line conormal fluxes.
* `Papers.arxiv_2112_12406.exists_nonvacuous_curvedCapillaryBalance`,
  `Papers.arxiv_2112_12406.exists_ne_bulkMomentumResidual_of_not_div_eq_zero`: curved upper
  sphere patch (`κ = 2`) Young–Laplace balance witness and non-solenoidal momentum sharpness.

## Source correspondence

* `Revision_new.tex`, Section 2.2.2 (`(2.21)`, lines 370–408).

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Metric Set TangentialCalculus
open scoped ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2112_12406

/-! ### 1. Strong Momentum Equations and Spatial Momentum Integration by Parts -/

section MomentumEquations

/-- Strong bulk momentum residual `ρ ∂_t v + div_x (ρ (v ⊗ v) - S)` at `x`. -/
def bulkMomentumResidual (ρ : ℝ) (dtv : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ρ • dtv + ambientDivTensor (fun y ↦ bulkMomentumFlux ρ (v y) (S y)) x

theorem bulkMomentumResidual_def (ρ : ℝ) (dtv : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    bulkMomentumResidual ρ dtv v S x =
      ρ • dtv + ambientDivTensor (fun y ↦ bulkMomentumFlux ρ (v y) (S y)) x := by rfl

@[simp, grind =] theorem bulkMomentumResidual_apply (ρ : ℝ) (dtv : Fin 3 → ℝ)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) : bulkMomentumResidual ρ dtv v S x i =
      ρ * dtv i + ambientDivTensor (fun y ↦ bulkMomentumFlux ρ (v y) (S y)) x i := by rfl

section LiqMomDefs
variable (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (dtSigmaMom : Fin 3 → ℝ) (ρs : (Fin 3 → ℝ) → ℝ)
  (vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
  (vsn ρL vLn : ℝ) (vL : Fin 3 → ℝ) (SL Sξ : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)

/-- Strong interfacial momentum residual on liquid-adjacent interfaces `Σ₁, Σ₂`. -/
def liquidInterfaceMomentumResidual : Fin 3 → ℝ :=
  dtSigmaMom + TangentialCalculus.tensorSurfaceDiv (nField x)
      (fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (vτ y) (Ss y)) x +
    (TangentialCalculus.meanCurvature nField x * ρs x * vsn) • vs x +
    (ρL * (vLn - vsn)) • vL - (SL - Sξ) *ᵥ nField x

theorem liquidInterfaceMomentumResidual_def :
    liquidInterfaceMomentumResidual nField dtSigmaMom ρs vs vτ Ss vsn ρL vLn vL SL Sξ x =
      dtSigmaMom + TangentialCalculus.tensorSurfaceDiv (nField x)
          (fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (vτ y) (Ss y)) x +
        (TangentialCalculus.meanCurvature nField x * ρs x * vsn) • vs x +
        (ρL * (vLn - vsn)) • vL - (SL - Sξ) *ᵥ nField x := by rfl

@[simp, grind =] theorem liquidInterfaceMomentumResidual_apply (i : Fin 3) :
    liquidInterfaceMomentumResidual nField dtSigmaMom ρs vs vτ Ss vsn ρL vLn vL SL Sξ x i =
      dtSigmaMom i + TangentialCalculus.tensorSurfaceDiv (nField x)
          (fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (vτ y) (Ss y)) x i +
        TangentialCalculus.meanCurvature nField x * ρs x * vsn * vs x i +
        ρL * (vLn - vsn) * vL i - ((SL - Sξ) *ᵥ nField x) i := by rfl
end LiqMomDefs

section GSMomDefs
variable (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (dtSigmaMom : Fin 3 → ℝ) (ρs : (Fin 3 → ℝ) → ℝ)
  (vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
  (vsn : ℝ) (SG SS : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)

/-- Strong interfacial momentum residual on the gas–solid interface `Σ₃`. -/
def gasSolidInterfaceMomentumResidual : Fin 3 → ℝ :=
  dtSigmaMom + TangentialCalculus.tensorSurfaceDiv (nField x)
      (fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (vτ y) (Ss y)) x +
    (TangentialCalculus.meanCurvature nField x * ρs x * vsn) • vs x - (SG - SS) *ᵥ nField x

theorem gasSolidInterfaceMomentumResidual_def :
    gasSolidInterfaceMomentumResidual nField dtSigmaMom ρs vs vτ Ss vsn SG SS x =
      dtSigmaMom + TangentialCalculus.tensorSurfaceDiv (nField x)
          (fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (vτ y) (Ss y)) x +
        (TangentialCalculus.meanCurvature nField x * ρs x * vsn) • vs x -
        (SG - SS) *ᵥ nField x := by rfl

@[simp, grind =] theorem gasSolidInterfaceMomentumResidual_apply (i : Fin 3) :
    gasSolidInterfaceMomentumResidual nField dtSigmaMom ρs vs vτ Ss vsn SG SS x i =
      dtSigmaMom i + TangentialCalculus.tensorSurfaceDiv (nField x)
          (fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (vτ y) (Ss y)) x i +
        TangentialCalculus.meanCurvature nField x * ρs x * vsn * vs x i -
        ((SG - SS) *ᵥ nField x) i := by rfl

/-- `gasSolidInterfaceMomentumResidual` equals `liquidInterfaceMomentumResidual` at `ρL = 0`. -/
theorem gasSolidInterfaceMomentumResidual_eq_liquidInterfaceMomentumResidual_zero
    (vLn : ℝ) (vL : Fin 3 → ℝ) :
    gasSolidInterfaceMomentumResidual nField dtSigmaMom ρs vs vτ Ss vsn SG SS x =
      liquidInterfaceMomentumResidual nField dtSigmaMom ρs vs vτ Ss vsn 0 vLn vL SG SS x := by
  rw [gasSolidInterfaceMomentumResidual_def, liquidInterfaceMomentumResidual_def]
  simp only [zero_mul, zero_smul, add_zero]
end GSMomDefs

private def matrixEntryCLM_me (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j)

private lemma matrix_eq_sum_single_me (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    A = fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3, A y i j • Matrix.single i j (1 : ℝ) := by
  funext y; ext a b; rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma differentiableAt_matrix_me {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hA : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    DifferentiableAt ℝ A x := by
  rw [matrix_eq_sum_single_me A]
  exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hA i j).smul_const _

private lemma differentiableAt_vecMulVec {a b : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun y ↦ Matrix.vecMulVec (a y) (b y)) x :=
  differentiableAt_matrix_me fun i j ↦
    (differentiableAt_pi.mp ha i).fun_mul (differentiableAt_pi.mp hb j)

private lemma differentiableAt_matrix_mulVec {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hA : DifferentiableAt ℝ A x)
    (hv : DifferentiableAt ℝ v x) : DifferentiableAt ℝ (fun y ↦ A y *ᵥ v y) x :=
  differentiableAt_pi.mpr fun i ↦ by
    change DifferentiableAt ℝ (fun y ↦ ∑ j ∈ Finset.univ, matrixEntryCLM_me i j (A y) * v y j) x
    exact DifferentiableAt.fun_sum fun j _ ↦
      ((matrixEntryCLM_me i j).differentiableAt.comp x hA).fun_mul (differentiableAt_pi.mp hv j)

private lemma ambientDivTensor_const (C : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ambientDivTensor (fun _ ↦ C) x = 0 := by ext i; simp [ambientDivTensor_apply]

private lemma ambientDivTensor_neg (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ambientDivTensor (fun y ↦ -S y) x = -ambientDivTensor S x := by
  ext i; rw [ambientDivTensor_apply, Pi.neg_apply, ambientDivTensor_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show (fun y ↦ (-S y) i j) = -(fun y ↦ S y i j) from rfl, fderiv_neg, neg_apply]

/-- For a differentiable velocity `v` with `div_x v(x) = 0` and differentiable stress `S`,
`bulkMomentumResidual` simplifies to `ρ • (dtv + (v · ∇_x) v) - div_x S`. -/
theorem bulkMomentumResidual_of_div_eq_zero {ρ : ℝ} {dtv : Fin 3 → ℝ}
    {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hv : DifferentiableAt ℝ v x) (hS : DifferentiableAt ℝ S x) (hdiv : ambientDivVec v x = 0) :
    bulkMomentumResidual ρ dtv v S x =
      ρ • (dtv + convectiveDerivVec v x) - ambientDivTensor S x := by
  have hvv := differentiableAt_vecMulVec hv hv
  have hρvv : DifferentiableAt ℝ (fun y ↦ ρ • Matrix.vecMulVec (v y) (v y)) x := hvv.const_smul ρ
  rw [bulkMomentumResidual_def, show (fun y ↦ bulkMomentumFlux ρ (v y) (S y)) =
      fun y ↦ ρ • Matrix.vecMulVec (v y) (v y) - S y from
    funext fun y ↦ bulkMomentumFlux_def _ _ _, ambientDivTensor_sub hρvv hS,
    ambientDivTensor_const_smul ρ hvv, ambientDivTensor_vecMulVec hv hv, hdiv, zero_smul,
    zero_add, ← convectiveDerivVec_def, smul_add]; abel

/-- At zero bulk density (`ρ = 0`), `bulkMomentumResidual` equals `-ambientDivTensor S x`. -/
@[simp] theorem bulkMomentumResidual_zero_density (dtv : Fin 3 → ℝ)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    bulkMomentumResidual 0 dtv v S x = -ambientDivTensor S x := by
  rw [bulkMomentumResidual_def, show (fun y ↦ bulkMomentumFlux 0 (v y) (S y)) = fun y ↦ -S y from
    funext fun y ↦ by simp [bulkMomentumFlux_def], zero_smul, zero_add, ambientDivTensor_neg]

/-- Zero-density gas-phase momentum balance `div_x S^G = 0` throughout `ΩG`. -/
def IsGasMomentumBalance (SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (ΩG : Set (Fin 3 → ℝ)) : Prop := ∀ x ∈ ΩG, ambientDivTensor SG x = 0

theorem isGasMomentumBalance_def (SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (ΩG : Set (Fin 3 → ℝ)) :
    IsGasMomentumBalance SG ΩG ↔ ∀ x ∈ ΩG, ambientDivTensor SG x = 0 := Iff.rfl

@[simp, grind =] theorem isGasMomentumBalance_iff (SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (ΩG : Set (Fin 3 → ℝ)) :
    IsGasMomentumBalance SG ΩG ↔ ∀ x ∈ ΩG, ambientDivTensor SG x = 0 := Iff.rfl

/-- `IsGasMomentumBalance SG ΩG` is equivalent to vanishing of `bulkMomentumResidual` at `ρ = 0`. -/
theorem isGasMomentumBalance_iff_bulkMomentumResidual_zero (dtv : Fin 3 → ℝ)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (ΩG : Set (Fin 3 → ℝ)) :
    IsGasMomentumBalance SG ΩG ↔ ∀ x ∈ ΩG, bulkMomentumResidual 0 dtv v SG x = 0 := by
  simp [isGasMomentumBalance_iff]

private lemma tensorSurfaceDiv_neg (n : Fin 3 → ℝ) (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : TangentialCalculus.tensorSurfaceDiv n (fun y ↦ -A y) x =
      -TangentialCalculus.tensorSurfaceDiv n A x := by
  ext i; rw [TangentialCalculus.tensorSurfaceDiv_apply, Pi.neg_apply,
    TangentialCalculus.tensorSurfaceDiv_apply,
    TangentialCalculus.vecSurfaceDiv_eq_sum_scalarTangentialGrad,
    TangentialCalculus.vecSurfaceDiv_eq_sum_scalarTangentialGrad, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TangentialCalculus.scalarTangentialGrad_def, TangentialCalculus.scalarTangentialGrad_def]
  have hgrad : ambientGrad (fun y ↦ (-A y) i j) x = -ambientGrad (fun y ↦ A y i j) x := by
    ext k; rw [ambientGrad_apply, show (fun y ↦ (-A y) i j) = -(fun y ↦ A y i j) from rfl,
      fderiv_neg, neg_apply, Pi.neg_apply, ambientGrad_apply]
  rw [hgrad, mulVec_neg, Pi.neg_apply]

/-- **Standard capillary specialization**: when `ρs = 0`, `dtSigmaMom = 0`, and `vLn = vsn`,
vanishing of `liquidInterfaceMomentumResidual` reduces to `div_Σ S^s + (S^L - S^ξ) n = 0`. -/
theorem liquidInterfaceMomentumResidual_capillary_iff {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρs : (Fin 3 → ℝ) → ℝ} {vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {vsn ρL : ℝ} {vL : Fin 3 → ℝ}
    {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ} (hρs : ∀ y, ρs y = 0) :
    liquidInterfaceMomentumResidual nField 0 ρs vs vτ Ss vsn ρL vsn vL SL Sξ x = 0 ↔
      TangentialCalculus.tensorSurfaceDiv (nField x) Ss x + (SL - Sξ) *ᵥ nField x = 0 := by
  rw [liquidInterfaceMomentumResidual_def, show (fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (vτ y)
      (Ss y)) = fun y ↦ -Ss y from funext fun y ↦ by simp [surfaceMomentumFlux_def, hρs y],
    tensorSurfaceDiv_neg, hρs x]
  simp only [zero_add, mul_zero, zero_mul, zero_smul, add_zero, sub_self]
  constructor <;> intro h
  · exact neg_eq_zero.mp (by simpa only [neg_add, sub_eq_add_neg] using h)
  · rw [show -TangentialCalculus.tensorSurfaceDiv (nField x) Ss x - (SL - Sξ) *ᵥ nField x =
      -(TangentialCalculus.tensorSurfaceDiv (nField x) Ss x + (SL - Sξ) *ᵥ nField x) by abel, h,
      neg_zero]

section ContactLineMomDefs
variable (ρs : Fin 3 → ℝ) (vs vτ : Fin 3 → Fin 3 → ℝ) (vc : Fin 3 → ℝ)
  (Ss : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (ν : Fin 3 → Fin 3 → ℝ)

/-- Strong contact-line momentum residual on `C`. -/
def contactLineMomentumResidual : Fin 3 → ℝ :=
  ∑ i : Fin 3, (ρs i • Matrix.vecMulVec (vs i) (vτ i - vc) - Ss i) *ᵥ ν i

theorem contactLineMomentumResidual_def : contactLineMomentumResidual ρs vs vτ vc Ss ν =
    ∑ i : Fin 3, (ρs i • Matrix.vecMulVec (vs i) (vτ i - vc) - Ss i) *ᵥ ν i := by rfl

@[simp, grind =] theorem contactLineMomentumResidual_apply (k : Fin 3) :
    contactLineMomentumResidual ρs vs vτ vc Ss ν k =
      ∑ i : Fin 3, ((ρs i • Matrix.vecMulVec (vs i) (vτ i - vc) - Ss i) *ᵥ ν i) k := by
  simp [contactLineMomentumResidual_def, Finset.sum_apply]

/-- Expanded vector form of `contactLineMomentumResidual`. -/
theorem contactLineMomentumResidual_eq : contactLineMomentumResidual ρs vs vτ vc Ss ν =
    ∑ i : Fin 3, (dotProduct (vτ i - vc) (ν i) • (ρs i • vs i) - Ss i *ᵥ ν i) := by
  rw [contactLineMomentumResidual_def]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [sub_mulVec, smul_mulVec, TangentialCalculus.vecMulVec_mulVec_real, smul_comm]
end ContactLineMomDefs

/-! ### Spatial Momentum Integration by Parts -/

private def eLp3_me : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
private lemma eLp3_me_apply (x : EuclideanSpace ℝ (Fin 3)) : eLp3_me x = ofEuclidean3 x := rfl
private lemma eLp3_me_symm_apply (v : Fin 3 → ℝ) : eLp3_me.symm v = toEuclidean3 v := rfl
private lemma eLp3_me_single (i : Fin 3) :
    eLp3_me (EuclideanSpace.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
  ext j; simp [eLp3_me, Pi.single_apply, eq_comm]

private lemma continuousOn_dotProduct3_me {α : Type*} [TopologicalSpace α]
    {a b : α → (Fin 3 → ℝ)} {s : Set α} (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun x ↦ dotProduct (a x) (b x)) s := by
  rw [show (fun x ↦ dotProduct (a x) (b x)) = fun x ↦ ∑ i : Fin 3, a x i * b x i from rfl]
  simp_rw [Fin.sum_univ_three]
  exact (((continuousOn_pi.mp ha 0).mul (continuousOn_pi.mp hb 0)).add
    ((continuousOn_pi.mp ha 1).mul (continuousOn_pi.mp hb 1))).add
    ((continuousOn_pi.mp ha 2).mul (continuousOn_pi.mp hb 2))

private lemma divVec_toEuclidean3_comp_me {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u (ofEuclidean3 x)) :
    TauCeti.PDE.divVec (fun y ↦ toEuclidean3 (u (ofEuclidean3 y))) x =
      ambientDivVec u (ofEuclidean3 x) := by
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ eLp3_me.symm (u (eLp3_me y))
  have hFeq : (fun y ↦ toEuclidean3 (u (ofEuclidean3 y))) = F := funext fun y ↦ rfl
  have hu' : DifferentiableAt ℝ u (eLp3_me x) := hu
  have hF_diff : DifferentiableAt ℝ F x :=
    eLp3_me.symm.differentiableAt.comp x (hu'.comp x eLp3_me.differentiableAt)
  rw [hFeq, TauCeti.PDE.divVec_eq_sum_single hF_diff, ambientDivVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp := ((differentiableAt_pi.mp hu' i).hasFDerivAt.comp x eLp3_me.hasFDerivAt).fderiv
  change fderiv ℝ ((fun z ↦ u z i) ∘ eLp3_me) x (EuclideanSpace.single i 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eLp3_me_single,
    eLp3_me_apply]

private lemma contDiffOn_matrix_of_entries {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {W : Set (Fin 3 → ℝ)} (hA : ∀ i j : Fin 3, ContDiffOn ℝ 1 (fun y ↦ A y i j) W) :
    ContDiffOn ℝ 1 A W := by
  rw [matrix_eq_sum_single_me A]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hA i j).smul contDiffOn_const

private lemma contDiffOn_tangentialComp_me {vs nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {W : Set (Fin 3 → ℝ)} (hvs : ContDiffOn ℝ 1 vs W) (hn : ContDiffOn ℝ 1 nField W) :
    ContDiffOn ℝ 1 (fun y ↦ tangentialComp (vs y) (nField y)) W := by
  rw [show (fun y ↦ tangentialComp (vs y) (nField y)) =
      fun y ↦ vs y - (∑ k : Fin 3, nField y k * vs y k) • nField y from
    funext fun y ↦ by rw [tangentialComp_def, tangentProj_mulVec]; rfl]
  have hdot : ContDiffOn ℝ 1 (fun y ↦ ∑ k : Fin 3, nField y k * vs y k) W := by
    simp_rw [Fin.sum_univ_three]
    exact (((contDiffOn_pi.mp hn 0).mul (contDiffOn_pi.mp hvs 0)).add
      ((contDiffOn_pi.mp hn 1).mul (contDiffOn_pi.mp hvs 1))).add
      ((contDiffOn_pi.mp hn 2).mul (contDiffOn_pi.mp hvs 2))
  exact hvs.sub (hdot.smul hn)

private lemma contDiffOn_bulkMomentumFlux (ρ : ℝ) {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {W : Set (Fin 3 → ℝ)}
    (hv : ContDiffOn ℝ 1 v W) (hS : ContDiffOn ℝ 1 S W) :
    ContDiffOn ℝ 1 (fun y ↦ bulkMomentumFlux ρ (v y) (S y)) W :=
  contDiffOn_matrix_of_entries fun i j ↦ by
    rw [show (fun y ↦ bulkMomentumFlux ρ (v y) (S y) i j) =
        fun y ↦ ρ * (v y i * v y j) - matrixEntryCLM_me i j (S y) from
      funext fun y ↦ bulkMomentumFlux_apply _ _ _ _ _]
    exact (contDiffOn_const.mul ((contDiffOn_pi.mp hv i).mul (contDiffOn_pi.mp hv j))).sub
      ((matrixEntryCLM_me i j).contDiff.comp_contDiffOn hS)

private lemma contDiffOn_surfaceMomentumFlux {ρs : (Fin 3 → ℝ) → ℝ}
    {vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {W : Set (Fin 3 → ℝ)} (hρs : ContDiffOn ℝ 1 ρs W) (hvs : ContDiffOn ℝ 1 vs W)
    (hvτ : ContDiffOn ℝ 1 vτ W) (hSs : ContDiffOn ℝ 1 Ss W) :
    ContDiffOn ℝ 1 (fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (vτ y) (Ss y)) W :=
  contDiffOn_matrix_of_entries fun i j ↦ by
    rw [show (fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (vτ y) (Ss y) i j) =
        fun y ↦ ρs y * (vs y i * vτ y j) - matrixEntryCLM_me i j (Ss y) from
      funext fun y ↦ surfaceMomentumFlux_apply _ _ _ _ _ _]
    exact (hρs.mul ((contDiffOn_pi.mp hvs i).mul (contDiffOn_pi.mp hvτ j))).sub
      ((matrixEntryCLM_me i j).contDiff.comp_contDiffOn hSs)

private lemma continuousOn_matrix_mulVec_me {α : Type*} [TopologicalSpace α]
    {A : α → Matrix (Fin 3) (Fin 3) ℝ} {v : α → (Fin 3 → ℝ)} {s : Set α}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) : ContinuousOn (fun y ↦ A y *ᵥ v y) s := by
  refine continuousOn_pi.mpr fun k ↦ ?_
  rw [show (fun y ↦ (A y *ᵥ v y) k) = fun y ↦ matrixEntryCLM_me k 0 (A y) * v y 0 +
      matrixEntryCLM_me k 1 (A y) * v y 1 + matrixEntryCLM_me k 2 (A y) * v y 2 from
    funext fun y ↦ by simp [mulVec, dotProduct, Fin.sum_univ_three]; rfl]
  exact (((matrixEntryCLM_me k 0).continuous.comp_continuousOn hA).mul
    (continuousOn_pi.mp hv 0)).add (((matrixEntryCLM_me k 1).continuous.comp_continuousOn hA).mul
    (continuousOn_pi.mp hv 1)) |>.add
    (((matrixEntryCLM_me k 2).continuous.comp_continuousOn hA).mul (continuousOn_pi.mp hv 2))

private lemma continuousOn_ambientDivTensor {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {W : Set (Fin 3 → ℝ)} (hW : IsOpen W) (hA : ContDiffOn ℝ 1 A W) :
    ContinuousOn (ambientDivTensor A) W := by
  rw [continuousOn_pi]; intro i
  have hrow : ContDiffOn ℝ 1 (fun y j ↦ A y i j) W :=
    contDiffOn_pi.mpr fun j ↦ (matrixEntryCLM_me i j).contDiff.comp_contDiffOn hA
  rw [show (fun z ↦ ambientDivTensor A z i) =
      fun z ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ A y i j) z (Pi.single j 1) from
    funext fun z ↦ ambientDivTensor_apply A z i]; simp_rw [Fin.sum_univ_three]
  have hc (j : Fin 3) : ContinuousOn (fun z ↦ fderiv ℝ (fun y ↦ A y i j) z (Pi.single j 1)) W :=
    ((contDiffOn_pi.mp hrow j).continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  exact ((hc 0).add (hc 1)).add (hc 2)

private lemma frobenius_inner_vecMulVec_eq (a b : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪Matrix.vecMulVec a b, M⟫_ℝ = dotProduct a (M *ᵥ b) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobenius_inner_dirVecSurfaceGrad_eq_of_mulVec_normal_eq_zero
    {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} (hAn : A *ᵥ n = 0)
    (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪A, TangentialCalculus.dirVecSurfaceGrad n Ψ x⟫_ℝ = ⟪A, ambientJacobian Ψ x⟫_ℝ := by
  rw [TangentialCalculus.dirVecSurfaceGrad_def,
    TangentialCalculus.tangentProj_eq_one_sub_normalProj, Matrix.mul_sub, Matrix.mul_one,
    inner_sub_right]
  have h0 : ⟪A, ambientJacobian Ψ x * normalProj n⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ∑ j : Fin 3, A i j * n j = 0 := by simpa [mulVec, dotProduct] using congrFun hAn i
    calc ∑ j : Fin 3, A i j * (ambientJacobian Ψ x * normalProj n) i j
        = ∑ k : Fin 3, ambientJacobian Ψ x i k * n k * ∑ j : Fin 3, A i j * n j := by
          simp only [Matrix.mul_apply, normalProj_apply, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by simp [hi]
  rw [h0, sub_zero]

private lemma curveIntegral_eq_of_zero_outside_me {dΓ C : Set (Fin 3 → ℝ)}
    (hdΓ : MeasurableSet dΓ) (hC : MeasurableSet C) (hsub : C ⊆ dΓ)
    {g : (Fin 3 → ℝ) → ℝ} (h0 : ∀ x ∈ dΓ \ C, g x = 0) :
    (∫ x in dΓ, g x ∂euclideanCurveMeasure) = ∫ x in C, g x ∂euclideanCurveMeasure := by
  rw [← integral_indicator hdΓ, ← integral_indicator hC]; congr 1; ext x
  by_cases hxC : x ∈ C
  · rw [indicator_of_mem (hsub hxC), indicator_of_mem hxC]
  · rw [indicator_of_notMem hxC]; by_cases hxd : x ∈ dΓ
    · rw [indicator_of_mem hxd, h0 x ⟨hxd, hxC⟩]
    · rw [indicator_of_notMem hxd]

private lemma volume_frontier_eq_zero_me {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) : volume (frontier Ω) = 0 := by
  have hlt : μHE[(3 : ℕ) - 1] (frontier Ω) < ⊤ := by
    simpa [TauCeti.PDE.surfaceMeasure_def, hΩ.frontier_interior] using
      TauCeti.PDE.surfaceMeasure_lt_top (by omega : 2 ≤ 3) hΩ.isSmoothBoundedDomain_interior
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 3]
  exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : (3 : ℕ) - 1 < 3)
    (frontier Ω)).resolve_right hlt.ne

private lemma surfaceMeasure_eq_union_interfaces_me {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {Γ₁ Γ₂ : Set (Fin 3 → ℝ)} (hΓ₂ : MeasurableSet Γ₂)
    (hfr : frontier Ω = ofEuclidean3 ⁻¹' (Γ₁ ∪ Γ₂))
    (hnull : euclideanSurfaceMeasure (Γ₁ ∩ Γ₂) = 0) {f : (Fin 3 → ℝ) → ℝ}
    (hf₁ : IntegrableOn f Γ₁ euclideanSurfaceMeasure)
    (hf₂ : IntegrableOn f Γ₂ euclideanSurfaceMeasure) :
    (∫ x, f (ofEuclidean3 x) ∂TauCeti.PDE.surfaceMeasure Ω) =
      (∫ y in Γ₁, f y ∂euclideanSurfaceMeasure) + ∫ y in Γ₂, f y ∂euclideanSurfaceMeasure := by
  have hunion := setIntegral_union₀ (hnull : AEDisjoint _ _ _) hΓ₂.nullMeasurableSet hf₁ hf₂
  have hpre : (WithLp.ofLp ⁻¹' (Γ₁ ∪ Γ₂) : Set (EuclideanSpace ℝ (Fin 3))) = frontier Ω := by
    rw [hfr]; rfl
  rw [← hunion, setIntegral_euclideanSurfaceMeasure, TauCeti.PDE.surfaceMeasure_def, hpre]; rfl

/-- **Bulk Tensor Integration by Parts**: on any compact smooth-boundary domain `Ω ⊆ ℝ³`,
`∫_Ω ⟪A, ∇_x Ψ⟫ = -∫_Ω (div_x A) ⬝ᵥ Ψ + ∫_{∂Ω} (A n_out) ⬝ᵥ Ψ dS`. -/
theorem bulk_tensor_ibp {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) {W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    (hsub : Ω ⊆ ofEuclidean3 ⁻¹' W) {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hA : ContDiffOn ℝ 1 A W) (hΨ : ContDiffOn ℝ 1 Ψ W) :
    (∫ x in Ω, ⟪A (ofEuclidean3 x), ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) =
      -(∫ x in Ω, dotProduct (ambientDivTensor A (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
        ∫ x, dotProduct (A (ofEuclidean3 x) *ᵥ
            ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) (Ψ (ofEuclidean3 x))
          ∂TauCeti.PDE.surfaceMeasure Ω := by
  let u : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ (A y)ᵀ *ᵥ Ψ y
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ eLp3_me.symm (u (eLp3_me x))
  have hu_cd : ContDiffOn ℝ 1 u W := contDiffOn_pi.mpr fun j ↦ by
    change ContDiffOn ℝ 1 (fun y ↦ ∑ i : Fin 3, matrixEntryCLM_me i j (A y) * Ψ y i) W
    exact ContDiffOn.sum fun i _ ↦
      ((matrixEntryCLM_me i j).contDiff.comp_contDiffOn hA).mul (contDiffOn_pi.mp hΨ i)
  have hF_cd : ContDiffOn ℝ 1 F (ofEuclidean3 ⁻¹' W) :=
    eLp3_me.symm.contDiff.comp_contDiffOn (hu_cd.comp eLp3_me.contDiff.contDiffOn fun _ h ↦ h)
  have hgg := TauCeti.PDE.gaussGreen_outward (by omega : 2 ≤ 3) hΩ
    (hW.preimage eLp3_me.continuous) hsub hF_cd
  have hdiv_pt : ∀ x ∈ Ω, TauCeti.PDE.divVec F x =
      dotProduct (ambientDivTensor A (ofEuclidean3 x)) (Ψ (ofEuclidean3 x)) +
        ⟪A (ofEuclidean3 x), ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ := fun x hx ↦ by
    have hd := divVec_toEuclidean3_comp_me (x := x)
      ((hu_cd.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
    have hFeq : F = fun y ↦ toEuclidean3 (u (ofEuclidean3 y)) := funext fun _ ↦ rfl
    rw [hFeq, hd]
    exact ambientDivVec_transpose_mulVec
      ((hA.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
      ((hΨ.contDiffAt (hW.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
  have hint1 : IntegrableOn
      (fun x ↦ dotProduct (ambientDivTensor A (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) Ω :=
    (continuousOn_dotProduct3_me
      ((continuousOn_ambientDivTensor hW hA).comp eLp3_me.continuous.continuousOn hsub)
      (hΨ.continuousOn.comp eLp3_me.continuous.continuousOn hsub)).integrableOn_compact hΩ.isCompact
  have hint2 : IntegrableOn
      (fun x ↦ ⟪A (ofEuclidean3 x), ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) Ω :=
    ((hA.continuousOn.comp eLp3_me.continuous.continuousOn hsub).inner
      ((TangentialCalculus.continuousOn_ambientJacobian_of_contDiffOn hW hΨ).comp
        eLp3_me.continuous.continuousOn hsub)).integrableOn_compact hΩ.isCompact
  rw [setIntegral_congr_fun hΩ.isClosed.measurableSet hdiv_pt, integral_add hint1 hint2] at hgg
  have hrhs : (∫ x, ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ
      ∂TauCeti.PDE.surfaceMeasure Ω) = ∫ x, dotProduct (A (ofEuclidean3 x) *ᵥ
        ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) (Ψ (ofEuclidean3 x))
        ∂TauCeti.PDE.surfaceMeasure Ω := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have h1 : F x = toEuclidean3 ((A (ofEuclidean3 x))ᵀ *ᵥ Ψ (ofEuclidean3 x)) := by
      simp [F, u, eLp3_me_apply, eLp3_me_symm_apply, toEuclidean3_def]
    change ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ = _
    rw [h1, ← toEuclidean3_ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x),
      inner_toEuclidean3_eq_dotProduct, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose]
  rw [hrhs] at hgg; linarith

private lemma bulk_neg_tensor_ibp {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) {W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    (hsub : Ω ⊆ ofEuclidean3 ⁻¹' W) {SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hSG : ContDiffOn ℝ 1 SG W) (hΨ : ContDiffOn ℝ 1 Ψ W) :
    (∫ x in Ω, ⟪-SG (ofEuclidean3 x), ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) =
      (∫ x in Ω, dotProduct (ambientDivTensor SG (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
        ∫ x, dotProduct ((-SG (ofEuclidean3 x)) *ᵥ
            ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) (Ψ (ofEuclidean3 x))
          ∂TauCeti.PDE.surfaceMeasure Ω := by
  have h := bulk_tensor_ibp hΩ hW hsub (hSG.neg : ContDiffOn ℝ 1 (fun y ↦ -SG y) W) hΨ
  have hdiv : (∫ x in Ω, dotProduct (ambientDivTensor (fun y ↦ -SG y) (ofEuclidean3 x))
      (Ψ (ofEuclidean3 x))) =
      -∫ x in Ω, dotProduct (ambientDivTensor SG (ofEuclidean3 x)) (Ψ (ofEuclidean3 x)) := by
    rw [← integral_neg]; exact setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ by
      rw [ambientDivTensor_neg, neg_dotProduct]
  rw [hdiv, neg_neg] at h; exact h

/-- **Interfacial Momentum Integration by Parts**: on any compact oriented `C²` surface
`(Γ, dΓ, nField, nBdry)` with in-plane stress `S^s` and test field `Ψ` vanishing on `dΓ \ C`. -/
theorem interface_momentum_ibp {Γ dΓ C : Set (Fin 3 → ℝ)}
    {nField nBdry vs Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs : (Fin 3 → ℝ) → ℝ}
    {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] (hΓW : Γ ⊆ W) (hC : MeasurableSet C)
    (hC_sub : C ⊆ dΓ)
    (hΨ_bdry : ∀ x ∈ dΓ \ C, Ψ x = 0) (hSs_inPlane : ∀ x ∈ Γ, IsInPlaneTensor (nField x) (Ss x))
    (hn : ContDiffOn ℝ 1 nField W) (hρs : ContDiffOn ℝ 1 ρs W) (hvs : ContDiffOn ℝ 1 vs W)
    (hSs : ContDiffOn ℝ 1 Ss W) (hΨ : ContDiffOn ℝ 1 Ψ W) :
    (∫ x in Γ, ⟪surfaceMomentumFlux (ρs x) (vs x) (vs x) (Ss x), ambientJacobian Ψ x⟫_ℝ
        ∂euclideanSurfaceMeasure) =
      -(∫ x in Γ, dotProduct (TangentialCalculus.tensorSurfaceDiv (nField x)
          (fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (tangentialComp (vs y) (nField y)) (Ss y)) x)
          (Ψ x) ∂euclideanSurfaceMeasure) -
        (∫ x in C, dotProduct (surfaceMomentumFlux (ρs x) (vs x)
            (tangentialComp (vs x) (nField x)) (Ss x) *ᵥ (-nBdry x)) (Ψ x)
          ∂euclideanCurveMeasure) +
        ∫ x in Γ, ρs x * normalComp (vs x) (nField x) *
          dotProduct (vs x) (ambientJacobian Ψ x *ᵥ nField x) ∂euclideanSurfaceMeasure := by
  let vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ tangentialComp (vs y) (nField y)
  let A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun y ↦ surfaceMomentumFlux (ρs y) (vs y) (vτ y) (Ss y)
  have hA := contDiffOn_surfaceMomentumFlux hρs hvs (contDiffOn_tangentialComp_me hvs hn) hSs
  have hAn : ∀ x ∈ Γ, A x *ᵥ nField x = 0 := fun x hx ↦ by
    have htan := dotProduct_tangentialComp_normal (hS.isUnitNormal_on_surface x hx) (vs x)
    rw [show A x = ρs x • Matrix.vecMulVec (vs x) (vτ x) - Ss x from
      surfaceMomentumFlux_def _ _ _ _, sub_mulVec, smul_mulVec,
      TangentialCalculus.vecMulVec_mulVec_real, htan, zero_smul, smul_zero, zero_sub,
      (hSs_inPlane x hx).1, neg_zero]
  have hdiv := TangentialCalculus.surfaceDivTheorem_tensor_of_contDiffOn (dΓ := dΓ) (nBdry := nBdry)
    hW hΓW hn hA hΨ
  have hcurv0 : (∫ x in Γ, TangentialCalculus.meanCurvature nField x *
      dotProduct ((A x)ᵀ *ᵥ Ψ x) (nField x) ∂euclideanSurfaceMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hAn x hx,
        zero_dotProduct, mul_zero]
  have hbdry : (∫ x in dΓ, dotProduct (A x *ᵥ nBdry x) (Ψ x) ∂euclideanCurveMeasure) =
      -(∫ x in C, dotProduct (A x *ᵥ (-nBdry x)) (Ψ x) ∂euclideanCurveMeasure) := by
    rw [curveIntegral_eq_of_zero_outside_me hS.measurableSet_bdry hC hC_sub
      fun x hx ↦ by rw [hΨ_bdry x hx, dotProduct_zero], ← integral_neg]
    exact setIntegral_congr_fun hC fun x _ ↦ by simp [mulVec, dotProduct]
  rw [hcurv0, zero_add, hbdry] at hdiv
  have hdecomp : ∀ x ∈ Γ,
      ⟪surfaceMomentumFlux (ρs x) (vs x) (vs x) (Ss x), ambientJacobian Ψ x⟫_ℝ =
        ⟪A x, TangentialCalculus.dirVecSurfaceGrad (nField x) Ψ x⟫_ℝ + ρs x *
          normalComp (vs x) (nField x) * dotProduct (vs x) (ambientJacobian Ψ x *ᵥ nField x) :=
    fun x hx ↦ by
      have hmat : surfaceMomentumFlux (ρs x) (vs x) (vs x) (Ss x) =
          A x + (ρs x * normalComp (vs x) (nField x)) • Matrix.vecMulVec (vs x) (nField x) := by
        conv_lhs => arg 3; rw [eq_tangentialComp_add_normalComp (vs x) (nField x)]
        ext i j; simp [A, vτ, surfaceMomentumFlux_apply, Matrix.vecMulVec_apply]; ring
      rw [hmat, inner_add_left, frobenius_inner_dirVecSurfaceGrad_eq_of_mulVec_normal_eq_zero
        (hAn x hx), Matrix.frobenius_inner_smul_left, frobenius_inner_vecMulVec_eq]
      simp only [starRingEnd_apply, star_trivial, mul_assoc]
  have hint_tan : IntegrableOn
      (fun x ↦ ⟪A x, TangentialCalculus.dirVecSurfaceGrad (nField x) Ψ x⟫_ℝ)
      Γ euclideanSurfaceMeasure :=
    hS.integrableOn_surface_of_continuousOn ((hA.continuousOn.mono hΓW).inner
      ((TangentialCalculus.continuousOn_dirVecSurfaceGrad_of_contDiffOn hW
        hn.continuousOn hΨ).mono hΓW))
  have hint_norm : IntegrableOn (fun x ↦ ρs x * normalComp (vs x) (nField x) *
      dotProduct (vs x) (ambientJacobian Ψ x *ᵥ nField x)) Γ euclideanSurfaceMeasure := by
    rw [show (fun x ↦ ρs x * normalComp (vs x) (nField x) *
        dotProduct (vs x) (ambientJacobian Ψ x *ᵥ nField x)) = fun x ↦
        ρs x * dotProduct (vs x) (nField x) * dotProduct (vs x) (ambientJacobian Ψ x *ᵥ nField x)
      from funext fun x ↦ by rw [normalComp_apply]]
    exact hS.integrableOn_surface_of_continuousOn
      (((hρs.continuousOn.mono hΓW).mul (continuousOn_dotProduct3_me
        (hvs.continuousOn.mono hΓW) (hn.continuousOn.mono hΓW))).mul
        (continuousOn_dotProduct3_me (hvs.continuousOn.mono hΓW) (continuousOn_matrix_mulVec_me
          ((TangentialCalculus.continuousOn_ambientJacobian_of_contDiffOn hW hΨ).mono hΓW)
          (hn.continuousOn.mono hΓW))))
  rw [setIntegral_congr_fun hS.measurableSet_surface hdecomp, integral_add hint_tan hint_norm]
  linarith

/-- **Three-Phase Spatial Momentum Integration by Parts (Smooth Domains & Interfaces)**. -/
theorem spatialMomentumFluxPairing_eq_ibp {ΩL ΩS ΩG : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩL : TauCeti.PDE.IsCompactSmoothDomain ΩL) (hΩS : TauCeti.PDE.IsCompactSmoothDomain ΩS)
    (hΩG : TauCeti.PDE.IsCompactSmoothDomain ΩG) {S_face dS_face : Fin 3 → Set (Fin 3 → ℝ)}
    {C : Set (Fin 3 → ℝ)} {nField nBdry vs : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρs : Fin 3 → (Fin 3 → ℝ) → ℝ} {Ss : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    [hSurf : ∀ i : Fin 3, IsCompactOrientedC2Surface (S_face i) (dS_face i) (nField i) (nBdry i)]
    {W : Set (Fin 3 → ℝ)} (hW : IsOpen W) (hΩLW : ΩL ⊆ ofEuclidean3 ⁻¹' W)
    (hΩSW : ΩS ⊆ ofEuclidean3 ⁻¹' W) (hΩGW : ΩG ⊆ ofEuclidean3 ⁻¹' W) (hSW : ∀ i, S_face i ⊆ W)
    (hC : MeasurableSet C) (hC_sub : ∀ i, C ⊆ dS_face i) (ρL ρS : ℝ)
    {vL vS Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {SL SS SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hΨ_bdry : ∀ i, ∀ x ∈ dS_face i \ C, Ψ x = 0)
    (hSs_inPlane : ∀ i, ∀ x ∈ S_face i, IsInPlaneTensor (nField i x) (Ss i x))
    (hvL : ContDiffOn ℝ 1 vL W) (hvS : ContDiffOn ℝ 1 vS W) (hSL : ContDiffOn ℝ 1 SL W)
    (hSS : ContDiffOn ℝ 1 SS W) (hSG : ContDiffOn ℝ 1 SG W) (hΨ : ContDiffOn ℝ 1 Ψ W)
    (hn : ∀ i, ContDiffOn ℝ 1 (nField i) W) (hρs : ∀ i, ContDiffOn ℝ 1 (ρs i) W)
    (hvs : ∀ i, ContDiffOn ℝ 1 (vs i) W) (hSs : ∀ i, ContDiffOn ℝ 1 (Ss i) W) :
    spatialMomentumFluxPairing ΩL ΩS ΩG S_face ρL ρS vL vS SL SS SG ρs vs Ss Ψ =
      -(∫ x in ΩL, dotProduct (ambientDivTensor (fun y ↦ bulkMomentumFlux ρL (vL y) (SL y))
          (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) -
        (∫ x in ΩS, dotProduct (ambientDivTensor (fun y ↦ bulkMomentumFlux ρS (vS y) (SS y))
          (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
        (∫ x in ΩG, dotProduct (ambientDivTensor SG (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
        (∫ x, dotProduct (bulkMomentumFlux ρL (vL (ofEuclidean3 x)) (SL (ofEuclidean3 x)) *ᵥ
            ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩL x)) (Ψ (ofEuclidean3 x))
          ∂TauCeti.PDE.surfaceMeasure ΩL) +
        (∫ x, dotProduct (bulkMomentumFlux ρS (vS (ofEuclidean3 x)) (SS (ofEuclidean3 x)) *ᵥ
            ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩS x)) (Ψ (ofEuclidean3 x))
          ∂TauCeti.PDE.surfaceMeasure ΩS) -
        (∫ x, dotProduct (SG (ofEuclidean3 x) *ᵥ
            ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩG x)) (Ψ (ofEuclidean3 x))
          ∂TauCeti.PDE.surfaceMeasure ΩG) -
        ∑ i : Fin 3,
          ((∫ x in S_face i, dotProduct (TangentialCalculus.tensorSurfaceDiv (nField i x)
              (fun y ↦ surfaceMomentumFlux (ρs i y) (vs i y)
                (tangentialComp (vs i y) (nField i y)) (Ss i y)) x) (Ψ x)
              ∂euclideanSurfaceMeasure) +
            (∫ x in C, dotProduct (surfaceMomentumFlux (ρs i x) (vs i x)
                (tangentialComp (vs i x) (nField i x)) (Ss i x) *ᵥ (-nBdry i x)) (Ψ x)
              ∂euclideanCurveMeasure) -
            ∫ x in S_face i, ρs i x * normalComp (vs i x) (nField i x) *
              dotProduct (vs i x) (ambientJacobian Ψ x *ᵥ nField i x)
              ∂euclideanSurfaceMeasure) := by
  have hL := bulk_tensor_ibp hΩL hW hΩLW (contDiffOn_bulkMomentumFlux ρL hvL hSL) hΨ
  have hS := bulk_tensor_ibp hΩS hW hΩSW (contDiffOn_bulkMomentumFlux ρS hvS hSS) hΨ
  have hG := bulk_neg_tensor_ibp hΩG hW hΩGW hSG hΨ
  have hGbdry : (∫ x, dotProduct ((-SG (ofEuclidean3 x)) *ᵥ
      ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩG x)) (Ψ (ofEuclidean3 x))
      ∂TauCeti.PDE.surfaceMeasure ΩG) = -∫ x, dotProduct (SG (ofEuclidean3 x) *ᵥ
        ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩG x)) (Ψ (ofEuclidean3 x))
        ∂TauCeti.PDE.surfaceMeasure ΩG := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [mulVec, dotProduct])
  have hface (i : Fin 3) := interface_momentum_ibp (dΓ := dS_face i) (nBdry := nBdry i)
    hW (hSW i) hC (hC_sub i) (hΨ_bdry i) (hSs_inPlane i) (hn i) (hρs i) (hvs i) (hSs i) hΨ
  rw [hGbdry] at hG; rw [spatialMomentumFluxPairing_apply, hL, hS, hG]
  simp only [hface, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring

/-- **Three-Phase Interface-Jump Spatial Momentum Integration by Parts**: on smooth `ΩL, ΩS`
inside container `Ωtot` with `ΩG =ᵐ[volume] Ωtot \ (ΩL ∪ ΩS)` and `Ψ = 0` on `frontier Ωtot`. -/
theorem spatialMomentumFluxPairing_eq_ibp_threePhaseJumps
    {ΩL ΩS ΩG Ωtot : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩL : TauCeti.PDE.IsCompactSmoothDomain ΩL) (hΩS : TauCeti.PDE.IsCompactSmoothDomain ΩS)
    (hΩtot : TauCeti.PDE.IsCompactSmoothDomain Ωtot) {S_face dS_face : Fin 3 → Set (Fin 3 → ℝ)}
    {C : Set (Fin 3 → ℝ)} {nField nBdry vs : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρs : Fin 3 → (Fin 3 → ℝ) → ℝ} {Ss : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    [hSurf : ∀ i : Fin 3, IsCompactOrientedC2Surface (S_face i) (dS_face i) (nField i) (nBdry i)]
    {W : Set (Fin 3 → ℝ)} (hW : IsOpen W) (hΩtotW : Ωtot ⊆ ofEuclidean3 ⁻¹' W)
    (hSW : ∀ i, S_face i ⊆ W) (hdisj_LS : Disjoint (interior ΩL) (interior ΩS))
    (hsub_tot : ΩL ∪ ΩS ⊆ interior Ωtot)
    (hΩG : ΩG =ᵐ[volume] (Ωtot \ (ΩL ∪ ΩS) : Set (EuclideanSpace ℝ (Fin 3))))
    (hfrL : frontier ΩL = ofEuclidean3 ⁻¹' (S_face 0 ∪ S_face 1))
    (hfrS : frontier ΩS = ofEuclidean3 ⁻¹' (S_face 1 ∪ S_face 2))
    (hnullL : euclideanSurfaceMeasure (S_face 0 ∩ S_face 1) = 0)
    (hnullS : euclideanSurfaceMeasure (S_face 1 ∩ S_face 2) = 0)
    (hnL0 : ∀ x ∈ S_face 0,
      ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩL (toEuclidean3 x)) = nField 0 x)
    (hnL1 : ∀ x ∈ S_face 1,
      ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩL (toEuclidean3 x)) = nField 1 x)
    (hnS1 : ∀ x ∈ S_face 1,
      ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩS (toEuclidean3 x)) = nField 1 x)
    (hnS2 : ∀ x ∈ S_face 2,
      ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩS (toEuclidean3 x)) = nField 2 x)
    (hC : MeasurableSet C) (hC_sub : ∀ i, C ⊆ dS_face i) (ρL ρS : ℝ)
    {vL vS Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {SL SS SG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hΨ_tot : ∀ x ∈ frontier Ωtot, Ψ (ofEuclidean3 x) = 0)
    (hΨ_bdry : ∀ i, ∀ x ∈ dS_face i \ C, Ψ x = 0)
    (hSs_inPlane : ∀ i, ∀ x ∈ S_face i, IsInPlaneTensor (nField i x) (Ss i x))
    (hvL : ContDiffOn ℝ 1 vL W) (hvS : ContDiffOn ℝ 1 vS W) (hSL : ContDiffOn ℝ 1 SL W)
    (hSS : ContDiffOn ℝ 1 SS W) (hSG : ContDiffOn ℝ 1 SG W) (hΨ : ContDiffOn ℝ 1 Ψ W)
    (hn : ∀ i, ContDiffOn ℝ 1 (nField i) W) (hρs : ∀ i, ContDiffOn ℝ 1 (ρs i) W)
    (hvs : ∀ i, ContDiffOn ℝ 1 (vs i) W) (hSs : ∀ i, ContDiffOn ℝ 1 (Ss i) W) :
    spatialMomentumFluxPairing ΩL ΩS ΩG S_face ρL ρS vL vS SL SS SG ρs vs Ss Ψ =
      -(∫ x in ΩL, dotProduct (ambientDivTensor (fun y ↦ bulkMomentumFlux ρL (vL y) (SL y))
          (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) -
        (∫ x in ΩS, dotProduct (ambientDivTensor (fun y ↦ bulkMomentumFlux ρS (vS y) (SS y))
          (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) +
        (∫ x in ΩG, dotProduct (ambientDivTensor SG (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) -
        (∫ x in S_face 0, dotProduct ((bulkMomentumFlux ρL (vL x) (SL x) + SG x) *ᵥ nField 0 x)
            (Ψ x) ∂euclideanSurfaceMeasure) -
        (∫ x in S_face 1, dotProduct ((bulkMomentumFlux ρL (vL x) (SL x) -
            bulkMomentumFlux ρS (vS x) (SS x)) *ᵥ nField 1 x) (Ψ x) ∂euclideanSurfaceMeasure) +
        (∫ x in S_face 2, dotProduct ((SG x + bulkMomentumFlux ρS (vS x) (SS x)) *ᵥ nField 2 x)
            (Ψ x) ∂euclideanSurfaceMeasure) -
        ∑ i : Fin 3,
          ((∫ x in S_face i, dotProduct (TangentialCalculus.tensorSurfaceDiv (nField i x)
              (fun y ↦ surfaceMomentumFlux (ρs i y) (vs i y)
                (tangentialComp (vs i y) (nField i y)) (Ss i y)) x) (Ψ x)
              ∂euclideanSurfaceMeasure) +
            (∫ x in C, dotProduct (surfaceMomentumFlux (ρs i x) (vs i x)
                (tangentialComp (vs i x) (nField i x)) (Ss i x) *ᵥ (-nBdry i x)) (Ψ x)
              ∂euclideanCurveMeasure) -
            ∫ x in S_face i, ρs i x * normalComp (vs i x) (nField i x) *
              dotProduct (vs i x) (ambientJacobian Ψ x *ᵥ nField i x)
              ∂euclideanSurfaceMeasure) := by
  have hΩLW := (subset_union_left.trans (hsub_tot.trans interior_subset)).trans hΩtotW
  have hΩSW := (subset_union_right.trans (hsub_tot.trans interior_subset)).trans hΩtotW
  have hSG_neg : ContDiffOn ℝ 1 (fun y ↦ -SG y) W := hSG.neg
  have hL := bulk_tensor_ibp hΩL hW hΩLW (contDiffOn_bulkMomentumFlux ρL hvL hSL) hΨ
  have hS := bulk_tensor_ibp hΩS hW hΩSW (contDiffOn_bulkMomentumFlux ρS hvS hSS) hΨ
  have hG_set_split {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContinuousOn f Ωtot) :
      (∫ x in ΩG, f x) = (∫ x in Ωtot, f x) - ((∫ x in ΩL, f x) + (∫ x in ΩS, f x)) := by
    have hdisj_LS_ae : AEDisjoint volume ΩL ΩS := by
      refine measure_mono_null (fun x ⟨hxL, hxS⟩ ↦ ?_)
        (measure_union_null (volume_frontier_eq_zero_me hΩL) (volume_frontier_eq_zero_me hΩS))
      by_cases hfxL : x ∈ frontier ΩL
      · exact Or.inl hfxL
      · have hxintL : x ∈ interior ΩL := by
          by_contra hni; exact hfxL (hΩL.frontier_eq_diff.symm ▸ ⟨hxL, hni⟩)
        exact Or.inr
          (hΩS.frontier_eq_diff.symm ▸ ⟨hxS, Disjoint.notMem_of_mem_left hdisj_LS hxintL⟩)
    have hL_int : IntegrableOn f ΩL volume :=
      (hf.mono (subset_union_left.trans (hsub_tot.trans interior_subset))).integrableOn_compact
        hΩL.isCompact
    have hS_int : IntegrableOn f ΩS volume :=
      (hf.mono (subset_union_right.trans (hsub_tot.trans interior_subset))).integrableOn_compact
        hΩS.isCompact
    have hunion_int : (∫ x in Ωtot, f x) =
        (∫ x in Ωtot \ (ΩL ∪ ΩS), f x) + (∫ x in ΩL ∪ ΩS, f x) := by
      conv_lhs => rw [(Set.sdiff_union_of_subset (hsub_tot.trans interior_subset)).symm]
      exact setIntegral_union disjoint_sdiff_self_left
        (hΩL.isClosed.union hΩS.isClosed).measurableSet
        ((hf.integrableOn_compact hΩtot.isCompact).mono_set Set.sdiff_subset)
        (hL_int.union hS_int)
    have hLS_sum := setIntegral_union₀ hdisj_LS_ae hΩS.isClosed.nullMeasurableSet hL_int hS_int
    rw [setIntegral_congr_set hΩG]; linarith
  have hSG_fl : ContinuousOn (fun x ↦ ⟪-SG (ofEuclidean3 x), ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ)
      Ωtot := (hSG_neg.continuousOn.comp eLp3_me.continuous.continuousOn hΩtotW).inner
      ((TangentialCalculus.continuousOn_ambientJacobian_of_contDiffOn hW hΨ).comp
        eLp3_me.continuous.continuousOn hΩtotW)
  have hSG_div_c : ContinuousOn
      (fun x ↦ dotProduct (ambientDivTensor SG (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) Ωtot :=
    continuousOn_dotProduct3_me
      ((continuousOn_ambientDivTensor hW hSG).comp eLp3_me.continuous.continuousOn hΩtotW)
      (hΨ.continuousOn.comp eLp3_me.continuous.continuousOn hΩtotW)
  have hGtot := bulk_neg_tensor_ibp hΩtot hW hΩtotW hSG hΨ
  have hGL := bulk_neg_tensor_ibp hΩL hW hΩLW hSG hΨ
  have hGS := bulk_neg_tensor_ibp hΩS hW hΩSW hSG hΨ
  have htot0 : (∫ x, dotProduct ((-SG (ofEuclidean3 x)) *ᵥ
      ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal Ωtot x)) (Ψ (ofEuclidean3 x))
      ∂TauCeti.PDE.surfaceMeasure Ωtot) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ωtot] with x hx; simp [hΨ_tot x hx]
  rw [htot0, add_zero] at hGtot
  have hint_face (j : Fin 3) {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
      (hA : ContDiffOn ℝ 1 A W) : IntegrableOn (fun y ↦ dotProduct (A y *ᵥ nField j y) (Ψ y))
        (S_face j) euclideanSurfaceMeasure :=
    (hSurf j).integrableOn_surface_of_continuousOn
      (continuousOn_dotProduct3_me (continuousOn_matrix_mulVec_me (hA.continuousOn.mono (hSW j))
        ((hn j).continuousOn.mono (hSW j))) (hΨ.continuousOn.mono (hSW j)))
  have hbdry_split {Ω : Set (EuclideanSpace ℝ (Fin 3))}
      (nB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (hA : ContDiffOn ℝ 1 A W)
      (nT : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hnT : ∀ j, ContinuousOn (nT j) (S_face j))
      {i₁ i₂ : Fin 3} (hfr : frontier Ω = ofEuclidean3 ⁻¹' (S_face i₁ ∪ S_face i₂))
      (hnull : euclideanSurfaceMeasure (S_face i₁ ∩ S_face i₂) = 0)
      (hn₁ : ∀ x ∈ S_face i₁, ofEuclidean3 (nB (toEuclidean3 x)) = nT i₁ x)
      (hn₂ : ∀ x ∈ S_face i₂, ofEuclidean3 (nB (toEuclidean3 x)) = nT i₂ x) :
      (∫ x, dotProduct (A (ofEuclidean3 x) *ᵥ ofEuclidean3 (nB x)) (Ψ (ofEuclidean3 x))
          ∂TauCeti.PDE.surfaceMeasure Ω) =
        (∫ y in S_face i₁, dotProduct (A y *ᵥ nT i₁ y) (Ψ y) ∂euclideanSurfaceMeasure) +
          ∫ y in S_face i₂, dotProduct (A y *ᵥ nT i₂ y) (Ψ y) ∂euclideanSurfaceMeasure := by
    let f : (Fin 3 → ℝ) → ℝ :=
      fun y ↦ dotProduct (A y *ᵥ ofEuclidean3 (nB (toEuclidean3 y))) (Ψ y)
    have hf_int (j : Fin 3) (hnj : ∀ x ∈ S_face j, ofEuclidean3 (nB (toEuclidean3 x)) = nT j x) :
        IntegrableOn f (S_face j) euclideanSurfaceMeasure :=
      ((hSurf j).integrableOn_surface_of_continuousOn (continuousOn_dotProduct3_me
        (continuousOn_matrix_mulVec_me (hA.continuousOn.mono (hSW j)) (hnT j))
        (hΨ.continuousOn.mono (hSW j)))).congr_fun
        (fun y hy ↦ by dsimp only [f]; rw [hnj y hy]) (hSurf j).measurableSet_surface
    have h := surfaceMeasure_eq_union_interfaces_me (hSurf i₂).measurableSet_surface hfr hnull
      (hf_int i₁ hn₁) (hf_int i₂ hn₂)
    simp only [f, toEuclidean3_ofEuclidean3] at h; rw [h]; congr 1
    · exact setIntegral_congr_fun (hSurf i₁).measurableSet_surface fun y hy ↦ by rw [hn₁ y hy]
    · exact setIntegral_congr_fun (hSurf i₂).measurableSet_surface fun y hy ↦ by rw [hn₂ y hy]
  have hneg_L (j : Fin 3) (hj : ∀ x ∈ S_face j,
      ofEuclidean3 (TauCeti.PDE.boundaryInwardUnitNormal ΩL (toEuclidean3 x)) = nField j x) :
      ∀ x ∈ S_face j, ofEuclidean3 (TauCeti.PDE.boundaryOutwardUnitNormal ΩL (toEuclidean3 x)) =
        -nField j x := fun x hx ↦ by rw [TauCeti.PDE.boundaryOutwardUnitNormal_def, ← hj x hx]; rfl
  have hn_neg_c (j : Fin 3) : ContinuousOn (fun y ↦ -nField j y) (S_face j) :=
    ((hn j).continuousOn.mono (hSW j)).neg
  have hL_bdry := hbdry_split (TauCeti.PDE.boundaryOutwardUnitNormal ΩL)
    (fun y ↦ bulkMomentumFlux ρL (vL y) (SL y)) (contDiffOn_bulkMomentumFlux ρL hvL hSL)
    (fun j y ↦ -nField j y) hn_neg_c hfrL hnullL (hneg_L 0 hnL0) (hneg_L 1 hnL1)
  have hS_bdry := hbdry_split (TauCeti.PDE.boundaryOutwardUnitNormal ΩS)
    (fun y ↦ bulkMomentumFlux ρS (vS y) (SS y)) (contDiffOn_bulkMomentumFlux ρS hvS hSS)
    nField (fun j ↦ (hn j).continuousOn.mono (hSW j)) hfrS hnullS hnS1 hnS2
  have hGL_bdry := hbdry_split (TauCeti.PDE.boundaryOutwardUnitNormal ΩL)
    (fun y ↦ -SG y) hSG_neg (fun j y ↦ -nField j y) hn_neg_c hfrL hnullL
    (hneg_L 0 hnL0) (hneg_L 1 hnL1)
  have hGS_bdry := hbdry_split (TauCeti.PDE.boundaryOutwardUnitNormal ΩS)
    (fun y ↦ -SG y) hSG_neg nField (fun j ↦ (hn j).continuousOn.mono (hSW j)) hfrS hnullS
    hnS1 hnS2
  have hface (i : Fin 3) := interface_momentum_ibp (dΓ := dS_face i) (nBdry := nBdry i)
    hW (hSW i) hC (hC_sub i) (hΨ_bdry i) (hSs_inPlane i) (hn i) (hρs i) (hvs i) (hSs i) hΨ
  have hneg_n (j : Fin 3) (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
      (∫ y in S_face j, dotProduct (A y *ᵥ (-nField j y)) (Ψ y) ∂euclideanSurfaceMeasure) =
        -∫ y in S_face j, dotProduct (A y *ᵥ nField j y) (Ψ y) ∂euclideanSurfaceMeasure := by
    rw [← integral_neg]; exact setIntegral_congr_fun (hSurf j).measurableSet_surface fun y _ ↦ by
      simp [mulVec, dotProduct]
  have hneg_sg (j : Fin 3) :
      (∫ y in S_face j, dotProduct ((-SG y) *ᵥ nField j y) (Ψ y) ∂euclideanSurfaceMeasure) =
        -∫ y in S_face j, dotProduct (SG y *ᵥ nField j y) (Ψ y) ∂euclideanSurfaceMeasure := by
    rw [← integral_neg]; exact setIntegral_congr_fun (hSurf j).measurableSet_surface fun y _ ↦ by
      simp [mulVec, dotProduct]
  have hG_flux : (∫ x in ΩG, ⟪-SG (ofEuclidean3 x), ambientJacobian Ψ (ofEuclidean3 x)⟫_ℝ) =
      (∫ x in ΩG, dotProduct (ambientDivTensor SG (ofEuclidean3 x)) (Ψ (ofEuclidean3 x))) -
        (∫ x in S_face 0, dotProduct (SG x *ᵥ nField 0 x) (Ψ x) ∂euclideanSurfaceMeasure) +
        ∫ x in S_face 2, dotProduct (SG x *ᵥ nField 2 x) (Ψ x) ∂euclideanSurfaceMeasure := by
    rw [hG_set_split hSG_fl, hG_set_split hSG_div_c, hGtot, hGL, hGS, hGL_bdry, hGS_bdry,
      hneg_n 0 (fun y ↦ -SG y), hneg_n 1 (fun y ↦ -SG y), hneg_sg 0, hneg_sg 1, hneg_sg 2]; ring
  have hadd_face (j : Fin 3) {A B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
      (hA : ContDiffOn ℝ 1 A W) (hB : ContDiffOn ℝ 1 B W) :
      (∫ x in S_face j, dotProduct ((A x + B x) *ᵥ nField j x) (Ψ x) ∂euclideanSurfaceMeasure) =
        (∫ x in S_face j, dotProduct (A x *ᵥ nField j x) (Ψ x) ∂euclideanSurfaceMeasure) +
          ∫ x in S_face j, dotProduct (B x *ᵥ nField j x) (Ψ x) ∂euclideanSurfaceMeasure := by
    rw [← integral_add (hint_face j hA) (hint_face j hB)]
    exact setIntegral_congr_fun (hSurf j).measurableSet_surface fun x _ ↦ by
      rw [add_mulVec, add_dotProduct]
  have hj1 : (∫ x in S_face 1, dotProduct ((bulkMomentumFlux ρL (vL x) (SL x) -
      bulkMomentumFlux ρS (vS x) (SS x)) *ᵥ nField 1 x) (Ψ x) ∂euclideanSurfaceMeasure) =
      (∫ x in S_face 1, dotProduct (bulkMomentumFlux ρL (vL x) (SL x) *ᵥ nField 1 x) (Ψ x)
          ∂euclideanSurfaceMeasure) -
        ∫ x in S_face 1, dotProduct (bulkMomentumFlux ρS (vS x) (SS x) *ᵥ nField 1 x) (Ψ x)
          ∂euclideanSurfaceMeasure := by
    rw [← integral_sub (hint_face 1 (contDiffOn_bulkMomentumFlux ρL hvL hSL))
      (hint_face 1 (contDiffOn_bulkMomentumFlux ρS hvS hSS))]
    exact setIntegral_congr_fun (hSurf 1).measurableSet_surface fun x _ ↦ by
      rw [sub_mulVec, sub_dotProduct]
  rw [spatialMomentumFluxPairing_apply, hL, hS, hG_flux, hL_bdry, hS_bdry,
    hneg_n 0 (fun y ↦ bulkMomentumFlux ρL (vL y) (SL y)),
    hneg_n 1 (fun y ↦ bulkMomentumFlux ρL (vL y) (SL y)),
    hadd_face 0 (contDiffOn_bulkMomentumFlux ρL hvL hSL) hSG, hj1,
    hadd_face 2 hSG (contDiffOn_bulkMomentumFlux ρS hvS hSS)]
  simp only [hface, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring

end MomentumEquations

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section MomentumWitnesses

/-- Curved-surface Young–Laplace non-vacuity witness on the doubly curved upper sphere patch
`Γ ⊂ 𝕊²` (`κ = 2`, `0 < euclideanSurfaceMeasure Γ`). -/
theorem exists_nonvacuous_curvedCapillaryBalance :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (SL Sξ : Matrix (Fin 3) (Fin 3) ℝ)
      (_ : IsCompactOrientedC2Surface Γ dΓ nField nBdry),
      0 < euclideanSurfaceMeasure Γ ∧
        (∀ x ∈ Γ, meanCurvature nField x ≠ 0 ∧ Ss x ≠ 0 ∧ IsInPlaneTensor (nField x) (Ss x)) ∧
        ∀ x ∈ Γ, liquidInterfaceMomentumResidual nField 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) Ss 0 1 0 0 SL Sξ x = 0 := by
  let a : Fin 2 → ℝ := ![-1 / 2, -1 / 2]; let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hlt : ∀ α : Fin 2, a α < b α := fun α ↦ by fin_cases α <;> norm_num [a, b]
  have hdisk : ∀ ξ ∈ closedParamBox a b, ξ 0 ^ 2 + ξ 1 ^ 2 < 1 := by
    rintro ξ ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one] at h0l h0u h1l h1u; nlinarith
  let hS := TangentialCalculus.isCompactOrientedC2Surface_upperSpherePatch hlt hdisk
  let Γ : Set (Fin 3 → ℝ) := WithLp.ofLp '' (upperSphereGraphChart '' closedParamBox a b)
  let Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ -tangentProj (sphereUnitNormal x)
  let SL : Matrix (Fin 3) (Fin 3) ℝ := (-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hu : ∀ x ∈ Γ, IsUnitNormal x := fun x hx ↦ by
    rcases hx with ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩; exact isUnitNormal_upperSphereGraphChart (hdisk ξ hξ)
  have hn_diff : ∀ x ∈ Γ, DifferentiableAt ℝ sphereUnitNormal x := fun x hx ↦ by
    have hpos : 0 < dotProduct x x :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
        fun h0 ↦ (hu x hx).ne_zero (dotProduct_self_eq_zero.mp h0.symm)
    have hdot : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ dotProduct y y) x :=
      DifferentiableAt.fun_sum fun i _ ↦
        (differentiableAt_pi.mp differentiableAt_id i).fun_mul
          (differentiableAt_pi.mp differentiableAt_id i)
    rw [show sphereUnitNormal = fun y ↦ (Real.sqrt (dotProduct y y))⁻¹ • y from
      funext sphereUnitNormal_def]
    exact ((hdot.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne').smul differentiableAt_id
  refine ⟨Γ, _, sphereUnitNormal, _, Ss, SL, 0, hS, hS.euclideanSurfaceMeasure_pos,
    fun x hx ↦ ⟨?_, ?_, (isInPlaneTensor_tangentProj (hS.isUnitNormal_on_surface x hx)).neg⟩,
    fun x hx ↦ ?_⟩
  · rw [meanCurvature_sphereUnitNormal_of_isUnitNormal (hu x hx)]; norm_num
  · intro hzero
    have htr := congrArg Matrix.trace hzero
    rw [show Ss x = -tangentProj (sphereUnitNormal x) from rfl, Matrix.trace_neg,
      TangentialCalculus.trace_tangentProj_eq_two (hS.isUnitNormal_on_surface x hx),
      Matrix.trace_zero] at htr
    norm_num at htr
  rw [liquidInterfaceMomentumResidual_capillary_iff (fun _ ↦ rfl),
    show Ss = fun y ↦ -tangentProj (sphereUnitNormal y) from rfl, tensorSurfaceDiv_neg,
    TangentialCalculus.tensorSurfaceDiv_tangentProj
      (hS.isUnitNormal_on_surface x hx) (hn_diff x hx),
    meanCurvature_sphereUnitNormal_of_isUnitNormal (hu x hx), sub_zero,
    show SL = (-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, smul_mulVec, one_mulVec]
  ext i; simp [Pi.smul_apply]

/-- Sharpness witness for `bulkMomentumResidual_of_div_eq_zero`: on `v(y) = y` where
`div_x v = 3 ≠ 0`, `bulkMomentumResidual` differs from `ρ • (∂_t v + (v · ∇) v) - div_x S`. -/
theorem exists_ne_bulkMomentumResidual_of_not_div_eq_zero :
    ∃ (ρ : ℝ) (dtv : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ),
      DifferentiableAt ℝ v x ∧ DifferentiableAt ℝ S x ∧ ambientDivVec v x ≠ 0 ∧
        bulkMomentumResidual ρ dtv v S x ≠
          ρ • (dtv + convectiveDerivVec v x) - ambientDivTensor S x := by
  have hid_div : ambientDivVec (fun y : Fin 3 → ℝ ↦ y) ![1, 0, 0] = 3 := by
    rw [ambientDivVec_def, ambientJacobian_id]; simp [Matrix.trace]
  refine ⟨1, 0, fun y ↦ y, fun _ ↦ 0, ![1, 0, 0], differentiableAt_id,
    differentiableAt_const _, by rw [hid_div]; norm_num, ?_⟩
  intro hbad
  have h0 := congrFun hbad 0
  have hLHS : bulkMomentumResidual 1 0 (fun y ↦ y) (fun _ ↦ 0) ![1, 0, 0] 0 = 4 := by
    have hid : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y) ![1, 0, 0] := differentiableAt_id
    have hvv := differentiableAt_vecMulVec hid hid
    rw [bulkMomentumResidual_def, show (fun y ↦ bulkMomentumFlux 1 y (0 : Matrix _ _ _)) =
        fun y ↦ (1 : ℝ) • Matrix.vecMulVec y y from
      funext fun y ↦ by simp [bulkMomentumFlux_def], ambientDivTensor_const_smul 1 hvv,
      ambientDivTensor_vecMulVec hid hid, hid_div, ambientJacobian_id, one_mulVec]; norm_num
  have hRHS : ((1 : ℝ) • (0 + convectiveDerivVec (fun y ↦ y) ![1, 0, 0]) -
      ambientDivTensor (fun _ ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ)) ![1, 0, 0]) 0 = 1 := by
    rw [convectiveDerivVec_def, ambientJacobian_id, one_mulVec, ambientDivTensor_const]; norm_num
  linarith

end MomentumWitnesses

end Papers.arxiv_2112_12406

end
