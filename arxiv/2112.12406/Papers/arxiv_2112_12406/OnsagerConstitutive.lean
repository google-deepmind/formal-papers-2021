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

public import Papers.arxiv_2112_12406.InterfacialEntropy
public import Papers.arxiv_2112_12406.IsothermalLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Benchmark Slip/Contact-Angle Laws, Onsager Constitutive Equations, and Second Law

Empirical dynamic contact-angle `(1.1)` and classical Navier-slip laws, linear Onsager constitutive
relations for heat fluxes, bulk liquid and gas viscous stresses `(2.52)`–`(2.53)`, interfacial
viscous stresses and dilatational laws `(2.56)`–`(2.57)`, normal mass transfer `(2.58)`, tangential
traction slip `(2.59)`/`(2.61)`, and interfacial tangential velocities `(2.60)`/`(2.62)`, Second-Law
non-negativity (`σ ≥ 0`) across bulk and interfacial phases, and deviatoric trace discrepancies and
curved-cylinder counterexamples for `(2.53)` and `(2.56)` (`arXiv:2112.12406v4`, Sections 1 and
2.3.2), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_12406.IsDynamicContactAngleLaw`,
  `Papers.arxiv_2112_12406.IsClassicalNavierSlip`,
  `Papers.arxiv_2112_12406.IsClassicalNavierSlipVec`: empirical dynamic contact-angle law `(1.1)`
  with monotonicity/equilibrium characterizations and classical Navier-slip conditions.
* `Papers.arxiv_2112_12406.onsagerLiquidHeatFlux`,
  `Papers.arxiv_2112_12406.onsagerLiquidTracelessStress`,
  `Papers.arxiv_2112_12406.liquidNewtonianStress`,
  `Papers.arxiv_2112_12406.gasViscousStressSource`,
  `Papers.arxiv_2112_12406.gasViscousStressDeviatoric`: bulk Onsager linear laws, Newtonian
  stress `(2.52)` divergence identity, and gas stress `(2.53)` trace analysis.
* `Papers.arxiv_2112_12406.scalarTangentialGrad_inv`,
  `Papers.arxiv_2112_12406.surfaceViscousStressSource`,
  `Papers.arxiv_2112_12406.surfaceViscousStressDeviatoric`,
  `Papers.arxiv_2112_12406.IsSurfaceDilatationalLaw`,
  `Papers.arxiv_2112_12406.IsOnsagerMassTransferLaw`,
  `Papers.arxiv_2112_12406.IsOnsagerTangentialSlipLaw`,
  `Papers.arxiv_2112_12406.onsagerSurfaceTangentialVel`,
  `Papers.arxiv_2112_12406.IsOnsagerSurfaceTangentialVelLaw`: interfacial Onsager laws
  `(2.54)`–`(2.62)` and curved-cylinder counterexample to `(2.56)`.
* `Papers.arxiv_2112_12406.bulkEntropyProductionExpr_liquid_nonneg`,
  `Papers.arxiv_2112_12406.solidEntropyProductionExpr_fourier_nonneg`,
  `Papers.arxiv_2112_12406.gasEntropyProductionDerived_nonneg`,
  `Papers.arxiv_2112_12406.liquidInterfaceEntropyProductionSource_nonneg`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceEntropyProductionSource_nonneg`,
  `Papers.arxiv_2112_12406.liquidInterfaceEntropyProductionExact_nonneg_of_bs_zero`: Second-Law
  entropy production non-negativity across all phases.

## Source correspondence

* `Revision_new.tex`: Section 1 (`(1.1)`, lines 101–113) and
  Section 2.3.2 (`(2.52)`–`(2.62)`, lines 637–690).

## Formalization Notes

* `(2.53)` (line 662): writes full `D v^G` in `S^G` alongside
  `p^G - P^G = (c^G / T) div v^G`, giving `((c^G + b^G / 3) / T) div v^G` unless the traceless
  strain rate `D v^G - (1/3)(div v^G) I` is used.
* `(2.56)` (line 673): writes full `D v^s_i` for `S^s_i + P^s_i P_i`, giving
  `P^s_i - (b^s_i / (2 T)) div_Σ v^s_i` unless `D v^s_i - (1/2)(div_Σ v^s_i) P_i` is used.
-/
public section

open Filter Function Matrix MeasureTheory Metric Set TangentialCalculus
open scoped ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2112_12406

private lemma dotProduct_self_nonneg_oc (v : Fin 3 → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma frobenius_smul_left_oc (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by simpa using Matrix.frobenius_inner_smul_left c A B

private lemma frobenius_smul_right_oc (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by rw [real_inner_comm, frobenius_smul_left_oc, real_inner_comm]

private lemma tangentialComp_add_oc (u v n : Fin 3 → ℝ) :
    tangentialComp (u + v) n = tangentialComp u n + tangentialComp v n := by
  rw [tangentialComp_def, tangentialComp_def, tangentialComp_def, mulVec_add]

private lemma tangentialComp_sub_oc (u v n : Fin 3 → ℝ) :
    tangentialComp (u - v) n = tangentialComp u n - tangentialComp v n := by
  rw [tangentialComp_def, tangentialComp_def, tangentialComp_def, mulVec_sub]

private lemma tangentialComp_smul_oc (c : ℝ) (u n : Fin 3 → ℝ) :
    tangentialComp (c • u) n = c • tangentialComp u n := by
  rw [tangentialComp_def, tangentialComp_def, mulVec_smul]

private lemma tangentialComp_smul_normal_oc {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (c : ℝ) :
    tangentialComp (c • n) n = 0 := by
  rw [tangentialComp_def, mulVec_smul, tangentProj_mulVec_self hn, smul_zero]

private lemma differentiableAt_matrix_oc {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hA : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    DifferentiableAt ℝ A x := by
  have hsum : A = fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3, A y i j • Matrix.single i j (1 : ℝ) := by
    funext y; ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hsum]; exact DifferentiableAt.fun_sum fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ (hA i j).smul_const _

private lemma differentiableAt_tangentProj_oc {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hd : DifferentiableAt ℝ nField x) : DifferentiableAt ℝ (fun y ↦ tangentProj (nField y)) x :=
  differentiableAt_matrix_oc fun i j ↦ by
    simp only [tangentProj_apply]
    exact (differentiableAt_const _).sub
      ((differentiableAt_pi.mp hd i).fun_mul (differentiableAt_pi.mp hd j))

private lemma differentiableAt_symmGradVec_oc {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hv : ContDiffAt ℝ 2 v x) : DifferentiableAt ℝ (symmGradVec v) x := by
  have hvk (k : Fin 3) : ContDiffAt ℝ 2 (fun y ↦ v y k) x :=
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).contDiffAt).comp x hv
  have hdg (k j : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z k) y (Pi.single j 1)) x :=
    differentiableAt_pi.mp (differentiableAt_ambientGrad_of_contDiffAt_two (hvk k)) j
  exact differentiableAt_matrix_oc fun i j ↦ by
    simp only [symmGradVec_apply, ambientJacobian_apply]
    exact ((hdg i j).add (hdg j i)).const_mul (2 : ℝ)⁻¹

private lemma isUnitNormal_cylX : IsUnitNormal (![1, 0, 0] : Fin 3 → ℝ) := by
  rw [isUnitNormal_def]; simp [dotProduct, Fin.sum_univ_three]

private lemma cylNormal_unitX : circularCylinderNormalField ![1, 0, 0] = ![1, 0, 0] := by
  rw [circularCylinderNormalField_def, implicitUnitNormal_def]
  have hdot : dotProduct (![1, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  simp [hdot]

private lemma mem_unitCyl_unitX : (![1, 0, 0] : Fin 3 → ℝ) ∈
    WithLp.ofLp '' (circularCylinderChart 1 '' closedParamBox ![0, -1] ![2 * Real.pi, 1]) := by
  refine ⟨circularCylinderChart 1 (WithLp.toLp 2 ![0, 0]), ⟨WithLp.toLp 2 ![0, 0],
    (TangentialCalculus.mem_closedParamBox_iff _ _ _).mpr
      ⟨⟨by simp, by dsimp; positivity⟩, ⟨by simp, by simp⟩⟩, rfl⟩, ?_⟩
  ext i; fin_cases i <;> simp [circularCylinderChart_def]

/-! ### 1. Benchmark Contact-Angle and Classical Navier-Slip Laws (`(1.1)`) -/

section BenchmarkLaws

/-- Empirical dynamic contact-angle relation `v^c = F(cos θ_d - cos θ_e)` (`(1.1)`). -/
def IsDynamicContactAngleLaw (vc θd θe : ℝ) (F : ℝ → ℝ) : Prop :=
  vc = F (Real.cos θd - Real.cos θe)
theorem isDynamicContactAngleLaw_def (vc θd θe : ℝ) (F : ℝ → ℝ) :
    IsDynamicContactAngleLaw vc θd θe F ↔ vc = F (Real.cos θd - Real.cos θe) := Iff.rfl
@[simp, grind =] theorem isDynamicContactAngleLaw_iff (vc θd θe : ℝ) (F : ℝ → ℝ) :
    IsDynamicContactAngleLaw vc θd θe F ↔ vc = F (Real.cos θd - Real.cos θe) := Iff.rfl

/-- Under `StrictMono F` and `F 0 = 0`, contact-line equilibrium `v^c = 0 ↔ cos θ_d = cos θ_e`. -/
theorem IsDynamicContactAngleLaw.vc_eq_zero_iff_cos_eq {vc θd θe : ℝ} {F : ℝ → ℝ}
    (hlaw : IsDynamicContactAngleLaw vc θd θe F) (hmono : StrictMono F) (hF0 : F 0 = 0) :
    vc = 0 ↔ Real.cos θd = Real.cos θe := by
  rw [hlaw, ← hF0, hmono.injective.eq_iff, sub_eq_zero]

/-- For angles `θ_d, θ_e ∈ [0, π]` under `StrictMono F` and `F 0 = 0`, `v^c = 0 ↔ θ_d = θ_e`. -/
theorem IsDynamicContactAngleLaw.vc_eq_zero_iff_eq_on_Icc {vc θd θe : ℝ} {F : ℝ → ℝ}
    (hlaw : IsDynamicContactAngleLaw vc θd θe F) (hmono : StrictMono F) (hF0 : F 0 = 0)
    (hθd : θd ∈ Icc 0 Real.pi) (hθe : θe ∈ Icc 0 Real.pi) : vc = 0 ↔ θd = θe :=
  (hlaw.vc_eq_zero_iff_cos_eq hmono hF0).trans (Real.injOn_cos.eq_iff hθd hθe)

/-- Sign monotonicity of `(1.1)` on `[0, π]`: `0 < v^c ↔ θ_d < θ_e`. -/
theorem IsDynamicContactAngleLaw.vc_pos_iff_lt_on_Icc {vc θd θe : ℝ} {F : ℝ → ℝ}
    (hlaw : IsDynamicContactAngleLaw vc θd θe F) (hmono : StrictMono F) (hF0 : F 0 = 0)
    (hθd : θd ∈ Icc 0 Real.pi) (hθe : θe ∈ Icc 0 Real.pi) : 0 < vc ↔ θd < θe := by
  rw [hlaw, ← hF0, hmono.lt_iff_lt, sub_pos]
  exact ⟨fun h ↦ by
      by_contra hle
      exact not_le_of_gt h (Real.strictAntiOn_cos.antitoneOn hθe hθd (not_lt.mp hle)),
    fun h ↦ Real.strictAntiOn_cos hθd hθe h⟩

/-- Negative-velocity monotonicity of `(1.1)` on `[0, π]`: `v^c < 0 ↔ θ_e < θ_d`. -/
theorem IsDynamicContactAngleLaw.vc_neg_iff_gt_on_Icc {vc θd θe : ℝ} {F : ℝ → ℝ}
    (hlaw : IsDynamicContactAngleLaw vc θd θe F) (hmono : StrictMono F) (hF0 : F 0 = 0)
    (hθd : θd ∈ Icc 0 Real.pi) (hθe : θe ∈ Icc 0 Real.pi) : vc < 0 ↔ θe < θd := by
  rw [hlaw, ← hF0, hmono.lt_iff_lt, sub_neg]
  exact ⟨fun h ↦ by
      by_contra hle
      exact not_le_of_gt h (Real.strictAntiOn_cos.antitoneOn hθd hθe (not_lt.mp hle)),
    fun h ↦ Real.strictAntiOn_cos hθe hθd h⟩

/-- Classical directional Navier-slip condition along `τ`:
`v^L ⬝ᵥ n = v^S ⬝ᵥ n` and `τ ⬝ᵥ (S n) = β ((v^L - v^S) ⬝ᵥ τ)` (Section 1, line 110). -/
def IsClassicalNavierSlip (vL vS : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (n τ : Fin 3 → ℝ) (β : ℝ) : Prop :=
  dotProduct vL n = dotProduct vS n ∧ dotProduct τ (S *ᵥ n) = β * dotProduct (vL - vS) τ
theorem isClassicalNavierSlip_def (vL vS : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (n τ : Fin 3 → ℝ) (β : ℝ) : IsClassicalNavierSlip vL vS S n τ β ↔
      dotProduct vL n = dotProduct vS n ∧ dotProduct τ (S *ᵥ n) = β * dotProduct (vL - vS) τ :=
  Iff.rfl
@[simp, grind =] theorem isClassicalNavierSlip_iff (vL vS : Fin 3 → ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) (n τ : Fin 3 → ℝ) (β : ℝ) :
    IsClassicalNavierSlip vL vS S n τ β ↔
      dotProduct vL n = dotProduct vS n ∧ dotProduct τ (S *ᵥ n) = β * dotProduct (vL - vS) τ :=
  Iff.rfl

/-- Tangential-vector classical Navier-slip condition:
`v^L ⬝ᵥ n = v^S ⬝ᵥ n` and `[S n]_τ = β (v^L - v^S)_τ`. -/
def IsClassicalNavierSlipVec (vL vS : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (β : ℝ) : Prop :=
  dotProduct vL n = dotProduct vS n ∧ tangentialComp (S *ᵥ n) n = β • tangentialComp (vL - vS) n
theorem isClassicalNavierSlipVec_def (vL vS : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (β : ℝ) : IsClassicalNavierSlipVec vL vS S n β ↔
      dotProduct vL n = dotProduct vS n ∧
        tangentialComp (S *ᵥ n) n = β • tangentialComp (vL - vS) n := Iff.rfl
@[simp, grind =] theorem isClassicalNavierSlipVec_iff (vL vS : Fin 3 → ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) (β : ℝ) :
    IsClassicalNavierSlipVec vL vS S n β ↔
      dotProduct vL n = dotProduct vS n ∧
        tangentialComp (S *ᵥ n) n = β • tangentialComp (vL - vS) n := Iff.rfl

/-- For a unit normal `n`, `IsClassicalNavierSlipVec` holds iff `IsClassicalNavierSlip` holds for
every tangential vector `τ`. -/
theorem isClassicalNavierSlipVec_iff_forall_tangential {vL vS : Fin 3 → ℝ}
    {S : Matrix (Fin 3) (Fin 3) ℝ} {n : Fin 3 → ℝ} {β : ℝ} (hn : IsUnitNormal n) :
    IsClassicalNavierSlipVec vL vS S n β ↔
      ∀ τ, IsTangentialVec n τ → IsClassicalNavierSlip vL vS S n τ β := by
  have hdot_tang (τ w : Fin 3 → ℝ) (hτ : IsTangentialVec n τ) :
      dotProduct τ w = dotProduct τ (tangentialComp w n) := by
    conv_lhs => rw [eq_tangentialComp_add_normalComp w n]
    have hτn : dotProduct n τ = 0 := (isTangentialVec_iff n τ).mp hτ
    rw [dotProduct_add, dotProduct_smul, dotProduct_comm τ n, hτn, smul_zero, add_zero]
  constructor
  · rintro ⟨hn_eq, hτ_eq⟩ τ hτ
    exact ⟨hn_eq, by rw [hdot_tang τ (S *ᵥ n) hτ, hτ_eq, dotProduct_smul, smul_eq_mul,
      ← hdot_tang τ (vL - vS) hτ, dotProduct_comm τ (vL - vS)]⟩
  · intro hall
    have hn_eq := (hall 0 (by rw [isTangentialVec_def, dotProduct_zero])).1
    let d := tangentialComp (S *ᵥ n) n - β • tangentialComp (vL - vS) n
    have hd_tang : IsTangentialVec n d := by
      rw [isTangentialVec_def, dotProduct_sub, dotProduct_smul,
        dotProduct_comm n (tangentialComp _ n), dotProduct_tangentialComp_normal hn,
        dotProduct_comm n (tangentialComp _ n), dotProduct_tangentialComp_normal hn, smul_zero,
        sub_self]
    have hd_self : dotProduct d d = 0 := by
      dsimp only [d]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← hdot_tang d (S *ᵥ n) hd_tang,
        ← hdot_tang d (vL - vS) hd_tang, dotProduct_comm d (vL - vS), (hall d hd_tang).2, sub_self]
    exact ⟨hn_eq, sub_eq_zero.mp (dotProduct_self_eq_zero.mp hd_self)⟩

end BenchmarkLaws

/-! ### 2. Onsager Linear Laws, Trace Discrepancies, and Second Law (`(2.52)`–`(2.62)`) -/

section OnsagerLinearLaws

/-- Coupled Onsager liquid heat flux `J_q^L = a^L ∇_x(T⁻¹) + a_{T,v} : (T⁻¹ Dv^L)` (line 651). -/
def onsagerLiquidHeatFlux (aL : ℝ) (aTv : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (T : (Fin 3 → ℝ) → ℝ) (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  aL • ambientGrad (fun y ↦ (T y)⁻¹) x + fun i ↦ ⟪aTv i, (T x)⁻¹ • symmGradVec vL x⟫_ℝ
theorem onsagerLiquidHeatFlux_def (aL : ℝ) (aTv : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (T : (Fin 3 → ℝ) → ℝ) (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    onsagerLiquidHeatFlux aL aTv T vL x =
      aL • ambientGrad (fun y ↦ (T y)⁻¹) x + fun i ↦ ⟪aTv i, (T x)⁻¹ • symmGradVec vL x⟫_ℝ := by
  rfl
@[simp, grind =] theorem onsagerLiquidHeatFlux_apply (aL : ℝ)
    (aTv : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (T : (Fin 3 → ℝ) → ℝ)
    (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (i : Fin 3) :
    onsagerLiquidHeatFlux aL aTv T vL x i =
      aL * ambientGrad (fun y ↦ (T y)⁻¹) x i + ⟪aTv i, (T x)⁻¹ • symmGradVec vL x⟫_ℝ := by rfl

/-- Coupled Onsager liquid viscous stress `S̃^L = ∑_i (∇_x(T⁻¹))_i a_{v,T,i} + (b^L / T) Dv^L`
(line 652). -/
def onsagerLiquidTracelessStress (avT : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (bL : ℝ)
    (T : (Fin 3 → ℝ) → ℝ) (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (∑ i : Fin 3, ambientGrad (fun y ↦ (T y)⁻¹) x i • avT i) + (bL / T x) • symmGradVec vL x
theorem onsagerLiquidTracelessStress_def (avT : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (bL : ℝ)
    (T : (Fin 3 → ℝ) → ℝ) (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    onsagerLiquidTracelessStress avT bL T vL x =
      (∑ i : Fin 3, ambientGrad (fun y ↦ (T y)⁻¹) x i • avT i) +
        (bL / T x) • symmGradVec vL x := by rfl
@[simp, grind =] theorem onsagerLiquidTracelessStress_apply
    (avT : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (bL : ℝ) (T : (Fin 3 → ℝ) → ℝ)
    (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (j k : Fin 3) :
    onsagerLiquidTracelessStress avT bL T vL x j k =
      (∑ i : Fin 3, ambientGrad (fun y ↦ (T y)⁻¹) x i * avT i j k) +
        (bL / T x) * symmGradVec vL x j k := by
  simp [onsagerLiquidTracelessStress_def, Matrix.sum_apply]

/-- Neglecting cross-diffusion (`aTv = 0`) reduces `onsagerLiquidHeatFlux` to `fourierBulkHeatFlux`.
-/
theorem onsagerLiquidHeatFlux_zero_crossDiffusion (aL : ℝ) {T : (Fin 3 → ℝ) → ℝ}
    (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) {x : Fin 3 → ℝ} (hT : DifferentiableAt ℝ T x)
    (hT0 : T x ≠ 0) : onsagerLiquidHeatFlux aL 0 T vL x = fourierBulkHeatFlux aL T x := by
  rw [onsagerLiquidHeatFlux_def, fourierBulkHeatFlux_eq_smul_ambientGrad_inv aL hT hT0]
  ext i; simp

/-- Neglecting cross-diffusion (`avT = 0`) reduces `onsagerLiquidTracelessStress` to
`(b^L / T(x)) • symmGradVec vL x`. -/
@[simp] theorem onsagerLiquidTracelessStress_zero_crossDiffusion (bL : ℝ) (T : (Fin 3 → ℝ) → ℝ)
    (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    onsagerLiquidTracelessStress 0 bL T vL x = (bL / T x) • symmGradVec vL x := by
  rw [onsagerLiquidTracelessStress_def]; simp

/-- Under Onsager symmetry `avT = aTv`, the coupled quadratic dissipation form expands
symmetrically. -/
theorem onsagerLiquid_coupled_quadraticForm (aL bL : ℝ) (aTv : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (T : (Fin 3 → ℝ) → ℝ) (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    dotProduct (onsagerLiquidHeatFlux aL aTv T vL x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
        ⟪onsagerLiquidTracelessStress aTv bL T vL x, (T x)⁻¹ • symmGradVec vL x⟫_ℝ =
      aL * dotProduct (ambientGrad (fun y ↦ (T y)⁻¹) x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
        2 * (∑ i : Fin 3,
          ambientGrad (fun y ↦ (T y)⁻¹) x i * ⟪aTv i, (T x)⁻¹ • symmGradVec vL x⟫_ℝ) +
        bL * ⟪(T x)⁻¹ • symmGradVec vL x, (T x)⁻¹ • symmGradVec vL x⟫_ℝ := by
  rw [onsagerLiquidHeatFlux_def, onsagerLiquidTracelessStress_def, add_dotProduct, smul_dotProduct,
    smul_eq_mul, inner_add_left, sum_inner]
  have hsum : (∑ i : Fin 3,
        ⟪ambientGrad (fun y ↦ (T y)⁻¹) x i • aTv i, (T x)⁻¹ • symmGradVec vL x⟫_ℝ) =
      ∑ i : Fin 3, ambientGrad (fun y ↦ (T y)⁻¹) x i * ⟪aTv i, (T x)⁻¹ • symmGradVec vL x⟫_ℝ :=
    Finset.sum_congr rfl fun _ _ ↦ frobenius_smul_left_oc _ _ _
  have hdot : dotProduct (fun i ↦ ⟪aTv i, (T x)⁻¹ • symmGradVec vL x⟫_ℝ)
        (ambientGrad (fun y ↦ (T y)⁻¹) x) =
      ∑ i : Fin 3, ambientGrad (fun y ↦ (T y)⁻¹) x i * ⟪aTv i, (T x)⁻¹ • symmGradVec vL x⟫_ℝ := by
    simp [dotProduct, mul_comm]
  rw [hsum, hdot, frobenius_smul_left_oc, frobenius_smul_left_oc, frobenius_smul_right_oc,
    div_eq_mul_inv]; ring

/-- Bulk Newtonian liquid stress tensor `S^L(x) = -P^L I + (b^L / T) Dv^L(x)` (`(2.52)`). -/
def liquidNewtonianStress (PL bL T : ℝ) (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  -PL • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (bL / T) • symmGradVec vL x
theorem liquidNewtonianStress_def (PL bL T : ℝ) (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    liquidNewtonianStress PL bL T vL x =
      -PL • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (bL / T) • symmGradVec vL x := by rfl
@[simp, grind =] theorem liquidNewtonianStress_apply (PL bL T : ℝ)
    (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (i j : Fin 3) :
    liquidNewtonianStress PL bL T vL x i j =
      -PL * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + (bL / T) * symmGradVec vL x i j := by rfl

@[simp] theorem transpose_liquidNewtonianStress (PL bL T : ℝ) (vL : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    (liquidNewtonianStress PL bL T vL x)ᵀ = liquidNewtonianStress PL bL T vL x := by
  rw [liquidNewtonianStress_def, transpose_add, transpose_smul, transpose_one, transpose_smul,
    transpose_symmGradVec]

theorem bulkMechPressure_liquidNewtonianStress_of_div_eq_zero (PL bL T : ℝ)
    {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hdiv : ambientDivVec vL x = 0) :
    bulkMechPressure (liquidNewtonianStress PL bL T vL x) = PL := by
  rw [bulkMechPressure_def, liquidNewtonianStress_def, trace_add, trace_smul, trace_one,
    Fintype.card_fin, trace_smul, trace_symmGradVec, hdiv, smul_zero, add_zero, smul_eq_mul]; ring

theorem bulkTracelessStress_liquidNewtonianStress_of_div_eq_zero (PL bL T : ℝ)
    {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hdiv : ambientDivVec vL x = 0) :
    bulkTracelessStress (liquidNewtonianStress PL bL T vL x) = (bL / T) • symmGradVec vL x := by
  rw [bulkTracelessStress_def, bulkMechPressure_liquidNewtonianStress_of_div_eq_zero PL bL T hdiv,
    liquidNewtonianStress_def, neg_smul]; abel

/-- Spatial divergence of `liquidNewtonianStress` at constant dynamic viscosity `b^L / T = 2 μ`
on an incompressible `C²` flow: `div_x S^L = -∇_x P^L + μ • Δv^L` (`(2.52)` → `(2.92)`). -/
theorem ambientDivTensor_liquidNewtonianStress_of_div_eq_zero {PL : (Fin 3 → ℝ) → ℝ}
    {bL T μ : ℝ} {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hPL : DifferentiableAt ℝ PL x) (hvL : ContDiffAt ℝ 2 vL x)
    (hdiv : ∀ᶠ y in 𝓝 x, ambientDivVec vL y = 0) (hμ : bL / T = 2 * μ) :
    ambientDivTensor (fun y ↦ liquidNewtonianStress (PL y) bL T vL y) x =
      -ambientGrad PL x + μ • ambientLaplacianVec vL x := by
  have hP_d : DifferentiableAt ℝ (fun y ↦ -PL y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x :=
    differentiableAt_matrix_oc fun i j ↦ by
      by_cases hij : i = j <;> [subst hij; simp [hij]]
      simpa using hPL.neg
  have h2D_d : DifferentiableAt ℝ (fun y ↦ (2 : ℝ) • symmGradVec vL y) x :=
    (differentiableAt_symmGradVec_oc hvL).const_smul (2 : ℝ)
  have hμ2D_d : DifferentiableAt ℝ (fun y ↦ μ • ((2 : ℝ) • symmGradVec vL y)) x :=
    h2D_d.const_smul μ
  have hnegP : ambientDivTensor (fun y ↦ -PL y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x =
      -ambientGrad PL x := by rw [ambientDivTensor_smul_one]; ext i; simp [ambientGrad_apply]
  have heq : (fun y ↦ liquidNewtonianStress (PL y) bL T vL y) =
      fun y ↦ -PL y • (1 : Matrix (Fin 3) (Fin 3) ℝ) + μ • ((2 : ℝ) • symmGradVec vL y) := by
    funext y; rw [liquidNewtonianStress_def, hμ, mul_comm 2 μ, mul_smul]
  rw [heq, ambientDivTensor_add hP_d hμ2D_d, hnegP, ambientDivTensor_const_smul μ h2D_d,
    ambientDivTensor_two_smul_symmGradVec_of_div_eq_zero hvL hdiv]

/-- Exact source text of gas viscous stress `(2.53)` (line 662). -/
def gasViscousStressSource (pG bG cG T : ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -pG • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    ((cG / T) * ambientDivVec vG x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (bG / T) • symmGradVec vG x
theorem gasViscousStressSource_def (pG bG cG T : ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : gasViscousStressSource pG bG cG T vG x =
      -pG • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        ((cG / T) * ambientDivVec vG x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (bG / T) • symmGradVec vG x := by rfl
@[simp, grind =] theorem gasViscousStressSource_apply (pG bG cG T : ℝ)
    (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (i j : Fin 3) :
    gasViscousStressSource pG bG cG T vG x i j =
      -pG * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        (cG / T) * ambientDivVec vG x * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        (bG / T) * symmGradVec vG x i j := by rfl

/-- Deviatoric 3D repair of `(2.53)` using `Dv^G - (1/3)(div_x v^G) I`. -/
def gasViscousStressDeviatoric (pG bG cG T : ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -pG • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    ((cG / T) * ambientDivVec vG x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    (bG / T) • (symmGradVec vG x - ((3 : ℝ)⁻¹ * ambientDivVec vG x) •
      (1 : Matrix (Fin 3) (Fin 3) ℝ))
theorem gasViscousStressDeviatoric_def (pG bG cG T : ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : gasViscousStressDeviatoric pG bG cG T vG x =
      -pG • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        ((cG / T) * ambientDivVec vG x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (bG / T) • (symmGradVec vG x - ((3 : ℝ)⁻¹ * ambientDivVec vG x) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rfl
@[simp, grind =] theorem gasViscousStressDeviatoric_apply (pG bG cG T : ℝ)
    (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (i j : Fin 3) :
    gasViscousStressDeviatoric pG bG cG T vG x i j =
      -pG * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        (cG / T) * ambientDivVec vG x * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        (bG / T) * (symmGradVec vG x i j -
          (3 : ℝ)⁻¹ * ambientDivVec vG x * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by rfl

@[simp] theorem transpose_gasViscousStressSource (pG bG cG T : ℝ)
    (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    (gasViscousStressSource pG bG cG T vG x)ᵀ = gasViscousStressSource pG bG cG T vG x := by
  rw [gasViscousStressSource_def, transpose_add, transpose_add, transpose_smul, transpose_one,
    transpose_smul, transpose_one, transpose_smul, transpose_symmGradVec]

@[simp] theorem transpose_gasViscousStressDeviatoric (pG bG cG T : ℝ)
    (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    (gasViscousStressDeviatoric pG bG cG T vG x)ᵀ =
      gasViscousStressDeviatoric pG bG cG T vG x := by
  rw [gasViscousStressDeviatoric_def, transpose_add, transpose_add, transpose_smul, transpose_one,
    transpose_smul, transpose_one, transpose_smul, transpose_sub, transpose_symmGradVec,
    transpose_smul, transpose_one]

/-- **Erratum `(2.53)` trace identity**: `p^G - P^G = ((c^G + b^G / 3) / T) div_x v^G` for
`gasViscousStressSource`. -/
theorem sub_bulkMechPressure_gasViscousStressSource (pG bG cG T : ℝ)
    (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    pG - bulkMechPressure (gasViscousStressSource pG bG cG T vG x) =
      ((cG + bG / 3) / T) * ambientDivVec vG x := by
  rw [bulkMechPressure_def, gasViscousStressSource_def, trace_add, trace_add, trace_smul, trace_one,
    trace_smul, trace_one, trace_smul, trace_symmGradVec]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, div_eq_mul_inv]; ring

/-- For `gasViscousStressDeviatoric`, `p^G - P^G = (c^G / T) * div_x v^G` holds identically. -/
theorem sub_bulkMechPressure_gasViscousStressDeviatoric (pG bG cG T : ℝ)
    (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    pG - bulkMechPressure (gasViscousStressDeviatoric pG bG cG T vG x) =
      (cG / T) * ambientDivVec vG x := by
  rw [bulkMechPressure_def, gasViscousStressDeviatoric_def, trace_add, trace_add, trace_smul,
    trace_one, trace_smul, trace_one, trace_smul, trace_sub, trace_symmGradVec, trace_smul,
    trace_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, div_eq_mul_inv]; ring

theorem bulkTracelessStress_gasViscousStress (pG bG cG T : ℝ)
    (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    bulkTracelessStress (gasViscousStressSource pG bG cG T vG x) =
        (bG / T) • (symmGradVec vG x - ((3 : ℝ)⁻¹ * ambientDivVec vG x) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      bulkTracelessStress (gasViscousStressDeviatoric pG bG cG T vG x) =
        (bG / T) • (symmGradVec vG x - ((3 : ℝ)⁻¹ * ambientDivVec vG x) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hp1 := sub_bulkMechPressure_gasViscousStressSource pG bG cG T vG x
  have hp2 := sub_bulkMechPressure_gasViscousStressDeviatoric pG bG cG T vG x
  have h1 : bulkMechPressure (gasViscousStressSource pG bG cG T vG x) =
      pG - ((cG + bG / 3) / T) * ambientDivVec vG x := by linarith
  have h2 : bulkMechPressure (gasViscousStressDeviatoric pG bG cG T vG x) =
      pG - (cG / T) * ambientDivVec vG x := by linarith
  refine ⟨by ext i j; simp only [bulkTracelessStress_apply, h1, gasViscousStressSource_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, div_eq_mul_inv]; ring,
    by ext i j; simp only [bulkTracelessStress_apply, h2, gasViscousStressDeviatoric_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, div_eq_mul_inv]; ring⟩

theorem gasViscousStress_zero_viscosity (pG T : ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    gasViscousStressSource pG 0 0 T vG x = -pG • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      gasViscousStressDeviatoric pG 0 0 T vG x = -pG • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [gasViscousStressSource_def, gasViscousStressDeviatoric_def]

/-- **Counterexample to `(2.53)`**: for `b^G > 0, div_x v^G(x) ≠ 0`,
`gasViscousStressSource` violates `p^G - P^G = (c^G / T) div_x v^G`. -/
theorem exists_gasViscousStressSource_trace_discrepancy :
    ∃ (pG bG cG T : ℝ) (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ),
      0 < bG ∧ 0 < T ∧ ambientDivVec vG x ≠ 0 ∧
        pG - bulkMechPressure (gasViscousStressSource pG bG cG T vG x) ≠
          (cG / T) * ambientDivVec vG x ∧
        pG - bulkMechPressure (gasViscousStressDeviatoric pG bG cG T vG x) =
          (cG / T) * ambientDivVec vG x := by
  let vG : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ y
  have hdiv : ambientDivVec vG 0 = 3 := by
    rw [ambientDivVec_def, ambientJacobian_id]; simp [Matrix.trace]
  refine ⟨1, 3, 1, 1, vG, 0, by norm_num, one_pos, by rw [hdiv]; norm_num, ?_,
    sub_bulkMechPressure_gasViscousStressDeviatoric 1 3 1 1 vG 0⟩
  rw [sub_bulkMechPressure_gasViscousStressSource, hdiv]; norm_num

theorem scalarTangentialGrad_inv (n : Fin 3 → ℝ) {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0) :
    scalarTangentialGrad n (fun y ↦ (T y)⁻¹) x = -((T x) ^ 2)⁻¹ • scalarTangentialGrad n T x := by
  rw [scalarTangentialGrad_def, ambientGrad_inv hT hT0, mulVec_smul, ← scalarTangentialGrad_def]

theorem fourierSurfaceHeatFlux_eq_smul_scalarTangentialGrad_inv (as : ℝ) (n : Fin 3 → ℝ)
    {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0) :
    fourierSurfaceHeatFlux as n T x = as • scalarTangentialGrad n (fun y ↦ (T y)⁻¹) x := by
  rw [fourierSurfaceHeatFlux_def, scalarTangentialGrad_inv n hT hT0, smul_smul]; congr 1; ring

/-- Exact source text of interfacial viscous stress `(2.56)` (line 673). -/
def surfaceViscousStressSource (n : Fin 3 → ℝ) (Ps bs T : ℝ)
    (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -Ps • tangentProj n + (bs / T) • surfaceSymmGrad n vs x
theorem surfaceViscousStressSource_def (n : Fin 3 → ℝ) (Ps bs T : ℝ)
    (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    surfaceViscousStressSource n Ps bs T vs x =
      -Ps • tangentProj n + (bs / T) • surfaceSymmGrad n vs x := by rfl
@[simp, grind =] theorem surfaceViscousStressSource_apply (n : Fin 3 → ℝ) (Ps bs T : ℝ)
    (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (i j : Fin 3) :
    surfaceViscousStressSource n Ps bs T vs x i j =
      -Ps * tangentProj n i j + (bs / T) * surfaceSymmGrad n vs x i j := by rfl

/-- Deviatoric 2D repair of `(2.56)` using `D_Γ v^s_i - (1/2)(div_Γ v^s_i)(I - n_i ⊗ n_i)`. -/
def surfaceViscousStressDeviatoric (n : Fin 3 → ℝ) (Ps bs T : ℝ)
    (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -Ps • tangentProj n +
    (bs / T) • (surfaceSymmGrad n vs x - ((2 : ℝ)⁻¹ * vecSurfaceDiv n vs x) • tangentProj n)
theorem surfaceViscousStressDeviatoric_def (n : Fin 3 → ℝ) (Ps bs T : ℝ)
    (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    surfaceViscousStressDeviatoric n Ps bs T vs x = -Ps • tangentProj n +
      (bs / T) • (surfaceSymmGrad n vs x - ((2 : ℝ)⁻¹ * vecSurfaceDiv n vs x) • tangentProj n) := by
  rfl
@[simp, grind =] theorem surfaceViscousStressDeviatoric_apply (n : Fin 3 → ℝ) (Ps bs T : ℝ)
    (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (i j : Fin 3) :
    surfaceViscousStressDeviatoric n Ps bs T vs x i j = -Ps * tangentProj n i j +
      (bs / T) *
        (surfaceSymmGrad n vs x i j - (2 : ℝ)⁻¹ * vecSurfaceDiv n vs x * tangentProj n i j) := by
  rfl

@[simp] theorem transpose_surfaceViscousStressSource (n : Fin 3 → ℝ) (Ps bs T : ℝ)
    (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    (surfaceViscousStressSource n Ps bs T vs x)ᵀ = surfaceViscousStressSource n Ps bs T vs x := by
  rw [surfaceViscousStressSource_def, transpose_add, transpose_smul, transpose_tangentProj,
    transpose_smul, transpose_surfaceSymmGrad]

@[simp] theorem transpose_surfaceViscousStressDeviatoric (n : Fin 3 → ℝ) (Ps bs T : ℝ)
    (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    (surfaceViscousStressDeviatoric n Ps bs T vs x)ᵀ =
      surfaceViscousStressDeviatoric n Ps bs T vs x := by
  rw [surfaceViscousStressDeviatoric_def, transpose_add, transpose_smul, transpose_tangentProj,
    transpose_smul, transpose_sub, transpose_surfaceSymmGrad, transpose_smul, transpose_tangentProj]

theorem isInPlaneTensor_surfaceViscousStressSource {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (Ps bs T : ℝ) (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    IsInPlaneTensor n (surfaceViscousStressSource n Ps bs T vs x) := by
  rw [surfaceViscousStressSource_def]
  exact ((isInPlaneTensor_tangentProj hn).smul (-Ps)).add
    ((isInPlaneTensor_surfaceSymmGrad hn vs x).smul (bs / T))

theorem isInPlaneTensor_surfaceViscousStressDeviatoric {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (Ps bs T : ℝ) (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    IsInPlaneTensor n (surfaceViscousStressDeviatoric n Ps bs T vs x) := by
  rw [surfaceViscousStressDeviatoric_def]
  exact ((isInPlaneTensor_tangentProj hn).smul (-Ps)).add
    (((isInPlaneTensor_surfaceSymmGrad hn vs x).sub
      ((isInPlaneTensor_tangentProj hn).smul _)).smul (bs / T))

/-- **Erratum `(2.56)` trace identity**: for unit `n`,
`surfaceMechPressure (surfaceViscousStressSource n Ps bs T vs x) = Ps - (bs/(2T)) div_Γ vs`. -/
theorem surfaceMechPressure_surfaceViscousStressSource {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (Ps bs T : ℝ) (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    surfaceMechPressure (surfaceViscousStressSource n Ps bs T vs x) =
      Ps - (bs / (2 * T)) * vecSurfaceDiv n vs x := by
  rw [surfaceMechPressure_def, surfaceViscousStressSource_def, trace_add, trace_smul,
    trace_tangentProj_eq_two hn, trace_smul, trace_surfaceSymmGrad hn]
  simp only [smul_eq_mul, div_eq_mul_inv, _root_.mul_inv_rev]; ring

theorem surfaceMechPressure_surfaceViscousStressDeviatoric {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (Ps bs T : ℝ) (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    surfaceMechPressure (surfaceViscousStressDeviatoric n Ps bs T vs x) = Ps := by
  rw [surfaceMechPressure_def, surfaceViscousStressDeviatoric_def, trace_add, trace_smul,
    trace_tangentProj_eq_two hn, trace_smul, trace_sub, trace_surfaceSymmGrad hn, trace_smul,
    trace_tangentProj_eq_two hn]
  simp only [smul_eq_mul, div_eq_mul_inv]; ring

theorem surfaceTracelessStress_surfaceViscousStress {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (Ps bs T : ℝ) (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    surfaceTracelessStress n (surfaceViscousStressSource n Ps bs T vs x) =
        (bs / T) •
          (surfaceSymmGrad n vs x - ((2 : ℝ)⁻¹ * vecSurfaceDiv n vs x) • tangentProj n) ∧
      surfaceTracelessStress n (surfaceViscousStressDeviatoric n Ps bs T vs x) =
        (bs / T) •
          (surfaceSymmGrad n vs x - ((2 : ℝ)⁻¹ * vecSurfaceDiv n vs x) • tangentProj n) :=
  ⟨by ext i j; simp only [surfaceTracelessStress_apply,
      surfaceMechPressure_surfaceViscousStressSource hn, surfaceViscousStressSource_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, div_eq_mul_inv, _root_.mul_inv_rev]; ring,
   by ext i j; simp only [surfaceTracelessStress_apply,
      surfaceMechPressure_surfaceViscousStressDeviatoric hn, surfaceViscousStressDeviatoric_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring⟩

theorem surfaceViscousStress_zero_shear (n : Fin 3 → ℝ) (Ps T : ℝ)
    (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    surfaceViscousStressSource n Ps 0 T vs x = -Ps • tangentProj n ∧
      surfaceViscousStressDeviatoric n Ps 0 T vs x = -Ps • tangentProj n := by
  simp [surfaceViscousStressSource_def, surfaceViscousStressDeviatoric_def]

/-- **Curved circular-cylinder counterexample to `(2.56)`**: on the unit circular
cylinder with `vs = circularCylinderNormalField` (`div_Γ vs = 1`), `bs > 0`, `surfaceMechPressure`
of `surfaceViscousStressSource` strictly differs from `Ps` (`0 ≠ 1`), while
`surfaceViscousStressDeviatoric` matches `Ps`. -/
theorem exists_curved_surfaceViscousStressSource_discrepancy :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
      (vs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Ps bs T : ℝ),
      IsCompactOrientedC2Surface Γ dΓ nField nBdry ∧ x ∈ Γ ∧ 0 < bs ∧ 0 < T ∧
        vecSurfaceDiv (nField x) vs x ≠ 0 ∧
        surfaceMechPressure (surfaceViscousStressSource (nField x) Ps bs T vs x) ≠ Ps ∧
        surfaceMechPressure (surfaceViscousStressDeviatoric (nField x) Ps bs T vs x) = Ps := by
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]
  have hn_u : IsUnitNormal (circularCylinderNormalField x₀) :=
    cylNormal_unitX.symm ▸ isUnitNormal_cylX
  have hdiv :
      vecSurfaceDiv (circularCylinderNormalField x₀) circularCylinderNormalField x₀ = 1 := by
    rw [← TangentialCalculus.meanCurvature_eq_vecSurfaceDiv,
      meanCurvature_circularCylinderNormalField_unitX]
  refine ⟨_, _, circularCylinderNormalField, circularCylinderBdryConormal 1, x₀,
    circularCylinderNormalField, 1, 2, 1,
    isCompactOrientedC2Surface_circularCylinder (R := 1) (z₁ := -1) (z₂ := 1) one_pos (by norm_num),
    mem_unitCyl_unitX, by norm_num, one_pos, by rw [hdiv]; norm_num, ?_,
    surfaceMechPressure_surfaceViscousStressDeviatoric hn_u 1 2 1 circularCylinderNormalField x₀⟩
  rw [surfaceMechPressure_surfaceViscousStressSource hn_u, hdiv]; norm_num

/-- Interfacial dilatational law `p^s_i - P^s_i = (c^s_i / T)(div_Σ v^s_{i,τ} + κ_Σ v^s_{i,n})`
(`(2.57)`, line 674). -/
def IsSurfaceDilatationalLaw (ps Ps cs T : ℝ) (nField vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (vsn : ℝ) (x : Fin 3 → ℝ) : Prop :=
  ps - Ps = (cs / T) * (vecSurfaceDiv (nField x) vτ x + meanCurvature nField x * vsn)
theorem isSurfaceDilatationalLaw_def (ps Ps cs T : ℝ) (nField vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (vsn : ℝ) (x : Fin 3 → ℝ) : IsSurfaceDilatationalLaw ps Ps cs T nField vτ vsn x ↔
      ps - Ps = (cs / T) * (vecSurfaceDiv (nField x) vτ x + meanCurvature nField x * vsn) :=
  Iff.rfl
@[simp, grind =] theorem isSurfaceDilatationalLaw_iff (ps Ps cs T : ℝ)
    (nField vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (vsn : ℝ) (x : Fin 3 → ℝ) :
    IsSurfaceDilatationalLaw ps Ps cs T nField vτ vsn x ↔
      ps - Ps = (cs / T) * (vecSurfaceDiv (nField x) vτ x + meanCurvature nField x * vsn) :=
  Iff.rfl

/-- At `b^s_i = 0, c^s_i = 0`, `IsSurfaceDilatationalLaw` forces `P^s_i = p^s_i` and both
`surfaceViscousStressSource` and `surfaceViscousStressDeviatoric` coincide with `-p^s_i P_i`. -/
theorem surfaceViscousStress_zero_viscosity {nField vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} {ps Ps T vsn : ℝ}
    (hdil : IsSurfaceDilatationalLaw ps Ps 0 T nField vτ vsn x) :
    Ps = ps ∧
      surfaceViscousStressSource (nField x) Ps 0 T vτ x = -ps • tangentProj (nField x) ∧
      surfaceViscousStressDeviatoric (nField x) Ps 0 T vτ x = -ps • tangentProj (nField x) := by
  rw [isSurfaceDilatationalLaw_iff, zero_div, zero_mul, sub_eq_zero] at hdil
  subst hdil; exact ⟨rfl, surfaceViscousStress_zero_shear (nField x) ps T vτ x⟩

/-- Onsager interfacial normal mass-transfer law `(2.58)` (line 675). -/
def IsOnsagerMassTransferLaw (ρL vLn vsn ki T μs μL pL : ℝ) (SL : Matrix (Fin 3) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) : Prop :=
  ρL * (vLn - vsn) =
    ki * T * ((μs - μL) + ρL⁻¹ * dotProduct n ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ n))
theorem isOnsagerMassTransferLaw_def (ρL vLn vsn ki T μs μL pL : ℝ)
    (SL : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    IsOnsagerMassTransferLaw ρL vLn vsn ki T μs μL pL SL n ↔ ρL * (vLn - vsn) = ki * T *
      ((μs - μL) + ρL⁻¹ * dotProduct n ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ n)) :=
  Iff.rfl
@[simp, grind =] theorem isOnsagerMassTransferLaw_iff (ρL vLn vsn ki T μs μL pL : ℝ)
    (SL : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    IsOnsagerMassTransferLaw ρL vLn vsn ki T μs μL pL SL n ↔ ρL * (vLn - vsn) = ki * T *
      ((μs - μL) + ρL⁻¹ * dotProduct n ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ n)) :=
  Iff.rfl

/-- Onsager tangential traction-slip relation `(1/2)[(S₁ + S₂) n]_τ = (β / T)(v₁ - v₂)_τ`
(`(2.59)` and `(2.61)`, lines 676, 680). -/
def IsOnsagerTangentialSlipLaw (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ) (v₁ v₂ n : Fin 3 → ℝ)
    (β T : ℝ) : Prop :=
  (2 : ℝ)⁻¹ • tangentialComp ((S₁ + S₂) *ᵥ n) n = (β / T) • tangentialComp (v₁ - v₂) n
theorem isOnsagerTangentialSlipLaw_def (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ) (v₁ v₂ n : Fin 3 → ℝ)
    (β T : ℝ) : IsOnsagerTangentialSlipLaw S₁ S₂ v₁ v₂ n β T ↔
      (2 : ℝ)⁻¹ • tangentialComp ((S₁ + S₂) *ᵥ n) n = (β / T) • tangentialComp (v₁ - v₂) n :=
  Iff.rfl
@[simp, grind =] theorem isOnsagerTangentialSlipLaw_iff (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (v₁ v₂ n : Fin 3 → ℝ) (β T : ℝ) : IsOnsagerTangentialSlipLaw S₁ S₂ v₁ v₂ n β T ↔
      (2 : ℝ)⁻¹ • tangentialComp ((S₁ + S₂) *ᵥ n) n = (β / T) • tangentialComp (v₁ - v₂) n :=
  Iff.rfl

/-- Onsager interfacial tangential velocity `(1/2)(v₁ + v₂)_τ - α T [(S₁ - S₂) n]_τ`
(`(2.60)` and `(2.62)`, lines 679, 684). -/
def onsagerSurfaceTangentialVel (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ) (v₁ v₂ n : Fin 3 → ℝ)
    (α T : ℝ) : Fin 3 → ℝ :=
  (2 : ℝ)⁻¹ • tangentialComp (v₁ + v₂) n - (α * T) • tangentialComp ((S₁ - S₂) *ᵥ n) n
theorem onsagerSurfaceTangentialVel_def (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ) (v₁ v₂ n : Fin 3 → ℝ)
    (α T : ℝ) : onsagerSurfaceTangentialVel S₁ S₂ v₁ v₂ n α T =
      (2 : ℝ)⁻¹ • tangentialComp (v₁ + v₂) n - (α * T) • tangentialComp ((S₁ - S₂) *ᵥ n) n := by
  rfl
@[simp, grind =] theorem onsagerSurfaceTangentialVel_apply (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (v₁ v₂ n : Fin 3 → ℝ) (α T : ℝ) (i : Fin 3) :
    onsagerSurfaceTangentialVel S₁ S₂ v₁ v₂ n α T i =
      (2 : ℝ)⁻¹ * tangentialComp (v₁ + v₂) n i - (α * T) * tangentialComp ((S₁ - S₂) *ᵥ n) n i := by
  rfl

/-- Onsager interfacial tangential velocity law (`(2.60)` and `(2.62)`). -/
def IsOnsagerSurfaceTangentialVelLaw (vs : Fin 3 → ℝ) (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (v₁ v₂ n : Fin 3 → ℝ) (α T : ℝ) : Prop :=
  tangentialComp vs n = onsagerSurfaceTangentialVel S₁ S₂ v₁ v₂ n α T
theorem isOnsagerSurfaceTangentialVelLaw_def (vs : Fin 3 → ℝ) (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (v₁ v₂ n : Fin 3 → ℝ) (α T : ℝ) : IsOnsagerSurfaceTangentialVelLaw vs S₁ S₂ v₁ v₂ n α T ↔
      tangentialComp vs n = onsagerSurfaceTangentialVel S₁ S₂ v₁ v₂ n α T := Iff.rfl
@[simp, grind =] theorem isOnsagerSurfaceTangentialVelLaw_iff (vs : Fin 3 → ℝ)
    (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ) (v₁ v₂ n : Fin 3 → ℝ) (α T : ℝ) :
    IsOnsagerSurfaceTangentialVelLaw vs S₁ S₂ v₁ v₂ n α T ↔
      tangentialComp vs n = onsagerSurfaceTangentialVel S₁ S₂ v₁ v₂ n α T := Iff.rfl

/-! #### Second Law (`σ ≥ 0`) for Bulk and Interfacial Entropy Production -/

private lemma inner_deviatoric3_symmGradVec (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    let D₀ := symmGradVec v x - ((3 : ℝ)⁻¹ * ambientDivVec v x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    ⟪D₀, symmGradVec v x⟫_ℝ = ⟪D₀, D₀⟫_ℝ := by
  intro D₀
  have htr : Matrix.trace D₀ = 0 := by
    dsimp only [D₀]; rw [trace_sub, trace_symmGradVec, trace_smul, trace_one, Fintype.card_fin]
    simp only [Nat.cast_ofNat, smul_eq_mul]; ring
  have hsymm : D₀ᵀ = D₀ := by
    dsimp only [D₀]; rw [transpose_sub, transpose_symmGradVec, transpose_smul, transpose_one]
  have hone : ⟪D₀, (1 : Matrix (Fin 3) (Fin 3) ℝ)⟫_ℝ = 0 := by
    rw [frobenius_inner_eq_trace_transpose_mul, hsymm, Matrix.mul_one, htr]
  conv_lhs => rw [show symmGradVec v x =
    D₀ + ((3 : ℝ)⁻¹ * ambientDivVec v x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) by dsimp only [D₀]; abel]
  rw [inner_add_right, frobenius_smul_right_oc, hone, mul_zero, add_zero]

private lemma inner_deviatoric2_surfaceSymmGrad {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    let D₀ := surfaceSymmGrad n v x - ((2 : ℝ)⁻¹ * vecSurfaceDiv n v x) • tangentProj n
    ⟪D₀, surfaceSymmGrad n v x⟫_ℝ = ⟪D₀, D₀⟫_ℝ := by
  intro D₀
  have htr : Matrix.trace D₀ = 0 := by
    dsimp only [D₀]
    rw [trace_sub, trace_surfaceSymmGrad hn, trace_smul, trace_tangentProj_eq_two hn, smul_eq_mul]
    ring
  have hsymm : D₀ᵀ = D₀ := by
    dsimp only [D₀]
    rw [transpose_sub, transpose_surfaceSymmGrad, transpose_smul, transpose_tangentProj]
  have hP : ⟪D₀, tangentProj n⟫_ℝ = 0 := by
    rw [frobenius_inner_eq_trace_transpose_mul, hsymm,
      ((isInPlaneTensor_surfaceSymmGrad hn v x).sub
        ((isInPlaneTensor_tangentProj hn).smul _)).mul_tangentProj_eq_self, htr]
  conv_lhs => rw [show surfaceSymmGrad n v x =
    D₀ + ((2 : ℝ)⁻¹ * vecSurfaceDiv n v x) • tangentProj n by dsimp only [D₀]; abel]
  rw [inner_add_right, frobenius_smul_right_oc, hP, mul_zero, add_zero]

/-- **Second Law for Bulk Liquid (`σ^L ≥ 0`)**. -/
theorem bulkEntropyProductionExpr_liquid_nonneg {PL aL bL : ℝ} {vL : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (haL : 0 ≤ aL) (hbL : 0 ≤ bL)
    (hT_diff : DifferentiableAt ℝ T x) (hT_pos : 0 < T x) (hdiv : ambientDivVec vL x = 0) :
    0 ≤ bulkEntropyProductionExpr (fourierBulkHeatFlux aL T)
      (liquidNewtonianStress PL bL (T x) vL x) vL T x := by
  rw [bulkEntropyProductionExpr_def, fourierBulkHeatFlux_eq_smul_ambientGrad_inv aL hT_diff
      hT_pos.ne', bulkTracelessStress_liquidNewtonianStress_of_div_eq_zero PL bL (T x) hdiv,
    smul_dotProduct, smul_eq_mul, frobenius_smul_left_oc, frobenius_smul_right_oc]
  have h1 := mul_nonneg haL (dotProduct_self_nonneg_oc (ambientGrad (fun y ↦ (T y)⁻¹) x))
  have h2 : 0 ≤ bL / T x * ((T x)⁻¹ * ⟪symmGradVec vL x, symmGradVec vL x⟫_ℝ) :=
    mul_nonneg (div_nonneg hbL hT_pos.le)
      (mul_nonneg (inv_nonneg.mpr hT_pos.le) real_inner_self_nonneg)
  linarith

/-- **Second Law for Rigid Solid (`σ^S ≥ 0`)**. -/
theorem solidEntropyProductionExpr_fourier_nonneg {aS : ℝ} {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (haS : 0 ≤ aS) (hT_diff : DifferentiableAt ℝ T x) (hT_pos : 0 < T x) :
    0 ≤ solidEntropyProductionExpr (fourierBulkHeatFlux aS T) T x := by
  rw [solidEntropyProductionExpr_def,
    fourierBulkHeatFlux_eq_smul_ambientGrad_inv aS hT_diff hT_pos.ne', smul_dotProduct, smul_eq_mul]
  exact mul_nonneg haS (dotProduct_self_nonneg_oc _)

private lemma gas_quadratic_nonneg {aG bG κ Tval : ℝ} (vG : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (haG : 0 ≤ aG) (hbG : 0 ≤ bG) (hκ : 0 ≤ κ)
    (hT_diff : DifferentiableAt ℝ T x) (hT_pos : 0 < T x) (hTv : Tval = T x) :
    0 ≤ dotProduct (fourierBulkHeatFlux aG T x) (ambientGrad (fun y ↦ (T y)⁻¹) x) +
      ⟪(bG / Tval) • (symmGradVec vG x - ((3 : ℝ)⁻¹ * ambientDivVec vG x) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ)), (T x)⁻¹ • symmGradVec vG x⟫_ℝ +
      (κ / Tval) * ambientDivVec vG x * (T x)⁻¹ * ambientDivVec vG x := by
  subst hTv
  let D₀ := symmGradVec vG x - ((3 : ℝ)⁻¹ * ambientDivVec vG x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  rw [fourierBulkHeatFlux_eq_smul_ambientGrad_inv aG hT_diff hT_pos.ne', smul_dotProduct,
    smul_eq_mul, frobenius_smul_left_oc, frobenius_smul_right_oc,
    inner_deviatoric3_symmGradVec vG x]
  have h1 := mul_nonneg haG (dotProduct_self_nonneg_oc (ambientGrad (fun y ↦ (T y)⁻¹) x))
  have h2 : 0 ≤ bG / T x * ((T x)⁻¹ * ⟪D₀, D₀⟫_ℝ) :=
    mul_nonneg (div_nonneg hbG hT_pos.le)
      (mul_nonneg (inv_nonneg.mpr hT_pos.le) real_inner_self_nonneg)
  have h3 : κ / T x * ambientDivVec vG x * (T x)⁻¹ * ambientDivVec vG x =
      (κ / T x) * (T x)⁻¹ * (ambientDivVec vG x) ^ 2 := by ring
  have h3_nn : 0 ≤ (κ / T x) * (T x)⁻¹ * (ambientDivVec vG x) ^ 2 := by positivity
  dsimp only [D₀] at h2; linarith

/-- **Second Law for Zero-Density Derived Gas Entropy Production (`σ^G ≥ 0`, `p^G = 0`)**. -/
theorem gasEntropyProductionDerived_nonneg {aG bG cG : ℝ} {vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (haG : 0 ≤ aG) (hbG : 0 ≤ bG) (hcG : 0 ≤ cG)
    (hT_diff : DifferentiableAt ℝ T x) (hT_pos : 0 < T x) :
    0 ≤ gasEntropyProductionDerived (fourierBulkHeatFlux aG T)
        (gasViscousStressDeviatoric 0 bG cG (T x) vG x) vG T x ∧
      0 ≤ gasEntropyProductionDerived (fourierBulkHeatFlux aG T)
        (gasViscousStressSource 0 bG cG (T x) vG x) vG T x := by
  have htr := bulkTracelessStress_gasViscousStress 0 bG cG (T x) vG x
  have hd := sub_bulkMechPressure_gasViscousStressDeviatoric 0 bG cG (T x) vG x
  have hs := sub_bulkMechPressure_gasViscousStressSource 0 bG cG (T x) vG x
  have hpd : bulkMechPressure (gasViscousStressDeviatoric 0 bG cG (T x) vG x) =
      -(cG / T x * ambientDivVec vG x) := by linarith
  have hps : bulkMechPressure (gasViscousStressSource 0 bG cG (T x) vG x) =
      -((cG + bG / 3) / T x * ambientDivVec vG x) := by linarith
  refine ⟨?_, ?_⟩
  · rw [gasEntropyProductionDerived_def, htr.2, hpd, sub_eq_add_neg, neg_mul, neg_mul, neg_neg]
    simpa [add_assoc] using gas_quadratic_nonneg vG haG hbG hcG hT_diff hT_pos rfl
  · rw [gasEntropyProductionDerived_def, htr.1, hps, sub_eq_add_neg, neg_mul, neg_mul, neg_neg]
    simpa [add_assoc] using gas_quadratic_nonneg vG haG hbG (by linarith) hT_diff hT_pos rfl

/-- **Second Law for Source Gas Entropy Production (`(2.49)` + `(2.53)`)**. -/
theorem gasEntropyProductionSource_nonneg {pG aG bG cG : ℝ} {vG : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {T : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (haG : 0 ≤ aG) (hbG : 0 ≤ bG) (hcG : 0 ≤ cG)
    (hT_diff : DifferentiableAt ℝ T x) (hT_pos : 0 < T x) :
    0 ≤ gasEntropyProductionSource pG (fourierBulkHeatFlux aG T)
        (gasViscousStressDeviatoric pG bG cG (T x) vG x) vG T x ∧
      0 ≤ gasEntropyProductionSource pG (fourierBulkHeatFlux aG T)
        (gasViscousStressSource pG bG cG (T x) vG x) vG T x := by
  have htr := bulkTracelessStress_gasViscousStress pG bG cG (T x) vG x
  refine ⟨?_, ?_⟩
  · rw [gasEntropyProductionSource_def, htr.2, sub_bulkMechPressure_gasViscousStressDeviatoric]
    exact gas_quadratic_nonneg vG haG hbG hcG hT_diff hT_pos rfl
  · rw [gasEntropyProductionSource_def, htr.1, sub_bulkMechPressure_gasViscousStressSource]
    exact gas_quadratic_nonneg vG haG hbG (by linarith) hT_diff hT_pos rfl

/-- **Second Law for Liquid-Adjacent Interfacial Entropy Production (`σ^s_i ≥ 0`)**. -/
theorem liquidInterfaceEntropyProductionSource_nonneg
    {nField vs vτ Jqs : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {ps μs T : (Fin 3 → ℝ) → ℝ}
    {Ps as bs cs ki αi βi vsn ρL μL pL vLn : ℝ} {vL vξ x : Fin 3 → ℝ}
    {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} (hn : IsUnitNormal (nField x))
    (hT_diff : DifferentiableAt ℝ T x) (hT_pos : 0 < T x)
    (has : 0 ≤ as) (hbs : 0 ≤ bs) (hcs : 0 ≤ cs) (hki : 0 ≤ ki) (hα : 0 ≤ αi) (hβ : 0 ≤ βi)
    (hJqs : Jqs x = fourierSurfaceHeatFlux as (nField x) T x)
    (hSs : Ss x = surfaceViscousStressDeviatoric (nField x) Ps bs (T x) vτ x)
    (hdil : IsSurfaceDilatationalLaw (ps x) Ps cs (T x) nField vτ vsn x)
    (hmass : IsOnsagerMassTransferLaw ρL vLn vsn ki (T x) (μs x) μL pL SL (nField x))
    (hslip : IsOnsagerTangentialSlipLaw SL Sξ vL vξ (nField x) βi (T x))
    (hvel : IsOnsagerSurfaceTangentialVelLaw (vs x) SL Sξ vL vξ (nField x) αi (T x)) :
    0 ≤ liquidInterfaceEntropyProductionSource nField vs vτ Ss Jqs ps μs vsn ρL μL pL vLn
      vL vξ SL Sξ T x := by
  have hT0 : T x ≠ 0 := hT_pos.ne'
  rw [isSurfaceDilatationalLaw_iff] at hdil; rw [isOnsagerMassTransferLaw_iff] at hmass
  rw [isOnsagerTangentialSlipLaw_iff] at hslip; rw [isOnsagerSurfaceTangentialVelLaw_iff] at hvel
  let gτ := scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x
  let Dτ₀ := surfaceSymmGrad (nField x) vτ x -
    ((2 : ℝ)⁻¹ * vecSurfaceDiv (nField x) vτ x) • tangentProj (nField x)
  let divSurf := vecSurfaceDiv (nField x) vτ x + meanCurvature nField x * vsn
  let Xm := (μs x - μL) +
    ρL⁻¹ * dotProduct (nField x) ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x)
  let slipVec := tangentialComp (vL - vξ) (nField x)
  let diffTr := tangentialComp ((SL - Sξ) *ᵥ nField x) (nField x)
  have ht1 : dotProduct (Jqs x) gτ = as * dotProduct gτ gτ := by
    rw [hJqs, fourierSurfaceHeatFlux_eq_smul_scalarTangentialGrad_inv as (nField x) hT_diff hT0,
      smul_dotProduct, smul_eq_mul]
  have ht2 : (T x)⁻¹ * ⟪surfaceTracelessStress (nField x) (Ss x),
      surfaceSymmGrad (nField x) vτ x⟫_ℝ = (bs / (T x) ^ 2) * ⟪Dτ₀, Dτ₀⟫_ℝ := by
    rw [hSs, (surfaceTracelessStress_surfaceViscousStress hn Ps bs (T x) vτ x).2,
      frobenius_smul_left_oc, inner_deviatoric2_surfaceSymmGrad hn vτ x]
    change (T x)⁻¹ * (bs / T x * ⟪Dτ₀, Dτ₀⟫_ℝ) = _; field_simp [hT0]
  have ht3 : (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) * divSurf =
      (cs / (T x) ^ 2) * divSurf ^ 2 := by
    rw [hSs, surfaceMechPressure_surfaceViscousStressDeviatoric hn, hdil]
    change (T x)⁻¹ * (cs / T x * divSurf) * divSurf = _; field_simp [hT0]
  have ht4 : (T x)⁻¹ * ρL * (vLn - vsn) * Xm = ki * Xm ^ 2 := by
    calc (T x)⁻¹ * ρL * (vLn - vsn) * Xm = (T x)⁻¹ * (ρL * (vLn - vsn)) * Xm := by ring
      _ = (T x)⁻¹ * (ki * T x * Xm) * Xm := by rw [hmass]
      _ = ki * Xm ^ 2 := by field_simp [hT0]
  have ht5 : (2 * T x)⁻¹ * dotProduct (tangentialComp ((SL + Sξ) *ᵥ nField x) (nField x)) slipVec =
      (βi / (T x) ^ 2) * dotProduct slipVec slipVec := by
    have hs := congrArg ((2 : ℝ) • ·) hslip
    rw [smul_smul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_smul, smul_smul] at hs
    rw [hs, smul_dotProduct, smul_eq_mul]
    change (2 * T x)⁻¹ * (2 * (βi / T x) * dotProduct slipVec slipVec) = _; field_simp [hT0]
  have ht6 : -(T x)⁻¹ * dotProduct diffTr (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vL + vξ))
      (nField x)) = αi * dotProduct diffTr diffTr := by
    have hv : tangentialComp (vs x - (2 : ℝ)⁻¹ • (vL + vξ)) (nField x) = -(αi * T x) • diffTr := by
      rw [tangentialComp_sub_oc, tangentialComp_smul_oc, hvel, onsagerSurfaceTangentialVel_def]
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, diffTr]; ring
    rw [hv, dotProduct_smul, smul_eq_mul]
    change -(T x)⁻¹ * (-(αi * T x) * dotProduct diffTr diffTr) = _; field_simp [hT0]
  rw [liquidInterfaceEntropyProductionSource_def, ht1, ht2, ht3, ht4, ht5]
  have heq : as * dotProduct gτ gτ + bs / T x ^ 2 * ⟪Dτ₀, Dτ₀⟫_ℝ +
      cs / T x ^ 2 * divSurf ^ 2 + ki * Xm ^ 2 + βi / T x ^ 2 * dotProduct slipVec slipVec -
      (T x)⁻¹ * dotProduct diffTr (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vL + vξ)) (nField x)) =
    as * dotProduct gτ gτ + bs / T x ^ 2 * ⟪Dτ₀, Dτ₀⟫_ℝ + cs / T x ^ 2 * divSurf ^ 2 +
      ki * Xm ^ 2 + βi / T x ^ 2 * dotProduct slipVec slipVec + αi * dotProduct diffTr diffTr := by
    linarith [ht6]
  rw [heq]
  have h1 := mul_nonneg has (dotProduct_self_nonneg_oc gτ)
  have h2 := mul_nonneg (div_nonneg hbs (sq_nonneg (T x))) (real_inner_self_nonneg (x := Dτ₀))
  have h3 : 0 ≤ cs / T x ^ 2 * divSurf ^ 2 := by positivity
  have h4 : 0 ≤ ki * Xm ^ 2 := by positivity
  have h5 := mul_nonneg (div_nonneg hβ (sq_nonneg (T x))) (dotProduct_self_nonneg_oc slipVec)
  have h6 := mul_nonneg hα (dotProduct_self_nonneg_oc diffTr)
  linarith

/-- **Second Law for Gas–Solid Interfacial Entropy Production (`σ^s_3 ≥ 0`)**. -/
theorem gasSolidInterfaceEntropyProductionSource_nonneg
    {nField vs vτ Jqs : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {ps T : (Fin 3 → ℝ) → ℝ}
    {Ps as3 bs3 cs3 α3 β3 vsn : ℝ} {vG vS x : Fin 3 → ℝ} {SG SS : Matrix (Fin 3) (Fin 3) ℝ}
    (hn : IsUnitNormal (nField x)) (hT_diff : DifferentiableAt ℝ T x) (hT_pos : 0 < T x)
    (has : 0 ≤ as3) (hbs : 0 ≤ bs3) (hcs : 0 ≤ cs3) (hα : 0 ≤ α3) (hβ : 0 ≤ β3)
    (hJqs : Jqs x = fourierSurfaceHeatFlux as3 (nField x) T x)
    (hSs : Ss x = surfaceViscousStressDeviatoric (nField x) Ps bs3 (T x) vτ x)
    (hdil : IsSurfaceDilatationalLaw (ps x) Ps cs3 (T x) nField vτ vsn x)
    (hslip : IsOnsagerTangentialSlipLaw SG SS vG vS (nField x) β3 (T x))
    (hvel : IsOnsagerSurfaceTangentialVelLaw (vs x) SG SS vG vS (nField x) α3 (T x)) :
    0 ≤ gasSolidInterfaceEntropyProductionSource nField vs vτ Ss Jqs ps vsn vG vS SG SS T x := by
  have h0 := liquidInterfaceEntropyProductionSource_nonneg (μs := fun _ ↦ 0) (ρL := 0) (μL := 0)
    (pL := 0) (vLn := vsn) (ki := 0) hn hT_diff hT_pos has hbs hcs le_rfl hα hβ hJqs hSs hdil
    (by simp) hslip hvel
  simpa [gasSolidInterfaceEntropyProductionSource_def,
    liquidInterfaceEntropyProductionSource_def] using h0

/-- **Second Law for `liquidInterfaceEntropyProductionExact` at `b^s_i = 0`** with vanishing
kinetic jump and external normal power. -/
theorem liquidInterfaceEntropyProductionExact_nonneg_of_bs_zero
    {nField vs vτ Jqs : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {ps μs T : (Fin 3 → ℝ) → ℝ}
    {Ps as cs ki αi βi vsn ρL μL pL vLn : ℝ} {vL vξ x : Fin 3 → ℝ}
    {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} (hn : IsUnitNormal (nField x)) (hρL : ρL ≠ 0)
    (hT_diff : DifferentiableAt ℝ T x) (hT_pos : 0 < T x)
    (has : 0 ≤ as) (hcs : 0 ≤ cs) (hki : 0 ≤ ki) (hα : 0 ≤ αi) (hβ : 0 ≤ βi)
    (hJqs : Jqs x = fourierSurfaceHeatFlux as (nField x) T x)
    (hSs : Ss x = surfaceViscousStressDeviatoric (nField x) Ps 0 (T x) vτ x)
    (hdil : IsSurfaceDilatationalLaw (ps x) Ps cs (T x) nField vτ vsn x)
    (hmass : IsOnsagerMassTransferLaw ρL vLn vsn ki (T x) (μs x) μL pL SL (nField x))
    (hslip : IsOnsagerTangentialSlipLaw SL Sξ vL vξ (nField x) βi (T x))
    (hvel : IsOnsagerSurfaceTangentialVelLaw (vs x) SL Sξ vL vξ (nField x) αi (T x))
    (hkin : (vLn - vsn) * dotProduct (vL - vs x) (vL - vs x) = 0)
    (hnormξ : dotProduct (nField x) (Sξ *ᵥ nField x) * (dotProduct vξ (nField x) - vsn) = 0) :
    0 ≤ liquidInterfaceEntropyProductionExact nField vs vτ Ss Jqs ps μs vsn ρL μL pL vLn
      vL vξ SL Sξ T x := by
  have hsrc := liquidInterfaceEntropyProductionSource_nonneg hn hT_diff hT_pos has le_rfl hcs hki
    hα hβ hJqs hSs hdil hmass hslip hvel
  have hsub := liquidInterfaceEntropyProductionExact_sub_source (nField := nField) (vs := vs)
    (vτ := vτ) (Ss := Ss) (Jqs := Jqs) (ps := ps) (μs := μs) (vsn := vsn) (ρL := ρL) (μL := μL)
    (pL := pL) (vLn := vLn) (vL := vL) (vξ := vξ) (SL := SL) (Sξ := Sξ) (T := T) (x := x) hρL
  have htr0 : surfaceTracelessStress (nField x) (Ss x) = 0 := by
    rw [hSs, (surfaceTracelessStress_surfaceViscousStress hn Ps 0 (T x) vτ x).2, zero_div,
      zero_smul]
  have hkin0 : (2 * T x)⁻¹ * ρL * (vLn - vsn) * dotProduct (vL - vs x) (vL - vs x) = 0 := by
    calc (2 * T x)⁻¹ * ρL * (vLn - vsn) * dotProduct (vL - vs x) (vL - vs x) =
        (2 * T x)⁻¹ * ρL * ((vLn - vsn) * dotProduct (vL - vs x) (vL - vs x)) := by ring
      _ = 0 := by rw [hkin, mul_zero]
  have hξ0 : (T x)⁻¹ * dotProduct (nField x) (Sξ *ᵥ nField x) *
      (dotProduct vξ (nField x) - vsn) = 0 := by
    calc (T x)⁻¹ * dotProduct (nField x) (Sξ *ᵥ nField x) * (dotProduct vξ (nField x) - vsn) =
        (T x)⁻¹ * (dotProduct (nField x) (Sξ *ᵥ nField x) * (dotProduct vξ (nField x) - vsn)) := by
          ring
      _ = 0 := by rw [hnormξ, mul_zero]
  rw [htr0, inner_zero_left, mul_zero, hkin0, hξ0, sub_zero, sub_zero] at hsub
  linarith

end OnsagerLinearLaws

end Papers.arxiv_2112_12406

end
