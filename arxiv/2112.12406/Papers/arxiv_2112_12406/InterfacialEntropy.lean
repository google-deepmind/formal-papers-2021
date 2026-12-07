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

public import Papers.arxiv_2112_12406.EntropyProduction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Interfacial Entropy Production Decompositions and Curved-Surface Counterexamples

Tangential/normal surface symmetric-gradient and divergence splittings, exact interfacial entropy
production derivations on liquid-adjacent (`Σ₁, Σ₂`) and gas-solid (`Σ₃`) interfaces, exact
algebraic discrepancy formulas against source equations `(2.50)`–`(2.51)`, and curved circular-
cylinder Weingarten/mean-curvature witnesses and errata counterexamples (`arXiv:2112.12406v4`,
Section 2.3.1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_12406.surfaceSymmGrad_eq_tangential_add_normal_weingarten`,
  `Papers.arxiv_2112_12406.surfaceSymmGrad_normal_eq_weingartenMap`,
  `Papers.arxiv_2112_12406.vecSurfaceDiv_eq_tangential_add_normal_curvature`: surface strain-rate
  and divergence decompositions separating tangential flow from normal motion times Weingarten/mean
  curvature.
* `Papers.arxiv_2112_12406.liquidInterfaceEntropyProductionExact`,
  `Papers.arxiv_2112_12406.liquidInterfaceEntropyProductionSource`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceEntropyProductionExact`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceEntropyProductionSource`: exact derived vs. source
  interfacial entropy production expressions on `Σ₁, Σ₂` and `Σ₃`.
* `Papers.arxiv_2112_12406.liquidInterfaceEntropyProduction_exact`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceEntropyProduction_exact`,
  `Papers.arxiv_2112_12406.liquidInterfaceEntropyProductionExact_sub_source`,
  `Papers.arxiv_2112_12406.gasSolidInterfaceEntropyProductionExact_sub_source`: derivations from
  mass, internal energy, and Gibbs relations, together with exact source discrepancies.
* `Papers.arxiv_2112_12406.weingartenMap_circularCylinderNormalField_unitX`,
  `Papers.arxiv_2112_12406.exists_curved_surfaceSymmGrad_ne_tangential`,
  `Papers.arxiv_2112_12406.exists_curved_liquidInterfaceEntropyProductionExact_ne_source`,
  `Papers.arxiv_2112_12406.exists_curved_gasSolidInterfaceEntropyProduction_exact`: genuine
  curved circular-cylinder witnesses and counterexamples under rigid solid motion and no-flux.

## Source correspondence

* `Revision_new.tex`, Section 2.3.1 (`(2.50)`–`(2.51)`, lines 618–634).

## Formalization Notes

* Equations `(2.50)`–`(2.51)` (lines 625–632) write `D v^s_{i,τ}`
  in place of `D v^s_i = D v^s_{i,τ} + v^s_{i,n} D n_i` (omitting Weingarten normal-speed coupling
  `v^s_{i,n} T⁻¹ ⟪S̃^s_i, D n_i⟫_ℝ`), and `(2.50)` omits
  `-(2T)⁻¹ ρ^L (v^L_n - v^s_{i,n}) |v^L - v^s_i|²`
  and `-T⁻¹ (n_i · S^ξ · n_i)(v^ξ_n - v^s_{i,n})` (while `(2.51)` omits bulk normal traction terms).
-/

public section

open Filter Function Matrix MeasureTheory Metric Set TangentialCalculus
open scoped ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2112_12406

private lemma frobenius_smul_right_ep (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, real_inner_comm]; simp

private def proj_ep (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k

/-! ### 1. Tangential Strain-Rate Splitting and Interfacial Entropy Production (`(2.50)`–`(2.51)`)
-/

section InterfacialEntropyProduction

private lemma dirVecSurfaceGrad_eq_of_eventuallyEq (n : Fin 3 → ℝ)
    {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (h : u =ᶠ[𝓝 x] v) :
    TangentialCalculus.dirVecSurfaceGrad n u x = TangentialCalculus.dirVecSurfaceGrad n v x := by
  have hJ : ambientJacobian u x = ambientJacobian v x := by
    ext i j
    rw [ambientJacobian_apply, ambientJacobian_apply,
      Filter.EventuallyEq.fderiv_eq (h.mono fun y hy ↦ congrFun hy i)]
  rw [TangentialCalculus.dirVecSurfaceGrad_def, TangentialCalculus.dirVecSurfaceGrad_def, hJ]

private lemma surfaceSymmGrad_eq_of_eventuallyEq (n : Fin 3 → ℝ)
    {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (h : u =ᶠ[𝓝 x] v) :
    surfaceSymmGrad n u x = surfaceSymmGrad n v x := by
  rw [surfaceSymmGrad_def, surfaceSymmGrad_def, dirVecSurfaceGrad_eq_of_eventuallyEq n h]

private lemma vecSurfaceDiv_eq_of_eventuallyEq (n : Fin 3 → ℝ)
    {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (h : u =ᶠ[𝓝 x] v) :
    TangentialCalculus.vecSurfaceDiv n u x = TangentialCalculus.vecSurfaceDiv n v x := by
  rw [TangentialCalculus.vecSurfaceDiv_def, TangentialCalculus.vecSurfaceDiv_def,
    dirVecSurfaceGrad_eq_of_eventuallyEq n h]

private lemma differentiableAt_dotProduct_ep {a b : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun y ↦ dotProduct (a y) (b y)) x :=
  DifferentiableAt.fun_sum fun i _ ↦
    (differentiableAt_pi.mp ha i).fun_mul (differentiableAt_pi.mp hb i)

private lemma differentiableAt_tangentialComp_ep {v nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hv : DifferentiableAt ℝ v x) (hn : DifferentiableAt ℝ nField x) :
    DifferentiableAt ℝ (fun y ↦ tangentialComp (v y) (nField y)) x := by
  rw [show (fun y ↦ tangentialComp (v y) (nField y)) =
      fun y ↦ v y - dotProduct (v y) (nField y) • nField y from
    funext fun y ↦ by rw [tangentialComp_def, tangentProj_mulVec, dotProduct_comm]]
  exact hv.sub ((differentiableAt_dotProduct_ep hv hn).fun_smul hn)

/-- **Surface Symmetric-Gradient Decomposition**: for `v^s = v^s_τ + v^s_n n`,
`surfaceSymmGrad n v^s x = surfaceSymmGrad n v^s_τ x + (v^s ⬝ᵥ n) • surfaceSymmGrad n n x`. -/
theorem surfaceSymmGrad_eq_tangential_add_normal_weingarten
    {nField vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hn_unit : IsUnitNormal (nField x)) (hn : DifferentiableAt ℝ nField x)
    (hvs : DifferentiableAt ℝ vs x)
    (hvτ : ∀ᶠ y in 𝓝 x, vτ y = tangentialComp (vs y) (nField y)) :
    surfaceSymmGrad (nField x) vs x =
      surfaceSymmGrad (nField x) vτ x +
        dotProduct (vs x) (nField x) • surfaceSymmGrad (nField x) nField x := by
  let vτ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ tangentialComp (vs y) (nField y)
  let vsn : (Fin 3 → ℝ) → ℝ := fun y ↦ dotProduct (vs y) (nField y)
  have hvsn_d : DifferentiableAt ℝ vsn x := differentiableAt_dotProduct_ep hvs hn
  have hvτ₀_d : DifferentiableAt ℝ vτ₀ x := differentiableAt_tangentialComp_ep hvs hn
  have hsplit : vs = fun y ↦ vτ₀ y + vsn y • nField y := funext fun y ↦ by
    simpa [vτ₀, vsn, normalComp_def] using eq_tangentialComp_add_normalComp (vs y) (nField y)
  have hgrad : TangentialCalculus.dirVecSurfaceGrad (nField x) vs x =
      TangentialCalculus.dirVecSurfaceGrad (nField x) vτ₀ x +
        vsn x • TangentialCalculus.dirVecSurfaceGrad (nField x) nField x +
        Matrix.vecMulVec (nField x)
          (TangentialCalculus.scalarTangentialGrad (nField x) vsn x) := by
    conv_lhs => rw [hsplit]
    rw [TangentialCalculus.dirVecSurfaceGrad_add (nField x) hvτ₀_d (hvsn_d.fun_smul hn),
      TangentialCalculus.dirVecSurfaceGrad_scalar_mul (nField x) hvsn_d hn, add_assoc]
  let P := tangentProj (nField x)
  let Gτ := TangentialCalculus.dirVecSurfaceGrad (nField x) vτ₀ x
  let Gn := TangentialCalculus.dirVecSurfaceGrad (nField x) nField x
  let M := Matrix.vecMulVec (nField x)
    (TangentialCalculus.scalarTangentialGrad (nField x) vsn x)
  have hPM : P * M = 0 := by
    rw [Matrix.mul_vecMulVec, tangentProj_mulVec_self hn_unit, zero_vecMulVec]
  have hMT_P : Mᵀ * P = 0 := by
    rw [Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul, ← mulVec_transpose,
      transpose_tangentProj, tangentProj_mulVec_self hn_unit, vecMulVec_zero]
  have hM_drop : P * (M + Mᵀ) * P = 0 := by
    rw [Matrix.mul_add, Matrix.add_mul, hPM, Matrix.zero_mul, zero_add,
      Matrix.mul_assoc P Mᵀ P, hMT_P, Matrix.mul_zero]
  rw [surfaceSymmGrad_eq_of_eventuallyEq (nField x) hvτ, surfaceSymmGrad_def,
    surfaceSymmGrad_def, surfaceSymmGrad_def, hgrad, transpose_add, transpose_add, transpose_smul]
  change (2 : ℝ)⁻¹ • (P * ((Gτ + vsn x • Gn + M) + (Gτᵀ + vsn x • Gnᵀ + Mᵀ)) * P) =
    (2 : ℝ)⁻¹ • (P * (Gτ + Gτᵀ) * P) + vsn x • ((2 : ℝ)⁻¹ • (P * (Gn + Gnᵀ) * P))
  rw [show (Gτ + vsn x • Gn + M) + (Gτᵀ + vsn x • Gnᵀ + Mᵀ) =
      (Gτ + Gτᵀ) + vsn x • (Gn + Gnᵀ) + (M + Mᵀ) by ext i j; simp; ring,
    Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hM_drop, add_zero,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, smul_smul, mul_comm (2 : ℝ)⁻¹ (vsn x)]

/-- When `weingartenMap nField x` is a Weingarten-type matrix (symmetric and normal-annihilating),
`surfaceSymmGrad (nField x) nField x = weingartenMap nField x`. -/
theorem surfaceSymmGrad_normal_eq_weingartenMap {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hn_unit : IsUnitNormal (nField x))
    (hW : IsWeingartenMatrix (nField x) (TangentialCalculus.weingartenMap nField x)) :
    surfaceSymmGrad (nField x) nField x = TangentialCalculus.weingartenMap nField x := by
  have hsand : tangentProj (nField x) * TangentialCalculus.weingartenMap nField x *
      tangentProj (nField x) = TangentialCalculus.weingartenMap nField x :=
    (isInPlaneTensor_iff_sandwich hn_unit _).mp hW.isInPlaneTensor
  rw [surfaceSymmGrad_def, ← TangentialCalculus.weingartenMap_def, hW.1]
  ext i j
  have hmul : (tangentProj (nField x) *
      (TangentialCalculus.weingartenMap nField x + TangentialCalculus.weingartenMap nField x) *
      tangentProj (nField x)) i j =
      (2 : ℝ) * TangentialCalculus.weingartenMap nField x i j := by
    rw [show TangentialCalculus.weingartenMap nField x + TangentialCalculus.weingartenMap nField x =
        (2 : ℝ) • TangentialCalculus.weingartenMap nField x from (two_smul ℝ _).symm,
      Matrix.mul_smul, Matrix.smul_mul, hsand]; simp
  simp [hmul]

/-- **Surface Divergence Decomposition**: for `v^s = v^s_τ + v^s_n n`,
`vecSurfaceDiv (nField x) v^s x = vecSurfaceDiv (nField x) v^s_τ x + (v^s ⬝ᵥ n) * κ`. -/
theorem vecSurfaceDiv_eq_tangential_add_normal_curvature
    {nField vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hn_unit : IsUnitNormal (nField x)) (hn : DifferentiableAt ℝ nField x)
    (hvs : DifferentiableAt ℝ vs x)
    (hvτ : ∀ᶠ y in 𝓝 x, vτ y = tangentialComp (vs y) (nField y)) :
    TangentialCalculus.vecSurfaceDiv (nField x) vs x =
      TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
        dotProduct (vs x) (nField x) * TangentialCalculus.meanCurvature nField x := by
  let vτ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ tangentialComp (vs y) (nField y)
  let vsn : (Fin 3 → ℝ) → ℝ := fun y ↦ dotProduct (vs y) (nField y)
  have hvsn_d : DifferentiableAt ℝ vsn x := differentiableAt_dotProduct_ep hvs hn
  have hvτ₀_d : DifferentiableAt ℝ vτ₀ x := differentiableAt_tangentialComp_ep hvs hn
  have hsplit : vs = fun y ↦ vτ₀ y + vsn y • nField y := funext fun y ↦ by
    simpa [vτ₀, vsn, normalComp_def] using eq_tangentialComp_add_normalComp (vs y) (nField y)
  have horth : dotProduct (TangentialCalculus.scalarTangentialGrad (nField x) vsn x)
      (nField x) = 0 := by
    rw [dotProduct_comm]
    exact TangentialCalculus.isTangentialVec_scalarTangentialGrad hn_unit vsn x
  rw [vecSurfaceDiv_eq_of_eventuallyEq (nField x) hvτ]
  conv_lhs => rw [hsplit]
  rw [TangentialCalculus.vecSurfaceDiv_add (nField x) hvτ₀_d (hvsn_d.fun_smul hn),
    TangentialCalculus.vecSurfaceDiv_scalar_mul (nField x) hvsn_d hn, horth, zero_add,
    ← TangentialCalculus.meanCurvature_eq_vecSurfaceDiv]

section InterfacialEntropyProductionDefs
variable (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
  (Jqs : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ps μs : (Fin 3 → ℝ) → ℝ)
  (vsn ρL μL pL vLn : ℝ) (vL vξ vG vS : Fin 3 → ℝ)
  (SL Sξ SG SS : Matrix (Fin 3) (Fin 3) ℝ) (T : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ)

/-- Exact derived interfacial entropy production on `Σ₁, Σ₂`, explicitly retaining the Weingarten
normal-speed coupling `v^s_n T⁻¹ ⟪S̃^s, D_Γ n⟫`, the relative-kinetic exchange
`-(2T)⁻¹ ρ^L (v^L_n - v^s_n) |v^L - v^s|²`, and the `S^ξ` normal traction
`-T⁻¹ (n · S^ξ · n) (v^ξ_n - v^s_n)`. -/
def liquidInterfaceEntropyProductionExact : ℝ :=
  dotProduct (Jqs x) (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
    (T x)⁻¹ * ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
    vsn * (T x)⁻¹ *
      ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) nField x⟫_ℝ +
    (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
      (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
        TangentialCalculus.meanCurvature nField x * vsn) +
    (T x)⁻¹ * (vLn - vsn) *
      (ρL * (μs x - μL) + dotProduct (nField x)
        ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x)) -
    (2 * T x)⁻¹ * ρL * (vLn - vsn) * dotProduct (vL - vs x) (vL - vs x) -
    (T x)⁻¹ * dotProduct (nField x) (Sξ *ᵥ nField x) * (dotProduct vξ (nField x) - vsn) +
    (2 * T x)⁻¹ * dotProduct (tangentialComp ((SL + Sξ) *ᵥ nField x) (nField x))
      (tangentialComp (vL - vξ) (nField x)) -
    (T x)⁻¹ * dotProduct (tangentialComp ((SL - Sξ) *ᵥ nField x) (nField x))
      (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vL + vξ)) (nField x))

theorem liquidInterfaceEntropyProductionExact_def :
    liquidInterfaceEntropyProductionExact nField vs vτ Ss Jqs ps μs vsn ρL μL pL vLn vL vξ
        SL Sξ T x =
      dotProduct (Jqs x)
          (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
        (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
        vsn * (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) nField x⟫_ℝ +
        (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
          (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
            TangentialCalculus.meanCurvature nField x * vsn) +
        (T x)⁻¹ * (vLn - vsn) *
          (ρL * (μs x - μL) + dotProduct (nField x)
            ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x)) -
        (2 * T x)⁻¹ * ρL * (vLn - vsn) * dotProduct (vL - vs x) (vL - vs x) -
        (T x)⁻¹ * dotProduct (nField x) (Sξ *ᵥ nField x) * (dotProduct vξ (nField x) - vsn) +
        (2 * T x)⁻¹ * dotProduct (tangentialComp ((SL + Sξ) *ᵥ nField x) (nField x))
          (tangentialComp (vL - vξ) (nField x)) -
        (T x)⁻¹ * dotProduct (tangentialComp ((SL - Sξ) *ᵥ nField x) (nField x))
          (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vL + vξ)) (nField x)) := by rfl

@[simp, grind =] theorem liquidInterfaceEntropyProductionExact_apply :
    liquidInterfaceEntropyProductionExact nField vs vτ Ss Jqs ps μs vsn ρL μL pL vLn vL vξ
        SL Sξ T x =
      dotProduct (Jqs x)
          (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
        (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
        vsn * (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) nField x⟫_ℝ +
        (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
          (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
            TangentialCalculus.meanCurvature nField x * vsn) +
        (T x)⁻¹ * (vLn - vsn) *
          (ρL * (μs x - μL) + dotProduct (nField x)
            ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x)) -
        (2 * T x)⁻¹ * ρL * (vLn - vsn) * dotProduct (vL - vs x) (vL - vs x) -
        (T x)⁻¹ * dotProduct (nField x) (Sξ *ᵥ nField x) * (dotProduct vξ (nField x) - vsn) +
        (2 * T x)⁻¹ * dotProduct (tangentialComp ((SL + Sξ) *ᵥ nField x) (nField x))
          (tangentialComp (vL - vξ) (nField x)) -
        (T x)⁻¹ * dotProduct (tangentialComp ((SL - Sξ) *ᵥ nField x) (nField x))
          (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vL + vξ)) (nField x)) := by rfl

/-- Exact source text of `(2.50)` (lines 625–627). -/
def liquidInterfaceEntropyProductionSource : ℝ :=
  dotProduct (Jqs x) (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
    (T x)⁻¹ * ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
    (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
      (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
        TangentialCalculus.meanCurvature nField x * vsn) +
    (T x)⁻¹ * ρL * (vLn - vsn) *
      ((μs x - μL) + ρL⁻¹ * dotProduct (nField x)
        ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x)) +
    (2 * T x)⁻¹ * dotProduct (tangentialComp ((SL + Sξ) *ᵥ nField x) (nField x))
      (tangentialComp (vL - vξ) (nField x)) -
    (T x)⁻¹ * dotProduct (tangentialComp ((SL - Sξ) *ᵥ nField x) (nField x))
      (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vL + vξ)) (nField x))

theorem liquidInterfaceEntropyProductionSource_def :
    liquidInterfaceEntropyProductionSource nField vs vτ Ss Jqs ps μs vsn ρL μL pL vLn vL vξ
        SL Sξ T x =
      dotProduct (Jqs x)
          (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
        (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
        (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
          (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
            TangentialCalculus.meanCurvature nField x * vsn) +
        (T x)⁻¹ * ρL * (vLn - vsn) *
          ((μs x - μL) + ρL⁻¹ * dotProduct (nField x)
            ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x)) +
        (2 * T x)⁻¹ * dotProduct (tangentialComp ((SL + Sξ) *ᵥ nField x) (nField x))
          (tangentialComp (vL - vξ) (nField x)) -
        (T x)⁻¹ * dotProduct (tangentialComp ((SL - Sξ) *ᵥ nField x) (nField x))
          (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vL + vξ)) (nField x)) := by rfl

@[simp, grind =] theorem liquidInterfaceEntropyProductionSource_apply :
    liquidInterfaceEntropyProductionSource nField vs vτ Ss Jqs ps μs vsn ρL μL pL vLn vL vξ
        SL Sξ T x =
      dotProduct (Jqs x)
          (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
        (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
        (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
          (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
            TangentialCalculus.meanCurvature nField x * vsn) +
        (T x)⁻¹ * ρL * (vLn - vsn) *
          ((μs x - μL) + ρL⁻¹ * dotProduct (nField x)
            ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x)) +
        (2 * T x)⁻¹ * dotProduct (tangentialComp ((SL + Sξ) *ᵥ nField x) (nField x))
          (tangentialComp (vL - vξ) (nField x)) -
        (T x)⁻¹ * dotProduct (tangentialComp ((SL - Sξ) *ᵥ nField x) (nField x))
          (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vL + vξ)) (nField x)) := by rfl

/-- Exact derived interfacial entropy production on `Σ₃`, explicitly retaining the Weingarten
normal-speed coupling `v^s_{3,n} T⁻¹ ⟪S̃^s_3, D_Γ n₃⟫` and bulk normal traction terms. -/
def gasSolidInterfaceEntropyProductionExact : ℝ :=
  dotProduct (Jqs x) (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
    (T x)⁻¹ * ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
    vsn * (T x)⁻¹ *
      ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) nField x⟫_ℝ +
    (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
      (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
        TangentialCalculus.meanCurvature nField x * vsn) +
    (T x)⁻¹ * (dotProduct vG (nField x) - vsn) * dotProduct (nField x) (SG *ᵥ nField x) -
    (T x)⁻¹ * dotProduct (nField x) (SS *ᵥ nField x) * (dotProduct vS (nField x) - vsn) +
    (2 * T x)⁻¹ * dotProduct (tangentialComp ((SG + SS) *ᵥ nField x) (nField x))
      (tangentialComp (vG - vS) (nField x)) -
    (T x)⁻¹ * dotProduct (tangentialComp ((SG - SS) *ᵥ nField x) (nField x))
      (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vG + vS)) (nField x))

theorem gasSolidInterfaceEntropyProductionExact_def :
    gasSolidInterfaceEntropyProductionExact nField vs vτ Ss Jqs ps vsn vG vS SG SS T x =
      dotProduct (Jqs x)
          (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
        (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
        vsn * (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) nField x⟫_ℝ +
        (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
          (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
            TangentialCalculus.meanCurvature nField x * vsn) +
        (T x)⁻¹ * (dotProduct vG (nField x) - vsn) * dotProduct (nField x) (SG *ᵥ nField x) -
        (T x)⁻¹ * dotProduct (nField x) (SS *ᵥ nField x) * (dotProduct vS (nField x) - vsn) +
        (2 * T x)⁻¹ * dotProduct (tangentialComp ((SG + SS) *ᵥ nField x) (nField x))
          (tangentialComp (vG - vS) (nField x)) -
        (T x)⁻¹ * dotProduct (tangentialComp ((SG - SS) *ᵥ nField x) (nField x))
          (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vG + vS)) (nField x)) := by rfl

@[simp, grind =] theorem gasSolidInterfaceEntropyProductionExact_apply :
    gasSolidInterfaceEntropyProductionExact nField vs vτ Ss Jqs ps vsn vG vS SG SS T x =
      dotProduct (Jqs x)
          (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
        (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
        vsn * (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) nField x⟫_ℝ +
        (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
          (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
            TangentialCalculus.meanCurvature nField x * vsn) +
        (T x)⁻¹ * (dotProduct vG (nField x) - vsn) * dotProduct (nField x) (SG *ᵥ nField x) -
        (T x)⁻¹ * dotProduct (nField x) (SS *ᵥ nField x) * (dotProduct vS (nField x) - vsn) +
        (2 * T x)⁻¹ * dotProduct (tangentialComp ((SG + SS) *ᵥ nField x) (nField x))
          (tangentialComp (vG - vS) (nField x)) -
        (T x)⁻¹ * dotProduct (tangentialComp ((SG - SS) *ᵥ nField x) (nField x))
          (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vG + vS)) (nField x)) := by rfl

/-- Exact source text of `(2.51)` (lines 631–632). -/
def gasSolidInterfaceEntropyProductionSource : ℝ :=
  dotProduct (Jqs x) (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
    (T x)⁻¹ * ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
    (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
      (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
        TangentialCalculus.meanCurvature nField x * vsn) +
    (2 * T x)⁻¹ * dotProduct (tangentialComp ((SG + SS) *ᵥ nField x) (nField x))
      (tangentialComp (vG - vS) (nField x)) -
    (T x)⁻¹ * dotProduct (tangentialComp ((SG - SS) *ᵥ nField x) (nField x))
      (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vG + vS)) (nField x))

theorem gasSolidInterfaceEntropyProductionSource_def :
    gasSolidInterfaceEntropyProductionSource nField vs vτ Ss Jqs ps vsn vG vS SG SS T x =
      dotProduct (Jqs x)
          (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
        (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
        (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
          (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
            TangentialCalculus.meanCurvature nField x * vsn) +
        (2 * T x)⁻¹ * dotProduct (tangentialComp ((SG + SS) *ᵥ nField x) (nField x))
          (tangentialComp (vG - vS) (nField x)) -
        (T x)⁻¹ * dotProduct (tangentialComp ((SG - SS) *ᵥ nField x) (nField x))
          (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vG + vS)) (nField x)) := by rfl

@[simp, grind =] theorem gasSolidInterfaceEntropyProductionSource_apply :
    gasSolidInterfaceEntropyProductionSource nField vs vτ Ss Jqs ps vsn vG vS SG SS T x =
      dotProduct (Jqs x)
          (TangentialCalculus.scalarTangentialGrad (nField x) (fun y ↦ (T y)⁻¹) x) +
        (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) vτ x⟫_ℝ +
        (T x)⁻¹ * (ps x - surfaceMechPressure (Ss x)) *
          (TangentialCalculus.vecSurfaceDiv (nField x) vτ x +
            TangentialCalculus.meanCurvature nField x * vsn) +
        (2 * T x)⁻¹ * dotProduct (tangentialComp ((SG + SS) *ᵥ nField x) (nField x))
          (tangentialComp (vG - vS) (nField x)) -
        (T x)⁻¹ * dotProduct (tangentialComp ((SG - SS) *ᵥ nField x) (nField x))
          (tangentialComp (vs x - (2 : ℝ)⁻¹ • (vG + vS)) (nField x)) := by rfl

/-- `gasSolidInterfaceEntropyProductionExact` equals `liquidInterfaceEntropyProductionExact`
at `ρL = 0, pL = 0`. -/
theorem gasSolidInterfaceEntropyProductionExact_eq_liquid_zero (μs : (Fin 3 → ℝ) → ℝ) (μL : ℝ) :
    gasSolidInterfaceEntropyProductionExact nField vs vτ Ss Jqs ps vsn vG vS SG SS T x =
      liquidInterfaceEntropyProductionExact nField vs vτ Ss Jqs ps μs vsn 0 μL 0
        (dotProduct vG (nField x)) vG vS SG SS T x := by
  rw [gasSolidInterfaceEntropyProductionExact_def, liquidInterfaceEntropyProductionExact_def]
  simp only [zero_mul, zero_add, zero_smul, add_zero, mul_zero, sub_zero]

/-- Exact discrepancy between `liquidInterfaceEntropyProductionExact` and `(2.50)` (`Source`). -/
theorem liquidInterfaceEntropyProductionExact_sub_source (hρL : ρL ≠ 0) :
    liquidInterfaceEntropyProductionExact nField vs vτ Ss Jqs ps μs vsn ρL μL pL vLn vL vξ
        SL Sξ T x -
      liquidInterfaceEntropyProductionSource nField vs vτ Ss Jqs ps μs vsn ρL μL pL vLn vL vξ
        SL Sξ T x =
      vsn * (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) nField x⟫_ℝ -
        (2 * T x)⁻¹ * ρL * (vLn - vsn) * dotProduct (vL - vs x) (vL - vs x) -
        (T x)⁻¹ * dotProduct (nField x) (Sξ *ᵥ nField x) * (dotProduct vξ (nField x) - vsn) := by
  rw [liquidInterfaceEntropyProductionExact_def, liquidInterfaceEntropyProductionSource_def]
  have hρc : (T x)⁻¹ * (vLn - vsn) * (ρL * (μs x - μL) + dotProduct (nField x)
        ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x)) =
      (T x)⁻¹ * ρL * (vLn - vsn) * ((μs x - μL) + ρL⁻¹ * dotProduct (nField x)
        ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x)) := by
    field_simp [hρL]
  rw [hρc]; ring

/-- Exact discrepancy between `gasSolidInterfaceEntropyProductionExact` and `(2.51)` (`Source`). -/
theorem gasSolidInterfaceEntropyProductionExact_sub_source :
    gasSolidInterfaceEntropyProductionExact nField vs vτ Ss Jqs ps vsn vG vS SG SS T x -
      gasSolidInterfaceEntropyProductionSource nField vs vτ Ss Jqs ps vsn vG vS SG SS T x =
      vsn * (T x)⁻¹ *
          ⟪surfaceTracelessStress (nField x) (Ss x), surfaceSymmGrad (nField x) nField x⟫_ℝ +
        (T x)⁻¹ * (dotProduct vG (nField x) - vsn) * dotProduct (nField x) (SG *ᵥ nField x) -
        (T x)⁻¹ * dotProduct (nField x) (SS *ᵥ nField x) * (dotProduct vS (nField x) - vsn) := by
  rw [gasSolidInterfaceEntropyProductionExact_def, gasSolidInterfaceEntropyProductionSource_def]
  ring
end InterfacialEntropyProductionDefs

private lemma tangentialComp_add (u v n : Fin 3 → ℝ) :
    tangentialComp (u + v) n = tangentialComp u n + tangentialComp v n := by
  rw [tangentialComp_def, tangentialComp_def, tangentialComp_def, mulVec_add]

private lemma tangentialComp_sub (u v n : Fin 3 → ℝ) :
    tangentialComp (u - v) n = tangentialComp u n - tangentialComp v n := by
  rw [tangentialComp_def, tangentialComp_def, tangentialComp_def, mulVec_sub]

private lemma tangentialComp_smul (c : ℝ) (u n : Fin 3 → ℝ) :
    tangentialComp (c • u) n = c • tangentialComp u n := by
  rw [tangentialComp_def, tangentialComp_def, mulVec_smul]

private lemma symm_traction_decomp {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = M) (w : Fin 3 → ℝ) :
    dotProduct n (M *ᵥ w) =
      dotProduct (tangentialComp (M *ᵥ n) n) (tangentialComp w n) +
        dotProduct n (M *ᵥ n) * dotProduct w n := by
  have h1 : dotProduct n (M *ᵥ w) = dotProduct (M *ᵥ n) w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  rw [h1]
  conv_lhs => rw [eq_tangentialComp_add_normalComp (M *ᵥ n) n, eq_tangentialComp_add_normalComp w n]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
    dotProduct_tangentialComp_normal hn, smul_zero, add_zero, smul_dotProduct,
    dotProduct_comm n (tangentialComp w n), dotProduct_tangentialComp_normal hn, smul_zero,
    zero_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hn.dotProduct_self,
    normalComp_apply, normalComp_apply, dotProduct_comm (M *ᵥ n) n]
  ring

/-- Exact pointwise interfacial identity on `Σ₁, Σ₂`: subtracting
`(T x)⁻¹ * liquidInterfaceInternalEnergyResidual` and adding `(μs x / T x) * surfaceMassResidual`
to `liquidInterfaceEntropyResidual` using Gibbs potential `(2.43)`–`(2.46)` and
`J_s = T⁻¹ J_q` yields `liquidInterfaceEntropyProductionExact`. -/
theorem liquidInterfaceEntropyResidual_sub_internalEnergy_add_mass {σ : ℝ → (Fin 3 → ℝ)}
    {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs us ss : (Fin 3 → ℝ) → ℝ → ℝ}
    {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {vτ Jqs Jss : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {ps μs : (Fin 3 → ℝ) → ℝ}
    {hs : ℝ × ℝ → ℝ} {T : (Fin 3 → ℝ) → ℝ} {ρL sL uL μL pL vLn : ℝ}
    {vL vξ JqL Jqξ JsL Jsξ x : Fin 3 → ℝ} {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (hx : σ t₀ = x) (hn_unit : IsUnitNormal (nField x))
    (hρs_t : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hus_t : DifferentiableAt ℝ (fun t ↦ us (σ t) t) t₀)
    (hρs_x : DifferentiableAt ℝ (fun y ↦ ρs y t₀) x)
    (hus_x : DifferentiableAt ℝ (fun y ↦ us y t₀) x)
    (hss_x : DifferentiableAt ℝ (fun y ↦ ss y t₀) x)
    (hn_x : DifferentiableAt ℝ nField x) (hvs_x : DifferentiableAt ℝ (fun y ↦ vs y t₀) x)
    (hJqs_x : DifferentiableAt ℝ Jqs x) (hT_x : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0)
    (hhs : DifferentiableAt ℝ hs (ρs x t₀ * us x t₀, ρs x t₀))
    (hdu : fderiv ℝ hs (ρs x t₀ * us x t₀, ρs x t₀) (1, 0) = (T x)⁻¹)
    (hdρ : fderiv ℝ hs (ρs x t₀ * us x t₀, ρs x t₀) (0, 1) = -(μs x / T x))
    (hpot_t : ∀ᶠ t in 𝓝 t₀,
      ρs (σ t) t * ss (σ t) t = hs (ρs (σ t) t * us (σ t) t, ρs (σ t) t))
    (hpot_x : ∀ᶠ y in 𝓝 x, ρs y t₀ * ss y t₀ = hs (ρs y t₀ * us y t₀, ρs y t₀))
    (hvτ : ∀ᶠ y in 𝓝 x, vτ y = tangentialComp (vs y t₀) (nField y))
    (hJss : ∀ᶠ y in 𝓝 x, Jss y = surfaceEntropyFlux (Jqs y) (T y))
    (hJsL : JsL = bulkEntropyFlux JqL (T x)) (hJsξ : Jsξ = bulkEntropyFlux Jqξ (T x))
    (heuler_s :
      ρs x t₀ * ss x t₀ = gibbsEulerEntropyDensity (us x t₀) (ρs x t₀) (μs x) (ps x) (T x))
    (heuler_L : ρL * sL = gibbsEulerEntropyDensity uL ρL μL pL (T x))
    (hSs_symm : (Ss x)ᵀ = Ss x) (hSs_in : IsInPlaneTensor (nField x) (Ss x))
    (hSL_symm : SLᵀ = SL) (hSξ_symm : Sξᵀ = Sξ) (hvLn : vLn = dotProduct vL (nField x)) :
    let vsn := dotProduct (vs x t₀) (nField x)
    liquidInterfaceEntropyResidual nField (deriv (fun t ↦ ρs (σ t) t * ss (σ t) t) t₀)
        (fun y ↦ ρs y t₀) (fun y ↦ ss y t₀) vτ Jss vsn ρL sL vLn JsL Jsξ x -
      (T x)⁻¹ * liquidInterfaceInternalEnergyResidual nField
        (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀) (fun y ↦ ρs y t₀) (fun y ↦ us y t₀)
        (fun y ↦ vs y t₀) vτ Ss Jqs vsn ρL uL vLn vL vξ SL Sξ JqL Jqξ x +
      (μs x / T x) * surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀)
        (fun y ↦ ρs y t₀) vτ vsn ρL vLn x =
    liquidInterfaceEntropyProductionExact nField (fun y ↦ vs y t₀) vτ Ss Jqs ps μs vsn
      ρL μL pL vLn vL vξ SL Sξ T x := by
  intro vsn
  subst hx
  set x₀ := σ t₀
  have hTinv : DifferentiableAt ℝ (fun y ↦ (T y)⁻¹) x₀ := hT_x.inv hT0
  have hvτ_d : DifferentiableAt ℝ vτ x₀ :=
    (differentiableAt_tangentialComp_ep hvs_x hn_x).congr_of_eventuallyEq hvτ
  have hJss_eq : Jss =ᶠ[𝓝 x₀] fun y ↦ (T y)⁻¹ • Jqs y :=
    hJss.mono fun y hy ↦ by rw [hy, surfaceEntropyFlux_def]
  have hJss_d : DifferentiableAt ℝ Jss x₀ := (hTinv.fun_smul hJqs_x).congr_of_eventuallyEq hJss_eq
  have hρs_s_d : DifferentiableAt ℝ (fun y ↦ ρs y t₀ * ss y t₀) x₀ := hρs_x.fun_mul hss_x
  have hρs_u_d : DifferentiableAt ℝ (fun y ↦ ρs y t₀ * us y t₀) x₀ := hρs_x.fun_mul hus_x
  have hdt := surface_gibbs_normalTimeDeriv hρs_t hus_t hhs hdu hdρ hpot_t
  have hgrad := surface_gibbs_scalarTangentialGrad (nField x₀) hρs_x hus_x hhs hdu hdρ hpot_x
  have hJss_div : TangentialCalculus.vecSurfaceDiv (nField x₀) Jss x₀ =
      (T x₀)⁻¹ * TangentialCalculus.vecSurfaceDiv (nField x₀) Jqs x₀ +
        dotProduct (Jqs x₀)
          (TangentialCalculus.scalarTangentialGrad (nField x₀) (fun y ↦ (T y)⁻¹) x₀) := by
    rw [vecSurfaceDiv_eq_of_eventuallyEq (nField x₀) hJss_eq,
      TangentialCalculus.vecSurfaceDiv_scalar_mul (nField x₀) hTinv hJqs_x,
      dotProduct_comm, add_comm]
  have hdiv_s := TangentialCalculus.vecSurfaceDiv_add (nField x₀) (hρs_s_d.fun_smul hvτ_d) hJss_d
  have hdiv_u := TangentialCalculus.vecSurfaceDiv_add (nField x₀) (hρs_u_d.fun_smul hvτ_d) hJqs_x
  have hdiv_s1 := TangentialCalculus.vecSurfaceDiv_scalar_mul (nField x₀) hρs_s_d hvτ_d
  have hdiv_u1 := TangentialCalculus.vecSurfaceDiv_scalar_mul (nField x₀) hρs_u_d hvτ_d
  have hdiv_m1 := TangentialCalculus.vecSurfaceDiv_scalar_mul (nField x₀) hρs_x hvτ_d
  have hpow := frobenius_inner_dirVecSurfaceGrad_eq_traceless hn_unit hSs_symm hSs_in
    (fun y ↦ vs y t₀) x₀
  have hsymm_sp := surfaceSymmGrad_eq_tangential_add_normal_weingarten hn_unit hn_x hvs_x hvτ
  have hdiv_sp : TangentialCalculus.vecSurfaceDiv (nField x₀) (fun y ↦ vs y t₀) x₀ =
      TangentialCalculus.vecSurfaceDiv (nField x₀) vτ x₀ +
        vsn * TangentialCalculus.meanCurvature nField x₀ :=
    vecSurfaceDiv_eq_tangential_add_normal_curvature hn_unit hn_x hvs_x hvτ
  have hSs_traceless_ip : ⟪surfaceTracelessStress (nField x₀) (Ss x₀),
      surfaceSymmGrad (nField x₀) (fun y ↦ vs y t₀) x₀⟫_ℝ =
      ⟪surfaceTracelessStress (nField x₀) (Ss x₀), surfaceSymmGrad (nField x₀) vτ x₀⟫_ℝ +
        vsn * ⟪surfaceTracelessStress (nField x₀) (Ss x₀),
          surfaceSymmGrad (nField x₀) nField x₀⟫_ℝ := by
    rw [hsymm_sp, inner_add_right, frobenius_smul_right_ep]
  have hSL_tr := symm_traction_decomp hn_unit hSL_symm (vL - vs x₀ t₀)
  have hSξ_tr := symm_traction_decomp hn_unit hSξ_symm (vξ - vs x₀ t₀)
  have ht_id :
      dotProduct (tangentialComp (SL *ᵥ nField x₀) (nField x₀))
          (tangentialComp (vL - vs x₀ t₀) (nField x₀)) -
        dotProduct (tangentialComp (Sξ *ᵥ nField x₀) (nField x₀))
          (tangentialComp (vξ - vs x₀ t₀) (nField x₀)) =
      (2 : ℝ)⁻¹ * dotProduct (tangentialComp ((SL + Sξ) *ᵥ nField x₀) (nField x₀))
          (tangentialComp (vL - vξ) (nField x₀)) -
        dotProduct (tangentialComp ((SL - Sξ) *ᵥ nField x₀) (nField x₀))
          (tangentialComp (vs x₀ t₀ - (2 : ℝ)⁻¹ • (vL + vξ)) (nField x₀)) := by
    rw [add_mulVec, sub_mulVec, tangentialComp_add, tangentialComp_sub, tangentialComp_sub,
      tangentialComp_sub, tangentialComp_sub, tangentialComp_sub, tangentialComp_smul,
      tangentialComp_add]
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    ring
  have hSL_pL : dotProduct (nField x₀)
      ((SL + pL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nField x₀) =
      dotProduct (nField x₀) (SL *ᵥ nField x₀) + pL := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hn_unit.dotProduct_self, mul_one]
  have hJq_diff : dotProduct (JsL - Jsξ) (nField x₀) =
      (T x₀)⁻¹ * dotProduct (JqL - Jqξ) (nField x₀) := by
    rw [hJsL, hJsξ, bulkEntropyFlux_def, bulkEntropyFlux_def, ← smul_sub, smul_dotProduct,
      smul_eq_mul]
  have hsub_L : dotProduct (vL - vs x₀ t₀) (nField x₀) = vLn - vsn := by
    rw [sub_dotProduct, hvLn]
  have hsub_ξ : dotProduct (vξ - vs x₀ t₀) (nField x₀) = dotProduct vξ (nField x₀) - vsn := by
    rw [sub_dotProduct]
  have hinv2 : (T x₀)⁻¹ * (2 : ℝ)⁻¹ = (2 * T x₀)⁻¹ := by
    rw [_root_.mul_inv_rev, mul_comm (T x₀)⁻¹ (2 : ℝ)⁻¹]
  have hcurv_s : TangentialCalculus.meanCurvature nField x₀ * ρs x₀ t₀ * ss x₀ t₀ * vsn =
      TangentialCalculus.meanCurvature nField x₀ * (ρs x₀ t₀ * ss x₀ t₀) * vsn := by ring
  have ht_sub :
      dotProduct (tangentialComp (SL *ᵥ nField x₀) (nField x₀))
          (tangentialComp (vL - vs x₀ t₀) (nField x₀)) =
        (2 : ℝ)⁻¹ * dotProduct (tangentialComp ((SL + Sξ) *ᵥ nField x₀) (nField x₀))
            (tangentialComp (vL - vξ) (nField x₀)) -
          dotProduct (tangentialComp ((SL - Sξ) *ᵥ nField x₀) (nField x₀))
            (tangentialComp (vs x₀ t₀ - (2 : ℝ)⁻¹ • (vL + vξ)) (nField x₀)) +
          dotProduct (tangentialComp (Sξ *ᵥ nField x₀) (nField x₀))
            (tangentialComp (vξ - vs x₀ t₀) (nField x₀)) := by
    linarith [ht_id]
  rw [liquidInterfaceEntropyResidual_def, liquidInterfaceInternalEnergyResidual_def,
    surfaceMassResidual_def, liquidInterfaceEntropyProductionExact_def, hdiv_s, hdiv_u,
    hdiv_s1, hdiv_u1, hdiv_m1, hcurv_s, heuler_s, heuler_L, gibbsEulerEntropyDensity_def,
    gibbsEulerEntropyDensity_def, hJss_div, hdt, hgrad, sub_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, hpow, hSs_traceless_ip, hdiv_sp, hSL_tr, hSξ_tr,
    hsub_L, hsub_ξ, hJq_diff, hSL_pL, ht_sub, ← hinv2, div_eq_mul_inv]
  ring

/-- **Exact Liquid-Adjacent Interfacial Entropy Production**: when
`liquidInterfaceInternalEnergyResidual = 0` and `surfaceMassResidual = 0`,
`liquidInterfaceEntropyResidual = liquidInterfaceEntropyProductionExact`. -/
theorem liquidInterfaceEntropyProduction_exact {σ : ℝ → (Fin 3 → ℝ)}
    {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs us ss : (Fin 3 → ℝ) → ℝ → ℝ}
    {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {vτ Jqs Jss : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {ps μs : (Fin 3 → ℝ) → ℝ}
    {hs : ℝ × ℝ → ℝ} {T : (Fin 3 → ℝ) → ℝ} {ρL sL uL μL pL vLn : ℝ}
    {vL vξ JqL Jqξ JsL Jsξ x : Fin 3 → ℝ} {SL Sξ : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (hx : σ t₀ = x) (hn_unit : IsUnitNormal (nField x))
    (hρs_t : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hus_t : DifferentiableAt ℝ (fun t ↦ us (σ t) t) t₀)
    (hρs_x : DifferentiableAt ℝ (fun y ↦ ρs y t₀) x)
    (hus_x : DifferentiableAt ℝ (fun y ↦ us y t₀) x)
    (hss_x : DifferentiableAt ℝ (fun y ↦ ss y t₀) x)
    (hn_x : DifferentiableAt ℝ nField x) (hvs_x : DifferentiableAt ℝ (fun y ↦ vs y t₀) x)
    (hJqs_x : DifferentiableAt ℝ Jqs x) (hT_x : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0)
    (hhs : DifferentiableAt ℝ hs (ρs x t₀ * us x t₀, ρs x t₀))
    (hdu : fderiv ℝ hs (ρs x t₀ * us x t₀, ρs x t₀) (1, 0) = (T x)⁻¹)
    (hdρ : fderiv ℝ hs (ρs x t₀ * us x t₀, ρs x t₀) (0, 1) = -(μs x / T x))
    (hpot_t : ∀ᶠ t in 𝓝 t₀,
      ρs (σ t) t * ss (σ t) t = hs (ρs (σ t) t * us (σ t) t, ρs (σ t) t))
    (hpot_x : ∀ᶠ y in 𝓝 x, ρs y t₀ * ss y t₀ = hs (ρs y t₀ * us y t₀, ρs y t₀))
    (hvτ : ∀ᶠ y in 𝓝 x, vτ y = tangentialComp (vs y t₀) (nField y))
    (hJss : ∀ᶠ y in 𝓝 x, Jss y = surfaceEntropyFlux (Jqs y) (T y))
    (hJsL : JsL = bulkEntropyFlux JqL (T x)) (hJsξ : Jsξ = bulkEntropyFlux Jqξ (T x))
    (heuler_s :
      ρs x t₀ * ss x t₀ = gibbsEulerEntropyDensity (us x t₀) (ρs x t₀) (μs x) (ps x) (T x))
    (heuler_L : ρL * sL = gibbsEulerEntropyDensity uL ρL μL pL (T x))
    (hSs_symm : (Ss x)ᵀ = Ss x) (hSs_in : IsInPlaneTensor (nField x) (Ss x))
    (hSL_symm : SLᵀ = SL) (hSξ_symm : Sξᵀ = Sξ) (hvLn : vLn = dotProduct vL (nField x))
    (hmass : surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀)
      (fun y ↦ ρs y t₀) vτ (dotProduct (vs x t₀) (nField x)) ρL vLn x = 0)
    (hen : liquidInterfaceInternalEnergyResidual nField
      (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀) (fun y ↦ ρs y t₀) (fun y ↦ us y t₀)
      (fun y ↦ vs y t₀) vτ Ss Jqs (dotProduct (vs x t₀) (nField x)) ρL uL vLn vL vξ
      SL Sξ JqL Jqξ x = 0) :
    liquidInterfaceEntropyResidual nField (deriv (fun t ↦ ρs (σ t) t * ss (σ t) t) t₀)
        (fun y ↦ ρs y t₀) (fun y ↦ ss y t₀) vτ Jss (dotProduct (vs x t₀) (nField x))
        ρL sL vLn JsL Jsξ x =
      liquidInterfaceEntropyProductionExact nField (fun y ↦ vs y t₀) vτ Ss Jqs ps μs
        (dotProduct (vs x t₀) (nField x)) ρL μL pL vLn vL vξ SL Sξ T x := by
  have h := liquidInterfaceEntropyResidual_sub_internalEnergy_add_mass
    (vξ := vξ) (JqL := JqL) (Jqξ := Jqξ) hx hn_unit hρs_t hus_t
    hρs_x hus_x hss_x hn_x hvs_x hJqs_x hT_x hT0 hhs hdu hdρ hpot_t hpot_x hvτ hJss hJsL hJsξ
    heuler_s heuler_L hSs_symm hSs_in hSL_symm hSξ_symm hvLn
  dsimp only at h
  rw [hen, hmass, mul_zero, mul_zero, sub_zero, add_zero] at h
  exact h

/-- **Exact Gas–Solid Interfacial Entropy Production**: specialization of
`liquidInterfaceEntropyProduction_exact` to `Σ₃` (`ρ^G = 0`, `p^G = 0`). -/
theorem gasSolidInterfaceEntropyProduction_exact {σ : ℝ → (Fin 3 → ℝ)}
    {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ρs us ss : (Fin 3 → ℝ) → ℝ → ℝ}
    {vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} {vτ Jqs Jss : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {ps μs : (Fin 3 → ℝ) → ℝ}
    {hs : ℝ × ℝ → ℝ} {T : (Fin 3 → ℝ) → ℝ}
    {vG vS JqG JqS JsG JsS x : Fin 3 → ℝ} {SG SS : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (hx : σ t₀ = x) (hn_unit : IsUnitNormal (nField x))
    (hρs_t : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) t₀)
    (hus_t : DifferentiableAt ℝ (fun t ↦ us (σ t) t) t₀)
    (hρs_x : DifferentiableAt ℝ (fun y ↦ ρs y t₀) x)
    (hus_x : DifferentiableAt ℝ (fun y ↦ us y t₀) x)
    (hss_x : DifferentiableAt ℝ (fun y ↦ ss y t₀) x)
    (hn_x : DifferentiableAt ℝ nField x) (hvs_x : DifferentiableAt ℝ (fun y ↦ vs y t₀) x)
    (hJqs_x : DifferentiableAt ℝ Jqs x) (hT_x : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0)
    (hhs : DifferentiableAt ℝ hs (ρs x t₀ * us x t₀, ρs x t₀))
    (hdu : fderiv ℝ hs (ρs x t₀ * us x t₀, ρs x t₀) (1, 0) = (T x)⁻¹)
    (hdρ : fderiv ℝ hs (ρs x t₀ * us x t₀, ρs x t₀) (0, 1) = -(μs x / T x))
    (hpot_t : ∀ᶠ t in 𝓝 t₀,
      ρs (σ t) t * ss (σ t) t = hs (ρs (σ t) t * us (σ t) t, ρs (σ t) t))
    (hpot_x : ∀ᶠ y in 𝓝 x, ρs y t₀ * ss y t₀ = hs (ρs y t₀ * us y t₀, ρs y t₀))
    (hvτ : ∀ᶠ y in 𝓝 x, vτ y = tangentialComp (vs y t₀) (nField y))
    (hJss : ∀ᶠ y in 𝓝 x, Jss y = surfaceEntropyFlux (Jqs y) (T y))
    (hJsG : JsG = bulkEntropyFlux JqG (T x)) (hJsS : JsS = bulkEntropyFlux JqS (T x))
    (heuler_s :
      ρs x t₀ * ss x t₀ = gibbsEulerEntropyDensity (us x t₀) (ρs x t₀) (μs x) (ps x) (T x))
    (hSs_symm : (Ss x)ᵀ = Ss x) (hSs_in : IsInPlaneTensor (nField x) (Ss x))
    (hSG_symm : SGᵀ = SG) (hSS_symm : SSᵀ = SS)
    (hmass : surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀)
      (fun y ↦ ρs y t₀) vτ (dotProduct (vs x t₀) (nField x)) 0 0 x = 0)
    (hen : gasSolidInterfaceInternalEnergyResidual nField
      (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀) (fun y ↦ ρs y t₀) (fun y ↦ us y t₀)
      (fun y ↦ vs y t₀) vτ Ss Jqs (dotProduct (vs x t₀) (nField x)) vG vS SG SS JqG JqS x = 0) :
    gasSolidInterfaceEntropyResidual nField (deriv (fun t ↦ ρs (σ t) t * ss (σ t) t) t₀)
        (fun y ↦ ρs y t₀) (fun y ↦ ss y t₀) vτ Jss (dotProduct (vs x t₀) (nField x))
        JsG JsS x =
      gasSolidInterfaceEntropyProductionExact nField (fun y ↦ vs y t₀) vτ Ss Jqs ps
        (dotProduct (vs x t₀) (nField x)) vG vS SG SS T x := by
  have heuler_zero : (0 : ℝ) * 0 = gibbsEulerEntropyDensity 0 0 0 0 (T x) := by simp
  have hmass_G : surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀)
      (fun y ↦ ρs y t₀) vτ (dotProduct (vs x t₀) (nField x)) 0
      (dotProduct vG (nField x)) x = 0 := by
    simpa [surfaceMassResidual_def] using hmass
  have hen_G : liquidInterfaceInternalEnergyResidual nField
      (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀) (fun y ↦ ρs y t₀) (fun y ↦ us y t₀)
      (fun y ↦ vs y t₀) vτ Ss Jqs (dotProduct (vs x t₀) (nField x)) 0 0
      (dotProduct vG (nField x)) vG vS SG SS JqG JqS x = 0 := by
    rwa [← gasSolidInterfaceInternalEnergyResidual_eq_liquidInterfaceInternalEnergyResidual_zero]
  rw [gasSolidInterfaceEntropyResidual_eq_liquidInterfaceEntropyResidual_zero
      (sL := 0) (vLn := dotProduct vG (nField x)),
    gasSolidInterfaceEntropyProductionExact_eq_liquid_zero (μs := μs) (μL := 0)]
  exact liquidInterfaceEntropyProduction_exact hx hn_unit hρs_t hus_t hρs_x hus_x hss_x hn_x
    hvs_x hJqs_x hT_x hT0 hhs hdu hdρ hpot_t hpot_x hvτ hJss hJsG hJsS heuler_s heuler_zero
    hSs_symm hSs_in hSG_symm hSS_symm rfl hmass_G hen_G

end InterfacialEntropyProduction

/-! ### 2. Curved Circular-Cylinder Non-Vacuity and Source-Errata Counterexamples -/

section CurvedCylinderCounterexamples
private lemma isUnitNormal_cylUnitX : IsUnitNormal (![1, 0, 0] : Fin 3 → ℝ) := by
  rw [isUnitNormal_def]; simp [dotProduct, Fin.sum_univ_three]

private lemma circularCylinderNormalField_unitX :
    circularCylinderNormalField ![1, 0, 0] = ![1, 0, 0] := by
  rw [circularCylinderNormalField_def, implicitUnitNormal_def]
  have hdot : dotProduct ![((![1, 0, 0] : Fin 3 → ℝ) 0), ((![1, 0, 0] : Fin 3 → ℝ) 1), 0]
      ![((![1, 0, 0] : Fin 3 → ℝ) 0), ((![1, 0, 0] : Fin 3 → ℝ) 1), 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hdot, Real.sqrt_one, inv_one, one_smul]; ext i; fin_cases i <;> simp

private lemma hasFDerivAt_circularCylinderNormalField_unitX :
    HasFDerivAt circularCylinderNormalField ((proj_ep 1).smulRight ![0, 1, 0]) ![1, 0, 0] := by
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ ![y 0, y 1, 0]
  let Lg : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (proj_ep 0).smulRight ![1, 0, 0] + (proj_ep 1).smulRight ![0, 1, 0]
  have hLg_eq : ∀ y, Lg y = g y := fun y ↦ by
    ext i; fin_cases i <;> simp [Lg, g, proj_ep]
  have hg_d : HasFDerivAt g Lg x₀ := Lg.hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (hLg_eq y).symm)
  have hsq : HasFDerivAt (fun y : Fin 3 → ℝ ↦ dotProduct (g y) (g y))
      ((2 : ℝ) • proj_ep 0) x₀ := by
    have h0 := (proj_ep 0).hasFDerivAt (x := x₀) |>.pow 2
    have h1 := (proj_ep 1).hasFDerivAt (x := x₀) |>.pow 2
    have hsum : (fun y : Fin 3 → ℝ ↦ dotProduct (g y) (g y)) =
        fun y ↦ (proj_ep 0 y) ^ 2 + (proj_ep 1 y) ^ 2 := by
      funext y; simp [g, dotProduct, Fin.sum_univ_three, proj_ep, sq]
    rw [hsum]
    refine (h0.add h1).congr_fderiv ?_
    ext v; simp [x₀, proj_ep]
  have hsqrt : HasFDerivAt (fun y ↦ Real.sqrt (dotProduct (g y) (g y))) (proj_ep 0) x₀ := by
    have h1 : dotProduct (g x₀) (g x₀) = 1 := by simp [g, x₀, dotProduct, Fin.sum_univ_three]
    refine ((Real.hasDerivAt_sqrt (by rw [h1]; exact one_ne_zero)).comp_hasFDerivAt x₀ hsq)
      |>.congr_fderiv ?_
    rw [h1, Real.sqrt_one]; ext v; simp [proj_ep]
  have hinv : HasFDerivAt (fun y ↦ (Real.sqrt (dotProduct (g y) (g y)))⁻¹)
      (-(proj_ep 0)) x₀ := by
    have h1 : Real.sqrt (dotProduct (g x₀) (g x₀)) = 1 := by
      simp [g, x₀, dotProduct, Fin.sum_univ_three]
    refine ((hasDerivAt_inv (by rw [h1]; exact one_ne_zero)).comp_hasFDerivAt x₀ hsqrt)
      |>.congr_fderiv ?_
    rw [h1]; ext v; simp [proj_ep]
  have hprod : HasFDerivAt circularCylinderNormalField _ x₀ :=
    (hinv.fun_smul hg_d).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [circularCylinderNormalField_def, implicitUnitNormal_def, g])
  refine hprod.congr_fderiv ?_
  have hgx : g x₀ = ![1, 0, 0] := by ext i; fin_cases i <;> simp [g, x₀]
  have hrx : (Real.sqrt (dotProduct (g x₀) (g x₀)))⁻¹ = 1 := by
    simp [g, x₀, dotProduct, Fin.sum_univ_three]
  rw [hrx, hgx, one_smul]
  ext v i; fin_cases i <;> simp [Lg, proj_ep]

/-- On the unit circular cylinder at `x₀ = ![1, 0, 0]`, the Weingarten map is `diag(0, 1, 0)`. -/
theorem weingartenMap_circularCylinderNormalField_unitX :
    TangentialCalculus.weingartenMap circularCylinderNormalField ![1, 0, 0] =
      Matrix.diagonal ![0, 1, 0] := by
  have hJ : ambientJacobian circularCylinderNormalField ![1, 0, 0] =
      Matrix.diagonal ![0, 1, 0] := by
    ext i j
    have hi : HasFDerivAt (fun y ↦ circularCylinderNormalField y i)
        ((proj_ep i).comp ((proj_ep 1).smulRight ![0, 1, 0])) ![1, 0, 0] :=
      (proj_ep i).hasFDerivAt.comp ![1, 0, 0] hasFDerivAt_circularCylinderNormalField_unitX
    rw [ambientJacobian_apply, hi.fderiv]
    fin_cases i <;> fin_cases j <;> simp [proj_ep, Matrix.diagonal]
  have hP : tangentProj ![1, 0, 0] = Matrix.diagonal ![0, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tangentProj_apply, Matrix.diagonal]
  rw [TangentialCalculus.weingartenMap_def, TangentialCalculus.dirVecSurfaceGrad_def,
    circularCylinderNormalField_unitX, hJ, hP]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- On the unit circular cylinder at `x₀ = ![1, 0, 0]`, the mean curvature is `1`. -/
theorem meanCurvature_circularCylinderNormalField_unitX :
    TangentialCalculus.meanCurvature circularCylinderNormalField ![1, 0, 0] = 1 := by
  rw [TangentialCalculus.meanCurvature_def, weingartenMap_circularCylinderNormalField_unitX]
  simp [Matrix.trace, Fin.sum_univ_three]

/-- On the unit circular cylinder at `x₀ = ![1, 0, 0]`,
`surfaceSymmGrad n n x₀ = diag(0, 1, 0)`. -/
theorem surfaceSymmGrad_circularCylinderNormalField_unitX :
    surfaceSymmGrad (circularCylinderNormalField ![1, 0, 0]) circularCylinderNormalField
        ![1, 0, 0] =
      Matrix.diagonal ![0, 1, 0] := by
  have hW : IsWeingartenMatrix (circularCylinderNormalField ![1, 0, 0])
      (TangentialCalculus.weingartenMap circularCylinderNormalField ![1, 0, 0]) := by
    rw [circularCylinderNormalField_unitX, weingartenMap_circularCylinderNormalField_unitX,
      TangentialCalculus.isWeingartenMatrix_iff]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]⟩
  rw [surfaceSymmGrad_normal_eq_weingartenMap
      (circularCylinderNormalField_unitX.symm ▸ isUnitNormal_cylUnitX) hW,
    weingartenMap_circularCylinderNormalField_unitX]

private lemma tangentialComp_cyl_eventuallyZero :
    (fun y ↦ tangentialComp (circularCylinderNormalField y) (circularCylinderNormalField y))
      =ᶠ[𝓝 ![1, 0, 0]] fun _ ↦ 0 := by
  have hopen : IsOpen {y : Fin 3 → ℝ | (0 : ℝ) < y 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < (![1, 0, 0] : Fin 3 → ℝ) 0)] with y hy
  have hne : (![y 0, y 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0; linarith
  have hu : IsUnitNormal (circularCylinderNormalField y) :=
    isUnitNormal_implicitUnitNormal hne
  rw [tangentialComp_def, tangentProj_mulVec_self hu]

private def unitCylSurface : Set (Fin 3 → ℝ) :=
  WithLp.ofLp '' (circularCylinderChart 1 '' closedParamBox ![0, -1] ![2 * Real.pi, 1])

private def unitCylBdry : Set (Fin 3 → ℝ) :=
  WithLp.ofLp '' (circularCylinderChart 1 '' periodic0ParamBoxBdry ![0, -1] ![2 * Real.pi, 1])

private lemma isCompactOrientedC2Surface_unitCyl :
    IsCompactOrientedC2Surface unitCylSurface unitCylBdry circularCylinderNormalField
      (circularCylinderBdryConormal 1) :=
  isCompactOrientedC2Surface_circularCylinder (R := 1) (z₁ := -1) (z₂ := 1) one_pos (by norm_num)

private lemma mem_unitCylinder_unitX : (![1, 0, 0] : Fin 3 → ℝ) ∈ unitCylSurface := by
  refine ⟨circularCylinderChart 1 (WithLp.toLp 2 ![0, 0]),
    ⟨WithLp.toLp 2 ![0, 0], ?_, rfl⟩, ?_⟩
  · exact (TangentialCalculus.mem_closedParamBox_iff _ _ _).mpr
      ⟨⟨by simp, by dsimp; positivity⟩, ⟨by simp, by simp⟩⟩
  · ext i; fin_cases i <;> simp [circularCylinderChart_def]

private def cylShearTensor : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, -1]

private lemma isUnitNormal_cylNormal_unitX :
    IsUnitNormal (circularCylinderNormalField ![1, 0, 0]) :=
  circularCylinderNormalField_unitX.symm ▸ isUnitNormal_cylUnitX

private lemma cylShearTensor_symm : cylShearTensorᵀ = cylShearTensor := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cylShearTensor]

private lemma cylShearTensor_inPlane :
    IsInPlaneTensor (circularCylinderNormalField ![1, 0, 0]) cylShearTensor := by
  rw [TangentialCalculus.isInPlaneTensor_iff, cylShearTensor_symm,
    circularCylinderNormalField_unitX]
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [cylShearTensor, mulVec, dotProduct, Fin.sum_univ_three]

private lemma surfaceTracelessStress_cylShearTensor :
    surfaceTracelessStress (circularCylinderNormalField ![1, 0, 0]) cylShearTensor =
      cylShearTensor := by
  have htr : Matrix.trace cylShearTensor = 0 := by
    simp [cylShearTensor, Matrix.trace, Fin.sum_univ_three]
  rw [surfaceTracelessStress_def, surfaceMechPressure_def, htr, mul_zero, zero_smul, add_zero]

private lemma inner_cylShearTensor_weingarten :
    ⟪surfaceTracelessStress (circularCylinderNormalField ![1, 0, 0]) cylShearTensor,
      surfaceSymmGrad (circularCylinderNormalField ![1, 0, 0]) circularCylinderNormalField
        ![1, 0, 0]⟫_ℝ = 1 := by
  rw [surfaceTracelessStress_cylShearTensor, surfaceSymmGrad_circularCylinderNormalField_unitX,
    Matrix.frobenius_real_inner_eq_sum_mul]
  simp [cylShearTensor, Fin.sum_univ_three]

private lemma inner_cylShearTensor_dirVecSurfaceGrad :
    ⟪cylShearTensor, TangentialCalculus.dirVecSurfaceGrad
      (circularCylinderNormalField ![1, 0, 0]) circularCylinderNormalField ![1, 0, 0]⟫_ℝ = 1 := by
  have htr : Matrix.trace cylShearTensor = 0 := by
    simp [cylShearTensor, Matrix.trace, Fin.sum_univ_three]
  rw [frobenius_inner_dirVecSurfaceGrad_eq_traceless isUnitNormal_cylNormal_unitX
      cylShearTensor_symm cylShearTensor_inPlane,
    surfaceMechPressure_def, htr, mul_zero, zero_mul, sub_zero]
  exact inner_cylShearTensor_weingarten

/-- Curved circular-cylinder witness proving `surfaceSymmGrad n vs x ≠ surfaceSymmGrad n vτ x`,
`vecSurfaceDiv n vs x ≠ vecSurfaceDiv n vτ x`, and `⟪S̃^s, D_Γ vs⟫ ≠ ⟪S̃^s, D_Γ vτ⟫` when
`v^s_n ≠ 0` (`vs = circularCylinderNormalField`, `vτ = 0`, `Ss = diag(0, 1, -1)`). -/
theorem exists_curved_surfaceSymmGrad_ne_tangential :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
      (vs vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Ss : Matrix (Fin 3) (Fin 3) ℝ),
      IsCompactOrientedC2Surface Γ dΓ nField nBdry ∧ x ∈ Γ ∧
        dotProduct (vs x) (nField x) ≠ 0 ∧ Ssᵀ = Ss ∧ IsInPlaneTensor (nField x) Ss ∧
        surfaceTracelessStress (nField x) Ss ≠ 0 ∧
        (∀ᶠ y in 𝓝 x, vτ y = tangentialComp (vs y) (nField y)) ∧
        surfaceSymmGrad (nField x) vs x ≠ surfaceSymmGrad (nField x) vτ x ∧
        TangentialCalculus.vecSurfaceDiv (nField x) vs x ≠
          TangentialCalculus.vecSurfaceDiv (nField x) vτ x ∧
        ⟪surfaceTracelessStress (nField x) Ss, surfaceSymmGrad (nField x) vs x⟫_ℝ ≠
          ⟪surfaceTracelessStress (nField x) Ss, surfaceSymmGrad (nField x) vτ x⟫_ℝ := by
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]
  let vs := circularCylinderNormalField
  let vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun y ↦ tangentialComp (vs y) (circularCylinderNormalField y)
  have hvsn : dotProduct (vs x₀) (circularCylinderNormalField x₀) ≠ 0 := by
    rw [isUnitNormal_cylNormal_unitX.dotProduct_self]; exact one_ne_zero
  have hSs_ne : surfaceTracelessStress (circularCylinderNormalField x₀) cylShearTensor ≠ 0 := by
    rw [surfaceTracelessStress_cylShearTensor]; intro h0
    have h11 := congrFun (congrFun h0 1) 1
    simp [cylShearTensor] at h11
  have hvτ_0 : surfaceSymmGrad (circularCylinderNormalField x₀) vτ x₀ = 0 := by
    rw [surfaceSymmGrad_eq_of_eventuallyEq _ tangentialComp_cyl_eventuallyZero,
      surfaceSymmGrad_def, TangentialCalculus.dirVecSurfaceGrad_const]
    simp
  have hdiv_τ0 : TangentialCalculus.vecSurfaceDiv (circularCylinderNormalField x₀) vτ x₀ = 0 := by
    rw [vecSurfaceDiv_eq_of_eventuallyEq _ tangentialComp_cyl_eventuallyZero,
      TangentialCalculus.vecSurfaceDiv_const]
  have hsymm_ne : surfaceSymmGrad (circularCylinderNormalField x₀) vs x₀ ≠
      surfaceSymmGrad (circularCylinderNormalField x₀) vτ x₀ := by
    rw [surfaceSymmGrad_circularCylinderNormalField_unitX, hvτ_0]
    intro h0; have h11 := congrFun (congrFun h0 1) 1; simp at h11
  have hdiv_ne : TangentialCalculus.vecSurfaceDiv (circularCylinderNormalField x₀) vs x₀ ≠
      TangentialCalculus.vecSurfaceDiv (circularCylinderNormalField x₀) vτ x₀ := by
    rw [← TangentialCalculus.meanCurvature_eq_vecSurfaceDiv,
      meanCurvature_circularCylinderNormalField_unitX, hdiv_τ0]
    exact one_ne_zero
  have hip_ne : ⟪surfaceTracelessStress (circularCylinderNormalField x₀) cylShearTensor,
      surfaceSymmGrad (circularCylinderNormalField x₀) vs x₀⟫_ℝ ≠
      ⟪surfaceTracelessStress (circularCylinderNormalField x₀) cylShearTensor,
        surfaceSymmGrad (circularCylinderNormalField x₀) vτ x₀⟫_ℝ := by
    rw [inner_cylShearTensor_weingarten, hvτ_0, inner_zero_right]; exact one_ne_zero
  exact ⟨unitCylSurface, unitCylBdry, circularCylinderNormalField, circularCylinderBdryConormal 1,
    x₀, vs, vτ, cylShearTensor, isCompactOrientedC2Surface_unitCyl, mem_unitCylinder_unitX, hvsn,
    cylShearTensor_symm, cylShearTensor_inPlane, hSs_ne, Eventually.of_forall fun _ ↦ rfl,
    hsymm_ne, hdiv_ne, hip_ne⟩

/-- Curved circular-cylinder non-vacuity and erratum witness for
`liquidInterfaceEntropyProduction_exact`, proving `liquidInterfaceEntropyResidual` equals
`liquidInterfaceEntropyProductionExact` (`= 3/2`) and strictly differs from the `(2.50)` source
expression (`= 1`) via the Weingarten normal-speed, relative-kinetic, and `S^ξ` normal terms. -/
theorem exists_curved_liquidInterfaceEntropyProductionExact_ne_source :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (σ : ℝ → (Fin 3 → ℝ)) (ρs us ss : (Fin 3 → ℝ) → ℝ → ℝ)
      (vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (vτ Jqs Jss : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (ps μs T : (Fin 3 → ℝ) → ℝ)
      (ρL sL uL μL pL vLn t₀ : ℝ) (x vL vξ JqL Jqξ JsL Jsξ : Fin 3 → ℝ)
      (SL Sξ : Matrix (Fin 3) (Fin 3) ℝ),
      IsCompactOrientedC2Surface Γ dΓ nField nBdry ∧ x ∈ Γ ∧ σ t₀ = x ∧ ρL ≠ 0 ∧ T x ≠ 0 ∧
        dotProduct (vs x t₀) (nField x) ≠ 0 ∧
        surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀) (fun y ↦ ρs y t₀) vτ
          (dotProduct (vs x t₀) (nField x)) ρL vLn x = 0 ∧
        liquidInterfaceInternalEnergyResidual nField (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀)
          (fun y ↦ ρs y t₀) (fun y ↦ us y t₀) (fun y ↦ vs y t₀) vτ Ss Jqs
          (dotProduct (vs x t₀) (nField x)) ρL uL vLn vL vξ SL Sξ JqL Jqξ x = 0 ∧
        liquidInterfaceEntropyResidual nField (deriv (fun t ↦ ρs (σ t) t * ss (σ t) t) t₀)
          (fun y ↦ ρs y t₀) (fun y ↦ ss y t₀) vτ Jss (dotProduct (vs x t₀) (nField x))
          ρL sL vLn JsL Jsξ x =
          liquidInterfaceEntropyProductionExact nField (fun y ↦ vs y t₀) vτ Ss Jqs ps μs
            (dotProduct (vs x t₀) (nField x)) ρL μL pL vLn vL vξ SL Sξ T x ∧
        liquidInterfaceEntropyProductionExact nField (fun y ↦ vs y t₀) vτ Ss Jqs ps μs
          (dotProduct (vs x t₀) (nField x)) ρL μL pL vLn vL vξ SL Sξ T x ≠
          liquidInterfaceEntropyProductionSource nField (fun y ↦ vs y t₀) vτ Ss Jqs ps μs
            (dotProduct (vs x t₀) (nField x)) ρL μL pL vLn vL vξ SL Sξ T x := by
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]
  let σ : ℝ → (Fin 3 → ℝ) := fun t ↦ ![1 + t, 0, 0]
  let ρs : (Fin 3 → ℝ) → ℝ → ℝ := fun _ _ ↦ 1
  let us : (Fin 3 → ℝ) → ℝ → ℝ := fun _ t ↦ (2 : ℝ)⁻¹ * t
  let ss : (Fin 3 → ℝ) → ℝ → ℝ := fun _ t ↦ (2 : ℝ)⁻¹ * t + 1
  let vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) := fun y _ ↦ circularCylinderNormalField y
  let vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun y ↦ tangentialComp (vs y 0) (circularCylinderNormalField y)
  let Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ cylShearTensor
  let ps : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
  let μs : (Fin 3 → ℝ) → ℝ := fun _ ↦ 0
  let T : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
  let hs : ℝ × ℝ → ℝ := fun p ↦ p.1 + 1
  let vξ : Fin 3 → ℝ := ![2, 0, 0]
  let Sξ : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hx0 : σ 0 = x₀ := by ext i; fin_cases i <;> simp [σ, x₀]
  have hn_u : IsUnitNormal (circularCylinderNormalField x₀) := isUnitNormal_cylNormal_unitX
  have hn_d : DifferentiableAt ℝ circularCylinderNormalField x₀ :=
    hasFDerivAt_circularCylinderNormalField_unitX.differentiableAt
  have hus_t : DifferentiableAt ℝ (fun t ↦ us (σ t) t) 0 := differentiableAt_id.const_mul _
  have hhs_fd : HasFDerivAt hs (ContinuousLinearMap.fst ℝ ℝ ℝ) (ρs x₀ 0 * us x₀ 0, ρs x₀ 0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add_const (1 : ℝ)
  have hdu : fderiv ℝ hs (ρs x₀ 0 * us x₀ 0, ρs x₀ 0) (1, 0) = (T x₀)⁻¹ := by
    rw [hhs_fd.fderiv]; simp [T]
  have hdρ : fderiv ℝ hs (ρs x₀ 0 * us x₀ 0, ρs x₀ 0) (0, 1) = -(μs x₀ / T x₀) := by
    rw [hhs_fd.fderiv]; simp [μs]
  have hpot_t : ∀ᶠ t in 𝓝 (0 : ℝ),
      ρs (σ t) t * ss (σ t) t = hs (ρs (σ t) t * us (σ t) t, ρs (σ t) t) :=
    Eventually.of_forall fun t ↦ by simp [ρs, ss, us, hs]
  have hpot_x : ∀ᶠ y in 𝓝 x₀, ρs y 0 * ss y 0 = hs (ρs y 0 * us y 0, ρs y 0) :=
    Eventually.of_forall fun y ↦ by simp [ρs, ss, us, hs]
  have hdiv0 : TangentialCalculus.vecSurfaceDiv (circularCylinderNormalField x₀)
      (fun y ↦ ρs y 0 • vτ y) x₀ = 0 := by
    have h0 : (fun y ↦ ρs y 0 • vτ y) =ᶠ[𝓝 x₀] fun _ ↦ 0 := by
      filter_upwards [tangentialComp_cyl_eventuallyZero] with y hy
      change ρs y 0 • tangentialComp (circularCylinderNormalField y)
        (circularCylinderNormalField y) = 0
      rw [hy]; simp
    rw [vecSurfaceDiv_eq_of_eventuallyEq _ h0, TangentialCalculus.vecSurfaceDiv_const]
  have hmass : surfaceMassResidual circularCylinderNormalField
      (deriv (fun t ↦ ρs (σ t) t) 0) (fun y ↦ ρs y 0) vτ
      (dotProduct (vs x₀ 0) (circularCylinderNormalField x₀)) 1 0 x₀ = 0 := by
    rw [surfaceMassResidual_def, deriv_const, hdiv0,
      meanCurvature_circularCylinderNormalField_unitX, hn_u.dotProduct_self]
    simp [ρs]
  have hen : liquidInterfaceInternalEnergyResidual circularCylinderNormalField
      (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) 0) (fun y ↦ ρs y 0) (fun y ↦ us y 0)
      (fun y ↦ vs y 0) vτ Ss (fun _ ↦ 0)
      (dotProduct (vs x₀ 0) (circularCylinderNormalField x₀)) 1 0 0 0 vξ 0 Sξ 0 0 x₀ = 0 := by
    have hdt_u : deriv (fun t ↦ ρs (σ t) t * us (σ t) t) 0 = (2 : ℝ)⁻¹ := by
      have hfun : (fun t ↦ ρs (σ t) t * us (σ t) t) = fun t ↦ (2 : ℝ)⁻¹ * t :=
        funext fun t ↦ by simp [ρs, us]
      have hd : HasDerivAt (fun t : ℝ ↦ (2 : ℝ)⁻¹ * t) (2 : ℝ)⁻¹ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)⁻¹
      rw [hfun, hd.deriv]
    have hdiv_u0 : TangentialCalculus.vecSurfaceDiv (circularCylinderNormalField x₀)
        (fun y ↦ (ρs y 0 * us y 0) • vτ y + (0 : Fin 3 → ℝ)) x₀ = 0 := by
      rw [show (fun y ↦ (ρs y 0 * us y 0) • vτ y + (0 : Fin 3 → ℝ)) = fun _ ↦ 0 from
        funext fun y ↦ by simp [us], TangentialCalculus.vecSurfaceDiv_const]
    have hSn : dotProduct (circularCylinderNormalField x₀) (Sξ *ᵥ (vξ - vs x₀ 0)) = 1 := by
      dsimp only [vs]
      rw [circularCylinderNormalField_unitX]
      simp [Sξ, vξ, dotProduct, Fin.sum_univ_three]; norm_num
    have hvv : dotProduct (0 - vs x₀ 0) (0 - vs x₀ 0) = 1 := by
      rw [zero_sub, neg_dotProduct, dotProduct_neg, neg_neg, hn_u.dotProduct_self]
    rw [liquidInterfaceInternalEnergyResidual_def, hdt_u, hdiv_u0,
      show ⟪Ss x₀, TangentialCalculus.dirVecSurfaceGrad (circularCylinderNormalField x₀)
        (fun y ↦ vs y 0) x₀⟫_ℝ = 1 from inner_cylShearTensor_dirVecSurfaceGrad,
      hSn, hvv, hn_u.dotProduct_self, meanCurvature_circularCylinderNormalField_unitX]
    simp [ρs, us]
  have hex := liquidInterfaceEntropyProduction_exact (σ := σ)
    (nField := circularCylinderNormalField)
    (ρs := ρs) (us := us) (ss := ss) (vs := vs) (vτ := vτ) (Jqs := fun _ ↦ 0) (Jss := fun _ ↦ 0)
    (Ss := Ss) (ps := ps) (μs := μs) (hs := hs) (T := T) (ρL := 1) (sL := 0) (uL := 0) (μL := 0)
    (pL := 0) (vLn := 0) (vL := 0) (vξ := vξ) (JqL := 0) (Jqξ := 0) (JsL := 0) (Jsξ := 0)
    (SL := 0) (Sξ := Sξ) (t₀ := 0) hx0 hn_u (differentiableAt_const _) hus_t
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _) hn_d hn_d
    (differentiableAt_const _) (differentiableAt_const _) one_ne_zero hhs_fd.differentiableAt hdu
    hdρ hpot_t hpot_x (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ by simp [surfaceEntropyFlux_def])
    (by simp [bulkEntropyFlux_def]) (by simp [bulkEntropyFlux_def])
    (by simp [ρs, ss, us, μs, ps, T]) (by simp)
    cylShearTensor_symm cylShearTensor_inPlane transpose_zero transpose_one (by simp) hmass hen
  have hsub := liquidInterfaceEntropyProductionExact_sub_source
    (nField := circularCylinderNormalField)
    (vs := fun y ↦ vs y 0) (vτ := vτ) (Ss := Ss) (Jqs := fun _ ↦ 0) (ps := ps) (μs := μs)
    (vsn := dotProduct (vs x₀ 0) (circularCylinderNormalField x₀)) (ρL := 1) (μL := 0) (pL := 0)
    (vLn := 0) (vL := 0) (vξ := vξ) (SL := 0) (Sξ := Sξ) (T := T) (x := x₀) one_ne_zero
  have hne : liquidInterfaceEntropyProductionExact circularCylinderNormalField (fun y ↦ vs y 0)
      vτ Ss (fun _ ↦ 0) ps μs (dotProduct (vs x₀ 0) (circularCylinderNormalField x₀)) 1 0 0 0 0
      vξ 0 Sξ T x₀ ≠
      liquidInterfaceEntropyProductionSource circularCylinderNormalField (fun y ↦ vs y 0)
        vτ Ss (fun _ ↦ 0) ps μs (dotProduct (vs x₀ 0) (circularCylinderNormalField x₀)) 1 0 0 0
        0 vξ 0 Sξ T x₀ := by
    intro heq
    have hSξ_n : dotProduct (circularCylinderNormalField x₀)
        (Sξ *ᵥ circularCylinderNormalField x₀) = 1 := by
      simp [Sξ, hn_u.dotProduct_self]
    have hvξ_n : dotProduct vξ (circularCylinderNormalField x₀) = 2 := by
      rw [circularCylinderNormalField_unitX]; simp [vξ, dotProduct, Fin.sum_univ_three]
    have hvv : dotProduct (0 - vs x₀ 0) (0 - vs x₀ 0) = 1 := by
      rw [zero_sub, neg_dotProduct, dotProduct_neg, neg_neg, hn_u.dotProduct_self]
    have hW_ip : ⟪surfaceTracelessStress (circularCylinderNormalField x₀) (Ss x₀),
        surfaceSymmGrad (circularCylinderNormalField x₀) circularCylinderNormalField x₀⟫_ℝ = 1 :=
      inner_cylShearTensor_weingarten
    rw [heq, sub_self, hn_u.dotProduct_self, hW_ip, hSξ_n, hvξ_n, hvv] at hsub
    simp [T] at hsub; norm_num at hsub
  exact ⟨unitCylSurface, unitCylBdry, circularCylinderNormalField, circularCylinderBdryConormal 1,
    σ, ρs, us, ss, vs, vτ, fun _ ↦ 0, fun _ ↦ 0, Ss, ps, μs, T, 1, 0, 0, 0, 0, 0, 0, x₀, 0, vξ,
    0, 0, 0, 0, 0, Sξ, isCompactOrientedC2Surface_unitCyl, mem_unitCylinder_unitX, hx0,
    one_ne_zero, one_ne_zero, by rw [hn_u.dotProduct_self]; exact one_ne_zero, hmass, hen, hex,
    hne⟩

/-- Curved circular-cylinder non-vacuity and erratum witness for
`gasSolidInterfaceEntropyProduction_exact`, proving `gasSolidInterfaceEntropyResidual` equals
`gasSolidInterfaceEntropyProductionExact` (`= 3`) and strictly differs from the `(2.51)` source
expression (`= 1`) under rigid solid motion and `IsSolidInterfaceNoFlux`. -/
theorem exists_curved_gasSolidInterfaceEntropyProduction_exact :
    ∃ (Γ dΓ : Set (Fin 3 → ℝ)) (nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (U ω : ℝ → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ)) (ρs us ss : (Fin 3 → ℝ) → ℝ → ℝ)
      (vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (vτ Jqs Jss : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (ps T : (Fin 3 → ℝ) → ℝ)
      (t₀ : ℝ) (x vG JqG JqS JsG JsS : Fin 3 → ℝ) (SG SS : Matrix (Fin 3) (Fin 3) ℝ),
      IsCompactOrientedC2Surface Γ dΓ nField nBdry ∧ x ∈ Γ ∧ σ t₀ = x ∧ T x ≠ 0 ∧
        IsSolidInterfaceNoFlux (vs x t₀) (rigidVelocity U ω x t₀) (nField x) ∧
        dotProduct (vs x t₀) (nField x) ≠ 0 ∧
        surfaceMassResidual nField (deriv (fun t ↦ ρs (σ t) t) t₀) (fun y ↦ ρs y t₀) vτ
          (dotProduct (vs x t₀) (nField x)) 0 0 x = 0 ∧
        gasSolidInterfaceInternalEnergyResidual nField
          (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) t₀) (fun y ↦ ρs y t₀) (fun y ↦ us y t₀)
          (fun y ↦ vs y t₀) vτ Ss Jqs (dotProduct (vs x t₀) (nField x)) vG
          (rigidVelocity U ω x t₀) SG SS JqG JqS x = 0 ∧
        gasSolidInterfaceEntropyResidual nField (deriv (fun t ↦ ρs (σ t) t * ss (σ t) t) t₀)
          (fun y ↦ ρs y t₀) (fun y ↦ ss y t₀) vτ Jss (dotProduct (vs x t₀) (nField x))
          JsG JsS x =
          gasSolidInterfaceEntropyProductionExact nField (fun y ↦ vs y t₀) vτ Ss Jqs ps
            (dotProduct (vs x t₀) (nField x)) vG (rigidVelocity U ω x t₀) SG SS T x ∧
        gasSolidInterfaceEntropyProductionExact nField (fun y ↦ vs y t₀) vτ Ss Jqs ps
          (dotProduct (vs x t₀) (nField x)) vG (rigidVelocity U ω x t₀) SG SS T x ≠
          gasSolidInterfaceEntropyProductionSource nField (fun y ↦ vs y t₀) vτ Ss Jqs ps
            (dotProduct (vs x t₀) (nField x)) vG (rigidVelocity U ω x t₀) SG SS T x := by
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]
  let U : ℝ → (Fin 3 → ℝ) := fun _ ↦ ![1, 0, 0]
  let ω : ℝ → (Fin 3 → ℝ) := fun _ ↦ 0
  let σ : ℝ → (Fin 3 → ℝ) := fun _ ↦ x₀
  let ρs : (Fin 3 → ℝ) → ℝ → ℝ := fun _ t ↦ 1 - t
  let us : (Fin 3 → ℝ) → ℝ → ℝ := fun _ t ↦ 2 * t
  let ss : (Fin 3 → ℝ) → ℝ → ℝ := fun _ t ↦ 2 * t + (1 - t)⁻¹
  let vs : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) := fun y _ ↦ circularCylinderNormalField y
  let vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun y ↦ tangentialComp (vs y 0) (circularCylinderNormalField y)
  let Ss : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ cylShearTensor
  let ps : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
  let μs : (Fin 3 → ℝ) → ℝ := fun _ ↦ 0
  let T : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
  let hs : ℝ × ℝ → ℝ := fun p ↦ p.1 + 1
  let vG : Fin 3 → ℝ := ![2, 0, 0]
  let SG : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hn_u : IsUnitNormal (circularCylinderNormalField x₀) := isUnitNormal_cylNormal_unitX
  have hn_d : DifferentiableAt ℝ circularCylinderNormalField x₀ :=
    hasFDerivAt_circularCylinderNormalField_unitX.differentiableAt
  have hvS_eq : rigidVelocity U ω x₀ 0 = vs x₀ 0 := by
    dsimp only [vs]; rw [circularCylinderNormalField_unitX]
    ext i; fin_cases i <;> simp [U, ω, rigidVelocity_apply]
  have hnoflux : IsSolidInterfaceNoFlux (vs x₀ 0) (rigidVelocity U ω x₀ 0)
      (circularCylinderNormalField x₀) := by
    simp [isSolidInterfaceNoFlux_iff, hvS_eq]
  have hρs_t : DifferentiableAt ℝ (fun t ↦ ρs (σ t) t) 0 :=
    (differentiableAt_const (1 : ℝ)).fun_sub differentiableAt_id
  have hus_t : DifferentiableAt ℝ (fun t ↦ us (σ t) t) 0 := differentiableAt_id.const_mul 2
  have hhs_fd : HasFDerivAt hs (ContinuousLinearMap.fst ℝ ℝ ℝ) (ρs x₀ 0 * us x₀ 0, ρs x₀ 0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add_const (1 : ℝ)
  have hdu : fderiv ℝ hs (ρs x₀ 0 * us x₀ 0, ρs x₀ 0) (1, 0) = (T x₀)⁻¹ := by
    rw [hhs_fd.fderiv]; simp [T]
  have hdρ : fderiv ℝ hs (ρs x₀ 0 * us x₀ 0, ρs x₀ 0) (0, 1) = -(μs x₀ / T x₀) := by
    rw [hhs_fd.fderiv]; simp [μs]
  have hpot_t : ∀ᶠ t in 𝓝 (0 : ℝ),
      ρs (σ t) t * ss (σ t) t = hs (ρs (σ t) t * us (σ t) t, ρs (σ t) t) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    simp only [ρs, ss, us, hs, mul_add, mul_inv_cancel₀ hne]
  have hpot_x : ∀ᶠ y in 𝓝 x₀, ρs y 0 * ss y 0 = hs (ρs y 0 * us y 0, ρs y 0) :=
    Eventually.of_forall fun y ↦ by simp [ρs, ss, us, hs]
  have hdiv0 : TangentialCalculus.vecSurfaceDiv (circularCylinderNormalField x₀)
      (fun y ↦ ρs y 0 • vτ y) x₀ = 0 := by
    have h0 : (fun y ↦ ρs y 0 • vτ y) =ᶠ[𝓝 x₀] fun _ ↦ 0 := by
      filter_upwards [tangentialComp_cyl_eventuallyZero] with y hy
      change ρs y 0 • tangentialComp (circularCylinderNormalField y)
        (circularCylinderNormalField y) = 0
      rw [hy]; simp
    rw [vecSurfaceDiv_eq_of_eventuallyEq _ h0, TangentialCalculus.vecSurfaceDiv_const]
  have hdt_ρ : deriv (fun t ↦ ρs (σ t) t) 0 = -1 := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
    exact hd.deriv
  have hmass : surfaceMassResidual circularCylinderNormalField
      (deriv (fun t ↦ ρs (σ t) t) 0) (fun y ↦ ρs y 0) vτ
      (dotProduct (vs x₀ 0) (circularCylinderNormalField x₀)) 0 0 x₀ = 0 := by
    rw [surfaceMassResidual_def, hdt_ρ, hdiv0, meanCurvature_circularCylinderNormalField_unitX,
      hn_u.dotProduct_self]
    simp [ρs]
  have hen : gasSolidInterfaceInternalEnergyResidual circularCylinderNormalField
      (deriv (fun t ↦ ρs (σ t) t * us (σ t) t) 0) (fun y ↦ ρs y 0) (fun y ↦ us y 0)
      (fun y ↦ vs y 0) vτ Ss (fun _ ↦ 0)
      (dotProduct (vs x₀ 0) (circularCylinderNormalField x₀)) vG
      (rigidVelocity U ω x₀ 0) SG 0 0 0 x₀ = 0 := by
    have hdt_u : deriv (fun t ↦ ρs (σ t) t * us (σ t) t) 0 = 2 := by
      have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) * (2 * t)) 2 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 0)).fun_mul
          ((hasDerivAt_id (0 : ℝ)).const_mul 2)
      exact hd.deriv
    have hdiv_u0 : TangentialCalculus.vecSurfaceDiv (circularCylinderNormalField x₀)
        (fun y ↦ (ρs y 0 * us y 0) • vτ y + (0 : Fin 3 → ℝ)) x₀ = 0 := by
      rw [show (fun y ↦ (ρs y 0 * us y 0) • vτ y + (0 : Fin 3 → ℝ)) = fun _ ↦ 0 from
        funext fun y ↦ by simp [us], TangentialCalculus.vecSurfaceDiv_const]
    have hGn : dotProduct (circularCylinderNormalField x₀) (SG *ᵥ (vG - vs x₀ 0)) = 1 := by
      dsimp only [vs]
      rw [circularCylinderNormalField_unitX]
      simp [SG, vG, dotProduct, Fin.sum_univ_three]; norm_num
    rw [gasSolidInterfaceInternalEnergyResidual_def, hdt_u, hdiv_u0,
      show ⟪Ss x₀, TangentialCalculus.dirVecSurfaceGrad (circularCylinderNormalField x₀)
        (fun y ↦ vs y 0) x₀⟫_ℝ = 1 from inner_cylShearTensor_dirVecSurfaceGrad,
      hGn, hn_u.dotProduct_self, meanCurvature_circularCylinderNormalField_unitX]
    simp [ρs, us]; norm_num
  have hex := gasSolidInterfaceEntropyProduction_exact (σ := σ)
    (nField := circularCylinderNormalField) (ρs := ρs) (us := us) (ss := ss) (vs := vs) (vτ := vτ)
    (Jqs := fun _ ↦ 0) (Jss := fun _ ↦ 0) (Ss := Ss) (ps := ps) (μs := μs) (hs := hs) (T := T)
    (vG := vG) (vS := rigidVelocity U ω x₀ 0) (JqG := 0) (JqS := 0) (JsG := 0) (JsS := 0)
    (SG := SG) (SS := 0) (t₀ := 0) rfl hn_u hρs_t hus_t (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _) hn_d hn_d (differentiableAt_const _)
    (differentiableAt_const _) one_ne_zero hhs_fd.differentiableAt hdu hdρ hpot_t hpot_x
    (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ by simp [surfaceEntropyFlux_def])
    (by simp [bulkEntropyFlux_def]) (by simp [bulkEntropyFlux_def])
    (by simp [ρs, ss, us, μs, ps, T]) cylShearTensor_symm cylShearTensor_inPlane transpose_one
    transpose_zero hmass hen
  have hsub := gasSolidInterfaceEntropyProductionExact_sub_source
    (nField := circularCylinderNormalField) (vs := fun y ↦ vs y 0) (vτ := vτ) (Ss := Ss)
    (Jqs := fun _ ↦ 0) (ps := ps)
    (vsn := dotProduct (vs x₀ 0) (circularCylinderNormalField x₀)) (vG := vG)
    (vS := rigidVelocity U ω x₀ 0) (SG := SG) (SS := 0) (T := T) (x := x₀)
  have hne : gasSolidInterfaceEntropyProductionExact circularCylinderNormalField (fun y ↦ vs y 0)
      vτ Ss (fun _ ↦ 0) ps (dotProduct (vs x₀ 0) (circularCylinderNormalField x₀)) vG
      (rigidVelocity U ω x₀ 0) SG 0 T x₀ ≠
      gasSolidInterfaceEntropyProductionSource circularCylinderNormalField (fun y ↦ vs y 0)
        vτ Ss (fun _ ↦ 0) ps (dotProduct (vs x₀ 0) (circularCylinderNormalField x₀)) vG
        (rigidVelocity U ω x₀ 0) SG 0 T x₀ := by
    intro heq
    have hSG_n : dotProduct (circularCylinderNormalField x₀)
        (SG *ᵥ circularCylinderNormalField x₀) = 1 := by
      simp [SG, hn_u.dotProduct_self]
    have hvG_n : dotProduct vG (circularCylinderNormalField x₀) = 2 := by
      rw [circularCylinderNormalField_unitX]; simp [vG, dotProduct, Fin.sum_univ_three]
    have hW_ip : ⟪surfaceTracelessStress (circularCylinderNormalField x₀) (Ss x₀),
        surfaceSymmGrad (circularCylinderNormalField x₀) circularCylinderNormalField x₀⟫_ℝ = 1 :=
      inner_cylShearTensor_weingarten
    rw [heq, sub_self, hn_u.dotProduct_self, hW_ip, hSG_n, hvG_n] at hsub
    simp [T] at hsub
  exact ⟨unitCylSurface, unitCylBdry, circularCylinderNormalField, circularCylinderBdryConormal 1,
    U, ω, σ, ρs, us, ss, vs, vτ, fun _ ↦ 0, fun _ ↦ 0, Ss, ps, T, 0, x₀, vG, 0, 0, 0, 0, SG,
    0, isCompactOrientedC2Surface_unitCyl, mem_unitCylinder_unitX, rfl, one_ne_zero, hnoflux,
    by rw [hn_u.dotProduct_self]; exact one_ne_zero, hmass, hen, hex, hne⟩

end CurvedCylinderCounterexamples

end Papers.arxiv_2112_12406

end

