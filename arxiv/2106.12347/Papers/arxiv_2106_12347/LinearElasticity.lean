module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. C. Divi, C. V. Verhoosel, F. Auricchio,
   A. Reali, E. H. van Brummelen, "Topology-preserving Scan-based Immersed Isogeometric
   Analysis", arXiv:2106.12347, https://arxiv.org/abs/2106.12347, DOI:
   https://doi.org/10.1016/j.cma.2022.114648. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.NumericalAnalysis.Approximation.TruncatedHierarchical.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Papers.arxiv_2106_12347.StabilizedStokes
import TauCeti.Geometry.Euclidean.Volume.Measure
/-!
# Linear Elasticity, Variational Consistency, Unit-Square Well-Posedness, and Stress Drop

Formalization of Section 5.1 ("Uniaxial extension of a two-dimensional structure: a linear
elasticity problem") of Divi, Verhoosel, Auricchio, Reali, and van Brummelen,
*Topology-preserving Scan-based Immersed Isogeometric Analysis* (`arXiv:2106.12347`), covering the
strong mixed-boundary linear elasticity problem, the effective elastic modulus $\mathcal{Q}$,
continuum variational consistency, Lipschitz boundary regularity and Korn coercivity on the ambient
unit square, conforming Galerkin well-posedness, disconnected-component zero-stress theorems, and
analytical intact vs. pinched-off dual-strut stress-drop benchmarks.

## Main declarations

- `LinearElasticity.IsStrongLinearElasticityOn`, `LinearElasticity.effectiveElasticModulus`,
  `LinearElasticity.effectiveElasticModulus_nonneg`,
  `LinearElasticity.effectiveElasticModulus_smul_params`,
  `LinearElasticity.effectiveElasticModulus_smul_disp`,
  `LinearElasticity.effectiveElasticModulus_union`,
  `LinearElasticity.effectiveElasticModulus_piecewise_union`: strong mixed-boundary elasticity BVP
  and effective elastic modulus (`σ₂₂`, vertical index `(1 : Fin 2)`).
- `LinearElasticity.elasticityGalerkinBilinCont`,
  `LinearElasticity.elasticity_variational_consistency`,
  `LinearElasticity.isBoundedLipschitzDomain_unitSquare`,
  `LinearElasticity.euclideanSurfaceMeasure_unitSquareBottomSide_pos`,
  `LinearElasticity.isCoercive_clampedElasticBilin_paperParams`,
  `LinearElasticity.existsUnique_weakMixedLame_homogeneous_paperParams`,
  `LinearElasticity.existsUnique_weakMixedLame_inhomogeneous_paperParams`,
  `LinearElasticity.elasticityGalerkin_conforming_wellPosed`,
  `LinearElasticity.elasticityGalerkin_lifted_conforming_eq`,
  `LinearElasticity.elasticityGalerkin_unitSquare_wellPosed`: continuum variational consistency,
  unit-square Lipschitz regularity, mixed-boundary Navier–Lamé solvability, and Galerkin
  well-posedness with symmetric Céa quasi-optimality.
- `LinearElasticity.uniaxialExtensionDisp`,
  `LinearElasticity.uniaxialExtensionDisp_isStrongLinearElasticityOn`,
  `LinearElasticity.effectiveElasticModulus_uniaxialExtensionDisp_square`,
  `LinearElasticity.isolatedTopPiece_zeroStress`,
  `LinearElasticity.isolatedBottomPiece_zeroStress`,
  `LinearElasticity.dualStrutIntact_benchmark`,
  `LinearElasticity.dualStrutAnomaly_benchmark`: exact uniaxial extension (`λ + 2 μ = 3 / 2` at
  `λ = μ = 1 / 2`), zero-stress theorems on disconnected pieces, and intact (`9 / 20`) vs.
  pinched-off (`3 / 10 < 9 / 20`) dual-strut benchmarks.

## Source correspondence

`chapters/linearelasticity.tex`, Section 5.1:
- Eq. (41): `LinearElasticity.IsStrongLinearElasticityOn`.
- Eq. (42): `LinearElasticity.effectiveElasticModulus` and its
  scaling, nonnegativity, and disjoint-union additivity lemmas.
- Eq. (43): `LinearElasticity.elasticityGalerkinBilinCont`,
  `LinearElasticity.elasticity_variational_consistency`,
  `LinearElasticity.elasticityGalerkin_conforming_wellPosed`,
  `LinearElasticity.elasticityGalerkin_lifted_conforming_eq`, and
  `LinearElasticity.elasticityGalerkin_unitSquare_wellPosed`.
- Figures 12–13:
  `LinearElasticity.isolatedTopPiece_zeroStress`,
  `LinearElasticity.isolatedBottomPiece_zeroStress`,
  `LinearElasticity.dualStrutIntact_benchmark`, and
  `LinearElasticity.dualStrutAnomaly_benchmark`.

## Formalization notes

None.
-/
public section
noncomputable section
namespace Papers.arxiv_2106_12347.LinearElasticity
open ContinuousLinearMap Elasticity Filter InnerProductSpace Matrix MeasureTheory Metric
  PaperLib.Analysis.PDE PaperLib.Geometry.MeasureTheory Set StabilizedStokes TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Frobenius RealInnerProductSpace
  Topology

/-! ### 1. Strong Linear Elasticity BVP and Effective Elastic Modulus -/

section StrongElasticityAndModulus

variable {d : ℕ}

/-- Strong linear elasticity BVP on `Ω ⊆ ℝ^d`: `div(σ(u)) = 0` in `Ω`, `u = 0` on `Γ0`,
`u = uBar • ν` on `ΓuBar`, frictionless roller conditions on `Γroll`, and `σ ν = 0` on `Γfree`. -/
@[expose] def IsStrongLinearElasticityOn (lam μ uBar : ℝ) (Ω Γ0 ΓuBar Γroll Γfree :
    Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Prop := (∀ x ∈ Ω, divMatrix (hookeStressField lam μ u) x = 0) ∧ (∀ y ∈ Γ0, u y = 0) ∧
  (∀ y ∈ ΓuBar, u y = uBar • outerNormal volume ⊤ Ω y) ∧ (∀ y ∈ Γroll, ⟪u y, outerNormal volume ⊤ Ω
  y⟫_ℝ = 0) ∧ (∀ y ∈ Γroll, (hookeStressField lam μ u y).toEuclideanLin (outerNormal volume ⊤ Ω y)
  - ⟪(hookeStressField lam μ u y).toEuclideanLin (outerNormal volume ⊤ Ω y), outerNormal volume ⊤ Ω
  y⟫_ℝ • outerNormal volume ⊤ Ω y = 0) ∧ (∀ y ∈ Γfree, (hookeStressField lam μ u y).toEuclideanLin
  (outerNormal volume ⊤ Ω y) = 0)

/-- Definitional unfolding of `LinearElasticity.IsStrongLinearElasticityOn`. -/
theorem isStrongLinearElasticityOn_def (lam μ uBar : ℝ) (Ω Γ0 ΓuBar Γroll Γfree :
    Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsStrongLinearElasticityOn lam μ uBar Ω Γ0 ΓuBar Γroll Γfree u = ((∀ x ∈ Ω, divMatrix
    (hookeStressField lam μ u) x = 0) ∧ (∀ y ∈ Γ0, u y = 0) ∧ (∀ y ∈ ΓuBar, u y = uBar •
    outerNormal volume ⊤ Ω y) ∧ (∀ y ∈ Γroll, ⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ = 0) ∧ (∀ y ∈
    Γroll, (hookeStressField lam μ u y).toEuclideanLin (outerNormal volume ⊤ Ω y) -
    ⟪(hookeStressField lam μ u y).toEuclideanLin (outerNormal volume ⊤ Ω y), outerNormal volume ⊤ Ω
    y⟫_ℝ • outerNormal volume ⊤ Ω y = 0) ∧ (∀ y ∈ Γfree, (hookeStressField lam μ u y).toEuclideanLin
    (outerNormal volume ⊤ Ω y) = 0)) := rfl
/-- Characterization of `LinearElasticity.IsStrongLinearElasticityOn`. -/
@[simp, grind =]
theorem isStrongLinearElasticityOn_iff (lam μ uBar : ℝ) (Ω Γ0 ΓuBar Γroll Γfree :
    Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsStrongLinearElasticityOn lam μ uBar Ω Γ0 ΓuBar Γroll Γfree u ↔ (∀ x ∈ Ω, divMatrix
    (hookeStressField lam μ u) x = 0) ∧ (∀ y ∈ Γ0, u y = 0) ∧ (∀ y ∈ ΓuBar, u y = uBar •
    outerNormal volume ⊤ Ω y) ∧ (∀ y ∈ Γroll, ⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ = 0) ∧ (∀ y ∈
    Γroll, (hookeStressField lam μ u y).toEuclideanLin (outerNormal volume ⊤ Ω y) -
    ⟪(hookeStressField lam μ u y).toEuclideanLin (outerNormal volume ⊤ Ω y), outerNormal volume ⊤ Ω
    y⟫_ℝ • outerNormal volume ⊤ Ω y = 0) ∧ (∀ y ∈ Γfree, (hookeStressField lam μ u y).toEuclideanLin
    (outerNormal volume ⊤ Ω y) = 0) := Iff.rfl
/-- Effective elastic modulus `Q = (L / uBar) * (1 / vImg) * ∫_Ω σ₂₂(u)(x) dV` (`(1 : Fin 2)`
vertical `x₂`; callers enforce `0 < uBar`, `0 < vImg`). -/
@[expose] def effectiveElasticModulus (lam μ L uBar vImg : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (L / uBar) * (vImg⁻¹ * ∫ x in Ω, hookeStressField lam μ u x 1 1)
/-- Definitional unfolding of `LinearElasticity.effectiveElasticModulus`. -/
theorem effectiveElasticModulus_def (lam μ L uBar vImg : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : effectiveElasticModulus lam μ L
    uBar vImg Ω u = (L / uBar) * (vImg⁻¹ * ∫ x in Ω, hookeStressField lam μ u x 1 1) := rfl
/-- Evaluating `effectiveElasticModulus` on `∅` gives `0`. -/
@[simp, grind =]
theorem effectiveElasticModulus_empty (lam μ L uBar vImg : ℝ) (u : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2)) : effectiveElasticModulus lam μ L uBar vImg ∅ u = 0 := by
  rw [effectiveElasticModulus_def, setIntegral_empty, mul_zero, mul_zero]
/-- Nonnegativity of `effectiveElasticModulus` under `0 ≤ L`, `0 < uBar`, `0 < vImg`, and
`0 ≤ σ₂₂(u)` on measurable `Ω`. -/
theorem effectiveElasticModulus_nonneg {lam μ L uBar vImg : ℝ} (hL : 0 ≤ L) (huBar : 0 < uBar)
    (hvImg : 0 < vImg) {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstress : ∀ x ∈ Ω, 0 ≤ hookeStressField lam μ u x 1 1) :
    0 ≤ effectiveElasticModulus lam μ L uBar vImg Ω u := mul_nonneg (div_nonneg hL huBar.le)
  (mul_nonneg (inv_nonneg.mpr hvImg.le) (setIntegral_nonneg hΩ hstress))
/-- Scaling `(lam, μ)` by `c` scales `effectiveElasticModulus` by `c`. -/
theorem effectiveElasticModulus_smul_params (c lam μ L uBar vImg : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    effectiveElasticModulus (c * lam) (c * μ) L uBar vImg Ω u =
      c * effectiveElasticModulus lam μ L uBar vImg Ω u := by
  have hpt : (fun x ↦ hookeStressField (c * lam) (c * μ) u x 1 1) =
      fun x ↦ c * hookeStressField lam μ u x 1 1 :=
    funext fun x ↦ by simp only [hookeStressField_apply, Matrix.one_apply_eq]; ring
  rw [effectiveElasticModulus_def, effectiveElasticModulus_def, hpt, integral_const_mul]; ring
/-- Scaling differentiable `u` on open `Ω` by `c` scales `effectiveElasticModulus` by `c`. -/
theorem effectiveElasticModulus_smul_disp {lam μ L uBar vImg c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableOn ℝ u Ω) :
    effectiveElasticModulus lam μ L uBar vImg Ω (fun x ↦ c • u x) =
      c * effectiveElasticModulus lam μ L uBar vImg Ω u := by
  have heq : EqOn (fun x ↦ hookeStressField lam μ (fun y ↦ c • u y) x 1 1)
      (fun x ↦ c * hookeStressField lam μ u x 1 1) Ω := fun x hx ↦ by
    have hdi (i : Fin 2) : DifferentiableAt ℝ (fun y ↦ u y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        ((hu x hx).differentiableAt (hΩ.mem_nhds hx))
    have hp (i j : Fin 2) : partialDeriv j (fun y ↦ (c • u y) i) x =
        c * partialDeriv j (fun y ↦ u y i) x := by
      rw [show (fun y ↦ (c • u y) i) = fun y ↦ c • u y i from rfl,
        partialDeriv_const_smul j c (hdi i), smul_eq_mul]
    simp only [hookeStressField_apply, symmGrad_apply, spatialDiv_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, hp]; ring
  rw [effectiveElasticModulus_def, effectiveElasticModulus_def,
    setIntegral_congr_fun hΩ.measurableSet heq, integral_const_mul]; ring
/-- Additivity of `effectiveElasticModulus` over disjoint measurable domains. -/
theorem effectiveElasticModulus_union {lam μ L uBar vImg : ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))} (hdisj : Disjoint Ω₁ Ω₂) (hΩ₂ : MeasurableSet Ω₂)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hi₁ : IntegrableOn (fun x ↦ hookeStressField lam μ u x 1 1) Ω₁ volume)
    (hi₂ : IntegrableOn (fun x ↦ hookeStressField lam μ u x 1 1) Ω₂ volume) :
    effectiveElasticModulus lam μ L uBar vImg (Ω₁ ∪ Ω₂) u =
      effectiveElasticModulus lam μ L uBar vImg Ω₁ u +
        effectiveElasticModulus lam μ L uBar vImg Ω₂ u := by
  rw [effectiveElasticModulus_def, effectiveElasticModulus_def, effectiveElasticModulus_def,
    setIntegral_union hdisj hΩ₂ hi₁ hi₂]; ring
/-- Vanishing Hooke stress on `Ω` gives `effectiveElasticModulus = 0`. -/
theorem effectiveElasticModulus_eq_zero_of_stress_zero {lam μ L uBar vImg : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω) {u : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2)} (hzero : ∀ x ∈ Ω, hookeStressField lam μ u x = 0) :
    effectiveElasticModulus lam μ L uBar vImg Ω u = 0 := by
  have heq : EqOn (fun x ↦ hookeStressField lam μ u x 1 1) (fun _ ↦ (0 : ℝ)) Ω := fun x hx ↦ by
    dsimp only; rw [hzero x hx, Matrix.zero_apply]
  rw [effectiveElasticModulus_def, setIntegral_congr_fun hΩ heq, integral_zero, mul_zero, mul_zero]
private lemma hookeStressField_congr_open {lam μ : ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (huv : ∀ x ∈ U, u x = v x) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    hookeStressField lam μ u x = hookeStressField lam μ v x := by
  have hev : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, huv⟩
  have hcoord (i j : Fin d) := partialDeriv_congr_nhds j (hev.mono fun y hy ↦ congrArg (· i) hy)
  ext i j; simp only [hookeStressField_apply, symmGrad_apply, spatialDiv_apply, hcoord]
/-- Additivity of `effectiveElasticModulus` for a piecewise field on disjoint open sets. -/
theorem effectiveElasticModulus_piecewise_union {lam μ L uBar vImg : ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) {u u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ∀ x ∈ Ω₁, u x = u₁ x) (hu₂ : ∀ x ∈ Ω₂, u x = u₂ x)
    (hi₁ : IntegrableOn (fun x ↦ hookeStressField lam μ u₁ x 1 1) Ω₁ volume)
    (hi₂ : IntegrableOn (fun x ↦ hookeStressField lam μ u₂ x 1 1) Ω₂ volume) :
    effectiveElasticModulus lam μ L uBar vImg (Ω₁ ∪ Ω₂) u =
      effectiveElasticModulus lam μ L uBar vImg Ω₁ u₁ +
        effectiveElasticModulus lam μ L uBar vImg Ω₂ u₂ := by
  have heq₁ : EqOn (fun x ↦ hookeStressField lam μ u x 1 1)
      (fun x ↦ hookeStressField lam μ u₁ x 1 1) Ω₁ := fun x hx ↦
    congrArg (· 1 1) (hookeStressField_congr_open hΩ₁ hu₁ hx)
  have heq₂ : EqOn (fun x ↦ hookeStressField lam μ u x 1 1)
      (fun x ↦ hookeStressField lam μ u₂ x 1 1) Ω₂ := fun x hx ↦
    congrArg (· 1 1) (hookeStressField_congr_open hΩ₂ hu₂ hx)
  rw [effectiveElasticModulus_union hdisj hΩ₂.measurableSet (hi₁.congr_fun heq₁.symm
      hΩ₁.measurableSet) (hi₂.congr_fun heq₂.symm hΩ₂.measurableSet), effectiveElasticModulus_def,
    effectiveElasticModulus_def, effectiveElasticModulus_def, effectiveElasticModulus_def,
    setIntegral_congr_fun hΩ₁.measurableSet heq₁, setIntegral_congr_fun hΩ₂.measurableSet heq₂]
end StrongElasticityAndModulus

/-! ### 2. Continuum Variational Consistency -/

section VariationalConsistency

variable {d : ℕ}

/-- Continuum Galerkin linear elasticity bilinear form `a(u, v) = ∫_Ω ⟪σ(u), ∇^s v⟫_F dV`. -/
@[expose] def elasticityGalerkinBilinCont (lam μ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Ω, ⟪hookeStressField lam μ u x, symmGrad v x⟫_ℝ
/-- Definitional unfolding of `LinearElasticity.elasticityGalerkinBilinCont`. -/
theorem elasticityGalerkinBilinCont_def (lam μ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : elasticityGalerkinBilinCont lam μ
    Ω u v = ∫ x in Ω, ⟪hookeStressField lam μ u x, symmGrad v x⟫_ℝ := rfl
private lemma frobenius_inner_hookeStress_symm (lam μ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪hookeStress lam μ A, B⟫_ℝ = ⟪hookeStress lam μ B, A⟫_ℝ := by
  have hone (M : Matrix (Fin d) (Fin d) ℝ) : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), M⟫_ℝ = M.trace := by
    rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
  rw [hookeStress_def, hookeStress_def, inner_add_left, inner_add_left]
  simp_rw [frobenius_inner_smul_left, RCLike.conj_to_real]
  rw [hone A, hone B, real_inner_comm A B]; ring
/-- Symmetry of `LinearElasticity.elasticityGalerkinBilinCont`. -/
theorem elasticityGalerkinBilinCont_symm (lam μ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    elasticityGalerkinBilinCont lam μ Ω u v = elasticityGalerkinBilinCont lam μ Ω v u := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [hookeStressField_def, hookeStressField_def]
  exact frobenius_inner_hookeStress_symm lam μ (symmGrad u x) (symmGrad v x)
private lemma contDiffOn_hookeStressField_one (lam μ : ℝ) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u U) : ContDiffOn ℝ 1 (hookeStressField lam μ u) U := by
  let fromPi : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := Matrix.trace_smul }
  have hpi : ContDiffOn ℝ 1 (fun y i j ↦ symmGrad u y i j) U :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hu
        (mapsTo_univ _ _)).partialDeriv hU (m := 1) (by norm_num) j
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp hu
        (mapsTo_univ _ _)).partialDeriv hU (m := 1) (by norm_num) i
      have hfun : (fun y ↦ symmGrad u y i j) = fun y ↦ (1 / 2 : ℝ) *
          (partialDeriv j (fun z ↦ u z i) y + partialDeriv i (fun z ↦ u z j) y) :=
        funext fun y ↦ symmGrad_apply u y i j
      rw [hfun]; exact contDiffOn_const.mul (h1.add h2)
  have hsymm : ContDiffOn ℝ 1 (symmGrad u) U :=
    fromPi.contDiff.contDiffOn.comp hpi (mapsTo_univ _ _)
  rw [show hookeStressField lam μ u = fun y ↦ (2 * μ) • symmGrad u y +
      (lam * trCLM (symmGrad u y)) • (1 : Matrix (Fin d) (Fin d) ℝ) from
    funext fun y ↦ by rw [hookeStressField_def, hookeStress_def]; rfl]
  exact (hsymm.const_smul (2 * μ)).add (((trCLM.contDiff.contDiffOn.comp hsymm
    (mapsTo_univ _ _)).const_smul lam).smul
      (contDiffOn_const (c := (1 : Matrix (Fin d) (Fin d) ℝ))))

/-- **Continuum Variational Consistency for Linear Elasticity**: any `C²` strong solution `u` of
`IsStrongLinearElasticityOn` on bounded locally-finite-perimeter `Ω` with `∂*Ω ⊆ Γ0 ∪ ΓuBar ∪
Γroll ∪ Γfree` satisfies `elasticityGalerkinBilinCont lam μ Ω u v = 0` against every `C¹` test
`v` with `v = 0` on `Γ0 ∪ ΓuBar` and `⟪v, ν⟫ = 0` on `Γroll`. -/
theorem elasticity_variational_consistency (lam μ uBar : ℝ)
    {Ω U Γ0 ΓuBar Γroll Γfree : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn
    volume ⊤ Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    (hcov : reducedBoundary volume ⊤ Ω ⊆ Γ0 ∪ ΓuBar ∪ Γroll ∪ Γfree) {u v : EuclideanSpace ℝ
    (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ 2 u U) (hsol :
    IsStrongLinearElasticityOn lam μ uBar Ω Γ0 ΓuBar Γroll Γfree u) (hv : ContDiffOn ℝ 1 v U)
    (hvD : ∀ y ∈ Γ0 ∪ ΓuBar, v y = 0)
    (hvRoll : ∀ y ∈ Γroll, ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ = 0) :
    elasticityGalerkinBilinCont lam μ Ω u v = 0 := by
  have hsm : NullMeasurableSet Ω volume := by simpa only [TopologicalSpace.Opens.coe_top,
    Measure.restrict_univ] using hΩ.nullMeasurableSet_restrict
  obtain ⟨hdiv, _, _, _, hroll_tr, hfree⟩ := (isStrongLinearElasticityOn_iff ..).mp hsol
  have hIBP := neg_integral_inner_divMatrix_eq_integral_inner_symmGrad hΩ hΩ_bdd hU hsub
    (contDiffOn_hookeStressField_one lam μ hU hu) hv (fun y _ ↦ isSymm_hookeStressField lam μ u y)
  have hvol : -(∫ x in Ω, ⟪divMatrix (hookeStressField lam μ u) x, v x⟫_ℝ) = 0 := by
    rw [setIntegral_congr_fun₀ hsm (fun x hx ↦ by rw [hdiv x hx, inner_zero_left]),
      integral_zero, neg_zero]
  have hbdy : ∫ y in reducedBoundary volume ⊤ Ω, ⟪(hookeStressField lam μ u y).toEuclideanLin
      (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1] = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rcases hcov hy with ((hy0 | hyu) | hyr) | hyf
    · rw [hvD y (Or.inl hy0), inner_zero_right]
    · rw [hvD y (Or.inr hyu), inner_zero_right]
    · set n := outerNormal volume ⊤ Ω y; set t := (hookeStressField lam μ u y).toEuclideanLin n
      have htan : t = ⟪t, n⟫_ℝ • n := sub_eq_zero.mp (hroll_tr y hyr)
      have hvn : ⟪n, v y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvRoll y hyr
      rw [htan, real_inner_smul_left, hvn, mul_zero]
    · rw [hfree y hyf, inner_zero_left]
  rw [elasticityGalerkinBilinCont_def]; linarith

end VariationalConsistency

/-! ### 3. Lipschitz Regularity of the Unit Square and Galerkin Well-Posedness -/

section UnitSquareAndGalerkin

private lemma stokesUnitSquare_mem_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ stokesUnitSquare ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by
  rw [stokesUnitSquare_def, interior_euclideanBox]; change (∀ i : Fin 2, (0 : EuclideanSpace ℝ
    (Fin 2)) i < x i ∧ x i < (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) i) ↔ _
  simp [Fin.forall_fin_two, and_assoc]

private lemma frontier_stokesUnitSquare_mem_iff (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ frontier stokesUnitSquare ↔ (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) ∧
      (y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1) := by
  have hcl : closure stokesUnitSquare = euclideanBox (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 1] := by
    rw [stokesUnitSquare_def]
    exact closure_interior_euclideanBox fun i ↦ by fin_cases i <;> norm_num
  rw [frontier, show interior stokesUnitSquare = stokesUnitSquare by rw [stokesUnitSquare_def,
    interior_interior], hcl, Set.mem_sdiff, mem_euclideanBox_iff, stokesUnitSquare_mem_iff]
  simp only [Fin.forall_fin_two, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine ⟨fun ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, hnot⟩ ↦ ⟨⟨h0l, h0u, h1l, h1u⟩, ?_⟩,
    fun ⟨⟨h0l, h0u, h1l, h1u⟩, hface⟩ ↦ ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, fun hlt ↦ ?_⟩⟩
  · by_contra hor; push Not at hor; exact hnot ⟨lt_of_le_of_ne h0l (Ne.symm hor.1),
      lt_of_le_of_ne h0u hor.2.1, lt_of_le_of_ne h1l (Ne.symm hor.2.2.1),
      lt_of_le_of_ne h1u hor.2.2.2⟩
  · rcases hface with h | h | h | h <;> linarith
private lemma two_mul_inv_sqrt_two_sq : 2 * (Real.sqrt 2)⁻¹ ^ 2 = 1 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
private def rot45 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[(Real.sqrt 2)⁻¹ * (x 0 - x 1), (Real.sqrt 2)⁻¹ * (x 0 + x 1)]
  invFun y := !₂[(Real.sqrt 2)⁻¹ * (y 0 + y 1), (Real.sqrt 2)⁻¹ * (-y 0 + y 1)]
  left_inv x := by
    ext i; fin_cases i
    · change (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (x 0 - x 1) + (Real.sqrt 2)⁻¹ * (x 0 + x 1)) =
        x 0; linear_combination x 0 * two_mul_inv_sqrt_two_sq
    · change (Real.sqrt 2)⁻¹ * (-((Real.sqrt 2)⁻¹ * (x 0 - x 1)) +
        (Real.sqrt 2)⁻¹ * (x 0 + x 1)) = x 1; linear_combination x 1 * two_mul_inv_sqrt_two_sq
  right_inv y := by
    ext i; fin_cases i
    · change (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (y 0 + y 1) - (Real.sqrt 2)⁻¹ * (-y 0 + y 1)) =
        y 0; linear_combination y 0 * two_mul_inv_sqrt_two_sq
    · change (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (y 0 + y 1) + (Real.sqrt 2)⁻¹ * (-y 0 + y 1)) =
        y 1; linear_combination y 1 * two_mul_inv_sqrt_two_sq
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; change ((Real.sqrt 2)⁻¹ * (x 0 - x 1)) ^ 2 +
      ((Real.sqrt 2)⁻¹ * (x 0 + x 1)) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * two_mul_inv_sqrt_two_sq
private lemma rot45_symm_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : rot45.symm y i =
    if i = 0 then (Real.sqrt 2)⁻¹ * (y 0 + y 1) else (Real.sqrt 2)⁻¹ * (-y 0 + y 1) := by
  fin_cases i <;> rfl
private lemma abs_max_sub_max_le (x₁ y₁ x₂ y₂ : ℝ) :
    |max x₁ y₁ - max x₂ y₂| ≤ max |x₁ - x₂| |y₁ - y₂| := by
  rw [abs_le]; rcases le_total x₁ y₁ with h1 | h1 <;> rcases le_total x₂ y₂ with h2 | h2 <;>
    simp only [max_eq_right, max_eq_left, h1, h2] <;> constructor <;>
    first
    | linarith [neg_abs_le (x₁ - x₂), le_max_left |x₁ - x₂| |y₁ - y₂|]
    | linarith [neg_abs_le (y₁ - y₂), le_max_right |x₁ - x₂| |y₁ - y₂|]
    | linarith [le_abs_self (x₁ - x₂), le_max_left |x₁ - x₂| |y₁ - y₂|]
    | linarith [le_abs_self (y₁ - y₂), le_max_right |x₁ - x₂| |y₁ - y₂|]
private lemma unitSquare_bottomLeft_chart {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ frontier stokesUnitSquare) (hz0 : z 0 ≤ 1 / 2) (hz1 : z 1 ≤ 1 / 2) :
    ∃ C : BoundaryGraphChart 2, C.center = z ∧ C.profile 0 = 0 ∧ (∀ a b :
      EuclideanSpace ℝ (Fin 1), |C.profile a - C.profile b| ≤ 2 * ‖a - b‖) ∧
      C.MatchesCylinder (1 / 32) 2 stokesUnitSquare := by
  rcases (frontier_stokesUnitSquare_mem_iff z).mp hz with ⟨⟨hz0_nn, _, hz1_nn, _⟩, hface⟩
  have hzero : z 0 = 0 ∨ z 1 = 0 := by
    rcases hface with h | h | h | h <;> [exact Or.inl h; linarith; exact Or.inr h; linarith]
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ max (-t 0 - Real.sqrt 2 * z 0)
    (t 0 - Real.sqrt 2 * z 1)
  let C : BoundaryGraphChart 2 := { center := z, rotation := rot45, profile := ψ }
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]; rw [show (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 from rfl, neg_zero, zero_sub,
      zero_sub]; rcases hzero with h | h <;> rw [h, mul_zero, neg_zero]
    · exact max_eq_left (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg 2) hz1_nn))
    · exact max_eq_right (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg 2) hz0_nn))
  have hψlip : ∀ a b : EuclideanSpace ℝ (Fin 1), |ψ a - ψ b| ≤ 2 * ‖a - b‖ := fun a b ↦ by
    have hcoord : |a 0 - b 0| ≤ ‖a - b‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) 0
    have hmax := abs_max_sub_max_le (-a 0 - Real.sqrt 2 * z 0) (a 0 - Real.sqrt 2 * z 1)
      (-b 0 - Real.sqrt 2 * z 0) (b 0 - Real.sqrt 2 * z 1)
    rw [show -a 0 - Real.sqrt 2 * z 0 - (-b 0 - Real.sqrt 2 * z 0) = -(a 0 - b 0) by ring,
      abs_neg, show a 0 - Real.sqrt 2 * z 1 - (b 0 - Real.sqrt 2 * z 1) = a 0 - b 0 by ring,
      max_self] at hmax; dsimp only [ψ]; linarith [norm_nonneg (a - b)]
  have hs_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hs_lt_one : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  have hs_mul_sqrt : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hmatch : C.MatchesCylinder (1 / 32) 2 stokesUnitSquare := by
    rw [BoundaryGraphChart.matchesCylinder_iff]
    have hform0 (y : EuclideanSpace ℝ (Fin 2)) : C.fromCoord y 0 = (Real.sqrt 2)⁻¹ *
        (verticalCoord y - (-tangentialCoord y 0 - Real.sqrt 2 * z 0)) := by
      simp only [BoundaryGraphChart.fromCoord_apply, PiLp.add_apply, C, rot45_symm_apply,
        ↓reduceIte, verticalCoord_apply_of_pos (by norm_num : 0 < 2), tangentialCoord_apply]
      change z 0 + (Real.sqrt 2)⁻¹ * (y 0 + y 1) = (Real.sqrt 2)⁻¹ * (y 1 - (-y 0 -
        Real.sqrt 2 * z 0)); linear_combination -z 0 * hs_mul_sqrt
    have hform1 (y : EuclideanSpace ℝ (Fin 2)) : C.fromCoord y 1 = (Real.sqrt 2)⁻¹ *
        (verticalCoord y - (tangentialCoord y 0 - Real.sqrt 2 * z 1)) := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [BoundaryGraphChart.fromCoord_apply, PiLp.add_apply, C, rot45_symm_apply, h10,
        ↓reduceIte, verticalCoord_apply_of_pos (by norm_num : 0 < 2), tangentialCoord_apply]
      change z 1 + (Real.sqrt 2)⁻¹ * (-y 0 + y 1) = (Real.sqrt 2)⁻¹ * (y 1 - (y 0 -
        Real.sqrt 2 * z 1)); linear_combination -z 1 * hs_mul_sqrt
    have hcoord_lt : ∀ y ∈ boundaryCylinder 2 (1 / 32) 2,
        C.fromCoord y 0 < 1 ∧ C.fromCoord y 1 < 1 := fun y hy ↦ by
      rw [mem_boundaryCylinder] at hy
      have hle0 : |y 0| ≤ ‖tangentialCoord y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (tangentialCoord y) 0
      have hy0 : |y 0| < 1 / 32 := hle0.trans_lt hy.1
      have hy1 : |y 1| < 3 / 16 := by
        have h1 := hy.2; rw [verticalCoord_apply_of_pos (by norm_num)] at h1
        change |y 1| < _ at h1; linarith
      rw [abs_lt] at hy0 hy1
      have hb0 : (Real.sqrt 2)⁻¹ * (y 0 + y 1) < 7 / 32 := by nlinarith [hs_pos, hs_lt_one]
      have hb1 : (Real.sqrt 2)⁻¹ * (-y 0 + y 1) < 7 / 32 := by nlinarith [hs_pos, hs_lt_one]
      rw [show C.fromCoord y 0 = z 0 + (Real.sqrt 2)⁻¹ * (y 0 + y 1) by simp
          [BoundaryGraphChart.fromCoord_apply, C, rot45_symm_apply], show C.fromCoord y 1 = z 1 +
          (Real.sqrt 2)⁻¹ * (-y 0 + y 1) by simp [BoundaryGraphChart.fromCoord_apply, C,
          rot45_symm_apply]]; exact ⟨by linarith, by linarith⟩
    constructor <;> ext y <;> simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
    · refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hy, hlt⟩ ↦ ?_⟩
      · rw [stokesUnitSquare_mem_iff, hform0 y, hform1 y, mul_pos_iff_of_pos_left hs_pos,
          mul_pos_iff_of_pos_left hs_pos] at hx
        exact ⟨hy, max_lt (sub_pos.mp hx.1) (sub_pos.mp hx.2.2.1)⟩
      · obtain ⟨hx0u, hx1u⟩ := hcoord_lt y hy
        exact ⟨(stokesUnitSquare_mem_iff _).mpr ⟨by
          rw [hform0 y, mul_pos_iff_of_pos_left hs_pos]
          exact sub_pos.mpr (lt_of_le_of_lt (le_max_left _ _) hlt), hx0u, by
          rw [hform1 y, mul_pos_iff_of_pos_left hs_pos]
          exact sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) hlt), hx1u⟩, hy⟩
    · refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hy, heq⟩ ↦ ?_⟩
      · rw [frontier_stokesUnitSquare_mem_iff] at hx
        have h0nn : -tangentialCoord y 0 - Real.sqrt 2 * z 0 ≤ verticalCoord y := by
          have h := hx.1.1; rw [hform0 y, mul_nonneg_iff_of_pos_left hs_pos] at h; linarith
        have h1nn : tangentialCoord y 0 - Real.sqrt 2 * z 1 ≤ verticalCoord y := by
          have h := hx.1.2.2.1; rw [hform1 y, mul_nonneg_iff_of_pos_left hs_pos] at h; linarith
        refine ⟨hy, le_antisymm ?_ (max_le h0nn h1nn)⟩; rcases hx.2 with h0 | h0 | h1 | h1
        · rw [hform0 y, mul_eq_zero] at h0
          exact le_trans (by linarith [h0.resolve_left hs_pos.ne']) (le_max_left _ _)
        · linarith [(hcoord_lt y hy).1]
        · rw [hform1 y, mul_eq_zero] at h1
          exact le_trans (by linarith [h1.resolve_left hs_pos.ne']) (le_max_right _ _)
        · linarith [(hcoord_lt y hy).2]
      · obtain ⟨hx0u, hx1u⟩ := hcoord_lt y hy
        have h0nn : 0 ≤ C.fromCoord y 0 := by
          rw [hform0 y]; exact mul_nonneg hs_pos.le (sub_nonneg.mpr (heq ▸ le_max_left _ _))
        have h1nn : 0 ≤ C.fromCoord y 1 := by
          rw [hform1 y]; exact mul_nonneg hs_pos.le (sub_nonneg.mpr (heq ▸ le_max_right _ _))
        refine ⟨(frontier_stokesUnitSquare_mem_iff _).mpr ⟨⟨h0nn, hx0u.le, h1nn, hx1u.le⟩, ?_⟩, hy⟩
        rcases max_choice (-tangentialCoord y 0 - Real.sqrt 2 * z 0)
            (tangentialCoord y 0 - Real.sqrt 2 * z 1) with hmax | hmax
        · left; rw [hform0 y, heq]; dsimp only [C, ψ]; rw [hmax, sub_self, mul_zero]
        · right; right; left; rw [hform1 y, heq]; dsimp only [C, ψ]; rw [hmax, sub_self, mul_zero]
  exact ⟨C, rfl, hψ0, hψlip, hmatch⟩
private def unitSquareReflect (b₀ b₁ : Bool) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let s (b : Bool) : ℝ := if b then -1 else 1
  ({ toFun := fun x ↦ !₂[s b₀ * x 0, s b₁ * x 1], invFun := fun x ↦ !₂[s b₀ * x 0, s b₁ * x 1]
     left_inv := fun x ↦ by ext i; fin_cases i <;> [cases b₀; cases b₁] <;> simp [s]
     right_inv := fun x ↦ by ext i; fin_cases i <;> [cases b₀; cases b₁] <;> simp [s]
     map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
     norm_map' := fun x ↦ by
       rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
         EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
       simp only [Real.norm_eq_abs, sq_abs]; cases b₀ <;> cases b₁ <;> simp [s] } :
     EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ !₂[if b₀ then 1 else 0, if b₁ then 1 else 0])
private lemma unitSquareReflect_apply (b₀ b₁ : Bool) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    unitSquareReflect b₀ b₁ x i = if i = 0 then (if b₀ then 1 - x 0 else x 0) else
      (if b₁ then 1 - x 1 else x 1) := by
  fin_cases i <;> [cases b₀; cases b₁] <;> simp [unitSquareReflect, vadd_eq_add] <;> ring
private lemma unitSquareReflect_image (b₀ b₁ : Bool) :
    unitSquareReflect b₀ b₁ '' stokesUnitSquare = stokesUnitSquare := by
  have hflip (b : Bool) (r : ℝ) : (0 < (if b then 1 - r else r) ∧ (if b then 1 - r else r) < 1) ↔
      0 < r ∧ r < 1 := by
    cases b; · rw [ite_eq_right Bool.false_ne_true]
    · rw [ite_eq_left rfl]; exact ⟨fun h ↦ ⟨by linarith, by linarith⟩,
        fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hmem (x : EuclideanSpace ℝ (Fin 2)) : unitSquareReflect b₀ b₁ x ∈ stokesUnitSquare ↔
      x ∈ stokesUnitSquare := by
    rw [stokesUnitSquare_mem_iff, stokesUnitSquare_mem_iff, unitSquareReflect_apply b₀ b₁ x 0,
      unitSquareReflect_apply b₀ b₁ x 1]; have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h1]; have h0' := hflip b₀ (x 0); have h1' := hflip b₁ (x 1); tauto
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hmem x).mpr hx, fun hy ↦
    ⟨(unitSquareReflect b₀ b₁).symm y, ?_, (unitSquareReflect b₀ b₁).apply_symm_apply y⟩⟩
  rw [← hmem, (unitSquareReflect b₀ b₁).apply_symm_apply]; exact hy
/-- **Lipschitz Boundary Regularity of the Ambient Unit Square**:
`StabilizedStokes.stokesUnitSquare = (0, 1)²` is a bounded Lipschitz domain via rotated 45°
quadrant `BoundaryGraphChart 2` charts with `r₀ = 1 / 32` and `M = 2`. -/
theorem isBoundedLipschitzDomain_unitSquare :
    MeasureTheory.IsBoundedLipschitzDomain StabilizedStokes.stokesUnitSquare := by
  refine isBoundedLipschitzDomain_iff.mpr ⟨by rw [stokesUnitSquare_def]; exact
    (isCompact_euclideanBox _ _).isBounded.subset interior_subset, 1 / 32, 2,
    hasLipschitzBoundary_iff.mpr ⟨by norm_num, by norm_num, by norm_num,
      by rw [stokesUnitSquare_def]; exact isOpen_interior, fun z hz ↦ ?_⟩⟩
  let b₀ := decide (1 / 2 < z 0); let b₁ := decide (1 / 2 < z 1)
  let T := unitSquareReflect b₀ b₁; let w := T.symm z
  have hT_img : T '' stokesUnitSquare = stokesUnitSquare := unitSquareReflect_image b₀ b₁
  have hT_fr : T '' frontier stokesUnitSquare = frontier stokesUnitSquare := by
    rw [← T.coe_toHomeomorph, T.toHomeomorph.image_frontier, T.coe_toHomeomorph, hT_img]
  have hw_fr : w ∈ frontier stokesUnitSquare := by
    rcases (hT_fr.symm ▸ hz : z ∈ T '' frontier stokesUnitSquare) with ⟨y, hy, hyz⟩
    have hyw : y = w := (T.symm_apply_eq.mpr hyz.symm).symm; exact hyw ▸ hy
  have hTw : T w = z := T.apply_symm_apply z
  have hw0 : w 0 ≤ 1 / 2 := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hTw
    rw [unitSquareReflect_apply b₀ b₁ w 0] at h0; by_cases hgt : 1 / 2 < z 0
    · simp [decide_eq_true hgt, b₀] at h0; linarith
    · simp [decide_eq_false hgt, b₀] at h0; linarith
  have hw1 : w 1 ≤ 1 / 2 := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hTw
    rw [unitSquareReflect_apply b₀ b₁ w 1] at h1; have h10 : (1 : Fin 2) ≠ 0 := by decide
    by_cases hgt : 1 / 2 < z 1
    · simp [decide_eq_true hgt, b₁, h10] at h1; linarith
    · simp [decide_eq_false hgt, b₁, h10] at h1; linarith
  obtain ⟨C, hcent, h0, hlip, hmatch⟩ := unitSquare_bottomLeft_chart hw_fr hw0 hw1
  let C' : BoundaryGraphChart 2 :=
    { center := z, rotation := T.linearIsometryEquiv.symm.trans C.rotation, profile := C.profile }
  have himg (S : Set (EuclideanSpace ℝ (Fin 2))) : C'.toCoord '' (T '' S) = C.toCoord '' S := by
    rw [image_image]; refine image_congr fun x _ ↦ ?_
    rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, hcent]
    change C.rotation (T.linearIsometryEquiv.symm (T x -ᵥ z)) = C.rotation (x -ᵥ w)
    rw [← hTw, ← T.map_vsub x w, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨C', rfl, h0, hlip, ?_⟩; rw [BoundaryGraphChart.matchesCylinder_iff]
  have hmatch' := BoundaryGraphChart.matchesCylinder_iff.mp hmatch
  exact ⟨by have h := hmatch'.1; rwa [← himg stokesUnitSquare, hT_img] at h,
    by have h := hmatch'.2; rwa [← himg (frontier stokesUnitSquare), hT_fr] at h⟩
/-- The unit square `StabilizedStokes.stokesUnitSquare` wrapped as an `Opens`. -/
@[expose] def unitSquareOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨stokesUnitSquare, by rw [stokesUnitSquare_def]; exact isOpen_interior⟩
/-- Definitional unfolding of `LinearElasticity.unitSquareOpens`. -/
theorem unitSquareOpens_def :
    (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) = stokesUnitSquare := rfl
/-- The bottom clamping boundary `[0, 1] × {0}` of `stokesUnitSquare`. -/
@[expose]
def unitSquareBottomSide : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ y 1 = 0}
/-- Definitional unfolding of `LinearElasticity.unitSquareBottomSide`. -/
theorem unitSquareBottomSide_def :
    unitSquareBottomSide = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ y 1 = 0} := rfl
/-- Membership characterization for `LinearElasticity.unitSquareBottomSide`. -/
@[simp, grind =]
theorem mem_unitSquareBottomSide_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ unitSquareBottomSide ↔ 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ y 1 = 0 := Iff.rfl
/-- `unitSquareBottomSide` is measurable. -/
theorem measurableSet_unitSquareBottomSide : MeasurableSet unitSquareBottomSide := by
  rw [show unitSquareBottomSide = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} ∩ {y | y 0 ≤ 1} ∩
      {y | y 1 = 0} by ext y; simp [and_assoc]]
  exact ((measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable).inter
    (measurableSet_le (PiLp.continuous_apply 2 _ 0).measurable measurable_const)).inter
    (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 1).measurable measurable_const)
/-- `unitSquareBottomSide` is contained in `frontier stokesUnitSquare`. -/
theorem unitSquareBottomSide_subset_frontier :
    unitSquareBottomSide ⊆ frontier stokesUnitSquare := fun y hy ↦ by
  rw [mem_unitSquareBottomSide_iff] at hy; exact (frontier_stokesUnitSquare_mem_iff y).mpr
    ⟨⟨hy.1, hy.2.1, hy.2.2.ge, by linarith⟩, Or.inr (Or.inr (Or.inl hy.2.2))⟩
/-- `unitSquareBottomSide` has strictly positive 1D Euclidean Hausdorff surface measure on
`frontier stokesUnitSquare`. -/
theorem euclideanSurfaceMeasure_unitSquareBottomSide_pos :
    0 < TauCeti.PDE.euclideanSurfaceMeasure stokesUnitSquare unitSquareBottomSide := by
  rw [euclideanSurfaceMeasure_apply stokesUnitSquare measurableSet_unitSquareBottomSide,
    inter_eq_left.mpr unitSquareBottomSide_subset_frontier]
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  let B := ball c (1 / 2)
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun y' ↦ @euclideanSplitJoin 2 y' 0
  have hf_sub : f '' B ⊆ unitSquareBottomSide := by
    rintro _ ⟨y', hy', rfl⟩; rw [mem_ball, dist_eq_norm] at hy'
    have hle : |y' 0 - c 0| ≤ ‖y' - c‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y' - c) 0
    change |y' 0 - 1 / 2| ≤ ‖y' - c‖ at hle
    have h0 : |y' 0 - 1 / 2| < 1 / 2 := hle.trans_lt hy'
    rw [abs_lt] at h0; rw [mem_unitSquareBottomSide_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [f] <;>
      linarith
  have hpos_he : 0 < (μHE[1] : Measure (EuclideanSpace ℝ (Fin 1))) B := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1]
    exact measure_ball_pos volume c (by norm_num)
  have hme : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (f '' B) = (μHE[1] :
      Measure (EuclideanSpace ℝ (Fin 1))) B :=
    (isometry_euclideanSplitJoin_zero (n := 2)).euclideanHausdorffMeasure_image B
  exact hpos_he.trans_le (hme ▸ measure_mono hf_sub)
/-- The unit square `StabilizedStokes.stokesUnitSquare` is connected. -/
theorem isConnected_unitSquare : IsConnected stokesUnitSquare := by
  have hconv : Convex ℝ stokesUnitSquare := fun x hx y hy u v hu hv huv ↦ by
    rw [stokesUnitSquare_mem_iff] at hx hy ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      · by_cases hu0 : u = 0
        · subst hu0; rw [show v = 1 by linarith, zero_mul, one_mul, zero_add]
          linarith [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
        · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
          nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
  exact hconv.isConnected ⟨!₂[1 / 2, 1 / 2], (stokesUnitSquare_mem_iff _).mpr (by norm_num)⟩
section GalerkinInstantiations
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
/-- Coercivity of `TauCeti.PDE.clampedElasticBilin` for `λ = 1 / 2` and `μ = 1 / 2`. -/
theorem isCoercive_clampedElasticBilin_paperParams (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain
    (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD) (hΓD_sub : ΓD ⊆ frontier
    (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hΓD_pos : 0 < euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) : IsCoercive (clampedElasticBilin hd hΩ ΓD
    (1 / 2) (1 / 2)) :=
  isCoercive_clampedElasticBilin hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos (by norm_num) (by positivity)
/-- Homogeneous mixed-boundary Navier–Lamé well-posedness for `λ = 1 / 2`, `μ = 1 / 2`. -/
theorem existsUnique_weakMixedLame_homogeneous_paperParams (hd : 0 < d) (hΩ :
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hconn : IsConnected (Ω :
    Set (EuclideanSpace ℝ (Fin d)))) {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas :
    MeasurableSet ΓD) (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hΓD_pos :
    0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD),
      (∃! u : MixedDirichletH1Vec hd hΩ ΓD, ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
        clampedElasticBilin hd hΩ ΓD (1 / 2) (1 / 2) u v = ℓ v) ∧
      ∀ u : MixedDirichletH1Vec hd hΩ ΓD, (∀ v : MixedDirichletH1Vec hd hΩ ΓD,
        clampedElasticBilin hd hΩ ΓD (1 / 2) (1 / 2) u v = ℓ v) → ‖u‖ ≤ C * ‖ℓ‖ :=
  existsUnique_weakMixedLame_homogeneous hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
    (μ := 1 / 2) (lam := 1 / 2) (by norm_num) (by positivity)
/-- Inhomogeneous mixed-boundary Navier–Lamé well-posedness for `λ = 1 / 2`, `μ = 1 / 2`. -/
theorem existsUnique_weakMixedLame_inhomogeneous_paperParams (hd : 0 < d) (hΩ :
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hconn : IsConnected (Ω :
    Set (EuclideanSpace ℝ (Fin d)))) {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas :
    MeasurableSet ΓD) (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hΓD_pos :
    0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d)))))) (U_D : SobolevH1Vec Ω)
        (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)),
        (∃! u : SobolevH1Vec Ω, IsWeakMixedLameSolution hd hΩ ΓD (1 / 2) (1 / 2) f U_D G_N u) ∧
        ∀ u : SobolevH1Vec Ω, IsWeakMixedLameSolution hd hΩ ΓD (1 / 2) (1 / 2) f U_D G_N u →
          ‖u‖ ≤ C * (‖f‖ + ‖U_D‖ + ‖G_N‖) := by
  obtain ⟨C, hC, hmain⟩ := existsUnique_weakMixedLame_inhomogeneous hd hΩ hconn hΓD_meas hΓD_sub
    hΓD_pos (μ := 1 / 2) (lam := 1 / 2) (by norm_num) (by positivity)
  refine ⟨C, hC, fun f U_D G_N ↦ ?_⟩; obtain ⟨hu, hstab⟩ := hmain f U_D G_N
  refine ⟨by simpa only [isWeakMixedLameSolution_iff] using hu, fun u hsol ↦ ?_⟩
  rcases (isWeakMixedLameSolution_iff ..).mp hsol with ⟨hdir, hpde⟩; exact hstab u hdir hpde
private lemma galerkin_of_coercive {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (hSymm : ∀ x y : V, B x y = B y x)
    (W : Submodule ℝ V) [CompleteSpace W] :
    ∃ α : ℝ, 0 < α ∧ ∀ ℓ : StrongDual ℝ V,
      let u_h := IsCoercive.galerkinSolution hB W ℓ
      (∀ w ∈ W, B u_h.1 w = ℓ w) ∧
      (∀ w ∈ W, B.dirichletEnergy ℓ w = B.dirichletEnergy ℓ u_h.1 ↔ w = u_h.1) ∧
      ∀ u : V, (∀ v : V, B u v = ℓ v) →
        ∀ w ∈ W, ‖u - u_h.1‖ ≤ Real.sqrt (‖B‖ / α) * ‖u - w‖ := by
  obtain ⟨α, hα, hcoer⟩ := id hB
  have hcoer_sq : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v := fun v ↦ by
    have hv := hcoer v; linarith [show α * ‖v‖ ^ 2 = α * ‖v‖ * ‖v‖ by ring]
  refine ⟨α, hα, fun ℓ ↦ ⟨fun w hw ↦ IsCoercive.apply_galerkinSolution_eq hB W ℓ hw,
    fun w hw ↦ IsCoercive.dirichletEnergy_eq_galerkinSolution_iff hB W hSymm ℓ hw,
    fun u hu w hw ↦ ?_⟩⟩
  rw [IsCoercive.eq_galerkinProjector hB W (u := u) (IsCoercive.galerkinSolution hB W ℓ).2
    fun v hv ↦ by rw [IsCoercive.apply_galerkinSolution_eq hB W ℓ hv, hu v]]
  exact IsCoercive.norm_sub_galerkinProjector_le_sqrt hB W hSymm hα hcoer_sq u hw
/-- **Galerkin Well-Posedness, Ritz Energy Characterization, and Symmetric Céa Quasi-Optimality**
on any complete conforming subspace `W₀h ≤ MixedDirichletH1Vec hd hΩ ΓD`. -/
theorem elasticityGalerkin_conforming_wellPosed (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain
    (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) {μ lam : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (W₀h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)) [CompleteSpace W₀h] :
    let B := clampedElasticBilin hd hΩ ΓD μ lam
    ∃ α : ℝ, 0 < α ∧ ∀ ℓ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD),
      let hB := isCoercive_clampedElasticBilin hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hμ hbulk
      let u_h := IsCoercive.galerkinSolution hB W₀h ℓ
      (∀ w ∈ W₀h, B u_h.1 w = ℓ w) ∧
      (∀ w ∈ W₀h, B.dirichletEnergy ℓ w = B.dirichletEnergy ℓ u_h.1 ↔ w = u_h.1) ∧
      ∀ u : MixedDirichletH1Vec hd hΩ ΓD, (∀ v : MixedDirichletH1Vec hd hΩ ΓD, B u v = ℓ v) →
        ∀ w ∈ W₀h, ‖u - u_h.1‖ ≤ Real.sqrt (‖B‖ / α) * ‖u - w‖ :=
  galerkin_of_coercive (isCoercive_clampedElasticBilin hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hμ
    hbulk) (clampedElasticBilin_symm hd hΩ ΓD μ lam) W₀h
private lemma galerkin_lifted_of_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : IsCoercive (B.bilinearComp V.subtypeL V.subtypeL))
    (W₀h : Submodule ℝ V) [CompleteSpace W₀h] (U_D : E) :
    ∃! u_h : E, (∃ w_h ∈ W₀h, u_h = U_D + (w_h : E)) ∧ ∀ w ∈ W₀h, B u_h (w : E) = 0 := by
  let ℓ_D : StrongDual ℝ V := -((B U_D).comp V.subtypeL)
  obtain ⟨u₀, ⟨hu₀_mem, hu₀_eq⟩, hu₀_uniq⟩ := IsCoercive.existsUnique_mem_forall_eq hB W₀h ℓ_D
  refine ⟨U_D + (u₀ : E), ⟨⟨u₀, hu₀_mem, rfl⟩, fun w hw ↦ ?_⟩,
    fun u' ⟨⟨w', hw', hu'⟩, hu'_eq⟩ ↦ ?_⟩
  · have h1 := hu₀_eq w hw
    simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply, ℓ_D, neg_apply,
      ContinuousLinearMap.comp_apply] at h1; rw [map_add, add_apply, h1, add_neg_cancel]
  · have hw'_eq : w' = u₀ := hu₀_uniq w' ⟨hw', fun w hw ↦ by
      simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply, ℓ_D, neg_apply,
        ContinuousLinearMap.comp_apply]
      have h0 := hu'_eq w hw; rw [hu', map_add, add_apply] at h0
      exact eq_neg_of_add_eq_zero_right h0⟩; rw [hu', hw'_eq]
/-- **Lifted Affine Galerkin Variational Equation**: on a connected bounded Lipschitz domain `Ω`
whose Dirichlet boundary `ΓD ⊆ frontier Ω` has positive surface measure, for `0 < μ`,
`0 < 2 * μ + d * lam`, any Dirichlet lift `U_D : SobolevH1Vec Ω`, and any complete conforming
subspace `W₀h ≤ MixedDirichletH1Vec hd hΩ ΓD`, there exists a unique `u_h` in the affine space
`U_D + W₀h` satisfying `∀ w ∈ W₀h, isotropicElasticBilin μ lam u_h w = 0`. -/
theorem elasticityGalerkin_lifted_conforming_eq (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain
    (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) {μ lam : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (W₀h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)) [CompleteSpace W₀h] (U_D : SobolevH1Vec Ω) :
    ∃! u_h : SobolevH1Vec Ω, (∃ w_h ∈ W₀h, u_h = U_D + (w_h : SobolevH1Vec Ω)) ∧
      ∀ w ∈ W₀h, isotropicElasticBilin μ lam u_h (w : SobolevH1Vec Ω) = 0 :=
  galerkin_lifted_of_coercive (mixedDirichletSubmodule hd hΩ ΓD)
    (isotropicElasticBilin (Ω := Ω) μ lam)
    (by
      simpa only [clampedElasticBilin_def] using
        isCoercive_clampedElasticBilin hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hμ hbulk) W₀h U_D

end GalerkinInstantiations

/-- Coercivity of `clampedElasticBilin` on `unitSquareOpens` along `unitSquareBottomSide`
for `λ = μ = 1 / 2`. -/
theorem isCoercive_clampedElasticBilin_unitSquare : IsCoercive (clampedElasticBilin
    (Ω := unitSquareOpens) Nat.zero_lt_two isBoundedLipschitzDomain_unitSquare
    unitSquareBottomSide (1 / 2) (1 / 2)) :=
  isCoercive_clampedElasticBilin_paperParams Nat.zero_lt_two isBoundedLipschitzDomain_unitSquare
    isConnected_unitSquare measurableSet_unitSquareBottomSide unitSquareBottomSide_subset_frontier
    euclideanSurfaceMeasure_unitSquareBottomSide_pos
/-- Homogeneous mixed-boundary Navier–Lamé solvability on `unitSquareOpens` along
`unitSquareBottomSide` for `λ = μ = 1 / 2`. -/
theorem existsUnique_weakMixedLame_homogeneous_unitSquare : ∃ C : ℝ, 0 < C ∧ ∀ ℓ : StrongDual ℝ
    (MixedDirichletH1Vec (Ω := unitSquareOpens) Nat.zero_lt_two isBoundedLipschitzDomain_unitSquare
      unitSquareBottomSide), (∃! u : MixedDirichletH1Vec (Ω := unitSquareOpens) Nat.zero_lt_two
      isBoundedLipschitzDomain_unitSquare unitSquareBottomSide, ∀ v : MixedDirichletH1Vec
      (Ω := unitSquareOpens) Nat.zero_lt_two isBoundedLipschitzDomain_unitSquare
      unitSquareBottomSide, clampedElasticBilin (Ω := unitSquareOpens) Nat.zero_lt_two
      isBoundedLipschitzDomain_unitSquare unitSquareBottomSide (1 / 2) (1 / 2) u v = ℓ v) ∧
      ∀ u : MixedDirichletH1Vec (Ω := unitSquareOpens) Nat.zero_lt_two
      isBoundedLipschitzDomain_unitSquare unitSquareBottomSide, (∀ v : MixedDirichletH1Vec
      (Ω := unitSquareOpens) Nat.zero_lt_two isBoundedLipschitzDomain_unitSquare
      unitSquareBottomSide, clampedElasticBilin (Ω := unitSquareOpens) Nat.zero_lt_two
      isBoundedLipschitzDomain_unitSquare unitSquareBottomSide (1 / 2) (1 / 2) u v = ℓ v) →
      ‖u‖ ≤ C * ‖ℓ‖ :=
  existsUnique_weakMixedLame_homogeneous_paperParams Nat.zero_lt_two
    isBoundedLipschitzDomain_unitSquare isConnected_unitSquare measurableSet_unitSquareBottomSide
    unitSquareBottomSide_subset_frontier euclideanSurfaceMeasure_unitSquareBottomSide_pos
/-- Inhomogeneous mixed-boundary Navier–Lamé solvability on `unitSquareOpens` along
`unitSquareBottomSide` for `λ = μ = 1 / 2`. -/
theorem existsUnique_weakMixedLame_inhomogeneous_unitSquare : ∃ C : ℝ, 0 < C ∧ ∀ (f : PiLp 2
    (fun _ : Fin 2 ↦ Lp ℝ 2 (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))))))
    (U_D : SobolevH1Vec unitSquareOpens) (G_N : StrongDual ℝ (MixedDirichletH1Vec
      (Ω := unitSquareOpens) Nat.zero_lt_two isBoundedLipschitzDomain_unitSquare
      unitSquareBottomSide)), (∃! u : SobolevH1Vec unitSquareOpens, IsWeakMixedLameSolution
      (Ω := unitSquareOpens) Nat.zero_lt_two isBoundedLipschitzDomain_unitSquare
      unitSquareBottomSide (1 / 2) (1 / 2) f U_D G_N u) ∧ ∀ u : SobolevH1Vec unitSquareOpens,
      IsWeakMixedLameSolution (Ω := unitSquareOpens) Nat.zero_lt_two
      isBoundedLipschitzDomain_unitSquare unitSquareBottomSide (1 / 2) (1 / 2) f U_D G_N u →
      ‖u‖ ≤ C * (‖f‖ + ‖U_D‖ + ‖G_N‖) :=
  existsUnique_weakMixedLame_inhomogeneous_paperParams Nat.zero_lt_two
    isBoundedLipschitzDomain_unitSquare isConnected_unitSquare measurableSet_unitSquareBottomSide
    unitSquareBottomSide_subset_frontier euclideanSurfaceMeasure_unitSquareBottomSide_pos
/-- Galerkin well-posedness, Ritz minimization, and symmetric Céa quasi-optimality on any
complete conforming subspace of `H¹_{bottom}(unitSquare)`. -/
theorem elasticityGalerkin_unitSquare_wellPosed (W₀h : Submodule ℝ (MixedDirichletH1Vec
    (Ω := unitSquareOpens) Nat.zero_lt_two isBoundedLipschitzDomain_unitSquare
    unitSquareBottomSide)) [CompleteSpace W₀h] :
    let B := clampedElasticBilin (Ω := unitSquareOpens) Nat.zero_lt_two
      isBoundedLipschitzDomain_unitSquare unitSquareBottomSide (1 / 2) (1 / 2)
    ∃ α : ℝ, 0 < α ∧ ∀ ℓ : StrongDual ℝ (MixedDirichletH1Vec (Ω := unitSquareOpens) Nat.zero_lt_two
        isBoundedLipschitzDomain_unitSquare unitSquareBottomSide),
      let hB := isCoercive_clampedElasticBilin (Ω := unitSquareOpens) Nat.zero_lt_two
        isBoundedLipschitzDomain_unitSquare isConnected_unitSquare
        measurableSet_unitSquareBottomSide unitSquareBottomSide_subset_frontier
        euclideanSurfaceMeasure_unitSquareBottomSide_pos (μ := 1 / 2) (lam := 1 / 2)
        (by norm_num) (by norm_num)
      let u_h := IsCoercive.galerkinSolution hB W₀h ℓ
      (∀ w ∈ W₀h, B u_h.1 w = ℓ w) ∧
      (∀ w ∈ W₀h, B.dirichletEnergy ℓ w = B.dirichletEnergy ℓ u_h.1 ↔ w = u_h.1) ∧ ∀ u :
      MixedDirichletH1Vec (Ω := unitSquareOpens) Nat.zero_lt_two isBoundedLipschitzDomain_unitSquare
      unitSquareBottomSide, (∀ v : MixedDirichletH1Vec (Ω := unitSquareOpens) Nat.zero_lt_two
      isBoundedLipschitzDomain_unitSquare unitSquareBottomSide, B u v = ℓ v) →
      ∀ w ∈ W₀h, ‖u - u_h.1‖ ≤ Real.sqrt (‖B‖ / α) * ‖u - w‖ :=
  elasticityGalerkin_conforming_wellPosed Nat.zero_lt_two isBoundedLipschitzDomain_unitSquare
    isConnected_unitSquare measurableSet_unitSquareBottomSide unitSquareBottomSide_subset_frontier
    euclideanSurfaceMeasure_unitSquareBottomSide_pos (by norm_num) (by norm_num) W₀h

end UnitSquareAndGalerkin
/-! ### 4. Uniaxial Extension Benchmark and Disconnected-Component Zero-Stress Theorem -/
section UniaxialAndDisconnected
/-- Open axis-aligned rectangular box `BSpline.openBox a.ofLp b.ofLp` in `ℝ^d`. -/
def openBox {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  BSpline.openBox a.ofLp b.ofLp
/-- Definitional unfolding of `LinearElasticity.openBox`. -/
theorem openBox_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    openBox a b = interior (euclideanBox a b) := by
  ext x; simp [openBox, BSpline.mem_openBox, interior_euclideanBox]
/-- Membership characterization for `LinearElasticity.openBox`. -/
@[simp, grind =]
theorem mem_openBox_iff {d : ℕ} {a b x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openBox a b ↔ ∀ i, a i < x i ∧ x i < b i := by rw [openBox_def, interior_euclideanBox]; rfl
private lemma isOpen_openBox {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) : IsOpen (openBox a b) :=
  by rw [openBox_def]; exact isOpen_interior
private lemma isBounded_openBox {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    Bornology.IsBounded (openBox a b) :=
  by rw [openBox_def]; exact (isCompact_euclideanBox a b).isBounded.subset interior_subset
private lemma hasLocallyFinitePerimeterOn_openBox {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    HasLocallyFinitePerimeterOn volume ⊤ (openBox a b) :=
  by rw [openBox_def]; exact hasLocallyFinitePerimeterOn_interior_euclideanBox a b
private lemma closure_openBox {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i) :
    closure (openBox a b) = euclideanBox a b :=
  by rw [openBox_def]; exact closure_interior_euclideanBox hab
private lemma volume_real_openBox_fin2 {a b : EuclideanSpace ℝ (Fin 2)} (ha0 : a 0 ≤ b 0)
    (ha1 : a 1 ≤ b 1) : volume.real (openBox a b) = (b 0 - a 0) * (b 1 - a 1) := by
  have hpre : openBox a b = WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin 2 ↦ Ioo (a i) (b i)) := by
    ext x; rw [mem_openBox_iff]
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_Ioo]
  rw [measureReal_def, hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo,
    Fin.prod_univ_two, ENNReal.toReal_mul]; simp [sub_nonneg.mpr ha0, sub_nonneg.mpr ha1]
private lemma norm_single_fin2 (i : Fin 2) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [show EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.basisFun (Fin 2) ℝ i from by
    ext j; simp [EuclideanSpace.basisFun_apply]]
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i
private lemma outerNormal_openBox_eq {a b y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ reducedBoundary volume ⊤ (openBox a b)) :
    (y 0 = a 0 → outerNormal volume ⊤ (openBox a b) y = -EuclideanSpace.single 0 1) ∧
    (y 0 = b 0 → outerNormal volume ⊤ (openBox a b) y = EuclideanSpace.single 0 1) ∧
    (y 1 = a 1 → outerNormal volume ⊤ (openBox a b) y = -EuclideanSpace.single 1 1) ∧
    (y 1 = b 1 → outerNormal volume ⊤ (openBox a b) y = EuclideanSpace.single 1 1) := by
  have hlo (i : Fin 2) (hyi : y i = a i) :
      outerNormal volume ⊤ (openBox a b) y = -EuclideanSpace.single i 1 := by
    refine outerNormal_eq_of_forall_inner_lt (by norm_num) hy (by rw [norm_neg, norm_single_fin2])
      fun x hx ↦ ?_
    rw [inner_neg_right, EuclideanSpace.inner_single_right, PiLp.sub_apply, hyi]
    simp only [conj_trivial, one_mul, neg_lt_zero, sub_pos]; exact (mem_openBox_iff.mp hx i).1
  have hhi (i : Fin 2) (hyi : y i = b i) :
      outerNormal volume ⊤ (openBox a b) y = EuclideanSpace.single i 1 := by
    refine outerNormal_eq_of_forall_inner_lt (by norm_num) hy (norm_single_fin2 i) fun x hx ↦ ?_
    rw [EuclideanSpace.inner_single_right, PiLp.sub_apply, hyi]
    simp only [conj_trivial, one_mul, sub_neg]; exact (mem_openBox_iff.mp hx i).2
  exact ⟨hlo 0, hhi 0, hlo 1, hhi 1⟩
/-- Linear uniaxial extension displacement field `u(x) = (uBar * x₁ / L) e₁` on `ℝ²`. -/
@[expose] def uniaxialExtensionDisp (L uBar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (uBar * x 1 / L) • EuclideanSpace.single 1 1
/-- Definitional unfolding of `LinearElasticity.uniaxialExtensionDisp`. -/
theorem uniaxialExtensionDisp_def (L uBar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    uniaxialExtensionDisp L uBar x = (uBar * x 1 / L) • EuclideanSpace.single 1 1 := rfl
/-- Coordinate evaluation of `LinearElasticity.uniaxialExtensionDisp`. -/
@[simp, grind =]
theorem uniaxialExtensionDisp_apply (L uBar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    uniaxialExtensionDisp L uBar x i = if i = 1 then uBar * x 1 / L else 0 := by
  fin_cases i <;> simp [uniaxialExtensionDisp_def]
/-- Exact constant Hooke stress tensor of `uniaxialExtensionDisp L uBar`:
`diag(λ uBar / L, (λ + 2 μ) uBar / L)`. -/
theorem hookeStressField_uniaxialExtensionDisp (lam μ L uBar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hookeStressField lam μ (uniaxialExtensionDisp L uBar) x =
      Matrix.diagonal ![lam * uBar / L, (lam + 2 * μ) * uBar / L] := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hu0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ uniaxialExtensionDisp L uBar y 0) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp
  have hf0 (z) : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ uniaxialExtensionDisp L uBar y 0) z =
      0 := by rw [hu0]; exact (hasFDerivAt_const (0 : ℝ) z).fderiv
  have hf1 (z) : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ uniaxialExtensionDisp L uBar y 1) z =
      (uBar / L) • p1 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ uniaxialExtensionDisp L uBar y 1) =
        fun y ↦ (uBar / L) * p1 y := funext fun y ↦ by
      simp only [uniaxialExtensionDisp_apply, ↓reduceIte, p1]; change _ = (uBar / L) * y 1; ring
    rw [hfun]; exact (p1.hasFDerivAt.const_smul (uBar / L)).fderiv
  have hp0 : p1 (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by simp [p1]
  have hp1 : p1 (EuclideanSpace.single 1 (1 : ℝ)) = 1 := by simp [p1]
  have hdiv : spatialDiv (uniaxialExtensionDisp L uBar) x = uBar / L := by
    rw [spatialDiv_apply, Fin.sum_univ_two, partialDeriv_apply, hf0, partialDeriv_apply, hf1]
    simp [p1]
  ext i j; rw [hookeStressField_apply, symmGrad_apply, hdiv]
  fin_cases i <;> fin_cases j <;> dsimp <;> simp only [partialDeriv_apply, hf0, hf1, hp0, hp1,
    zero_apply, smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.mk.injEq,
    ↓reduceIte, zero_ne_one, one_ne_zero] <;> ring
private lemma divMatrix_const {d : ℕ} {σ₀ : Matrix (Fin d) (Fin d) ℝ}
    (x : EuclideanSpace ℝ (Fin d)) : divMatrix (fun _ ↦ σ₀) x = 0 := by
  ext i; rw [divMatrix_apply, PiLp.zero_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
    rw [partialDeriv_apply, (hasFDerivAt_const (σ₀ i j) x).fderiv, zero_apply]
private lemma uniaxialExtensionDisp_on_openBox_isStrong {lam μ L uBar : ℝ} (hL : 0 < L)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha1_eq : a 1 = 0) (hb1_eq : b 1 = L) :
    let Ω := openBox a b; let R := reducedBoundary volume ⊤ Ω
    IsStrongLinearElasticityOn lam μ uBar Ω (R ∩ {y | y 1 = a 1}) (R ∩ {y | y 1 = b 1})
      (R ∩ {y | y 0 = a 0 ∨ y 0 = b 0}) ∅ (uniaxialExtensionDisp L uBar) := by
  intro Ω R
  have hσ_const : hookeStressField lam μ (uniaxialExtensionDisp L uBar) = fun _ ↦ Matrix.diagonal
      ![lam * uBar / L, (lam + 2 * μ) * uBar / L] :=
    funext (hookeStressField_uniaxialExtensionDisp lam μ L uBar)
  rw [isStrongLinearElasticityOn_iff]
  refine ⟨fun x _ ↦ by rw [hσ_const, divMatrix_const], fun y hy ↦ by ext i; fin_cases i <;> simp
      [hy.2.trans ha1_eq], fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun _ h ↦ False.elim h⟩
  · rw [(outerNormal_openBox_eq hy.1).2.2.2 hy.2]; ext i; fin_cases i <;> dsimp; · simp
    · rw [uniaxialExtensionDisp_apply, ite_eq_left rfl, Pi.single_eq_same, mul_one,
        hy.2.trans hb1_eq]; field_simp [hL.ne']
  · rcases hy.2 with hy0 | hy0
    · rw [(outerNormal_openBox_eq hy.1).1 hy0, inner_neg_right, real_inner_comm]
      simp [EuclideanSpace.inner_single_left]
    · rw [(outerNormal_openBox_eq hy.1).2.1 hy0, real_inner_comm]
      simp [EuclideanSpace.inner_single_left]
  · have hmul (v : EuclideanSpace ℝ (Fin 2)) (hv : v = EuclideanSpace.single 0 1 ∨ v =
        -EuclideanSpace.single 0 1) : (hookeStressField lam μ (uniaxialExtensionDisp L uBar)
        y).toEuclideanLin v - ⟪(hookeStressField lam μ (uniaxialExtensionDisp L uBar)
        y).toEuclideanLin v, v⟫_ℝ • v = 0 := by
      rw [hσ_const]; rcases hv with rfl | rfl <;> ext i <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct]
    rcases hy.2 with hy0 | hy0
    · rw [(outerNormal_openBox_eq hy.1).1 hy0]; exact hmul _ (Or.inr rfl)
    · rw [(outerNormal_openBox_eq hy.1).2.1 hy0]; exact hmul _ (Or.inl rfl)
/-- **Exact Uniaxial Extension Strong Solution** on `openBox 0 !₂[L, L]` (`0 < L`). -/
theorem uniaxialExtensionDisp_isStrongLinearElasticityOn (lam μ : ℝ) {L uBar : ℝ} (hL : 0 < L) :
    let Ω := openBox (0 : EuclideanSpace ℝ (Fin 2)) !₂[L, L]; let R := reducedBoundary volume ⊤ Ω
    IsStrongLinearElasticityOn lam μ uBar Ω (R ∩ {y | y 1 = 0}) (R ∩ {y | y 1 = L})
      (R ∩ {y | y 0 = 0 ∨ y 0 = L}) ∅ (uniaxialExtensionDisp L uBar) :=
  uniaxialExtensionDisp_on_openBox_isStrong hL rfl rfl
/-- Exact effective elastic modulus of `uniaxialExtensionDisp L uBar` on `openBox a b`. -/
theorem effectiveElasticModulus_uniaxialExtensionDisp_openBox (lam μ : ℝ) {L uBar vImg : ℝ}
    (hL : L ≠ 0) (huBar : uBar ≠ 0) (hvImg : vImg ≠ 0) {a b : EuclideanSpace ℝ (Fin 2)}
    (ha0 : a 0 ≤ b 0) (ha1 : a 1 ≤ b 1) :
    effectiveElasticModulus lam μ L uBar vImg (openBox a b) (uniaxialExtensionDisp L uBar) =
      (lam + 2 * μ) * ((b 0 - a 0) * (b 1 - a 1)) / vImg := by
  have hpt : ∀ x, hookeStressField lam μ (uniaxialExtensionDisp L uBar) x 1 1 =
      (lam + 2 * μ) * uBar / L := fun x ↦ by rw [hookeStressField_uniaxialExtensionDisp]; simp
  rw [effectiveElasticModulus_def]; simp_rw [hpt]
  rw [setIntegral_const, smul_eq_mul, volume_real_openBox_fin2 ha0 ha1]
  field_simp [hL, huBar, hvImg]
/-- On `openBox 0 !₂[L, L]` (`0 < L`) with `V_img = L ^ 2`, `effectiveElasticModulus` equals
`lam + 2 * μ` (`3 / 2` for `lam = 1 / 2`, `μ = 1 / 2`, `uBar = 1 / 5`). -/
theorem effectiveElasticModulus_uniaxialExtensionDisp_square (lam μ : ℝ) {L uBar : ℝ}
    (hL : 0 < L) (huBar : uBar ≠ 0) : effectiveElasticModulus lam μ L uBar (L ^ 2)
      (openBox (0 : EuclideanSpace ℝ (Fin 2)) !₂[L, L]) (uniaxialExtensionDisp L uBar) =
      lam + 2 * μ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 ≤ (!₂[L, L] : EuclideanSpace ℝ (Fin 2)) 0 := by
    simp [hL.le]
  have h1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 ≤ (!₂[L, L] : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [hL.le]
  rw [effectiveElasticModulus_uniaxialExtensionDisp_openBox lam μ hL.ne' huBar
    (pow_ne_zero 2 hL.ne') h0 h1]; simp only [PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]; field_simp [hL.ne']
private lemma hookeStressField_const {d : ℕ} (lam μ : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : hookeStressField lam μ (fun _ ↦ c) x = 0 := by
  ext i j; rw [hookeStressField_apply, symmGrad_apply, spatialDiv_apply]
  have hzero : ∀ k l : Fin d, partialDeriv l (fun _ : EuclideanSpace ℝ (Fin d) ↦ c k) x = 0 :=
    fun k l ↦ partialDeriv_const l (c k) x; simp [hzero]
/-- **General Disconnected-Component Zero-Stress Theorem (Top-Loaded Piece)**: `fun _ ↦ !₂[0, uBar]`
satisfies `IsStrongLinearElasticityOn` with `Γ0 = ∅`, zero `hookeStressField`, and `0` modulus. -/
theorem isolatedTopPiece_zeroStress (lam μ L uBar vImg : ℝ)
    {Ω_top ΓuBar Γroll Γfree : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓuBar : ∀ y ∈ ΓuBar, y ∈ reducedBoundary volume ⊤ Ω_top ∧ ∀ x ∈ Ω_top, x 1 < y 1)
    (hΓroll : ∀ y ∈ Γroll, outerNormal volume ⊤ Ω_top y 1 = 0) :
    let u_top : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, uBar]
    IsStrongLinearElasticityOn lam μ uBar Ω_top ∅ ΓuBar Γroll Γfree u_top ∧
      (∀ x, hookeStressField lam μ u_top x = 0) ∧
      effectiveElasticModulus lam μ L uBar vImg Ω_top u_top = 0 := by
  intro u_top
  have hσ0 : ∀ x, hookeStressField lam μ u_top x = 0 := hookeStressField_const lam μ !₂[0, uBar]
  refine ⟨(isStrongLinearElasticityOn_iff ..).mpr ⟨fun x _ ↦ by rw [show hookeStressField lam μ
      u_top = fun _ ↦ 0 from funext hσ0, divMatrix_const], fun _ h ↦ False.elim h, ?_, ?_,
      fun y _ ↦ by rw [hσ0 y]; simp [Matrix.toEuclideanLin], fun y _ ↦ by rw [hσ0 y]; simp
      [Matrix.toEuclideanLin]⟩, hσ0, by rw [effectiveElasticModulus_def]; simp_rw [hσ0,
      Matrix.zero_apply, integral_zero, mul_zero]⟩
  · intro y hy; obtain ⟨hyR, hlt⟩ := hΓuBar y hy
    rw [outerNormal_eq_of_forall_inner_lt (by norm_num) hyR (norm_single_fin2 1) fun x hx ↦ by
      rw [EuclideanSpace.inner_single_right, PiLp.sub_apply]
      simp only [conj_trivial, one_mul, sub_neg]; exact hlt x hx]
    ext i; fin_cases i <;> simp [u_top]
  · intro y hy; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change (outerNormal volume ⊤ Ω_top y) 0 * (0 : ℝ) + (outerNormal volume ⊤ Ω_top y) 1 * uBar = 0
    rw [hΓroll y hy, mul_zero, zero_mul, add_zero]
/-- **General Disconnected-Component Zero-Stress Theorem (Bottom-Clamped Piece)**: `fun _ ↦ 0`
satisfies `IsStrongLinearElasticityOn` with `ΓuBar = ∅`, zero `hookeStressField`, and
`0` modulus. -/
theorem isolatedBottomPiece_zeroStress (lam μ L uBar vImg : ℝ)
    (Ω_bot Γ0 Γroll Γfree : Set (EuclideanSpace ℝ (Fin 2))) :
    let u_bot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    IsStrongLinearElasticityOn lam μ uBar Ω_bot Γ0 ∅ Γroll Γfree u_bot ∧
      (∀ x, hookeStressField lam μ u_bot x = 0) ∧
      effectiveElasticModulus lam μ L uBar vImg Ω_bot u_bot = 0 := by
  intro u_bot
  have hσ0 : ∀ x, hookeStressField lam μ u_bot x = 0 := hookeStressField_const lam μ 0
  refine ⟨(isStrongLinearElasticityOn_iff ..).mpr ⟨fun x _ ↦ by rw [show hookeStressField lam μ
      u_bot = fun _ ↦ 0 from funext hσ0, divMatrix_const], fun _ _ ↦ rfl, fun _ h ↦ False.elim h,
      fun _ _ ↦ inner_zero_left _, fun y _ ↦ by rw [hσ0 y]; simp [Matrix.toEuclideanLin],
      fun y _ ↦ by rw [hσ0 y]; simp [Matrix.toEuclideanLin]⟩, hσ0, by
    rw [effectiveElasticModulus_def]; simp_rw [hσ0, Matrix.zero_apply, integral_zero, mul_zero]⟩
/-- An isolated top-loaded rigid-translation piece contributes `0` to `effectiveElasticModulus`. -/
theorem effectiveElasticModulus_union_isolatedTopPiece {lam μ L uBar vImg : ℝ}
    {Ω_rest Ω_top : Set (EuclideanSpace ℝ (Fin 2))} (hrest : IsOpen Ω_rest) (htop : IsOpen Ω_top)
    (hdisj : Disjoint Ω_rest Ω_top) {u u_rest : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_rest : ∀ x ∈ Ω_rest, u x = u_rest x) (hu_top : ∀ x ∈ Ω_top, u x = !₂[0, uBar])
    (hi : IntegrableOn (fun x ↦ hookeStressField lam μ u_rest x 1 1) Ω_rest volume) :
    effectiveElasticModulus lam μ L uBar vImg (Ω_rest ∪ Ω_top) u =
      effectiveElasticModulus lam μ L uBar vImg Ω_rest u_rest := by
  have hi_top : IntegrableOn (fun x ↦ hookeStressField lam μ (fun _ ↦ !₂[0, uBar]) x 1 1)
      Ω_top volume := by
    rw [show (fun x ↦ hookeStressField lam μ (fun _ ↦ !₂[0, uBar]) x 1 1) = fun _ ↦ (0 : ℝ) from
      funext fun x ↦ by rw [hookeStressField_const, Matrix.zero_apply]]; exact integrableOn_zero
  rw [effectiveElasticModulus_piecewise_union hrest htop hdisj hu_rest hu_top hi hi_top,
    (isolatedTopPiece_zeroStress lam μ L uBar vImg (Ω_top := Ω_top) (ΓuBar := ∅) (Γroll := ∅)
      (Γfree := ∅) (fun _ h ↦ False.elim h) (fun _ h ↦ False.elim h)).2.2, add_zero]
/-- An isolated bottom-clamped zero-displacement piece contributes `0` to
`effectiveElasticModulus`. -/
theorem effectiveElasticModulus_union_isolatedBottomPiece {lam μ L uBar vImg : ℝ}
    {Ω_rest Ω_bot : Set (EuclideanSpace ℝ (Fin 2))} (hrest : IsOpen Ω_rest) (hbot : IsOpen Ω_bot)
    (hdisj : Disjoint Ω_rest Ω_bot) {u u_rest : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_rest : ∀ x ∈ Ω_rest, u x = u_rest x) (hu_bot : ∀ x ∈ Ω_bot, u x = 0)
    (hi : IntegrableOn (fun x ↦ hookeStressField lam μ u_rest x 1 1) Ω_rest volume) :
    effectiveElasticModulus lam μ L uBar vImg (Ω_rest ∪ Ω_bot) u =
      effectiveElasticModulus lam μ L uBar vImg Ω_rest u_rest := by
  have hi_bot : IntegrableOn (fun x ↦ hookeStressField lam μ (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      (0 : EuclideanSpace ℝ (Fin 2))) x 1 1) Ω_bot volume := by
    rw [show (fun x ↦ hookeStressField lam μ (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        (0 : EuclideanSpace ℝ (Fin 2))) x 1 1) = fun _ ↦ (0 : ℝ) from
      funext fun x ↦ by rw [hookeStressField_const, Matrix.zero_apply]]; exact integrableOn_zero
  rw [effectiveElasticModulus_piecewise_union hrest hbot hdisj hu_rest hu_bot hi hi_bot,
    (isolatedBottomPiece_zeroStress lam μ L uBar vImg Ω_bot ∅ ∅ ∅).2.2, add_zero]
end UniaxialAndDisconnected
/-! ### 5. Concrete Intact Dual-Strut vs Pinched-Off Anomaly Benchmark -/
section DualStrutBenchmark
/-- Intact left vertical strut `(0.1, 0.2) × (0, 1)`. -/
@[expose] def leftStrut : Set (EuclideanSpace ℝ (Fin 2)) := openBox !₂[1 / 10, 0] !₂[1 / 5, 1]
/-- Definitional unfolding of `LinearElasticity.leftStrut`. -/
theorem leftStrut_def : leftStrut = openBox !₂[1 / 10, 0] !₂[1 / 5, 1] := rfl
/-- Right vertical strut `(0.7, 0.9) × (0, 1)`. -/
@[expose] def rightStrut : Set (EuclideanSpace ℝ (Fin 2)) := openBox !₂[7 / 10, 0] !₂[9 / 10, 1]
/-- Definitional unfolding of `LinearElasticity.rightStrut`. -/
theorem rightStrut_def : rightStrut = openBox !₂[7 / 10, 0] !₂[9 / 10, 1] := rfl
/-- Pinched-off bottom-left strut piece `(0.1, 0.2) × (0, 0.4)`. -/
@[expose]
def leftBottomPiece : Set (EuclideanSpace ℝ (Fin 2)) := openBox !₂[1 / 10, 0] !₂[1 / 5, 2 / 5]
/-- Definitional unfolding of `LinearElasticity.leftBottomPiece`. -/
theorem leftBottomPiece_def : leftBottomPiece = openBox !₂[1 / 10, 0] !₂[1 / 5, 2 / 5] := rfl
/-- Pinched-off top-left strut piece `(0.1, 0.2) × (0.6, 1)`. -/
@[expose]
def leftTopPiece : Set (EuclideanSpace ℝ (Fin 2)) := openBox !₂[1 / 10, 3 / 5] !₂[1 / 5, 1]
/-- Definitional unfolding of `LinearElasticity.leftTopPiece`. -/
theorem leftTopPiece_def : leftTopPiece = openBox !₂[1 / 10, 3 / 5] !₂[1 / 5, 1] := rfl
/-- Intact dual-strut specimen `((0.1, 0.2) × (0, 1)) ∪ ((0.7, 0.9) × (0, 1))`. -/
@[expose] def dualStrutIntact : Set (EuclideanSpace ℝ (Fin 2)) := leftStrut ∪ rightStrut
/-- Definitional unfolding of `LinearElasticity.dualStrutIntact`. -/
theorem dualStrutIntact_def : dualStrutIntact = leftStrut ∪ rightStrut := rfl
/-- Pinched-off topological anomaly domain. -/
@[expose] def dualStrutAnomaly : Set (EuclideanSpace ℝ (Fin 2)) :=
  (leftBottomPiece ∪ leftTopPiece) ∪ rightStrut
/-- Definitional unfolding of `LinearElasticity.dualStrutAnomaly`. -/
theorem dualStrutAnomaly_def :
    dualStrutAnomaly = (leftBottomPiece ∪ leftTopPiece) ∪ rightStrut := rfl
/-- Equilibrium piecewise displacement field on `dualStrutAnomaly`. -/
@[expose]
def dualStrutAnomalyDisp (uBar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 0 < 1 / 2 then (if 1 / 2 < x 1 then !₂[0, uBar] else 0) else uniaxialExtensionDisp 1 uBar x
/-- Definitional unfolding of `LinearElasticity.dualStrutAnomalyDisp`. -/
theorem dualStrutAnomalyDisp_def (uBar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dualStrutAnomalyDisp uBar x = if x 0 < 1 / 2 then (if 1 / 2 < x 1 then !₂[0, uBar] else 0)
      else uniaxialExtensionDisp 1 uBar x := rfl

private lemma isStrongLinearElasticityOn_congr_open {lam μ uBar : ℝ}
    {Ω U Γ0 ΓuBar Γroll Γfree : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hΩ : Ω ⊆ U)
    (h0 : Γ0 ⊆ U) (huB : ΓuBar ⊆ U) (hr : Γroll ⊆ U) (hf : Γfree ⊆ U)
    {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (huw : ∀ x ∈ U, u x = w x)
    (hw : IsStrongLinearElasticityOn lam μ uBar Ω Γ0 ΓuBar Γroll Γfree w) :
    IsStrongLinearElasticityOn lam μ uBar Ω Γ0 ΓuBar Γroll Γfree u := by
  have hσ (x) (hx : x ∈ U) : hookeStressField lam μ u x = hookeStressField lam μ w x :=
    hookeStressField_congr_open hU huw hx
  have hdiv (x) (hx : x ∈ U) : divMatrix (hookeStressField lam μ u) x =
      divMatrix (hookeStressField lam μ w) x := by
    have hev : hookeStressField lam μ u =ᶠ[𝓝 x] hookeStressField lam μ w :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hσ⟩
    ext i; rw [divMatrix_apply, divMatrix_apply]; exact Finset.sum_congr rfl fun j _ ↦
      partialDeriv_congr_nhds j (hev.mono fun y hy ↦ congrArg (· i j) hy)
  obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := (isStrongLinearElasticityOn_iff ..).mp hw
  refine (isStrongLinearElasticityOn_iff ..).mpr ⟨fun x hx ↦ by rw [hdiv x (hΩ hx)]; exact hw1 x hx,
    fun y hy ↦ by rw [huw y (h0 hy)]; exact hw2 y hy,
    fun y hy ↦ by rw [huw y (huB hy)]; exact hw3 y hy,
    fun y hy ↦ by rw [huw y (hr hy)]; exact hw4 y hy,
    fun y hy ↦ by rw [hσ y (hr hy)]; exact hw5 y hy,
    fun y hy ↦ by rw [hσ y (hf hy)]; exact hw6 y hy⟩
private lemma closure_openBox_sub {a b : EuclideanSpace ℝ (Fin 2)} (hab : ∀ i, a i < b i)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : ∀ x ∈ euclideanBox a b, x ∈ U) :
    closure (openBox a b) ⊆ U := fun x hx ↦ hU x ((closure_openBox hab) ▸ hx)
private lemma rb_mem_of_cl {a b : EuclideanSpace ℝ (Fin 2)} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : closure (openBox a b) ⊆ U) (P : Set (EuclideanSpace ℝ (Fin 2)))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ reducedBoundary volume ⊤ (openBox a b) ∩ P) :
    y ∈ U := hsub (reducedBoundary_subset_frontier hy.1).1
private lemma integrableOn_const_openBox (a b : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ∀ x ∈ openBox a b, f x = c) :
    IntegrableOn f (openBox a b) volume :=
  (integrableOn_const (isBounded_openBox a b).measure_lt_top.ne).congr_fun
    (fun x hx ↦ (hf x hx).symm) (isOpen_openBox a b).measurableSet
/-- **Intact Dual-Strut Benchmark** (`L = 1`, `V_img = 1`, `lam = 1 / 2`, `μ = 1 / 2`,
`uBar = 1 / 5`): `effectiveElasticModulus = 9 / 20` and `σ₂₂ = 3 / 10`. -/
theorem dualStrutIntact_benchmark :
    let u := uniaxialExtensionDisp 1 (1 / 5)
    let R_L := reducedBoundary volume ⊤ leftStrut; let R_R := reducedBoundary volume ⊤ rightStrut
    Disjoint leftStrut rightStrut ∧ IsOpen leftStrut ∧ IsOpen rightStrut ∧
      Bornology.IsBounded leftStrut ∧ Bornology.IsBounded rightStrut ∧
      HasLocallyFinitePerimeterOn volume ⊤ leftStrut ∧
      HasLocallyFinitePerimeterOn volume ⊤ rightStrut ∧
      IsStrongLinearElasticityOn (1 / 2) (1 / 2) (1 / 5) leftStrut (R_L ∩ {y | y 1 = 0})
        (R_L ∩ {y | y 1 = 1}) (R_L ∩ {y | y 0 = 1 / 10 ∨ y 0 = 1 / 5}) ∅ u ∧
      IsStrongLinearElasticityOn (1 / 2) (1 / 2) (1 / 5) rightStrut (R_R ∩ {y | y 1 = 0})
        (R_R ∩ {y | y 1 = 1}) (R_R ∩ {y | y 0 = 7 / 10 ∨ y 0 = 9 / 10}) ∅ u ∧
      (∀ x, hookeStressField (1 / 2) (1 / 2) u x 1 1 = 3 / 10) ∧
      effectiveElasticModulus (1 / 2) (1 / 2) 1 (1 / 5) 1 dualStrutIntact u = 9 / 20 := by
  intro u R_L R_R
  have hdisj : Disjoint leftStrut rightStrut := disjoint_left.mpr fun x hxL hxR ↦ by
    rw [leftStrut_def, mem_openBox_iff] at hxL; rw [rightStrut_def, mem_openBox_iff] at hxR
    have hL0 := (hxL 0).2; have hR0 := (hxR 0).1; change x 0 < 1 / 5 at hL0
    change 7 / 10 < x 0 at hR0; linarith
  have hσ22 : ∀ x, hookeStressField (1 / 2) (1 / 2) u x 1 1 = 3 / 10 := fun x ↦ by
    dsimp only [u]; rw [hookeStressField_uniaxialExtensionDisp]; simp; norm_num
  have hi_L := integrableOn_const_openBox !₂[1 / 10, 0] !₂[1 / 5, 1] (3 / 10)
    (fun x ↦ hookeStressField (1 / 2) (1 / 2) u x 1 1) fun x _ ↦ hσ22 x
  have hi_R := integrableOn_const_openBox !₂[7 / 10, 0] !₂[9 / 10, 1] (3 / 10)
    (fun x ↦ hookeStressField (1 / 2) (1 / 2) u x 1 1) fun x _ ↦ hσ22 x
  refine ⟨hdisj, isOpen_openBox _ _, isOpen_openBox _ _, isBounded_openBox _ _,
    isBounded_openBox _ _, hasLocallyFinitePerimeterOn_openBox _ _,
    hasLocallyFinitePerimeterOn_openBox _ _,
    (by dsimp only [R_L, u]; rw [leftStrut_def]
        exact uniaxialExtensionDisp_on_openBox_isStrong one_pos rfl rfl),
    (by dsimp only [R_R, u]; rw [rightStrut_def]
        exact uniaxialExtensionDisp_on_openBox_isStrong one_pos rfl rfl), hσ22, ?_⟩
  rw [dualStrutIntact_def, effectiveElasticModulus_union hdisj (isOpen_openBox _ _).measurableSet
      hi_L hi_R, leftStrut_def, rightStrut_def,
    effectiveElasticModulus_uniaxialExtensionDisp_openBox (1 / 2) (1 / 2) (L := 1) (uBar := 1 / 5)
      (vImg := 1) one_ne_zero (by norm_num) one_ne_zero (by norm_num) (by norm_num),
    effectiveElasticModulus_uniaxialExtensionDisp_openBox (1 / 2) (1 / 2) (L := 1) (uBar := 1 / 5)
      (vImg := 1) one_ne_zero (by norm_num) one_ne_zero (by norm_num) (by norm_num)]; norm_num
/-- **Pinched-Off Topological Anomaly Benchmark** (`L = 1`, `V_img = 1`, `lam = 1 / 2`,
`μ = 1 / 2`, `uBar = 1 / 5`): zero stress `σ₂₂ = 0` on both disconnected left pieces, `3 / 10`
on `rightStrut`, and `effectiveElasticModulus = 3 / 10 < 9 / 20`. -/
theorem dualStrutAnomaly_benchmark :
    let u := dualStrutAnomalyDisp (1 / 5)
    let R_bot := reducedBoundary volume ⊤ leftBottomPiece
    let R_top := reducedBoundary volume ⊤ leftTopPiece
    let R_R := reducedBoundary volume ⊤ rightStrut
    Disjoint leftBottomPiece leftTopPiece ∧ Disjoint (leftBottomPiece ∪ leftTopPiece) rightStrut ∧
      IsOpen leftBottomPiece ∧ IsOpen leftTopPiece ∧ IsOpen rightStrut ∧
      Bornology.IsBounded leftBottomPiece ∧ Bornology.IsBounded leftTopPiece ∧
      Bornology.IsBounded rightStrut ∧ HasLocallyFinitePerimeterOn volume ⊤ leftBottomPiece ∧
      HasLocallyFinitePerimeterOn volume ⊤ leftTopPiece ∧
      HasLocallyFinitePerimeterOn volume ⊤ rightStrut ∧
      IsStrongLinearElasticityOn (1 / 2) (1 / 2) (1 / 5) leftTopPiece
        ∅ (R_top ∩ {y | y 1 = 1}) ∅ (R_top \ {y | y 1 = 1}) u ∧
      IsStrongLinearElasticityOn (1 / 2) (1 / 2) (1 / 5) leftBottomPiece
        (R_bot ∩ {y | y 1 = 0}) ∅ ∅ (R_bot \ {y | y 1 = 0}) u ∧
      IsStrongLinearElasticityOn (1 / 2) (1 / 2) (1 / 5) rightStrut
        (R_R ∩ {y | y 1 = 0}) (R_R ∩ {y | y 1 = 1})
        (R_R ∩ {y | y 0 = 7 / 10 ∨ y 0 = 9 / 10}) ∅ u ∧
      (∀ x ∈ leftBottomPiece, hookeStressField (1 / 2) (1 / 2) u x 1 1 = 0) ∧
      (∀ x ∈ leftTopPiece, hookeStressField (1 / 2) (1 / 2) u x 1 1 = 0) ∧
      (∀ x ∈ rightStrut, hookeStressField (1 / 2) (1 / 2) u x 1 1 = 3 / 10) ∧
      effectiveElasticModulus (1 / 2) (1 / 2) 1 (1 / 5) 1 dualStrutAnomaly u = 3 / 10 ∧
      effectiveElasticModulus (1 / 2) (1 / 2) 1 (1 / 5) 1 dualStrutAnomaly u <
        effectiveElasticModulus (1 / 2) (1 / 2) 1 (1 / 5) 1 dualStrutIntact
          (uniaxialExtensionDisp 1 (1 / 5)) := by
  intro u R_bot R_top R_R
  have hd_bt : Disjoint leftBottomPiece leftTopPiece := disjoint_left.mpr fun x hxB hxT ↦ by
    rw [leftBottomPiece_def, mem_openBox_iff] at hxB; rw [leftTopPiece_def, mem_openBox_iff] at hxT
    have hB1 := (hxB 1).2; have hT1 := (hxT 1).1; change x 1 < 2 / 5 at hB1
    change 3 / 5 < x 1 at hT1; linarith
  have hd_lr : Disjoint (leftBottomPiece ∪ leftTopPiece) rightStrut := disjoint_left.mpr fun x hxL
      hxR ↦ by
    rw [rightStrut_def, mem_openBox_iff] at hxR; have hR0 := (hxR 0).1
    change 7 / 10 < x 0 at hR0; rcases hxL with hxB | hxT
    · rw [leftBottomPiece_def, mem_openBox_iff] at hxB; have hB0 := (hxB 0).2
      change x 0 < 1 / 5 at hB0; linarith
    · rw [leftTopPiece_def, mem_openBox_iff] at hxT; have hT0 := (hxT 0).2
      change x 0 < 1 / 5 at hT0; linarith
  let U_top : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 1 / 2 ∧ 1 / 2 < x 1}
  let U_bot : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 1 / 2 ∧ x 1 < 1 / 2}
  let U_R : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 / 2 < x 0}
  have hUtop_open : IsOpen U_top := (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
  have hUbot_open : IsOpen U_bot := (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hUR_open : IsOpen U_R := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have hsub_top : closure leftTopPiece ⊆ U_top :=
    closure_openBox_sub (fun i ↦ by fin_cases i <;> norm_num) fun x hx ↦ by
      rw [mem_euclideanBox_iff] at hx; have h0 := (hx 0).2; have h1 := (hx 1).1
      change x 0 ≤ 1 / 5 at h0; change 3 / 5 ≤ x 1 at h1; exact ⟨by linarith, by linarith⟩
  have hsub_bot : closure leftBottomPiece ⊆ U_bot :=
    closure_openBox_sub (fun i ↦ by fin_cases i <;> norm_num) fun x hx ↦ by
      rw [mem_euclideanBox_iff] at hx; have h0 := (hx 0).2; have h1 := (hx 1).2
      change x 0 ≤ 1 / 5 at h0; change x 1 ≤ 2 / 5 at h1; exact ⟨by linarith, by linarith⟩
  have hsub_R : closure rightStrut ⊆ U_R :=
    closure_openBox_sub (fun i ↦ by fin_cases i <;> norm_num) fun x hx ↦ by
      rw [mem_euclideanBox_iff] at hx; have h0 := (hx 0).1
      change 7 / 10 ≤ x 0 at h0; change 1 / 2 < x 0; linarith
  have hu_Utop : ∀ x ∈ U_top, u x = !₂[0, (1 / 5 : ℝ)] := fun x hx ↦ by
    dsimp only [u]; rw [dualStrutAnomalyDisp_def, ite_eq_left hx.1, ite_eq_left hx.2]
  have hu_Ubot : ∀ x ∈ U_bot, u x = 0 := fun x hx ↦ by dsimp only [u]; rw [dualStrutAnomalyDisp_def,
    ite_eq_left hx.1, ite_eq_right (not_lt.mpr hx.2.le)]
  have hu_UR : ∀ x ∈ U_R, u x = uniaxialExtensionDisp 1 (1 / 5) x := fun x hx ↦ by
    dsimp only [u]; rw [dualStrutAnomalyDisp_def, ite_eq_right (not_lt.mpr hx.le)]
  have htop_gen := isolatedTopPiece_zeroStress (1 / 2) (1 / 2) 1 (1 / 5) 1 (Ω_top := leftTopPiece)
    (ΓuBar := R_top ∩ {y | y 1 = 1}) (Γroll := ∅) (Γfree := R_top \ {y | y 1 = 1})
    (fun y hy ↦ ⟨hy.1, fun x hx ↦ by
      rw [leftTopPiece_def, mem_openBox_iff] at hx; have h1 := (hx 1).2
      change x 1 < 1 at h1; have hy1 : y 1 = 1 := hy.2; linarith⟩) (fun _ h ↦ False.elim h)
  have hbot_gen := isolatedBottomPiece_zeroStress (1 / 2) (1 / 2) 1 (1 / 5) 1 leftBottomPiece
    (R_bot ∩ {y | y 1 = 0}) ∅ (R_bot \ {y | y 1 = 0})
  have hσ_bot : ∀ x ∈ leftBottomPiece, hookeStressField (1 / 2) (1 / 2) u x 1 1 = 0 := fun x hx ↦ by
    rw [hookeStressField_congr_open hUbot_open hu_Ubot (hsub_bot (subset_closure hx)),
      hbot_gen.2.1 x, Matrix.zero_apply]
  have hσ_top : ∀ x ∈ leftTopPiece, hookeStressField (1 / 2) (1 / 2) u x 1 1 = 0 := fun x hx ↦ by
    rw [hookeStressField_congr_open hUtop_open hu_Utop (hsub_top (subset_closure hx)),
      htop_gen.2.1 x, Matrix.zero_apply]
  have hσ_R : ∀ x ∈ rightStrut, hookeStressField (1 / 2) (1 / 2) u x 1 1 = 3 / 10 := fun x hx ↦ by
    rw [hookeStressField_congr_open hUR_open hu_UR (hsub_R (subset_closure hx)),
      hookeStressField_uniaxialExtensionDisp]; simp; norm_num
  have hQ_anom : effectiveElasticModulus (1 / 2) (1 / 2) 1 (1 / 5) 1 dualStrutAnomaly u =
      3 / 10 := by
    have hR_open : IsOpen rightStrut := by rw [rightStrut_def]; exact isOpen_openBox _ _
    have hbot_open : IsOpen leftBottomPiece := by rw [leftBottomPiece_def]; exact isOpen_openBox _ _
    have htop_open : IsOpen leftTopPiece := by rw [leftTopPiece_def]; exact isOpen_openBox _ _
    have hd_R_bot : Disjoint rightStrut leftBottomPiece := disjoint_left.mpr fun x hxR hxB ↦
      hd_lr.notMem_of_mem_right hxR (Or.inl hxB)
    have hd_Rbot_top : Disjoint (rightStrut ∪ leftBottomPiece) leftTopPiece :=
      disjoint_left.mpr fun x hx hxT ↦ by
        rcases hx with hxR | hxB
        · exact hd_lr.notMem_of_mem_right hxR (Or.inr hxT)
        · exact hd_bt.notMem_of_mem_left hxB hxT
    rw [show dualStrutAnomaly = (rightStrut ∪ leftBottomPiece) ∪ leftTopPiece by
        rw [dualStrutAnomaly_def]; ext x; simp only [Set.mem_union]; tauto,
      effectiveElasticModulus_union_isolatedTopPiece (hR_open.union hbot_open) htop_open hd_Rbot_top
        (fun _ _ ↦ rfl) (fun x hx ↦ hu_Utop x (hsub_top (subset_closure hx)))
        ((integrableOn_const_openBox !₂[7 / 10, 0] !₂[9 / 10, 1] (3 / 10) _ fun x hx ↦
          hσ_R x hx).union (integrableOn_const_openBox !₂[1 / 10, 0] !₂[1 / 5, 2 / 5] 0 _ fun x hx
          ↦ hσ_bot x hx)), effectiveElasticModulus_union_isolatedBottomPiece hR_open hbot_open
        hd_R_bot (fun x hx ↦ hu_UR x (hsub_R (subset_closure hx))) (fun x hx ↦ hu_Ubot x
        (hsub_bot (subset_closure hx))) (integrableOn_const_openBox !₂[7 / 10, 0] !₂[9 / 10, 1]
        (3 / 10) _ fun x _ ↦ by rw [hookeStressField_uniaxialExtensionDisp]; simp; norm_num),
      rightStrut_def, effectiveElasticModulus_uniaxialExtensionDisp_openBox (1 / 2) (1 / 2) (L := 1)
        (uBar := 1 / 5) (vImg := 1) one_ne_zero (by norm_num) one_ne_zero (by norm_num)
        (by norm_num)]; norm_num
  refine ⟨hd_bt, hd_lr, isOpen_openBox _ _, isOpen_openBox _ _, isOpen_openBox _ _,
    isBounded_openBox _ _, isBounded_openBox _ _, isBounded_openBox _ _,
    hasLocallyFinitePerimeterOn_openBox _ _, hasLocallyFinitePerimeterOn_openBox _ _,
    hasLocallyFinitePerimeterOn_openBox _ _, isStrongLinearElasticityOn_congr_open hUtop_open
      (subset_closure.trans hsub_top) (fun _ h ↦ False.elim h) (fun y hy ↦ rb_mem_of_cl hsub_top _
      hy) (fun _ h ↦ False.elim h) (fun y (hy : y ∈ reducedBoundary volume ⊤ leftTopPiece \ _) ↦
      hsub_top (reducedBoundary_subset_frontier hy.1).1) hu_Utop htop_gen.1,
    isStrongLinearElasticityOn_congr_open hUbot_open (subset_closure.trans hsub_bot)
      (fun y hy ↦ rb_mem_of_cl hsub_bot _ hy) (fun _ h ↦ False.elim h) (fun _ h ↦ False.elim h)
      (fun y (hy : y ∈ reducedBoundary volume ⊤ leftBottomPiece \ _) ↦
      hsub_bot (reducedBoundary_subset_frontier hy.1).1) hu_Ubot hbot_gen.1,
    isStrongLinearElasticityOn_congr_open hUR_open (subset_closure.trans hsub_R)
      (fun y hy ↦ rb_mem_of_cl hsub_R _ hy) (fun y hy ↦ rb_mem_of_cl hsub_R _ hy)
      (fun y hy ↦ rb_mem_of_cl hsub_R _ hy) (fun _ h ↦ False.elim h) hu_UR
      dualStrutIntact_benchmark.2.2.2.2.2.2.2.2.1, hσ_bot, hσ_top, hσ_R, hQ_anom, ?_⟩
  rw [hQ_anom, dualStrutIntact_benchmark.2.2.2.2.2.2.2.2.2.2]; norm_num
end DualStrutBenchmark
end Papers.arxiv_2106_12347.LinearElasticity
end
