module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Esquivel, Arun Prakash, Guang Lin,
   "Flow-driven spectral chaos (FSC) method for long-time integration of second-order stochastic
   dynamical systems", arXiv:2105.10544, https://arxiv.org/abs/2105.10544, DOI:
   https://doi.org/10.1016/j.cam.2021.113674. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10544.MonteCarloSampling
public import Papers.arxiv_2105_10544.SpectralGalerkin

import Mathlib.Analysis.Real.Pi.Bounds

/-! # Stochastic Structural Dynamics of a Multi-Degree-of-Freedom Shear Building

Formalizes Section 7 of Esquivel, Prakash, and Lin (`arXiv:2105.10544v2`): three-story
shear-building matrices, Rayleigh damping, quadratic-form and determinant identities,
positive-definiteness, the second-order earthquake IVP and mechanical energy dissipation, the
five-dimensional Beta-Uniform law with exact moments, a.e. positive-definiteness, and
fundamental-period / Rayleigh-damping benchmarks, the stochastic Galerkin block projection with its
four element decompositions and residual-orthogonality equivalence, and the enriched MDOF subspace.

## Main declarations
* **Shear-building matrices & energy**: `shearElem1`, `shearElem2`, `shearElem3`,
  `threeStoryMassMatrix`, `threeStoryStiffnessMatrix`, `threeStoryRayleighDamping`,
  `threeStoryInfluenceVec`, `threeStoryStiffnessMatrix_eq_elem_sum`,
  `threeStoryRayleighDamping_eq_elem_sum`, `dotProduct_threeStoryMassMatrix_mulVec`,
  `dotProduct_threeStoryStiffnessMatrix_mulVec`, `det_threeStoryMassMatrix`,
  `det_threeStoryStiffnessMatrix`, `threeStoryMassMatrix_isSymm`, `threeStoryMassMatrix_posDef`,
  `threeStoryStiffnessMatrix_isSymm`, `threeStoryStiffnessMatrix_posDef`,
  `threeStoryRayleighDamping_isSymm`, `threeStoryRayleighDamping_posSemidef`,
  `threeStoryRayleighDamping_posDef`, `mdofEarthquakeForce`, `SatisfiesMdofEarthquakeIVP`,
  `mdofMechanicalEnergy`, `hasDerivAt_mdofMechanicalEnergy`, `deriv_mdofMechanicalEnergy_nonpos`,
  `mdofMechanicalEnergy_antitoneOn`.
* **Random parameter space & period benchmark**: `threeStoryMarginalLaw`,
  `threeStoryProductMeasure`, `isProbabilityMeasure_threeStoryProductMeasure`,
  `threeStory_integral_k1`, `threeStory_integral_k2`, `threeStory_integral_k3`,
  `threeStory_integral_alpha`, `threeStory_integral_beta`, `threeStoryLowerBounds`,
  `threeStoryUpperBounds`, `ae_mem_randomHypercube_threeStoryProductMeasure`,
  `ae_pos_threeStoryProductMeasure`, `ae_posDef_threeStoryStiffnessMatrix`,
  `ae_posDef_threeStoryRayleighDamping`, `threeStoryMeanCharDet`, `threeStoryMeanCharDet_eq_poly`,
  `threeStoryMeanCharDet_neg_at_036`, `threeStoryMeanCharDet_neg_at_0345`,
  `threeStoryMeanCharDet_pos_at_0344`, `threeStoryMeanCharDet_pos_at_032`,
  `rayleighModalDampingRatio`, `exists_threeStoryFundamentalPeriod`.
* **Stochastic Galerkin MDOF projection**: `mdofModalMass`, `mdofModalStiffness`,
  `mdofModalDamping`, `mdofModalLoad`, `mdofModalMass_eq_kronecker`,
  `mdofModalLoad_eq_kronecker_zero`, `mdofModalStiffness_eq_elem_sum`,
  `mdofModalDamping_eq_elem_sum`, `mdofModalStiffness_threeStoryProductMeasure_eq_elem_sum`,
  `mdofModalDamping_threeStoryProductMeasure_eq_elem_sum`, `mdofGalerkinResidual`,
  `SatisfiesMdofGalerkinOrthogonality`, `SatisfiesMdofModalIVP`, `mdofModalInitial_eq_zero_iff`,
  `satisfiesMdofGalerkinOrthogonality_iff_modalIVP`.
* **Enriched MDOF state & linear scaling**: `mdofEnrichedState`, `range_mdofEnrichedState`,
  `mdofEnrichedSubspace`, `instFiniteDimensionalMdofEnrichedSubspace`,
  `instCompleteSpaceMdofEnrichedSubspace`, `finrank_mdofEnrichedSubspace_le`,
  `finrank_mdofEnrichedSubspace_eq`, `finrank_mdofEnrichedSubspace_threeStory_le`,
  `finrank_threeStoryTensorProduct_rfsSubspace`, `finrank_mdofEnrichedSubspace_lt_tensorPow`.

## Source correspondence
* `body1.tex` (Section 7):
  - Governing MDOF equation (`863--891`): `shearElem1` through
    `mdofMechanicalEnergy_antitoneOn`.
  - Random law & period benchmark (`883--890`): `threeStoryMarginalLaw` through
    `exists_threeStoryFundamentalPeriod`.
  - Galerkin MDOF system (`892--948`): `mdofModalMass` through
    `satisfiesMdofGalerkinOrthogonality_iff_modalIVP`.
  - Enriched state & Remark 4 (`949--961`): `mdofEnrichedState` through
    `finrank_mdofEnrichedSubspace_lt_tensorPow`.

## Formalization Notes
None. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Matrix TensorProduct

open ProbabilityTheory

namespace Papers.arxiv_2105_10544

/-! ### 1. Three-Story Shear-Building Matrices, Governing IVP, and Energy Dissipation -/

section ShearBuildingMatrices
/-- First-story $3 \times 3$ element stiffness matrix with $1$ at $(0, 0)$ and $0$ elsewhere. -/
def shearElem1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
theorem shearElem1_def : shearElem1 = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := rfl
@[simp, grind =] theorem shearElem1_apply (i j : Fin 3) :
    shearElem1 i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl
/-- Second-story $3 \times 3$ interstory element stiffness matrix coupling DOFs $0$ and $1$. -/
def shearElem2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 else 0
theorem shearElem2_def : shearElem2 = Matrix.of fun i j ↦
  if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 else 0 := rfl
@[simp, grind =] theorem shearElem2_apply (i j : Fin 3) : shearElem2 i j =
  if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 else 0 := rfl
/-- Third-story $3 \times 3$ interstory element stiffness matrix coupling DOFs $1$ and $2$. -/
def shearElem3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1 else 0
theorem shearElem3_def : shearElem3 = Matrix.of fun i j ↦
  if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1 else 0 := rfl
@[simp, grind =] theorem shearElem3_apply (i j : Fin 3) : shearElem3 i j =
  if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1 else 0 := rfl
/-- Lumped $3 \times 3$ floor mass matrix $\mathbf{M} = m I_3$ of a uniform three-story building. -/
def threeStoryMassMatrix (m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := m • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem threeStoryMassMatrix_def (m : ℝ) :
    threeStoryMassMatrix m = m • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
@[simp, grind =] theorem threeStoryMassMatrix_apply (m : ℝ) (i j : Fin 3) :
    threeStoryMassMatrix m i j = if i = j then m else 0 := by
  rw [threeStoryMassMatrix_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring
@[simp, grind =] theorem threeStoryMassMatrix_mulVec (m : ℝ) (v : Fin 3 → ℝ) :
    threeStoryMassMatrix m *ᵥ v = m • v := by
  rw [threeStoryMassMatrix_def, Matrix.smul_mulVec, Matrix.one_mulVec]
/-- Assembled $3 \times 3$ lateral stiffness matrix $\mathbf{K}(k_1, k_2, k_3)$. -/
def threeStoryStiffnessMatrix (k₁ k₂ k₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  if i = 0 ∧ j = 0 then k₁ + k₂ else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -k₂
  else if i = 1 ∧ j = 1 then k₂ + k₃ else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -k₃
  else if i = 2 ∧ j = 2 then k₃ else 0
theorem threeStoryStiffnessMatrix_def (k₁ k₂ k₃ : ℝ) : threeStoryStiffnessMatrix k₁ k₂ k₃ =
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then k₁ + k₂
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -k₂ else if i = 1 ∧ j = 1 then k₂ + k₃
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -k₃ else if i = 2 ∧ j = 2 then k₃ else 0 := rfl
@[simp, grind =] theorem threeStoryStiffnessMatrix_apply (k₁ k₂ k₃ : ℝ) (i j : Fin 3) :
    threeStoryStiffnessMatrix k₁ k₂ k₃ i j = if i = 0 ∧ j = 0 then k₁ + k₂
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -k₂ else if i = 1 ∧ j = 1 then k₂ + k₃
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -k₃ else if i = 2 ∧ j = 2 then k₃ else 0 := rfl
/-- Classical Rayleigh damping matrix $\mathbf{C} = \alpha \mathbf{M} + \beta \mathbf{K}$. -/
def threeStoryRayleighDamping (m α β k₁ k₂ k₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  α • threeStoryMassMatrix m + β • threeStoryStiffnessMatrix k₁ k₂ k₃
theorem threeStoryRayleighDamping_def (m α β k₁ k₂ k₃ : ℝ) :
    threeStoryRayleighDamping m α β k₁ k₂ k₃ =
      α • threeStoryMassMatrix m + β • threeStoryStiffnessMatrix k₁ k₂ k₃ := rfl
@[simp, grind =] theorem threeStoryRayleighDamping_apply (m α β k₁ k₂ k₃ : ℝ) (i j : Fin 3) :
    threeStoryRayleighDamping m α β k₁ k₂ k₃ i j =
      α * threeStoryMassMatrix m i j + β * threeStoryStiffnessMatrix k₁ k₂ k₃ i j := by
  rw [threeStoryRayleighDamping_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]
/-- Unit lateral ground-motion influence vector $\boldsymbol{\iota} = (1, 1, 1)^T$. -/
def threeStoryInfluenceVec : Fin 3 → ℝ := fun _ ↦ 1
theorem threeStoryInfluenceVec_def : threeStoryInfluenceVec = fun _ ↦ 1 := rfl
@[simp, grind =] theorem threeStoryInfluenceVec_apply (r : Fin 3) : threeStoryInfluenceVec r = 1 :=
  rfl
/-- Element assembly $\mathbf{K} = k_1 \mathbf{E}_1 + k_2 \mathbf{E}_2 + k_3 \mathbf{E}_3$. -/
theorem threeStoryStiffnessMatrix_eq_elem_sum (k₁ k₂ k₃ : ℝ) :
    threeStoryStiffnessMatrix k₁ k₂ k₃ = k₁ • shearElem1 + k₂ • shearElem2 + k₃ • shearElem3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Four-term decomposition of `threeStoryRayleighDamping` into `m • 1` and story elements. -/
theorem threeStoryRayleighDamping_eq_elem_sum (m α β k₁ k₂ k₃ : ℝ) :
    threeStoryRayleighDamping m α β k₁ k₂ k₃ = α • (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
      (β * k₁) • shearElem1 + (β * k₂) • shearElem2 + (β * k₃) • shearElem3 := by
  rw [threeStoryRayleighDamping_def, threeStoryMassMatrix_def,
    threeStoryStiffnessMatrix_eq_elem_sum]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
/-- Quadratic-form identity $\mathbf{v}^T (\mathbf{M} \mathbf{v}) = m (v_0^2 + v_1^2 + v_2^2)$. -/
theorem dotProduct_threeStoryMassMatrix_mulVec (m : ℝ) (v : Fin 3 → ℝ) :
    dotProduct v (threeStoryMassMatrix m *ᵥ v) = m * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) := by
  simp only [dotProduct, threeStoryMassMatrix_mulVec, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]; ring
/-- Interstory-drift quadratic-form identity $\mathbf{v}^T (\mathbf{K} \mathbf{v}) = k_1 v_0^2
+ k_2 (v_0 - v_1)^2 + k_3 (v_1 - v_2)^2$. -/
theorem dotProduct_threeStoryStiffnessMatrix_mulVec (k₁ k₂ k₃ : ℝ) (v : Fin 3 → ℝ) :
    dotProduct v (threeStoryStiffnessMatrix k₁ k₂ k₃ *ᵥ v) =
      k₁ * (v 0) ^ 2 + k₂ * (v 0 - v 1) ^ 2 + k₃ * (v 1 - v 2) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, threeStoryStiffnessMatrix_apply]
  norm_num; ring
/-- Determinant of `threeStoryMassMatrix m` equals $m^3$. -/
theorem det_threeStoryMassMatrix (m : ℝ) : (threeStoryMassMatrix m).det = m ^ 3 := by
  rw [threeStoryMassMatrix_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
/-- Determinant of `threeStoryStiffnessMatrix k₁ k₂ k₃` equals $k_1 k_2 k_3$. -/
theorem det_threeStoryStiffnessMatrix (k₁ k₂ k₃ : ℝ) :
    (threeStoryStiffnessMatrix k₁ k₂ k₃).det = k₁ * k₂ * k₃ := by
  rw [Matrix.det_fin_three]; simp only [threeStoryStiffnessMatrix_apply]; norm_num; ring
/-- Symmetry of `threeStoryMassMatrix m`. -/
theorem threeStoryMassMatrix_isSymm (m : ℝ) : (threeStoryMassMatrix m).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, threeStoryMassMatrix_apply, eq_comm]
/-- Strict positive-definiteness of `threeStoryMassMatrix m` for $0 < m$. -/
theorem threeStoryMassMatrix_posDef {m : ℝ} (hm : 0 < m) : (threeStoryMassMatrix m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (threeStoryMassMatrix_isSymm m)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_threeStoryMassMatrix_mulVec]; refine mul_pos hm ?_
  by_contra hle; push Not at hle
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)
/-- Symmetry of `threeStoryStiffnessMatrix k₁ k₂ k₃`. -/
theorem threeStoryStiffnessMatrix_isSymm (k₁ k₂ k₃ : ℝ) :
    (threeStoryStiffnessMatrix k₁ k₂ k₃).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Strict positive-definiteness of `threeStoryStiffnessMatrix k₁ k₂ k₃` for $k_1, k_2, k_3 > 0$. -/
theorem threeStoryStiffnessMatrix_posDef {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk₃ : 0 < k₃) : (threeStoryStiffnessMatrix k₁ k₂ k₃).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (threeStoryStiffnessMatrix_isSymm k₁ k₂ k₃)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_threeStoryStiffnessMatrix_mulVec]; by_contra hle; push Not at hle
  have ht1 := mul_nonneg hk₁.le (sq_nonneg (v 0))
  have ht2 := mul_nonneg hk₂.le (sq_nonneg (v 0 - v 1))
  have ht3 := mul_nonneg hk₃.le (sq_nonneg (v 1 - v 2))
  have hz1 : v 0 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith : k₁ * v 0 ^ 2 = 0)).resolve_left hk₁.ne')
  have hz2 : v 0 - v 1 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith : k₂ * (v 0 - v 1) ^ 2 = 0)).resolve_left hk₂.ne')
  have hz3 : v 1 - v 2 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith : k₃ * (v 1 - v 2) ^ 2 = 0)).resolve_left hk₃.ne')
  have hv1 : v 1 = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)
/-- Symmetry of `threeStoryRayleighDamping m α β k₁ k₂ k₃`. -/
theorem threeStoryRayleighDamping_isSymm (m α β k₁ k₂ k₃ : ℝ) :
    (threeStoryRayleighDamping m α β k₁ k₂ k₃).IsSymm := by
  rw [threeStoryRayleighDamping_def]; exact ((threeStoryMassMatrix_isSymm m).smul α).add
    ((threeStoryStiffnessMatrix_isSymm k₁ k₂ k₃).smul β)
/-- Positive-semidefiniteness of `threeStoryRayleighDamping` for nonnegative parameters. -/
theorem threeStoryRayleighDamping_posSemidef {m α β k₁ k₂ k₃ : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃) :
    (threeStoryRayleighDamping m α β k₁ k₂ k₃).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (threeStoryRayleighDamping_isSymm m α β k₁ k₂ k₃)) fun v ↦ ?_
  rw [star_trivial, threeStoryRayleighDamping_def, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_threeStoryMassMatrix_mulVec,
    dotProduct_threeStoryStiffnessMatrix_mulVec]; positivity
/-- Strict positive-definiteness of `threeStoryRayleighDamping` when $0 < m$, $0 \le \alpha, \beta$,
$0 < \alpha \lor 0 < \beta$, and $0 < k_1, k_2, k_3$. -/
theorem threeStoryRayleighDamping_posDef {m α β k₁ k₂ k₃ : ℝ} (hm : 0 < m) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : 0 < α ∨ 0 < β) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    (threeStoryRayleighDamping m α β k₁ k₂ k₃).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (threeStoryRayleighDamping_isSymm m α β k₁ k₂ k₃))
    fun v hv ↦ ?_
  rw [star_trivial, threeStoryRayleighDamping_def, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have hM := (threeStoryMassMatrix_posDef hm).dotProduct_mulVec_pos hv
  have hK := (threeStoryStiffnessMatrix_posDef hk₁ hk₂ hk₃).dotProduct_mulVec_pos hv
  rw [star_trivial] at hM hK; rcases hαβ with hα_pos | hβ_pos
  · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos hM) (mul_nonneg hβ hK.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hα hM.le) (mul_pos hβ_pos hK)
/-- Effective seismic load $\mathbf{p}(t) = -\ddot{u}_g(t)\, (\mathbf{M}\boldsymbol{\iota})$. -/
def mdofEarthquakeForce (m : ℝ) (u_g_dd : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  -(u_g_dd t) • (threeStoryMassMatrix m *ᵥ threeStoryInfluenceVec)
theorem mdofEarthquakeForce_def (m : ℝ) (u_g_dd : ℝ → ℝ) (t : ℝ) :
    mdofEarthquakeForce m u_g_dd t =
      -(u_g_dd t) • (threeStoryMassMatrix m *ᵥ threeStoryInfluenceVec) := rfl
@[simp, grind =] theorem mdofEarthquakeForce_apply (m : ℝ) (u_g_dd : ℝ → ℝ) (t : ℝ) (r : Fin 3) :
    mdofEarthquakeForce m u_g_dd t r = -(u_g_dd t * m) := by
  rw [mdofEarthquakeForce_def, Pi.smul_apply, threeStoryMassMatrix_mulVec, Pi.smul_apply,
    threeStoryInfluenceVec_apply, smul_eq_mul, smul_eq_mul]; ring
/-- Second-order stochastic three-story shear-building earthquake initial-value problem on
`temporalInterval T` with at-rest initial conditions $\mathbf{u}(0) = \dot{\mathbf{u}}(0) = 0$. -/
def SatisfiesMdofEarthquakeIVP {Ξ : Type*} [MeasurableSpace Ξ] (T : ℝ) (μ : Measure Ξ) (m : ℝ)
    (α β k₁ k₂ k₃ : Ξ → ℝ) (u_g_dd : ℝ → ℝ) (u : ℝ → Ξ → Fin 3 → ℝ) : Prop :=
  0 < T ∧ 0 < m ∧ (∀ᵐ xi ∂μ,
    (∀ r : Fin 3, ContDiffOn ℝ 2 (fun t ↦ u t xi r) (temporalInterval T)) ∧ u 0 xi = 0 ∧
    (fun r ↦ derivWithin (fun t ↦ u t xi r) (temporalInterval T) 0) = 0 ∧ ∀ t ∈ temporalInterval T,
      threeStoryMassMatrix m *ᵥ (fun r ↦ derivWithin
          (derivWithin (fun s ↦ u s xi r) (temporalInterval T)) (temporalInterval T) t) +
        threeStoryRayleighDamping m (α xi) (β xi) (k₁ xi) (k₂ xi) (k₃ xi) *ᵥ
          (fun r ↦ derivWithin (fun s ↦ u s xi r) (temporalInterval T) t) +
        threeStoryStiffnessMatrix (k₁ xi) (k₂ xi) (k₃ xi) *ᵥ u t xi =
          mdofEarthquakeForce m u_g_dd t)
@[simp, grind =] theorem satisfiesMdofEarthquakeIVP_iff {Ξ : Type*} [MeasurableSpace Ξ] {T : ℝ}
    {μ : Measure Ξ} {m : ℝ} {α β k₁ k₂ k₃ : Ξ → ℝ} {u_g_dd : ℝ → ℝ} {u : ℝ → Ξ → Fin 3 → ℝ} :
    SatisfiesMdofEarthquakeIVP T μ m α β k₁ k₂ k₃ u_g_dd u ↔ 0 < T ∧ 0 < m ∧ (∀ᵐ xi ∂μ,
      (∀ r : Fin 3, ContDiffOn ℝ 2 (fun t ↦ u t xi r) (temporalInterval T)) ∧ u 0 xi = 0 ∧
      (fun r ↦ derivWithin (fun t ↦ u t xi r) (temporalInterval T) 0) = 0 ∧
      ∀ t ∈ temporalInterval T, threeStoryMassMatrix m *ᵥ (fun r ↦ derivWithin
          (derivWithin (fun s ↦ u s xi r) (temporalInterval T)) (temporalInterval T) t) +
        threeStoryRayleighDamping m (α xi) (β xi) (k₁ xi) (k₂ xi) (k₃ xi) *ᵥ
          (fun r ↦ derivWithin (fun s ↦ u s xi r) (temporalInterval T) t) +
        threeStoryStiffnessMatrix (k₁ xi) (k₂ xi) (k₃ xi) *ᵥ u t xi =
          mdofEarthquakeForce m u_g_dd t) := Iff.rfl
/-- Total mechanical energy $\frac{1}{2} \dot{\mathbf{u}}^T \mathbf{M} \dot{\mathbf{u}}
+ \frac{1}{2} \mathbf{u}^T \mathbf{K} \mathbf{u}$ of an $S$-DOF system. -/
noncomputable def mdofMechanicalEnergy {S : ℕ} (M K : Matrix (Fin S) (Fin S) ℝ)
    (u u' : Fin S → ℝ) : ℝ := (1 / 2) * dotProduct u' (M *ᵥ u') + (1 / 2) * dotProduct u (K *ᵥ u)
theorem mdofMechanicalEnergy_def {S : ℕ} (M K : Matrix (Fin S) (Fin S) ℝ) (u u' : Fin S → ℝ) :
    mdofMechanicalEnergy M K u u' =
      (1 / 2) * dotProduct u' (M *ᵥ u') + (1 / 2) * dotProduct u (K *ᵥ u) := rfl
private lemma hasDerivAt_half_dotProduct_symm {S : ℕ} {A : Matrix (Fin S) (Fin S) ℝ}
    (hA : A.IsSymm) {w : ℝ → Fin S → ℝ} {w' : Fin S → ℝ} {t : ℝ}
    (hw : ∀ r : Fin S, HasDerivAt (fun s ↦ w s r) (w' r) t) :
    HasDerivAt (fun s ↦ (1 / 2) * dotProduct (w s) (A *ᵥ w s)) (dotProduct w' (A *ᵥ w t)) t := by
  have hmul : ∀ i : Fin S, HasDerivAt (fun s ↦ (A *ᵥ w s) i) ((A *ᵥ w') i) t := fun i ↦
    (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hw j).const_mul (A i j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [Matrix.mulVec, dotProduct])
  have hdot := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hw i).mul (hmul i)
  rw [Finset.sum_add_distrib] at hdot
  have hdot' : HasDerivAt (fun s ↦ dotProduct (w s) (A *ᵥ w s))
      (dotProduct w' (A *ᵥ w t) + dotProduct (w t) (A *ᵥ w')) t :=
    hdot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [dotProduct])
  have hsymm : dotProduct (w t) (A *ᵥ w') = dotProduct w' (A *ᵥ w t) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hA.eq]
  rw [show dotProduct w' (A *ᵥ w t) = (1 / 2) *
    (dotProduct w' (A *ᵥ w t) + dotProduct (w t) (A *ᵥ w')) by rw [hsymm]; ring]
  exact hdot'.const_mul (1 / 2)
/-- **Mechanical energy dissipation identity**: along any differentiable trajectory solving
$\mathbf{M} \ddot{\mathbf{u}}(t) + \mathbf{C} \dot{\mathbf{u}}(t) + \mathbf{K} \mathbf{u}(t) = 0$
with symmetric $\mathbf{M}, \mathbf{K}$, the energy derivative is
$-\dot{\mathbf{u}}(t)^T (\mathbf{C} \dot{\mathbf{u}}(t))$. -/
theorem hasDerivAt_mdofMechanicalEnergy {S : ℕ} {M C K : Matrix (Fin S) (Fin S) ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) {u u' : ℝ → Fin S → ℝ} {u'' : Fin S → ℝ} {t : ℝ}
    (hu : ∀ r : Fin S, HasDerivAt (fun s ↦ u s r) (u' t r) t)
    (hu' : ∀ r : Fin S, HasDerivAt (fun s ↦ u' s r) (u'' r) t)
    (hode : M *ᵥ u'' + C *ᵥ u' t + K *ᵥ u t = 0) : HasDerivAt
      (fun s ↦ (1 / 2) * dotProduct (u' s) (M *ᵥ u' s) + (1 / 2) * dotProduct (u s) (K *ᵥ u s))
      (-dotProduct (u' t) (C *ᵥ u' t)) t := by
  have hsymm_kin : dotProduct u'' (M *ᵥ u' t) = dotProduct (u' t) (M *ᵥ u'') := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hM.eq]
  have hmk : M *ᵥ u'' + K *ᵥ u t = -(C *ᵥ u' t) := funext fun r ↦ by
    have hr := congrFun hode r; simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hr ⊢
    linarith
  rw [show -dotProduct (u' t) (C *ᵥ u' t) = dotProduct u'' (M *ᵥ u' t) +
    dotProduct (u' t) (K *ᵥ u t) by rw [hsymm_kin, ← dotProduct_add, hmk, dotProduct_neg]]
  exact ((hasDerivAt_half_dotProduct_symm hM hu').add
    (hasDerivAt_half_dotProduct_symm hK hu)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
/-- **Nonpositive energy rate under positive-semidefinite damping**: whenever `C.PosSemidef`,
$-\dot{\mathbf{u}}(t)^T (\mathbf{C} \dot{\mathbf{u}}(t)) \le 0$. -/
theorem deriv_mdofMechanicalEnergy_nonpos {S : ℕ} {C : Matrix (Fin S) (Fin S) ℝ}
    (hC : C.PosSemidef) (v : Fin S → ℝ) : -dotProduct v (C *ᵥ v) ≤ 0 := by
  have h := hC.dotProduct_mulVec_nonneg v; rw [star_trivial] at h; linarith
/-- **Monotone mechanical energy decay on intervals** under `C.PosSemidef`. -/
theorem mdofMechanicalEnergy_antitoneOn {S : ℕ} {M C K : Matrix (Fin S) (Fin S) ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hC : C.PosSemidef) {I : Set ℝ} (hI : Convex ℝ I)
    {u u' u'' : ℝ → Fin S → ℝ} (hu : ∀ t ∈ I, ∀ r : Fin S, HasDerivAt (fun s ↦ u s r) (u' t r) t)
    (hu' : ∀ t ∈ I, ∀ r : Fin S, HasDerivAt (fun s ↦ u' s r) (u'' t r) t)
    (hode : ∀ t ∈ I, M *ᵥ u'' t + C *ᵥ u' t + K *ᵥ u t = 0) :
    AntitoneOn (fun s ↦ mdofMechanicalEnergy M K (u s) (u' s)) I := by
  have hderiv := fun t ht ↦ hasDerivAt_mdofMechanicalEnergy hM hK (hu t ht) (hu' t ht) (hode t ht)
  exact antitoneOn_of_hasDerivWithinAt_nonpos hI
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun t _ ↦ deriv_mdofMechanicalEnergy_nonpos hC (u' t))
end ShearBuildingMatrices

/-! ### 2. Five-Dimensional Random Parameter Space and Fundamental Period Benchmark -/

section FiveDimensionalParameterSpace
/-- Marginal probability laws of $(k_1, k_2, k_3, \alpha, \beta)$ for the three-story building. -/
noncomputable def threeStoryMarginalLaw (r : Fin 5) : Measure ℝ :=
  if r = 0 then intervalBetaMeasure (850 * 10 ^ 3) (1150 * 10 ^ 3) 2 5
  else if r = 1 ∨ r = 2 then intervalBetaMeasure (680 * 10 ^ 3) (920 * 10 ^ 3) 2 5
  else if r = 3 then TauCeti.Probability.uniformMeasure (4 / 10) (7 / 10)
  else TauCeti.Probability.uniformMeasure (4 / 10000) (7 / 10000)
theorem threeStoryMarginalLaw_def (r : Fin 5) : threeStoryMarginalLaw r =
  if r = 0 then intervalBetaMeasure (850 * 10 ^ 3) (1150 * 10 ^ 3) 2 5
  else if r = 1 ∨ r = 2 then intervalBetaMeasure (680 * 10 ^ 3) (920 * 10 ^ 3) 2 5
  else if r = 3 then TauCeti.Probability.uniformMeasure (4 / 10) (7 / 10)
  else TauCeti.Probability.uniformMeasure (4 / 10000) (7 / 10000) := rfl
@[simp, grind =] theorem threeStoryMarginalLaw_zero :
    threeStoryMarginalLaw 0 = intervalBetaMeasure (850 * 10 ^ 3) (1150 * 10 ^ 3) 2 5 := rfl
@[simp, grind =] theorem threeStoryMarginalLaw_one :
    threeStoryMarginalLaw 1 = intervalBetaMeasure (680 * 10 ^ 3) (920 * 10 ^ 3) 2 5 := rfl
@[simp, grind =] theorem threeStoryMarginalLaw_two :
    threeStoryMarginalLaw 2 = intervalBetaMeasure (680 * 10 ^ 3) (920 * 10 ^ 3) 2 5 := rfl
@[simp, grind =] theorem threeStoryMarginalLaw_three :
    threeStoryMarginalLaw 3 = TauCeti.Probability.uniformMeasure (4 / 10) (7 / 10) := rfl
@[simp, grind =] theorem threeStoryMarginalLaw_four :
    threeStoryMarginalLaw 4 = TauCeti.Probability.uniformMeasure (4 / 10000) (7 / 10000) := rfl
/-- Five-dimensional product probability measure $\mu = \bigotimes_{r=0}^4 \mu_r$ on `Fin 5 → ℝ`. -/
noncomputable def threeStoryProductMeasure : Measure (Fin 5 → ℝ) := Measure.pi threeStoryMarginalLaw
theorem threeStoryProductMeasure_def :
    threeStoryProductMeasure = Measure.pi threeStoryMarginalLaw := rfl
/-- Each marginal factor `threeStoryMarginalLaw r` is a probability measure. -/
instance instIsProbabilityMeasureThreeStoryMarginalLaw (r : Fin 5) :
    IsProbabilityMeasure (threeStoryMarginalLaw r) := by fin_cases r <;> first
  | exact isProbabilityMeasure_intervalBetaMeasure (by norm_num) (by norm_num)
  | exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
/-- The five-dimensional product law `threeStoryProductMeasure` is a probability measure. -/
instance instIsProbabilityMeasureThreeStoryProductMeasure :
    IsProbabilityMeasure threeStoryProductMeasure := by
  rw [threeStoryProductMeasure_def]; infer_instance
/-- Explicit probability-measure theorem for `threeStoryProductMeasure`. -/
theorem isProbabilityMeasure_threeStoryProductMeasure :
    IsProbabilityMeasure threeStoryProductMeasure := inferInstance
private lemma integral_coord_threeStoryProductMeasure (r : Fin 5) :
    ∫ xi, xi r ∂threeStoryProductMeasure = ∫ x, x ∂(threeStoryMarginalLaw r) := by
  rw [threeStoryProductMeasure_def]
  exact (MeasureTheory.measurePreserving_eval threeStoryMarginalLaw r).hasLaw.integral_comp
    measurable_id.aestronglyMeasurable
/-- Exact expected first-story stiffness $\mathbf{E}[k_1] = 6550000 / 7\,\mathrm{kN/m}$. -/
theorem threeStory_integral_k1 : ∫ xi, xi 0 ∂threeStoryProductMeasure = 6550000 / 7 := by
  rw [integral_coord_threeStoryProductMeasure 0, threeStoryMarginalLaw_zero,
    integral_id_intervalBetaMeasure (by norm_num) (by norm_num)]; norm_num
/-- Exact expected second-story stiffness $\mathbf{E}[k_2] = 5240000 / 7\,\mathrm{kN/m}$. -/
theorem threeStory_integral_k2 : ∫ xi, xi 1 ∂threeStoryProductMeasure = 5240000 / 7 := by
  rw [integral_coord_threeStoryProductMeasure 1, threeStoryMarginalLaw_one,
    integral_id_intervalBetaMeasure (by norm_num) (by norm_num)]; norm_num
/-- Exact expected third-story stiffness $\mathbf{E}[k_3] = 5240000 / 7\,\mathrm{kN/m}$. -/
theorem threeStory_integral_k3 : ∫ xi, xi 2 ∂threeStoryProductMeasure = 5240000 / 7 := by
  rw [integral_coord_threeStoryProductMeasure 2, threeStoryMarginalLaw_two,
    integral_id_intervalBetaMeasure (by norm_num) (by norm_num)]; norm_num
/-- Exact expected mass-proportional Rayleigh damping coefficient $\mathbf{E}[\alpha] = 11 / 20$. -/
theorem threeStory_integral_alpha : ∫ xi, xi 3 ∂threeStoryProductMeasure = 11 / 20 := by
  rw [integral_coord_threeStoryProductMeasure 3, threeStoryMarginalLaw_three,
    TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]; norm_num
/-- Exact expected stiffness-proportional Rayleigh coefficient $\mathbf{E}[\beta] = 11 / 20000$. -/
theorem threeStory_integral_beta : ∫ xi, xi 4 ∂threeStoryProductMeasure = 11 / 20000 := by
  rw [integral_coord_threeStoryProductMeasure 4, threeStoryMarginalLaw_four,
    TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]; norm_num
/-- Lower endpoint vector of the five-dimensional support box of `threeStoryProductMeasure`. -/
noncomputable def threeStoryLowerBounds : Fin 5 → ℝ :=
  ![850 * 10 ^ 3, 680 * 10 ^ 3, 680 * 10 ^ 3, 4 / 10, 4 / 10000]
theorem threeStoryLowerBounds_def : threeStoryLowerBounds =
    ![850 * 10 ^ 3, 680 * 10 ^ 3, 680 * 10 ^ 3, 4 / 10, 4 / 10000] := rfl
/-- Upper endpoint vector of the five-dimensional support box of `threeStoryProductMeasure`. -/
noncomputable def threeStoryUpperBounds : Fin 5 → ℝ :=
  ![1150 * 10 ^ 3, 920 * 10 ^ 3, 920 * 10 ^ 3, 7 / 10, 7 / 10000]
theorem threeStoryUpperBounds_def : threeStoryUpperBounds =
    ![1150 * 10 ^ 3, 920 * 10 ^ 3, 920 * 10 ^ 3, 7 / 10, 7 / 10000] := rfl
private lemma ae_mem_Icc_intervalBetaMeasure {a b : ℝ} (hab : a < b) (α β : ℝ) :
    ∀ᵐ x ∂(intervalBetaMeasure a b α β), x ∈ Set.Icc a b := by
  simp only [Set.mem_Icc]; rw [intervalBetaMeasure_def, ae_map_iff (by fun_prop) measurableSet_Icc]
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with x hx
  have hba : 0 < b - a := sub_pos.mpr hab; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
private lemma ae_mem_Icc_threeStoryMarginalLaw (r : Fin 5) : ∀ᵐ x ∂(threeStoryMarginalLaw r),
    x ∈ Set.Icc (threeStoryLowerBounds r) (threeStoryUpperBounds r) := by
  rw [threeStoryLowerBounds_def, threeStoryUpperBounds_def]; fin_cases r <;> first
    | exact ae_mem_Icc_intervalBetaMeasure (by norm_num) 2 5
    | exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ Set.Ioc_subset_Icc_self h
/-- Almost-everywhere concentration of `threeStoryProductMeasure` on its compact support hypercube.
-/
theorem ae_mem_randomHypercube_threeStoryProductMeasure : ∀ᵐ xi ∂threeStoryProductMeasure,
    xi ∈ randomHypercube threeStoryLowerBounds threeStoryUpperBounds := by
  rw [threeStoryProductMeasure_def]
  have hall : ∀ r : Fin 5, ∀ᵐ xi ∂(Measure.pi threeStoryMarginalLaw),
      xi r ∈ Set.Icc (threeStoryLowerBounds r) (threeStoryUpperBounds r) :=
    fun r ↦ (Measure.quasiMeasurePreserving_eval threeStoryMarginalLaw r).ae
      (ae_mem_Icc_threeStoryMarginalLaw r)
  rw [← Filter.eventually_all] at hall
  filter_upwards [hall] with xi hxi; exact mem_randomHypercube_iff.mpr hxi
/-- Almost-everywhere strict positivity `0 < xi r` of all five structural parameters. -/
theorem ae_pos_threeStoryProductMeasure :
    ∀ᵐ xi ∂threeStoryProductMeasure, ∀ r : Fin 5, 0 < xi r := by
  filter_upwards [ae_mem_randomHypercube_threeStoryProductMeasure] with xi hxi r
  have hpos : 0 < threeStoryLowerBounds r := by
    rw [threeStoryLowerBounds_def]; fin_cases r <;> norm_num
  exact lt_of_lt_of_le hpos ((mem_randomHypercube_iff.mp hxi) r).1
/-- Almost-everywhere strict positive-definiteness of the random stiffness matrix. -/
theorem ae_posDef_threeStoryStiffnessMatrix :
    ∀ᵐ xi ∂threeStoryProductMeasure, (threeStoryStiffnessMatrix (xi 0) (xi 1) (xi 2)).PosDef := by
  filter_upwards [ae_pos_threeStoryProductMeasure] with xi hxi
  exact threeStoryStiffnessMatrix_posDef (hxi 0) (hxi 1) (hxi 2)
/-- Almost-everywhere strict positive-definiteness of the random Rayleigh damping matrix ($m=500$).
-/
theorem ae_posDef_threeStoryRayleighDamping : ∀ᵐ xi ∂threeStoryProductMeasure,
    (threeStoryRayleighDamping 500 (xi 3) (xi 4) (xi 0) (xi 1) (xi 2)).PosDef := by
  filter_upwards [ae_pos_threeStoryProductMeasure] with xi hxi
  exact threeStoryRayleighDamping_posDef (by norm_num) (hxi 3).le (hxi 4).le (Or.inl (hxi 3))
    (hxi 0) (hxi 1) (hxi 2)
/-- Characteristic determinant $\det(\omega^2 \mathbf{M} - \mathbf{K}(\mathbf{E}[k]))$ at
$m = 500\,\mathrm{Mg}$ and expected story stiffnesses. -/
noncomputable def threeStoryMeanCharDet (ω : ℝ) : ℝ := ((ω ^ 2) • threeStoryMassMatrix 500 -
  threeStoryStiffnessMatrix (6550000 / 7) (5240000 / 7) (5240000 / 7)).det
theorem threeStoryMeanCharDet_def (ω : ℝ) : threeStoryMeanCharDet ω =
  ((ω ^ 2) • threeStoryMassMatrix 500 -
    threeStoryStiffnessMatrix (6550000 / 7) (5240000 / 7) (5240000 / 7)).det := rfl
/-- Exact cubic polynomial expansion of `threeStoryMeanCharDet ω` in $\lambda = \omega^2$. -/
theorem threeStoryMeanCharDet_eq_poly (ω : ℝ) : threeStoryMeanCharDet ω =
    125000000 * (ω ^ 2) ^ 3 - 982500000000 * (ω ^ 2) ^ 2 +
      (92669400000000000 / 49) * (ω ^ 2) - 179847280000000000000 / 343 := by
  rw [threeStoryMeanCharDet_def, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, threeStoryMassMatrix_apply,
    threeStoryStiffnessMatrix_apply]; norm_num; ring
private lemma meanCharPoly_strictMonoOn :
    StrictMonoOn (fun lam : ℝ ↦ 125000000 * lam ^ 3 - 982500000000 * lam ^ 2 +
      (92669400000000000 / 49) * lam - 179847280000000000000 / 343) (Set.Icc 0 400) := by
  intro x hx y hy hxy
  have hdiff : (125000000 * y ^ 3 - 982500000000 * y ^ 2 + (92669400000000000 / 49) * y -
      179847280000000000000 / 343) - (125000000 * x ^ 3 - 982500000000 * x ^ 2 +
      (92669400000000000 / 49) * x - 179847280000000000000 / 343) =
    (y - x) * (125000000 * (y ^ 2 + y * x + x ^ 2) - 982500000000 * (y + x) +
      92669400000000000 / 49) := by ring
  have hpos := mul_pos (sub_pos.mpr hxy) (show 0 < 125000000 * (y ^ 2 + y * x + x ^ 2) -
    982500000000 * (y + x) + 92669400000000000 / 49 by nlinarith [hx.1, hx.2, hy.1, hy.2])
  dsimp only; linarith
private lemma threeStoryMeanCharDet_strictMonoOn :
    StrictMonoOn threeStoryMeanCharDet (Set.Icc 0 20) := by
  intro x hx y hy hxy; rw [threeStoryMeanCharDet_eq_poly, threeStoryMeanCharDet_eq_poly]
  exact meanCharPoly_strictMonoOn ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
    ⟨sq_nonneg y, by nlinarith [hy.1, hy.2]⟩ (by nlinarith [hx.1, hxy])
/-- At period $T = 0.345\,\mathrm{s}$ ($\omega = 2\pi / 0.345$), `threeStoryMeanCharDet < 0`. -/
theorem threeStoryMeanCharDet_neg_at_0345 :
    threeStoryMeanCharDet (2 * Real.pi / (345 / 1000)) < 0 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  have hω_lt : 2 * Real.pi / (345 / 1000) < 2 * 3.1416 / (345 / 1000) := by nlinarith
  have hmono := meanCharPoly_strictMonoOn ⟨sq_nonneg (2 * Real.pi / (345 / 1000)), by nlinarith⟩
    ⟨by norm_num, by norm_num⟩ (by nlinarith : (2 * Real.pi / (345 / 1000)) ^ 2 < 332)
  dsimp only at hmono; rw [threeStoryMeanCharDet_eq_poly]
  linarith [show (125000000 : ℝ) * 332 ^ 3 - 982500000000 * 332 ^ 2 +
    (92669400000000000 / 49) * 332 - 179847280000000000000 / 343 < 0 by norm_num]
/-- At period $T = 0.36\,\mathrm{s}$ ($\omega = 2\pi / 0.36$), `threeStoryMeanCharDet < 0`. -/
theorem threeStoryMeanCharDet_neg_at_036 :
    threeStoryMeanCharDet (2 * Real.pi / (36 / 100)) < 0 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  exact (threeStoryMeanCharDet_strictMonoOn ⟨by positivity, by linarith⟩
    ⟨by positivity, by linarith⟩ (by linarith)).trans threeStoryMeanCharDet_neg_at_0345
/-- At period $T = 0.344\,\mathrm{s}$ ($\omega = 2\pi / 0.344$), `0 < threeStoryMeanCharDet`. -/
theorem threeStoryMeanCharDet_pos_at_0344 :
    0 < threeStoryMeanCharDet (2 * Real.pi / (344 / 1000)) := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  have hω_gt : 2 * 3.1415 / (344 / 1000) < 2 * Real.pi / (344 / 1000) := by nlinarith
  have hω_lt : 2 * Real.pi / (344 / 1000) < 2 * 3.1416 / (344 / 1000) := by nlinarith
  have hmono := meanCharPoly_strictMonoOn ⟨(by norm_num : (0 : ℝ) ≤ 333), by norm_num⟩
    ⟨sq_nonneg _, by nlinarith⟩ (by nlinarith : (333 : ℝ) < (2 * Real.pi / (344 / 1000)) ^ 2)
  dsimp only at hmono; rw [threeStoryMeanCharDet_eq_poly]
  linarith [show (0 : ℝ) < 125000000 * 333 ^ 3 - 982500000000 * 333 ^ 2 +
    (92669400000000000 / 49) * 333 - 179847280000000000000 / 343 by norm_num]
/-- At period $T = 0.32\,\mathrm{s}$ ($\omega = 2\pi / 0.32$), `0 < threeStoryMeanCharDet`. -/
theorem threeStoryMeanCharDet_pos_at_032 :
    0 < threeStoryMeanCharDet (2 * Real.pi / (32 / 100)) := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  exact threeStoryMeanCharDet_pos_at_0344.trans (threeStoryMeanCharDet_strictMonoOn
    ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith))
/-- Classical Rayleigh modal damping ratio $\alpha / (2\omega) + \beta\omega / 2$. -/
noncomputable def rayleighModalDampingRatio (α β ω : ℝ) : ℝ := α / (2 * ω) + β * ω / 2
theorem rayleighModalDampingRatio_def (α β ω : ℝ) :
    rayleighModalDampingRatio α β ω = α / (2 * ω) + β * ω / 2 := rfl
/-- **Fundamental period and Rayleigh damping benchmark at expected parameters**: at $m = 500$ and
$(\mathbf{E}[k_1], \mathbf{E}[k_2], \mathbf{E}[k_3])$, there exists a smallest positive frequency
$\omega_1 > 0$ with $\det(\omega_1^2 \mathbf{M} - \mathbf{K}(\mathbf{E}[k])) = 0$, period
$T_1 = 2\pi / \omega_1 \in (0.344, 0.345) \subseteq (0.32, 0.36)\,\mathrm{s}$, and damping ratio
within $10^{-3}$ of $2\%$. -/
theorem exists_threeStoryFundamentalPeriod :
    ∃ ω₁ : ℝ, 0 < ω₁ ∧ ((ω₁ ^ 2) • threeStoryMassMatrix 500 -
        threeStoryStiffnessMatrix (∫ xi, xi 0 ∂threeStoryProductMeasure)
          (∫ xi, xi 1 ∂threeStoryProductMeasure) (∫ xi, xi 2 ∂threeStoryProductMeasure)).det = 0 ∧
      (∀ ω : ℝ, 0 ≤ ω → ω < ω₁ → threeStoryMeanCharDet ω < 0) ∧
      2 * Real.pi / ω₁ ∈ Set.Ioo (344 / 1000 : ℝ) (345 / 1000) ∧
      2 * Real.pi / ω₁ ∈ Set.Ioo (32 / 100 : ℝ) (36 / 100) ∧
      |rayleighModalDampingRatio (∫ xi, xi 3 ∂threeStoryProductMeasure)
          (∫ xi, xi 4 ∂threeStoryProductMeasure) ω₁ - 2 / 100| < 1 / 1000 := by
  set a : ℝ := 2 * Real.pi / (345 / 1000); set b : ℝ := 2 * Real.pi / (344 / 1000)
  have hpi_gt := Real.pi_gt_d4; have hpi_lt := Real.pi_lt_d4
  have hcont : ContinuousOn threeStoryMeanCharDet (Set.Icc a b) := (show Continuous
    threeStoryMeanCharDet by rw [funext threeStoryMeanCharDet_eq_poly]; fun_prop).continuousOn
  obtain ⟨ω₁, hω₁_mem, hω₁_eq⟩ := intermediate_value_Icc (by dsimp [a, b]; linarith) hcont
    ⟨threeStoryMeanCharDet_neg_at_0345.le, threeStoryMeanCharDet_pos_at_0344.le⟩
  have hω₁_gt_a : a < ω₁ := lt_of_le_of_ne hω₁_mem.1 fun h ↦
    threeStoryMeanCharDet_neg_at_0345.ne (by change threeStoryMeanCharDet a = 0; rw [h, hω₁_eq])
  have hω₁_lt_b : ω₁ < b := lt_of_le_of_ne hω₁_mem.2 fun h ↦
    threeStoryMeanCharDet_pos_at_0344.ne' (by change threeStoryMeanCharDet b = 0; rw [← h, hω₁_eq])
  have hω₁_pos : 0 < ω₁ := lt_trans (by positivity) hω₁_gt_a
  have hb_le : b ≤ 20 := by dsimp [b]; linarith
  have hT_gt : (344 / 1000 : ℝ) < 2 * Real.pi / ω₁ := by
    rw [lt_div_iff₀ hω₁_pos]; dsimp [b] at hω₁_lt_b; linarith
  have hT_lt : 2 * Real.pi / ω₁ < (345 / 1000 : ℝ) := by
    rw [div_lt_iff₀ hω₁_pos]; dsimp [a] at hω₁_gt_a; linarith
  have hω₁_lo : (1821 / 100 : ℝ) < ω₁ := lt_trans (by dsimp [a]; linarith) hω₁_gt_a
  have hω₁_hi : ω₁ < (1827 / 100 : ℝ) := lt_trans hω₁_lt_b (by dsimp [b]; linarith)
  refine ⟨ω₁, hω₁_pos, ?_, fun ω hω0 hω_lt ↦ (threeStoryMeanCharDet_strictMonoOn
    ⟨hω0, hω_lt.le.trans (hω₁_lt_b.le.trans hb_le)⟩ ⟨hω₁_pos.le, hω₁_lt_b.le.trans hb_le⟩
    hω_lt).trans_eq hω₁_eq, ⟨hT_gt, hT_lt⟩, ⟨by linarith, by linarith⟩, ?_⟩
  · rw [threeStory_integral_k1, threeStory_integral_k2, threeStory_integral_k3,
      ← threeStoryMeanCharDet_def]; exact hω₁_eq
  · rw [threeStory_integral_alpha, threeStory_integral_beta, rayleighModalDampingRatio_def, abs_lt]
    have h4ω : 0 < 2 * ω₁ * 2 := by positivity
    rw [div_add_div _ _ (by positivity) two_ne_zero, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ h4ω, div_lt_iff₀ h4ω]; exact ⟨by nlinarith, by nlinarith⟩
end FiveDimensionalParameterSpace

/-! ### 3. Stochastic Galerkin Projection of the MDOF System -/

section MdofGalerkinProjection
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}

/-- Normalized modal mass block $\mathbf{M}^i_j = (\langle \Psi_i, \Psi_j \rangle /
\langle \Psi_i, \Psi_i \rangle)\, \mathbf{M}$. -/
noncomputable def mdofModalMass {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ) (i j : Fin (P + 1)) :
    Matrix (Fin 3) (Fin 3) ℝ := (⟪Ψ i, Ψ j⟫_ℝ / ⟪Ψ i, Ψ i⟫_ℝ) • threeStoryMassMatrix m
theorem mdofModalMass_def {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ) (i j : Fin (P + 1)) :
    mdofModalMass Ψ m i j = (⟪Ψ i, Ψ j⟫_ℝ / ⟪Ψ i, Ψ i⟫_ℝ) • threeStoryMassMatrix m := rfl
@[simp, grind =] theorem mdofModalMass_apply {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ)
    (i j : Fin (P + 1)) (r s : Fin 3) : mdofModalMass Ψ m i j r s =
    (⟪Ψ i, Ψ j⟫_ℝ / ⟪Ψ i, Ψ i⟫_ℝ) * threeStoryMassMatrix m r s := by
  rw [mdofModalMass_def, Matrix.smul_apply, smul_eq_mul]
/-- Normalized $3 \times 3$ modal stiffness block $\mathbf{K}^i_j$. -/
noncomputable def mdofModalStiffness {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (k₁ k₂ k₃ : Ξ → ℝ)
    (i j : Fin (P + 1)) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r s ↦ (∫ xi, Ψ i xi *
      (threeStoryStiffnessMatrix (k₁ xi) (k₂ xi) (k₃ xi) r s * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ
theorem mdofModalStiffness_def {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (k₁ k₂ k₃ : Ξ → ℝ) (i j : Fin (P + 1)) :
    mdofModalStiffness Ψ k₁ k₂ k₃ i j = Matrix.of fun r s ↦ (∫ xi, Ψ i xi *
      (threeStoryStiffnessMatrix (k₁ xi) (k₂ xi) (k₃ xi) r s * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ := rfl
@[simp, grind =] theorem mdofModalStiffness_apply {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (k₁ k₂ k₃ : Ξ → ℝ)
    (i j : Fin (P + 1)) (r s : Fin 3) : mdofModalStiffness Ψ k₁ k₂ k₃ i j r s = (∫ xi, Ψ i xi *
      (threeStoryStiffnessMatrix (k₁ xi) (k₂ xi) (k₃ xi) r s * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ := rfl
/-- Normalized $3 \times 3$ modal Rayleigh damping block $\mathbf{C}^i_j$. -/
noncomputable def mdofModalDamping {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ) (α β k₁ k₂ k₃ : Ξ → ℝ)
    (i j : Fin (P + 1)) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r s ↦ (∫ xi, Ψ i xi *
      (threeStoryRayleighDamping m (α xi) (β xi) (k₁ xi) (k₂ xi) (k₃ xi) r s * Ψ j xi) ∂μ) /
    ⟪Ψ i, Ψ i⟫_ℝ
theorem mdofModalDamping_def {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ) (α β k₁ k₂ k₃ : Ξ → ℝ)
    (i j : Fin (P + 1)) : mdofModalDamping Ψ m α β k₁ k₂ k₃ i j = Matrix.of fun r s ↦ (∫ xi,
      Ψ i xi * (threeStoryRayleighDamping m (α xi) (β xi) (k₁ xi) (k₂ xi) (k₃ xi) r s *
        Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ := rfl
@[simp, grind =] theorem mdofModalDamping_apply {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ)
    (α β k₁ k₂ k₃ : Ξ → ℝ) (i j : Fin (P + 1)) (r s : Fin 3) :
    mdofModalDamping Ψ m α β k₁ k₂ k₃ i j r s = (∫ xi, Ψ i xi *
      (threeStoryRayleighDamping m (α xi) (β xi) (k₁ xi) (k₂ xi) (k₃ xi) r s * Ψ j xi) ∂μ) /
    ⟪Ψ i, Ψ i⟫_ℝ := rfl
/-- Normalized modal seismic load vector $\mathbf{p}^i(t) \in \mathbb{R}^3$. -/
noncomputable def mdofModalLoad {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ) (u_g_dd : ℝ → ℝ) (t : ℝ)
    (i : Fin (P + 1)) : Fin 3 → ℝ := fun r ↦ (∫ xi, Ψ i xi *
      (-(threeStoryMassMatrix m *ᵥ threeStoryInfluenceVec) r * u_g_dd t) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ
theorem mdofModalLoad_def {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ) (u_g_dd : ℝ → ℝ) (t : ℝ)
    (i : Fin (P + 1)) : mdofModalLoad Ψ m u_g_dd t i = fun r ↦ (∫ xi, Ψ i xi *
      (-(threeStoryMassMatrix m *ᵥ threeStoryInfluenceVec) r * u_g_dd t) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ := rfl
@[simp, grind =] theorem mdofModalLoad_apply {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ) (u_g_dd : ℝ → ℝ)
    (t : ℝ) (i : Fin (P + 1)) (r : Fin 3) : mdofModalLoad Ψ m u_g_dd t i r = (∫ xi, Ψ i xi *
      (-(threeStoryMassMatrix m *ᵥ threeStoryInfluenceVec) r * u_g_dd t) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ := rfl
/-- **Kronecker-delta modal mass identity**: $\mathbf{M}^i_j = \mathbf{M}\, \delta^i_j$. -/
theorem mdofModalMass_eq_kronecker [IsFiniteMeasure μ] {P : ℕ} {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (m : ℝ) (i j : Fin (P + 1)) :
    mdofModalMass Ψ m i j = if i = j then threeStoryMassMatrix m else 0 := by
  rw [mdofModalMass_def, inner_eq_ite_of_isRandomOrthogonalFamily hΨ (i : ℕ) (j : ℕ)]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl,
      div_self (inner_self_pos_of_isRandomOrthogonalFamily hΨ i).ne', one_smul]
  · rw [ite_eq_right (fun h ↦ hij (Fin.ext h)), ite_eq_right hij, zero_div, zero_smul]
/-- **Kronecker-zero modal load**: $\mathbf{p}^i(t) = -\ddot{u}_g(t)\,(\mathbf{M}
\boldsymbol{\iota})\,\delta^i_0$. -/
theorem mdofModalLoad_eq_kronecker_zero [IsFiniteMeasure μ] {P : ℕ} {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (m : ℝ) (u_g_dd : ℝ → ℝ) (t : ℝ) (i : Fin (P + 1)) :
    mdofModalLoad Ψ m u_g_dd t i = if (i : ℕ) = 0 then
      -(u_g_dd t) • (threeStoryMassMatrix m *ᵥ threeStoryInfluenceVec) else 0 := by
  ext r; rw [mdofModalLoad_apply, integral_mul_const]
  obtain ⟨hΨ0, _, _⟩ := isRandomOrthogonalFamily_iff.mp hΨ; by_cases hi : (i : ℕ) = 0
  · rw [ite_eq_left hi, hi, ← inner_rfsUnit_left (Ψ 0), ← hΨ0,
      mul_div_cancel_left₀ _ (inner_self_pos_of_isRandomOrthogonalFamily hΨ 0).ne']
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [ite_eq_right hi, Pi.zero_apply, integral_eq_zero_of_pos hΨ (Nat.pos_of_ne_zero hi),
      zero_mul, zero_div]
private lemma integral_linComb3 {f₁ f₂ f₃ : Ξ → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (e₁ e₂ e₃ : ℝ) : ∫ xi, (e₁ * f₁ xi + e₂ * f₂ xi) + e₃ * f₃ xi ∂μ =
      e₁ * ∫ xi, f₁ xi ∂μ + e₂ * ∫ xi, f₂ xi ∂μ + e₃ * ∫ xi, f₃ xi ∂μ := by
  have h12 : Integrable (fun xi ↦ e₁ * f₁ xi + e₂ * f₂ xi) μ :=
    (h₁.const_mul e₁).add (h₂.const_mul e₂)
  rw [integral_add h12 (h₃.const_mul e₃), integral_add (h₁.const_mul e₁) (h₂.const_mul e₂),
    integral_const_mul, integral_const_mul, integral_const_mul]
/-- **Exact three-element decomposition of $\mathbf{K}^i_j$** into `shearElem1`, `shearElem2`, and
`shearElem3`. -/
theorem mdofModalStiffness_eq_elem_sum {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) {k₁ k₂ k₃ : Ξ → ℝ}
    {i j : Fin (P + 1)} (hk₁ : Integrable (fun xi ↦ Ψ i xi * (k₁ xi * Ψ j xi)) μ)
    (hk₂ : Integrable (fun xi ↦ Ψ i xi * (k₂ xi * Ψ j xi)) μ)
    (hk₃ : Integrable (fun xi ↦ Ψ i xi * (k₃ xi * Ψ j xi)) μ) : mdofModalStiffness Ψ k₁ k₂ k₃ i j =
      ((∫ xi, Ψ i xi * (k₁ xi * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) • shearElem1 +
        ((∫ xi, Ψ i xi * (k₂ xi * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) • shearElem2 +
        ((∫ xi, Ψ i xi * (k₃ xi * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) • shearElem3 := by
  ext r s; simp only [mdofModalStiffness_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set e₁ : ℝ := shearElem1 r s; set e₂ : ℝ := shearElem2 r s; set e₃ : ℝ := shearElem3 r s
  rw [show (fun xi ↦ Ψ i xi * (threeStoryStiffnessMatrix (k₁ xi) (k₂ xi) (k₃ xi) r s * Ψ j xi)) =
    fun xi ↦ (e₁ * (Ψ i xi * (k₁ xi * Ψ j xi)) + e₂ * (Ψ i xi * (k₂ xi * Ψ j xi))) +
      e₃ * (Ψ i xi * (k₃ xi * Ψ j xi)) from funext fun xi ↦ by
        rw [threeStoryStiffnessMatrix_eq_elem_sum]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e₁, e₂, e₃]; ring,
    integral_linComb3 hk₁ hk₂ hk₃ e₁ e₂ e₃]; ring
/-- **Exact four-term decomposition of $\mathbf{C}^i_j$** into `m • 1`, `shearElem1`, `shearElem2`,
and `shearElem3`. -/
theorem mdofModalDamping_eq_elem_sum {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ) {α β k₁ k₂ k₃ : Ξ → ℝ}
    {i j : Fin (P + 1)} (hα : Integrable (fun xi ↦ Ψ i xi * (α xi * Ψ j xi)) μ)
    (hβk₁ : Integrable (fun xi ↦ Ψ i xi * ((β xi * k₁ xi) * Ψ j xi)) μ)
    (hβk₂ : Integrable (fun xi ↦ Ψ i xi * ((β xi * k₂ xi) * Ψ j xi)) μ)
    (hβk₃ : Integrable (fun xi ↦ Ψ i xi * ((β xi * k₃ xi) * Ψ j xi)) μ) :
    mdofModalDamping Ψ m α β k₁ k₂ k₃ i j =
      ((∫ xi, Ψ i xi * (α xi * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) • (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
        ((∫ xi, Ψ i xi * ((β xi * k₁ xi) * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) • shearElem1 +
        ((∫ xi, Ψ i xi * ((β xi * k₂ xi) * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) • shearElem2 +
        ((∫ xi, Ψ i xi * ((β xi * k₃ xi) * Ψ j xi) ∂μ) / ⟪Ψ i, Ψ i⟫_ℝ) • shearElem3 := by
  ext r s; simp only [mdofModalDamping_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set e₀ : ℝ := m * (1 : Matrix (Fin 3) (Fin 3) ℝ) r s
  set e₁ : ℝ := shearElem1 r s; set e₂ : ℝ := shearElem2 r s; set e₃ : ℝ := shearElem3 r s
  have h123 : Integrable (fun xi ↦ (e₁ * (Ψ i xi * ((β xi * k₁ xi) * Ψ j xi)) +
      e₂ * (Ψ i xi * ((β xi * k₂ xi) * Ψ j xi))) + e₃ * (Ψ i xi * ((β xi * k₃ xi) * Ψ j xi))) μ :=
    ((hβk₁.const_mul e₁).add (hβk₂.const_mul e₂)).add (hβk₃.const_mul e₃)
  rw [show (fun xi ↦ Ψ i xi *
      (threeStoryRayleighDamping m (α xi) (β xi) (k₁ xi) (k₂ xi) (k₃ xi) r s * Ψ j xi)) =
      fun xi ↦ e₀ * (Ψ i xi * (α xi * Ψ j xi)) + ((e₁ * (Ψ i xi * ((β xi * k₁ xi) * Ψ j xi)) +
        e₂ * (Ψ i xi * ((β xi * k₂ xi) * Ψ j xi))) +
        e₃ * (Ψ i xi * ((β xi * k₃ xi) * Ψ j xi))) from funext fun xi ↦ by
          rw [threeStoryRayleighDamping_eq_elem_sum]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e₀, e₁, e₂, e₃]; ring,
    integral_add (hα.const_mul e₀) h123, integral_const_mul,
    integral_linComb3 hβk₁ hβk₂ hβk₃ e₁ e₂ e₃]; ring
private lemma integrable_cont_threeStory {g : (Fin 5 → ℝ) → ℝ} (hg : Continuous g)
    (f₁ f₂ : Lp ℝ 2 threeStoryProductMeasure) :
    Integrable (fun xi ↦ f₁ xi * (g xi * f₂ xi)) threeStoryProductMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc threeStoryLowerBounds threeStoryUpperBounds) hg.continuousOn
  refine integrable_mul_mul_of_bdd hg.aestronglyMeasurable (abs_nonneg C) ?_ f₁ f₂
  filter_upwards [ae_mem_randomHypercube_threeStoryProductMeasure] with xi hxi
  exact (hC xi ⟨fun i ↦ ((mem_randomHypercube_iff.mp hxi) i).1,
    fun i ↦ ((mem_randomHypercube_iff.mp hxi) i).2⟩).trans (le_abs_self C)
/-- Unconditional element decomposition of `mdofModalStiffness` on `threeStoryProductMeasure`. -/
theorem mdofModalStiffness_threeStoryProductMeasure_eq_elem_sum {P : ℕ}
    (Ψ : ℕ → Lp ℝ 2 threeStoryProductMeasure) (i j : Fin (P + 1)) :
    mdofModalStiffness Ψ (fun xi ↦ xi 0) (fun xi ↦ xi 1) (fun xi ↦ xi 2) i j =
      ((∫ xi, Ψ i xi * (xi 0 * Ψ j xi) ∂threeStoryProductMeasure) / ⟪Ψ i, Ψ i⟫_ℝ) • shearElem1 +
        ((∫ xi, Ψ i xi * (xi 1 * Ψ j xi) ∂threeStoryProductMeasure) / ⟪Ψ i, Ψ i⟫_ℝ) • shearElem2 +
        ((∫ xi, Ψ i xi * (xi 2 * Ψ j xi) ∂threeStoryProductMeasure) / ⟪Ψ i, Ψ i⟫_ℝ) • shearElem3 :=
  mdofModalStiffness_eq_elem_sum Ψ (integrable_cont_threeStory (continuous_apply 0) (Ψ i) (Ψ j))
    (integrable_cont_threeStory (continuous_apply 1) (Ψ i) (Ψ j))
    (integrable_cont_threeStory (continuous_apply 2) (Ψ i) (Ψ j))
/-- Unconditional four-term decomposition of `mdofModalDamping` on `threeStoryProductMeasure`. -/
theorem mdofModalDamping_threeStoryProductMeasure_eq_elem_sum {P : ℕ}
    (Ψ : ℕ → Lp ℝ 2 threeStoryProductMeasure) (m : ℝ) (i j : Fin (P + 1)) :
    mdofModalDamping Ψ m (fun xi ↦ xi 3) (fun xi ↦ xi 4) (fun xi ↦ xi 0) (fun xi ↦ xi 1)
        (fun xi ↦ xi 2) i j =
      ((∫ xi, Ψ i xi * (xi 3 * Ψ j xi) ∂threeStoryProductMeasure) / ⟪Ψ i, Ψ i⟫_ℝ) •
          (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
        ((∫ xi, Ψ i xi * ((xi 4 * xi 0) * Ψ j xi) ∂threeStoryProductMeasure) / ⟪Ψ i, Ψ i⟫_ℝ) •
          shearElem1 +
        ((∫ xi, Ψ i xi * ((xi 4 * xi 1) * Ψ j xi) ∂threeStoryProductMeasure) / ⟪Ψ i, Ψ i⟫_ℝ) •
          shearElem2 +
        ((∫ xi, Ψ i xi * ((xi 4 * xi 2) * Ψ j xi) ∂threeStoryProductMeasure) / ⟪Ψ i, Ψ i⟫_ℝ) •
          shearElem3 :=
  mdofModalDamping_eq_elem_sum Ψ m (integrable_cont_threeStory (continuous_apply 3) (Ψ i) (Ψ j))
    (integrable_cont_threeStory ((continuous_apply 4).mul (continuous_apply 0)) (Ψ i) (Ψ j))
    (integrable_cont_threeStory ((continuous_apply 4).mul (continuous_apply 1)) (Ψ i) (Ψ j))
    (integrable_cont_threeStory ((continuous_apply 4).mul (continuous_apply 2)) (Ψ i) (Ψ j))
/-- Componentwise $L^2(\Xi, \mu; \mathbb{R})$ Galerkin dynamic residual of the building. -/
noncomputable def mdofGalerkinResidual [IsFiniteMeasure μ] {P : ℕ} (T : ℝ) (Ψ : ℕ → Lp ℝ 2 μ)
    (m : ℝ) (Cop Kop : Fin 3 → Fin 3 → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u_g_dd : ℝ → ℝ)
    (u : Fin (P + 1) → ℝ → Fin 3 → ℝ) (t : ℝ) (r : Fin 3) : Lp ℝ 2 μ :=
  (∑ s : Fin 3, threeStoryMassMatrix m r s • modalCombine Ψ (fun j ↦ derivWithin
      (derivWithin (fun τ ↦ u j τ s) (temporalInterval T)) (temporalInterval T) t)) +
    (∑ s : Fin 3, Cop r s (modalCombine Ψ (fun j ↦
      derivWithin (fun τ ↦ u j τ s) (temporalInterval T) t))) +
    (∑ s : Fin 3, Kop r s (modalCombine Ψ (fun j ↦ u j t s))) -
    (-(threeStoryMassMatrix m *ᵥ threeStoryInfluenceVec) r * u_g_dd t) • rfsUnit μ
theorem mdofGalerkinResidual_def [IsFiniteMeasure μ] {P : ℕ} (T : ℝ) (Ψ : ℕ → Lp ℝ 2 μ)
    (m : ℝ) (Cop Kop : Fin 3 → Fin 3 → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u_g_dd : ℝ → ℝ)
    (u : Fin (P + 1) → ℝ → Fin 3 → ℝ) (t : ℝ) (r : Fin 3) :
    mdofGalerkinResidual T Ψ m Cop Kop u_g_dd u t r =
      (∑ s : Fin 3, threeStoryMassMatrix m r s • modalCombine Ψ (fun j ↦ derivWithin
          (derivWithin (fun τ ↦ u j τ s) (temporalInterval T)) (temporalInterval T) t)) +
        (∑ s : Fin 3, Cop r s (modalCombine Ψ (fun j ↦
          derivWithin (fun τ ↦ u j τ s) (temporalInterval T) t))) +
        (∑ s : Fin 3, Kop r s (modalCombine Ψ (fun j ↦ u j t s))) -
        (-(threeStoryMassMatrix m *ᵥ threeStoryInfluenceVec) r * u_g_dd t) • rfsUnit μ := rfl
/-- Componentwise Galerkin residual orthogonality on `rfsSubspace Ψ P` with at-rest initial modes.
-/
def SatisfiesMdofGalerkinOrthogonality [IsFiniteMeasure μ] {P : ℕ} (T : ℝ) (Ψ : ℕ → Lp ℝ 2 μ)
    (m : ℝ) (Cop Kop : Fin 3 → Fin 3 → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u_g_dd : ℝ → ℝ)
    (u : Fin (P + 1) → ℝ → Fin 3 → ℝ) : Prop :=
  0 < T ∧ (∀ j : Fin (P + 1), ∀ r : Fin 3, ContDiffOn ℝ 2 (fun t ↦ u j t r) (temporalInterval T)) ∧
    (∀ t ∈ temporalInterval T, ∀ r : Fin 3, ∀ w ∈ rfsSubspace Ψ P,
      ⟪w, mdofGalerkinResidual T Ψ m Cop Kop u_g_dd u t r⟫_ℝ = 0) ∧
    (∀ r : Fin 3, ∀ w ∈ rfsSubspace Ψ P, ⟪w, modalCombine Ψ (fun j ↦ u j 0 r)⟫_ℝ = 0) ∧
    ∀ r : Fin 3, ∀ w ∈ rfsSubspace Ψ P,
      ⟪w, modalCombine Ψ (fun j ↦ derivWithin (fun s ↦ u j s r) (temporalInterval T) 0)⟫_ℝ = 0
/-- Normalized coupled deterministic modal ODE system on `temporalInterval T` with at-rest initial
modes $\mathbf{u}^i(0) = \dot{\mathbf{u}}^i(0) = 0$. -/
def SatisfiesMdofModalIVP {P : ℕ} (T : ℝ) (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ) (α β k₁ k₂ k₃ : Ξ → ℝ)
    (u_g_dd : ℝ → ℝ) (u : Fin (P + 1) → ℝ → Fin 3 → ℝ) : Prop :=
  0 < T ∧ (∀ j : Fin (P + 1), ∀ r : Fin 3, ContDiffOn ℝ 2 (fun t ↦ u j t r) (temporalInterval T)) ∧
    (∀ t ∈ temporalInterval T, ∀ i : Fin (P + 1), (∑ j : Fin (P + 1),
      (mdofModalMass Ψ m i j *ᵥ (fun s ↦ derivWithin
          (derivWithin (fun τ ↦ u j τ s) (temporalInterval T)) (temporalInterval T) t) +
        mdofModalDamping Ψ m α β k₁ k₂ k₃ i j *ᵥ
          (fun s ↦ derivWithin (fun τ ↦ u j τ s) (temporalInterval T) t) +
        mdofModalStiffness Ψ k₁ k₂ k₃ i j *ᵥ u j t)) = mdofModalLoad Ψ m u_g_dd t i) ∧
    ∀ i : Fin (P + 1), u i 0 = 0 ∧
      (fun r ↦ derivWithin (fun s ↦ u i s r) (temporalInterval T) 0) = 0
private lemma forall_rfsSubspace_inner_zero_iff {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (z : Lp ℝ 2 μ) :
    (∀ w ∈ rfsSubspace Ψ P, ⟪w, z⟫_ℝ = 0) ↔ ∀ i : Fin (P + 1), ⟪Ψ i, z⟫_ℝ = 0 := by
  refine ⟨fun h i ↦ h (Ψ i) (mem_rfsSubspace_of_le Ψ (Nat.lt_succ_iff.mp i.isLt)), fun h w hw ↦ ?_⟩
  rw [rfsSubspace_def] at hw; refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
  rcases hx with ⟨j, hj, rfl⟩; exact h ⟨j, Finset.mem_range.mp hj⟩
/-- **At-rest initial modal condition**: componentwise orthogonality of $\sum_{j=0}^P \mathbf{c}^j
\Psi_j$ against `rfsSubspace Ψ P` holds iff every modal vector $\mathbf{c}^i$ vanishes. -/
theorem mdofModalInitial_eq_zero_iff [IsFiniteMeasure μ] {P : ℕ} {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (c : Fin (P + 1) → Fin 3 → ℝ) :
    (∀ r : Fin 3, ∀ w ∈ rfsSubspace Ψ P, ⟪w, modalCombine Ψ (fun j ↦ c j r)⟫_ℝ = 0) ↔
      ∀ i : Fin (P + 1), c i = 0 := by
  simp_rw [forall_rfsSubspace_inner_zero_iff]
  refine ⟨fun h i ↦ funext fun r ↦ ?_, fun h r i ↦ by rw [modalCombine_def]; simp [h]⟩
  have hi := h r i; rw [modalCombine_def, inner_sum] at hi
  have hterm : ∀ j : Fin (P + 1),
      ⟪Ψ i, c j r • Ψ j⟫_ℝ = if j = i then c i r * ⟪Ψ i, Ψ i⟫_ℝ else 0 := fun j ↦ by
    rw [inner_smul_right, inner_eq_ite_of_isRandomOrthogonalFamily hΨ (i : ℕ) (j : ℕ)]
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · exact (h2 (Fin.ext h1.symm)).elim
    · exact (h1 (congrArg Fin.val h2.symm)).elim
    · rw [mul_zero]
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ i)] at hi
  exact (mul_eq_zero.mp hi).resolve_right (inner_self_pos_of_isRandomOrthogonalFamily hΨ i).ne'
/-- **Equivalence of MDOF Galerkin residual orthogonality and the normalized modal ODE system**. -/
theorem satisfiesMdofGalerkinOrthogonality_iff_modalIVP [IsFiniteMeasure μ] {P : ℕ} {T : ℝ}
    {Ψ : ℕ → Lp ℝ 2 μ} (hΨ : IsRandomOrthogonalFamily Ψ) {m : ℝ}
    {α β k₁ k₂ k₃ : Ξ → ℝ} {Cop Kop : Fin 3 → Fin 3 → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hCop : ∀ i j : Fin (P + 1), ∀ r s : Fin 3, ⟪Ψ i, Cop r s (Ψ j)⟫_ℝ = ∫ xi, Ψ i xi *
        (threeStoryRayleighDamping m (α xi) (β xi) (k₁ xi) (k₂ xi) (k₃ xi) r s * Ψ j xi) ∂μ)
    (hKop : ∀ i j : Fin (P + 1), ∀ r s : Fin 3, ⟪Ψ i, Kop r s (Ψ j)⟫_ℝ =
      ∫ xi, Ψ i xi * (threeStoryStiffnessMatrix (k₁ xi) (k₂ xi) (k₃ xi) r s * Ψ j xi) ∂μ)
    {u_g_dd : ℝ → ℝ} {u : Fin (P + 1) → ℝ → Fin 3 → ℝ} :
    SatisfiesMdofGalerkinOrthogonality T Ψ m Cop Kop u_g_dd u ↔
      SatisfiesMdofModalIVP T Ψ m α β k₁ k₂ k₃ u_g_dd u := by
  unfold SatisfiesMdofGalerkinOrthogonality SatisfiesMdofModalIVP
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr (forall₂_congr fun t _ ↦ ?_) ?_
  · simp_rw [forall_rfsSubspace_inner_zero_iff]; rw [forall_comm]
    refine forall_congr' fun i ↦ ?_; rw [funext_iff]; refine forall_congr' fun r ↦ ?_
    have hpos : ⟪Ψ i, Ψ i⟫_ℝ ≠ 0 := (inner_self_pos_of_isRandomOrthogonalFamily hΨ i).ne'
    let udd (j : Fin (P + 1)) (s : Fin 3) :=
      derivWithin (derivWithin (fun τ ↦ u j τ s) (temporalInterval T)) (temporalInterval T) t
    let ud (j : Fin (P + 1)) (s : Fin 3) := derivWithin (fun τ ↦ u j τ s) (temporalInterval T) t
    rw [mdofGalerkinResidual_def, inner_sub_right, sub_eq_zero]
    have hload : ⟪Ψ i, (-(threeStoryMassMatrix m *ᵥ threeStoryInfluenceVec) r * u_g_dd t) •
        rfsUnit μ⟫_ℝ = mdofModalLoad Ψ m u_g_dd t i r * ⟪Ψ i, Ψ i⟫_ℝ := by
      rw [inner_smul_right, inner_rfsUnit_right, mdofModalLoad_apply, div_mul_cancel₀ _ hpos,
        integral_mul_const, mul_comm]
    have hlhs : ⟪Ψ i, (∑ s : Fin 3, threeStoryMassMatrix m r s • modalCombine Ψ (udd · s)) +
        (∑ s : Fin 3, Cop r s (modalCombine Ψ (ud · s))) +
        (∑ s : Fin 3, Kop r s (modalCombine Ψ (u · t s)))⟫_ℝ =
        (∑ j : Fin (P + 1), (mdofModalMass Ψ m i j *ᵥ udd j +
          mdofModalDamping Ψ m α β k₁ k₂ k₃ i j *ᵥ ud j +
          mdofModalStiffness Ψ k₁ k₂ k₃ i j *ᵥ u j t)) r * ⟪Ψ i, Ψ i⟫_ℝ := by
      simp only [inner_add_right, modalCombine_def, Finset.smul_sum, map_sum, map_smul, inner_sum,
        inner_smul_right, hCop, hKop, Finset.sum_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
        mdofModalMass_apply, mdofModalDamping_apply, mdofModalStiffness_apply, Finset.sum_mul,
        add_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))),
        Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))),
        Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1
      · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hpos]
      · exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hpos]
    rw [hlhs, hload, mul_eq_mul_right_iff]; exact ⟨fun h ↦ h.resolve_right hpos, fun h ↦ Or.inl h⟩
  · rw [mdofModalInitial_eq_zero_iff hΨ (fun j ↦ u j 0), mdofModalInitial_eq_zero_iff hΨ
      (fun j r ↦ derivWithin (fun s ↦ u j s r) (temporalInterval T) 0), forall_and]
end MdofGalerkinProjection

/-! ### 4. Enriched MDOF Configuration State and Remark 4 Dimension Scaling -/

section EnrichedMdofState
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}

/-- Enriched $3S$-component second-order stochastic configuration vector $\hat{\mathbf{s}} :
\mathrm{Fin}(3S) \to L^2(\Xi, \mu; \mathbb{R})$ ($9$ components for $S = 3$). -/
def mdofEnrichedState {S : ℕ} (u u_dot u_ddot : Fin S → Lp ℝ 2 μ) (k : Fin (3 * S)) : Lp ℝ 2 μ :=
  if h1 : k.val < S then u ⟨k.val, h1⟩ else if h2 : k.val < 2 * S then
    u_dot ⟨k.val - S, by omega⟩ else u_ddot ⟨k.val - 2 * S, by omega⟩
theorem mdofEnrichedState_def {S : ℕ} (u u_dot u_ddot : Fin S → Lp ℝ 2 μ) (k : Fin (3 * S)) :
    mdofEnrichedState u u_dot u_ddot k = if h1 : k.val < S then u ⟨k.val, h1⟩
      else if h2 : k.val < 2 * S then u_dot ⟨k.val - S, by omega⟩
      else u_ddot ⟨k.val - 2 * S, by omega⟩ := rfl
@[simp, grind =] theorem mdofEnrichedState_disp {S : ℕ} (u u_dot u_ddot : Fin S → Lp ℝ 2 μ)
    (r : Fin S) : mdofEnrichedState u u_dot u_ddot ⟨r.val, by omega⟩ = u r := by
  rw [mdofEnrichedState_def]; split_ifs with h1 _ <;>
    [rfl; exact (h1 r.isLt).elim; exact (h1 r.isLt).elim]
@[simp, grind =] theorem mdofEnrichedState_vel {S : ℕ} (u u_dot u_ddot : Fin S → Lp ℝ 2 μ)
    (r : Fin S) : mdofEnrichedState u u_dot u_ddot ⟨S + r.val, by omega⟩ = u_dot r := by
  rw [mdofEnrichedState_def]; split_ifs with h1 h2
  · dsimp at h1; omega
  · congr 1; apply Fin.ext; dsimp; omega
  · dsimp at h2; omega
@[simp, grind =] theorem mdofEnrichedState_acc {S : ℕ} (u u_dot u_ddot : Fin S → Lp ℝ 2 μ)
    (r : Fin S) : mdofEnrichedState u u_dot u_ddot ⟨2 * S + r.val, by omega⟩ = u_ddot r := by
  rw [mdofEnrichedState_def]; split_ifs with h1 h2
  · dsimp at h1; omega
  · dsimp at h2; omega
  · congr 1; apply Fin.ext; dsimp; omega
/-- The range of `mdofEnrichedState` equals `range u ∪ range u_dot ∪ range u_ddot`. -/
theorem range_mdofEnrichedState {S : ℕ} (u u_dot u_ddot : Fin S → Lp ℝ 2 μ) :
    Set.range (mdofEnrichedState u u_dot u_ddot) =
      Set.range u ∪ Set.range u_dot ∪ Set.range u_ddot := by
  ext f; simp only [Set.mem_range, Set.mem_union]; refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩; rw [mdofEnrichedState_def]; split_ifs with h1 h2
    · exact Or.inl (Or.inl ⟨⟨k.val, h1⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨k.val - S, by omega⟩, rfl⟩)
    · exact Or.inr ⟨⟨k.val - 2 * S, by omega⟩, rfl⟩
  · rintro ((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
    · exact ⟨⟨r.val, by omega⟩, mdofEnrichedState_disp u u_dot u_ddot r⟩
    · exact ⟨⟨S + r.val, by omega⟩, mdofEnrichedState_vel u u_dot u_ddot r⟩
    · exact ⟨⟨2 * S + r.val, by omega⟩, mdofEnrichedState_acc u u_dot u_ddot r⟩
/-- Evolving random function subspace $\mathscr{Z}^{[3S]} = \mathrm{span}(\{1\} \cup
\{\hat{s}_k\}_{k=1}^{3S}) \le L^2(\Xi, \mu; \mathbb{R})$. -/
noncomputable def mdofEnrichedSubspace [IsFiniteMeasure μ] {S : ℕ}
    (u u_dot u_ddot : Fin S → Lp ℝ 2 μ) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (insert (rfsUnit μ) (Set.range (mdofEnrichedState u u_dot u_ddot)))
theorem mdofEnrichedSubspace_def [IsFiniteMeasure μ] {S : ℕ} (u u_dot u_ddot : Fin S → Lp ℝ 2 μ) :
    mdofEnrichedSubspace u u_dot u_ddot =
      Submodule.span ℝ (insert (rfsUnit μ) (Set.range (mdofEnrichedState u u_dot u_ddot))) := rfl
private lemma range_cases_mdofEnrichedState [IsFiniteMeasure μ] {S : ℕ}
    (u u_dot u_ddot : Fin S → Lp ℝ 2 μ) :
    Set.range (Fin.cases (rfsUnit μ) (mdofEnrichedState u u_dot u_ddot)) =
      insert (rfsUnit μ) (Set.range (mdofEnrichedState u u_dot u_ddot)) := by
  ext f; simp only [Set.mem_range, Set.mem_insert_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩; exact j.cases (Or.inl rfl) (fun k ↦ Or.inr ⟨k, rfl⟩)
  · rintro (rfl | ⟨k, rfl⟩); · exact ⟨0, rfl⟩
    · exact ⟨k.succ, by simp⟩
/-- Every `mdofEnrichedSubspace` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalMdofEnrichedSubspace [IsFiniteMeasure μ] {S : ℕ}
    (u u_dot u_ddot : Fin S → Lp ℝ 2 μ) :
    FiniteDimensional ℝ (mdofEnrichedSubspace u u_dot u_ddot) := by
  rw [mdofEnrichedSubspace_def, ← range_cases_mdofEnrichedState]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
/-- Every `mdofEnrichedSubspace` is complete as a normed subspace of `Lp ℝ 2 μ`. -/
instance instCompleteSpaceMdofEnrichedSubspace [IsFiniteMeasure μ] {S : ℕ}
    (u u_dot u_ddot : Fin S → Lp ℝ 2 μ) : CompleteSpace (mdofEnrichedSubspace u u_dot u_ddot) :=
  FiniteDimensional.completeSpace ℝ (mdofEnrichedSubspace u u_dot u_ddot)
/-- **Linear MDOF dimension bound**: `mdofEnrichedSubspace u u_dot u_ddot` has dimension at most
$3S + 1$, independently of the dimension of $\Xi$. -/
theorem finrank_mdofEnrichedSubspace_le [IsFiniteMeasure μ] {S : ℕ}
    (u u_dot u_ddot : Fin S → Lp ℝ 2 μ) :
    Module.finrank ℝ (mdofEnrichedSubspace u u_dot u_ddot) ≤ 3 * S + 1 := by
  classical
  rw [mdofEnrichedSubspace_def, ← range_cases_mdofEnrichedState]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq (Fintype.card_fin _)
/-- **Exact dimension $3S + 1$** under linear independence of `rfsUnit` and `mdofEnrichedState`. -/
theorem finrank_mdofEnrichedSubspace_eq [IsFiniteMeasure μ] {S : ℕ}
    {u u_dot u_ddot : Fin S → Lp ℝ 2 μ}
    (hlin : LinearIndependent ℝ (Fin.cases (rfsUnit μ) (mdofEnrichedState u u_dot u_ddot))) :
    Module.finrank ℝ (mdofEnrichedSubspace u u_dot u_ddot) = 3 * S + 1 := by
  rw [mdofEnrichedSubspace_def, ← range_cases_mdofEnrichedState, finrank_span_eq_card hlin,
    Fintype.card_fin]
/-- Specialization to $S = 3$ on `threeStoryProductMeasure`: `finrank ≤ 10` ($P \le 9$). -/
theorem finrank_mdofEnrichedSubspace_threeStory_le
    (u u_dot u_ddot : Fin 3 → Lp ℝ 2 threeStoryProductMeasure) :
    Module.finrank ℝ (mdofEnrichedSubspace u u_dot u_ddot) ≤ 10 := by
  simpa using finrank_mdofEnrichedSubspace_le u u_dot u_ddot
/-- Exact dimension $(P_{\mathrm{dof}} + 1)^3$ of the three-fold per-DOF tensor product. -/
theorem finrank_threeStoryTensorProduct_rfsSubspace {Ξ₁ Ξ₂ Ξ₃ : Type*}
    [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
    {μ₁ : Measure Ξ₁} {μ₂ : Measure Ξ₂} {μ₃ : Measure Ξ₃} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] {Ψ₁ : ℕ → Lp ℝ 2 μ₁} {Ψ₂ : ℕ → Lp ℝ 2 μ₂}
    {Ψ₃ : ℕ → Lp ℝ 2 μ₃} (hΨ₁ : IsRandomOrthogonalFamily Ψ₁) (hΨ₂ : IsRandomOrthogonalFamily Ψ₂)
    (hΨ₃ : IsRandomOrthogonalFamily Ψ₃) (P_dof : ℕ) : Module.finrank ℝ
      ((↥(rfsSubspace Ψ₁ P_dof) ⊗[ℝ] ↥(rfsSubspace Ψ₂ P_dof)) ⊗[ℝ] ↥(rfsSubspace Ψ₃ P_dof)) =
      (P_dof + 1) ^ 3 := by
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, finrank_rfsSubspace hΨ₁ P_dof,
    finrank_rfsSubspace hΨ₂ P_dof, finrank_rfsSubspace hΨ₃ P_dof]; ring
private lemma three_mul_add_one_lt_four_pow {S : ℕ} (hS : 2 ≤ S) : 3 * S + 1 < (3 + 1) ^ S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hS; induction k with
  | zero => norm_num
  | succ k ih => have : (3 + 1) ^ (2 + (k + 1)) = 4 * (3 + 1) ^ (2 + k) := by ring
                 omega
/-- **Linear versus exponential MDOF scaling**: for $S \ge 2$, $\dim_{\mathbb{R}} \mathscr{Z}^{[3S]}
\le 3S + 1 < (3 + 1)^S$. -/
theorem finrank_mdofEnrichedSubspace_lt_tensorPow [IsFiniteMeasure μ] {S : ℕ} (hS : 2 ≤ S)
    (u u_dot u_ddot : Fin S → Lp ℝ 2 μ) :
    Module.finrank ℝ (mdofEnrichedSubspace u u_dot u_ddot) < (3 + 1) ^ S :=
  lt_of_le_of_lt (finrank_mdofEnrichedSubspace_le u u_dot u_ddot) (three_mul_add_one_lt_four_pow hS)
end EnrichedMdofState
end Papers.arxiv_2105_10544
