module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_10611.Setup

/-!
# Section VI Benchmark Simulation System and Standing-Assumption Verification

This module formalizes the second-order benchmark system ($n = 2$, $m = 1$, $d = 1$, $n' = 2$) from
Section VI of Shahab and Miller (`arXiv:2109.10611v2`) and proves that all standing assumptions on
the reference model, admissible plant parameter set $\mathcal{S}_{ab}$, and predictor parameter box
$\mathcal{S} = \mathcal{S}_{\alpha\beta}$ are satisfied. In addition to formalizing the Section VI
example, this benchmark system provides a concrete, non-degenerate intended-domain witness for all
main theorems of the paper.

## Main declarations

- `Papers.arxiv_2109_10611.simRefModel`, `Papers.arxiv_2109_10611.refPolyL_simRefModel`,
  `Papers.arxiv_2109_10611.norm_sq_root_refPolyL_simRefModel`,
  `Papers.arxiv_2109_10611.norm_root_refPolyL_simRefModel_le`,
  `Papers.arxiv_2109_10611.hasRootsInOpenUnitDisk_simRefModel`: the Section VI reference model
  $\mathbf{L}(z^{-1}) = 1 - \frac{1}{2} z^{-2}$, $\mathbf{H}(z^{-1}) = \frac{1}{2}$ and proof that
  its characteristic polynomial $z^2 - \frac{1}{2}$ has all roots inside the closed disk of radius
  $\frac{3}{4} < 1$.
- `Papers.arxiv_2109_10611.simPlantSet`, `Papers.arxiv_2109_10611.simNominalPlant`,
  `Papers.arxiv_2109_10611.isCompact_simPlantSet`,
  `Papers.arxiv_2109_10611.norm_root_plantPolyB_le_two_thirds_of_mem_simPlantSet`,
  `Papers.arxiv_2109_10611.isAdmissiblePlantSet_simPlantSet`: the compact plant parameter
  hyperrectangle
  $[-2, 2]^2 \times [\frac{3}{2}, 5] \times [-1, 1]$, nominal midpoint plant, uniform root bound
  $|z| \le \frac{2}{3} < 1$ for $z \mathbf{B}(z^{-1})$, and verification of `IsAdmissiblePlantSet`.
- `Papers.arxiv_2109_10611.simPredictorSet`,
  `Papers.arxiv_2109_10611.predictorParamSet_simPlantSet_eq`,
  `Papers.arxiv_2109_10611.isCompact_simPredictorSet`,
  `Papers.arxiv_2109_10611.convex_simPredictorSet`,
  `Papers.arxiv_2109_10611.isAdmissiblePredictorSet_simPredictorSet`,
  `Papers.arxiv_2109_10611.simInitThetaHat`:
  exact long-division formulas, the predictor parameter box
  $\mathcal{S} = \mathcal{S}_{\alpha\beta} = [-2, 2] \times [-\frac{5}{2}, \frac{3}{2}] \times
  [\frac{3}{2}, 5] \times [-1, 1] \subseteq \mathbb{R}^4$, verification of
  `IsAdmissiblePredictorSet`, and the initial midpoint estimate $\hat{\theta}(0)$.
- `Papers.arxiv_2109_10611.simTimeVaryingParams`,
  `Papers.arxiv_2109_10611.simTimeVaryingParams_mem`,
  `Papers.arxiv_2109_10611.simDisturbance`,
  `Papers.arxiv_2109_10611.isBoundedSeq_simDisturbance`,
  `Papers.arxiv_2109_10611.linftyNorm_simDisturbance_le`,
  `Papers.arxiv_2109_10611.simSquareWaveRef`,
  `Papers.arxiv_2109_10611.simSquareWaveRef_periodic`,
  `Papers.arxiv_2109_10611.isBoundedSeq_simSquareWaveRef`,
  `Papers.arxiv_2109_10611.linftyNorm_simSquareWaveRef`: the time-varying plant parameters,
  bounded bursts
  of sinusoidal disturbance $w(t)$, and periodic unit square-wave reference command $r(t)$.

## Source correspondence

- Section VI (Figure 1, lines 1917–2030):
  `Papers.arxiv_2109_10611.simRefModel`, `Papers.arxiv_2109_10611.refPolyL_simRefModel`,
  `Papers.arxiv_2109_10611.hasRootsInOpenUnitDisk_simRefModel`,
  `Papers.arxiv_2109_10611.simPlantSet`,
  `Papers.arxiv_2109_10611.simNominalPlant`, `Papers.arxiv_2109_10611.isCompact_simPlantSet`,
  `Papers.arxiv_2109_10611.norm_root_plantPolyB_le_two_thirds_of_mem_simPlantSet`,
  `Papers.arxiv_2109_10611.isAdmissiblePlantSet_simPlantSet`,
  `Papers.arxiv_2109_10611.simPredictorSet`,
  `Papers.arxiv_2109_10611.predictorParamSet_simPlantSet_eq`,
  `Papers.arxiv_2109_10611.isAdmissiblePredictorSet_simPredictorSet`,
  `Papers.arxiv_2109_10611.simInitThetaHat`,
  `Papers.arxiv_2109_10611.simTimeVaryingParams`,
  `Papers.arxiv_2109_10611.simTimeVaryingParams_mem`,
  `Papers.arxiv_2109_10611.simDisturbance`,
  `Papers.arxiv_2109_10611.linftyNorm_simDisturbance_le`,
  `Papers.arxiv_2109_10611.simSquareWaveRef`,
  `Papers.arxiv_2109_10611.simSquareWaveRef_periodic`,
  `Papers.arxiv_2109_10611.linftyNorm_simSquareWaveRef`,
  `Papers.arxiv_2109_10611.sim_alphaCoeff_sign_counterexample`.

## Formalization notes

In Section VI (`MRAC_cdc_vARXIV_upload.tex:1937-1938`, `arXiv:2109.10611v2`), the display formulas
for the predictor coefficients contain a sign typo ($\alpha_0 = a_1 - l_1$, $\alpha_1 = a_2 - l_2$),
whereas the long-division relation Eq. (5) gives $\alpha_i = l_{i+1} - a_{i+1}$, which
matches the paper's own box $\alpha_1 \in [-\frac{5}{2}, \frac{3}{2}]$ at line 1959 (witnessed by
`sim_alphaCoeff_sign_counterexample`).
-/

public section

open Filter Polynomial Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

/-! ### Part 1: Reference Model $\mathbf{L}(z^{-1}) = 1 - \frac{1}{2} z^{-2}$ and Spectral Bound -/

/-- The benchmark reference model of order $n' = 2$ and delay $d = 1$ with
$\mathbf{L}(z^{-1}) = 1 - \frac{1}{2} z^{-2}$ ($l_1 = 0$, $l_2 = -\frac{1}{2}$) and
$\mathbf{H}(z^{-1}) = \frac{1}{2}$ ($h_0 = \frac{1}{2}$, $h_1 = 0$). -/
noncomputable def simRefModel : RefModelParams 2 1 where
  l := fun i ↦ if i.1 = 0 then 0 else -(1 / 2 : ℝ)
  h := fun i ↦ if i.1 = 0 then (1 / 2 : ℝ) else 0

/-- First denominator parameter $l_1 = 0$ of `simRefModel`. -/
@[simp]
theorem simRefModel_l_zero : simRefModel.l 0 = 0 := by
  rfl

/-- Second denominator parameter $l_2 = -\frac{1}{2}$ of `simRefModel`. -/
@[simp]
theorem simRefModel_l_one : simRefModel.l 1 = -(1 / 2 : ℝ) := by
  rfl

/-- Leading numerator parameter $h_0 = \frac{1}{2}$ of `simRefModel`. -/
@[simp]
theorem simRefModel_h_zero : simRefModel.h 0 = (1 / 2 : ℝ) := by
  rfl

/-- Second numerator parameter $h_1 = 0$ of `simRefModel`. -/
@[simp]
theorem simRefModel_h_one : simRefModel.h 1 = 0 := by
  rfl

/-- Extended denominator coefficient $l_0 = 1$ of `simRefModel`. -/
theorem simRefModel_lCoeff_zero : simRefModel.lCoeff 0 = 1 :=
  simRefModel.lCoeff_zero

/-- Extended denominator coefficient $l_1 = 0$ of `simRefModel`. -/
theorem simRefModel_lCoeff_one : simRefModel.lCoeff 1 = 0 := by
  simp

/-- Extended denominator coefficient $l_2 = -\frac{1}{2}$ of `simRefModel`. -/
theorem simRefModel_lCoeff_two : simRefModel.lCoeff 2 = -(1 / 2 : ℝ) := by
  simp

/-- Extended numerator coefficient $h_0 = \frac{1}{2}$ of `simRefModel`. -/
@[simp]
theorem simRefModel_hCoeff_zero : simRefModel.hCoeff 0 = (1 / 2 : ℝ) := by
  rfl

/-- Extended numerator coefficient $h_1 = 0$ of `simRefModel`. -/
@[simp]
theorem simRefModel_hCoeff_one : simRefModel.hCoeff 1 = 0 := by
  rfl

/-- Explicit polynomial formula $z^2 \mathbf{L}(z^{-1}) = X^2 - \frac{1}{2}$ for `simRefModel`. -/
theorem refPolyL_simRefModel :
    refPolyL simRefModel = Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) := by
  change (∑ i ∈ Finset.range 3, Polynomial.C (simRefModel.lCoeff i) * Polynomial.X ^ (2 - i)) = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [simRefModel_lCoeff_zero, simRefModel_lCoeff_one, simRefModel_lCoeff_two,
    Nat.sub_zero, Nat.reduceSub, pow_one, pow_zero, map_one, map_zero, map_neg, one_mul,
    zero_mul, mul_one, add_zero]
  ring

/-- Every complex root $z \in \mathbb{C}$ of `refPolyL simRefModel` satisfies
$|z|^2 = \frac{1}{2}$. -/
theorem norm_sq_root_refPolyL_simRefModel {z : ℂ}
    (hz : Polynomial.aeval z (refPolyL simRefModel) = 0) :
    ‖z‖ ^ 2 = 1 / 2 := by
  rw [refPolyL_simRefModel, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hz
  have hnorm : ‖z ^ 2‖ = ‖(algebraMap ℝ ℂ) (1 / 2 : ℝ)‖ := congr_arg Norm.norm hz
  rw [norm_pow, norm_algebraMap', Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hnorm
  exact hnorm

/-- Every complex root $z \in \mathbb{C}$ of `refPolyL simRefModel` satisfies
$|z| \le \frac{3}{4}$. -/
theorem norm_root_refPolyL_simRefModel_le {z : ℂ}
    (hz : Polynomial.aeval z (refPolyL simRefModel) = 0) :
    ‖z‖ ≤ 3 / 4 := by
  have hsq : ‖z‖ ^ 2 = 1 / 2 := norm_sq_root_refPolyL_simRefModel hz
  nlinarith [norm_nonneg z]

/-- The reference denominator polynomial $z^2 \mathbf{L}(z^{-1}) = z^2 - \frac{1}{2}$ of
`simRefModel` has all roots strictly inside the open unit disk. -/
theorem hasRootsInOpenUnitDisk_simRefModel :
    HasRootsInOpenUnitDisk (refPolyL simRefModel) := by
  intro z hz
  exact (norm_root_refPolyL_simRefModel_le hz).trans_lt (by norm_num)

/-! ### Part 2: Admissible Plant Parameter Set $\mathcal{S}_{ab}$ -/

/-- The admissible plant parameter set
$\mathcal{S}_{ab} = [-2, 2] \times [-2, 2] \times [\frac{3}{2}, 5] \times [-1, 1]$ for the
second-order plant with $n = 2$ and $m = 1$. -/
def simPlantSet : Set (PlantParams 2 1) :=
  {θ : PlantParams 2 1 |
    θ.a 0 ∈ Set.Icc (-2 : ℝ) 2 ∧
    θ.a 1 ∈ Set.Icc (-2 : ℝ) 2 ∧
    θ.b 0 ∈ Set.Icc (3 / 2 : ℝ) 5 ∧
    θ.b 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- The nominal midpoint plant parameter vector with $a_1 = 0$, $a_2 = 0$,
$b_0 = \frac{13}{4}$, and $b_1 = 0$. -/
noncomputable def simNominalPlant : PlantParams 2 1 where
  a := fun _ ↦ 0
  b := fun i ↦ if i.1 = 0 then (13 / 4 : ℝ) else 0

/-- Output coefficients $a_i = 0$ of `simNominalPlant`. -/
@[simp]
theorem simNominalPlant_a (i : Fin 2) : simNominalPlant.a i = 0 := by
  rfl

/-- Leading input coefficient $b_0 = \frac{13}{4}$ of `simNominalPlant`. -/
@[simp]
theorem simNominalPlant_b_zero : simNominalPlant.b 0 = (13 / 4 : ℝ) := by
  rfl

/-- Second input coefficient $b_1 = 0$ of `simNominalPlant`. -/
@[simp]
theorem simNominalPlant_b_one : simNominalPlant.b 1 = 0 := by
  rfl

/-- High-frequency gain $b_0 = \frac{13}{4}$ of `simNominalPlant`. -/
@[simp]
theorem simNominalPlant_b0 : simNominalPlant.b0 = (13 / 4 : ℝ) := by
  rfl

/-- The nominal midpoint plant belongs to `simPlantSet`. -/
theorem simNominalPlant_mem : simNominalPlant ∈ simPlantSet := by
  simp only [simPlantSet, Set.mem_ofPred, simNominalPlant_a, simNominalPlant_b_zero,
    simNominalPlant_b_one, Set.mem_Icc]
  norm_num

/-- The admissible plant parameter set `simPlantSet` is nonempty. -/
theorem simPlantSet_nonempty : simPlantSet.Nonempty :=
  ⟨simNominalPlant, simNominalPlant_mem⟩

private lemma isCompact_box_euclideanSpace {p : ℕ} (l u : Fin p → ℝ) :
    IsCompact {v : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, v.ofLp i ∈ Set.Icc (l i) (u i)} := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have heq :
        {v : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, v.ofLp i ∈ Set.Icc (l i) (u i)} =
          ⋂ i : Fin p, (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp i) ⁻¹' Set.Icc (l i) (u i) := by
      ext v
      simp
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_Icc.preimage ?_
    exact (continuous_euclideanSpace_iff id).mp continuous_id i
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨∑ i : Fin p, max |l i| |u i|, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hv_sum : v = ∑ i : Fin p, v.ofLp i • stdBasisVec p i :=
      (sum_ofLp_smul_stdBasisVec v).symm
    calc ‖v‖ = ‖∑ i : Fin p, v.ofLp i • stdBasisVec p i‖ := by rw [← hv_sum]
      _ ≤ ∑ i : Fin p, ‖v.ofLp i • stdBasisVec p i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin p, max |l i| |u i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, norm_stdBasisVec, mul_one]
        have hi : l i ≤ v.ofLp i ∧ v.ofLp i ≤ u i := hv i
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have hle : -|l i| ≤ l i := neg_abs_le (l i)
          have hmax : |l i| ≤ max |l i| |u i| := le_max_left _ _
          linarith
        · have hle : u i ≤ |u i| := le_abs_self (u i)
          have hmax : |u i| ≤ max |l i| |u i| := le_max_right _ _
          linarith

/-- Compactness of the plant parameter hyperrectangle `simPlantSet`. -/
theorem isCompact_simPlantSet : IsCompact simPlantSet := by
  let l : Fin 4 → ℝ := ![-2, -2, 3 / 2, -1]
  let u : Fin 4 → ℝ := ![2, 2, 5, 1]
  have hbox : IsCompact
      {v : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, v.ofLp i ∈ Set.Icc (l i) (u i)} :=
    isCompact_box_euclideanSpace l u
  have himg : simPlantSet =
      PlantParams.ofVec ''
        {v : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, v.ofLp i ∈ Set.Icc (l i) (u i)} := by
    ext θ
    constructor
    · intro hθ
      refine ⟨θ.toVec, ?_, PlantParams.ofVec_toVec θ⟩
      intro i
      fin_cases i
      · simpa [l, u] using hθ.1
      · simpa [l, u] using hθ.2.1
      · simpa [l, u] using hθ.2.2.1
      · simpa [l, u] using hθ.2.2.2
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv 0, hv 1, hv 2, hv 3⟩
  rw [himg]
  exact hbox.image PlantParams.continuous_ofVec

/-- Explicit linear formula $z \mathbf{B}(z^{-1}) = b_0 X + b_1$ for any plant with $m = 1$. -/
theorem plantPolyB_order_one {n : ℕ} (θ : PlantParams n 1) :
    plantPolyB θ = Polynomial.C (θ.b 0) * Polynomial.X + Polynomial.C (θ.b 1) := by
  change (∑ i ∈ Finset.range 2, Polynomial.C (θ.bCoeff i) * Polynomial.X ^ (1 - i)) = _
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hb0 : θ.bCoeff 0 = θ.b 0 := by
    simpa using θ.bCoeff_of_lt (i := 0) (by decide)
  have hb1 : θ.bCoeff 1 = θ.b 1 := by
    simpa using θ.bCoeff_of_lt (i := 1) (by decide)
  rw [hb0, hb1]
  simp

/-- For every plant parameter $\theta \in \mathcal{S}_{ab}$ and every complex root
$z \in \mathbb{C}$ of $z \mathbf{B}(z^{-1}) = b_0 z + b_1$, the root magnitude satisfies
$|z| \le \frac{2}{3}$. -/
theorem norm_root_plantPolyB_le_two_thirds_of_mem_simPlantSet {θ : PlantParams 2 1}
    (hθ : θ ∈ simPlantSet) {z : ℂ} (hz : Polynomial.aeval z (plantPolyB θ) = 0) :
    ‖z‖ ≤ 2 / 3 := by
  rw [plantPolyB_order_one, map_add, map_mul, aeval_C, aeval_X, aeval_C, add_eq_zero_iff_eq_neg]
    at hz
  have hnorm : ‖(algebraMap ℝ ℂ) (θ.b 0) * z‖ = ‖-(algebraMap ℝ ℂ) (θ.b 1)‖ :=
    congr_arg Norm.norm hz
  rw [norm_mul, norm_neg, norm_algebraMap', norm_algebraMap', Real.norm_eq_abs,
    Real.norm_eq_abs] at hnorm
  have hb0_ge : (3 / 2 : ℝ) ≤ θ.b 0 := hθ.2.2.1.1
  have hb0_abs : |θ.b 0| = θ.b 0 := abs_of_pos (by linarith)
  have hb1_abs : |θ.b 1| ≤ 1 := abs_le.mpr hθ.2.2.2
  rw [hb0_abs] at hnorm
  have hmul : (3 / 2 : ℝ) * ‖z‖ ≤ θ.b 0 * ‖z‖ :=
    mul_le_mul_of_nonneg_right hb0_ge (norm_nonneg z)
  linarith

/-- Every plant parameter $\theta \in \mathcal{S}_{ab}$ has minimum-phase numerator polynomial
$z \mathbf{B}(z^{-1})$ with roots strictly inside the open unit disk. -/
theorem hasRootsInOpenUnitDisk_plantPolyB_of_mem_simPlantSet {θ : PlantParams 2 1}
    (hθ : θ ∈ simPlantSet) :
    HasRootsInOpenUnitDisk (plantPolyB θ) := by
  intro z hz
  exact (norm_root_plantPolyB_le_two_thirds_of_mem_simPlantSet hθ hz).trans_lt (by norm_num)

/-- The benchmark plant parameter set `simPlantSet` satisfies all conditions of
`IsAdmissiblePlantSet`. -/
theorem isAdmissiblePlantSet_simPlantSet : IsAdmissiblePlantSet simPlantSet := by
  refine ⟨isCompact_simPlantSet, simPlantSet_nonempty, ?_, ?_⟩
  · intro θ hθ
    have hb0 : (3 / 2 : ℝ) ≤ θ.b0 := hθ.2.2.1.1
    exact ⟨by linarith, hasRootsInOpenUnitDisk_plantPolyB_of_mem_simPlantSet hθ⟩
  · intro θ₁ hθ₁ θ₂ hθ₂
    have hb₁ : (3 / 2 : ℝ) ≤ θ₁.b0 := hθ₁.2.2.1.1
    have hb₂ : (3 / 2 : ℝ) ≤ θ₂.b0 := hθ₂.2.2.1.1
    exact mul_pos (by linarith) (by linarith)

/-! ### Part 3: Predictor Form, Long Division, and Predictor Parameter Box $\mathcal{S}$ -/

/-- For $d = 1$ and `simRefModel`, the leading quotient coefficient is $f_0 = 1$. -/
theorem divCoeffF_simRefModel_zero (θ : PlantParams 2 1) :
    divCoeffF θ simRefModel 0 = 1 :=
  divCoeffF_zero θ simRefModel

/-- For $d = 1$ and `simRefModel`, the first remainder coefficient satisfies
$\alpha_0 = -a_1$. -/
@[simp]
theorem alphaCoeff_simRefModel_zero (θ : PlantParams 2 1) :
    alphaCoeff θ simRefModel 0 = -θ.a 0 := by
  change simRefModel.lCoeff 1 -
    (∑ k ∈ Finset.range 1, divCoeffF θ simRefModel k * θ.aCoeff (1 - k)) = _
  rw [Finset.sum_range_one]
  simp

/-- For $d = 1$ and `simRefModel`, the second remainder coefficient satisfies
$\alpha_1 = -\frac{1}{2} - a_2$. -/
@[simp]
theorem alphaCoeff_simRefModel_one (θ : PlantParams 2 1) :
    alphaCoeff θ simRefModel 1 = -(1 / 2 : ℝ) - θ.a 1 := by
  change simRefModel.lCoeff 2 -
    (∑ k ∈ Finset.range 1, divCoeffF θ simRefModel k * θ.aCoeff (2 - k)) = _
  rw [Finset.sum_range_one]
  simp

/-- For $d = 1$ and `simRefModel`, the first input predictor coefficient satisfies
$\beta_0 = b_0$. -/
theorem betaCoeff_simRefModel_zero (θ : PlantParams 2 1) :
    betaCoeff θ simRefModel 0 = θ.b 0 :=
  betaCoeff_zero θ simRefModel (by decide)

/-- For $d = 1$ and `simRefModel`, the second input predictor coefficient satisfies
$\beta_1 = b_1$. -/
@[simp]
theorem betaCoeff_simRefModel_one (θ : PlantParams 2 1) :
    betaCoeff θ simRefModel 1 = θ.b 1 := by
  change (∑ k ∈ Finset.range 1,
    if k ≤ 1 then divCoeffF θ simRefModel k * θ.bCoeff (1 - k) else 0) = _
  rw [Finset.sum_range_one]
  have hb1 : θ.bCoeff 1 = θ.b 1 := by
    simpa using θ.bCoeff_of_lt (i := 1) (by decide)
  simp [hb1]

/-- First coordinate $\alpha_0 = -a_1$ of `predictorParam θ simRefModel`. -/
theorem predictorParam_simRefModel_zero (θ : PlantParams 2 1) :
    (predictorParam θ simRefModel).ofLp 0 = -θ.a 0 := by
  simp

/-- Second coordinate $\alpha_1 = -\frac{1}{2} - a_2$ of `predictorParam θ simRefModel`. -/
theorem predictorParam_simRefModel_one (θ : PlantParams 2 1) :
    (predictorParam θ simRefModel).ofLp 1 = -(1 / 2 : ℝ) - θ.a 1 := by
  simp

/-- Third coordinate $\beta_0 = b_0$ of `predictorParam θ simRefModel`. -/
theorem predictorParam_simRefModel_two (θ : PlantParams 2 1) :
    (predictorParam θ simRefModel).ofLp 2 = θ.b 0 := by
  simp
  rfl

/-- Fourth coordinate $\beta_1 = b_1$ of `predictorParam θ simRefModel`. -/
theorem predictorParam_simRefModel_three (θ : PlantParams 2 1) :
    (predictorParam θ simRefModel).ofLp 3 = θ.b 1 := by
  simp

/-- The predictor parameter box
$\mathcal{S} = [-2, 2] \times [-\frac{5}{2}, \frac{3}{2}] \times [\frac{3}{2}, 5] \times [-1, 1]
\subseteq \mathbb{R}^4$. -/
def simPredictorSet : Set (EuclideanSpace ℝ (Fin 4)) :=
  {v : EuclideanSpace ℝ (Fin 4) |
    v.ofLp 0 ∈ Set.Icc (-2 : ℝ) 2 ∧
    v.ofLp 1 ∈ Set.Icc (-(5 / 2 : ℝ)) (3 / 2 : ℝ) ∧
    v.ofLp 2 ∈ Set.Icc (3 / 2 : ℝ) 5 ∧
    v.ofLp 3 ∈ Set.Icc (-1 : ℝ) 1}

/-- For every $\theta \in \mathcal{S}_{ab}$, the associated predictor parameter vector
$\theta^*(\theta)$ belongs to `simPredictorSet`. -/
theorem predictorParam_mem_simPredictorSet_of_mem_simPlantSet {θ : PlantParams 2 1}
    (hθ : θ ∈ simPlantSet) :
    predictorParam θ simRefModel ∈ simPredictorSet := by
  rcases hθ with ⟨⟨ha0_lo, ha0_hi⟩, ⟨ha1_lo, ha1_hi⟩, hb0, hb1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [predictorParam_simRefModel_zero, Set.mem_Icc]
    constructor <;> linarith
  · simp only [predictorParam_simRefModel_one, Set.mem_Icc]
    constructor <;> linarith
  · simpa only [predictorParam_simRefModel_two] using hb0
  · simpa only [predictorParam_simRefModel_three] using hb1

/-- Exact identity $\mathcal{S}_{\alpha\beta} = \mathcal{S}$ between the predictor parameter image
of `simPlantSet` under `simRefModel` and the hyperrectangle `simPredictorSet`. -/
theorem predictorParamSet_simPlantSet_eq :
    predictorParamSet simPlantSet simRefModel = simPredictorSet := by
  ext v
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact predictorParam_mem_simPredictorSet_of_mem_simPlantSet hθ
  · rintro ⟨⟨hv0_lo, hv0_hi⟩, ⟨hv1_lo, hv1_hi⟩, hv2, hv3⟩
    let θ : PlantParams 2 1 :=
      { a := fun i ↦ if i.1 = 0 then -v.ofLp 0 else -(1 / 2 : ℝ) - v.ofLp 1
        b := fun i ↦ if i.1 = 0 then v.ofLp 2 else v.ofLp 3 }
    refine ⟨θ, ?_, ?_⟩
    · refine ⟨?_, ?_, hv2, hv3⟩
      · change -v.ofLp 0 ∈ Set.Icc (-2 : ℝ) 2
        rw [Set.mem_Icc]
        constructor <;> linarith
      · change -(1 / 2 : ℝ) - v.ofLp 1 ∈ Set.Icc (-2 : ℝ) 2
        rw [Set.mem_Icc]
        constructor <;> linarith
    · ext i
      fin_cases i
      · simp [θ]
      · simp [θ]
      · simp [θ]
        rfl
      · simp [θ]

/-- Counterexample to the Section VI sign typo (`MRAC_cdc_vARXIV_upload.tex:1937-1938`,
`arXiv:2109.10611v2`): the display text writes $\alpha_1 = a_2 - l_2$, whereas long division
gives $\alpha_1 = l_2 - a_2$. For the admissible plant with $a_1 = 0$, $a_2 = 2$,
$b_0 = 2$, $b_1 = 0$, the sign-flipped expression $a_2 - l_2 = \frac{5}{2}$ falls outside the
paper's box $[-\frac{5}{2}, \frac{3}{2}]$, while `alphaCoeff θ simRefModel 1 = -5/2` lies inside
it. -/
theorem sim_alphaCoeff_sign_counterexample :
    ∃ θ : PlantParams 2 1, θ ∈ simPlantSet ∧
      θ.a 1 - simRefModel.l 1 ∉ Set.Icc (-(5 / 2 : ℝ)) (3 / 2 : ℝ) ∧
      alphaCoeff θ simRefModel 1 ∈ Set.Icc (-(5 / 2 : ℝ)) (3 / 2 : ℝ) := by
  let θ : PlantParams 2 1 :=
    { a := fun i ↦ if i.1 = 0 then 0 else 2
      b := fun i ↦ if i.1 = 0 then 2 else 0 }
  refine ⟨θ, ⟨by simp [θ], by simp [θ], by simp [θ]; norm_num, by simp [θ]⟩, ?_, ?_⟩
  · simp [θ]
    norm_num
  · simp [θ]
    norm_num

/-- Compactness of the predictor parameter box `simPredictorSet`. -/
theorem isCompact_simPredictorSet : IsCompact simPredictorSet := by
  rw [← predictorParamSet_simPlantSet_eq]
  exact isCompact_predictorParamSet isCompact_simPlantSet simRefModel

/-- Convexity of the predictor parameter box `simPredictorSet`. -/
theorem convex_simPredictorSet : Convex ℝ simPredictorSet := by
  rintro x ⟨hx0, hx1, hx2, hx3⟩ y ⟨hy0, hy1, hy2, hy3⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact convex_Icc (-2 : ℝ) 2 hx0 hy0 ha hb hab
  · exact convex_Icc (-(5 / 2 : ℝ)) (3 / 2 : ℝ) hx1 hy1 ha hb hab
  · exact convex_Icc (3 / 2 : ℝ) 5 hx2 hy2 ha hb hab
  · exact convex_Icc (-1 : ℝ) 1 hx3 hy3 ha hb hab

/-- The predictor parameter box `simPredictorSet` satisfies `IsAdmissiblePredictorSet` for
`simPlantSet` and `simRefModel`. -/
theorem isAdmissiblePredictorSet_simPredictorSet :
    IsAdmissiblePredictorSet (by decide)
      (predictorParamSet simPlantSet simRefModel) simPredictorSet := by
  refine ⟨isCompact_simPredictorSet, convex_simPredictorSet,
    predictorParamSet_simPlantSet_eq.subset, ?_⟩
  intro v hv
  have hv2 : (3 / 2 : ℝ) ≤ v.ofLp 2 := hv.2.2.1.1
  change v.ofLp 2 ≠ 0
  linarith

/-- The initial parameter estimate $\hat{\theta}(0) = [0, -\frac{1}{2}, \frac{13}{4}, 0]^\top$
placed at the midpoint of the intervals of `simPredictorSet`. -/
noncomputable def simInitThetaHat : EuclideanSpace ℝ (Fin 4) :=
  predictorParam simNominalPlant simRefModel

/-- First coordinate $\hat{\alpha}_0(0) = 0$ of `simInitThetaHat`. -/
@[simp]
theorem simInitThetaHat_zero : simInitThetaHat.ofLp 0 = 0 := by
  simp [simInitThetaHat]

/-- Second coordinate $\hat{\alpha}_1(0) = -\frac{1}{2}$ of `simInitThetaHat`. -/
@[simp]
theorem simInitThetaHat_one : simInitThetaHat.ofLp 1 = -(1 / 2 : ℝ) := by
  simp [simInitThetaHat]

/-- Third coordinate $\hat{\beta}_0(0) = \frac{13}{4}$ of `simInitThetaHat`. -/
@[simp]
theorem simInitThetaHat_two : simInitThetaHat.ofLp 2 = (13 / 4 : ℝ) := by
  simp [simInitThetaHat]

/-- Fourth coordinate $\hat{\beta}_1(0) = 0$ of `simInitThetaHat`. -/
@[simp]
theorem simInitThetaHat_three : simInitThetaHat.ofLp 3 = 0 := by
  simp [simInitThetaHat]

/-- The initial midpoint estimate `simInitThetaHat` belongs to `simPredictorSet`. -/
theorem simInitThetaHat_mem : simInitThetaHat ∈ simPredictorSet :=
  predictorParam_mem_simPredictorSet_of_mem_simPlantSet simNominalPlant_mem

/-- The predictor parameter box `simPredictorSet` is nonempty. -/
theorem simPredictorSet_nonempty : simPredictorSet.Nonempty :=
  ⟨simInitThetaHat, simInitThetaHat_mem⟩

/-! ### Part 4: Time-Varying Plant Parameters, Disturbance, and Square-Wave Reference -/

/-- The benchmark time-varying plant parameters at discrete time $t \in \mathbb{Z}$:
$a_1(t) = 2 \cos(\frac{1}{100} t)$, $a_2(t) = -2 \sin(\frac{1}{300} t)$,
$b_0(t) = \frac{13}{4} - \frac{7}{4} \cos(\frac{1}{125} t)$, and
$b_1(t) = -\cos(\frac{1}{50} t)$. -/
noncomputable def simTimeVaryingParams (t : ℤ) : PlantParams 2 1 where
  a := fun i ↦
    if i.1 = 0 then 2 * Real.cos ((1 / 100 : ℝ) * (t : ℝ))
    else -2 * Real.sin ((1 / 300 : ℝ) * (t : ℝ))
  b := fun i ↦
    if i.1 = 0 then (13 / 4 : ℝ) - (7 / 4 : ℝ) * Real.cos ((1 / 125 : ℝ) * (t : ℝ))
    else -Real.cos ((1 / 50 : ℝ) * (t : ℝ))

/-- First time-varying output parameter $a_1(t) = 2 \cos(\frac{1}{100} t)$. -/
@[simp]
theorem simTimeVaryingParams_a_zero (t : ℤ) :
    (simTimeVaryingParams t).a 0 = 2 * Real.cos ((1 / 100 : ℝ) * (t : ℝ)) := by
  rfl

/-- Second time-varying output parameter $a_2(t) = -2 \sin(\frac{1}{300} t)$. -/
@[simp]
theorem simTimeVaryingParams_a_one (t : ℤ) :
    (simTimeVaryingParams t).a 1 = -2 * Real.sin ((1 / 300 : ℝ) * (t : ℝ)) := by
  rfl

/-- First time-varying input parameter
$b_0(t) = \frac{13}{4} - \frac{7}{4} \cos(\frac{1}{125} t)$. -/
@[simp]
theorem simTimeVaryingParams_b_zero (t : ℤ) :
    (simTimeVaryingParams t).b 0 =
      (13 / 4 : ℝ) - (7 / 4 : ℝ) * Real.cos ((1 / 125 : ℝ) * (t : ℝ)) := by
  rfl

/-- Second time-varying input parameter $b_1(t) = -\cos(\frac{1}{50} t)$. -/
@[simp]
theorem simTimeVaryingParams_b_one (t : ℤ) :
    (simTimeVaryingParams t).b 1 = -Real.cos ((1 / 50 : ℝ) * (t : ℝ)) := by
  rfl

/-- Time-varying high-frequency gain
$b_0(t) = \frac{13}{4} - \frac{7}{4} \cos(\frac{1}{125} t)$. -/
@[simp]
theorem simTimeVaryingParams_b0 (t : ℤ) :
    (simTimeVaryingParams t).b0 =
      (13 / 4 : ℝ) - (7 / 4 : ℝ) * Real.cos ((1 / 125 : ℝ) * (t : ℝ)) := by
  rfl

/-- At every discrete time step $t \in \mathbb{Z}$, the time-varying plant parameters
`simTimeVaryingParams t` lie in `simPlantSet`. -/
theorem simTimeVaryingParams_mem (t : ℤ) : simTimeVaryingParams t ∈ simPlantSet := by
  have hcos1_lo := Real.neg_one_le_cos ((1 / 100 : ℝ) * (t : ℝ))
  have hcos1_hi := Real.cos_le_one ((1 / 100 : ℝ) * (t : ℝ))
  have hsin_lo := Real.neg_one_le_sin ((1 / 300 : ℝ) * (t : ℝ))
  have hsin_hi := Real.sin_le_one ((1 / 300 : ℝ) * (t : ℝ))
  have hcos2_lo := Real.neg_one_le_cos ((1 / 125 : ℝ) * (t : ℝ))
  have hcos2_hi := Real.cos_le_one ((1 / 125 : ℝ) * (t : ℝ))
  have hcos3_lo := Real.neg_one_le_cos ((1 / 50 : ℝ) * (t : ℝ))
  have hcos3_hi := Real.cos_le_one ((1 / 50 : ℝ) * (t : ℝ))
  refine ⟨⟨by simp; linarith, by simp; linarith⟩,
    ⟨by simp; linarith, by simp; linarith⟩,
    ⟨by simp; linarith, by simp; linarith⟩,
    ⟨by simp; linarith, by simp; linarith⟩⟩

/-- At every discrete time step $t \in \mathbb{Z}$, the predictor parameter vector associated with
`simTimeVaryingParams t` lies in `simPredictorSet`. -/
theorem predictorParam_simTimeVaryingParams_mem (t : ℤ) :
    predictorParam (simTimeVaryingParams t) simRefModel ∈ simPredictorSet :=
  predictorParam_mem_simPredictorSet_of_mem_simPlantSet (simTimeVaryingParams_mem t)

/-- The benchmark bounded disturbance signal
$w(t) = \frac{1}{10} \cos(10 t)$ for $200 < t \le 500$ and $w(t) = 0$ otherwise. -/
noncomputable def simDisturbance (t : ℤ) : ℝ :=
  if 200 < t ∧ t ≤ 500 then (1 / 10 : ℝ) * Real.cos (10 * (t : ℝ)) else 0

/-- Pointwise bound $|w(t)| \le \frac{1}{10}$ for the benchmark disturbance signal. -/
theorem abs_simDisturbance_le (t : ℤ) : |simDisturbance t| ≤ 1 / 10 := by
  unfold simDisturbance
  split_ifs
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hcos : |Real.cos (10 * (t : ℝ))| ≤ 1 := Real.abs_cos_le_one (10 * (t : ℝ))
    linarith
  · norm_num

/-- The benchmark disturbance signal `simDisturbance` belongs to $\boldsymbol{\ell}_\infty$. -/
theorem isBoundedSeq_simDisturbance : IsBoundedSeq simDisturbance :=
  isBoundedSeq_of_forall_le (1 / 10 : ℝ) abs_simDisturbance_le

/-- The $\boldsymbol{\ell}_\infty$ norm of `simDisturbance` satisfies
$\|w\|_\infty \le \frac{1}{10}$. -/
theorem linftyNorm_simDisturbance_le : linftyNorm simDisturbance ≤ 1 / 10 :=
  linftyNorm_le_of_forall_le (by norm_num) abs_simDisturbance_le

/-- The unit square-wave reference command $r(t) \in \{-1, 1\}$ with period $200$ steps. -/
@[expose] def simSquareWaveRef (t : ℤ) : ℝ :=
  if t % 200 < 100 then 1 else -1

/-- Definitional unfolding of `simSquareWaveRef`. -/
theorem simSquareWaveRef_def (t : ℤ) :
    simSquareWaveRef t = if t % 200 < 100 then 1 else -1 :=
  rfl

/-- Periodicity $r(t + 200) = r(t)$ of the unit square-wave reference command. -/
theorem simSquareWaveRef_periodic (t : ℤ) :
    simSquareWaveRef (t + 200) = simSquareWaveRef t := by
  simp [simSquareWaveRef, Int.add_emod_right]

/-- Every sample of the unit square-wave reference command has unit magnitude $|r(t)| = 1$. -/
@[simp]
theorem abs_simSquareWaveRef (t : ℤ) : |simSquareWaveRef t| = 1 := by
  unfold simSquareWaveRef
  split_ifs <;> norm_num

/-- The unit square-wave reference command belongs to $\boldsymbol{\ell}_\infty$. -/
theorem isBoundedSeq_simSquareWaveRef : IsBoundedSeq simSquareWaveRef :=
  isBoundedSeq_of_forall_le 1 fun t ↦ (abs_simSquareWaveRef t).le

/-- The $\boldsymbol{\ell}_\infty$ supremum norm of the unit square-wave reference command is
$1$. -/
@[simp]
theorem linftyNorm_simSquareWaveRef : linftyNorm simSquareWaveRef = 1 := by
  refine le_antisymm ?_ ?_
  · exact linftyNorm_le_of_forall_le (by norm_num) fun t ↦ (abs_simSquareWaveRef t).le
  · have h0 := abs_le_linftyNorm isBoundedSeq_simSquareWaveRef 0
    simpa only [abs_simSquareWaveRef] using h0

end Papers.arxiv_2109_10611
