module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.Basic
public import PaperLib.Analysis.BooleanFunction.SubquadraticChaos
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# High-Dimensional Rademacher Sum Bounds and Dimension Constants

This module formalizes the high-dimensional Rademacher sum bounds and dimension-dependent
Tomaszewski and Oleszkiewicz constants for `arXiv:2104.10005v4` under standard Lean axioms:

- **Vector Rademacher sums and law bridge**: `vecCubeRademacherSum`, its second-moment identity
  `integral_norm_sq_vecCubeRademacherSum`, and pushforward law equivalence
  `IsRademacherFamily.map_vecSum_eq`, `IsRademacherFamily.measureReal_vecSum_mem_eq_cubeProb`,
  `IsRademacherFamily.integral_norm_sq_vecSum_eq` for general finite Rademacher families.
- **Homogeneous degree-$2$ Walsh chaos bound**: `highDimBound`, `highDimBound_gt`, the
  zero-mean Cauchy–Schwarz bound `cubeLpNorm_one_sq_le_four_mul_cubeProb_mul_cubeLpNorm_two_sq`,
  and the two-sided lower bounds `prop_0_035_cube`, `prop_0_035`, `thm_intro_dim`, and
  `thm_intro_dim_fin`.
- **High-dimensional Tomaszewski and Oleszkiewicz constants**: `tomaszewskiConst`,
  `oleszkiewiczConst`, monotonicity in the ambient dimension (`tomaszewskiConst_antitone`,
  `oleszkiewiczConst_antitone`), universal lower bounds (`highDimBound_le_tomaszewskiConst`,
  `highDimBound_le_oleszkiewiczConst`), and explicit upper-bound witnesses in dimensions $1, 2, 3$
  (`tomaszewskiConst_one_le`, `oleszkiewiczConst_one_le`, `tomaszewskiConst_two_le`,
  `tomaszewskiConst_three_le`).

## Source correspondence

- `editedarxivjune.tex`:
  - Introduction, Theorem 1.4 (lines 134–139): `thm_intro_dim`, `thm_intro_dim_fin`.
  - Section 7 (lines 1377–1432):
    - Proposition 7.1 (lines 1384–1416) and Eqs. (47)–(49): `highDimBound`, `highDimBound_gt`,
      `cubeLpNorm_one_sq_le_four_mul_cubeProb_mul_cubeLpNorm_two_sq`, `prop_0_035_cube`,
      `prop_0_035`.
    - High-dimensional constants $T_d, O_d$ and explicit witnesses (lines 1420–1431):
      `tomaszewskiConst`, `oleszkiewiczConst`, `tomaszewskiConst_antitone`,
      `oleszkiewiczConst_antitone`, `highDimBound_le_tomaszewskiConst`,
      `highDimBound_le_oleszkiewiczConst`, `tomaszewskiConst_one_le`, `oleszkiewiczConst_one_le`,
      `tomaszewskiConst_two_le`, `tomaszewskiConst_three_le`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory BooleanFunction
open CommunicationComplexity (boolSign boolSign_def boolSign_mul_self)
open scoped ENNReal Finset RealInnerProductSpace

/-! ### Vector-Valued Rademacher Sums and Law Equivalence -/

/-- Vector-valued Rademacher sum `∑ i, boolSign (ω i) • v i` on the Boolean cube `ι → Bool`. -/
def vecCubeRademacherSum {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (ω : ι → Bool) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, boolSign (ω i) • v i

/-- Unapplied definitional equality for `vecCubeRademacherSum`. -/
theorem vecCubeRademacherSum_def {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    vecCubeRademacherSum v = fun ω ↦ ∑ i, boolSign (ω i) • v i := by exact rfl

/-- Evaluation formula for `vecCubeRademacherSum`. -/
@[simp, grind =]
theorem vecCubeRademacherSum_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (ω : ι → Bool) :
    vecCubeRademacherSum v ω = ∑ i, boolSign (ω i) • v i := by exact rfl

/-- `BooleanFunction.cubeExpect` coincides with integration against `uniformBoolCubeMeasure`. -/
theorem cubeExpect_eq_integral_uniformBoolCubeMeasure {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) :
    cubeExpect f = ∫ ω, f ω ∂uniformBoolCubeMeasure ι := by
  classical
  rw [cubeExpect_def, integral_uniformBoolCubeMeasure, smul_eq_mul, div_eq_inv_mul]
  congr 1
  have hsub : BooleanFunction.instFintypeBoolCube (ι := ι) = Pi.instFintype :=
    Subsingleton.elim _ _
  rw [hsub]

/-- `cubeProb E` equals the uniform cube expectation of the `{0, 1}`-valued indicator of `E`. -/
theorem cubeProb_eq_cubeExpect_indicator {ι : Type*} [Fintype ι] (E : Set (ι → Bool)) :
    cubeProb E = cubeExpect (fun ω ↦ E.indicator (1 : (ι → Bool) → ℝ) ω) := by
  rw [cubeExpect_eq_integral_uniformBoolCubeMeasure, integral_indicator_eq_cubeProb]

/-- Expanding `‖vecCubeRademacherSum v ω‖ ^ 2` into its constant diagonal term and level-two
Walsh characters. -/
theorem norm_sq_vecCubeRademacherSum {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (ω : ι → Bool) :
    ‖vecCubeRademacherSum v ω‖ ^ 2 =
      (∑ i, ‖v i‖ ^ 2) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ⟪v i, v j⟫ * walshChar ({i, j} : Finset ι) ω := by
  rw [vecCubeRademacherSum_apply, ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hsplit : ∀ i : ι,
      ∑ j : ι, boolSign (ω i) * (boolSign (ω j) * ⟪v i, v j⟫) =
        ‖v i‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase i, ⟪v i, v j⟫ * walshChar ({i, j} : Finset ι) ω := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · rw [← mul_assoc, boolSign_mul_self, one_mul, real_inner_self_eq_norm_sq]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [walshChar_insert (by simp [hij]), walshChar_singleton]
      ring
  simp_rw [hsplit, Finset.sum_add_distrib]

/-- Every Walsh–Fourier coefficient of `ω ↦ ‖vecCubeRademacherSum v ω‖ ^ 2 - ∑ i, ‖v i‖ ^ 2`
outside level two vanishes. -/
theorem fourierCoeff_norm_sq_vecCubeRademacherSum_sub {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) {S : Finset ι} (hS : S.card ≠ 2) :
    fourierCoeff (fun ω ↦ ‖vecCubeRademacherSum v ω‖ ^ 2 - ∑ i, ‖v i‖ ^ 2) S = 0 := by
  classical
  have hfun : (fun ω ↦ ‖vecCubeRademacherSum v ω‖ ^ 2 - ∑ i, ‖v i‖ ^ 2) =
      fun ω ↦ ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ⟪v i, v j⟫ * walshChar ({i, j} : Finset ι) ω := by
    ext ω
    rw [norm_sq_vecCubeRademacherSum, add_sub_cancel_left]
  rw [hfun, fourierCoeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [fourierCoeff_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [fourierCoeff_smul, fourierCoeff_walshChar]
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hne : ({i, j} : Finset ι) ≠ S := by
    intro heq
    apply hS
    rw [← heq, Finset.card_pair hij]
  simp [hne]

/-- The centered squared norm `ω ↦ ‖vecCubeRademacherSum v ω‖ ^ 2 - ∑ i, ‖v i‖ ^ 2` is purely
homogeneous of Walsh–Fourier degree two. -/
theorem fourierLevelProj_two_norm_sq_vecCubeRademacherSum_sub {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    fourierLevelProj 2 (fun ω ↦ ‖vecCubeRademacherSum v ω‖ ^ 2 - ∑ i, ‖v i‖ ^ 2) =
      fun ω ↦ ‖vecCubeRademacherSum v ω‖ ^ 2 - ∑ i, ‖v i‖ ^ 2 := by
  classical
  let f : (ι → Bool) → ℝ := fun ω ↦ ‖vecCubeRademacherSum v ω‖ ^ 2 - ∑ i, ‖v i‖ ^ 2
  ext ω
  change fourierLevelProj 2 f ω = f ω
  rw [fourierLevelProj_def]
  conv_rhs => rw [fourier_inversion f ω]
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
  have hcard : S.card ≠ 2 := by
    intro hc
    exact hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hc⟩)
  rw [fourierCoeff_norm_sq_vecCubeRademacherSum_sub v hcard, zero_mul]

/-- Uniform cube expectation of `‖vecCubeRademacherSum v ω‖ ^ 2` equals `∑ i, ‖v i‖ ^ 2`. -/
theorem cubeExpect_norm_sq_vecCubeRademacherSum {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    cubeExpect (fun ω ↦ ‖vecCubeRademacherSum v ω‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  have h0 := fourierCoeff_norm_sq_vecCubeRademacherSum_sub v (S := ∅) (by simp)
  rw [fourierCoeff_empty, cubeExpect_sub, cubeExpect_const] at h0
  linarith

/-- Mean squared Euclidean norm of `vecCubeRademacherSum` under `uniformBoolCubeMeasure`. -/
theorem integral_norm_sq_vecCubeRademacherSum {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖vecCubeRademacherSum v ω‖ ^ 2 ∂uniformBoolCubeMeasure ι = ∑ i, ‖v i‖ ^ 2 := by
  rw [← cubeExpect_eq_integral_uniformBoolCubeMeasure, cubeExpect_norm_sq_vecCubeRademacherSum]

private theorem IsRademacherFamily.aemeasurable_vecSum {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {d : ℕ} {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    AEMeasurable (fun ω ↦ ∑ i, ε i ω • v i) P := by
  have hmarg := ((isRademacherFamily_iff P ε).mp hε).2.2
  have h := Finset.aemeasurable_sum (Finset.univ : Finset ι) fun i _ ↦
    (TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (hmarg i)).smul_const (v i)
  exact h.congr (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Pushforward measure of `∑ i, ε i ω • v i` under any finite `IsRademacherFamily` coincides
with the pushforward of `vecCubeRademacherSum v` under `uniformBoolCubeMeasure ι`. -/
theorem IsRademacherFamily.map_vecSum_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {d : ℕ}
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    P.map (fun ω ↦ ∑ i, ε i ω • v i) =
      (uniformBoolCubeMeasure ι).map (vecCubeRademacherSum v) := by
  let L : (ι → ℝ) → EuclideanSpace ℝ (Fin d) := fun x ↦ ∑ i, x i • v i
  have hL : Measurable L := by fun_prop
  have hmarg := ((isRademacherFamily_iff P ε).mp hε).2.2
  have hae₁ : AEMeasurable (fun ω i ↦ ε i ω) P := by
    rw [aemeasurable_pi_iff]
    exact fun i ↦ TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (hmarg i)
  calc
    P.map (fun ω ↦ ∑ i, ε i ω • v i)
        = (P.map (fun ω i ↦ ε i ω)).map L :=
        (AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hae₁).symm
    _ = (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure).map L := by
        rw [hε.map_pi_eq]
    _ = ((uniformBoolCubeMeasure ι).map (fun ω i ↦ boolSign (ω i))).map L := by
        rw [(isRademacherFamily_uniformBoolCubeMeasure ι).map_pi_eq]
    _ = (uniformBoolCubeMeasure ι).map (vecCubeRademacherSum v) :=
        Measure.map_map hL (measurable_of_finite _)

/-- Law equivalence bridge for vector-valued Rademacher sums: for any measurable set
`S ⊆ EuclideanSpace ℝ (Fin d)`, `P.real {ω | (∑ i, ε i ω • v i) ∈ S}` equals
`cubeProb {ω | vecCubeRademacherSum v ω ∈ S}`. -/
theorem IsRademacherFamily.measureReal_vecSum_mem_eq_cubeProb {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {d : ℕ} {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (v : ι → EuclideanSpace ℝ (Fin d)) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    P.real {ω | (∑ i, ε i ω • v i) ∈ S} = cubeProb {ω | vecCubeRademacherSum v ω ∈ S} := by
  simp only [cubeProb_apply, measureReal_def]
  congr 1
  calc
    P ((fun ω ↦ ∑ i, ε i ω • v i) ⁻¹' S)
        = (P.map (fun ω ↦ ∑ i, ε i ω • v i)) S :=
        (Measure.map_apply_of_aemeasurable (hε.aemeasurable_vecSum v) hS).symm
    _ = ((uniformBoolCubeMeasure ι).map (vecCubeRademacherSum v)) S := by
        rw [hε.map_vecSum_eq v]
    _ = uniformBoolCubeMeasure ι (vecCubeRademacherSum v ⁻¹' S) :=
        Measure.map_apply (measurable_of_finite _) hS

/-- Law equivalence for the Euclidean norm of a vector-valued Rademacher sum. -/
theorem IsRademacherFamily.measureReal_norm_vecSum_mem_eq_cubeProb {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {d : ℕ} {P : Measure Ω} {ε : ι → Ω → ℝ}
    (hε : IsRademacherFamily P ε) (v : ι → EuclideanSpace ℝ (Fin d)) {S : Set ℝ}
    (hS : MeasurableSet S) :
    P.real {ω | ‖∑ i, ε i ω • v i‖ ∈ S} = cubeProb {ω | ‖vecCubeRademacherSum v ω‖ ∈ S} :=
  hε.measureReal_vecSum_mem_eq_cubeProb v (hS.preimage continuous_norm.measurable)

/-- Mean squared Euclidean norm `𝔼[‖∑ i, ε i • v i‖²] = ∑ i, ‖v i‖²` for any finite
`IsRademacherFamily`. -/
theorem IsRademacherFamily.integral_norm_sq_vecSum_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {d : ℕ} {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖∑ i, ε i ω • v i‖ ^ 2 ∂P = ∑ i, ‖v i‖ ^ 2 := by
  have hsq : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 := by fun_prop
  calc
    ∫ ω, ‖∑ i, ε i ω • v i‖ ^ 2 ∂P
        = ∫ x, ‖x‖ ^ 2 ∂P.map (fun ω ↦ ∑ i, ε i ω • v i) :=
        (integral_map (hε.aemeasurable_vecSum v) hsq.aestronglyMeasurable).symm
    _ = ∫ x, ‖x‖ ^ 2 ∂(uniformBoolCubeMeasure ι).map (vecCubeRademacherSum v) := by
        rw [hε.map_vecSum_eq v]
    _ = ∫ ω, ‖vecCubeRademacherSum v ω‖ ^ 2 ∂uniformBoolCubeMeasure ι :=
        integral_map (measurable_of_finite _).aemeasurable hsq.aestronglyMeasurable
    _ = ∑ i, ‖v i‖ ^ 2 := integral_norm_sq_vecCubeRademacherSum v

/-! ### High-Dimensional Constant and Degree-Two Chaos Bound -/

/-- The universal high-dimensional probability lower bound `(1 - √(1 - 1 / e²)) / 2`. -/
noncomputable def highDimBound : ℝ :=
  (1 - Real.sqrt (1 - 1 / Real.exp 2)) / 2

/-- Definitional equality for `highDimBound`. -/
theorem highDimBound_def : highDimBound = (1 - Real.sqrt (1 - 1 / Real.exp 2)) / 2 := by
  exact rfl

/-- Numerical lower bound `0.035 < (1 - √(1 - 1 / e²)) / 2`. -/
theorem highDimBound_gt : (35 / 1000 : ℝ) < highDimBound := by
  rw [highDimBound_def]
  have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he2_eq : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have he2_lt : Real.exp 2 < 10000 / 1351 := by
    rw [he2_eq]
    have hsq : Real.exp 1 ^ 2 < (272 / 100 : ℝ) ^ 2 := by nlinarith
    linarith [hsq, show ((272 / 100 : ℝ) ^ 2) < 10000 / 1351 by norm_num]
  have he2_pos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  have hinv : (1351 / 10000 : ℝ) < 1 / Real.exp 2 := by
    rw [lt_div_iff₀ he2_pos]
    linarith [he2_lt]
  have hsub : 1 - 1 / Real.exp 2 < (93 / 100 : ℝ) ^ 2 := by linarith [hinv]
  have hsqrt : Real.sqrt (1 - 1 / Real.exp 2) < 93 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    exact hsub
  linarith

/-- Positivity of `highDimBound`. -/
theorem highDimBound_pos : 0 < highDimBound :=
  lt_trans (by norm_num) highDimBound_gt

/-- Upper bound `highDimBound ≤ 1 / 2`. -/
theorem highDimBound_le_half : highDimBound ≤ 1 / 2 := by
  rw [highDimBound_def]
  have hnn : 0 ≤ Real.sqrt (1 - 1 / Real.exp 2) := Real.sqrt_nonneg _
  linarith

private theorem highDimBound_le_of_mul_one_sub {p : ℝ}
    (hprod : 1 / (4 * Real.exp 2) ≤ p * (1 - p)) :
    highDimBound ≤ p ∧ highDimBound ≤ 1 - p := by
  have he2_pos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  have hsq : (1 / 2 - p) ^ 2 ≤ (1 - 1 / Real.exp 2) / 4 := by
    have h1 : (1 / 2 - p) ^ 2 = 1 / 4 - p * (1 - p) := by ring
    have h2 : 1 / 4 - 1 / (4 * Real.exp 2) = (1 - 1 / Real.exp 2) / 4 := by
      field_simp [he2_pos.ne']
    linarith
  have habs_sq : (1 / 2 - p) ^ 2 ≤ (Real.sqrt (1 - 1 / Real.exp 2) / 2) ^ 2 := by
    have hnn : 0 ≤ 1 - 1 / Real.exp 2 := by
      have he1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have hdiv : 1 / Real.exp 2 ≤ 1 := (div_le_one he2_pos).mpr he1
      linarith
    rw [div_pow, Real.sq_sqrt hnn]
    norm_num at hsq ⊢
    exact hsq
  have hbound : |1 / 2 - p| ≤ Real.sqrt (1 - 1 / Real.exp 2) / 2 := by
    have hrhs : 0 ≤ Real.sqrt (1 - 1 / Real.exp 2) / 2 := by positivity
    nlinarith [sq_abs (1 / 2 - p), abs_nonneg (1 / 2 - p)]
  rw [abs_le] at hbound
  rw [highDimBound_def]
  constructor <;> linarith

private theorem sq_cubeExpect_le_cubeProb_mul_cubeExpect_sq {ι : Type*} [Fintype ι]
    (E : Set (ι → Bool)) (g : (ι → Bool) → ℝ) (hsupp : ∀ ω, ω ∉ E → g ω = 0) :
    (cubeExpect g) ^ 2 ≤ cubeProb E * cubeExpect (fun ω ↦ g ω ^ 2) := by
  classical
  let ind : (ι → Bool) → ℝ := fun ω ↦ E.indicator (1 : (ι → Bool) → ℝ) ω
  have hmul : ∀ ω : ι → Bool, ind ω * g ω = g ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · simp [ind, hω]
    · simp [ind, hω, hsupp ω hω]
  have hind_sq : ∀ ω : ι → Bool, ind ω ^ 2 = ind ω := fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [ind, hω]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι → Bool)) ind g
  simp_rw [hmul, hind_sq] at hcs
  have hN : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [cubeProb_eq_cubeExpect_indicator, cubeExpect_def, cubeExpect_def, cubeExpect_def]
  have hsub : BooleanFunction.instFintypeBoolCube (ι := ι) = Pi.instFintype :=
    Subsingleton.elim _ _
  rw [hsub, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

/-- Zero-mean Cauchy–Schwarz comparison on the Boolean cube: if `𝔼[f] = 0`, then
`‖f‖₁² ≤ 4 · Pr[f > 0] · Pr[f ≤ 0] · ‖f‖₂²`. -/
theorem cubeLpNorm_one_sq_le_four_mul_cubeProb_mul_cubeLpNorm_two_sq {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) (hf : cubeExpect f = 0) :
    cubeLpNorm 1 f ^ 2 ≤
      4 * cubeProb {ω | 0 < f ω} * cubeProb {ω | f ω ≤ 0} * cubeLpNorm 2 f ^ 2 := by
  let P : Set (ι → Bool) := {ω | 0 < f ω}
  let N : Set (ι → Bool) := {ω | f ω ≤ 0}
  let fPos : (ι → Bool) → ℝ := fun ω ↦ if 0 < f ω then f ω else 0
  let fNeg : (ι → Bool) → ℝ := fun ω ↦ if f ω ≤ 0 then -f ω else 0
  have hPN_sum : cubeProb P + cubeProb N = 1 := by
    have hdisj : Disjoint P N := Set.disjoint_left.mpr fun ω hP hN ↦ by
      simp only [P, N, Set.mem_ofPred_eq] at hP hN
      exact not_lt_of_ge hN hP
    have hunion : P ∪ N = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, P, N]
      exact lt_or_ge 0 (f ω)
    rw [← cubeProb_union_disjoint hdisj, hunion, cubeProb_univ]
  have hsub : ∀ ω, f ω = fPos ω - fNeg ω := fun ω ↦ by
    by_cases h : 0 < f ω
    · have hle : ¬ f ω ≤ 0 := not_le_of_gt h
      simp [fPos, fNeg, h, hle]
    · have hle : f ω ≤ 0 := le_of_not_gt h
      simp [fPos, fNeg, h, hle]
  have habs : ∀ ω, |f ω| = fPos ω + fNeg ω := fun ω ↦ by
    by_cases h : 0 < f ω
    · have hle : ¬ f ω ≤ 0 := not_le_of_gt h
      simp [fPos, fNeg, h, hle, abs_of_pos h]
    · have hle : f ω ≤ 0 := le_of_not_gt h
      simp [fPos, fNeg, h, hle, abs_of_nonpos hle]
  have hsq : ∀ ω, f ω ^ 2 = fPos ω ^ 2 + fNeg ω ^ 2 := fun ω ↦ by
    by_cases h : 0 < f ω
    · have hle : ¬ f ω ≤ 0 := not_le_of_gt h
      simp [fPos, fNeg, h, hle]
    · have hle : f ω ≤ 0 := le_of_not_gt h
      simp [fPos, fNeg, h, hle]
  have heq_pn : cubeExpect fPos = cubeExpect fNeg := by
    have h0 : cubeExpect (fun ω ↦ fPos ω - fNeg ω) = 0 := by
      simpa only [← hsub] using hf
    rw [cubeExpect_sub] at h0
    linarith
  have hl1 : cubeLpNorm 1 f = cubeExpect fPos + cubeExpect fNeg := by
    rw [cubeLpNorm_one]
    simpa only [habs] using cubeExpect_add fPos fNeg
  have hpos_half : cubeExpect fPos = cubeLpNorm 1 f / 2 := by linarith
  have hneg_half : cubeExpect fNeg = cubeLpNorm 1 f / 2 := by linarith
  have hcsP := sq_cubeExpect_le_cubeProb_mul_cubeExpect_sq P fPos fun ω hω ↦ by
    simp only [P, Set.mem_ofPred_eq] at hω
    simp [fPos, hω]
  have hcsN := sq_cubeExpect_le_cubeProb_mul_cubeExpect_sq N fNeg fun ω hω ↦ by
    simp only [N, Set.mem_ofPred_eq] at hω
    simp [fNeg, hω]
  rw [hpos_half] at hcsP
  rw [hneg_half] at hcsN
  have hl2 : cubeLpNorm 2 f ^ 2 =
      cubeExpect (fun ω ↦ fPos ω ^ 2) + cubeExpect (fun ω ↦ fNeg ω ^ 2) := by
    rw [cubeLpNorm_two_sq]
    simpa only [hsq] using cubeExpect_add (fun ω ↦ fPos ω ^ 2) (fun ω ↦ fNeg ω ^ 2)
  have hp_nn : 0 ≤ cubeProb P := cubeProb_nonneg P
  have hn_nn : 0 ≤ cubeProb N := cubeProb_nonneg N
  rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
  · rw [← hp0, zero_mul] at hcsP
    have hnorm0 : cubeLpNorm 1 f = 0 := by nlinarith [sq_nonneg (cubeLpNorm 1 f / 2)]
    rw [hnorm0, zero_pow (by norm_num)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp_nn) hn_nn) (sq_nonneg _)
  rcases eq_or_lt_of_le hn_nn with hn0 | hn_pos
  · rw [← hn0, zero_mul] at hcsN
    have hnorm0 : cubeLpNorm 1 f = 0 := by nlinarith [sq_nonneg (cubeLpNorm 1 f / 2)]
    rw [hnorm0, zero_pow (by norm_num)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp_nn) hn_nn) (sq_nonneg _)
  have hdivP : (cubeLpNorm 1 f / 2) ^ 2 / cubeProb P ≤ cubeExpect (fun ω ↦ fPos ω ^ 2) :=
    (div_le_iff₀ hp_pos).mpr (by linarith)
  have hdivN : (cubeLpNorm 1 f / 2) ^ 2 / cubeProb N ≤ cubeExpect (fun ω ↦ fNeg ω ^ 2) :=
    (div_le_iff₀ hn_pos).mpr (by linarith)
  have hsum_le : (cubeLpNorm 1 f / 2) ^ 2 / cubeProb P + (cubeLpNorm 1 f / 2) ^ 2 / cubeProb N ≤
      cubeLpNorm 2 f ^ 2 := by
    rw [hl2]
    linarith
  have hcomb : (cubeLpNorm 1 f / 2) ^ 2 / cubeProb P + (cubeLpNorm 1 f / 2) ^ 2 / cubeProb N =
      cubeLpNorm 1 f ^ 2 / (4 * cubeProb P * cubeProb N) := by
    have hden : 4 * cubeProb P * cubeProb N ≠ 0 := by positivity
    field_simp [hp_pos.ne', hn_pos.ne', hden]
    linear_combination 4 * cubeLpNorm 1 f ^ 2 * hPN_sum
  rw [hcomb] at hsum_le
  exact (div_le_iff₀ (by positivity : 0 < 4 * cubeProb P * cubeProb N)).mp hsum_le |>.trans_eq
    (by ring)

/-- Any degree-two homogeneous Walsh polynomial `f` on the Boolean cube has both nonnegativity
and nonpositivity probabilities at least `highDimBound`. -/
theorem highDimBound_le_cubeProb_of_fourierLevelProj_two {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) (hf : fourierLevelProj 2 f = f) :
    highDimBound ≤ cubeProb {ω | 0 ≤ f ω} ∧ highDimBound ≤ cubeProb {ω | f ω ≤ 0} := by
  have hmean : cubeExpect f = 0 := by
    rw [← fourierCoeff_empty, ← hf]
    have hcoeff : fourierCoeff (fourierLevelProj 2 f) ∅ = 0 := by
      classical
      change fourierCoeff
        (fun x ↦ ∑ S ∈ (Finset.univ : Finset ι).powersetCard 2,
          fourierCoeff f S * walshChar S x) ∅ = 0
      rw [fourierCoeff_sum]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [fourierCoeff_smul, fourierCoeff_walshChar]
      have hne : S ≠ ∅ := by
        intro h
        have hc := (Finset.mem_powersetCard.mp hS).2
        simp [h] at hc
      simp [hne]
    exact hcoeff
  have hcs := cubeLpNorm_one_sq_le_four_mul_cubeProb_mul_cubeLpNorm_two_sq f hmean
  have hit := cubeLpNorm_two_le_exp_one_mul_one_of_fourierLevelProj_two hf
  have hnorm1_nn : 0 ≤ cubeLpNorm 1 f := cubeLpNorm_nonneg 1 f
  have hnorm2_nn : 0 ≤ cubeLpNorm 2 f := cubeLpNorm_nonneg 2 f
  rcases eq_or_lt_of_le hnorm1_nn with hzero | hpos
  · have habs0 : cubeExpect (fun ω ↦ |f ω|) = 0 := by
      rw [← cubeLpNorm_one, ← hzero]
    have hf0 : ∀ ω, f ω = 0 := fun ω ↦
      abs_eq_zero.mp ((cubeExpect_eq_zero_iff_of_nonneg fun x ↦ abs_nonneg (f x)).mp habs0 ω)
    have huniv₁ : {ω | 0 ≤ f ω} = Set.univ := by ext ω; simp [hf0 ω]
    have huniv₂ : {ω | f ω ≤ 0} = Set.univ := by ext ω; simp [hf0 ω]
    rw [huniv₁, huniv₂, cubeProb_univ]
    exact ⟨highDimBound_le_half.trans (by norm_num), highDimBound_le_half.trans (by norm_num)⟩
  · have hsq_it : cubeLpNorm 2 f ^ 2 ≤ Real.exp 2 * cubeLpNorm 1 f ^ 2 := by
      have h1 : cubeLpNorm 2 f ^ 2 ≤ (Real.exp 1 * cubeLpNorm 1 f) ^ 2 :=
        pow_le_pow_left₀ hnorm2_nn hit 2
      have he2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
      rwa [mul_pow, he2] at h1
    have hcoeff_nn : 0 ≤ 4 * cubeProb {ω | 0 < f ω} * cubeProb {ω | f ω ≤ 0} :=
      mul_nonneg (mul_nonneg (by norm_num) (cubeProb_nonneg _)) (cubeProb_nonneg _)
    have hmul : cubeLpNorm 1 f ^ 2 ≤
        4 * cubeProb {ω | 0 < f ω} * cubeProb {ω | f ω ≤ 0} *
          (Real.exp 2 * cubeLpNorm 1 f ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left hsq_it hcoeff_nn)
    have hprod : 1 ≤ 4 * Real.exp 2 * (cubeProb {ω | 0 < f ω} * cubeProb {ω | f ω ≤ 0}) := by
      have hsq_pos : 0 < cubeLpNorm 1 f ^ 2 := sq_pos_of_pos hpos
      nlinarith
    have hcompl : cubeProb {ω | f ω ≤ 0} = 1 - cubeProb {ω | 0 < f ω} := by
      have heq : {ω | f ω ≤ 0} = ({ω | 0 < f ω})ᶜ := by ext ω; simp [not_lt]
      rw [heq, cubeProb_compl]
    rw [hcompl] at hprod
    have hprod' : 1 / (4 * Real.exp 2) ≤
        cubeProb {ω | 0 < f ω} * (1 - cubeProb {ω | 0 < f ω}) :=
      (div_le_iff₀ (by positivity : 0 < 4 * Real.exp 2)).mpr (by linarith)
    have ⟨hP, hN⟩ := highDimBound_le_of_mul_one_sub hprod'
    rw [← hcompl] at hN
    refine ⟨hP.trans (cubeProb_mono fun ω hω ↦ ?_), hN⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω

/-- High-dimensional two-sided Rademacher bound on the Boolean cube: if `∑ i, ‖v i‖² = 1`,
then both `Pr[‖X‖ ≥ 1]` and `Pr[‖X‖ ≤ 1]` are at least `highDimBound > 0.035`. -/
theorem prop_0_035_cube {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    highDimBound ≤ cubeProb {ω | 1 ≤ ‖vecCubeRademacherSum v ω‖} ∧
      (35 / 1000 : ℝ) < highDimBound ∧
      highDimBound ≤ cubeProb {ω | ‖vecCubeRademacherSum v ω‖ ≤ 1} := by
  have hproj : fourierLevelProj 2 (fun ω ↦ ‖vecCubeRademacherSum v ω‖ ^ 2 - 1) =
      fun ω ↦ ‖vecCubeRademacherSum v ω‖ ^ 2 - 1 := by
    simpa only [hv] using fourierLevelProj_two_norm_sq_vecCubeRademacherSum_sub v
  have ⟨hge, hle⟩ := highDimBound_le_cubeProb_of_fourierLevelProj_two _ hproj
  have hset₁ : {ω | 0 ≤ ‖vecCubeRademacherSum v ω‖ ^ 2 - 1} =
      {ω | 1 ≤ ‖vecCubeRademacherSum v ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_nonneg]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (vecCubeRademacherSum v ω)],
      fun h ↦ by nlinarith⟩
  have hset₂ : {ω | ‖vecCubeRademacherSum v ω‖ ^ 2 - 1 ≤ 0} =
      {ω | ‖vecCubeRademacherSum v ω‖ ≤ 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_nonpos]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (vecCubeRademacherSum v ω)],
      fun h ↦ by nlinarith [norm_nonneg (vecCubeRademacherSum v ω)]⟩
  rw [hset₁] at hge
  rw [hset₂] at hle
  exact ⟨hge, highDimBound_gt, hle⟩

/-- High-dimensional two-sided Rademacher bound for any finite independent Rademacher family
with unit sum of squared vector norms. -/
theorem prop_0_035 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {d : ℕ}
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    highDimBound ≤ P.real {ω | 1 ≤ ‖∑ i, ε i ω • v i‖} ∧
      (35 / 1000 : ℝ) < highDimBound ∧
      highDimBound ≤ P.real {ω | ‖∑ i, ε i ω • v i‖ ≤ 1} := by
  have h1 := hε.measureReal_norm_vecSum_mem_eq_cubeProb v (S := Set.Ici 1) measurableSet_Ici
  have h2 := hε.measureReal_norm_vecSum_mem_eq_cubeProb v (S := Set.Iic 1) measurableSet_Iic
  simp only [Set.mem_Ici] at h1
  simp only [Set.mem_Iic] at h2
  rw [h1, h2]
  exact prop_0_035_cube v hv

/-- Unnormalized high-dimensional tail lower bound: for any finite independent Rademacher family
and any vectors `a : ι → EuclideanSpace ℝ (Fin d)`, the probability that `‖X‖² ≥ 𝔼[‖X‖²]` is at
least `highDimBound > 0.035`. -/
theorem thm_intro_dim {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {d : ℕ}
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (a : ι → EuclideanSpace ℝ (Fin d)) :
    highDimBound ≤ P.real {ω | ∫ ω', ‖∑ i, ε i ω' • a i‖ ^ 2 ∂P ≤ ‖∑ i, ε i ω • a i‖ ^ 2} ∧
      (35 / 1000 : ℝ) < highDimBound := by
  rw [hε.integral_norm_sq_vecSum_eq a]
  let S : ℝ := ∑ i, ‖a i‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have huniv : {ω | S ≤ ‖∑ i, ε i ω • a i‖ ^ 2} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ← hS0]
      exact sq_nonneg _
    have : IsProbabilityMeasure P := ((isRademacherFamily_iff P ε).mp hε).1
    refine ⟨?_, highDimBound_gt⟩
    change highDimBound ≤ P.real {ω | S ≤ ‖∑ i, ε i ω • a i‖ ^ 2}
    rw [huniv, probReal_univ]
    exact highDimBound_le_half.trans (by norm_num)
  · let r : ℝ := Real.sqrt S
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hS_pos
    have hr_sq : r ^ 2 = S := Real.sq_sqrt hS_pos.le
    let v : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ r⁻¹ • a i
    have hv : ∑ i, ‖v i‖ ^ 2 = 1 := by
      have hterm : ∀ i : ι, ‖v i‖ ^ 2 = S⁻¹ * ‖a i‖ ^ 2 := fun i ↦ by
        simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), mul_pow,
          inv_pow, hr_sq]
      simp_rw [hterm, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hS_pos.ne'
    have hset : {ω | S ≤ ‖∑ i, ε i ω • a i‖ ^ 2} = {ω | 1 ≤ ‖∑ i, ε i ω • v i‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      have hsmul : ∑ i, ε i ω • v i = r⁻¹ • ∑ i, ε i ω • a i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact smul_comm (ε i ω) r⁻¹ (a i)
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      have hnorm_nn : 0 ≤ ‖∑ i, ε i ω • a i‖ := norm_nonneg _
      constructor
      · intro h
        have hle : r ≤ ‖∑ i, ε i ω • a i‖ := by
          rw [← Real.sqrt_sq hnorm_nn]
          exact Real.sqrt_le_sqrt h
        exact (le_inv_mul_iff₀ hr_pos).mpr (by linarith)
      · intro h
        have hle : r ≤ ‖∑ i, ε i ω • a i‖ := by
          have := (le_inv_mul_iff₀ hr_pos).mp h
          linarith
        nlinarith [hr_sq]
    have hmain := (prop_0_035 hε v hv).1
    refine ⟨?_, highDimBound_gt⟩
    change highDimBound ≤ P.real {ω | S ≤ ‖∑ i, ε i ω • a i‖ ^ 2}
    rwa [hset]

/-- Finite-index `Fin n` specialization of `thm_intro_dim`. -/
theorem thm_intro_dim_fin {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {ε : Fin n → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    highDimBound ≤ P.real {ω | ∫ ω', ‖∑ i, ε i ω' • a i‖ ^ 2 ∂P ≤ ‖∑ i, ε i ω • a i‖ ^ 2} ∧
      (35 / 1000 : ℝ) < highDimBound :=
  thm_intro_dim hε a

/-! ### High-Dimensional Tomaszewski and Oleszkiewicz Constants -/

/-- The `d`-dimensional Tomaszewski constant `T_d`, defined as the infimum of
`Pr[‖∑ v_i ε_i‖ ≤ 1]` over all finite families of vectors in `ℝ^d` with `∑ ‖v_i‖² = 1`. -/
noncomputable def tomaszewskiConst (d : ℕ) : ℝ :=
  sInf {p : ℝ | ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
    (∑ i, ‖v i‖ ^ 2 = 1) ∧ p = cubeProb {ω | ‖vecCubeRademacherSum v ω‖ ≤ 1}}

/-- Definitional equality for `tomaszewskiConst`. -/
theorem tomaszewskiConst_def (d : ℕ) :
    tomaszewskiConst d =
      sInf {p : ℝ | ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
        (∑ i, ‖v i‖ ^ 2 = 1) ∧ p = cubeProb {ω | ‖vecCubeRademacherSum v ω‖ ≤ 1}} := by
  exact rfl

/-- The `d`-dimensional Oleszkiewicz constant `O_d`, defined as the infimum of
`Pr[‖∑ v_i ε_i‖ ≥ 1]` over all finite families of vectors in `ℝ^d` with `∑ ‖v_i‖² = 1`. -/
noncomputable def oleszkiewiczConst (d : ℕ) : ℝ :=
  sInf {p : ℝ | ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
    (∑ i, ‖v i‖ ^ 2 = 1) ∧ p = cubeProb {ω | 1 ≤ ‖vecCubeRademacherSum v ω‖}}

/-- Definitional equality for `oleszkiewiczConst`. -/
theorem oleszkiewiczConst_def (d : ℕ) :
    oleszkiewiczConst d =
      sInf {p : ℝ | ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
        (∑ i, ‖v i‖ ^ 2 = 1) ∧ p = cubeProb {ω | 1 ≤ ‖vecCubeRademacherSum v ω‖}} := by
  exact rfl

private noncomputable def zeroPadEuclidean {d₁ d₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin d₁)) : EuclideanSpace ℝ (Fin d₂) :=
  WithLp.toLp 2 fun k : Fin d₂ ↦ if hk : k.1 < d₁ then x ⟨k.1, hk⟩ else 0

private theorem zeroPadEuclidean_norm_sq {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    ‖zeroPadEuclidean (d₂ := d₂) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [zeroPadEuclidean, WithLp.ofLp_toLp]
  have hsplit : ∑ k : Fin d₂, ‖if hk : k.1 < d₁ then x ⟨k.1, hk⟩ else 0‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin d₂ ↦ k.1 < d₁),
        ‖if hk : k.1 < d₁ then x ⟨k.1, hk⟩ else 0‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    have hnot : ¬ k.1 < d₁ := by simpa using hk
    simp [hnot]
  rw [hsplit]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab
    exact Fin.ext (congrArg (fun j : Fin d₁ ↦ j.1) hab)
  · intro j _
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  · intro k hk
    have hk' : k.1 < d₁ := (Finset.mem_filter.mp hk).2
    simp [hk']

private theorem zeroPadEuclidean_norm {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    ‖zeroPadEuclidean (d₂ := d₂) x‖ = ‖x‖ := by
  have hsq := zeroPadEuclidean_norm_sq h x
  nlinarith [norm_nonneg (zeroPadEuclidean (d₂ := d₂) x), norm_nonneg x]

private theorem zeroPadEuclidean_vecCubeRademacherSum {ι : Type*} [Fintype ι] {d₁ d₂ : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d₁)) (ω : ι → Bool) :
    vecCubeRademacherSum (fun i ↦ zeroPadEuclidean (d₂ := d₂) (v i)) ω =
      zeroPadEuclidean (d₂ := d₂) (vecCubeRademacherSum v ω) := by
  ext k
  simp only [vecCubeRademacherSum_apply, zeroPadEuclidean]
  change (∑ i, boolSign (ω i) • WithLp.toLp 2 (fun k : Fin d₂ ↦
    if hk : k.1 < d₁ then v i ⟨k.1, hk⟩ else 0)) k =
    if hk : k.1 < d₁ then (∑ i, boolSign (ω i) • v i) ⟨k.1, hk⟩ else 0
  have heval : ∀ (f : ι → EuclideanSpace ℝ (Fin d₂)), (∑ i, f i) k = ∑ i, f i k := by
    intro f
    simp
  have heval₁ : ∀ (f : ι → EuclideanSpace ℝ (Fin d₁)) (j : Fin d₁),
      (∑ i, f i) j = ∑ i, f i j := by
    intro f j
    simp
  rw [heval]
  split_ifs with hk
  · rw [heval₁]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hk]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [hk]

private theorem exists_unit_vec_family {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : Fin 1 → EuclideanSpace ℝ (Fin d), ∑ i, ‖v i‖ ^ 2 = 1 := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  refine ⟨fun _ ↦ e0, ?_⟩
  simp [e0]

private theorem tomaszewskiSet_nonempty {d : ℕ} (hd : 1 ≤ d) :
    {p : ℝ | ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
      (∑ i, ‖v i‖ ^ 2 = 1) ∧ p = cubeProb {ω | ‖vecCubeRademacherSum v ω‖ ≤ 1}}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_unit_vec_family hd
  exact ⟨_, 1, v, hv, rfl⟩

private theorem oleszkiewiczSet_nonempty {d : ℕ} (hd : 1 ≤ d) :
    {p : ℝ | ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
      (∑ i, ‖v i‖ ^ 2 = 1) ∧ p = cubeProb {ω | 1 ≤ ‖vecCubeRademacherSum v ω‖}}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_unit_vec_family hd
  exact ⟨_, 1, v, hv, rfl⟩

private theorem tomaszewskiSet_bddBelow (d : ℕ) :
    BddBelow {p : ℝ | ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
      (∑ i, ‖v i‖ ^ 2 = 1) ∧ p = cubeProb {ω | ‖vecCubeRademacherSum v ω‖ ≤ 1}} :=
  ⟨highDimBound, fun _ ⟨_, v, hv, hp⟩ ↦ hp ▸ (prop_0_035_cube v hv).2.2⟩

private theorem oleszkiewiczSet_bddBelow (d : ℕ) :
    BddBelow {p : ℝ | ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
      (∑ i, ‖v i‖ ^ 2 = 1) ∧ p = cubeProb {ω | 1 ≤ ‖vecCubeRademacherSum v ω‖}} :=
  ⟨highDimBound, fun _ ⟨_, v, hv, hp⟩ ↦ hp ▸ (prop_0_035_cube v hv).1⟩

/-- The high-dimensional Tomaszewski constant `tomaszewskiConst d` is non-increasing in `d ≥ 1`. -/
theorem tomaszewskiConst_antitone {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (h : d₁ ≤ d₂) :
    tomaszewskiConst d₂ ≤ tomaszewskiConst d₁ := by
  rw [tomaszewskiConst_def, tomaszewskiConst_def]
  refine csInf_le_csInf (tomaszewskiSet_bddBelow d₂) (tomaszewskiSet_nonempty hd₁) ?_
  rintro p ⟨n, v, hv, rfl⟩
  refine ⟨n, fun i ↦ zeroPadEuclidean (d₂ := d₂) (v i), ?_, ?_⟩
  · simpa only [zeroPadEuclidean_norm_sq h] using hv
  · congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, zeroPadEuclidean_vecCubeRademacherSum, zeroPadEuclidean_norm h]

/-- The high-dimensional Oleszkiewicz constant `oleszkiewiczConst d` is non-increasing in
`d ≥ 1`. -/
theorem oleszkiewiczConst_antitone {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (h : d₁ ≤ d₂) :
    oleszkiewiczConst d₂ ≤ oleszkiewiczConst d₁ := by
  rw [oleszkiewiczConst_def, oleszkiewiczConst_def]
  refine csInf_le_csInf (oleszkiewiczSet_bddBelow d₂) (oleszkiewiczSet_nonempty hd₁) ?_
  rintro p ⟨n, v, hv, rfl⟩
  refine ⟨n, fun i ↦ zeroPadEuclidean (d₂ := d₂) (v i), ?_, ?_⟩
  · simpa only [zeroPadEuclidean_norm_sq h] using hv
  · congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, zeroPadEuclidean_vecCubeRademacherSum, zeroPadEuclidean_norm h]

/-- Universal lower bound `highDimBound ≤ tomaszewskiConst d` for every `d ≥ 1`. -/
theorem highDimBound_le_tomaszewskiConst {d : ℕ} (hd : 1 ≤ d) :
    highDimBound ≤ tomaszewskiConst d := by
  rw [tomaszewskiConst_def]
  exact le_csInf (tomaszewskiSet_nonempty hd) fun _ ⟨_, v, hv, hp⟩ ↦
    hp ▸ (prop_0_035_cube v hv).2.2

/-- Universal lower bound `highDimBound ≤ oleszkiewiczConst d` for every `d ≥ 1`. -/
theorem highDimBound_le_oleszkiewiczConst {d : ℕ} (hd : 1 ≤ d) :
    highDimBound ≤ oleszkiewiczConst d := by
  rw [oleszkiewiczConst_def]
  exact le_csInf (oleszkiewiczSet_nonempty hd) fun _ ⟨_, v, hv, hp⟩ ↦
    hp ▸ (prop_0_035_cube v hv).1

/-- Upper bound criterion for `tomaszewskiConst d` via a finite normalized vector family. -/
theorem tomaszewskiConst_le {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    tomaszewskiConst d ≤ cubeProb {ω | ‖vecCubeRademacherSum v ω‖ ≤ 1} := by
  rw [tomaszewskiConst_def]
  exact csInf_le (tomaszewskiSet_bddBelow d) ⟨n, v, hv, rfl⟩

/-- Upper bound criterion for `oleszkiewiczConst d` via a finite normalized vector family. -/
theorem oleszkiewiczConst_le {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    oleszkiewiczConst d ≤ cubeProb {ω | 1 ≤ ‖vecCubeRademacherSum v ω‖} := by
  rw [oleszkiewiczConst_def]
  exact csInf_le (oleszkiewiczSet_bddBelow d) ⟨n, v, hv, rfl⟩

/-! ### Explicit Dimension Upper-Bound Witnesses -/

private def boolSignInt (b : Bool) : ℤ := if b then -1 else 1

private theorem boolSign_eq_intCast (b : Bool) : boolSign b = (boolSignInt b : ℝ) := by
  cases b <;> simp [boolSign_def, boolSignInt]

private theorem cubeProb_eq_filter_card_div {n : ℕ} (P : (Fin n → Bool) → Bool) :
    cubeProb {ω : Fin n → Bool | P ω = true} =
      ((Finset.univ.filter fun ω : Fin n → Bool ↦ P ω = true).card : ℝ) / 2 ^ n := by
  rw [cubeProb_eq_ncard_div, Fintype.card_fin]
  congr 1
  have hset : {ω : Fin n → Bool | P ω = true} =
      ((Finset.univ.filter fun ω : Fin n → Bool ↦ P ω = true) : Set (Fin n → Bool)) := by
    ext ω
    simp
  rw [hset, Set.ncard_coe_finset]

private noncomputable def mkVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ match j with | 0 => x | 1 => y

private theorem mkVec2_norm_sq (x y : ℝ) : ‖mkVec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [mkVec2]

private noncomputable def mkVec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ match j with | 0 => x | 1 => y | 2 => z

private theorem mkVec3_norm_sq (x y z : ℝ) : ‖mkVec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [mkVec3]

/-- One-dimensional Tomaszewski upper bound `tomaszewskiConst 1 ≤ 1 / 2`, witnessed by two
equal vectors `1 / √2` in `ℝ¹`. -/
theorem tomaszewskiConst_one_le : tomaszewskiConst 1 ≤ 1 / 2 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 1 / Real.sqrt 2
  have hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by
    simp only [v, EuclideanSpace.norm_sq_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.norm_eq_abs, sq_abs, one_div,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine (tomaszewskiConst_le v hv).trans_eq ?_
  let P : (Fin 2 → Bool) → Bool := fun ω ↦
    decide ((boolSignInt (ω 0) + boolSignInt (ω 1)) ^ 2 ≤ 2)
  have hset : {ω : Fin 2 → Bool | ‖vecCubeRademacherSum v ω‖ ≤ 1} =
      {ω : Fin 2 → Bool | P ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, P, decide_eq_true_eq]
    have hnorm : ‖vecCubeRademacherSum v ω‖ ^ 2 =
        (((boolSignInt (ω 0) + boolSignInt (ω 1)) ^ 2 : ℤ) : ℝ) / 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [vecCubeRademacherSum_apply, Fin.sum_univ_one, Fin.sum_univ_two, v]
      change ‖boolSign (ω 0) * (1 / Real.sqrt 2) + boolSign (ω 1) * (1 / Real.sqrt 2)‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, ← add_mul, mul_pow, one_div, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), boolSign_eq_intCast, boolSign_eq_intCast]
      push_cast
      ring
    have hnn : 0 ≤ ‖vecCubeRademacherSum v ω‖ := norm_nonneg _
    have hiff : ‖vecCubeRademacherSum v ω‖ ≤ 1 ↔ ‖vecCubeRademacherSum v ω‖ ^ 2 ≤ 1 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [hiff, hnorm, div_le_one (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Iff.rfl
  rw [hset, cubeProb_eq_filter_card_div]
  have hcard : (Finset.univ.filter fun ω : Fin 2 → Bool ↦ P ω = true).card = 2 := by decide
  rw [hcard]
  norm_num

/-- One-dimensional Oleszkiewicz upper bound `oleszkiewiczConst 1 ≤ 7 / 32`, witnessed by six
equal vectors `1 / √6` in `ℝ¹`. -/
theorem oleszkiewiczConst_one_le : oleszkiewiczConst 1 ≤ 7 / 32 := by
  let v : Fin 6 → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 1 / Real.sqrt 6
  have hv : ∑ i : Fin 6, ‖v i‖ ^ 2 = 1 := by
    simp only [v, EuclideanSpace.norm_sq_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.norm_eq_abs, sq_abs, one_div,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  refine (oleszkiewiczConst_le v hv).trans_eq ?_
  let P : (Fin 6 → Bool) → Bool := fun ω ↦
    decide (6 ≤ (∑ i : Fin 6, boolSignInt (ω i)) ^ 2)
  have hset : {ω : Fin 6 → Bool | 1 ≤ ‖vecCubeRademacherSum v ω‖} =
      {ω : Fin 6 → Bool | P ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, P, decide_eq_true_eq]
    have hnorm : ‖vecCubeRademacherSum v ω‖ ^ 2 =
        (((∑ i : Fin 6, boolSignInt (ω i)) ^ 2 : ℤ) : ℝ) / 6 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [vecCubeRademacherSum_apply, Fin.sum_univ_one]
      have hcoord : (∑ i : Fin 6, boolSign (ω i) • v i) 0 =
          (∑ i : Fin 6, boolSign (ω i)) * (1 / Real.sqrt 6) := by
        have hsum : (∑ i : Fin 6, boolSign (ω i) • v i) 0 =
            ∑ i : Fin 6, (boolSign (ω i) • v i) 0 := by
          simp
        rw [hsum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [v]
      rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, one_div, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      simp_rw [boolSign_eq_intCast]
      push_cast
      ring
    have hnn : 0 ≤ ‖vecCubeRademacherSum v ω‖ := norm_nonneg _
    have hiff : 1 ≤ ‖vecCubeRademacherSum v ω‖ ↔ 1 ≤ ‖vecCubeRademacherSum v ω‖ ^ 2 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [hiff, hnorm, one_le_div (by norm_num : (0 : ℝ) < 6)]
    exact_mod_cast Iff.rfl
  rw [hset, cubeProb_eq_filter_card_div]
  have hcard : (Finset.univ.filter fun ω : Fin 6 → Bool ↦ P ω = true).card = 14 := by decide
  rw [hcard]
  norm_num

/-- Two-dimensional Tomaszewski upper bound `tomaszewskiConst 2 ≤ 1 / 4`, witnessed by the three
symmetric vectors `(1 / √3, 0)`, `(-1 / (2√3), 1 / 2)`, `(-1 / (2√3), -1 / 2)` in `ℝ²`. -/
theorem tomaszewskiConst_two_le : tomaszewskiConst 2 ≤ 1 / 4 := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ match i with
    | 0 => mkVec2 (1 / Real.sqrt 3) 0
    | 1 => mkVec2 (-1 / (2 * Real.sqrt 3)) (1 / 2)
    | 2 => mkVec2 (-1 / (2 * Real.sqrt 3)) (-1 / 2)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)
  have hv : ∑ i : Fin 3, ‖v i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    dsimp only [v]
    rw [mkVec2_norm_sq, mkVec2_norm_sq, mkVec2_norm_sq]
    field_simp [h3_ne]
    nlinarith [h3]
  refine (tomaszewskiConst_le v hv).trans_eq ?_
  let P : (Fin 3 → Bool) → Bool := fun ω ↦
    let s0 := boolSignInt (ω 0)
    let s1 := boolSignInt (ω 1)
    let s2 := boolSignInt (ω 2)
    decide ((2 * s0 - s1 - s2) ^ 2 + 3 * (s1 - s2) ^ 2 ≤ 12)
  have hset : {ω : Fin 3 → Bool | ‖vecCubeRademacherSum v ω‖ ≤ 1} =
      {ω : Fin 3 → Bool | P ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, P, decide_eq_true_eq]
    have hnorm : ‖vecCubeRademacherSum v ω‖ ^ 2 =
        ((((2 * boolSignInt (ω 0) - boolSignInt (ω 1) - boolSignInt (ω 2)) ^ 2 +
          3 * (boolSignInt (ω 1) - boolSignInt (ω 2)) ^ 2 : ℤ) : ℝ)) / 12 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [vecCubeRademacherSum_apply, Fin.sum_univ_three]
      change ‖boolSign (ω 0) * (1 / Real.sqrt 3) +
          boolSign (ω 1) * (-1 / (2 * Real.sqrt 3)) +
          boolSign (ω 2) * (-1 / (2 * Real.sqrt 3))‖ ^ 2 +
        ‖boolSign (ω 0) * 0 + boolSign (ω 1) * (1 / 2) +
          boolSign (ω 2) * (-1 / 2)‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
      simp_rw [boolSign_eq_intCast]
      push_cast
      have hLHS :
          ((boolSignInt (ω 0) : ℝ) * (1 / Real.sqrt 3) +
            (boolSignInt (ω 1) : ℝ) * (-1 / (2 * Real.sqrt 3)) +
            (boolSignInt (ω 2) : ℝ) * (-1 / (2 * Real.sqrt 3))) ^ 2 +
          ((boolSignInt (ω 0) : ℝ) * 0 + (boolSignInt (ω 1) : ℝ) * (1 / 2) +
            (boolSignInt (ω 2) : ℝ) * (-1 / 2)) ^ 2 =
          ((2 * (boolSignInt (ω 0) : ℝ) - (boolSignInt (ω 1) : ℝ) -
              (boolSignInt (ω 2) : ℝ)) ^ 2 / (4 * Real.sqrt 3 ^ 2)) +
          ((boolSignInt (ω 1) : ℝ) - (boolSignInt (ω 2) : ℝ)) ^ 2 / 4 := by
        field_simp [h3_ne]
        ring
      rw [hLHS, h3]
      ring
    have hnn : 0 ≤ ‖vecCubeRademacherSum v ω‖ := norm_nonneg _
    have hiff : ‖vecCubeRademacherSum v ω‖ ≤ 1 ↔ ‖vecCubeRademacherSum v ω‖ ^ 2 ≤ 1 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [hiff, hnorm, div_le_one (by norm_num : (0 : ℝ) < 12)]
    exact_mod_cast Iff.rfl
  rw [hset, cubeProb_eq_filter_card_div]
  have hcard : (Finset.univ.filter fun ω : Fin 3 → Bool ↦ P ω = true).card = 2 := by decide
  rw [hcard]
  norm_num

/-- Three-dimensional Tomaszewski upper bound `tomaszewskiConst 3 ≤ 3 / 16`, witnessed by the
five vectors `(√(7/30), 1/3, 1/5)`, `(√(7/30), -1/3, -1/5)`, `(0, 1/3, -1/5)`, `(0, 0, 1/5)`,
`(0, 0, 1/5)` in `ℝ³`. -/
theorem tomaszewskiConst_three_le : tomaszewskiConst 3 ≤ 3 / 16 := by
  let a : ℝ := Real.sqrt (7 / 30)
  let v : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun i ↦ match i with
    | 0 => mkVec3 a (1 / 3) (1 / 5)
    | 1 => mkVec3 a (-1 / 3) (-1 / 5)
    | 2 => mkVec3 0 (1 / 3) (-1 / 5)
    | 3 => mkVec3 0 0 (1 / 5)
    | 4 => mkVec3 0 0 (1 / 5)
  have ha_sq : a ^ 2 = 7 / 30 := Real.sq_sqrt (by norm_num)
  have hv : ∑ i : Fin 5, ‖v i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_five]
    dsimp only [v]
    simp_rw [mkVec3_norm_sq]
    nlinarith [ha_sq]
  refine (tomaszewskiConst_le v hv).trans_eq ?_
  let P : (Fin 5 → Bool) → Bool := fun ω ↦
    let s0 := boolSignInt (ω 0)
    let s1 := boolSignInt (ω 1)
    let s2 := boolSignInt (ω 2)
    let s3 := boolSignInt (ω 3)
    let s4 := boolSignInt (ω 4)
    decide (105 * (s0 + s1) ^ 2 + 50 * (s0 - s1 + s2) ^ 2 +
      18 * (s0 - s1 - s2 + s3 + s4) ^ 2 ≤ 450)
  have hset : {ω : Fin 5 → Bool | ‖vecCubeRademacherSum v ω‖ ≤ 1} =
      {ω : Fin 5 → Bool | P ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, P, decide_eq_true_eq]
    have hnorm : ‖vecCubeRademacherSum v ω‖ ^ 2 =
        (((105 * (boolSignInt (ω 0) + boolSignInt (ω 1)) ^ 2 +
          50 * (boolSignInt (ω 0) - boolSignInt (ω 1) + boolSignInt (ω 2)) ^ 2 +
          18 * (boolSignInt (ω 0) - boolSignInt (ω 1) - boolSignInt (ω 2) +
            boolSignInt (ω 3) + boolSignInt (ω 4)) ^ 2 : ℤ) : ℝ)) / 450 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [vecCubeRademacherSum_apply, Fin.sum_univ_five]
      change ‖boolSign (ω 0) * a + boolSign (ω 1) * a + boolSign (ω 2) * 0 +
          boolSign (ω 3) * 0 + boolSign (ω 4) * 0‖ ^ 2 +
        ‖boolSign (ω 0) * (1 / 3) + boolSign (ω 1) * (-1 / 3) + boolSign (ω 2) * (1 / 3) +
          boolSign (ω 3) * 0 + boolSign (ω 4) * 0‖ ^ 2 +
        ‖boolSign (ω 0) * (1 / 5) + boolSign (ω 1) * (-1 / 5) + boolSign (ω 2) * (-1 / 5) +
          boolSign (ω 3) * (1 / 5) + boolSign (ω 4) * (1 / 5)‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
      simp_rw [boolSign_eq_intCast]
      push_cast
      linear_combination
        ((boolSignInt (ω 0) : ℝ) + (boolSignInt (ω 1) : ℝ)) ^ 2 * ha_sq
    have hnn : 0 ≤ ‖vecCubeRademacherSum v ω‖ := norm_nonneg _
    have hiff : ‖vecCubeRademacherSum v ω‖ ≤ 1 ↔ ‖vecCubeRademacherSum v ω‖ ^ 2 ≤ 1 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [hiff, hnorm, div_le_one (by norm_num : (0 : ℝ) < 450)]
    exact_mod_cast Iff.rfl
  rw [hset, cubeProb_eq_filter_card_div]
  have hcard : (Finset.univ.filter fun ω : Fin 5 → Bool ↦ P ω = true).card = 6 := by decide
  rw [hcard]
  norm_num

end Papers.arxiv_2104_10005
