module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Distributions.CauchyTangent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Definitions, Correlation Models, and Cauchy Tail Asymptotics for the Cauchy Combination Test

Core definitions and elementary Cauchy tail asymptotics for `arXiv:2107.06040v4`
(*The Cauchy Combination Test under Arbitrary Dependence Structures* by Mingya Long,
Zhengbang Li, Wei Zhang, and Qizhai Li):

1. Individual Cauchy score transformation `cauchyTransform p = tan ((1 / 2 - p) * π)`,
   weight simplex predicates `IsCctWeights` and `IsPosCctWeights`, and the Cauchy Combination Test
   statistic `cctStatistic ω p = ∑ i, ω i * tan ((1 / 2 - p i) * π)`.
2. Two-sided Gaussian $p$-value `twoSidedNormalPValue`, Tippett's minimum $p$-value statistic
   `minpStatistic`, maximum squared test statistic `maxStatistic`, and maximum absolute test
   statistic `maxAbsStatistic`.
3. Standard Cauchy upper-tail probability `stdCauchyTail t = 1 / 2 - arctan t / π` and the
   asymptotic Cauchy tail equivalence relation `HasStdCauchyTailApprox`.
4. Parametric correlation structures from Sections 1 and 3: compound symmetry (`Sgn(|i - j|)`),
   spiked eigenvalue profile, AR(1) correlation, and polynomial-decay correlation.
5. Technical tail bounds and asymptotic expansion for the standard Cauchy distribution and the
   tangent of a uniform random variable.

## Main declarations

- `Papers.«arxiv-2107.06040».cauchyTransform`,
  `Papers.«arxiv-2107.06040».IsCctWeights`,
  `Papers.«arxiv-2107.06040».IsPosCctWeights`,
  `Papers.«arxiv-2107.06040».cctStatistic`,
  `Papers.«arxiv-2107.06040».cctRandomVar`
- `Papers.«arxiv-2107.06040».twoSidedNormalPValue`,
  `Papers.«arxiv-2107.06040».minpStatistic`,
  `Papers.«arxiv-2107.06040».maxStatistic`,
  `Papers.«arxiv-2107.06040».maxAbsStatistic`,
  `Papers.«arxiv-2107.06040».sqrt_maxStatistic_eq_maxAbsStatistic`
- `Papers.«arxiv-2107.06040».stdCauchyTail`,
  `Papers.«arxiv-2107.06040».HasStdCauchyTailApprox`,
  `Papers.«arxiv-2107.06040».hasStdCauchyTailApprox_iff_sub_inv_pi_mul_isLittleO`
- `Papers.«arxiv-2107.06040».compoundSymmetryMatrix`,
  `Papers.«arxiv-2107.06040».mulVec_compoundSymmetryMatrix_ones`,
  `Papers.«arxiv-2107.06040».mulVec_compoundSymmetryMatrix_of_sum_eq_zero`,
  `Papers.«arxiv-2107.06040».spikedEigenvalue`,
  `Papers.«arxiv-2107.06040».ar1CorrelationMatrix`,
  `Papers.«arxiv-2107.06040».polyDecayCorrelationMatrix`
- `Papers.«arxiv-2107.06040».stdCauchyTail_eq_arctan_inv_div_pi`,
  `Papers.«arxiv-2107.06040».stdCauchyTail_pos_and_lt_inv_pi_mul`,
  `Papers.«arxiv-2107.06040».measureReal_Ioi_cauchyMeasure_eq_stdCauchyTail`,
  `Papers.«arxiv-2107.06040».measureReal_tan_Ioi_uniformMeasure_eq_stdCauchyTail`,
  `Papers.«arxiv-2107.06040».hasLaw_cauchyTransform_of_unitUniformMeasure`,
  `Papers.«arxiv-2107.06040».stdCauchyTail_sub_inv_pi_mul_isLittleO`

## Source correspondence

- `ArkivCCT.tex` (`arXiv:2107.06040v4`):
  - Section 1 (`ArkivCCT.tex:77–83`): `cauchyTransform`, `IsCctWeights`, `cctStatistic`,
    `compoundSymmetryMatrix`, `mulVec_compoundSymmetryMatrix_ones`,
    `mulVec_compoundSymmetryMatrix_of_sum_eq_zero`, `spikedEigenvalue`.
  - Section 2, Equation (1) (`\label{CCT1}`, `ArkivCCT.tex:104–107`): `stdCauchyTail`,
    `HasStdCauchyTailApprox`.
  - Section 2.3 & Section 3 (`ArkivCCT.tex:194, 236–260`): `twoSidedNormalPValue`,
    `minpStatistic`, `maxStatistic`, `maxAbsStatistic`, `ar1CorrelationMatrix`,
    `polyDecayCorrelationMatrix`.
  - Section 5, Lemma 1 (`\label{le1}`, `ArkivCCT.tex:280–298`):
    - Part (i) (`ArkivCCT.tex:281–282`): `stdCauchyTail_eq_arctan_inv_div_pi`,
      `stdCauchyTail_pos`, `stdCauchyTail_lt_inv_pi_mul`,
      `stdCauchyTail_pos_and_lt_inv_pi_mul`.
    - Part (ii) (`ArkivCCT.tex:284–286`): `measureReal_Ioi_cauchyMeasure_eq_stdCauchyTail`,
      `measureReal_tan_Ioi_uniformMeasure_eq_stdCauchyTail`,
      `hasLaw_cauchyTransform_of_unitUniformMeasure`,
      `stdCauchyTail_sub_inv_pi_mul_isLittleO`,
      `lemma1_cauchy_and_uniform_tan_tail`.

## Formalization notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Cauchy Combination Test Statistic and Weight Simplex -/

/-- The individual Cauchy score transform `p ↦ tan ((1 / 2 - p) * π)` mapping a $p$-value
`p ∈ (0, 1)` to a standard Cauchy variate under the uniform null distribution. -/
def cauchyTransform (p : ℝ) : ℝ :=
  Real.tan ((1 / 2 - p) * π)

/-- Definitional unfolding of `cauchyTransform`. -/
theorem cauchyTransform_def (p : ℝ) :
    cauchyTransform p = Real.tan ((1 / 2 - p) * π) := rfl

/-- Pointwise evaluation of `cauchyTransform`. -/
@[simp, grind =]
theorem cauchyTransform_apply (p : ℝ) :
    cauchyTransform p = Real.tan ((1 / 2 - p) * π) := rfl

/-- At `p = 1 / 2`, the Cauchy transform vanishes. -/
theorem cauchyTransform_half : cauchyTransform (1 / 2) = 0 := by
  simp [cauchyTransform]

/-- Measurability of `cauchyTransform`. -/
@[fun_prop]
theorem measurable_cauchyTransform : Measurable cauchyTransform := by
  unfold cauchyTransform
  have htan : Measurable Real.tan := by
    rw [show Real.tan = fun x : ℝ ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  exact htan.comp ((measurable_const.sub measurable_id).mul measurable_const)

/-- For `p ∈ (0, 1)`, the transformed angle `(1 / 2 - p) * π` lies in `(-π / 2, π / 2)`. -/
theorem sub_half_mul_pi_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (1 / 2 - p) * π ∈ Ioo (-(π / 2)) (π / 2) := by
  obtain ⟨hp0, hp1⟩ := hp
  constructor
  · have h1 : -(1 / 2 : ℝ) < 1 / 2 - p := by linarith
    calc -(π / 2) = -(1 / 2 : ℝ) * π := by ring
      _ < (1 / 2 - p) * π := mul_lt_mul_of_pos_right h1 pi_pos
  · have h2 : 1 / 2 - p < (1 / 2 : ℝ) := by linarith
    calc (1 / 2 - p) * π < (1 / 2 : ℝ) * π := mul_lt_mul_of_pos_right h2 pi_pos
      _ = π / 2 := by ring

/-- Inverse relation `arctan (cauchyTransform p) = (1 / 2 - p) * π` for `p ∈ (0, 1)`. -/
theorem arctan_cauchyTransform {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Real.arctan (cauchyTransform p) = (1 / 2 - p) * π := by
  have hθ := sub_half_mul_pi_mem_Ioo hp
  exact Real.arctan_tan hθ.1 hθ.2

/-- For `p ∈ (0, 1)` and any threshold `y : ℝ`, `cauchyTransform p > y` if and only if
`p < 1 / 2 - arctan y / π`. -/
theorem cauchyTransform_gt_iff_of_mem_Ioo {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    y < cauchyTransform p ↔ p < 1 / 2 - Real.arctan y / π := by
  have hθ := sub_half_mul_pi_mem_Ioo hp
  rw [← Real.arctan_lt_arctan_iff, arctan_cauchyTransform hp]
  rw [show 1 / 2 - Real.arctan y / π = ((1 / 2 : ℝ) * π - Real.arctan y) / π by
    field_simp [pi_ne_zero], lt_div_iff₀ pi_pos]
  constructor <;> intro h <;> linarith

/-- For `p ∈ (0, 1)` and any threshold `y : ℝ`, `cauchyTransform p ≤ y` if and only if
`1 / 2 - arctan y / π ≤ p`. -/
theorem cauchyTransform_le_iff_of_mem_Ioo {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    cauchyTransform p ≤ y ↔ 1 / 2 - Real.arctan y / π ≤ p := by
  rw [← not_lt, cauchyTransform_gt_iff_of_mem_Ioo hp, not_lt]

/-- Nonnegative combination weights summing to `1`: `ω_i ≥ 0` and `∑_{i=1}^m ω_i = 1`. -/
def IsCctWeights {m : ℕ} (ω : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ ω i) ∧ ∑ i : Fin m, ω i = 1

/-- Equivalence characterization of `IsCctWeights`. -/
@[simp, grind =]
theorem isCctWeights_iff {m : ℕ} {ω : Fin m → ℝ} :
    IsCctWeights ω ↔ (∀ i : Fin m, 0 ≤ ω i) ∧ ∑ i : Fin m, ω i = 1 := Iff.rfl

/-- Strictly positive combination weights summing to `1`: `ω_i > 0` and `∑_{i=1}^m ω_i = 1`. -/
def IsPosCctWeights {m : ℕ} (ω : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 < ω i) ∧ ∑ i : Fin m, ω i = 1

/-- Equivalence characterization of `IsPosCctWeights`. -/
@[simp, grind =]
theorem isPosCctWeights_iff {m : ℕ} {ω : Fin m → ℝ} :
    IsPosCctWeights ω ↔ (∀ i : Fin m, 0 < ω i) ∧ ∑ i : Fin m, ω i = 1 := Iff.rfl

/-- Strictly positive CCT weights are valid nonnegative CCT weights. -/
theorem IsPosCctWeights.isCctWeights {m : ℕ} {ω : Fin m → ℝ} (hω : IsPosCctWeights ω) :
    IsCctWeights ω :=
  ⟨fun i ↦ (hω.1 i).le, hω.2⟩

/-- Every weight in `IsCctWeights` is at most `1`. -/
theorem IsCctWeights.le_one {m : ℕ} {ω : Fin m → ℝ} (hω : IsCctWeights ω) (i : Fin m) :
    ω i ≤ 1 := by
  rw [← hω.2]
  exact Finset.single_le_sum (fun j _ ↦ hω.1 j) (Finset.mem_univ i)

/-- Equal combination weights `ω_i = 1 / m` on `Fin m`. -/
def uniformCctWeights (m : ℕ) : Fin m → ℝ :=
  fun _ ↦ (m : ℝ)⁻¹

/-- Pointwise evaluation of `uniformCctWeights`. -/
@[simp, grind =]
theorem uniformCctWeights_apply (m : ℕ) (i : Fin m) :
    uniformCctWeights m i = (m : ℝ)⁻¹ := rfl

/-- For `m > 0`, the uniform weights `ω_i = 1 / m` satisfy `IsPosCctWeights`. -/
theorem isPosCctWeights_uniformCctWeights (m : ℕ) [NeZero m] :
    IsPosCctWeights (uniformCctWeights m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  refine ⟨fun _ ↦ inv_pos.mpr hm, ?_⟩
  simp [uniformCctWeights, hm.ne']

/-- The Cauchy Combination Test (CCT) statistic
`CCT(ω, p) = ∑_{i=1}^m ω_i tan ((0.5 - p_i) π)`. -/
def cctStatistic {m : ℕ} (ω p : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ω i * cauchyTransform (p i)

/-- Definitional unfolding of `cctStatistic`. -/
theorem cctStatistic_def {m : ℕ} (ω p : Fin m → ℝ) :
    cctStatistic ω p = ∑ i : Fin m, ω i * cauchyTransform (p i) := rfl

/-- Random-variable form of the Cauchy Combination Test statistic on a sample space `Ω`. -/
def cctRandomVar {m : ℕ} {Ω : Type*} (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (x : Ω) : ℝ :=
  cctStatistic ω (fun i ↦ p i x)

/-- Pointwise evaluation of `cctRandomVar`. -/
@[simp, grind =]
theorem cctRandomVar_apply {m : ℕ} {Ω : Type*} (ω : Fin m → ℝ) (p : Fin m → Ω → ℝ) (x : Ω) :
    cctRandomVar ω p x = ∑ i : Fin m, ω i * cauchyTransform (p i x) := rfl

/-! ### 2. Individual Gaussian $p$-Values, MINP, and MAX Statistics -/

/-- Two-sided standard normal $p$-value `p_i = 2 (1 - Φ(|z|))` associated with a test statistic
`z : ℝ`, where `Φ = cdf (gaussianReal 0 1)`. -/
def twoSidedNormalPValue (z : ℝ) : ℝ :=
  2 * (1 - cdf (gaussianReal 0 1) |z|)

/-- Definitional unfolding of `twoSidedNormalPValue`. -/
theorem twoSidedNormalPValue_def (z : ℝ) :
    twoSidedNormalPValue z = 2 * (1 - cdf (gaussianReal 0 1) |z|) := rfl

/-- Pointwise evaluation of `twoSidedNormalPValue`. -/
@[simp, grind =]
theorem twoSidedNormalPValue_apply (z : ℝ) :
    twoSidedNormalPValue z = 2 * (1 - cdf (gaussianReal 0 1) |z|) := rfl

/-- Tippett's minimum $p$-value test statistic `MINP = min_{1 ≤ i ≤ m} p_i`. -/
def minpStatistic {m : ℕ} [NeZero m] (p : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty p

/-- Definitional unfolding of `minpStatistic`. -/
theorem minpStatistic_def {m : ℕ} [NeZero m] (p : Fin m → ℝ) :
    minpStatistic p = Finset.univ.inf' Finset.univ_nonempty p := rfl

/-- Maximum squared test statistic `MAX = max_{1 ≤ i ≤ m} Z_i^2`. -/
def maxStatistic {m : ℕ} [NeZero m] (Z : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Z i) ^ 2)

/-- Definitional unfolding of `maxStatistic`. -/
theorem maxStatistic_def {m : ℕ} [NeZero m] (Z : Fin m → ℝ) :
    maxStatistic Z = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Z i) ^ 2) := rfl

/-- Maximum absolute test statistic `max_{1 ≤ i ≤ m} |Z_i|`. -/
def maxAbsStatistic {m : ℕ} [NeZero m] (Z : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Z i|)

/-- Definitional unfolding of `maxAbsStatistic`. -/
theorem maxAbsStatistic_def {m : ℕ} [NeZero m] (Z : Fin m → ℝ) :
    maxAbsStatistic Z = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Z i|) := rfl

/-- Nonnegativity of `maxAbsStatistic`. -/
theorem maxAbsStatistic_nonneg {m : ℕ} [NeZero m] (Z : Fin m → ℝ) :
    0 ≤ maxAbsStatistic Z := by
  have i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  exact (abs_nonneg (Z i₀)).trans (Finset.le_sup' (fun i ↦ |Z i|) (Finset.mem_univ i₀))

/-- Nonnegativity of `maxStatistic`. -/
theorem maxStatistic_nonneg {m : ℕ} [NeZero m] (Z : Fin m → ℝ) :
    0 ≤ maxStatistic Z := by
  have i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  exact (sq_nonneg (Z i₀)).trans (Finset.le_sup' (fun i ↦ (Z i) ^ 2) (Finset.mem_univ i₀))

/-- `maxStatistic Z` is the square of `maxAbsStatistic Z`. -/
theorem maxStatistic_eq_sq_maxAbsStatistic {m : ℕ} [NeZero m] (Z : Fin m → ℝ) :
    maxStatistic Z = (maxAbsStatistic Z) ^ 2 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    rw [ ← sq_abs (Z i)]
    exact pow_le_pow_left₀ (abs_nonneg (Z i)) (Finset.le_sup' (fun j ↦ |Z j|) hi) 2
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin m ↦ |Z j|)
    change maxAbsStatistic Z = |Z i| at heq
    rw [heq, sq_abs]
    exact Finset.le_sup' (fun j : Fin m ↦ (Z j) ^ 2) hi

/-- The square root of `maxStatistic Z` equals `maxAbsStatistic Z = max_{1 ≤ i ≤ m} |Z_i|`. -/
@[simp]
theorem sqrt_maxStatistic_eq_maxAbsStatistic {m : ℕ} [NeZero m] (Z : Fin m → ℝ) :
    √(maxStatistic Z) = maxAbsStatistic Z := by
  rw [maxStatistic_eq_sq_maxAbsStatistic, Real.sqrt_sq (maxAbsStatistic_nonneg Z)]

/-! ### 3. Correlation Models from Sections 1 and 3 -/

/-- Sign indicator `Sgn(|i - j|)` equal to `0` if `i = j` and `1` if `i ≠ j`. -/
def offDiagSign {α : Type*} [DecidableEq α] (i j : α) : ℕ :=
  if i = j then 0 else 1

/-- Compound symmetry (equal correlation spiked) matrix `(ρ^{Sgn(|i - j|)})` with `1` on the
diagonal and `ρ` off the diagonal. -/
def compoundSymmetryMatrix (m : ℕ) (ρ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Diagonal entries of `compoundSymmetryMatrix m ρ` are `1`. -/
@[simp]
theorem compoundSymmetryMatrix_apply_same (m : ℕ) (ρ : ℝ) (i : Fin m) :
    compoundSymmetryMatrix m ρ i i = 1 := by
  simp [compoundSymmetryMatrix]

/-- Off-diagonal entries of `compoundSymmetryMatrix m ρ` are `ρ`. -/
theorem compoundSymmetryMatrix_apply_ne (m : ℕ) (ρ : ℝ) {i j : Fin m} (h : i ≠ j) :
    compoundSymmetryMatrix m ρ i j = ρ := by
  simp [compoundSymmetryMatrix, h]

/-- Entries of `compoundSymmetryMatrix m ρ` coincide with `ρ ^ offDiagSign i j`. -/
theorem compoundSymmetryMatrix_apply_eq_pow_offDiagSign (m : ℕ) (ρ : ℝ) (i j : Fin m) :
    compoundSymmetryMatrix m ρ i j = ρ ^ offDiagSign i j := by
  by_cases h : i = j <;> simp [compoundSymmetryMatrix, offDiagSign, h]

/-- The all-ones vector is an eigenvector of `compoundSymmetryMatrix m ρ` with eigenvalue
`m * ρ + (1 - ρ)`. -/
theorem mulVec_compoundSymmetryMatrix_ones (m : ℕ) (ρ : ℝ) :
    (compoundSymmetryMatrix m ρ).mulVec (fun _ ↦ 1) =
      (m * ρ + (1 - ρ)) • (fun _ : Fin m ↦ (1 : ℝ)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, compoundSymmetryMatrix, Matrix.of_apply, mul_one,
    Pi.smul_apply, smul_eq_mul]
  have hpoint : ∀ j : Fin m, (if i = j then (1 : ℝ) else ρ) =
      (if i = j then 1 - ρ else 0) + ρ := by
    intro j
    by_cases h : i = j <;> simp [h]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Any vector orthogonal to the all-ones vector (`∑ j, v j = 0`) is an eigenvector of
`compoundSymmetryMatrix m ρ` with eigenvalue `1 - ρ`. -/
theorem mulVec_compoundSymmetryMatrix_of_sum_eq_zero {m : ℕ} (ρ : ℝ) {v : Fin m → ℝ}
    (hv : ∑ j : Fin m, v j = 0) :
    (compoundSymmetryMatrix m ρ).mulVec v = (1 - ρ) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, compoundSymmetryMatrix, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul]
  have hpoint : ∀ j : Fin m, (if i = j then (1 : ℝ) else ρ) * v j =
      (if i = j then (1 - ρ) * v j else 0) + ρ * v j := by
    intro j
    by_cases h : i = j
    · simp [h]; ring
    · simp [h]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_zero, add_zero,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]

/-- Spiked covariance eigenvalue profile from Section 1 and Section 3.1 (Model 2):
`λ_i = m / 3^{i+1}` for the first `d` eigenvalues (`0 ≤ i < d` in `0`-indexed `Fin m`) and
`λ_i = 1` for the remaining `m - d` eigenvalues. -/
def spikedEigenvalue (m d : ℕ) (i : Fin m) : ℝ :=
  if (i : ℕ) < d then (m : ℝ) / (3 : ℝ) ^ ((i : ℕ) + 1) else 1

/-- AR(1) correlation matrix `R_{ij} = ρ^{|i - j|}` from Section 3.2 (Model 1). -/
def ar1CorrelationMatrix (m : ℕ) (ρ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ρ ^ ((i : ℤ) - (j : ℤ)).natAbs

/-- Polynomial-decay correlation matrix from Section 3.2 (Model 2):
`R_{ii} = 1` and `R_{ij} = 1 / (1 + |i - j|^a)` for `i ≠ j`. -/
def polyDecayCorrelationMatrix (m : ℕ) (a : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else 1 / (1 + (((i : ℤ) - (j : ℤ)).natAbs : ℝ) ^ a)

/-! ### 4. Standard Cauchy Tail Probability and Lemma 1 (`\label{le1}`) -/

/-- The upper-tail probability `0.5 - arctan(t) / π` of the standard Cauchy distribution. -/
def stdCauchyTail (t : ℝ) : ℝ :=
  1 / 2 - Real.arctan t / π

/-- Definitional unfolding of `stdCauchyTail`. -/
theorem stdCauchyTail_def (t : ℝ) :
    stdCauchyTail t = 1 / 2 - Real.arctan t / π := rfl

/-- Pointwise evaluation of `stdCauchyTail`. -/
@[simp, grind =]
theorem stdCauchyTail_apply (t : ℝ) :
    stdCauchyTail t = 1 / 2 - Real.arctan t / π := rfl

/-- Asymptotic standard Cauchy tail equivalence (`\label{CCT1}`, Equation (1)):
`lim_{t → ∞} F(t) / (0.5 - arctan(t) / π) = 1`. -/
def HasStdCauchyTailApprox (F : ℝ → ℝ) : Prop :=
  Tendsto (fun t ↦ F t / stdCauchyTail t) atTop (𝓝 1)

/-- Equivalence characterization of `HasStdCauchyTailApprox`. -/
@[simp, grind =]
theorem hasStdCauchyTailApprox_iff {F : ℝ → ℝ} :
    HasStdCauchyTailApprox F ↔ Tendsto (fun t ↦ F t / stdCauchyTail t) atTop (𝓝 1) := Iff.rfl

/-- Strict positivity of `stdCauchyTail t = 1 / 2 - arctan t / π` for every `t : ℝ`. -/
theorem stdCauchyTail_pos (t : ℝ) : 0 < stdCauchyTail t := by
  rw [stdCauchyTail_def]
  have hlt : Real.arctan t < π / 2 := Real.arctan_lt_pi_div_two t
  have hdiv : Real.arctan t / π < 1 / 2 := by
    rw [div_lt_iff₀ pi_pos]
    linarith
  linarith

/-- For `t > 0`, `0.5 - arctan(t) / π = arctan(1 / t) / π`. -/
theorem stdCauchyTail_eq_arctan_inv_div_pi {t : ℝ} (ht : 0 < t) :
    stdCauchyTail t = Real.arctan (1 / t) / π := by
  rw [stdCauchyTail_def, show (1 / t : ℝ) = t⁻¹ from one_div t, Real.arctan_inv_of_pos ht]
  field_simp [pi_ne_zero]

/-- For `x > 0`, `arctan x < x`. -/
theorem arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  let g : ℝ → ℝ := fun u ↦ u - Real.arctan u
  have hg_deriv : ∀ u ∈ Ioo (0 : ℝ) x,
      HasDerivAt g (1 - 1 / (1 + u ^ 2)) u := fun u _ ↦
    (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
  have hg_cont : ContinuousOn g (Icc 0 x) :=
    (continuous_id.sub Real.continuous_arctan).continuousOn
  obtain ⟨c, ⟨hc0, _⟩, hmv⟩ := exists_hasDerivAt_eq_slope g (fun u ↦ 1 - 1 / (1 + u ^ 2)) hx
    hg_cont hg_deriv
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, eq_div_iff hx.ne'] at hmv
  have hc_pos : 0 < 1 - 1 / (1 + c ^ 2) := by
    have h1 : 1 < 1 + c ^ 2 := lt_add_of_pos_right 1 (sq_pos_of_pos hc0)
    have h2 : 1 / (1 + c ^ 2) < 1 := div_lt_one (by positivity) |>.mpr h1
    linarith
  have hgx_pos : 0 < g x := by nlinarith
  dsimp [g] at hgx_pos
  linarith

/-- Non-strict upper bound `arctan x ≤ x` for `x ≥ 0`. -/
theorem arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · exact (arctan_lt_self_of_pos hx_pos).le

/-- Lower cubic Taylor bound `x - x^3 / 3 ≤ arctan x` for `x ≥ 0`. -/
theorem sub_cube_div_three_le_arctan_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · let g : ℝ → ℝ := fun u ↦ Real.arctan u - (u - u ^ 3 / 3)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (u ^ 4 / (1 + u ^ 2)) u := fun u ↦ by
      have hd1 := Real.hasDerivAt_arctan u
      have hd_pow : HasDerivAt (fun v : ℝ ↦ v ^ 3 / 3) ((3 : ℝ) * u ^ (3 - 1) / 3) u :=
        (hasDerivAt_pow 3 u).div_const 3
      have hd2 : HasDerivAt (fun v : ℝ ↦ v - v ^ 3 / 3) (1 - ((3 : ℝ) * u ^ (3 - 1) / 3)) u :=
        (hasDerivAt_id u).sub hd_pow
      refine (hd1.sub hd2).congr_deriv ?_
      have hpos : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp [hpos]
      ring
    have hg_cont : ContinuousOn g (Icc 0 x) :=
      fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt
    obtain ⟨c, _, hmv⟩ := exists_hasDerivAt_eq_slope g (fun u ↦ u ^ 4 / (1 + u ^ 2)) hx_pos
      hg_cont (fun u _ ↦ hg_deriv u)
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hmv
    have hc_nn : 0 ≤ c ^ 4 / (1 + c ^ 2) := by positivity
    have hgx_nn : 0 ≤ g x := by nlinarith
    dsimp [g] at hgx_nn
    linarith

/-- For `t > 0`, `stdCauchyTail t < 1 / (π * t)`. -/
theorem stdCauchyTail_lt_inv_pi_mul {t : ℝ} (ht : 0 < t) :
    stdCauchyTail t < 1 / (π * t) := by
  rw [stdCauchyTail_eq_arctan_inv_div_pi ht]
  have h1 : Real.arctan (1 / t) / π < (1 / t) / π :=
    div_lt_div_of_pos_right (arctan_lt_self_of_pos (one_div_pos.mpr ht)) pi_pos
  rwa [div_div, mul_comm t π] at h1

/-- First chain of inequalities for the standard Cauchy tail: for all `t > 0`,
`0 < 0.5 - arctan(t) / π = arctan(1 / t) / π < 1 / (π t)`. -/
theorem stdCauchyTail_pos_and_lt_inv_pi_mul {t : ℝ} (ht : 0 < t) :
    0 < stdCauchyTail t ∧
      stdCauchyTail t = Real.arctan (1 / t) / π ∧
      Real.arctan (1 / t) / π < 1 / (π * t) :=
  ⟨stdCauchyTail_pos t, stdCauchyTail_eq_arctan_inv_div_pi ht,
    stdCauchyTail_eq_arctan_inv_div_pi ht ▸ stdCauchyTail_lt_inv_pi_mul ht⟩

/-- Quantitative third-order bound `1 / (π t) - 1 / (3 π t^3) ≤ stdCauchyTail t`
for all `t > 0`. -/
theorem inv_pi_mul_sub_le_stdCauchyTail {t : ℝ} (ht : 0 < t) :
    1 / (π * t) - 1 / (3 * π * t ^ 3) ≤ stdCauchyTail t := by
  rw [stdCauchyTail_eq_arctan_inv_div_pi ht]
  have h1 := sub_cube_div_three_le_arctan_of_nonneg (one_div_nonneg.mpr ht.le)
  have h2 := div_le_div_of_nonneg_right h1 pi_pos.le
  have h3 : 1 / (π * t) - 1 / (3 * π * t ^ 3) = (1 / t - (1 / t) ^ 3 / 3) / π := by
    field_simp [pi_ne_zero, ht.ne']
  rwa [h3]

/-- For a standard Cauchy random variable `X` (`HasLaw X (cauchyMeasure 0 1) P`),
`P(X > t) = 0.5 - arctan(t) / π`. -/
theorem measureReal_Ioi_cauchyMeasure_eq_stdCauchyTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure 0 1) P) (t : ℝ) :
    P.real {ω | t < X ω} = stdCauchyTail t := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmap : P.real {ω | t < X ω} = (cauchyMeasure 0 1).real (Ioi t) := by
    change P.real (X ⁻¹' Ioi t) = (cauchyMeasure 0 1).real (Ioi t)
    rw [← hX.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi]
  rw [hmap, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
     ← cdf_eq_real, cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero t]
  simp only [NNReal.coe_one, sub_zero, div_one, stdCauchyTail_def]
  ring

/-- For a uniform random variable `U` on `[-π / 2, π / 2]`
(`HasLaw U (uniformMeasure (-(π / 2)) (π / 2)) P`),
`P(tan(U) > t) = 0.5 - arctan(t) / π`. -/
theorem measureReal_tan_Ioi_uniformMeasure_eq_stdCauchyTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (uniformMeasure (-(π / 2)) (π / 2)) P) (t : ℝ) :
    P.real {ω | t < Real.tan (U ω)} = stdCauchyTail t :=
  measureReal_Ioi_cauchyMeasure_eq_stdCauchyTail hU.tan_of_uniformMeasure t

/-- Pushing `unitUniformMeasure` (the uniform distribution on `(0, 1)`) forward by
`p ↦ (1 / 2 - p) * π` yields `uniformMeasure (-(π / 2)) (π / 2)`. -/
theorem map_sub_half_mul_pi_unitUniformMeasure :
    unitUniformMeasure.map (fun p : ℝ ↦ (1 / 2 - p) * π) =
      uniformMeasure (-(π / 2)) (π / 2) := by
  have hneg_lt : -(π / 2) < π / 2 := neg_lt_self pi_div_two_pos
  have : IsProbabilityMeasure (uniformMeasure (-(π / 2)) (π / 2)) :=
    isProbabilityMeasure_uniformMeasure hneg_lt
  have hmeas : Measurable (fun p : ℝ ↦ (1 / 2 - p) * π) :=
    (measurable_const.sub measurable_id).mul measurable_const
  have : IsProbabilityMeasure (unitUniformMeasure.map (fun p : ℝ ↦ (1 / 2 - p) * π)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]
  congr 1
  rw [map_measureReal_apply hmeas measurableSet_Iic, ← cdf_eq_real,
    cdf_uniformMeasure hneg_lt]
  have hpre : (fun p : ℝ ↦ (1 / 2 - p) * π) ⁻¹' Iic x = Ici (1 / 2 - x / π) := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_Ici]
    rw [← le_div_iff₀ pi_pos]
    constructor <;> intro h <;> linarith
  rw [hpre]
  have hsingleton : unitUniformMeasure {1 / 2 - x / π} = 0 := measure_singleton _
  have hae : (Ici (1 / 2 - x / π) : Set ℝ) =ᵐ[unitUniformMeasure] (Iic (1 / 2 - x / π))ᶜ := by
    rw [compl_Iic]
    exact (Ioi_ae_eq_Ici' hsingleton).symm
  rw [measureReal_congr hae, measureReal_compl measurableSet_Iic, probReal_univ,
    measureReal_Iic_unitUniformMeasure]
  have hpi : π / 2 - -(π / 2) = π := by ring
  rw [hpi, show (x - -(π / 2)) / π = 1 / 2 + x / π by field_simp [pi_ne_zero]; ring]
  split_ifs with hx1 hx2
  · have hge1 : 1 ≤ 1 / 2 - x / π := by
      have : x / π ≤ -(1 / 2) := by
        rw [div_le_iff₀ pi_pos]
        linarith
      linarith
    rw [min_eq_right hge1, max_eq_right zero_le_one, sub_self]
  · have hle0 : 1 / 2 - x / π ≤ 0 := by
      have : 1 / 2 ≤ x / π := by
        rw [le_div_iff₀ pi_pos]
        linarith
      linarith
    rw [min_eq_left (hle0.trans zero_le_one), max_eq_left hle0, sub_zero]
  · push Not at hx1 hx2
    have hlt1 : 1 / 2 - x / π < 1 := by
      have : -(1 / 2) < x / π := by
        rw [lt_div_iff₀ pi_pos]
        linarith
      linarith
    have hgt0 : 0 < 1 / 2 - x / π := by
      have : x / π < 1 / 2 := by
        rw [div_lt_iff₀ pi_pos]
        linarith
      linarith
    rw [min_eq_left hlt1.le, max_eq_right hgt0.le]
    ring

/-- If `p` is uniformly distributed on `(0, 1)` (`HasLaw p unitUniformMeasure P`), then
`(1 / 2 - p) * π` is uniformly distributed on `(-π / 2, π / 2)`. -/
theorem hasLaw_sub_half_mul_pi_of_unitUniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : Ω → ℝ} (hp : HasLaw p unitUniformMeasure P) :
    HasLaw (fun ω ↦ (1 / 2 - p ω) * π) (uniformMeasure (-(π / 2)) (π / 2)) P := by
  have hlaw : HasLaw (fun x : ℝ ↦ (1 / 2 - x) * π)
      (uniformMeasure (-(π / 2)) (π / 2)) unitUniformMeasure :=
    ⟨((measurable_const.sub measurable_id).mul measurable_const).aemeasurable,
      map_sub_half_mul_pi_unitUniformMeasure⟩
  exact hlaw.comp hp

/-- If `p` is uniformly distributed on `(0, 1)` (`HasLaw p unitUniformMeasure P`), then
`cauchyTransform ∘ p = tan ((0.5 - p) π)` follows the standard Cauchy law `cauchyMeasure 0 1`. -/
theorem hasLaw_cauchyTransform_of_unitUniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : Ω → ℝ} (hp : HasLaw p unitUniformMeasure P) :
    HasLaw (fun ω ↦ cauchyTransform (p ω)) (cauchyMeasure 0 1) P :=
  (hasLaw_sub_half_mul_pi_of_unitUniformMeasure hp).tan_of_uniformMeasure

/-- If `p` is uniformly distributed on `(0, 1)`, then for every `t : ℝ`,
`P(tan ((0.5 - p) π) > t) = 0.5 - arctan(t) / π`. -/
theorem measureReal_cauchyTransform_Ioi_of_unitUniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : Ω → ℝ} (hp : HasLaw p unitUniformMeasure P) (t : ℝ) :
    P.real {ω | t < cauchyTransform (p ω)} = stdCauchyTail t :=
  measureReal_Ioi_cauchyMeasure_eq_stdCauchyTail (hasLaw_cauchyTransform_of_unitUniformMeasure hp) t

/-- Asymptotic expansion `stdCauchyTail t = 1 / (π t) + o(1 / t)` as `t → ∞`. -/
theorem stdCauchyTail_sub_inv_pi_mul_isLittleO :
    (fun t : ℝ ↦ stdCauchyTail t - 1 / (π * t)) =o[atTop] (fun t : ℝ ↦ 1 / t) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_gt_atTop (max 1 (1 / √(3 * π * c)))] with t ht
  have ht1 : 1 < t := (le_max_left 1 _).trans_lt ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have htc : 1 / √(3 * π * c) < t := (le_max_right 1 _).trans_lt ht
  have hup := (stdCauchyTail_lt_inv_pi_mul ht0).le
  have hlo := inv_pi_mul_sub_le_stdCauchyTail ht0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ht0),
    abs_le]
  have h3pc : 0 < 3 * π * c := by positivity
  have hsqrt_pos : 0 < √(3 * π * c) := Real.sqrt_pos.mpr h3pc
  have h1 : 1 < t * √(3 * π * c) := (div_lt_iff₀ hsqrt_pos).mp htc
  have h3 : 1 < (t * √(3 * π * c)) ^ 2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt h3pc.le] at h3
  have hbound : 1 / (3 * π * t ^ 3) ≤ c * (1 / t) := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ t ^ 2 * (3 * π * c) := h3.le
      _ = c * (1 / t) * (3 * π * t ^ 3) := by field_simp [ht0.ne']
  exact ⟨by linarith, by linarith⟩

/-- Second part of the Cauchy tail lemma: for `X ∼ Cauchy(0, 1)` and `U ∼ Uniform(-π/2, π/2)`,
`P(X > t) = P(tan(U) > t) = 0.5 - arctan(t) / π = 1 / (π t) + o(1 / t)`. -/
theorem lemma1_cauchy_and_uniform_tan_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X U : Ω → ℝ} (hX : HasLaw X (cauchyMeasure 0 1) P)
    (hU : HasLaw U (uniformMeasure (-(π / 2)) (π / 2)) P) :
    (∀ t : ℝ, P.real {ω | t < X ω} = P.real {ω | t < Real.tan (U ω)}) ∧
      (∀ t : ℝ, P.real {ω | t < Real.tan (U ω)} = 1 / 2 - Real.arctan t / π) ∧
      ((fun t : ℝ ↦ (1 / 2 - Real.arctan t / π) - 1 / (π * t)) =o[atTop] (fun t : ℝ ↦ 1 / t)) :=
  ⟨fun t ↦ by
      rw [measureReal_Ioi_cauchyMeasure_eq_stdCauchyTail hX t,
        measureReal_tan_Ioi_uniformMeasure_eq_stdCauchyTail hU t],
    fun t ↦ measureReal_tan_Ioi_uniformMeasure_eq_stdCauchyTail hU t,
    stdCauchyTail_sub_inv_pi_mul_isLittleO⟩

/-- The ratio `(π * t) * stdCauchyTail t` converges to `1` as `t → ∞`. -/
theorem tendsto_pi_mul_stdCauchyTail :
    Tendsto (fun t : ℝ ↦ (π * t) * stdCauchyTail t) atTop (𝓝 1) := by
  have h1 := stdCauchyTail_sub_inv_pi_mul_isLittleO.tendsto_div_nhds_zero
  have h2 : Tendsto (fun t : ℝ ↦ π * ((stdCauchyTail t - 1 / (π * t)) / (1 / t)) + 1)
      atTop (𝓝 (π * 0 + 1)) :=
    (h1.const_mul π).add tendsto_const_nhds
  rw [mul_zero, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [pi_ne_zero, ht.ne']
  ring

/-- `HasStdCauchyTailApprox F` holds if and only if `(π * t) * F t → 1` as `t → ∞`. -/
theorem hasStdCauchyTailApprox_iff_tendsto_pi_mul {F : ℝ → ℝ} :
    HasStdCauchyTailApprox F ↔ Tendsto (fun t : ℝ ↦ (π * t) * F t) atTop (𝓝 1) := by
  rw [hasStdCauchyTailApprox_iff]
  constructor
  · intro h
    have hmul := h.mul tendsto_pi_mul_stdCauchyTail
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    have hne : stdCauchyTail t ≠ 0 := (stdCauchyTail_pos t).ne'
    change (F t / stdCauchyTail t) * (π * t * stdCauchyTail t) = π * t * F t
    field_simp [hne]
  · intro h
    have hdiv := h.div tendsto_pi_mul_stdCauchyTail one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hne : π * t ≠ 0 := mul_ne_zero pi_ne_zero ht.ne'
    change (π * t * F t) / (π * t * stdCauchyTail t) = F t / stdCauchyTail t
    field_simp [hne]

/-- `HasStdCauchyTailApprox F` holds if and only if `F t - 1 / (π t) = o(1 / t)` as `t → ∞`. -/
theorem hasStdCauchyTailApprox_iff_sub_inv_pi_mul_isLittleO {F : ℝ → ℝ} :
    HasStdCauchyTailApprox F ↔
      (fun t : ℝ ↦ F t - 1 / (π * t)) =o[atTop] (fun t : ℝ ↦ 1 / t) := by
  rw [hasStdCauchyTailApprox_iff_tendsto_pi_mul, Asymptotics.isLittleO_iff_tendsto']
  · constructor
    · intro h
      have hsub : Tendsto (fun t : ℝ ↦ ((π * t) * F t - 1) / π) atTop (𝓝 ((1 - 1) / π)) :=
        (h.sub tendsto_const_nhds).div_const π
      rw [sub_self, zero_div] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [pi_ne_zero, ht.ne']
    · intro h
      have hadd : Tendsto (fun t : ℝ ↦ π * ((F t - 1 / (π * t)) / (1 / t)) + 1)
          atTop (𝓝 (π * 0 + 1)) :=
        (h.const_mul π).add tendsto_const_nhds
      rw [mul_zero, zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [pi_ne_zero, ht.ne']
      ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
    exact False.elim ((one_div_pos.mpr ht).ne' h0)

end Papers.arxiv_2107_06040
