module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoli Torokhti, "Interpolation Estimator
   for Infinite Sets of Random Vectors", arXiv:2111.02141 (v1),
   https://arxiv.org/abs/2111.02141. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2111_02141.FilterModel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Signal Orthogonalization and Interpolation Filter Determination

This module formalizes signal mutual orthogonality, sequential matrix Gram–Schmidt
orthogonalization, the disproof of the source paper's operator-linear-independence hypothesis and
its repaired formulation, the explicit Moore–Penrose pseudoinverse parameterization of
interpolation filter gains, block-matrix decoupling, unconditional filter existence, and a
concrete finite-probability witness, covering Sections 2.1 and 2.2 of Anatoli Torokhti,
"Interpolation Estimator for Infinite Sets of Random Vectors" (`arXiv:2111.02141v1`), in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2111_02141.MutuallyOrthogonalSignals`,
  `Papers.arxiv_2111_02141.mutuallyOrthogonalSignals_def`,
  `Papers.arxiv_2111_02141.mutuallyOrthogonalSignals_iff`: pairwise cross-moment orthogonality
  across all sample indices.
- `Papers.arxiv_2111_02141.isProbabilityMeasure_volume_Icc`,
  `Papers.arxiv_2111_02141.example1Signal₁`, `Papers.arxiv_2111_02141.example1Signal₂`,
  `Papers.arxiv_2111_02141.crossMoment_example1Signals_eq_zero`: explicit orthogonal signals on
  `[0, 1]` verified via the Fundamental Theorem of Calculus.
- `Papers.arxiv_2111_02141.gramSchmidtGainMat`,
  `Papers.arxiv_2111_02141.gramSchmidtOrthogonalize`: sequential matrix Gram–Schmidt gain
  matrices and orthogonalized signals (repairing the subscript typo `v_{iℓ} → v_{ik}`).
- `Papers.arxiv_2111_02141.OperatorLinearIndependent`,
  `Papers.arxiv_2111_02141.exists_nonzero_clm_annihilating_of_rank_ge_two_general`,
  `Papers.arxiv_2111_02141.not_operatorLinearIndependent_of_rank_ge_two`,
  `Papers.arxiv_2111_02141.exists_nonzero_clm_annihilating_of_rank_ge_two`,
  `Papers.arxiv_2111_02141.not_exists_operatorLinearIndependent_of_rank_ge_two`: general disproof
  showing operator linear independence fails for every `p ≥ 1` whenever `dim L²(μ, ℝ^n) ≥ 2`,
  together with an explicit witness on `L²(empiricalMeasure 2, ℝ^1)`.
- `Papers.arxiv_2111_02141.mutuallyOrthogonalSignals_gramSchmidtOrthogonalize`,
  `Papers.arxiv_2111_02141.exists_operators_gramSchmidtOrthogonalize_at`,
  `Papers.arxiv_2111_02141.exists_operators_gramSchmidtOrthogonalize`: repaired orthogonalization
  results (unconditional mutual orthogonality and bounded linear operator realization under
  per-channel `ℝ`-linear independence).
- `Papers.arxiv_2111_02141.satisfiesInterpolationCond_iff_decoupled`,
  `Papers.arxiv_2111_02141.satisfiesInterpolationCond_iff_pinv_param`,
  `Papers.arxiv_2111_02141.satisfiesInterpolationCond_of_pinv_param`,
  `Papers.arxiv_2111_02141.satisfiesInterpolationCond_of_pinv_zero`: decoupling and exact
  Moore–Penrose pseudoinverse parameterization of interpolation gains.
- `Papers.arxiv_2111_02141.interpolationCond_eq_blockMul`,
  `Papers.arxiv_2111_02141.interpGramBlock_eq_blockDiag_of_mutuallyOrthogonalSignals`,
  `Papers.arxiv_2111_02141.exists_interpolationFilter_unconditional`,
  `Papers.arxiv_2111_02141.exists_nondegenerate_interpolationFilter_witness`: block-matrix
  decoupling, unconditional existence of `(R, T)` solving the interpolation conditions, and a
  concrete witness on `empiricalMeasure 4`.

## Source correspondence

- `interpolation_filter_signal_process_rev.tex`:
  - Section 2.1 (Definition 2, Example 1, Lemma 1):
    `MutuallyOrthogonalSignals`, `crossMoment_example1Signals_eq_zero`, `gramSchmidtGainMat`,
    `gramSchmidtOrthogonalize`, `not_operatorLinearIndependent_of_rank_ge_two`,
    `not_exists_operatorLinearIndependent_of_rank_ge_two`,
    `mutuallyOrthogonalSignals_gramSchmidtOrthogonalize`,
    `exists_operators_gramSchmidtOrthogonalize_at`, `exists_operators_gramSchmidtOrthogonalize`.
  - Section 2.2 (Theorem 1, Remark 4):
    `satisfiesInterpolationCond_iff_decoupled`,
    `satisfiesInterpolationCond_iff_pinv_param`, `satisfiesInterpolationCond_of_pinv_param`,
    `satisfiesInterpolationCond_of_pinv_zero`, `interpolationCond_eq_blockMul`,
    `exists_interpolationFilter_unconditional`, `exists_nondegenerate_interpolationFilter_witness`.

## Formalization Notes

- Section 2.1, Eq. (10): the cross-moment subscript `E_{v_{iℓ} w_{ℓk}}` has a typo in
  its second index (`ℓ` instead of `k`); the valid matrix gain is `E_{v_{ik} w_{ℓk}}`, formalized
  in `gramSchmidtGainMat`.
- Section 2.1, Lemma 1, Eq. (11): the operator-linear-independence
  condition over bounded linear operators `G_{jk} : L²(Ω, ℝ^n) →L[ℝ] L²(Ω, ℝ^n)` is vacuous
  whenever `dim L²(Ω, ℝ^n) ≥ 2` (`not_operatorLinearIndependent_of_rank_ge_two` in general, and
  `not_exists_operatorLinearIndependent_of_rank_ge_two` on `empiricalMeasure 2`). Mutual
  orthogonality of `gramSchmidtOrthogonalize` holds unconditionally
  (`mutuallyOrthogonalSignals_gramSchmidtOrthogonalize`), and bounded linear operator realization
  holds under per-channel `ℝ`-linear independence (`exists_operators_gramSchmidtOrthogonalize`).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2111_02141

/-! ### Mutual orthogonality and Example 1 on `[0, 1]` -/

section MutualOrthogonality

variable {Ω n : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype n]

/-- A doubly-indexed family of random signals `wjk : Fin p → Fin p → L²(μ, ℝ^n)` is mutually
orthogonal when for every sample index `k : Fin p`, the tuple `i ↦ wjk i k` has vanishing
off-diagonal cross-moments (`crossMoment μ (wjk i k) (wjk j k) = 0` for `i ≠ j`). -/
@[expose]
def MutuallyOrthogonalSignals {p : ℕ} (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ) : Prop :=
  ∀ k : Fin p, MutuallyOrthogonalVec μ (fun i ↦ wjk i k)

/-- Definitional characterization of `MutuallyOrthogonalSignals`. -/
theorem mutuallyOrthogonalSignals_def {p : ℕ}
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    MutuallyOrthogonalSignals μ wjk ↔
      ∀ k : Fin p, MutuallyOrthogonalVec μ (fun i ↦ wjk i k) := Iff.rfl

/-- Simp characterization of `MutuallyOrthogonalSignals`. -/
@[simp, grind =]
theorem mutuallyOrthogonalSignals_iff {p : ℕ}
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    MutuallyOrthogonalSignals μ wjk ↔
      ∀ (k i j : Fin p), i ≠ j → crossMoment μ (wjk i k) (wjk j k) = 0 :=
  ⟨fun h k _ _ hij ↦ h k hij, fun h k i j hij ↦ h k i j hij⟩

end MutualOrthogonality

section ExampleOne

/-- Lebesgue measure restricted to `[0, 1] ⊆ ℝ` is a probability measure. -/
theorem isProbabilityMeasure_volume_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private def example1Fun₁ (ω : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ω, -ω]

private def example1Fun₂ (ω : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / 4 * ω - ω ^ 2, -3 / 5 * ω + ω ^ 3]

/-- First signal `ω ↦ (ω, -ω)` in `L²(volume.restrict [0, 1], ℝ^2)` from Example 1 of the
source paper. -/
@[expose]
def example1Signal₁ :
    Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  MemLp.toLp (fun ω ↦ WithLp.toLp 2 ![ω, -ω])
    (by
      have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        isProbabilityMeasure_volume_Icc
      have hcont : Continuous (fun ω : ℝ ↦ WithLp.toLp 2 ![ω, -ω]) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact continuous_id
        · exact continuous_neg
      obtain ⟨ω₀, _, hmax⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn.norm
      refine MemLp.of_bound hcont.aestronglyMeasurable ‖WithLp.toLp 2 ![ω₀, -ω₀]‖ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
      exact hmax hω)

/-- Second signal `ω ↦ (3/4 * ω - ω^2, -3/5 * ω + ω^3)` in `L²(volume.restrict [0, 1], ℝ^2)`
from Example 1 of the source paper. -/
@[expose]
def example1Signal₂ :
    Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  MemLp.toLp (fun ω ↦ WithLp.toLp 2 ![3 / 4 * ω - ω ^ 2, -3 / 5 * ω + ω ^ 3])
    (by
      have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        isProbabilityMeasure_volume_Icc
      have hcont :
          Continuous (fun ω : ℝ ↦ WithLp.toLp 2 ![3 / 4 * ω - ω ^ 2, -3 / 5 * ω + ω ^ 3]) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact (continuous_const.mul continuous_id).sub (continuous_id.pow 2)
        · exact (continuous_const.mul continuous_id).add (continuous_id.pow 3)
      obtain ⟨ω₀, _, hmax⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn.norm
      refine MemLp.of_bound hcont.aestronglyMeasurable
        ‖WithLp.toLp 2 ![3 / 4 * ω₀ - ω₀ ^ 2, -3 / 5 * ω₀ + ω₀ ^ 3]‖ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
      exact hmax hω)

private lemma example1Signal₁_ae :
    example1Signal₁ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] example1Fun₁ :=
  MemLp.coeFn_toLp _

private lemma example1Signal₂_ae :
    example1Signal₂ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] example1Fun₂ :=
  MemLp.coeFn_toLp _

private lemma integral_Icc_zero_one_eq_zero_of_hasDerivAt {g F : ℝ → ℝ}
    (hg_cont : Continuous g)
    (hderiv : ∀ ω ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g ω) ω)
    (hsub : F 1 - F 0 = 0) :
    ∫ ω, g ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 1), hsub]

/-- Verification of Example 1 from the source paper: the two polynomial vector signals
`example1Signal₁` and `example1Signal₂` on `Ω = [0, 1]` have vanishing cross-moment matrix
`crossMoment (volume.restrict (Set.Icc (0 : ℝ) 1)) example1Signal₁ example1Signal₂ = 0`, proved
entrywise via the Fundamental Theorem of Calculus. -/
theorem crossMoment_example1Signals_eq_zero :
    crossMoment (volume.restrict (Set.Icc (0 : ℝ) 1)) example1Signal₁ example1Signal₂ = 0 := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  ext i j
  rw [crossMoment_apply, Matrix.zero_apply]
  have hcongr : ∫ ω, example1Signal₁ ω i * example1Signal₂ ω j ∂μ =
      ∫ ω, example1Fun₁ ω i * example1Fun₂ ω j ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [example1Signal₁_ae, example1Signal₂_ae] with ω h1 h2
    rw [h1, h2]
  rw [hcongr]
  fin_cases i <;> fin_cases j
  · refine integral_Icc_zero_one_eq_zero_of_hasDerivAt
      (F := fun ω : ℝ ↦ 1 / 4 * ω ^ 3 - 1 / 4 * ω ^ 4)
      (continuous_id.mul ((continuous_const.mul continuous_id).sub (continuous_id.pow 2)))
      (fun ω _ ↦ ?_) (by norm_num)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (↑3 * ω ^ (3 - 1)) ω := hasDerivAt_pow 3 ω
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (↑4 * ω ^ (4 - 1)) ω := hasDerivAt_pow 4 ω
    exact ((HasDerivAt.const_mul (1 / 4 : ℝ) h3).sub
      (HasDerivAt.const_mul (1 / 4 : ℝ) h4)).congr_deriv
      (by dsimp only [example1Fun₁, example1Fun₂]; norm_num; ring)
  · refine integral_Icc_zero_one_eq_zero_of_hasDerivAt
      (F := fun ω : ℝ ↦ -1 / 5 * ω ^ 3 + 1 / 5 * ω ^ 5)
      (continuous_id.mul ((continuous_const.mul continuous_id).add (continuous_id.pow 3)))
      (fun ω _ ↦ ?_) (by norm_num)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (↑3 * ω ^ (3 - 1)) ω := hasDerivAt_pow 3 ω
    have h5 : HasDerivAt (fun x : ℝ ↦ x ^ 5) (↑5 * ω ^ (5 - 1)) ω := hasDerivAt_pow 5 ω
    exact ((HasDerivAt.const_mul (-1 / 5 : ℝ) h3).add
      (HasDerivAt.const_mul (1 / 5 : ℝ) h5)).congr_deriv
      (by dsimp only [example1Fun₁, example1Fun₂]; norm_num; ring)
  · refine integral_Icc_zero_one_eq_zero_of_hasDerivAt
      (F := fun ω : ℝ ↦ -1 / 4 * ω ^ 3 + 1 / 4 * ω ^ 4)
      (continuous_neg.mul ((continuous_const.mul continuous_id).sub (continuous_id.pow 2)))
      (fun ω _ ↦ ?_) (by norm_num)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (↑3 * ω ^ (3 - 1)) ω := hasDerivAt_pow 3 ω
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (↑4 * ω ^ (4 - 1)) ω := hasDerivAt_pow 4 ω
    exact ((HasDerivAt.const_mul (-1 / 4 : ℝ) h3).add
      (HasDerivAt.const_mul (1 / 4 : ℝ) h4)).congr_deriv
      (by dsimp only [example1Fun₁, example1Fun₂]; norm_num; ring)
  · refine integral_Icc_zero_one_eq_zero_of_hasDerivAt
      (F := fun ω : ℝ ↦ 1 / 5 * ω ^ 3 - 1 / 5 * ω ^ 5)
      (continuous_neg.mul ((continuous_const.mul continuous_id).add (continuous_id.pow 3)))
      (fun ω _ ↦ ?_) (by norm_num)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (↑3 * ω ^ (3 - 1)) ω := hasDerivAt_pow 3 ω
    have h5 : HasDerivAt (fun x : ℝ ↦ x ^ 5) (↑5 * ω ^ (5 - 1)) ω := hasDerivAt_pow 5 ω
    exact ((HasDerivAt.const_mul (1 / 5 : ℝ) h3).sub
      (HasDerivAt.const_mul (1 / 5 : ℝ) h5)).congr_deriv
      (by dsimp only [example1Fun₁, example1Fun₂]; norm_num; ring)

/-- The pair `![example1Signal₁, example1Signal₂]` is mutually orthogonal in the cross-moment
sense on `Ω = [0, 1]`. -/
theorem mutuallyOrthogonalVec_example1Signals :
    MutuallyOrthogonalVec (volume.restrict (Set.Icc (0 : ℝ) 1))
      ![example1Signal₁, example1Signal₂] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact crossMoment_example1Signals_eq_zero
  · dsimp
    rw [← Matrix.transpose_transpose (crossMoment _ example1Signal₂ example1Signal₁),
      crossMoment_transpose, crossMoment_example1Signals_eq_zero, Matrix.transpose_zero]
  · exact False.elim (hij rfl)

end ExampleOne

/-! ### Sequential matrix Gram–Schmidt orthogonalization and disproof of operator-independence -/

section GramSchmidtAndCounterexample

variable {Ω n : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype n]

/-- Operator-linear-independence condition from the source paper: for all bounded linear operators
`G : Fin p → (L²(μ, ℝ^n) →L[ℝ] L²(μ, ℝ^n))`, `∑ j, G j (v j) = 0` if and only if
`∀ j, G j = 0`. -/
@[expose]
def OperatorLinearIndependent {p : ℕ}
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) : Prop :=
  ∀ G : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ),
    (∑ j : Fin p, G j (v j) = 0 ↔ ∀ j : Fin p, G j = 0)

/-- Definitional characterization of `OperatorLinearIndependent`. -/
theorem operatorLinearIndependent_def {p : ℕ}
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    OperatorLinearIndependent μ v ↔
      ∀ G : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ),
        (∑ j : Fin p, G j (v j) = 0 ↔ ∀ j : Fin p, G j = 0) := Iff.rfl

/-- Simp characterization of `OperatorLinearIndependent`. -/
@[simp, grind =]
theorem operatorLinearIndependent_iff {p : ℕ}
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    OperatorLinearIndependent μ v ↔
      ∀ G : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ),
        (∑ j : Fin p, G j (v j) = 0) → ∀ j : Fin p, G j = 0 := by
  refine ⟨fun h G hsum ↦ (h G).mp hsum, fun h G ↦ ⟨h G, fun hzero ↦ ?_⟩⟩
  simp [hzero]

section WithDecidableEq

variable [DecidableEq n]

/-- Gain matrix
`K_{i,l}^{(k)} = E_{v_{ik} w_{lk}} E_{w_{lk} w_{lk}}⁺ +`
`M_{i,l} (I - E_{w_{lk} w_{lk}} E_{w_{lk} w_{lk}}⁺)`
in the sequential matrix Gram–Schmidt orthogonalization, repairing the source paper's subscript
typo `v_{iℓ}` to `v_{ik}`. -/
@[expose]
def gramSchmidtGainMat {p : ℕ}
    (v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (i l k : Fin p) : Matrix n n ℝ :=
  gramSchmidtGain μ (fun r ↦ v r k) M i l

/-- Sequential matrix Gram–Schmidt orthogonalization `w_{ik}` of a doubly-indexed signal family
`v : Fin p → Fin p → L²(μ, ℝ^n)` with slack matrices `M : Fin p → Fin p → Matrix n n ℝ`. -/
@[expose]
def gramSchmidtOrthogonalize {p : ℕ}
    (v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (i k : Fin p) : Lp (EuclideanSpace ℝ n) 2 μ :=
  orthogonalizeVec μ (fun r ↦ v r k) M i

/-- Definitional characterization of `gramSchmidtGainMat`. -/
theorem gramSchmidtGainMat_def {p : ℕ}
    (v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (i l k : Fin p) :
    gramSchmidtGainMat μ v M i l k = gramSchmidtGain μ (fun r ↦ v r k) M i l := rfl

/-- Explicit Moore–Penrose pseudoinverse formula for `gramSchmidtGainMat`. -/
theorem gramSchmidtGainMat_eq {p : ℕ}
    (v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (i l k : Fin p) :
    gramSchmidtGainMat μ v M i l k =
      let wlk := gramSchmidtOrthogonalize μ v M l k
      let Sll := crossMoment μ wlk wlk
      crossMoment μ (v i k) wlk * Sll.pinv + M i l * (1 - Sll * Sll.pinv) := rfl

/-- Definitional characterization of `gramSchmidtOrthogonalize`. -/
theorem gramSchmidtOrthogonalize_def {p : ℕ}
    (v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (i k : Fin p) :
    gramSchmidtOrthogonalize μ v M i k = orthogonalizeVec μ (fun r ↦ v r k) M i := rfl

/-- Base case `i = 0` of `gramSchmidtOrthogonalize`: `w_{0,k} = v_{0,k}`. -/
theorem gramSchmidtOrthogonalize_zero {p : ℕ}
    (v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (hp : 0 < p) (k : Fin p) :
    gramSchmidtOrthogonalize μ v M ⟨0, hp⟩ k = v ⟨0, hp⟩ k :=
  orthogonalizeVec_zero μ (fun r ↦ v r k) M hp

/-- Recursive step of `gramSchmidtOrthogonalize`:
`w_{i,k} = v_{i,k} - ∑_{l < i} applyMatrixLp μ (K_{i,l}^{(k)}) (w_{l,k})`. -/
theorem gramSchmidtOrthogonalize_eq {p : ℕ}
    (v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (i k : Fin p) :
    gramSchmidtOrthogonalize μ v M i k = v i k - ∑ l : Fin i.val,
      let l' : Fin p := ⟨l.val, lt_trans l.isLt i.isLt⟩
      applyMatrixLp μ (gramSchmidtGainMat μ v M i l' k)
        (gramSchmidtOrthogonalize μ v M l' k) :=
  orthogonalizeVec_eq μ (fun r ↦ v r k) M i

end WithDecidableEq

private lemma inner_eq_crossMoment_zero_zero
    (x y : Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 2)) :
    ⟪x, y⟫_ℝ = crossMoment (empiricalMeasure 2) x y 0 0 := by
  rw [L2.inner_def, crossMoment_apply]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, mul_comm]

/-- Explicit nonzero continuous linear operator witness on `L²(empiricalMeasure 2, ℝ^1)`: for any
`p ≥ 1` and any tuple `v : Fin p → L²(empiricalMeasure 2, ℝ^1)`, there exist continuous linear
operators `G` with `G ⟨0, hp⟩ ≠ 0` and `∑ j, G j (v j) = 0`. -/
theorem exists_nonzero_clm_annihilating_of_rank_ge_two {p : ℕ} (hp : 1 ≤ p)
    (v : Fin p → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 2)) :
    ∃ G : Fin p →
      (Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 2) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 2)),
      G ⟨0, hp⟩ ≠ 0 ∧ ∑ j : Fin p, G j (v j) = 0 := by
  classical
  let μ₂ := empiricalMeasure 2
  let H := Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₂
  let e₀ : H := sampleSignalLp (Matrix.of fun (_ : Fin 1) (s : Fin 2) ↦ if s = 0 then 1 else 0)
  let e₁ : H := sampleSignalLp (Matrix.of fun (_ : Fin 1) (s : Fin 2) ↦ if s = 1 then 1 else 0)
  have he₀₀ : ‖e₀‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_crossMoment_zero_zero, crossMoment_sampleSignalLp]
    simp [Matrix.mul_apply]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [inner_eq_crossMoment_zero_zero, crossMoment_sampleSignalLp]
    simp [Matrix.mul_apply]
  have he₁₁ : ‖e₁‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_crossMoment_zero_zero, crossMoment_sampleSignalLp]
    simp [Matrix.mul_apply]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    rw [h, norm_zero, sq, zero_mul] at he₀₀
    norm_num at he₀₀
  let j₀ : Fin p := ⟨0, hp⟩
  by_cases hv₀ : v j₀ = 0
  · refine ⟨fun j ↦ if j = j₀ then ContinuousLinearMap.id ℝ H else 0, ?_, ?_⟩
    · simp only [j₀, ↓reduceIte]
      intro h
      have h1 : (ContinuousLinearMap.id ℝ H) e₀ = (0 : H →L[ℝ] H) e₀ :=
        DFunLike.congr_fun h e₀
      simp only [ContinuousLinearMap.id_apply, zero_apply] at h1
      exact he₀_ne h1
    · rw [Finset.sum_eq_single j₀]
      · simp [j₀, hv₀]
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₀))
  · let c₀ : ℝ := ⟪v j₀, e₀⟫_ℝ
    let c₁ : ℝ := ⟪v j₀, e₁⟫_ℝ
    let T : H →L[ℝ] H := (innerSL ℝ (c₁ • e₀ - c₀ • e₁)).smulRight e₀
    have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hc0, hc1⟩
      let f : Fin 2 → ℝ := fun s ↦ v j₀ s 0
      have h0 : f 0 = 0 := by
        have htr : crossMoment μ₂ (v j₀) e₀ 0 0 = 0 := by
          rw [← inner_eq_crossMoment_zero_zero]
          exact hc0
        rw [crossMoment_apply] at htr
        have hcongr : ∫ s : Fin 2, v j₀ s 0 * e₀ s 0 ∂μ₂ =
            ∫ s : Fin 2, f s * (if s = 0 then (1 : ℝ) else 0) ∂μ₂ := by
          refine integral_congr_ae ?_
          filter_upwards [sampleSignalLp_apply_ae (N := 2)
            (Matrix.of fun (_ : Fin 1) (s : Fin 2) ↦ if s = 0 then (1 : ℝ) else 0)] with s hs
          change f s * (sampleSignalLp _ s) 0 = _
          rw [hs]
          simp
        rw [hcongr] at htr
        dsimp only [μ₂] at htr
        rw [empiricalMeasure_def, integral_smul_measure,
          integral_fintype (μ := Measure.count) Integrable.of_finite] at htr
        simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_mul,
          ENNReal.toReal_inv, smul_eq_mul, Fin.sum_univ_two,
          ↓reduceIte, mul_one, Fin.isValue, one_ne_zero, mul_zero, add_zero] at htr
        norm_num at htr
        exact htr
      have h1 : f 1 = 0 := by
        have htr : crossMoment μ₂ (v j₀) e₁ 0 0 = 0 := by
          rw [← inner_eq_crossMoment_zero_zero]
          exact hc1
        rw [crossMoment_apply] at htr
        have hcongr : ∫ s : Fin 2, v j₀ s 0 * e₁ s 0 ∂μ₂ =
            ∫ s : Fin 2, f s * (if s = 1 then (1 : ℝ) else 0) ∂μ₂ := by
          refine integral_congr_ae ?_
          filter_upwards [sampleSignalLp_apply_ae (N := 2)
            (Matrix.of fun (_ : Fin 1) (s : Fin 2) ↦ if s = 1 then (1 : ℝ) else 0)] with s hs
          change f s * (sampleSignalLp _ s) 0 = _
          rw [hs]
          simp
        rw [hcongr] at htr
        dsimp only [μ₂] at htr
        rw [empiricalMeasure_def, integral_smul_measure,
          integral_fintype (μ := Measure.count) Integrable.of_finite] at htr
        simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_mul,
          ENNReal.toReal_inv, smul_eq_mul, Fin.sum_univ_two,
          Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, mul_one, zero_add] at htr
        norm_num at htr
        exact htr
      have hnorm : ‖v j₀‖ ^ 2 = 0 := by
        rw [lp_norm_sq_eq_sum_integral]
        have hcongr : (∑ i : Fin 1, ∫ s : Fin 2, (v j₀ s i) ^ 2 ∂μ₂) =
            ∫ s : Fin 2, (f s) ^ 2 ∂μ₂ := by
          simp [f]
        rw [hcongr]
        dsimp only [μ₂]
        rw [empiricalMeasure_def, integral_smul_measure,
          integral_fintype (μ := Measure.count) Integrable.of_finite]
        simp [h0, h1]
      exact hv₀ (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    refine ⟨fun j ↦ if j = j₀ then T else 0, ?_, ?_⟩
    · simp only [j₀, ↓reduceIte]
      intro hT
      have hTe0 : T e₀ = 0 := DFunLike.congr_fun hT e₀
      have hTe1 : T e₁ = 0 := DFunLike.congr_fun hT e₁
      have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
      simp only [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, conj_trivial,
        inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₀₀,
        he₁₀, mul_zero, sub_zero, smul_eq_zero] at hTe0
      simp only [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, conj_trivial,
        inner_sub_left, inner_smul_left, he₀₁, real_inner_self_eq_norm_sq, he₁₁,
        mul_zero, zero_sub, neg_eq_zero, smul_eq_zero] at hTe1
      rcases hTe0 with hc1_zero | he0_zero
      · rcases hTe1 with hc0_zero | he0_zero
        · have hc1' : c₁ = 0 := by linarith
          have hc0' : c₀ = 0 := by linarith
          rcases hc_ne with h0 | h1
          · exact h0 hc0'
          · exact h1 hc1'
        · exact he₀_ne he0_zero
      · exact he₀_ne he0_zero
    · rw [Finset.sum_eq_single j₀]
      · simp only [j₀, ↓reduceIte, T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          conj_trivial, inner_sub_left, inner_smul_left]
        have hsc : c₁ * ⟪e₀, v j₀⟫_ℝ - c₀ * ⟪e₁, v j₀⟫_ℝ = 0 := by
          simp only [c₀, c₁, real_inner_comm]
          ring
        rw [hsc, zero_smul]
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₀))

/-- General disproof witness for the source paper's operator-linear-independence hypothesis: for
any measure space `μ`, any dimension `n` with `dim L²(μ, ℝ^n) ≥ 2`, any `p ≥ 1`, and any family
`v : Fin p → L²(μ, ℝ^n)`, there exist continuous linear operators `G` with `G ⟨0, hp⟩ ≠ 0` and
`∑ j, G j (v j) = 0`. -/
theorem exists_nonzero_clm_annihilating_of_rank_ge_two_general
    (hrank : 2 ≤ Module.rank ℝ (Lp (EuclideanSpace ℝ n) 2 μ))
    {p : ℕ} (hp : 1 ≤ p) (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    ∃ G : Fin p →
      (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ),
      G ⟨0, hp⟩ ≠ 0 ∧ ∑ j : Fin p, G j (v j) = 0 := by
  classical
  let H := Lp (EuclideanSpace ℝ n) 2 μ
  have hrank_pos : 0 < Module.rank ℝ H := lt_of_lt_of_le (by norm_num) hrank
  have : Nontrivial H := rank_pos_iff_nontrivial.mp hrank_pos
  let j₀ : Fin p := ⟨0, hp⟩
  by_cases hv₀ : v j₀ = 0
  · obtain ⟨u₀, u₁, hu_ne⟩ := exists_pair_ne H
    have hu_nz : u₀ - u₁ ≠ 0 := sub_ne_zero.mpr hu_ne
    refine ⟨fun j ↦ if j = j₀ then ContinuousLinearMap.id ℝ H else 0, ?_, ?_⟩
    · simp only [j₀, ↓reduceIte]
      intro h
      have h1 : (ContinuousLinearMap.id ℝ H) (u₀ - u₁) = (0 : H →L[ℝ] H) (u₀ - u₁) :=
        DFunLike.congr_fun h (u₀ - u₁)
      simp only [ContinuousLinearMap.id_apply, zero_apply] at h1
      exact hu_nz h1
    · rw [Finset.sum_eq_single j₀]
      · simp [j₀, hv₀]
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₀))
  · have hnot_top : Submodule.span ℝ ({v j₀} : Set H) ≠ ⊤ := by
      intro htop
      have hle : Module.rank ℝ H ≤ 1 := by
        calc
          Module.rank ℝ H = Module.rank ℝ (⊤ : Submodule ℝ H) := (rank_top ℝ H).symm
          _ = Module.rank ℝ (Submodule.span ℝ ({v j₀} : Set H)) := by rw [htop]
          _ ≤ Cardinal.mk ({v j₀} : Set H) := rank_span_le _
          _ = 1 := Cardinal.mk_singleton (v j₀)
      exact absurd (hrank.trans hle) (by norm_num)
    obtain ⟨u, hu_mem⟩ : ∃ u : H, u ∉ Submodule.span ℝ ({v j₀} : Set H) := by
      by_contra h
      push Not at h
      exact hnot_top (eq_top_iff.mpr fun x _ ↦ h x)
    let w : H := u - (⟪v j₀, u⟫_ℝ / ‖v j₀‖ ^ 2) • v j₀
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hu_eq : u = (⟪v j₀, u⟫_ℝ / ‖v j₀‖ ^ 2) • v j₀ := sub_eq_zero.mp hw0
      rw [hu_eq] at hu_mem
      exact hu_mem (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hw_orth : ⟪w, v j₀⟫_ℝ = 0 := by
      have hv_norm_sq : ‖v j₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀)
      dsimp only [w]
      rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hv_norm_sq, real_inner_comm, sub_self]
    let T : H →L[ℝ] H := (innerSL ℝ w).smulRight (v j₀)
    refine ⟨fun j ↦ if j = j₀ then T else 0, ?_, ?_⟩
    · simp only [j₀, ↓reduceIte]
      intro hT
      have hTw : T w = 0 := DFunLike.congr_fun hT w
      simp only [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, smul_eq_zero] at hTw
      rcases hTw with hnorm | hv0
      · exact hw_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
      · exact hv₀ hv0
    · rw [Finset.sum_eq_single j₀]
      · simp only [j₀, ↓reduceIte, T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          hw_orth, zero_smul]
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₀))

/-- General disproof of the source paper's operator-linear-independence hypothesis: for any
measure space `μ` and dimension `n` with `dim L²(μ, ℝ^n) ≥ 2`, `OperatorLinearIndependent μ v`
is false for every `p ≥ 1` and every tuple `v : Fin p → L²(μ, ℝ^n)`. -/
theorem not_operatorLinearIndependent_of_rank_ge_two
    (hrank : 2 ≤ Module.rank ℝ (Lp (EuclideanSpace ℝ n) 2 μ))
    {p : ℕ} (hp : 1 ≤ p) (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    ¬ OperatorLinearIndependent μ v := by
  intro hind
  obtain ⟨G, hG0, hsum⟩ := exists_nonzero_clm_annihilating_of_rank_ge_two_general μ hrank hp v
  exact hG0 ((hind G).mp hsum ⟨0, hp⟩)

/-- Disproof of the source paper's operator-linear-independence hypothesis: on the
two-outcome probability space `L²(empiricalMeasure 2, ℝ^1)`, `OperatorLinearIndependent` is false
for every `p ≥ 1` and every family of signals `v`. -/
theorem not_exists_operatorLinearIndependent_of_rank_ge_two {p : ℕ} (hp : 1 ≤ p)
    (v : Fin p → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 2)) :
    ¬ OperatorLinearIndependent (empiricalMeasure 2) v := by
  intro hind
  obtain ⟨G, hG0, hsum⟩ := exists_nonzero_clm_annihilating_of_rank_ge_two hp v
  exact hG0 ((hind G).mp hsum ⟨0, hp⟩)

/-- Repaired Lemma 1 (unconditional mutual orthogonality): for any doubly-indexed family of
random signals `v : Fin p → Fin p → L²(μ, ℝ^n)` and any slack matrices
`M : Fin p → Fin p → Matrix n n ℝ`, `gramSchmidtOrthogonalize μ v M` is mutually orthogonal
without requiring operator linear independence or nonsingular auto-moments. -/
theorem mutuallyOrthogonalSignals_gramSchmidtOrthogonalize [DecidableEq n] {p : ℕ}
    (v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) :
    MutuallyOrthogonalSignals μ (gramSchmidtOrthogonalize μ v M) :=
  fun k ↦ mutuallyOrthogonalVec_orthogonalizeVec μ (fun i ↦ v i k) M

/-- Repaired Lemma 1 (columnwise bounded linear operator realization): for a fixed sample index
`k : Fin p`, if `i ↦ v i k` is linearly independent over `ℝ`, there exist continuous linear
operators `R : Fin p → (L²(μ, ℝ^n) →L[ℝ] L²(μ, ℝ^n))` satisfying
`R i (v i k) = gramSchmidtOrthogonalize μ v M i k` for all `i`. -/
theorem exists_operators_gramSchmidtOrthogonalize_at [DecidableEq n] {p : ℕ}
    {v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ} (k : Fin p)
    (hv : LinearIndependent ℝ (fun i ↦ v i k))
    (M : Fin p → Fin p → Matrix n n ℝ) :
    ∃ R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ),
      ∀ i : Fin p, R i (v i k) = gramSchmidtOrthogonalize μ v M i k :=
  exists_continuousLinearMap_orthogonalizeVec μ hv M

/-- Repaired Lemma 1 (`k`-independent bounded linear operator realization): when each channel
`k : Fin p ↦ v i k` is linearly independent over `ℝ`, there exist continuous linear operators
`R : Fin p → (L²(μ, ℝ^n) →L[ℝ] L²(μ, ℝ^n))` independent of `k` satisfying
`R i (v i k) = gramSchmidtOrthogonalize μ v M i k` for all `i, k : Fin p`. -/
theorem exists_operators_gramSchmidtOrthogonalize [DecidableEq n] {p : ℕ}
    {v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ}
    (hv : ∀ i : Fin p, LinearIndependent ℝ (fun k : Fin p ↦ v i k))
    (M : Fin p → Fin p → Matrix n n ℝ) :
    ∃ R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ),
      ∀ i k : Fin p, R i (v i k) = gramSchmidtOrthogonalize μ v M i k := by
  classical
  let V : Fin p → Submodule ℝ (Lp (EuclideanSpace ℝ n) 2 μ) := fun i ↦
    Submodule.span ℝ (Set.range (fun k : Fin p ↦ v i k))
  have hfin : ∀ i : Fin p, FiniteDimensional ℝ (V i) := fun i ↦
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let b : ∀ i : Fin p, Module.Basis (Fin p) ℝ (V i) := fun i ↦ Module.Basis.span (hv i)
  let proj : ∀ i : Fin p, Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] V i := fun i ↦
    (V i).starProjection.codRestrict (V i) (Submodule.starProjection_apply_mem (V i))
  refine ⟨fun i ↦ ((b i).constr ℝ fun k : Fin p ↦
    gramSchmidtOrthogonalize μ v M i k).toContinuousLinearMap.comp (proj i),
    fun i k ↦ ?_⟩
  have hvik : v i k ∈ V i := Submodule.subset_span ⟨k, rfl⟩
  have hb : b i k = ⟨v i k, hvik⟩ := Module.Basis.span_apply (hv i) k
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  change ((b i).constr ℝ fun k' : Fin p ↦ gramSchmidtOrthogonalize μ v M i k') (proj i (v i k)) =
    gramSchmidtOrthogonalize μ v M i k
  have hproj : proj i (v i k) = b i k := by
    rw [hb]
    exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hvik)
  rw [hproj, Module.Basis.constr_basis]

end GramSchmidtAndCounterexample

/-! ### Determination of gain matrices `T_j`, block decoupling, and unconditional existence -/

section BlockMatrices

variable {m n : Type*}

/-- Horizontal block-row matrix `[M_0 | M_1 | ... | M_{p-1}]` in `Matrix m (Fin p × n) ℝ`. -/
@[expose]
def blockRowMat {p : ℕ} (M : Fin p → Matrix m n ℝ) : Matrix m (Fin p × n) ℝ :=
  Matrix.of fun i js ↦ M js.1 i js.2

/-- Definitional characterization of `blockRowMat`. -/
theorem blockRowMat_def {p : ℕ} (M : Fin p → Matrix m n ℝ) :
    blockRowMat M = Matrix.of fun i js ↦ M js.1 i js.2 := rfl

/-- Entry evaluation of `blockRowMat`. -/
@[simp, grind =]
theorem blockRowMat_apply {p : ℕ} (M : Fin p → Matrix m n ℝ) (i : m) (j : Fin p) (s : n) :
    blockRowMat M i (j, s) = M j i s := rfl

/-- Block-diagonal matrix `diag(D_0, ..., D_{p-1})` in `Matrix (Fin p × m) (Fin p × n) ℝ`. -/
@[expose]
def blockDiagMat {p : ℕ} (D : Fin p → Matrix m n ℝ) : Matrix (Fin p × m) (Fin p × n) ℝ :=
  Matrix.of fun ir js ↦ if ir.1 = js.1 then D ir.1 ir.2 js.2 else 0

/-- Definitional characterization of `blockDiagMat`. -/
theorem blockDiagMat_def {p : ℕ} (D : Fin p → Matrix m n ℝ) :
    blockDiagMat D = Matrix.of fun ir js ↦ if ir.1 = js.1 then D ir.1 ir.2 js.2 else 0 := rfl

/-- Entry evaluation of `blockDiagMat`. -/
@[simp, grind =]
theorem blockDiagMat_apply {p : ℕ} (D : Fin p → Matrix m n ℝ) (i j : Fin p) (r : m) (s : n) :
    blockDiagMat D (i, r) (j, s) = if i = j then D i r s else 0 := rfl

/-- Right multiplication of a horizontal block row `blockRowMat T` by a block-diagonal matrix
`blockDiagMat D` decouples into `blockRowMat (fun k ↦ T k * D k)`. -/
theorem blockRowMat_mul_blockDiagMat [Fintype n] {p : ℕ}
    (T : Fin p → Matrix m n ℝ) (D : Fin p → Matrix n n ℝ) :
    blockRowMat T * blockDiagMat D = blockRowMat (fun k ↦ T k * D k) := by
  ext i ⟨k, t⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockRowMat_apply, blockDiagMat_apply,
    mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

end BlockMatrices

section FilterDetermination

variable {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype m] [Fintype n]

/-- Decoupling of the interpolation conditions: under `MutuallyOrthogonalSignals μ wjk`,
`SatisfiesInterpolationCond μ xSample wjk T` holds if and only if for each `j : Fin p`,
`T j * crossMoment μ (wjk j j) (wjk j j) = crossMoment μ (xSample j) (wjk j j)`. -/
theorem satisfiesInterpolationCond_iff_decoupled {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (hw : MutuallyOrthogonalSignals μ wjk)
    (T : Fin p → Matrix m n ℝ) :
    SatisfiesInterpolationCond μ xSample wjk T ↔
      ∀ j : Fin p,
        T j * crossMoment μ (wjk j j) (wjk j j) = crossMoment μ (xSample j) (wjk j j) := by
  rw [satisfiesInterpolationCond_iff]
  refine forall_congr' fun k ↦ ?_
  have hsum : (∑ j : Fin p, T j * crossMoment μ (wjk j k) (wjk k k)) =
      T k * crossMoment μ (wjk k k) (wjk k k) := by
    refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ False.elim (hk (Finset.mem_univ k)))
    rw [hw k hjk, Matrix.mul_zero]
  rw [hsum]

/-- Exact Moore–Penrose pseudoinverse parameterization of interpolation gains: under
`MutuallyOrthogonalSignals μ wjk`, `SatisfiesInterpolationCond μ xSample wjk T` holds if and only
if there exist arbitrary matrices `A : Fin p → Matrix m n ℝ` such that for each `j : Fin p`,
`T j = E_{x_j w_{jj}} E_{w_{jj} w_{jj}}⁺ + A_j (I - E_{w_{jj} w_{jj}} E_{w_{jj} w_{jj}}⁺)`. -/
theorem satisfiesInterpolationCond_iff_pinv_param [DecidableEq n] {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (hw : MutuallyOrthogonalSignals μ wjk)
    (T : Fin p → Matrix m n ℝ) :
    SatisfiesInterpolationCond μ xSample wjk T ↔
      ∃ A : Fin p → Matrix m n ℝ, ∀ j : Fin p,
        let Sjj := crossMoment μ (wjk j j) (wjk j j)
        T j = crossMoment μ (xSample j) (wjk j j) * Sjj.pinv + A j * (1 - Sjj * Sjj.pinv) := by
  rw [satisfiesInterpolationCond_iff_decoupled μ xSample wjk hw T]
  constructor
  · intro h
    refine ⟨T, fun j ↦ ?_⟩
    dsimp only
    set Sjj := crossMoment μ (wjk j j) (wjk j j)
    have hone : T j * (1 : Matrix n n ℝ) = T j := Matrix.mul_one (T j)
    calc T j
        = T j * (Sjj * Sjj.pinv) + T j - T j * (Sjj * Sjj.pinv) :=
            (add_sub_cancel_left _ _).symm
      _ = (T j * Sjj) * Sjj.pinv + T j * (1 : Matrix n n ℝ) - T j * (Sjj * Sjj.pinv) := by
            rw [Matrix.mul_assoc, hone]
      _ = (T j * Sjj) * Sjj.pinv + (T j * (1 : Matrix n n ℝ) - T j * (Sjj * Sjj.pinv)) :=
            add_sub_assoc _ _ _
      _ = crossMoment μ (xSample j) (wjk j j) * Sjj.pinv + T j * (1 - Sjj * Sjj.pinv) := by
            rw [h j, ← Matrix.mul_sub]
  · rintro ⟨A, hA⟩ j
    dsimp only at hA
    set Sjj := crossMoment μ (wjk j j) (wjk j j)
    rw [hA j, Matrix.add_mul, crossMoment_mul_pinv_mul_self μ (xSample j) (wjk j j),
      Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self Sjj, sub_self,
      Matrix.mul_zero, add_zero]

/-- Forward sufficiency of the Moore–Penrose pseudoinverse gain formula: for any slack matrices
`A : Fin p → Matrix m n ℝ`, the gains
`T j = E_{x_j w_{jj}} E_{w_{jj} w_{jj}}⁺ + A_j (I - E_{w_{jj} w_{jj}} E_{w_{jj} w_{jj}}⁺)`
satisfy `SatisfiesInterpolationCond μ xSample wjk T` whenever `wjk` is mutually orthogonal. -/
theorem satisfiesInterpolationCond_of_pinv_param [DecidableEq n] {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (hw : MutuallyOrthogonalSignals μ wjk)
    (A : Fin p → Matrix m n ℝ) :
    SatisfiesInterpolationCond μ xSample wjk (fun j ↦
      let Sjj := crossMoment μ (wjk j j) (wjk j j)
      crossMoment μ (xSample j) (wjk j j) * Sjj.pinv + A j * (1 - Sjj * Sjj.pinv)) :=
  (satisfiesInterpolationCond_iff_pinv_param μ xSample wjk hw _).mpr ⟨A, fun _ ↦ rfl⟩

/-- Zero-slack specialization (`A = 0`) of the Moore–Penrose pseudoinverse gain formula: under
`MutuallyOrthogonalSignals μ wjk`, setting
`T j = crossMoment μ (xSample j) (wjk j j) * (crossMoment μ (wjk j j) (wjk j j)).pinv`
satisfies `SatisfiesInterpolationCond μ xSample wjk T`. -/
theorem satisfiesInterpolationCond_of_pinv_zero {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (hw : MutuallyOrthogonalSignals μ wjk) :
    SatisfiesInterpolationCond μ xSample wjk (fun j ↦
      crossMoment μ (xSample j) (wjk j j) * (crossMoment μ (wjk j j) (wjk j j)).pinv) := by
  classical
  have h := satisfiesInterpolationCond_of_pinv_param μ xSample wjk hw 0
  simpa using h

/-- End-to-end unconditional interpolation condition satisfaction combining sequential matrix
Gram–Schmidt orthogonalization (`gramSchmidtOrthogonalize μ v M`) and the Moore–Penrose gain
formula with arbitrary slack matrices `M` and `A`. -/
theorem satisfiesInterpolationCond_gramSchmidtOrthogonalize_of_pinv_param [DecidableEq n] {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (v : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ)
    (A : Fin p → Matrix m n ℝ) :
    let wjk := gramSchmidtOrthogonalize μ v M
    SatisfiesInterpolationCond μ xSample wjk (fun j ↦
      let Sjj := crossMoment μ (wjk j j) (wjk j j)
      crossMoment μ (xSample j) (wjk j j) * Sjj.pinv + A j * (1 - Sjj * Sjj.pinv)) :=
  satisfiesInterpolationCond_of_pinv_param μ xSample (gramSchmidtOrthogonalize μ v M)
    (mutuallyOrthogonalSignals_gramSchmidtOrthogonalize μ v M) A

/-- Coupled `(Fin p × n) × (Fin p × n)` Gram block matrix with `(j, k)` block equal to
`crossMoment μ (wjk j k) (wjk k k)`. -/
@[expose]
def interpGramBlock {p : ℕ}
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    Matrix (Fin p × n) (Fin p × n) ℝ :=
  Matrix.of fun js kt ↦ crossMoment μ (wjk js.1 kt.1) (wjk kt.1 kt.1) js.2 kt.2

/-- Definitional characterization of `interpGramBlock`. -/
theorem interpGramBlock_def {p : ℕ}
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    interpGramBlock μ wjk =
      Matrix.of fun js kt ↦ crossMoment μ (wjk js.1 kt.1) (wjk kt.1 kt.1) js.2 kt.2 := rfl

/-- Entry evaluation of `interpGramBlock`. -/
@[simp, grind =]
theorem interpGramBlock_apply {p : ℕ}
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ) (j k : Fin p) (s t : n) :
    interpGramBlock μ wjk (j, s) (k, t) = crossMoment μ (wjk j k) (wjk k k) s t := rfl

/-- Coupled block-matrix formulation of the interpolation conditions:
`SatisfiesInterpolationCond μ xSample wjk T` holds if and only if
`blockRowMat T * interpGramBlock μ wjk = blockRowMat (fun k ↦ crossMoment μ (xSample k) (wjk k k))`.
-/
theorem interpolationCond_eq_blockMul {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (T : Fin p → Matrix m n ℝ) :
    SatisfiesInterpolationCond μ xSample wjk T ↔
      blockRowMat T * interpGramBlock μ wjk =
        blockRowMat (fun k ↦ crossMoment μ (xSample k) (wjk k k)) := by
  rw [satisfiesInterpolationCond_iff]
  constructor
  · intro h
    ext i ⟨k, t⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockRowMat_apply, interpGramBlock_apply]
    have hkt := h k
    have hmat : (∑ j : Fin p, T j * crossMoment μ (wjk j k) (wjk k k)) i t =
        crossMoment μ (xSample k) (wjk k k) i t := by
      rw [hkt]
    simpa [Matrix.sum_apply, Matrix.mul_apply] using hmat
  · intro h k
    ext i t
    have hit := congrFun (congrFun h i) (k, t)
    simpa [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type] using hit

/-- Under `MutuallyOrthogonalSignals μ wjk`, the coupled Gram block matrix `interpGramBlock μ wjk`
reduces to the block-diagonal matrix `blockDiagMat (fun k ↦ crossMoment μ (wjk k k) (wjk k k))`.
-/
theorem interpGramBlock_eq_blockDiag_of_mutuallyOrthogonalSignals {p : ℕ}
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (hw : MutuallyOrthogonalSignals μ wjk) :
    interpGramBlock μ wjk = blockDiagMat (fun k ↦ crossMoment μ (wjk k k) (wjk k k)) := by
  ext ⟨j, s⟩ ⟨k, t⟩
  simp only [interpGramBlock_apply, blockDiagMat_apply]
  split_ifs with hjk
  · subst hjk
    rfl
  · rw [hw k hjk, Matrix.zero_apply]

/-- Unconditional existence of interpolation filter operators and gains: for arbitrary reference
signals `xSample`, observable sample signals `ySample`, and transforms `Q` (without linear
independence or nonsingular auto-moments), there exist bounded linear operators `R` and gain
matrices `T` such that the transformed signals `wjk j k = R j (Q j (ySample k))` are mutually
orthogonal and `T` solves `SatisfiesInterpolationCond μ xSample wjk T`. -/
theorem exists_interpolationFilter_unconditional {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (ySample : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ) :
    ∃ (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
      (T : Fin p → Matrix m n ℝ),
      MutuallyOrthogonalSignals μ (fun j k ↦ R j (Q j (ySample k))) ∧
        SatisfiesInterpolationCond μ xSample (fun j k ↦ R j (Q j (ySample k))) T := by
  let R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ) :=
    fun j ↦ if j.val = 0 then ContinuousLinearMap.id ℝ _ else 0
  let wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ := fun j k ↦ R j (Q j (ySample k))
  have hw : MutuallyOrthogonalSignals μ wjk := by
    intro k i j hij
    change crossMoment μ (wjk i k) (wjk j k) = 0
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := fun hj0 ↦ hij (Fin.ext (hi.trans hj0.symm))
      have hwj : wjk j k = 0 := by simp [wjk, R, hj]
      rw [hwj, crossMoment_zero_right]
    · have hwi : wjk i k = 0 := by simp [wjk, R, hi]
      rw [hwi, crossMoment_zero_left]
  refine ⟨R, fun j ↦ crossMoment μ (xSample j) (wjk j j) *
    (crossMoment μ (wjk j j) (wjk j j)).pinv, hw,
    satisfiesInterpolationCond_of_pinv_zero μ xSample wjk hw⟩

/-- Existence of Gram–Schmidt interpolation filter operators and gains under per-channel linear
independence `∀ i, LinearIndependent ℝ (fun k ↦ Q i (ySample k))`, for arbitrary slack matrices
`M` and `A`. -/
theorem exists_interpolationFilter_of_linearIndependent [DecidableEq n] {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (ySample : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (hv : ∀ i : Fin p, LinearIndependent ℝ (fun k : Fin p ↦ Q i (ySample k)))
    (M : Fin p → Fin p → Matrix n n ℝ)
    (A : Fin p → Matrix m n ℝ) :
    ∃ (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
      (T : Fin p → Matrix m n ℝ),
      (∀ j k : Fin p,
        R j (Q j (ySample k)) = gramSchmidtOrthogonalize μ (fun r s ↦ Q r (ySample s)) M j k) ∧
      MutuallyOrthogonalSignals μ (fun j k ↦ R j (Q j (ySample k))) ∧
      SatisfiesInterpolationCond μ xSample (fun j k ↦ R j (Q j (ySample k))) T := by
  obtain ⟨R, hR⟩ :=
    exists_operators_gramSchmidtOrthogonalize μ (v := fun r s ↦ Q r (ySample s)) hv M
  let T : Fin p → Matrix m n ℝ := fun j ↦
    let wjj := R j (Q j (ySample j))
    let Sjj := crossMoment μ wjj wjj
    crossMoment μ (xSample j) wjj * Sjj.pinv + A j * (1 - Sjj * Sjj.pinv)
  have horth_gs : MutuallyOrthogonalSignals μ
      (gramSchmidtOrthogonalize μ (fun r s ↦ Q r (ySample s)) M) :=
    mutuallyOrthogonalSignals_gramSchmidtOrthogonalize μ _ M
  have hw : MutuallyOrthogonalSignals μ (fun j k ↦ R j (Q j (ySample k))) := by
    rw [mutuallyOrthogonalSignals_iff]
    intro k i j hij
    rw [hR i k, hR j k]
    exact horth_gs k hij
  refine ⟨R, T, hR, hw, satisfiesInterpolationCond_of_pinv_param μ xSample _ hw A⟩

/-- Non-vacuity witness on the 4-outcome empirical probability space `empiricalMeasure 4` (`p = 2`):
exhibits zero-mean reference signals `xSample`, mutually orthogonal zero-mean signals `wjk` with
nonzero invertible `E_{w_0 w_0} = I₂` and nonzero singular `E_{w_1 w_1} = diag(1, 0)`
(`det = 0`), together with explicit Moore–Penrose gain matrices `T` satisfying
`SatisfiesInterpolationCond`. -/
theorem exists_nondegenerate_interpolationFilter_witness :
    ∃ (xSample : Fin 2 → Lp (EuclideanSpace ℝ (Fin 2)) 2 (empiricalMeasure 4))
      (wjk : Fin 2 → Fin 2 → Lp (EuclideanSpace ℝ (Fin 2)) 2 (empiricalMeasure 4))
      (T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k : Fin 2, HasZeroMean (empiricalMeasure 4) (xSample k)) ∧
      (∀ j k : Fin 2, HasZeroMean (empiricalMeasure 4) (wjk j k)) ∧
      MutuallyOrthogonalSignals (empiricalMeasure 4) wjk ∧
      crossMoment (empiricalMeasure 4) (wjk 0 0) (wjk 0 0) ≠ 0 ∧
      crossMoment (empiricalMeasure 4) (wjk 1 1) (wjk 1 1) ≠ 0 ∧
      (crossMoment (empiricalMeasure 4) (wjk 1 1) (wjk 1 1)).det = 0 ∧
      (∀ j : Fin 2, T j =
        crossMoment (empiricalMeasure 4) (xSample j) (wjk j j) *
          (crossMoment (empiricalMeasure 4) (wjk j j) (wjk j j)).pinv) ∧
      SatisfiesInterpolationCond (empiricalMeasure 4) xSample wjk T := by
  let μ₄ := empiricalMeasure 4
  let X₀ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i s ↦
    if i = 0 then (if s.val < 2 then 2 else -2)
    else (if s = 0 ∨ s = 2 then 1 else -1)
  let X₁ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i s ↦
    if i = 0 then (if s = 0 ∨ s = 3 then 3 else -3)
    else (if s = 0 ∨ s = 3 then -1 else 1)
  let Y₀ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i s ↦
    if i = 0 then (if s.val < 2 then 1 else -1)
    else (if s = 0 ∨ s = 2 then 1 else -1)
  let Y₁ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i s ↦
    if i = 0 then (if s = 0 ∨ s = 3 then 1 else -1) else 0
  let xSample : Fin 2 → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ₄ :=
    fun k ↦ if k = 0 then sampleSignalLp X₀ else sampleSignalLp X₁
  let wjk : Fin 2 → Fin 2 → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ₄ :=
    fun j _ ↦ if j = 0 then sampleSignalLp Y₀ else sampleSignalLp Y₁
  let T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦
    crossMoment μ₄ (xSample j) (wjk j j) * (crossMoment μ₄ (wjk j j) (wjk j j)).pinv
  have hmean_sample : ∀ M : Matrix (Fin 2) (Fin 4) ℝ,
      (∀ i : Fin 2, ∑ s : Fin 4, M i s = 0) → HasZeroMean μ₄ (sampleSignalLp M) := by
    intro M hsum
    rw [hasZeroMean_iff]
    ext i
    have hint : Integrable (fun s : Fin 4 ↦ sampleSignalLp M s) μ₄ :=
      MemLp.integrable one_le_two (Lp.memLp (sampleSignalLp M))
    have hcomm :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm hint
    change ∫ s : Fin 4, sampleSignalLp M s i ∂μ₄ = (∫ s : Fin 4, sampleSignalLp M s ∂μ₄) i at hcomm
    have hzero : (0 : EuclideanSpace ℝ (Fin 2)) i = 0 := rfl
    rw [hzero, ← hcomm]
    let f : Fin 4 → ℝ := fun s ↦ M i s
    have hcongr : ∫ s : Fin 4, sampleSignalLp M s i ∂μ₄ = ∫ s : Fin 4, f s ∂μ₄ := by
      refine integral_congr_ae ?_
      filter_upwards [sampleSignalLp_apply_ae M] with s hs
      rw [hs]
    rw [hcongr]
    dsimp only [μ₄]
    rw [empiricalMeasure_def, integral_smul_measure,
      integral_fintype (μ := Measure.count) Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_mul,
      ENNReal.toReal_inv, smul_eq_mul, f, hsum i, mul_zero]
  have hx_mean : ∀ k : Fin 2, HasZeroMean μ₄ (xSample k) := by
    intro k
    fin_cases k
    · refine hmean_sample X₀ fun i ↦ ?_
      fin_cases i <;> simp [X₀, Fin.sum_univ_four]
    · refine hmean_sample X₁ fun i ↦ ?_
      fin_cases i <;> simp [X₁, Fin.sum_univ_four]
  have hw_mean : ∀ j k : Fin 2, HasZeroMean μ₄ (wjk j k) := by
    intro j _
    fin_cases j
    · refine hmean_sample Y₀ fun i ↦ ?_
      fin_cases i <;> simp [Y₀, Fin.sum_univ_four]
    · refine hmean_sample Y₁ fun i ↦ ?_
      fin_cases i <;> simp [Y₁, Fin.sum_univ_four]
  have hEw01 : crossMoment μ₄ (sampleSignalLp Y₀) (sampleSignalLp Y₁) = 0 := by
    rw [crossMoment_sampleSignalLp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y₀, Y₁, Matrix.mul_apply, Fin.sum_univ_four]
  have hEw10 : crossMoment μ₄ (sampleSignalLp Y₁) (sampleSignalLp Y₀) = 0 := by
    rw [← Matrix.transpose_transpose (crossMoment μ₄ (sampleSignalLp Y₁) (sampleSignalLp Y₀)),
      crossMoment_transpose, hEw01, Matrix.transpose_zero]
  have horth : MutuallyOrthogonalSignals μ₄ wjk := by
    intro k i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simpa [wjk] using hEw01
    · simpa [wjk] using hEw10
    · exact False.elim (hij rfl)
  have hEw00 : crossMoment μ₄ (wjk 0 0) (wjk 0 0) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change crossMoment μ₄ (sampleSignalLp Y₀) (sampleSignalLp Y₀) = 1
    rw [crossMoment_sampleSignalLp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y₀, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hEw11 : crossMoment μ₄ (wjk 1 1) (wjk 1 1) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    change crossMoment μ₄ (sampleSignalLp Y₁) (sampleSignalLp Y₁) = _
    rw [crossMoment_sampleSignalLp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y₁, Matrix.mul_apply, Fin.sum_univ_four] ; norm_num
  refine ⟨xSample, wjk, T, hx_mean, hw_mean, horth, ?_, ?_, ?_, fun _ ↦ rfl,
    satisfiesInterpolationCond_of_pinv_zero μ₄ xSample wjk horth⟩
  · intro h
    have h00 := congrFun (congrFun (hEw00 ▸ h) 0) 0
    simp at h00
  · intro h
    have h00 := congrFun (congrFun (hEw11 ▸ h) 0) 0
    simp at h00
  · rw [Matrix.det_fin_two, hEw11]
    simp

end FilterDetermination

end Papers.arxiv_2111_02141
