module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Jiaxin Gao, Jin Zhang, Deyu
   Meng, Zhouchen Lin, "Investigating Bi-Level Optimization for Learning and Vision from a
   Unified Perspective: A Survey and Beyond", arXiv:2101.11517 (v3),
   https://arxiv.org/abs/2101.11517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2101_11517.ImplicitGrad

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Neumann-Series Inverse-Hessian Approximation for Implicit Bi-Level Gradients

Banach-space Neumann-series operator inversion and geometric hypergradient approximation bounds for
implicit gradient best-response methods, formalized under standard Lean axioms:

1. **Neumann partial sums and Horner recursion**: `neumannPartialSum` (`∑_{j=0}^i (id - T)^j`),
   additive step recursion `neumannPartialSum_succ`, and unrolled Horner recursion
   `neumannPartialSum_succ_eq_id_add_comp` matching `i`-step differentiation unrolling around a
   lower-level stationary point.
2. **Banach-algebra operator inversion and geometric tail bounds**: `neumannEquiv` inverting `T`
   whenever `‖id - T‖ < 1`, exact infinite-series identity `coe_neumannEquiv_symm`, operator-norm
   convergence `tendsto_neumannPartialSum`, and geometric truncation error bound
   `norm_inv_sub_neumannPartialSum_le`.
3. **Neumann implicit hypergradient convergence**: `neumannHypergrad`, explicit geometric error
   bound `norm_neumannHypergrad_sub_le`, and convergence `tendsto_neumannHypergrad` and
   `tendsto_neumannHypergrad_totalHypergrad` to `totalHypergrad`.

## Main declarations

- `Papers.«arxiv-2101.11517».neumannPartialSum`,
  `Papers.«arxiv-2101.11517».neumannPartialSum_succ_eq_id_add_comp`
- `Papers.«arxiv-2101.11517».neumannEquiv`,
  `Papers.«arxiv-2101.11517».coe_neumannEquiv_symm`,
  `Papers.«arxiv-2101.11517».tendsto_neumannPartialSum`,
  `Papers.«arxiv-2101.11517».norm_inv_sub_neumannPartialSum_le`
- `Papers.«arxiv-2101.11517».neumannHypergrad`,
  `Papers.«arxiv-2101.11517».norm_neumannHypergrad_sub_le`,
  `Papers.«arxiv-2101.11517».tendsto_neumannHypergrad`,
  `Papers.«arxiv-2101.11517».tendsto_neumannHypergrad_totalHypergrad`

## Source correspondence (`arXiv:2101.11517`, `Clean.tex`)

- Section VI, Implicit Gradient by Approximating Inverse (`Clean.tex` lines 1402–1413):
  `neumannPartialSum`, `neumannPartialSum_succ_eq_id_add_comp`, `neumannEquiv`,
  `coe_neumannEquiv_symm`, `tendsto_neumannPartialSum`, `norm_inv_sub_neumannPartialSum_le`,
  `neumannHypergrad`, `norm_neumannHypergrad_sub_le`, `tendsto_neumannHypergrad`,
  `tendsto_neumannHypergrad_totalHypergrad`.
-/

public section

namespace Papers.arxiv_2101_11517

open Filter
open scoped RealInnerProductSpace Topology BigOperators

/-! ### 1. Neumann Partial Sums and Unrolled Horner Recursion -/

section PartialSum

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Truncated Neumann series `∑_{j=0}^i (id - T)^j` of order `i` approximating `T⁻¹`. -/
noncomputable def neumannPartialSum (T : V →L[ℝ] V) (i : ℕ) : V →L[ℝ] V :=
  ∑ j ∈ Finset.range (i + 1), (ContinuousLinearMap.id ℝ V - T) ^ j

lemma neumannPartialSum_def (T : V →L[ℝ] V) (i : ℕ) :
    neumannPartialSum T i =
      ∑ j ∈ Finset.range (i + 1), (ContinuousLinearMap.id ℝ V - T) ^ j := by rfl

/-- Zeroth-order Neumann partial sum equals the identity operator. -/
@[simp]
lemma neumannPartialSum_zero (T : V →L[ℝ] V) :
    neumannPartialSum T 0 = ContinuousLinearMap.id ℝ V := by
  rw [neumannPartialSum_def, Finset.sum_range_one, pow_zero, ContinuousLinearMap.one_def]

/-- Additive step recursion for the Neumann partial sums. -/
lemma neumannPartialSum_succ (T : V →L[ℝ] V) (i : ℕ) :
    neumannPartialSum T (i + 1) =
      neumannPartialSum T i + (ContinuousLinearMap.id ℝ V - T) ^ (i + 1) := by
  rw [neumannPartialSum_def, Finset.sum_range_succ, neumannPartialSum_def]

/-- Unrolled Horner recursion `S_{i+1} = id + (id - T) ∘ S_i` for the Neumann partial sums,
matching `i`-step differentiation unrolling around a stationary point. -/
theorem neumannPartialSum_succ_eq_id_add_comp (T : V →L[ℝ] V) (i : ℕ) :
    neumannPartialSum T (i + 1) =
      ContinuousLinearMap.id ℝ V +
        (ContinuousLinearMap.id ℝ V - T).comp (neumannPartialSum T i) := by
  rw [neumannPartialSum_def, Finset.sum_range_succ', pow_zero, ContinuousLinearMap.one_def,
    add_comm]
  congr 1
  rw [neumannPartialSum_def, ← ContinuousLinearMap.mul_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _

end PartialSum

/-! ### 2. Banach-Space Operator Inversion and Geometric Truncation Bounds -/

section EquivAndConvergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Continuous linear equivalence inverting an operator `T : V →L[ℝ] V` whenever
`id - T` is a strict contraction (`‖id - T‖ < 1`), constructed via the Banach-algebra Neumann
unit `Units.oneSub (id - T)`. -/
noncomputable def neumannEquiv (T : V →L[ℝ] V)
    (hT : ‖ContinuousLinearMap.id ℝ V - T‖ < 1) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofUnit
    ((Units.oneSub (ContinuousLinearMap.id ℝ V - T) hT).copy T
      (by ext v; simp) _ rfl)

/-- The forward continuous linear map of `neumannEquiv T hT` is `T`. -/
@[simp]
lemma coe_neumannEquiv (T : V →L[ℝ] V) (hT : ‖ContinuousLinearMap.id ℝ V - T‖ < 1) :
    (neumannEquiv T hT : V →L[ℝ] V) = T := by
  ext v; rfl

@[simp]
lemma neumannEquiv_apply (T : V →L[ℝ] V) (hT : ‖ContinuousLinearMap.id ℝ V - T‖ < 1) (v : V) :
    neumannEquiv T hT v = T v := by rfl

/-- The inverse operator `(neumannEquiv T hT).symm` equals the infinite Neumann series
`∑' j : ℕ, (id - T) ^ j`. -/
theorem coe_neumannEquiv_symm (T : V →L[ℝ] V) (hT : ‖ContinuousLinearMap.id ℝ V - T‖ < 1) :
    ((neumannEquiv T hT).symm : V →L[ℝ] V) =
      ∑' j : ℕ, (ContinuousLinearMap.id ℝ V - T) ^ j := by
  ext v; rfl

/-- Operator-norm convergence of the Neumann partial sums `neumannPartialSum T i` to `T⁻¹` as
`i → ∞` whenever `‖id - T‖ < 1`. -/
theorem tendsto_neumannPartialSum (T : V →L[ℝ] V)
    (hT : ‖ContinuousLinearMap.id ℝ V - T‖ < 1) :
    Tendsto (neumannPartialSum T) atTop (𝓝 ((neumannEquiv T hT).symm : V →L[ℝ] V)) := by
  rw [coe_neumannEquiv_symm]
  have hsum := (summable_geometric_of_norm_lt_one hT).hasSum
  exact (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun i ↦
    (neumannPartialSum_def T i).symm

/-- Quantitative geometric truncation bound for the Neumann series: for `‖id - T‖ < 1`,
`‖T⁻¹ - ∑_{j=0}^i (id - T)^j‖ ≤ ‖id - T‖^(i + 1) / (1 - ‖id - T‖)`. -/
theorem norm_inv_sub_neumannPartialSum_le (T : V →L[ℝ] V)
    (hT : ‖ContinuousLinearMap.id ℝ V - T‖ < 1) (i : ℕ) :
    ‖((neumannEquiv T hT).symm : V →L[ℝ] V) - neumannPartialSum T i‖ ≤
      ‖ContinuousLinearMap.id ℝ V - T‖ ^ (i + 1) /
        (1 - ‖ContinuousLinearMap.id ℝ V - T‖) := by
  let A : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - T
  have hA : ‖A‖ < 1 := hT
  have hsumm : Summable (fun j : ℕ ↦ A ^ j) := summable_geometric_of_norm_lt_one hA
  have htail_eq :
      ((neumannEquiv T hT).symm : V →L[ℝ] V) - neumannPartialSum T i =
        ∑' k : ℕ, A ^ (k + (i + 1)) := by
    rw [coe_neumannEquiv_symm, neumannPartialSum_def]
    exact sub_eq_of_eq_add' (hsumm.sum_add_tsum_nat_add (i + 1)).symm
  have hgeom : Summable (fun k : ℕ ↦ ‖A‖ ^ k * ‖A‖ ^ (i + 1)) :=
    (summable_geometric_of_lt_one (norm_nonneg A) hA).mul_right (‖A‖ ^ (i + 1))
  have hterm_le : ∀ k : ℕ, ‖A ^ (k + (i + 1))‖ ≤ ‖A‖ ^ k * ‖A‖ ^ (i + 1) := fun k ↦ by
    rw [← pow_add]
    exact norm_pow_le' A (Nat.add_pos_right k (Nat.succ_pos i))
  have hnorm_summ : Summable (fun k : ℕ ↦ ‖A ^ (k + (i + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  rw [htail_eq]
  calc
    ‖∑' k : ℕ, A ^ (k + (i + 1))‖
      ≤ ∑' k : ℕ, ‖A ^ (k + (i + 1))‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' k : ℕ, (‖A‖ ^ k * ‖A‖ ^ (i + 1)) := hnorm_summ.tsum_le_tsum hterm_le hgeom
    _ = (∑' k : ℕ, ‖A‖ ^ k) * ‖A‖ ^ (i + 1) := tsum_mul_right
    _ = (1 - ‖A‖)⁻¹ * ‖A‖ ^ (i + 1) := by rw [tsum_geometric_of_lt_one (norm_nonneg A) hA]
    _ = ‖A‖ ^ (i + 1) / (1 - ‖A‖) := by rw [div_eq_inv_mul, mul_comm]

end EquivAndConvergence

/-! ### 3. Neumann Implicit Hypergradient Approximation and Convergence -/

section HypergradApproximation

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Approximate implicit total hypergradient obtained by replacing the exact inverse Hessian
`(hessYY f x y)⁻¹` with its `i`-th Neumann partial sum `neumannPartialSum (hessYY f x y) i`. -/
noncomputable def neumannHypergrad (F f : U → V → ℝ) (i : ℕ) (x : U) (y : V) : U :=
  implicitTotalHypergrad F f (neumannPartialSum (hessYY f x y) i) x y

lemma neumannHypergrad_def (F f : U → V → ℝ) (i : ℕ) (x : U) (y : V) :
    neumannHypergrad F f i x y =
      implicitTotalHypergrad F f (neumannPartialSum (hessYY f x y) i) x y := by rfl

@[simp]
lemma neumannHypergrad_apply (F f : U → V → ℝ) (i : ℕ) (x : U) (y : V) :
    neumannHypergrad F f i x y =
      partialGradX F x y -
        (hessYX f x y).adjoint (neumannPartialSum (hessYY f x y) i (partialGradY F x y)) := by
  rw [neumannHypergrad_def, implicitTotalHypergrad_apply]

/-- Geometric approximation error bound for the `i`-step Neumann hypergradient estimator relative
to the exact implicit total hypergradient when `‖id - hessYY f x y‖ < 1`. -/
theorem norm_neumannHypergrad_sub_le (F f : U → V → ℝ) {x : U} {y : V}
    (hT : ‖ContinuousLinearMap.id ℝ V - hessYY f x y‖ < 1) (i : ℕ) :
    ‖neumannHypergrad F f i x y -
        implicitTotalHypergrad F f
          ((neumannEquiv (hessYY f x y) hT).symm : V →L[ℝ] V) x y‖ ≤
      ‖hessYX f x y‖ *
        (‖ContinuousLinearMap.id ℝ V - hessYY f x y‖ ^ (i + 1) /
          (1 - ‖ContinuousLinearMap.id ℝ V - hessYY f x y‖)) *
        ‖partialGradY F x y‖ := by
  let Hinv : V →L[ℝ] V := (neumannEquiv (hessYY f x y) hT).symm
  let S : V →L[ℝ] V := neumannPartialSum (hessYY f x y) i
  have hdiff :
      neumannHypergrad F f i x y - implicitTotalHypergrad F f Hinv x y =
        (hessYX f x y).adjoint ((Hinv - S) (partialGradY F x y)) := by
    rw [neumannHypergrad_apply, implicitTotalHypergrad_apply, sub_apply, map_sub]
    abel
  rw [hdiff]
  calc
    ‖(hessYX f x y).adjoint ((Hinv - S) (partialGradY F x y))‖
      ≤ ‖(hessYX f x y).adjoint‖ * ‖(Hinv - S) (partialGradY F x y)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖hessYX f x y‖ * ‖(Hinv - S) (partialGradY F x y)‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖hessYX f x y‖ * (‖Hinv - S‖ * ‖partialGradY F x y‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖hessYX f x y‖ * ‖Hinv - S‖ * ‖partialGradY F x y‖ := by ring
    _ ≤ ‖hessYX f x y‖ *
          (‖ContinuousLinearMap.id ℝ V - hessYY f x y‖ ^ (i + 1) /
            (1 - ‖ContinuousLinearMap.id ℝ V - hessYY f x y‖)) *
          ‖partialGradY F x y‖ := by
        gcongr
        exact norm_inv_sub_neumannPartialSum_le (hessYY f x y) hT i

/-- Convergence of the `i`-step Neumann hypergradient `neumannHypergrad F f i x y` to the exact
implicit total hypergradient as `i → ∞` whenever `‖id - hessYY f x y‖ < 1`. -/
theorem tendsto_neumannHypergrad (F f : U → V → ℝ) {x : U} {y : V}
    (hT : ‖ContinuousLinearMap.id ℝ V - hessYY f x y‖ < 1) :
    Tendsto (fun i ↦ neumannHypergrad F f i x y) atTop
      (𝓝 (implicitTotalHypergrad F f
        ((neumannEquiv (hessYY f x y) hT).symm : V →L[ℝ] V) x y)) := by
  have hS := tendsto_neumannPartialSum (hessYY f x y) hT
  have happ : Tendsto (fun i ↦ neumannPartialSum (hessYY f x y) i (partialGradY F x y)) atTop
      (𝓝 (((neumannEquiv (hessYY f x y) hT).symm : V →L[ℝ] V) (partialGradY F x y))) :=
    ((ContinuousLinearMap.apply ℝ V (partialGradY F x y)).continuous.tendsto _).comp hS
  have hadj : Tendsto
      (fun i ↦ (hessYX f x y).adjoint (neumannPartialSum (hessYY f x y) i (partialGradY F x y)))
      atTop
      (𝓝 ((hessYX f x y).adjoint
        (((neumannEquiv (hessYY f x y) hT).symm : V →L[ℝ] V) (partialGradY F x y)))) :=
    ((hessYX f x y).adjoint.continuous.tendsto _).comp happ
  rw [implicitTotalHypergrad_apply]
  exact (tendsto_const_nhds.sub hadj).congr fun i ↦ (neumannHypergrad_apply F f i x y).symm

/-- Under local lower-level stationarity and strict contractivity
`‖id - hessYY f x (yStar x)‖ < 1`, the `i`-step Neumann hypergradients converge directly to
`totalHypergrad F yStar x` as `i → ∞`. -/
theorem tendsto_neumannHypergrad_totalHypergrad (F : U → V → ℝ) {f : U → V → ℝ}
    {yStar : U → V} {x : U}
    (hstat : ∀ᶠ x' in 𝓝 x, partialGradY f x' (yStar x') = 0)
    (hf : DifferentiableAt ℝ (Function.uncurry (partialGradY f)) (x, yStar x))
    (hy : DifferentiableAt ℝ yStar x)
    (hf_symm : ContDiffAt ℝ 2 (fun y' ↦ f x y') (yStar x))
    (hT : ‖ContinuousLinearMap.id ℝ V - hessYY f x (yStar x)‖ < 1) :
    Tendsto (fun i ↦ neumannHypergrad F f i x (yStar x)) atTop
      (𝓝 (totalHypergrad F yStar x)) := by
  rw [totalHypergrad_eq_implicitTotalHypergrad F hstat hf hy hf_symm
    (coe_neumannEquiv (hessYY f x (yStar x)) hT)]
  exact tendsto_neumannHypergrad F f hT

end HypergradApproximation

end Papers.arxiv_2101_11517
