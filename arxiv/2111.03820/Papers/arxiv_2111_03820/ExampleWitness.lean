module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, Lihua Xie, "Distributed stochastic proximal algorithm with random reshuffling for
   non-smooth finite-sum optimization", arXiv:2111.03820, https://arxiv.org/abs/2111.03820.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Optimization.SparseSphere.Basic
public import Papers.arxiv_2111_03820.Defs
public import Papers.arxiv_2111_03820.NetworkConsensus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Intended-Domain Non-Vacuity Witness for DPG-RR (`arXiv:2111.03820v2`)

Formalizes **Example 1** (distributed binary logistic regression with cross-entropy loss) and the
`ℓ₁`-regularized composite problem `\eqref{black_box}` of Xia Jiang, Xianlin Zeng, Jian Sun, Jie
Chen, and Lihua Xie, *Distributed stochastic proximal algorithm with random reshuffling for
non-smooth finite-sum optimization* (`arXiv:2111.03820v2`), coupled with a genuinely time-varying
`3`-agent communication network (`Matrix.lazyPeriodicFinThree`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_03820.softplus_deriv_mem_Ioo`,
  `Papers.arxiv_2111_03820.hasDerivAt_sigmoid`,
  `Papers.arxiv_2111_03820.sigmoid_deriv_bounds`,
  `Papers.arxiv_2111_03820.lipschitz_sigmoid`, `Papers.arxiv_2111_03820.softplus_add_neg_ge`:
  logistic sigmoid smoothness and symmetric lower bound for `Real.softplus`.
* `Papers.arxiv_2111_03820.convexOn_l1Norm`,
  `Papers.arxiv_2111_03820.not_differentiableAt_l1Norm_zero`,
  `Papers.arxiv_2111_03820.norm_le_of_mem_subdiff_l1Norm`:
  convexity, genuine non-smoothness at `0`, and `√d` subgradient norm bound for
  `EuclideanSpace.l1Norm`.
* `Papers.arxiv_2111_03820.example1Problem`,
  `Papers.arxiv_2111_03820.example1Problem_component_convex`,
  `Papers.arxiv_2111_03820.example1Problem_sampleAvgFun_convex`,
  `Papers.arxiv_2111_03820.assumption1_example1Problem`:
  concrete heterogeneous `3`-agent, `2`-sample, `2`-dimensional logistic + `ℓ₁` problem
  satisfying every clause of `Assumption1`.
* `Papers.arxiv_2111_03820.example1Network`,
  `Papers.arxiv_2111_03820.assumption2_example1Network`,
  `Papers.arxiv_2111_03820.example1Network_not_static`,
  `Papers.arxiv_2111_03820.example1_intended_domain_witness`:
  genuinely time-varying `3`-agent doubly stochastic network satisfying `Assumption2`
  with period `B = 2` and weight bound `η = 1 / 2`, and joint intended-domain instantiation.

## Source correspondence

Read against `TNNLS-2021-P-19414.R1.tex` (`arXiv:2111.03820v2`):

* `Example 1` (L537–538): distributed binary logistic regression with `Real.softplus` cross-entropy
  loss (`example1Feature`, `example1Label`, `example1Problem`).
* Section V `\eqref{black_box}` (L926–930): `ℓ₁`-regularized logistic regression
  (`EuclideanSpace.l1Norm`) over a periodically time-varying multi-agent graph (`example1Network`,
  `assumption1_example1Problem`, `assumption2_example1Network`, `example1_intended_domain_witness`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_03820

open Filter Set Topology
open scoped BigOperators Matrix RealInnerProductSpace Gradient

/-! ### 1. Softplus / cross-entropy loss function -/

section Softplus

/-- The derivative `exp u / (1 + exp u)` of `Real.softplus` lies strictly in `(0, 1)`. -/
theorem softplus_deriv_mem_Ioo (u : ℝ) :
    Real.exp u / (1 + Real.exp u) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Derivative of the logistic sigmoid `t ↦ exp t / (1 + exp t)`. -/
theorem hasDerivAt_sigmoid (u : ℝ) :
    HasDerivAt (fun t ↦ Real.exp t / (1 + Real.exp t))
      (Real.exp u / (1 + Real.exp u) ^ 2) u := by
  have hden : HasDerivAt (fun t ↦ 1 + Real.exp t) (Real.exp u) u := by
    simpa using (Real.hasDerivAt_exp u).const_add (1 : ℝ)
  exact ((Real.hasDerivAt_exp u).div hden (by positivity)).congr_deriv (by ring)

/-- The derivative `exp u / (1 + exp u)^2` of the sigmoid lies in `(0, 1 / 4]`. -/
theorem sigmoid_deriv_bounds (u : ℝ) :
    0 < Real.exp u / (1 + Real.exp u) ^ 2 ∧ Real.exp u / (1 + Real.exp u) ^ 2 ≤ 1 / 4 :=
  ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (1 - Real.exp u)])⟩

/-- Global `(1 / 4)`-Lipschitz continuity of the logistic sigmoid. -/
theorem lipschitz_sigmoid (u v : ℝ) :
    |Real.exp u / (1 + Real.exp u) - Real.exp v / (1 + Real.exp v)| ≤ (1 / 4) * |u - v| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ Real.exp t / (1 + Real.exp t))
    (f' := fun t ↦ Real.exp t / (1 + Real.exp t) ^ 2)
    (s := Set.univ) (C := 1 / 4)
    (fun t _ ↦ (hasDerivAt_sigmoid t).hasDerivWithinAt)
    (fun t _ ↦ by obtain ⟨hp, hle⟩ := sigmoid_deriv_bounds t; rwa [Real.norm_of_nonneg hp.le])
    convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa only [Real.norm_eq_abs] using h

/-- Symmetric lower bound `2 * ln 2 ≤ Real.softplus u + Real.softplus (-u)` attained at `u = 0`. -/
theorem softplus_add_neg_ge (u : ℝ) :
    2 * Real.log 2 ≤ Real.softplus u + Real.softplus (-u) := by
  rw [Real.softplus_def, Real.softplus_def, ← Real.log_mul (by positivity) (by positivity)]
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfour : (4 : ℝ) ≤ (1 + Real.exp u) * (1 + Real.exp (-u)) := by
    have hsq : 0 ≤ Real.exp (-u) * (Real.exp u - 1) ^ 2 := by positivity
    nlinarith
  have hlog4 : 2 * Real.log 2 = Real.log 4 := by
    have h := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at h; linarith
  exact hlog4 ▸ Real.log_le_log (by norm_num) hfour

end Softplus

/-! ### 2. The non-smooth `ℓ₁` regularizer and its subdifferential -/

section L1Regularizer

/-- Global convexity of `EuclideanSpace.l1Norm` on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_l1Norm {d : ℕ} :
    ConvexOn ℝ Set.univ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc EuclideanSpace.l1Norm (a • x + b • y)
      ≤ EuclideanSpace.l1Norm (a • x) + EuclideanSpace.l1Norm (b • y) :=
        EuclideanSpace.l1Norm_add_le _ _
    _ = a * EuclideanSpace.l1Norm x + b * EuclideanSpace.l1Norm y := by
        rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul, abs_of_nonneg ha,
          abs_of_nonneg hb]

/-- `EuclideanSpace.l1Norm` is genuinely non-smooth (not Fréchet differentiable at `0`) whenever
`1 ≤ d`. -/
theorem not_differentiableAt_l1Norm_zero {d : ℕ} (hd : 1 ≤ d) :
    ¬ DifferentiableAt ℝ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin d) → ℝ) 0 := by
  intro hdiff
  set L := fderiv ℝ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin d) → ℝ) 0
  let k₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hev := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff.hasFDerivAt).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hl1_smul : ∀ t : ℝ, EuclideanSpace.l1Norm (t • e₀) = |t| := fun t ↦ by
    simp [e₀]
  have hmem : ∀ s : ℝ, |s| = δ / 2 → s • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ :=
    fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hs, he₀_norm, mul_one]
      linarith
  have hpos := hball (hmem (δ / 2) (abs_of_pos (half_pos hδ)))
  have hneg := hball (hmem (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]))
  simp only [Set.mem_ofPred_eq, zero_add, EuclideanSpace.l1Norm_zero, sub_zero, hl1_smul,
    map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_neg,
    abs_of_pos (half_pos hδ), neg_mul] at hpos hneg
  have htri := abs_add_le (δ / 2 - δ / 2 * L e₀) (δ / 2 - -(δ / 2 * L e₀))
  have hsum : (δ / 2 - δ / 2 * L e₀) + (δ / 2 - -(δ / 2 * L e₀)) = δ := by ring
  rw [hsum, abs_of_pos hδ] at htri
  linarith

/-- Every subgradient `z ∈ ∂(‖·‖₁)(x)` satisfies `‖z‖ ≤ √d` (since `|z_k| ≤ 1` coordinatewise). -/
theorem norm_le_of_mem_subdiff_l1Norm {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun y ↦ (EuclideanSpace.l1Norm y : EReal)) x) :
    ‖z‖ ≤ Real.sqrt d := by
  have hsub := mem_subdiff_real_iff.mp hz
  have hcoord : ∀ k : Fin d, |z k| ≤ 1 := fun k ↦ by
    have hdiff_single : ∀ s : ℝ,
        EuclideanSpace.l1Norm (x + EuclideanSpace.single k s) - EuclideanSpace.l1Norm x ≤ |s| :=
      fun s ↦ by
        linarith [EuclideanSpace.l1Norm_add_le x (EuclideanSpace.single k s),
          EuclideanSpace.l1Norm_single k s]
    have hpos : z k ≤ 1 := by
      have h1 := hsub (x + EuclideanSpace.single k 1)
      rw [add_sub_cancel_left, EuclideanSpace.inner_single_right] at h1
      have h2 := hdiff_single 1
      simp only [conj_trivial, one_mul, abs_one] at h1 h2; linarith
    have hneg : -1 ≤ z k := by
      have h1 := hsub (x + EuclideanSpace.single k (-1))
      rw [add_sub_cancel_left, EuclideanSpace.inner_single_right] at h1
      have h2 := hdiff_single (-1)
      simp only [conj_trivial, neg_one_mul, abs_neg, abs_one] at h1 h2; linarith
    exact abs_le.mpr ⟨hneg, hpos⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ k : Fin d, ‖z k‖ ^ 2
      ≤ ∑ _k : Fin d, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        rw [Real.norm_eq_abs]; nlinarith [hcoord k, abs_nonneg (z k)]
    _ = (d : ℝ) := by simp

end L1Regularizer

/-! ### 3. Concrete heterogeneous distributed logistic regression + `ℓ₁` problem -/

section Example1Problem

private lemma convexOn_univ_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ by
    simpa [smul_eq_mul] using (hf i hi).2 trivial trivial ha hb hab

private lemma hasGradientAt_softplus_linear {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ Real.softplus (-l * ⟪a, y⟫))
      (((Real.exp (-l * ⟪a, x⟫) / (1 + Real.exp (-l * ⟪a, x⟫))) * (-l)) • a) x := by
  let v : EuclideanSpace ℝ (Fin d) := (-l) • a
  have hlin : HasFDerivAt (fun y ↦ -l * ⟪a, y⟫) (innerSL ℝ v) x :=
    ((innerSL ℝ v).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [v, innerSL_apply_apply])
  have hcomp := (Real.hasDerivAt_softplus (-l * ⟪a, x⟫)).comp_hasFDerivAt x hlin
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext y
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul, v]
  ring

private lemma gradient_softplus_linear {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ Real.softplus (-l * ⟪a, y⟫)) x =
      ((Real.exp (-l * ⟪a, x⟫) / (1 + Real.exp (-l * ⟪a, x⟫))) * (-l)) • a :=
  (hasGradientAt_softplus_linear a l x).gradient

/-- Heterogeneous local feature vectors `a_j ∈ ℝ^2` for `3` agents (`‖a_0‖ = ‖a_1‖ = 1`,
`‖a_2‖ = √2`). -/
noncomputable def example1Feature : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]

/-- Definitional formula for `example1Feature`. -/
theorem example1Feature_def :
    example1Feature =
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]] := by rfl

/-- Binary classification labels `l_0 = 1`, `l_1 = -1`. -/
def example1Label : Fin 2 → ℝ := ![1, -1]

/-- Definitional formula for `example1Label`. -/
theorem example1Label_def : example1Label = ![1, -1] := by rfl

private lemma abs_example1Label (i : Fin 2) : |example1Label i| = 1 := by
  fin_cases i <;> norm_num [example1Label_def]

private lemma norm_sq_example1Feature_le (j : Fin 3) : ‖example1Feature j‖ ^ 2 ≤ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; fin_cases j <;> norm_num [example1Feature_def, Fin.sum_univ_two]

private lemma norm_example1Feature_lt_two (j : Fin 3) : ‖example1Feature j‖ < 2 := by
  have hsq : ‖example1Feature j‖ ^ 2 < 2 ^ 2 := by linarith [norm_sq_example1Feature_le j]
  nlinarith [norm_nonneg (example1Feature j)]

/-- Concrete `3`-agent, `2`-sample, `2`-dimensional distributed logistic regression problem with
`ℓ₁` regularizer. -/
noncomputable def example1Problem : FiniteSumProblem 3 2 2 where
  fLoc j i x := Real.softplus (-example1Label i * ⟪example1Feature j, x⟫)
  φ := EuclideanSpace.l1Norm
  L := 1
  Gφ := 2
  Gf := 2
  FStar := 2 * Real.log 2
  xStar := 0

/-- Definitional formula for `example1Problem`. -/
theorem example1Problem_def : example1Problem =
    { fLoc := fun j i x ↦ Real.softplus (-example1Label i * ⟪example1Feature j, x⟫)
      φ := EuclideanSpace.l1Norm, L := 1, Gφ := 2, Gf := 2
      FStar := 2 * Real.log 2, xStar := 0 } := by rfl

/-- Every local loss `example1Problem.fLoc j i` is globally convex on `ℝ^2`. -/
theorem example1Problem_component_convex (j : Fin 3) (i : Fin 2) :
    ConvexOn ℝ Set.univ (example1Problem.fLoc j i) := by
  let Lmap := (innerSL ℝ ((-example1Label i) • example1Feature j)).toLinearMap
  exact (Real.convexOn_softplus.comp_linearMap Lmap).congr fun x _ ↦ by
    simp [example1Problem_def, Lmap]

/-- Every sample-averaged component `example1Problem.sampleAvgFun i` is convex on `ℝ^2`. -/
theorem example1Problem_sampleAvgFun_convex (i : Fin 2) :
    ConvexOn ℝ Set.univ (example1Problem.sampleAvgFun i) := by
  have hsum := convexOn_univ_sum Finset.univ fun j _ ↦ example1Problem_component_convex j i
  exact (hsum.smul (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)).congr fun x _ ↦ by
    simp [FiniteSumProblem.sampleAvgFun_def, smul_eq_mul]

/-- Exact optimal value `F(x_*) = 2 * ln 2 = F_*` at `x_* = 0`. -/
theorem example1Problem_objective_xStar :
    example1Problem.objective example1Problem.xStar = example1Problem.FStar := by
  rw [FiniteSumProblem.objective_def, FiniteSumProblem.globalSmooth_def]
  simp only [example1Problem_def, inner_zero_right, mul_zero, Real.softplus_zero,
    EuclideanSpace.l1Norm_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- The regularizer `example1Problem.φ = EuclideanSpace.l1Norm` is genuinely non-smooth at `0`. -/
theorem not_differentiableAt_example1Problem_phi_zero :
    ¬ DifferentiableAt ℝ example1Problem.φ 0 := by
  rw [example1Problem_def]; exact not_differentiableAt_l1Norm_zero (by norm_num)

/-- Genuine agent data heterogeneity: agents `0` and `1` have distinct local loss functions. -/
theorem example1Problem_heterogeneous :
    example1Problem.fLoc 0 0 ≠ example1Problem.fLoc 1 0 := by
  intro h
  have hx := congrFun h (EuclideanSpace.single 0 1)
  have h0 : ⟪example1Feature 0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = 1 := by
    rw [EuclideanSpace.inner_single_right]; norm_num [example1Feature_def]
  have h1 : ⟪example1Feature 1, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_right]; norm_num [example1Feature_def]
  simp only [example1Problem_def, example1Label_def, Matrix.cons_val_zero, h0, h1, mul_one,
    mul_zero, Real.softplus_zero] at hx
  rw [Real.softplus_def] at hx
  linarith [Real.log_lt_log (by positivity)
    (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)] : 1 + Real.exp (-1) < 2)]

/-- `example1Problem` satisfies every clause of `Assumption1`. -/
theorem assumption1_example1Problem : Assumption1 example1Problem := by
  have hlow : ∀ x, example1Problem.FStar ≤ example1Problem.objective x := fun x ↦ by
    rw [FiniteSumProblem.objective_def, FiniteSumProblem.globalSmooth_def]
    have hj : ∀ j : Fin 3, 2 * Real.log 2 ≤ ∑ i : Fin 2, example1Problem.fLoc j i x := fun j ↦ by
      rw [Fin.sum_univ_two]
      simp only [example1Problem_def, example1Label_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_neg, one_mul, neg_one_mul]
      linarith [softplus_add_neg_ge ⟪example1Feature j, x⟫]
    have hsum : 3 * (2 * Real.log 2) ≤ ∑ j : Fin 3, ∑ i : Fin 2, example1Problem.fLoc j i x :=
      (by simp [Finset.sum_const, nsmul_eq_mul] :
        3 * (2 * Real.log 2) = ∑ _j : Fin 3, (2 * Real.log 2)).trans_le
        (Finset.sum_le_sum fun j _ ↦ hj j)
    have hφ : 0 ≤ example1Problem.φ x := EuclideanSpace.l1Norm_nonneg x
    change 2 * Real.log 2 ≤ _; linarith
  refine ⟨by norm_num, by norm_num,
    (convexOn_univ_sum Finset.univ fun i _ ↦ example1Problem_sampleAvgFun_convex i).congr
      fun x _ ↦ (example1Problem.globalSmooth_eq_sum_sampleAvgFun x).symm,
    convexOn_l1Norm, by norm_num [example1Problem_def], fun j i ↦ ?_, fun x z hz ↦ ?_,
    fun j i x ↦ ?_, hlow, fun x _ ↦ example1Problem_objective_xStar ▸ hlow x⟩
  · have hf : example1Problem.fLoc j i =
        fun z ↦ Real.softplus (-example1Label i * ⟪example1Feature j, z⟫) := rfl
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num [example1Problem_def], fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf, gradient_softplus_linear]
      refine (hasGradientAt_softplus_linear (example1Feature j) (example1Label i)
        x).hasFDerivAt.congr_fderiv ?_
      ext v; simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    · set ux := -example1Label i * ⟪example1Feature j, x⟫
      set uy := -example1Label i * ⟪example1Feature j, y⟫
      rw [hf, gradient_softplus_linear, gradient_softplus_linear, ← sub_smul, norm_smul,
        Real.norm_eq_abs, show Real.exp ux / (1 + Real.exp ux) * (-example1Label i) -
            Real.exp uy / (1 + Real.exp uy) * (-example1Label i) =
          (-example1Label i) * (Real.exp ux / (1 + Real.exp ux) -
            Real.exp uy / (1 + Real.exp uy)) by ring,
        abs_mul, abs_neg, abs_example1Label i, one_mul]
      have hdiff : |ux - uy| ≤ ‖example1Feature j‖ * ‖x - y‖ := by
        rw [show ux - uy = (-example1Label i) * ⟪example1Feature j, x - y⟫ by
          dsimp [ux, uy]; rw [inner_sub_right]; ring,
          abs_mul, abs_neg, abs_example1Label i, one_mul]
        exact abs_real_inner_le_norm (example1Feature j) (x - y)
      calc |Real.exp ux / (1 + Real.exp ux) - Real.exp uy / (1 + Real.exp uy)| *
              ‖example1Feature j‖
          ≤ ((1 / 4) * (‖example1Feature j‖ * ‖x - y‖)) * ‖example1Feature j‖ :=
            mul_le_mul_of_nonneg_right
              ((lipschitz_sigmoid ux uy).trans (mul_le_mul_of_nonneg_left hdiff (by norm_num)))
              (norm_nonneg _)
        _ = ((1 / 4) * ‖example1Feature j‖ ^ 2) * ‖x - y‖ := by ring
        _ ≤ example1Problem.L * ‖x - y‖ := by
            rw [show example1Problem.L = 1 by rfl]
            exact mul_le_mul_of_nonneg_right
              (by linarith [norm_sq_example1Feature_le j]) (norm_nonneg _)
  · rw [example1Problem_def] at hz ⊢
    have hsqrt : Real.sqrt ((2 : ℕ) : ℝ) < 2 := by
      rw [Nat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
    exact (norm_le_of_mem_subdiff_l1Norm hz).trans_lt hsqrt
  · have hf : example1Problem.fLoc j i =
        fun z ↦ Real.softplus (-example1Label i * ⟪example1Feature j, z⟫) := rfl
    set ux := -example1Label i * ⟪example1Feature j, x⟫
    rw [hf, gradient_softplus_linear, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_example1Label i, mul_one]
    obtain ⟨hs0, hs1⟩ := softplus_deriv_mem_Ioo ux
    rw [abs_of_pos hs0, show example1Problem.Gf = 2 by rfl]
    exact (mul_le_mul_of_nonneg_right hs1.le (norm_nonneg _)).trans_lt
      (by simpa using norm_example1Feature_lt_two j)

end Example1Problem

/-! ### 4. Genuinely time-varying `3`-agent network and joint witness -/

section Example1Network

private lemma lazyPeriodicFinThree_add_two (t : ℕ) :
    Matrix.lazyPeriodicFinThree (t + 2) = Matrix.lazyPeriodicFinThree t := by
  simp [Matrix.lazyPeriodicFinThree_def, Nat.even_add]

/-- Genuinely time-varying `3`-agent communication network built from
`Matrix.lazyPeriodicFinThree` with connectivity period `B = 2` and weight bound `η = 1 / 2`. -/
noncomputable def example1Network : TimeVaryingNetwork 3 :=
  { adj := Matrix.lazyPeriodicFinThree, B := 2, η := 1 / 2 }

/-- Definitional formula for `example1Network`. -/
theorem example1Network_def :
    example1Network = { adj := Matrix.lazyPeriodicFinThree, B := 2, η := 1 / 2 } := by rfl

/-- Genuine time variation: `example1Network.adj 0 ≠ example1Network.adj 1`. -/
theorem example1Network_not_static : example1Network.adj 0 ≠ example1Network.adj 1 := by
  intro h; have h00 := congrArg (fun M ↦ M 0 0) h
  norm_num [example1Network_def, Matrix.lazyPeriodicFinThree_def] at h00

/-- `example1Network` satisfies `Assumption2`. -/
theorem assumption2_example1Network : Assumption2 example1Network := by
  obtain ⟨hds, hdiag, hpos, hconn, -⟩ := Matrix.lazyPeriodicFinThree_properties (E := ℝ)
  refine ⟨hds, by norm_num [example1Network_def], by norm_num [example1Network_def], hdiag, hpos,
    by norm_num [example1Network_def], fun k ↦ ?_⟩
  refine (hconn.isStronglyConnected (k + 1)).mono fun u v huv ↦ ?_
  simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc, example1Network_def,
    Finset.mem_range] at huv ⊢
  obtain ⟨l, ⟨hl1, hl2⟩, hlpos⟩ := huv
  interval_cases l
  · refine ⟨0, by norm_num, ?_⟩
    rwa [show k + 1 + 1 = k + 2 by omega, lazyPeriodicFinThree_add_two k] at hlpos
  · exact ⟨1, by norm_num, by rwa [lazyPeriodicFinThree_add_two (k + 1)] at hlpos⟩

/-- Joint intended-domain non-vacuity theorem: `(example1Problem, example1Network)`
simultaneously satisfies `Assumption1` and `Assumption2` with genuinely non-smooth `φ`,
heterogeneous agent costs, genuinely time-varying `2`-periodic communication graphs, and
strict consensus contraction constants `4 < Γ` and `Ξ ∈ (0, 1)`. -/
theorem example1_intended_domain_witness :
    Assumption1 example1Problem ∧
      Assumption2 example1Network ∧
      example1Problem.objective example1Problem.xStar = example1Problem.FStar ∧
      ¬ DifferentiableAt ℝ example1Problem.φ 0 ∧
      example1Problem.fLoc 0 0 ≠ example1Problem.fLoc 1 0 ∧
      example1Network.adj 0 ≠ example1Network.adj 1 ∧
      4 < netGamma 3 example1Network ∧
      0 < netXi 3 example1Network ∧
      netXi 3 example1Network < 1 :=
  ⟨assumption1_example1Problem, assumption2_example1Network, example1Problem_objective_xStar,
    not_differentiableAt_example1Problem_phi_zero, example1Problem_heterogeneous,
    example1Network_not_static, four_lt_netGamma (by norm_num) assumption2_example1Network,
    netXi_pos (by norm_num) assumption2_example1Network,
    netXi_lt_one (by norm_num) assumption2_example1Network⟩

end Example1Network

end Papers.arxiv_2111_03820
