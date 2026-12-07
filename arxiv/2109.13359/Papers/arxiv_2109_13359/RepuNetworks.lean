module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Fumin Zhang, and Xiaojing Ye,
"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation",
arXiv:2109.13359 (v2), https://arxiv.org/abs/2109.13359. Original paper copyright (c) 2021
Nathan Gaby, Fumin Zhang, and Xiaojing Ye, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2109_13359/README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Conv2D
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2109_13359.Architecture

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# RePU Networks, Bounded-Weight Polynomial Synthesis, `C^{1,1}` Bounds, and Parallel Addition

This module develops the RePU neural network infrastructure for Section III-C of Gaby, Zhang, and
Ye, *"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation"*
(`arXiv:2109.13359v2`) on canonical `NeuralNetwork.repu 2` and `NeuralNetwork.ANNChain` carriers
under standard Lean axioms:

1. **Quadratic RePU activation `repu2`**: `repu2 x = NeuralNetwork.repu 2 x = (max x 0) ^ 2`,
   polarization identities (`repu2_id_formula`, `repu2_mul_formula`), and `C^1` smoothness of RePU
   and all scalar RePU network realizations (`contDiff_repu2`, `contDiff_annScalarRealize_repu2`).
2. **Bounded parameter space `Θ = [-1, 1]^m` and exact polynomial synthesis**: `boundedParamSet`,
   `affineLayerToParams`, `annChainToParams`, `toBoundedChain`, `mvPolyRepuChain`,
   `exists_bounded_repu_annChain_eq_mvPolynomial`, and zero-parameter vanishing.
3. **Uniform `C^{1,1}` bounds over `boundedParamSet`**: uniform value, derivative, and
   Lipschitz-gradient bounds (`exists_uniform_fderiv_bounds_bounded_repu2`,
   `exists_uniform_fderiv_bounds_annScalarRealize_repu2`).
4. **Shape equivalence and bounded parallel addition**: `HasHalfBoundedLastLayer`, `SameArch`,
   `parallelAddSameLen`, and `parallelAddBounded`.

## Source correspondence

From `lyapunov_net.tex`:
- Section III-C preamble (line 335): `repu2`, `hasDerivAt_repu2`, `contDiff_repu2`,
  `contDiff_annScalarRealize_repu2`.
- Section III-C, bounded parameter space `\Theta = [-1, 1]^m` (lines 425–443): `boundedParamSet`,
  `toBoundedChain`, `mvPolyRepuChain`, `exists_bounded_repu_annChain_eq_mvPolynomial`.
- Section III-C, Theorem 1 support (lines 443–495): `exists_uniform_fderiv_bounds_bounded_repu2`,
  `exists_uniform_fderiv_bounds_annScalarRealize_repu2`, `HasHalfBoundedLastLayer`, `SameArch`,
  `parallelAddSameLen`, `parallelAddBounded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_13359

open NeuralNetwork

noncomputable section

/-! ### 1. Quadratic RePU Activation Function and `C^1` Smoothness -/

section RePU2

/-- The quadratic Rectified Power Unit (`RePU`) scalar activation function
`repu2 x = NeuralNetwork.repu 2 x = (max x 0) ^ 2`. -/
abbrev repu2 (x : ℝ) : ℝ := NeuralNetwork.repu 2 x

lemma repu2_def (x : ℝ) : repu2 x = (max x 0) ^ 2 := by
  change NeuralNetwork.repu 2 x = (max x 0) ^ 2
  rw [NeuralNetwork.repu_def, NeuralNetwork.relu_def]

lemma repu2_apply (x : ℝ) : repu2 x = (max x 0) ^ 2 := repu2_def x

@[grind =]
lemma repu2_zero : repu2 0 = 0 := by simp [repu2_def]

/-- RePU is the square of ReLU: `repu2 x = (relu x) ^ 2`. -/
theorem repu2_eq_relu_sq (x : ℝ) : repu2 x = (relu x) ^ 2 := NeuralNetwork.repu_def 2 x

/-- RePU is everywhere nonnegative. -/
theorem repu2_nonneg (x : ℝ) : 0 ≤ repu2 x := NeuralNetwork.repu_nonneg 2 x

/-- On `[0, ∞)`, `repu2 x = x ^ 2`. -/
theorem repu2_of_nonneg {x : ℝ} (hx : 0 ≤ x) : repu2 x = x ^ 2 :=
  NeuralNetwork.repu_eq_pow_of_nonneg 2 hx

/-- On `(-∞, 0]`, `repu2 x = 0`. -/
theorem repu2_of_nonpos {x : ℝ} (hx : x ≤ 0) : repu2 x = 0 :=
  NeuralNetwork.repu_eq_zero_of_nonpos (by norm_num) hx

/-- Upper bound `repu2 x ≤ x ^ 2` for all `x : ℝ`. -/
theorem repu2_le_sq (x : ℝ) : repu2 x ≤ x ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [repu2_of_nonneg hx]
  · rw [repu2_of_nonpos hx]; exact sq_nonneg x

/-- Fundamental quadratic decomposition `repu2 x + repu2 (-x) = x ^ 2`. -/
@[grind =]
theorem repu2_add_repu2_neg (x : ℝ) : repu2 x + repu2 (-x) = x ^ 2 := by
  simpa using (NeuralNetwork.pow_eq_repu_add_neg (q := 2) (by norm_num) x).symm

/-- Positive quadratic homogeneity of RePU: `repu2 (c * x) = c ^ 2 * repu2 x` for `0 ≤ c`. -/
theorem repu2_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    repu2 (c * x) = c ^ 2 * repu2 x := by
  rw [repu2_eq_relu_sq, repu2_eq_relu_sq, relu_mul_of_nonneg hc, mul_pow]

/-- Four-unit RePU identity polarization formula with coefficients in `[-1, 1]`. -/
theorem repu2_id_formula (u : ℝ) :
    (1 / 2 : ℝ) *
      (repu2 (u + 1 / 2) + repu2 (-(u + 1 / 2)) -
        repu2 (u - 1 / 2) - repu2 (-(u - 1 / 2))) = u := by
  linarith [repu2_add_repu2_neg (u + 1 / 2), repu2_add_repu2_neg (u - 1 / 2)]

/-- Four-unit RePU multiplication polarization formula. -/
theorem repu2_mul_formula (u v : ℝ) :
    (1 / 4 : ℝ) *
      (repu2 (u + v) + repu2 (-(u + v)) -
        repu2 (u - v) - repu2 (-(u - v))) = u * v := by
  linarith [repu2_add_repu2_neg (u + v), repu2_add_repu2_neg (u - v)]

/-- RePU is differentiable at every `x : ℝ` with derivative `2 * relu x`. -/
theorem hasDerivAt_repu2 (x : ℝ) : HasDerivAt repu2 (2 * relu x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[nhds x] repu2 := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      exact (repu2_of_nonpos hy.le).symm
    rw [relu_eq_zero_of_nonpos hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev.symm
  · rw [show 2 * relu 0 = 0 by simp, hasDerivAt_iff_tendsto]
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    refine squeeze_zero (fun y ↦ by positivity) (fun y ↦ ?_) (hasDerivAt_iff_tendsto.mp hsq)
    simp only [sub_zero, smul_zero, repu2_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Real.norm_eq_abs, abs_of_nonneg (repu2_nonneg y), abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul_of_nonneg_left (repu2_le_sq y) (inv_nonneg.mpr (abs_nonneg y))
  · have hev : (fun y : ℝ ↦ y ^ 2) =ᶠ[nhds x] repu2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact (repu2_of_nonneg hy.le).symm
    rw [show 2 * relu x = ↑2 * x ^ (2 - 1) by rw [relu_eq_self_of_nonneg hx.le]; ring]
    exact (hasDerivAt_pow 2 x).congr_of_eventuallyEq hev.symm

@[simp, grind =]
theorem deriv_repu2 (x : ℝ) : deriv repu2 x = 2 * relu x := (hasDerivAt_repu2 x).deriv

/-- RePU is differentiable on `ℝ`. -/
theorem differentiable_repu2 : Differentiable ℝ repu2 :=
  fun x ↦ (hasDerivAt_repu2 x).differentiableAt

/-- RePU is continuously differentiable (`C^1`) on `ℝ`. -/
theorem contDiff_repu2 : ContDiff ℝ 1 repu2 :=
  contDiff_one_iff_deriv.mpr
    ⟨differentiable_repu2, by rw [funext deriv_repu2]; exact continuous_const.mul continuous_relu⟩

/-- Every scalar RePU network realization `annScalarRealize c₀ repu2 θ` is `C^1` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_annScalarRealize_repu2 {d : ℕ} (c₀ : ANNChain d 1)
    (θ : Fin c₀.paramCount → ℝ) :
    ContDiff ℝ 1 (annScalarRealize c₀ repu2 θ) := by
  have heq : annScalarRealize c₀ repu2 θ =
      fun x : EuclideanSpace ℝ (Fin d) ↦ (annChainOfParams c₀ θ).realize repu2 x.ofLp 0 := by
    ext x; exact annScalarRealize_def c₀ repu2 θ x
  rw [heq]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    (((annChainOfParams c₀ θ).contDiff_realize contDiff_repu2).comp
      (PiLp.contDiff_ofLp (p := 2)))

/-- Every scalar RePU network realization `annScalarRealize c₀ repu2 θ` is differentiable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem differentiable_annScalarRealize_repu2 {d : ℕ} (c₀ : ANNChain d 1)
    (θ : Fin c₀.paramCount → ℝ) :
    Differentiable ℝ (annScalarRealize c₀ repu2 θ) :=
  (contDiff_annScalarRealize_repu2 c₀ θ).differentiable one_ne_zero

end RePU2

/-! ### 2. Bounded Parameter Space `Θ = [-1, 1]^m` and Exact Bounded-Weight Polynomial Synthesis -/

section BoundedPolynomialSynthesis

/-- Compact hypercube parameter space `Θ = [-1, 1]^m` of weights and biases in `[-1, 1]`. -/
def boundedParamSet (m : ℕ) : Set (Fin m → ℝ) := {θ | ∀ p : Fin m, θ p ∈ Set.Icc (-1) 1}

lemma boundedParamSet_def (m : ℕ) :
    boundedParamSet m = {θ | ∀ p : Fin m, θ p ∈ Set.Icc (-1) 1} := by rfl

@[simp, grind =]
theorem mem_boundedParamSet_iff {m : ℕ} {θ : Fin m → ℝ} :
    θ ∈ boundedParamSet m ↔ ∀ p : Fin m, θ p ∈ Set.Icc (-1) 1 := by rfl

theorem zero_mem_boundedParamSet (m : ℕ) : (0 : Fin m → ℝ) ∈ boundedParamSet m :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

theorem boundedParamSet_nonempty (m : ℕ) : (boundedParamSet m).Nonempty :=
  ⟨0, zero_mem_boundedParamSet m⟩

/-- The bounded parameter space `Θ = [-1, 1]^m` is compact. -/
theorem isCompact_boundedParamSet (m : ℕ) : IsCompact (boundedParamSet m) := by
  have heq : boundedParamSet m = Set.Icc (fun _ : Fin m ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
    ext θ; simp [boundedParamSet_def, Set.mem_Icc, Pi.le_def, forall_and]
  rw [heq]; exact isCompact_Icc

/-- Extract the flat parameter vector `Fin (n * (m + 1)) → ℝ` of an `AffineLayer m n`,
right-inverse to `affineLayerOfParams`. -/
def affineLayerToParams {m n : ℕ} (L : AffineLayer m n) : Fin (n * (m + 1)) → ℝ :=
  fun p ↦ Fin.lastCases (L.bias (finProdFinEquiv.symm p).1)
    (L.weight (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2

lemma affineLayerToParams_def {m n : ℕ} (L : AffineLayer m n) :
    affineLayerToParams L =
      fun p ↦ Fin.lastCases (L.bias (finProdFinEquiv.symm p).1)
        (L.weight (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2 := by rfl

@[simp, grind =]
theorem ofParams_affineLayerToParams {m n : ℕ} (L : AffineLayer m n) :
    affineLayerOfParams (affineLayerToParams L) = L := by
  ext i j
  · rw [weight_affineLayerOfParams, affineLayerToParams_def]; simp
  · rw [bias_affineLayerOfParams, affineLayerToParams_def]; simp

theorem affineLayerToParams_mem_boundedParamSet {m n : ℕ} {L : AffineLayer m n}
    (hw : ∀ i j, L.weight i j ∈ Set.Icc (-1) 1) (hb : ∀ i, L.bias i ∈ Set.Icc (-1) 1) :
    affineLayerToParams L ∈ boundedParamSet (n * (m + 1)) := by
  intro p; dsimp [affineLayerToParams]
  induction (finProdFinEquiv.symm p).2 using Fin.lastCases with
  | last => simpa using hb (finProdFinEquiv.symm p).1
  | cast j => simpa using hw (finProdFinEquiv.symm p).1 j

private lemma weight_mem_Icc_of_bounded {m n : ℕ} {L : AffineLayer m n}
    (hL : affineLayerToParams L ∈ boundedParamSet (n * (m + 1))) (i : Fin n) (j : Fin m) :
    L.weight i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hp := hL (finProdFinEquiv (i, j.castSucc))
  dsimp [affineLayerToParams] at hp; simpa using hp

private lemma bias_mem_Icc_of_bounded {m n : ℕ} {L : AffineLayer m n}
    (hL : affineLayerToParams L ∈ boundedParamSet (n * (m + 1))) (i : Fin n) :
    L.bias i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hp := hL (finProdFinEquiv (i, Fin.last m))
  dsimp [affineLayerToParams] at hp; simpa using hp

/-- Extract the flat parameter vector `Fin c.paramCount → ℝ` of an `ANNChain m n`,
right-inverse to `annChainOfParams`. -/
def annChainToParams : {m n : ℕ} → (c : ANNChain m n) → (Fin c.paramCount → ℝ)
  | _, _, ANNChain.single L => affineLayerToParams L
  | _, _, ANNChain.cons head tail => Fin.addCases (affineLayerToParams head) (annChainToParams tail)

@[simp, grind =]
lemma annChainToParams_single {m n : ℕ} (L : AffineLayer m n) :
    annChainToParams (ANNChain.single L) = affineLayerToParams L := by rfl

@[simp, grind =]
lemma annChainToParams_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    annChainToParams (ANNChain.cons head tail) =
      Fin.addCases (affineLayerToParams head) (annChainToParams tail) := by rfl

@[simp, grind =]
theorem ofParams_annChainToParams {m n : ℕ} (c : ANNChain m n) :
    annChainOfParams c (annChainToParams c) = c := by
  induction c with
  | single L =>
    change ANNChain.single (affineLayerOfParams (affineLayerToParams L)) = ANNChain.single L
    rw [ofParams_affineLayerToParams]
  | cons head tail ih =>
    change ANNChain.cons
      (affineLayerOfParams fun p ↦
        Fin.addCases (affineLayerToParams head) (annChainToParams tail) (Fin.castAdd _ p))
      (annChainOfParams tail fun q ↦
        Fin.addCases (affineLayerToParams head) (annChainToParams tail) (Fin.natAdd _ q)) =
      ANNChain.cons head tail
    simp [ih]

theorem annChainToParams_cons_mem_boundedParamSet {m k n : ℕ}
    {head : AffineLayer m k} {tail : ANNChain k n}
    (hhead : affineLayerToParams head ∈ boundedParamSet (k * (m + 1)))
    (htail : annChainToParams tail ∈ boundedParamSet tail.paramCount) :
    annChainToParams (ANNChain.cons head tail) ∈
      boundedParamSet (ANNChain.cons head tail).paramCount := by
  intro (p : Fin (k * (m + 1) + tail.paramCount))
  dsimp [annChainToParams]
  refine Fin.addCases (motive := fun q ↦
    Fin.addCases (affineLayerToParams head) (annChainToParams tail) q ∈ Set.Icc (-1 : ℝ) 1)
    (fun p₁ ↦ by rw [Fin.addCases_left]; exact hhead p₁)
    (fun p₂ ↦ by rw [Fin.addCases_right]; exact htail p₂) p

private lemma head_bounded_of_cons {m k n : ℕ} {head : AffineLayer m k} {tail : ANNChain k n}
    (hc : annChainToParams (ANNChain.cons head tail) ∈
      boundedParamSet (ANNChain.cons head tail).paramCount) :
    affineLayerToParams head ∈ boundedParamSet (k * (m + 1)) := fun p₁ ↦ by
  have hp := hc (Fin.castAdd tail.paramCount p₁)
  simpa [annChainToParams] using hp

private lemma tail_bounded_of_cons {m k n : ℕ} {head : AffineLayer m k} {tail : ANNChain k n}
    (hc : annChainToParams (ANNChain.cons head tail) ∈
      boundedParamSet (ANNChain.cons head tail).paramCount) :
    annChainToParams tail ∈ boundedParamSet tail.paramCount := fun p₂ ↦ by
  have hp := hc (Fin.natAdd (k * (m + 1)) p₂)
  simpa [annChainToParams] using hp

private def layerBoundSubdiv {m n : ℕ} (L : AffineLayer m n) : ℕ :=
  ⌈2 * ((∑ i : Fin n, ∑ j : Fin m, |L.weight i j|) + ∑ i : Fin n, |L.bias i|)⌉₊ + 1

private lemma layerBoundSubdiv_pos {m n : ℕ} (L : AffineLayer m n) :
    (0 : ℝ) < (layerBoundSubdiv L : ℝ) := by unfold layerBoundSubdiv; positivity

private lemma two_mul_abs_weight_le_subdiv {m n : ℕ} (L : AffineLayer m n)
    (i : Fin n) (j : Fin m) : 2 * |L.weight i j| ≤ (layerBoundSubdiv L : ℝ) := by
  have hij : |L.weight i j| ≤ ∑ i' : Fin n, ∑ j' : Fin m, |L.weight i' j'| :=
    (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (L.weight i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (L.weight i' j'))
        (Finset.mem_univ i))
  have hb : 0 ≤ ∑ i' : Fin n, |L.bias i'| := Finset.sum_nonneg fun i' _ ↦ abs_nonneg (L.bias i')
  have hceil := Nat.le_ceil
    (2 * ((∑ i' : Fin n, ∑ j' : Fin m, |L.weight i' j'|) + ∑ i' : Fin n, |L.bias i'|))
  unfold layerBoundSubdiv; push_cast; linarith

private lemma two_mul_abs_bias_le_subdiv {m n : ℕ} (L : AffineLayer m n) (i : Fin n) :
    2 * |L.bias i| ≤ (layerBoundSubdiv L : ℝ) := by
  have hw : 0 ≤ ∑ i' : Fin n, ∑ j' : Fin m, |L.weight i' j'| :=
    Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (L.weight i' j')
  have hi : |L.bias i| ≤ ∑ i' : Fin n, |L.bias i'| :=
    Finset.single_le_sum (fun i' _ ↦ abs_nonneg (L.bias i')) (Finset.mem_univ i)
  have hceil := Nat.le_ceil
    (2 * ((∑ i' : Fin n, ∑ j' : Fin m, |L.weight i' j'|) + ∑ i' : Fin n, |L.bias i'|))
  unfold layerBoundSubdiv; push_cast; linarith

private lemma zero_mem_Icc_unit : (0 : ℝ) ∈ Set.Icc (-1) 1 := ⟨by norm_num, by norm_num⟩

private def repuIdInputSign (s : Fin 4) : ℝ := if s.val = 0 ∨ s.val = 2 then 1 else -1
private def repuIdBiasShift (s : Fin 4) : ℝ := if s.val = 0 ∨ s.val = 1 then 1 / 2 else -(1 / 2)
private def repuIdOutputWeight (s : Fin 4) : ℝ := if s.val = 0 ∨ s.val = 1 then 1 / 2 else -(1 / 2)

private lemma abs_repuIdInputSign (s : Fin 4) : |repuIdInputSign s| = 1 := by
  dsimp [repuIdInputSign]; split_ifs <;> norm_num

private lemma abs_repuIdBiasShift (s : Fin 4) : |repuIdBiasShift s| = 1 / 2 := by
  dsimp [repuIdBiasShift]; split_ifs <;> norm_num

private lemma abs_repuIdOutputWeight (s : Fin 4) : |repuIdOutputWeight s| = 1 / 2 := by
  dsimp [repuIdOutputWeight]; split_ifs <;> norm_num

private lemma repuIdOutputWeight_mem_Icc (s : Fin 4) :
    repuIdOutputWeight s ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp [repuIdOutputWeight]; split_ifs <;> constructor <;> norm_num

private lemma sum_repuIdBlock (u : ℝ) :
    ∑ s : Fin 4, repuIdOutputWeight s *
      repu2 (repuIdInputSign s * u + repuIdInputSign s * repuIdBiasShift s) = u := by
  rw [Fin.sum_univ_four]
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [repuIdOutputWeight, repuIdInputSign, repuIdBiasShift, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, hv3, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, or_true, or_false, ↓reduceIte, one_mul, neg_mul]
  rw [show -u + -(1 / 2 : ℝ) = -(u + 1 / 2) by ring, show u + -(1 / 2 : ℝ) = u - 1 / 2 by ring,
    show -u + - -(1 / 2 : ℝ) = -(u - 1 / 2) by ring]
  linarith [repu2_id_formula u]

private def boundedLayer₁ {m n : ℕ} (L : AffineLayer m n) :
    AffineLayer m (n * (layerBoundSubdiv L * 4)) where
  weight idx j :=
    repuIdInputSign (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).2 *
      (L.weight (finProdFinEquiv.symm idx).1 j / (layerBoundSubdiv L : ℝ))
  bias idx :=
    let s := (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).2
    repuIdInputSign s * (L.bias (finProdFinEquiv.symm idx).1 / (layerBoundSubdiv L : ℝ)) +
      repuIdInputSign s * repuIdBiasShift s

private def boundedLayer₂ {m n : ℕ} (L : AffineLayer m n) :
    AffineLayer (n * (layerBoundSubdiv L * 4)) n where
  weight i idx :=
    if (finProdFinEquiv.symm idx).1 = i then
      repuIdOutputWeight (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).2
    else 0
  bias _ := 0

private lemma boundedLayer₁_mem {m n : ℕ} (L : AffineLayer m n) :
    affineLayerToParams (boundedLayer₁ L) ∈
      boundedParamSet ((n * (layerBoundSubdiv L * 4)) * (m + 1)) := by
  refine affineLayerToParams_mem_boundedParamSet (fun idx j ↦ ?_) (fun idx ↦ ?_)
  · apply abs_le.mp; dsimp [boundedLayer₁]
    rw [abs_mul, abs_repuIdInputSign, one_mul, abs_div,
      abs_of_pos (layerBoundSubdiv_pos L), div_le_iff₀ (layerBoundSubdiv_pos L)]
    linarith [two_mul_abs_weight_le_subdiv L (finProdFinEquiv.symm idx).1 j,
      abs_nonneg (L.weight (finProdFinEquiv.symm idx).1 j)]
  · apply abs_le.mp; dsimp [boundedLayer₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_repuIdInputSign, one_mul, one_mul, abs_repuIdBiasShift,
      abs_div, abs_of_pos (layerBoundSubdiv_pos L)]
    have hle : |L.bias (finProdFinEquiv.symm idx).1| / (layerBoundSubdiv L : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (layerBoundSubdiv_pos L)]
      linarith [two_mul_abs_bias_le_subdiv L (finProdFinEquiv.symm idx).1]
    linarith

private lemma boundedLayer₂_mem {m n : ℕ} (L : AffineLayer m n) :
    affineLayerToParams (boundedLayer₂ L) ∈
      boundedParamSet (n * (n * (layerBoundSubdiv L * 4) + 1)) := by
  refine affineLayerToParams_mem_boundedParamSet (fun i idx ↦ ?_) (fun _ ↦ zero_mem_Icc_unit)
  dsimp [boundedLayer₂]; split_ifs
  · exact repuIdOutputWeight_mem_Icc _
  · exact zero_mem_Icc_unit

private lemma eval_boundedLayer₂_repu2_boundedLayer₁ {m n : ℕ} (L : AffineLayer m n)
    (x : Fin m → ℝ) :
    (boundedLayer₂ L).eval (multidimAct repu2 ((boundedLayer₁ L).eval x)) = L.eval x := by
  ext i; rw [AffineLayer.eval_apply]
  change (∑ idx : Fin (n * (layerBoundSubdiv L * 4)),
      (boundedLayer₂ L).weight i idx * repu2 ((boundedLayer₁ L).eval x idx)) + 0 = L.eval x i
  rw [add_zero, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hinner (r : Fin (layerBoundSubdiv L)) :
        (∑ s : Fin 4, (boundedLayer₂ L).weight i (finProdFinEquiv (i, finProdFinEquiv (r, s))) *
          repu2 ((boundedLayer₁ L).eval x (finProdFinEquiv (i, finProdFinEquiv (r, s))))) =
          L.eval x i / (layerBoundSubdiv L : ℝ) := by
      trans (∑ s : Fin 4, repuIdOutputWeight s *
          repu2 (repuIdInputSign s * (L.eval x i / (layerBoundSubdiv L : ℝ)) +
            repuIdInputSign s * repuIdBiasShift s))
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hw : (boundedLayer₂ L).weight i
            (finProdFinEquiv (i, finProdFinEquiv (r, s))) = repuIdOutputWeight s := by
          dsimp [boundedLayer₂]; simp
        have hev : (boundedLayer₁ L).eval x (finProdFinEquiv (i, finProdFinEquiv (r, s))) =
            repuIdInputSign s * (L.eval x i / (layerBoundSubdiv L : ℝ)) +
              repuIdInputSign s * repuIdBiasShift s := by
          rw [AffineLayer.eval_apply, AffineLayer.eval_apply]
          dsimp [boundedLayer₁, Matrix.mulVec, dotProduct]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          have hsum : (∑ j : Fin m,
              repuIdInputSign s * (L.weight i j / (layerBoundSubdiv L : ℝ)) * x j) =
              repuIdInputSign s *
                ((∑ j : Fin m, L.weight i j * x j) / (layerBoundSubdiv L : ℝ)) := by
            rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum]; ring
        rw [hw, hev]
      · exact sum_repuIdBlock _
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (layerBoundSubdiv_pos L).ne']
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun rs _ ↦ ?_
    rw [show (boundedLayer₂ L).weight i (finProdFinEquiv (i', rs)) = 0 by
      dsimp [boundedLayer₂]; simp [hi'], zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Decompose every affine layer of an `ANNChain m n` into two `[-1, 1]`-bounded affine layers
realizing the exact same function under `repu2`. -/
def toBoundedChain : {m n : ℕ} → ANNChain m n → ANNChain m n
  | _, _, ANNChain.single L => ANNChain.cons (boundedLayer₁ L) (ANNChain.single (boundedLayer₂ L))
  | _, _, ANNChain.cons head tail =>
      ANNChain.cons (boundedLayer₁ head) (ANNChain.cons (boundedLayer₂ head) (toBoundedChain tail))

/-- The weight-bounded RePU chain `toBoundedChain c` realizes the exact same map as `c`. -/
@[simp, grind =]
theorem realize_toBoundedChain {m n : ℕ} (c : ANNChain m n) (x : Fin m → ℝ) :
    (toBoundedChain c).realize repu2 x = c.realize repu2 x := by
  induction c with
  | single L => exact eval_boundedLayer₂_repu2_boundedLayer₁ L x
  | cons head tail ih =>
    change (toBoundedChain tail).realize repu2
        (multidimAct repu2
          ((boundedLayer₂ head).eval (multidimAct repu2 ((boundedLayer₁ head).eval x)))) =
      tail.realize repu2 (multidimAct repu2 (head.eval x))
    rw [eval_boundedLayer₂_repu2_boundedLayer₁, ih]

/-- All weights and biases of `toBoundedChain c` lie in `[-1, 1]`. -/
theorem annChainToParams_toBoundedChain_mem_boundedParamSet {m n : ℕ} (c : ANNChain m n) :
    annChainToParams (toBoundedChain c) ∈ boundedParamSet (toBoundedChain c).paramCount := by
  induction c with
  | single L =>
    exact annChainToParams_cons_mem_boundedParamSet (boundedLayer₁_mem L) (boundedLayer₂_mem L)
  | cons head tail ih =>
    exact annChainToParams_cons_mem_boundedParamSet (boundedLayer₁_mem head)
      (annChainToParams_cons_mem_boundedParamSet (boundedLayer₂_mem head) ih)

/-! #### Exact RePU Realization of Multivariate Polynomials -/

private def idRepuLayer₁ : AffineLayer 1 4 where
  weight s _ := repuIdInputSign s
  bias s := repuIdInputSign s * repuIdBiasShift s

private def idRepuLayer₂ : AffineLayer 4 1 where
  weight _ s := repuIdOutputWeight s
  bias _ := 0

/-- 1D depth-2 RePU identity chain with dimension tuple `[1, 4, 1]`. -/
def idRepuChain₁ : ANNChain 1 1 := ANNChain.cons idRepuLayer₁ (ANNChain.single idRepuLayer₂)

@[simp, grind =] lemma length_idRepuChain₁ : idRepuChain₁.length = 2 := by rfl

@[simp, grind =]
theorem realize_idRepuChain₁ (u : Fin 1 → ℝ) : idRepuChain₁.realize repu2 u = u := by
  ext i; fin_cases i
  change (∑ s : Fin 4, repuIdOutputWeight s *
      repu2 ((repuIdInputSign s * u 0 + 0) + repuIdInputSign s * repuIdBiasShift s)) + 0 = u 0
  simp only [add_zero]; exact sum_repuIdBlock (u 0)

/-- Extend the depth of a scalar-output RePU chain `c : ANNChain d 1` by `k` layers via
postcomposition with `idRepuChain₁`. -/
def extendRepuChain₁ {d : ℕ} (c : ANNChain d 1) : ℕ → ANNChain d 1
  | 0 => c
  | k + 1 => idRepuChain₁.comp (extendRepuChain₁ c k)

@[simp, grind =]
theorem length_extendRepuChain₁ {d : ℕ} (c : ANNChain d 1) (k : ℕ) :
    (extendRepuChain₁ c k).length = c.length + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [extendRepuChain₁, ANNChain.length_comp, length_idRepuChain₁, ih]; omega

@[simp, grind =]
theorem realize_extendRepuChain₁ {d : ℕ} (c : ANNChain d 1) (k : ℕ) (x : Fin d → ℝ) :
    (extendRepuChain₁ c k).realize repu2 x = c.realize repu2 x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [extendRepuChain₁, ANNChain.realize_comp, realize_idRepuChain₁, ih]

private def dupLayer (d : ℕ) : AffineLayer d (d + d) where
  weight i j :=
    Fin.addCases (fun i₁ : Fin d ↦ if i₁ = j then 1 else 0)
      (fun i₂ : Fin d ↦ if i₂ = j then 1 else 0) i
  bias _ := 0

private lemma eval_dupLayer {d : ℕ} (x : Fin d → ℝ) : (dupLayer d).eval x = Fin.append x x := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · rw [AffineLayer.eval_apply, Fin.append_left]; dsimp [dupLayer, Matrix.mulVec, dotProduct]; simp
  · rw [AffineLayer.eval_apply, Fin.append_right]
    dsimp [dupLayer, Matrix.mulVec, dotProduct]; simp_rw [Fin.addCases_right]; simp

/-- Equalize the depths of two scalar-output chains `c₁, c₂ : ANNChain d 1` and pair them in
parallel to produce an `ANNChain d 2` realizing `(c₁(x), c₂(x))`. -/
def pairRepuChain {d : ℕ} (c₁ c₂ : ANNChain d 1) : ANNChain d 2 :=
  let c₁' := extendRepuChain₁ c₁ (c₂.length - c₁.length)
  let c₂' := extendRepuChain₁ c₂ (c₁.length - c₂.length)
  have hlen : c₁'.length = c₂'.length := by simp only [c₁', c₂', length_extendRepuChain₁]; omega
  (c₁'.parallel₂ c₂' hlen).prependComp (dupLayer d)

@[simp, grind =]
theorem realize_pairRepuChain_zero {d : ℕ} (c₁ c₂ : ANNChain d 1) (x : Fin d → ℝ) :
    (pairRepuChain c₁ c₂).realize repu2 x 0 = c₁.realize repu2 x 0 := by
  dsimp [pairRepuChain]
  rw [ANNChain.realize_prependComp, eval_dupLayer, ANNChain.realize_parallel₂,
    realize_extendRepuChain₁, realize_extendRepuChain₁]
  exact Fin.append_left (c₁.realize repu2 x) (c₂.realize repu2 x) (0 : Fin 1)

@[simp, grind =]
theorem realize_pairRepuChain_one {d : ℕ} (c₁ c₂ : ANNChain d 1) (x : Fin d → ℝ) :
    (pairRepuChain c₁ c₂).realize repu2 x 1 = c₂.realize repu2 x 0 := by
  dsimp [pairRepuChain]
  rw [ANNChain.realize_prependComp, eval_dupLayer, ANNChain.realize_parallel₂,
    realize_extendRepuChain₁, realize_extendRepuChain₁]
  exact Fin.append_right (c₁.realize repu2 x) (c₂.realize repu2 x) (0 : Fin 1)

private def addTwoLayer : AffineLayer 2 1 where
  weight _ _ := 1
  bias _ := 0

/-- Sum of two scalar-output RePU chains `c₁, c₂ : ANNChain d 1`. -/
def addRepuChain {d : ℕ} (c₁ c₂ : ANNChain d 1) : ANNChain d 1 :=
  (ANNChain.single addTwoLayer).comp (pairRepuChain c₁ c₂)

@[simp, grind =]
theorem realize_addRepuChain {d : ℕ} (c₁ c₂ : ANNChain d 1) (x : Fin d → ℝ) :
    (addRepuChain c₁ c₂).realize repu2 x 0 = c₁.realize repu2 x 0 + c₂.realize repu2 x 0 := by
  dsimp [addRepuChain]
  rw [ANNChain.realize_comp, ANNChain.realize_single, AffineLayer.eval_apply]
  dsimp [addTwoLayer, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_two, one_mul, one_mul, add_zero,
    realize_pairRepuChain_zero, realize_pairRepuChain_one]

private def mulRepuLayer₁ : AffineLayer 2 4 where
  weight s j := if j = 0 then repuIdInputSign s else if s.val = 0 ∨ s.val = 3 then 1 else -1
  bias _ := 0

private def mulRepuLayer₂ : AffineLayer 4 1 where
  weight _ s := (1 / 2 : ℝ) * repuIdOutputWeight s
  bias _ := 0

private def mulRepuChain₂ : ANNChain 2 1 :=
  ANNChain.cons mulRepuLayer₁ (ANNChain.single mulRepuLayer₂)

private lemma realize_mulRepuChain₂ (z : Fin 2 → ℝ) :
    mulRepuChain₂.realize repu2 z 0 = z 0 * z 1 := by
  change (∑ s : Fin 4, ((1 / 2 : ℝ) * repuIdOutputWeight s) *
      repu2 (mulRepuLayer₁.eval z s)) + 0 = z 0 * z 1
  rw [add_zero, Fin.sum_univ_four]
  have hev (s : Fin 4) : mulRepuLayer₁.eval z s =
      repuIdInputSign s * z 0 + (if s.val = 0 ∨ s.val = 3 then 1 else -1) * z 1 := by
    rw [AffineLayer.eval_apply]; dsimp [mulRepuLayer₁, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_two]; simp
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [hev, repuIdOutputWeight, repuIdInputSign, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, hv3, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, or_true, or_false, ↓reduceIte, one_mul, neg_mul]
  have h1 : -z 0 + -z 1 = -(z 0 + z 1) := by ring
  have h2 : z 0 + -z 1 = z 0 - z 1 := by ring
  have h3 : -z 0 + z 1 = -(z 0 - z 1) := by ring
  rw [h1, h2, h3]; linarith [repu2_mul_formula (z 0) (z 1)]

/-- Product of two scalar-output RePU chains `c₁, c₂ : ANNChain d 1`. -/
def mulRepuChain {d : ℕ} (c₁ c₂ : ANNChain d 1) : ANNChain d 1 :=
  mulRepuChain₂.comp (pairRepuChain c₁ c₂)

@[simp, grind =]
theorem realize_mulRepuChain {d : ℕ} (c₁ c₂ : ANNChain d 1) (x : Fin d → ℝ) :
    (mulRepuChain c₁ c₂).realize repu2 x 0 = c₁.realize repu2 x 0 * c₂.realize repu2 x 0 := by
  dsimp [mulRepuChain]
  rw [ANNChain.realize_comp, realize_mulRepuChain₂,
    realize_pairRepuChain_zero, realize_pairRepuChain_one]

/-- Single-layer constant chain `x ↦ a` on `ℝ^d`. -/
def constRepuChain (d : ℕ) (a : ℝ) : ANNChain d 1 := ANNChain.single ⟨0, fun _ ↦ a⟩

@[simp, grind =]
theorem realize_constRepuChain (d : ℕ) (a : ℝ) (x : Fin d → ℝ) :
    (constRepuChain d a).realize repu2 x 0 = a := by
  simp [constRepuChain, AffineLayer.eval_apply]

/-- Single-layer coordinate projection chain `x ↦ x i` on `ℝ^d`. -/
def coordRepuChain {d : ℕ} (i : Fin d) : ANNChain d 1 :=
  ANNChain.single ⟨Matrix.of fun _ j ↦ if j = i then 1 else 0, 0⟩

@[simp, grind =]
theorem realize_coordRepuChain {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    (coordRepuChain i).realize repu2 x 0 = x i := by
  simp [coordRepuChain, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

/-- Every multivariate polynomial `p : MvPolynomial (Fin d) ℝ` is represented exactly by a
feedforward RePU network chain `ANNChain d 1`. -/
theorem exists_repu_annChain_eq_mvPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ∃ c : ANNChain d 1, ∀ x : Fin d → ℝ, c.realize repu2 x 0 = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨constRepuChain d a, fun x ↦ by simp⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁⟩ := ih₁; obtain ⟨c₂, hc₂⟩ := ih₂
    exact ⟨addRepuChain c₁ c₂, fun x ↦ by simp [hc₁, hc₂]⟩
  | mul_X q i ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨mulRepuChain c (coordRepuChain i), fun x ↦ by simp [hc]⟩

/-- Canonical RePU `ANNChain d 1` synthesizing a multivariate polynomial
`p : MvPolynomial (Fin d) ℝ`. -/
def mvPolyRepuChain {d : ℕ} (p : MvPolynomial (Fin d) ℝ) : ANNChain d 1 :=
  (exists_repu_annChain_eq_mvPolynomial p).choose

@[simp, grind =]
theorem realize_mvPolyRepuChain {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    (mvPolyRepuChain p).realize repu2 x 0 = MvPolynomial.eval x p :=
  (exists_repu_annChain_eq_mvPolynomial p).choose_spec x

/-- Every multivariate polynomial `p : MvPolynomial (Fin d) ℝ` is represented *exactly* on
`EuclideanSpace ℝ (Fin d)` by a RePU neural network `annScalarRealize c₀ repu2 θ` whose parameter
vector `θ` has all weights and biases in `[-1, 1]`. -/
theorem exists_bounded_repu_annChain_eq_mvPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ∃ (c₀ : ANNChain d 1) (θ : Fin c₀.paramCount → ℝ),
      θ ∈ boundedParamSet c₀.paramCount ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          annScalarRealize c₀ repu2 θ x = MvPolynomial.eval x.ofLp p := by
  let c₀ := toBoundedChain (mvPolyRepuChain p)
  refine ⟨c₀, annChainToParams c₀,
    annChainToParams_toBoundedChain_mem_boundedParamSet _, fun x ↦ ?_⟩
  rw [annScalarRealize_apply, ofParams_annChainToParams]
  dsimp [c₀]; rw [realize_toBoundedChain, realize_mvPolyRepuChain]

/-- Zero-parameter RePU chain realizes the identically zero map. -/
@[simp, grind =]
theorem realize_ofParams_zero_repu2 {m n : ℕ} (c : ANNChain m n) (x : Fin m → ℝ) :
    (annChainOfParams c 0).realize repu2 x = 0 := by
  induction c with
  | single L =>
    rename_i m' n'
    change (affineLayerOfParams (0 : Fin (n' * (m' + 1)) → ℝ)).eval x = 0
    ext i; rw [eval_affineLayerOfParams_apply]; simp
  | cons head tail ih =>
    change (annChainOfParams tail 0).realize repu2 _ = 0
    exact ih _

/-- Zero-parameter scalar RePU network realization vanishes identically. -/
@[grind =]
theorem annScalarRealize_zero_repu2 {d : ℕ} (c : ANNChain d 1) (x : EuclideanSpace ℝ (Fin d)) :
    annScalarRealize c repu2 0 x = 0 := by
  rw [annScalarRealize_apply, realize_ofParams_zero_repu2]; rfl

end BoundedPolynomialSynthesis

/-! ### 3. Uniform `C^{1,1}` / Lipschitz-Gradient Bounds for Bounded-Weight RePU Chains -/

section UniformFDerivBounds

private lemma abs_relu_sub_relu_le (u v : ℝ) : |relu u - relu v| ≤ |u - v| := by
  rw [relu_def, relu_def]; exact abs_max_sub_max_le_abs u v 0

private lemma relu_le_abs (u : ℝ) : relu u ≤ |u| := by
  rw [relu_def]; exact max_le (le_abs_self u) (abs_nonneg u)

private lemma abs_repu2_sub_repu2_le {R u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |repu2 u - repu2 v| ≤ 2 * R * |u - v| := by
  rw [repu2_eq_relu_sq, repu2_eq_relu_sq, sq_sub_sq, abs_mul]
  have hsum : |relu u + relu v| ≤ 2 * R := by
    rw [abs_of_nonneg (add_nonneg (relu_nonneg u) (relu_nonneg v))]
    linarith [relu_le_abs u, relu_le_abs v]
  exact mul_le_mul hsum (abs_relu_sub_relu_le u v) (abs_nonneg _) (by linarith [abs_nonneg u])

private def affineLinearCLM {m n : ℕ} (L : AffineLayer m n) : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin L.weight)

private lemma hasFDerivAt_affineLayer_eval {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    HasFDerivAt L.eval (affineLinearCLM L) x := by
  have heq : L.eval = fun y ↦ affineLinearCLM L y + L.bias := by
    ext y i; rw [AffineLayer.eval_apply]; rfl
  rw [heq]; exact (affineLinearCLM L).hasFDerivAt.add_const L.bias

private lemma norm_affineLinearCLM_le {m n : ℕ} {θ : Fin (n * (m + 1)) → ℝ}
    (hθ : θ ∈ boundedParamSet (n * (m + 1))) :
    ‖affineLinearCLM (affineLayerOfParams θ)‖ ≤ (m : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg m) fun v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (norm_nonneg v))]
  intro i
  change |∑ j : Fin m, (affineLayerOfParams θ).weight i j * v j| ≤ (m : ℝ) * ‖v‖
  calc |∑ j : Fin m, (affineLayerOfParams θ).weight i j * v j|
      ≤ ∑ j : Fin m, |(affineLayerOfParams θ).weight i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, weight_affineLayerOfParams]
        simpa using mul_le_mul (abs_le.mpr (hθ _)) (norm_le_pi_norm v j) (abs_nonneg _) zero_le_one
    _ = (m : ℝ) * ‖v‖ := by simp

private lemma norm_eval_ofParams_le {m n : ℕ} {θ : Fin (n * (m + 1)) → ℝ}
    (hθ : θ ∈ boundedParamSet (n * (m + 1))) {R : ℝ} (hR : 0 ≤ R) {x : Fin m → ℝ}
    (hx : ‖x‖ ≤ R) : ‖(affineLayerOfParams θ).eval x‖ ≤ (m : ℝ) * R + 1 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; rw [Real.norm_eq_abs, eval_affineLayerOfParams_apply]
  calc |(∑ j : Fin m, θ (finProdFinEquiv (i, j.castSucc)) * x j) +
        θ (finProdFinEquiv (i, Fin.last m))|
      ≤ (∑ j : Fin m, |θ (finProdFinEquiv (i, j.castSucc)) * x j|) + 1 :=
        (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (abs_le.mpr (hθ _)))
    _ ≤ (∑ _j : Fin m, R) + 1 := by
        gcongr with j _
        rw [abs_mul]
        simpa using mul_le_mul (abs_le.mpr (hθ _)) ((norm_le_pi_norm x j).trans hx)
          (abs_nonneg _) zero_le_one
    _ = (m : ℝ) * R + 1 := by simp

private lemma norm_eval_sub_le {m n : ℕ} {θ : Fin (n * (m + 1)) → ℝ}
    (hθ : θ ∈ boundedParamSet (n * (m + 1))) (x y : Fin m → ℝ) :
    ‖(affineLayerOfParams θ).eval y - (affineLayerOfParams θ).eval x‖ ≤ (m : ℝ) * ‖y - x‖ := by
  have hsub : (affineLayerOfParams θ).eval y - (affineLayerOfParams θ).eval x =
      affineLinearCLM (affineLayerOfParams θ) (y - x) := by
    ext i; simp only [Pi.sub_apply, AffineLayer.eval_apply, add_sub_add_right_eq_sub]
    change ((affineLayerOfParams θ).weight.mulVec y) i -
        ((affineLayerOfParams θ).weight.mulVec x) i =
      ((affineLayerOfParams θ).weight.mulVec (y - x)) i
    rw [Matrix.mulVec_sub, Pi.sub_apply]
  rw [hsub]
  exact ((affineLinearCLM _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_affineLinearCLM_le hθ) (norm_nonneg _))

private def actFDeriv {k : ℕ} (u : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (2 * relu (u i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i

private lemma hasFDerivAt_multidimAct_repu2 {k : ℕ} (u : Fin k → ℝ) :
    HasFDerivAt (multidimAct repu2 (d := k)) (actFDeriv u) u := by
  have hfun : multidimAct repu2 (d := k) = fun w i ↦ repu2 (w i) := by
    ext w i; exact multidimAct_apply _ _ _
  rw [hfun, actFDeriv, hasFDerivAt_pi]
  intro i
  exact (hasDerivAt_repu2 (u i)).comp_hasFDerivAt u
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).hasFDerivAt

private lemma norm_multidimAct_repu2_le {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {u : Fin k → ℝ}
    (hu : ‖u‖ ≤ R) : ‖multidimAct repu2 u‖ ≤ R ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (sq_nonneg R)]; intro i
  rw [multidimAct_apply, Real.norm_eq_abs, abs_of_nonneg (repu2_nonneg _)]
  exact (repu2_le_sq (u i)).trans ((sq_abs (u i)).symm.trans_le
    (sq_le_sq' (by linarith [abs_nonneg (u i)]) ((norm_le_pi_norm u i).trans hu)))

private lemma norm_multidimAct_repu2_sub_le {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {u v : Fin k → ℝ}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖multidimAct repu2 u - multidimAct repu2 v‖ ≤ 2 * R * ‖u - v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  rw [Pi.sub_apply, multidimAct_apply, multidimAct_apply, Real.norm_eq_abs]
  exact (abs_repu2_sub_repu2_le ((norm_le_pi_norm u i).trans hu)
    ((norm_le_pi_norm v i).trans hv)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) i) (by positivity))

private lemma norm_actFDeriv_le {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {u : Fin k → ℝ} (hu : ‖u‖ ≤ R) :
    ‖actFDeriv u‖ ≤ 2 * R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  change |2 * relu (u i) * v i| ≤ 2 * R * ‖v‖
  rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (relu_nonneg _))]
  exact mul_le_mul (by linarith [(relu_le_abs (u i)).trans ((norm_le_pi_norm u i).trans hu)])
    (norm_le_pi_norm v i) (abs_nonneg _) (by positivity)

private lemma norm_actFDeriv_sub_le {k : ℕ} (u v : Fin k → ℝ) :
    ‖actFDeriv u - actFDeriv v‖ ≤ 2 * ‖u - v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  change |2 * relu (u i) * w i - 2 * relu (v i) * w i| ≤ 2 * ‖u - v‖ * ‖w‖
  rw [show 2 * relu (u i) * w i - 2 * relu (v i) * w i =
      2 * (relu (u i) - relu (v i)) * w i by ring, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    ((abs_relu_sub_relu_le (u i) (v i)).trans (norm_le_pi_norm (u - v) i)) (by norm_num))
    (norm_le_pi_norm w i) (abs_nonneg _) (by positivity)

/-- **Uniform `C^{1,1}` (Lipschitz-gradient) bounds over bounded-weight RePU chains**:
for any fixed architecture `c₀ : ANNChain m n` and radius `R ≥ 0`, there exist uniform constants
`B_val, B_grad, L_grad ≥ 0` bounding the realization norm, Fréchet derivative operator norm, and
Fréchet derivative Lipschitz constant for every `θ ∈ boundedParamSet c₀.paramCount` and every
`x, y : Fin m → ℝ` with `‖x‖ ≤ R` and `‖y‖ ≤ R`. -/
theorem exists_uniform_fderiv_bounds_bounded_repu2 {m n : ℕ} (c₀ : ANNChain m n)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ B_val B_grad L_grad : ℝ,
      (0 ≤ B_val ∧ 0 ≤ B_grad ∧ 0 ≤ L_grad) ∧
      ∀ θ ∈ boundedParamSet c₀.paramCount,
        ∀ x y : Fin m → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
          ‖(annChainOfParams c₀ θ).realize repu2 x‖ ≤ B_val ∧
          ‖fderiv ℝ ((annChainOfParams c₀ θ).realize repu2) x‖ ≤ B_grad ∧
          ‖fderiv ℝ ((annChainOfParams c₀ θ).realize repu2) y -
              fderiv ℝ ((annChainOfParams c₀ θ).realize repu2) x‖ ≤ L_grad * ‖y - x‖ := by
  induction c₀ generalizing R with
  | single L₀ =>
    rename_i m' n'
    refine ⟨(m' : ℝ) * R + 1, (m' : ℝ), 0, ⟨by positivity, Nat.cast_nonneg m', le_rfl⟩, ?_⟩
    intro θ hθ x y hx _hy
    let θ' : Fin (n' * (m' + 1)) → ℝ := θ
    have hθ' : θ' ∈ boundedParamSet (n' * (m' + 1)) := hθ
    have hreal : (annChainOfParams (ANNChain.single L₀) θ).realize repu2 =
        (affineLayerOfParams θ').eval := rfl
    rw [hreal]
    refine ⟨norm_eval_ofParams_le hθ' hR hx, ?_, ?_⟩
    · rw [(hasFDerivAt_affineLayer_eval _ x).fderiv]; exact norm_affineLinearCLM_le hθ'
    · rw [(hasFDerivAt_affineLayer_eval _ y).fderiv, (hasFDerivAt_affineLayer_eval _ x).fderiv,
        sub_self, norm_zero, zero_mul]
  | cons head₀ tail₀ ih =>
    rename_i m' k' n'
    let R₁ : ℝ := (m' : ℝ) * R + 1
    have hR₁ : 0 ≤ R₁ := by positivity
    obtain ⟨B_val_t, B_grad_t, L_grad_t, ⟨hBv, hBg, hLg⟩, ht⟩ := ih (sq_nonneg R₁)
    let Cg : ℝ := 2 * R₁ * (m' : ℝ)
    let CLg : ℝ := 2 * (m' : ℝ) ^ 2
    refine ⟨B_val_t, B_grad_t * Cg, L_grad_t * Cg ^ 2 + B_grad_t * CLg,
      ⟨hBv, by positivity, by positivity⟩, ?_⟩
    intro θ hθ x y hx hy
    let θ₁ : Fin (k' * (m' + 1)) → ℝ := fun p ↦ θ (Fin.castAdd tail₀.paramCount p)
    let θ₂ : Fin tail₀.paramCount → ℝ := fun q ↦ θ (Fin.natAdd (k' * (m' + 1)) q)
    have hθ₁ : θ₁ ∈ boundedParamSet (k' * (m' + 1)) := fun p ↦ hθ _
    have hθ₂ : θ₂ ∈ boundedParamSet tail₀.paramCount := fun q ↦ hθ _
    let head : AffineLayer m' k' := affineLayerOfParams θ₁
    let tail : ANNChain k' n' := annChainOfParams tail₀ θ₂
    let g : (Fin m' → ℝ) → (Fin k' → ℝ) := fun z ↦ multidimAct repu2 (head.eval z)
    let h : (Fin k' → ℝ) → (Fin n' → ℝ) := tail.realize repu2
    have hreal : (annChainOfParams (ANNChain.cons head₀ tail₀) θ).realize repu2 = h ∘ g := rfl
    rw [hreal]
    have hux : ‖head.eval x‖ ≤ R₁ := norm_eval_ofParams_le hθ₁ hR hx
    have huy : ‖head.eval y‖ ≤ R₁ := norm_eval_ofParams_le hθ₁ hR hy
    have hgx : ‖g x‖ ≤ R₁ ^ 2 := norm_multidimAct_repu2_le hR₁ hux
    have hgy : ‖g y‖ ≤ R₁ ^ 2 := norm_multidimAct_repu2_le hR₁ huy
    have hdiff_h : Differentiable ℝ h :=
      (tail.contDiff_realize contDiff_repu2).differentiable one_ne_zero
    have hDg : ∀ z, HasFDerivAt g ((actFDeriv (head.eval z)).comp (affineLinearCLM head)) z :=
      fun z ↦ (hasFDerivAt_multidimAct_repu2 (head.eval z)).comp z
        (hasFDerivAt_affineLayer_eval head z)
    have hfderiv_comp : ∀ z, fderiv ℝ (h ∘ g) z =
        (fderiv ℝ h (g z)).comp ((actFDeriv (head.eval z)).comp (affineLinearCLM head)) :=
      fun z ↦ ((hdiff_h (g z)).hasFDerivAt.comp z (hDg z)).fderiv
    have hhead_norm : ‖affineLinearCLM head‖ ≤ (m' : ℝ) := norm_affineLinearCLM_le hθ₁
    have hDg_norm : ∀ z, ‖head.eval z‖ ≤ R₁ →
        ‖(actFDeriv (head.eval z)).comp (affineLinearCLM head)‖ ≤ Cg := fun z hz ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_actFDeriv_le hR₁ hz) hhead_norm (norm_nonneg _) (by positivity))
    have hgx_gy : ‖g y - g x‖ ≤ Cg * ‖y - x‖ := by
      have := (norm_multidimAct_repu2_sub_le hR₁ huy hux).trans
        (mul_le_mul_of_nonneg_left (norm_eval_sub_le hθ₁ x y) (by positivity))
      linarith
    have hDg_lip : ‖(actFDeriv (head.eval y)).comp (affineLinearCLM head) -
        (actFDeriv (head.eval x)).comp (affineLinearCLM head)‖ ≤ CLg * ‖y - x‖ := by
      rw [← ContinuousLinearMap.sub_comp]
      calc ‖(actFDeriv (head.eval y) - actFDeriv (head.eval x)).comp (affineLinearCLM head)‖
          ≤ (2 * ‖head.eval y - head.eval x‖) * (m' : ℝ) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (norm_actFDeriv_sub_le _ _) hhead_norm (norm_nonneg _) (by positivity))
        _ ≤ (2 * ((m' : ℝ) * ‖y - x‖)) * (m' : ℝ) := by
            have := norm_eval_sub_le hθ₁ x y; gcongr
        _ = CLg * ‖y - x‖ := by dsimp [CLg]; ring
    obtain ⟨hval_t, hgrad_t, hlip_t⟩ := ht θ₂ hθ₂ (g x) (g y) hgx hgy
    refine ⟨hval_t, ?_, ?_⟩
    · rw [hfderiv_comp x]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hgrad_t (hDg_norm x hux) (norm_nonneg _) hBg)
    · rw [hfderiv_comp y, hfderiv_comp x]
      set Dgx := (actFDeriv (head.eval x)).comp (affineLinearCLM head)
      set Dgy := (actFDeriv (head.eval y)).comp (affineLinearCLM head)
      have hsplit : (fderiv ℝ h (g y)).comp Dgy - (fderiv ℝ h (g x)).comp Dgx =
          (fderiv ℝ h (g y) - fderiv ℝ h (g x)).comp Dgy +
            (fderiv ℝ h (g x)).comp (Dgy - Dgx) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
      rw [hsplit]
      have h1 : ‖(fderiv ℝ h (g y) - fderiv ℝ h (g x)).comp Dgy‖ ≤
          L_grad_t * Cg ^ 2 * ‖y - x‖ := by
        calc ‖(fderiv ℝ h (g y) - fderiv ℝ h (g x)).comp Dgy‖
            ≤ (L_grad_t * ‖g y - g x‖) * Cg :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul hlip_t (hDg_norm y huy) (norm_nonneg _) (by positivity))
          _ ≤ (L_grad_t * (Cg * ‖y - x‖)) * Cg := by gcongr
          _ = L_grad_t * Cg ^ 2 * ‖y - x‖ := by ring
      have h2 : ‖(fderiv ℝ h (g x)).comp (Dgy - Dgx)‖ ≤ B_grad_t * CLg * ‖y - x‖ := by
        calc ‖(fderiv ℝ h (g x)).comp (Dgy - Dgx)‖
            ≤ B_grad_t * (CLg * ‖y - x‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul hgrad_t hDg_lip (norm_nonneg _) hBg)
          _ = B_grad_t * CLg * ‖y - x‖ := by ring
      calc ‖(fderiv ℝ h (g y) - fderiv ℝ h (g x)).comp Dgy +
              (fderiv ℝ h (g x)).comp (Dgy - Dgx)‖
          ≤ L_grad_t * Cg ^ 2 * ‖y - x‖ + B_grad_t * CLg * ‖y - x‖ :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = (L_grad_t * Cg ^ 2 + B_grad_t * CLg) * ‖y - x‖ := by ring

/-- **Uniform `C^{1,1}` bounds for scalar RePU network realizations on `EuclideanSpace ℝ (Fin d)`**:
for any fixed architecture `c₀ : ANNChain d 1` and radius `R ≥ 0`, there exist uniform constants
`B_grad, L_grad ≥ 0` bounding `‖fderiv ℝ (annScalarRealize c₀ repu2 θ) x‖` and its Lipschitz
constant over all `θ ∈ boundedParamSet c₀.paramCount` and all `x, y : EuclideanSpace ℝ (Fin d)`
with `‖x.ofLp‖ ≤ R` and `‖y.ofLp‖ ≤ R`. -/
theorem exists_uniform_fderiv_bounds_annScalarRealize_repu2 {d : ℕ} (c₀ : ANNChain d 1)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ B_grad L_grad : ℝ,
      (0 ≤ B_grad ∧ 0 ≤ L_grad) ∧
      ∀ θ ∈ boundedParamSet c₀.paramCount,
        ∀ x y : EuclideanSpace ℝ (Fin d), ‖x.ofLp‖ ≤ R → ‖y.ofLp‖ ≤ R →
          ‖fderiv ℝ (annScalarRealize c₀ repu2 θ) x‖ ≤ B_grad ∧
          ‖fderiv ℝ (annScalarRealize c₀ repu2 θ) y -
              fderiv ℝ (annScalarRealize c₀ repu2 θ) x‖ ≤ L_grad * ‖y - x‖ := by
  obtain ⟨_, B_grad, L_grad, ⟨_, hBg, hLg⟩, hbounds⟩ :=
    exists_uniform_fderiv_bounds_bounded_repu2 c₀ hR
  refine ⟨B_grad, L_grad, ⟨hBg, hLg⟩, fun θ hθ x y hx hy ↦ ?_⟩
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  let ofLpCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hproj0_norm : ‖proj0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [proj0] using norm_le_pi_norm v (0 : Fin 1)
  have hofLp_le : ∀ z : EuclideanSpace ℝ (Fin d), ‖z.ofLp‖ ≤ ‖z‖ := fun z ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ PiLp.norm_apply_le z i
  have hofLp_norm : ‖ofLpCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    change ‖z.ofLp‖ ≤ 1 * ‖z‖; rw [one_mul]; exact hofLp_le z
  have hreal : annScalarRealize c₀ repu2 θ =
      fun z ↦ proj0 ((annChainOfParams c₀ θ).realize repu2 (ofLpCLM z)) := by
    ext z; exact annScalarRealize_def c₀ repu2 θ z
  have hdiff_c : Differentiable ℝ ((annChainOfParams c₀ θ).realize repu2) :=
    ((annChainOfParams c₀ θ).contDiff_realize contDiff_repu2).differentiable one_ne_zero
  have hfderiv_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (annScalarRealize c₀ repu2 θ) z =
        proj0.comp ((fderiv ℝ ((annChainOfParams c₀ θ).realize repu2) z.ofLp).comp ofLpCLM) :=
    fun z ↦ by
      rw [hreal]
      exact (proj0.hasFDerivAt.comp z
        ((hdiff_c z.ofLp).hasFDerivAt.comp z ofLpCLM.hasFDerivAt)).fderiv
  obtain ⟨_, hgrad, hlip⟩ := hbounds θ hθ x.ofLp y.ofLp hx hy
  refine ⟨?_, ?_⟩
  · rw [hfderiv_eq x]
    calc ‖proj0.comp ((fderiv ℝ ((annChainOfParams c₀ θ).realize repu2) x.ofLp).comp ofLpCLM)‖
        ≤ 1 * (B_grad * 1) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            mul_le_mul hproj0_norm ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hgrad hofLp_norm (norm_nonneg _) hBg)) (norm_nonneg _) zero_le_one
      _ = B_grad := by ring
  · rw [hfderiv_eq y, hfderiv_eq x, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    have hxy : ‖y.ofLp - x.ofLp‖ ≤ ‖y - x‖ := hofLp_le (y - x)
    calc ‖proj0.comp ((fderiv ℝ ((annChainOfParams c₀ θ).realize repu2) y.ofLp -
              fderiv ℝ ((annChainOfParams c₀ θ).realize repu2) x.ofLp).comp ofLpCLM)‖
        ≤ 1 * ((L_grad * ‖y.ofLp - x.ofLp‖) * 1) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            mul_le_mul hproj0_norm ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hlip hofLp_norm (norm_nonneg _) (by positivity)))
              (norm_nonneg _) zero_le_one
      _ ≤ L_grad * ‖y - x‖ := by
          rw [one_mul, mul_one]; exact mul_le_mul_of_nonneg_left hxy hLg

end UniformFDerivBounds

/-! ### 4. Bounded Parallel Sum and Architecture Equivalence -/

section BoundedParallelSum

private lemma length_single_ne_cons {m₁ n₁ m₂ k n₂ : ℕ} (L : AffineLayer m₁ n₁)
    (h : AffineLayer m₂ k) (t : ANNChain k n₂) :
    (ANNChain.single L).length ≠ (ANNChain.cons h t).length := by
  have := t.length_pos; simp; omega

/-- A chain `c : ANNChain m n` has a half-bounded last layer if its final affine layer satisfies
`|L.weight i j| ≤ 1 / 2` and `L.bias i = 0`. -/
def HasHalfBoundedLastLayer : {m n : ℕ} → ANNChain m n → Prop
  | _, _, ANNChain.single L => (∀ i j, |L.weight i j| ≤ 1 / 2) ∧ (∀ i, L.bias i = 0)
  | _, _, ANNChain.cons _ tail => HasHalfBoundedLastLayer tail

@[simp, grind =]
lemma hasHalfBoundedLastLayer_single {m n : ℕ} (L : AffineLayer m n) :
    HasHalfBoundedLastLayer (ANNChain.single L) ↔
      (∀ i j, |L.weight i j| ≤ 1 / 2) ∧ (∀ i, L.bias i = 0) := by rfl

@[simp, grind =]
lemma hasHalfBoundedLastLayer_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    HasHalfBoundedLastLayer (ANNChain.cons head tail) ↔ HasHalfBoundedLastLayer tail := by rfl

/-- Every bounded-weight chain produced by `toBoundedChain` has a half-bounded last layer. -/
theorem hasHalfBoundedLastLayer_toBoundedChain {m n : ℕ} (c : ANNChain m n) :
    HasHalfBoundedLastLayer (toBoundedChain c) := by
  induction c with
  | single L =>
    rw [toBoundedChain, hasHalfBoundedLastLayer_cons, hasHalfBoundedLastLayer_single]
    refine ⟨fun i idx ↦ ?_, fun _ ↦ rfl⟩
    dsimp [boundedLayer₂]; split_ifs
    · rw [abs_repuIdOutputWeight]
    · norm_num
  | cons head tail ih => simpa [toBoundedChain] using ih

/-- Every zero-parameter chain `annChainOfParams c 0` has a half-bounded last layer. -/
theorem hasHalfBoundedLastLayer_ofParams_zero {m n : ℕ} (c : ANNChain m n) :
    HasHalfBoundedLastLayer (annChainOfParams c 0) := by
  induction c with
  | single L =>
    change HasHalfBoundedLastLayer (ANNChain.single (affineLayerOfParams 0))
    rw [hasHalfBoundedLastLayer_single]
    exact ⟨fun i j ↦ by rw [weight_affineLayerOfParams]; norm_num,
      fun i ↦ by rw [bias_affineLayerOfParams]; rfl⟩
  | cons head tail ih =>
    change HasHalfBoundedLastLayer (annChainOfParams tail 0)
    exact ih

private lemma idRepuLayer₂_mem :
    affineLayerToParams idRepuLayer₂ ∈ boundedParamSet (1 * (4 + 1)) :=
  affineLayerToParams_mem_boundedParamSet (fun _ s ↦ repuIdOutputWeight_mem_Icc s)
    (fun _ ↦ zero_mem_Icc_unit)

private lemma hasHalfBoundedLastLayer_idRepuChain₁_comp :
    {m : ℕ} → (c : ANNChain m 1) → HasHalfBoundedLastLayer (idRepuChain₁.comp c)
  | _, ANNChain.single _ => by
    rw [ANNChain.comp_single, idRepuChain₁, ANNChain.prependComp_cons,
      hasHalfBoundedLastLayer_cons, hasHalfBoundedLastLayer_single]
    exact ⟨fun _ s ↦ by rw [show idRepuLayer₂.weight _ s = repuIdOutputWeight s from rfl,
      abs_repuIdOutputWeight], fun _ ↦ rfl⟩
  | _, ANNChain.cons _ tail => by
    rw [ANNChain.comp_cons, hasHalfBoundedLastLayer_cons]
    exact hasHalfBoundedLastLayer_idRepuChain₁_comp tail

private lemma annChainToParams_idRepuChain₁_comp_mem :
    {m : ℕ} → {c : ANNChain m 1} →
      annChainToParams c ∈ boundedParamSet c.paramCount →
      HasHalfBoundedLastLayer c →
      annChainToParams (idRepuChain₁.comp c) ∈ boundedParamSet (idRepuChain₁.comp c).paramCount
  | _, ANNChain.single L, _, hh => by
    rw [hasHalfBoundedLastLayer_single] at hh
    rw [ANNChain.comp_single, idRepuChain₁, ANNChain.prependComp_cons]
    refine annChainToParams_cons_mem_boundedParamSet ?_ idRepuLayer₂_mem
    refine affineLayerToParams_mem_boundedParamSet (fun s j ↦ ?_) (fun s ↦ ?_)
    · apply abs_le.mp; rw [AffineLayer.weight_comp]
      change |∑ r : Fin 1, idRepuLayer₁.weight s r * L.weight r j| ≤ 1
      rw [Fin.sum_univ_one]
      change |repuIdInputSign s * L.weight 0 j| ≤ 1
      rw [abs_mul, abs_repuIdInputSign, one_mul]; linarith [hh.1 0 j]
    · apply abs_le.mp; rw [AffineLayer.bias_comp]
      change |(∑ r : Fin 1, idRepuLayer₁.weight s r * L.bias r) + idRepuLayer₁.bias s| ≤ 1
      rw [Fin.sum_univ_one, hh.2 0, mul_zero, zero_add]
      change |repuIdInputSign s * repuIdBiasShift s| ≤ 1
      rw [abs_mul, abs_repuIdInputSign, abs_repuIdBiasShift]; norm_num
  | _, ANNChain.cons _ _, hb, hh =>
    annChainToParams_cons_mem_boundedParamSet (head_bounded_of_cons hb)
      (annChainToParams_idRepuChain₁_comp_mem (tail_bounded_of_cons hb)
        ((hasHalfBoundedLastLayer_cons _ _).mp hh))

/-- Depth extension via `extendRepuChain₁` preserves `HasHalfBoundedLastLayer`. -/
theorem hasHalfBoundedLastLayer_extendRepuChain₁ {d : ℕ} {c : ANNChain d 1}
    (hh : HasHalfBoundedLastLayer c) (k : ℕ) :
    HasHalfBoundedLastLayer (extendRepuChain₁ c k) := by
  cases k with
  | zero => exact hh
  | succ _ => exact hasHalfBoundedLastLayer_idRepuChain₁_comp _

/-- Depth extension via `extendRepuChain₁` preserves membership in `boundedParamSet` whenever the
starting chain is bounded and has a half-bounded last layer. -/
theorem annChainToParams_extendRepuChain₁_mem_boundedParamSet {d : ℕ} {c : ANNChain d 1}
    (hb : annChainToParams c ∈ boundedParamSet c.paramCount)
    (hh : HasHalfBoundedLastLayer c) (k : ℕ) :
    annChainToParams (extendRepuChain₁ c k) ∈
      boundedParamSet (extendRepuChain₁ c k).paramCount := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    exact annChainToParams_idRepuChain₁_comp_mem ih (hasHalfBoundedLastLayer_extendRepuChain₁ hh k)

/-- Inductive architecture equivalence between two chains `c₁, c₂ : ANNChain m n` with identical
layer-width tuples. -/
inductive SameArch : {m n : ℕ} → ANNChain m n → ANNChain m n → Prop
  | single {m n : ℕ} (L₁ L₂ : AffineLayer m n) :
      SameArch (ANNChain.single L₁) (ANNChain.single L₂)
  | cons {m k n : ℕ} (head₁ head₂ : AffineLayer m k) {tail₁ tail₂ : ANNChain k n} :
      SameArch tail₁ tail₂ → SameArch (ANNChain.cons head₁ tail₁) (ANNChain.cons head₂ tail₂)

theorem SameArch.refl {m n : ℕ} (c : ANNChain m n) : SameArch c c := by
  induction c with
  | single L => exact .single L L
  | cons head _ ih => exact .cons head head ih

theorem SameArch.symm {m n : ℕ} {c₁ c₂ : ANNChain m n} (h : SameArch c₁ c₂) :
    SameArch c₂ c₁ := by
  induction h with
  | single L₁ L₂ => exact .single L₂ L₁
  | cons head₁ head₂ _ ih => exact .cons head₂ head₁ ih

theorem SameArch.length_eq {m n : ℕ} {c₁ c₂ : ANNChain m n} (h : SameArch c₁ c₂) :
    c₁.length = c₂.length := by
  induction h with
  | single _ _ => rfl
  | cons _ _ _ ih => simp [ih]

theorem SameArch.ofParams_right {m n : ℕ} (c : ANNChain m n) (θ : Fin c.paramCount → ℝ) :
    SameArch c (annChainOfParams c θ) := by
  induction c with
  | single L => exact .single L _
  | cons head _ ih => exact .cons head _ (ih _)

/-- If `SameArch c₁ c₂` and `c₂` has all parameters in `[-1, 1]`, then `c₂` can be obtained by
reparameterizing `c₁` with a bounded parameter vector `θ ∈ boundedParamSet c₁.paramCount`. -/
theorem SameArch.exists_bounded_ofParams {m n : ℕ} {c₁ c₂ : ANNChain m n}
    (h : SameArch c₁ c₂) (hb : annChainToParams c₂ ∈ boundedParamSet c₂.paramCount) :
    ∃ θ ∈ boundedParamSet c₁.paramCount, annChainOfParams c₁ θ = c₂ := by
  induction h with
  | single L₁ L₂ =>
    refine ⟨affineLayerToParams L₂, hb, ?_⟩
    change ANNChain.single (affineLayerOfParams (affineLayerToParams L₂)) = ANNChain.single L₂
    rw [ofParams_affineLayerToParams]
  | @cons m' k' n' head₁ head₂ t₁ t₂ _ ih =>
    obtain ⟨θt, hθt, heqt⟩ := ih (tail_bounded_of_cons hb)
    let θ : Fin (k' * (m' + 1) + t₁.paramCount) → ℝ :=
      Fin.addCases (affineLayerToParams head₂) θt
    refine ⟨θ, fun (p : Fin (k' * (m' + 1) + t₁.paramCount)) ↦
      Fin.addCases (motive := fun q ↦ θ q ∈ Set.Icc (-1 : ℝ) 1)
        (fun p₁ ↦ by simp only [θ, Fin.addCases_left]; exact head_bounded_of_cons hb p₁)
        (fun p₂ ↦ by simp only [θ, Fin.addCases_right]; exact hθt p₂) p, ?_⟩
    change ANNChain.cons (affineLayerOfParams fun p ↦ θ (Fin.castAdd t₁.paramCount p))
      (annChainOfParams t₁ fun q ↦ θ (Fin.natAdd (k' * (m' + 1)) q)) = ANNChain.cons head₂ t₂
    simp [θ, heqt]

private lemma SameArch.idRepuChain₁_comp :
    {m : ℕ} → {c₁ c₂ : ANNChain m 1} → SameArch c₁ c₂ →
      SameArch (idRepuChain₁.comp c₁) (idRepuChain₁.comp c₂)
  | _, _, _, SameArch.single _ _ => by
    rw [ANNChain.comp_single, ANNChain.comp_single, idRepuChain₁,
      ANNChain.prependComp_cons, ANNChain.prependComp_cons]
    exact .cons _ _ (.single _ _)
  | _, _, _, SameArch.cons _ _ ht => by
    rw [ANNChain.comp_cons, ANNChain.comp_cons]; exact .cons _ _ ht.idRepuChain₁_comp

theorem SameArch.extendRepuChain₁ {d : ℕ} {c₁ c₂ : ANNChain d 1} (h : SameArch c₁ c₂) (k : ℕ) :
    SameArch (extendRepuChain₁ c₁ k) (extendRepuChain₁ c₂ k) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih.idRepuChain₁_comp

private def vstackLayer {d k₁ k₂ : ℕ} (L₁ : AffineLayer d k₁) (L₂ : AffineLayer d k₂) :
    AffineLayer d (k₁ + k₂) where
  weight i j := Fin.addCases (fun i₁ ↦ L₁.weight i₁ j) (fun i₂ ↦ L₂.weight i₂ j) i
  bias i := Fin.addCases L₁.bias L₂.bias i

private lemma eval_vstackLayer {d k₁ k₂ : ℕ} (L₁ : AffineLayer d k₁) (L₂ : AffineLayer d k₂)
    (x : Fin d → ℝ) : (vstackLayer L₁ L₂).eval x = Fin.append (L₁.eval x) (L₂.eval x) := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · rw [AffineLayer.eval_apply, Fin.append_left, AffineLayer.eval_apply]
    simp [vstackLayer, Matrix.mulVec, dotProduct]
  · rw [AffineLayer.eval_apply, Fin.append_right, AffineLayer.eval_apply]
    simp [vstackLayer, Matrix.mulVec, dotProduct]

private lemma vstackLayer_mem {d k₁ k₂ : ℕ} {L₁ : AffineLayer d k₁} {L₂ : AffineLayer d k₂}
    (h₁ : affineLayerToParams L₁ ∈ boundedParamSet (k₁ * (d + 1)))
    (h₂ : affineLayerToParams L₂ ∈ boundedParamSet (k₂ * (d + 1))) :
    affineLayerToParams (vstackLayer L₁ L₂) ∈ boundedParamSet ((k₁ + k₂) * (d + 1)) :=
  affineLayerToParams_mem_boundedParamSet
    (fun i j ↦ Fin.addCases (motive := fun q ↦ (vstackLayer L₁ L₂).weight q j ∈ Set.Icc (-1) 1)
      (fun i₁ ↦ by simpa [vstackLayer] using weight_mem_Icc_of_bounded h₁ i₁ j)
      (fun i₂ ↦ by simpa [vstackLayer] using weight_mem_Icc_of_bounded h₂ i₂ j) i)
    (fun i ↦ Fin.addCases (motive := fun q ↦ (vstackLayer L₁ L₂).bias q ∈ Set.Icc (-1) 1)
      (fun i₁ ↦ by simpa [vstackLayer] using bias_mem_Icc_of_bounded h₁ i₁)
      (fun i₂ ↦ by simpa [vstackLayer] using bias_mem_Icc_of_bounded h₂ i₂) i)

private def hsumLayer {m₁ m₂ : ℕ} (L₁ : AffineLayer m₁ 1) (L₂ : AffineLayer m₂ 1) :
    AffineLayer (m₁ + m₂) 1 where
  weight i j := Fin.addCases (fun j₁ ↦ L₁.weight i j₁) (fun j₂ ↦ L₂.weight i j₂) j
  bias i := L₁.bias i + L₂.bias i

private lemma eval_hsumLayer {m₁ m₂ : ℕ} (L₁ : AffineLayer m₁ 1) (L₂ : AffineLayer m₂ 1)
    (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (hsumLayer L₁ L₂).eval (Fin.append x₁ x₂) 0 = L₁.eval x₁ 0 + L₂.eval x₂ 0 := by
  rw [AffineLayer.eval_apply, AffineLayer.eval_apply, AffineLayer.eval_apply]
  dsimp [hsumLayer, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]; ring

private lemma hsumLayer_mem {m₁ m₂ : ℕ} {L₁ : AffineLayer m₁ 1} {L₂ : AffineLayer m₂ 1}
    (h₁ : affineLayerToParams L₁ ∈ boundedParamSet (1 * (m₁ + 1)))
    (h₂ : affineLayerToParams L₂ ∈ boundedParamSet (1 * (m₂ + 1)))
    (hb₁ : ∀ i, L₁.bias i = 0) (hb₂ : ∀ i, L₂.bias i = 0) :
    affineLayerToParams (hsumLayer L₁ L₂) ∈ boundedParamSet (1 * (m₁ + m₂ + 1)) :=
  affineLayerToParams_mem_boundedParamSet
    (fun i j ↦ Fin.addCases (motive := fun q ↦ (hsumLayer L₁ L₂).weight i q ∈ Set.Icc (-1) 1)
      (fun j₁ ↦ by simpa [hsumLayer] using weight_mem_Icc_of_bounded h₁ i j₁)
      (fun j₂ ↦ by simpa [hsumLayer] using weight_mem_Icc_of_bounded h₂ i j₂) j)
    (fun i ↦ by dsimp [hsumLayer]; rw [hb₁ i, hb₂ i, add_zero]; exact zero_mem_Icc_unit)

private def addLayer {d : ℕ} (L₁ L₂ : AffineLayer d 1) : AffineLayer d 1 where
  weight := L₁.weight + L₂.weight
  bias := L₁.bias + L₂.bias

private lemma eval_addLayer {d : ℕ} (L₁ L₂ : AffineLayer d 1) (x : Fin d → ℝ) :
    (addLayer L₁ L₂).eval x 0 = L₁.eval x 0 + L₂.eval x 0 := by
  rw [AffineLayer.eval_apply, AffineLayer.eval_apply, AffineLayer.eval_apply]
  dsimp [addLayer, Matrix.mulVec, dotProduct]; simp only [add_mul, Finset.sum_add_distrib]; ring

private lemma addLayer_mem {d : ℕ} {L₁ L₂ : AffineLayer d 1}
    (hh₁ : HasHalfBoundedLastLayer (ANNChain.single L₁))
    (hh₂ : HasHalfBoundedLastLayer (ANNChain.single L₂)) :
    affineLayerToParams (addLayer L₁ L₂) ∈ boundedParamSet (1 * (d + 1)) := by
  rw [hasHalfBoundedLastLayer_single] at hh₁ hh₂
  refine affineLayerToParams_mem_boundedParamSet (fun i j ↦ ?_) (fun i ↦ ?_)
  · apply abs_le.mp; dsimp [addLayer]
    linarith [abs_add_le (L₁.weight i j) (L₂.weight i j), hh₁.1 i j, hh₂.1 i j]
  · dsimp [addLayer]; rw [hh₁.2 i, hh₂.2 i, add_zero]; exact zero_mem_Icc_unit

private lemma parallel₂_weight_eq {m₁ n₁ m₂ n₂ : ℕ} (L₁ : AffineLayer m₁ n₁)
    (L₂ : AffineLayer m₂ n₂) (i : Fin (n₁ + n₂)) (j : Fin (m₁ + m₂)) :
    (L₁.parallel₂ L₂).weight i j =
      Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ L₁.weight i₁ j₁) (fun _ ↦ 0) j)
        (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ L₂.weight i₂ j₂) j) i := rfl

private lemma parallel₂_bias_eq {m₁ n₁ m₂ n₂ : ℕ} (L₁ : AffineLayer m₁ n₁)
    (L₂ : AffineLayer m₂ n₂) : (L₁.parallel₂ L₂).bias = Fin.append L₁.bias L₂.bias := rfl

private lemma parallel₂_mem {m₁ n₁ m₂ n₂ : ℕ} {L₁ : AffineLayer m₁ n₁} {L₂ : AffineLayer m₂ n₂}
    (h₁ : affineLayerToParams L₁ ∈ boundedParamSet (n₁ * (m₁ + 1)))
    (h₂ : affineLayerToParams L₂ ∈ boundedParamSet (n₂ * (m₂ + 1))) :
    affineLayerToParams (L₁.parallel₂ L₂) ∈ boundedParamSet ((n₁ + n₂) * (m₁ + m₂ + 1)) := by
  refine affineLayerToParams_mem_boundedParamSet (fun i j ↦ ?_) (fun i ↦ ?_)
  · rw [parallel₂_weight_eq]
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simpa using weight_mem_Icc_of_bounded h₁ i₁ j₁
    · simp
    · simp
    · simpa using weight_mem_Icc_of_bounded h₂ i₂ j₂
  · rw [parallel₂_bias_eq]
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa using bias_mem_Icc_of_bounded h₁ i₁
    · simpa using bias_mem_Icc_of_bounded h₂ i₂

private def parallelSumTail :
    {m₁ m₂ : ℕ} → (t₁ : ANNChain m₁ 1) → (t₂ : ANNChain m₂ 1) →
      t₁.length = t₂.length → ANNChain (m₁ + m₂) 1
  | _, _, ANNChain.single L₁, ANNChain.single L₂, _ => ANNChain.single (hsumLayer L₁ L₂)
  | _, _, ANNChain.cons h₁ t₁, ANNChain.cons h₂ t₂, hlen =>
      ANNChain.cons (h₁.parallel₂ h₂) (parallelSumTail t₁ t₂ (by simpa using hlen))
  | _, _, ANNChain.single L, ANNChain.cons h t, hlen => absurd hlen (length_single_ne_cons L h t)
  | _, _, ANNChain.cons h t, ANNChain.single L, hlen =>
      absurd hlen.symm (length_single_ne_cons L h t)

private lemma realize_parallelSumTail :
    {m₁ m₂ : ℕ} → (t₁ : ANNChain m₁ 1) → (t₂ : ANNChain m₂ 1) → (hlen : t₁.length = t₂.length) →
      (a : ℝ → ℝ) → (x₁ : Fin m₁ → ℝ) → (x₂ : Fin m₂ → ℝ) →
      (parallelSumTail t₁ t₂ hlen).realize a (Fin.append x₁ x₂) 0 =
        t₁.realize a x₁ 0 + t₂.realize a x₂ 0
  | _, _, ANNChain.single L₁, ANNChain.single L₂, _, _, x₁, x₂ => by
    simp only [parallelSumTail, ANNChain.realize_single]; exact eval_hsumLayer L₁ L₂ x₁ x₂
  | _, _, ANNChain.cons _ t₁, ANNChain.cons _ t₂, hlen, a, _, _ => by
    simp only [parallelSumTail, ANNChain.realize_cons, AffineLayer.eval_parallel₂,
      multidimAct_append]
    exact realize_parallelSumTail t₁ t₂ (by simpa using hlen) a _ _
  | _, _, ANNChain.single L, ANNChain.cons h t, hlen, _, _, _ =>
      absurd hlen (length_single_ne_cons L h t)
  | _, _, ANNChain.cons h t, ANNChain.single L, hlen, _, _, _ =>
      absurd hlen.symm (length_single_ne_cons L h t)

private lemma parallelSumTail_mem :
    {m₁ m₂ : ℕ} → {t₁ : ANNChain m₁ 1} → {t₂ : ANNChain m₂ 1} → (hlen : t₁.length = t₂.length) →
      annChainToParams t₁ ∈ boundedParamSet t₁.paramCount →
      annChainToParams t₂ ∈ boundedParamSet t₂.paramCount →
      HasHalfBoundedLastLayer t₁ → HasHalfBoundedLastLayer t₂ →
      annChainToParams (parallelSumTail t₁ t₂ hlen) ∈
        boundedParamSet (parallelSumTail t₁ t₂ hlen).paramCount
  | _, _, ANNChain.single L₁, ANNChain.single L₂, hlen, hb₁, hb₂, hh₁, hh₂ => by
    rw [show parallelSumTail (ANNChain.single L₁) (ANNChain.single L₂) hlen =
        ANNChain.single (hsumLayer L₁ L₂) by rw [parallelSumTail], annChainToParams_single]
    exact hsumLayer_mem hb₁ hb₂ ((hasHalfBoundedLastLayer_single L₁).mp hh₁).2
      ((hasHalfBoundedLastLayer_single L₂).mp hh₂).2
  | _, _, ANNChain.cons h₁ t₁, ANNChain.cons h₂ t₂, hlen, hb₁, hb₂, hh₁, hh₂ => by
    rw [show parallelSumTail (ANNChain.cons h₁ t₁) (ANNChain.cons h₂ t₂) hlen =
        ANNChain.cons (h₁.parallel₂ h₂) (parallelSumTail t₁ t₂ (by simpa using hlen)) by
      rw [parallelSumTail]]
    exact annChainToParams_cons_mem_boundedParamSet
      (parallel₂_mem (head_bounded_of_cons hb₁) (head_bounded_of_cons hb₂))
      (parallelSumTail_mem (by simpa using hlen)
        (tail_bounded_of_cons hb₁) (tail_bounded_of_cons hb₂)
        ((hasHalfBoundedLastLayer_cons _ _).mp hh₁) ((hasHalfBoundedLastLayer_cons _ _).mp hh₂))
  | _, _, ANNChain.single L, ANNChain.cons h t, hlen, _, _, _, _ =>
      absurd hlen (length_single_ne_cons L h t)
  | _, _, ANNChain.cons h t, ANNChain.single L, hlen, _, _, _, _ =>
      absurd hlen.symm (length_single_ne_cons L h t)

private lemma hasHalfBoundedLastLayer_parallelSumTail :
    {m₁ m₂ : ℕ} → {t₁ : ANNChain m₁ 1} → {t₂ : ANNChain m₂ 1} → (hlen : t₁.length = t₂.length) →
      HasHalfBoundedLastLayer t₁ → HasHalfBoundedLastLayer t₂ →
      HasHalfBoundedLastLayer (parallelSumTail t₁ t₂ hlen)
  | _, _, ANNChain.single L₁, ANNChain.single L₂, _, hh₁, hh₂ => by
    rw [hasHalfBoundedLastLayer_single] at hh₁ hh₂
    rw [parallelSumTail, hasHalfBoundedLastLayer_single]
    exact ⟨fun i j ↦ Fin.addCases (motive := fun q ↦ |(hsumLayer L₁ L₂).weight i q| ≤ 1 / 2)
      (fun j₁ ↦ by simpa [hsumLayer] using hh₁.1 i j₁)
      (fun j₂ ↦ by simpa [hsumLayer] using hh₂.1 i j₂) j,
      fun i ↦ by dsimp [hsumLayer]; rw [hh₁.2 i, hh₂.2 i, add_zero]⟩
  | _, _, ANNChain.cons _ _, ANNChain.cons _ _, hlen, hh₁, hh₂ => by
    simp only [parallelSumTail, hasHalfBoundedLastLayer_cons]
    exact hasHalfBoundedLastLayer_parallelSumTail (by simpa using hlen)
      ((hasHalfBoundedLastLayer_cons _ _).mp hh₁) ((hasHalfBoundedLastLayer_cons _ _).mp hh₂)
  | _, _, ANNChain.single L, ANNChain.cons h t, hlen, _, _ =>
      absurd hlen (length_single_ne_cons L h t)
  | _, _, ANNChain.cons h t, ANNChain.single L, hlen, _, _ =>
      absurd hlen.symm (length_single_ne_cons L h t)

private lemma SameArch.parallelSumTail :
    {m₁ m₂ : ℕ} → {t₁ t₁' : ANNChain m₁ 1} → {t₂ t₂' : ANNChain m₂ 1} →
      SameArch t₁ t₁' → SameArch t₂ t₂' →
      (hlen : t₁.length = t₂.length) → (hlen' : t₁'.length = t₂'.length) →
      SameArch (parallelSumTail t₁ t₂ hlen) (parallelSumTail t₁' t₂' hlen')
  | _, _, _, _, _, _, SameArch.single _ _, SameArch.single _ _, _, _ => by
    simp only [Papers.arxiv_2109_13359.parallelSumTail]; exact .single _ _
  | _, _, _, _, _, _, SameArch.cons _ _ ht₁, SameArch.cons _ _ ht₂, hlen, hlen' => by
    simp only [Papers.arxiv_2109_13359.parallelSumTail]
    exact .cons _ _ (ht₁.parallelSumTail ht₂ (by simpa using hlen) (by simpa using hlen'))
  | _, _, _, _, _, _, SameArch.single L _, SameArch.cons h _ _, hlen, _ =>
      absurd hlen (length_single_ne_cons L h _)
  | _, _, _, _, _, _, SameArch.cons h _ _, SameArch.single L _, hlen, _ =>
      absurd hlen.symm (length_single_ne_cons L h _)

/-- Parallel sum of two equal-length scalar-output chains `c₁, c₂ : ANNChain d 1`: for length `≥ 2`,
stacks the first layers vertically, parallelizes middle layers with `AffineLayer.parallel₂`, and
sums the final layers horizontally; for length `1`, adds the two affine layers directly. -/
def parallelAddSameLen {d : ℕ} :
    (c₁ c₂ : ANNChain d 1) → c₁.length = c₂.length → ANNChain d 1
  | ANNChain.single L₁, ANNChain.single L₂, _ => ANNChain.single (addLayer L₁ L₂)
  | ANNChain.cons h₁ t₁, ANNChain.cons h₂ t₂, hlen =>
      ANNChain.cons (vstackLayer h₁ h₂) (parallelSumTail t₁ t₂ (by simpa using hlen))
  | ANNChain.single L, ANNChain.cons h t, hlen => absurd hlen (length_single_ne_cons L h t)
  | ANNChain.cons h t, ANNChain.single L, hlen => absurd hlen.symm (length_single_ne_cons L h t)

@[simp, grind =]
theorem realize_parallelAddSameLen {d : ℕ} :
    (c₁ c₂ : ANNChain d 1) → (hlen : c₁.length = c₂.length) → (a : ℝ → ℝ) → (x : Fin d → ℝ) →
      (parallelAddSameLen c₁ c₂ hlen).realize a x 0 = c₁.realize a x 0 + c₂.realize a x 0
  | ANNChain.single L₁, ANNChain.single L₂, _, _, x => by
    simp only [parallelAddSameLen, ANNChain.realize_single]; exact eval_addLayer L₁ L₂ x
  | ANNChain.cons _ t₁, ANNChain.cons _ t₂, hlen, a, _ => by
    simp only [parallelAddSameLen, ANNChain.realize_cons, eval_vstackLayer, multidimAct_append]
    exact realize_parallelSumTail t₁ t₂ (by simpa using hlen) a _ _
  | ANNChain.single L, ANNChain.cons h t, hlen, _, _ => absurd hlen (length_single_ne_cons L h t)
  | ANNChain.cons h t, ANNChain.single L, hlen, _, _ =>
      absurd hlen.symm (length_single_ne_cons L h t)

theorem annChainToParams_parallelAddSameLen_mem_boundedParamSet {d : ℕ} :
    {c₁ c₂ : ANNChain d 1} → (hlen : c₁.length = c₂.length) →
      annChainToParams c₁ ∈ boundedParamSet c₁.paramCount →
      annChainToParams c₂ ∈ boundedParamSet c₂.paramCount →
      HasHalfBoundedLastLayer c₁ → HasHalfBoundedLastLayer c₂ →
      annChainToParams (parallelAddSameLen c₁ c₂ hlen) ∈
        boundedParamSet (parallelAddSameLen c₁ c₂ hlen).paramCount
  | ANNChain.single _, ANNChain.single _, _, _, _, hh₁, hh₂ => by
    simp only [parallelAddSameLen, annChainToParams_single]; exact addLayer_mem hh₁ hh₂
  | ANNChain.cons _ _, ANNChain.cons _ _, hlen, hb₁, hb₂, hh₁, hh₂ => by
    simp only [parallelAddSameLen]
    exact annChainToParams_cons_mem_boundedParamSet
      (vstackLayer_mem (head_bounded_of_cons hb₁) (head_bounded_of_cons hb₂))
      (parallelSumTail_mem (by simpa using hlen)
        (tail_bounded_of_cons hb₁) (tail_bounded_of_cons hb₂)
        ((hasHalfBoundedLastLayer_cons _ _).mp hh₁) ((hasHalfBoundedLastLayer_cons _ _).mp hh₂))
  | ANNChain.single L, ANNChain.cons h t, hlen, _, _, _, _ =>
      absurd hlen (length_single_ne_cons L h t)
  | ANNChain.cons h t, ANNChain.single L, hlen, _, _, _, _ =>
      absurd hlen.symm (length_single_ne_cons L h t)

private lemma hasHalfBoundedLastLayer_parallelAddSameLen {d : ℕ} :
    {c₁ c₂ : ANNChain d 1} → (hlen : c₁.length = c₂.length) → 2 ≤ c₁.length →
      HasHalfBoundedLastLayer c₁ → HasHalfBoundedLastLayer c₂ →
      HasHalfBoundedLastLayer (parallelAddSameLen c₁ c₂ hlen)
  | ANNChain.single _, _, _, h2, _, _ => by simp at h2
  | ANNChain.cons _ _, ANNChain.cons _ _, hlen, _, hh₁, hh₂ => by
    simp only [parallelAddSameLen, hasHalfBoundedLastLayer_cons]
    exact hasHalfBoundedLastLayer_parallelSumTail (by simpa using hlen)
      ((hasHalfBoundedLastLayer_cons _ _).mp hh₁) ((hasHalfBoundedLastLayer_cons _ _).mp hh₂)
  | ANNChain.cons h t, ANNChain.single L, hlen, _, _, _ =>
      absurd hlen.symm (length_single_ne_cons L h t)

theorem SameArch.parallelAddSameLen {d : ℕ} :
    {c₁ c₁' c₂ c₂' : ANNChain d 1} → SameArch c₁ c₁' → SameArch c₂ c₂' →
      (hlen : c₁.length = c₂.length) → (hlen' : c₁'.length = c₂'.length) →
      SameArch (parallelAddSameLen c₁ c₂ hlen) (parallelAddSameLen c₁' c₂' hlen')
  | _, _, _, _, SameArch.single _ _, SameArch.single _ _, _, _ => by
    simp only [Papers.arxiv_2109_13359.parallelAddSameLen]; exact .single _ _
  | _, _, _, _, SameArch.cons _ _ ht₁, SameArch.cons _ _ ht₂, hlen, hlen' => by
    simp only [Papers.arxiv_2109_13359.parallelAddSameLen]
    exact .cons _ _ (ht₁.parallelSumTail ht₂ (by simpa using hlen) (by simpa using hlen'))
  | _, _, _, _, SameArch.single L _, SameArch.cons h _ _, hlen, _ =>
      absurd hlen (length_single_ne_cons L h _)
  | _, _, _, _, SameArch.cons h _ _, SameArch.single L _, hlen, _ =>
      absurd hlen.symm (length_single_ne_cons L h _)

/-- Bounded parallel sum of arbitrary scalar-output RePU chains `c₁, c₂ : ANNChain d 1`: pads both
chains to common depth `max 2 (max c₁.length c₂.length)` using `extendRepuChain₁` and combines
them via `parallelAddSameLen`. -/
def parallelAddBounded {d : ℕ} (c₁ c₂ : ANNChain d 1) : ANNChain d 1 :=
  let L := max 2 (max c₁.length c₂.length)
  let c₁' := extendRepuChain₁ c₁ (L - c₁.length)
  let c₂' := extendRepuChain₁ c₂ (L - c₂.length)
  have hlen : c₁'.length = c₂'.length := by simp only [c₁', c₂', length_extendRepuChain₁, L]; omega
  parallelAddSameLen c₁' c₂' hlen

@[simp, grind =]
theorem realize_parallelAddBounded {d : ℕ} (c₁ c₂ : ANNChain d 1) (x : Fin d → ℝ) :
    (parallelAddBounded c₁ c₂).realize repu2 x 0 =
      c₁.realize repu2 x 0 + c₂.realize repu2 x 0 := by
  dsimp only [parallelAddBounded]
  rw [realize_parallelAddSameLen, realize_extendRepuChain₁, realize_extendRepuChain₁]

/-- If `c₁` and `c₂` have `[-1, 1]`-bounded parameters and half-bounded last layers, then
`parallelAddBounded c₁ c₂` also has all parameters in `[-1, 1]`. -/
theorem annChainToParams_parallelAddBounded_mem_boundedParamSet {d : ℕ}
    {c₁ c₂ : ANNChain d 1}
    (hb₁ : annChainToParams c₁ ∈ boundedParamSet c₁.paramCount)
    (hb₂ : annChainToParams c₂ ∈ boundedParamSet c₂.paramCount)
    (hh₁ : HasHalfBoundedLastLayer c₁) (hh₂ : HasHalfBoundedLastLayer c₂) :
    annChainToParams (parallelAddBounded c₁ c₂) ∈
      boundedParamSet (parallelAddBounded c₁ c₂).paramCount := by
  dsimp only [parallelAddBounded]
  exact annChainToParams_parallelAddSameLen_mem_boundedParamSet _
    (annChainToParams_extendRepuChain₁_mem_boundedParamSet hb₁ hh₁ _)
    (annChainToParams_extendRepuChain₁_mem_boundedParamSet hb₂ hh₂ _)
    (hasHalfBoundedLastLayer_extendRepuChain₁ hh₁ _)
    (hasHalfBoundedLastLayer_extendRepuChain₁ hh₂ _)

/-- `parallelAddBounded` preserves `HasHalfBoundedLastLayer`. -/
theorem hasHalfBoundedLastLayer_parallelAddBounded {d : ℕ} {c₁ c₂ : ANNChain d 1}
    (hh₁ : HasHalfBoundedLastLayer c₁) (hh₂ : HasHalfBoundedLastLayer c₂) :
    HasHalfBoundedLastLayer (parallelAddBounded c₁ c₂) := by
  dsimp only [parallelAddBounded]
  refine hasHalfBoundedLastLayer_parallelAddSameLen _ ?_
    (hasHalfBoundedLastLayer_extendRepuChain₁ hh₁ _)
    (hasHalfBoundedLastLayer_extendRepuChain₁ hh₂ _)
  simp only [length_extendRepuChain₁]; omega

/-- `parallelAddBounded` respects architecture equivalence `SameArch`. -/
theorem SameArch.parallelAddBounded {d : ℕ} {c₁ c₁' c₂ c₂' : ANNChain d 1}
    (h₁ : SameArch c₁ c₁') (h₂ : SameArch c₂ c₂') :
    SameArch (parallelAddBounded c₁ c₂) (parallelAddBounded c₁' c₂') := by
  dsimp only [Papers.arxiv_2109_13359.parallelAddBounded]
  refine SameArch.parallelAddSameLen ?_ ?_ _ _
  · rw [show max 2 (max c₁.length c₂.length) - c₁.length =
      max 2 (max c₁'.length c₂'.length) - c₁'.length by rw [h₁.length_eq, h₂.length_eq]]
    exact h₁.extendRepuChain₁ _
  · rw [show max 2 (max c₁.length c₂.length) - c₂.length =
      max 2 (max c₁'.length c₂'.length) - c₂'.length by rw [h₁.length_eq, h₂.length_eq]]
    exact h₂.extendRepuChain₁ _

end BoundedParallelSum

end

end Papers.arxiv_2109_13359
