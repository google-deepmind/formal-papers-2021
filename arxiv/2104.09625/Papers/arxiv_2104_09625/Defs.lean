module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chang, Liu Liu, Tieyong Zeng, "Finite
   Difference Nets: A Deep Recurrent Framework for Solving Evolution PDEs", arXiv:2104.09625,
   https://arxiv.org/abs/2104.09625. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Finite Difference Nets: Core Definitions, Matrix Reformulation, and Conservation Laws

Formalization of Sections 2.1–2.2 of Cheng Chang, Liu Liu, and Tieyong Zeng, *Finite Difference
Nets: A Deep Recurrent Framework for Solving Evolution PDEs* (`arXiv:2104.09625`, `CC0 1.0`):

1. **Finite-difference stencil update** (`fdStencilStep`): linearity in the previous field,
   constant preservation when weights sum to `1`, and $L^\infty$ convex stability.
2. **One-dimensional convolution vs. finite differences**:
   - `conv1DLiteral`: the literal expression written in Section 2.1 (`I x * K (y - x)`), together
     with a compiling counterexample (`erratum_conv1DLiteral_cannot_realize_fd_stencil`) showing
     that evaluating `I` at `x` rather than `y` prevents realization of difference stencils such
     as `I 1 - I 0`.
   - `conv1DSum`: the standard stencil-weighted convolution (`I y * K (y - x)`), which realizes
     translation-invariant finite-difference schemes and bridges directly to
     `PaperLib.NeuralNetwork.Conv1DLayer.validEval`.
3. **Matrix reformulation of 1D convolutional layers**: flattening/unflattening equivalences
   `flattenSeq` / `unflattenSeq` / `flattenLinearEquiv`, explicit Toeplitz-block matrix
   `convMatrix`, fully-connected layer conversion `convToAffineLayer`, exact evaluation agreement
   `eval_convToAffineLayer`, band support `convMatrix_eq_zero_of_not_in_window`, and 1-channel
   shift invariance `convMatrix_toeplitz_shift`.
4. **Hyperbolic systems of conservation laws**: classical solutions
   `IsConservationSystemSolution` and initial-boundary value problems `IsConservationIBVP` on
   `EuclideanSpace ℝ (Fin m)` in `(x, t)` coordinates, componentwise reduction, and equivalence
   with `TauCeti.PDE.IsClassicalConservationSolution` when `m = 1`.

## Main declarations

- `Papers.arxiv_2104_09625.fdStencilStep`
- `Papers.arxiv_2104_09625.conv1DLiteral`,
  `Papers.arxiv_2104_09625.erratum_conv1DLiteral_cannot_realize_fd_stencil`,
  `Papers.arxiv_2104_09625.conv1DSum`,
  `Papers.arxiv_2104_09625.conv1DSum_eq_fdStencilStep`,
  `Papers.arxiv_2104_09625.conv1DSum_eq_conv1DLayer_validEval`
- `Papers.arxiv_2104_09625.flattenSeq`, `Papers.arxiv_2104_09625.unflattenSeq`,
  `Papers.arxiv_2104_09625.convMatrix`, `Papers.arxiv_2104_09625.convToAffineLayer`,
  `Papers.arxiv_2104_09625.eval_convToAffineLayer`,
  `Papers.arxiv_2104_09625.convMatrix_eq_zero_of_not_in_window`,
  `Papers.arxiv_2104_09625.convMatrix_toeplitz_shift`
- `Papers.arxiv_2104_09625.IsConservationSystemSolution`,
  `Papers.arxiv_2104_09625.IsConservationIBVP`,
  `Papers.arxiv_2104_09625.isConservationSystemSolution_fin_one_iff_tauCeti`

## Source correspondence

From `FD_Net_Final.tex` (`arXiv:2104.09625`, Sections 2.1–2.2):
- Eq. (1): `fdStencilStep`.
- Eq. (2): `conv1DLiteral` (discrepancy documented in `README.md#formalization-notes`) and
  `conv1DSum`.
- Section 2.1, paragraph after Figure 1: `convMatrix`, `convToAffineLayer`,
  `eval_convToAffineLayer`, `convMatrix_eq_zero_of_not_in_window`, `convMatrix_toeplitz_shift`.
- Eqs. (3)–(5): `IsConservationSystemSolution`, `IsConservationIBVP`,
  `isConservationSystemSolution_fin_one_iff_tauCeti`.

## Formalization Notes

See `README.md#formalization-notes` Item 1 regarding Eq. (2) (`I(x)` vs `I(y)`).
-/

public section

namespace Papers.arxiv_2104_09625

open scoped BigOperators

/-! ### 1. Finite-Difference Stencil Steps -/

section FiniteDifferenceStencil

/-- One explicit finite-difference time-step update
$u^{(n)}(x) = \sum_{y \in N(x)} \alpha(x, y)\, u^{(n-1)}(y)$ over a finite neighborhood `N x`. -/
@[expose] def fdStencilStep {ι : Type*} (N : ι → Finset ι) (α : ι → ι → ℝ)
    (uPrev : ι → ℝ) (x : ι) : ℝ :=
  ∑ y ∈ N x, α x y * uPrev y

/-- Definitional unfolding of `fdStencilStep`. -/
lemma fdStencilStep_def {ι : Type*} (N : ι → Finset ι) (α : ι → ι → ℝ)
    (uPrev : ι → ℝ) (x : ι) :
    fdStencilStep N α uPrev x = ∑ y ∈ N x, α x y * uPrev y := rfl

@[simp, grind =]
lemma fdStencilStep_apply {ι : Type*} (N : ι → Finset ι) (α : ι → ι → ℝ)
    (uPrev : ι → ℝ) (x : ι) :
    fdStencilStep N α uPrev x = ∑ y ∈ N x, α x y * uPrev y := rfl

/-- Applying `fdStencilStep` to the zero field returns zero. -/
@[grind =]
theorem fdStencilStep_zero {ι : Type*} (N : ι → Finset ι) (α : ι → ι → ℝ) (x : ι) :
    fdStencilStep N α 0 x = 0 := by
  simp

/-- `fdStencilStep` is additive in the previous-step field `uPrev`. -/
theorem fdStencilStep_add {ι : Type*} (N : ι → Finset ι) (α : ι → ι → ℝ)
    (u v : ι → ℝ) (x : ι) :
    fdStencilStep N α (u + v) x = fdStencilStep N α u x + fdStencilStep N α v x := by
  simp [mul_add, Finset.sum_add_distrib]

/-- `fdStencilStep` is homogeneous under scalar multiplication of `uPrev`. -/
theorem fdStencilStep_smul {ι : Type*} (N : ι → Finset ι) (α : ι → ι → ℝ)
    (r : ℝ) (u : ι → ℝ) (x : ι) :
    fdStencilStep N α (r • u) x = r * fdStencilStep N α u x := by
  simp only [fdStencilStep_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Constant preservation: if the stencil weights at `x` sum to `1`, then `fdStencilStep` preserves
every constant profile `fun _ ↦ c`. -/
theorem fdStencilStep_const {ι : Type*} (N : ι → Finset ι) (α : ι → ι → ℝ)
    {x : ι} (hsum : ∑ y ∈ N x, α x y = 1) (c : ℝ) :
    fdStencilStep N α (fun _ ↦ c) x = c := by
  rw [fdStencilStep_def, ← Finset.sum_mul, hsum, one_mul]

/-- $L^\infty$ convex stability: if the weights on `N x` are nonnegative and sum to at most `1`,
and `|uPrev y| ≤ M` on `N x` for some `M ≥ 0`, then `|fdStencilStep N α uPrev x| ≤ M`. -/
theorem abs_fdStencilStep_le {ι : Type*} (N : ι → Finset ι) (α : ι → ι → ℝ)
    (uPrev : ι → ℝ) {x : ι} {M : ℝ} (hM : 0 ≤ M)
    (hnn : ∀ y ∈ N x, 0 ≤ α x y) (hsum : ∑ y ∈ N x, α x y ≤ 1)
    (hbd : ∀ y ∈ N x, |uPrev y| ≤ M) :
    |fdStencilStep N α uPrev x| ≤ M := by
  rw [fdStencilStep_def]
  calc
    |∑ y ∈ N x, α x y * uPrev y|
        ≤ ∑ y ∈ N x, |α x y * uPrev y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y ∈ N x, α x y * |uPrev y| := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [abs_mul, abs_of_nonneg (hnn y hy)]
    _ ≤ ∑ y ∈ N x, α x y * M :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hbd y hy) (hnn y hy)
    _ = (∑ y ∈ N x, α x y) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hsum hM
    _ = M := one_mul M

end FiniteDifferenceStencil

/-! ### 2. One-Dimensional Convolution vs. Finite Differences -/

section ConvolutionComparison

/-- Literal expression written in Eq. (2) of the source preprint:
`∑ y ∈ N x, I x * K (y - x)`. -/
@[expose] def conv1DLiteral (N : ℤ → Finset ℤ) (I K : ℤ → ℝ) (x : ℤ) : ℝ :=
  ∑ y ∈ N x, I x * K (y - x)

/-- Definitional unfolding of `conv1DLiteral`. -/
lemma conv1DLiteral_def (N : ℤ → Finset ℤ) (I K : ℤ → ℝ) (x : ℤ) :
    conv1DLiteral N I K x = ∑ y ∈ N x, I x * K (y - x) := rfl

/-- `conv1DLiteral` factors `I x` out of the neighborhood sum, hence depends on `I` only through
its value at the center point `x`. -/
theorem conv1DLiteral_eq_mul_sum (N : ℤ → Finset ℤ) (I K : ℤ → ℝ) (x : ℤ) :
    conv1DLiteral N I K x = I x * ∑ y ∈ N x, K (y - x) := by
  rw [conv1DLiteral_def, Finset.mul_sum]

/-- Discrepancy witness for Eq. (2) of the source preprint: no kernel `K : ℤ → ℝ` can make
`conv1DLiteral (fun x ↦ {x, x + 1}) I K 0` realize the forward difference `I 1 - I 0` for all
fields `I : ℤ → ℝ`, because `conv1DLiteral` vanishes whenever `I 0 = 0`. -/
theorem erratum_conv1DLiteral_cannot_realize_fd_stencil :
    ¬ ∃ K : ℤ → ℝ, ∀ I : ℤ → ℝ,
      conv1DLiteral (fun x ↦ {x, x + 1}) I K 0 = I 1 - I 0 := by
  rintro ⟨K, hK⟩
  have h := hK (fun y ↦ if y = 1 then 1 else 0)
  rw [conv1DLiteral_eq_mul_sum] at h
  norm_num at h

/-- Repaired 1D stencil-weighted convolution operator
$\mathrm{Conv}(x, I; K) = \sum_{y \in N(x)} I(y)\, K(y - x)$
(replacing `I(x)` by `I(y)` in Eq. (2)). -/
@[expose] def conv1DSum (N : ℤ → Finset ℤ) (I K : ℤ → ℝ) (x : ℤ) : ℝ :=
  ∑ y ∈ N x, I y * K (y - x)

/-- Definitional unfolding of `conv1DSum`. -/
lemma conv1DSum_def (N : ℤ → Finset ℤ) (I K : ℤ → ℝ) (x : ℤ) :
    conv1DSum N I K x = ∑ y ∈ N x, I y * K (y - x) := rfl

@[simp, grind =]
lemma conv1DSum_apply (N : ℤ → Finset ℤ) (I K : ℤ → ℝ) (x : ℤ) :
    conv1DSum N I K x = ∑ y ∈ N x, I y * K (y - x) := rfl

/-- `conv1DSum` realizes every translation-invariant finite-difference stencil of the form
`fdStencilStep (fun x ↦ offsets.image (x + ·)) (fun x y ↦ coeff (y - x))`. -/
theorem conv1DSum_eq_fdStencilStep (offsets : Finset ℤ) (coeff : ℤ → ℝ)
    (I : ℤ → ℝ) (x : ℤ) :
    conv1DSum (fun z ↦ offsets.image (z + ·)) I coeff x =
      fdStencilStep (fun z ↦ offsets.image (z + ·)) (fun z y ↦ coeff (y - z)) I x := by
  rw [conv1DSum_def, fdStencilStep_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Bridge to `PaperLib.NeuralNetwork.Conv1DLayer.validEval`: a single-channel zero-bias 1D
convolutional layer `L : PaperLib.NeuralNetwork.Conv1DLayer 1 1 kSize` evaluated at `t` agrees
with `conv1DSum` over the forward window `{(t : ℤ) + k | k < kSize}` when `I` extends `x` on
`Fin seqLen`. -/
theorem conv1DSum_eq_conv1DLayer_validEval {kSize seqLen : ℕ}
    (L : PaperLib.NeuralNetwork.Conv1DLayer 1 1 kSize) (hb : L.bias = 0)
    (x : Fin seqLen → Fin 1 → ℝ) (I : ℤ → ℝ)
    (hI : ∀ s : Fin seqLen, I (s.1 : ℤ) = x s 0)
    (K : ℤ → ℝ) (hK : ∀ k : Fin kSize, K (k.1 : ℤ) = L.kernel 0 k 0)
    (t : Fin (PaperLib.NeuralNetwork.validOutLen seqLen kSize)) :
    conv1DSum (fun z ↦ (Finset.range kSize).image fun k : ℕ ↦ z + (k : ℤ)) I K (t.1 : ℤ) =
      L.validEval x t 0 := by
  have ht : t.1 < seqLen + 1 - kSize := t.2
  rw [conv1DSum_def, PaperLib.NeuralNetwork.Conv1DLayer.validEval_apply, hb, Pi.zero_apply,
    add_zero, Finset.sum_image]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_one]
    have hidx : (t.1 : ℤ) + (k.1 : ℤ) - (t.1 : ℤ) = (k.1 : ℤ) := by ring
    have hsum_cast :
        (t.1 : ℤ) + (k.1 : ℤ) = ((⟨t.1 + k.1, by omega⟩ : Fin seqLen).1 : ℤ) := by
      simp
    rw [hidx, hK k, hsum_cast, hI]
    ring
  · intro a _ b _ hab
    exact Int.ofNat.inj (add_left_cancel hab)

end ConvolutionComparison

/-! ### 3. Matrix Reformulation of 1D Convolutional Layers -/

section ConvToAffine

/-- Flatten a multichannel sequence `Fin seqLen → Fin ch → ℝ` into `Fin (seqLen * ch) → ℝ`
via `finProdFinEquiv`. -/
@[expose] def flattenSeq {seqLen ch : ℕ} (x : Fin seqLen → Fin ch → ℝ) : Fin (seqLen * ch) → ℝ :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    x p.1 p.2

/-- Unflatten a coordinate vector `Fin (seqLen * ch) → ℝ` back into `Fin seqLen → Fin ch → ℝ`. -/
@[expose] def unflattenSeq {seqLen ch : ℕ} (v : Fin (seqLen * ch) → ℝ) : Fin seqLen → Fin ch → ℝ :=
  fun t c ↦ v (finProdFinEquiv (t, c))

/-- Definitional unfolding of `flattenSeq`. -/
lemma flattenSeq_def {seqLen ch : ℕ} (x : Fin seqLen → Fin ch → ℝ) :
    flattenSeq x = fun idx ↦ x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl

/-- Definitional unfolding of `unflattenSeq`. -/
lemma unflattenSeq_def {seqLen ch : ℕ} (v : Fin (seqLen * ch) → ℝ) :
    unflattenSeq v = fun t c ↦ v (finProdFinEquiv (t, c)) := rfl

@[simp, grind =]
lemma flattenSeq_finProdFinEquiv {seqLen ch : ℕ} (x : Fin seqLen → Fin ch → ℝ)
    (t : Fin seqLen) (c : Fin ch) :
    flattenSeq x (finProdFinEquiv (t, c)) = x t c := by
  simp [flattenSeq_def]

@[simp, grind =]
lemma unflattenSeq_flattenSeq {seqLen ch : ℕ} (x : Fin seqLen → Fin ch → ℝ) :
    unflattenSeq (flattenSeq x) = x := by
  ext t c
  simp [unflattenSeq_def]

@[simp, grind =]
lemma flattenSeq_unflattenSeq {seqLen ch : ℕ} (v : Fin (seqLen * ch) → ℝ) :
    flattenSeq (unflattenSeq v) = v := by
  ext idx
  simp only [flattenSeq_def, unflattenSeq_def]
  exact congrArg v (Equiv.apply_symm_apply finProdFinEquiv idx)

/-- Linear equivalence `(Fin seqLen → Fin ch → ℝ) ≃ₗ[ℝ] (Fin (seqLen * ch) → ℝ)` given by
`flattenSeq` and `unflattenSeq`. -/
@[expose] def flattenLinearEquiv (seqLen ch : ℕ) :
    (Fin seqLen → Fin ch → ℝ) ≃ₗ[ℝ] (Fin (seqLen * ch) → ℝ) where
  toFun := flattenSeq
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := unflattenSeq
  left_inv := unflattenSeq_flattenSeq
  right_inv := flattenSeq_unflattenSeq

@[simp, grind =]
lemma flattenLinearEquiv_apply {seqLen ch : ℕ} (x : Fin seqLen → Fin ch → ℝ) :
    flattenLinearEquiv seqLen ch x = flattenSeq x := rfl

@[simp, grind =]
lemma flattenLinearEquiv_symm_apply {seqLen ch : ℕ} (v : Fin (seqLen * ch) → ℝ) :
    (flattenLinearEquiv seqLen ch).symm v = unflattenSeq v := rfl

/-- Equivalent weight matrix of a valid-mode `PaperLib.NeuralNetwork.Conv1DLayer` acting on
flattened input sequences of length `seqLen`. -/
@[expose] def convMatrix {inCh outCh kSize : ℕ}
    (L : PaperLib.NeuralNetwork.Conv1DLayer inCh outCh kSize) (seqLen : ℕ) :
    Matrix (Fin (PaperLib.NeuralNetwork.validOutLen seqLen kSize * outCh))
      (Fin (seqLen * inCh)) ℝ :=
  Matrix.of fun row col ↦
    let outIdx := finProdFinEquiv.symm row
    let inIdx := finProdFinEquiv.symm col
    if h : outIdx.1.1 ≤ inIdx.1.1 ∧ inIdx.1.1 < outIdx.1.1 + kSize then
      L.kernel outIdx.2 ⟨inIdx.1.1 - outIdx.1.1, by omega⟩ inIdx.2
    else
      0

/-- Definitional entry formula for `convMatrix`. -/
lemma convMatrix_apply {inCh outCh kSize : ℕ}
    (L : PaperLib.NeuralNetwork.Conv1DLayer inCh outCh kSize) (seqLen : ℕ)
    (row : Fin (PaperLib.NeuralNetwork.validOutLen seqLen kSize * outCh))
    (col : Fin (seqLen * inCh)) :
    convMatrix L seqLen row col =
      let outIdx := finProdFinEquiv.symm row
      let inIdx := finProdFinEquiv.symm col
      if h : outIdx.1.1 ≤ inIdx.1.1 ∧ inIdx.1.1 < outIdx.1.1 + kSize then
        L.kernel outIdx.2 ⟨inIdx.1.1 - outIdx.1.1, by omega⟩ inIdx.2
      else
        0 := rfl

/-- Special Toeplitz-banded sparsity: entries of `convMatrix` vanish outside the local kernel
window `t ≤ s < t + kSize`. -/
theorem convMatrix_eq_zero_of_not_in_window {inCh outCh kSize : ℕ}
    (L : PaperLib.NeuralNetwork.Conv1DLayer inCh outCh kSize) (seqLen : ℕ)
    (t : Fin (PaperLib.NeuralNetwork.validOutLen seqLen kSize)) (c : Fin outCh)
    (s : Fin seqLen) (i : Fin inCh) (hnot : ¬ (t.1 ≤ s.1 ∧ s.1 < t.1 + kSize)) :
    convMatrix L seqLen (finProdFinEquiv (t, c)) (finProdFinEquiv (s, i)) = 0 := by
  simp [convMatrix_apply, hnot]

/-- Toeplitz shift invariance of `convMatrix`: for every valid output position `t` and kernel
offset `k`, the matrix entry at `((t, c), (t + k, i))` depends only on `(c, k, i)` and equals
`L.kernel c k i`. -/
theorem convMatrix_toeplitz_shift {inCh outCh kSize seqLen : ℕ}
    (L : PaperLib.NeuralNetwork.Conv1DLayer inCh outCh kSize)
    (t : Fin (PaperLib.NeuralNetwork.validOutLen seqLen kSize)) (c : Fin outCh)
    (k : Fin kSize) (i : Fin inCh) :
    convMatrix L seqLen (finProdFinEquiv (t, c))
        (finProdFinEquiv
          (⟨t.1 + k.1, by
            have hk := k.2
            have ht : t.1 < seqLen + 1 - kSize := t.2
            omega⟩, i)) =
      L.kernel c k i := by
  have hk := k.2
  rw [convMatrix_apply]
  simp only [Equiv.symm_apply_apply]
  split_ifs with h
  · congr 1
    ext
    simp
  · exact absurd (by omega : t.1 ≤ t.1 + k.1 ∧ t.1 + k.1 < t.1 + kSize) h

/-- Reformulate a 1D convolutional layer `L : PaperLib.NeuralNetwork.Conv1DLayer inCh outCh kSize`
on sequences of length `seqLen` as a fully-connected `NeuralNetwork.AffineLayer` with structured
matrix `convMatrix L seqLen` and repeated channel bias. -/
@[expose] def convToAffineLayer {inCh outCh kSize : ℕ}
    (L : PaperLib.NeuralNetwork.Conv1DLayer inCh outCh kSize) (seqLen : ℕ) :
    NeuralNetwork.AffineLayer (seqLen * inCh)
      (PaperLib.NeuralNetwork.validOutLen seqLen kSize * outCh) where
  weight := convMatrix L seqLen
  bias := fun row ↦ L.bias (finProdFinEquiv.symm row).2

@[simp, grind =]
lemma convToAffineLayer_weight {inCh outCh kSize : ℕ}
    (L : PaperLib.NeuralNetwork.Conv1DLayer inCh outCh kSize) (seqLen : ℕ) :
    (convToAffineLayer L seqLen).weight = convMatrix L seqLen := rfl

@[simp, grind =]
lemma convToAffineLayer_bias {inCh outCh kSize : ℕ}
    (L : PaperLib.NeuralNetwork.Conv1DLayer inCh outCh kSize) (seqLen : ℕ)
    (row : Fin (PaperLib.NeuralNetwork.validOutLen seqLen kSize * outCh)) :
    (convToAffineLayer L seqLen).bias row = L.bias (finProdFinEquiv.symm row).2 := rfl

/-- Exact evaluation equivalence between `convToAffineLayer L seqLen` on flattened inputs and
`L.validEval` followed by flattening. -/
theorem eval_convToAffineLayer {inCh outCh kSize seqLen : ℕ}
    (L : PaperLib.NeuralNetwork.Conv1DLayer inCh outCh kSize)
    (x : Fin seqLen → Fin inCh → ℝ) :
    (convToAffineLayer L seqLen).eval (flattenSeq x) = flattenSeq (L.validEval x) := by
  ext row
  obtain ⟨⟨t, c⟩, rfl⟩ := finProdFinEquiv.surjective row
  rw [NeuralNetwork.AffineLayer.eval_apply, flattenSeq_finProdFinEquiv,
    PaperLib.NeuralNetwork.Conv1DLayer.validEval_apply]
  change (convMatrix L seqLen).mulVec (flattenSeq x) (finProdFinEquiv (t, c)) +
      L.bias (finProdFinEquiv.symm (finProdFinEquiv (t, c))).2 = _
  rw [Equiv.symm_apply_apply]
  congr 1
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp]
  rw [Fintype.sum_prod_type]
  have hrow_sum :
      (∑ s : Fin seqLen, ∑ i : Fin inCh,
        convMatrix L seqLen (finProdFinEquiv (t, c)) (finProdFinEquiv (s, i)) *
          flattenSeq x (finProdFinEquiv (s, i))) =
      ∑ k : Fin kSize, ∑ i : Fin inCh,
        L.kernel c k i * x ⟨t.1 + k.1, by
          have hk := k.2
          have ht : t.1 < seqLen + 1 - kSize := t.2
          omega⟩ i := by
    let p : Fin seqLen → Prop := fun s ↦ t.1 ≤ s.1 ∧ s.1 < t.1 + kSize
    classical
    have hfilter :
        (∑ s : Fin seqLen, ∑ i : Fin inCh,
          convMatrix L seqLen (finProdFinEquiv (t, c)) (finProdFinEquiv (s, i)) *
            flattenSeq x (finProdFinEquiv (s, i))) =
        ∑ s ∈ Finset.univ.filter p, ∑ i : Fin inCh,
          convMatrix L seqLen (finProdFinEquiv (t, c)) (finProdFinEquiv (s, i)) *
            flattenSeq x (finProdFinEquiv (s, i)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hs
      · rfl
      · simp [convMatrix_eq_zero_of_not_in_window L seqLen t c s _ hs]
    rw [hfilter]
    symm
    refine Finset.sum_bij
      (fun k _ ↦ (⟨t.1 + k.1, by
        have hk := k.2
        have ht : t.1 < seqLen + 1 - kSize := t.2
        omega⟩ : Fin seqLen))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hk := k.2
        dsimp [p]
        omega⟩)
      (fun k₁ _ k₂ _ heq ↦ by
        ext
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega)
      (fun s hs ↦ by
        rcases Finset.mem_filter.mp hs with ⟨_, hs1, hs2⟩
        refine ⟨⟨s.1 - t.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        dsimp
        omega)
      (fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [convMatrix_toeplitz_shift, flattenSeq_finProdFinEquiv]
  rw [hrow_sum]

end ConvToAffine

/-! ### 4. Hyperbolic Systems of Conservation Laws -/

section ConservationSystems

/-- A vector-valued function `u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)` (in `(x, t)` coordinates)
is a classical solution of the 1D conservation system $\partial_t u + \partial_x F(u) = 0$ on
`Ω × I` if at every `(x, t) ∈ Ω × I`, `τ ↦ u x τ` is differentiable at `t`, `y ↦ F (u y t)` is
differentiable at `x`, and the sum of their derivatives vanishes. -/
@[expose] def IsConservationSystemSolution {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Ω I : Set ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧
      DifferentiableAt ℝ (fun y ↦ F (u y t)) x ∧
      deriv (fun τ ↦ u x τ) t + deriv (fun y ↦ F (u y t)) x = 0

/-- Definitional characterization of `IsConservationSystemSolution`. -/
@[grind =]
theorem isConservationSystemSolution_iff {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Ω I : Set ℝ} {u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)} :
    IsConservationSystemSolution F Ω I u ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧
          DifferentiableAt ℝ (fun y ↦ F (u y t)) x ∧
          deriv (fun τ ↦ u x τ) t + deriv (fun y ↦ F (u y t)) x = 0 := Iff.rfl

/-- Domain monotonicity for `IsConservationSystemSolution`. -/
theorem IsConservationSystemSolution.mono {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Ω₁ Ω₂ I₁ I₂ : Set ℝ} {u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)}
    (h : IsConservationSystemSolution F Ω₂ I₂ u) (hΩ : Ω₁ ⊆ Ω₂) (hI : I₁ ⊆ I₂) :
    IsConservationSystemSolution F Ω₁ I₁ u :=
  fun x hx t ht ↦ h x (hΩ hx) t (hI ht)

/-- Initial-boundary value problem for a 1D hyperbolic conservation law system (Eqs. (3)–(5)):
`u` solves $\partial_t u + \partial_x F(u) = 0$ on `Ω × I`, satisfies `u x 0 = u₀ x` on `Ω`,
and satisfies `u x t = uB x t` on `bdry × I`. -/
structure IsConservationIBVP {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Ω bdry I : Set ℝ)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (uB : ℝ → ℝ → EuclideanSpace ℝ (Fin m))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Classical PDE satisfaction on `Ω × I`. -/
  pde : IsConservationSystemSolution F Ω I u
  /-- Initial condition `u(x, 0) = u₀(x)` on `Ω`. -/
  initial : ∀ x ∈ Ω, u x 0 = u₀ x
  /-- Boundary condition `u(x, t) = uB(x, t)` on `bdry × I`. -/
  boundary : ∀ x ∈ bdry, ∀ t ∈ I, u x t = uB x t

/-- Helper: component projection `v ↦ v i` on `EuclideanSpace ℝ (Fin m)` is a continuous linear
map, so `HasDerivAt` of a vector curve gives `HasDerivAt` of each coordinate. -/
private lemma hasDerivAt_coord {m : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin m)}
    {g' : EuclideanSpace ℝ (Fin m)} {s : ℝ} (hg : HasDerivAt g g' s) (i : Fin m) :
    HasDerivAt (fun r ↦ g r i) (g' i) s := by
  have hclm := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s hg
  simpa [Function.comp_def] using hclm

/-- Componentwise classical conservation law: if `u` solves `IsConservationSystemSolution F Ω I u`,
then each component `u_i(t, x) = u x t i` satisfies $\partial_t u_i + \partial_x (F(u)_i) = 0$. -/
theorem IsConservationSystemSolution.coord_pde {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Ω I : Set ℝ} {u : ℝ → ℝ → EuclideanSpace ℝ (Fin m)}
    (h : IsConservationSystemSolution F Ω I u) (i : Fin m) :
    ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (fun τ ↦ u x τ i) t ∧
        DifferentiableAt ℝ (fun y ↦ F (u y t) i) x ∧
        deriv (fun τ ↦ u x τ i) t + deriv (fun y ↦ F (u y t) i) x = 0 := by
  intro x hx t ht
  obtain ⟨hdt, hdx, heq⟩ := h x hx t ht
  have hct := hasDerivAt_coord hdt.hasDerivAt i
  have hcx := hasDerivAt_coord hdx.hasDerivAt i
  refine ⟨hct.differentiableAt, hcx.differentiableAt, ?_⟩
  rw [hct.deriv, hcx.deriv, ← PiLp.add_apply, heq, PiLp.zero_apply]

/-- Equivalence between `IsConservationSystemSolution` for `m = 1` (on `EuclideanSpace ℝ (Fin 1)`)
and `TauCeti.PDE.IsClassicalConservationSolution` (in `(t, x)` coordinates) for a scalar flux
`f : ℝ → ℝ`. -/
theorem isConservationSystemSolution_fin_one_iff_tauCeti
    (f : ℝ → ℝ) (Ω I : Set ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin 1)) :
    IsConservationSystemSolution
        (fun v : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f (v 0))) Ω I u ↔
      TauCeti.PDE.IsClassicalConservationSolution f I Ω (fun q ↦ u q.2 q.1 0) := by
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f (v 0))
  let toE : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  let toECLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (toE 1)
  have htoECLM_apply : ∀ r : ℝ, toECLM r = toE r := by
    intro r
    ext i
    simp [toECLM, toE]
  have htoE : ∀ r : ℝ, HasFDerivAt toE toECLM r := by
    intro r
    exact toECLM.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      rw [htoECLM_apply s])
  rw [isConservationSystemSolution_iff, TauCeti.PDE.isClassicalConservationSolution_iff]
  constructor
  · intro h t ht x hx
    obtain ⟨hdt, hdx, heq⟩ := h x hx t ht
    have hct := hasDerivAt_coord hdt.hasDerivAt 0
    have hcx := hasDerivAt_coord hdx.hasDerivAt 0
    refine ⟨hct.differentiableAt, hcx.differentiableAt, ?_⟩
    dsimp only
    rw [hct.deriv, hcx.deriv, ← PiLp.add_apply, heq, PiLp.zero_apply]
  · intro h x hx t ht
    obtain ⟨hdt, hdx, heq⟩ := h t ht x hx
    dsimp only at hdt hdx heq
    have hut_eq : (fun τ ↦ u x τ) = fun τ ↦ toE (u x τ 0) := by
      ext τ i
      rw [Fin.eq_zero i]
    have hFx_eq : (fun y ↦ F (u y t)) = fun y ↦ toE (f (u y t 0)) := by
      ext y i
      rw [Fin.eq_zero i]
    have hdtE : HasDerivAt (fun τ ↦ u x τ) (deriv (fun τ ↦ u x τ 0) t • toE 1) t := by
      rw [hut_eq]
      have hcomp := (htoE (u x t 0)).comp_hasDerivAt t hdt.hasDerivAt
      simpa only [Function.comp_def, toECLM, ContinuousLinearMap.toSpanSingleton_apply] using hcomp
    have hdxE : HasDerivAt (fun y ↦ F (u y t)) (deriv (fun y ↦ f (u y t 0)) x • toE 1) x := by
      rw [hFx_eq]
      have hcomp := (htoE (f (u x t 0))).comp_hasDerivAt x hdx.hasDerivAt
      simpa only [Function.comp_def, toECLM, ContinuousLinearMap.toSpanSingleton_apply] using hcomp
    refine ⟨hdtE.differentiableAt, hdxE.differentiableAt, ?_⟩
    rw [hdtE.deriv, hdxE.deriv, ← add_smul, heq, zero_smul]

end ConservationSystems

end Papers.arxiv_2104_09625
