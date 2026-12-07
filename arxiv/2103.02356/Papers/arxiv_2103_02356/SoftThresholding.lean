module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Eisenmann, Felix Krahmer, Max
   Pfeffer, André Uschmajew, "Riemannian thresholding methods for row-sparse and low-rank matrix
   recovery", arXiv:2103.02356, https://arxiv.org/abs/2103.02356. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Sort
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Soft-Thresholding as a Riemannian Proximal Gradient Method (`arXiv:2103.02356v2`)

This module formalizes the `(1,2)`-norm proximal thresholding theory and Riemannian proximal
gradient method of Eisenmann, Krahmer, Pfeffer, and Uschmajew, *Riemannian thresholding methods for
row-sparse and low-rank matrix recovery* (`arXiv:2103.02356v2`), inside
`namespace Papers.«arxiv-2103.02356»`:

1. **The $(1,2)$-norm penalty $g(X) = \|X\|_{1,2}$**: isometric bridge `matrixToRowPiLp` from
   `Matrix m n ℝ` (with the Frobenius inner product) to `PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ n)`
   identifying `Matrix.rowL2L1Norm` with `Optimization.weightedGroupL21 1`, convexity on
   `Set.univ`, non-differentiability at any matrix having a zero row (including `0`), and exact
   Frobenius subdifferential characterization via `TauCeti.subdifferential`.
2. **Ambient and manifold proximal operators and row soft-thresholding $\mathbf{S}_{1,2}^\mu$**:
   `rowL12ProxObjective`, `ambientProxSet`, `manifoldProxSet`, `vecSoftThreshold`, and
   `rowSoftThreshold`, together with the `Optimization.blockSoftThreshold` bridge, diagonal-matrix
   factorization, rank non-increase, active-row support characterization, and post-threshold row
   norms.
3. **Closed-form ambient and rank-constrained proximal optimality**: strong-convexity quadratic gap,
   subdifferential optimality condition, ambient uniqueness
   `ambientProxSet μ Y = {rowSoftThreshold μ Y}`, manifold closed form
   `manifoldProxSet k μ Y = {rowSoftThreshold μ Y}` when `Y.rank ≤ k`, and a `Fin 2` witness
   showing that `Y.rank ≤ k` cannot be dropped.
4. **Riemannian proximal gradient method and Armijo line search**: `riemGradRetractStep`,
   `riemProxGradStep`, `kthLargestRowNorm` (`\max_k`) with exact active-row cardinality bounds,
   Armijo backtracking `rpgArmijoCond` / `rpgArmijoStepSize` on the retracted gradient step, full
   iterated sequences `riemProxGradSeq` and `riemProxGradArmijoSeq` preserving `rank ≤ k`, and the
   structural correspondence with $\hat{\mathbf{P}}_{k,s} = \mathbf{H}_s \circ \mathbf{T}_k$.

## Main declarations

- `Papers.«arxiv-2103.02356».matrixToRowPiLp`, `Papers.«arxiv-2103.02356».convexOn_rowL2L1Norm`,
  `Papers.«arxiv-2103.02356».not_differentiableAt_rowL2L1Norm_of_exists_row_eq_zero`,
  `Papers.«arxiv-2103.02356».mem_subdifferential_rowL2L1Norm_iff`.
- `Papers.«arxiv-2103.02356».rowL12ProxObjective`, `Papers.«arxiv-2103.02356».ambientProxSet`,
  `Papers.«arxiv-2103.02356».manifoldProxSet`, `Papers.«arxiv-2103.02356».vecSoftThreshold`,
  `Papers.«arxiv-2103.02356».rowSoftThreshold`,
  `Papers.«arxiv-2103.02356».rowSoftThreshold_eq_diagonal_mul`,
  `Papers.«arxiv-2103.02356».rank_rowSoftThreshold_le`.
- `Papers.«arxiv-2103.02356».ambientProxSet_eq_singleton`,
  `Papers.«arxiv-2103.02356».manifoldProxSet_eq_singleton`,
  `Papers.«arxiv-2103.02356».exists_rank_gt_rowSoftThreshold_notMem_manifoldProxSet`.
- `Papers.«arxiv-2103.02356».riemGradRetractStep`, `Papers.«arxiv-2103.02356».riemProxGradStep`,
  `Papers.«arxiv-2103.02356».manifoldProxSet_riemGradRetractStep_eq_singleton`,
  `Papers.«arxiv-2103.02356».kthLargestRowNorm`, `Papers.«arxiv-2103.02356».riemProxGradSeq`,
  `Papers.«arxiv-2103.02356».riemProxGradArmijoSeq`,
  `Papers.«arxiv-2103.02356».remark_riemIhtHat_to_riemProxGrad`.

## Source correspondence

Read against `main.tex` (`arXiv:2103.02356v2`):

- Mixed `(1,2)`-norm penalty (`g(X) = \|X\|_{1,2}`, lines 595–599): `Matrix.rowL2L1Norm`,
  `matrixToRowPiLp`, `weightedGroupL21_one_matrixToRowPiLp`, `convexOn_rowL2L1Norm`,
  `not_differentiableAt_rowL2L1Norm_of_exists_row_eq_zero`,
  `not_differentiableAt_rowL2L1Norm_zero`, `mem_subdifferential_rowL2L1Norm_iff`.
- Manifold proximal problem (`\label{eq: prox on manifold}`): `rowL12ProxObjective`,
  `ambientProxSet`, `manifoldProxSet`.
- Closed-form soft-thresholding (`\label{thm:softthresh}`, `\label{eq: ST operator}`):
  `vecSoftThreshold`, `rowSoftThreshold`, `rowSoftThreshold_eq_diagonal_mul`,
  `rank_rowSoftThreshold_le`, `sub_rowSoftThreshold_mem_subdifferential`,
  `prox_gap_rowSoftThreshold`, `ambientProxSet_eq_singleton`, `manifoldProxSet_eq_singleton`,
  `exists_rank_gt_rowSoftThreshold_notMem_manifoldProxSet`.
- Riemannian proximal gradient algorithm (`\label{alg:RiemProxGrad}`): `rpgLeastSquaresObj`,
  `rpgLeastSquaresGrad`, `riemGradRetractStep`, `riemProxGradStep`,
  `manifoldProxSet_riemGradRetractStep_eq_singleton`, `kthLargestRowNorm`,
  `card_nonzeroRowFinset_rowSoftThreshold_kthLargestRowNorm_le`,
  `card_nonzeroRowFinset_rowSoftThreshold_kthLargestRowNorm_succ_le`,
  `card_le_nonzeroRowFinset_rowSoftThreshold_of_lt_kthLargestRowNorm`,
  `rpgArmijoCond`, `rpgArmijoStepSize`, `rpgRowHardThreshold`, `rpgInit`,
  `riemProxGradSeq`, `riemProxGradArmijoSeq`.
- Reversed-projection correspondence (`\label{sec: riem prox grad}`, lines 673–675):
  `rpgRiemIhtHatStep`, `remark_riemIhtHat_to_riemProxGrad`.

## Formalization notes

- Proof of `\label{thm:softthresh}` (`main.tex`, l. 630): omits the trailing vector factor
  $\mathbf{y}_i$ in $\mathbf{x}_\ell^* = \frac{\|\mathbf{y}_i\| - \mu}{\|\mathbf{y}_i\|}$
  (while `\label{eq: ST operator}` at l. 615 has $\mathbf{y}_i$ correctly).
- Thresholding selector (`main.tex`, ll. 662–664): thresholding with
  $\mu = \max_k(\|T_k(\alpha_0 \mathbf{A}^* y)_i\|)$ and strict inequality `> \mu` in
  `\label{eq: ST operator}` retains at most `k - 1` nonzero rows (for `k = 1` it zeroes all rows),
  whereas using `k + 1` or scaling by `\tau ^ \ell < 1` (as in `\label{alg:RiemProxGrad}`)
  retains the top `k` active rows when the `k`-th largest row norm is positive.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2103_02356

/-! ### 1. The $(1,2)$-norm penalty, Frobenius Hilbert bridge, and subdifferential -/

section PenaltyAndBridge

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Isometric linear equivalence identifying `Matrix m n ℝ` (under the Frobenius norm) with the
Hilbert direct sum `PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ n)` of its row vectors. -/
def matrixToRowPiLp : Matrix m n ℝ ≃ₗᵢ[ℝ] PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ n) where
  toFun A := WithLp.toLp 2 (fun i : m ↦ WithLp.toLp 2 (A i))
  invFun x := Matrix.of fun i j ↦ (x i) j
  left_inv A := by ext i j; rfl
  right_inv x := by ext i j; rfl
  map_add' A B := by ext i j; rfl
  map_smul' c A := by
    ext i j
    change c • A i j = _
    simp
  norm_map' A := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by simp

@[simp, grind =]
theorem matrixToRowPiLp_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    (matrixToRowPiLp A) i j = A i j := rfl

@[simp, grind =]
theorem matrixToRowPiLp_symm_apply (x : PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ n)) (i : m) (j : n) :
    (matrixToRowPiLp.symm x) i j = (x i) j := rfl

/-- The $i$-th block of `matrixToRowPiLp A` is the Euclidean row vector `WithLp.toLp 2 (A i)`. -/
theorem matrixToRowPiLp_row (A : Matrix m n ℝ) (i : m) :
    matrixToRowPiLp A i = WithLp.toLp 2 (A i) := rfl

/-- The norm of the $i$-th row block of `matrixToRowPiLp A` equals `A.rowL2Norm i`. -/
@[simp]
theorem norm_matrixToRowPiLp_row (A : Matrix m n ℝ) (i : m) :
    ‖matrixToRowPiLp A i‖ = A.rowL2Norm i :=
  (A.rowL2Norm_eq_norm_toLp i).symm

/-- `matrixToRowPiLp` preserves the Frobenius inner product. -/
theorem inner_matrixToRowPiLp (A B : Matrix m n ℝ) :
    ⟪matrixToRowPiLp A, matrixToRowPiLp B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matrixToRowPiLp_row, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Under `matrixToRowPiLp`, `Optimization.weightedGroupL21 1` coincides with
`Matrix.rowL2L1Norm`. -/
@[simp]
theorem weightedGroupL21_one_matrixToRowPiLp (X : Matrix m n ℝ) :
    Optimization.weightedGroupL21 1 (matrixToRowPiLp X) = X.rowL2L1Norm := by
  simp [Optimization.weightedGroupL21_def, Matrix.rowL2L1Norm_def]

/-- Under `matrixToRowPiLp`, `Optimization.weightedGroupL21 μ` equals `μ * X.rowL2L1Norm`. -/
theorem weightedGroupL21_matrixToRowPiLp (μ : ℝ) (X : Matrix m n ℝ) :
    Optimization.weightedGroupL21 μ (matrixToRowPiLp X) = μ * X.rowL2L1Norm := by
  simp [Optimization.weightedGroupL21_def, Matrix.rowL2L1Norm_def]

/-- Convexity of the mixed $(1,2)$ penalty `Matrix.rowL2L1Norm` on `Set.univ`. -/
theorem convexOn_rowL2L1Norm : ConvexOn ℝ (Set.univ : Set (Matrix m n ℝ)) Matrix.rowL2L1Norm := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc (a • X + b • Y).rowL2L1Norm
      ≤ (a • X).rowL2L1Norm + (b • Y).rowL2L1Norm := Matrix.rowL2L1Norm_add_le _ _
    _ = a * X.rowL2L1Norm + b * Y.rowL2L1Norm := by
        rw [Matrix.rowL2L1Norm_smul, Matrix.rowL2L1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The mixed $(1,2)$ norm `Matrix.rowL2L1Norm` is not differentiable at any matrix having a zero
row (provided the column index type `n` is nonempty). -/
theorem not_differentiableAt_rowL2L1Norm_of_exists_row_eq_zero [Nonempty n] {X : Matrix m n ℝ}
    (hX : ∃ i₀ : m, X i₀ = 0) :
    ¬ DifferentiableAt ℝ (Matrix.rowL2L1Norm : Matrix m n ℝ → ℝ) X := by
  classical
  obtain ⟨i₀, hi₀⟩ := hX
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let E : Matrix m n ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  let c : ℝ := ∑ i ∈ Finset.univ.erase i₀, X.rowL2Norm i
  have hslice (t : ℝ) : (X + t • E).rowL2L1Norm = |t| + c := by
    rw [Matrix.rowL2L1Norm_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀_norm : (X + t • E).rowL2Norm i₀ = |t| := by
      rw [Matrix.rowL2Norm_def]
      have hsum : ∑ j : n, (X + t • E) i₀ j ^ 2 = t ^ 2 := by
        rw [Finset.sum_eq_single j₀]
        · simp [E, hi₀]
        · intro j _ hj; simp [E, hi₀, hj]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      rw [hsum, Real.sqrt_sq_eq_abs]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, (X + t • E).rowL2Norm i = c := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      rw [Matrix.rowL2Norm_def, Matrix.rowL2Norm_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [E, hne]
    rw [hi₀_norm, hrest]
  intro hd
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ X + t • E) 0 :=
    (differentiableAt_const X).add (differentiableAt_id.smul_const E)
  have h0 : X + (0 : ℝ) • E = X := by simp
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (X + t • E).rowL2L1Norm) 0 :=
    (h0 ▸ hd).comp 0 hline
  have habs_eq : (abs : ℝ → ℝ) = fun t : ℝ ↦ (X + t • E).rowL2L1Norm - c := by
    ext t; linarith [hslice t]
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    rw [habs_eq]
    exact hcomp.sub (differentiableAt_const c)
  exact not_differentiableAt_abs_zero habs_diff

/-- When both `m` and `n` are nonempty, `Matrix.rowL2L1Norm` is not differentiable at `0`. -/
theorem not_differentiableAt_rowL2L1Norm_zero [Nonempty m] [Nonempty n] :
    ¬ DifferentiableAt ℝ (Matrix.rowL2L1Norm : Matrix m n ℝ → ℝ) 0 :=
  not_differentiableAt_rowL2L1Norm_of_exists_row_eq_zero ⟨Classical.arbitrary m, rfl⟩

end PenaltyAndBridge

section FrobeniusBilin

/-- The Frobenius inner-product bilinear pairing `(A, B) ↦ ⟪A, B⟫_ℝ` as a `LinearMap.BilinForm`
on `Matrix m n ℝ`, matching `Matrix.module` without introducing a competing `Module` instance. -/
def matrixFrobeniusBilin (m n : Type*) [Fintype m] [Fintype n] :
    LinearMap.BilinForm ℝ (Matrix m n ℝ) :=
  LinearMap.mk₂ ℝ (fun A B ↦ ⟪A, B⟫_ℝ)
    (fun A₁ A₂ B ↦ inner_add_left A₁ A₂ B)
    (fun c A B ↦ Matrix.frobenius_inner_smul_left c A B)
    (fun A B₁ B₂ ↦ inner_add_right A B₁ B₂)
    (fun c A B ↦ by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)

@[simp, grind =]
theorem matrixFrobeniusBilin_apply {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    matrixFrobeniusBilin m n A B = ⟪A, B⟫_ℝ := rfl

end FrobeniusBilin

section SubdifferentialBridge

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Transport of the Frobenius subdifferential of `Matrix.rowL2L1Norm` along `matrixToRowPiLp`. -/
theorem mem_subdifferential_rowL2L1Norm_iff_matrixToRowPiLp (X G : Matrix m n ℝ) :
    G ∈ TauCeti.subdifferential (matrixFrobeniusBilin m n)
        (fun Z ↦ (Z.rowL2L1Norm : EReal)) X ↔
      matrixToRowPiLp G ∈
        TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ n)))
          (fun u ↦ (Optimization.weightedGroupL21 1 u : EReal)) (matrixToRowPiLp X) := by
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h u
    have hZ := h (matrixToRowPiLp.symm u)
    simp only [matrixFrobeniusBilin_apply, innerₗ_apply_apply] at hZ ⊢
    rw [← inner_matrixToRowPiLp (matrixToRowPiLp.symm u - X) G, map_sub,
      LinearIsometryEquiv.apply_symm_apply, ← weightedGroupL21_one_matrixToRowPiLp X,
      ← weightedGroupL21_one_matrixToRowPiLp (matrixToRowPiLp.symm u),
      LinearIsometryEquiv.apply_symm_apply] at hZ
    exact hZ
  · intro h Z
    have hu := h (matrixToRowPiLp Z)
    simp only [matrixFrobeniusBilin_apply, innerₗ_apply_apply] at hu ⊢
    rwa [← map_sub, inner_matrixToRowPiLp, weightedGroupL21_one_matrixToRowPiLp,
      weightedGroupL21_one_matrixToRowPiLp] at hu

/-- **Row-inner-product characterization of the Frobenius subdifferential of `Matrix.rowL2L1Norm`**:
`G ∈ ∂‖X‖_{1,2}` iff every row satisfies `G.rowL2Norm i ≤ 1` and
`∑ j, G i j * X i j = X.rowL2Norm i`. -/
theorem mem_subdifferential_rowL2L1Norm_iff_row_inner (X G : Matrix m n ℝ) :
    G ∈ TauCeti.subdifferential (matrixFrobeniusBilin m n)
        (fun Z ↦ (Z.rowL2L1Norm : EReal)) X ↔
      ∀ i : m, G.rowL2Norm i ≤ 1 ∧ (∑ j : n, G i j * X i j) = X.rowL2Norm i := by
  rw [mem_subdifferential_rowL2L1Norm_iff_matrixToRowPiLp,
    Optimization.mem_subdifferential_weightedGroupL21_iff_inner zero_le_one]
  refine forall_congr' fun i ↦ ?_
  rw [one_mul, norm_matrixToRowPiLp_row, norm_matrixToRowPiLp_row, PiLp.inner_apply]
  have hsum : ∑ j : n, ⟪(matrixToRowPiLp G i).ofLp j, (matrixToRowPiLp X i).ofLp j⟫_ℝ =
      ∑ j : n, G i j * X i j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [matrixToRowPiLp_row, RCLike.inner_apply, conj_trivial]
    ring
  rw [hsum]

/-- **Active-row characterization of the Frobenius subdifferential of `Matrix.rowL2L1Norm`**:
`G ∈ ∂‖X‖_{1,2}` iff every row has norm `≤ 1` and every nonzero row `X i ≠ 0` satisfies
`G i j = X i j / X.rowL2Norm i`. -/
theorem mem_subdifferential_rowL2L1Norm_iff (X G : Matrix m n ℝ) :
    G ∈ TauCeti.subdifferential (matrixFrobeniusBilin m n)
        (fun Z ↦ (Z.rowL2L1Norm : EReal)) X ↔
      (∀ i : m, G.rowL2Norm i ≤ 1) ∧
        (∀ i : m, X i ≠ 0 → ∀ j : n, G i j = X i j / X.rowL2Norm i) := by
  rw [mem_subdifferential_rowL2L1Norm_iff_matrixToRowPiLp,
    Optimization.mem_subdifferential_weightedGroupL21_iff zero_le_one]
  constructor
  · rintro ⟨hnorm, hact⟩
    refine ⟨fun i ↦ by simpa [norm_matrixToRowPiLp_row] using hnorm i, fun i hi j ↦ ?_⟩
    have hrow_ne : matrixToRowPiLp X i ≠ 0 := fun h0 ↦ hi (by ext k; exact congr_arg (· k) h0)
    have hvec := congr_arg (fun v : EuclideanSpace ℝ n ↦ v j) (hact i hrow_ne)
    change G i j = (1 / ‖matrixToRowPiLp X i‖) * X i j at hvec
    rwa [norm_matrixToRowPiLp_row, one_div, ← div_eq_inv_mul] at hvec
  · rintro ⟨hnorm, hact⟩
    refine ⟨fun i ↦ by simpa [norm_matrixToRowPiLp_row] using hnorm i, fun i hi ↦ ?_⟩
    have hXi : X i ≠ 0 := fun h0 ↦ hi (by ext k; simp [matrixToRowPiLp_row, h0])
    ext j
    have hj := hact i hXi j
    rw [div_eq_inv_mul, X.rowL2Norm_eq_norm_toLp i] at hj
    simpa [matrixToRowPiLp_row, one_div] using hj

/-- Frobenius subdifferential characterization for the scaled penalty `Z ↦ μ * Z.rowL2L1Norm` when
`0 ≤ μ`. -/
theorem mem_subdifferential_smul_rowL2L1Norm_iff {μ : ℝ} (hμ : 0 ≤ μ) (X G : Matrix m n ℝ) :
    G ∈ TauCeti.subdifferential (matrixFrobeniusBilin m n)
        (fun Z ↦ ((μ * Z.rowL2L1Norm : ℝ) : EReal)) X ↔
      (∀ i : m, G.rowL2Norm i ≤ μ) ∧
        (∀ i : m, X i ≠ 0 → ∀ j : n, G i j = (μ / X.rowL2Norm i) * X i j) := by
  have hiff :
      G ∈ TauCeti.subdifferential (matrixFrobeniusBilin m n)
          (fun Z ↦ ((μ * Z.rowL2L1Norm : ℝ) : EReal)) X ↔
        matrixToRowPiLp G ∈
          TauCeti.subdifferential (innerₗ (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ n)))
            (fun u ↦ (Optimization.weightedGroupL21 μ u : EReal)) (matrixToRowPiLp X) := by
    rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
    constructor
    · intro h u
      have hZ := h (matrixToRowPiLp.symm u)
      simp only [matrixFrobeniusBilin_apply, innerₗ_apply_apply] at hZ ⊢
      rw [← inner_matrixToRowPiLp (matrixToRowPiLp.symm u - X) G, map_sub,
        LinearIsometryEquiv.apply_symm_apply, ← weightedGroupL21_matrixToRowPiLp μ X,
        ← weightedGroupL21_matrixToRowPiLp μ (matrixToRowPiLp.symm u),
        LinearIsometryEquiv.apply_symm_apply] at hZ
      exact hZ
    · intro h Z
      have hu := h (matrixToRowPiLp Z)
      simp only [matrixFrobeniusBilin_apply, innerₗ_apply_apply] at hu ⊢
      rwa [← map_sub, inner_matrixToRowPiLp, weightedGroupL21_matrixToRowPiLp,
        weightedGroupL21_matrixToRowPiLp] at hu
  rw [hiff, Optimization.mem_subdifferential_weightedGroupL21_iff hμ]
  constructor
  · rintro ⟨hnorm, hact⟩
    refine ⟨fun i ↦ by simpa [norm_matrixToRowPiLp_row] using hnorm i, fun i hi j ↦ ?_⟩
    have hrow_ne : matrixToRowPiLp X i ≠ 0 := fun h0 ↦ hi (by ext k; exact congr_arg (· k) h0)
    have hvec := congr_arg (fun v : EuclideanSpace ℝ n ↦ v j) (hact i hrow_ne)
    change G i j = (μ / ‖matrixToRowPiLp X i‖) * X i j at hvec
    rwa [norm_matrixToRowPiLp_row] at hvec
  · rintro ⟨hnorm, hact⟩
    refine ⟨fun i ↦ by simpa [norm_matrixToRowPiLp_row] using hnorm i, fun i hi ↦ ?_⟩
    have hXi : X i ≠ 0 := fun h0 ↦ hi (by ext k; simp [matrixToRowPiLp_row, h0])
    ext j
    have hj := hact i hXi j
    rw [X.rowL2Norm_eq_norm_toLp i] at hj
    simpa [matrixToRowPiLp_row] using hj

end SubdifferentialBridge

/-! ### 2. Proximal objectives, ambient/manifold sets, and row soft-thresholding -/

section ProxAndSoftThreshold

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The proximal objective `X ↦ μ * X.rowL2L1Norm + (1 / 2) * ‖X - Y‖ ^ 2` with respect to the
Frobenius norm. -/
def rowL12ProxObjective (μ : ℝ) (Y X : Matrix m n ℝ) : ℝ :=
  μ * X.rowL2L1Norm + (1 / 2) * ‖X - Y‖ ^ 2

theorem rowL12ProxObjective_def (μ : ℝ) (Y X : Matrix m n ℝ) :
    rowL12ProxObjective μ Y X = μ * X.rowL2L1Norm + (1 / 2) * ‖X - Y‖ ^ 2 := rfl

/-- Explicit `Matrix.matrixFrobNorm` formula for `rowL12ProxObjective`. -/
theorem rowL12ProxObjective_eq_matrixFrobNorm (μ : ℝ) (Y X : Matrix m n ℝ) :
    rowL12ProxObjective μ Y X = μ * X.rowL2L1Norm + (1 / 2) * (X - Y).matrixFrobNorm ^ 2 := by
  rw [rowL12ProxObjective_def, Matrix.matrixFrobNorm_eq_frobenius_norm]

/-- Identification of `rowL12ProxObjective` with the `Optimization.weightedGroupL21` proximal
objective under `matrixToRowPiLp`. -/
theorem rowL12ProxObjective_eq_weightedGroupL21 (μ : ℝ) (Y X : Matrix m n ℝ) :
    rowL12ProxObjective μ Y X =
      (1 / 2) * ‖matrixToRowPiLp X - matrixToRowPiLp Y‖ ^ 2 +
        Optimization.weightedGroupL21 μ (matrixToRowPiLp X) := by
  rw [rowL12ProxObjective_def, ← map_sub, matrixToRowPiLp.norm_map,
    weightedGroupL21_matrixToRowPiLp, add_comm]

/-- The set of global minimizers of `rowL12ProxObjective μ Y` on the ambient matrix space. -/
def ambientProxSet (μ : ℝ) (Y : Matrix m n ℝ) : Set (Matrix m n ℝ) :=
  {X | IsMinOn (rowL12ProxObjective μ Y) Set.univ X}

theorem ambientProxSet_def (μ : ℝ) (Y : Matrix m n ℝ) :
    ambientProxSet μ Y = {X | IsMinOn (rowL12ProxObjective μ Y) Set.univ X} := rfl

@[simp, grind =]
theorem mem_ambientProxSet_iff (μ : ℝ) (Y X : Matrix m n ℝ) :
    X ∈ ambientProxSet μ Y ↔ IsMinOn (rowL12ProxObjective μ Y) Set.univ X := Iff.rfl

/-- The set of minimizers of `rowL12ProxObjective μ Y` restricted to `{Z | Z.rank ≤ k}`. -/
def manifoldProxSet (k : ℕ) (μ : ℝ) (Y : Matrix m n ℝ) : Set (Matrix m n ℝ) :=
  {X | X.rank ≤ k ∧ IsMinOn (rowL12ProxObjective μ Y) {Z | Z.rank ≤ k} X}

theorem manifoldProxSet_def (k : ℕ) (μ : ℝ) (Y : Matrix m n ℝ) :
    manifoldProxSet k μ Y =
      {X | X.rank ≤ k ∧ IsMinOn (rowL12ProxObjective μ Y) {Z | Z.rank ≤ k} X} := rfl

@[simp, grind =]
theorem mem_manifoldProxSet_iff (k : ℕ) (μ : ℝ) (Y X : Matrix m n ℝ) :
    X ∈ manifoldProxSet k μ Y ↔
      X.rank ≤ k ∧ IsMinOn (rowL12ProxObjective μ Y) {Z | Z.rank ≤ k} X := Iff.rfl

/-- Vector soft-thresholding operator on `EuclideanSpace ℝ n`: shrinks `v` radially by `μ` when
`μ < ‖v‖`, and returns `0` otherwise. -/
def vecSoftThreshold (μ : ℝ) (v : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  if μ < ‖v‖ then ((‖v‖ - μ) / ‖v‖) • v else 0

theorem vecSoftThreshold_def (μ : ℝ) (v : EuclideanSpace ℝ n) :
    vecSoftThreshold μ v = if μ < ‖v‖ then ((‖v‖ - μ) / ‖v‖) • v else 0 := rfl

@[simp, grind =]
theorem vecSoftThreshold_zero_right (μ : ℝ) :
    vecSoftThreshold μ (0 : EuclideanSpace ℝ n) = 0 := by
  simp [vecSoftThreshold_def]

@[simp, grind =]
theorem vecSoftThreshold_zero_left (v : EuclideanSpace ℝ n) : vecSoftThreshold 0 v = v := by
  rw [vecSoftThreshold_def]
  split_ifs with hv
  · rw [sub_zero, div_self hv.ne', one_smul]
  · have hnorm : ‖v‖ = 0 := le_antisymm (not_lt.mp hv) (norm_nonneg v)
    exact (norm_eq_zero.mp hnorm).symm

theorem vecSoftThreshold_of_norm_le {μ : ℝ} {v : EuclideanSpace ℝ n} (hv : ‖v‖ ≤ μ) :
    vecSoftThreshold μ v = 0 := by
  simp [vecSoftThreshold_def, not_lt.mpr hv]

theorem vecSoftThreshold_of_lt_norm {μ : ℝ} {v : EuclideanSpace ℝ n} (hv : μ < ‖v‖) :
    vecSoftThreshold μ v = ((‖v‖ - μ) / ‖v‖) • v := by
  simp [vecSoftThreshold_def, hv]

end ProxAndSoftThreshold

section RowSoftThreshold

variable {m n : Type*} [Fintype n]

/-- Matrix row soft-thresholding operator: applies `vecSoftThreshold μ` to each row of `Y`. -/
def rowSoftThreshold (μ : ℝ) (Y : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦
    if μ < Y.rowL2Norm i then ((Y.rowL2Norm i - μ) / Y.rowL2Norm i) * Y i j else 0

theorem rowSoftThreshold_def (μ : ℝ) (Y : Matrix m n ℝ) :
    rowSoftThreshold μ Y =
      Matrix.of fun i j ↦
        if μ < Y.rowL2Norm i then ((Y.rowL2Norm i - μ) / Y.rowL2Norm i) * Y i j else 0 := rfl

@[simp, grind =]
theorem rowSoftThreshold_apply (μ : ℝ) (Y : Matrix m n ℝ) (i : m) (j : n) :
    rowSoftThreshold μ Y i j =
      if μ < Y.rowL2Norm i then ((Y.rowL2Norm i - μ) / Y.rowL2Norm i) * Y i j else 0 := rfl

@[simp, grind =]
theorem rowSoftThreshold_zero_right (μ : ℝ) : rowSoftThreshold μ (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp

@[simp, grind =]
theorem rowSoftThreshold_zero_left (Y : Matrix m n ℝ) : rowSoftThreshold 0 Y = Y := by
  ext i j
  rw [rowSoftThreshold_apply]
  split_ifs with hi
  · rw [sub_zero, div_self hi.ne', one_mul]
  · have hnorm : Y.rowL2Norm i = 0 := le_antisymm (not_lt.mp hi) (Y.rowL2Norm_nonneg i)
    have hrow : Y i = 0 := (Y.rowL2Norm_eq_zero_iff i).mp hnorm
    simp [hrow]

/-- Each row of `rowSoftThreshold μ Y` equals `vecSoftThreshold μ` applied to that row of `Y`. -/
theorem rowSoftThreshold_row_eq_vecSoftThreshold (μ : ℝ) (Y : Matrix m n ℝ) (i : m) :
    WithLp.toLp 2 ((rowSoftThreshold μ Y) i) = vecSoftThreshold μ (WithLp.toLp 2 (Y i)) := by
  ext j
  rw [vecSoftThreshold_def, ← Y.rowL2Norm_eq_norm_toLp i]
  by_cases hlt : μ < Y.rowL2Norm i
  · simp [hlt]
  · simp [hlt]

/-- Under `matrixToRowPiLp`, `rowSoftThreshold μ` coincides with `Optimization.blockSoftThreshold μ`
for all `μ : ℝ`. -/
theorem matrixToRowPiLp_rowSoftThreshold [Fintype m] (μ : ℝ) (Y : Matrix m n ℝ) :
    matrixToRowPiLp (rowSoftThreshold μ Y) =
      Optimization.blockSoftThreshold μ (matrixToRowPiLp Y) := by
  ext i j
  rw [matrixToRowPiLp_apply, Optimization.blockSoftThreshold_apply, rowSoftThreshold_apply,
    norm_matrixToRowPiLp_row]
  by_cases hi0 : Y.rowL2Norm i = 0
  · have hrow : Y i = 0 := (Y.rowL2Norm_eq_zero_iff i).mp hi0
    have hYij : Y i j = 0 := congr_fun hrow j
    simp [matrixToRowPiLp_row, hYij]
  · have hpos : 0 < Y.rowL2Norm i := lt_of_le_of_ne (Y.rowL2Norm_nonneg i) (Ne.symm hi0)
    by_cases hlt : μ < Y.rowL2Norm i
    · have hpos1 : 0 ≤ 1 - μ / Y.rowL2Norm i := by linarith [(div_lt_one hpos).mpr hlt]
      simp only [hlt, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, max_eq_left hpos1,
        matrixToRowPiLp_row]
      change ((Y.rowL2Norm i - μ) / Y.rowL2Norm i) * Y i j = (1 - μ / Y.rowL2Norm i) * Y i j
      field_simp [hpos.ne']
    · have hle1 : 1 - μ / Y.rowL2Norm i ≤ 0 := by linarith [(one_le_div hpos).mpr (not_lt.mp hlt)]
      simp [hlt, max_eq_right hle1]

/-- **Diagonal-matrix factorization**: `rowSoftThreshold μ Y` equals a nonnegative diagonal scaling
matrix multiplied on the left by `Y`. -/
theorem rowSoftThreshold_eq_diagonal_mul [Fintype m] [DecidableEq m] (μ : ℝ) (Y : Matrix m n ℝ) :
    rowSoftThreshold μ Y =
      Matrix.diagonal (fun i ↦
        if μ < Y.rowL2Norm i then (Y.rowL2Norm i - μ) / Y.rowL2Norm i else 0) * Y := by
  ext i j
  rw [rowSoftThreshold_apply, Matrix.diagonal_mul]
  split_ifs <;> simp

/-- Soft-thresholding rows never increases matrix rank: `(rowSoftThreshold μ Y).rank ≤ Y.rank`. -/
theorem rank_rowSoftThreshold_le [Finite m] (μ : ℝ) (Y : Matrix m n ℝ) :
    (rowSoftThreshold μ Y).rank ≤ Y.rank := by
  classical
  have := Fintype.ofFinite m
  rw [rowSoftThreshold_eq_diagonal_mul]
  exact Matrix.rank_mul_le_right _ _

/-- For `0 ≤ μ`, row `i` is nonzero in `rowSoftThreshold μ Y` iff `μ < Y.rowL2Norm i`. -/
theorem mem_nonzeroRowFinset_rowSoftThreshold_iff [Fintype m] {μ : ℝ} (hμ : 0 ≤ μ)
    (Y : Matrix m n ℝ) (i : m) :
    i ∈ (rowSoftThreshold μ Y).nonzeroRowFinset ↔ μ < Y.rowL2Norm i := by
  rw [Matrix.mem_nonzeroRowFinset_iff]
  constructor
  · rintro ⟨j, hj⟩
    by_contra hle
    exact hj (by simp [rowSoftThreshold_apply, hle])
  · intro hlt
    have hpos : 0 < Y.rowL2Norm i := hμ.trans_lt hlt
    have hrow : Y i ≠ 0 := by
      intro h0
      rw [← Y.rowL2Norm_eq_zero_iff i] at h0
      exact hpos.ne' h0
    have hex : ∃ j : n, Y i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hrow (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    rw [rowSoftThreshold_apply]
    split_ifs
    exact mul_ne_zero (div_ne_zero (sub_pos.mpr hlt).ne' hpos.ne') hj

/-- Row support inclusion `(rowSoftThreshold μ Y).nonzeroRowFinset ⊆ Y.nonzeroRowFinset`. -/
theorem nonzeroRowFinset_rowSoftThreshold_subset [Fintype m] (μ : ℝ) (Y : Matrix m n ℝ) :
    (rowSoftThreshold μ Y).nonzeroRowFinset ⊆ Y.nonzeroRowFinset := by
  intro i hi
  rw [Matrix.mem_nonzeroRowFinset_iff] at hi ⊢
  obtain ⟨j, hj⟩ := hi
  refine ⟨j, fun h0 ↦ hj ?_⟩
  simp [rowSoftThreshold_apply, h0]

/-- For `0 ≤ μ`, the Euclidean norm of row `i` after soft-thresholding is
`max (Y.rowL2Norm i - μ) 0`. -/
theorem rowL2Norm_rowSoftThreshold {μ : ℝ} (hμ : 0 ≤ μ) (Y : Matrix m n ℝ) (i : m) :
    (rowSoftThreshold μ Y).rowL2Norm i = max (Y.rowL2Norm i - μ) 0 := by
  by_cases hlt : μ < Y.rowL2Norm i
  · have hpos : 0 < Y.rowL2Norm i := hμ.trans_lt hlt
    have hsub : 0 < Y.rowL2Norm i - μ := sub_pos.mpr hlt
    have hc : 0 ≤ (Y.rowL2Norm i - μ) / Y.rowL2Norm i := div_nonneg hsub.le hpos.le
    have hrow : (rowSoftThreshold μ Y) i = ((Y.rowL2Norm i - μ) / Y.rowL2Norm i) • Y i := by
      ext j; simp [rowSoftThreshold_apply, hlt]
    rw [Matrix.rowL2Norm_eq_norm_toLp, hrow]
    change ‖((Y.rowL2Norm i - μ) / Y.rowL2Norm i) • WithLp.toLp 2 (Y i)‖ = _
    rw [norm_smul, Real.norm_of_nonneg hc, ← Y.rowL2Norm_eq_norm_toLp i,
      div_mul_cancel₀ _ hpos.ne', max_eq_left hsub.le]
  · have hle : Y.rowL2Norm i ≤ μ := not_lt.mp hlt
    have hrow : (rowSoftThreshold μ Y) i = 0 := by
      ext j; simp [rowSoftThreshold_apply, hlt]
    rw [Matrix.rowL2Norm_eq_norm_toLp, hrow]
    change ‖(0 : EuclideanSpace ℝ n)‖ = _
    rw [norm_zero, max_eq_right (sub_nonpos.mpr hle)]

end RowSoftThreshold

/-! ### 3. Ambient and manifold proximal closed form (`S_{1,2}^\mu`) -/

section ProximalOptimality

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **First-order proximal optimality condition**: for `0 < μ`,
`μ⁻¹ • (Y - rowSoftThreshold μ Y)` lies in the Frobenius subdifferential of `Matrix.rowL2L1Norm`
at `rowSoftThreshold μ Y`. -/
theorem sub_rowSoftThreshold_mem_subdifferential {μ : ℝ} (hμ : 0 < μ) (Y : Matrix m n ℝ) :
    μ⁻¹ • (Y - rowSoftThreshold μ Y) ∈
      TauCeti.subdifferential (matrixFrobeniusBilin m n) (fun Z ↦ (Z.rowL2L1Norm : EReal))
        (rowSoftThreshold μ Y) := by
  rw [mem_subdifferential_rowL2L1Norm_iff_row_inner]
  have hsub := Optimization.sub_blockSoftThreshold_mem_subdifferential_weightedGroupL21 hμ.le
    (matrixToRowPiLp Y)
  rw [Optimization.mem_subdifferential_weightedGroupL21_iff_inner hμ.le] at hsub
  intro i
  obtain ⟨hnorm, hinner⟩ := hsub i
  rw [← matrixToRowPiLp_rowSoftThreshold, ← map_sub] at hnorm hinner
  have hrow_eq : (μ⁻¹ • (Y - rowSoftThreshold μ Y)).rowL2Norm i =
      μ⁻¹ * ‖(matrixToRowPiLp (Y - rowSoftThreshold μ Y)) i‖ := by
    rw [← norm_matrixToRowPiLp_row, map_smul, PiLp.smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  refine ⟨?_, ?_⟩
  · rw [hrow_eq]
    calc μ⁻¹ * ‖(matrixToRowPiLp (Y - rowSoftThreshold μ Y)) i‖
        ≤ μ⁻¹ * μ := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hμ.le)
      _ = 1 := inv_mul_cancel₀ hμ.ne'
  · have hid : (∑ j : n, (μ⁻¹ • (Y - rowSoftThreshold μ Y)) i j * rowSoftThreshold μ Y i j) =
        μ⁻¹ * ⟪(matrixToRowPiLp (Y - rowSoftThreshold μ Y)) i,
          (matrixToRowPiLp (rowSoftThreshold μ Y)) i⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change μ⁻¹ * (Y i j - rowSoftThreshold μ Y i j) * rowSoftThreshold μ Y i j =
        μ⁻¹ * ⟪Y i j - rowSoftThreshold μ Y i j, rowSoftThreshold μ Y i j⟫_ℝ
      rw [RCLike.inner_apply, conj_trivial]; ring
    rw [hid, hinner, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul, norm_matrixToRowPiLp_row]

/-- **Strong-convexity quadratic gap** for `rowL12ProxObjective`: for `0 ≤ μ` and all
`X Y : Matrix m n ℝ`, `rowL12ProxObjective μ Y (rowSoftThreshold μ Y) +
(1 / 2) * ‖X - rowSoftThreshold μ Y‖ ^ 2 ≤ rowL12ProxObjective μ Y X`. -/
theorem prox_gap_rowSoftThreshold {μ : ℝ} (hμ : 0 ≤ μ) (Y X : Matrix m n ℝ) :
    rowL12ProxObjective μ Y (rowSoftThreshold μ Y) + (1 / 2) * ‖X - rowSoftThreshold μ Y‖ ^ 2 ≤
      rowL12ProxObjective μ Y X := by
  have hgap := Optimization.prox_gap_blockSoftThreshold hμ (matrixToRowPiLp Y) (matrixToRowPiLp X)
  rw [← matrixToRowPiLp_rowSoftThreshold] at hgap
  have hmap1 : ‖matrixToRowPiLp Y - matrixToRowPiLp (rowSoftThreshold μ Y)‖ =
      ‖rowSoftThreshold μ Y - Y‖ := by
    rw [← map_sub, matrixToRowPiLp.norm_map, norm_sub_rev]
  have hmap2 : ‖matrixToRowPiLp X - matrixToRowPiLp (rowSoftThreshold μ Y)‖ =
      ‖X - rowSoftThreshold μ Y‖ := by
    rw [← map_sub, matrixToRowPiLp.norm_map]
  have hmap3 : ‖matrixToRowPiLp Y - matrixToRowPiLp X‖ = ‖X - Y‖ := by
    rw [← map_sub, matrixToRowPiLp.norm_map, norm_sub_rev]
  rw [hmap1, hmap2, hmap3, weightedGroupL21_matrixToRowPiLp,
    weightedGroupL21_matrixToRowPiLp] at hgap
  rw [rowL12ProxObjective_def, rowL12ProxObjective_def]
  linarith

/-- **Ambient proximal characterization (nonnegative threshold)**: for `0 ≤ μ`,
`X ∈ ambientProxSet μ Y ↔ X = rowSoftThreshold μ Y`. -/
theorem mem_ambientProxSet_iff_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (Y X : Matrix m n ℝ) :
    X ∈ ambientProxSet μ Y ↔ X = rowSoftThreshold μ Y := by
  have hiff :=
    Optimization.isMinOn_prox_weightedGroupL21_iff_eq_blockSoftThreshold (η := 1) (ω := μ)
      zero_lt_one hμ (matrixToRowPiLp Y) (matrixToRowPiLp X)
  simp only [mul_one, one_mul] at hiff
  rw [← matrixToRowPiLp_rowSoftThreshold, matrixToRowPiLp.injective.eq_iff] at hiff
  rw [mem_ambientProxSet_iff, ← hiff]
  constructor
  · intro hmin u _
    have hZ := hmin (Set.mem_univ (matrixToRowPiLp.symm u))
    simpa [rowL12ProxObjective_eq_weightedGroupL21] using hZ
  · intro hmin Z _
    have hu := hmin (Set.mem_univ (matrixToRowPiLp Z))
    simpa [rowL12ProxObjective_eq_weightedGroupL21] using hu

/-- **Ambient proximal characterization**: for `0 < μ`, `X ∈ ambientProxSet μ Y ↔
X = rowSoftThreshold μ Y`. -/
theorem mem_ambientProxSet_iff_eq_rowSoftThreshold {μ : ℝ} (hμ : 0 < μ) (Y X : Matrix m n ℝ) :
    X ∈ ambientProxSet μ Y ↔ X = rowSoftThreshold μ Y :=
  mem_ambientProxSet_iff_of_nonneg hμ.le Y X

/-- **Ambient proximal uniqueness and closed form**: for `0 ≤ μ`,
`ambientProxSet μ Y = {rowSoftThreshold μ Y}`. -/
theorem ambientProxSet_eq_singleton_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (Y : Matrix m n ℝ) :
    ambientProxSet μ Y = {rowSoftThreshold μ Y} := by
  ext X; exact mem_ambientProxSet_iff_of_nonneg hμ Y X

/-- **Ambient proximal uniqueness and closed form**: for `0 < μ`,
`ambientProxSet μ Y = {rowSoftThreshold μ Y}`. -/
theorem ambientProxSet_eq_singleton {μ : ℝ} (hμ : 0 < μ) (Y : Matrix m n ℝ) :
    ambientProxSet μ Y = {rowSoftThreshold μ Y} :=
  ambientProxSet_eq_singleton_of_nonneg hμ.le Y

/-- **Manifold proximal characterization**: for `0 < μ` and `Y.rank ≤ k`,
`X ∈ manifoldProxSet k μ Y ↔ X = rowSoftThreshold μ Y`. -/
theorem mem_manifoldProxSet_iff_eq_rowSoftThreshold {k : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {Y : Matrix m n ℝ} (hY : Y.rank ≤ k) (X : Matrix m n ℝ) :
    X ∈ manifoldProxSet k μ Y ↔ X = rowSoftThreshold μ Y := by
  have hrk : (rowSoftThreshold μ Y).rank ≤ k := (rank_rowSoftThreshold_le μ Y).trans hY
  constructor
  · rintro ⟨_, hmin⟩
    have hle : rowL12ProxObjective μ Y X ≤ rowL12ProxObjective μ Y (rowSoftThreshold μ Y) :=
      hmin hrk
    have hgap := prox_gap_rowSoftThreshold hμ.le Y X
    have hsq : ‖X - rowSoftThreshold μ Y‖ ^ 2 ≤ 0 := by linarith
    have hnorm : ‖X - rowSoftThreshold μ Y‖ = 0 := by
      nlinarith [norm_nonneg (X - rowSoftThreshold μ Y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    refine ⟨hrk, fun Z _ ↦ ?_⟩
    have hmin : rowSoftThreshold μ Y ∈ ambientProxSet μ Y :=
      (mem_ambientProxSet_iff_eq_rowSoftThreshold hμ Y _).mpr rfl
    exact (mem_ambientProxSet_iff _ _ _).mp hmin (Set.mem_univ Z)

/-- **Manifold proximal uniqueness and closed form**: for `0 < μ` and `Y.rank ≤ k`,
`manifoldProxSet k μ Y = {rowSoftThreshold μ Y}`. -/
theorem manifoldProxSet_eq_singleton {k : ℕ} {μ : ℝ} (hμ : 0 < μ) {Y : Matrix m n ℝ}
    (hY : Y.rank ≤ k) :
    manifoldProxSet k μ Y = {rowSoftThreshold μ Y} := by
  ext X; exact mem_manifoldProxSet_iff_eq_rowSoftThreshold hμ hY X

/-- **Essentiality of `Y.rank ≤ k` in the manifold proximal characterization**: on
`Matrix (Fin 2) (Fin 2) ℝ` with `k = 1`, `Y = diag(3, 2)` has `Y.rank = 2` and
`rowSoftThreshold 1 Y = diag(2, 1)` also has rank `2`, so `rowSoftThreshold 1 Y` minimizes the
ambient proximal problem yet does not belong to `manifoldProxSet 1 1 Y`. -/
theorem exists_rank_gt_rowSoftThreshold_notMem_manifoldProxSet :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℝ,
      Y.rank = 2 ∧
      rowSoftThreshold 1 Y = Matrix.diagonal ![2, 1] ∧
      (rowSoftThreshold 1 Y).rank = 2 ∧
      rowSoftThreshold 1 Y ∈ ambientProxSet 1 Y ∧
      rowSoftThreshold 1 Y ∉ manifoldProxSet 1 1 Y := by
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
  have hY_det : Y.det = 6 := by
    rw [Matrix.det_fin_two]
    norm_num [Y]
  have hY_rk : Y.rank = 2 := by
    simpa [Fintype.card_fin] using
      Y.rank_of_isUnit ((Y.isUnit_iff_isUnit_det).mpr (by rw [hY_det]; norm_num))
  have hr0 : Y.rowL2Norm 0 = 3 := by
    rw [Matrix.rowL2Norm_def, Fin.sum_univ_two]
    have hsum : (Y 0 0) ^ 2 + (Y 0 1) ^ 2 = (3 : ℝ) ^ 2 := by norm_num [Y]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hr1 : Y.rowL2Norm 1 = 2 := by
    rw [Matrix.rowL2Norm_def, Fin.sum_univ_two]
    have hsum : (Y 1 0) ^ 2 + (Y 1 1) ^ 2 = (2 : ℝ) ^ 2 := by norm_num [Y]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hST : rowSoftThreshold 1 Y = Matrix.diagonal ![2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rowSoftThreshold_apply, Y, hr0, hr1] <;> norm_num
  have hST_det : (rowSoftThreshold 1 Y).det = 2 := by
    rw [hST, Matrix.det_fin_two]
    norm_num
  have hST_rk : (rowSoftThreshold 1 Y).rank = 2 := by
    simpa [Fintype.card_fin] using (rowSoftThreshold 1 Y).rank_of_isUnit
      (((rowSoftThreshold 1 Y).isUnit_iff_isUnit_det).mpr (by rw [hST_det]; norm_num))
  refine ⟨Y, hY_rk, hST, hST_rk, ?_, ?_⟩
  · exact (mem_ambientProxSet_iff_eq_rowSoftThreshold zero_lt_one Y _).mpr rfl
  · intro hmem
    have hle : (rowSoftThreshold 1 Y).rank ≤ 1 := ((mem_manifoldProxSet_iff 1 1 Y _).mp hmem).1
    omega

end ProximalOptimality

/-! ### 4. Riemannian proximal gradient method, threshold selector, and Armijo step -/

section RiemProxGrad

section LeastSquares

variable {m n p : Type*}

/-- Least-squares objective `f(X) = (1 / 2) * ‖A X - y‖ ^ 2`. -/
def rpgLeastSquaresObj [Fintype p] (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) : ℝ :=
  (1 / 2) * ‖A X - y‖ ^ 2

theorem rpgLeastSquaresObj_def [Fintype p] (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) :
    rpgLeastSquaresObj A y X = (1 / 2) * ‖A X - y‖ ^ 2 := rfl

/-- Euclidean gradient `∇f(X) = A^*(A X - y)` of `rpgLeastSquaresObj A y` with respect to the
Frobenius inner product, computed via the isometric Hilbert bridge `matrixToRowPiLp`. -/
def rpgLeastSquaresGrad [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) :
    Matrix m n ℝ :=
  matrixToRowPiLp.symm
    (LinearMap.adjoint (A.comp matrixToRowPiLp.symm.toLinearMap) (A X - y))

theorem rpgLeastSquaresGrad_def [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) :
    rpgLeastSquaresGrad A y X =
      matrixToRowPiLp.symm
        (LinearMap.adjoint (A.comp matrixToRowPiLp.symm.toLinearMap) (A X - y)) := rfl

/-- Fundamental adjoint property `⟪rpgLeastSquaresGrad A y X, H⟫_ℝ = ⟪A X - y, A H⟫_ℝ` with
respect to the Frobenius inner product on `Matrix m n ℝ`. -/
theorem inner_rpgLeastSquaresGrad [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X H : Matrix m n ℝ) :
    ⟪rpgLeastSquaresGrad A y X, H⟫_ℝ = ⟪A X - y, A H⟫_ℝ := by
  rw [rpgLeastSquaresGrad_def, ← inner_matrixToRowPiLp, LinearIsometryEquiv.apply_symm_apply,
    LinearMap.adjoint_inner_left]
  simp

/-- The Fréchet derivative of `rpgLeastSquaresObj A y` at `X` acts by the Frobenius inner product
with `rpgLeastSquaresGrad A y X`. -/
theorem hasFDerivAt_rpgLeastSquaresObj [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (X : Matrix m n ℝ) :
    HasFDerivAt (rpgLeastSquaresObj A y)
      ((matrixFrobeniusBilin m n (rpgLeastSquaresGrad A y X)).toContinuousLinearMap) X := by
  let _ : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusInnerProductSpace
  let L : Matrix m n ℝ →L[ℝ] EuclideanSpace ℝ p :=
    (A.comp matrixToRowPiLp.symm.toLinearMap).toContinuousLinearMap.comp
      matrixToRowPiLp.toContinuousLinearMap
  have hLA (Z : Matrix m n ℝ) : L Z = A Z := by
    simp [L, LinearMap.coe_toContinuousLinearMap']
  have hlin : HasFDerivAt (fun Z : Matrix m n ℝ ↦ L Z - y) L X :=
    (L.hasFDerivAt (x := X)).sub_const y
  have hsq : HasFDerivAt (fun Z : Matrix m n ℝ ↦ ‖L Z - y‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ (L X - y)).comp L)) X :=
    hlin.norm_sq
  have hhalf : HasFDerivAt (fun Z : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ‖L Z - y‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 : ℕ) • ((innerSL ℝ (L X - y)).comp L))) X :=
    hsq.const_mul (1 / 2 : ℝ)
  have heq : (fun Z : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ‖L Z - y‖ ^ 2) = rpgLeastSquaresObj A y := by
    ext Z; simp [rpgLeastSquaresObj_def, hLA]
  rw [heq] at hhalf
  convert hhalf using 1
  ext H
  simp only [LinearMap.coe_toContinuousLinearMap', matrixFrobeniusBilin_apply,
    ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, hLA]
  rw [inner_rpgLeastSquaresGrad]
  ring

end LeastSquares

section RankRetractAndProxStep

variable {m n p : Type*}

/-- Retracted Riemannian gradient step: applies `Matrix.bestRankApprox k` to
`X - α • Matrix.lowRankTangentProj X (rpgLeastSquaresGrad A y X)`. -/
def riemGradRetractStep [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (α : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ := by
  classical
  exact Matrix.bestRankApprox k
    (X - α • Matrix.lowRankTangentProj X (rpgLeastSquaresGrad A y X))

theorem riemGradRetractStep_def [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (α : ℝ)
    (X : Matrix m n ℝ) :
    riemGradRetractStep k A y α X =
      Matrix.bestRankApprox k
        (X - α • Matrix.lowRankTangentProj X (rpgLeastSquaresGrad A y X)) := by
  classical
  unfold riemGradRetractStep
  convert rfl

/-- `riemGradRetractStep k A y α X` always has rank at most `k`. -/
theorem rank_riemGradRetractStep_le [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (α : ℝ)
    (X : Matrix m n ℝ) :
    (riemGradRetractStep k A y α X).rank ≤ k := by
  classical
  unfold riemGradRetractStep
  exact Matrix.rank_bestRankApprox_le k _

/-- Riemannian proximal gradient step: applies row soft-thresholding `rowSoftThreshold μ` after
the rank-`k` retracted Riemannian gradient step `riemGradRetractStep k A y α X`. -/
def riemProxGradStep [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (α μ : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  rowSoftThreshold μ (riemGradRetractStep k A y α X)

theorem riemProxGradStep_def [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (α μ : ℝ)
    (X : Matrix m n ℝ) :
    riemProxGradStep k A y α μ X = rowSoftThreshold μ (riemGradRetractStep k A y α X) := rfl

/-- `riemProxGradStep k A y α μ X` always has rank at most `k`. -/
theorem rank_riemProxGradStep_le [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (α μ : ℝ)
    (X : Matrix m n ℝ) :
    (riemProxGradStep k A y α μ X).rank ≤ k :=
  (rank_rowSoftThreshold_le μ _).trans (rank_riemGradRetractStep_le k A y α X)

/-- For `0 < μ`, `riemProxGradStep k A y α μ X` is the unique element of the manifold proximal
set `manifoldProxSet k μ (riemGradRetractStep k A y α X)`. -/
theorem manifoldProxSet_riemGradRetractStep_eq_singleton [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (α : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (X : Matrix m n ℝ) :
    manifoldProxSet k μ (riemGradRetractStep k A y α X) = {riemProxGradStep k A y α μ X} :=
  manifoldProxSet_eq_singleton hμ (rank_riemGradRetractStep_le k A y α X)

theorem riemProxGradStep_mem_manifoldProxSet [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (α : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (X : Matrix m n ℝ) :
    riemProxGradStep k A y α μ X ∈ manifoldProxSet k μ (riemGradRetractStep k A y α X) := by
  rw [manifoldProxSet_riemGradRetractStep_eq_singleton k A y α hμ X]
  rfl

end RankRetractAndProxStep

/-! #### The $k$-th largest row-norm selector and cardinality bounds -/

section KthLargestRowNorm

variable {m n : Type*}

/-- Row `ℓ_2`-norms of `Z` sorted in nonincreasing order (`· ≥ ·`). -/
def sortedRowNorms [Fintype m] [Fintype n] (Z : Matrix m n ℝ) : List ℝ :=
  (Finset.univ.val.map Z.rowL2Norm).sort (· ≥ ·)

private lemma length_sortedRowNorms [Fintype m] [Fintype n] (Z : Matrix m n ℝ) :
    (sortedRowNorms Z).length = Fintype.card m := by
  simp [sortedRowNorms]

private lemma pairwise_sortedRowNorms [Fintype m] [Fintype n] (Z : Matrix m n ℝ) :
    (sortedRowNorms Z).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

private lemma sortedGE_sortedRowNorms [Fintype m] [Fintype n] (Z : Matrix m n ℝ) :
    (sortedRowNorms Z).SortedGE :=
  List.sortedGE_iff_pairwise.mpr (pairwise_sortedRowNorms Z)

private lemma coe_sortedRowNorms [Fintype m] [Fintype n] (Z : Matrix m n ℝ) :
    (sortedRowNorms Z : Multiset ℝ) = Finset.univ.val.map Z.rowL2Norm :=
  Multiset.sort_eq _ _

/-- The `k`-th largest Euclidean row norm of `Z : Matrix m n ℝ` (`1`-indexed for
`1 ≤ k ≤ Fintype.card m`, and `0` otherwise). -/
def kthLargestRowNorm [Fintype m] [Fintype n] (k : ℕ) (Z : Matrix m n ℝ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ Fintype.card m then
    (sortedRowNorms Z)[k - 1]'(by rw [length_sortedRowNorms]; omega)
  else 0

theorem kthLargestRowNorm_zero_left [Fintype m] [Fintype n] (Z : Matrix m n ℝ) :
    kthLargestRowNorm 0 Z = 0 := by
  simp [kthLargestRowNorm]

@[simp]
theorem kthLargestRowNorm_zero_right [Fintype m] [Fintype n] (k : ℕ) :
    kthLargestRowNorm k (0 : Matrix m n ℝ) = 0 := by
  unfold kthLargestRowNorm
  split_ifs with hk
  · have hmem :
        (sortedRowNorms (0 : Matrix m n ℝ))[k - 1]'(by rw [length_sortedRowNorms]; omega) ∈
          sortedRowNorms (0 : Matrix m n ℝ) := List.getElem_mem _
    rw [← Multiset.mem_coe, coe_sortedRowNorms, Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    simpa using hi.symm
  · rfl

theorem kthLargestRowNorm_nonneg [Fintype m] [Fintype n] (k : ℕ) (Z : Matrix m n ℝ) :
    0 ≤ kthLargestRowNorm k Z := by
  unfold kthLargestRowNorm
  split_ifs with hk
  · have hmem :
        (sortedRowNorms Z)[k - 1]'(by rw [length_sortedRowNorms]; omega) ∈
          sortedRowNorms Z := List.getElem_mem _
    rw [← Multiset.mem_coe, coe_sortedRowNorms, Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [← hi]
    exact Z.rowL2Norm_nonneg i
  · exact le_rfl

theorem kthLargestRowNorm_antitone [Fintype m] [Fintype n] {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ Fintype.card m) (Z : Matrix m n ℝ) :
    kthLargestRowNorm k₂ Z ≤ kthLargestRowNorm k₁ Z := by
  have hk₁' : 1 ≤ k₁ ∧ k₁ ≤ Fintype.card m := ⟨hk₁, hk.trans hk₂⟩
  have hk₂' : 1 ≤ k₂ ∧ k₂ ≤ Fintype.card m := ⟨hk₁.trans hk, hk₂⟩
  unfold kthLargestRowNorm
  split_ifs
  exact (sortedGE_sortedRowNorms Z).getElem_ge_getElem_of_le (by omega)

/-- When `m` is nonempty, `kthLargestRowNorm 1 Z` equals `Z.maxRowEuclideanNorm`. -/
theorem kthLargestRowNorm_one_eq_maxRowEuclideanNorm [Fintype m] [Fintype n] [Nonempty m]
    (Z : Matrix m n ℝ) :
    kthLargestRowNorm 1 Z = Z.maxRowEuclideanNorm := by
  have hk : 1 ≤ (1 : ℕ) ∧ 1 ≤ Fintype.card m := ⟨le_rfl, Fintype.card_pos⟩
  have hmem :
      (sortedRowNorms Z)[0]'(by rw [length_sortedRowNorms]; omega) ∈ sortedRowNorms Z :=
    List.getElem_mem _
  rw [← Multiset.mem_coe, coe_sortedRowNorms, Multiset.mem_map] at hmem
  obtain ⟨i₀, _, hi₀⟩ := hmem
  have hval : kthLargestRowNorm 1 Z =
      (sortedRowNorms Z)[0]'(by rw [length_sortedRowNorms]; omega) := by
    unfold kthLargestRowNorm
    split_ifs
    rfl
  rw [hval]
  refine le_antisymm ?_ ?_
  · rw [← hi₀]
    exact Z.rowL2Norm_le_maxRowEuclideanNorm i₀
  · rw [Z.maxRowEuclideanNorm_le_iff_rowL2Norm (by rw [← hval]; exact kthLargestRowNorm_nonneg 1 Z)]
    intro i
    have hmi : Z.rowL2Norm i ∈ sortedRowNorms Z := by
      rw [← Multiset.mem_coe, coe_sortedRowNorms]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨j, hj, hij⟩ := List.mem_iff_getElem.mp hmi
    rw [← hij]
    exact (sortedGE_sortedRowNorms Z).getElem_ge_getElem_of_le (i := j) (j := 0) (by omega)

/-- For `0 ≤ c`, the number of nonzero rows of `rowSoftThreshold c Z` equals the number of rows
of `Z` whose Euclidean norm strictly exceeds `c`. -/
theorem card_nonzeroRowFinset_rowSoftThreshold_eq [Fintype m] [Fintype n] (c : ℝ)
    (Z : Matrix m n ℝ) [DecidablePred fun i : m ↦ c < Z.rowL2Norm i] (hc : 0 ≤ c) :
    (rowSoftThreshold c Z).nonzeroRowFinset.card =
      (Finset.univ.filter fun i : m ↦ c < Z.rowL2Norm i).card := by
  congr 1
  ext i
  rw [Finset.mem_filter]
  simp [mem_nonzeroRowFinset_rowSoftThreshold_iff hc]

private lemma card_filter_lt_eq_length_sortedRowNorms [Fintype m] [Fintype n] (c : ℝ)
    (Z : Matrix m n ℝ) :
    (Finset.univ.filter fun i : m ↦ c < Z.rowL2Norm i).card =
      ((sortedRowNorms Z).filter fun r ↦ decide (c < r)).length := by
  classical
  have hm :
      (Finset.univ.filter fun i : m ↦ c < Z.rowL2Norm i).val.map Z.rowL2Norm =
        (sortedRowNorms Z : Multiset ℝ).filter fun r ↦ c < r := by
    rw [coe_sortedRowNorms, Multiset.filter_map]
    rfl
  have hcard :
      (Finset.univ.filter fun i : m ↦ c < Z.rowL2Norm i).card =
        ((Finset.univ.filter fun i : m ↦ c < Z.rowL2Norm i).val.map Z.rowL2Norm).card :=
    (Multiset.card_map Z.rowL2Norm _).symm
  rw [hcard, hm, Multiset.filter_coe, Multiset.coe_card]

/-- For every `1 ≤ k`, soft-thresholding at `kthLargestRowNorm k Z` leaves at most `k - 1` nonzero
rows. -/
theorem card_nonzeroRowFinset_rowSoftThreshold_kthLargestRowNorm_le [Fintype m] [Fintype n]
    {k : ℕ} (hk : 1 ≤ k) (Z : Matrix m n ℝ) :
    (rowSoftThreshold (kthLargestRowNorm k Z) Z).nonzeroRowFinset.card ≤ k - 1 := by
  classical
  rw [card_nonzeroRowFinset_rowSoftThreshold_eq _ Z (kthLargestRowNorm_nonneg k Z),
    card_filter_lt_eq_length_sortedRowNorms]
  by_cases hle : k ≤ Fintype.card m
  · let μ := kthLargestRowNorm k Z
    have hk' : 1 ≤ k ∧ k ≤ Fintype.card m := ⟨hk, hle⟩
    have hμ : μ = (sortedRowNorms Z)[k - 1]'(by rw [length_sortedRowNorms]; omega) := by
      simp [μ, kthLargestRowNorm, hk']
    have hsplit : sortedRowNorms Z =
        (sortedRowNorms Z).take (k - 1) ++ (sortedRowNorms Z).drop (k - 1) :=
      (List.take_append_drop (k - 1) (sortedRowNorms Z)).symm
    have hdrop : ((sortedRowNorms Z).drop (k - 1)).filter (fun r ↦ decide (μ < r)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      rw [List.mem_iff_getElem] at hr
      obtain ⟨j, hj, rfl⟩ := hr
      rw [List.length_drop] at hj
      rw [List.getElem_drop, hμ]
      have hge := (sortedGE_sortedRowNorms Z).getElem_ge_getElem_of_le
        (i := (k - 1) + j) (j := k - 1)
        (hi := by omega) (hj := by rw [length_sortedRowNorms]; omega) (by omega)
      simpa using hge
    calc ((sortedRowNorms Z).filter fun r ↦ decide (μ < r)).length
        = (((sortedRowNorms Z).take (k - 1)).filter fun r ↦ decide (μ < r)).length +
            (((sortedRowNorms Z).drop (k - 1)).filter fun r ↦ decide (μ < r)).length := by
          conv_lhs => rw [hsplit, List.filter_append, List.length_append]
      _ = (((sortedRowNorms Z).take (k - 1)).filter fun r ↦ decide (μ < r)).length := by
          rw [hdrop, List.length_nil, add_zero]
      _ ≤ ((sortedRowNorms Z).take (k - 1)).length := List.length_filter_le _ _
      _ ≤ k - 1 := List.length_take_le (k - 1) _
  · have hlt : Fintype.card m < k := not_le.mp hle
    calc ((sortedRowNorms Z).filter fun r ↦ decide (kthLargestRowNorm k Z < r)).length
        ≤ (sortedRowNorms Z).length := List.length_filter_le _ _
      _ = Fintype.card m := length_sortedRowNorms Z
      _ ≤ k - 1 := by omega

/-- Soft-thresholding at `kthLargestRowNorm (k + 1) Z` leaves at most `k` nonzero rows. -/
theorem card_nonzeroRowFinset_rowSoftThreshold_kthLargestRowNorm_succ_le [Fintype m] [Fintype n]
    (k : ℕ) (Z : Matrix m n ℝ) :
    (rowSoftThreshold (kthLargestRowNorm (k + 1) Z) Z).nonzeroRowFinset.card ≤ k :=
  (card_nonzeroRowFinset_rowSoftThreshold_kthLargestRowNorm_le (Nat.succ_pos k) Z).trans_eq
    (Nat.add_sub_cancel k 1)

/-- Whenever `0 ≤ c < kthLargestRowNorm k Z` (`1 ≤ k ≤ Fintype.card m`), at least `k` rows of
`Z` survive `rowSoftThreshold c Z` (matching the decaying-threshold active-row behavior). -/
theorem card_le_nonzeroRowFinset_rowSoftThreshold_of_lt_kthLargestRowNorm [Fintype m] [Fintype n]
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card m) {c : ℝ} (hc0 : 0 ≤ c) (Z : Matrix m n ℝ)
    (hc : c < kthLargestRowNorm k Z) :
    k ≤ (rowSoftThreshold c Z).nonzeroRowFinset.card := by
  classical
  rw [card_nonzeroRowFinset_rowSoftThreshold_eq _ Z hc0, card_filter_lt_eq_length_sortedRowNorms]
  have hk' : 1 ≤ k ∧ k ≤ Fintype.card m := ⟨hk1, hk2⟩
  have htake : ((sortedRowNorms Z).take k).filter (fun r ↦ decide (c < r)) =
      (sortedRowNorms Z).take k := by
    rw [List.filter_eq_self]
    intro r hr
    rw [List.mem_iff_getElem] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    rw [List.length_take, length_sortedRowNorms, min_eq_left hk2] at hj
    rw [List.getElem_take]
    have hj_len : j < (sortedRowNorms Z).length := by rw [length_sortedRowNorms]; omega
    have hge := (sortedGE_sortedRowNorms Z).getElem_ge_getElem_of_le
      (i := k - 1) (j := j) (hi := by rw [length_sortedRowNorms]; omega)
      (hj := hj_len) (by omega)
    have hlt_r : c < (sortedRowNorms Z)[j]'hj_len := by
      have hμ : kthLargestRowNorm k Z = (sortedRowNorms Z)[k - 1]'(by
          rw [length_sortedRowNorms]; omega) := by
        simp [kthLargestRowNorm, hk']
      linarith [hμ, hge]
    simpa using hlt_r
  have hsplit : sortedRowNorms Z = (sortedRowNorms Z).take k ++ (sortedRowNorms Z).drop k :=
    (List.take_append_drop k (sortedRowNorms Z)).symm
  calc k = min k (sortedRowNorms Z).length := by rw [length_sortedRowNorms, min_eq_left hk2]
    _ = ((sortedRowNorms Z).take k).length := List.length_take.symm
    _ = (((sortedRowNorms Z).take k).filter fun r ↦ decide (c < r)).length := by rw [htake]
    _ ≤ ((sortedRowNorms Z).filter fun r ↦ decide (c < r)).length := by
        conv_rhs => rw [hsplit, List.filter_append, List.length_append]
        exact Nat.le_add_right _ _

end KthLargestRowNorm

/-! #### Armijo backtracking, hard-thresholded initialization, Algorithm 3, and Remark 3.5 -/

section Algorithm3AndRemark

variable {m n p : Type*}

/-- Armijo condition on the rank-`k` retracted Riemannian gradient step with backtracking
parameters `β, γ` and exponent `q`. -/
def rpgArmijoCond [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (β γ : ℝ) (X : Matrix m n ℝ) (q : ℕ) : Prop := by
  classical
  exact
    let g := Matrix.lowRankTangentProj X (rpgLeastSquaresGrad A y X)
    rpgLeastSquaresObj A y X - rpgLeastSquaresObj A y (riemGradRetractStep k A y (β ^ q) X) ≥
      γ * β ^ q * ‖g‖ ^ 2

theorem rpgArmijoCond_def [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (β γ : ℝ) (X : Matrix m n ℝ) (q : ℕ) :
    rpgArmijoCond k A y β γ X q =
      (rpgLeastSquaresObj A y X - rpgLeastSquaresObj A y (riemGradRetractStep k A y (β ^ q) X) ≥
        γ * β ^ q * ‖Matrix.lowRankTangentProj X (rpgLeastSquaresGrad A y X)‖ ^ 2) := by
  classical
  unfold rpgArmijoCond
  convert rfl

/-- Armijo backtracking step size on the retracted gradient step (falling back to `1` if no
nonnegative integer satisfies `rpgArmijoCond`). -/
def rpgArmijoStepSize [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (β γ : ℝ) (X : Matrix m n ℝ) : ℝ := by
  classical
  exact if h : ∃ q : ℕ, rpgArmijoCond k A y β γ X q then β ^ Nat.find h else 1

theorem rpgArmijoStepSize_pos [Fintype m] [Fintype n] [Fintype p]
    {β : ℝ} (hβ : 0 < β) (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ p) (γ : ℝ) (X : Matrix m n ℝ) :
    0 < rpgArmijoStepSize k A y β γ X := by
  classical
  rw [rpgArmijoStepSize]
  split_ifs with h
  · exact pow_pos hβ _
  · exact one_pos

theorem rpgArmijoCond_of_exists [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (β γ : ℝ) (X : Matrix m n ℝ) (h : ∃ q : ℕ, rpgArmijoCond k A y β γ X q) :
    let α := rpgArmijoStepSize k A y β γ X
    rpgLeastSquaresObj A y X - rpgLeastSquaresObj A y (riemGradRetractStep k A y α X) ≥
      γ * α * ‖Matrix.lowRankTangentProj X (rpgLeastSquaresGrad A y X)‖ ^ 2 := by
  classical
  dsimp only
  have hα : rpgArmijoStepSize k A y β γ X = β ^ Nat.find h := by
    rw [rpgArmijoStepSize]
    split_ifs
    rfl
  rw [hα, ← rpgArmijoCond_def]
  exact Nat.find_spec h

/-- Canonical choice of up to `s` row indices of `Z` with largest Euclidean row norms. -/
def rpgTopRows [Fintype m] [Fintype n] (s : ℕ) (Z : Matrix m n ℝ) : Finset m := by
  classical
  exact (Finset.univ.toList.insertionSort
    (fun i₁ i₂ : m ↦ Z.rowL2Norm i₂ ≤ Z.rowL2Norm i₁) |>.take s).toFinset

theorem card_rpgTopRows_le [Fintype m] [Fintype n] (s : ℕ) (Z : Matrix m n ℝ) :
    (rpgTopRows s Z).card ≤ s := by
  classical
  rw [rpgTopRows]
  exact (List.toFinset_card_le _).trans (List.length_take_le s _)

/-- Row hard-thresholding operator `\mathbf{H}_s(Z)` retaining up to `s` largest-norm rows of
`Z` and zeroing all remaining rows. -/
def rpgRowHardThreshold [Fintype m] [Fintype n] (s : ℕ) (Z : Matrix m n ℝ) : Matrix m n ℝ := by
  classical
  exact Matrix.of fun i j ↦ if i ∈ rpgTopRows s Z then Z i j else 0

theorem rpgRowHardThreshold_def [Fintype m] [Fintype n] (s : ℕ) (Z : Matrix m n ℝ) :
    rpgRowHardThreshold s Z =
      Matrix.of fun i j ↦ @ite _ (i ∈ rpgTopRows s Z) (Classical.propDecidable _) (Z i j) 0 := by
  classical
  unfold rpgRowHardThreshold
  convert rfl

@[simp, grind =]
theorem rpgRowHardThreshold_apply [Fintype m] [Fintype n] (s : ℕ) (Z : Matrix m n ℝ)
    [DecidablePred (· ∈ rpgTopRows s Z)] (i : m) (j : n) :
    rpgRowHardThreshold s Z i j = if i ∈ rpgTopRows s Z then Z i j else 0 := by
  rw [rpgRowHardThreshold_def, Matrix.of_apply]
  congr 1

theorem card_nonzeroRowFinset_rpgRowHardThreshold_le [Fintype m] [Fintype n]
    (s : ℕ) (Z : Matrix m n ℝ) :
    (rpgRowHardThreshold s Z).nonzeroRowFinset.card ≤ s := by
  classical
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (card_rpgTopRows_le s Z)
  rw [Matrix.mem_nonzeroRowFinset_iff] at hi
  obtain ⟨j, hj⟩ := hi
  by_contra hnot
  exact hj (by simp [rpgRowHardThreshold_apply, hnot])

theorem rank_rpgRowHardThreshold_le [Fintype m] [Fintype n] (s : ℕ) (Z : Matrix m n ℝ) :
    (rpgRowHardThreshold s Z).rank ≤ Z.rank := by
  classical
  have hdiag :
      rpgRowHardThreshold s Z =
        Matrix.diagonal (fun i : m ↦ if i ∈ rpgTopRows s Z then (1 : ℝ) else 0) * Z := by
    ext i j
    rw [rpgRowHardThreshold_apply, Matrix.diagonal_mul]
    split_ifs <;> simp
  rw [hdiag]
  exact Matrix.rank_mul_le_right _ _

/-- Initial iterate `X₁ = (\mathbf{T}_k \circ \mathbf{H}_{s₀})(α₀ A^* y)` of the Riemannian
proximal gradient method. -/
def rpgInit [Fintype m] [Fintype n] [Fintype p]
    (k s₀ : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α₀ : ℝ) : Matrix m n ℝ := by
  classical
  exact Matrix.bestRankApprox k (rpgRowHardThreshold s₀
    (α₀ • matrixToRowPiLp.symm (LinearMap.adjoint (A.comp matrixToRowPiLp.symm.toLinearMap) y)))

theorem rank_rpgInit_le [Fintype m] [Fintype n] [Fintype p]
    (k s₀ : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α₀ : ℝ) :
    (rpgInit k s₀ A y α₀).rank ≤ k := by
  classical
  unfold rpgInit
  exact Matrix.rank_bestRankApprox_le k _

/-- Full sequence generated by the Riemannian proximal gradient method with starting iterate `X₁`,
step-size schedule `α : ℕ → ℝ`, and threshold decay factor `τ` (`μ_ℓ = τ ^ ℓ * \max_k(...)`). -/
def riemProxGradSeq [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (X₁ : Matrix m n ℝ) (α : ℕ → ℝ) (τ : ℝ) : ℕ → Matrix m n ℝ
  | 0 => 0
  | 1 => X₁
  | ℓ + 2 =>
    let X := riemProxGradSeq k A y X₁ α τ (ℓ + 1)
    let Z := riemGradRetractStep k A y (α (ℓ + 1)) X
    let μ := τ ^ (ℓ + 1) * kthLargestRowNorm k Z
    rowSoftThreshold μ Z

@[simp]
theorem riemProxGradSeq_zero [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (X₁ : Matrix m n ℝ) (α : ℕ → ℝ) (τ : ℝ) :
    riemProxGradSeq k A y X₁ α τ 0 = 0 := rfl

@[simp]
theorem riemProxGradSeq_one [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (X₁ : Matrix m n ℝ) (α : ℕ → ℝ) (τ : ℝ) :
    riemProxGradSeq k A y X₁ α τ 1 = X₁ := rfl

theorem riemProxGradSeq_succ_of_one_le [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (X₁ : Matrix m n ℝ) (α : ℕ → ℝ) (τ : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    riemProxGradSeq k A y X₁ α τ (ℓ + 1) =
      let Z := riemGradRetractStep k A y (α ℓ) (riemProxGradSeq k A y X₁ α τ ℓ)
      riemProxGradStep k A y (α ℓ) (τ ^ ℓ * kthLargestRowNorm k Z)
        (riemProxGradSeq k A y X₁ α τ ℓ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rfl

/-- Every iterate of `riemProxGradSeq` lies in `{X | X.rank ≤ k}` whenever `X₁.rank ≤ k`. -/
theorem rank_riemProxGradSeq_le [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    {X₁ : Matrix m n ℝ} (hX₁ : X₁.rank ≤ k) (α : ℕ → ℝ) (τ : ℝ) (ℓ : ℕ) :
    (riemProxGradSeq k A y X₁ α τ ℓ).rank ≤ k := by
  cases ℓ with
  | zero =>
    rw [riemProxGradSeq_zero]
    simp
  | succ ℓ' =>
    cases ℓ' with
    | zero => exact hX₁
    | succ r =>
      change (riemProxGradStep k A y (α (r + 1)) _ (riemProxGradSeq k A y X₁ α τ (r + 1))).rank ≤ k
      exact rank_riemProxGradStep_le k A y (α (r + 1)) _ _

/-- Every update `ℓ ≥ 1` of `riemProxGradSeq` solves the manifold proximal subproblem whenever its
threshold `τ ^ ℓ * kthLargestRowNorm k Z` is strictly positive. -/
theorem riemProxGradSeq_succ_mem_manifoldProxSet [Fintype m] [Fintype n] [Fintype p]
    (k : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (X₁ : Matrix m n ℝ) (α : ℕ → ℝ) (τ : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hμ : 0 < τ ^ ℓ * kthLargestRowNorm k
      (riemGradRetractStep k A y (α ℓ) (riemProxGradSeq k A y X₁ α τ ℓ))) :
    riemProxGradSeq k A y X₁ α τ (ℓ + 1) ∈
      manifoldProxSet k (τ ^ ℓ * kthLargestRowNorm k
        (riemGradRetractStep k A y (α ℓ) (riemProxGradSeq k A y X₁ α τ ℓ)))
        (riemGradRetractStep k A y (α ℓ) (riemProxGradSeq k A y X₁ α τ ℓ)) := by
  rw [riemProxGradSeq_succ_of_one_le k A y X₁ α τ hℓ]
  exact riemProxGradStep_mem_manifoldProxSet k A y (α ℓ) hμ _

/-- Full sequence generated by the Riemannian proximal gradient method with Armijo backtracking
steps `rpgArmijoStepSize` and initialization `X₁ = rpgInit k s₀ A y α₀`. -/
def riemProxGradArmijoSeq [Fintype m] [Fintype n] [Fintype p]
    (k s₀ : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α₀ β γ τ : ℝ) : ℕ → Matrix m n ℝ
  | 0 => 0
  | 1 => rpgInit k s₀ A y α₀
  | ℓ + 2 =>
    let X := riemProxGradArmijoSeq k s₀ A y α₀ β γ τ (ℓ + 1)
    let α := rpgArmijoStepSize k A y β γ X
    let Z := riemGradRetractStep k A y α X
    let μ := τ ^ (ℓ + 1) * kthLargestRowNorm k Z
    rowSoftThreshold μ Z

/-- Every iterate of `riemProxGradArmijoSeq` has rank at most `k`. -/
theorem rank_riemProxGradArmijoSeq_le [Fintype m] [Fintype n] [Fintype p]
    (k s₀ : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α₀ β γ τ : ℝ) (ℓ : ℕ) :
    (riemProxGradArmijoSeq k s₀ A y α₀ β γ τ ℓ).rank ≤ k := by
  cases ℓ with
  | zero =>
    change (0 : Matrix m n ℝ).rank ≤ k
    simp
  | succ ℓ' =>
    cases ℓ' with
    | zero => exact rank_rpgInit_le k s₀ A y α₀
    | succ r =>
      change (riemProxGradStep k A y _ _ (riemProxGradArmijoSeq k s₀ A y α₀ β γ τ (r + 1))).rank ≤ k
      exact rank_riemProxGradStep_le k A y _ _ _

/-- Riemannian IHT update using the reversed quasi-optimal projection
`\hat{\mathbf{P}}_{k,s} = \mathbf{H}_s \circ \mathbf{T}_k`. -/
def rpgRiemIhtHatStep [Fintype m] [Fintype n] [Fintype p]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p)
    (α : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  rpgRowHardThreshold s (riemGradRetractStep k A y α X)

/-- **Structural correspondence with reversed-projection Riemannian IHT**: both
`rpgRiemIhtHatStep` and `riemProxGradStep` apply the same retracted Riemannian gradient step
`Z = riemGradRetractStep k A y α X`; replacing the outer hard row-thresholding
`rpgRowHardThreshold s` with `rowSoftThreshold μ` yields `riemProxGradStep k A y α μ X`, which for
`0 < μ` is the unique element of `manifoldProxSet k μ Z` and preserves `rank ≤ k`. -/
theorem remark_riemIhtHat_to_riemProxGrad [Fintype m] [Fintype n] [Fintype p]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) (α : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (X : Matrix m n ℝ) :
    let Z := riemGradRetractStep k A y α X
    rpgRiemIhtHatStep k s A y α X = rpgRowHardThreshold s Z ∧
    riemProxGradStep k A y α μ X = rowSoftThreshold μ Z ∧
    (rpgRiemIhtHatStep k s A y α X).rank ≤ k ∧
    (rpgRiemIhtHatStep k s A y α X).nonzeroRowFinset.card ≤ s ∧
    (riemProxGradStep k A y α μ X).rank ≤ k ∧
    manifoldProxSet k μ Z = {riemProxGradStep k A y α μ X} := by
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact (rank_rpgRowHardThreshold_le s _).trans (rank_riemGradRetractStep_le k A y α X)
  · exact card_nonzeroRowFinset_rpgRowHardThreshold_le s _
  · exact rank_riemProxGradStep_le k A y α μ X
  · exact manifoldProxSet_riemGradRetractStep_eq_singleton k A y α hμ X

end Algorithm3AndRemark

end RiemProxGrad

end Papers.arxiv_2103_02356

end
