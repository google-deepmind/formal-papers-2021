module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Balaji, R. B. Bapat, Shivani Goel,
   "Generalized Euclidean distance matrices", arXiv:2103.03603,
   https://arxiv.org/abs/2103.03603. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_03603.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Constructing Infinitely Divisible Matrices from Generalized Distance Matrices

This module formalizes Section 3 (Application, Section 3.1: Constructing infinitely divisible
matrices) and the introductory elliptic-matrix reciprocal theorem of R. Balaji, R. B. Bapat, and
Shivani Goel, *Generalized Euclidean distance matrices* (`arXiv:2103.03603v2`), in Lean with
standard axioms.

## Main declarations

* **Infinitely divisible matrices and positive-semidefinite closure**:
  `IsInfinitelyDivisible`, `isInfinitelyDivisible_def`, `isInfinitelyDivisible_iff`,
  `isInfinitelyDivisible_iff_forall_pos`, `posSemidef_allOnesMatrix`, `posSemidef_hadamard`,
  `posSemidef_entrywise_pow`, `posSemidef_diag_mul`, `posSemidef_of_tendsto`,
  `IsInfinitelyDivisible.posSemidef_self`, `IsInfinitelyDivisible.hadamard`,
  `IsInfinitelyDivisible.rpow`, `IsInfinitelyDivisible.diag_mul`.
* **Bapat's reciprocal theorem for positive matrices with at most one positive eigenvalue**:
  `posEigenvalueCount_eq_one_of_isSymm_of_pos`,
  `isInfinitelyDivisible_inv_of_isSymm_of_pos_of_posEigenvalueCount_le_one`,
  `isInfinitelyDivisible_inv_of_isSymm_of_pos_of_posEigenvalueCount_eq_one`.
* **Entrywise minimum positive-semidefinite matrix**:
  `posSemidef_min_matrix`.
* **Symmetrized maximum generalized distance matrices and sharp reciprocal theorem**:
  `gedmMaxMatrix`, `gedmMaxMatrix_def`, `gedmMaxMatrix_apply`, `isSymm_gedmMaxMatrix`,
  `gedmMaxMatrix_diag_apply`, `ker_mulVecLin_eq_span_onesVec_of_isGenLaplacian_of_rank`,
  `diag_pos_of_isGenLaplacian_of_rank`, `gedm_pos_of_ne_of_isGenLaplacian_of_rank`,
  `gedm_pos_of_isGenLaplacian_of_rank_of_ne`, `forall_pos_gedmMaxMatrix_iff_ne`,
  `not_forall_pos_gedmMaxMatrix_exampleLaplacian_eq_params`,
  `not_isInfinitelyDivisible_inv_gedmMaxMatrix_exampleLaplacian_eq_params`,
  `not_forall_pos_gedmMaxMatrix_fin_one`,
  `posEigenvalueCount_gedmMaxMatrix_eq_one`,
  `pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix`,
  `pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix_exampleLaplacian`.

## Source correspondence

* Section 1 (Introduction, elliptic matrices and infinitely divisible reciprocals) and Section 3.1
  citation to Bapat `[mp]`, Theorem 4.2.9:
  `isInfinitelyDivisible_inv_of_isSymm_of_pos_of_posEigenvalueCount_le_one`,
  `isInfinitelyDivisible_inv_of_isSymm_of_pos_of_posEigenvalueCount_eq_one`.
* Section 3.1 (infinitely divisible matrices, entrywise minimum positive semidefiniteness, and
  Theorem 3.1):
  `IsInfinitelyDivisible`, `posSemidef_min_matrix`, `gedmMaxMatrix`,
  `posEigenvalueCount_gedmMaxMatrix_eq_one`,
  `pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix`,
  `pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix_exampleLaplacian`.

## Formalization notes

* **Distinct-parameter and order hypotheses in Section 3.1, Theorem 3.1 (`arXiv:2103.03603v2`)**:
  For an `n × n` generalized Laplacian `S` of rank `n - 1` and parameters `a, b > 0`, Theorem 3.1
  defines `d_{ij} = a^2 s_{ii} + b^2 s_{jj} - 2ab s_{ij}` and `f_{ij} = \max(d_{ij}, d_{ji})`, and
  asserts that every `f_{ij} > 0` and `[1 / f_{ij}]` is infinitely divisible. In the proof, strict
  positivity of `d_{ij}` is deduced from positive definiteness of every `2 × 2` principal submatrix
  of `S`. That argument applies to off-diagonal pairs `i ≠ j` (for any `a, b > 0`, formalized as
  `gedm_pos_of_ne_of_isGenLaplacian_of_rank`), whereas on the diagonal
  `f_{ii} = d_{ii} = (a - b)^2 s_{ii}` vanishes whenever `a = b` (illustrated on Example 1.4's
  `3 × 3` generalized Laplacian `exampleLaplacian` at `a = b = 1` in
  `not_forall_pos_gedmMaxMatrix_exampleLaplacian_eq_params` and
  `not_isInfinitelyDivisible_inv_gedmMaxMatrix_exampleLaplacian_eq_params`), and also vanishes in
  the degenerate `1 × 1` case `n = 1`, `S = 0` (`not_forall_pos_gedmMaxMatrix_fin_one`). For
  `2 ≤ n`, `forall_pos_gedmMaxMatrix_iff_ne` shows that `∀ i j, 0 < f_{ij}` holds if and only if
  `a ≠ b`, and `pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix` establishes the theorem under
  `2 ≤ n` and `a ≠ b`.
-/

public section

open Filter Polynomial
open scoped Finset InnerProductSpace Matrix Topology

namespace Papers.arxiv_2103_03603

/-! ### 1. Infinitely divisible matrices and positive-semidefinite closure -/

section InfinitelyDivisible

/-- An `n × n` real matrix `E` is **infinitely divisible** if it is symmetric, entrywise
nonnegative, and for every `r ≥ 0` the entrywise real power `[E i j ^ r]` is positive
semidefinite. -/
def IsInfinitelyDivisible {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  E.IsSymm ∧ E.IsEntrywiseNonneg ∧ ∀ r : ℝ, 0 ≤ r → (Matrix.of fun i j ↦ E i j ^ r).PosSemidef
/-- Definitional unfolding of `IsInfinitelyDivisible`. -/
theorem isInfinitelyDivisible_def {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :
    IsInfinitelyDivisible E ↔ E.IsSymm ∧ E.IsEntrywiseNonneg ∧
      ∀ r : ℝ, 0 ≤ r → (Matrix.of fun i j ↦ E i j ^ r).PosSemidef := by rfl
/-- Characterization of `IsInfinitelyDivisible E`. -/
@[simp, grind =] theorem isInfinitelyDivisible_iff {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} :
    IsInfinitelyDivisible E ↔ E.IsSymm ∧ E.IsEntrywiseNonneg ∧
      ∀ r : ℝ, 0 ≤ r → (Matrix.of fun i j ↦ E i j ^ r).PosSemidef := by rfl
/-- Every infinitely divisible matrix is symmetric. -/
theorem IsInfinitelyDivisible.isSymm {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsInfinitelyDivisible E) : E.IsSymm := hE.1
/-- Every infinitely divisible matrix is entrywise nonnegative. -/
theorem IsInfinitelyDivisible.isEntrywiseNonneg {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsInfinitelyDivisible E) : E.IsEntrywiseNonneg := hE.2.1
/-- For an infinitely divisible matrix `E` and any `r ≥ 0`, the Hadamard power `[E i j ^ r]` is
positive semidefinite. -/
theorem IsInfinitelyDivisible.posSemidef_rpow {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsInfinitelyDivisible E) {r : ℝ} (hr : 0 ≤ r) :
    (Matrix.of fun i j ↦ E i j ^ r).PosSemidef := hE.2.2 r hr
/-- Every infinitely divisible matrix is positive semidefinite (`r = 1`). -/
theorem IsInfinitelyDivisible.posSemidef_self {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsInfinitelyDivisible E) : E.PosSemidef := by
  have heq : (Matrix.of fun i j ↦ E i j ^ (1 : ℝ)) = E := by ext i j; simp
  have h1 := hE.posSemidef_rpow zero_le_one; rwa [heq] at h1
/-- The `n × n` all-ones matrix `allOnesMatrix n` is positive semidefinite. -/
theorem posSemidef_allOnesMatrix (n : ℕ) : (allOnesMatrix n).PosSemidef := by
  rw [allOnesMatrix_eq_vecMulVec_onesVec]
  simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (onesVec n)
/-- Equivalently, a symmetric entrywise nonnegative matrix `E` is infinitely divisible iff
`[E i j ^ r]` is positive semidefinite for all strictly positive exponents `r > 0` (since at
`r = 0` every entry equals `1`, giving `allOnesMatrix n`). -/
theorem isInfinitelyDivisible_iff_forall_pos {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} :
    IsInfinitelyDivisible E ↔ E.IsSymm ∧ E.IsEntrywiseNonneg ∧
      ∀ r : ℝ, 0 < r → (Matrix.of fun i j ↦ E i j ^ r).PosSemidef := by
  rw [isInfinitelyDivisible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h r hr ↦ h r hr.le, fun h r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hpos
  · have h1 : (Matrix.of fun i j : Fin n ↦ E i j ^ (0 : ℝ)) = allOnesMatrix n := by ext i j; simp
    rw [h1]; exact posSemidef_allOnesMatrix n
  · exact h r hpos
/-- `allOnesMatrix n` is infinitely divisible. -/
theorem isInfinitelyDivisible_allOnesMatrix (n : ℕ) : IsInfinitelyDivisible (allOnesMatrix n) := by
  refine ⟨isSymm_allOnesMatrix n, Matrix.isEntrywiseNonneg_iff.mpr fun _ _ ↦ by simp, fun r _ ↦ ?_⟩
  have h1 : (Matrix.of fun i j : Fin n ↦ allOnesMatrix n i j ^ r) = allOnesMatrix n := by
    ext i j; simp
  rw [h1]; exact posSemidef_allOnesMatrix n
/-- **Schur product theorem**: the Hadamard product of two positive semidefinite real matrices is
positive semidefinite. -/
theorem posSemidef_hadamard {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊙ B).PosSemidef := hA.hadamard hB
/-- Every natural entrywise power `[M i j ^ k]` of a positive semidefinite matrix `M` is positive
semidefinite. -/
theorem posSemidef_entrywise_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (k : ℕ) : (Matrix.of fun i j ↦ M i j ^ k).PosSemidef := hM.hadamard_pow k
/-- Diagonal congruence `[c i * c j * M i j]` preserves positive semidefiniteness. -/
theorem posSemidef_diag_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (c : Fin n → ℝ) :
    (Matrix.of fun i j ↦ c i * c j * M i j).PosSemidef := by
  have hdiag : (Matrix.diagonal c)ᴴ = Matrix.diagonal c := by
    ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h, eq_comm]
  have heq : (Matrix.of fun i j ↦ c i * c j * M i j) =
      (Matrix.diagonal c)ᴴ * M * Matrix.diagonal c := by
    rw [hdiag]; ext i j; simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  rw [heq]; exact hM.conjTranspose_mul_mul_same (Matrix.diagonal c)

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp only [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Entrywise limits of positive semidefinite matrices are positive semidefinite. -/
theorem posSemidef_of_tendsto {n : ℕ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hF : ∀ N, (F N).PosSemidef)
    (hlim : ∀ i j, Tendsto (fun N ↦ F N i j) atTop (𝓝 (M i j))) : M.PosSemidef := by
  have hSymm : M.IsSymm := by
    ext i j; rw [Matrix.transpose_apply]
    have hji : Tendsto (fun N ↦ F N i j) atTop (𝓝 (M j i)) := by
      have hcongr : (fun N ↦ F N i j) = fun N ↦ F N j i :=
        funext fun N ↦ by simpa [star_trivial] using (hF N).isHermitian.apply j i
      rw [hcongr]; exact hlim j i
    exact tendsto_nhds_unique hji (hlim i j)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (M.isHermitian_iff_isSymm.mpr hSymm)
    fun x ↦ ?_
  have hquad : Tendsto (fun N ↦ star x ⬝ᵥ (F N *ᵥ x)) atTop (𝓝 (star x ⬝ᵥ (M *ᵥ x))) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    exact tendsto_sum_finset _ fun i _ ↦
      Tendsto.const_mul (x i) (tendsto_sum_finset _ fun j _ ↦ (hlim i j).mul_const (x j))
  exact ge_of_tendsto' hquad fun N ↦ (hF N).dotProduct_mulVec_nonneg x

/-- Infinitely divisible matrices are closed under the Hadamard product. -/
theorem IsInfinitelyDivisible.hadamard {n : ℕ} {E₁ E₂ : Matrix (Fin n) (Fin n) ℝ}
    (hE₁ : IsInfinitelyDivisible E₁) (hE₂ : IsInfinitelyDivisible E₂) :
    IsInfinitelyDivisible (E₁ ⊙ E₂) := by
  refine ⟨Matrix.IsSymm.ext fun i j ↦ by simp [hE₁.isSymm.apply i j, hE₂.isSymm.apply i j],
    Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ mul_nonneg
      (Matrix.isEntrywiseNonneg_iff.mp hE₁.isEntrywiseNonneg i j)
      (Matrix.isEntrywiseNonneg_iff.mp hE₂.isEntrywiseNonneg i j), fun r hr ↦ ?_⟩
  have heq : (Matrix.of fun i j ↦ (E₁ ⊙ E₂) i j ^ r) =
      (Matrix.of fun i j ↦ E₁ i j ^ r) ⊙ (Matrix.of fun i j ↦ E₂ i j ^ r) := by
    ext i j
    exact Real.mul_rpow (Matrix.isEntrywiseNonneg_iff.mp hE₁.isEntrywiseNonneg i j)
      (Matrix.isEntrywiseNonneg_iff.mp hE₂.isEntrywiseNonneg i j)
  rw [heq]; exact posSemidef_hadamard (hE₁.posSemidef_rpow hr) (hE₂.posSemidef_rpow hr)

/-- Nonnegative entrywise powers preserve `IsInfinitelyDivisible`. -/
theorem IsInfinitelyDivisible.rpow {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsInfinitelyDivisible E) {s : ℝ} (hs : 0 ≤ s) :
    IsInfinitelyDivisible (Matrix.of fun i j ↦ E i j ^ s) := by
  refine ⟨Matrix.IsSymm.ext fun i j ↦ by simp [hE.isSymm.apply i j],
    Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦
      Real.rpow_nonneg (Matrix.isEntrywiseNonneg_iff.mp hE.isEntrywiseNonneg i j) s, fun r hr ↦ ?_⟩
  have heq : (Matrix.of fun i j ↦ (Matrix.of fun a b ↦ E a b ^ s) i j ^ r) =
      Matrix.of fun i j ↦ E i j ^ (s * r) := by
    ext i j; simp only [Matrix.of_apply]
    exact (Real.rpow_mul (Matrix.isEntrywiseNonneg_iff.mp hE.isEntrywiseNonneg i j) s r).symm
  rw [heq]; exact hE.posSemidef_rpow (mul_nonneg hs hr)

/-- Nonnegative diagonal congruence preserves `IsInfinitelyDivisible`. -/
theorem IsInfinitelyDivisible.diag_mul {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsInfinitelyDivisible E) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsInfinitelyDivisible (Matrix.of fun i j ↦ c i * c j * E i j) := by
  refine ⟨Matrix.IsSymm.ext fun i j ↦ by simp only [Matrix.of_apply, hE.isSymm.apply i j]; ring,
    Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ mul_nonneg (mul_nonneg (hc i) (hc j))
      (Matrix.isEntrywiseNonneg_iff.mp hE.isEntrywiseNonneg i j), fun r hr ↦ ?_⟩
  have heq : (Matrix.of fun i j ↦ (Matrix.of fun a b ↦ c a * c b * E a b) i j ^ r) =
      Matrix.of fun i j ↦ c i ^ r * c j ^ r * E i j ^ r := by
    ext i j; simp only [Matrix.of_apply]
    rw [Real.mul_rpow (mul_nonneg (hc i) (hc j))
      (Matrix.isEntrywiseNonneg_iff.mp hE.isEntrywiseNonneg i j), Real.mul_rpow (hc i) (hc j)]
  rw [heq]; exact posSemidef_diag_mul (hE.posSemidef_rpow hr) (fun i ↦ c i ^ r)

end InfinitelyDivisible

/-! ### 2. Bapat's reciprocal theorem for positive elliptic matrices -/

section BapatReciprocal

private lemma ring_choose_add_sub_one_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    0 ≤ Ring.choose (r + m - 1) m := by
  have hp : 0 ≤ (ascPochhammer ℝ m).eval r := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]
      exact mul_nonneg ih (by positivity)
  have hfact : (m.factorial : ℝ) * Ring.choose (r + m - 1) m = (ascPochhammer ℝ m).eval r := by
    rw [← Ring.multichoose_eq, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  exact nonneg_of_mul_nonneg_right (hfact ▸ hp) hpos

private lemma hasSum_binomial_inv_one_sub_rpow (r : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ Ring.choose (r + m - 1) m * x ^ m) (1 / (1 - x) ^ r) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero r).hasSum hmem
  simpa [FormalMultilinearSeries.ofScalars, mul_comm] using hs

private lemma abs_lt_one_of_posSemidef_of_lt_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hlt : ∀ i j, M i j < 1) (i j : Fin n) : |M i j| < 1 := by
  have hii0 : 0 ≤ M i i := hM.diag_nonneg
  have hjj0 : 0 ≤ M j j := hM.diag_nonneg
  have hii1 : M i i < 1 := hlt i i
  have hjj1 : M j j < 1 := hlt j j
  have hcs : M i j ^ 2 ≤ M i i * M j j := by
    simpa [RCLike.normSq_apply, sq] using hM.normSq_le i j
  rw [abs_lt]; constructor <;> nlinarith

/-- On a nonempty index set, any symmetric entrywise positive matrix with at most one positive
eigenvalue has `posEigenvalueCount G = 1`. -/
theorem posEigenvalueCount_eq_one_of_isSymm_of_pos {n : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} (hSymm : G.IsSymm) (hPos : ∀ i j, 0 < G i j)
    (hEig : posEigenvalueCount G ≤ 1) : posEigenvalueCount G = 1 := by
  let e₀ : Fin n → ℝ := Pi.single 0 1
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {e₀}
  have hsingle_ne : e₀ ≠ 0 := by intro h; have h0 : e₀ 0 = 0 := congrFun h 0; norm_num [e₀] at h0
  have hW_pos : ∀ w ∈ W, w ≠ 0 → 0 < w ⬝ᵥ (G *ᵥ w) := by
    intro w hw hw0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hc : c ≠ 0 := fun hc0 ↦ hw0 (by simp [hc0])
    have hq : (c • e₀) ⬝ᵥ (G *ᵥ (c • e₀)) = c ^ 2 * G 0 0 := by
      simp [e₀, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, sq, mul_assoc]
    rw [hq]; exact mul_pos (sq_pos_of_ne_zero hc) (hPos 0 0)
  have hge := le_posEigenvalueCount_of_pos_on_submodule hSymm W hW_pos
  rw [finrank_span_singleton hsingle_ne] at hge; omega

/-- **Bapat's reciprocal theorem**: if `G` is an `n × n` symmetric matrix with strictly positive
entries and at most one positive eigenvalue (`posEigenvalueCount G ≤ 1`), then the entrywise
reciprocal matrix `[1 / G i j]` is infinitely divisible. -/
theorem isInfinitelyDivisible_inv_of_isSymm_of_pos_of_posEigenvalueCount_le_one {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hSymm : G.IsSymm) (hPos : ∀ i j, 0 < G i j)
    (hEig : posEigenvalueCount G ≤ 1) :
    IsInfinitelyDivisible (Matrix.of fun i j ↦ 1 / G i j) := by
  rw [isInfinitelyDivisible_iff_forall_pos]
  refine ⟨Matrix.IsSymm.ext fun i j ↦ by simp [hSymm.apply i j],
    Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ div_nonneg zero_le_one (hPos i j).le, fun r hr ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (Matrix.of fun i j : Fin 0 ↦ (Matrix.of fun a b ↦ 1 / G a b) i j ^ r) = 0 := by
      ext i; exact i.elim0
    rw [h0]
    exact Matrix.PosSemidef.zero
  have : NeZero n := ⟨hn.ne'⟩
  set hH : G.IsHermitian := G.isHermitian_iff_isSymm.mpr hSymm
  let u : Fin n → Fin n → ℝ := fun k ↦ ⇑(hH.eigenvectorBasis k)
  obtain ⟨μ, hμ, w, hw, hGw⟩ := Matrix.exists_mulVec_eq_smul_of_pos hPos
  have hw_expand : w = ∑ k : Fin n, (u k ⬝ᵥ w) • u k := by
    let wL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
    have hrepr : w = ∑ k : Fin n, ⟪hH.eigenvectorBasis k, wL⟫_ℝ • u k := by
      simpa [wL, u] using congrArg WithLp.ofLp (hH.eigenvectorBasis.sum_repr' wL).symm
    refine hrepr.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    congr 1
    simp [wL, u, PiLp.inner_apply, dotProduct, mul_comm]
  have heig_eq_of_dot_ne : ∀ k : Fin n, u k ⬝ᵥ w ≠ 0 → hH.eigenvalues k = μ := by
    intro k hne
    have h1 : u k ⬝ᵥ (G *ᵥ w) = μ * (u k ⬝ᵥ w) := by
      rw [hGw, dotProduct_smul, smul_eq_mul]
    have h2 : u k ⬝ᵥ (G *ᵥ w) = hH.eigenvalues k * (u k ⬝ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq,
        hH.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul]
    exact mul_right_cancel₀ hne (h2.symm.trans h1)
  have hex_k0 : ∃ k₀ : Fin n, u k₀ ⬝ᵥ w ≠ 0 := by
    by_contra hall
    push Not at hall
    have hw0 : w = 0 := by rw [hw_expand]; simp [hall]
    linarith [hw 0, show w 0 = 0 from congrFun hw0 0]
  obtain ⟨k₀, hk₀_dot⟩ := hex_k0
  have hk₀_eig : hH.eigenvalues k₀ = μ := heig_eq_of_dot_ne k₀ hk₀_dot
  have hcard_le : #{k : Fin n | 0 < hH.eigenvalues k} ≤ 1 := by
    have hpos_in := IsSymm.posEigenvalueCount_eq_posInertia hSymm
    rw [hH.posInertia_def] at hpos_in
    omega
  have hk_nonpos : ∀ k : Fin n, k ≠ k₀ → hH.eigenvalues k ≤ 0 := by
    intro k hk
    by_contra hpos_k
    have hgt : 0 < hH.eigenvalues k := lt_of_not_ge hpos_k
    have hk₀_mem : k₀ ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < hH.eigenvalues i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_eig ▸ hμ⟩
    have hk_mem : k ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < hH.eigenvalues i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
    have htwo : 1 < #{i : Fin n | 0 < hH.eigenvalues i} :=
      Finset.one_lt_card_iff.mpr ⟨k₀, k, hk₀_mem, hk_mem, hk.symm⟩
    omega
  have hw_single : w = (u k₀ ⬝ᵥ w) • u k₀ := by
    conv_lhs => rw [hw_expand]
    rw [Finset.sum_eq_single k₀]
    · intro k _ hk
      have hdot0 : u k ⬝ᵥ w = 0 := by
        by_contra hne
        linarith [hk_nonpos k hk, heig_eq_of_dot_ne k hne]
      simp [hdot0]
    · exact fun h ↦ absurd (Finset.mem_univ k₀) h
  set c : ℝ := u k₀ ⬝ᵥ w
  have hu_same_sign : ∀ i j : Fin n, 0 < u k₀ i * u k₀ j := by
    intro i j
    have hwi : c * u k₀ i = w i := by simpa [c] using (congrFun hw_single i).symm
    have hwj : c * u k₀ j = w j := by simpa [c] using (congrFun hw_single j).symm
    have hprod : c ^ 2 * (u k₀ i * u k₀ j) = w i * w j := by
      calc c ^ 2 * (u k₀ i * u k₀ j) = (c * u k₀ i) * (c * u k₀ j) := by ring
        _ = w i * w j := by rw [hwi, hwj]
    have hw_prod : 0 < w i * w j := mul_pos (hw i) (hw j)
    exact pos_of_mul_pos_right (hprod.symm ▸ hw_prod) (sq_nonneg c)
  let v : Fin n → ℝ := fun i ↦ Real.sqrt μ * |u k₀ i|
  have hv_pos : ∀ i : Fin n, 0 < v i := fun i ↦ by
    have hui_ne : u k₀ i ≠ 0 := fun h0 ↦ by simpa [h0] using hu_same_sign i i
    exact mul_pos (Real.sqrt_pos.mpr hμ) (abs_pos.mpr hui_ne)
  have hv_mul : ∀ i j : Fin n, v i * v j = hH.eigenvalues k₀ * (u k₀ i * u k₀ j) := fun i j ↦ by
    have habs : |u k₀ i| * |u k₀ j| = u k₀ i * u k₀ j := by
      rw [← abs_mul, abs_of_pos (hu_same_sign i j)]
    calc v i * v j = (Real.sqrt μ * Real.sqrt μ) * (|u k₀ i| * |u k₀ j|) := by ring
      _ = hH.eigenvalues k₀ * (u k₀ i * u k₀ j) := by
          rw [Real.mul_self_sqrt hμ.le, habs, hk₀_eig]
  let H : Matrix (Fin n) (Fin n) ℝ :=
    ∑ k ∈ Finset.univ.erase k₀, (-hH.eigenvalues k) • Matrix.vecMulVec (u k) (u k)
  have hH_psd : H.PosSemidef := by
    refine Matrix.posSemidef_sum _ fun k hk ↦ ?_
    have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    have hvec : (Matrix.vecMulVec (u k) (u k)).PosSemidef := by
      simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (u k)
    exact hvec.smul (neg_nonneg.mpr (hk_nonpos k hk_ne))
  have hG_decomp : ∀ i j : Fin n, G i j = v i * v j - H i j := by
    intro i j
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    have hs : G = (U * Matrix.diagonal hH.eigenvalues) * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hH.spectral_theorem
    have hspec : G i j = ∑ k : Fin n, hH.eigenvalues k * (u k i * u k j) := by
      rw [congrFun₂ hs i j, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [U, Matrix.mul_diagonal, Matrix.transpose_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, u]
      ring
    rw [hspec, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ← hv_mul i j]
    simp only [H, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ H i j / (v i * v j)
  have hM_psd : M.PosSemidef := by
    have hM_eq : M = Matrix.of fun i j ↦ (v i)⁻¹ * (v j)⁻¹ * H i j := by
      ext i j; simp only [M, Matrix.of_apply]; ring
    rw [hM_eq]
    exact posSemidef_diag_mul hH_psd (fun i ↦ (v i)⁻¹)
  have h1_sub_M : ∀ i j : Fin n, 1 - M i j = G i j / (v i * v j) := fun i j ↦ by
    have hvv : v i * v j ≠ 0 := (mul_pos (hv_pos i) (hv_pos j)).ne'
    simp only [M, Matrix.of_apply, hG_decomp i j]
    exact one_sub_div hvv
  have hM_lt_one : ∀ i j : Fin n, M i j < 1 := fun i j ↦ by
    have hpos_sub : 0 < 1 - M i j := by
      rw [h1_sub_M i j]
      exact div_pos (hPos i j) (mul_pos (hv_pos i) (hv_pos j))
    linarith
  have hM_abs : ∀ i j : Fin n, |M i j| < 1 := abs_lt_one_of_posSemidef_of_lt_one hM_psd hM_lt_one
  let F : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N ↦
    ∑ m ∈ Finset.range N, Ring.choose (r + m - 1) m • Matrix.of (fun i j ↦ M i j ^ m)
  have hF_psd : ∀ N : ℕ, (F N).PosSemidef := fun N ↦
    Matrix.posSemidef_sum _ fun m _ ↦
      (posSemidef_entrywise_pow hM_psd m).smul (ring_choose_add_sub_one_nonneg hr.le m)
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ 1 / (1 - M i j) ^ r
  have hK_psd : K.PosSemidef := by
    refine posSemidef_of_tendsto hF_psd fun i j ↦ ?_
    have hsum := (hasSum_binomial_inv_one_sub_rpow r (hM_abs i j)).tendsto_sum_nat
    simpa [F, K, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hsum
  have htarget_eq : (Matrix.of fun i j : Fin n ↦ (Matrix.of fun a b ↦ 1 / G a b) i j ^ r) =
      Matrix.of fun i j : Fin n ↦ (v i ^ r)⁻¹ * (v j ^ r)⁻¹ * K i j := by
    ext i j
    simp only [K, Matrix.of_apply, h1_sub_M i j]
    have hvr_i : v i ^ r ≠ 0 := (Real.rpow_pos_of_pos (hv_pos i) r).ne'
    have hvr_j : v j ^ r ≠ 0 := (Real.rpow_pos_of_pos (hv_pos j) r).ne'
    have hGr : G i j ^ r ≠ 0 := (Real.rpow_pos_of_pos (hPos i j) r).ne'
    rw [Real.div_rpow zero_le_one (hPos i j).le r, Real.one_rpow,
      Real.div_rpow (hPos i j).le (mul_pos (hv_pos i) (hv_pos j)).le r,
      Real.mul_rpow (hv_pos i).le (hv_pos j).le]
    field
  rw [htarget_eq]
  exact posSemidef_diag_mul hK_psd (fun i ↦ (v i ^ r)⁻¹)

/-- Elliptic-matrix specialization of Bapat's reciprocal theorem: if `G` is symmetric, entrywise
strictly positive, and has `posEigenvalueCount G = 1`, then `[1 / G i j]` is infinitely
divisible. -/
theorem isInfinitelyDivisible_inv_of_isSymm_of_pos_of_posEigenvalueCount_eq_one {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hSymm : G.IsSymm) (hPos : ∀ i j, 0 < G i j)
    (hEig : posEigenvalueCount G = 1) :
    IsInfinitelyDivisible (Matrix.of fun i j ↦ 1 / G i j) :=
  isInfinitelyDivisible_inv_of_isSymm_of_pos_of_posEigenvalueCount_le_one hSymm hPos hEig.le

end BapatReciprocal

/-! ### 3. Positive semidefiniteness of the entrywise minimum matrix -/

section MinMatrix

private lemma posSemidef_min_of_monotone :
    ∀ {n : ℕ} {b : Fin n → ℝ}, Monotone b → (∀ k, 0 ≤ b k) →
      (Matrix.of fun p q ↦ min (b p) (b q)).PosSemidef
  | 0, b, _, _ => by
    have h0 : (Matrix.of fun p q : Fin 0 ↦ min (b p) (b q)) = 0 := by ext i; exact i.elim0
    rw [h0]
    exact Matrix.PosSemidef.zero
  | n + 1, b, hmono, hnonneg => by
    let b' : Fin n → ℝ := fun i ↦ b i.succ - b 0
    have hb'_mono : Monotone b' := fun i j hij ↦
      sub_le_sub_right (hmono (Fin.succ_le_succ_iff.mpr hij)) (b 0)
    have hb'_nonneg : ∀ i : Fin n, 0 ≤ b' i := fun i ↦
      sub_nonneg.mpr (hmono (Fin.zero_le i.succ))
    have hM' : (Matrix.of fun i j : Fin n ↦ min (b' i) (b' j)).PosSemidef :=
      posSemidef_min_of_monotone hb'_mono hb'_nonneg
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of (Fin.cases 0 fun i ↦ Fin.cases 0 fun j ↦ min (b' i) (b' j))
    have hB_symm : B.IsSymm := by
      ext p q
      refine Fin.cases ?_ (fun i ↦ ?_) p <;> refine Fin.cases ?_ (fun j ↦ ?_) q <;>
        simp [B, min_comm]
    have hB_psd : B.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (B.isHermitian_iff_isSymm.mpr hB_symm)
        fun x ↦ ?_
      have hquad : star x ⬝ᵥ (B *ᵥ x) =
          star (x ∘ Fin.succ) ⬝ᵥ
            ((Matrix.of fun i j : Fin n ↦ min (b' i) (b' j)) *ᵥ (x ∘ Fin.succ)) := by
        simp [B, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
      rw [hquad]
      exact hM'.dotProduct_mulVec_nonneg (x ∘ Fin.succ)
    have hdecomp : (Matrix.of fun p q : Fin (n + 1) ↦ min (b p) (b q)) =
        b 0 • allOnesMatrix (n + 1) + B := by
      ext p q
      refine Fin.cases ?_ (fun i ↦ ?_) p <;> refine Fin.cases ?_ (fun j ↦ ?_) q
      · simp [B]
      · simp [B, min_eq_left (hmono (Fin.zero_le j.succ))]
      · simp [B, min_eq_right (hmono (Fin.zero_le i.succ))]
      · simp only [B, b', Matrix.of_apply, Fin.cases_succ, Matrix.add_apply, Matrix.smul_apply,
          allOnesMatrix_apply, smul_eq_mul, mul_one]
        rcases le_total (b i.succ) (b j.succ) with hij | hji
        · rw [min_eq_left hij, min_eq_left (sub_le_sub_right hij (b 0))]; ring
        · rw [min_eq_right hji, min_eq_right (sub_le_sub_right hji (b 0))]; ring
    rw [hdecomp]
    exact ((posSemidef_allOnesMatrix (n + 1)).smul (hnonneg 0)).add hB_psd

/-- For any nonnegative vector `c : Fin n → ℝ`, the entrywise minimum matrix `[min (c i) (c j)]`
is positive semidefinite. -/
theorem posSemidef_min_matrix {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (Matrix.of fun i j ↦ min (c i) (c j)).PosSemidef := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort c
  have hsorted : (Matrix.of fun p q : Fin n ↦ min (c (σ p)) (c (σ q))).PosSemidef :=
    posSemidef_min_of_monotone (Tuple.monotone_sort c) (fun k ↦ hc (σ k))
  have heq : (Matrix.of fun p q : Fin n ↦ min (c (σ p)) (c (σ q))).submatrix σ.symm σ.symm =
      Matrix.of fun i j : Fin n ↦ min (c i) (c j) := by
    ext i j; simp
  exact heq ▸ hsorted.submatrix σ.symm

end MinMatrix

/-! ### 4. Symmetrized maximum generalized distance matrices and Section 3.1 main theorem -/

section GEDMMaxMatrix

/-- The symmetrized entrywise maximum matrix `F = [max (gedm a b S i j) (gedm a b S j i)]`
constructed from parameters `a, b : ℝ` and an `n × n` matrix `S`. -/
def gedmMaxMatrix {n : ℕ} (a b : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ max (gedm a b S i j) (gedm a b S j i)
/-- Definitional unfolding of `gedmMaxMatrix`. -/
theorem gedmMaxMatrix_def {n : ℕ} (a b : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    gedmMaxMatrix a b S = Matrix.of fun i j ↦ max (gedm a b S i j) (gedm a b S j i) := by rfl
/-- Entrywise evaluation of `gedmMaxMatrix a b S`. -/
@[simp, grind =] theorem gedmMaxMatrix_apply {n : ℕ} (a b : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : gedmMaxMatrix a b S i j = max (gedm a b S i j) (gedm a b S j i) := by rfl
/-- `gedmMaxMatrix a b S` is symmetric for every `a`, `b`, and `S`. -/
theorem isSymm_gedmMaxMatrix {n : ℕ} (a b : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (gedmMaxMatrix a b S).IsSymm := by ext i j; simp [max_comm]
/-- Diagonal entries of `gedmMaxMatrix a b S` satisfy
`gedmMaxMatrix a b S i i = (a - b) ^ 2 * S i i`. -/
theorem gedmMaxMatrix_diag_apply {n : ℕ} (a b : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : gedmMaxMatrix a b S i i = (a - b) ^ 2 * S i i := by
  rw [gedmMaxMatrix_apply, max_self, gedm_apply]; ring
/-- For any generalized Laplacian `S`, `gedmMaxMatrix a b S` is entrywise nonnegative. -/
theorem IsGenLaplacian.isEntrywiseNonneg_gedmMaxMatrix {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsGenLaplacian S) (a b : ℝ) : (gedmMaxMatrix a b S).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]; intro i j
  exact le_trans (Matrix.isEntrywiseNonneg_iff.mp (hS.isEntrywiseNonneg_gedm a b) i j)
    (le_max_left _ _)

/-- If `1 ≤ n` and `S` is a generalized Laplacian of rank `n - 1`, then the null space of `S` is
spanned by `onesVec n`. -/
theorem ker_mulVecLin_eq_span_onesVec_of_isGenLaplacian_of_rank {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsGenLaplacian S) (hrank : S.rank = n - 1) :
    LinearMap.ker S.mulVecLin = Submodule.span ℝ {onesVec n} := by
  have : NeZero n := ⟨by omega⟩
  have hle : Submodule.span ℝ {onesVec n} ≤ LinearMap.ker S.mulVecLin := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    simp [hS.mulVec_onesVec]
  have hrn := S.rank_add_nullity
  rw [Fintype.card_fin, hrank] at hrn
  have hnul : Module.finrank ℝ (LinearMap.ker S.mulVecLin) = 1 := by
    rw [← Matrix.nullity_def]; omega
  exact (Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_span_singleton (onesVec_ne_zero n)).trans hnul.symm)).symm

/-- If `2 ≤ n` and `S` is a generalized Laplacian of rank `n - 1`, then every diagonal entry of
`S` is strictly positive. -/
theorem diag_pos_of_isGenLaplacian_of_rank {n : ℕ} (hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsGenLaplacian S) (hrank : S.rank = n - 1) (i : Fin n) :
    0 < S i i := by
  refine lt_of_le_of_ne (hS.diag_nonneg i) fun h0 ↦ ?_
  have hker_mem : Pi.single i (1 : ℝ) ∈ LinearMap.ker S.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      hS.mulVec_eq_zero_iff_dotProduct_mulVec_eq_zero]
    simpa [Matrix.mulVec_single_one] using h0.symm
  rw [ker_mulVecLin_eq_span_onesVec_of_isGenLaplacian_of_rank (by omega) hS hrank,
    Submodule.mem_span_singleton] at hker_mem
  obtain ⟨c, hc⟩ := hker_mem
  have hci : c = 1 := by simpa using congrFun hc i
  let j : Fin n := if h : (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : j ≠ i := by
    intro hji
    have hval : (j : ℕ) = (i : ℕ) := congrArg Fin.val hji
    by_cases hi0 : (i : ℕ) = 0 <;> simp [j, hi0] at hval; omega
  have hcj : c = 0 := by simpa [Pi.single_eq_of_ne hij] using congrFun hc j
  linarith

/-- For any generalized Laplacian `S` of rank `n - 1`, parameters `a, b > 0`, and distinct indices
`i ≠ j`, the off-diagonal entry `gedm a b S i j` is strictly positive (including when `a = b`). -/
theorem gedm_pos_of_ne_of_isGenLaplacian_of_rank {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsGenLaplacian S) (hrank : S.rank = n - 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {i j : Fin n} (hij : i ≠ j) :
    0 < gedm a b S i j := by
  have hi_lt : (i : ℕ) < n := i.isLt
  have hn1 : 1 ≤ n := by omega
  let z : Fin n → ℝ := a • Pi.single i 1 - b • Pi.single j 1
  have hsd : ∀ u v : Fin n, Pi.single u (1 : ℝ) ⬝ᵥ S.col v = S u v := fun _ _ ↦ by simp
  have hcalc : z ⬝ᵥ (S *ᵥ z) = gedm a b S i j := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsd, gedm_apply,
      hS.isSymm.apply j i]
    ring
  have hnonneg : 0 ≤ gedm a b S i j :=
    Matrix.isEntrywiseNonneg_iff.mp (hS.isEntrywiseNonneg_gedm a b) i j
  refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
  have hz_ker : z ∈ LinearMap.ker S.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      hS.mulVec_eq_zero_iff_dotProduct_mulVec_eq_zero, hcalc]
    exact h0.symm
  rw [ker_mulVecLin_eq_span_onesVec_of_isGenLaplacian_of_rank hn1 hS hrank,
    Submodule.mem_span_singleton] at hz_ker
  obtain ⟨c, hc⟩ := hz_ker
  have hci : c = a := by simpa [z, Pi.single_eq_of_ne hij] using congrFun hc i
  have hcj : c = -b := by simpa [z, Pi.single_eq_of_ne hij.symm] using congrFun hc j
  linarith

/-- If `2 ≤ n`, `S` is a generalized Laplacian of rank `n - 1`, and `a, b > 0` with `a ≠ b`, then
every entry of `gedm a b S` is strictly positive. -/
theorem gedm_pos_of_isGenLaplacian_of_rank_of_ne {n : ℕ} (hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsGenLaplacian S) (hrank : S.rank = n - 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (i j : Fin n) :
    0 < gedm a b S i j := by
  by_cases hij : i = j
  · subst hij
    have hdiag : gedm a b S i i = (a - b) ^ 2 * S i i := by rw [gedm_apply]; ring
    rw [hdiag]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))
      (diag_pos_of_isGenLaplacian_of_rank hn hS hrank i)
  · exact gedm_pos_of_ne_of_isGenLaplacian_of_rank hS hrank ha hb hij

/-- **Sharp positivity characterization for `gedmMaxMatrix`**: when `2 ≤ n`, `S` is a generalized
Laplacian of rank `n - 1`, and `a, b > 0`, every entry of `gedmMaxMatrix a b S` is strictly
positive if and only if `a ≠ b`. -/
theorem forall_pos_gedmMaxMatrix_iff_ne {n : ℕ} (hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsGenLaplacian S) (hrank : S.rank = n - 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ i j, 0 < gedmMaxMatrix a b S i j) ↔ a ≠ b := by
  refine ⟨fun hall hab ↦ ?_, fun hab i j ↦
    lt_of_lt_of_le (gedm_pos_of_isGenLaplacian_of_rank_of_ne hn hS hrank ha hb hab i j)
      (le_max_left _ _)⟩
  subst hab
  have h00 := hall ⟨0, by omega⟩ ⟨0, by omega⟩
  rw [gedmMaxMatrix_diag_apply] at h00
  norm_num at h00

/-- Equal-parameter counterexample on `exampleLaplacian` (`n = 3`, `rank = 2`, `a = b = 1`): all
generalized-Laplacian, rank, and parameter-positivity assumptions hold, yet the diagonal of
`gedmMaxMatrix 1 1 exampleLaplacian` vanishes, so entrywise strict positivity fails. -/
theorem not_forall_pos_gedmMaxMatrix_exampleLaplacian_eq_params :
    IsGenLaplacian exampleLaplacian ∧ exampleLaplacian.rank = 3 - 1 ∧ (0 : ℝ) < 1 ∧
      ¬ ∀ i j : Fin 3, 0 < gedmMaxMatrix 1 1 exampleLaplacian i j := by
  refine ⟨isGenLaplacian_exampleLaplacian, rank_exampleLaplacian_eq_two, zero_lt_one, fun h ↦ ?_⟩
  have h00 := h 0 0
  rw [gedmMaxMatrix_diag_apply] at h00
  norm_num at h00

/-- At `a = b = 1` on `exampleLaplacian`, the reciprocal matrix
`[1 / gedmMaxMatrix 1 1 exampleLaplacian i j]` (with `1 / 0 = 0` on the diagonal) is not
infinitely divisible. -/
theorem not_isInfinitelyDivisible_inv_gedmMaxMatrix_exampleLaplacian_eq_params :
    ¬ IsInfinitelyDivisible
        (Matrix.of fun i j : Fin 3 ↦ 1 / gedmMaxMatrix 1 1 exampleLaplacian i j) := by
  intro hID
  have hPSD := hID.posSemidef_self
  have hdiag0 : (Matrix.of fun i j : Fin 3 ↦ 1 / gedmMaxMatrix 1 1 exampleLaplacian i j) 0 0 = 0 :=
    by rw [Matrix.of_apply, gedmMaxMatrix_diag_apply]; norm_num
  have h01_zero :
      (Matrix.of fun i j : Fin 3 ↦ 1 / gedmMaxMatrix 1 1 exampleLaplacian i j) 0 1 = 0 :=
    hPSD.eq_zero_of_apply_self_eq_zero_left hdiag0
  have h01_pos : 0 < gedmMaxMatrix 1 1 exampleLaplacian 0 1 :=
    lt_of_lt_of_le
      (gedm_pos_of_ne_of_isGenLaplacian_of_rank isGenLaplacian_exampleLaplacian
        rank_exampleLaplacian_eq_two zero_lt_one zero_lt_one (by decide : (0 : Fin 3) ≠ 1))
      (le_max_left _ _)
  have hinv_pos : 0 < 1 / gedmMaxMatrix 1 1 exampleLaplacian 0 1 := div_pos zero_lt_one h01_pos
  simp only [Matrix.of_apply] at h01_zero
  linarith

/-- Order-`1` sharpness witness (`n = 1`, `S = 0`, `a = 1`, `b = 2`): `S = 0` is a `1 × 1`
generalized Laplacian of rank `1 - 1 = 0` with `a ≠ b`, yet `gedmMaxMatrix 1 2 0 = 0`. -/
theorem not_forall_pos_gedmMaxMatrix_fin_one :
    IsGenLaplacian (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (0 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 - 1 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (1 : ℝ) ≠ 2 ∧
      ¬ ∀ i j : Fin 1, 0 < gedmMaxMatrix 1 2 (0 : Matrix (Fin 1) (Fin 1) ℝ) i j := by
  refine ⟨isGenLaplacian_iff.mpr ⟨Matrix.isSymm_zero, Matrix.PosSemidef.zero, Matrix.zero_mulVec _⟩,
    Matrix.rank_zero, zero_lt_one, by norm_num, by norm_num, fun h ↦ ?_⟩
  have h00 := h 0 0
  rw [gedmMaxMatrix_diag_apply] at h00
  norm_num at h00

private lemma codim_onesOrthogonal {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin n) ≤ Module.finrank ℝ (onesOrthogonal n) + 1 := by
  have : NeZero n := ⟨by omega⟩
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ onesVec n ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add _ x y
      map_smul' := fun c x ↦ dotProduct_smul c _ x }
  have hsurj : Function.Surjective φ := fun r ↦
    ⟨Pi.single (0 : Fin n) r, by change onesVec n ⬝ᵥ Pi.single (0 : Fin n) r = r; simp⟩
  have hker : LinearMap.ker φ = onesOrthogonal n := by
    ext x; simp [φ]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hker,
    Module.finrank_pi, Fintype.card_fin] at hrk
  rw [Fintype.card_fin]
  omega

private lemma two_mul_max_eq_add_add_abs_sub (α β : ℝ) :
    2 * max α β = (α + β) + |α - β| := by
  rcases le_total α β with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma abs_sub_eq_add_sub_two_mul_min (α β : ℝ) :
    |α - β| = α + β - 2 * min α β := by
  rcases le_total α β with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- If `2 ≤ n`, `S` is a generalized Laplacian of rank `n - 1`, and `a, b > 0` with `a ≠ b`, then
`gedmMaxMatrix a b S` is an elliptic matrix: it has `posEigenvalueCount = 1`. -/
theorem posEigenvalueCount_gedmMaxMatrix_eq_one {n : ℕ} (hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsGenLaplacian S) (hrank : S.rank = n - 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    posEigenvalueCount (gedmMaxMatrix a b S) = 1 := by
  have : NeZero n := ⟨by omega⟩
  set G := gedmMaxMatrix a b S
  let A : Matrix (Fin n) (Fin n) ℝ := gedm a b S + (gedm a b S)ᵀ
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ |a ^ 2 - b ^ 2| * (S i i + S j j - 2 * min (S i i) (S j j))
  have h2G : (2 : ℝ) • G = A + B := by
    ext i j
    simp only [G, A, B, Matrix.smul_apply, smul_eq_mul, gedmMaxMatrix_apply, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.of_apply]
    rw [two_mul_max_eq_add_add_abs_sub]
    have hdiff : gedm a b S i j - gedm a b S j i = (a ^ 2 - b ^ 2) * (S i i - S j j) := by
      rw [gedm_apply, gedm_apply, hS.isSymm.apply j i]; ring
    rw [hdiff, abs_mul, abs_sub_eq_add_sub_two_mul_min (S i i) (S j j)]
  have hA_nonpos : ∀ x ∈ onesOrthogonal n, x ⬝ᵥ (A *ᵥ x) ≤ 0 := by
    intro x hx
    have hD : x ⬝ᵥ (gedm a b S *ᵥ x) = -(2 * a * b) * (x ⬝ᵥ (S *ᵥ x)) :=
      dotProduct_gedm_mulVec_of_mem_onesOrthogonal a b S hx hx
    have hDT : x ⬝ᵥ ((gedm a b S)ᵀ *ᵥ x) = -(2 * b * a) * (x ⬝ᵥ (S *ᵥ x)) := by
      rw [gedm_transpose hS.isSymm a b]
      exact dotProduct_gedm_mulVec_of_mem_onesOrthogonal b a S hx hx
    have hSq : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
      simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg x
    have hsum : x ⬝ᵥ (A *ᵥ x) = -(4 * a * b) * (x ⬝ᵥ (S *ᵥ x)) := by
      simp only [A, Matrix.add_mulVec, dotProduct_add, hD, hDT]; ring
    rw [hsum]
    nlinarith [mul_pos ha hb]
  have hB_nonpos : ∀ x ∈ onesOrthogonal n, x ⬝ᵥ (B *ᵥ x) ≤ 0 := by
    intro x hx
    have hx_sum : ∑ i : Fin n, x i = 0 := mem_onesOrthogonal_iff_sum_eq_zero.mp hx
    let Mmin : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ min (S i i) (S j j)
    have hMmin_psd : Mmin.PosSemidef := posSemidef_min_matrix hS.diag_nonneg
    have hMmin_q : 0 ≤ x ⬝ᵥ (Mmin *ᵥ x) := by
      simpa [star_trivial] using hMmin_psd.dotProduct_mulVec_nonneg x
    have h1 : (∑ i : Fin n, ∑ j : Fin n, S i i * x i * x j) =
        (∑ i : Fin n, S i i * x i) * (∑ j : Fin n, x j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have h2 : (∑ i : Fin n, ∑ j : Fin n, S j j * x i * x j) =
        (∑ i : Fin n, x i) * (∑ j : Fin n, S j j * x j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * min (S i i) (S j j) * x i * x j) =
        2 * (x ⬝ᵥ (Mmin *ᵥ x)) := by
      simp only [Mmin, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hB_quad : x ⬝ᵥ (B *ᵥ x) = -2 * |a ^ 2 - b ^ 2| * (x ⬝ᵥ (Mmin *ᵥ x)) := by
      have hfactor : x ⬝ᵥ (B *ᵥ x) = |a ^ 2 - b ^ 2| *
          ∑ i : Fin n, ∑ j : Fin n, (S i i + S j j - 2 * min (S i i) (S j j)) * x i * x j := by
        simp only [B, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor]
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3,
        hx_sum, mul_zero, zero_mul, add_zero, zero_sub]
      ring
    rw [hB_quad]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg (a ^ 2 - b ^ 2)]) hMmin_q
  have hG_nonpos : ∀ x ∈ onesOrthogonal n, x ⬝ᵥ (G *ᵥ x) ≤ 0 := by
    intro x hx
    have h2x : 2 * (x ⬝ᵥ (G *ᵥ x)) = x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (B *ᵥ x) := by
      calc 2 * (x ⬝ᵥ (G *ᵥ x)) = x ⬝ᵥ (((2 : ℝ) • G) *ᵥ x) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ = x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (B *ᵥ x) := by rw [h2G, Matrix.add_mulVec, dotProduct_add]
    linarith [hA_nonpos x hx, hB_nonpos x hx]
  have hu : ∃ u : Fin n → ℝ, 0 < u ⬝ᵥ (G *ᵥ u) := by
    refine ⟨Pi.single (0 : Fin n) (1 : ℝ), ?_⟩
    have hq : Pi.single (0 : Fin n) (1 : ℝ) ⬝ᵥ (G *ᵥ Pi.single 0 1) = G 0 0 := by simp
    rw [hq]
    exact (forall_pos_gedmMaxMatrix_iff_ne hn hS hrank ha hb).mpr hab 0 0
  exact posEigenvalueCount_eq_one_of_nonpos_on_hyperplane (isSymm_gedmMaxMatrix a b S)
    (onesOrthogonal n) (codim_onesOrthogonal (by omega)) hG_nonpos hu

/-- **Infinitely divisible reciprocal theorem for generalized distance matrices**: if `2 ≤ n`,
`S` is an `n × n` generalized Laplacian of rank `n - 1`, and `a, b > 0` with `a ≠ b`, then every
entry of `gedmMaxMatrix a b S` is strictly positive and `[1 / gedmMaxMatrix a b S i j]` is
infinitely divisible. -/
theorem pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix {n : ℕ} (hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsGenLaplacian S) (hrank : S.rank = n - 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (∀ i j, 0 < gedmMaxMatrix a b S i j) ∧
      IsInfinitelyDivisible (Matrix.of fun i j ↦ 1 / gedmMaxMatrix a b S i j) := by
  have hPos : ∀ i j, 0 < gedmMaxMatrix a b S i j :=
    (forall_pos_gedmMaxMatrix_iff_ne hn hS hrank ha hb).mpr hab
  have hEig : posEigenvalueCount (gedmMaxMatrix a b S) = 1 :=
    posEigenvalueCount_gedmMaxMatrix_eq_one hn hS hrank ha hb hab
  exact ⟨hPos, isInfinitelyDivisible_inv_of_isSymm_of_pos_of_posEigenvalueCount_eq_one
    (isSymm_gedmMaxMatrix a b S) hPos hEig⟩

/-- Concrete non-vacuity instantiation on the `3 × 3` generalized Laplacian `exampleLaplacian`
with `a = 1` and `b = 3` (`exampleGEDM = gedm 1 3 exampleLaplacian`): every entry of
`gedmMaxMatrix 1 3 exampleLaplacian` is strictly positive, `gedmMaxMatrix 1 3 exampleLaplacian`
has `posEigenvalueCount = 1`, and its entrywise reciprocal matrix is infinitely divisible. -/
theorem pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix_exampleLaplacian :
    (∀ i j : Fin 3, 0 < gedmMaxMatrix 1 3 exampleLaplacian i j) ∧
      posEigenvalueCount (gedmMaxMatrix 1 3 exampleLaplacian) = 1 ∧
      IsInfinitelyDivisible
        (Matrix.of fun i j : Fin 3 ↦ 1 / gedmMaxMatrix 1 3 exampleLaplacian i j) := by
  have hmain := pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix (by omega : 2 ≤ 3)
    isGenLaplacian_exampleLaplacian rank_exampleLaplacian_eq_two zero_lt_one
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (1 : ℝ) ≠ 3)
  have heig := posEigenvalueCount_gedmMaxMatrix_eq_one (by omega : 2 ≤ 3)
    isGenLaplacian_exampleLaplacian rank_exampleLaplacian_eq_two zero_lt_one
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (1 : ℝ) ≠ 3)
  exact ⟨hmain.1, heig, hmain.2⟩

end GEDMMaxMatrix

end Papers.arxiv_2103_03603
