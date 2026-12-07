module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Switzer, Andreas Stathopoulos, Eloy
   Romero, Jesse Laeuchli, Kostas Orginos, "Probing for the Trace Estimation of a Permuted
   Matrix Inverse Corresponding to a Lattice Displacement", arXiv:2106.01275 (v2),
   https://arxiv.org/abs/2106.01275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2106_01275.HutchinsonEstimator

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Neumann Series, Classical and Permuted Probing, Debiasing, and Oblique Deflation

This module formalizes Section 2 (``) and the general-permutation probing
framework opening Section 3 (``, lines 4–10) of `arXiv:2106.01275v2`:

- **Neumann series (``, Section 2.1)**: `neumannSeries_hasSum`,
  `mul_neumannSeries_hasSum`, and `permMatrix_mul_neumannSeries_hasSum` showing
  $A^{-1} = \sum_{k=0}^\infty (I - A)^k$ and $P A^{-1} = \sum_{k=0}^\infty P (I - A)^k$ whenever
  $\|I - A\|_2 < 1$.
- **Classical and general-permutation probing (``, ``)**:
  indicator probing vectors `probingVec`, `probingMatrix`, Hadamard-probed matrix `probedMatrix`,
  exact trace recovery (`sum_dotProduct_probingVec`, `trace_pow_eq_sum_probingVec`,
  `trace_permMatrix_mul_pow_eq_sum_probingVec`), displaced main-diagonal annihilation
  `permMatrix_diag_annihilated`, and variance monotonicity
  (`offDiagFrobeniusSq_hadamard_probing_le`, `offDiagFrobeniusSq_hadamard_probing_lt`,
  `hutchinsonVariance_probedMatrix_le`, `z4HutchinsonVariance_probedMatrix_le`).
- **Deterministic bias removal (``, ``)**:
  `debiasedProbingVec`, `debiasedProbingMatrix`, `debiasedProbingEstimator`, support preservation
  `debiasedProbingMatrix_support_eq`, algebraic equivalence with Hutchinson estimation on
  $M \odot (H H^T)$ (`sum_dotProduct_debiasedProbingVec_eq`,
  `debiasedProbingEstimator_eq_hutchinsonEstimator`,
  `debiasedProbingEstimator_eq_hutchinsonSampleEst`), discrete and measure-theoretic unbiasedness
  (`rademacher_debiasedProbing_unbiased`, `integral_debiasedProbingEstimator_eq_trace_rademacher`),
  and exact measure-theoretic Rademacher variance (`variance_debiasedProbing_eq_rademacher`).
- **Hierarchical probing and oblique deflation (``,
  ``)**:
  nested colorings `IsNestedColoring` with subspace containment
  `probingVec_eq_sum_of_isNestedColoring`, and oblique projector `deflationProjector`
  ($Q = A V (U^T A V)^{-1} U^T$) with idempotence, trace splitting, and cyclic low-rank trace
  reduction.

## Main declarations

- `Papers.arxiv_2106_01275.neumannSeries_hasSum`,
  `Papers.arxiv_2106_01275.mul_neumannSeries_hasSum`,
  `Papers.arxiv_2106_01275.permMatrix_mul_neumannSeries_hasSum`
- `Papers.arxiv_2106_01275.probingVec`, `Papers.arxiv_2106_01275.probingMatrix`,
  `Papers.arxiv_2106_01275.probedMatrix`,
  `Papers.arxiv_2106_01275.trace_pow_eq_sum_probingVec`,
  `Papers.arxiv_2106_01275.trace_permMatrix_mul_pow_eq_sum_probingVec`,
  `Papers.arxiv_2106_01275.hutchinsonVariance_probedMatrix_le`
- `Papers.arxiv_2106_01275.debiasedProbingVec`,
  `Papers.arxiv_2106_01275.debiasedProbingMatrix_support_eq`,
  `Papers.arxiv_2106_01275.debiasedProbingEstimator_eq_hutchinsonSampleEst`,
  `Papers.arxiv_2106_01275.variance_debiasedProbing_eq_rademacher`
- `Papers.arxiv_2106_01275.IsNestedColoring`, `Papers.arxiv_2106_01275.deflationProjector`,
  `Papers.arxiv_2106_01275.trace_inv_mul_deflationProjector`

## Source correspondence

- `Sections/Background.tex` (`arXiv:2106.01275v2`):
  ``, `` (lines 22–26), ``,
  `` (lines 60–66), Hierarchical Probing (lines 71–85),
  `` (lines 87–99).
- `Sections/Probing_w_Displacements.tex` (`arXiv:2106.01275v2`):
  `` (lines 4–10).

## Formalization Notes

- In `Sections/Background.tex` (Section 2.1, line 17), Neumann series convergence
  $A^{-1} = \sum_{k=0}^\infty (I - A)^k$ requires $\|I - A\| < 1$ rather than $\|A\| < 1$.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

namespace Papers.arxiv_2106_01275

section NeumannSeriesAndProbing

open scoped Matrix.Norms.L2Operator

/-- Neumann series representation of $A^{-1}$: whenever $\|I - A\| < 1$ in the matrix $\ell_2$
operator norm (over $\mathbb{R}$ or $\mathbb{C}$), $A$ is invertible and
$\sum_{k=0}^\infty (I - A)^k = A^{-1}$. -/
theorem neumannSeries_hasSum {V 𝕜 : Type*} [Fintype V] [DecidableEq V] [RCLike 𝕜]
    {A : Matrix V V 𝕜} (hA : ‖(1 : Matrix V V 𝕜) - A‖ < 1) :
    IsUnit A.det ∧ HasSum (fun k : ℕ ↦ (1 - A) ^ k) A⁻¹ := by
  have hu : IsUnit A := by simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hA
  refine ⟨(Matrix.isUnit_iff_isUnit_det A).1 hu, ?_⟩
  have hsum := hasSum_geom_series_inverse ((1 : Matrix V V 𝕜) - A) hA
  rw [sub_sub_cancel] at hsum
  have hinv : Ring.inverse A = A⁻¹ := by
    obtain ⟨u, rfl⟩ := hu; rw [Ring.inverse_unit]; exact (Matrix.inv_eq_left_inv u.inv_mul).symm
  rwa [hinv] at hsum

/-- Permuted Neumann series: whenever $\|I - A\| < 1$, for any matrix $P$,
$\sum_{k=0}^\infty P (I - A)^k = P A^{-1}$. -/
theorem mul_neumannSeries_hasSum {V 𝕜 : Type*} [Fintype V] [DecidableEq V] [RCLike 𝕜]
    {A : Matrix V V 𝕜} (P : Matrix V V 𝕜) (hA : ‖(1 : Matrix V V 𝕜) - A‖ < 1) :
    HasSum (fun k : ℕ ↦ P * (1 - A) ^ k) (P * A⁻¹) := by
  simpa using (neumannSeries_hasSum hA).2.mul_left P

/-- Permutation-matrix Neumann series: whenever $\|I - A\| < 1$, for any permutation
$\sigma \in \mathrm{Perm}(V)$, $\sum_{k=0}^\infty P_\sigma (I - A)^k = P_\sigma A^{-1}$. -/
theorem permMatrix_mul_neumannSeries_hasSum {V 𝕜 : Type*} [Fintype V] [DecidableEq V] [RCLike 𝕜]
    (σ : Equiv.Perm V) {A : Matrix V V 𝕜} (hA : ‖(1 : Matrix V V 𝕜) - A‖ < 1) :
    HasSum (fun k : ℕ ↦ σ.permMatrix 𝕜 * (1 - A) ^ k) (σ.permMatrix 𝕜 * A⁻¹) :=
  mul_neumannSeries_hasSum (σ.permMatrix 𝕜) hA

/-- Classical probing vector $z_j$ associated with a coloring `color : V → Fin m`, equal to $1$ on
color class $j$ and $0$ elsewhere. -/
def probingVec {V R : Type*} {m : ℕ} [Zero R] [One R] (color : V → Fin m) (j : Fin m) : V → R :=
  fun i ↦ if color i = j then 1 else 0

/-- Definitional unfolding of `probingVec`. -/
lemma probingVec_def {V R : Type*} {m : ℕ} [Zero R] [One R]
    (color : V → Fin m) (j : Fin m) (i : V) :
    probingVec color j i = if color i = j then (1 : R) else 0 := by rfl

/-- Evaluation of `probingVec` on vertices of color `j`. -/
@[simp, grind =]
lemma probingVec_apply_eq {V R : Type*} {m : ℕ} [Zero R] [One R] {color : V → Fin m} {j : Fin m}
    {i : V} (h : color i = j) : (probingVec color j i : R) = 1 :=
  ite_eq_left_iff.2 (fun hne ↦ absurd h hne)

/-- Evaluation of `probingVec` on vertices not of color `j`. -/
@[simp, grind =]
lemma probingVec_apply_ne {V R : Type*} {m : ℕ} [Zero R] [One R] {color : V → Fin m} {j : Fin m}
    {i : V} (h : color i ≠ j) : (probingVec color j i : R) = 0 :=
  ite_eq_right_iff.2 (fun heq ↦ absurd heq h)

/-- Probing matrix $H$ whose $j$-th column is the probing vector `probingVec color j`. -/
def probingMatrix {V R : Type*} {m : ℕ} [Zero R] [One R]
    (color : V → Fin m) : Matrix V (Fin m) R :=
  Matrix.of fun i j ↦ probingVec color j i

/-- Entry evaluation of `probingMatrix`. -/
@[simp, grind =]
lemma probingMatrix_apply {V R : Type*} {m : ℕ} [Zero R] [One R] (color : V → Fin m)
    (i : V) (j : Fin m) : (probingMatrix color i j : R) = probingVec color j i := by rfl

/-- Structural orthogonality: distinct probing vectors $z_{j_1}, z_{j_2}$ ($j_1 \ne j_2$) have
disjoint supports and zero dot product. -/
lemma dotProduct_probingVec_of_ne {V R : Type*} {m : ℕ} [Fintype V] [NonAssocSemiring R]
    (color : V → Fin m) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    dotProduct (probingVec (R := R) color j₁) (probingVec color j₂) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : color i = j₁
  · have hi2 : color i ≠ j₂ := hi ▸ hj
    rw [probingVec_apply_eq hi, probingVec_apply_ne hi2, mul_zero]
  · rw [probingVec_apply_ne hi, zero_mul]

/-- Outer product formula for the probing matrix $H$: $(H H^T)_{u, v} = 1$ if
$\mathrm{color}(u) = \mathrm{color}(v)$ and $0$ otherwise. -/
@[simp, grind =]
lemma probingMatrix_mul_transpose {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (color : V → Fin m) (u v : V) :
    (probingMatrix (R := R) color * (probingMatrix (R := R) color)ᵀ) u v =
      if color u = color v then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, probingMatrix_apply]
  rw [Finset.sum_eq_single (color u)]
  · rw [probingVec_apply_eq (R := R) rfl, one_mul]
    by_cases huv : color u = color v
    · rw [probingVec_apply_eq (R := R) huv.symm, ite_eq_left_iff.2 (fun h ↦ absurd huv h)]
    · rw [probingVec_apply_ne (R := R) (Ne.symm huv), ite_eq_right_iff.2 (fun h ↦ absurd h huv)]
  · intro j _ hj; rw [probingVec_apply_ne (R := R) (Ne.symm hj), zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ (color u)))

/-- Hadamard probing filter: $(M \odot (H H^T))_{u, v} = M_{u, v}$ if
$\mathrm{color}(u) = \mathrm{color}(v)$ and $0$ otherwise. -/
@[grind =]
lemma hadamard_probingMatrix_mul_transpose {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (M : Matrix V V R) (color : V → Fin m) (u v : V) :
    (M ⊙ (probingMatrix (R := R) color * (probingMatrix (R := R) color)ᵀ)) u v =
      if color u = color v then M u v else 0 := by
  rw [Matrix.hadamard_apply, probingMatrix_mul_transpose]
  by_cases huv : color u = color v <;> simp [huv]

/-- Hadamard-probed matrix $M \odot (H H^T)$ induced by a vertex coloring `color`. -/
def probedMatrix {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (M : Matrix V V R) (color : V → Fin m) : Matrix V V R :=
  M ⊙ (probingMatrix color * (probingMatrix color)ᵀ)

/-- Definitional unfolding of `probedMatrix`. -/
lemma probedMatrix_def {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (M : Matrix V V R) (color : V → Fin m) :
    probedMatrix M color = M ⊙ (probingMatrix color * (probingMatrix color)ᵀ) := by rfl

/-- Entry formula for `probedMatrix`. -/
@[simp, grind =]
lemma probedMatrix_apply {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (M : Matrix V V R) (color : V → Fin m) (u v : V) :
    probedMatrix M color u v = if color u = color v then M u v else 0 :=
  hadamard_probingMatrix_mul_transpose M color u v

/-- Scalar multiplication commutes with `probedMatrix`. -/
lemma probedMatrix_smul {V R : Type*} {m : ℕ} [CommSemiring R]
    (c : R) (M : Matrix V V R) (color : V → Fin m) :
    probedMatrix (c • M) color = c • probedMatrix M color := by
  ext u v
  by_cases huv : color u = color v <;> simp [huv]

/-- Classical probing preserves every diagonal entry and the trace of $M$. -/
@[simp]
lemma probedMatrix_trace {V R : Type*} {m : ℕ} [Fintype V] [NonAssocSemiring R]
    (M : Matrix V V R) (color : V → Fin m) :
    Matrix.trace (probedMatrix M color) = Matrix.trace M := by
  simp [Matrix.trace, Matrix.diag]

/-- Classical probing preserves every diagonal entry of $M$. -/
lemma hadamard_probingMatrix_diag {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (M : Matrix V V R) (color : V → Fin m) (u : V) :
    (M ⊙ (probingMatrix (R := R) color * (probingMatrix (R := R) color)ᵀ)) u u = M u u := by simp

/-- General probing identity: for any matrix $M$ and coloring `color : V → Fin m`,
$\sum_{j=0}^{m-1} z_j^T M z_j = \sum_{u, v} (M \odot (H H^T))_{u, v}$. -/
theorem sum_dotProduct_probingVec_eq_sum_hadamard {V R : Type*} {m : ℕ} [Fintype V]
    [CommSemiring R] (M : Matrix V V R) (color : V → Fin m) :
    (∑ j : Fin m, dotProduct (probingVec color j) (M *ᵥ probingVec color j)) =
      ∑ u : V, ∑ v : V, (M ⊙ (probingMatrix color * (probingMatrix color)ᵀ)) u v := by
  have hquad : ∀ j : Fin m,
      dotProduct (probingVec (R := R) color j) (M *ᵥ probingVec color j) =
        ∑ u : V, ∑ v : V, if color u = j ∧ color v = j then M u v else 0 := fun j ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases hu : color u = j <;> by_cases hv : color v = j <;> simp [hu, hv]
  simp_rw [hquad]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hadamard_probingMatrix_mul_transpose, Finset.sum_eq_single (color u)]
  · by_cases huv : color u = color v <;> simp [huv, eq_comm]
  · intro j _ hj; simp [Ne.symm hj]
  · intro hm; exact False.elim (hm (Finset.mem_univ (color u)))

/-- Exact trace recovery identity: whenever `color` separates every nonzero off-diagonal entry of
$M$, $\sum_{j=0}^{m-1} z_j^T M z_j = \mathrm{Tr}(M)$. -/
theorem sum_dotProduct_probingVec {V R : Type*} {m : ℕ} [Fintype V] [CommSemiring R]
    (M : Matrix V V R) (color : V → Fin m)
    (hcol : ∀ u v : V, u ≠ v → M u v ≠ 0 → color u ≠ color v) :
    (∑ j : Fin m, dotProduct (probingVec color j) (M *ᵥ probingVec color j)) =
      Matrix.trace M := by
  classical
  rw [sum_dotProduct_probingVec_eq_sum_hadamard]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single u]
  · simp [Matrix.diag]
  · intro v _ hvu
    rw [hadamard_probingMatrix_mul_transpose]
    by_cases hM : M u v = 0
    · split_ifs <;> simp [hM]
    · exact ite_eq_right_iff.2 (fun h ↦ absurd h (hcol u v hvu.symm hM))
  · intro hu; exact False.elim (hu (Finset.mem_univ u))

/-- Exact recovery of $\mathrm{Tr}(A^k)$ via distance-$k$ probing vectors: whenever `color`
separates all distinct pairs $(u, v)$ with $(A^k)_{u, v} \ne 0$,
$\mathrm{Tr}(A^k) = \sum_{j=0}^{m-1} z_j^T A^k z_j$. -/
theorem trace_pow_eq_sum_probingVec {V R : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    [CommSemiring R] (A : Matrix V V R) (k : ℕ) (color : V → Fin m)
    (hcol : ∀ u v : V, u ≠ v → (A ^ k) u v ≠ 0 → color u ≠ color v) :
    Matrix.trace (A ^ k) =
      ∑ j : Fin m, dotProduct (probingVec color j) ((A ^ k) *ᵥ probingVec color j) :=
  (sum_dotProduct_probingVec (A ^ k) color hcol).symm

/-- Row-permuted matrix entry formula for Mathlib's `Equiv.Perm.permMatrix`:
$(P_\sigma M)_{x, y} = M_{\sigma(x), y}$. -/
@[simp, grind =]
lemma permMatrix_mul_apply {V R : Type*} [Fintype V] [DecidableEq V] [NonAssocSemiring R]
    (σ : Equiv.Perm V) (M : Matrix V V R) (x y : V) :
    (σ.permMatrix R * M) x y = M (σ x) y := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq]

/-- General permutation probing: for any permutation $\sigma \in \mathrm{Perm}(V)$, whenever
`color` separates every distinct pair $(u, v)$ in the support of $P_\sigma A^k$ (or its symmetrized
support), the probing quadratic forms recover $\mathrm{Tr}(P_\sigma A^k)$ exactly. -/
theorem trace_permMatrix_mul_pow_eq_sum_probingVec {V R : Type*} {m : ℕ} [Fintype V]
    [DecidableEq V] [CommSemiring R] (σ : Equiv.Perm V) (A : Matrix V V R) (k : ℕ)
    (color : V → Fin m)
    (hcol : ∀ u v : V, u ≠ v → (A ^ k) (σ u) v ≠ 0 → color u ≠ color v) :
    Matrix.trace (σ.permMatrix R * A ^ k) =
      ∑ j : Fin m,
        dotProduct (probingVec color j) ((σ.permMatrix R * A ^ k) *ᵥ probingVec color j) := by
  refine (sum_dotProduct_probingVec (σ.permMatrix R * A ^ k) color ?_).symm
  intro u v huv hne
  rw [permMatrix_mul_apply] at hne
  exact hcol u v huv hne

/-- General permutation main-diagonal annihilation: whenever $\sigma(x) \ne x$ and `color`
separates $\sigma^{-1}(x)$ and $x$ (which lie in the support of $P_\sigma A^0 = P_\sigma$), the
displaced diagonal entry $(P_\sigma M)_{\sigma^{-1}(x), x} = M_{x,x}$ is annihilated in
`probedMatrix (σ.permMatrix R * M) color`. -/
theorem permMatrix_diag_annihilated {V R : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (σ : Equiv.Perm V) (M : Matrix V V R) (color : V → Fin m) (x : V)
    (hcol : color (σ.symm x) ≠ color x) :
    (σ.permMatrix R * M) (σ.symm x) x = M x x ∧
      probedMatrix (σ.permMatrix R * M) color (σ.symm x) x = 0 := by
  refine ⟨by simp, ?_⟩
  rw [probedMatrix_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hcol)]

/-- Monotonicity of off-diagonal Frobenius variance under probing: applying the probing filter
$M \mapsto M \odot (H H^T)$ never increases the off-diagonal squared Frobenius norm. -/
theorem offDiagFrobeniusSq_hadamard_probing_le {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (color : V → Fin m) :
    (∑ u : V, ∑ v : V, if u = v then 0 else (probedMatrix M color u v) ^ 2) ≤
      ∑ u : V, ∑ v : V, if u = v then 0 else (M u v) ^ 2 := by
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  rw [probedMatrix_apply]
  by_cases huv : u = v <;> by_cases hcol : color u = color v <;> simp [huv, hcol, sq_nonneg]

/-- Strict off-diagonal variance reduction when at least one nonzero off-diagonal entry connects
vertices of distinct colors. -/
theorem offDiagFrobeniusSq_hadamard_probing_lt {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (color : V → Fin m)
    {u₀ v₀ : V} (huv : u₀ ≠ v₀) (hcol : color u₀ ≠ color v₀) (hne : M u₀ v₀ ≠ 0) :
    (∑ u : V, ∑ v : V, if u = v then 0 else (probedMatrix M color u v) ^ 2) <
      ∑ u : V, ∑ v : V, if u = v then 0 else (M u v) ^ 2 := by
  refine Finset.sum_lt_sum (fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_)
    ⟨u₀, Finset.mem_univ u₀, Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩⟩ <;>
    simp only [probedMatrix_apply]
  · by_cases h : u = v <;> by_cases hc : color u = color v <;> simp [h, hc, sq_nonneg]
  · by_cases h : u₀ = v <;> by_cases hc : color u₀ = color v <;> simp [h, hc, sq_nonneg]
  · simp [huv, hcol, sq_pos_iff.mpr hne]

/-- Symmetrized sum-of-squares representation of `hutchinsonVariance`:
$\mathrm{Var}(z^T M z) = \frac{1}{2} \sum_{i \ne j} (M_{i,j} + M_{j,i})^2$. -/
theorem hutchinsonVariance_eq_half_sum_sq {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) :
    hutchinsonVariance M =
      (2 : ℝ)⁻¹ * ∑ i : V, ∑ j : V, if i = j then 0 else (M i j + M j i) ^ 2 := by
  have hcomm : (∑ i : V, ∑ j : V, if i = j then (0 : ℝ) else M j i ^ 2) =
      ∑ i : V, ∑ j : V, if i = j then (0 : ℝ) else M i j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hsum1 : (∑ i : V, ∑ j : V, if i = j then (0 : ℝ) else M i j ^ 2) +
      (∑ i : V, ∑ j : V, if i = j then (0 : ℝ) else M j i ^ 2) +
      (2 : ℝ) * ∑ i : V, ∑ j : V, (if i = j then (0 : ℝ) else M i j * M j i) =
      (2 : ℝ) * ∑ i : V, ∑ j : V, (if i = j then (0 : ℝ) else M i j ^ 2 + M i j * M j i) := by
    rw [hcomm]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hsum2 : (∑ i : V, ∑ j : V, if i = j then (0 : ℝ) else M i j ^ 2) +
      (∑ i : V, ∑ j : V, if i = j then (0 : ℝ) else M j i ^ 2) +
      (2 : ℝ) * ∑ i : V, ∑ j : V, (if i = j then (0 : ℝ) else M i j * M j i) =
      ∑ i : V, ∑ j : V, if i = j then (0 : ℝ) else (M i j + M j i) ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hutchinsonVariance_def]
  linarith

/-- `hutchinsonVariance M` is always non-negative, even for non-symmetric $M$. -/
theorem hutchinsonVariance_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) : 0 ≤ hutchinsonVariance M := by
  rw [hutchinsonVariance_eq_half_sum_sq]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- Quadratic scaling of `hutchinsonVariance`:
$\mathrm{Var}(z^T (c M) z) = c^2 \mathrm{Var}(z^T M z)$. -/
theorem hutchinsonVariance_smul {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℝ) (M : Matrix V V ℝ) :
    hutchinsonVariance (c • M) = c ^ 2 * hutchinsonVariance M := by
  simp only [hutchinsonVariance_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Probing variance monotonicity for general real matrices (including non-symmetric $P_p A^{-1}$):
$\mathrm{Var}(z^T (M \odot H H^T) z) \le \mathrm{Var}(z^T M z)$. -/
theorem hutchinsonVariance_probedMatrix_le {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (M : Matrix V V ℝ) (color : V → Fin m) :
    hutchinsonVariance (probedMatrix M color) ≤ hutchinsonVariance M := by
  rw [hutchinsonVariance_eq_half_sum_sq, hutchinsonVariance_eq_half_sum_sq]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]; exact le_rfl
  · simp only [hij, ↓reduceIte, probedMatrix_apply]
    by_cases hcol : color i = color j
    · simp only [hcol, ↓reduceIte]; exact le_rfl
    · have hcol' : color j ≠ color i := fun h ↦ hcol h.symm
      simp only [hcol, hcol', ↓reduceIte, add_zero]
      rw [zero_pow (by decide)]
      exact sq_nonneg _

/-- Strict Rademacher variance reduction whenever a vertex pair $(u_0, v_0)$ of distinct colors has
$M_{u_0, v_0} + M_{v_0, u_0} \ne 0$. -/
theorem hutchinsonVariance_probedMatrix_lt {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (M : Matrix V V ℝ) (color : V → Fin m)
    {u₀ v₀ : V} (huv : u₀ ≠ v₀) (hcol : color u₀ ≠ color v₀)
    (hsym_ne : M u₀ v₀ + M v₀ u₀ ≠ 0) :
    hutchinsonVariance (probedMatrix M color) < hutchinsonVariance M := by
  rw [hutchinsonVariance_eq_half_sum_sq, hutchinsonVariance_eq_half_sum_sq]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    ⟨u₀, Finset.mem_univ u₀, Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩⟩
  · by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, probedMatrix_apply]
      by_cases hc : color i = color j
      · simp [hc]
      · have hc' : color j ≠ color i := fun h ↦ hc h.symm
        simp [hc, hc', sq_nonneg]
  · by_cases hij : u₀ = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, probedMatrix_apply]
      by_cases hc : color u₀ = color j
      · simp [hc]
      · have hc' : color j ≠ color u₀ := fun h ↦ hc h.symm
        simp [hc, hc', sq_nonneg]
  · have hcol' : color v₀ ≠ color u₀ := fun h ↦ hcol h.symm
    simp [huv, hcol, hcol', sq_pos_iff.mpr hsym_ne]

/-- Complex $\mathbb{Z}_4$-Rademacher Hutchinson variance $\sum_{i \ne j} \|M_{i,j}\|^2$. -/
noncomputable def z4HutchinsonVariance {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) : ℝ :=
  ∑ i : V, ∑ j : V, if i = j then 0 else ‖M i j‖ ^ 2

/-- Definitional unfolding of `z4HutchinsonVariance`. -/
lemma z4HutchinsonVariance_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℂ) :
    z4HutchinsonVariance M = ∑ i : V, ∑ j : V, if i = j then 0 else ‖M i j‖ ^ 2 := by rfl

/-- `z4HutchinsonVariance M` is always non-negative. -/
theorem z4HutchinsonVariance_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) : 0 ≤ z4HutchinsonVariance M := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> positivity

/-- Probing variance monotonicity for complex $\mathbb{Z}_4$-Rademacher estimation:
$\mathrm{Var}_{\mathbb{Z}_4}(M \odot H H^T) \le \mathrm{Var}_{\mathbb{Z}_4}(M)$. -/
theorem z4HutchinsonVariance_probedMatrix_le {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (M : Matrix V V ℂ) (color : V → Fin m) :
    z4HutchinsonVariance (probedMatrix M color) ≤ z4HutchinsonVariance M := by
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, probedMatrix_apply]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow (by decide)]
      exact sq_nonneg _

end NeumannSeriesAndProbing

section DebiasingHierarchicalAndDeflation

/-- Rademacher-modulated probing vectors $v_j = z_0 \odot z_j$ removing deterministic bias from
classical probing. -/
def debiasedProbingVec {V R : Type*} {m : ℕ} [Mul R] [Zero R] [One R]
    (z₀ : V → R) (color : V → Fin m) (j : Fin m) : V → R :=
  fun i ↦ z₀ i * probingVec color j i

/-- Definitional unfolding of `debiasedProbingVec`. -/
lemma debiasedProbingVec_def {V R : Type*} {m : ℕ} [Mul R] [Zero R] [One R]
    (z₀ : V → R) (color : V → Fin m) (j : Fin m) (i : V) :
    debiasedProbingVec z₀ color j i = z₀ i * probingVec color j i := by rfl

/-- Debiased probing matrix $V = [z_0 \odot z_1, \dots, z_0 \odot z_m]$. -/
def debiasedProbingMatrix {V R : Type*} {m : ℕ} [Mul R] [Zero R] [One R]
    (z₀ : V → R) (color : V → Fin m) : Matrix V (Fin m) R :=
  Matrix.of fun i j ↦ debiasedProbingVec z₀ color j i

/-- Entry evaluation of `debiasedProbingMatrix`. -/
@[simp, grind =]
lemma debiasedProbingMatrix_apply {V R : Type*} {m : ℕ} [Mul R] [Zero R] [One R]
    (z₀ : V → R) (color : V → Fin m) (i : V) (j : Fin m) :
    debiasedProbingMatrix z₀ color i j = debiasedProbingVec z₀ color j i := by rfl

/-- Outer product formula for the debiased probing matrix $V$:
$(V V^T)_{u, v} = z_0(u) z_0(v)$ if $\mathrm{color}(u) = \mathrm{color}(v)$ and $0$ otherwise. -/
@[simp, grind =]
lemma debiasedProbingMatrix_mul_transpose {V R : Type*} {m : ℕ} [CommSemiring R]
    (z₀ : V → R) (color : V → Fin m) (u v : V) :
    (debiasedProbingMatrix z₀ color * (debiasedProbingMatrix z₀ color)ᵀ) u v =
      if color u = color v then z₀ u * z₀ v else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, debiasedProbingMatrix_apply, debiasedProbingVec_def]
  rw [Finset.sum_eq_single (color u)]
  · rw [probingVec_apply_eq (R := R) rfl, mul_one]
    by_cases huv : color u = color v
    · rw [probingVec_apply_eq (R := R) huv.symm, mul_one, ite_eq_left_iff.2 (fun h ↦ absurd huv h)]
    · rw [probingVec_apply_ne (R := R) (Ne.symm huv), mul_zero, mul_zero,
        ite_eq_right_iff.2 (fun h ↦ absurd h huv)]
  · intro j _ hj; rw [probingVec_apply_ne (R := R) (Ne.symm hj), mul_zero, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ (color u)))

/-- Support preservation: when $z_0 \in \{\pm 1\}^V$ over a domain, $V V^T$ and $H H^T$ have the
exact same nonzero entry pattern. -/
theorem debiasedProbingMatrix_support_eq {V R : Type*} {m : ℕ} [CommRing R] [IsDomain R]
    {z₀ : V → R} (hz : ∀ i : V, z₀ i * z₀ i = 1) (color : V → Fin m) (u v : V) :
    (debiasedProbingMatrix z₀ color * (debiasedProbingMatrix z₀ color)ᵀ) u v ≠ 0 ↔
      (probingMatrix (R := R) color * (probingMatrix (R := R) color)ᵀ) u v ≠ 0 := by
  rw [debiasedProbingMatrix_mul_transpose, probingMatrix_mul_transpose]
  by_cases huv : color u = color v
  · have hu0 : z₀ u ≠ 0 := fun h ↦ by
      have hmul := (hz u).symm; rw [h, zero_mul] at hmul; exact one_ne_zero hmul
    have hv0 : z₀ v ≠ 0 := fun h ↦ by
      have hmul := (hz v).symm; rw [h, zero_mul] at hmul; exact one_ne_zero hmul
    simp [huv, mul_ne_zero hu0 hv0]
  · simp [huv]

/-- Algebraic equivalence of Rademacher-debiased probing with Hutchinson estimation on the
variance-reduced matrix $M \odot (H H^T)$:
$\sum_{j=0}^{m-1} v_j^T M v_j = z_0^T (M \odot (H H^T)) z_0$. -/
theorem sum_dotProduct_debiasedProbingVec_eq {V R : Type*} {m : ℕ} [Fintype V] [CommSemiring R]
    (M : Matrix V V R) (z₀ : V → R) (color : V → Fin m) :
    (∑ j : Fin m, dotProduct (debiasedProbingVec z₀ color j)
      (M *ᵥ debiasedProbingVec z₀ color j)) =
      dotProduct z₀ (probedMatrix M color *ᵥ z₀) := by
  simp only [dotProduct, Matrix.mulVec, debiasedProbingVec_def, probedMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hterm : ∀ j : Fin m,
      z₀ u * probingVec color j u * (M u v * (z₀ v * probingVec color j v)) =
        if color u = j ∧ color v = j then z₀ u * (M u v * z₀ v) else 0 := fun j ↦ by
    by_cases hu : color u = j <;> by_cases hv : color v = j <;> simp [hu, hv, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (color u)]
  · by_cases huv : color u = color v <;> simp [huv, eq_comm]
  · intro j _ hj; simp [Ne.symm hj]
  · intro hm; exact False.elim (hm (Finset.mem_univ (color u)))

/-- Multi-sample debiased probing estimator using $s$ random vectors $z_0^{(1)}, \dots, z_0^{(s)}$
to modulate the $m$ probing vectors. -/
def debiasedProbingEstimator {V R : Type*} {m : ℕ} [Fintype V] [Field R]
    (M : Matrix V V R) (color : V → Fin m) (s : ℕ) (z₀ : Fin s → V → R) : R :=
  (s : R)⁻¹ * ∑ r : Fin s, ∑ j : Fin m,
    dotProduct (debiasedProbingVec (z₀ r) color j) (M *ᵥ debiasedProbingVec (z₀ r) color j)

/-- Definitional unfolding of `debiasedProbingEstimator`. -/
lemma debiasedProbingEstimator_def {V R : Type*} {m : ℕ} [Fintype V] [Field R]
    (M : Matrix V V R) (color : V → Fin m) (s : ℕ) (z₀ : Fin s → V → R) :
    debiasedProbingEstimator M color s z₀ =
      (s : R)⁻¹ * ∑ r : Fin s, ∑ j : Fin m,
        dotProduct (debiasedProbingVec (z₀ r) color j)
          (M *ᵥ debiasedProbingVec (z₀ r) color j) := by rfl

/-- Exact equivalence between $s$ steps of debiased probing on $M$ and $s$ steps of Hutchinson
estimation on `probedMatrix M color`. -/
theorem debiasedProbingEstimator_eq_hutchinsonEstimator {V R : Type*} {m : ℕ} [Fintype V] [Field R]
    (M : Matrix V V R) (color : V → Fin m) (s : ℕ) (z₀ : Fin s → V → R) :
    debiasedProbingEstimator M color s z₀ =
      hutchinsonEstimator (probedMatrix M color) s z₀ := by
  simp only [debiasedProbingEstimator_def, hutchinsonEstimator_def,
    sum_dotProduct_debiasedProbingVec_eq]

/-- Pointwise agreement between `debiasedProbingEstimator` on real Rademacher draws and
`ProbabilityTheory.hutchinsonSampleEst` on `probedMatrix M color`. -/
theorem debiasedProbingEstimator_eq_hutchinsonSampleEst {Ω V : Type*} {m : ℕ} [Fintype V]
    (M : Matrix V V ℝ) (color : V → Fin m) (s : ℕ) (ε : Fin s → V → Ω → ℝ) (ω : Ω) :
    debiasedProbingEstimator M color s (fun r i ↦ ε r i ω) =
      hutchinsonSampleEst (probedMatrix M color) s ε ω := by
  rw [debiasedProbingEstimator_eq_hutchinsonEstimator, hutchinsonSampleEst_eq_hutchinsonEstimator]

/-- Measure-theoretic unbiasedness of $s$-step Rademacher-debiased probing: for $s \ge 1$ and
independent Rademacher vectors, the expectation equals $\mathrm{Tr}(M)$. -/
theorem integral_debiasedProbingEstimator_eq_trace_rademacher {Ω V : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} [Fintype V] (M : Matrix V V ℝ) (color : V → Fin m)
    {s : ℕ} (hs : 0 < s) {ε : Fin s → V → Ω → ℝ}
    (hindep : ∀ r : Fin s, iIndepFun (ε r) P)
    (hε : ∀ r : Fin s, ∀ i : V, HasLaw (ε r i) TauCeti.Probability.rademacherMeasure P) :
    (∫ ω, debiasedProbingEstimator M color s (fun r i ↦ ε r i ω) ∂P) = M.trace := by
  simp_rw [debiasedProbingEstimator_eq_hutchinsonEstimator]
  rw [integral_hutchinsonEstimator_eq_trace_rademacher (probedMatrix M color) hs hindep hε,
    probedMatrix_trace]

/-- Exact measure-theoretic Rademacher variance of single-step debiased probing:
$\mathrm{Var}(\sum_{j=1}^m v_j^T M v_j) = v(M \odot H H^T)$. -/
theorem variance_debiasedProbing_eq_rademacher {Ω V : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (color : V → Fin m)
    {ε : V → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i : V, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    variance (fun ω ↦ ∑ j : Fin m,
      dotProduct (debiasedProbingVec (fun i ↦ ε i ω) color j)
        (M *ᵥ debiasedProbingVec (fun i ↦ ε i ω) color j)) P =
      hutchinsonVariance (probedMatrix M color) := by
  have heq : (fun ω ↦ ∑ j : Fin m,
      dotProduct (debiasedProbingVec (fun i ↦ ε i ω) color j)
        (M *ᵥ debiasedProbingVec (fun i ↦ ε i ω) color j)) =
      hutchinsonEst (probedMatrix M color) ε := by
    funext ω
    rw [sum_dotProduct_debiasedProbingVec_eq, ← hutchinsonEst_eq_dotProduct]
  rw [heq, variance_hutchinsonEst_eq_hutchinsonVariance (probedMatrix M color) hindep hε]

/-- Exact discrete unbiasedness of Rademacher-debiased probing: averaging $\sum_j v_j^T M v_j$
over all $2^N$ Rademacher vectors $z_0$ yields $\mathrm{Tr}(M)$. -/
theorem rademacher_debiasedProbing_unbiased {N m : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (color : Fin N → Fin m) :
    (∑ s : Fin N → Bool, ∑ j : Fin m,
      dotProduct (debiasedProbingVec (rademacherVec s) color j)
        (M *ᵥ debiasedProbingVec (rademacherVec s) color j)) =
      (2 : ℝ) ^ N * Matrix.trace M := by
  simp_rw [sum_dotProduct_debiasedProbingVec_eq, sum_rademacher_quad_form, probedMatrix_trace]

/-- Hierarchical probing compatibility: a finer coloring `c₂` refines `c₁` when vertices sharing
a fine color also share a coarse color. -/
def IsNestedColoring {V : Type*} {m₁ m₂ : ℕ} (c₁ : V → Fin m₁) (c₂ : V → Fin m₂) : Prop :=
  ∀ u v : V, c₂ u = c₂ v → c₁ u = c₁ v

/-- Definitional unfolding of `IsNestedColoring`. -/
lemma isNestedColoring_def {V : Type*} {m₁ m₂ : ℕ} (c₁ : V → Fin m₁) (c₂ : V → Fin m₂) :
    IsNestedColoring c₁ c₂ ↔ ∀ u v : V, c₂ u = c₂ v → c₁ u = c₁ v := by rfl

/-- Subspace nesting for hierarchical probing: when `c₂` refines `c₁`, every coarse probing
vector `probingVec c₁ j` is a finite sum of fine probing vectors `probingVec c₂ j'`. -/
theorem probingVec_eq_sum_of_isNestedColoring {V R : Type*} [Fintype V]
    [CommSemiring R] {m₁ m₂ : ℕ} {c₁ : V → Fin m₁} {c₂ : V → Fin m₂}
    (h : IsNestedColoring c₁ c₂) (j : Fin m₁) :
    probingVec (R := R) c₁ j =
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin m₂ ↦ ∃ v : V, c₂ v = j' ∧ c₁ v = j),
        probingVec (R := R) c₂ j' := by
  ext u
  rw [@Finset.sum_apply (Fin m₂) V (fun _ ↦ R)]
  by_cases hu : c₁ u = j
  · rw [probingVec_apply_eq (R := R) hu]
    have hmem : c₂ u ∈ Finset.univ.filter (fun j' : Fin m₂ ↦ ∃ v : V, c₂ v = j' ∧ c₁ v = j) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, u, rfl, hu⟩
    rw [Finset.sum_eq_single (c₂ u)]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hn; exact False.elim (hn hmem)
  · rw [probingVec_apply_ne (R := R) hu]
    symm
    apply Finset.sum_eq_zero
    intro j' hj'
    obtain ⟨v, hv2, hv1⟩ := (Finset.mem_filter.1 hj').2
    have hne : c₂ u ≠ j' := fun heq ↦ hu (h u v (heq.trans hv2.symm) ▸ hv1)
    simp [hne]

/-- Oblique deflation projector $Q = A V (U^T A V)^{-1} U^T$. -/
def deflationProjector {V K R : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    [CommRing R] (A : Matrix V V R) (U Vm : Matrix V K R) [Invertible (Uᵀ * A * Vm)] :
    Matrix V V R :=
  A * Vm * ⅟(Uᵀ * A * Vm) * Uᵀ

/-- Definitional unfolding of `deflationProjector`. -/
lemma deflationProjector_def {V K R : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    [CommRing R] (A : Matrix V V R) (U Vm : Matrix V K R) [Invertible (Uᵀ * A * Vm)] :
    deflationProjector A U Vm = A * Vm * ⅟(Uᵀ * A * Vm) * Uᵀ := by rfl

/-- Idempotence of the oblique deflation projector: $Q^2 = Q$. -/
theorem deflationProjector_mul_self {V K R : Type*} [Fintype V] [Fintype K]
    [DecidableEq K] [CommRing R]
    (A : Matrix V V R) (U Vm : Matrix V K R) [Invertible (Uᵀ * A * Vm)] :
    deflationProjector A U Vm * deflationProjector A U Vm = deflationProjector A U Vm := by
  rw [deflationProjector_def]
  have hinv : A * Vm * ⅟(Uᵀ * A * Vm) * Uᵀ * (A * Vm) = A * Vm := by
    rw [show A * Vm * ⅟(Uᵀ * A * Vm) * Uᵀ * (A * Vm) =
      A * Vm * (⅟(Uᵀ * A * Vm) * (Uᵀ * A * Vm)) by simp only [Matrix.mul_assoc],
      invOf_mul_self, Matrix.mul_one]
  simpa only [Matrix.mul_assoc] using congrArg (· * (⅟(Uᵀ * A * Vm) * Uᵀ)) hinv

/-- Trace splitting under deflation: $\mathrm{Tr}(A^{-1}) = \mathrm{Tr}(A^{-1} Q) +
\mathrm{Tr}(A^{-1} (I - Q))$. -/
theorem trace_inv_eq_add_deflation {V K R : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K] [CommRing R]
    (A : Matrix V V R) (U Vm : Matrix V K R) [Invertible (Uᵀ * A * Vm)] :
    Matrix.trace A⁻¹ =
      Matrix.trace (A⁻¹ * deflationProjector A U Vm) +
        Matrix.trace (A⁻¹ * (1 - deflationProjector A U Vm)) := by
  rw [← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

/-- Permuted trace splitting under deflation: $\mathrm{Tr}(P A^{-1}) = \mathrm{Tr}(P A^{-1} Q) +
\mathrm{Tr}(P A^{-1} (I - Q))$. -/
theorem trace_perm_inv_eq_add_deflation {V K R : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K] [CommRing R]
    (P A : Matrix V V R) (U Vm : Matrix V K R) [Invertible (Uᵀ * A * Vm)] :
    Matrix.trace (P * A⁻¹) =
      Matrix.trace (P * A⁻¹ * deflationProjector A U Vm) +
        Matrix.trace (P * A⁻¹ * (1 - deflationProjector A U Vm)) := by
  rw [← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

/-- Exact low-rank trace reduction for the deflated part: when $A$ is nonsingular,
$\mathrm{Tr}(A^{-1} Q) = \mathrm{Tr}((U^T A V)^{-1} U^T V)$. -/
theorem trace_inv_mul_deflationProjector {V K R : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K] [CommRing R]
    (A : Matrix V V R) (hA : IsUnit A.det) (U Vm : Matrix V K R) [Invertible (Uᵀ * A * Vm)] :
    Matrix.trace (A⁻¹ * deflationProjector A U Vm) =
      Matrix.trace (⅟(Uᵀ * A * Vm) * (Uᵀ * Vm)) := by
  rw [deflationProjector_def, show A⁻¹ * (A * Vm * ⅟(Uᵀ * A * Vm) * Uᵀ) =
    (A⁻¹ * A) * (Vm * (⅟(Uᵀ * A * Vm) * Uᵀ)) by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul A hA, Matrix.one_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- Permuted low-rank trace reduction under deflation:
$\mathrm{Tr}(P A^{-1} Q) = \mathrm{Tr}((U^T A V)^{-1} U^T P V)$. -/
theorem trace_perm_inv_mul_deflationProjector {V K R : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K] [CommRing R]
    (P A : Matrix V V R) (hA : IsUnit A.det) (U Vm : Matrix V K R) [Invertible (Uᵀ * A * Vm)] :
    Matrix.trace (P * A⁻¹ * deflationProjector A U Vm) =
      Matrix.trace (⅟(Uᵀ * A * Vm) * (Uᵀ * P * Vm)) := by
  rw [deflationProjector_def, show P * A⁻¹ * (A * Vm * ⅟(Uᵀ * A * Vm) * Uᵀ) =
    P * ((A⁻¹ * A) * (Vm * (⅟(Uᵀ * A * Vm) * Uᵀ))) by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
  rw [show P * (Vm * (⅟(Uᵀ * A * Vm) * Uᵀ)) =
    (P * Vm) * (⅟(Uᵀ * A * Vm) * Uᵀ) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end DebiasingHierarchicalAndDeflation

end Papers.arxiv_2106_01275
