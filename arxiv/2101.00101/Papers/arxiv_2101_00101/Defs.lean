module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Levin, "Climbing LP Algorithms",
   arXiv:2101.00101 (v2), https://arxiv.org/abs/2101.00101, DOI:
   https://doi.org/10.1145/3406325.3457137. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Levin's Dual Matrix Algorithm

This module defines the matrices, dual weight vectors, enclosing simplex, rank-one update
operators, weight ratios, gain factor, and logarithmic potential of Leonid A. Levin's
Dual Matrix Algorithm (DMA) for linear feasibility $A x > \mathbf{0}$.

## Main declarations

- `Papers.«arxiv-2101.00101».intToRealMatrix`: embedding of an integer constraint matrix into `ℝ`.
- `Papers.«arxiv-2101.00101».initialSelector`: initial $n \times m$ selector matrix $B^o$.
- `Papers.«arxiv-2101.00101».leadingRowSum`: sum $u = \sum_{k < n} a_k$ of the first $n$ rows.
- `Papers.«arxiv-2101.00101».dualMatrix`, `Papers.«arxiv-2101.00101».invDualMatrix`:
  $C = B A$ and $V = C^{-1}$.
- `Papers.«arxiv-2101.00101».dualWeights`, `Papers.«arxiv-2101.00101».primalMultiplier`:
  row weights $d = u V$ and dual certificate vector $b = d B$.
- `Papers.«arxiv-2101.00101».simplexVertex`, `Papers.«arxiv-2101.00101».simplexVertexSum`,
  `Papers.«arxiv-2101.00101».simplexCenter`, `Papers.«arxiv-2101.00101».dmaSimplex`:
  vertices $v_k = V \overline{e}_k / d_k$, vertex sum $\mathbf{v}$, barycenter $\mathbf{v}/(n+1)$,
  and enclosing simplex $\triangleleft^B = \{x \mid C x \ge 0 \wedge u \cdot x \le 1\}$.
- `Papers.«arxiv-2101.00101».stepScale`, `Papers.«arxiv-2101.00101».stepMatrix`,
  `Papers.«arxiv-2101.00101».rankOneFactor`, `Papers.«arxiv-2101.00101».weightRatio`,
  `Papers.«arxiv-2101.00101».gainFactor`, `Papers.«arxiv-2101.00101».gainLogFun`:
  rank-one update $B'$, factor $\sigma$, ratios $\delta_k$, gain $\lambda$, and
  $f(s) = s \log(1 + 1/s)$.
- `Papers.«arxiv-2101.00101».scaledDualDet`:
  determinant $\det(D C)$ for $D = \mathrm{diag}(d)$.

## Source correspondence

- `main.tex`, Section 1.1 (`The Idea`, lines 54–81),
  Section 1.2 (`Some Comparisons`, lines 86–90), and Section 2 (`Main Algorithm and Analysis`,
  lines 136–155).
-/

@[expose] public section

namespace Papers.arxiv_2101_00101

open Matrix

/-- Embed an $m \times n$ integer constraint matrix into `ℝ`. -/
def intToRealMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  A.map Int.cast

theorem intToRealMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intToRealMatrix A = A.map Int.cast := by rfl

@[simp]
theorem intToRealMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    intToRealMatrix A i j = (A i j : ℝ) := by rfl

/-- The initial $n \times m$ selector matrix $B^o$ with $B^o_{k, k} = 1$ for $k < n$ and $0$
otherwise. -/
def initialSelector (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun (k : Fin n) (i : Fin m) ↦ if (k : ℕ) = (i : ℕ) then (1 : ℝ) else 0

theorem initialSelector_def (n m : ℕ) :
    initialSelector n m =
      Matrix.of fun (k : Fin n) (i : Fin m) ↦ if (k : ℕ) = (i : ℕ) then (1 : ℝ) else 0 := by rfl

@[simp]
theorem initialSelector_apply (n m : ℕ) (k : Fin n) (i : Fin m) :
    initialSelector n m k i = if (k : ℕ) = (i : ℕ) then 1 else 0 := by rfl

/-- Every entry of `initialSelector n m` is nonnegative. -/
theorem initialSelector_nonneg (n m : ℕ) (k : Fin n) (i : Fin m) :
    0 ≤ initialSelector n m k i := by
  simp only [initialSelector_apply]
  split_ifs
  · norm_num
  · norm_num

/-- Multiplying `initialSelector n m` on the left of `A` extracts the first `n` rows of `A`
when `n ≤ m`. -/
@[simp]
theorem initialSelector_mul_apply {m n : ℕ} (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (k j : Fin n) :
    (initialSelector n m * A) k j = A (Fin.castLE hnm k) j := by
  simp only [Matrix.mul_apply, initialSelector_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Fin.castLE hnm k)]
  · simp
  · intro i _ hne
    have hval : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hne (Fin.ext h.symm)
    simp [hval]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Sum $u = \sum_{k < n} a_k$ of the first `n` rows of `A`, expressed as
$\mathbf{1}_n \cdot (B^o A)$. -/
def leadingRowSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  (fun _ : Fin n ↦ (1 : ℝ)) ᵥ* (initialSelector n m * A)

theorem leadingRowSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    leadingRowSum A = (fun _ : Fin n ↦ (1 : ℝ)) ᵥ* (initialSelector n m * A) := by rfl

/-- When `n ≤ m`, `leadingRowSum A` equals the sum of the first `n` rows of `A`. -/
theorem leadingRowSum_eq_sum {m n : ℕ} (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    leadingRowSum A = ∑ k : Fin n, A (Fin.castLE hnm k) := by
  ext j
  simp [leadingRowSum, Matrix.vecMul, dotProduct, initialSelector_mul_apply hnm]

/-- The $n \times n$ matrix $C = B A$ of positive combinations of constraint rows. -/
def dualMatrix {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  B * A

theorem dualMatrix_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    dualMatrix B A = B * A := by rfl

@[simp]
theorem dualMatrix_apply {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (k j : Fin n) :
    dualMatrix B A k j = (B * A) k j := by rfl

/-- The inverse matrix $V = C^{-1} = (B A)^{-1}$. -/
noncomputable def invDualMatrix {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (dualMatrix B A)⁻¹

theorem invDualMatrix_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    invDualMatrix B A = (dualMatrix B A)⁻¹ := by rfl

/-- The row weight vector $d = u V$. -/
noncomputable def dualWeights {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  leadingRowSum A ᵥ* invDualMatrix B A

theorem dualWeights_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    dualWeights B A = leadingRowSum A ᵥ* invDualMatrix B A := by rfl

/-- The nonnegative constraint combination vector $b = d B$. -/
noncomputable def primalMultiplier {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Fin m → ℝ :=
  dualWeights B A ᵥ* B

theorem primalMultiplier_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    primalMultiplier B A = dualWeights B A ᵥ* B := by rfl

/-- The $k$-th nonzero vertex $v_k = V \overline{e}_k / d_k$ of the simplex $\triangleleft^B$. -/
noncomputable def simplexVertex {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) : Fin n → ℝ :=
  (dualWeights B A k)⁻¹ • ((invDualMatrix B A).col k)

theorem simplexVertex_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    simplexVertex B A k = (dualWeights B A k)⁻¹ • ((invDualMatrix B A).col k) := by rfl

@[simp]
theorem simplexVertex_apply {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (k j : Fin n) :
    simplexVertex B A k j = (dualWeights B A k)⁻¹ * invDualMatrix B A j k := by rfl

/-- Sum $\mathbf{v} = \sum_k v_k$ of the nonzero vertices of $\triangleleft^B$. -/
noncomputable def simplexVertexSum {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  ∑ k : Fin n, simplexVertex B A k

theorem simplexVertexSum_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    simplexVertexSum B A = ∑ k : Fin n, simplexVertex B A k := by rfl

/-- Barycenter $\mathbf{v} / (n + 1) = V D^{-1} \overline{1} / (n + 1)$ of $\triangleleft^B$. -/
noncomputable def simplexCenter {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  ((n + 1 : ℝ))⁻¹ • simplexVertexSum B A

theorem simplexCenter_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    simplexCenter B A = ((n + 1 : ℝ))⁻¹ • simplexVertexSum B A := by rfl

/-- The enclosing simplex
$\triangleleft^B = \{x \in \mathbb{R}^n \mid C x \ge 0 \wedge u \cdot x \le 1\}$. -/
def dmaSimplex {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  {x | (∀ k : Fin n, 0 ≤ (dualMatrix B A *ᵥ x) k) ∧ leadingRowSum A ⬝ᵥ x ≤ 1}

theorem dmaSimplex_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    dmaSimplex B A =
      {x | (∀ k : Fin n, 0 ≤ (dualMatrix B A *ᵥ x) k) ∧ leadingRowSum A ⬝ᵥ x ≤ 1} := by rfl

@[simp]
theorem mem_dmaSimplex_iff {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} :
    x ∈ dmaSimplex B A ↔
      (∀ k : Fin n, 0 ≤ (dualMatrix B A *ᵥ x) k) ∧ leadingRowSum A ⬝ᵥ x ≤ 1 := Iff.rfl

/-- Step scale $t = (s^2 - 1)(a_i \cdot v_j)$ for a rank-one update on constraint `i` and
vertex `j` with parameter `s`. -/
noncomputable def stepScale {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) (s : ℝ) : ℝ :=
  (s ^ 2 - 1) * (A i ⬝ᵥ simplexVertex B A j)

theorem stepScale_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (s : ℝ) :
    stepScale B A i j s = (s ^ 2 - 1) * (A i ⬝ᵥ simplexVertex B A j) := by rfl

/-- Updated matrix $B' = B + \frac{1}{t d_j} \overline{e}_j \underline{e}_i$. -/
noncomputable def stepMatrix {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) (s : ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  B + (stepScale B A i j s * dualWeights B A j)⁻¹ • Matrix.single j i 1

theorem stepMatrix_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (s : ℝ) :
    stepMatrix B A i j s =
      B + (stepScale B A i j s * dualWeights B A j)⁻¹ • Matrix.single j i 1 := by rfl

/-- Rank-one transition matrix $\sigma = \mathbf{I} + \frac{1}{t d_j} \overline{e}_j (a_i V)$
satisfying $C' = \sigma C$. -/
noncomputable def rankOneFactor {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + (stepScale B A i j s * dualWeights B A j)⁻¹ •
    Matrix.vecMulVec (Pi.single j 1) (A i ᵥ* invDualMatrix B A)

theorem rankOneFactor_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) (s : ℝ) :
    rankOneFactor B A i j s =
      1 + (stepScale B A i j s * dualWeights B A j)⁻¹ •
        Matrix.vecMulVec (Pi.single j 1) (A i ᵥ* invDualMatrix B A) := by rfl

/-- Coordinate weight ratio $\delta_k = d'_k / d_k$. -/
noncomputable def weightRatio {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) (s : ℝ) (k : Fin n) : ℝ :=
  dualWeights (stepMatrix B A i j s) A k / dualWeights B A k

theorem weightRatio_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (s : ℝ) (k : Fin n) :
    weightRatio B A i j s k =
      dualWeights (stepMatrix B A i j s) A k / dualWeights B A k := by rfl

/-- Determinant-volume gain factor
$\lambda = \left(\prod_k \delta_k\right) \frac{\det C'}{\det C}$. -/
noncomputable def gainFactor {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) (s : ℝ) : ℝ :=
  (∏ k : Fin n, weightRatio B A i j s k) *
    ((dualMatrix (stepMatrix B A i j s) A).det / (dualMatrix B A).det)

theorem gainFactor_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (s : ℝ) :
    gainFactor B A i j s =
      (∏ k : Fin n, weightRatio B A i j s k) *
        ((dualMatrix (stepMatrix B A i j s) A).det / (dualMatrix B A).det) := by rfl

/-- Auxiliary concave function $f(s) = s \log(1 + 1 / s)$ measuring logarithmic step progress. -/
noncomputable def gainLogFun (s : ℝ) : ℝ :=
  s * Real.log (1 + 1 / s)

theorem gainLogFun_def (s : ℝ) :
    gainLogFun s = s * Real.log (1 + 1 / s) := by rfl

/-- Scaled matrix determinant $\det(\mathrm{diag}(d) C)$ inversely proportional to the
volume of $\triangleleft^B$. -/
noncomputable def scaledDualDet {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Matrix.diagonal (dualWeights B A) * dualMatrix B A).det

theorem scaledDualDet_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    scaledDualDet B A = (Matrix.diagonal (dualWeights B A) * dualMatrix B A).det := by rfl

/-! ### Foundational Invariants and Inclusion Property -/

/-- When $C = B A$ is invertible, $b A = d B A = u$ holds identically. -/
theorem primalMultiplier_vecMul_eq {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A)) :
    primalMultiplier B A ᵥ* A = leadingRowSum A := by
  rw [primalMultiplier_def, Matrix.vecMul_vecMul, ← dualMatrix_def, dualWeights_def,
    Matrix.vecMul_vecMul, invDualMatrix_def]
  have hdet : IsUnit (dualMatrix B A).det := (Matrix.isUnit_iff_isUnit_det _).mp hC
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]

/-- At the initial selector $B^o$, if $C^o = B^o A$ is invertible, then $d^o = \mathbf{1}_n$. -/
theorem dualWeights_initialSelector {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hC : IsUnit (dualMatrix (initialSelector n m) A)) :
    dualWeights (initialSelector n m) A = fun _ ↦ 1 := by
  rw [dualWeights_def, leadingRowSum_def, ← dualMatrix_def, invDualMatrix_def,
    Matrix.vecMul_vecMul]
  have hdet : IsUnit (dualMatrix (initialSelector n m) A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hC
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]

/-- Every vertex $v_k$ of $\triangleleft^B$ lies on the hyperplane $u \cdot x = 1$ whenever
$d_k \ne 0$. -/
theorem leadingRowSum_dotProduct_simplexVertex {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {k : Fin n} (hdk : dualWeights B A k ≠ 0) :
    leadingRowSum A ⬝ᵥ simplexVertex B A k = 1 := by
  rw [simplexVertex_def, dotProduct_smul, smul_eq_mul]
  have hcol : leadingRowSum A ⬝ᵥ (invDualMatrix B A).col k = dualWeights B A k := by
    simp [dualWeights_def, Matrix.vecMul, dotProduct, Matrix.col_apply]
  rw [hcol, inv_mul_cancel₀ hdk]

/-- Every vertex $v_k$ satisfies $(C v_k)_r = \delta_{r, k} / d_k$ when $C = B A$ is invertible. -/
theorem dualMatrix_mulVec_simplexVertex {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A)) (k r : Fin n) :
    (dualMatrix B A *ᵥ simplexVertex B A k) r =
      if r = k then (dualWeights B A k)⁻¹ else 0 := by
  rw [simplexVertex_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hdet : IsUnit (dualMatrix B A).det := (Matrix.isUnit_iff_isUnit_det _).mp hC
  have hCV : dualMatrix B A * invDualMatrix B A = 1 := by
    rw [invDualMatrix_def]
    exact Matrix.mul_nonsing_inv _ hdet
  have hcol : (dualMatrix B A *ᵥ (invDualMatrix B A).col k) r =
      (1 : Matrix (Fin n) (Fin n) ℝ) r k := by
    rw [← hCV]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply]
  rw [hcol, Matrix.one_apply]
  split_ifs
  · ring
  · ring

/-- For any entrywise-nonnegative matrix $B$, the simplex $\triangleleft^B$ contains every
solution of $A x > \mathbf{0}$ with $u \cdot x < 1$. -/
theorem mem_dmaSimplex_of_pos {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hB : ∀ k i, 0 ≤ B k i) {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ}
    (hAx : ∀ i : Fin m, 0 < (A *ᵥ x) i) (hux : leadingRowSum A ⬝ᵥ x < 1) :
    x ∈ dmaSimplex B A := by
  rw [mem_dmaSimplex_iff]
  refine ⟨fun k ↦ ?_, le_of_lt hux⟩
  rw [dualMatrix_def, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hB k i) (le_of_lt (hAx i))

end Papers.arxiv_2101_00101
