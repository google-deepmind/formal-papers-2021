module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Der-Chen Chang, Ophir Frieder, Chi-Feng
   Hung, Hao-Ren Yao, "The Analysis from Nonlinear Distance Metric to Kernel-based Drug
   Prescription Prediction System", arXiv:2102.02446 (v2), https://arxiv.org/abs/2102.02446.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Tactic.FinCases

/-!
# Euclidean vs. Cosine Distance Geometry and the Unified Three-Kernel Optimization Framework

Formalization in Lean under standard Lean axioms of the geometric comparison between Euclidean
and cosine distances on real inner-product spaces and unit spheres, together with the unified
three-kernel contrastive and binary cross-entropy optimization framework for drug prescription
outcome prediction (`main.tex`, `arXiv:2102.02446v2`, Section 3.1
lines 158--160 and Section 4 lines 494--555, eqs. (4.1)--(4.6)).

## Formalization notes

1. Line 159 writes $1 - \cos(\langle x_1, x_2 \rangle / (\|x_1\| \cdot \|x_2\|))$, equal to
   $1 - \cos 1 > 0$ at $x_1 = x_2 \neq 0$ (`literalSphereCosineFormula_self_pos_of_ne_zero`);
   eq. (4.4)'s $1 - \langle x_1, x_2 \rangle / (\|x_1\| \cdot \|x_2\|)$ is a semimetric failing
   the triangle inequality on $\mathbb{S}^1$ (`cosineDistance_not_triangle_on_unit_sphere`).
2. Equation (4.3) (line 521) omits the minus sign and $(1 - y_i)\log(1 - \hat{y}_i)$ term, making
   it nonpositive on $(0, 1)$ (`paperRawCrossEntropyLoss_nonpos`); both are formalized.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2102_02446

section DistanceGeometry

/-- Euclidean distance `‖x - y‖` between two embeddings in a seminormed additive group. -/
noncomputable def euclideanEmbeddingDistance {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) : ℝ := ‖x - y‖

/-- Definitional equation for `euclideanEmbeddingDistance`. -/
theorem euclideanEmbeddingDistance_def {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    euclideanEmbeddingDistance x y = ‖x - y‖ := by rfl

/-- Self-distance under `euclideanEmbeddingDistance` vanishes. -/
@[simp, grind =]
theorem euclideanEmbeddingDistance_self {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    euclideanEmbeddingDistance x x = 0 := by
  rw [euclideanEmbeddingDistance_def, sub_self, norm_zero]

/-- Symmetry of `euclideanEmbeddingDistance`. -/
theorem euclideanEmbeddingDistance_symm {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    euclideanEmbeddingDistance x y = euclideanEmbeddingDistance y x := by
  rw [euclideanEmbeddingDistance_def, euclideanEmbeddingDistance_def, norm_sub_rev]

/-- Nonnegativity of `euclideanEmbeddingDistance`. -/
theorem euclideanEmbeddingDistance_nonneg {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    0 ≤ euclideanEmbeddingDistance x y := by
  rw [euclideanEmbeddingDistance_def]; exact norm_nonneg _

/-- Identity of indiscernibles for `euclideanEmbeddingDistance` on a normed additive group. -/
theorem euclideanEmbeddingDistance_eq_zero_iff {E : Type*} [NormedAddCommGroup E] (x y : E) :
    euclideanEmbeddingDistance x y = 0 ↔ x = y := by
  rw [euclideanEmbeddingDistance_def, norm_sub_eq_zero_iff]

/-- Triangle inequality for `euclideanEmbeddingDistance`. -/
theorem euclideanEmbeddingDistance_triangle {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    euclideanEmbeddingDistance x z ≤
      euclideanEmbeddingDistance x y + euclideanEmbeddingDistance y z := by
  simpa only [euclideanEmbeddingDistance_def, sub_add_sub_cancel] using norm_add_le (x - y) (y - z)

/-- Uniform scalar multiplication scales `euclideanEmbeddingDistance` and `‖a • x - a • y‖` by
`|a|`. -/
theorem euclideanEmbeddingDistance_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x y : E) :
    euclideanEmbeddingDistance (a • x) (a • y) = |a| * euclideanEmbeddingDistance x y ∧
      ‖a • x - a • y‖ = |a| * ‖x - y‖ := by
  rw [euclideanEmbeddingDistance_def, euclideanEmbeddingDistance_def, ← smul_sub, norm_smul,
    Real.norm_eq_abs]
  exact ⟨rfl, rfl⟩

/-- Cosine distance `1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)` on a real inner-product space. -/
noncomputable def cosineDistance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ℝ := 1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)

/-- Definitional equation for `cosineDistance`. -/
theorem cosineDistance_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    cosineDistance x y = 1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := by rfl

/-- Symmetry of `cosineDistance`. -/
theorem cosineDistance_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    cosineDistance x y = cosineDistance y x := by
  rw [cosineDistance_def, cosineDistance_def, real_inner_comm, mul_comm ‖x‖]

/-- For any nonzero vector `x`, `cosineDistance x x = 0`. -/
@[simp, grind =]
theorem cosineDistance_self_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) : cosineDistance x x = 0 := by
  rw [cosineDistance_def, real_inner_self_eq_norm_mul_norm,
    div_self (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx)), sub_self]

/-- Nonnegativity `0 ≤ cosineDistance x y` via the Cauchy--Schwarz inequality. -/
theorem zero_le_cosineDistance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : 0 ≤ cosineDistance x y := by
  rw [cosineDistance_def, sub_nonneg]
  exact (abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one x y)).2

/-- Upper bound `cosineDistance x y ≤ 2` via the Cauchy--Schwarz inequality. -/
theorem cosineDistance_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : cosineDistance x y ≤ 2 := by
  rw [cosineDistance_def]; linarith [(abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one x y)).1]

/-- Half-angle sine representation `cosineDistance x y = 2 * sin(angle x y / 2)^2`. -/
theorem cosineDistance_eq_two_mul_sin_half_angle_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    cosineDistance x y = 2 * (Real.sin (InnerProductGeometry.angle x y / 2)) ^ 2 := by
  rw [cosineDistance_def, ← InnerProductGeometry.cos_angle, Real.sin_sq_eq_half_sub,
    mul_div_cancel₀ _ two_ne_zero]
  ring

/-- `cosineDistance x y = 0` holds iff `x, y` are nonzero and positively collinear (`y = r • x`). -/
theorem cosineDistance_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : cosineDistance x y = 0 ↔ x ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ y = r • x := by
  rw [cosineDistance_def, sub_eq_zero, eq_comm, real_inner_div_norm_mul_norm_eq_one_iff]

/-- Unit-sphere chordal distance identity: `‖x - y‖ ^ 2 = 2 * cosineDistance x y`. -/
theorem norm_sub_sq_eq_two_mul_cosineDistance_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) (hy : y ∈ Metric.sphere (0 : E) 1) :
    ‖x - y‖ ^ 2 = 2 * cosineDistance x y := by
  rw [norm_sub_pow_two_real, cosineDistance_def, mem_sphere_zero_iff_norm.mp hx,
    mem_sphere_zero_iff_norm.mp hy]
  ring

/-- Positive radial scale invariance of `cosineDistance` under independent positive rescalings. -/
theorem cosineDistance_smul_smul_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : E) :
    cosineDistance (a • x) (b • y) = cosineDistance x y := by
  rw [cosineDistance_def, cosineDistance_def, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
  have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
  rw [show a * (b * ⟪x, y⟫_ℝ) = (a * b) * ⟪x, y⟫_ℝ by ring,
    show a * ‖x‖ * (b * ‖y‖) = (a * b) * (‖x‖ * ‖y‖) by ring, mul_div_mul_left _ _ hab]

/-- Distinct positive radial scalings of a nonzero vector have zero cosine distance but strictly
positive Euclidean distance. -/
theorem cosineDistance_smul_self_eq_zero_and_euclidean_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    cosineDistance (a • x) (b • x) = 0 ∧ 0 < euclideanEmbeddingDistance (a • x) (b • x) := by
  refine ⟨?_, ?_⟩
  · rw [cosineDistance_smul_smul_of_pos ha hb, cosineDistance_self_of_ne_zero hx]
  · rw [euclideanEmbeddingDistance_def, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) (norm_pos_iff.mpr hx)

/-- The literal spherical cosine formula `1 - cos(⟪x, y⟫_ℝ / (‖x‖ * ‖y‖))` with an extra `cos`. -/
noncomputable def literalSphereCosineFormula {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) : ℝ := 1 - Real.cos (⟪x, y⟫_ℝ / (‖x‖ * ‖y‖))

/-- Definitional equation for `literalSphereCosineFormula`. -/
theorem literalSphereCosineFormula_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : literalSphereCosineFormula x y = 1 - Real.cos (⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)) := by rfl

/-- At any nonzero vector `x`, `literalSphereCosineFormula x x = 1 - cos 1`. -/
theorem literalSphereCosineFormula_self_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    literalSphereCosineFormula x x = 1 - Real.cos 1 := by
  rw [literalSphereCosineFormula_def, real_inner_self_eq_norm_mul_norm,
    div_self (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx))]

/-- For every nonzero vector `x`, `0 < literalSphereCosineFormula x x`, witnessing failure of
identity of indiscernibles. -/
theorem literalSphereCosineFormula_self_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) : 0 < literalSphereCosineFormula x x := by
  have hlt : Real.cos 1 < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.two_le_pi]) zero_lt_one
  rw [Real.cos_zero] at hlt; rw [literalSphereCosineFormula_self_of_ne_zero hx]; linarith

/-- Two-dimensional Euclidean coordinate vector `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def embedVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

/-- Inner product formula for `embedVec2`. -/
@[simp, grind =]
theorem inner_embedVec2 (a b c d : ℝ) : ⟪embedVec2 a b, embedVec2 c d⟫_ℝ = a * c + b * d := by
  rw [embedVec2, embedVec2, PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

private lemma norm_embedVec2_eq_of_sq {a b r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖embedVec2 a b‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, ← real_inner_self_eq_norm_sq, inner_embedVec2]
  linarith [sq a, sq b]

/-- Three-point witness on `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)` showing that
`cosineDistance` violates the triangle inequality (`3 / 5 < 1`). -/
theorem cosineDistance_not_triangle_on_unit_sphere :
    ∃ x y z : EuclideanSpace ℝ (Fin 2),
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      cosineDistance x y + cosineDistance y z < cosineDistance x z := by
  have hx : ‖embedVec2 1 0‖ = 1 := norm_embedVec2_eq_of_sq zero_le_one (by norm_num)
  have hy : ‖embedVec2 (3 / 5) (4 / 5)‖ = 1 := norm_embedVec2_eq_of_sq zero_le_one (by norm_num)
  have hz : ‖embedVec2 0 1‖ = 1 := norm_embedVec2_eq_of_sq zero_le_one (by norm_num)
  refine ⟨embedVec2 1 0, embedVec2 (3 / 5) (4 / 5), embedVec2 0 1, mem_sphere_zero_iff_norm.mpr hx,
    mem_sphere_zero_iff_norm.mpr hy, mem_sphere_zero_iff_norm.mpr hz, ?_⟩
  rw [cosineDistance_def, cosineDistance_def, cosineDistance_def, hx, hy, hz, inner_embedVec2,
    inner_embedVec2, inner_embedVec2]; norm_num
end DistanceGeometry
section UnifiedOptimization

/-- Fused `d`-dimensional kernel embedding `F_emb (K_wl i) (K_tp i) (K_vh i)` of patient `i` from
the `i`-th rows of the three `N × N` graph-kernel Gram matrices. -/
def fusedKernelEmbedding {N d : ℕ}
    (F_emb : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → EuclideanSpace ℝ (Fin d))
    (K_wl K_tp K_vh : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  F_emb (K_wl i) (K_tp i) (K_vh i)

/-- Unapplied definitional equation for `fusedKernelEmbedding`. -/
theorem fusedKernelEmbedding_def {N d : ℕ}
    (F_emb : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → EuclideanSpace ℝ (Fin d))
    (K_wl K_tp K_vh : Matrix (Fin N) (Fin N) ℝ) :
    fusedKernelEmbedding F_emb K_wl K_tp K_vh = fun i ↦ F_emb (K_wl i) (K_tp i) (K_vh i) := by rfl

/-- Evaluation formula for `fusedKernelEmbedding`. -/
@[simp, grind =]
theorem fusedKernelEmbedding_apply {N d : ℕ}
    (F_emb : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → EuclideanSpace ℝ (Fin d))
    (K_wl K_tp K_vh : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    fusedKernelEmbedding F_emb K_wl K_tp K_vh i = F_emb (K_wl i) (K_tp i) (K_vh i) := by rfl

/-- Pairwise `N × N` Euclidean distance matrix `D_{ij} = ‖emb i - emb j‖`. -/
noncomputable def euclideanDistanceMatrix {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (emb : Fin N → E) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ euclideanEmbeddingDistance (emb i) (emb j)

/-- Entry formula for `euclideanDistanceMatrix`. -/
@[simp, grind =]
theorem euclideanDistanceMatrix_apply {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (emb : Fin N → E) (i j : Fin N) :
    euclideanDistanceMatrix emb i j = euclideanEmbeddingDistance (emb i) (emb j) := by rfl

/-- Entrywise nonnegativity of `euclideanDistanceMatrix`. -/
theorem euclideanDistanceMatrix_nonneg {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (emb : Fin N → E) (i j : Fin N) : 0 ≤ euclideanDistanceMatrix emb i j := by
  rw [euclideanDistanceMatrix_apply]; exact euclideanEmbeddingDistance_nonneg (emb i) (emb j)

/-- Pairwise `N × N` cosine distance matrix `D_{ij} = cosineDistance (emb i) (emb j)`. -/
noncomputable def cosineDistanceMatrix {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (emb : Fin N → E) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ cosineDistance (emb i) (emb j)

/-- Entry formula for `cosineDistanceMatrix`. -/
@[simp, grind =]
theorem cosineDistanceMatrix_apply {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (emb : Fin N → E) (i j : Fin N) :
    cosineDistanceMatrix emb i j = cosineDistance (emb i) (emb j) := by rfl

/-- Entrywise nonnegativity of `cosineDistanceMatrix`. -/
theorem cosineDistanceMatrix_nonneg {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (emb : Fin N → E) (i j : Fin N) :
    0 ≤ cosineDistanceMatrix emb i j := by
  rw [cosineDistanceMatrix_apply]; exact zero_le_cosineDistance (emb i) (emb j)

/-- Pairwise class co-membership indicator `Y_{ij} ∈ {0, 1}`. -/
def sameClassIndicator {N : ℕ} (y : Fin N → Bool) (i j : Fin N) : ℝ :=
  if y i = y j then 1 else 0

/-- Definitional equation for `sameClassIndicator`. -/
theorem sameClassIndicator_def {N : ℕ} (y : Fin N → Bool) (i j : Fin N) :
    sameClassIndicator y i j = if y i = y j then 1 else 0 := by rfl

/-- Self-pair indicator `sameClassIndicator y i i` equals `1`. -/
@[simp, grind =]
theorem sameClassIndicator_self {N : ℕ} (y : Fin N → Bool) (i : Fin N) :
    sameClassIndicator y i i = 1 := by simp [sameClassIndicator_def]

/-- Pairwise contrastive loss with margin `lam`: `d` for same-class pairs and
`max(0, lam - d)^2` for opposite-class pairs. -/
noncomputable def contrastivePairLoss (lam d : ℝ) (same : Bool) : ℝ :=
  if same then d else (max 0 (lam - d)) ^ 2

/-- Definitional equation for `contrastivePairLoss`. -/
theorem contrastivePairLoss_def (lam d : ℝ) (same : Bool) :
    contrastivePairLoss lam d same = if same then d else (max 0 (lam - d)) ^ 2 := by rfl

/-- Indicator identity `(1 - Y_{ij}) max(0, λ - D_{ij})^2 + Y_{ij} D_{ij}` for
`contrastivePairLoss`. -/
theorem contrastivePairLoss_eq_indicator {N : ℕ} (lam : ℝ) (y : Fin N → Bool)
    (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    contrastivePairLoss lam (D i j) (decide (y i = y j)) =
      (1 - sameClassIndicator y i j) * (max 0 (lam - D i j)) ^ 2 +
        sameClassIndicator y i j * D i j := by
  rw [contrastivePairLoss_def, sameClassIndicator_def]; by_cases h : y i = y j <;> simp [h]

/-- `contrastivePairLoss lam d same` is nonnegative whenever `0 ≤ d`. -/
theorem contrastivePairLoss_nonneg {lam d : ℝ} (hd : 0 ≤ d) (same : Bool) :
    0 ≤ contrastivePairLoss lam d same := by
  rw [contrastivePairLoss_def]; cases same; exacts [sq_nonneg _, by simpa using hd]

/-- Zero-loss characterization for a single pair: same-class pairs require `d = 0` and
opposite-class pairs require margin separation `lam ≤ d`. -/
theorem contrastivePairLoss_eq_zero_iff (lam d : ℝ) (same : Bool) :
    contrastivePairLoss lam d same = 0 ↔
      (same = true → d = 0) ∧ (same = false → lam ≤ d) := by
  rw [contrastivePairLoss_def]
  cases same
  · simp only [Bool.false_eq_true, IsEmpty.forall_iff, true_and, forall_const, ite_false,
      sq_eq_zero_iff]
    exact ⟨fun hmax ↦ by linarith [le_max_right 0 (lam - d)],
      fun hle ↦ max_eq_left (sub_nonpos.mpr hle)⟩
  · simp only [forall_const, Bool.true_eq_false, IsEmpty.forall_iff, and_true, ite_true]

/-- Cohort contrastive regularization loss averaging `contrastivePairLoss` over `N × N` pairs. -/
noncomputable def contrastiveLoss {N : ℕ} (lam : ℝ) (y : Fin N → Bool)
    (D : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, contrastivePairLoss lam (D i j) (decide (y i = y j))

/-- Definitional equation for `contrastiveLoss`. -/
theorem contrastiveLoss_def {N : ℕ} (lam : ℝ) (y : Fin N → Bool) (D : Matrix (Fin N) (Fin N) ℝ) :
    contrastiveLoss lam y D =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
        contrastivePairLoss lam (D i j) (decide (y i = y j)) := by rfl

/-- Indicator-form sum representation of `contrastiveLoss`. -/
theorem contrastiveLoss_eq_indicator_sum {N : ℕ} (lam : ℝ) (y : Fin N → Bool)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    contrastiveLoss lam y D =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
        ((1 - sameClassIndicator y i j) * (max 0 (lam - D i j)) ^ 2 +
          sameClassIndicator y i j * D i j) := by
  rw [contrastiveLoss_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    contrastivePairLoss_eq_indicator lam y D i j

/-- `contrastiveLoss` is nonnegative for every entrywise nonnegative distance matrix `D`. -/
theorem contrastiveLoss_nonneg {N : ℕ} (lam : ℝ) (y : Fin N → Bool)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD : ∀ i j : Fin N, 0 ≤ D i j) :
    0 ≤ contrastiveLoss lam y D := by
  rw [contrastiveLoss_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      contrastivePairLoss_nonneg (hD i j) _)

/-- `contrastiveLoss` is nonnegative on `euclideanDistanceMatrix emb`. -/
theorem contrastiveLoss_euclideanDistanceMatrix_nonneg {N : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] (lam : ℝ) (y : Fin N → Bool) (emb : Fin N → E) :
    0 ≤ contrastiveLoss lam y (euclideanDistanceMatrix emb) :=
  contrastiveLoss_nonneg lam y (euclideanDistanceMatrix_nonneg emb)

/-- `contrastiveLoss` is nonnegative on `cosineDistanceMatrix emb`. -/
theorem contrastiveLoss_cosineDistanceMatrix_nonneg {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (lam : ℝ) (y : Fin N → Bool)
    (emb : Fin N → E) : 0 ≤ contrastiveLoss lam y (cosineDistanceMatrix emb) :=
  contrastiveLoss_nonneg lam y (cosineDistanceMatrix_nonneg emb)

/-- Global optimality characterization for `contrastiveLoss` when `1 ≤ N` and `0 ≤ D i j`:
`contrastiveLoss lam y D = 0` iff same-class pairs have `D i j = 0` and opposite-class pairs
satisfy `lam ≤ D i j`. -/
theorem contrastiveLoss_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) (y : Fin N → Bool)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD : ∀ i j : Fin N, 0 ≤ D i j) :
    contrastiveLoss lam y D = 0 ↔
      (∀ i j : Fin N, y i = y j → D i j = 0) ∧
        (∀ i j : Fin N, y i ≠ y j → lam ≤ D i j) := by
  have hN_ne : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  rw [contrastiveLoss_def, mul_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ contrastivePairLoss_nonneg (hD i j) _)]
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, contrastivePairLoss lam (D i j) (decide (y i = y j)) = 0) ↔
        ∀ j : Fin N, contrastivePairLoss lam (D i j) (decide (y i = y j)) = 0 := fun i ↦ by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ contrastivePairLoss_nonneg (hD i j) _)]; simp
  simp only [Finset.mem_univ, forall_const, hrow]
  exact ⟨fun h ↦ ⟨fun i j hij ↦ ((contrastivePairLoss_eq_zero_iff lam (D i j) _).mp (h i j)).1
      (decide_eq_true hij),
    fun i j hij ↦ ((contrastivePairLoss_eq_zero_iff lam (D i j) _).mp (h i j)).2
      (decide_eq_false hij)⟩,
    fun ⟨hsame, hdiff⟩ i j ↦ (contrastivePairLoss_eq_zero_iff lam (D i j) _).mpr
      ⟨fun h ↦ hsame i j (of_decide_eq_true h), fun h ↦ hdiff i j (of_decide_eq_false h)⟩⟩

/-- Under Euclidean embedding distance, zero contrastive loss forces intra-class collapse
(`emb i = emb j` whenever `y i = y j`) together with inter-class margin separation `lam`. -/
theorem contrastiveLoss_euclideanDistanceMatrix_eq_zero_iff {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] (hN : 1 ≤ N) (lam : ℝ) (y : Fin N → Bool) (emb : Fin N → E) :
    contrastiveLoss lam y (euclideanDistanceMatrix emb) = 0 ↔
      (∀ i j : Fin N, y i = y j → emb i = emb j) ∧
        (∀ i j : Fin N, y i ≠ y j → lam ≤ euclideanEmbeddingDistance (emb i) (emb j)) := by
  rw [contrastiveLoss_eq_zero_iff hN lam y (euclideanDistanceMatrix_nonneg emb)]
  simp only [euclideanDistanceMatrix_apply, euclideanEmbeddingDistance_eq_zero_iff]

/-- Single-layer affine-sigmoid decision function `Real.sigmoid (⟪w, z⟫_ℝ + b)`. -/
noncomputable def sigmoidDecision {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := Real.sigmoid (⟪w, z⟫_ℝ + b)

/-- Definitional equation for `sigmoidDecision`. -/
theorem sigmoidDecision_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : sigmoidDecision w b z = Real.sigmoid (⟪w, z⟫_ℝ + b) := by rfl

/-- `sigmoidDecision` takes strictly positive values. -/
theorem sigmoidDecision_pos {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : 0 < sigmoidDecision w b z := by
  rw [sigmoidDecision_def]; exact Real.sigmoid_pos _

/-- `sigmoidDecision` is strictly bounded above by `1`. -/
theorem sigmoidDecision_lt_one {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : sigmoidDecision w b z < 1 := by
  rw [sigmoidDecision_def]; exact Real.sigmoid_lt_one _

/-- Literal unnegated single-term cross-entropy expression `(1 / N) * ∑ i, y_i * log (p_i)`. -/
noncomputable def paperRawCrossEntropyLoss {N : ℕ} (y : Fin N → Bool) (p : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (if y i then (1 : ℝ) else 0) * Real.log (p i)

/-- Definitional equation for `paperRawCrossEntropyLoss`. -/
theorem paperRawCrossEntropyLoss_def {N : ℕ} (y : Fin N → Bool) (p : Fin N → ℝ) :
    paperRawCrossEntropyLoss y p =
      (1 / (N : ℝ)) * ∑ i : Fin N, (if y i then (1 : ℝ) else 0) * Real.log (p i) := by rfl

/-- Whenever `0 < p i` and `p i < 1` for all `i`, `paperRawCrossEntropyLoss y p ≤ 0`. -/
theorem paperRawCrossEntropyLoss_nonpos {N : ℕ} (y : Fin N → Bool) {p : Fin N → ℝ}
    (hp0 : ∀ i : Fin N, 0 < p i) (hp1 : ∀ i : Fin N, p i < 1) :
    paperRawCrossEntropyLoss y p ≤ 0 := by
  rw [paperRawCrossEntropyLoss_def]
  refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonpos fun i _ ↦ ?_)
  cases y i; exacts [by simp, by simpa using (Real.log_neg (hp0 i) (hp1 i)).le]

/-- Concrete two-patient witness showing `paperRawCrossEntropyLoss < 0` on `(0, 1)`. -/
theorem paperRawCrossEntropyLoss_witness_neg :
    paperRawCrossEntropyLoss ![true, false] ![(1 / 2 : ℝ), 1 / 2] < 0 := by
  rw [paperRawCrossEntropyLoss_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true, one_mul,
    zero_mul, add_zero]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

/-- Standard binary cross-entropy loss
`-(1 / N) * ∑ i, (y_i * log(p_i) + (1 - y_i) * log(1 - p_i))`. -/
noncomputable def binaryCrossEntropyLoss {N : ℕ} (y : Fin N → Bool) (p : Fin N → ℝ) : ℝ :=
  -(1 / (N : ℝ)) * ∑ i : Fin N,
    ((if y i then (1 : ℝ) else 0) * Real.log (p i) +
      (if y i then (0 : ℝ) else 1) * Real.log (1 - p i))

/-- Definitional equation for `binaryCrossEntropyLoss`. -/
theorem binaryCrossEntropyLoss_def {N : ℕ} (y : Fin N → Bool) (p : Fin N → ℝ) :
    binaryCrossEntropyLoss y p =
      -(1 / (N : ℝ)) * ∑ i : Fin N,
        ((if y i then (1 : ℝ) else 0) * Real.log (p i) +
          (if y i then (0 : ℝ) else 1) * Real.log (1 - p i)) := by rfl

private lemma binaryCrossEntropyLoss_eq_sum {N : ℕ} (y : Fin N → Bool) (p : Fin N → ℝ) :
    binaryCrossEntropyLoss y p =
      (1 / (N : ℝ)) * ∑ i : Fin N, (if y i then -Real.log (p i) else -Real.log (1 - p i)) := by
  rw [binaryCrossEntropyLoss_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; cases y i <;> simp

/-- `binaryCrossEntropyLoss y p` is nonnegative whenever `0 < p i` and `p i < 1` for all `i`. -/
theorem binaryCrossEntropyLoss_nonneg {N : ℕ} (y : Fin N → Bool) {p : Fin N → ℝ}
    (hp0 : ∀ i : Fin N, 0 < p i) (hp1 : ∀ i : Fin N, p i < 1) :
    0 ≤ binaryCrossEntropyLoss y p := by
  rw [binaryCrossEntropyLoss_eq_sum]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ ?_)
  cases y i
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_nonneg]
    exact (Real.log_neg (sub_pos.mpr (hp1 i)) (sub_lt_self 1 (hp0 i))).le
  · simp only [↓reduceIte, neg_nonneg]; exact (Real.log_neg (hp0 i) (hp1 i)).le

/-- For `1 ≤ N` and `0 < p i < 1`, `binaryCrossEntropyLoss y p` is strictly positive. -/
theorem binaryCrossEntropyLoss_pos {N : ℕ} (hN : 1 ≤ N) (y : Fin N → Bool) {p : Fin N → ℝ}
    (hp0 : ∀ i : Fin N, 0 < p i) (hp1 : ∀ i : Fin N, p i < 1) :
    0 < binaryCrossEntropyLoss y p := by
  rw [binaryCrossEntropyLoss_eq_sum]
  refine mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hN))
    (Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  cases y i
  · simp only [Bool.false_eq_true, ↓reduceIte, Left.neg_pos_iff]
    exact Real.log_neg (sub_pos.mpr (hp1 i)) (sub_lt_self 1 (hp0 i))
  · simp only [↓reduceIte, Left.neg_pos_iff]; exact Real.log_neg (hp0 i) (hp1 i)

/-- Joint metric-learning and classification objective
`contrastiveLoss lam y D + binaryCrossEntropyLoss y p`. -/
noncomputable def unifiedObjective {N : ℕ} (lam : ℝ) (y : Fin N → Bool)
    (D : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ) : ℝ :=
  contrastiveLoss lam y D + binaryCrossEntropyLoss y p

/-- Definitional equation for `unifiedObjective`. -/
theorem unifiedObjective_def {N : ℕ} (lam : ℝ) (y : Fin N → Bool)
    (D : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ) :
    unifiedObjective lam y D p = contrastiveLoss lam y D + binaryCrossEntropyLoss y p := by rfl

/-- Nonnegativity of `unifiedObjective` for `0 ≤ D i j` and `0 < p i < 1`. -/
theorem unifiedObjective_nonneg {N : ℕ} (lam : ℝ) (y : Fin N → Bool)
    {D : Matrix (Fin N) (Fin N) ℝ} {p : Fin N → ℝ} (hD : ∀ i j : Fin N, 0 ≤ D i j)
    (hp0 : ∀ i : Fin N, 0 < p i) (hp1 : ∀ i : Fin N, p i < 1) :
    0 ≤ unifiedObjective lam y D p := by
  rw [unifiedObjective_def]
  exact add_nonneg (contrastiveLoss_nonneg lam y hD) (binaryCrossEntropyLoss_nonneg y hp0 hp1)

/-- Unconditional nonnegativity of `unifiedObjective` with `euclideanDistanceMatrix` and
`sigmoidDecision` predictions. -/
theorem unifiedObjective_euclidean_nonneg {N d : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (lam : ℝ) (y : Fin N → Bool) (emb : Fin N → E)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ unifiedObjective lam y (euclideanDistanceMatrix emb)
      (fun i ↦ sigmoidDecision w b (z i)) :=
  unifiedObjective_nonneg lam y (euclideanDistanceMatrix_nonneg emb)
    (fun i ↦ sigmoidDecision_pos w b (z i)) (fun i ↦ sigmoidDecision_lt_one w b (z i))

/-- Unconditional nonnegativity of `unifiedObjective` with `cosineDistanceMatrix` and
`sigmoidDecision` predictions. -/
theorem unifiedObjective_cosine_nonneg {N d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (lam : ℝ) (y : Fin N → Bool) (emb : Fin N → E)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ unifiedObjective lam y (cosineDistanceMatrix emb)
      (fun i ↦ sigmoidDecision w b (z i)) :=
  unifiedObjective_nonneg lam y (cosineDistanceMatrix_nonneg emb)
    (fun i ↦ sigmoidDecision_pos w b (z i)) (fun i ↦ sigmoidDecision_lt_one w b (z i))

/-- Four-patient binary outcome labels with two positive (`true`) and two negative (`false`)
patients. -/
def witnessLabels (i : Fin 4) : Bool := decide (i.1 < 2)

/-- Orthogonal unit-circle two-class embedding in `EuclideanSpace ℝ (Fin 2)` mapping positive
patients to `(1, 0)` and negative patients to `(0, 1)`. -/
noncomputable def witnessUnitCohortEmb (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  if i.1 < 2 then embedVec2 1 0 else embedVec2 0 1

/-- Radially varying chronic-disease two-class embedding in `EuclideanSpace ℝ (Fin 2)` where
same-class patients share ray direction (`(1, 0)` vs. `(3, 0)` and `(0, 1)` vs. `(0, 2)`) with
distinct radial magnitudes. -/
noncomputable def witnessRadialChronicEmb (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  if i.1 < 2 then embedVec2 (if i.1 = 0 then 1 else 3) 0
  else embedVec2 0 (if i.1 = 2 then 1 else 2)

private lemma cosineDistance_rayCohort_eq_zero {r : Fin 4 → ℝ} (hr : ∀ i, 0 < r i)
    {emb : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hemb : ∀ i, emb i = if i.1 < 2 then embedVec2 (r i) 0 else embedVec2 0 (r i)) :
    contrastiveLoss 1 witnessLabels (cosineDistanceMatrix emb) = 0 := by
  have h10 : ‖embedVec2 1 0‖ = 1 := norm_embedVec2_eq_of_sq zero_le_one (by norm_num)
  have h01 : ‖embedVec2 0 1‖ = 1 := norm_embedVec2_eq_of_sq zero_le_one (by norm_num)
  have hfst : ∀ {a b : ℝ}, 0 < a → 0 < b → cosineDistance (embedVec2 a 0) (embedVec2 b 0) = 0 :=
    fun {a b} ha hb ↦ by
      rw [show embedVec2 a 0 = a • embedVec2 1 0 by ext k; fin_cases k <;> simp [embedVec2],
        show embedVec2 b 0 = b • embedVec2 1 0 by ext k; fin_cases k <;> simp [embedVec2],
        cosineDistance_smul_smul_of_pos ha hb,
        cosineDistance_self_of_ne_zero (norm_ne_zero_iff.mp (by linarith))]
  have hsnd : ∀ {a b : ℝ}, 0 < a → 0 < b → cosineDistance (embedVec2 0 a) (embedVec2 0 b) = 0 :=
    fun {a b} ha hb ↦ by
      rw [show embedVec2 0 a = a • embedVec2 0 1 by ext k; fin_cases k <;> simp [embedVec2],
        show embedVec2 0 b = b • embedVec2 0 1 by ext k; fin_cases k <;> simp [embedVec2],
        cosineDistance_smul_smul_of_pos ha hb,
        cosineDistance_self_of_ne_zero (norm_ne_zero_iff.mp (by linarith))]
  rw [contrastiveLoss_eq_zero_iff (by decide) 1 witnessLabels (cosineDistanceMatrix_nonneg _)]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [witnessLabels, decide_eq_decide] at hij; rw [cosineDistanceMatrix_apply, hemb, hemb]
    by_cases hi : i.1 < 2
    · have hj : j.1 < 2 := hij.mp hi; simp only [hi, hj, ↓reduceIte]; exact hfst (hr i) (hr j)
    · have hj : ¬ j.1 < 2 := fun h ↦ hi (hij.mpr h)
      simp only [hi, hj, ↓reduceIte]; exact hsnd (hr i) (hr j)
  · simp only [witnessLabels, ne_eq, decide_eq_decide] at hij
    rw [cosineDistanceMatrix_apply, hemb, hemb]
    by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
    · exact absurd (iff_of_true hi hj) hij
    · simp only [hi, hj, ↓reduceIte]; rw [cosineDistance_def, inner_embedVec2]; norm_num
    · simp only [hi, hj, ↓reduceIte]; rw [cosineDistance_def, inner_embedVec2]; norm_num
    · exact absurd (iff_of_false hi hj) hij

/-- On `witnessUnitCohortEmb`, both the Euclidean and cosine contrastive losses vanish at margin
`lam = 1`, while the unified objective is strictly positive under any linear-sigmoid head. -/
theorem witnessUnitCohort_contrastiveLoss_eq_zero (w : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    contrastiveLoss 1 witnessLabels (euclideanDistanceMatrix witnessUnitCohortEmb) = 0 ∧
      contrastiveLoss 1 witnessLabels (cosineDistanceMatrix witnessUnitCohortEmb) = 0 ∧
      0 < unifiedObjective 1 witnessLabels (cosineDistanceMatrix witnessUnitCohortEmb)
        (fun i ↦ sigmoidDecision w b (witnessUnitCohortEmb i)) := by
  have heuc_sep : (1 : ℝ) ≤ euclideanEmbeddingDistance (embedVec2 1 0) (embedVec2 0 1) := by
    rw [euclideanEmbeddingDistance_def, ← sq_le_sq₀ zero_le_one (norm_nonneg _),
      ← real_inner_self_eq_norm_sq]
    have hsub : embedVec2 1 0 - embedVec2 0 1 = embedVec2 1 (-1) := by
      ext k; fin_cases k <;> simp [embedVec2]
    rw [hsub, inner_embedVec2]; norm_num
  have heuc0 :
      contrastiveLoss 1 witnessLabels (euclideanDistanceMatrix witnessUnitCohortEmb) = 0 := by
    rw [contrastiveLoss_euclideanDistanceMatrix_eq_zero_iff (by decide) 1 witnessLabels
      witnessUnitCohortEmb]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [witnessLabels, decide_eq_decide] at hij; simp only [witnessUnitCohortEmb, hij]
    · simp only [witnessLabels, ne_eq, decide_eq_decide] at hij
      by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
      · exact absurd (iff_of_true hi hj) hij
      · simp only [witnessUnitCohortEmb, hi, hj, ↓reduceIte]; exact heuc_sep
      · simp only [witnessUnitCohortEmb, hi, hj, ↓reduceIte]; rwa [euclideanEmbeddingDistance_symm]
      · exact absurd (iff_of_false hi hj) hij
  have hcos0 :
      contrastiveLoss 1 witnessLabels (cosineDistanceMatrix witnessUnitCohortEmb) = 0 :=
    cosineDistance_rayCohort_eq_zero (r := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ rfl)
  refine ⟨heuc0, hcos0, ?_⟩; rw [unifiedObjective_def, hcos0, zero_add]
  exact binaryCrossEntropyLoss_pos (by decide) witnessLabels
    (fun i ↦ sigmoidDecision_pos w b (witnessUnitCohortEmb i))
    (fun i ↦ sigmoidDecision_lt_one w b (witnessUnitCohortEmb i))

/-- On `witnessRadialChronicEmb`, cosine contrastive loss vanishes at margin `lam = 1` whereas
Euclidean contrastive loss is strictly positive, and `w = (1, -1)` strictly separates the two
classes across threshold `1 / 2`. -/
theorem witnessRadialChronic_cosine_zero_and_euclidean_pos :
    contrastiveLoss 1 witnessLabels (cosineDistanceMatrix witnessRadialChronicEmb) = 0 ∧
      0 < contrastiveLoss 1 witnessLabels (euclideanDistanceMatrix witnessRadialChronicEmb) ∧
      (∀ i : Fin 4, witnessLabels i = true →
        (1 / 2 : ℝ) < sigmoidDecision (embedVec2 1 (-1)) 0 (witnessRadialChronicEmb i)) ∧
      (∀ i : Fin 4, witnessLabels i = false →
        sigmoidDecision (embedVec2 1 (-1)) 0 (witnessRadialChronicEmb i) < 1 / 2) := by
  have hcos0 :
      contrastiveLoss 1 witnessLabels (cosineDistanceMatrix witnessRadialChronicEmb) = 0 :=
    cosineDistance_rayCohort_eq_zero
      (r := fun i ↦ if i.1 < 2 then (if i.1 = 0 then 1 else 3) else (if i.1 = 2 then 1 else 2))
      (fun i ↦ by split_ifs <;> norm_num)
      (fun i ↦ by dsimp [witnessRadialChronicEmb]; split_ifs <;> rfl)
  have heuc_pos :
      0 < contrastiveLoss 1 witnessLabels (euclideanDistanceMatrix witnessRadialChronicEmb) := by
    refine lt_of_le_of_ne
      (contrastiveLoss_euclideanDistanceMatrix_nonneg 1 witnessLabels witnessRadialChronicEmb) ?_
    intro hzero
    have hsame := ((contrastiveLoss_euclideanDistanceMatrix_eq_zero_iff (by decide) 1 witnessLabels
      witnessRadialChronicEmb).mp hzero.symm).1 0 1 rfl
    have hinner := congrArg (fun v ↦ ⟪embedVec2 1 0, v⟫_ℝ)
      ((rfl : embedVec2 1 0 = witnessRadialChronicEmb 0).trans
        (hsame.trans (rfl : witnessRadialChronicEmb 1 = embedVec2 3 0)))
    change ⟪embedVec2 1 0, embedVec2 1 0⟫_ℝ = ⟪embedVec2 1 0, embedVec2 3 0⟫_ℝ at hinner
    rw [inner_embedVec2, inner_embedVec2] at hinner; norm_num at hinner
  have hhalf : (1 / 2 : ℝ) = Real.sigmoid 0 := by rw [Real.sigmoid_zero]; norm_num
  refine ⟨hcos0, heuc_pos, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hhalf, sigmoidDecision_def, add_zero]; refine Real.sigmoid_lt ?_
    simp only [witnessRadialChronicEmb, of_decide_eq_true hi, ↓reduceIte, inner_embedVec2]
    split_ifs <;> norm_num
  · rw [hhalf, sigmoidDecision_def, add_zero]; refine Real.sigmoid_lt ?_
    simp only [witnessRadialChronicEmb, of_decide_eq_false hi, ↓reduceIte, inner_embedVec2]
    split_ifs <;> norm_num

end UnifiedOptimization

end Papers.arxiv_2102_02446
