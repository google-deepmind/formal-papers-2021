module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bendokat, Ralf Zimmermann,
   "Efficient Quasi-Geodesics on the Stiefel Manifold", arXiv:2105.07017,
   https://arxiv.org/abs/2105.07017, DOI: https://doi.org/10.1007/978-3-030-80209-7_82. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Lie.Lorentz.PrincipalLog
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import Papers.arxiv_2105_07017.Defs
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3.2: Baker-Campbell-Hausdorff Expansion and 5th-Order C-Block Bound

Formalization of the Baker-Campbell-Hausdorff (BCH) analysis in Section 3.2 of Thomas Bendokat
and Ralf Zimmermann, *Efficient Quasi-Geodesics on the Stiefel Manifold* (`arXiv:2105.07017`,
`quasigeodesics_arxiv.tex`), under standard Lean axioms.

* `comm`, `anticomm`, `bchOrder4`, `bchOrder4_toBlocks₂₂`, `bchOrder4_toBlocks₂₂_c1`,
  `norm_bchOrder4_toBlocks₂₂_c1_le`: exact 4th-order block formula for $C(c)$ and the
  $\frac{7}{216}\delta^5$ bound at $c_1 = -\frac{1}{6} b a b^T$.
* `l2_opNorm_fromBlocks_offDiag`, `l2_opNorm_fromBlocks_diag`, `l2_opNorm_toBlocks₂₂_le`,
  `l2_opNorm_exp_skewAdjoint_le_one`, `l2_opNorm_exp_sub_one_le`, `l2_opNorm_log_exp_mul_exp_le`:
  Euclidean 2-norm estimates for skew-symmetric block matrices, exponentials, and logarithms.
* `adOp`, `psiOp`, `psiAd`, `hasDerivAt_exp_comp`, `bch_remainder_bound`: Duhamel's formula,
  Neumann inversion, and 4-step Picard bound $\|\log(\exp x \exp y) - \mathrm{bch}_4(x, y)\|_2
  \le \delta^5 / (1 - \delta)$.
* `norm_shortQG_C_block_le`, `exists_bch_bound_nontrivial`: main Section 3.2 bound
  $\|C(c_1)\|_2 \le (\frac{7}{216} + \frac{1}{1-\delta})\delta^5$ and explicit $p = 2$ witness.
-/

public section
namespace Papers.arxiv_2105_07017
open Matrix Filter Topology MeasureTheory PaperLib
open scoped Matrix.Norms.L2Operator ContDiff

/-! ### 1. Exact 4th-Order Algebraic BCH Formula -/
/-- Matrix commutator $[X, Y] = X Y - Y X$. -/
def comm {m : Type*} [Fintype m] (X Y : Matrix m m ℝ) : Matrix m m ℝ := X * Y - Y * X
/-- Definitional expansion of `comm`. -/
theorem comm_def {m : Type*} [Fintype m] (X Y : Matrix m m ℝ) : comm X Y = X * Y - Y * X := by rfl

/-- Matrix anti-commutator $\{X, Y\} = X Y + Y X$. -/
def anticomm {m : Type*} [Fintype m] (X Y : Matrix m m ℝ) : Matrix m m ℝ := X * Y + Y * X
/-- Definitional expansion of `anticomm`. -/
theorem anticomm_def {m : Type*} [Fintype m] (X Y : Matrix m m ℝ) :
    anticomm X Y = X * Y + Y * X := by rfl

/-- The 4th-order Dynkin-Baker-Campbell-Hausdorff polynomial:
$$x + y + \tfrac{1}{2}[x, y] + \tfrac{1}{12}[x, [x, y]] - \tfrac{1}{12}[y, [x, y]]
  - \tfrac{1}{24}[y, [x, [x, y]]].$$ -/
noncomputable def bchOrder4 {m : Type*} [Fintype m] (x y : Matrix m m ℝ) : Matrix m m ℝ :=
  x + y + (1 / 2 : ℝ) • comm x y + (1 / 12 : ℝ) • comm x (comm x y) -
    (1 / 12 : ℝ) • comm y (comm x y) - (1 / 24 : ℝ) • comm y (comm x (comm x y))
/-- Definitional expansion of `bchOrder4`. -/
theorem bchOrder4_def {m : Type*} [Fintype m] (x y : Matrix m m ℝ) :
    bchOrder4 x y =
      x + y + (1 / 2 : ℝ) • comm x y + (1 / 12 : ℝ) • comm x (comm x y) -
        (1 / 12 : ℝ) • comm y (comm x y) - (1 / 24 : ℝ) • comm y (comm x (comm x y)) := by rfl
section Part1Helpers
variable {m n m₁ m₂ n₁ n₂ : Type*}
private theorem comm_self_zero [Fintype m] (X : Matrix m m ℝ) : comm X X = 0 := sub_self _
private theorem comm_antisymm [Fintype m] (X Y : Matrix m m ℝ) : comm X Y = -comm Y X := by
  rw [comm_def, comm_def, neg_sub]
private theorem comm_add_left [Fintype m] (X₁ X₂ Y : Matrix m m ℝ) :
    comm (X₁ + X₂) Y = comm X₁ Y + comm X₂ Y := by
  simp only [comm_def, Matrix.add_mul, Matrix.mul_add]; abel
private theorem comm_add_right [Fintype m] (X Y₁ Y₂ : Matrix m m ℝ) :
    comm X (Y₁ + Y₂) = comm X Y₁ + comm X Y₂ := by
  simp only [comm_def, Matrix.add_mul, Matrix.mul_add]; abel
private theorem comm_sub_left [Fintype m] (X₁ X₂ Y : Matrix m m ℝ) :
    comm (X₁ - X₂) Y = comm X₁ Y - comm X₂ Y := by
  simp only [comm_def, Matrix.sub_mul, Matrix.mul_sub]; abel
private theorem comm_sub_right [Fintype m] (X Y₁ Y₂ : Matrix m m ℝ) :
    comm X (Y₁ - Y₂) = comm X Y₁ - comm X Y₂ := by
  simp only [comm_def, Matrix.sub_mul, Matrix.mul_sub]; abel
private theorem comm_smul_left [Fintype m] (r : ℝ) (X Y : Matrix m m ℝ) :
    comm (r • X) Y = r • comm X Y := by
  simp only [comm_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
private theorem comm_smul_right [Fintype m] (r : ℝ) (X Y : Matrix m m ℝ) :
    comm X (r • Y) = r • comm X Y := by
  simp only [comm_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
private theorem anticomm_smul_right [Fintype m] (r : ℝ) (X Y : Matrix m m ℝ) :
    anticomm X (r • Y) = r • anticomm X Y := by
  simp only [anticomm_def, Matrix.smul_mul, Matrix.mul_smul, smul_add]
private theorem comm_jacobi_xy [Fintype m] (x y : Matrix m m ℝ) :
    comm x (comm y (comm x y)) = comm y (comm x (comm x y)) := by
  simp only [comm_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
private theorem norm_comm_le [Fintype m] [DecidableEq m] (X Y : Matrix m m ℝ) :
    ‖comm X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  rw [comm_def]; linarith [(norm_sub_le (X * Y) (Y * X)).trans
    (add_le_add (Matrix.l2_opNorm_mul X Y) (Matrix.l2_opNorm_mul Y X))]
private theorem norm_anticomm_le [Fintype m] [DecidableEq m] (X Y : Matrix m m ℝ) :
    ‖anticomm X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  rw [anticomm_def]; linarith [(norm_add_le (X * Y) (Y * X)).trans
    (add_le_add (Matrix.l2_opNorm_mul X Y) (Matrix.l2_opNorm_mul Y X))]
private theorem norm_mul3_le [Fintype m] [DecidableEq m] {A B C : Matrix m m ℝ} {a b c : ℝ}
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ c) : ‖A * B * C‖ ≤ a * b * c :=
  (Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul hA hB (norm_nonneg _) (le_trans (norm_nonneg _) hA))) hC (norm_nonneg _)
    (mul_nonneg (le_trans (norm_nonneg _) hA) (le_trans (norm_nonneg _) hB))
private theorem norm_smul_comm_le [Fintype m] [DecidableEq m] {c a b : ℝ} (hc : 0 ≤ c)
    {X Y : Matrix m m ℝ} (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ b) : ‖c • comm X Y‖ ≤ 2 * c * a * b := by
  rw [norm_smul, Real.norm_of_nonneg hc]
  nlinarith [norm_comm_le X Y, mul_le_mul hX hY (norm_nonneg _) (le_trans (norm_nonneg _) hX)]
private theorem norm_smul_comm_comm_le [Fintype m] [DecidableEq m] {c a b d : ℝ} (hc : 0 ≤ c)
    {X Y Z : Matrix m m ℝ} (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ b) (hZ : ‖Z‖ ≤ d) :
    ‖c • comm X (comm Y Z)‖ ≤ 4 * c * a * b * d := by
  have hYZ : ‖comm Y Z‖ ≤ 2 * b * d := by
    linarith [norm_comm_le Y Z, mul_le_mul hY hZ (norm_nonneg _) (le_trans (norm_nonneg _) hY)]
  linarith [norm_smul_comm_le hc hX hYZ]
private theorem norm_add4_le {E : Type*} [SeminormedAddCommGroup E] {a b c d : E} {A B C D : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ D) :
    ‖a + b + c + d‖ ≤ A + B + C + D := by
  linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
private theorem l2_opNorm_transpose [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]; exact Matrix.l2_opNorm_conjTranspose A
private theorem fromBlocks_sub' (A₁ A₂ : Matrix m₁ n₁ ℝ) (B₁ B₂ : Matrix m₁ n₂ ℝ)
    (C₁ C₂ : Matrix m₂ n₁ ℝ) (D₁ D₂ : Matrix m₂ n₂ ℝ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]; simp only [sub_eq_add_neg]
private theorem toBlocks₂₂_add' (M N : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ) :
    (M + N).toBlocks₂₂ = M.toBlocks₂₂ + N.toBlocks₂₂ := by ext i j; simp [Matrix.toBlocks₂₂]
private theorem toBlocks₂₂_sub' (M N : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ) :
    (M - N).toBlocks₂₂ = M.toBlocks₂₂ - N.toBlocks₂₂ := by ext i j; simp [Matrix.toBlocks₂₂]
private theorem toBlocks₂₂_smul' (r : ℝ) (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ) :
    (r • M).toBlocks₂₂ = r • M.toBlocks₂₂ := by ext i j; simp [Matrix.toBlocks₂₂]
end Part1Helpers

/-- Exact 4th-order algebraic BCH formula for the lower-right $(2,2)$-block $C(c)$ of
`bchOrder4 x y`, where $x = \begin{pmatrix} 0 & -b^T \\ b & 0 \end{pmatrix}$ and
$y = \begin{pmatrix} a & 0 \\ 0 & c \end{pmatrix}$ (Section 3.2). -/
theorem bchOrder4_toBlocks₂₂ {p : ℕ} (a c b : Matrix (Fin p) (Fin p) ℝ) :
    let x : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks 0 (-bᵀ) b 0
    let y : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks a 0 0 c
    (bchOrder4 x y).toBlocks₂₂ =
      c + (1 / 12 : ℝ) • ((2 : ℝ) • (b * a * bᵀ) - anticomm (b * bᵀ) c) -
        (1 / 24 : ℝ) • ((2 : ℝ) • comm c (b * a * bᵀ) - comm c (anticomm (b * bᵀ) c)) := by
  intro x y
  have hxy : comm x y = Matrix.fromBlocks 0 (a * bᵀ - bᵀ * c) (b * a - c * b) 0 := by
    simp only [comm_def, x, y, Matrix.fromBlocks_multiply, fromBlocks_sub']
    simp [sub_eq_add_neg, add_comm]
  have hxxy : comm x (comm x y) =
      Matrix.fromBlocks (-bᵀ * (b * a - c * b) - (a * bᵀ - bᵀ * c) * b) 0 0
        (b * (a * bᵀ - bᵀ * c) + (b * a - c * b) * bᵀ) := by
    rw [comm_def, hxy]; simp only [x, Matrix.fromBlocks_multiply, fromBlocks_sub']
    simp [sub_eq_add_neg]
  have hxxy₂₂ : (comm x (comm x y)).toBlocks₂₂ =
      (2 : ℝ) • (b * a * bᵀ) - anticomm (b * bᵀ) c := by
    rw [hxxy, Matrix.toBlocks_fromBlocks₂₂, anticomm_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; rw [two_smul]; abel
  have hyxy₂₂ : (comm y (comm x y)).toBlocks₂₂ = 0 := by
    rw [comm_def, hxy]; simp [y, Matrix.fromBlocks_multiply, fromBlocks_sub']
  have hyxxy₂₂ : (comm y (comm x (comm x y))).toBlocks₂₂ =
      (2 : ℝ) • comm c (b * a * bᵀ) - comm c (anticomm (b * bᵀ) c) := by
    have hblk : (comm y (comm x (comm x y))).toBlocks₂₂ =
        comm c (comm x (comm x y)).toBlocks₂₂ := by
      rw [comm_def, hxxy]; simp [y, Matrix.fromBlocks_multiply, fromBlocks_sub', comm_def]
    rw [hblk, hxxy₂₂, comm_sub_right, comm_smul_right]
  rw [bchOrder4_def]; simp only [toBlocks₂₂_add', toBlocks₂₂_sub', toBlocks₂₂_smul']
  rw [hyxy₂₂, hxxy₂₂, hyxxy₂₂, hxy]
  simp only [x, y, Matrix.toBlocks_fromBlocks₂₂, smul_zero, sub_zero, add_zero, zero_add]

/-- Simplification of the 4th-order $(2,2)$-block formula when $c = c_1 = -\frac{1}{6} b a b^T$
(Section 3.2). -/
theorem bchOrder4_toBlocks₂₂_c1 {p : ℕ} (a b : Matrix (Fin p) (Fin p) ℝ) :
    let c₁ : Matrix (Fin p) (Fin p) ℝ := -((1 : ℝ) / 6) • (b * a * bᵀ)
    let x : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks 0 (-bᵀ) b 0
    let y : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks a 0 0 c₁
    (bchOrder4 x y).toBlocks₂₂ =
      (1 / 72 : ℝ) • anticomm (b * bᵀ) (b * a * bᵀ) +
        (1 / 24 : ℝ) • comm c₁ (anticomm (b * bᵀ) c₁) := by
  intro c₁ x y; rw [bchOrder4_toBlocks₂₂ a c₁ b]
  have hcancel : c₁ + (1 / 12 : ℝ) • ((2 : ℝ) • (b * a * bᵀ)) = 0 := by
    dsimp only [c₁]; rw [smul_smul, ← add_smul]; norm_num
  have hcomm0 : comm c₁ (b * a * bᵀ) = 0 := by
    dsimp only [c₁]; rw [comm_smul_left, comm_self_zero, smul_zero]
  have hanti : -((1 / 12 : ℝ) • anticomm (b * bᵀ) c₁) =
      (1 / 72 : ℝ) • anticomm (b * bᵀ) (b * a * bᵀ) := by
    dsimp only [c₁]; rw [anticomm_smul_right, smul_smul, ← neg_smul]; congr 1; norm_num
  rw [smul_sub, ← add_sub_assoc, hcancel, zero_sub, hanti, hcomm0, smul_zero, zero_sub,
    smul_neg, sub_neg_eq_add]
private theorem log_sqrt_two_lt : Real.log (Real.sqrt 2) < 35 / 100 := by
  rw [Real.log_sqrt (by norm_num)]; linarith [Real.log_two_lt_d9]

/-- Norm bound on the 4th-order $(2,2)$-block for $c_1 = -\frac{1}{6} b a b^T$:
$\|(\mathrm{bch}_4(x, y))_{22}\|_2 \le \frac{7}{216} \delta^5$ for
$\delta = \max(\|a\|_2, \|b\|_2) \le \ln \sqrt{2}$. -/
theorem norm_bchOrder4_toBlocks₂₂_c1_le {p : ℕ} (a b : Matrix (Fin p) (Fin p) ℝ)
    (hδ : max ‖a‖ ‖b‖ ≤ Real.log (Real.sqrt 2)) :
    let δ : ℝ := max ‖a‖ ‖b‖
    let c₁ : Matrix (Fin p) (Fin p) ℝ := -((1 : ℝ) / 6) • (b * a * bᵀ)
    let x : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks 0 (-bᵀ) b 0
    let y : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks a 0 0 c₁
    ‖(bchOrder4 x y).toBlocks₂₂‖ ≤ (7 / 216 : ℝ) * δ ^ 5 := by
  intro δ c₁ x y; rw [bchOrder4_toBlocks₂₂_c1 a b]
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg a) (le_max_left _ _)
  have hδ1 : δ ≤ 1 := by linarith [log_sqrt_two_lt]
  have ha : ‖a‖ ≤ δ := le_max_left _ _; have hb : ‖b‖ ≤ δ := le_max_right _ _
  have hbt : ‖bᵀ‖ ≤ δ := by rw [l2_opNorm_transpose]; exact hb
  have hbbt : ‖b * bᵀ‖ ≤ δ ^ 2 := by
    have := (Matrix.l2_opNorm_mul b bᵀ).trans (mul_le_mul hb hbt (norm_nonneg _) hδ0); nlinarith
  have hbabt : ‖b * a * bᵀ‖ ≤ δ ^ 3 := by nlinarith [norm_mul3_le hb ha hbt]
  have hc₁ : ‖c₁‖ ≤ (1 / 6 : ℝ) * δ ^ 3 := by
    dsimp only [c₁]; rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]; linarith
  have ht1 : ‖(1 / 72 : ℝ) • anticomm (b * bᵀ) (b * a * bᵀ)‖ ≤ (6 / 216 : ℝ) * δ ^ 5 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_anticomm_le (b * bᵀ) (b * a * bᵀ),
      mul_le_mul hbbt hbabt (norm_nonneg _) (sq_nonneg δ)]
  have ht2 : ‖(1 / 24 : ℝ) • comm c₁ (anticomm (b * bᵀ) c₁)‖ ≤ (1 / 216 : ℝ) * δ ^ 5 := by
    have hanti : ‖anticomm (b * bᵀ) c₁‖ ≤ (1 / 3 : ℝ) * δ ^ 5 := by
      nlinarith [norm_anticomm_le (b * bᵀ) c₁, mul_le_mul hbbt hc₁ (norm_nonneg _) (sq_nonneg δ)]
    have hcomm := norm_smul_comm_le (by norm_num : (0 : ℝ) ≤ 1 / 24) hc₁ hanti
    have hpow : δ ^ 8 ≤ δ ^ 5 := (le_of_eq (by ring)).trans <|
      (mul_le_mul_of_nonneg_left (show δ ^ 3 ≤ 1 by nlinarith [sq_nonneg δ])
        (by positivity)).trans_eq (mul_one _)
    linarith
  linarith [norm_add_le ((1 / 72 : ℝ) • anticomm (b * bᵀ) (b * a * bᵀ))
    ((1 / 24 : ℝ) • comm c₁ (anticomm (b * bᵀ) c₁))]

/-! ### 2. 2-Norm Properties, Block Norms, Matrix Logarithm, and Spectral Bound -/
section Part2Helpers
variable {m m₁ m₂ : Type*}
private abbrev toEuc {n : Type*} (v : n → ℝ) : EuclideanSpace ℝ n := WithLp.toLp 2 v
private abbrev vecL {n₁ n₂ : Type*} (v : EuclideanSpace ℝ (n₁ ⊕ n₂)) : EuclideanSpace ℝ n₁ :=
  toEuc fun i ↦ v (Sum.inl i)
private abbrev vecR {n₁ n₂ : Type*} (v : EuclideanSpace ℝ (n₁ ⊕ n₂)) : EuclideanSpace ℝ n₂ :=
  toEuc fun j ↦ v (Sum.inr j)
private theorem sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith
private theorem euclidean_sum_norm_sq [Fintype m₁] [Fintype m₂] (v : EuclideanSpace ℝ (m₁ ⊕ m₂)) :
    ‖v‖ ^ 2 = ‖vecL v‖ ^ 2 + ‖vecR v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
private theorem norm_toEuclideanCLM_le_of_sq [Fintype m] [DecidableEq m] (M : Matrix m m ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : EuclideanSpace ℝ m,
      ‖toEuc (M *ᵥ v)‖ ^ 2 ≤ (C * ‖v‖) ^ 2) : ‖M‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) M v = toEuc (M *ᵥ v) by
    ext i; simp [Matrix.ofLp_toEuclideanCLM]]
  nlinarith [h v, norm_nonneg (toEuc (M *ᵥ v)), mul_nonneg hC (norm_nonneg v)]
private theorem l2_opNorm_orthogonal_le_one [Fintype m] [DecidableEq m] {Q : Matrix m m ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) : ‖Q‖ ≤ 1 := by
  have h2 : ‖Q‖ * ‖Q‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self Q, Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.mem_orthogonalGroup_iff' m ℝ).1 hQ]; exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg Q]
private theorem smul_mem_skewAdjoint {X : Matrix m m ℝ}
    (hX : X ∈ skewAdjoint (Matrix m m ℝ)) (s : ℝ) : s • X ∈ skewAdjoint (Matrix m m ℝ) := by
  rw [mem_skewAdjoint_real_iff, Matrix.transpose_smul, mem_skewAdjoint_real_iff.1 hX, smul_neg]
private theorem l2_opNorm_block_le {p : ℕ} (M : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v : EuclideanSpace ℝ (Fin p ⊕ Fin p),
      ‖vecL (toEuc (M *ᵥ v))‖ ^ 2 + ‖vecR (toEuc (M *ᵥ v))‖ ^ 2 ≤
        C ^ 2 * (‖vecL v‖ ^ 2 + ‖vecR v‖ ^ 2)) : ‖M‖ ≤ C :=
  norm_toEuclideanCLM_le_of_sq M hC fun v ↦ by
    rw [euclidean_sum_norm_sq, mul_pow, euclidean_sum_norm_sq v]; exact h v
end Part2Helpers

/-- The Euclidean 2-norm of an off-diagonal skew block matrix
$\begin{pmatrix} 0 & -b^T \\ b & 0 \end{pmatrix}$ is at most $\|b\|_2$. -/
theorem l2_opNorm_fromBlocks_offDiag {p : ℕ} (b : Matrix (Fin p) (Fin p) ℝ) :
    ‖Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) (-bᵀ) b 0‖ ≤ ‖b‖ := by
  refine l2_opNorm_block_le _ (norm_nonneg b) fun v ↦ ?_
  rw [show vecL (toEuc (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) (-bᵀ) b 0 *ᵥ v)) =
      toEuc ((-bᵀ) *ᵥ vecR v) by ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type],
    show vecR (toEuc (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) (-bᵀ) b 0 *ᵥ v)) =
      toEuc (b *ᵥ vecL v) by ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]]
  have h1 := sq_le_sq_of_nonneg (norm_nonneg _)
    (by simpa [l2_opNorm_transpose] using Matrix.l2_opNorm_mulVec (-bᵀ) (vecR v))
  have h2 := sq_le_sq_of_nonneg (norm_nonneg _)
    (by simpa using Matrix.l2_opNorm_mulVec b (vecL v))
  rw [mul_pow] at h1 h2; linarith

/-- The Euclidean 2-norm of a block-diagonal matrix $\begin{pmatrix} a & 0 \\ 0 & c \end{pmatrix}$
is at most $\max(\|a\|_2, \|c\|_2)$. -/
theorem l2_opNorm_fromBlocks_diag {p : ℕ} (a c : Matrix (Fin p) (Fin p) ℝ) :
    ‖Matrix.fromBlocks a (0 : Matrix (Fin p) (Fin p) ℝ) 0 c‖ ≤ max ‖a‖ ‖c‖ := by
  refine l2_opNorm_block_le _ (le_trans (norm_nonneg a) (le_max_left _ _)) fun v ↦ ?_
  rw [show vecL (toEuc (Matrix.fromBlocks a (0 : Matrix (Fin p) (Fin p) ℝ) 0 c *ᵥ v)) =
      toEuc (a *ᵥ vecL v) by ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type],
    show vecR (toEuc (Matrix.fromBlocks a (0 : Matrix (Fin p) (Fin p) ℝ) 0 c *ᵥ v)) =
      toEuc (c *ᵥ vecR v) by ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]]
  have h1 := sq_le_sq_of_nonneg (norm_nonneg _) <| le_trans
    (by simpa using Matrix.l2_opNorm_mulVec a (vecL v) : ‖toEuc (a *ᵥ vecL v)‖ ≤ ‖a‖ * ‖vecL v‖)
    (mul_le_mul_of_nonneg_right (le_max_left ‖a‖ ‖c‖) (norm_nonneg _))
  have h2 := sq_le_sq_of_nonneg (norm_nonneg _) <| le_trans
    (by simpa using Matrix.l2_opNorm_mulVec c (vecR v) : ‖toEuc (c *ᵥ vecR v)‖ ≤ ‖c‖ * ‖vecR v‖)
    (mul_le_mul_of_nonneg_right (le_max_right ‖a‖ ‖c‖) (norm_nonneg _))
  rw [mul_pow] at h1 h2; linarith

/-- The Euclidean 2-norm of the lower-right block `M.toBlocks₂₂` is bounded by `‖M‖`. -/
theorem l2_opNorm_toBlocks₂₂_le {p : ℕ}
    (M : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) : ‖M.toBlocks₂₂‖ ≤ ‖M‖ := by
  refine norm_toEuclideanCLM_le_of_sq _ (norm_nonneg M) fun w ↦ ?_
  let v : EuclideanSpace ℝ (Fin p ⊕ Fin p) := toEuc (Sum.elim 0 w)
  have hv : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [euclidean_sum_norm_sq, show vecL v = 0 by ext i; simp [v],
      show vecR v = w by ext i; simp [v]]; simp
  have hbound := sq_le_sq_of_nonneg (norm_nonneg _)
    (by simpa using Matrix.l2_opNorm_mulVec M v : ‖toEuc (M *ᵥ v)‖ ≤ ‖M‖ * ‖v‖)
  have hsq : ‖toEuc (M.toBlocks₂₂ *ᵥ w)‖ ^ 2 ≤ ‖toEuc (M *ᵥ v)‖ ^ 2 := by
    rw [euclidean_sum_norm_sq, show vecR (toEuc (M *ᵥ v)) = toEuc (M.toBlocks₂₂ *ᵥ w) by
      ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v, Matrix.toBlocks₂₂]]
    linarith [sq_nonneg ‖vecL (toEuc (M *ᵥ v))‖]
  rw [mul_pow, hv] at hbound; rw [mul_pow]; exact hsq.trans hbound

/-- Every real skew-symmetric matrix has orthogonal exponential, hence 2-norm at most $1$. -/
theorem l2_opNorm_exp_skewAdjoint_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℝ} (hX : X ∈ skewAdjoint (Matrix m m ℝ)) : ‖NormedSpace.exp X‖ ≤ 1 :=
  l2_opNorm_orthogonal_le_one (exp_skewAdjoint_mem_orthogonalGroup hX)

/-- For every real skew-symmetric matrix $X$, $\|\exp(X) - I\|_2 \le \|X\|_2$. -/
theorem l2_opNorm_exp_sub_one_le {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℝ} (hX : X ∈ skewAdjoint (Matrix m m ℝ)) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  have hftc : ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • X) * X = NormedSpace.exp X - 1 := by
    simpa [one_smul, zero_smul, NormedSpace.exp_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_exp_smul_mat X s)
        (((contDiff_exp_smul X).continuous.mul continuous_const).intervalIntegrable 0 1)
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖X‖) fun s _ ↦
    (Matrix.l2_opNorm_mul _ _).trans <| by
      simpa using mul_le_mul_of_nonneg_right
        (l2_opNorm_exp_skewAdjoint_le_one (smul_mem_skewAdjoint hX s)) (norm_nonneg X)).trans_eq
    (by simp)
section LogHelpers
variable {m : Type*} [Fintype m] [DecidableEq m]
private theorem l2_opNorm_exp_mul_exp_sub_one_le {x y : Matrix m m ℝ}
    (hx : x ∈ skewAdjoint (Matrix m m ℝ)) (hy : y ∈ skewAdjoint (Matrix m m ℝ)) {s : ℝ}
    (hs : 0 ≤ s) : ‖NormedSpace.exp x * NormedSpace.exp (s • y) - 1‖ ≤ ‖x‖ + s * ‖y‖ := by
  have hsy := smul_mem_skewAdjoint hy s
  rw [show NormedSpace.exp x * NormedSpace.exp (s • y) - 1 =
      (NormedSpace.exp x - 1) * NormedSpace.exp (s • y) + (NormedSpace.exp (s • y) - 1) by
      noncomm_ring]
  have h1 := (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul (NormedSpace.exp x - 1)
    (NormedSpace.exp (s • y))) (l2_opNorm_exp_sub_one_le hsy))
  have h2 := mul_le_mul (l2_opNorm_exp_sub_one_le hx) (l2_opNorm_exp_skewAdjoint_le_one hsy)
    (norm_nonneg _) (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg hs] at h1; linarith
private theorem log_analyticOnNhd_ball :
    let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
    AnalyticOnNhd ℝ (NormedSpace.log : Matrix m m ℝ → Matrix m m ℝ) (Metric.ball 1 1) := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ)
  have h := (NormedSpace.log_hasFPowerSeriesOnBall ℝ (Matrix m m ℝ)).analyticOnNhd
  rwa [show Metric.eball (1 : Matrix m m ℝ) 1 = Metric.ball 1 1 by
    ext M; simp [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_one]] at h
private theorem l2_opNorm_log_le {A : Matrix m m ℝ} (hA : ‖A - 1‖ < 1) :
    ‖NormedSpace.log A‖ ≤ -Real.log (1 - ‖A - 1‖) := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ)
  rw [NormedSpace.log_eq_tsum (𝕂 := ℝ)]
  have hsum_zero : HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else ‖A - 1‖ ^ n / (n : ℝ))
      (-Real.log (1 - ‖A - 1‖)) := by
    rw [← hasSum_nat_add_iff' 1]; simpa [Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg (norm_nonneg _)])
  have hterm : ∀ n : ℕ, ‖((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • (A - 1) ^ n‖ ≤
      if n = 0 then (0 : ℝ) else ‖A - 1‖ ^ n / (n : ℝ) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast,
        one_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.pos_of_ne_zero hn)) (by positivity)
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_zero.summable
  exact (norm_tsum_le_tsum_norm hsn).trans
    ((hsn.tsum_le_tsum hterm hsum_zero.summable).trans hsum_zero.tsum_eq.le)
private theorem neg_log_one_sub_lt_pi {r : ℝ} (hr : r ≤ 7 / 10) :
    -Real.log (1 - r) < Real.pi := by
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 10) (by linarith : 3 / 10 ≤ 1 - r)
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp : (10 / 3 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; nlinarith
  have hlog2 : -Real.log (3 / 10 : ℝ) < 2 := by
    rw [show -Real.log (3 / 10 : ℝ) = Real.log (10 / 3 : ℝ) by rw [← Real.log_inv]; norm_num]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).2 hexp
  linarith [Real.pi_gt_three]
private theorem l2_opNorm_map_ofReal_mulVec (X : Matrix m m ℝ) (w : EuclideanSpace ℂ m) :
    ‖(WithLp.toLp 2 ((X.map Complex.ofReal) *ᵥ w) : EuclideanSpace ℂ m)‖ ≤ ‖X‖ * ‖w‖ := by
  let re : EuclideanSpace ℂ m → EuclideanSpace ℝ m := fun z ↦ toEuc fun i ↦ (z i).re
  let im : EuclideanSpace ℂ m → EuclideanSpace ℝ m := fun z ↦ toEuc fun i ↦ (z i).im
  have hnsq : ∀ z : EuclideanSpace ℂ m, ‖z‖ ^ 2 = ‖re z‖ ^ 2 + ‖im z‖ ^ 2 := fun z ↦ by
    simp only [EuclideanSpace.norm_sq_eq, re, im, Real.norm_eq_abs, sq_abs,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have h1 := sq_le_sq_of_nonneg (norm_nonneg _)
    (by simpa using Matrix.l2_opNorm_mulVec X (re w) : ‖toEuc (X *ᵥ re w)‖ ≤ ‖X‖ * ‖re w‖)
  have h2 := sq_le_sq_of_nonneg (norm_nonneg _)
    (by simpa using Matrix.l2_opNorm_mulVec X (im w) : ‖toEuc (X *ᵥ im w)‖ ≤ ‖X‖ * ‖im w‖)
  have hL : ‖(WithLp.toLp 2 ((X.map Complex.ofReal) *ᵥ w) : EuclideanSpace ℂ m)‖ ^ 2 =
      ‖toEuc (X *ᵥ re w)‖ ^ 2 + ‖toEuc (X *ᵥ im w)‖ ^ 2 := by
    rw [hnsq, show re (WithLp.toLp 2 ((X.map Complex.ofReal) *ᵥ w)) = toEuc (X *ᵥ re w) by
        ext i; simp [re, Matrix.mulVec, dotProduct],
      show im (WithLp.toLp 2 ((X.map Complex.ofReal) *ᵥ w)) = toEuc (X *ᵥ im w) by
        ext i; simp [im, Matrix.mulVec, dotProduct]]
  rw [mul_pow] at h1 h2
  nlinarith [show ‖(WithLp.toLp 2 ((X.map Complex.ofReal) *ᵥ w) : EuclideanSpace ℂ m)‖ ^ 2 ≤
      (‖X‖ * ‖w‖) ^ 2 by rw [mul_pow, hnsq w, hL]; linarith,
    norm_nonneg (WithLp.toLp 2 ((X.map Complex.ofReal) *ᵥ w) : EuclideanSpace ℂ m),
    mul_nonneg (norm_nonneg X) (norm_nonneg w)]
private theorem principalRealMatrixLog_exp_of_l2_opNorm_lt_pi {X : Matrix m m ℝ}
    (hX : ‖X‖ < Real.pi) : LieAlgebra.principalRealMatrixLog (NormedSpace.exp X) = X := by
  refine LieAlgebra.principalRealMatrixLog_exp_of_eigenvalue_im fun μ hμ ↦ ?_
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
  let w : EuclideanSpace ℂ m := WithLp.toLp 2 v
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ hv_ne (by
    ext i; exact congr_fun (congr_arg WithLp.ofLp h) i)
  have hbound := l2_opNorm_map_ofReal_mulVec X w
  rw [show (WithLp.toLp 2 ((X.map Complex.ofReal) *ᵥ w) : EuclideanSpace ℂ m) = μ • w by
    ext i; simpa [w] using congr_fun (Module.End.mem_eigenspace_iff.mp hv_mem) i,
    norm_smul] at hbound
  have habs := (Complex.abs_im_le_norm μ).trans_lt
    ((le_of_mul_le_mul_right hbound hw_pos).trans_lt hX)
  exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
end LogHelpers

/-- Analytic inversion of `NormedSpace.log` on the open unit 2-norm ball around `1`:
for every real matrix $A$ with $\|A - I\|_2 < 1$, $\exp(\log A) = A$. -/
theorem exp_log_of_l2_opNorm_sub_one_lt_one {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : ‖A - 1‖ < 1) : NormedSpace.exp (NormedSpace.log A) = A := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ)
  have hcomp := ((NormedSpace.contDiff_exp (𝕂 := ℝ) (A := Matrix m m ℝ)
    (k := ω)).analyticOnNhd).comp (log_analyticOnNhd_ball (m := m)) (fun _ _ ↦ Set.mem_univ _)
  exact (hcomp.eqOn_of_preconnected_of_eventuallyEq
    ((ContinuousLinearMap.id ℝ (Matrix m m ℝ)).analyticOnNhd _)
    (convex_ball (1 : Matrix m m ℝ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one)
    (NormedSpace.eventually_exp_log (Matrix m m ℝ)))
    (by simpa [Metric.mem_ball, dist_eq_norm] using hA)

/-- On the 2-norm ball $\|A - I\|_2 \le 7/10$, `LieAlgebra.principalRealMatrixLog` agrees with
`NormedSpace.log`. -/
theorem principalRealMatrixLog_eq_log_of_l2_opNorm_sub_one_le {m : Type*} [Fintype m]
    [DecidableEq m] {A : Matrix m m ℝ} (hA : ‖A - 1‖ ≤ 7 / 10) :
    LieAlgebra.principalRealMatrixLog A = NormedSpace.log A := by
  have hAlt : ‖A - 1‖ < 1 := by linarith
  conv_lhs => rw [← exp_log_of_l2_opNorm_sub_one_lt_one hAlt]
  exact principalRealMatrixLog_exp_of_l2_opNorm_lt_pi
    ((l2_opNorm_log_le hAlt).trans_lt (neg_log_one_sub_lt_pi hA))

/-- The logarithm of an orthogonal matrix with $\|A - I\|_2 \le 7/10$ is skew-symmetric. -/
theorem log_mem_skewAdjoint_of_orthogonal {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA_orth : A ∈ Matrix.orthogonalGroup m ℝ) (hA : ‖A - 1‖ ≤ 7 / 10) :
    NormedSpace.log A ∈ skewAdjoint (Matrix m m ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ)
  have hAlt : ‖A - 1‖ < 1 := by linarith
  have hAt_lt : ‖Aᵀ - 1‖ < 1 := by
    rw [show Aᵀ - 1 = (A - 1)ᵀ by simp, l2_opNorm_transpose]; linarith
  have hlog_lt := (l2_opNorm_log_le hAlt).trans_lt (neg_log_one_sub_lt_pi hA)
  have hexp_eq : NormedSpace.exp (-(NormedSpace.log A)) =
      NormedSpace.exp ((NormedSpace.log A)ᵀ) := by
    have hmul : NormedSpace.exp (-(NormedSpace.log A)) *
        NormedSpace.exp (NormedSpace.log A) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
        NormedSpace.exp_zero]
    have hstar : (NormedSpace.log A)ᵀ = NormedSpace.log (Aᵀ) := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using NormedSpace.star_log A
    calc NormedSpace.exp (-(NormedSpace.log A))
        = NormedSpace.exp (-(NormedSpace.log A)) * (A * Aᵀ) := by
          rw [(Matrix.mem_orthogonalGroup_iff m ℝ).1 hA_orth, Matrix.mul_one]
      _ = (NormedSpace.exp (-(NormedSpace.log A)) *
            NormedSpace.exp (NormedSpace.log A)) * Aᵀ := by
          rw [← Matrix.mul_assoc, exp_log_of_l2_opNorm_sub_one_lt_one hAlt]
      _ = NormedSpace.exp ((NormedSpace.log A)ᵀ) := by
          rw [hmul, Matrix.one_mul, ← exp_log_of_l2_opNorm_sub_one_lt_one hAt_lt, hstar]
  rw [mem_skewAdjoint_real_iff, ← principalRealMatrixLog_exp_of_l2_opNorm_lt_pi
      (by rwa [l2_opNorm_transpose] : ‖(NormedSpace.log A)ᵀ‖ < Real.pi),
    ← hexp_eq, principalRealMatrixLog_exp_of_l2_opNorm_lt_pi (by rwa [norm_neg])]
private theorem exp_map_ofReal_mulVec_eigenvector {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℝ) (w : EuclideanSpace ℂ m) (μ : ℂ)
    (hw : (X.map Complex.ofReal) *ᵥ w = μ • w) :
    ((NormedSpace.exp X).map Complex.ofReal) *ᵥ w = Complex.exp μ • w := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ)
  have hpow : ∀ k : ℕ, ((X ^ k).map Complex.ofReal) *ᵥ w = μ ^ k • w := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, show (1 : Matrix m m ℝ).map Complex.ofReal = 1 by
        ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]]; simp
    | succ k ih => rw [show (X ^ (k + 1)).map Complex.ofReal = X.map Complex.ofReal *
        (X ^ k).map Complex.ofReal by rw [pow_succ']; ext a b; simp [Matrix.mul_apply],
      ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw, smul_smul, pow_succ', mul_comm]
  let φ : Matrix m m ℝ →L[ℝ] (m → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (M.map Complex.ofReal) *ᵥ w
      map_add' := fun M₁ M₂ ↦ by rw [show (M₁ + M₂).map Complex.ofReal =
        M₁.map Complex.ofReal + M₂.map Complex.ofReal by ext i j; simp, Matrix.add_mulVec]
      map_smul' := fun r M ↦ by rw [show (r • M).map Complex.ofReal =
        (r : ℂ) • M.map Complex.ofReal by ext i j; simp, Matrix.smul_mulVec]; rfl }
  have hsum₁ : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * μ ^ k) • (w : m → ℂ))
      (((NormedSpace.exp X).map Complex.ofReal) *ᵥ w) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).map φ φ.continuous).congr_fun fun k ↦ by
      change ((k.factorial : ℂ)⁻¹ * μ ^ k) • (w : m → ℂ) =
        (((k.factorial : ℝ)⁻¹ • X ^ k).map Complex.ofReal) *ᵥ w
      rw [show ((k.factorial : ℝ)⁻¹ • X ^ k).map Complex.ofReal =
        ((k.factorial : ℂ)⁻¹) • (X ^ k).map Complex.ofReal by ext i j; simp,
        Matrix.smul_mulVec, hpow k, smul_smul]
  exact hsum₁.unique <| by
    rw [Complex.exp_eq_exp_ℂ]
    exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).smul_const (w : m → ℂ)).congr_fun
      fun k ↦ by simp [smul_eq_mul]
private theorem norm_cexp_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]; push_cast; ring
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
      Complex.mul_im]
    have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
    rw [mul_pow, sq_abs]; nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq (θ / 2)]
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ : ℂ)) - 1), abs_nonneg (Real.sin (θ / 2))]

/-- Spectral 2-norm bound for the logarithm of a product of skew-symmetric exponentials:
if $X \in \mathfrak{so}(m)$ with $\|X\|_2 < \pi$ and $\|\exp(X) - I\|_2 \le 2 \delta$ for
$0 \le \delta \le \ln \sqrt{2}$, then $\|X\|_2 \le \frac{41}{20} \delta$. -/
theorem l2_opNorm_le_of_skewAdjoint_exp_sub_one {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℝ} (hX : X ∈ skewAdjoint (Matrix m m ℝ)) (hX_lt : ‖X‖ < Real.pi)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.log (Real.sqrt 2))
    (hexp : ‖NormedSpace.exp X - 1‖ ≤ 2 * δ) : ‖X‖ ≤ (41 / 20 : ℝ) * δ := by
  let XC : Matrix m m ℂ := X.map Complex.ofReal; let H : Matrix m m ℂ := Complex.I • XC
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    have hji : X j i = -X i j := by
      simpa [Matrix.transpose_apply] using
        congr_fun (congr_fun (mem_skewAdjoint_real_iff.1 hX) i) j
    simp only [H, XC, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I, hji, Complex.ofReal_neg,
      map_neg, Complex.conj_ofReal]; ring
  let b := hH.eigenvectorBasis; let θ : m → ℝ := fun j ↦ -hH.eigenvalues j
  have heig : ∀ j : m, XC *ᵥ b j = (Complex.I * (θ j : ℂ)) • (b j : m → ℂ) := fun j ↦ by
    rw [show XC = (-Complex.I) • H by simp [H, smul_smul], Matrix.smul_mulVec,
      show H *ᵥ b j = ((hH.eigenvalues j : ℝ) : ℂ) • (b j : m → ℂ) by
        simpa using hH.mulVec_eigenvectorBasis j, smul_smul]; congr 1; simp [θ]
  have heig_norm : ∀ (j : m) (M : Matrix m m ℝ) (μ : ℂ),
      (M.map Complex.ofReal) *ᵥ b j = μ • (b j : m → ℂ) → ‖μ‖ ≤ ‖M‖ := fun j M μ hM ↦ by
    have h1 := l2_opNorm_map_ofReal_mulVec M (b j)
    rwa [show (WithLp.toLp 2 ((M.map Complex.ofReal) *ᵥ b j) : EuclideanSpace ℂ m) = μ • b j by
      ext i; simpa using congr_fun hM i, norm_smul, b.orthonormal.1 j, mul_one, mul_one] at h1
  have hθ_le : ∀ j : m, |θ j| ≤ (41 / 20 : ℝ) * δ := fun j ↦ by
    have hθ_lt : |θ j| < Real.pi := by
      have h1 := heig_norm j X (Complex.I * (θ j : ℂ)) (heig j)
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.trans_lt hX_lt
    have hsin_le : |Real.sin (θ j / 2)| ≤ δ := by
      have h1 := heig_norm j (NormedSpace.exp X - 1) (Complex.exp (Complex.I * (θ j : ℂ)) - 1) (by
        rw [show (NormedSpace.exp X - 1).map Complex.ofReal = (NormedSpace.exp X).map
            Complex.ofReal - 1 by ext a c; by_cases h : a = c <;> simp [h], Matrix.sub_mulVec,
          Matrix.one_mulVec, exp_map_ofReal_mulVec_eigenvector X (b j) _ (heig j),
          sub_smul, one_smul])
      rw [norm_cexp_I_mul_sub_one] at h1; linarith
    set t : ℝ := |θ j / 2|; have ht0 : 0 ≤ t := abs_nonneg _
    have hθ_eq : |θ j| = 2 * t := by
      dsimp only [t]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    have hsin_t : Real.sin t ≤ δ := by
      rwa [show Real.sin |θ j / 2| = |Real.sin (θ j / 2)| by
        rcases le_total 0 (θ j / 2) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
            (by linarith [abs_of_nonneg h]))]
        · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(θ j / 2))
              (by linarith [abs_of_nonpos h]); rw [Real.sin_neg] at this; linarith)]]
    have ht_le_36 : t ≤ 9 / 25 := by
      by_contra hgt; push Not at hgt
      have := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith, by linarith⟩ hgt
      linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 9 / 25 by norm_num), log_sqrt_two_lt]
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · rw [hθ_eq, ← ht_zero]; linarith
    · have : t ^ 2 ≤ (9 / 25 : ℝ) ^ 2 := by nlinarith
      nlinarith [Real.sin_gt_sub_cube ht_pos]
  refine norm_toEuclideanCLM_le_of_sq X (by positivity) fun v ↦ ?_
  let vC : EuclideanSpace ℂ m := WithLp.toLp 2 (fun i ↦ (v i : ℂ))
  rw [show ‖toEuc (X *ᵥ v)‖ ^ 2 =
      ‖(WithLp.toLp 2 (XC *ᵥ vC) : EuclideanSpace ℂ m)‖ ^ 2 by
      simp only [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show (XC *ᵥ vC) i = ((X *ᵥ v) i : ℂ) by simp [XC, vC, Matrix.mulVec, dotProduct],
          Complex.norm_real],
    mul_pow, show ‖v‖ ^ 2 = ‖vC‖ ^ 2 by
      simp only [EuclideanSpace.norm_sq_eq, vC, Complex.norm_real], ← mul_pow]
  have hexpand : (WithLp.toLp 2 (XC *ᵥ vC) : EuclideanSpace ℂ m) =
      ∑ j : m, (b.repr vC j * (Complex.I * (θ j : ℂ))) • b j := by
    have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) XC vC =
        ∑ j : m, (b.repr vC j * (Complex.I * (θ j : ℂ))) • b j := by
      conv_lhs => rw [← b.sum_repr' vC]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, show Matrix.toEuclideanCLM (𝕜 := ℂ) XC (b j) = (Complex.I * (θ j : ℂ)) • b j
          by ext i; simpa [Matrix.ofLp_toEuclideanCLM] using congr_fun (heig j) i,
          smul_smul, b.repr_apply_apply]
    rw [← hlin]; ext i; simp [Matrix.ofLp_toEuclideanCLM]
  rw [hexpand, ← b.repr.norm_map, ← b.repr.norm_map vC]; simp only [EuclideanSpace.norm_sq_eq]
  have hrepr : ∀ j : m, b.repr (∑ k : m, (b.repr vC k * (Complex.I * (θ k : ℂ))) • b k) j =
      b.repr vC j * (Complex.I * (θ j : ℂ)) := fun j ↦ by rw [map_sum]; simp [Pi.single_apply]
  calc ∑ j : m, ‖b.repr (∑ k : m, (b.repr vC k * (Complex.I * (θ k : ℂ))) • b k) j‖ ^ 2
      = ∑ j : m, |θ j| ^ 2 * ‖b.repr vC j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        rw [hrepr j, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]; ring
    _ ≤ ∑ j : m, ((41 / 20 : ℝ) * δ) ^ 2 * ‖b.repr vC j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (sq_le_sq_of_nonneg (abs_nonneg _) (hθ_le j)) (sq_nonneg _)
    _ = ((41 / 20 : ℝ) * δ * ‖b.repr vC‖) ^ 2 := by
        rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]; ring

/-- For skew-symmetric $x, y$ with $\|x\|_2, \|y\|_2 \le \delta \le \ln\sqrt{2}$ and
$s \in [0, 1]$, $u(s) = \log(\exp(x)\exp(sy))$ satisfies $\|u(s)\|_2 \le \frac{41}{20}\delta$. -/
theorem l2_opNorm_log_exp_mul_exp_le {m : Type*} [Fintype m] [DecidableEq m]
    {x y : Matrix m m ℝ} (hx : x ∈ skewAdjoint (Matrix m m ℝ))
    (hy : y ∈ skewAdjoint (Matrix m m ℝ))
    {δ : ℝ} (hxδ : ‖x‖ ≤ δ) (hyδ : ‖y‖ ≤ δ) (hδ : δ ≤ Real.log (Real.sqrt 2))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖NormedSpace.log (NormedSpace.exp x * NormedSpace.exp (s • y))‖ ≤ (41 / 20 : ℝ) * δ := by
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg x) hxδ
  have hsub : ‖NormedSpace.exp x * NormedSpace.exp (s • y) - 1‖ ≤ 2 * δ := by
    have := l2_opNorm_exp_mul_exp_sub_one_le hx hy hs0
    have := mul_le_mul hs1 hyδ (norm_nonneg _) zero_le_one; linarith
  have hsub7 : ‖NormedSpace.exp x * NormedSpace.exp (s • y) - 1‖ ≤ 7 / 10 := by
    linarith [log_sqrt_two_lt]
  have hsub1 : ‖NormedSpace.exp x * NormedSpace.exp (s • y) - 1‖ < 1 := by linarith
  have horth := Submonoid.mul_mem _ (exp_skewAdjoint_mem_orthogonalGroup hx)
    (exp_skewAdjoint_mem_orthogonalGroup (smul_mem_skewAdjoint hy s))
  refine l2_opNorm_le_of_skewAdjoint_exp_sub_one (log_mem_skewAdjoint_of_orthogonal horth hsub7)
    ((l2_opNorm_log_le hsub1).trans_lt (neg_log_one_sub_lt_pi hsub7)) hδ0 hδ ?_
  rwa [exp_log_of_l2_opNorm_sub_one_lt_one hsub1]

/-! ### 3. Duhamel Formula, Neumann Inversion, and 4-Step Picard Bound -/
/-- The adjoint continuous linear operator $\mathrm{ad}_X(W) = X W - W X$ on real matrices. -/
noncomputable def adOp {m : Type*} [Fintype m] (X : Matrix m m ℝ) :
    Matrix m m ℝ →L[ℝ] Matrix m m ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ comm X W, map_add' := comm_add_right X
      map_smul' := fun r W ↦ comm_smul_right r X W }
/-- Evaluation of `adOp`. -/
@[simp]
theorem adOp_apply {m : Type*} [Fintype m] (X W : Matrix m m ℝ) :
    adOp X W = comm X W := by rfl
private theorem norm_adOp_le {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℝ) :
    ‖adOp X‖ ≤ 2 * ‖X‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W ↦ norm_comm_le X W

/-- The Duhamel power series $\psi(L) = \sum_{n=0}^{\infty} \frac{(-1)^n}{(n+1)!} L^n$. -/
noncomputable def psiOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) : E →L[ℝ] E :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) • L ^ n
/-- Definitional expansion of `psiOp`. -/
theorem psiOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] E) :
    psiOp L = ∑' n : ℕ, ((-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) • L ^ n := by rfl

/-- The Duhamel operator $\psi(\mathrm{ad}_X) = \sum_{n=0}^{\infty} \frac{(-1)^n}{(n+1)!}
\mathrm{ad}_X^n$ on real matrices. -/
noncomputable def psiAd {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℝ) :
    Matrix m m ℝ →L[ℝ] Matrix m m ℝ := psiOp (adOp X)
/-- Definitional expansion of `psiAd`. -/
theorem psiAd_def {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℝ) :
    psiAd X = psiOp (adOp X) := by rfl
private theorem clm_norm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (n : ℕ) : ‖L ^ n‖ ≤ ‖L‖ ^ n := by
  cases n with
  | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ k => exact norm_pow_le' L (Nat.succ_pos k)
section DuhamelHelpers
variable {m : Type*} [Fintype m] [DecidableEq m]
private theorem continuous_exp_sandwich (A C B : Matrix m m ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp ((1 - s) • A) * C * NormedSpace.exp (s • B) :=
  (((contDiff_exp_smul A).continuous.comp (continuous_const.sub continuous_id)).mul
    continuous_const).mul (contDiff_exp_smul B).continuous
private theorem exp_sub_exp_eq_integral (A B : Matrix m m ℝ) :
    NormedSpace.exp B - NormedSpace.exp A =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) * (B - A) * NormedSpace.exp (s • B) := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((1 - r) • A) * NormedSpace.exp (r • B))
        (NormedSpace.exp ((1 - s) • A) * (B - A) * NormedSpace.exp (s • B)) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((1 - r) • A))
        (-(NormedSpace.exp ((1 - s) • A) * A)) s := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hasDerivAt_exp_smul_mat A (1 - s)).scomp s ((hasDerivAt_id s).const_sub (1 : ℝ))
    convert h1.mul (hasDerivAt_exp_smul_mat' B s) using 1; noncomm_ring
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((continuous_exp_sandwich A (B - A) B).intervalIntegrable 0 1)).symm
private theorem norm_exp_mat_le (A : Matrix m m ℝ) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ)
  exact TauCeti.norm_exp_le_exp_norm Matrix.l2_opNorm_one_le A
private theorem norm_exp_sub_exp_le {A B : Matrix m m ℝ} {M : ℝ} (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) :
    ‖NormedSpace.exp B - NormedSpace.exp A‖ ≤ Real.exp M ^ 2 * ‖B - A‖ := by
  rw [exp_sub_exp_eq_integral A B]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp M ^ 2 * ‖B - A‖)
    fun r hr ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hr
      have h1 : ‖NormedSpace.exp ((1 - r) • A)‖ ≤ Real.exp M :=
        (norm_exp_mat_le _).trans <| Real.exp_le_exp.2 <| by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.2])]
          nlinarith [hr.1, norm_nonneg A]
      have h2 : ‖NormedSpace.exp (r • B)‖ ≤ Real.exp M :=
        (norm_exp_mat_le _).trans <| Real.exp_le_exp.2 <| by
          rw [norm_smul, Real.norm_of_nonneg hr.1.le]; nlinarith [hr.2, norm_nonneg B]
      exact (norm_mul3_le h1 le_rfl h2).trans_eq (by ring)).trans_eq (by simp)
private theorem exp_neg_smul_mul_exp_smul_eq_exp_adOp (X W : Matrix m m ℝ) (s : ℝ) :
    NormedSpace.exp ((-s) • X) * W * NormedSpace.exp (s • X) =
      NormedSpace.exp ((-s) • adOp X) W := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ →L[ℝ] Matrix m m ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ →L[ℝ] Matrix m m ℝ)
  let f : ℝ → Matrix m m ℝ := fun r ↦ NormedSpace.exp ((-r) • X) * W * NormedSpace.exp (r • X)
  let g : ℝ → Matrix m m ℝ := fun r ↦ NormedSpace.exp (r • adOp X) (f r)
  have hf_deriv : ∀ r : ℝ, HasDerivAt f (-(adOp X (f r))) r := fun r ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • X))
        (-(X * NormedSpace.exp ((-r) • X))) r := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hasDerivAt_exp_smul_mat' X (-r)).scomp r (hasDerivAt_id r).neg
    convert (h1.mul_const W).mul (hasDerivAt_exp_smul_mat X r) using 1
    simp only [f, adOp_apply, comm_def]; noncomm_ring
  have hg_deriv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    convert (hasDerivAt_exp_smul_const (adOp X) r).clm_apply (hf_deriv r) using 1
    change (0 : Matrix m m ℝ) = (NormedSpace.exp (r • adOp X) * adOp X) (f r) +
      NormedSpace.exp (r • adOp X) (-(adOp X (f r)))
    rw [map_neg, mul_apply_eq_comp, add_neg_cancel]
  have hg_const : g s = W := by
    simpa [g, f, NormedSpace.exp_zero] using is_const_of_deriv_eq_zero
      (fun r ↦ (hg_deriv r).differentiableAt) (fun r ↦ (hg_deriv r).deriv) s 0
  have hinv : NormedSpace.exp ((-s) • adOp X) (g s) = f s := by
    dsimp only [g]; rw [← mul_apply_eq_comp,
      ← NormedSpace.exp_add_of_commute (((Commute.refl (adOp X)).smul_left (-s)).smul_right s),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]; rfl
  change f s = _; rw [← hinv, hg_const]
end DuhamelHelpers
private theorem integral_exp_neg_smul_eq_psiOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (L : E →L[ℝ] E) :
    ∫ s in (0 : ℝ)..1, NormedSpace.exp ((-s) • L) = psiOp L := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [show ∀ s : ℝ, NormedSpace.exp ((-s) • L) =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (-s) ^ n) • L ^ n from fun s ↦ by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact tsum_congr fun n ↦ by rw [smul_pow, smul_smul]]
  have hF_int : ∀ n : ℕ, Integrable (fun s : ℝ ↦ ((n.factorial : ℝ)⁻¹ * (-s) ^ n) • L ^ n)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun n ↦
    ((continuous_const.mul (continuous_neg.pow n)).smul continuous_const).integrableOn_Ioc
  have hF_sum : Summable fun n : ℕ ↦
      ∫ s in Set.Ioc (0 : ℝ) 1, ‖((n.factorial : ℝ)⁻¹ * (-s) ^ n) • L ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖L‖)
    exact (setIntegral_mono_on (hF_int n).norm
      (continuous_const (y := (n.factorial : ℝ)⁻¹ * ‖L‖ ^ n)).integrableOn_Ioc
      measurableSet_Ioc fun s hs ↦ by
        rw [norm_smul, norm_mul, norm_inv, Real.norm_natCast, norm_pow, norm_neg,
          Real.norm_of_nonneg hs.1.le]
        exact mul_le_mul (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg _))
          (pow_le_one₀ hs.1.le hs.2)) (clm_norm_pow_le L n) (norm_nonneg _)
          (by positivity)).trans_eq (by simp)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, psiOp_def]
  refine tsum_congr fun n ↦ ?_
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]
  congr 1
  have hint_pow : ∫ s in (0 : ℝ)..1, (-s) ^ n = (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) := by
    rw [show (fun s : ℝ ↦ (-s) ^ n) = fun s : ℝ ↦ (-1 : ℝ) ^ n * s ^ n by
      funext s; rw [neg_eq_neg_one_mul, mul_pow], intervalIntegral.integral_const_mul,
      integral_pow]; simp [div_eq_mul_inv]
  rw [hint_pow, Nat.factorial_succ]; push_cast; field_simp

/-- **Duhamel's formula** for the derivative of the matrix exponential along a differentiable
curve $u : \mathbb{R} \to \mathbb{R}^{m \times m}$:
$$\frac{\mathrm{d}}{\mathrm{d}t}\exp(u(t)) = \exp(u(t)) \, \psi(\mathrm{ad}_{u(t)})(u'(t)).$$ -/
theorem hasDerivAt_exp_comp {m : Type*} [Fintype m] [DecidableEq m]
    {u : ℝ → Matrix m m ℝ} {u' : Matrix m m ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ NormedSpace.exp (u s))
      (NormedSpace.exp (u t) * psiAd (u t) u') t := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ)
  let A := u t
  let D : Matrix m m ℝ := ∫ s in (0 : ℝ)..1,
    NormedSpace.exp ((1 - s) • A) * u' * NormedSpace.exp (s • A)
  have hD_eq : D = NormedSpace.exp A * psiAd A u' := by
    dsimp only [D]
    simp_rw [show ∀ s : ℝ, NormedSpace.exp ((1 - s) • A) * u' * NormedSpace.exp (s • A) =
        NormedSpace.exp A * (NormedSpace.exp ((-s) • A) * u' * NormedSpace.exp (s • A)) from
      fun s ↦ by rw [show (1 - s) • A = A + (-s) • A by rw [sub_smul, one_smul, neg_smul,
        sub_eq_add_neg], NormedSpace.exp_add_of_commute ((Commute.refl A).smul_right (-s))]
                 noncomm_ring]
    let Lmul : Matrix m m ℝ →L[ℝ] Matrix m m ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ NormedSpace.exp A * M
        map_add' := Matrix.mul_add _, map_smul' := Matrix.mul_smul _ }
    have hint1 : Continuous fun s : ℝ ↦
        NormedSpace.exp ((-s) • A) * u' * NormedSpace.exp (s • A) :=
      (((contDiff_exp_smul A).continuous.comp continuous_neg).mul continuous_const).mul
        (contDiff_exp_smul A).continuous
    change ∫ s in (0 : ℝ)..1, Lmul _ = _
    rw [Lmul.intervalIntegral_comp_comm (hint1.intervalIntegrable 0 1)]
    change NormedSpace.exp A * (∫ s in (0 : ℝ)..1, _) = NormedSpace.exp A * psiAd A u'
    congr 1; simp_rw [exp_neg_smul_mul_exp_smul_eq_exp_adOp]
    let ev := ContinuousLinearMap.apply ℝ (Matrix m m ℝ) u'
    have hint2 : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • adOp A) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (A := Matrix m m ℝ →L[ℝ] Matrix m m ℝ)
        (k := (⊤ : ℕ∞))).continuous.comp (continuous_neg.smul continuous_const)
    change ∫ s in (0 : ℝ)..1, ev _ = _
    rw [ev.intervalIntegral_comp_comm (hint2.intervalIntegrable 0 1),
      integral_exp_neg_smul_eq_psiOp, psiAd_def]; rfl
  rw [← hD_eq, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]; intro ε hε
  have hu_cont : Tendsto (fun h : ℝ ↦ u (t + h) - A) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝 (0 : ℝ)) (𝓝 (t + 0)) :=
      tendsto_const_nhds.add tendsto_id
    have hadd : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
      simpa using h0.mono_left nhdsWithin_le_nhds
    simpa [A, sub_self] using
      (hu.continuousAt.tendsto.comp hadd).sub (tendsto_const_nhds (x := A))
  set C₀ : ℝ := Real.exp (‖A‖ + 1); have hC₀ : 0 < C₀ := Real.exp_pos _
  filter_upwards
    [(Metric.tendsto_nhds.1 hu_cont 1 zero_lt_one).mono fun _ hh ↦ by
        simpa [dist_eq_norm] using hh,
     (Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto_slope_zero.1 hu) (ε / (2 * C₀ ^ 2))
       (by positivity)).mono fun _ hh ↦ by simpa [dist_eq_norm] using hh,
     (Metric.tendsto_nhds.1 hu_cont (ε / (2 * C₀ ^ 3 * (‖u'‖ + 1))) (by positivity)).mono
       fun _ hh ↦ by simpa [dist_eq_norm] using hh] with h hh1 hh2 hh3
  rw [dist_eq_norm]
  have hB_le : ‖u (t + h)‖ ≤ ‖A‖ + 1 := by
    have := norm_add_le (u (t + h) - A) A; simp only [sub_add_cancel] at this; linarith
  have hexp_bd : ∀ M : Matrix m m ℝ, ‖M‖ ≤ ‖A‖ + 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖NormedSpace.exp (s • M)‖ ≤ C₀ := fun M hM s hs ↦ (norm_exp_mat_le _).trans <|
    Real.exp_le_exp.2 <| by
      rw [norm_smul, Real.norm_of_nonneg hs.1]; nlinarith [norm_nonneg M, hs.2]
  have hdiff_int : h⁻¹ • (NormedSpace.exp (u (t + h)) - NormedSpace.exp A) - D =
      ∫ s in (0 : ℝ)..1,
        (NormedSpace.exp ((1 - s) • A) * (h⁻¹ • (u (t + h) - A) - u') *
          NormedSpace.exp (s • u (t + h)) + NormedSpace.exp ((1 - s) • A) * u' *
          (NormedSpace.exp (s • u (t + h)) - NormedSpace.exp (s • A))) := by
    rw [exp_sub_exp_eq_integral A (u (t + h)), ← intervalIntegral.integral_smul]; dsimp only [D]
    have h1int : IntervalIntegrable (fun s : ℝ ↦ h⁻¹ • (NormedSpace.exp ((1 - s) • A) *
        (u (t + h) - A) * NormedSpace.exp (s • u (t + h)))) volume 0 1 :=
      ((continuous_exp_sandwich A (u (t + h) - A) (u (t + h))).intervalIntegrable 0 1).smul h⁻¹
    rw [← intervalIntegral.integral_sub h1int
      ((continuous_exp_sandwich A u' A).intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]; noncomm_ring
  change ‖h⁻¹ • (NormedSpace.exp (u (t + h)) - NormedSpace.exp A) - D‖ < ε; rw [hdiff_int]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C₀ ^ 2 * ‖h⁻¹ • (u (t + h) - A) - u'‖ + C₀ ^ 3 * (‖u'‖ + 1) * ‖u (t + h) - A‖)
    fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hdiff_s : ‖NormedSpace.exp (s • u (t + h)) - NormedSpace.exp (s • A)‖ ≤
          C₀ ^ 2 * ‖u (t + h) - A‖ := (norm_exp_sub_exp_le
          (by rw [norm_smul, Real.norm_of_nonneg hs.1.le]; nlinarith [norm_nonneg A, hs.2])
          (by rw [norm_smul, Real.norm_of_nonneg hs.1.le]
              nlinarith [norm_nonneg (u (t + h)), hs.2])).trans (mul_le_mul_of_nonneg_left (by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.1.le]
            exact mul_le_of_le_one_left (norm_nonneg _) hs.2) (by positivity))
      exact (norm_add_le _ _).trans <| add_le_add
        ((norm_mul3_le (hexp_bd A (by linarith) _ h1s) le_rfl
          (hexp_bd (u (t + h)) hB_le _ ⟨hs.1.le, hs.2⟩)).trans_eq (by ring))
        ((norm_mul3_le (hexp_bd A (by linarith) _ h1s) (by linarith : ‖u'‖ ≤ ‖u'‖ + 1)
          hdiff_s).trans_eq (by ring))
  simp only [sub_zero, abs_one, mul_one] at hint_le
  linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₀ ^ 2)).1 hh2,
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₀ ^ 3 * (‖u'‖ + 1))).1 hh3]

/-! #### 3.2 Neumann Inversion of `psiOp` -/
section Neumann
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private noncomputable def p2Op (L : E →L[ℝ] E) : E →L[ℝ] E :=
  1 + (1 / 2 : ℝ) • L + (1 / 12 : ℝ) • L ^ 2 - (1 / 720 : ℝ) • L ^ 4
private noncomputable def q2Op (L : E →L[ℝ] E) : E →L[ℝ] E := 1 - p2Op L * psiOp L
private noncomputable def psiCoeff (n : ℕ) : ℝ := (-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)
private noncomputable def q2Coeff (k : ℕ) : ℝ := -(psiCoeff (k + 6) + (1 / 2 : ℝ) *
  psiCoeff (k + 5) + (1 / 12 : ℝ) * psiCoeff (k + 4) - (1 / 720 : ℝ) * psiCoeff (k + 2))
private theorem nat_42_mul_two_pow_le_factorial (n : ℕ) :
    (42 : ℝ) * 2 ^ (n + 3) ≤ (((n + 6).factorial : ℕ) : ℝ) := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ m ih => rw [show m + 1 + 6 = (m + 6) + 1 by omega, Nat.factorial_succ,
      show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ]; push_cast
                 nlinarith [ih, Nat.cast_nonneg (α := ℝ) m]
private theorem q2Coeff_abs_le (k : ℕ) : |q2Coeff k| ≤ (1 / 30240 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hfp : ∀ j : ℕ, ((j.factorial : ℕ) : ℝ) ≠ 0 := fun j ↦
    (Nat.cast_pos.mpr (Nat.factorial_pos j)).ne'
  have hfs : ∀ j : ℕ, (((j + 1).factorial : ℕ) : ℝ) = (j + 1 : ℝ) * j.factorial := fun j ↦ by
    rw [Nat.factorial_succ]; push_cast; ring
  have hformula : q2Coeff k = (-1 : ℝ) ^ k *
      ((((k + 7 : ℝ) * (k + 6) * (k + 5) * (k + 4) - 60 * (k + 4) * (k + 3)) /
        (720 * ((k + 7).factorial : ℝ)))) := by
    dsimp only [q2Coeff, psiCoeff]; simp only [pow_add]
    rw [show k + 6 + 1 = k + 7 by omega, show k + 5 + 1 = k + 6 by omega,
      show k + 4 + 1 = k + 5 by omega, show k + 2 + 1 = k + 3 by omega]
    have := hfp (k + 7); have := hfp (k + 6); have := hfp (k + 5); have := hfp (k + 3); field_simp
    have h7 := hfs (k + 6); have h6 := hfs (k + 5); have h5 := hfs (k + 4); have h4 := hfs (k + 3)
    push_cast at h7 h6 h5 h4
    rw [show k + 7 = k + 6 + 1 by omega, h7, show k + 6 = k + 5 + 1 by omega, h6,
      show k + 5 = k + 4 + 1 by omega, h5, show k + 4 = k + 3 + 1 by omega, h4]; ring
  rw [hformula, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (div_nonneg
    (by rw [show (k + 7 : ℝ) * (k + 6) * (k + 5) * (k + 4) - 60 * (k + 4) * (k + 3) =
      (k : ℝ) ^ 4 + 22 * (k : ℝ) ^ 3 + 119 * (k : ℝ) ^ 2 + 218 * (k : ℝ) + 120 by ring]
        positivity) (by positivity))]
  match k with
  | 0 | 1 | 2 => norm_num [Nat.factorial]
  | n + 3 =>
    have hfac : ((((n + 3) + 7).factorial : ℕ) : ℝ) = ((n + 3 : ℕ) + 7 : ℝ) * ((n + 3 : ℕ) + 6) *
        ((n + 3 : ℕ) + 5) * ((n + 3 : ℕ) + 4) * (((n + 6).factorial : ℕ) : ℝ) := by
      rw [show (n + 3) + 7 = (n + 6) + 4 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    refine (show _ ≤ 1 / (720 * (((n + 6).factorial : ℕ) : ℝ)) by
      rw [hfac, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show 0 ≤ 60 * ((n + 3 : ℕ) + 4 : ℝ) * ((n + 3 : ℕ) + 3) *
        (720 * (((n + 6).factorial : ℕ) : ℝ)) by positivity]).trans ?_
    rw [_root_.one_div_pow, one_div_mul_one_div,
      one_div_le_one_div (by positivity) (by positivity)]
    linarith [nat_42_mul_two_pow_le_factorial n]
private theorem psiOp_summable [CompleteSpace E] (L : E →L[ℝ] E) :
    Summable fun n : ℕ ↦ psiCoeff n • L ^ n := by
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖L‖)
  rw [norm_smul, psiCoeff, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast,
    one_div]
  exact mul_le_mul (inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))) (clm_norm_pow_le L n)
    (norm_nonneg _) (by positivity)
private theorem q2Op_eq_tsum [CompleteSpace E] (L : E →L[ℝ] E) :
    q2Op L = ∑' k : ℕ, q2Coeff k • L ^ (k + 6) := by
  have hsum := psiOp_summable L
  have hshift : ∀ (c : ℝ) (d : ℕ), HasSum (fun n ↦ (c * psiCoeff n) • L ^ (n + d))
      (c • (L ^ d * psiOp L)) := fun c d ↦
    ((hsum.hasSum.mul_left (L ^ d)).const_smul c).congr_fun fun n ↦ by
      rw [Algebra.mul_smul_comm, smul_smul, ← pow_add, add_comm]
  have h0 : HasSum (fun n ↦ psiCoeff n • L ^ n) (psiOp L) := by
    rw [psiOp_def]; exact hsum.hasSum
  have h1 := hshift (1 / 2) 1; have h2 := hshift (1 / 12) 2; have h4 := hshift (-(1 / 720)) 4
  rw [← hasSum_nat_add_iff' 6] at h0; rw [← hasSum_nat_add_iff' 5] at h1
  rw [← hasSum_nat_add_iff' 4] at h2; rw [← hasSum_nat_add_iff' 2] at h4
  have hcomb := ((h0.add h1).add h2).add h4
  have hfin : (∑ i ∈ Finset.range 6, psiCoeff i • L ^ i) +
      (∑ i ∈ Finset.range 5, ((1 / 2 : ℝ) * psiCoeff i) • L ^ (i + 1)) +
      (∑ i ∈ Finset.range 4, ((1 / 12 : ℝ) * psiCoeff i) • L ^ (i + 2)) +
      (∑ i ∈ Finset.range 2, (-(1 / 720 : ℝ) * psiCoeff i) • L ^ (i + 4)) = 1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      psiCoeff, Nat.factorial, pow_zero]; norm_num; module
  rw [show (psiOp L - ∑ i ∈ Finset.range 6, psiCoeff i • L ^ i) +
      ((1 / 2 : ℝ) • (L ^ 1 * psiOp L) - ∑ i ∈ Finset.range 5, ((1 / 2 : ℝ) * psiCoeff i) •
        L ^ (i + 1)) + ((1 / 12 : ℝ) • (L ^ 2 * psiOp L) - ∑ i ∈ Finset.range 4,
        ((1 / 12 : ℝ) * psiCoeff i) • L ^ (i + 2)) + ((-(1 / 720 : ℝ)) • (L ^ 4 * psiOp L) -
        ∑ i ∈ Finset.range 2, (-(1 / 720 : ℝ) * psiCoeff i) • L ^ (i + 4)) = -q2Op L by
    rw [q2Op, neg_sub, ← hfin, show p2Op L * psiOp L = psiOp L + (1 / 2 : ℝ) • (L ^ 1 * psiOp L) +
      (1 / 12 : ℝ) • (L ^ 2 * psiOp L) + (-(1 / 720 : ℝ)) • (L ^ 4 * psiOp L) by
      simp only [p2Op, pow_one, add_mul, one_mul, Algebra.smul_mul_assoc, sub_eq_add_neg,
        neg_smul, neg_mul]]; abel] at hcomb
  have hneg := hcomb.neg; rw [neg_neg] at hneg
  exact (hneg.congr_fun fun k ↦ by
    rw [show k + 5 + 1 = k + 6 by omega, show k + 4 + 2 = k + 6 by omega,
      show k + 2 + 4 = k + 6 by omega]; dsimp only [q2Coeff]; module).tsum_eq.symm
private theorem norm_q2Op_le [CompleteSpace E] {L : E →L[ℝ] E} {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2)
    (hL : ‖L‖ ≤ r) : ‖q2Op L‖ ≤ (r ^ 6 / 30240 : ℝ) / (1 - r / 2) := by
  rw [q2Op_eq_tsum L]
  have hgeo : HasSum (fun k : ℕ ↦ (r ^ 6 / 30240 : ℝ) * (r / 2) ^ k)
      ((r ^ 6 / 30240 : ℝ) / (1 - r / 2)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hterm : ∀ k : ℕ, ‖q2Coeff k • L ^ (k + 6)‖ ≤ (r ^ 6 / 30240 : ℝ) * (r / 2) ^ k :=
    fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      have hpow := (norm_pow_le' L (by omega)).trans (pow_le_pow_left₀ (norm_nonneg L) hL (k + 6))
      exact (mul_le_mul (q2Coeff_abs_le k) hpow (norm_nonneg _) (by positivity)).trans_eq
        (by rw [pow_add, div_pow, div_pow]; ring)
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeo.summable
  exact (norm_tsum_le_tsum_norm hsn).trans
    ((hsn.tsum_le_tsum hterm hgeo.summable).trans hgeo.tsum_eq.le)
private theorem neumann_inv_psiOp [CompleteSpace E] {L : E →L[ℝ] E} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 7 / 20) (hL : ‖L‖ ≤ (41 / 10 : ℝ) * δ) :
    ∃ R : E →L[ℝ] E, (1 + (1 / 2 : ℝ) • L + (1 / 12 : ℝ) • L ^ 2 + R) * psiOp L = 1 ∧
      ‖R‖ ≤ (2 / 5 : ℝ) * δ ^ 4 + (2 / 5 : ℝ) * δ ^ 5 := by
  set r : ℝ := (41 / 10 : ℝ) * δ; have hr0 : 0 ≤ r := by positivity
  have hr_le : r ≤ 287 / 200 := by dsimp only [r]; linarith
  have hq_le : ‖q2Op L‖ ≤ (56 / 100 : ℝ) * δ ^ 6 := by
    refine (norm_q2Op_le hr0 (by linarith) hL).trans <| (div_le_div_of_nonneg_left (by positivity)
      (by norm_num : (0 : ℝ) < 113 / 400) (by linarith : (113 / 400 : ℝ) ≤ 1 - r / 2)).trans ?_
    dsimp only [r]; exact (le_of_eq (by ring)).trans <| mul_le_mul_of_nonneg_right
      (by norm_num : ((41 / 10 : ℝ) ^ 6 / 30240) / (113 / 400) ≤ 56 / 100) (by positivity)
  have hq_tiny : ‖q2Op L‖ ≤ 1 / 500 := by
    nlinarith [pow_le_pow_left₀ hδ0 hδ 6,
      show (56 / 100 : ℝ) * (7 / 20 : ℝ) ^ 6 ≤ 1 / 500 by norm_num]
  have hq_lt1 : ‖q2Op L‖ < 1 := by linarith
  have hsum_q : Summable fun k : ℕ ↦ (q2Op L) ^ k := Summable.of_norm <| Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun k ↦ clm_norm_pow_le (q2Op L) k)
    (summable_geometric_of_lt_one (norm_nonneg _) hq_lt1)
  set S : E →L[ℝ] E := ∑' k : ℕ, (q2Op L) ^ k
  have hS_tail : HasSum (fun k : ℕ ↦ (q2Op L) ^ (k + 1)) (S - 1) := by
    have hs := hsum_q.hasSum; rw [← hasSum_nat_add_iff' 1] at hs; simpa [add_comm] using hs
  have hS_inv : S * (1 - q2Op L) = 1 := by
    have hm : HasSum (fun k : ℕ ↦ (q2Op L) ^ (k + 1)) (S * q2Op L) := by
      simpa [pow_succ] using hsum_q.hasSum.mul_right (q2Op L)
    rw [mul_sub, mul_one, hm.unique hS_tail, sub_sub_cancel]
  have hS_sub_norm : ‖S - 1‖ ≤ (500 / 499 : ℝ) * ((56 / 100 : ℝ) * δ ^ 6) := by
    have hgeo := (hasSum_geometric_of_lt_one (norm_nonneg (q2Op L)) hq_lt1).mul_left ‖q2Op L‖
    have hterm : ∀ k : ℕ, ‖(q2Op L) ^ (k + 1)‖ ≤ ‖q2Op L‖ * ‖q2Op L‖ ^ k := fun k ↦
      (norm_pow_le' _ (Nat.succ_pos k)).trans (pow_succ' _ _).le
    have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeo.summable
    have hle1 : ‖S - 1‖ ≤ ‖q2Op L‖ * (1 - ‖q2Op L‖)⁻¹ := by
      rw [← hS_tail.tsum_eq]; exact (norm_tsum_le_tsum_norm hsn).trans
        ((hsn.tsum_le_tsum hterm hgeo.summable).trans hgeo.tsum_eq.le)
    have hinv_le : (1 - ‖q2Op L‖)⁻¹ ≤ 500 / 499 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact hle1.trans ((mul_le_mul hq_le hinv_le (by positivity) (by positivity)).trans
      (by ring_nf; rfl))
  have hL4 := (norm_pow_le' L (by norm_num)).trans (pow_le_pow_left₀ (norm_nonneg _) hL 4)
  have hp2_norm : ‖p2Op L‖ ≤ 19 / 10 := by
    have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hL2 := (norm_pow_le' L two_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hL 2)
    have := pow_le_pow_left₀ hr0 hr_le 2; have := pow_le_pow_left₀ hr0 hr_le 4
    have ht1 := norm_sub_le (1 + (1 / 2 : ℝ) • L + (1 / 12 : ℝ) • L ^ 2) ((1 / 720 : ℝ) • L ^ 4)
    have ht2 := norm_add_le (1 + (1 / 2 : ℝ) • L) ((1 / 12 : ℝ) • L ^ 2)
    have ht3 := norm_add_le (1 : E →L[ℝ] E) ((1 / 2 : ℝ) • L)
    dsimp only [p2Op]; simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 720)] at ht1 ht2 ht3; linarith
  refine ⟨-(1 / 720 : ℝ) • L ^ 4 + (S - 1) * p2Op L, ?_,
    (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · rw [show 1 + (1 / 2 : ℝ) • L + (1 / 12 : ℝ) • L ^ 2 +
        (-(1 / 720 : ℝ) • L ^ 4 + (S - 1) * p2Op L) = S * p2Op L by
      rw [sub_mul, one_mul]; dsimp only [p2Op]; module,
      mul_assoc, show p2Op L * psiOp L = 1 - q2Op L by rw [q2Op, sub_sub_cancel], hS_inv]
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 720)]
    have := mul_le_mul_of_nonneg_right
      (by norm_num : (1 / 720 : ℝ) * (41 / 10 : ℝ) ^ 4 ≤ 2 / 5) (show 0 ≤ δ ^ 4 by positivity)
    dsimp only [r] at hL4; nlinarith
  · have hm : ‖(S - 1) * p2Op L‖ ≤ (500 / 499 : ℝ) * ((56 / 100 : ℝ) * δ ^ 6) * (19 / 10) :=
      (ContinuousLinearMap.opNorm_comp_le (S - 1) (p2Op L)).trans
        (mul_le_mul hS_sub_norm hp2_norm (norm_nonneg _) (by positivity))
    have hpow6 : δ ^ 6 ≤ (7 / 20 : ℝ) * δ ^ 5 :=
      (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hδ (by positivity))
    have := mul_le_mul_of_nonneg_right
      (by norm_num : (500 / 499 : ℝ) * (56 / 100 : ℝ) * (19 / 10 : ℝ) * (7 / 20 : ℝ) ≤ 2 / 5)
      (show 0 ≤ δ ^ 5 by positivity); linarith
end Neumann

/-! #### 3.3 4-Step Picard Iteration and 5th-Order Remainder Bound -/
private theorem comm2_sub {m : Type*} [Fintype m] (A B Y : Matrix m m ℝ) :
    comm A (comm A Y) - comm B (comm B Y) =
      comm (A - B) (comm B Y) + comm A (comm (A - B) Y) := by
  rw [comm_sub_left, comm_sub_left, comm_sub_right]; abel
private theorem norm_sub_le_poly4 {m : Type*} [Fintype m] [DecidableEq m]
    {f g g' : ℝ → Matrix m m ℝ} {c₀ c₁ c₂ c₃ c₄ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : f 0 = g 0) (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (deriv f s) s)
    (hf_cont : ContinuousOn (deriv f) (Set.Icc 0 1))
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (hg_cont : ContinuousOn g' (Set.Icc 0 1))
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖deriv f s - g' s‖ ≤ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) :
    ‖f t - g t‖ ≤ c₀ * t + c₁ / 2 * t ^ 2 + c₂ / 3 * t ^ 3 + c₃ / 4 * t ^ 4 + c₄ / 5 * t ^ 5 := by
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right ht1
  have hftc : ∫ s in (0 : ℝ)..t, (deriv f s - g' s) = f t - g t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ f s - g s)
      (f' := fun s ↦ deriv f s - g' s)
      (fun s hs ↦ by rw [Set.uIcc_of_le ht0] at hs; exact (hf s (hsub hs)).sub (hg s (hsub hs)))
      (((hf_cont.sub hg_cont).mono (by rw [Set.uIcc_of_le ht0]; exact hsub)).intervalIntegrable)
    rwa [h0, sub_self, sub_zero] at h
  have hp_int : IntervalIntegrable
      (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) volume 0 t :=
    (show Continuous fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4 by
      fun_prop).intervalIntegrable 0 t
  have hpoly : ∫ s in (0 : ℝ)..t, (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) =
      c₀ * t + c₁ / 2 * t ^ 2 + c₂ / 3 * t ^ 3 + c₃ / 4 * t ^ 4 + c₄ / 5 * t ^ 5 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ c₀ * x +
      c₁ / 2 * x ^ 2 + c₂ / 3 * x ^ 3 + c₃ / 4 * x ^ 4 + c₄ / 5 * x ^ 5) (fun s _ ↦ by
        rw [show c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4 =
          c₀ * 1 + c₁ / 2 * ((2 : ℕ) * s ^ (2 - 1)) + c₂ / 3 * ((3 : ℕ) * s ^ (3 - 1)) +
          c₃ / 4 * ((4 : ℕ) * s ^ (4 - 1)) + c₄ / 5 * ((5 : ℕ) * s ^ (5 - 1)) by norm_num; ring]
        exact (((((hasDerivAt_id' s).const_mul c₀).add
          ((hasDerivAt_pow 2 s).const_mul (c₁ / 2))).add
          ((hasDerivAt_pow 3 s).const_mul (c₂ / 3))).add
          ((hasDerivAt_pow 4 s).const_mul (c₃ / 4))).add
          ((hasDerivAt_pow 5 s).const_mul (c₄ / 5))) hp_int]; ring
  rw [← hftc, ← hpoly]
  exact (intervalIntegral.norm_integral_le_integral_norm ht0).trans <|
    intervalIntegral.integral_mono_on ht0
      (((hf_cont.sub hg_cont).norm.mono hsub).intervalIntegrable_of_Icc ht0) hp_int hbd
private theorem picard_poly_final_ineq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 7 / 20) :
    δ ^ 5 * ((2416829 / 2880000 : ℝ) + (5837149 / 3840000 : ℝ) * δ +
      (222119 / 576000 : ℝ) * δ ^ 2 + (1133 / 36000 : ℝ) * δ ^ 3) ≤ δ ^ 5 / (1 - δ) := by
  have h1m : 0 < 1 - δ := by linarith
  have hd2 : δ ^ 2 ≤ (7 / 20 : ℝ) * δ := by nlinarith
  have hd3 : δ ^ 3 ≤ (7 / 20 : ℝ) ^ 2 * δ := by nlinarith
  have h5 : 0 ≤ δ ^ 5 := by positivity
  rw [le_div_iff₀ h1m]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (2416829 / 2880000 : ℝ) + (5837149 / 3840000 : ℝ) * δ +
        (222119 / 576000 : ℝ) * δ ^ 2 + (1133 / 36000 : ℝ) * δ ^ 3 ≤
        85 / 100 + (17 / 10 : ℝ) * δ by linarith) h5) h1m.le,
    mul_le_mul_of_nonneg_left
      (show (85 / 100 + (17 / 10 : ℝ) * δ) * (1 - δ) ≤ 1 by nlinarith [sq_nonneg (δ - 1 / 4)]) h5]

/-- **Quantitative 5th-order BCH remainder bound** (Section 3.2): for skew-symmetric
$x, y$ with $\|x\|_2, \|y\|_2 \le \delta \le \ln\sqrt{2}$ and $\|[x, y]\|_2 \le \delta^2 +
\delta^4 / 6$,
$$\|\log(\exp(x)\exp(y)) - \mathrm{bch}_4(x, y)\|_2 \le \frac{\delta^5}{1 - \delta}.$$ -/
theorem bch_remainder_bound {m : Type*} [Fintype m] [DecidableEq m]
    {x y : Matrix m m ℝ} (hx : x ∈ skewAdjoint (Matrix m m ℝ))
    (hy : y ∈ skewAdjoint (Matrix m m ℝ))
    {δ : ℝ} (hxδ : ‖x‖ ≤ δ) (hyδ : ‖y‖ ≤ δ) (hδ : δ ≤ Real.log (Real.sqrt 2))
    (hcomm_xy : ‖comm x y‖ ≤ δ ^ 2 + δ ^ 4 / 6) :
    ‖NormedSpace.log (NormedSpace.exp x * NormedSpace.exp y) - bchOrder4 x y‖ ≤
      δ ^ 5 / (1 - δ) := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ)
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg x) hxδ
  have hδ35 : δ ≤ 7 / 20 := by linarith [log_sqrt_two_lt]
  let g : ℝ → Matrix m m ℝ := fun t ↦ NormedSpace.exp x * NormedSpace.exp (t • y)
  let u : ℝ → Matrix m m ℝ := fun t ↦ NormedSpace.log (g t)
  have hg_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ Metric.ball (1 : Matrix m m ℝ) 1 := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [l2_opNorm_exp_mul_exp_sub_one_le hx hy ht.1,
      mul_le_mul ht.2 hyδ (norm_nonneg _) zero_le_one, log_sqrt_two_lt]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g t * y) t := fun t ↦ by
    simpa [g, Matrix.mul_assoc] using (hasDerivAt_exp_smul_mat y t).const_mul (NormedSpace.exp x)
  have hlog_cd : ContDiffOn ℝ 1 (NormedSpace.log : Matrix m m ℝ → Matrix m m ℝ)
      (Metric.ball 1 1) := (log_analyticOnNhd_ball (m := m)).contDiffOn_of_completeSpace
  have hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (deriv u t) t := fun t ht ↦
    (((hlog_cd.differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hg_ball t ht))).comp t
      (hg_deriv t).differentiableAt).hasDerivAt
  have hu_dc : ContinuousOn (deriv u) (Set.Icc 0 1) :=
    ((hlog_cd.comp ((contDiff_const.mul (contDiff_exp_smul y)).of_le (by simp)).contDiffOn
      hg_ball).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).congr
      fun t ht ↦ ((hu_deriv t ht).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)).symm
  have hu0 : u 0 = x := by
    dsimp only [u, g]; rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
      ← principalRealMatrixLog_eq_log_of_l2_opNorm_sub_one_le
        ((l2_opNorm_exp_sub_one_le hx).trans (by linarith)),
      principalRealMatrixLog_exp_of_l2_opNorm_lt_pi (by linarith [Real.pi_gt_three])]
  have hu_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ ≤ (41 / 20 : ℝ) * δ := fun t ht ↦
    l2_opNorm_log_exp_mul_exp_le hx hy hxδ hyδ hδ ht.1 ht.2
  have hpsi_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, psiAd (u t) (deriv u t) = y := fun t ht ↦ by
    have hev : (fun s ↦ NormedSpace.exp (u s)) =ᶠ[𝓝 t] g := by
      filter_upwards [(Metric.isOpen_ball.preimage
        (continuous_const.mul (contDiff_exp_smul y).continuous)).mem_nhds
        (hg_ball t ht)] with s hs
      exact exp_log_of_l2_opNorm_sub_one_lt_one
        (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
    have heq := (hasDerivAt_exp_comp (hu_deriv t ht)).unique
      ((hg_deriv t).congr_of_eventuallyEq hev)
    rw [exp_log_of_l2_opNorm_sub_one_lt_one
      (by simpa [Metric.mem_ball, dist_eq_norm] using hg_ball t ht)] at heq
    have hginv : (NormedSpace.exp ((-t) • y) * NormedSpace.exp (-x)) * g t = 1 := by
      dsimp only [g]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp (-x)),
        ← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
        NormedSpace.exp_zero, Matrix.one_mul, ← NormedSpace.exp_add_of_commute
          (((Commute.refl y).smul_left (-t)).smul_right t),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    simpa only [← Matrix.mul_assoc, hginv, Matrix.one_mul] using
      congr_arg (fun M ↦ (NormedSpace.exp ((-t) • y) * NormedSpace.exp (-x)) * M) heq
  let R_ode : ℝ → Matrix m m ℝ := fun s ↦
    deriv u s - (y + (1 / 2 : ℝ) • comm (u s) y + (1 / 12 : ℝ) • comm (u s) (comm (u s) y))
  have hode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖R_ode t‖ ≤ (2 / 5 : ℝ) * δ ^ 5 + (2 / 5 : ℝ) * δ ^ 6 := fun t ht ↦ by
    obtain ⟨R, hRinv, hRnorm⟩ := neumann_inv_psiOp hδ0 hδ35
      ((norm_adOp_le (u t)).trans (by linarith [hu_norm t ht]))
    let T : Matrix m m ℝ →L[ℝ] Matrix m m ℝ :=
      1 + (1 / 2 : ℝ) • adOp (u t) + (1 / 12 : ℝ) • (adOp (u t)) ^ 2 + R
    have heval : deriv u t = T y := by
      have h1 := congr_arg (fun F : Matrix m m ℝ →L[ℝ] Matrix m m ℝ ↦ F (deriv u t)) hRinv
      change (T * psiOp (adOp (u t))) (deriv u t) =
        (1 : Matrix m m ℝ →L[ℝ] Matrix m m ℝ) (deriv u t) at h1
      rw [mul_apply_eq_comp, ← psiAd_def, hpsi_eq t ht, one_apply_eq_self] at h1; exact h1.symm
    rw [show R_ode t = R y by
      dsimp only [R_ode]; rw [heval]; dsimp only [T]
      simp only [add_apply, smul_apply, one_apply_eq_self, sq, mul_apply_eq_comp, adOp_apply]
      abel]
    exact (R.le_opNorm y).trans <|
      (mul_le_mul hRnorm hyδ (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl)
  have hstep : ∀ (f f' : ℝ → Matrix m m ℝ) (c₀ c₁ c₂ c₃ c₄ : ℝ), f 0 = x →
      (∀ s, HasDerivAt f (f' s) s) → ContinuousOn f' (Set.Icc 0 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖deriv u s - f' s‖ ≤ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t - f t‖ ≤
        c₀ * t + c₁ / 2 * t ^ 2 + c₂ / 3 * t ^ 3 + c₃ / 4 * t ^ 4 + c₄ / 5 * t ^ 5 :=
    fun f f' c₀ c₁ c₂ c₃ c₄ hf0 hf hfc hbd t ht ↦
      norm_sub_le_poly4 ht.1 ht.2 (hu0.trans hf0.symm) hu_deriv hu_dc (fun s _ ↦ hf s) hfc
        (fun s hs ↦ hbd s ⟨hs.1, hs.2.trans ht.2⟩)
  set U := (41 / 20 : ℝ) * δ; set Cxy := (103 / 100 : ℝ) * δ ^ 2; set Cyxy := 2 * δ * Cxy
  set M_ex := (2 / 5 : ℝ) * δ ^ 5 + (2 / 5 : ℝ) * δ ^ 6; set M_cr := (11 / 20 : ℝ) * δ ^ 5
  have hM_le : M_ex ≤ M_cr := by dsimp only [M_ex, M_cr]; nlinarith [show 0 ≤ δ ^ 5 by positivity]
  let C₁ := comm x y; let C₂ := comm x C₁; let C₃ := comm y C₁; let C₄ := comm y C₂
  have hCxy : ‖C₁‖ ≤ Cxy := by
    dsimp only [Cxy]; have : δ ^ 2 ≤ (7 / 20 : ℝ) ^ 2 := by nlinarith
    nlinarith [hcomm_xy, show δ ^ 4 ≤ (7 / 20 : ℝ) ^ 2 * δ ^ 2 by nlinarith [sq_nonneg δ],
      sq_nonneg δ]
  have hCyxy : ‖C₃‖ ≤ Cyxy := by
    linarith [norm_comm_le y C₁, mul_le_mul hyδ hCxy (norm_nonneg _) hδ0]
  let u₁ : ℝ → Matrix m m ℝ := fun t ↦ x + t • y
  let u₂ : ℝ → Matrix m m ℝ := fun t ↦ u₁ t + (t / 2 : ℝ) • C₁
  let u₃ : ℝ → Matrix m m ℝ := fun t ↦ u₂ t + (t / 12 : ℝ) • C₂ - (t ^ 2 / 12 : ℝ) • C₃
  let u₄ : ℝ → Matrix m m ℝ := fun t ↦ u₃ t - (t ^ 2 / 24 : ℝ) • C₄
  have hcu1 : ∀ s, comm (u₁ s) y = C₁ := fun s ↦ by
    dsimp only [u₁, C₁]; rw [comm_add_left, comm_smul_left, comm_self_zero, smul_zero, add_zero]
  have hcu2 : ∀ s, comm (u₂ s) y = C₁ - (s / 2 : ℝ) • C₃ := fun s ↦ by
    dsimp only [u₂, C₃]
    rw [comm_add_left, hcu1, comm_smul_left, comm_antisymm C₁ y, smul_neg, sub_eq_add_neg]
  have hld : ∀ (c : ℝ) (M : Matrix m m ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ (r / c) • M) ((1 / c) • M) s := fun c M s ↦
    (by simpa using (hasDerivAt_id s).div_const c :
      HasDerivAt (fun r : ℝ ↦ r / c) (1 / c) s).smul_const M
  have hqd : ∀ (c : ℝ) (M : Matrix m m ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ (r ^ 2 / c) • M) ((2 * s / c) • M) s := fun c M s ↦
    (by simpa using (hasDerivAt_pow 2 s).div_const c :
      HasDerivAt (fun r : ℝ ↦ r ^ 2 / c) (2 * s / c) s).smul_const M
  have hu1_d : ∀ s, HasDerivAt u₁ y s := fun s ↦ by
    rw [← one_smul ℝ y]; exact ((hasDerivAt_id s).smul_const y).const_add x
  have hu2_d : ∀ s, HasDerivAt u₂ (y + (1 / 2 : ℝ) • C₁) s := fun s ↦ (hu1_d s).add (hld 2 C₁ s)
  have hu3_d : ∀ s, HasDerivAt u₃ (y + (1 / 2 : ℝ) • C₁ + (1 / 12 : ℝ) • C₂ -
      (s / 6 : ℝ) • C₃) s := fun s ↦ by
    rw [show (s / 6 : ℝ) = 2 * s / 12 by ring]
    exact ((hu2_d s).add (hld 12 C₂ s)).sub (hqd 12 C₃ s)
  have hu4_d : ∀ s, HasDerivAt u₄ (y + (1 / 2 : ℝ) • C₁ + (1 / 12 : ℝ) • C₂ -
      (s / 6 : ℝ) • C₃ - (s / 12 : ℝ) • C₄) s := fun s ↦ by
    rw [show (s / 12 : ℝ) = 2 * s / 24 by ring]; exact (hu3_d s).sub (hqd 24 C₄ s)
  have h12 : (0 : ℝ) ≤ 1 / 2 := (by norm_num); have h112 : (0 : ℝ) ≤ 1 / 12 := (by norm_num)
  have he1_r : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t - u₁ t‖ ≤ (13 / 5 : ℝ) * δ ^ 2 * t := fun t ht ↦ by
    have := hstep u₁ _ ((13 / 5 : ℝ) * δ ^ 2) 0 0 0 0 (by simp [u₁]) hu1_d continuousOn_const
      (fun s hs ↦ by
        rw [show deriv u s - y = R_ode s + (1 / 2 : ℝ) • comm (u s) y +
            (1 / 12 : ℝ) • comm (u s) (comm (u s) y) by dsimp only [R_ode]; abel]
        have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (hode s hs) (norm_smul_comm_le h12 (hu_norm s hs) hyδ)))
          (norm_smul_comm_comm_le h112 (hu_norm s hs) (hu_norm s hs) hyδ))
        have hbd := mul_le_mul_of_nonneg_left (show (41 / 20 : ℝ) + (1681 / 1200 : ℝ) * δ +
          (11 / 20 : ℝ) * δ ^ 3 ≤ 13 / 5 by linarith [pow_le_pow_left₀ hδ0 hδ35 3]) (sq_nonneg δ)
        linarith [htri, hbd, hM_le,
          show M_cr + 2 * (1 / 2 : ℝ) * U * δ + 4 * (1 / 12 : ℝ) * U * U * δ = δ ^ 2 *
            ((41 / 20 : ℝ) + (1681 / 1200 : ℝ) * δ + (11 / 20 : ℝ) * δ ^ 3) by
            dsimp only [U, M_cr]; ring]) t ht; linarith
  set e1₁ := (103 / 200 : ℝ) * δ ^ 2 + (3 / 2 : ℝ) * δ ^ 3; set e1₂ := (13 / 10 : ℝ) * δ ^ 3
  have he1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t - u₁ t‖ ≤ e1₁ * t + e1₂ * t ^ 2 := fun t ht ↦ by
    have := hstep u₁ _ e1₁ (2 * e1₂) 0 0 0 (by simp [u₁]) hu1_d continuousOn_const
      (fun s hs ↦ by
        rw [show deriv u s - y = R_ode s + (1 / 2 : ℝ) • C₁ + (1 / 2 : ℝ) • comm (u s - u₁ s) y +
            (1 / 12 : ℝ) • comm (u s) (comm (u s) y) by
          dsimp only [R_ode]; rw [← hcu1 s, comm_sub_left, smul_sub]; abel]
        have h1 : ‖(1 / 2 : ℝ) • C₁‖ ≤ (1 / 2 : ℝ) * Cxy := by
          rw [norm_smul, Real.norm_of_nonneg h12]; linarith
        have h4 := norm_add4_le (hode s hs) h1 (norm_smul_comm_le h12 (he1_r s hs) hyδ)
          (norm_smul_comm_comm_le h112 (hu_norm s hs) (hu_norm s hs) hyδ)
        have := mul_le_mul_of_nonneg_right (show (1681 / 1200 : ℝ) + (11 / 20 : ℝ) * δ ^ 2 ≤ 3 / 2
          by nlinarith) (show 0 ≤ δ ^ 3 by positivity)
        dsimp only [M_cr, Cxy, U, e1₁, e1₂] at h1 h4 hM_le ⊢
        linarith [show 2 * (1 / 2 : ℝ) * ((13 / 5 : ℝ) * δ ^ 2 * s) * δ =
          2 * ((13 / 10 : ℝ) * δ ^ 3) * s by ring]) t ht; linarith
  set e2₁ := (9 / 25 : ℝ) * δ ^ 3 + (11 / 20 : ℝ) * δ ^ 5
  set e2₂ := (5 / 8 : ℝ) * δ * e1₁; set e2₃ := (5 / 12 : ℝ) * δ * e1₂
  have he2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖u t - u₂ t‖ ≤ e2₁ * t + e2₂ * t ^ 2 + e2₃ * t ^ 3 := fun t ht ↦ by
    have := hstep u₂ _ e2₁ (2 * e2₂) (3 * e2₃) 0 0 (by simp [u₂, u₁]) hu2_d continuousOn_const
      (fun s hs ↦ by
        rw [show deriv u s - (y + (1 / 2 : ℝ) • C₁) = R_ode s + (1 / 2 : ℝ) • comm (u s - u₁ s) y
            + (1 / 12 : ℝ) • comm (u s) C₁ + (1 / 12 : ℝ) • comm (u s) (comm (u s - u₁ s) y) by
          dsimp only [R_ode]
          rw [← hcu1 s, comm_sub_left, comm_sub_right, smul_sub, smul_sub]; abel]
        have := norm_add4_le (hode s hs) (norm_smul_comm_le h12 (he1 s hs) hyδ)
          (norm_smul_comm_le h112 (hu_norm s hs) hCxy)
          (norm_smul_comm_comm_le h112 (hu_norm s hs) (he1 s hs) hyδ)
        have : (1 / 6 : ℝ) * U * Cxy + M_cr ≤ e2₁ := by
          dsimp only [U, Cxy, M_cr, e2₁]; nlinarith [show 0 ≤ δ ^ 3 by positivity]
        have := mul_le_mul_of_nonneg_right
          (show δ + (1 / 3 : ℝ) * U * δ ≤ (5 / 4 : ℝ) * δ by dsimp only [U]; nlinarith)
          (show 0 ≤ e1₁ * s + e1₂ * s ^ 2 by have := hs.1; positivity)
        linarith [hM_le, show 2 * (1 / 2 : ℝ) * (e1₁ * s + e1₂ * s ^ 2) * δ +
            4 * (1 / 12 : ℝ) * U * (e1₁ * s + e1₂ * s ^ 2) * δ =
            (δ + (1 / 3 : ℝ) * U * δ) * (e1₁ * s + e1₂ * s ^ 2) by ring,
          show (5 / 4 : ℝ) * δ * (e1₁ * s + e1₂ * s ^ 2) =
            (2 * e2₂) * s + (3 * e2₃) * s ^ 2 by dsimp only [e2₂, e2₃]; ring,
          show 2 * (1 / 12 : ℝ) * U * Cxy = (1 / 6 : ℝ) * U * Cxy by ring]) t ht; linarith
  set e3₂ := (1 / 2 : ℝ) * (δ * e2₁ + (9 / 10 : ℝ) * δ ^ 2 * e1₁)
  set e3₃ := (1 / 3 : ℝ) * (δ * e2₂ + (9 / 10 : ℝ) * δ ^ 2 * e1₂)
  set e3₄ := (1 / 4 : ℝ) * δ * e2₃
  have he3 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖u t - u₃ t‖ ≤ M_cr * t + e3₂ * t ^ 2 + e3₃ * t ^ 3 + e3₄ * t ^ 4 := fun t ht ↦ by
    have := hstep u₃ _ M_cr (2 * e3₂) (3 * e3₃) (4 * e3₄) 0 (by simp [u₃, u₂, u₁]) hu3_d
      (continuousOn_const.sub ((continuousOn_id.div_const 6).smul continuousOn_const))
      (fun s hs ↦ by
        rw [show deriv u s - (y + (1 / 2 : ℝ) • C₁ + (1 / 12 : ℝ) • C₂ - (s / 6 : ℝ) • C₃) =
            R_ode s + (1 / 2 : ℝ) • comm (u s - u₂ s) y + (1 / 12 : ℝ) • comm (u s - u₁ s) C₁ +
            (1 / 12 : ℝ) • comm (u s) (comm (u s - u₁ s) y) by
          dsimp only [R_ode]
          have hA : comm (u s) y = C₁ - (s / 2 : ℝ) • C₃ + comm (u s - u₂ s) y := by
            rw [comm_sub_left, hcu2 s]; abel
          have hB : comm (u s) (comm (u s) y) = C₂ + s • C₃ + comm (u s - u₁ s) C₁ +
              comm (u s) (comm (u s - u₁ s) y) := by
            have := comm2_sub (u s) (u₁ s) y
            rw [hcu1 s, show comm (u₁ s) C₁ = C₂ + s • C₃ by
              dsimp only [u₁, C₂, C₃]; rw [comm_add_left, comm_smul_left]] at this
            rw [← sub_add_cancel (comm (u s) (comm (u s) y)) (C₂ + s • C₃),
              show comm (u s) (comm (u s) y) - (C₂ + s • C₃) = _ from this]; abel
          rw [hB, hA]; simp only [smul_add, smul_sub, smul_smul]; norm_num; module]
        have := norm_add4_le (hode s hs) (norm_smul_comm_le h12 (he2 s hs) hyδ)
          (norm_smul_comm_le h112 (he1 s hs) hCxy)
          (norm_smul_comm_comm_le h112 (hu_norm s hs) (he1 s hs) hyδ)
        have := mul_le_mul_of_nonneg_right (show (1 / 6 : ℝ) * Cxy + (1 / 3 : ℝ) * U * δ ≤
          (9 / 10 : ℝ) * δ ^ 2 by dsimp only [Cxy, U]; nlinarith [sq_nonneg δ])
          (show 0 ≤ e1₁ * s + e1₂ * s ^ 2 by have := hs.1; positivity)
        linarith [hM_le, show 2 * (1 / 2 : ℝ) * (e2₁ * s + e2₂ * s ^ 2 + e2₃ * s ^ 3) * δ +
            2 * (1 / 12 : ℝ) * (e1₁ * s + e1₂ * s ^ 2) * Cxy +
            4 * (1 / 12 : ℝ) * U * (e1₁ * s + e1₂ * s ^ 2) * δ =
            δ * (e2₁ * s + e2₂ * s ^ 2 + e2₃ * s ^ 3) +
              ((1 / 6 : ℝ) * Cxy + (1 / 3 : ℝ) * U * δ) * (e1₁ * s + e1₂ * s ^ 2) by ring,
          show M_cr + δ * (e2₁ * s + e2₂ * s ^ 2 + e2₃ * s ^ 3) + ((9 / 10 : ℝ) * δ ^ 2) *
            (e1₁ * s + e1₂ * s ^ 2) = M_cr + (2 * e3₂) * s + (3 * e3₃) * s ^ 2 + (4 * e3₄) * s ^ 3
            by dsimp only [e3₂, e3₃, e3₄]; ring]) t ht; linarith
  set k₁ := δ * M_cr + (1 / 6 : ℝ) * Cxy * e2₁ + (1 / 3 : ℝ) * U * δ * e2₁
  set k₂ := δ * e3₂ + (1 / 6 : ℝ) * Cxy * e2₂ + (1 / 12 : ℝ) * Cyxy * e2₁ +
    (1 / 3 : ℝ) * U * δ * e2₂ + (1 / 24 : ℝ) * Cxy * Cyxy
  set k₃ := δ * e3₃ + (1 / 6 : ℝ) * Cxy * e2₃ + (1 / 12 : ℝ) * Cyxy * e2₂ +
    (1 / 3 : ℝ) * U * δ * e2₃; set k₄ := δ * e3₄ + (1 / 12 : ℝ) * Cyxy * e2₃
  have hstep4 := hstep u₄ _ M_ex k₁ k₂ k₃ k₄ (by simp [u₄, u₃, u₂, u₁]) hu4_d
    ((continuousOn_const.sub ((continuousOn_id.div_const 6).smul continuousOn_const)).sub
      ((continuousOn_id.div_const 12).smul continuousOn_const))
    (fun s hs ↦ by
      have hcu3 : comm (u₃ s) y = C₁ - (s / 2 : ℝ) • C₃ - (s / 12 : ℝ) • C₄ +
          (s ^ 2 / 12 : ℝ) • comm y C₃ := by
        dsimp only [u₃, C₄]; rw [comm_sub_left, comm_add_left, hcu2 s, comm_smul_left,
          comm_smul_left, comm_antisymm C₂ y, comm_antisymm C₃ y, smul_neg, smul_neg,
          sub_neg_eq_add, ← sub_eq_add_neg]
      have hcu22 : comm (u₂ s) (comm (u₂ s) y) = C₂ + s • C₃ - (s / 2 : ℝ) • C₄ -
          (s ^ 2 / 2 : ℝ) • comm y C₃ - (s ^ 2 / 4 : ℝ) • comm C₁ C₃ := by
        rw [hcu2 s]; dsimp only [u₂, u₁, C₂, C₃, C₄]
        rw [comm_sub_right, comm_add_left, comm_add_left, comm_add_left, comm_add_left,
          comm_smul_left, comm_smul_left, comm_smul_left, comm_smul_left, comm_smul_right,
          comm_smul_right, comm_smul_right, comm_self_zero, smul_zero, add_zero, comm_jacobi_xy,
          smul_smul, smul_smul, show s * (s / 2) = s ^ 2 / 2 by ring,
          show s / 2 * (s / 2) = s ^ 2 / 4 by ring]; abel
      rw [show deriv u s - (y + (1 / 2 : ℝ) • C₁ + (1 / 12 : ℝ) • C₂ - (s / 6 : ℝ) • C₃ -
            (s / 12 : ℝ) • C₄) = R_ode s + (1 / 2 : ℝ) • comm (u s - u₃ s) y +
          (1 / 12 : ℝ) • comm (u s - u₂ s) (comm (u₂ s) y) +
          (1 / 12 : ℝ) • comm (u s) (comm (u s - u₂ s) y) - (s ^ 2 / 48 : ℝ) • comm C₁ C₃ by
        dsimp only [R_ode]
        have hA : comm (u s) y = comm (u₃ s) y + comm (u s - u₃ s) y := by
          rw [comm_sub_left (u s) (u₃ s) y, add_sub_cancel]
        have hB : comm (u s) (comm (u s) y) = comm (u₂ s) (comm (u₂ s) y) +
            comm (u s - u₂ s) (comm (u₂ s) y) + comm (u s) (comm (u s - u₂ s) y) := by
          rw [← sub_add_cancel (comm (u s) (comm (u s) y)) (comm (u₂ s) (comm (u₂ s) y)),
            comm2_sub]; abel
        rw [hB, hA, hcu3, hcu22]; simp only [smul_add, smul_sub, smul_smul]; norm_num; module]
      have hu2y : ‖comm (u₂ s) y‖ ≤ Cxy + (s / 2 : ℝ) * Cyxy := by
        rw [hcu2 s]; refine (norm_sub_le _ _).trans (add_le_add hCxy ?_)
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
        exact mul_le_mul_of_nonneg_left hCyxy (by linarith [hs.1])
      have := (norm_sub_le _ _).trans (add_le_add (norm_add4_le (hode s hs)
        (norm_smul_comm_le h12 (he3 s hs) hyδ) (norm_smul_comm_le h112 (he2 s hs) hu2y)
        (norm_smul_comm_comm_le h112 (hu_norm s hs) (he2 s hs) hyδ))
        (norm_smul_comm_le (by positivity : (0 : ℝ) ≤ s ^ 2 / 48) hCxy hCyxy))
      linarith [show M_ex + 2 * (1 / 2 : ℝ) * (M_cr * s + e3₂ * s ^ 2 + e3₃ * s ^ 3 + e3₄ * s ^ 4)
          * δ + 2 * (1 / 12 : ℝ) * (e2₁ * s + e2₂ * s ^ 2 + e2₃ * s ^ 3) * (Cxy + s / 2 * Cyxy) +
          4 * (1 / 12 : ℝ) * U * (e2₁ * s + e2₂ * s ^ 2 + e2₃ * s ^ 3) * δ +
          2 * (s ^ 2 / 48) * Cxy * Cyxy = M_ex + k₁ * s + k₂ * s ^ 2 + k₃ * s ^ 3 + k₄ * s ^ 4 by
          dsimp only [k₁, k₂, k₃, k₄]; ring]) 1 ⟨zero_le_one, le_rfl⟩
  rw [show NormedSpace.log (NormedSpace.exp x * NormedSpace.exp y) = u 1 by
      dsimp only [u, g]; rw [one_smul],
    show bchOrder4 x y = u₄ 1 by dsimp only [u₄, u₃, u₂, u₁, C₁, C₂, C₃, C₄]; rw [bchOrder4_def]
                                 simp]
  simp only [mul_one, one_pow] at hstep4
  exact hstep4.trans <| (le_of_eq <| by
    dsimp only [k₁, k₂, k₃, k₄, e3₂, e3₃, e3₄, e2₁, e2₂, e2₃, e1₁, e1₂, M_cr, M_ex, Cyxy, Cxy, U]
    ring).trans (picard_poly_final_ineq hδ0 hδ35)

/-! ### 4. Main Section 3.2 Theorem and Non-Vacuity Witness -/
/-- **Main Section 3.2 BCH bound**: for $a \in \mathfrak{so}(p)$ and
$b \in \mathbb{R}^{p \times p}$ with $\delta := \max(\|a\|_2, \|b\|_2) \le \ln\sqrt{2}$,
setting $c_1 = -\frac{1}{6} b a b^T$,
$x = \begin{pmatrix} 0 & -b^T \\ b & 0 \end{pmatrix}$,
$y = \begin{pmatrix} a & 0 \\ 0 & c_1 \end{pmatrix}$, and
$Z = \log_{\mathrm{prin}}(\exp(x)\exp(y))$, we have:
1. $\exp(Z) = \exp(x)\exp(y)$,
2. $Z \in \mathfrak{so}(2p)$, and
3. $\|Z_{22}\|_2 \le \left(\frac{7}{216} + \frac{1}{1 - \delta}\right) \delta^5$. -/
theorem norm_shortQG_C_block_le {p : ℕ}
    {a : Matrix (Fin p) (Fin p) ℝ} (ha : a ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (b : Matrix (Fin p) (Fin p) ℝ)
    (hδ : max ‖a‖ ‖b‖ ≤ Real.log (Real.sqrt 2)) :
    let c₁ : Matrix (Fin p) (Fin p) ℝ := -((1 : ℝ) / 6) • (b * a * bᵀ)
    let x : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks 0 (-bᵀ) b 0
    let y : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks a 0 0 c₁
    let Z : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ :=
      LieAlgebra.principalRealMatrixLog (NormedSpace.exp x * NormedSpace.exp y)
    NormedSpace.exp Z = NormedSpace.exp x * NormedSpace.exp y ∧
      Z ∈ skewAdjoint (Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) ∧
      ‖Z.toBlocks₂₂‖ ≤ (7 / 216 + 1 / (1 - max ‖a‖ ‖b‖)) * (max ‖a‖ ‖b‖) ^ 5 := by
  intro c₁ x y Z; set δ : ℝ := max ‖a‖ ‖b‖
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg a) (le_max_left _ _)
  have hδ1 : δ ≤ 1 := by linarith [log_sqrt_two_lt]
  have ha_le : ‖a‖ ≤ δ := le_max_left _ _; have hb_le : ‖b‖ ≤ δ := le_max_right _ _
  have hc₁_skew : c₁ ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) := by
    rw [mem_skewAdjoint_real_iff]; dsimp only [c₁]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, mem_skewAdjoint_real_iff.1 ha, Matrix.neg_mul, Matrix.mul_neg,
      smul_neg, Matrix.mul_assoc]
  have hx_skew : x ∈ skewAdjoint (Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) := by
    rw [mem_skewAdjoint_real_iff]; simp [x, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  have hy_skew : y ∈ skewAdjoint (Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) := by
    rw [mem_skewAdjoint_real_iff]; simp [y, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
      mem_skewAdjoint_real_iff.1 ha, mem_skewAdjoint_real_iff.1 hc₁_skew]
  have hc₁_norm : ‖c₁‖ ≤ δ ^ 3 / 6 := by
    dsimp only [c₁]; rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    nlinarith [norm_mul3_le hb_le ha_le (by rwa [l2_opNorm_transpose] : ‖bᵀ‖ ≤ δ)]
  have hx_norm : ‖x‖ ≤ δ := (l2_opNorm_fromBlocks_offDiag b).trans hb_le
  have hy_norm : ‖y‖ ≤ δ :=
    (l2_opNorm_fromBlocks_diag a c₁).trans (max_le ha_le (by nlinarith [sq_nonneg δ]))
  have hsub7 : ‖NormedSpace.exp x * NormedSpace.exp y - 1‖ ≤ 7 / 10 := by
    have h1 := l2_opNorm_exp_mul_exp_sub_one_le hx_skew hy_skew zero_le_one
    rw [one_smul] at h1; linarith [log_sqrt_two_lt]
  have hZ_eq : Z = NormedSpace.log (NormedSpace.exp x * NormedSpace.exp y) :=
    principalRealMatrixLog_eq_log_of_l2_opNorm_sub_one_le hsub7
  have horth := Submonoid.mul_mem _ (exp_skewAdjoint_mem_orthogonalGroup hx_skew)
    (exp_skewAdjoint_mem_orthogonalGroup hy_skew)
  have hcomm_xy : ‖comm x y‖ ≤ δ ^ 2 + δ ^ 4 / 6 := by
    let B' : Matrix (Fin p) (Fin p) ℝ := b * a - c₁ * b
    rw [show comm x y = Matrix.fromBlocks 0 (-B'ᵀ) B' 0 by
      simp only [comm_def, x, y, B', Matrix.fromBlocks_multiply, fromBlocks_sub']
      rw [show -(b * a - c₁ * b)ᵀ = a * bᵀ - bᵀ * c₁ by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          mem_skewAdjoint_real_iff.1 ha, mem_skewAdjoint_real_iff.1 hc₁_skew]
        simp [sub_eq_add_neg, add_comm]]; simp [sub_eq_add_neg, add_comm]]
    refine (l2_opNorm_fromBlocks_offDiag B').trans ?_
    nlinarith [(norm_sub_le (b * a) (c₁ * b)).trans
      (add_le_add (Matrix.l2_opNorm_mul b a) (Matrix.l2_opNorm_mul c₁ b)),
      mul_le_mul hb_le ha_le (norm_nonneg _) hδ0,
      mul_le_mul hc₁_norm hb_le (norm_nonneg _) (by positivity)]
  refine ⟨by rw [hZ_eq]; exact exp_log_of_l2_opNorm_sub_one_lt_one (by linarith),
    by rw [hZ_eq]; exact log_mem_skewAdjoint_of_orthogonal horth hsub7, ?_⟩
  have hrem : ‖Z - bchOrder4 x y‖ ≤ δ ^ 5 / (1 - δ) := by
    rw [hZ_eq]; exact bch_remainder_bound hx_skew hy_skew hx_norm hy_norm hδ hcomm_xy
  have htri : ‖Z.toBlocks₂₂‖ ≤
      ‖(Z - bchOrder4 x y).toBlocks₂₂‖ + ‖(bchOrder4 x y).toBlocks₂₂‖ := by
    rw [show Z.toBlocks₂₂ = (Z - bchOrder4 x y).toBlocks₂₂ + (bchOrder4 x y).toBlocks₂₂ by
      rw [← toBlocks₂₂_add', sub_add_cancel]]; exact norm_add_le _ _
  linarith [norm_bchOrder4_toBlocks₂₂_c1_le a b hδ, l2_opNorm_toBlocks₂₂_le (Z - bchOrder4 x y),
    show δ ^ 5 / (1 - δ) + (7 / 216 : ℝ) * δ ^ 5 = (7 / 216 + 1 / (1 - δ)) * δ ^ 5 by ring]

/-- Non-vacuity witness for `norm_shortQG_C_block_le`: there exist explicit $2 \times 2$ real
matrices $a \in \mathfrak{so}(2)$ and $b \in \mathbb{R}^{2 \times 2}$ with
$0 < \max(\|a\|_2, \|b\|_2) \le \ln\sqrt{2}$ and $c_1 = -\frac{1}{6} b a b^T \ne 0$. -/
theorem exists_bch_bound_nontrivial :
    ∃ (a : Matrix (Fin 2) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin 2) ℝ),
      a ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ∧
      0 < max ‖a‖ ‖b‖ ∧ max ‖a‖ ‖b‖ ≤ Real.log (Real.sqrt 2) ∧
      -((1 : ℝ) / 6) • (b * a * bᵀ) ≠ 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let a : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • J
  let b : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have ha_le : ‖a‖ ≤ 1 / 4 := by
    dsimp only [a]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [l2_opNorm_orthogonal_le_one hJ_orth]
  have hb_le : ‖b‖ ≤ 1 / 4 := by
    dsimp only [b]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [Matrix.l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ)]
  refine ⟨a, b, by rw [mem_skewAdjoint_real_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, J],
    lt_of_lt_of_le (norm_pos_iff.mpr fun h ↦ by
      have h0 := congr_fun (congr_fun h 0) 0; simp [b] at h0) (le_max_right _ _),
    (max_le ha_le hb_le).trans (by
      rw [Real.log_sqrt (by norm_num)]; linarith [Real.log_two_gt_d9]),
    fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp [a, b, J] at h01⟩
end Papers.arxiv_2105_07017
